import socket
import json
import random
import math
import hashlib
import getpass

HOST = '127.0.0.1'
PORT = 65432


def derive_secrets(login, password, n, k):
    """
    Детерминированно выводит k секретных чисел из пары (логин, пароль).
    Секрет существует только в оперативной памяти клиента и НЕ сохраняется
    на диск и НЕ отправляется по сети.
    """
    seed_bytes = hashlib.sha256(f"{login}:{password}".encode('utf-8')).digest()
    rng = random.Random(int.from_bytes(seed_bytes, 'big'))
    s = []
    while len(s) < k:
        cand = rng.randint(2, n - 1)
        if math.gcd(cand, n) == 1:
            s.append(cand)
    return s


def send_json(conn, obj):
    conn.sendall((json.dumps(obj) + '\n').encode('utf-8'))


def recv_json(conn, buf):
    while b'\n' not in buf[0]:
        chunk = conn.recv(65536)
        if not chunk:
            return None, buf
        buf[0] += chunk
    line, _, rest = buf[0].partition(b'\n')
    buf[0] = rest
    return json.loads(line.decode('utf-8')), buf


def main():
    login = input("Логин: ").strip()
    if not login:
        print("Логин не может быть пустым.")
        return
    password = getpass.getpass("Пароль: ")

    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as sock:
        try:
            sock.connect((HOST, PORT))
        except ConnectionRefusedError:
            print("[КЛИЕНТ] Сервер не запущен. Сначала запустите server.py.")
            return

        print("[КЛИЕНТ] Соединение установлено.")
        buf = [b'']

        # 1. Приём общих параметров
        params, buf = recv_json(sock, buf)
        n, t, k = int(params['n']), int(params['t']), int(params['k'])
        print(f"[КЛИЕНТ] Параметры: |n|={n.bit_length()} бит, t={t}, k={k}")

        # 2. Вывод ключей из пароля (локально)
        s = derive_secrets(login, password, n, k)
        v = [pow(sj, 2, n) for sj in s]   # ВАЖНО: v_j = s_j^2 mod n
        print("[КЛИЕНТ] Закрытый ключ выведен из пароля и остаётся локально.")
        print(f"[КЛИЕНТ] По сети уйдёт только открытый ключ v (длина {len(v)}).")

        # 3. Отправка логина и открытого ключа
        send_json(sock, {'login': login, 'v': v})

        auth, buf = recv_json(sock, buf)
        if auth['status'] == 'fail':
            print(f"[КЛИЕНТ] Отказ: {auth.get('reason')} "
                  f"(неверный пароль или ключ уже зарегистрирован под другим).")
            return
        print(f"[КЛИЕНТ] Статус авторизации: {auth['status']}")

        # 4. Раунды протокола
        for i in range(t):
            # Обязательство: r случайное, x = r^2 mod n
            r = random.randint(2, n - 1)
            while math.gcd(r, n) != 1:
                r = random.randint(2, n - 1)
            x = pow(r, 2, n)
            send_json(sock, {'x': x})

            # Запрос от сервера
            challenge, buf = recv_json(sock, buf)
            e = challenge['e']

            # Ответ: y = r · ∏ s_j^{e_j} mod n
            prod_s = 1
            for j in range(k):
                if e[j]:
                    prod_s = (prod_s * s[j]) % n
            y = (r * prod_s) % n
            send_json(sock, {'y': y})

            # Результат раунда
            result, buf = recv_json(sock, buf)
            if result['status'] != 'ok':
                print(f"[КЛИЕНТ] Раунд {i + 1}: ПРОВАЛ.")
                return
            print(f"[КЛИЕНТ] Раунд {i + 1}: OK")

        # 5. Финальный вердикт
        final, buf = recv_json(sock, buf)
        if final and final['status'] == 'success':
            print("[КЛИЕНТ] ✅ Аутентификация успешна. Доступ разрешён.")
        else:
            print("[КЛИЕНТ] ❌ Аутентификация не пройдена.")


if __name__ == "__main__":
    main()