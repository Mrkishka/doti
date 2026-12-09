import socket
import json
import random
import os
import math
import sympy

HOST = '127.0.0.1'
PORT = 65432
DB_FILE = 'users_db.json'
PARAMS_FILE = 'system_params.json'


def generate_system_parameters(bit_length=256):
    """Генерирует параметры системы (только при первом запуске)."""
    p = sympy.randprime(2 ** (bit_length - 1), 2 ** bit_length)
    q = sympy.randprime(2 ** (bit_length - 1), 2 ** bit_length)
    while q == p:
        q = sympy.randprime(2 ** (bit_length - 1), 2 ** bit_length)
    n = p * q
    t = 20   # число раундов
    k = 5    # число секретов на пользователя
    return n, t, k


def load_params():
    """Загружает n, t, k из файла или генерирует и сохраняет при первом запуске."""
    if os.path.exists(PARAMS_FILE):
        with open(PARAMS_FILE, 'r') as f:
            cfg = json.load(f)
        return int(cfg['n']), int(cfg['t']), int(cfg['k'])
    n, t, k = generate_system_parameters()
    with open(PARAMS_FILE, 'w') as f:
        json.dump({'n': n, 't': t, 'k': k}, f, indent=2)
    return n, t, k


def load_users():
    if os.path.exists(DB_FILE):
        with open(DB_FILE, 'r') as f:
            return json.load(f)
    return {}


def save_users(users):
    with open(DB_FILE, 'w') as f:
        json.dump(users, f, indent=2)


def send_json(conn, obj):
    """Отправляет JSON-объект с завершающим \\n (простая кадрировка)."""
    conn.sendall((json.dumps(obj) + '\n').encode('utf-8'))


def recv_json(conn, buf):
    """Читает одну строку-сообщение из сокета и парсит её как JSON."""
    while b'\n' not in buf[0]:
        chunk = conn.recv(65536)
        if not chunk:
            return None, buf
        buf[0] += chunk
    line, _, rest = buf[0].partition(b'\n')
    buf[0] = rest
    return json.loads(line.decode('utf-8')), buf


def handle_client(conn, addr, n, t, k, users):
    print(f"[СЕРВЕР] Подключение от {addr}")
    buf = [b'']
    try:
        # 1. Рассылка общих параметров
        send_json(conn, {'type': 'params', 'n': n, 't': t, 'k': k})
        print(f"[СЕРВЕР] Отправлены параметры: |n|={n.bit_length()} бит, t={t}, k={k}")

        # 2. Приём логина и открытого ключа
        auth, buf = recv_json(conn, buf)
        if auth is None:
            return
        login = auth['login']
        v = [int(x) for x in auth['v']]

        if login not in users:
            users[login] = v
            save_users(users)
            print(f"[СЕРВЕР] Новый пользователь '{login}' зарегистрирован.")
            send_json(conn, {'type': 'auth', 'status': 'registered'})
        elif users[login] == v:
            print(f"[СЕРВЕР] Пользователь '{login}' найден. Запуск протокола.")
            send_json(conn, {'type': 'auth', 'status': 'ok'})
        else:
            print(f"[СЕРВЕР] Пользователь '{login}': открытый ключ не совпадает.")
            send_json(conn, {'type': 'auth', 'status': 'fail', 'reason': 'key_mismatch'})
            return

        # 3. Раунды протокола
        for round_num in range(t):
            msg, buf = recv_json(conn, buf)
            if msg is None:
                return
            x = int(msg['x'])

            # Запрос (challenge) — случайный битовый вектор
            e = [random.randint(0, 1) for _ in range(k)]
            send_json(conn, {'type': 'challenge', 'e': e})

            msg, buf = recv_json(conn, buf)
            if msg is None:
                return
            y = int(msg['y'])

            # Проверка: y^2 ≡ x * ∏ v_j^{e_j}  (mod n)
            prod_v = 1
            for j in range(k):
                if e[j]:
                    prod_v = (prod_v * v[j]) % n

            left = pow(y, 2, n)
            right = (x * prod_v) % n

            if left != right:
                print(f"[СЕРВЕР] Раунд {round_num + 1}: ПРОВАЛ.")
                send_json(conn, {'type': 'round', 'status': 'fail'})
                return

            print(f"[СЕРВЕР] Раунд {round_num + 1}: OK")
            send_json(conn, {'type': 'round', 'status': 'ok'})

        print(f"[СЕРВЕР] Аутентификация '{login}' УСПЕШНА.")
        send_json(conn, {'type': 'final', 'status': 'success'})

    except Exception as exc:
        print(f"[СЕРВЕР] Ошибка при обработке {addr}: {exc}")
    finally:
        conn.close()


def main():
    n, t, k = load_params()
    users = load_users()
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        s.bind((HOST, PORT))
        s.listen()
        print(f"[СЕРВЕР] Слушаю {HOST}:{PORT}")
        print(f"[СЕРВЕР] |n|={n.bit_length()} бит, t={t}, k={k}")
        while True:
            conn, addr = s.accept()
            handle_client(conn, addr, n, t, k, users)


if __name__ == "__main__":
    main()