"""
blind_voting.py — Протокол «слепой» подписи (алгоритм Дэвида Чаума на базе RSA)
для системы анонимного голосования.

Использует криптографические примитивы из lab1.py:
  - fast_pow (быстрое возведение в степень по модулю)
  - fermat_primality_test (тест простоты Ферма)
  - extended_gcd (обобщённый алгоритм Евклида)

Архитектурно и логически разделён на две независимые стороны:
  - VotingServer (сервер / избирательная комиссия)
  - VotingClient (клиент / устройство избирателя)

Запуск:
  python3 blind_voting.py        — запуск наглядного веб-интерфейса
  python3 blind_voting.py --cli  — запуск интерактивного консольного режима
"""

import argparse
import hashlib
import http.server
import json
import math
import os
import random
import socketserver
import sys
import threading
import webbrowser
from dataclasses import dataclass, field
from datetime import datetime
from typing import Dict, List, Optional, Tuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lab1


DEFAULT_QUESTION = "Поддерживаете ли вы внедрение системы анонимного электронного голосования?"
VOTE_OPTIONS: Dict[int, str] = {
    1: "Да",
    2: "Нет",
    3: "Воздержался",
}
DEFAULT_VOTERS = [
    "Избиратель №1 (Анна)",
    "Избиратель №2 (Борис)",
    "Избиратель №3 (Виктор)",
    "Избиратель №4 (Дарья)",
    "Избиратель №5 (Егор)",
]


def generate_prime(bits: int = 256, rounds: int = 20) -> int:
    """Генерирует простое число заданной битности с помощью теста Ферма из lab1."""
    if bits < 16:
        raise ValueError("Битность простого числа должна быть не менее 16")
    while True:
        candidate = random.getrandbits(bits) | (1 << (bits - 1)) | 1
        if lab1.fermat_primality_test(candidate, k=rounds):
            return candidate


def hash_ballot(ballot_n: int) -> int:
    """Вычисляет целочисленный хеш SHA-256 от числового бюллетеня n."""
    digest = hashlib.sha256(str(ballot_n).encode("utf-8")).digest()
    return int.from_bytes(digest, "big")


def parse_ballot(ballot_n: int) -> Tuple[bool, Optional[int], Optional[int], str]:
    """Разбирает бюллетень вида n = rnd * 10 + vote_code."""
    if ballot_n <= 10:
        return False, None, None, "Некорректный формат бюллетеня: число должно быть больше 10"
    vote_code = ballot_n % 10
    rnd = ballot_n // 10
    if vote_code not in VOTE_OPTIONS:
        return False, rnd, vote_code, f"Недопустимый код ответа: {vote_code} (ожидается 1, 2 или 3)"
    if rnd <= 0:
        return False, rnd, vote_code, "Отсутствует случайная соль rnd в бюллетене"
    return True, rnd, vote_code, "Формат бюллетеня корректен"


# ======================================================================
# СЕРВЕРНАЯ ЧАСТЬ (Избирательная комиссия)
# ======================================================================

@dataclass
class VerificationReport:
    accepted: bool
    reason: str
    ballot_n: int
    signature: int
    vote_code: Optional[int]
    vote_label: Optional[str]
    rnd: Optional[int]
    h_calc: Optional[int]
    h_ver: Optional[int]
    signature_valid: bool
    format_valid: bool
    unique_valid: bool
    timestamp: str


class VotingServer:
    """
    Серверная часть системы анонимного голосования.

    Отвечает за:
      1. Генерацию ключей RSA (P, Q, N, phi(N), e, d).
      2. Ведение реестра допущенных избирателей и контроль однократной выдачи слепой подписи.
      3. Слепое подписание ослеплённого хеша (не видя содержимого бюллетеня).
      4. Анонимный приём и криптографическую проверку бюллетеней (s^e mod N == SHA-256(n)).
      5. Защиту от повторного вброса и подсчёт голосов.
    """

    def __init__(
        self,
        prime_bits: int = 256,
        question: str = DEFAULT_QUESTION,
        voters: Optional[List[str]] = None,
    ):
        if prime_bits < 160:
            # Для SHA-256 (256 бит) модуль N = P * Q должен быть строго больше 2^256
            raise ValueError("Для SHA-256 требуется prime_bits >= 160 (чтобы N > 2^256)")

        self.prime_bits = prime_bits
        self.question = question.strip() or DEFAULT_QUESTION

        # 1. Генерация RSA-ключей сервера на базе примитивов lab1
        self.p = generate_prime(prime_bits)
        self.q = generate_prime(prime_bits)
        while self.q == self.p:
            self.q = generate_prime(prime_bits)

        self.n = self.p * self.q
        self.phi = (self.p - 1) * (self.q - 1)

        self.e = 65537
        if self.e >= self.phi:
            self.e = 3
        while math.gcd(self.e, self.phi) != 1:
            self.e += 2

        gcd_val, d_raw, _ = lab1.extended_gcd(self.e, self.phi)
        if gcd_val != 1:
            raise RuntimeError("Не удалось вычислить закрытый ключ d")
        self.d = d_raw % self.phi

        # 2. Реестр избирателей и урна
        voter_list = voters if voters is not None else list(DEFAULT_VOTERS)
        self.voters: Dict[str, dict] = {
            v: {"issued": False, "blinded_h": None, "blinded_sig": None, "issued_at": None}
            for v in voter_list
        }
        self.ballot_box: List[dict] = []
        self.used_ballots: set = set()
        self.tally: Dict[int, int] = {code: 0 for code in VOTE_OPTIONS}
        self.last_verification: Optional[VerificationReport] = None
        self.logs: List[dict] = []

        self._log(
            "SERVER",
            "Инициализация сервера",
            f"Сгенерированы простые числа P ({self.p.bit_length()} бит), "
            f"Q ({self.q.bit_length()} бит), модуль N ({self.n.bit_length()} бит), e = {self.e}.",
        )

    def _log(self, actor: str, title: str, detail: str) -> None:
        self.logs.append(
            {
                "time": datetime.now().strftime("%H:%M:%S"),
                "actor": actor,
                "title": title,
                "detail": detail,
            }
        )

    def add_voter(self, voter_id: str) -> Tuple[bool, str]:
        voter_id = voter_id.strip()
        if not voter_id:
            return False, "Идентификатор избирателя не может быть пустым"
        if voter_id in self.voters:
            return False, f"Избиратель «{voter_id}» уже зарегистрирован"
        self.voters[voter_id] = {
            "issued": False,
            "blinded_h": None,
            "blinded_sig": None,
            "issued_at": None,
        }
        self._log("SERVER", "Регистрация избирателя", f"В список допущенных добавлен: {voter_id}")
        return True, f"Избиратель «{voter_id}» добавлен"

    def get_public_key(self) -> Tuple[int, int]:
        """Возвращает открытый ключ сервера (N, e) клиенту."""
        return self.n, self.e

    def issue_blind_signature(self, voter_id: str, blinded_h: int) -> Tuple[bool, Optional[int], str]:
        """
        Этап 3: Слепое подписание на сервере.
        Сервер проверяет право голоса и подписывает ослеплённое число: s' = (h')^d mod N.
        Сервер не знает ни исходный бюллетень n, ни его хеш h, ни выбранный ответ.
        """
        if voter_id not in self.voters:
            msg = f"Отказ в подписи: избиратель «{voter_id}» не найден в списке допущенных"
            self._log("SERVER", "Отказ в слепой подписи", msg)
            return False, None, msg

        if self.voters[voter_id]["issued"]:
            msg = f"Отказ в подписи: избиратель «{voter_id}» уже получил подписанный бюллетень (защита от повторного голосования)"
            self._log("SERVER", "Повторный запрос отклонён", msg)
            return False, None, msg

        if not (1 < blinded_h < self.n):
            msg = "Отказ в подписи: затемнённое значение вне допустимого диапазона (1 < h' < N)"
            self._log("SERVER", "Некорректный запрос", msg)
            return False, None, msg

        if math.gcd(blinded_h, self.n) != 1:
            msg = "Отказ в подписи: НОД(h', N) != 1"
            self._log("SERVER", "Некорректный запрос", msg)
            return False, None, msg

        blinded_sig = lab1.fast_pow(blinded_h, self.d, self.n)
        now = datetime.now().strftime("%H:%M:%S")
        self.voters[voter_id] = {
            "issued": True,
            "blinded_h": blinded_h,
            "blinded_sig": blinded_sig,
            "issued_at": now,
        }
        self._log(
            "SERVER",
            "Выдана слепая подпись",
            f"Избиратель: {voter_id}. Подписано слепое значение h' -> s' = (h')^d mod N. "
            f"Содержимое бюллетеня серверу неизвестно.",
        )
        return True, blinded_sig, "Слепая подпись успешно сформирована сервером"

    def submit_ballot(self, ballot_n: int, signature: int) -> VerificationReport:
        """
        Этап 5: Анонимный приём и проверка корректности бюллетеня (n, s).
        Сервер не получает идентификатор избирателя и проверяет:
          1. Формат бюллетеня n = rnd * 10 + vote_code.
          2. Корректность подписи: s^e mod N == SHA-256(n).
          3. Отсутствие повторной отправки этого же бюллетеня n.
        """
        now = datetime.now().strftime("%H:%M:%S")
        format_valid, rnd, vote_code, format_msg = parse_ballot(ballot_n)
        h_calc = hash_ballot(ballot_n)

        sig_in_range = 0 < signature < self.n
        h_ver = lab1.fast_pow(signature, self.e, self.n) if sig_in_range else None
        signature_valid = bool(sig_in_range and h_ver == h_calc)
        unique_valid = ballot_n not in self.used_ballots

        if not signature_valid:
            reason = (
                "Подпись НЕВЕРНА: s^e mod N != SHA-256(n). "
                "Бюллетень был изменён после подписания или подпись подделана!"
            )
            accepted = False
        elif not format_valid:
            reason = f"Некорректный бюллетень: {format_msg}"
            accepted = False
        elif not unique_valid:
            reason = (
                "Дубликат бюллетеня: данный бюллетень n уже учтён в урне голосования "
                "(защита от повторного вброса)!"
            )
            accepted = False
        else:
            accepted = True
            reason = "Бюллетень КОРРЕКТЕН: подпись подтверждена, формат верен, дубликатов нет. Голос учтён анонимно!"
            self.used_ballots.add(ballot_n)
            self.tally[vote_code] += 1
            self.ballot_box.append(
                {
                    "index": len(self.ballot_box) + 1,
                    "ballot_n": ballot_n,
                    "signature": signature,
                    "vote_code": vote_code,
                    "vote_label": VOTE_OPTIONS[vote_code],
                    "h_calc": h_calc,
                    "h_ver": h_ver,
                    "time": now,
                }
            )

        report = VerificationReport(
            accepted=accepted,
            reason=reason,
            ballot_n=ballot_n,
            signature=signature,
            vote_code=vote_code,
            vote_label=VOTE_OPTIONS.get(vote_code) if vote_code is not None else None,
            rnd=rnd,
            h_calc=h_calc,
            h_ver=h_ver,
            signature_valid=signature_valid,
            format_valid=format_valid,
            unique_valid=unique_valid,
            timestamp=now,
        )
        self.last_verification = report
        self._log(
            "SERVER",
            "Бюллетень принят" if accepted else "Бюллетень отклонён",
            f"Анонимная проверка (n, s): {reason}",
        )
        return report

    def export_state(self) -> dict:
        total_votes = sum(self.tally.values())
        last_ver = None
        if self.last_verification is not None:
            lv = self.last_verification
            last_ver = {
                "accepted": lv.accepted,
                "reason": lv.reason,
                "ballot_n": str(lv.ballot_n),
                "signature": str(lv.signature),
                "vote_code": lv.vote_code,
                "vote_label": lv.vote_label,
                "rnd": str(lv.rnd) if lv.rnd is not None else None,
                "h_calc": str(lv.h_calc) if lv.h_calc is not None else None,
                "h_ver": str(lv.h_ver) if lv.h_ver is not None else None,
                "signature_valid": lv.signature_valid,
                "format_valid": lv.format_valid,
                "unique_valid": lv.unique_valid,
                "timestamp": lv.timestamp,
            }

        return {
            "question": self.question,
            "prime_bits": self.prime_bits,
            "keys": {
                "p": str(self.p),
                "q": str(self.q),
                "n": str(self.n),
                "phi": str(self.phi),
                "e": str(self.e),
                "d": str(self.d),
                "p_bits": self.p.bit_length(),
                "q_bits": self.q.bit_length(),
                "n_bits": self.n.bit_length(),
                "check_ed_mod_phi": str((self.e * self.d) % self.phi),
            },
            "voters": [
                {
                    "id": vid,
                    "issued": info["issued"],
                    "blinded_h": str(info["blinded_h"]) if info["blinded_h"] is not None else None,
                    "blinded_sig": str(info["blinded_sig"]) if info["blinded_sig"] is not None else None,
                    "issued_at": info["issued_at"],
                }
                for vid, info in self.voters.items()
            ],
            "tally": [
                {
                    "code": code,
                    "label": label,
                    "count": self.tally[code],
                    "percent": round((self.tally[code] / total_votes) * 100, 1) if total_votes > 0 else 0.0,
                }
                for code, label in VOTE_OPTIONS.items()
            ],
            "total_votes": total_votes,
            "ballot_box": [
                {
                    "index": b["index"],
                    "ballot_n": str(b["ballot_n"]),
                    "signature": str(b["signature"]),
                    "vote_code": b["vote_code"],
                    "vote_label": b["vote_label"],
                    "h_calc": str(b["h_calc"]),
                    "h_ver": str(b["h_ver"]),
                    "time": b["time"],
                }
                for b in self.ballot_box
            ],
            "last_verification": last_ver,
            "logs": self.logs[-40:],
        }


# ======================================================================
# КЛИЕНТСКАЯ ЧАСТЬ (Устройство избирателя)
# ======================================================================

class VotingClient:
    """
    Клиентская часть системы анонимного голосования.

    Хранит только открытый ключ сервера (N, e) и локальные секреты избирателя
    (выбор ответа, случайную соль rnd, ослепляющий множитель r и обратный r^-1).
    """

    def __init__(self, server_n: int, server_e: int):
        self.server_n = server_n
        self.server_e = server_e
        self.reset_ballot()

    def reset_ballot(self) -> None:
        self.voter_id: Optional[str] = None
        self.vote_code: Optional[int] = None
        self.vote_label: Optional[str] = None
        self.rnd: Optional[int] = None
        self.ballot_n: Optional[int] = None
        self.h: Optional[int] = None

        self.r: Optional[int] = None
        self.r_inv: Optional[int] = None
        self.r_pow_e: Optional[int] = None
        self.blinded_h: Optional[int] = None

        self.blinded_sig: Optional[int] = None
        self.signature: Optional[int] = None
        self.local_verified: Optional[bool] = None
        self.submitted: bool = False

    def prepare_ballot(self, voter_id: str, vote_code: int) -> None:
        """
        Этап 1: Формирование бюллетеня n = rnd * 10 + vote_code и хеша h = SHA-256(n).
        """
        if vote_code not in VOTE_OPTIONS:
            raise ValueError(f"Неизвестный вариант ответа: {vote_code}")
        self.reset_ballot()
        self.voter_id = voter_id
        self.vote_code = vote_code
        self.vote_label = VOTE_OPTIONS[vote_code]

        while True:
            rnd = random.randint(1 << 63, (1 << 64) - 1)
            ballot_n = rnd * 10 + vote_code
            h = hash_ballot(ballot_n)
            if 1 < h < self.server_n and math.gcd(h, self.server_n) == 1:
                self.rnd = rnd
                self.ballot_n = ballot_n
                self.h = h
                break

    def blind_ballot(self) -> int:
        """
        Этап 2: Ослепление бюллетеня.
        Генерирует r (НОД(r, N) = 1), находит r^-1 mod N и вычисляет h' = (h * r^e) mod N.
        """
        if self.h is None:
            raise RuntimeError("Сначала необходимо сформировать бюллетень")
        while True:
            r = random.randint(2, self.server_n - 1)
            if math.gcd(r, self.server_n) == 1:
                gcd_val, r_inv_raw, _ = lab1.extended_gcd(r, self.server_n)
                if gcd_val == 1:
                    r_inv = r_inv_raw % self.server_n
                    break

        r_pow_e = lab1.fast_pow(r, self.server_e, self.server_n)
        blinded_h = (self.h * r_pow_e) % self.server_n

        self.r = r
        self.r_inv = r_inv
        self.r_pow_e = r_pow_e
        self.blinded_h = blinded_h
        self.blinded_sig = None
        self.signature = None
        self.local_verified = None
        return blinded_h

    def set_blinded_signature(self, blinded_sig: int) -> int:
        """
        Этап 4: Снятие ослепления на стороне клиента.
        Вычисляет s = (s' * r^-1) mod N и проверяет локально s^e mod N == h.
        """
        if self.r_inv is None or self.h is None:
            raise RuntimeError("Отсутствует множитель затемнения r^-1")
        self.blinded_sig = blinded_sig
        self.signature = (blinded_sig * self.r_inv) % self.server_n
        self.local_verified = lab1.fast_pow(self.signature, self.server_e, self.server_n) == self.h
        return self.signature

    def export_state(self) -> dict:
        return {
            "server_n": str(self.server_n),
            "server_e": str(self.server_e),
            "voter_id": self.voter_id,
            "vote_code": self.vote_code,
            "vote_label": self.vote_label,
            "rnd": str(self.rnd) if self.rnd is not None else None,
            "ballot_n": str(self.ballot_n) if self.ballot_n is not None else None,
            "h": str(self.h) if self.h is not None else None,
            "r": str(self.r) if self.r is not None else None,
            "r_inv": str(self.r_inv) if self.r_inv is not None else None,
            "r_pow_e": str(self.r_pow_e) if self.r_pow_e is not None else None,
            "blinded_h": str(self.blinded_h) if self.blinded_h is not None else None,
            "blinded_sig": str(self.blinded_sig) if self.blinded_sig is not None else None,
            "signature": str(self.signature) if self.signature is not None else None,
            "local_verified": self.local_verified,
            "submitted": self.submitted,
            "check_r_inv": str((self.r * self.r_inv) % self.server_n)
            if (self.r is not None and self.r_inv is not None)
            else None,
        }


# ======================================================================
# КОНСОЛЬНЫЙ РЕЖИМ (--cli)
# ======================================================================

def _print_sep(title: str = "") -> None:
    if title:
        print(f"\n{'=' * 22} {title} {'=' * 22}")
    else:
        print("-" * 70)


def run_cli() -> None:
    print("=" * 70)
    print("  СИСТЕМА АНОНИМНОГО ГОЛОСОВАНИЯ НА БАЗЕ ПРОТОКОЛА «СЛЕПОЙ» ПОДПИСИ")
    print("=" * 70)

    server = VotingServer(prime_bits=256)
    n_pub, e_pub = server.get_public_key()
    client = VotingClient(n_pub, e_pub)

    _print_sep("СЕРВЕР: СГЕНЕРИРОВАННЫЕ КЛЮЧИ RSA")
    print(f"Вопрос голосования: {server.question}")
    print(f"P (секретное простое, {server.p.bit_length()} бит) = {server.p}")
    print(f"Q (секретное простое, {server.q.bit_length()} бит) = {server.q}")
    print(f"N = P * Q ({server.n.bit_length()} бит)          = {server.n}")
    print(f"phi(N) = (P-1)(Q-1) (секрет)      = {server.phi}")
    print(f"e (открытая экспонента)           = {server.e}")
    print(f"d (секретная экспонента)          = {server.d}")
    print(f"Проверка (e * d) mod phi(N)       = {(server.e * server.d) % server.phi}")

    while True:
        _print_sep("МЕНЮ СИСТЕМЫ ГОЛОСОВАНИЯ")
        print("1. Проголосовать (полный пошаговый цикл: Клиент <-> Сервер)")
        print("2. Показать результаты голосования и урну бюллетеней")
        print("3. Проверить защиту от подмены голоса в уже подписанном бюллетене")
        print("4. Проверить защиту от повторной отправки бюллетеня")
        print("5. Показать список избирателей и статусы выдачи слепой подписи")
        print("0. Выход")

        choice = input("Выберите действие (0-5): ").strip()
        if choice == "0":
            print("Завершение работы.")
            break

        elif choice == "1":
            print("\nСписок допущенных избирателей:")
            voter_ids = list(server.voters.keys())
            for idx, vid in enumerate(voter_ids, 1):
                status = "ПОДПИСЬ УЖЕ ВЫДАНА" if server.voters[vid]["issued"] else "может голосовать"
                print(f"  {idx}. {vid} [{status}]")
            v_raw = input(f"Выберите избирателя (1-{len(voter_ids)}): ").strip()
            if not v_raw.isdigit() or not (1 <= int(v_raw) <= len(voter_ids)):
                print("Неверный номер избирателя.")
                continue
            voter_id = voter_ids[int(v_raw) - 1]

            print(f"\nВопрос: {server.question}")
            for code, label in VOTE_OPTIONS.items():
                print(f"  {code}. {label}")
            ans_raw = input("Ваш выбор (1-3): ").strip()
            if not ans_raw.isdigit() or int(ans_raw) not in VOTE_OPTIONS:
                print("Неверный выбор ответа.")
                continue
            vote_code = int(ans_raw)

            # Шаг 1 (Клиент)
            client.prepare_ballot(voter_id, vote_code)
            _print_sep("ШАГ 1 (КЛИЕНТ): ФОРМИРОВАНИЕ БЮЛЛЕТЕНЯ")
            print(f"Выбранный ответ v         = {client.vote_code} ({client.vote_label})")
            print(f"Случайное число rnd       = {client.rnd}")
            print(f"Бюллетень n = rnd*10 + v  = {client.ballot_n}")
            print(f"Хеш h = SHA-256(n)        = {client.h}")

            # Шаг 2 (Клиент)
            blinded_h = client.blind_ballot()
            _print_sep("ШАГ 2 (КЛИЕНТ): ОСЛЕПЛЕНИЕ БЮЛЛЕТЕНЯ")
            print(f"Открытый ключ сервера N   = {client.server_n}")
            print(f"Открытая экспонента e     = {client.server_e}")
            print(f"Множитель затемнения r    = {client.r}")
            print(f"Обратный r^-1 mod N       = {client.r_inv}")
            print(f"Проверка (r * r^-1) mod N = {(client.r * client.r_inv) % client.server_n}")
            print(f"r^e mod N                 = {client.r_pow_e}")
            print(f"Затемнённый хеш h'        = {blinded_h}")
            print(f"[Клиент -> Сервер] Передаётся: (voter_id='{voter_id}', h')")

            # Шаг 3 (Сервер)
            ok, blinded_sig, msg = server.issue_blind_signature(voter_id, blinded_h)
            _print_sep("ШАГ 3 (СЕРВЕР): СЛЕПОЕ ПОДПИСАНИЕ")
            print(f"Статус: {msg}")
            if not ok or blinded_sig is None:
                continue
            print(f"Слепая подпись s' = (h')^d mod N = {blinded_sig}")
            print("[Сервер -> Клиент] Передаётся: s'")

            # Шаг 4 (Клиент)
            signature = client.set_blinded_signature(blinded_sig)
            _print_sep("ШАГ 4 (КЛИЕНТ): СНЯТИЕ ЗАТЕМНЕНИЯ")
            print(f"Подпись s = (s' * r^-1) mod N    = {signature}")
            print(f"Локальная проверка s^e mod N == h: {'УСПЕШНО' if client.local_verified else 'ОШИБКА'}")
            print("[Клиент -> Сервер (АНОНИМНО!)] Передаётся только пара: (n, s) без voter_id")

            # Шаг 5 (Сервер)
            report = server.submit_ballot(client.ballot_n, signature)
            _print_sep("ШАГ 5 (СЕРВЕР): ПРОВЕРКА КОРРЕКТНОСТИ БЮЛЛЕТЕНЯ")
            print(f"Получен бюллетень n             = {report.ballot_n}")
            print(f"Получена подпись s              = {report.signature}")
            print(f"Вычисленный хеш SHA-256(n)      = {report.h_calc}")
            print(f"Расшифровка подписи s^e mod N   = {report.h_ver}")
            print(f"Подпись корректна               = {report.signature_valid}")
            print(f"Формат корректен                = {report.format_valid}")
            print(f"Уникальность бюллетеня          = {report.unique_valid}")
            print(f"ВЕРДИКТ СЕРВЕРА: {'ПРИНЯТ' if report.accepted else 'ОТКЛОНЁН'} — {report.reason}")

        elif choice == "2":
            _print_sep("РЕЗУЛЬТАТЫ ГОЛОСОВАНИЯ И УРНА")
            print(f"Вопрос: {server.question}")
            total = sum(server.tally.values())
            for code, label in VOTE_OPTIONS.items():
                cnt = server.tally[code]
                pct = (cnt / total * 100) if total > 0 else 0.0
                print(f"  {label:14s}: {cnt} ({pct:.1f}%)")
            print(f"Всего учтено бюллетеней: {total}")
            if server.ballot_box:
                print("\nПринятые анонимные бюллетени:")
                for b in server.ballot_box:
                    print(f"  #{b['index']} [{b['time']}] Голос: {b['vote_label']} | n = {b['ballot_n']}")

        elif choice == "3":
            if client.ballot_n is None or client.signature is None:
                print("Сначала проведите хотя бы одно голосование (пункт 1), чтобы получить подписанный бюллетень.")
                continue
            fake_code = (client.vote_code % 3) + 1
            fake_n = client.rnd * 10 + fake_code
            _print_sep("ДЕМОНСТРАЦИЯ: ПОПЫТКА ПОДМЕНЫ ГОЛОСА В БЮЛЛЕТЕНЕ")
            print(f"Исходный бюллетень n   = {client.ballot_n} (ответ: {VOTE_OPTIONS[client.vote_code]})")
            print(f"Подменённый бюллетень  = {fake_n} (ответ: {VOTE_OPTIONS[fake_code]})")
            print(f"Подпись s (от старого) = {client.signature}")
            report = server.submit_ballot(fake_n, client.signature)
            print(f"Хеш подменённого SHA-256(n') = {report.h_calc}")
            print(f"Проверка s^e mod N           = {report.h_ver}")
            print(f"ВЕРДИКТ СЕРВЕРА: {'ПРИНЯТ' if report.accepted else 'ОТКЛОНЁН'} — {report.reason}")

        elif choice == "4":
            if not server.ballot_box:
                print("Урна пуста. Сначала проголосуйте (пункт 1).")
                continue
            last_b = server.ballot_box[-1]
            _print_sep("ДЕМОНСТРАЦИЯ: ПОВТОРНАЯ ОТПРАВКА БЮЛЛЕТЕНЯ")
            print(f"Повторная отправка n = {last_b['ballot_n']}")
            report = server.submit_ballot(last_b["ballot_n"], last_b["signature"])
            print(f"Подпись верна: {report.signature_valid}, Уникальность: {report.unique_valid}")
            print(f"ВЕРДИКТ СЕРВЕРА: {'ПРИНЯТ' if report.accepted else 'ОТКЛОНЁН'} — {report.reason}")

        elif choice == "5":
            _print_sep("РЕЕСТР ИЗБИРАТЕЛЕЙ НА СЕРВЕРЕ")
            for vid, info in server.voters.items():
                if info["issued"]:
                    print(f"  {vid}: подпись ВЫДАНА в {info['issued_at']}, h' = {info['blinded_h']}")
                else:
                    print(f"  {vid}: подпись ещё не запрашивалась")
        else:
            print("Неверный выбор.")


# ======================================================================
# ВЕБ-ИНТЕРФЕЙС (HTML + HTTP API)
# ======================================================================

HTML_PAGE = r"""<!DOCTYPE html>
<html lang="ru">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0">
<title>Слепая подпись — Анонимное голосование</title>
<style>
  :root {
    --bg: #0b1220;
    --panel: #121c30;
    --panel-2: #17233b;
    --border: #263654;
    --text: #e6edf7;
    --muted: #93a4c3;
    --accent: #4ea1ff;
    --accent-2: #7c5cff;
    --ok: #2ecc71;
    --warn: #f39c12;
    --err: #ff5c6c;
    --mono: "Consolas", "Fira Code", "Courier New", monospace;
  }
  * { box-sizing: border-box; }
  body {
    margin: 0;
    font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Arial, sans-serif;
    background: radial-gradient(circle at top, #13203b 0%, var(--bg) 55%);
    color: var(--text);
    line-height: 1.45;
  }
  .container {
    max-width: 1440px;
    margin: 0 auto;
    padding: 20px;
  }
  header {
    display: flex;
    flex-wrap: wrap;
    justify-content: space-between;
    align-items: center;
    gap: 16px;
    background: var(--panel);
    border: 1px solid var(--border);
    border-radius: 12px;
    padding: 18px 22px;
    margin-bottom: 18px;
  }
  header h1 {
    margin: 0 0 4px 0;
    font-size: 22px;
    color: #fff;
  }
  header p {
    margin: 0;
    color: var(--muted);
    font-size: 13px;
  }
  .init-controls {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 10px;
  }
  select, input[type="text"] {
    background: var(--bg);
    color: var(--text);
    border: 1px solid var(--border);
    border-radius: 8px;
    padding: 8px 10px;
    font-size: 13px;
  }
  button {
    border: none;
    border-radius: 8px;
    padding: 9px 14px;
    font-size: 13px;
    font-weight: 600;
    cursor: pointer;
    transition: transform 0.05s ease, opacity 0.15s ease;
    background: var(--accent);
    color: #06101e;
  }
  button:hover:not(:disabled) { opacity: 0.9; }
  button:active:not(:disabled) { transform: translateY(1px); }
  button:disabled {
    background: #2b3852;
    color: #6d7d9c;
    cursor: not-allowed;
  }
  .btn-secondary { background: #263654; color: var(--text); }
  .btn-purple { background: var(--accent-2); color: #fff; }
  .btn-ok { background: var(--ok); color: #052010; }
  .btn-danger { background: var(--err); color: #fff; }
  .btn-warn { background: var(--warn); color: #1f1300; }

  .grid-2 {
    display: grid;
    grid-template-columns: 1fr 1fr;
    gap: 18px;
    align-items: start;
  }
  @media (max-width: 1050px) {
    .grid-2 { grid-template-columns: 1fr; }
  }
  .panel {
    background: var(--panel);
    border: 1px solid var(--border);
    border-radius: 12px;
    padding: 18px;
    margin-bottom: 18px;
  }
  .panel-header {
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 10px;
    margin-bottom: 14px;
    padding-bottom: 10px;
    border-bottom: 1px solid var(--border);
  }
  .panel-header h2 {
    margin: 0;
    font-size: 17px;
  }
  .badge {
    display: inline-block;
    padding: 3px 9px;
    border-radius: 999px;
    font-size: 11px;
    font-weight: 700;
    text-transform: uppercase;
    letter-spacing: 0.4px;
  }
  .badge-client { background: rgba(78, 161, 255, 0.18); color: var(--accent); border: 1px solid rgba(78, 161, 255, 0.35); }
  .badge-server { background: rgba(124, 92, 255, 0.18); color: #b7a4ff; border: 1px solid rgba(124, 92, 255, 0.35); }
  .badge-ok { background: rgba(46, 204, 113, 0.18); color: var(--ok); border: 1px solid rgba(46, 204, 113, 0.35); }
  .badge-err { background: rgba(255, 92, 108, 0.18); color: var(--err); border: 1px solid rgba(255, 92, 108, 0.35); }
  .badge-warn { background: rgba(243, 156, 18, 0.18); color: var(--warn); border: 1px solid rgba(243, 156, 18, 0.35); }

  .step-card {
    background: var(--panel-2);
    border: 1px solid var(--border);
    border-radius: 10px;
    padding: 14px;
    margin-bottom: 12px;
  }
  .step-card h3 {
    margin: 0 0 8px 0;
    font-size: 14px;
    color: #fff;
    display: flex;
    justify-content: space-between;
    align-items: center;
  }
  .formula {
    font-family: var(--mono);
    font-size: 12px;
    color: #8fd3ff;
    background: rgba(0, 0, 0, 0.25);
    padding: 5px 9px;
    border-radius: 6px;
    margin-bottom: 10px;
    display: inline-block;
  }
  .vote-options {
    display: flex;
    gap: 10px;
    flex-wrap: wrap;
    margin: 10px 0;
  }
  .vote-radio {
    flex: 1;
    min-width: 110px;
  }
  .vote-radio input { display: none; }
  .vote-radio label {
    display: block;
    text-align: center;
    padding: 10px 12px;
    border-radius: 8px;
    border: 1px solid var(--border);
    background: var(--bg);
    cursor: pointer;
    font-weight: 600;
    font-size: 14px;
  }
  .vote-radio input:checked + label {
    border-color: var(--accent);
    background: rgba(78, 161, 255, 0.16);
    color: #fff;
  }

  .num-grid {
    display: grid;
    grid-template-columns: 1fr;
    gap: 8px;
    margin-top: 10px;
  }
  .num-item {
    background: rgba(7, 12, 22, 0.7);
    border: 1px solid #22314e;
    border-radius: 8px;
    padding: 8px 10px;
  }
  .num-label {
    font-size: 11px;
    color: var(--muted);
    margin-bottom: 3px;
    display: flex;
    justify-content: space-between;
  }
  .num-val {
    font-family: var(--mono);
    font-size: 12px;
    color: #d7e7ff;
    word-break: break-all;
    user-select: all;
  }
  .num-val.secret { color: #ffbe76; }
  .num-val.public { color: #7bed9f; }

  .alert {
    padding: 11px 14px;
    border-radius: 8px;
    margin: 10px 0;
    font-size: 13px;
    border: 1px solid transparent;
  }
  .alert-ok { background: rgba(46, 204, 113, 0.14); border-color: rgba(46, 204, 113, 0.4); color: #b7f7cf; }
  .alert-err { background: rgba(255, 92, 108, 0.14); border-color: rgba(255, 92, 108, 0.4); color: #ffc2c8; }
  .alert-info { background: rgba(78, 161, 255, 0.14); border-color: rgba(78, 161, 255, 0.35); color: #cfe6ff; }

  .bar-row {
    margin-bottom: 10px;
  }
  .bar-top {
    display: flex;
    justify-content: space-between;
    font-size: 13px;
    margin-bottom: 4px;
  }
  .bar-track {
    background: var(--bg);
    border: 1px solid var(--border);
    border-radius: 999px;
    height: 12px;
    overflow: hidden;
  }
  .bar-fill {
    height: 100%;
    background: linear-gradient(90deg, var(--accent), var(--accent-2));
    transition: width 0.25s ease;
  }

  table {
    width: 100%;
    border-collapse: collapse;
    font-size: 12px;
  }
  th, td {
    text-align: left;
    padding: 8px;
    border-bottom: 1px solid var(--border);
    vertical-align: top;
  }
  th { color: var(--muted); font-weight: 600; }
  .mono-cell { font-family: var(--mono); word-break: break-all; max-width: 260px; }

  .actions-row {
    display: flex;
    flex-wrap: wrap;
    gap: 8px;
    margin-top: 8px;
  }
  .log-box {
    max-height: 240px;
    overflow-y: auto;
    font-size: 12px;
    background: rgba(7, 12, 22, 0.7);
    border: 1px solid var(--border);
    border-radius: 8px;
    padding: 10px;
  }
  .log-entry {
    padding: 5px 0;
    border-bottom: 1px dashed #1f2d47;
  }
  .log-entry:last-child { border-bottom: none; }
</style>
</head>
<body>
<div class="container">
  <header>
    <div>
      <h1>Протокол «слепой» подписи (RSA) — Анонимное голосование</h1>
      <p>Разделение на Клиент (избиратель) и Сервер (избирательная комиссия) · Криптопримитивы из <code>lab1.py</code></p>
    </div>
    <div class="init-controls">
      <label for="primeBits" style="font-size:13px; color:var(--muted);">Битность P, Q:</label>
      <select id="primeBits">
        <option value="160">160 бит (N ≈ 320 бит)</option>
        <option value="256" selected>256 бит (N ≈ 512 бит)</option>
        <option value="384">384 бит (N ≈ 768 бит)</option>
      </select>
      <button class="btn-secondary" onclick="resetSystem()">Перезапустить и сгенерировать новые ключи</button>
    </div>
  </header>

  <div id="globalNotice" class="alert alert-info" style="display:none;"></div>

  <div class="grid-2">
    <!-- ЛЕВАЯ КОЛОНКА: КЛИЕНТСКАЯ ЧАСТЬ -->
    <div>
      <div class="panel">
        <div class="panel-header">
          <h2>Клиентская часть (Избиратель)</h2>
          <span class="badge badge-client">Client Side</span>
        </div>

        <div class="alert alert-info" id="questionBox">Загрузка вопроса...</div>

        <!-- Шаг 1 -->
        <div class="step-card">
          <h3><span>Шаг 1. Выбор избирателя, ответа и формирование бюллетеня</span></h3>
          <div class="formula">n = rnd · 10 + v, &nbsp;&nbsp; h = SHA-256(n)</div>

          <div style="margin-bottom:10px;">
            <label for="voterSelect" style="font-size:12px; color:var(--muted); display:block; margin-bottom:4px;">Кто голосует (нужно только для получения слепой подписи на Шаге 3):</label>
            <select id="voterSelect" style="width:100%;"></select>
          </div>

          <div class="vote-options">
            <div class="vote-radio">
              <input type="radio" id="vote1" name="vote" value="1" checked>
              <label for="vote1">1. Да</label>
            </div>
            <div class="vote-radio">
              <input type="radio" id="vote2" name="vote" value="2">
              <label for="vote2">2. Нет</label>
            </div>
            <div class="vote-radio">
              <input type="radio" id="vote3" name="vote" value="3">
              <label for="vote3">3. Воздержался</label>
            </div>
          </div>

          <div class="actions-row">
            <button onclick="step1Prepare()">1. Сформировать бюллетень</button>
            <button class="btn-ok" onclick="runFullCycle()">Пройти весь цикл за 1 клик</button>
          </div>

          <div class="num-grid" id="clientStep1Nums"></div>
        </div>

        <!-- Шаг 2 -->
        <div class="step-card">
          <h3><span>Шаг 2. Ослепление (затемнение) бюллетеня</span></h3>
          <div class="formula">НОД(r, N) = 1, &nbsp;&nbsp; h' = (h · r^e) mod N</div>
          <div class="actions-row">
            <button id="btnStep2" onclick="step2Blind()" disabled>2. Выбрать r и ослепить бюллетень</button>
          </div>
          <div class="num-grid" id="clientStep2Nums"></div>
        </div>

        <!-- Шаг 3 -->
        <div class="step-card">
          <h3><span>Шаг 3. Запрос слепой подписи у сервера</span></h3>
          <div class="formula">Клиент → Сервер: (voter_id, h') &nbsp;|&nbsp; Сервер → Клиент: s' = (h')^d mod N</div>
          <div class="actions-row">
            <button id="btnStep3" class="btn-purple" onclick="step3RequestSign()" disabled>3. Отправить h' на сервер за слепой подписью</button>
          </div>
          <div class="num-grid" id="clientStep3Nums"></div>
        </div>

        <!-- Шаг 4 -->
        <div class="step-card">
          <h3><span>Шаг 4. Снятие затемнения (получение подлинной подписи)</span></h3>
          <div class="formula">s = (s' · r^-1) mod N, &nbsp;&nbsp; проверка: s^e mod N == h</div>
          <div class="actions-row">
            <button id="btnStep4" onclick="step4Unblind()" disabled>4. Снять затемнение r^-1</button>
          </div>
          <div class="num-grid" id="clientStep4Nums"></div>
        </div>

        <!-- Шаг 5 -->
        <div class="step-card">
          <h3><span>Шаг 5. Анонимная отправка бюллетеня (n, s) на сервер</span></h3>
          <div class="formula">Клиент → Сервер (БЕЗ voter_id!): (n, s)</div>
          <div class="actions-row">
            <button id="btnStep5" class="btn-ok" onclick="step5Submit('normal')" disabled>5. Отправить бюллетень (n, s) на сервер</button>
          </div>
          <div class="actions-row" style="margin-top:10px; padding-top:10px; border-top:1px dashed var(--border);">
            <button id="btnTamperVote" class="btn-danger" onclick="step5Submit('tamper_vote')" disabled>Тест защиты: подменить ответ в n</button>
            <button id="btnTamperSig" class="btn-danger" onclick="step5Submit('tamper_sig')" disabled>Тест защиты: подделать подпись s</button>
            <button id="btnReplay" class="btn-warn" onclick="replayLastBallot()" disabled>Тест защиты: отправить дубликат из урны</button>
          </div>
        </div>
      </div>
    </div>

    <!-- ПРАВАЯ КОЛОНКА: СЕРВЕРНАЯ ЧАСТЬ -->
    <div>
      <div class="panel">
        <div class="panel-header">
          <h2>Серверная часть (Избирательная комиссия)</h2>
          <span class="badge badge-server">Server Side</span>
        </div>

        <!-- Вердикт последней проверки -->
        <div class="step-card">
          <h3><span>Проверка корректности полученного бюллетеня на сервере</span></h3>
          <div class="formula">h_calc = SHA-256(n), &nbsp;&nbsp; h_ver = s^e mod N, &nbsp;&nbsp; h_ver == h_calc ?</div>
          <div id="verificationBox"><span style="color:var(--muted); font-size:13px;">Пока ни один бюллетень не отправлялся на проверку.</span></div>
        </div>

        <!-- Итоги голосования -->
        <div class="step-card">
          <h3>
            <span>Итоги голосования</span>
            <span id="totalVotesBadge" class="badge badge-ok">Всего голосов: 0</span>
          </h3>
          <div id="tallyBox"></div>
        </div>

        <!-- Ключи RSA сервера -->
        <div class="step-card">
          <h3><span>Параметры и ключи RSA сервера</span></h3>
          <div class="num-grid" id="serverKeysBox"></div>
        </div>

        <!-- Реестр избирателей -->
        <div class="step-card">
          <h3><span>Реестр избирателей (контроль выдачи слепых подписей)</span></h3>
          <div style="display:flex; gap:8px; margin-bottom:10px;">
            <input type="text" id="newVoterInput" placeholder="Имя нового избирателя..." style="flex:1;">
            <button class="btn-secondary" onclick="addVoter()">Добавить</button>
          </div>
          <div style="overflow-x:auto;">
            <table>
              <thead>
                <tr>
                  <th>Избиратель</th>
                  <th>Статус</th>
                  <th>Полученное h' (слепое)</th>
                </tr>
              </thead>
              <tbody id="votersTableBody"></tbody>
            </table>
          </div>
        </div>

        <!-- Урна бюллетеней -->
        <div class="step-card">
          <h3><span>Урна принятых анонимных бюллетеней</span></h3>
          <div style="overflow-x:auto;">
            <table>
              <thead>
                <tr>
                  <th>#</th>
                  <th>Ответ</th>
                  <th>Бюллетень n</th>
                  <th>Подпись s</th>
                </tr>
              </thead>
              <tbody id="ballotBoxBody"></tbody>
            </table>
          </div>
        </div>

        <!-- Журнал -->
        <div class="step-card">
          <h3><span>Журнал обмена сообщениями (Клиент ↔ Сервер)</span></h3>
          <div class="log-box" id="logsBox"></div>
        </div>
      </div>
    </div>
  </div>
</div>

<script>
function esc(val) {
  if (val === null || val === undefined) return "";
  return String(val)
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;");
}

function numItem(label, value, kind = "", meta = "") {
  return `
    <div class="num-item">
      <div class="num-label"><span>${esc(label)}</span><span>${esc(meta)}</span></div>
      <div class="num-val ${kind}">${esc(value)}</div>
    </div>
  `;
}

function showNotice(msg, isError = false) {
  const box = document.getElementById("globalNotice");
  if (!msg) {
    box.style.display = "none";
    return;
  }
  box.className = "alert " + (isError ? "alert-err" : "alert-ok");
  box.textContent = msg;
  box.style.display = "block";
}

async function apiPost(url, payload = {}) {
  const resp = await fetch(url, {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify(payload),
  });
  const data = await resp.json();
  if (data.message) {
    showNotice(data.message, !data.ok);
  }
  if (data.state) {
    renderState(data.state);
  }
  return data;
}

async function loadState() {
  const resp = await fetch("/api/state");
  const data = await resp.json();
  renderState(data);
}

async function resetSystem() {
  const bits = parseInt(document.getElementById("primeBits").value, 10);
  await apiPost("/api/reset", { prime_bits: bits });
}

async function addVoter() {
  const input = document.getElementById("newVoterInput");
  const name = input.value.trim();
  if (!name) return;
  const res = await apiPost("/api/add_voter", { voter_id: name });
  if (res.ok) input.value = "";
}

function getSelectedVote() {
  const checked = document.querySelector('input[name="vote"]:checked');
  return checked ? parseInt(checked.value, 10) : 1;
}

async function step1Prepare() {
  const voter_id = document.getElementById("voterSelect").value;
  const vote_code = getSelectedVote();
  await apiPost("/api/client/prepare", { voter_id, vote_code });
}

async function step2Blind() {
  await apiPost("/api/client/blind");
}

async function step3RequestSign() {
  await apiPost("/api/client/request_sign");
}

async function step4Unblind() {
  await apiPost("/api/client/unblind");
}

async function step5Submit(mode) {
  await apiPost("/api/client/submit", { mode });
}

async function replayLastBallot() {
  await apiPost("/api/client/replay_last");
}

async function runFullCycle() {
  const voter_id = document.getElementById("voterSelect").value;
  const vote_code = getSelectedVote();
  await apiPost("/api/client/full_cycle", { voter_id, vote_code });
}

function renderState(state) {
  const srv = state.server;
  const cli = state.client;

  document.getElementById("questionBox").innerHTML =
    `<strong>Вопрос голосования:</strong> ${esc(srv.question)}`;

  // Обновляем селект избирателей с сохранением выбора
  const sel = document.getElementById("voterSelect");
  const prevVal = sel.value || cli.voter_id;
  sel.innerHTML = srv.voters.map(v => {
    const mark = v.issued ? " [подпись уже выдана]" : " [доступен]";
    return `<option value="${esc(v.id)}">${esc(v.id + mark)}</option>`;
  }).join("");
  if (prevVal && srv.voters.some(v => v.id === prevVal)) {
    sel.value = prevVal;
  }

  // Клиент: Шаг 1
  const s1 = document.getElementById("clientStep1Nums");
  if (cli.ballot_n) {
    s1.innerHTML = [
      numItem("Выбор избирателя v", `${cli.vote_code} (${cli.vote_label})`),
      numItem("Случайное число rnd (секрет клиента)", cli.rnd, "secret"),
      numItem("Сформированный бюллетень n = rnd·10 + v", cli.ballot_n),
      numItem("Хеш бюллетеня h = SHA-256(n)", cli.h),
    ].join("");
  } else {
    s1.innerHTML = "";
  }

  // Клиент: Шаг 2
  const s2 = document.getElementById("clientStep2Nums");
  if (cli.blinded_h) {
    s2.innerHTML = [
      numItem("Множитель затемнения r (секрет клиента)", cli.r, "secret"),
      numItem("Обратный элемент r^-1 mod N (секрет клиента)", cli.r_inv, "secret", `(r·r^-1) mod N = ${cli.check_r_inv}`),
      numItem("r^e mod N", cli.r_pow_e),
      numItem("Затемнённый хеш h' = (h · r^e) mod N (уходит серверу)", cli.blinded_h, "public"),
    ].join("");
  } else {
    s2.innerHTML = "";
  }

  // Клиент: Шаг 3
  const s3 = document.getElementById("clientStep3Nums");
  if (cli.blinded_sig) {
    s3.innerHTML = numItem("Полученная от сервера слепая подпись s' = (h')^d mod N", cli.blinded_sig, "public");
  } else {
    s3.innerHTML = "";
  }

  // Клиент: Шаг 4
  const s4 = document.getElementById("clientStep4Nums");
  if (cli.signature) {
    s4.innerHTML = [
      numItem("Снятая подпись s = (s' · r^-1) mod N", cli.signature, "public"),
      numItem(
        "Локальная проверка клиента (s^e mod N == h)",
        cli.local_verified ? "УСПЕШНО (подпись подлинная)" : "ОШИБКА"
      ),
    ].join("");
  } else {
    s4.innerHTML = "";
  }

  // Состояние кнопок клиента
  document.getElementById("btnStep2").disabled = !cli.h;
  document.getElementById("btnStep3").disabled = !cli.blinded_h;
  document.getElementById("btnStep4").disabled = !cli.blinded_sig;
  document.getElementById("btnStep5").disabled = !cli.signature;
  document.getElementById("btnTamperVote").disabled = !cli.signature;
  document.getElementById("btnTamperSig").disabled = !cli.signature;
  document.getElementById("btnReplay").disabled = srv.ballot_box.length === 0;

  // Сервер: последняя проверка
  const vBox = document.getElementById("verificationBox");
  const lv = srv.last_verification;
  if (!lv) {
    vBox.innerHTML = `<span style="color:var(--muted); font-size:13px;">Пока ни один бюллетень не отправлялся на проверку.</span>`;
  } else {
    const alertCls = lv.accepted ? "alert-ok" : "alert-err";
    const statusText = lv.accepted ? "БЮЛЛЕТЕНЬ ПРИНЯТ" : "БЮЛЛЕТЕНЬ ОТКЛОНЁН";
    vBox.innerHTML = `
      <div class="alert ${alertCls}" style="margin-top:0;">
        <strong>${statusText}</strong> (${esc(lv.timestamp)})<br>
        ${esc(lv.reason)}
      </div>
      <div class="num-grid">
        ${numItem("Полученный сервером бюллетень n", lv.ballot_n, "", lv.vote_label ? `код ${lv.vote_code}: ${lv.vote_label}` : "неверный формат")}
        ${numItem("Полученная подпись s", lv.signature)}
        ${numItem("Вычисленный сервером хеш h_calc = SHA-256(n)", lv.h_calc)}
        ${numItem("Расшифрованная подпись h_ver = s^e mod N", lv.h_ver ?? "— (подпись вне [1, N-1])")}
        ${numItem(
          "Результаты проверок",
          `Подпись (h_ver == h_calc): ${lv.signature_valid ? "ДА" : "НЕТ"} | ` +
          `Формат: ${lv.format_valid ? "ДА" : "НЕТ"} | ` +
          `Уникальность: ${lv.unique_valid ? "ДА" : "НЕТ (дубликат)"}`
        )}
      </div>
    `;
  }

  // Сервер: итоги
  document.getElementById("totalVotesBadge").textContent = `Всего голосов: ${srv.total_votes}`;
  document.getElementById("tallyBox").innerHTML = srv.tally.map(t => `
    <div class="bar-row">
      <div class="bar-top">
        <strong>${esc(t.label)}</strong>
        <span>${t.count} (${t.percent}%)</span>
      </div>
      <div class="bar-track"><div class="bar-fill" style="width:${t.percent}%;"></div></div>
    </div>
  `).join("");

  // Сервер: ключи
  const k = srv.keys;
  document.getElementById("serverKeysBox").innerHTML = [
    numItem("N = P · Q (открытый модуль)", k.n, "public", `${k.n_bits} бит`),
    numItem("e (открытая экспонента)", k.e, "public"),
    numItem("P (секретное простое число сервера)", k.p, "secret", `${k.p_bits} бит`),
    numItem("Q (секретное простое число сервера)", k.q, "secret", `${k.q_bits} бит`),
    numItem("φ(N) = (P-1)(Q-1) (секрет сервера)", k.phi, "secret"),
    numItem("d (секретная экспонента сервера)", k.d, "secret", `(e·d) mod φ(N) = ${k.check_ed_mod_phi}`),
  ].join("");

  // Реестр избирателей
  document.getElementById("votersTableBody").innerHTML = srv.voters.map(v => `
    <tr>
      <td>${esc(v.id)}</td>
      <td>${v.issued
        ? `<span class="badge badge-warn">Выдана (${esc(v.issued_at)})</span>`
        : `<span class="badge badge-ok">Доступен</span>`}</td>
      <td class="mono-cell">${v.blinded_h ? esc(v.blinded_h) : "—"}</td>
    </tr>
  `).join("");

  // Урна
  const bBody = document.getElementById("ballotBoxBody");
  if (srv.ballot_box.length === 0) {
    bBody.innerHTML = `<tr><td colspan="4" style="color:var(--muted);">Урна пока пуста</td></tr>`;
  } else {
    bBody.innerHTML = srv.ballot_box.map(b => `
      <tr>
        <td>${b.index}</td>
        <td><strong>${esc(b.vote_label)}</strong></td>
        <td class="mono-cell">${esc(b.ballot_n)}</td>
        <td class="mono-cell">${esc(b.signature)}</td>
      </tr>
    `).join("");
  }

  // Журнал
  const logsBox = document.getElementById("logsBox");
  logsBox.innerHTML = srv.logs.slice().reverse().map(l => `
    <div class="log-entry">
      <span style="color:var(--muted);">[${esc(l.time)}]</span>
      <strong style="color:${l.actor === 'SERVER' ? '#b7a4ff' : '#4ea1ff'};">${esc(l.actor)}</strong>
      · <strong>${esc(l.title)}:</strong> ${esc(l.detail)}
    </div>
  `).join("");
}

loadState();
</script>
</body>
</html>
"""


class VotingSystemSession:
    """Потокобезопасное состояние сервера и клиента для веб-демонстрации."""

    def __init__(self, prime_bits: int = 256):
        self.lock = threading.Lock()
        self.server = VotingServer(prime_bits=prime_bits)
        n_pub, e_pub = self.server.get_public_key()
        self.client = VotingClient(n_pub, e_pub)

    def reset(self, prime_bits: int = 256) -> None:
        self.server = VotingServer(prime_bits=prime_bits)
        n_pub, e_pub = self.server.get_public_key()
        self.client = VotingClient(n_pub, e_pub)

    def state_dict(self) -> dict:
        return {
            "server": self.server.export_state(),
            "client": self.client.export_state(),
        }


session = VotingSystemSession(prime_bits=256)


class VotingHTTPHandler(http.server.BaseHTTPRequestHandler):
    def log_message(self, format, *args):
        # Отключаем стандартный шумный лог в консоли для каждого запроса
        pass

    def _send_json(self, payload: dict, status: int = 200) -> None:
        body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _read_json(self) -> dict:
        length = int(self.headers.get("Content-Length", "0"))
        if length <= 0:
            return {}
        raw = self.rfile.read(length)
        return json.loads(raw.decode("utf-8"))

    def do_GET(self):
        if self.path == "/" or self.path.startswith("/?"):
            body = HTML_PAGE.encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
        elif self.path == "/api/state":
            with session.lock:
                self._send_json(session.state_dict())
        else:
            self.send_error(404)

    def do_POST(self):
        try:
            body = self._read_json()
        except Exception:
            self._send_json({"ok": False, "message": "Некорректный JSON"}, status=400)
            return

        with session.lock:
            if self.path == "/api/reset":
                bits = int(body.get("prime_bits", 256))
                if bits not in (160, 256, 384, 512):
                    bits = 256
                session.reset(prime_bits=bits)
                self._send_json(
                    {
                        "ok": True,
                        "message": f"Система перезапущена (битность P, Q = {bits} бит).",
                        "state": session.state_dict(),
                    }
                )

            elif self.path == "/api/add_voter":
                ok, msg = session.server.add_voter(str(body.get("voter_id", "")))
                self._send_json({"ok": ok, "message": msg, "state": session.state_dict()})

            elif self.path == "/api/client/prepare":
                voter_id = str(body.get("voter_id", ""))
                vote_code = int(body.get("vote_code", 1))
                session.client.prepare_ballot(voter_id, vote_code)
                session.server._log(
                    "CLIENT",
                    "Сформирован бюллетень",
                    f"Выбран ответ «{session.client.vote_label}», сгенерирован rnd и вычислен h = SHA-256(n) (локально).",
                )
                self._send_json(
                    {
                        "ok": True,
                        "message": "Шаг 1: Бюллетень n и его хеш h сформированы на стороне клиента.",
                        "state": session.state_dict(),
                    }
                )

            elif self.path == "/api/client/blind":
                blinded_h = session.client.blind_ballot()
                session.server._log(
                    "CLIENT",
                    "Ослепление бюллетеня",
                    f"Сгенерирован r, вычислен r^-1 mod N и затемнённый хеш h' (длина {blinded_h.bit_length()} бит).",
                )
                self._send_json(
                    {
                        "ok": True,
                        "message": "Шаг 2: Бюллетень ослеплён множителем r (h' = h · r^e mod N).",
                        "state": session.state_dict(),
                    }
                )

            elif self.path == "/api/client/request_sign":
                if session.client.voter_id is None or session.client.blinded_h is None:
                    self._send_json(
                        {"ok": False, "message": "Сначала выполните шаги 1 и 2.", "state": session.state_dict()}
                    )
                    return
                ok, blinded_sig, msg = session.server.issue_blind_signature(
                    session.client.voter_id, session.client.blinded_h
                )
                if ok and blinded_sig is not None:
                    session.client.blinded_sig = blinded_sig
                self._send_json({"ok": ok, "message": msg, "state": session.state_dict()})

            elif self.path == "/api/client/unblind":
                if session.client.blinded_sig is None:
                    self._send_json(
                        {"ok": False, "message": "Сначала получите слепую подпись (Шаг 3).", "state": session.state_dict()}
                    )
                    return
                session.client.set_blinded_signature(session.client.blinded_sig)
                session.server._log(
                    "CLIENT",
                    "Снятие затемнения",
                    "Вычислена подпись s = (s' · r^-1) mod N. Подпись готова к анонимной отправке.",
                )
                self._send_json(
                    {
                        "ok": bool(session.client.local_verified),
                        "message": "Шаг 4: Затемнение снято, подпись s проверена локально.",
                        "state": session.state_dict(),
                    }
                )

            elif self.path == "/api/client/submit":
                if session.client.ballot_n is None or session.client.signature is None:
                    self._send_json(
                        {"ok": False, "message": "Сначала снимите затемнение (Шаг 4).", "state": session.state_dict()}
                    )
                    return

                mode = body.get("mode", "normal")
                send_n = session.client.ballot_n
                send_sig = session.client.signature

                if mode == "tamper_vote":
                    fake_code = (session.client.vote_code % 3) + 1
                    send_n = session.client.rnd * 10 + fake_code
                    session.server._log(
                        "CLIENT",
                        "Тест атаки: подмена ответа",
                        f"Попытка отправить изменённый бюллетень ({VOTE_OPTIONS[fake_code]} вместо {session.client.vote_label}) со старой подписью s.",
                    )
                elif mode == "tamper_sig":
                    send_sig = (send_sig + 1) % session.server.n or 1
                    session.server._log(
                        "CLIENT",
                        "Тест атаки: подделка подписи",
                        "Попытка отправить бюллетень с изменённой подписью (s + 1) mod N.",
                    )
                else:
                    session.server._log(
                        "CLIENT",
                        "Анонимная отправка бюллетеня",
                        "Клиент передаёт на сервер только пару (n, s) без voter_id и без r.",
                    )

                report = session.server.submit_ballot(send_n, send_sig)
                if report.accepted and mode == "normal":
                    session.client.submitted = True
                self._send_json({"ok": report.accepted, "message": report.reason, "state": session.state_dict()})

            elif self.path == "/api/client/replay_last":
                if not session.server.ballot_box:
                    self._send_json(
                        {"ok": False, "message": "В урне пока нет принятых бюллетеней.", "state": session.state_dict()}
                    )
                    return
                last_b = session.server.ballot_box[-1]
                session.server._log(
                    "CLIENT",
                    "Тест атаки: повторный вброс",
                    f"Попытка повторно отправить уже принятый бюллетень #{last_b['index']}.",
                )
                report = session.server.submit_ballot(last_b["ballot_n"], last_b["signature"])
                self._send_json({"ok": report.accepted, "message": report.reason, "state": session.state_dict()})

            elif self.path == "/api/client/full_cycle":
                voter_id = str(body.get("voter_id", ""))
                vote_code = int(body.get("vote_code", 1))
                session.client.prepare_ballot(voter_id, vote_code)
                blinded_h = session.client.blind_ballot()
                ok, blinded_sig, msg = session.server.issue_blind_signature(voter_id, blinded_h)
                if not ok or blinded_sig is None:
                    self._send_json({"ok": False, "message": msg, "state": session.state_dict()})
                    return
                sig = session.client.set_blinded_signature(blinded_sig)
                report = session.server.submit_ballot(session.client.ballot_n, sig)
                if report.accepted:
                    session.client.submitted = True
                self._send_json({"ok": report.accepted, "message": report.reason, "state": session.state_dict()})

            else:
                self.send_error(404)


class ThreadingServer(socketserver.ThreadingMixIn, socketserver.TCPServer):
    daemon_threads = True
    allow_reuse_address = True


def run_web_server(port: int = 0) -> None:
    with ThreadingServer(("", port), VotingHTTPHandler) as httpd:
        actual_port = httpd.server_address[1]
        url = f"http://localhost:{actual_port}"
        print("=" * 65)
        print(f"  СЕРВЕР ГОЛОСОВАНИЯ ЗАПУЩЕН: {url}")
        print("  Откройте этот адрес в браузере.")
        print("  Для консольного режима запустите: python blind_voting.py --cli")
        print("  Остановить сервер: Ctrl+C")
        print("=" * 65)
        try:
            webbrowser.open(url)
        except Exception:
            pass
        try:
            httpd.serve_forever()
        except KeyboardInterrupt:
            print("\nСервер остановлен.")


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Система анонимного голосования на базе протокола слепой подписи (RSA)."
    )
    parser.add_argument(
        "--cli",
        action="store_true",
        help="Запустить интерактивный консольный режим вместо веб-сервера.",
    )
    parser.add_argument(
        "--port",
        type=int,
        default=0,
        help="Порт для веб-сервера (по умолчанию выбирается свободный).",
    )
    args = parser.parse_args()

    if args.cli:
        run_cli()
    else:
        run_web_server(port=args.port)


if __name__ == "__main__":
    main()
