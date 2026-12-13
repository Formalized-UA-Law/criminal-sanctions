#!/usr/bin/env python3
"""Extract Criminal Code sanctions whose bounds are already numbers.

The kernel is two units: a term of imprisonment (years, or months when the
text says months) and a fine in the tax-free minimum (неоподатковуваний
мінімум доходів громадян). A hryvnia value is not computed. Float is not
used. ``півтори тисячі`` is 1500/1. ``від однієї до чотирьох тисяч`` shares
the noun, so the low end is 1000. A low end that already names a hundred
or a thousand keeps its own amount.

``від A до B`` stays a range. ``не більше`` and ``до`` store only the high
end. ``понад`` stores only the low end. Life imprisonment has no fraction.
``на той самий строк`` copies the nearest earlier duration on the same
line. ``на певний строк`` is not given a number.

Other punishments are parsed so the copy has an antecedent, and listed in
``outside``. Damage measured in minimums, and amounts in subsistence
minimums, are thresholds, not fines.
"""

from __future__ import annotations

import hashlib
import json
import math
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CORPUS = ROOT.parent / "source-of-truth"
DEFAULT_SKELETON = ROOT.parent / "skeleton"

CORPUS_COMMIT = "736055ecb1cecf8a1a739a04ae59545ebcbd44fd"
SKELETON_COMMIT = "5e4ee771264b0e8c4acf450f485b7f266fd13a65"
SOURCE_SHA256 = "eb134ee0ddcfbbf2c7dc6dbfc50c2d7ab06377df36506bbe954c23a2fa3d8d61"
NREG = "2341-14"
EDITION_DATE = "2026-11-28"
EXPECTED_ARTICLES = 566

HEADING_RE = re.compile(r"^###### Стаття\s+(\d+(?:\s*-\s*\d+)*)\.?\s*(.*)$")
SECTION_RE = re.compile(r"^#{1,5}\s+\S")
PART_RE = re.compile(r"^(\d+)\\\.(?:\s|$)")
ITEM_RE = re.compile(r"^(\d+)\)(?:\s|$)")
LINK_RE = re.compile(r"\[([^\]]*)\]\([^)]*\)")

UNITS = {
    "одного": 1,
    "однієї": 1,
    "один": 1,
    "одна": 1,
    "одне": 1,
    "одну": 1,
    "двох": 2,
    "два": 2,
    "дві": 2,
    "трьох": 3,
    "три": 3,
    "чотирьох": 4,
    "чотири": 4,
    "п'яти": 5,
    "п'ять": 5,
    "шести": 6,
    "шість": 6,
    "семи": 7,
    "сім": 7,
    "восьми": 8,
    "вісім": 8,
    "дев'яти": 9,
    "дев'ять": 9,
}
TEENS = {
    "одинадцяти": 11,
    "одинадцять": 11,
    "дванадцяти": 12,
    "дванадцять": 12,
    "тринадцяти": 13,
    "тринадцять": 13,
    "чотирнадцяти": 14,
    "чотирнадцять": 14,
    "п'ятнадцяти": 15,
    "п'ятнадцять": 15,
    "шістнадцяти": 16,
    "шістнадцять": 16,
    "сімнадцяти": 17,
    "сімнадцять": 17,
    "вісімнадцяти": 18,
    "вісімнадцять": 18,
    "дев'ятнадцяти": 19,
    "дев'ятнадцять": 19,
}
TENS = {
    "десяти": 10,
    "десять": 10,
    "двадцяти": 20,
    "двадцять": 20,
    "тридцяти": 30,
    "тридцять": 30,
    "сорока": 40,
    "сорок": 40,
    "п'ятдесяти": 50,
    "п'ятидесяти": 50,
    "п'ятдесят": 50,
    "шістдесяти": 60,
    "шістдесят": 60,
    "сімдесяти": 70,
    "сімдесят": 70,
    "вісімдесяти": 80,
    "вісімдесят": 80,
    "дев'яноста": 90,
    "дев'яносто": 90,
}
HUNDREDS = {
    "ста": 100,
    "сто": 100,
    "двохсот": 200,
    "двісті": 200,
    "трьохсот": 300,
    "триста": 300,
    "чотирьохсот": 400,
    "чотириста": 400,
    "п'ятисот": 500,
    "п'ятсот": 500,
    "шестисот": 600,
    "шістсот": 600,
    "семисот": 700,
    "сімсот": 700,
    "восьмисот": 800,
    "вісімсот": 800,
    "дев'ятисот": 900,
    "дев'ятсот": 900,
}
THOUSANDS = {"тисячі", "тисяч", "тисяча", "тисячу"}
MILLIONS = {"мільйон", "мільйона", "мільйону", "мільйони", "мільйонів", "мільйоном"}
YEAR_WORDS = {"рік", "роки", "років", "року"}
MONTH_WORDS = {"місяць", "місяці", "місяців", "місяця"}
HOUR_WORDS = {"година", "години", "годин", "годину"}
DAY_WORDS = {"день", "дні", "днів", "дня"}
TIME_UNITS = YEAR_WORDS | MONTH_WORDS | HOUR_WORDS | DAY_WORDS
PERCENT_WORDS = {"відсоток", "відсотка", "відсотків", "відсотки", "pct"}
AGE_WORDS = {"віці", "віком", "віку", "вік"}
MAX_WORDS = 8

NMDG_SEQS = (
    ("неоподатковуваних", "мінімумів", "доходів", "громадян"),
    ("неоподатковуваного", "мінімуму", "доходів", "громадян"),
    ("неоподатковуваному", "мінімуму", "доходів", "громадян"),
    ("неоподатковуваний", "мінімум", "доходів", "громадян"),
    ("неоподатковуваним", "мінімумом", "доходів", "громадян"),
)
SUBS_SEQS = (
    ("прожиткових", "мінімумів"),
    ("прожиткового", "мінімуму"),
    ("прожитковий", "мінімум"),
)

ANCHORS = [
    ("life", ("довічним", "позбавленням", "волі")),
    ("life", ("довічного", "позбавлення", "волі")),
    ("life", ("довічне", "позбавлення", "волі")),
    ("life", ("довічна", "позбавлення", "волі")),
    ("imprisonment", ("позбавленням", "волі")),
    ("imprisonment", ("позбавлення", "волі")),
    ("imprisonment", ("позбавленні", "волі")),
    ("imprisonment", ("позбавленню", "волі")),
    ("rights", ("позбавленням", "права")),
    ("rights", ("позбавлення", "права")),
    ("rights", ("позбавленні", "права")),
    ("restriction", ("обмеженням", "волі")),
    ("restriction", ("обмеження", "волі")),
    ("restriction", ("обмеженні", "волі")),
    ("correctional", ("виправними", "роботами")),
    ("correctional", ("виправні", "роботи")),
    ("correctional", ("виправних", "робіт")),
    ("community", ("громадськими", "роботами")),
    ("community", ("громадські", "роботи")),
    ("community", ("громадських", "робіт")),
    ("disciplinary", ("дисциплінарному", "батальйоні")),
    ("disciplinary", ("дисциплінарного", "батальйону")),
    ("disciplinary", ("дисциплінарним", "батальйоном")),
    ("service", ("службовим", "обмеженням")),
    ("service", ("службове", "обмеження")),
    ("service", ("службового", "обмеження")),
    ("probation", ("пробаційним", "наглядом")),
    ("probation", ("пробаційний", "нагляд")),
    ("probation", ("пробаційного", "нагляду")),
    ("arrest", ("арештом",)),
    ("arrest", ("арешт",)),
]
ANCHORS.sort(key=lambda item: len(item[1]), reverse=True)

KERNEL_MEASURES = {"imprisonment"}
OUTSIDE_MEASURES = {
    "rights",
    "restriction",
    "correctional",
    "community",
    "disciplinary",
    "service",
    "probation",
    "arrest",
    "payment",
    "deduction",
}


class ParseError(ValueError):
    pass


def parse_key(raw: str) -> tuple[int, ...]:
    parts = tuple(int(piece) for piece in re.split(r"\s*-\s*", raw) if piece)
    if not parts or len(parts) > 3 or any(part <= 0 for part in parts):
        raise ParseError(f"article key: {raw}")
    return parts


def code_of(key: tuple[int, ...]) -> int:
    a = key[0]
    b = key[1] if len(key) > 1 else 0
    c = key[2] if len(key) > 2 else 0
    if b >= 100 or c >= 100:
        raise ParseError(f"article key does not fit the code: {key}")
    return a * 10000 + b * 100 + c


def article_label(key: tuple[int, ...]) -> str:
    return "-".join(str(part) for part in key)


def soften(line: str) -> str:
    text = (
        line.replace("\u2019", "'")
        .replace("\u2018", "'")
        .replace("\u02bc", "'")
        .replace("`", "'")
    )
    text = LINK_RE.sub(r"\1", text)
    text = re.sub(r"<[^>]+>", " ", text)
    text = text.replace("\\", "")
    text = text.replace("%", "pct")
    text = text.lower()
    text = re.sub(r"[^0-9a-zа-яіїєґ',\s]", " ", text)
    text = re.sub(r"(?<!\d),|,(?!\d)", " ", text)
    return re.sub(r"\s+", " ", text).strip()


def reduced(num: int, den: int) -> tuple[int, int]:
    if den <= 0 or num <= 0:
        return (0, 0)
    divisor = math.gcd(num, den)
    return (num // divisor, den // divisor)


def parse_small(tokens: list[str]) -> int | None:
    if not tokens:
        return 0
    total = 0
    if tokens[0] in HUNDREDS:
        total += HUNDREDS[tokens[0]]
        tokens = tokens[1:]
    if not tokens:
        return total
    if len(tokens) > 2:
        return None
    if len(tokens) == 1:
        word = tokens[0]
        for table in (TEENS, TENS, UNITS):
            if word in table:
                return total + table[word]
        return None
    if tokens[0] in TENS and tokens[1] in UNITS:
        return total + TENS[tokens[0]] + UNITS[tokens[1]]
    return None


def parse_integer(tokens: list[str]) -> int | None:
    millions = [index for index, token in enumerate(tokens) if token in MILLIONS]
    if len(millions) > 1:
        return None
    if len(millions) == 1:
        index = millions[0]
        head, tail = tokens[:index], tokens[index + 1 :]
        if head:
            multiplier = parse_small(head)
            if multiplier is None or multiplier <= 0:
                return None
        else:
            multiplier = 1
        if tail:
            rest = parse_integer(tail)
            if rest is None:
                return None
        else:
            rest = 0
        return multiplier * 1_000_000 + rest
    thousands = [index for index, token in enumerate(tokens) if token in THOUSANDS]
    if len(thousands) > 1:
        return None
    if len(thousands) == 1:
        index = thousands[0]
        head, tail = tokens[:index], tokens[index + 1 :]
        if head:
            multiplier = parse_small(head)
            if multiplier is None or multiplier <= 0:
                return None
        else:
            multiplier = 1
        if tail:
            rest = parse_small(tail)
            if rest is None:
                return None
        else:
            rest = 0
        return multiplier * 1000 + rest
    if not tokens:
        return None
    return parse_small(tokens)


def parse_number(tokens: list[str]) -> tuple[int, int] | None:
    if not tokens:
        return None
    if tokens[0] in {"півтори", "півтора"}:
        if len(tokens) == 1:
            return (3, 2)
        if len(tokens) == 2 and tokens[1] in THOUSANDS:
            return (1500, 1)
        return None
    if len(tokens) == 1:
        decimal = re.fullmatch(r"(\d+),(\d+)", tokens[0])
        if decimal:
            whole, fraction = decimal.group(1), decimal.group(2)
            den = 10 ** len(fraction)
            num = int(whole) * den + int(fraction)
            frac = reduced(num, den)
            return frac if frac[0] > 0 else None
        if re.fullmatch(r"\d+", tokens[0]):
            value = int(tokens[0])
            return (value, 1) if value > 0 else None
    core = tokens
    half = False
    if len(tokens) >= 3 and tokens[-2] == "з" and tokens[-1] == "половиною":
        half = True
        core = tokens[:-2]
        if not core:
            return None
    if any(re.search(r"\d", token) for token in core):
        return None
    value = parse_integer(core)
    if value is None or value <= 0:
        return None
    if half:
        return reduced(value * 2 + 1, 2)
    return (value, 1)


def is_stop(token: str) -> bool:
    return (
        token in TIME_UNITS
        or token in PERCENT_WORDS
        or token in {"до", "від", "на", "строк", "або", "і", "ніж", "як", "за", "чи", "але"}
        or token.startswith("неоподатков")
        or token.startswith("прожитков")
        or token.startswith("мінімум")
        or token.startswith("відсот")
    )


def read_number(tokens: list[str], start: int) -> tuple[tuple[int, int], int, str] | None:
    best: tuple[tuple[int, int], int, str] | None = None
    limit = min(MAX_WORDS, len(tokens) - start)
    for length in range(1, limit + 1):
        chunk = tokens[start : start + length]
        if any(is_stop(token) for token in chunk):
            break
        frac = parse_number(chunk)
        if frac is not None:
            best = (frac, start + length, " ".join(chunk))
    return best


def longest_number_suffix(tokens: list[str]) -> tuple[int, tuple[int, int], str] | None:
    limit = min(MAX_WORDS, len(tokens))
    for length in range(limit, 0, -1):
        start = len(tokens) - length
        if any(is_stop(token) for token in tokens[start:]):
            continue
        frac = parse_number(tokens[start:])
        if frac is not None:
            return start, frac, " ".join(tokens[start:])
    return None


def unit_of(token: str) -> str | None:
    if token in YEAR_WORDS:
        return "year"
    if token in MONTH_WORDS:
        return "month"
    if token in HOUR_WORDS:
        return "hour"
    if token in DAY_WORDS:
        return "day"
    return None


def read_unit(tokens: list[str], index: int) -> tuple[str | None, int]:
    if index < len(tokens):
        unit = unit_of(tokens[index])
        if unit is not None:
            return unit, index + 1
    return None, index


def share_thousands(
    low: tuple[int, int],
    low_phrase: str,
    high: tuple[int, int],
    high_phrase: str,
) -> tuple[int, int]:
    """``від однієї до чотирьох тисяч`` is 1000..4000. The noun is written once.

    A low end that already says ``ста``, ``п'ятисот`` or ``тисячі`` keeps its
    own amount. Sharing applies only when the scaled low end still does not
    exceed the high end.
    """
    low_tokens = low_phrase.split()
    high_tokens = high_phrase.split()
    if any(token in THOUSANDS or token in MILLIONS for token in low_tokens):
        return low
    if not any(token in THOUSANDS or token in MILLIONS for token in high_tokens):
        return low
    if any(token in HUNDREDS for token in low_tokens):
        return low
    if low[1] != 1 or high[1] != 1:
        raise ParseError(f"shared thousand on a fraction: {low_phrase} / {high_phrase}")
    scaled = (low[0] * 1000, 1)
    if not frac_le(scaled, high):
        return low
    return scaled


def frac_le(left: tuple[int, int], right: tuple[int, int]) -> bool:
    return left[0] * right[1] <= right[0] * left[1]


def term_le(left: tuple[int, int, str], right: tuple[int, int, str]) -> bool:
    scale = {"year": 12, "month": 1}
    return left[0] * scale[left[2]] * right[1] <= right[0] * scale[right[2]] * left[1]


def find_seq(tokens: list[str], seqs: tuple[tuple[str, ...], ...]) -> list[tuple[int, int]]:
    found = []
    index = 0
    while index < len(tokens):
        matched = None
        for seq in seqs:
            if tuple(tokens[index : index + len(seq)]) == seq:
                matched = (index, index + len(seq))
                break
        if matched:
            found.append(matched)
            index = matched[1]
        else:
            index += 1
    return found


def times_minimum(tokens: list[str]) -> tuple[tuple[int, int], str] | None:
    """``у двадцять і більше разів`` and ``у двадцять разів і більше`` are at least 20."""
    times = {"разів", "раза", "рази"}
    for index in range(len(tokens) - 1):
        number_at = None
        if (
            tokens[index] in {"і", "або"}
            and index + 2 < len(tokens)
            and tokens[index + 1] == "більше"
            and tokens[index + 2] in times
        ):
            number_at = index
        elif tokens[index] in times and tokens[index + 1 : index + 3] == ["і", "більше"]:
            number_at = index
        elif tokens[index] in times and tokens[index + 1 : index + 3] == ["або", "більше"]:
            number_at = index
        elif tokens[index] in times and index + 1 < len(tokens) and tokens[index + 1].startswith("перевищ"):
            number_at = index
        if number_at is None:
            continue
        found = longest_number_suffix(tokens[:number_at])
        if found is None:
            continue
        start, frac, phrase = found
        if start + len(phrase.split()) == number_at:
            return frac, phrase
    return None


def amount_kind(tokens: list[str], start: int) -> str:
    previous = tokens[start - 1] if start else ""
    window = tokens[max(0, start - 5) : start]
    if previous == "до" or (previous == "більше" and "не" in window):
        return "maximum"
    if previous in {"понад", "більше", "більшим", "більший"}:
        return "minimum"
    if any(token.startswith("перевищ") for token in tokens):
        return "minimum"
    if "понад" in window and "до" not in window:
        return "minimum"
    if ("більше" in window or "більшим" in window or "більший" in window) and not (
        "не" in window and window.index("не") < max(window.index(word) for word in window if word.startswith("більш"))
    ):
        return "minimum"
    return "fixed"


def parse_amount_tokens(tokens: list[str], share: bool) -> dict:
    times = times_minimum(tokens)
    if times is not None:
        frac, phrase = times
        return {"kind": "minimum", "low": frac, "lowPhrase": phrase}
    found = longest_number_suffix(tokens)
    if found is None:
        raise ParseError(f"no amount: {' '.join(tokens[-18:])}")
    start, high, high_phrase = found
    previous = tokens[start - 1] if start else ""
    if previous == "до":
        left = tokens[: start - 1]
        low_found = longest_number_suffix(left)
        if low_found is not None and low_found[0] > 0 and left[low_found[0] - 1] == "від":
            _low_start, low, low_phrase = low_found
            if share:
                low = share_thousands(low, low_phrase, high, high_phrase)
            return {
                "kind": "range",
                "low": low,
                "high": high,
                "lowPhrase": low_phrase,
                "highPhrase": high_phrase,
            }
        return {"kind": "maximum", "high": high, "highPhrase": high_phrase}
    kind = amount_kind(tokens, start)
    if kind == "minimum":
        return {"kind": "minimum", "low": high, "lowPhrase": high_phrase}
    if kind == "maximum":
        return {"kind": "maximum", "high": high, "highPhrase": high_phrase}
    if previous == "від":
        raise ParseError(f"від without до: {' '.join(tokens[-18:])}")
    return {"kind": "fixed", "high": high, "highPhrase": high_phrase}


def cross_range(before: list[str], between: list[str]) -> dict | None:
    if not between or between[0] != "до":
        return None
    high = parse_number(between[1:])
    if high is None or "від" not in before:
        return None
    vid = len(before) - 1 - before[::-1].index("від")
    low_tokens = before[vid + 1 :]
    low = parse_number(low_tokens)
    if low is None:
        return None
    return {
        "kind": "range",
        "low": low,
        "high": high,
        "lowPhrase": " ".join(low_tokens),
        "highPhrase": " ".join(between[1:]),
    }


def negated_imprisonment(tokens: list[str], start: int) -> bool:
    window = tokens[max(0, start - 4) : start]
    if window and window[-1] == "без":
        return True
    if len(window) >= 3 and window[-3] == "не" and window[-2].startswith("пов'язан") and window[-1] == "з":
        return True
    return False


def find_anchors(tokens: list[str]) -> list[tuple[str, int, int]]:
    found = []
    index = 0
    while index < len(tokens):
        matched = None
        for name, seq in ANCHORS:
            if tuple(tokens[index : index + len(seq)]) == seq:
                matched = (name, index, index + len(seq))
                break
        if matched is None:
            index += 1
            continue
        name, start, end = matched
        if name == "imprisonment" and negated_imprisonment(tokens, start):
            index = end
            continue
        found.append(matched)
        index = end
    return found


def skip_fillers(tokens: list[str], index: int) -> int:
    if index < len(tokens) and tokens[index] in {"ніж", "як", "на"}:
        return index + 1
    return index


def parse_tail(tokens: list[str], index: int) -> tuple[dict, int] | None:
    if index >= len(tokens):
        return None
    if tokens[index : index + 2] in (["не", "більше"], ["не", "більш"]):
        cursor = skip_fillers(tokens, index + 2)
        return finish_one(tokens, cursor, "maximum")
    if tokens[index] in {"понад", "більше", "більшим", "більший"}:
        cursor = skip_fillers(tokens, index + 1)
        return finish_one(tokens, cursor, "minimum")
    if tokens[index] == "до":
        return finish_one(tokens, index + 1, "maximum")
    if tokens[index] == "від":
        return finish_range(tokens, index + 1)
    return finish_one(tokens, index, "fixed")


def finish_one(tokens: list[str], index: int, kind: str) -> tuple[dict, int] | None:
    found = read_number(tokens, index)
    if found is None:
        return None
    frac, cursor, phrase = found
    unit, cursor = read_unit(tokens, cursor)
    if unit is None:
        return None
    if kind == "minimum":
        record = {"kind": "minimum", "low": frac, "lowPhrase": phrase, "unit": unit}
    elif kind == "maximum":
        record = {"kind": "maximum", "high": frac, "highPhrase": phrase, "unit": unit}
    else:
        record = {
            "kind": "fixed",
            "low": frac,
            "high": frac,
            "lowPhrase": phrase,
            "highPhrase": phrase,
            "unit": unit,
        }
    return record, cursor


def finish_range(tokens: list[str], index: int) -> tuple[dict, int] | None:
    low_found = read_number(tokens, index)
    if low_found is None:
        return None
    low, cursor, low_phrase = low_found
    unit1, cursor = read_unit(tokens, cursor)
    if cursor >= len(tokens) or tokens[cursor] != "до":
        return None
    high_found = read_number(tokens, cursor + 1)
    if high_found is None:
        return None
    high, cursor, high_phrase = high_found
    unit2, cursor = read_unit(tokens, cursor)
    if unit2 is None:
        return None
    if unit1 is None:
        unit1 = unit2
    return (
        {
            "kind": "range",
            "low": low,
            "high": high,
            "lowPhrase": low_phrase,
            "highPhrase": high_phrase,
            "unit": unit2,
            "lowUnit": unit1,
            "highUnit": unit2,
        },
        cursor,
    )


def try_duration(tokens: list[str], index: int, allow_bare: bool) -> tuple[dict, int] | None:
    if index >= len(tokens):
        return None
    if index > 0 and tokens[index - 1] in AGE_WORDS:
        return None
    if tokens[index : index + 4] in (
        ["на", "той", "самий", "строк"],
        ["на", "той", "же", "строк"],
    ):
        return {"kind": "same"}, index + 4
    if tokens[index : index + 3] == ["на", "певний", "строк"]:
        return {"kind": "unspecified"}, index + 3
    if tokens[index : index + 3] in (
        ["не", "повинен", "перевищувати"],
        ["не", "може", "перевищувати"],
        ["не", "повинна", "перевищувати"],
    ):
        # The cap is the next number. "може бути більшим" is a different phrase
        # and must not become a floor.
        return finish_one(tokens, index + 3, "maximum")
    cursor = index
    prefixed = False
    if tokens[index : index + 2] == ["строком", "на"]:
        cursor = index + 2
        prefixed = True
    elif tokens[index : index + 2] == ["на", "строк"]:
        cursor = index + 2
        prefixed = True
    elif allow_bare and tokens[index] in {"від", "до", "понад", "не", "більше"}:
        prefixed = True
    if not prefixed:
        return None
    return parse_tail(tokens, cursor)


def durations_in(tokens: list[str], start: int, end: int, bare_at: int | None) -> list[tuple[int, dict]]:
    found = []
    index = start
    while index < end:
        allow_bare = bare_at is not None and index == bare_at
        parsed = try_duration(tokens, index, allow_bare)
        if parsed is None or parsed[1] <= index or parsed[1] > end:
            index += 1
            continue
        record, nxt = parsed
        found.append((index, record))
        index = nxt
    return found


def duration_ending_at(tokens: list[str], start: int, end: int) -> tuple[int, dict] | None:
    if end <= start or unit_of(tokens[end - 1]) is None:
        return None
    for index in range(start, end):
        parsed = try_duration(tokens, index, True)
        if parsed is not None and parsed[1] == end:
            return (index, parsed[0])
    return None


def find_rates(tokens: list[str]) -> list[tuple[int, int, dict]]:
    found = []
    index = 0
    while index < len(tokens) - 1:
        if tokens[index : index + 2] != ["із", "розрахунку"]:
            index += 1
            continue
        parsed = parse_rate_at(tokens, index + 2)
        if parsed is None:
            raise ParseError(f"unparsed rate: {' '.join(tokens[index : index + 16])}")
        record, end = parsed
        found.append((index, end, record))
        index = end
    return found


def consume_nmdg(tokens: list[str], start: int) -> int:
    for seq_start, seq_end in find_seq(tokens[start:], NMDG_SEQS):
        return start + seq_end
    raise ParseError(f"rate has no tax-free minimum: {' '.join(tokens[start : start + 16])}")


def parse_rate_at(tokens: list[str], start: int) -> tuple[dict, int] | None:
    if start + 1 >= len(tokens):
        return None
    if tokens[start] in {"одна", "один"} and tokens[start + 1].startswith("годин"):
        end = consume_nmdg(tokens, start)
        return (
            {"basis": "hour", "basisCount": 1, "amount": (1, 1), "amountPhrase": "один"},
            end,
        )
    if tokens[start] == "один" and tokens[start + 1] in {"місяць", "місяця"}:
        return rate_after_za(tokens, start, "month")
    if tokens[start] == "один" and tokens[start + 1] in {"день", "дня"}:
        return rate_after_za(tokens, start, "day")
    found = read_number(tokens, start)
    if found is None:
        return None
    amount, _cursor, phrase = found
    for index in range(start, min(len(tokens), start + 24)):
        if tokens[index : index + 3] == ["за", "один", "місяць"]:
            return (
                {
                    "basis": "month",
                    "basisCount": 1,
                    "amount": amount,
                    "amountPhrase": phrase,
                },
                index + 3,
            )
    return None


def rate_after_za(tokens: list[str], start: int, basis: str) -> tuple[dict, int] | None:
    window = tokens[start : start + 24]
    if "за" not in window:
        return None
    za = start + window.index("за")
    found = read_number(tokens, za + 1)
    if found is None:
        return None
    amount, _cursor, phrase = found
    end = consume_nmdg(tokens, za + 1)
    return (
        {"basis": basis, "basisCount": 1, "amount": amount, "amountPhrase": phrase},
        end,
    )


def blank_spans(tokens: list[str], spans: list[tuple[int, int]]) -> list[str]:
    out = list(tokens)
    for start, end in spans:
        for index in range(start, end):
            out[index] = "ratepad"
    return out


def nmdg_records(tokens: list[str]) -> list[tuple[int, dict]]:
    if any(token.startswith("неоподатков") for token in tokens):
        covered = {index for start, end in find_seq(tokens, NMDG_SEQS) for index in range(start, end)}
        for index, token in enumerate(tokens):
            if token.startswith("неоподатков") and index not in covered:
                raise ParseError(f"unknown unit spelling: {' '.join(tokens[index : index + 6])}")
    matches = find_seq(tokens, NMDG_SEQS)
    found = []
    cursor = 0
    index = 0
    while index < len(matches):
        start, end = matches[index]
        if index + 1 < len(matches):
            nxt, nxt_end = matches[index + 1]
            between = tokens[end:nxt]
            crossed = cross_range(tokens[cursor:start], between)
            if crossed is not None:
                found.append((start, crossed))
                cursor = nxt_end
                index += 2
                continue
        segment = tokens[cursor:start]
        if not segment or longest_number_suffix(segment) is None and times_minimum(segment) is None:
            if any(token in {"раз", "раза", "рази", "разів"} for token in segment):
                raise ParseError(f"unparsed multiplier: {' '.join(segment[-16:])}")
            cursor = end
            index += 1
            continue
        found.append((start, parse_amount_tokens(segment, share=True)))
        cursor = end
        index += 1
    return found


def subs_records(tokens: list[str]) -> list[tuple[int, dict]]:
    matches = find_seq(tokens, SUBS_SEQS)
    found = []
    cursor = 0
    index = 0
    while index < len(matches):
        start, end = matches[index]
        if index + 1 < len(matches):
            nxt, nxt_end = matches[index + 1]
            crossed = cross_range(tokens[cursor:start], tokens[end:nxt])
            if crossed is not None:
                found.append((start, crossed))
                cursor = nxt_end
                index += 2
                continue
        segment = tokens[cursor:start]
        if longest_number_suffix(segment) is None and times_minimum(segment) is None:
            cursor = end
            index += 1
            continue
        found.append((start, parse_amount_tokens(segment, share=True)))
        cursor = end
        index += 1
    if any(token.startswith("прожитков") for token in tokens) and not matches:
        raise ParseError(f"unknown subsistence spelling: {' '.join(tokens)}")
    return found


def percent_records(tokens: list[str]) -> list[tuple[int, dict]]:
    found = []
    for index, token in enumerate(tokens):
        if token not in PERCENT_WORDS:
            continue
        segment = tokens[max(0, index - 10) : index]
        if longest_number_suffix(segment) is None:
            raise ParseError(f"unparsed percent: {' '.join(segment)}")
        found.append((index, parse_amount_tokens(segment, share=False)))
    return found


def payment_records(tokens: list[str], enabled: bool) -> list[tuple[int, dict]]:
    if not enabled:
        return []
    found = []
    index = 0
    while index < len(tokens):
        if tokens[index : index + 2] == ["строком", "до"] or (
            tokens[index] == "до" and (index == 0 or tokens[index - 1] in {"строком", ":"})
        ):
            parsed = parse_tail(tokens, index if tokens[index] == "до" else index + 1)
            if parsed is not None and parsed[0].get("unit") in {"year", "month"}:
                found.append((index, parsed[0]))
                index = parsed[1]
                continue
        index += 1
    return found


def has_stem(tokens: list[str], stem: str) -> bool:
    return any(token.startswith(stem) for token in tokens)


def role_of(code: int, tokens: list[str]) -> str:
    if code == 120000:
        return "threshold"
    if "карається" in tokens or "караються" in tokens:
        return "sanction"
    return "rule"


def base_record(article: dict, line_no: int, role: str, pos: int) -> dict:
    return {
        "article": article["article"],
        "key": list(article["key"]),
        "code": article["code"],
        "headingOrdinal": article["headingOrdinal"],
        "part": article["part"],
        "line": line_no,
        "role": role,
        "excluded": article["excluded"],
        "pos": pos,
        "sameTerm": False,
    }


def attach_amount(record: dict, amount: dict, default_unit: str | None = None) -> dict:
    kind = amount["kind"]
    record["kind"] = kind
    if kind == "range":
        low_unit = amount.get("lowUnit", default_unit)
        high_unit = amount.get("highUnit", default_unit)
        record["low"] = (*amount["low"], low_unit) if low_unit else amount["low"]
        record["high"] = (*amount["high"], high_unit) if high_unit else amount["high"]
        record["lowPhrase"] = amount["lowPhrase"]
        record["highPhrase"] = amount["highPhrase"]
        record["unit"] = high_unit or default_unit
        record["lowUnit"] = low_unit or default_unit
        record["highUnit"] = high_unit or default_unit
    elif kind == "minimum":
        unit = amount.get("unit", default_unit)
        record["low"] = (*amount["low"], unit) if unit else amount["low"]
        record["lowPhrase"] = amount["lowPhrase"]
        record["unit"] = unit
    elif kind == "maximum":
        unit = amount.get("unit", default_unit)
        record["high"] = (*amount["high"], unit) if unit else amount["high"]
        record["highPhrase"] = amount["highPhrase"]
        record["unit"] = unit
    elif kind == "fixed":
        unit = amount.get("unit", default_unit)
        frac = amount["high"]
        record["low"] = (*frac, unit) if unit else frac
        record["high"] = (*frac, unit) if unit else frac
        record["lowPhrase"] = amount.get("lowPhrase", amount["highPhrase"])
        record["highPhrase"] = amount["highPhrase"]
        record["unit"] = unit
    else:
        record["kind"] = kind
    return record


def parse_line(
    tokens: list[str],
    article: dict,
    line_no: int,
    fine_context: bool,
    payment_context: bool,
) -> list[dict]:
    role = role_of(article["code"], tokens)
    records: list[dict] = []
    rates = find_rates(tokens)
    for start, end, rate in rates:
        record = base_record(article, line_no, role, start)
        record.update(
            {
                "list": "rate",
                "kind": "rate",
                "basis": rate["basis"],
                "basisCount": rate["basisCount"],
                "amount": rate["amount"],
                "amountPhrase": rate["amountPhrase"],
            }
        )
        records.append(record)
    blanked = blank_spans(tokens, [(start, end) for start, end, _rate in rates])
    as_fine = fine_context or has_stem(tokens, "штраф")
    for pos, amount in nmdg_records(blanked):
        record = base_record(article, line_no, role, pos)
        if as_fine:
            record["list"] = "fine"
            attach_amount(record, amount)
            record["unit"] = "nmdg"
        else:
            record["list"] = "threshold"
            attach_amount(record, amount)
            record["unit"] = "nmdg"
        records.append(record)
    for pos, amount in subs_records(tokens):
        record = base_record(article, line_no, "threshold", pos)
        record["list"] = "threshold"
        attach_amount(record, amount)
        record["unit"] = "subsistence"
        records.append(record)
    for pos, amount in percent_records(tokens):
        record = base_record(article, line_no, role, pos)
        record["list"] = "outside"
        record["measure"] = "deduction"
        attach_amount(record, amount, "percent")
        records.append(record)
    anchors = find_anchors(tokens)
    time_records = []
    for anchor_index, (name, start, end) in enumerate(anchors):
        region_end = anchors[anchor_index + 1][1] if anchor_index + 1 < len(anchors) else len(tokens)
        region_start = anchors[anchor_index - 1][2] if anchor_index else 0
        if name == "life":
            record = base_record(article, line_no, role, start)
            record.update({"list": "life", "kind": "life", "measure": "life"})
            records.append(record)
            continue
        after = durations_in(tokens, end, region_end, bare_at=end)
        chosen = after
        if not chosen:
            before = duration_ending_at(tokens, region_start, start)
            if before is not None:
                chosen = [before]
        if not chosen:
            if role == "sanction" and name == "imprisonment":
                raise ParseError("sanction names imprisonment without a term")
            continue
        for pos, duration in chosen:
            record = base_record(article, line_no, role, pos)
            record["measure"] = name
            record["anchor"] = start
            if duration["kind"] in {"same", "unspecified"}:
                record["kind"] = duration["kind"]
                record["list"] = "imprisonment" if name == "imprisonment" else "outside"
            else:
                if name == "imprisonment" and duration.get("unit") not in {"year", "month"}:
                    raise ParseError(f"imprisonment unit {duration.get('unit')}")
                if name == "imprisonment" and duration["kind"] == "range":
                    units = {duration.get("lowUnit"), duration.get("highUnit")}
                    if not units <= {"year", "month"}:
                        raise ParseError(f"imprisonment range unit {units}")
                attach_amount(record, duration)
                record["list"] = "imprisonment" if name == "imprisonment" else "outside"
            time_records.append(record)
    records.extend(resolve_same_term(time_records))
    if payment_context or has_stem(tokens, "розстроч"):
        occupied = {record["pos"] for record in records}
        for pos, amount in payment_records(tokens, True):
            if pos in occupied:
                continue
            record = base_record(article, line_no, "rule", pos)
            record["list"] = "outside"
            record["measure"] = "payment"
            attach_amount(record, amount)
            records.append(record)
    if has_stem(tokens, "штраф") and "неоподатков" not in " ".join(tokens) and any(
        token.startswith("двократ") or token.startswith("кратн") for token in tokens
    ):
        record = base_record(article, line_no, role, 0)
        record.update({"list": "outside", "measure": "multiple", "kind": "multiple", "multiplier": 2})
        records.append(record)
    return records


def snapshot(record: dict) -> dict:
    shot = {"measure": record.get("measure"), "kind": record["kind"]}
    if record["kind"] == "range":
        shot["low"] = pair_of(record["low"])
        shot["high"] = pair_of(record["high"])
        shot["lowUnit"] = record.get("lowUnit")
        shot["highUnit"] = record.get("highUnit")
    elif record["kind"] == "minimum":
        shot["low"] = pair_of(record["low"])
        shot["unit"] = record.get("unit")
    elif record["kind"] in {"maximum", "fixed"}:
        shot["high"] = pair_of(record["high"])
        shot["unit"] = record.get("unit")
        if record["kind"] == "fixed":
            shot["low"] = pair_of(record["low"])
    return shot


def resolve_same_term(records: list[dict]) -> list[dict]:
    resolved = []
    last = None
    for record in sorted(records, key=lambda item: item["pos"]):
        if record["kind"] == "same":
            if last is None or last["kind"] in {"same", "unspecified", "life"}:
                raise ParseError("той самий строк has no earlier duration on the line")
            copied = dict(record)
            for field in (
                "kind",
                "low",
                "high",
                "lowPhrase",
                "highPhrase",
                "unit",
                "lowUnit",
                "highUnit",
            ):
                if field in last:
                    copied[field] = last[field]
            copied["sameTerm"] = True
            copied["antecedent"] = snapshot(last)
            resolved.append(copied)
            last = copied
            continue
        resolved.append(record)
        if record["kind"] != "unspecified":
            last = record
    return resolved


def pair_of(value: tuple) -> tuple[int, int]:
    return (value[0], value[1])


def frac_dict(frac: tuple[int, int]) -> dict[str, int]:
    num, den = frac
    if den <= 0 or num <= 0 or math.gcd(num, den) != 1:
        raise ParseError(f"fraction is not a positive reduced rational: {frac}")
    return {"num": num, "den": den}


def term_dict(value: tuple) -> dict:
    num, den, unit = value
    if unit not in {"year", "month"}:
        raise ParseError(f"term unit {unit}")
    return {**frac_dict((num, den)), "unit": unit}


def export_record(record: dict) -> dict:
    out = {
        "article": record["article"],
        "key": record["key"],
        "code": record["code"],
        "headingOrdinal": record["headingOrdinal"],
        "part": record["part"],
        "index": record["index"],
        "line": record["line"],
        "kind": record["kind"],
        "role": record["role"],
        "excluded": record["excluded"],
    }
    if record["list"] == "life":
        return out
    if record["list"] == "rate":
        out["basis"] = record["basis"]
        out["basisCount"] = record["basisCount"]
        out["amount"] = frac_dict(record["amount"])
        out["amountPhrase"] = record["amountPhrase"]
        return out
    if record["list"] == "outside":
        out["measure"] = record["measure"]
    if record.get("sameTerm"):
        out["sameTerm"] = True
        out["antecedent"] = export_antecedent(record["antecedent"])
    kind = record["kind"]
    if kind in {"range", "fixed"}:
        if record["list"] == "imprisonment":
            out["low"] = term_dict(record["low"])
            out["high"] = term_dict(record["high"])
        elif record["list"] == "fine" or record.get("unit") in {"nmdg", "subsistence"} or record["list"] == "threshold":
            out["low"] = frac_dict(pair_of(record["low"]))
            out["high"] = frac_dict(pair_of(record["high"]))
        else:
            out["low"] = {"num": record["low"][0], "den": record["low"][1], "unit": record["low"][2]}
            out["high"] = {"num": record["high"][0], "den": record["high"][1], "unit": record["high"][2]}
        out["lowPhrase"] = record["lowPhrase"]
        out["highPhrase"] = record["highPhrase"]
    elif kind == "minimum":
        if record["list"] == "imprisonment":
            out["low"] = term_dict(record["low"])
        elif record["list"] in {"fine", "threshold"}:
            out["low"] = frac_dict(pair_of(record["low"]))
        else:
            out["low"] = {"num": record["low"][0], "den": record["low"][1], "unit": record["low"][2]}
        out["lowPhrase"] = record["lowPhrase"]
    elif kind == "maximum":
        if record["list"] == "imprisonment":
            out["high"] = term_dict(record["high"])
        elif record["list"] in {"fine", "threshold"}:
            out["high"] = frac_dict(pair_of(record["high"]))
        else:
            out["high"] = {"num": record["high"][0], "den": record["high"][1], "unit": record["high"][2]}
        out["highPhrase"] = record["highPhrase"]
    elif kind == "unspecified":
        pass
    elif kind == "multiple":
        out["multiplier"] = record["multiplier"]
    else:
        raise ParseError(f"cannot export {kind}")
    if record["list"] in {"fine", "threshold"}:
        out["unit"] = record["unit"]
    if record["list"] == "imprisonment" and kind == "range":
        out["unit"] = record["highUnit"]
    elif record["list"] == "imprisonment" and kind in {"maximum", "minimum", "fixed"}:
        out["unit"] = record["unit"]
    return out


def export_antecedent(shot: dict) -> dict:
    out = {"measure": shot["measure"], "kind": shot["kind"]}
    for field in ("low", "high"):
        if field in shot:
            num, den = shot[field]
            out[field] = {"num": num, "den": den}
    if "lowUnit" in shot:
        out["lowUnit"] = shot["lowUnit"]
        out["highUnit"] = shot["highUnit"]
    elif "unit" in shot:
        out["unit"] = shot["unit"]
    return out


def walk(lines: list[str]) -> dict:
    buckets = {name: [] for name in ("imprisonment", "fine", "life", "rate", "outside", "threshold")}
    article: dict | None = None
    seen: dict[tuple[int, ...], int] = defaultdict(int)
    headings = 0
    pending_fine = False
    pending_payment = False
    for line_no, line in enumerate(lines, 1):
        if line.lstrip().startswith(">"):
            continue
        heading = HEADING_RE.match(line)
        if heading:
            key = parse_key(heading.group(1))
            headings += 1
            seen[key] += 1
            article = {
                "article": article_label(key),
                "key": key,
                "code": code_of(key),
                "headingOrdinal": seen[key],
                "part": None,
                "excluded": "виключено" in heading.group(2).lower(),
            }
            pending_fine = False
            pending_payment = False
            continue
        if SECTION_RE.match(line):
            article = None
            pending_fine = False
            pending_payment = False
            continue
        if article is None:
            continue
        is_part = PART_RE.match(line) is not None
        is_item = ITEM_RE.match(line) is not None
        if is_part:
            article["part"] = int(PART_RE.match(line).group(1))
        soft = soften(line)
        if not soft:
            continue
        tokens = soft.split()
        fine_context = pending_fine and not is_part
        payment_context = pending_payment and not is_part
        try:
            parsed = parse_line(
                tokens,
                article,
                line_no,
                fine_context,
                payment_context or has_stem(tokens, "розстроч"),
            )
        except ParseError as exc:
            raise ParseError(f"line {line_no} article {article['article']}: {exc}") from exc
        for record in parsed:
            buckets[record["list"]].append(record)
        if has_stem(tokens, "штраф") and ("таких межах" in soft or "таких розмірах" in soft):
            pending_fine = True
        elif is_item or (pending_fine and soft.startswith("за ")):
            pending_fine = True
        else:
            pending_fine = False
        if has_stem(tokens, "розстроч") and soft.endswith("строком"):
            pending_payment = True
        elif is_item or soft.startswith("до "):
            pending_payment = pending_payment
        else:
            pending_payment = False
        if is_part and not has_stem(tokens, "розстроч") and "таких межах" not in soft and "таких розмірах" not in soft:
            pending_fine = False
            pending_payment = False
    if headings != EXPECTED_ARTICLES:
        raise ParseError(f"heading count {headings} != {EXPECTED_ARTICLES}")
    assign_indexes(buckets)
    return {"buckets": buckets, "headings": headings}


def assign_indexes(buckets: dict[str, list[dict]]) -> None:
    grouped: dict[tuple[str, int, int], list[dict]] = defaultdict(list)
    for name, records in buckets.items():
        for record in records:
            grouped[(name, record["code"], record["headingOrdinal"])].append(record)
    for records in grouped.values():
        records.sort(key=lambda item: (item["line"], item["pos"]))
        for index, record in enumerate(records, 1):
            record["index"] = index


def git_head(path: Path) -> str:
    result = subprocess.run(
        ["git", "-C", str(path), "rev-parse", "HEAD"],
        check=True,
        capture_output=True,
        text=True,
    )
    return result.stdout.strip()


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def skeleton_groups(skeleton: Path) -> dict[int, list[dict]]:
    data = json.loads((skeleton / "data" / "skeleton.json").read_text(encoding="utf-8"))
    act = next(item for item in data["acts"] if item["slug"] == NREG)
    if len(act["articles"]) != EXPECTED_ARTICLES:
        raise ParseError("skeleton article count changed")
    groups: dict[int, list[dict]] = defaultdict(list)
    for article in act["articles"]:
        groups[article["code"]].append(article)
    return groups


def check_against_skeleton(records: list[dict], groups: dict[int, list[dict]]) -> None:
    for record in records:
        group = groups.get(record["code"])
        if not group:
            raise ParseError(f"line {record['line']}: code {record['code']} is not a Criminal Code article")
        ordinal = record["headingOrdinal"]
        if ordinal < 1 or ordinal > len(group):
            raise ParseError(f"line {record['line']}: heading ordinal {ordinal} for {record['code']}")
        article = group[ordinal - 1]
        if article["key"] != record["key"] or article["excluded"] != record["excluded"]:
            raise ParseError(f"line {record['line']}: article {record['article']} does not match the skeleton")


def exported(buckets: dict[str, list[dict]]) -> dict[str, list[dict]]:
    return {name: [export_record(record) for record in records] for name, records in buckets.items()}


def by_line(records: list[dict], line_no: int) -> list[dict]:
    return [record for record in records if record["line"] == line_no]


def expect(records: list[dict], line_no: int, article: str, role: str, expected: list[tuple]) -> None:
    found = by_line(records, line_no)
    if len(found) != len(expected):
        raise ParseError(
            f"line {line_no}: {len(found)} records {[(item['kind'], item.get('low'), item.get('high')) for item in found]}, expected {len(expected)}"
        )
    for record, (kind, low, high) in zip(found, expected):
        if record["article"] != article or record["role"] != role or record["kind"] != kind:
            raise ParseError(f"line {line_no}: {record['article']} {record['role']} {record['kind']}")
        if kind in {"range", "fixed"}:
            got = (record["low"]["num"], record["low"]["den"], record["high"]["num"], record["high"]["den"])
            if got != (*low, *high):
                raise ParseError(f"line {line_no}: {got} != {(*low, *high)}")
        elif kind == "maximum":
            got = (record["high"]["num"], record["high"]["den"])
            if got != high:
                raise ParseError(f"line {line_no}: high {got} != {high}")
        elif kind == "minimum":
            got = (record["low"]["num"], record["low"]["den"])
            if got != low:
                raise ParseError(f"line {line_no}: low {got} != {low}")
        elif kind == "life":
            if "low" in record or "high" in record:
                raise ParseError(f"line {line_no}: life has a fraction")
        if kind == "range" and record.get("low", {}).get("unit") and low and False:
            pass


def expect_units(records: list[dict], line_no: int, low_unit: str, high_unit: str) -> None:
    found = by_line(records, line_no)
    if len(found) != 1:
        raise ParseError(f"line {line_no}: expected one imprisonment record")
    record = found[0]
    if record["low"]["unit"] != low_unit or record["high"]["unit"] != high_unit:
        raise ParseError(f"line {line_no}: units {record['low']['unit']} {record['high']['unit']}")


def check_corpus(data: dict) -> None:
    imprisonment = data["imprisonment"]
    fines = data["fines"]
    lives = data["lives"]
    rates = data["rates"]
    outside = data["outside"]
    expect(fines, 558, "12", "threshold", [("maximum", None, (3000, 1))])
    expect(fines, 564, "12", "threshold", [("maximum", None, (10000, 1))])
    expect(imprisonment, 564, "12", "threshold", [("maximum", None, (5, 1))])
    expect(fines, 567, "12", "threshold", [("maximum", None, (25000, 1))])
    expect(imprisonment, 567, "12", "threshold", [("maximum", None, (10, 1))])
    expect(fines, 570, "12", "threshold", [("minimum", (25000, 1), None)])
    expect(imprisonment, 570, "12", "threshold", [("minimum", (10, 1), None)])
    expect(lives, 570, "12", "threshold", [("life", None, None)])
    expect(
        fines,
        1275,
        "53",
        "rule",
        [("range", (30, 1), (50000, 1)), ("minimum", (3000, 1), None)],
    )
    expect(fines, 1284, "53", "rule", [("range", (20000, 1), (120000, 1))])
    expect(fines, 1287, "53", "rule", [("range", (120000, 1), (6000000, 1))])
    expect(fines, 1290, "53", "rule", [("range", (270000, 1), (12000000, 1))])
    expect(fines, 1296, "53", "rule", [("maximum", None, (3000, 1))])
    expect(fines, 1299, "53", "rule", [("minimum", (3000, 1), None)])
    expect(imprisonment, 1302, "53", "rule", [("range", (1, 1), (5, 1))])
    expect(imprisonment, 1305, "53", "rule", [("range", (5, 1), (10, 1))])
    expect(imprisonment, 1308, "53", "rule", [("range", (10, 1), (12, 1))])
    expect(imprisonment, 1506, "63", "rule", [("range", (1, 1), (15, 1))])
    expect(
        imprisonment,
        1740,
        "71",
        "rule",
        [("maximum", None, (15, 1)), ("maximum", None, (25, 1))],
    )
    if any(record["kind"] == "minimum" for record in by_line(imprisonment, 1740)):
        raise ParseError("line 1740: більшим became a floor")
    expect(lives, 1740, "71", "rule", [("life", None, None), ("life", None, None)])
    expect(imprisonment, 3027, "103", "rule", [("maximum", None, (15, 1))])
    expect(
        outside,
        2970,
        "100",
        "rule",
        [("range", (30, 1), (120, 1)), ("maximum", None, (2, 1))],
    )
    expect(fines, 2712, "96-7", "rule", [("range", (5000, 1), (10000, 1))])
    expect(fines, 2715, "96-7", "rule", [("range", (10000, 1), (20000, 1))])
    expect(fines, 2718, "96-7", "rule", [("range", (20000, 1), (2000000, 1))])
    expect(fines, 2721, "96-7", "rule", [("range", (75000, 1), (7500000, 1))])
    expect(imprisonment, 2994, "102", "rule", [("range", (6, 1), (10, 1))])
    expect_units(imprisonment, 2994, "month", "year")
    expect(imprisonment, 3246, "110-2", "sanction", [("range", (3, 1), (5, 1))])
    expect(imprisonment, 3351, "111-1", "sanction", [("fixed", (15, 1), (15, 1))])
    expect(lives, 3351, "111-1", "sanction", [("life", None, None)])
    expect(imprisonment, 3480, "115", "sanction", [("range", (7, 1), (15, 1))])
    expect(imprisonment, 3528, "115", "sanction", [("range", (10, 1), (15, 1))])
    expect(lives, 3528, "115", "sanction", [("life", None, None)])
    expect(imprisonment, 4002, "141", "sanction", [("range", (3, 1), (5, 1))])
    if not by_line(imprisonment, 4002)[0].get("sameTerm"):
        raise ParseError("line 4002: same-term flag missing")
    expect(imprisonment, 4032, "143", "sanction", [("maximum", None, (3, 1))])
    if by_line(imprisonment, 4032)[0]["antecedent"]["measure"] != "restriction":
        raise ParseError("line 4032: antecedent is not restriction of liberty")
    expect(fines, 4959, "175", "sanction", [("range", (1000, 1), (1500, 1))])
    expect(imprisonment, 4959, "175", "sanction", [("maximum", None, (5, 1))])
    expect(fines, 5808, "203-2", "sanction", [("range", (10000, 1), (40000, 1))])
    if by_line(imprisonment, 5808):
        raise ParseError("line 5808: rights term became imprisonment")
    expect(fines, 5814, "203-2", "sanction", [("range", (40000, 1), (50000, 1))])
    expect(fines, 10311, "366-3", "sanction", [("range", (2500, 1), (3000, 1))])
    expect(imprisonment, 10311, "366-3", "sanction", [("fixed", (1, 1), (1, 1))])
    expect(imprisonment, 10296, "366-2", "sanction", [("maximum", None, (2, 1))])
    expect(data["thresholds"], 10287, "366-2", "threshold", [("range", (750, 1), (2500, 1))])
    expect(data["thresholds"], 10293, "366-2", "threshold", [("minimum", (2500, 1), None)])
    expect(data["thresholds"], 10467, "368-5", "threshold", [("minimum", (3000, 1), None)])
    expect(data["thresholds"], 10569, "369-3", "threshold", [("minimum", (20, 1), None)])
    if any(record["unit"] != "subsistence" for record in data["thresholds"] if record["line"] in {10287, 10293, 10467, 10569}):
        raise ParseError("subsistence threshold lost its unit")
    note = by_line(data["thresholds"], 4701)
    if len(note) != 1 or (note[0]["low"]["num"], note[0]["low"]["den"]) != (3, 50) or note[0]["unit"] != "nmdg":
        raise ParseError(f"article 160 note: {note}")
    if any(record.get("unit") != "nmdg" for record in fines):
        raise ParseError("a fine is not stored in tax-free minimums")
    if any(record.get("unit") not in {"nmdg", "subsistence"} for record in data["thresholds"]):
        raise ParseError("a threshold has no unit")
    if by_line(imprisonment, 10296)[0]["antecedent"]["measure"] != "restriction":
        raise ParseError("line 10296: same-term copied the wrong duration")
    expect(imprisonment, 12321, "447", "sanction", [("range", (5, 1), (10, 1))])
    expect(imprisonment, 12327, "447", "sanction", [("range", (7, 1), (12, 1))])
    expect(imprisonment, 12333, "447", "sanction", [("range", (10, 1), (15, 1))])
    expect(imprisonment, 12339, "447", "sanction", [("range", (5, 1), (10, 1))])
    expect(lives, 12333, "447", "sanction", [("life", None, None)])
    for name in ("imprisonment", "fines", "lives", "rates", "outside", "thresholds"):
        leaked = [record["line"] for record in data[name] if record["line"] >= 12366]
        if leaked:
            raise ParseError(f"transitional provision stayed in {name}: {leaked}")
    rate_sig = [(item["line"], item["basis"], item["basisCount"], item["amount"]["num"]) for item in rates]
    if rate_sig != [(1296, "hour", 1, 1), (1296, "month", 1, 20), (1299, "day", 1, 8), (1383, "month", 1, 3)]:
        raise ParseError(f"rates {rate_sig}")
    if any(item["kind"] == "imprisonment" for item in outside):
        raise ParseError("outside list contains imprisonment")
    for record in imprisonment:
        if record["kind"] == "range" and not term_le(
            (record["low"]["num"], record["low"]["den"], record["low"]["unit"]),
            (record["high"]["num"], record["high"]["den"], record["high"]["unit"]),
        ):
            raise ParseError(f"unordered imprisonment at line {record['line']}")
        if record["kind"] == "fixed" and record["low"] != record["high"]:
            raise ParseError(f"fixed imprisonment ends differ at line {record['line']}")
        if record["kind"] in {"maximum", "minimum"} and ("low" in record) == ("high" in record):
            raise ParseError(f"one-sided imprisonment has both ends at line {record['line']}")
    for record in fines:
        if record["kind"] == "range" and not frac_le(
            (record["low"]["num"], record["low"]["den"]),
            (record["high"]["num"], record["high"]["den"]),
        ):
            raise ParseError(f"unordered fine at line {record['line']}")
        if record["kind"] == "fixed" and record["low"] != record["high"]:
            raise ParseError(f"fixed fine ends differ at line {record['line']}")
    for record in imprisonment + fines:
        if record.get("sameTerm"):
            antecedent = record["antecedent"]
            if record["kind"] != antecedent["kind"]:
                raise ParseError(f"same-term kind differs at line {record['line']}")
            for field in ("low", "high"):
                if field in record and (record[field]["num"], record[field]["den"]) != (
                    antecedent[field]["num"],
                    antecedent[field]["den"],
                ):
                    raise ParseError(f"same-term amount differs at line {record['line']}")


def self_test() -> None:
    cases = {
        "півтори": (3, 2),
        "півтори тисячі": (1500, 1),
        "тисячі": (1000, 1),
        "п'ятнадцять": (15, 1),
        "один": (1, 1),
        "двадцять п'ять тисяч": (25000, 1),
        "десять": (10, 1),
        "ста двадцяти тисяч": (120000, 1),
        "двохсот сімдесяти тисяч": (270000, 1),
        "двох мільйонів": (2000000, 1),
        "шести мільйонів": (6000000, 1),
        "дванадцяти мільйонів": (12000000, 1),
        "семи мільйонів п'ятисот тисяч": (7500000, 1),
        "сімдесяти п'яти тисяч": (75000, 1),
        "двох тисяч п'ятисот": (2500, 1),
        "одну тисячу": (1000, 1),
        "двісті п'ятдесят": (250, 1),
        "шість": (6, 1),
        "2500": (2500, 1),
    }
    for phrase, frac in cases.items():
        got = parse_number(phrase.split())
        if got != frac:
            raise ParseError(f"{phrase}: {got} != {frac}")
    samples = {
        "від тисячі до півтори тисячі": ("range", (1000, 1), (1500, 1)),
        "від однієї до чотирьох тисяч": ("range", (1000, 1), (4000, 1)),
        "від п'ятисот до тисячі": ("range", (500, 1), (1000, 1)),
        "від п'яти до десяти тисяч": ("range", (5000, 1), (10000, 1)),
        "від двох тисяч п'ятисот до трьох тисяч": ("range", (2500, 1), (3000, 1)),
        "не більше трьох тисяч": ("maximum", None, (3000, 1)),
        "понад три тисячі": ("minimum", (3000, 1), None),
        "понад двадцять п'ять тисяч": ("minimum", (25000, 1), None),
    }
    for phrase, (kind, low, high) in samples.items():
        got = parse_amount_tokens(phrase.split(), share=True)
        if got["kind"] != kind:
            raise ParseError(f"{phrase}: {got}")
        if kind in {"range", "fixed"} and (got["low"], got["high"]) != (low, high):
            raise ParseError(f"{phrase}: {got}")
        if kind == "maximum" and got["high"] != high:
            raise ParseError(f"{phrase}: {got}")
        if kind == "minimum" and got["low"] != low:
            raise ParseError(f"{phrase}: {got}")
    mixed = finish_range("від шести місяців до десяти років".split(), 1)
    if mixed is None or mixed[0]["low"] != (6, 1) or mixed[0]["lowUnit"] != "month" or mixed[0]["high"] != (10, 1):
        raise ParseError(f"mixed range: {mixed}")
    fixed = try_duration("строком на один рік".split(), 0, False)
    if fixed is None or fixed[0]["kind"] != "fixed" or fixed[0]["high"] != (1, 1):
        raise ParseError(f"строком на: {fixed}")
    cap = try_duration("не може перевищувати п'ятнадцяти років".split(), 0, False)
    if cap is None or cap[0]["kind"] != "maximum" or cap[0]["high"] != (15, 1) or cap[0]["unit"] != "year":
        raise ParseError(f"перевищувати: {cap}")
    bigger = try_duration("може бути більшим п'ятнадцяти років".split(), 0, True)
    if bigger is not None:
        raise ParseError(f"більшим became a duration: {bigger}")
    if code_of((12,)) != 120000 or code_of((96, 7)) != 960700 or code_of((366, 2)) != 3660200:
        raise ParseError("code_of")


def counts_of(data: dict) -> dict[str, int]:
    counts: dict[str, int] = {}
    for name, records in (
        ("imprisonment", data["imprisonment"]),
        ("fine", data["fines"]),
    ):
        for kind in ("range", "fixed", "maximum", "minimum"):
            counts[f"{name}_{kind}"] = sum(1 for record in records if record["kind"] == kind)
    counts["life"] = len(data["lives"])
    counts["rate"] = len(data["rates"])
    counts["outside"] = len(data["outside"])
    counts["threshold"] = len(data["thresholds"])
    counts["sameTerm"] = sum(1 for record in data["imprisonment"] if record.get("sameTerm"))
    return counts


def lean_frac(frac: dict) -> str:
    return f"{{ num := {frac['num']}, den := {frac['den']} }}"


def lean_term(term: dict) -> str:
    unit = "year" if term["unit"] == "year" else "month"
    return f"{{ num := {term['num']}, den := {term['den']}, unit := TermUnit.{unit} }}"


def lean_bool(value: bool) -> str:
    return "true" if value else "false"


def lean_part(value: int | None) -> str:
    return "0" if value is None else str(value)


def emit_term_bound(record: dict, with_low: bool, with_high: bool) -> str:
    fields = [
        f"code := {record['code']}",
        f"headingOrdinal := {record['headingOrdinal']}",
        f"part := {lean_part(record['part'])}",
        f"index := {record['index']}",
        f"line := {record['line']}",
    ]
    if with_low:
        fields.append(f"low := {lean_term(record['low'])}")
    if with_high:
        fields.append(f"high := {lean_term(record['high'])}")
    fields.append(f"excluded := {lean_bool(record['excluded'])}")
    return "  { " + ", ".join(fields) + " },"


def emit_fine_bound(record: dict, with_low: bool, with_high: bool) -> str:
    fields = [
        f"code := {record['code']}",
        f"headingOrdinal := {record['headingOrdinal']}",
        f"part := {lean_part(record['part'])}",
        f"index := {record['index']}",
        f"line := {record['line']}",
    ]
    if with_low:
        fields.append(f"low := {lean_frac(record['low'])}")
    if with_high:
        fields.append(f"high := {lean_frac(record['high'])}")
    fields.append(f"excluded := {lean_bool(record['excluded'])}")
    return "  { " + ", ".join(fields) + " },"


def emit_life(record: dict) -> str:
    fields = [
        f"code := {record['code']}",
        f"headingOrdinal := {record['headingOrdinal']}",
        f"part := {lean_part(record['part'])}",
        f"index := {record['index']}",
        f"line := {record['line']}",
        f"excluded := {lean_bool(record['excluded'])}",
    ]
    return "  { " + ", ".join(fields) + " },"


def emit_rate(record: dict) -> str:
    fields = [
        f"code := {record['code']}",
        f"headingOrdinal := {record['headingOrdinal']}",
        f"part := {lean_part(record['part'])}",
        f"index := {record['index']}",
        f"line := {record['line']}",
        f"basis := RateBasis.{record['basis']}",
        f"basisCount := {record['basisCount']}",
        f"amount := {lean_frac(record['amount'])}",
        f"excluded := {lean_bool(record['excluded'])}",
    ]
    return "  { " + ", ".join(fields) + " },"


def emit_list(name: str, type_name: str, rows: list[str]) -> list[str]:
    if not rows:
        return [f"def {name} : List {type_name} := []", ""]
    return [f"def {name} : List {type_name} := [", *rows, "]", ""]


def emit_lean(data: dict) -> str:
    imprisonment = data["imprisonment"]
    fines = data["fines"]
    counts = data["counts"]
    lines = [
        "import CriminalSanctions.Basic",
        "",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 20000",
        "",
        "namespace CriminalSanctions.Generated",
        "",
        "open CriminalSanctions",
        "",
        f"/- Corpus commit `{data['corpusCommit']}`. -/",
        "",
    ]
    lines += emit_list(
        "imprisonmentRanges",
        "TermBound",
        [emit_term_bound(record, True, True) for record in imprisonment if record["kind"] == "range"],
    )
    lines += emit_list(
        "imprisonmentFixed",
        "TermBound",
        [emit_term_bound(record, True, True) for record in imprisonment if record["kind"] == "fixed"],
    )
    lines += emit_list(
        "imprisonmentMaxima",
        "TermCap",
        [emit_term_bound(record, False, True) for record in imprisonment if record["kind"] == "maximum"],
    )
    lines += emit_list(
        "imprisonmentMinima",
        "TermFloor",
        [emit_term_bound(record, True, False) for record in imprisonment if record["kind"] == "minimum"],
    )
    lines += emit_list(
        "fineRanges",
        "FineBound",
        [emit_fine_bound(record, True, True) for record in fines if record["kind"] == "range"],
    )
    lines += emit_list(
        "fineFixed",
        "FineBound",
        [emit_fine_bound(record, True, True) for record in fines if record["kind"] == "fixed"],
    )
    lines += emit_list(
        "fineMaxima",
        "FineCap",
        [emit_fine_bound(record, False, True) for record in fines if record["kind"] == "maximum"],
    )
    lines += emit_list(
        "fineMinima",
        "FineFloor",
        [emit_fine_bound(record, True, False) for record in fines if record["kind"] == "minimum"],
    )
    lines += emit_list("lives", "Life", [emit_life(record) for record in data["lives"]])
    lines += emit_list("rates", "Rate", [emit_rate(record) for record in data["rates"]])
    lines += [
        "def termBoundsOrdered (xs : List TermBound) : Bool :=",
        "  xs.all fun item =>",
        "    Term.wf item.low && Term.wf item.high && Term.le item.low item.high",
        "",
        "def termFixedOk (xs : List TermBound) : Bool :=",
        "  xs.all fun item =>",
        "    Term.wf item.low && Term.wf item.high && Term.eq item.low item.high",
        "",
        "def termCapsOk (xs : List TermCap) : Bool :=",
        "  xs.all fun item => Term.wf item.high",
        "",
        "def termFloorsOk (xs : List TermFloor) : Bool :=",
        "  xs.all fun item => Term.wf item.low",
        "",
        "def fineBoundsOrdered (xs : List FineBound) : Bool :=",
        "  xs.all fun item =>",
        "    Frac.wf item.low && Frac.wf item.high && Frac.le item.low item.high",
        "",
        "def fineFixedOk (xs : List FineBound) : Bool :=",
        "  xs.all fun item =>",
        "    Frac.wf item.low && Frac.wf item.high && Frac.eq item.low item.high",
        "",
        "def fineCapsOk (xs : List FineCap) : Bool :=",
        "  xs.all fun item => Frac.wf item.high",
        "",
        "def fineFloorsOk (xs : List FineFloor) : Bool :=",
        "  xs.all fun item => Frac.wf item.low",
        "",
        "def ratesOk (xs : List Rate) : Bool :=",
        "  xs.all fun item => decide (0 < item.basisCount) && Frac.wf item.amount",
        "",
        "def livesOk (xs : List Life) : Bool :=",
        "  xs.all fun item =>",
        "    decide (0 < item.code) && decide (0 < item.headingOrdinal) && decide (0 < item.line)",
        "",
        "theorem imprisonment_ranges_ordered : termBoundsOrdered imprisonmentRanges = true := by decide",
        "theorem imprisonment_fixed_equal : termFixedOk imprisonmentFixed = true := by decide",
        "theorem imprisonment_maxima_wf : termCapsOk imprisonmentMaxima = true := by decide",
        "theorem imprisonment_minima_wf : termFloorsOk imprisonmentMinima = true := by decide",
        "theorem fine_ranges_ordered : fineBoundsOrdered fineRanges = true := by decide",
        "theorem fine_fixed_equal : fineFixedOk fineFixed = true := by decide",
        "theorem fine_maxima_wf : fineCapsOk fineMaxima = true := by decide",
        "theorem fine_minima_wf : fineFloorsOk fineMinima = true := by decide",
        "theorem rates_wf : ratesOk rates = true := by decide",
        "theorem lives_wf : livesOk lives = true := by decide",
        "",
        f"theorem imprisonment_range_count : imprisonmentRanges.length = {counts['imprisonment_range']} := rfl",
        f"theorem imprisonment_fixed_count : imprisonmentFixed.length = {counts['imprisonment_fixed']} := rfl",
        f"theorem imprisonment_maximum_count : imprisonmentMaxima.length = {counts['imprisonment_maximum']} := rfl",
        f"theorem imprisonment_minimum_count : imprisonmentMinima.length = {counts['imprisonment_minimum']} := rfl",
        f"theorem fine_range_count : fineRanges.length = {counts['fine_range']} := rfl",
        f"theorem fine_fixed_count : fineFixed.length = {counts['fine_fixed']} := rfl",
        f"theorem fine_maximum_count : fineMaxima.length = {counts['fine_maximum']} := rfl",
        f"theorem fine_minimum_count : fineMinima.length = {counts['fine_minimum']} := rfl",
        f"theorem rate_count : rates.length = {counts['rate']} := rfl",
        f"theorem life_count : lives.length = {counts['life']} := rfl",
        "",
        "end CriminalSanctions.Generated",
        "",
    ]
    return "\n".join(lines)


def build(corpus: Path, skeleton: Path) -> dict:
    self_test()
    if git_head(corpus) != CORPUS_COMMIT:
        raise SystemExit("source-of-truth HEAD is not the pinned commit")
    if git_head(skeleton) != SKELETON_COMMIT:
        raise SystemExit("skeleton HEAD is not the pinned commit")
    act = corpus / "acts" / NREG
    source_hash = sha256(act / "source.htm")
    meta = json.loads((act / "meta.json").read_text(encoding="utf-8"))
    if source_hash != SOURCE_SHA256 or meta["sha256"] != SOURCE_SHA256:
        raise SystemExit("Criminal Code source.htm hash does not match the pin")
    if meta["nreg"] != NREG or meta["edition_date"] != EDITION_DATE:
        raise SystemExit("Criminal Code meta.json does not match the pin")
    text_path = act / "text.md"
    lines = text_path.read_text(encoding="utf-8").splitlines()
    parsed = walk(lines)
    groups = skeleton_groups(skeleton)
    exported_buckets = exported(parsed["buckets"])
    check_against_skeleton(
        [record for records in exported_buckets.values() for record in records],
        groups,
    )
    data = {
        "corpusCommit": CORPUS_COMMIT,
        "skeletonCommit": SKELETON_COMMIT,
        "nreg": NREG,
        "editionDate": EDITION_DATE,
        "sourceSha256": SOURCE_SHA256,
        "textSha256": sha256(text_path),
        "units": {
            "imprisonment": "рік або місяць позбавлення волі",
            "fine": "неоподатковуваний мінімум доходів громадян",
        },
        "articleCount": parsed["headings"],
        "imprisonment": exported_buckets["imprisonment"],
        "fines": exported_buckets["fine"],
        "lives": exported_buckets["life"],
        "rates": exported_buckets["rate"],
        "outside": exported_buckets["outside"],
        "thresholds": exported_buckets["threshold"],
    }
    data["counts"] = counts_of(data)
    check_corpus(data)
    return data


def write_outputs(data: dict) -> None:
    data_path = ROOT / "data" / "sanctions.json"
    lean_path = ROOT / "CriminalSanctions" / "Generated.lean"
    data_path.parent.mkdir(parents=True, exist_ok=True)
    lean_path.parent.mkdir(parents=True, exist_ok=True)
    data_path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    lean_path.write_text(emit_lean(data), encoding="utf-8")


def main() -> None:
    corpus = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_CORPUS
    skeleton = Path(sys.argv[2]) if len(sys.argv) > 2 else DEFAULT_SKELETON
    data = build(corpus, skeleton)
    write_outputs(data)
    counts = data["counts"]
    for key in sorted(counts):
        print(f"{key} {counts[key]}")
    print("rule imprisonment", sum(1 for item in data["imprisonment"] if item["role"] == "rule"))
    print("rule fines", sum(1 for item in data["fines"] if item["role"] == "rule"))
    for item in data["imprisonment"]:
        if item["role"] == "rule":
            print(
                "I",
                item["line"],
                item["article"],
                item["kind"],
                item.get("low"),
                item.get("high"),
                item.get("sameTerm", False),
            )
    for item in data["fines"]:
        if item["role"] != "sanction":
            print("F", item["line"], item["article"], item["role"], item["kind"], item.get("low"), item.get("high"))


if __name__ == "__main__":
    main()
