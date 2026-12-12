"""Recompute the signed order-five idempotent-square census and check its Lean tables."""
import argparse
import ast
import itertools
from pathlib import Path
import re


def row_sign(row):
    inversions = sum(a > b for a, b in itertools.combinations(row, 2))
    return (-1) ** inversions


def enumerate_squares():
    rows = list(itertools.permutations(range(5)))
    choices = [[row for row in rows if row[i] == i] for i in range(5)]
    def extend(prefix):
        if len(prefix) == 5:
            yield tuple(prefix)
            return
        for row in choices[len(prefix)]:
            if all(all(x != y for x, y in zip(other, row)) for other in prefix):
                yield from extend(prefix + [row])
    yield from extend([])


def check_lean(path, expected):
    text = path.read_text()
    blocks = re.findall(r"^def block(\d+) : List Grid :=\n  (.+?)(?=\n\ndef )", text, re.M | re.S)
    if [int(number) for number, _ in blocks] != list(range(24)):
        raise ValueError("Expected 24 last-row branches")
    decoded = [tuple(map(tuple, square)) for _, raw in blocks for square in ast.literal_eval(raw)]
    if len(decoded) != len(expected) or set(decoded) != expected:
        raise ValueError("Lean tables disagree with the independent first-row enumeration")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-data", type=Path, help="check the 24 explicit Lean branch outputs")
    args = parser.parse_args()
    squares = set(enumerate_squares())
    positive = sum(sum(row_sign(r) == -1 for r in (*square, *zip(*square))) % 2 == 0
                   for square in squares)
    negative = len(squares) - positive
    if (len(squares), positive, negative) != (48, 36, 12):
        raise ValueError(f"Unexpected census {len(squares)}, {positive}, {negative}")
    if args.lean_data is not None:
        check_lean(args.lean_data, squares)
    print(f"Squares {len(squares)}, positive {positive}, negative {negative}, signed {positive-negative}")


if __name__ == "__main__":
    main()
