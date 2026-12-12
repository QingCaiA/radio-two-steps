"""Regenerate the hints. Lean proves every implication independently of this script."""
from itertools import permutations
from pathlib import Path
import re

table = (Path(__file__).parent / "Radio" / "Tables.lean").read_text(encoding="utf8")
states = [(c, a, b, d, e) for c in range(7) for a, b, d, e in
          permutations([x for x in range(7) if abs(x-c) >= 2], 4)]
for step in (1, 2, 3):
    pairs = {}
    for c, a, b, d, e in states:
        pairs.setdefault((c, a), []).append((b, e))

    def compatible(c, a, b, d, e):
        return any(u == last for u, v in pairs.get((a, c), ())
                   for x, y in pairs.get((b, c), ()) if x == v
                   for z, w in pairs.get((d, c), ()) if z == y
                   for first, last in pairs.get((e, c), ()) if first == w)

    states = [s for s in states if compatible(*s)]
    mask = 0
    for c, a, b, d, e in states:
        mask |= 1 << (((c*7 + a)*7 + b)*7 + e)
    if f"def r{step} := mask {mask:#x}" not in table:
        raise SystemExit(f"Table mismatch at stage {step}")
    print("Reproduced r" + str(step))

# Check the small-denominator witnesses in the eight-label construction as well.
from math import gcd
seven = (Path(__file__).parent / "Radio" / "Seven.lean").read_text(encoding="utf8")
data = [int(s) for s in re.findall(r"\d+", seven.split("#[")[1].split("]")[0])]
for b in range(2, 16):
    for a in range(1, b):
        if gcd(a, b) != 1:
            continue
        k, d = divmod(data[16*b + a], 10)
        for x, p in [(a, 2), (b, 2), (2*a, 1), (2*b, 1), (a+b, 1), (b-a, 1)]:
            if not (0 < d <= 2*b and p*d <= k*x % (8*d) <= (8-p)*d):
                raise SystemExit(f"Invalid slope for {a}, {b}")
print("PASS mask regeneration and slope cross-check")
