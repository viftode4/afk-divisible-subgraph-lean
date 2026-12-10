"""Write all rows that give binary coefficients on every repeated stock term."""
from collections import Counter
from itertools import product

import certificate as base
from pathlib import Path

ROOT = Path(__file__).resolve().parent

stock_block = (*product(range(2), range(2), range(2), (0,)), (0, 0, 0, 1))
rows = [a + b + c + tail for a, b, c, tail in
        product(stock_block, stock_block, stock_block, product(range(2), range(2), range(6)))
        if any(a + b + c + tail)]
terms = Counter(base.ning_sequence())
assert len(terms) == 35
print(*terms.values())
seed = [tuple(map(int, line.split())) for line in (ROOT / 'basis-seed.txt').read_text().splitlines()]
print(*(rows.index(row) for row in seed))
supports = [[(i, v) for i, v in enumerate(term) if v] for term in terms]
for row in rows:
    print(*row, *(sum(row[i] * v for i, v in support) % 6 for support in supports))
