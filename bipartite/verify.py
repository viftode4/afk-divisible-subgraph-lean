"""Rebuild the two bipartite witnesses from the frozen matrix."""
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import certificate as base

ROOT = Path(__file__).resolve().parent
original_gadgets = base.gadgets


def absorbed_gadgets(terms):
    allocation = Counter()
    gadget_rows, _ = original_gadgets(terms)
    fresh = base.FIRST_PRIVATE
    result = []
    for term, row in zip(terms, gadget_rows, strict=True):
        if sum(term) == 1:
            coordinate = term.index(1)
            pad = allocation[coordinate]
            assert pad < len(base.RIGHT_PADS)
            allocation[coordinate] += 1
            result.append([(coordinate, base.RIGHT_PADS[pad])])
            continue
        private = sorted({v for edge in row for v in edge if v >= base.FIRST_PRIVATE})
        index = dict(zip(private, range(fresh, fresh + len(private))))
        fresh += len(private)
        result.append([(index.get(a, a), index.get(b, b)) for a, b in row])
    return result, fresh


def main():
    rows = [tuple(map(int, row.split())) for row in (ROOT / 'basis-90.txt').read_text().splitlines()]
    assert len(rows) == base.RANK and all(len(row) == base.RANK for row in rows)
    base.ROWS = [tuple((i, c) for i, c in enumerate(row) if c) for row in rows]
    base.gadgets = absorbed_gadgets
    with TemporaryDirectory() as workdir:
        base.HERE = Path(workdir)
        for copies in (1, 6):
            base.COPIES = copies
            base.verify(expected_excess=copies - 5)
            assert (base.HERE / 'edges.json').read_bytes() == (ROOT / f'edges-{copies}.json').read_bytes()


if __name__ == '__main__':
    main()
