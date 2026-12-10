"""Generate and independently verify the simple bipartite modulus-six witness."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
RANK = 15
LEFT_PADS = tuple(range(RANK, RANK + 7))
RIGHT_PADS = tuple(range(RANK + 7, RANK + 11))
FIRST_PRIVATE = RANK + 11
COPIES = 6

# Rows of the change of coordinates, with zero-based source indices.
# The inverse is checked before the rows are used.
ROWS = (
    ((0,1),(2,1),(11,1)), ((1,1),(11,1)), ((2,1),),
    ((3,1),(7,1),(8,1),(14,5)), ((4,1),(8,1),(12,1),(13,1),(14,4)),
    ((4,1),(5,1),(6,1)), ((2,1),(6,1),(10,1)), ((2,1),(7,1)),
    ((8,1),(12,1),(13,1),(14,4)), ((6,1),(9,1),(10,1)), ((10,1),),
    ((4,1),(11,1),(12,1),(13,1),(14,3)), ((6,1),(12,1)),
    ((12,1),(13,1),(14,4)), ((2,1),(4,1),(14,1)),
)


def ning_sequence():
    """Ning's S′ from section 4 of arXiv:2612.06621v1."""
    def vector(entries):
        result = [0] * RANK
        for i, x in entries:
            result[i] = (result[i] + x) % 6
        return tuple(result)

    u = [(14, 1), (3, 1), (7, 1), (11, 1)]
    sequence = []
    for i in range(0, 12, 4):
        sequence.append(vector([(i, 1), (i + 1, 1), (i + 2, 1), (i + 3, 4)]))
        sequence.extend([vector([(i + 3, 1)])] * 3)
        for j in range(i, i + 3):
            sequence.extend([vector([(j, 1)])] * 2)
            sequence.extend([vector([(j, 1), (i + 3, 1)])] * 3)

    for i in (12, 13):
        sequence.extend([vector([(i, 1)])] * 4)
    sequence.append(vector(u + [(3, -1), (7, -1), (11, -1), (12, -1), (13, -1)]))
    for block in (0, 1, 2):
        i = 4 * block
        mark = [(12 + block, 3)] if block < 2 else []
        for j in (i, i + 1):
            sequence.append(vector(u + [(j, -1), (j + 1, 1), (i + 3, -1)] + mark))
        if block < 2:
            sequence.extend([vector(u + [(12 + block, 2)])] * 2)
    return sequence


def inverse_rows():
    matrix = [[dict(row).get(i, 0) for i in range(RANK)] for row in ROWS]
    # Invert separately over F₂ and F₃ to avoid nonunit pivots in Z/6Z.
    inverses = []
    for modulus in (2, 3):
        work = [[a % modulus for a in row] + [int(i == j) for j in range(RANK)]
                for i, row in enumerate(matrix)]
        for col in range(RANK):
            pivot = next(i for i in range(col, RANK) if work[i][col])
            work[col], work[pivot] = work[pivot], work[col]
            scale = pow(work[col][col], -1, modulus)
            work[col] = [scale * x % modulus for x in work[col]]
            for i, row in enumerate(work):
                if i != col:
                    factor = row[col]
                    work[i] = [(x - factor * y) % modulus for x, y in zip(row, work[col])]
        inverses.append([row[RANK:] for row in work])
    inverse = [[(3 * a + 4 * b) % 6 for a, b in zip(row2, row3)]
               for row2, row3 in zip(*inverses)]
    assert all(sum(a * matrix[k][j] for k, a in enumerate(row)) % 6 == int(i == j)
               for i, row in enumerate(inverse) for j in range(RANK))
    return inverse


def transformed(sequence):
    return [tuple(sum(x * term[i] for i, x in row) % 6 for row in ROWS)
            for term in sequence]


def gadgets(sequence):
    """Output edges left-to-right, plus the first available interior vertex."""
    fresh = FIRST_PRIVATE
    result = []
    for term in sequence:
        stubs = [i for i, count in enumerate(term) for _ in range(count)]
        if len(stubs) <= 6 and max(term) == 1:
            ports = stubs + list(LEFT_PADS[:6-len(stubs)])
            result.append([(v, fresh) for v in ports])
            fresh += 1
            continue
        count = max(2, max(term), (len(stubs) + 4) // 5)
        center = fresh
        leaves = list(range(fresh + 1, fresh + 1 + count))
        fresh += 1 + count
        result.append([(center, v) for v in leaves + list(RIGHT_PADS[:6-count])])
        for i, leaf in enumerate(leaves):
            ports = stubs[i::count]
            ports += list(LEFT_PADS[:5-len(ports)])
            result[-1].extend((v, leaf) for v in ports)
    return result, fresh


def graph(gadget_lists, bound):
    start_pads = COPIES * RANK
    start_inside = start_pads + 11
    interior_count = bound - FIRST_PRIVATE
    core_count = start_inside + COPIES * interior_count

    def vertex(c, v):
        if v < RANK:
            return c * RANK + v
        if v < FIRST_PRIVATE:
            return start_pads + v - RANK
        return start_inside + c * interior_count + v - FIRST_PRIVATE

    def right_pad(i):
        return start_pads + 7 + i if i < 4 else core_count + i - 4

    blocks = [[(vertex(c, a), vertex(c, b)) for a, b in edges]
              for c in range(COPIES) for edges in gadget_lists]
    pads = [[(start_pads + j, right_pad(5 * i + t))
             for j in range(7) if i != j] for i in range(6) for t in range(5)]
    return blocks, pads, core_count + 26


def sumset(terms):
    zero = (0,) * len(terms[0])
    sums = {zero}
    for term in terms:
        new = {tuple((a + b) % 6 for a, b in zip(v, term)) for v in sums}
        assert zero not in new
        sums.update(new)
    return sums


def verify_sequence(sequence):
    groups = ((0, 19, 0, 4), (19, 38, 4, 8), (38, 57, 8, 12),
              (57, 61, 12, 13), (61, 65, 13, 14))
    for start, stop, lo, hi in groups:
        assert all(not term[i] for term in sequence[start:stop]
                   for i in range(RANK) if i not in range(lo, hi))
    reachable = [(lo, hi, sumset([v[lo:hi] for v in sequence[start:stop]]))
                 for start, stop, lo, hi in groups]
    assert all(v[-1] == (j >= 65) for j, v in enumerate(sequence))
    for picked in combinations(sequence[65:], 6):
        assert any(tuple(-sum(v[i] for v in picked) % 6 for i in range(lo, hi)) not in sums
                   for lo, hi, sums in reachable)


def verify(expected_excess=1):
    original = ning_sequence()
    verify_sequence(original)
    inverse = inverse_rows()
    terms = transformed(original)
    gadget_lists, bound = gadgets(terms)
    assert len(terms) == len(gadget_lists) == 76
    owner = {}
    recovered = []
    for j, edges in enumerate(gadget_lists):
        degree = Counter(v for e in edges for v in e)
        private = {v for v in degree if v >= FIRST_PRIVATE}
        for v in private:
            assert v not in owner and degree[v] == 6
            owner[v] = j
        # The edge intersection graph restricted to private vertices is connected.
        reached = {0}
        for i in range(1, len(edges)):
            assert any(set(edges[i]) & set(edges[k]) & private for k in reached)
            reached.add(i)

        residues = [degree[i] % 6 for i in range(RANK)]
        recovered.append(tuple(sum(x * a for x, a in zip(row, residues)) % 6 for row in inverse))

    assert recovered == original
    assert set(owner) == set(range(FIRST_PRIVATE, bound))
    blocks, pads, n = graph(gadget_lists, bound)
    edges = [e for g in blocks + pads for e in g]
    left = {a for a, b in edges}
    right = {b for a, b in edges}
    assert not left & right
    assert left | right == set(range(n))
    assert len(edges) == len(set(edges)) == 5*n+expected_excess

    # After the sequence forces all block edges out, each right pad contributes
    # either its full row or nothing. Each left degree determines the omission count.
    signatures = list(Counter(tuple(a for a, _ in e) for e in pads).items())
    assert len(signatures) == 6 and all(cap == 5 for _, cap in signatures)
    pad_left = set.union(*(set(row) for row, _ in signatures))
    omissions = [pad_left - set(row) for row, _ in signatures]
    assert all(len(omit) == 1 for omit in omissions)
    assert len(set.union(*omissions)) == 6 and len(pad_left) == 7

    (HERE / "edges.json").write_text(json.dumps({"vertices": n, "edges": edges}, separators=(",", ":"))+"\n")
    print(f"{n} vertices, {len(edges)} distinct edges, bipartition {len(left)} + {len(right)}")
    print(f"{bound - FIRST_PRIVATE} interior vertices and {sum(map(len,gadget_lists))} edges per copy")
    print("462 cross-term choices excluded, inverse verified, and 30 padding rows certified")


if __name__ == "__main__":
    verify()
