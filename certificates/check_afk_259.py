"""Verify the submitted gadget lists by a separate finite calculation."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import ast


def sumset(terms):
    zero = (0,) * len(terms[0])
    sums = set()
    for term in terms:
        extension = {tuple((a + b) % 6 for a, b in zip(previous, term))
                     for previous in sums}
        sums.update(extension | {term})
    assert zero not in sums
    return sums | {zero}


def verify(path):
    source = path.read_text()
    original = ast.literal_eval(source.split("def Sp : List (List ℕ) :=\n")[1]
                               .split("\n\n")[0].strip())
    graph = ast.literal_eval(source.split("def baseGad : List (List (ℕ × ℕ)) :=\n")[1]
                             .split("\n\n")[0].strip())
    assert len(original) == len(graph) == 76
    interior_owner = {}
    observed = []
    for j, gadget in enumerate(graph):
        assert gadget
        adjacency = Counter(v for edge in gadget for v in edge)
        assert all(0 <= v < 44 for v in adjacency)
        assert all(a != b for a, b in gadget)
        for v in adjacency:
            if v >= 16:
                assert v not in interior_owner and adjacency[v] == 6
                interior_owner[v] = j
        assert all(any(v >= 16 and v in nxt for v in current)
                   for current, nxt in zip(gadget, gadget[1:]))
        term = [adjacency[i] % 6 for i in range(15)]
        term[13] = (term[13] - term[12] - 4 * term[14]) % 6
        observed.append(term)
    assert observed == original
    assert len(interior_owner) == 28
    assert sum(map(len, graph)) == 216

    # Six selected cross-block terms are the only nonzero count that
    # can cancel in the u coordinate. Local zero-sums are checked separately.
    coordinates = [tuple(range(4 * i, 4 * i + 4)) for i in range(3)] + [(12,), (13,)]
    same_block = [original[:19], original[19:38], original[38:57],
                  original[57:61], original[61:65]]
    reachable = []
    for block, dims in zip(same_block, coordinates):
        assert all(t[i] == 0 for t in block for i in range(15) if i not in dims)
        reachable.append(sumset([tuple(t[i] for i in dims) for t in block]))
    assert all(t[14] == 1 for t in original[65:])
    for selected in combinations(original[65:], 6):
        assert not all(tuple((-sum(t[i] for t in selected)) % 6 for i in dims) in poss
                       for dims, poss in zip(coordinates, reachable))
    print("259 vertices, 1296 edges, zero nonempty 6-divisible subsets.")


if __name__ == "__main__":
    verify(Path(__file__).resolve().parents[1] / "MathlibExt/Combinatorics/AlonFriedlandKalaiSmall.lean")
