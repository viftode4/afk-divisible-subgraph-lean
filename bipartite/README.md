# A 643-vertex bipartite graph with no nonempty 6-divisible subgraph

The graph has 3,216 distinct edges, one more than five times its order.
Ning's Theorem 3(iii) gives a bipartite graph on 3,283 vertices with 16,416
edges. The construction here uses the same zero-sum-free sequence from
Section 4 and changes its graph realization. [Ning's paper](https://arxiv.org/html/2612.06621v1#S4)

Use the matrix in `basis-86.txt` modulo six to change coordinates on
Ning's 76 terms. The coordinates live at 15 left vertices per copy.
The 37 padding vertices are shared among copies. The right side of the
padding graph has five vertices of each of six types. A right vertex of
type `i` is connected to all seven left padding vertices except `i`.

Each binary unit term is a single edge from its coordinate vertex to a
right padding vertex. Assign distinct padding neighbours to repeated units
at the same coordinate. Different coordinates may use the same padding
neighbours. The checker verifies that at most four are needed. All other
terms keep their private, connected, degree-six tree gadgets.

In a 6-divisible selection, each ordinary gadget is selected whole or
omitted. A unit term is selected precisely when its edge is selected.
The degree conditions at the 15 coordinate vertices then say that the
selected terms sum to zero. The change of basis is invertible modulo six,
so zero-sum-freeness excludes every term in every copy. This argument uses
no degree condition at a shared padding vertex. The surviving padding
rows are therefore either fully selected or omitted. Subtract the degree
of each potentially omitted left vertex from the degree of the seventh
left vertex. The difference is the number of selected right vertices of
that type. It is at most five and divisible by six, hence zero.

The certified matrix leaves 86 private gadget vertices per copy. A gadget
with `s` private vertices uses `5s + 1` edges, including when `s = 0`.
Consequently

```text
v(t) = 101t + 37
e(t) = 506t + 180
e(t) - 5v(t) = t - 5
```

One copy gives 138 vertices and 686 edges, exceeding `5(v − 1)` by one.
Six copies give 643 vertices and 3,216 edges. Adding degree-five vertices
for the at-most-100 missing orders between successive members gives
asymptotic lower edge density `5 + 1/101` for simple bipartite graphs
excluding nonempty 6-divisible subgraphs.

The basis search allows each row to be replaced by any of the 17,495 rows
with binary evaluations on the repeated stock terms. If `A` is the current
basis and `r` is a candidate row, replacing row `i` preserves invertibility
modulo six exactly when `(r A⁻¹)[i]` is a unit. The search checks that
condition over the two fields of orders two and three before evaluating
the gadget cost. The replay verifies the frozen basis independently.

## Replay

From the repository root, `python3 bipartite/verify.py` reproduces both
edge lists. Its checks include the change of basis and the inverse,
462 exterior selections in the zero-sum proof, and all gadget incidences.

With the repository's Lean toolchain installed, run the following.

```sh
lake exe cache get
bash bipartite/check.sh
```

Lean checks `AFKAbsorbed.witness643` and `AFKAbsorbed.witness138`.
The script also compares every edge enumerated in Lean with the Python
edge lists. `Core.lean` supplies the common zero-sum proof for Ning's
sequence. `Padding.lean` supplies the proof of the padding step.

The matrix search can also be replayed from the earlier 90-interior basis.

```sh
python3 bipartite/exchange_input.py > /tmp/afk-exchange-rows.txt
g++ -O3 -std=c++17 bipartite/exchange.cpp -o /tmp/afk-exchange
/tmp/afk-exchange < /tmp/afk-exchange-rows.txt
```

Made by SLIME
