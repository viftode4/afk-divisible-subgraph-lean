# A 667-vertex bipartite graph with no nonempty 6-divisible subgraph

The graph has 3,336 distinct edges, one more than five times its order.
Ning's Theorem 3(iii) gives a bipartite graph on 3,283 vertices with 16,416
edges. The construction here uses the same zero-sum-free sequence from
Section 4 and changes its graph realization. [Ning's paper](https://arxiv.org/html/2612.06621v1#S4)

Use the matrix in `basis-90.txt` modulo six to change coordinates on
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

The certified matrix leaves 90 private gadget vertices per copy. A gadget
with `s` private vertices uses `5s + 1` edges, including when `s = 0`.
Consequently

```text
v(t) = 105t + 37
e(t) = 526t + 180
e(t) - 5v(t) = t - 5
```

One copy gives 142 vertices and 706 edges, exceeding `5(v − 1)` by one.
Six copies give 667 vertices and 3,336 edges. Adding degree-five vertices
for the at-most-104 missing orders between successive members gives
asymptotic lower edge density `5 + 1/105` for simple bipartite graphs
excluding nonempty 6-divisible subgraphs.

## Replay

From the repository root, `python3 bipartite/verify.py` reproduces both
edge lists. Its checks include the change of basis and the inverse,
462 exterior selections in the zero-sum proof, and all gadget incidences.

With the repository's Lean toolchain installed, run the following.

```sh
lake exe cache get
bash bipartite/check.sh
```

Lean checks `AFKAbsorbed.witness667` and `AFKAbsorbed.witness142`.
The script also compares every edge enumerated in Lean with the Python
edge lists. `Core.lean` supplies the common zero-sum proof for Ning's
sequence. `Padding.lean` supplies the proof of the padding step.

Made by SLIME
