module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Sym.Sym2

public section

/-!
# The Alon–Friedland–Kalai conjecture is false for `k = 6`

*Reference:* N. Alon, S. Friedland, G. Kalai, *Regular subgraphs of almost regular graphs*,
J. Combin. Theory Ser. B 37 (1984), Conjecture 3.7; Bo Ning, *Counterexamples to the
Alon–Friedland–Kalai conjecture*, arXiv:2612.06621 (Theorem 3(i) at `t = 6`).

**The conjecture.** Let `k` be a positive integer. Every loopless multigraph with `n ≥ 3` vertices
and more than `(k - 1) * n` edges has a *`k`-divisible subgraph*: a nonempty set of its edges such
that, in the graph formed by those edges, every vertex has degree divisible by `k`.

**What is stated.** A loopless multigraph is a finite vertex type `V`, a finite edge type `E`
(so parallel edges are allowed) and a map `ends : E → Sym2 V` sending an edge to its unordered
pair of endpoints, none of which is a diagonal pair `s(v, v)` (no loops). A set `T` of edges is
`6`-divisible when `6` divides, for every vertex `v`, the number of edges of `T` having `v` as an
endpoint. The theorem below says that the conjecture for `k = 6`, in exactly this form with
`(k - 1) * n = (6 - 1) * n`, is false: its universally quantified statement is refuted.
No hypothesis is added or dropped; the only edit to the conjecture is the choice `k = 6`.
-/

namespace AFK

/-- The Alon–Friedland–Kalai conjecture is false for `k = 6`: it is not the case that every
loopless multigraph (finite vertex type `V`, finite edge type `E`, endpoint map
`ends : E → Sym2 V` with no diagonal value) with at least three vertices and more than
`(6 - 1) * |V|` edges has a nonempty set of edges `T` such that `6` divides the number of edges
of `T` at every vertex. -/
theorem not_afk_six :
    ¬ ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
      (∀ e, ¬ (ends e).IsDiag) → 3 ≤ Fintype.card V →
      (6 - 1) * Fintype.card V < Fintype.card E →
      ∃ T : Finset E, T.Nonempty ∧ ∀ v : V, 6 ∣ (T.filter fun e => v ∈ ends e).card := by
  sorry

end AFK
