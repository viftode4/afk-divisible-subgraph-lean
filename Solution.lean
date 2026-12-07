module

public import MathlibExt.Combinatorics.AlonFriedlandKalai

public section

/-!
# Proof of `AFK.not_afk_six`

The statement is that of `Challenge.lean`. The proof is the development in
`MathlibExt/Combinatorics/AlonFriedlandKalai.lean`, which defines the conjecture as
`AFKConjecture` over a bundled loopless graph `LGraph` and proves `¬ AFKConjecture 6` from the
explicit 265-vertex, 1326-edge counterexample of Bo Ning (arXiv:2612.06621, Theorem 3(i)); here
the statement is unfolded into the form used in the Challenge.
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
  intro h
  apply MathlibExt.Combinatorics.AlonFriedlandKalai.not_afk_six
  intro V E _ _ _ G h3 hE
  exact h V E G.ends G.loopless h3 hE

end AFK
