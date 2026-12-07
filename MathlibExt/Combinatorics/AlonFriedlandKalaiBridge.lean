/-
Copyright (c) 2026 Vlad George Iftode. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SLIME, directed by Vlad George Iftode
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A bridge from zero-sumfree sequences to the Alon–Friedland–Kalai conjecture

Alon, Friedland and Kalai conjectured that for every `k`, every loopless multigraph with `n ≥ 3`
vertices and more than `(k - 1) * n` edges has a nonempty edge set in which every vertex has degree
divisible by `k`. It holds for prime powers `k` and fails for `k = 6` (Bo Ning, arXiv:2612.06621).

`not_afk_of_zsf` proves, for every `k ≥ 3` and without any parity or coprimality hypothesis, that a
zero-sumfree sequence of length `m > r * (k - 1)` in `(ℤ/k)^r` gives a counterexample, so `k` is not
a value for which the conjecture holds. `not_afk_of_zsf_zmod` is the same statement with the
sequence written in `ZMod k`. The construction generalizes the one for `k = 6`
(`MathlibExt.Combinatorics.AlonFriedlandKalai`).

## Construction

Take `k = κ + 3`. For each of `k` copies and each term `j` of the sequence, a chain of inner
vertices, each of degree `k`, forces an edge set with all degrees divisible by `k` to take the whole
gadget or none of it. The `a j i` stubs of term `j` end at terminal `i` of the copy, and the
remaining units end at one hub shared by all copies, which absorbs any surplus degree. The degree of
terminal `i` is then the sum over the chosen terms of their `i`-th coordinates, so a selection with
all degrees divisible by `k` is a subfamily summing to zero, which is empty by zero-sumfreeness.
If `m = r * (k - 1) + d + 1`, the graph has `E = (k - 1) * V + 1 + k * d` edges, so it exceeds
`(k - 1) * V` already for `d = 0`.

## Main declarations

- `not_afk_of_zsf`, `not_afk_of_zsf_zmod`: the bridge.
- `VT`, `ET`, `ends`: the vertex type, edge type and endpoint map of the counterexample graph.
- `no_div`: no nonempty edge set of that graph has all degrees divisible by `k`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.AlonFriedlandKalaiBridge

open Finset

/-- A labelling of `M` units by terminals so that terminal `i` is used `f i` times. -/
lemma exists_tau (r M : ℕ) (f : Fin r → ℕ) (h : ∑ i, f i ≤ M) :
    ∃ τ : Fin M → Option (Fin r), ∀ i, (univ.filter fun x => τ x = some i).card = f i := by
  classical
  have hc : Fintype.card (Σ i : Fin r, Fin (f i)) ≤ Fintype.card (Fin M) := by
    simpa [Fintype.card_sigma] using h
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun x => if hx : ∃ s, ι s = x then some (Classical.choose hx).1 else none, fun i => ?_⟩
  have hfib : (univ.filter fun x => (if hx : ∃ s, ι s = x then some (Classical.choose hx).1
      else none) = some i) = univ.image (fun u : Fin (f i) => ι ⟨i, u⟩) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hx
      by_cases h1 : ∃ s, ι s = x
      · rw [dif_pos h1] at hx
        have h2 : ι (Classical.choose h1) = x := Classical.choose_spec h1
        generalize Classical.choose h1 = s0 at hx h2
        obtain ⟨i', u'⟩ := s0
        simp only [Option.some.injEq] at hx
        subst hx
        exact ⟨u', h2⟩
      · rw [dif_neg h1] at hx
        exact absurd hx (by simp)
    · rintro ⟨u, hu⟩
      have h1 : ∃ s, ι s = x := ⟨_, hu⟩
      rw [dif_pos h1]
      have h2 : ι (Classical.choose h1) = x := Classical.choose_spec h1
      have h3 : Classical.choose h1 = ⟨i, u⟩ := ι.injective (h2.trans hu.symm)
      rw [h3]
  rw [hfib, card_image_of_injective]
  · simp
  · intro u v huv
    have := ι.injective huv
    simpa using this

abbrev Un (κ r : ℕ) := Fin (r * (κ + 3) + 1)

abbrev VT (κ r m : ℕ) := (Fin (κ + 3) × Fin r) ⊕ Option (Fin (κ + 3) × Fin m × Un κ r)

def fil (κ r : ℕ) (x : Un κ r) : ℕ :=
  κ + (if x = 0 then 1 else 0) + (if x = Fin.last _ then 1 else 0)

abbrev ET (κ r m : ℕ) :=
  (Fin (κ + 3) × Fin m) × (Un κ r ⊕ (Fin (r * (κ + 3)) ⊕ Σ x : Un κ r, Fin (fil κ r x)))

variable {κ r m : ℕ}

def inn (c : Fin (κ + 3)) (j : Fin m) (x : Un κ r) : VT κ r m := Sum.inr (some (c, j, x))
def hub : VT κ r m := Sum.inr none
def tm (c : Fin (κ + 3)) (i : Fin r) : VT κ r m := Sum.inl (c, i)

def ends (τ : Fin m → Un κ r → Option (Fin r)) : ET κ r m → Sym2 (VT κ r m)
  | ((c, j), Sum.inl x) => s(inn c j x, (τ j x).elim hub (tm c))
  | ((c, j), Sum.inr (Sum.inl y)) => s(inn c j y.castSucc, inn c j y.succ)
  | ((c, j), Sum.inr (Sum.inr ⟨x, _⟩)) => s(inn c j x, hub)

abbrev stub (c : Fin (κ + 3)) (j : Fin m) (x : Un κ r) : ET κ r m := ((c, j), Sum.inl x)
abbrev chn (c : Fin (κ + 3)) (j : Fin m) (y : Fin (r * (κ + 3))) : ET κ r m :=
  ((c, j), Sum.inr (Sum.inl y))
abbrev fl (c : Fin (κ + 3)) (j : Fin m) (x : Un κ r) (f : Fin (fil κ r x)) : ET κ r m :=
  ((c, j), Sum.inr (Sum.inr ⟨x, f⟩))

section lemmas

variable (τ : Fin m → Un κ r → Option (Fin r))

@[simp] lemma ends_stub (c : Fin (κ + 3)) (j : Fin m) (x : Un κ r) :
    ends τ (stub c j x) = s(inn c j x, (τ j x).elim hub (tm c)) := rfl
@[simp] lemma ends_chn (c : Fin (κ + 3)) (j : Fin m) (y : Fin (r * (κ + 3))) :
    ends τ (chn c j y) = s(inn c j y.castSucc, inn c j y.succ) := rfl
@[simp] lemma ends_fl (c : Fin (κ + 3)) (j : Fin m) (x : Un κ r) (f : Fin (fil κ r x)) :
    ends τ (fl c j x f) = s(inn c j x, hub) := rfl

end lemmas

@[simp] lemma inn_inj {c c' : Fin (κ + 3)} {j j' : Fin m} {x x' : Un κ r} :
    (inn c j x : VT κ r m) = inn c' j' x' ↔ c = c' ∧ j = j' ∧ x = x' := by
  simp [inn]

@[simp] lemma inn_ne_hub {c : Fin (κ + 3)} {j : Fin m} {x : Un κ r} :
    (inn c j x : VT κ r m) = hub ↔ False := by simp [inn, hub]

@[simp] lemma inn_ne_tm {c c' : Fin (κ + 3)} {j : Fin m} {x : Un κ r} {i : Fin r} :
    (inn c j x : VT κ r m) = tm c' i ↔ False := by simp [inn, tm]

@[simp] lemma tm_ne_inn {c c' : Fin (κ + 3)} {j : Fin m} {x : Un κ r} {i : Fin r} :
    (tm c' i : VT κ r m) = inn c j x ↔ False := by simp [inn, tm]

@[simp] lemma tm_ne_hub {c' : Fin (κ + 3)} {i : Fin r} :
    (tm c' i : VT κ r m) = hub ↔ False := by simp [hub, tm]

@[simp] lemma tm_inj {c c' : Fin (κ + 3)} {i i' : Fin r} :
    (tm c i : VT κ r m) = tm c' i' ↔ c = c' ∧ i = i' := by simp [tm]

lemma inn_ne_elim {c : Fin (κ + 3)} {j : Fin m} {x : Un κ r} (o : Option (Fin r))
    (c' : Fin (κ + 3)) : (inn c j x : VT κ r m) = o.elim hub (tm c') ↔ False := by
  cases o <;> simp

lemma tm_eq_elim {c : Fin (κ + 3)} {i : Fin r} (o : Option (Fin r)) (c' : Fin (κ + 3)) :
    (tm c i : VT κ r m) = o.elim hub (tm c') ↔ c = c' ∧ o = some i := by
  cases o with
  | none => simp
  | some i' =>
    simp only [Option.elim_some, tm_inj, Option.some.injEq]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2.symm⟩

lemma sum_gadget (f : ET κ r m → ℕ) (c : Fin (κ + 3)) (j : Fin m)
    (h : ∀ e : ET κ r m, e.1 ≠ (c, j) → f e = 0) :
    ∑ e, f e = ∑ e', f ((c, j), e') := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (c, j)]
  · intro g _ hg
    exact Finset.sum_eq_zero fun e' _ => h (g, e') hg
  · intro h'; exact absurd (Finset.mem_univ _) h'

lemma sum_copy (f : ET κ r m → ℕ) (c : Fin (κ + 3))
    (h : ∀ e : ET κ r m, e.1.1 ≠ c → f e = 0) :
    ∑ e, f e = ∑ j, ∑ e', f ((c, j), e') := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single c]
  · intro c' _ hc'
    exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun e' _ => h ((c', j), e') hc'
  · intro h'; exact absurd (Finset.mem_univ _) h'

lemma chain_sum (x : Un κ r) :
    ∑ y : Fin (r * (κ + 3)), (if (x = y.castSucc ∨ x = y.succ) then 1 else 0)
      = (if x = Fin.last _ then 0 else 1) + (if x = 0 then 0 else 1) := by
  have h1 : ∀ y : Fin (r * (κ + 3)), (if (x = y.castSucc ∨ x = y.succ) then 1 else 0)
      = (if x = y.castSucc then 1 else 0) + (if x = y.succ then 1 else 0) := by
    intro y
    by_cases ha : x = y.castSucc
    · have hb : ¬ x = y.succ := by
        rw [ha]; exact Fin.castSucc_lt_succ.ne
      rw [if_pos (Or.inl ha), if_pos ha, if_neg hb]
    · by_cases hb : x = y.succ
      · rw [if_pos (Or.inr hb), if_neg ha, if_pos hb]
      · rw [if_neg (by tauto), if_neg ha, if_neg hb]
  simp_rw [h1]
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases hx : x = Fin.last _
    · rw [if_pos hx]
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]
      rw [hx]; exact (Fin.castSucc_lt_last y).ne'
    · rw [if_neg hx]
      rw [Finset.sum_eq_single (x.castPred hx)]
      · simp
      · intro y _ hy
        rw [if_neg]
        intro h
        apply hy
        apply Fin.castSucc_injective
        rw [Fin.castSucc_castPred]; exact h.symm
      · intro h'; exact absurd (Finset.mem_univ _) h'
  · by_cases hx : x = 0
    · rw [if_pos hx]
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]
      rw [hx]; exact (Fin.succ_pos y).ne
    · rw [if_neg hx]
      rw [Finset.sum_eq_single (x.pred hx)]
      · simp
      · intro y _ hy
        rw [if_neg]
        intro h
        apply hy
        apply Fin.succ_injective
        rw [Fin.succ_pred]; exact h.symm
      · intro h'; exact absurd (Finset.mem_univ _) h'

def inc (τ : Fin m → Un κ r → Option (Fin r)) (v : VT κ r m) : Finset (ET κ r m) :=
  univ.filter fun e => v ∈ ends τ e

lemma card_inc_inn (τ : Fin m → Un κ r → Option (Fin r)) (c : Fin (κ + 3)) (j : Fin m)
    (x : Un κ r) : (inc τ (inn c j x)).card = κ + 3 := by
  unfold inc
  rw [card_filter, sum_gadget _ c j]
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [ends, Sym2.mem_iff, inn_inj, inn_ne_elim, inn_ne_hub, true_and, or_false]
    rw [chain_sum]
    have h3 : ∀ x' : Un κ r, ∑ _f : Fin (fil κ r x'), (if x = x' then 1 else 0)
        = if x = x' then fil κ r x' else 0 := by
      intro x'; by_cases h : x = x' <;> simp [h]
    simp_rw [h3]
    simp only [Finset.sum_ite_eq, mem_univ, if_true, fil]
    split_ifs <;> omega
  · intro e he
    obtain ⟨⟨c', j'⟩, e'⟩ := e
    simp only at he
    rw [if_neg]
    intro hmem
    apply he
    rcases e' with x' | y | ⟨x', f⟩ <;> simp [ends, Sym2.mem_iff, inn_ne_elim] at hmem <;> aesop

section more
variable (τ : Fin m → Un κ r → Option (Fin r))

lemma stub_mem_inc (c : Fin (κ + 3)) (j : Fin m) (x : Un κ r) :
    stub c j x ∈ inc τ (inn c j x) := by simp [inc]
lemma chn_mem_inc_l (c : Fin (κ + 3)) (j : Fin m) (y : Fin (r * (κ + 3))) :
    chn c j y ∈ inc τ (inn c j y.castSucc) := by simp [inc]
lemma chn_mem_inc_r (c : Fin (κ + 3)) (j : Fin m) (y : Fin (r * (κ + 3))) :
    chn c j y ∈ inc τ (inn c j y.succ) := by simp [inc]
lemma fl_mem_inc (c : Fin (κ + 3)) (j : Fin m) (x : Un κ r) (f : Fin (fil κ r x)) :
    fl c j x f ∈ inc τ (inn c j x) := by simp [inc]

lemma aon (T : Finset (ET κ r m))
    (hT : ∀ v, (κ + 3) ∣ (T.filter fun e => v ∈ ends τ e).card)
    (c : Fin (κ + 3)) (j : Fin m) (x : Un κ r) :
    (∀ e ∈ inc τ (inn c j x), e ∈ T) ∨ (∀ e ∈ inc τ (inn c j x), e ∉ T) := by
  have hsub : T.filter (fun e => inn c j x ∈ ends τ e) ⊆ inc τ (inn c j x) := by
    intro e he
    simp only [mem_filter] at he
    simp [inc, he.2]
  have hle := card_le_card hsub
  rw [card_inc_inn] at hle
  obtain ⟨t, ht⟩ := hT (inn c j x)
  rcases t with _ | _ | t
  · right
    intro e he heT
    rw [mul_zero, card_eq_zero] at ht
    have : e ∈ T.filter (fun e => inn c j x ∈ ends τ e) := by
      simp only [mem_filter]; exact ⟨heT, (mem_filter.1 he).2⟩
    rw [ht] at this; simp at this
  · left
    have ht' : (T.filter (fun e => inn c j x ∈ ends τ e)).card = κ + 3 := by simpa using ht
    have heq := eq_of_subset_of_card_le hsub (by rw [card_inc_inn, ht'])
    intro e he
    rw [← heq] at he
    exact (mem_filter.1 he).1
  · exfalso
    rw [ht] at hle
    nlinarith

lemma aon_iff (T : Finset (ET κ r m))
    (hT : ∀ v, (κ + 3) ∣ (T.filter fun e => v ∈ ends τ e).card)
    (c : Fin (κ + 3)) (j : Fin m) (x : Un κ r) (e1 e2 : ET κ r m)
    (h1 : e1 ∈ inc τ (inn c j x)) (h2 : e2 ∈ inc τ (inn c j x)) : e1 ∈ T ↔ e2 ∈ T := by
  rcases aon τ T hT c j x with h | h
  · exact ⟨fun _ => h e2 h2, fun _ => h e1 h1⟩
  · exact ⟨fun hh => absurd hh (h e1 h1), fun hh => absurd hh (h e2 h2)⟩

lemma stub_const (T : Finset (ET κ r m))
    (hT : ∀ v, (κ + 3) ∣ (T.filter fun e => v ∈ ends τ e).card)
    (c : Fin (κ + 3)) (j : Fin m) (x : Un κ r) : stub c j x ∈ T ↔ stub c j 0 ∈ T := by
  induction x using Fin.induction with
  | zero => exact Iff.rfl
  | succ y ih =>
    rw [← ih]
    have h1 := aon_iff τ T hT c j y.castSucc (stub c j y.castSucc) (chn c j y)
      (stub_mem_inc τ c j _) (chn_mem_inc_l τ c j y)
    have h2 := aon_iff τ T hT c j y.succ (stub c j y.succ) (chn c j y)
      (stub_mem_inc τ c j _) (chn_mem_inc_r τ c j y)
    rw [h2, ← h1]

lemma deg_term (T : Finset (ET κ r m)) (c : Fin (κ + 3)) (i : Fin r) :
    (T.filter fun e => tm c i ∈ ends τ e).card
      = ∑ j, ∑ x : Un κ r, (if (stub c j x ∈ T ∧ τ j x = some i) then 1 else 0) := by
  classical
  have h1 : T.filter (fun e => tm c i ∈ ends τ e)
      = univ.filter (fun e => e ∈ T ∧ tm c i ∈ ends τ e) := by
    ext e; simp
  rw [h1, card_filter, sum_copy _ c]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [ends, Sym2.mem_iff, tm_ne_inn, tm_eq_elim, or_false, false_or, and_false,
      if_false, Finset.sum_const_zero, add_zero, true_and]
    simp [tm_ne_hub]
  · intro e he
    obtain ⟨⟨c', j'⟩, e'⟩ := e
    simp only at he
    rw [if_neg]
    rintro ⟨_, hmem⟩
    apply he
    rcases e' with x' | y | ⟨x', f⟩ <;> simp [ends, Sym2.mem_iff, tm_eq_elim] at hmem <;> aesop

theorem no_div (a : Fin m → Fin r → ℕ)
    (hτ : ∀ j i, (univ.filter fun x => τ j x = some i).card = a j i)
    (hz : ∀ S : Finset (Fin m), S.Nonempty → ∃ i, ¬ (κ + 3) ∣ ∑ j ∈ S, a j i)
    (T : Finset (ET κ r m))
    (hT : ∀ v, (κ + 3) ∣ (T.filter fun e => v ∈ ends τ e).card) : T = ∅ := by
  classical
  have hterm : ∀ c i, (κ + 3) ∣ ∑ j ∈ univ.filter (fun j => stub c j 0 ∈ T), a j i := by
    intro c i
    have h := hT (tm c i)
    rw [deg_term] at h
    have e : ∀ j : Fin m, ∑ x : Un κ r, (if (stub c j x ∈ T ∧ τ j x = some i) then 1 else 0)
        = if stub c j 0 ∈ T then a j i else 0 := by
      intro j
      by_cases hP : stub c j 0 ∈ T
      · have hx : ∀ x, stub c j x ∈ T := fun x => (stub_const τ T hT c j x).2 hP
        simp only [hx, true_and, if_true]
        rw [← hτ j i, card_filter]
      · have hx : ∀ x, stub c j x ∉ T := fun x h => hP ((stub_const τ T hT c j x).1 h)
        simp [hx, hP]
    simp_rw [e] at h
    rwa [← Finset.sum_filter] at h
  have hnone : ∀ c j, stub c j 0 ∉ T := by
    intro c j hj
    have hne : (univ.filter (fun j => stub c j 0 ∈ T)).Nonempty := ⟨j, by simp [hj]⟩
    obtain ⟨i, hi⟩ := hz _ hne
    exact hi (hterm c i)
  have hout : ∀ c j x, ∀ e ∈ inc τ (inn c j x), e ∉ T := by
    intro c j x e he heT
    have h0 : stub c j x ∉ T := fun h => hnone c j ((stub_const τ T hT c j x).1 h)
    exact h0 ((aon_iff τ T hT c j x _ _ he (stub_mem_inc τ c j x)).1 heT)
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨⟨c, j⟩, e'⟩ heT
  rcases e' with x | y | ⟨x, f⟩
  · exact hout c j x _ (stub_mem_inc τ c j x) heT
  · exact hout c j y.castSucc _ (chn_mem_inc_l τ c j y) heT
  · exact hout c j x _ (fl_mem_inc τ c j x f) heT

lemma noloop (e : ET κ r m) : ¬ (ends τ e).IsDiag := by
  obtain ⟨⟨c, j⟩, e'⟩ := e
  rcases e' with x | y | ⟨x, f⟩
  · simp only [ends, Sym2.mk_isDiag_iff]
    intro h; exact (inn_ne_elim _ _).1 h
  · simp only [ends, Sym2.mk_isDiag_iff]
    intro h; exact Fin.castSucc_lt_succ.ne (inn_inj.1 h).2.2
  · simp only [ends, Sym2.mk_isDiag_iff]
    intro h; exact inn_ne_hub.1 h

end more

lemma sum_fil : ∑ x : Un κ r, fil κ r x = κ * (r * (κ + 3) + 1) + 2 := by
  simp [fil, Finset.sum_add_distrib]
  ring

lemma card_VT : Fintype.card (VT κ r m) = (κ + 3) * r + (1 + (κ + 3) * m * (r * (κ + 3) + 1)) := by
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  ring

lemma card_ET : Fintype.card (ET κ r m) =
    (κ + 3) * m * ((r * (κ + 3) + 1) + (r * (κ + 3) + (κ * (r * (κ + 3) + 1) + 2))) := by
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, sum_fil]

/-- **Bridge from zero-sum-free sequences to the Alon–Friedland–Kalai conjecture.**
Let `k ≥ 3` and let `a 0, …, a (m-1)` be vectors in `{0,…,k-1}^r`, viewed in `(ℤ/k)^r`, such that
no nonempty subfamily sums to `0` modulo `k` in every coordinate (zero-sum-free), and `m > r(k-1)`.
Then the conjecture "every loopless multigraph on `n ≥ 3` vertices with more than `(k-1) n` edges
has a nonempty edge set in which every vertex has degree divisible by `k`" is false. -/
theorem not_afk_of_zsf {k r m : ℕ} (hk : 3 ≤ k) (a : Fin m → Fin r → ℕ) (ha : ∀ j i, a j i < k)
    (hz : ∀ S : Finset (Fin m), S.Nonempty → ∃ i, ¬ k ∣ ∑ j ∈ S, a j i)
    (hm : r * (k - 1) < m) :
    ¬ ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
      (∀ e, ¬ (ends e).IsDiag) → 3 ≤ Fintype.card V →
      (k - 1) * Fintype.card V < Fintype.card E →
      ∃ T : Finset E, T.Nonempty ∧ ∀ v : V, k ∣ (T.filter fun e => v ∈ ends e).card := by
  obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 3 := ⟨k - 3, by omega⟩
  have hk1 : κ + 3 - 1 = κ + 2 := by omega
  rw [hk1] at hm ⊢
  have hsum : ∀ j, ∑ i, a j i ≤ r * (κ + 3) + 1 := by
    intro j
    calc ∑ i, a j i ≤ ∑ _i : Fin r, (κ + 3) := Finset.sum_le_sum fun i _ => (ha j i).le
      _ = r * (κ + 3) := by simp
      _ ≤ _ := Nat.le_succ _
  choose τ hτ using fun j => exists_tau r (r * (κ + 3) + 1) (a j) (hsum j)
  intro H
  have hm1 : 1 ≤ m := by omega
  have hV : 3 ≤ Fintype.card (VT κ r m) := by
    rw [card_VT]
    have h3 : 3 * 1 * 1 ≤ (κ + 3) * m * (r * (κ + 3) + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_left 3 κ) hm1) (Nat.succ_le_succ (Nat.zero_le _))
    nlinarith [h3]
  have hE : (κ + 2) * Fintype.card (VT κ r m) < Fintype.card (ET κ r m) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hm
    rw [card_VT, card_ET]
    have key : (κ + 3) * m * ((r * (κ + 3) + 1) + (r * (κ + 3) + (κ * (r * (κ + 3) + 1) + 2)))
        = (κ + 2) * ((κ + 3) * r + (1 + (κ + 3) * m * (r * (κ + 3) + 1)))
          + (1 + (κ + 3) * d) := by
      rw [hd]; ring
    rw [key]
    exact Nat.lt_add_of_pos_right (by positivity)
  obtain ⟨T, hTne, hT⟩ := H (VT κ r m) (ET κ r m) (ends τ) (noloop τ) hV hE
  exact hTne.ne_empty (no_div τ a hτ hz T hT)

/-- The same bridge with the zero-sum-free sequence written in `(ZMod k)^r`: a sequence
`a 0, …, a (m-1)` of vectors in `(ℤ/k)^r` with no nonempty subfamily summing to `0`, and
`m > r (k-1)`, disproves the Alon–Friedland–Kalai conjecture for `k`. -/
theorem not_afk_of_zsf_zmod {k r m : ℕ} (hk : 3 ≤ k) (a : Fin m → Fin r → ZMod k)
    (hz : ∀ S : Finset (Fin m), S.Nonempty → ∑ j ∈ S, a j ≠ 0)
    (hm : r * (k - 1) < m) :
    ¬ ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
      (∀ e, ¬ (ends e).IsDiag) → 3 ≤ Fintype.card V →
      (k - 1) * Fintype.card V < Fintype.card E →
      ∃ T : Finset E, T.Nonempty ∧ ∀ v : V, k ∣ (T.filter fun e => v ∈ ends e).card := by
  haveI : NeZero k := ⟨by omega⟩
  refine not_afk_of_zsf hk (fun j i => (a j i).val) (fun j i => ZMod.val_lt _) ?_ hm
  intro S hS
  by_contra h
  push_neg at h
  apply hz S hS
  funext i
  have h1 : ((∑ j ∈ S, (a j i).val : ℕ) : ZMod k) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (h i)
  rw [Finset.sum_apply]
  simpa [Nat.cast_sum] using h1

end MathlibExt.Combinatorics.AlonFriedlandKalaiBridge
