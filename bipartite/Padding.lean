import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sum

/-!
Seven left vertices and thirty right vertices form the padding graph.
For each of six left vertices, five right vertices see all the other
six left vertices. Every right vertex sees left vertex six.
-/

namespace AFKBipartite

abbrev PadEdge := Fin 6 × Fin 5 × Fin 6

def port (i k : Fin 6) : Fin 7 :=
  ⟨if k.val < i.val then k.val else k.val + 1, by have := k.isLt; split <;> omega⟩

lemma port_ne (i k : Fin 6) : (port i k).val ≠ i.val := by
  change (if k.val < i.val then k.val else k.val + 1) ≠ i.val
  split <;> omega

lemma port_injective (i : Fin 6) : Function.Injective (port i) := by
  intro k l h
  have he := congrArg Fin.val h
  change (if k.val < i.val then k.val else k.val+1) =
    (if l.val < i.val then l.val else l.val+1) at he
  apply Fin.ext
  split at he <;> split at he <;> omega

def padLeftDegree (T : Finset PadEdge) (v : Fin 7) : ℕ :=
  (T.filter fun e => port e.1 e.2.2 = v).card

def padRightDegree (T : Finset PadEdge) (i : Fin 6) (j : Fin 5) : ℕ :=
  (T.filter fun e => e.1 = i ∧ e.2.1 = j).card

lemma padRowCard : ∀ (i : Fin 6) (j : Fin 5), padRightDegree Finset.univ i j = 6 := by
  decide +kernel

lemma padPortSum : ∀ (i : Fin 6) (v : Fin 7),
    (∑ k : Fin 6, if port i k = v then (1 : ℕ) else 0) = if i.val = v.val then 0 else 1 := by
  decide +kernel

theorem padding_empty (T : Finset PadEdge)
    (hleft : ∀ v, 6 ∣ padLeftDegree T v)
    (hright : ∀ i j, 6 ∣ padRightDegree T i j) : T = ∅ := by
  classical
  have hrow (i : Fin 6) (j : Fin 5) :
      ∀ k : Fin 6, (i, j, k) ∈ T ↔ (i, j, 0) ∈ T := by
    intro k
    let row : Finset PadEdge := Finset.univ.filter fun e => e.1 = i ∧ e.2.1 = j
    let sub : Finset PadEdge := T.filter fun e => e.1 = i ∧ e.2.1 = j
    have hs : sub ⊆ row := Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hcard : row.card = 6 := padRowCard i j
    have hbound := Finset.card_le_card hs
    have hd : 6 ∣ sub.card := hright i j
    obtain ⟨m, hm⟩ := hd
    have hcases : sub.card = 0 ∨ sub.card = 6 := by omega
    rcases hcases with hzero | hall
    · have hnot (p : Fin 6) : (i, j, p) ∉ T := by
        intro h
        have hmem : (i, j, p) ∈ sub := by simp [sub, h]
        rw [Finset.card_eq_zero.mp hzero] at hmem
        simp at hmem
      simp [hnot]
    · have hfull : sub = row := Finset.eq_of_subset_of_card_le hs (by omega)
      have hyes (p : Fin 6) : (i, j, p) ∈ T := by
        have hmem : (i, j, p) ∈ sub := by rw [hfull]; simp [row]
        exact (Finset.mem_filter.mp hmem).1
      simp [hyes]
  let n (i : Fin 6) : ℕ := ∑ j : Fin 5, if (i,j,(0 : Fin 6)) ∈ T then 1 else 0
  let m : ℕ := ∑ i : Fin 6, n i
  have hdeg (v : Fin 7) : padLeftDegree T v = ∑ i : Fin 6, if i.val = v.val then 0 else n i := by
    rw [padLeftDegree]
    have heq : T.filter (fun e => port e.1 e.2.2 = v) =
        Finset.univ.filter (fun e : PadEdge => (e.1,e.2.1,(0 : Fin 6)) ∈ T ∧ port e.1 e.2.2 = v) := by
      ext e
      rcases e with ⟨i,j,k⟩
      simp [hrow i j k]
    rw [heq,Finset.card_filter]
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.val = v.val
    · simp only [h, ite_true]
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro k _
      have hneq : port i k ≠ v := fun he => port_ne i k ((congrArg Fin.val he).trans h.symm)
      simp [hneq]
    · simp only [h, ite_false, n]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : (i,j,(0 : Fin 6)) ∈ T
      · simpa [hj,h] using padPortSum i v
      · simp [hj]
  have hm : 6 ∣ m := by
    have he : (∑ i : Fin 6, if i.val = (6 : Fin 7).val then 0 else n i) = m := by
      unfold m
      apply Finset.sum_congr rfl
      intro i _
      have hne : ¬ i.val = (6 : Fin 7).val := by
        have := i.isLt
        change ¬ i.val = 6
        omega
      exact if_neg hne
    simpa only [hdeg,he] using hleft (6 : Fin 7)
  have hz (i : Fin 6) : n i = 0 := by
    let v : Fin 7 := ⟨i.val, by have := i.isLt; omega⟩
    have h := hleft v
    rw [hdeg] at h
    have hsum : (∑ k : Fin 6, if k.val = v.val then 0 else n k) + n i = m := by
      unfold m
      have hsplit (k : Fin 6) : (if k.val = v.val then 0 else n k) +
          (if k = i then n i else 0) = n k := by
        by_cases hk : k = i
        · subst k
          simp [v]
        · have hv : k.val ≠ v.val := fun he => hk (Fin.ext he)
          simp [hk,hv]
      calc
        _ = (∑ k : Fin 6, if k.val = v.val then 0 else n k) +
             ∑ k : Fin 6, if k = i then n i else 0 := by
          simp
        _ = ∑ k : Fin 6, n k := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun k _ => hsplit k)
    have hn : n i ≤ 5 := by
      unfold n
      calc
        _ ≤ ∑ j : Fin 5, (1 : ℕ) := Finset.sum_le_sum (fun j _ => by split <;> omega)
        _ = 5 := by simp
    have hd := Nat.dvd_sub hm h
    have hsub : m - (∑ k : Fin 6, if k.val = v.val then 0 else n k) = n i := by omega
    rw [hsub] at hd
    obtain ⟨q,hq⟩ := hd
    omega
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨i,j,k⟩ h
  have hj := (hrow i j k).mp h
  have hle : 1 ≤ n i := by
    unfold n
    exact (by simp [hj] : (1 : ℕ) ≤ if (i,j,(0 : Fin 6)) ∈ T then 1 else 0).trans
      (Finset.single_le_sum (f := fun j' : Fin 5 => if (i,j',(0 : Fin 6)) ∈ T then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  rw [hz i] at hle
  omega

end AFKBipartite
