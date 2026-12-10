import AbsorbedWitness

namespace AFKAbsorbed

open AFKBipartite (PadEdge port)

abbrev OneCoreEdge := Σ j : Fin 76, Fin (gsz j.val)
abbrev OneEdge := OneCoreEdge ⊕ PadEdge

def oneInclusion : OneEdge ↪ FullEdge where
  toFun
    | .inl e => .inl ⟨0, e.1, e.2⟩
    | .inr e => .inr e
  inj' := by
    intro x y heq
    cases x <;> cases y <;> simp_all

def oneVertex : Fin 142 ↪ Fin 667 where
  toFun v := ⟨if v.val < 15 then v.val else if v.val < 116 then v.val + 75 else v.val + 525,
    by have hv := v.isLt; split_ifs <;> omega⟩
  inj' := by
    intro a b h
    have hh := congrArg Fin.val h
    change (if a.val < 15 then a.val else if a.val < 116 then a.val + 75 else a.val + 525) =
      (if b.val < 15 then b.val else if b.val < 116 then b.val + 75 else b.val + 525) at hh
    apply Fin.ext
    split_ifs at hh <;> omega

def oneA : OneEdge → Fin 142
  | .inl e => ⟨(basePair (e.1.val,e.2.val)).1,
      (bg_valid _ e.1.isLt _ (getD_mem' _ (0,0) _ e.2.isLt)).1.trans (by decide)⟩
  | .inr e => ⟨15 + (port e.1 e.2.2).val, by have := (port e.1 e.2.2).isLt; omega⟩

def oneB : OneEdge → Fin 142
  | .inl e => ⟨(basePair (e.1.val,e.2.val)).2,
      (bg_valid _ e.1.isLt _ (getD_mem' _ (0,0) _ e.2.isLt)).2.1.trans (by decide)⟩
  | .inr e => ⟨if rowNumber e.1 e.2.1 < 4 then 22 + rowNumber e.1 e.2.1
      else 112 + rowNumber e.1 e.2.1, by
    have := e.1.isLt
    have := e.2.1.isLt
    unfold rowNumber
    split <;> omega⟩

def oneEnds (e : OneEdge) : Sym2 (Fin 142) := s(oneA e,oneB e)

theorem oneVertex_emb (a : ℕ) (ha : a < 116) : (oneVertex ⟨a, ha.trans (by decide)⟩).val = emb 0 a := by
  change (if a < 15 then a else if a < 116 then a + 75 else a + 525) = _
  unfold emb
  split_ifs <;> omega

theorem oneA_correct (e : OneEdge) : oneVertex (oneA e) = fullA (oneInclusion e) := by
  cases e with
  | inl e =>
    apply Fin.ext
    exact oneVertex_emb _ (bg_valid _ e.1.isLt _ (getD_mem' _ (0,0) _ e.2.isLt)).1
  | inr e =>
    apply Fin.ext
    have hp := (port e.1 e.2.2).isLt
    change (if 15 + (port e.1 e.2.2).val < 15 then _ else
      if 15 + (port e.1 e.2.2).val < 116 then 15 + (port e.1 e.2.2).val + 75 else _) = _
    change _ = 90 + _
    split_ifs <;> omega

theorem oneB_correct (e : OneEdge) : oneVertex (oneB e) = fullB (oneInclusion e) := by
  cases e with
  | inl e =>
    apply Fin.ext
    exact oneVertex_emb _ (bg_valid _ e.1.isLt _ (getD_mem' _ (0,0) _ e.2.isLt)).2.1
  | inr e =>
    apply Fin.ext
    have h1 := e.1.isLt
    have h2 := e.2.1.isLt
    let r := rowNumber e.1 e.2.1
    have hr : r < 30 := by dsimp [r, rowNumber]; omega
    let b := if r < 4 then 22+r else 112+r
    change (if b < 15 then b else if b < 116 then b+75 else b+525) =
      (if r < 4 then 97+r else 637+r)
    dsimp [b]
    split_ifs <;> omega

theorem one_inc (e : OneEdge) (v : Fin 142) :
    oneVertex v ∈ fullEnds (oneInclusion e) ↔ v ∈ oneEnds e := by
  simp only [fullEnds, oneEnds, ← oneA_correct, ← oneB_correct, Sym2.mem_iff,
    oneVertex.injective.eq_iff]

theorem one_empty (T : Finset OneEdge)
    (divisible : ∀ v : Fin 142, 6 ∣ (T.filter fun e => v ∈ oneEnds e).card) : T = ∅ := by
  have large := full_empty (T.map oneInclusion) (fun v => by
    by_cases h : v ∈ Set.range oneVertex
    · obtain ⟨u, rfl⟩ := h
      rw [Finset.filter_map, Finset.card_map]
      simpa only [Function.comp_apply, one_inc] using divisible u
    · have heq : ((T.map oneInclusion).filter fun e => v ∈ fullEnds e) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨heT, hi⟩ := Finset.mem_filter.mp he
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp heT
        simp only [fullEnds, Sym2.mem_iff, ← oneA_correct, ← oneB_correct] at hi
        exact h (hi.elim (fun h => ⟨oneA a,h.symm⟩) (fun h => ⟨oneB a,h.symm⟩))
      simp [heq])
  simpa using large

theorem witness142 :
    Fintype.card (Fin 142) = 142 ∧ Fintype.card OneEdge = 706 ∧
    Function.Injective oneEnds ∧
    (∃ color : Fin 142 → Bool, ∀ e : OneEdge, color (oneA e) ≠ color (oneB e)) ∧
    ∀ T : Finset OneEdge, T.Nonempty →
      ∃ v : Fin 142, ¬ 6 ∣ (T.filter (fun e => v ∈ oneEnds e)).card := by
  refine ⟨Fintype.card_fin _, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]
    decide +kernel
  · intro x y h
    apply oneInclusion.injective
    apply ends_injective
    have he := congrArg (Sym2.map oneVertex) h
    simpa [oneEnds, fullEnds, oneA_correct, oneB_correct] using he
  · refine ⟨fun v => rightColor (oneVertex v), ?_⟩
    intro e
    change rightColor (oneVertex (oneA e)) ≠ rightColor (oneVertex (oneB e))
    rw [oneA_correct, oneB_correct, (colors (oneInclusion e)).1, (colors (oneInclusion e)).2]
    decide
  · intro T hT
    by_contra! h
    exact hT.ne_empty (one_empty T h)

#print axioms witness142

end AFKAbsorbed
