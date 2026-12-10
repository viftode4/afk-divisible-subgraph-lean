import AbsorbedCore
import Padding
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

namespace AFKAbsorbed

open AFKBipartite (PadEdge port padding_empty padLeftDegree padRightDegree port_injective)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev FullEdge := Edge ⊕ PadEdge

def padA (v : Fin 7) : Fin 667 := ⟨90 + v.val, by have := v.isLt; omega⟩

def rowNumber (i : Fin 6) (j : Fin 5) : ℕ := 5*i.val+j.val

def padB (i : Fin 6) (j : Fin 5) : Fin 667 :=
  ⟨if rowNumber i j < 4 then 97 + rowNumber i j else 637 + rowNumber i j, by
    have hi := i.isLt
    have hj := j.isLt
    unfold rowNumber
    split <;> omega⟩

lemma padB_inj (i i' : Fin 6) (j j' : Fin 5) (h : padB i j = padB i' j') :
    i = i' ∧ j = j' := by
  have he := congrArg Fin.val h
  change (if rowNumber i j < 4 then 97 + rowNumber i j else 637 + rowNumber i j) =
    (if rowNumber i' j' < 4 then 97 + rowNumber i' j' else 637 + rowNumber i' j') at he
  have hi := i.isLt
  have hi' := i'.isLt
  have hj := j.isLt
  have hj' := j'.isLt
  unfold rowNumber at he
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> split at he <;> split at he <;> omega

def fullA : FullEdge → Fin 667
  | .inl e => ⟨endA e, (endA_lt e).trans (by decide)⟩
  | .inr e => padA (port e.1 e.2.2)

def fullB : FullEdge → Fin 667
  | .inl e => ⟨endB e, (endB_lt e).trans (by decide)⟩
  | .inr e => padB e.1 e.2.1

def fullEnds (e : FullEdge) : Sym2 (Fin 667) := s(fullA e, fullB e)

def liftCore (v : Fin 641) : Fin 667 := ⟨v.val, v.isLt.trans (by decide)⟩

lemma mem_base (e : Edge) (v : Fin 641) :
    liftCore v ∈ fullEnds (.inl e) ↔ v ∈ ends e := by
  rw [mem_ends]
  simp [fullEnds, fullA, fullB, liftCore, Sym2.mem_iff, Fin.ext_iff]

lemma no_shared_pad (e : PadEdge) (v : Fin 641) (h : v.val < 90 ∨ 101 ≤ v.val) :
    liftCore v ∉ fullEnds (.inr e) := by
  simp only [fullEnds, fullA, fullB, liftCore, Sym2.mem_iff, Fin.ext_iff, padA, padB]
  have hp := (port e.1 e.2.2).isLt
  have hv := v.isLt
  split_ifs <;> omega

lemma degree_base (T : Finset FullEdge) (v : Fin 641) (h : v.val < 90 ∨ 101 ≤ v.val) :
    (T.filter (fun e => liftCore v ∈ fullEnds e)).card =
    (T.toLeft.filter (fun e => v ∈ ends e)).card := by
  have heq : T.filter (fun e => liftCore v ∈ fullEnds e) =
      (T.toLeft.filter (fun e => v ∈ ends e)).map (.inl : Edge ↪ FullEdge) := by
    ext e
    cases e with
    | inl e => simp [mem_base e v]
    | inr e => simp [no_shared_pad e v h]
  rw [heq, Finset.card_map]

lemma degree_pad (T : Finset FullEdge) (hempty : T.toLeft = ∅) (v : Fin 667) :
    (T.filter (fun e => v ∈ fullEnds e)).card =
    (T.toRight.filter (fun e => v ∈ fullEnds (.inr e))).card := by
  have heq : T.filter (fun e => v ∈ fullEnds e) =
      (T.toRight.filter (fun e => v ∈ fullEnds (.inr e))).map (.inr : PadEdge ↪ FullEdge) := by
    ext e
    cases e with
    | inl e =>
      have he : Sum.inl e ∉ T := by rw [← Finset.mem_toLeft, hempty]; simp
      simp [he]
    | inr e => simp
  rw [heq,Finset.card_map]

lemma pad_l_mem (v : Fin 7) (e : PadEdge) :
    padA v ∈ fullEnds (.inr e) ↔ port e.1 e.2.2 = v := by
  simp only [fullEnds, fullA, fullB, Sym2.mem_iff, Fin.ext_iff, padA, padB]
  have hv := v.isLt
  split_ifs <;> omega

lemma pad_r_mem (i : Fin 6) (j : Fin 5) (e : PadEdge) :
    padB i j ∈ fullEnds (.inr e) ↔ e.1 = i ∧ e.2.1 = j := by
  simp only [fullEnds, fullA, fullB, Sym2.mem_iff]
  have hn : padB i j ≠ padA (port e.1 e.2.2) := by
    intro he
    have hv := congrArg Fin.val he
    change (if rowNumber i j < 4 then 97 + rowNumber i j else 637 + rowNumber i j) =
      90 + (port e.1 e.2.2).val at hv
    have hp := (port e.1 e.2.2).isLt
    split at hv <;> omega
  rw [or_iff_right hn]
  constructor
  · intro h
    exact padB_inj e.1 i e.2.1 j h.symm
  · rintro ⟨he,hj⟩
    rw [he,hj]

theorem full_empty (T : Finset FullEdge)
    (divisible : ∀ v : Fin 667, 6 ∣ (T.filter (fun e => v ∈ fullEnds e)).card) :
    T = ∅ := by
  have hbase : T.toLeft = ∅ := by
    by_contra hn
    obtain ⟨v,hv,hd⟩ := no_divisible T.toLeft (Finset.nonempty_iff_ne_empty.mpr hn)
    exact hd ((degree_base T v hv) ▸ divisible (liftCore v))
  have hpad : T.toRight = ∅ := padding_empty _ (fun v => by
      have hh := divisible (padA v)
      rw [degree_pad T hbase] at hh
      simpa only [pad_l_mem, padLeftDegree] using hh)
    (fun i j => by
      have hh := divisible (padB i j)
      rw [degree_pad T hbase] at hh
      simpa only [pad_r_mem, padRightDegree] using hh)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  cases e with
  | inl e => simpa [hbase] using (Finset.mem_toLeft.mpr he)
  | inr e => simpa [hpad] using (Finset.mem_toRight.mpr he)

theorem full_card : Fintype.card FullEdge = 3336 := by
  change Fintype.card (Edge ⊕ PadEdge) = 3336
  rw [Fintype.card_sum, card_edge]
  decide

/-! Each edge has one endpoint of each color, with no repeats. -/

def basePair (q : ℕ × ℕ) : ℕ × ℕ := (bg q.1).getD q.2 (0,0)

def baseTags : List (ℕ × ℕ) :=
  (List.range 76).flatMap (fun j => (List.range (gsz j)).map (fun t => (j,t)))

def sortLowBits : ℕ → List ℕ → List ℕ
  | 0, keys => keys
  | n + 1, keys =>
    let rows := sortLowBits n keys
    rows.filter (fun key => !key.testBit n) ++ rows.filter (fun key => key.testBit n)

lemma sortLowBits_perm (n : ℕ) (keys : List ℕ) : (sortLowBits n keys).Perm keys := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (List.filter _ _ ++ List.filter _ _).Perm keys
    exact List.perm_append_comm.trans ((List.filter_append_perm (fun k => k.testBit n) _).trans ih)

lemma nodupBase : (baseTags.map basePair).Nodup := by
  let code (p : ℕ × ℕ) := 116 * p.1 + p.2
  let keys := (baseTags.map basePair).map code
  let sorted := sortLowBits 15 keys
  have hs : List.IsChain (· < ·) sorted := by decide +kernel
  have hn : sorted.Nodup :=
    (List.isChain_iff_pairwise.mp hs).imp (fun h => Nat.ne_of_lt h)
  exact List.Nodup.of_map code ((sortLowBits_perm 15 keys).nodup_iff.mp hn)

lemma tag_mem (j t : ℕ) (hj : j < 76) (ht : t < gsz j) :
    (j,t) ∈ baseTags := by
  unfold baseTags
  apply List.mem_flatMap.mpr
  exact ⟨j,List.mem_range.mpr hj,List.mem_map.mpr ⟨t,List.mem_range.mpr ht,rfl⟩⟩

lemma privateBase (j t : ℕ) (hj : j < 76) (ht : t < gsz j) :
    (basePair (j,t)).1 < 15 ∨ 26 ≤ (basePair (j,t)).1 ∨ 26 ≤ (basePair (j,t)).2 :=
  (by decide +kernel : ∀ j < 76, ∀ t < gsz j,
    (basePair (j,t)).1 < 15 ∨ 26 ≤ (basePair (j,t)).1 ∨ 26 ≤ (basePair (j,t)).2) j hj t ht

lemma coord_emb_lt (c a : ℕ) (hc : c < 6) (ha : a < 15) : emb c a < 90 := by
  simp [emb, ha]
  omega

lemma inner_emb_ge (c a : ℕ) (h : 26 ≤ a) : 101 ≤ emb c a := by
  unfold emb
  split_ifs <;> omega

lemma corePair_injective : Function.Injective (fun e : Edge => (endA e, endB e)) := by
  rintro ⟨c,j,t⟩ ⟨c',j',t'⟩ eq
  let a := basePair (j.val,t.val)
  let a' := basePair (j'.val,t'.val)
  have he₁ : emb c.val a.1 = emb c'.val a'.1 := congrArg Prod.fst eq
  have he₂ : emb c.val a.2 = emb c'.val a'.2 := congrArg Prod.snd eq
  have hb : a.1 < 116 ∧ a.2 < 116 := by
    have h := bg_valid j.val j.isLt _ (getD_mem' (bg j.val) (0,0) t.val t.isLt)
    exact ⟨h.1,h.2.1⟩
  have hb' : a'.1 < 116 ∧ a'.2 < 116 := by
    have h := bg_valid j'.val j'.isLt _ (getD_mem' (bg j'.val) (0,0) t'.val t'.isLt)
    exact ⟨h.1,h.2.1⟩
  have hcopy : c = c' := by
    have go (x y : ℕ) (hx : x < 116) (hy : y < 116) (h : 26 ≤ x)
        (he : emb c.val x = emb c'.val y) : c = c' := by
      have hp := inner_emb_ge c.val x h
      have hp' := emb_lt c.val x c.isLt hx
      have ha := (emb_inner _ _ _ hp hp' c.isLt hx).mp rfl
      have ha' := (emb_inner _ _ _ hp hp' c'.isLt hy).mp he
      exact Fin.ext (ha.1.trans ha'.1.symm)
    rcases privateBase j.val t.val j.isLt t.isLt with h | h | h
    · have ha_lt : a.1 < 15 := h
      have hleft := coord_emb_lt c.val a.1 c.isLt ha_lt
      have hright : a'.1 < 15 := by
        have hemb : emb c'.val a'.1 < 90 := he₁ ▸ hleft
        unfold emb at hemb
        split_ifs at hemb <;> omega
      apply Fin.ext
      simp [emb, ha_lt, hright] at he₁
      omega
    · exact go _ _ hb.1 hb'.1 h he₁
    · exact go _ _ hb.2 hb'.2 h he₂
  subst c'
  have ha : a = a' := Prod.ext (emb_inj _ _ _ c.isLt hb.1 hb'.1 he₁)
    (emb_inj _ _ _ c.isLt hb.2 hb'.2 he₂)
  have hidx := List.inj_on_of_nodup_map nodupBase (tag_mem j.val t.val j.isLt t.isLt)
    (tag_mem j'.val t'.val j'.isLt t'.isLt) ha
  have hj : j = j' := Fin.ext (congrArg Prod.fst hidx)
  subst j'
  have ht : t = t' := Fin.ext (congrArg Prod.snd hidx)
  subst t'
  rfl

lemma core_private (e : Edge) : endA e < 90 ∨ 101 ≤ endA e ∨ 101 ≤ endB e := by
  rcases e with ⟨c,j,t⟩
  rcases privateBase j.val t.val j.isLt t.isLt with h | h | h
  · exact Or.inl (coord_emb_lt c.val _ c.isLt h)
  · exact Or.inr (Or.inl (inner_emb_ge c.val _ h))
  · exact Or.inr (Or.inr (inner_emb_ge c.val _ h))

lemma ordered_injective : Function.Injective (fun e => (fullA e,fullB e)) := by
  intro e f h
  cases e with
  | inl e =>
    cases f with
    | inl f =>
      apply congrArg Sum.inl
      apply corePair_injective
      exact Prod.ext (congrArg (fun q => (Prod.fst q).val) h) (congrArg (fun q => (Prod.snd q).val) h)
    | inr f =>
      exfalso
      have ha := congrArg (fun q => (Prod.fst q).val) h
      have hb := congrArg (fun q => (Prod.snd q).val) h
      change endA e = 90 + (port f.1 f.2.2).val at ha
      change endB e = (if rowNumber f.1 f.2.1 < 4 then 97 + rowNumber f.1 f.2.1
        else 637 + rowNumber f.1 f.2.1) at hb
      have hv := (port f.1 f.2.2).isLt
      have hb' := endB_lt e
      rcases core_private e with hp | hp | hp
      · omega
      · omega
      · split at hb <;> omega
  | inr e =>
    cases f with
    | inl f =>
      exfalso
      have ha := congrArg (fun q => (Prod.fst q).val) h.symm
      have hb := congrArg (fun q => (Prod.snd q).val) h.symm
      change endA f = 90 + (port e.1 e.2.2).val at ha
      change endB f = (if rowNumber e.1 e.2.1 < 4 then 97 + rowNumber e.1 e.2.1
        else 637 + rowNumber e.1 e.2.1) at hb
      have hv := (port e.1 e.2.2).isLt
      have hb' := endB_lt f
      rcases core_private f with hp | hp | hp
      · omega
      · omega
      · split at hb <;> omega
    | inr f =>
      apply congrArg Sum.inr
      rcases e with ⟨i,j,k⟩
      rcases f with ⟨i',j',k'⟩
      have hb : padB i j = padB i' j' := congrArg Prod.snd h
      obtain ⟨hi,hj⟩ := padB_inj i i' j j' hb
      subst i' j'
      have ha : 90 + (port i k).val = 90 + (port i k').val :=
        congrArg (fun p => (Prod.fst p).val) h
      have hk : k = k' := port_injective i (Fin.ext (Nat.add_left_cancel ha))
      subst k'
      rfl

-- Filled in from the right endpoints of the one-copy certificate.
def baseRight (v : ℕ) : Bool :=
  if v < 26 then decide (22 ≤ v) else ([27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 100, 101, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115] : List ℕ).contains v

def rightColor (v : Fin 667) : Bool :=
  if v.val < 97 then false
  else if v.val < 101 then true
  else if v.val < 641 then baseRight (26 + (v.val - 101) % 90)
  else true

lemma emb_color (c a : ℕ) (hc : c < 6) (ha : a < 116) :
    rightColor ⟨emb c a, (emb_lt c a hc ha).trans (by decide)⟩ = baseRight a := by
  unfold rightColor
  change (if emb c a < 97 then false else if emb c a < 101 then true
    else if emb c a < 641 then baseRight (26 + (emb c a - 101) % 90)
    else true) = baseRight a
  unfold emb
  split_ifs with h₁ h₂ h₃ h₄ h₅ <;> try omega
  · unfold baseRight
    have h26 : a < 26 := by omega
    have h22 : ¬ 22 ≤ a := by omega
    simp [h26,h22]
  · unfold baseRight
    have h26 : a < 26 := by omega
    have h22 : ¬ 22 ≤ a := by omega
    simp [h26,h22]
  · unfold baseRight
    have h26 : a < 26 := by omega
    have h22 : 22 ≤ a := by omega
    simp [h26,h22]
  · congr 1
    omega

lemma base_colors : ∀ j < 76, ∀ t < gsz j,
    baseRight (basePair (j,t)).1 = false ∧ baseRight (basePair (j,t)).2 = true := by
  decide +kernel

lemma colors (e : FullEdge) : rightColor (fullA e) = false ∧ rightColor (fullB e) = true := by
  cases e with
  | inl e =>
    rcases e with ⟨c,j,t⟩
    have he := bg_valid j.val j.isLt _ (getD_mem' (bg j.val) (0,0) t.val t.isLt)
    exact ⟨(emb_color c.val _ c.isLt he.1).trans (base_colors j.val j.isLt t.val t.isLt).1,
      (emb_color c.val _ c.isLt he.2.1).trans (base_colors j.val j.isLt t.val t.isLt).2⟩
  | inr e =>
    rcases e with ⟨i,j,k⟩
    have hv := (port i k).isLt
    constructor
    · change (if 90 + (port i k).val < 97 then false else _) = false
      have h : 90 + (port i k).val < 97 := by omega
      simp only [h, ite_true]
    · change rightColor (padB i j) = true
      unfold rightColor padB
      simp only
      split_ifs <;> first | rfl | omega

lemma ends_injective : Function.Injective fullEnds := by
  intro e f h
  change s((fullA e, fullB e).1, (fullA e, fullB e).2) =
    s((fullA f, fullB f).1, (fullA f, fullB f).2) at h
  rcases Sym2.mk_eq_mk_iff.mp h with heq | hswap
  · exact ordered_injective heq
  · have hcolor := congrArg (fun p => rightColor (Prod.fst p)) hswap
    have he := (colors e).1
    have hf := (colors f).2
    change rightColor (fullA e) = rightColor (fullB f) at hcolor
    simp [he,hf] at hcolor

theorem witness667 :
    Fintype.card (Fin 667) = 667 ∧ Fintype.card FullEdge = 3336 ∧
    Function.Injective fullEnds ∧
    (∀ e, ¬ (fullEnds e).IsDiag) ∧
    (∀ e, rightColor (fullA e) = false ∧ rightColor (fullB e) = true) ∧
    (∀ T : Finset FullEdge, T.Nonempty →
      ∃ v : Fin 667, ¬ 6 ∣ (T.filter (fun e => v ∈ fullEnds e)).card) := by
  refine ⟨by simp, full_card, ends_injective, ?_, colors, ?_⟩
  · intro e he
    have h := congrArg rightColor (Sym2.mk_isDiag_iff.mp he)
    simp [(colors e).1,(colors e).2] at h
  · intro T hT
    by_contra h
    push Not at h
    exact (Finset.nonempty_iff_ne_empty.mp hT) (full_empty T h)

#print axioms witness667

end AFKAbsorbed
