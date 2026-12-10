/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Sym.Sym2

/-!
# A simple bipartite counterexample at modulus six

The degree-six gadgets encode Ning's 76-term sequence after a change of
basis. Six copies share seven left padding vertices and four right padding
vertices. Thirty right padding vertices (including the four already used)
supply the edges of the padding subgraph.
-/

@[expose] public section

namespace AFKBipartite

/-! ### Digit codes and reachability masks -/

/-- Digitwise (base 6, four digits) addition of codes. -/
def addc (a b : ℕ) : ℕ :=
  (a % 6 + b % 6) % 6 + 6 * ((a / 6 % 6 + b / 6 % 6) % 6) +
    36 * ((a / 36 % 6 + b / 36 % 6) % 6) + 216 * ((a / 216 % 6 + b / 216 % 6) % 6)

/-- Reading the four base-6 digits of a code built from digits. -/
lemma comb_dig (u0 u1 u2 u3 : ℕ) (h0 : u0 < 6) (h1 : u1 < 6) (h2 : u2 < 6) (h3 : u3 < 6) :
    (u0 + 6 * u1 + 36 * u2 + 216 * u3) % 6 = u0 ∧
    (u0 + 6 * u1 + 36 * u2 + 216 * u3) / 6 % 6 = u1 ∧
    (u0 + 6 * u1 + 36 * u2 + 216 * u3) / 36 % 6 = u2 ∧
    (u0 + 6 * u1 + 36 * u2 + 216 * u3) / 216 % 6 = u3 := by omega

/-- Every code below `6 ^ 4` is the sum of its four base-6 digits. -/
lemma repr1296 (b : ℕ) (hb : b < 1296) :
    b = b % 6 + 6 * (b / 6 % 6) + 36 * (b / 36 % 6) + 216 * (b / 216 % 6) := by omega

/-- Digitwise sums of codes stay below `6 ^ 4`. -/
lemma addc_lt (a b : ℕ) : addc a b < 1296 := by
  have h0 : (a % 6 + b % 6) % 6 < 6 := Nat.mod_lt _ (by decide)
  have h1 : (a / 6 % 6 + b / 6 % 6) % 6 < 6 := Nat.mod_lt _ (by decide)
  have h2 : (a / 36 % 6 + b / 36 % 6) % 6 < 6 := Nat.mod_lt _ (by decide)
  have h3 : (a / 216 % 6 + b / 216 % 6) % 6 < 6 := Nat.mod_lt _ (by decide)
  unfold addc
  generalize (a % 6 + b % 6) % 6 = u0 at *
  generalize (a / 6 % 6 + b / 6 % 6) % 6 = u1 at *
  generalize (a / 36 % 6 + b / 36 % 6) % 6 = u2 at *
  generalize (a / 216 % 6 + b / 216 % 6) % 6 = u3 at *
  omega

/-- The four digits of `addc a b`. -/
lemma addc_dig (a b : ℕ) :
    addc a b % 6 = (a % 6 + b % 6) % 6 ∧
    addc a b / 6 % 6 = (a / 6 % 6 + b / 6 % 6) % 6 ∧
    addc a b / 36 % 6 = (a / 36 % 6 + b / 36 % 6) % 6 ∧
    addc a b / 216 % 6 = (a / 216 % 6 + b / 216 % 6) % 6 :=
  comb_dig _ _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

/-- The zero code is a left identity for `addc` on codes below `6 ^ 4`. -/
lemma addc_zero_left (b : ℕ) (hb : b < 1296) : addc 0 b = b := by
  have e := repr1296 b hb
  unfold addc
  have h0 : (0 % 6 + b % 6) % 6 = b % 6 := by omega
  have h1 : (0 / 6 % 6 + b / 6 % 6) % 6 = b / 6 % 6 := by omega
  have h2 : (0 / 36 % 6 + b / 36 % 6) % 6 = b / 36 % 6 := by omega
  have h3 : (0 / 216 % 6 + b / 216 % 6) % 6 = b / 216 % 6 := by omega
  rw [h0, h1, h2, h3]
  exact e.symm

/-- One DP step on reachable-set bitmasks. -/
def stepMask (m c : ℕ) : ℕ :=
  (List.range 1296).foldl (fun acc b => if m.testBit b then acc ||| 2 ^ addc b c else acc) m

/-- Folding `stepMask` only ever adds bits to the mask. -/
lemma foldl_mono (m c : ℕ) (l : List ℕ) (acc z : ℕ) (h : acc.testBit z = true) :
    (l.foldl (fun acc b => if m.testBit b then acc ||| 2 ^ addc b c else acc) acc).testBit z
      = true := by
  induction l generalizing acc with
  | nil => simpa using h
  | cons b l ih =>
    simp only [List.foldl_cons]
    apply ih
    split_ifs
    · simp [Nat.testBit_or, h]
    · exact h

/-- The bit `addc b c` is set at the end of the fold whenever the bit `b` is set in `m`. -/
lemma foldl_hit (m c : ℕ) (l : List ℕ) (acc b : ℕ) (hb : b ∈ l) (hm : m.testBit b = true) :
    (l.foldl (fun acc b => if m.testBit b then acc ||| 2 ^ addc b c else acc) acc).testBit
      (addc b c) = true := by
  induction l generalizing acc with
  | nil => simp at hb
  | cons b' l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hb with h | h
    · subst h
      apply foldl_mono
      simp [hm, Nat.testBit_or]
    · exact ih _ h

/-- `stepMask` keeps every bit already present. -/
lemma stepMask_keep (m c b : ℕ) (h : m.testBit b = true) : (stepMask m c).testBit b = true :=
  foldl_mono m c _ _ _ h

/-- `stepMask` sets the bit of `addc b c` whenever the bit `b` is set. -/
lemma stepMask_hit (m c b : ℕ) (hb : b < 1296) (h : m.testBit b = true) :
    (stepMask m c).testBit (addc b c) = true :=
  foldl_hit m c _ _ _ (List.mem_range.mpr hb) h

/-- The bitmask of codes reachable as a sum over a subset of the first `n` terms. -/
def rmask (t : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => stepMask (rmask t k) (t k)

/-- The bitmask of codes reachable as a sum over a nonempty subset of the first `n` terms. -/
def nmask (t : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => stepMask (nmask t k) (t k) ||| 2 ^ addc 0 (t k)

/-- The code of the sum of the chosen terms among the first `n`. -/
def sumc (t : ℕ → ℕ) (x : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if x k then addc (sumc t x k) (t k) else sumc t x k

/-- Sums of codes stay below `6 ^ 4`. -/
lemma sumc_lt (t : ℕ → ℕ) (x : ℕ → Bool) (k : ℕ) : sumc t x k < 1296 := by
  induction k with
  | zero => simp [sumc]
  | succ k ih =>
    simp only [sumc]
    split_ifs
    · exact addc_lt _ _
    · exact ih

/-- Every subset sum of the terms is a set bit of `rmask`. -/
lemma rmask_sound (t : ℕ → ℕ) (x : ℕ → Bool) (k : ℕ) :
    (rmask t k).testBit (sumc t x k) = true := by
  induction k with
  | zero => simp [rmask, sumc]
  | succ k ih =>
    simp only [rmask, sumc]
    split_ifs
    · exact stepMask_hit _ _ _ (sumc_lt t x k) ih
    · exact stepMask_keep _ _ _ ih

/-- A subset with no chosen term sums to the zero code. -/
lemma sumc_zero (t : ℕ → ℕ) (x : ℕ → Bool) (k : ℕ) (h : ∀ j < k, x j = false) :
    sumc t x k = 0 := by
  induction k with
  | zero => simp [sumc]
  | succ k ih =>
    simp only [sumc]
    rw [h k (Nat.lt_succ_self k)]
    simp [ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

/-- Every nonempty subset sum of the terms is a set bit of `nmask`. -/
lemma nmask_sound (t : ℕ → ℕ) (x : ℕ → Bool) (k : ℕ) (hne : ∃ j < k, x j = true)
    (ht : ∀ j < k, t j < 1296) :
    (nmask t k).testBit (sumc t x k) = true := by
  induction k with
  | zero => simp at hne
  | succ k ih =>
    obtain ⟨j, hj, hxj⟩ := hne
    simp only [nmask, sumc]
    by_cases hk : x k = true
    · simp only [hk, ite_true]
      by_cases hex : ∃ j < k, x j = true
      · have := stepMask_hit _ (t k) _ (sumc_lt t x k)
          (ih hex (fun j hj => ht j (Nat.lt_succ_of_lt hj)))
        simp [Nat.testBit_or, this]
      · have hall : ∀ j < k, x j = false := by
          intro j hj
          by_contra h
          exact hex ⟨j, hj, by simpa using h⟩
        have htk := ht k (Nat.lt_succ_self k)
        rw [sumc_zero t x k hall, addc_zero_left _ htk]
        simp [Nat.testBit_or]
    · have hk' : x k = false := by simpa using hk
      simp only [hk]
      have hjk : j < k := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact h
        · subst h; rw [hk'] at hxj; simp at hxj
      have := stepMask_keep (nmask t k) (t k) _
        (ih ⟨j, hjk, hxj⟩ (fun j hj => ht j (Nat.lt_succ_of_lt hj)))
      simp [Nat.testBit_or, this]

/-! ### The sequence and its checked facts -/

/-- Ning’s 76-term zero-sumfree sequence `S′` in `(ℤ/6)^15` (arXiv:2612.06621v1, §4). He
applies the automorphism `u ↦ u + f₁ + f₂ + f₃` to the exponent-six specialization of the
construction of Gao, Geroldinger, Wang and Zeng (arXiv:2611.24775v3, Lemma 3.1 and Theorem 1.1).
The list consists of three blocks of 19 terms on four coordinates each, four terms each on
coordinates `12` and `13`, and eleven terms with coordinate `14` equal to one. -/
def Sp : List (List ℕ) :=
  [[1, 1, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 1, 1, 4, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 4, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 1],
  [5, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 3, 0, 1],
  [0, 5, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 3, 0, 1],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 2, 0, 1],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 2, 0, 1],
  [0, 0, 0, 1, 5, 1, 0, 0, 0, 0, 0, 1, 0, 3, 1],
  [0, 0, 0, 1, 0, 5, 1, 0, 0, 0, 0, 1, 0, 3, 1],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 1],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 1],
  [0, 0, 0, 1, 0, 0, 0, 1, 5, 1, 0, 0, 0, 0, 1],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 5, 1, 0, 0, 0, 1]]

/-- Coordinate `i` of the term `j` of `Sp`. -/
def sp (j i : ℕ) : ℕ := (Sp.getD j []).getD i 0

/-- The base-6 code of the four coordinates of block `b` of the term `j`. -/
def bcode (b j : ℕ) : ℕ :=
  sp j (4 * b) + 6 * sp j (4 * b + 1) + 36 * sp j (4 * b + 2) + 216 * sp j (4 * b + 3)

/-- The code of the `k`th term of the first block, the pattern shared by the three blocks. -/
def wt (k : ℕ) : ℕ := bcode 0 k

/-- The digitwise negative of a code. -/
def negc (c : ℕ) : ℕ :=
  (6 - c % 6) % 6 + 6 * ((6 - c / 6 % 6) % 6) + 36 * ((6 - c / 36 % 6) % 6) +
    216 * ((6 - c / 216 % 6) % 6)

/-- The code of block `b` of the subset `m` of the eleven final terms. -/
def usum (b m : ℕ) : ℕ := sumc (fun k => bcode b (65 + k)) (fun k => m.testBit k) 11

/-- The sum of coordinate `12 + j` over the subset `m` of the eleven final terms. -/
def ufs (j m : ℕ) : ℕ := ∑ k ∈ Finset.range 11, if m.testBit k then sp (65 + k) (12 + j) else 0

/-- The number of final terms in the subset `m`. -/
def popc (m : ℕ) : ℕ := ∑ k ∈ Finset.range 11, if m.testBit k then 1 else 0

/-- The reach mask of the block pattern `wt`. -/
def Rw : ℕ := rmask wt 19

/-- A subset `m` of the eleven final terms passes if the negative of each block code of its sum is
reachable by the block pattern `wt`, and the sums on coordinates `12` and `13` are not `1` mod 6. -/
def okm (m : ℕ) : Bool :=
  Rw.testBit (negc (usum 0 m)) && Rw.testBit (negc (usum 1 m)) &&
    Rw.testBit (negc (usum 2 m)) && decide (ufs 0 m % 6 ≠ 1) && decide (ufs 1 m % 6 ≠ 1)

/-- All entries of `Sp` are residues mod 6. -/
theorem sp_lt : ∀ j < 76, ∀ i < 15, sp j i < 6 := by decide +kernel

/-- `Sp` has 76 terms. -/
theorem Sp_len : Sp.length = 76 := by decide +kernel

/-- The three blocks of 19 terms carry the same pattern `wt`. -/
theorem wt_block : ∀ b < 3, ∀ k < 19, bcode b (19 * b + k) = wt k := by decide +kernel

/-- Block terms vanish outside their own four coordinates. -/
theorem wt_zero : ∀ b < 3, ∀ k < 19, ∀ i < 15, (i < 4 * b ∨ 4 * b + 4 ≤ i) →
    sp (19 * b + k) i = 0 := by decide +kernel

/-- The terms `57` to `60` are unit vectors on coordinate `12`. -/
theorem f1_row : ∀ k < 4, ∀ i < 15, sp (57 + k) i = if i = 12 then 1 else 0 := by decide +kernel

/-- The terms `61` to `64` are unit vectors on coordinate `13`. -/
theorem f2_row : ∀ k < 4, ∀ i < 15, sp (61 + k) i = if i = 13 then 1 else 0 := by decide +kernel

/-- The eleven final terms have coordinate `14` equal to one. -/
theorem u_one : ∀ k < 11, sp (65 + k) 14 = 1 := by decide +kernel

/-- All earlier terms have coordinate `14` equal to zero. -/
theorem u_zero : ∀ j < 65, sp j 14 = 0 := by decide +kernel

/-- No nonempty subset of the block pattern sums to zero. -/
theorem wt_nz : (nmask wt 19).testBit 0 = false := by decide +kernel

/-- No six-element subset of the final terms passes the completion check. -/
theorem ucheck : ∀ m < 2048, popc m = 6 → okm m = false := by decide +kernel

/-! ### Digit arithmetic for the main sum -/

/-- The contribution of term `j` to coordinate `i` when it is selected by `x`. -/
def fx (x : ℕ → Bool) (i j : ℕ) : ℕ := if x j then sp j i else 0

/-- One digit step of the code arithmetic: `P = (p + q) % 6` and `p = A % 6` give
`P = (A + q) % 6`. -/
lemma dstep (P p q A : ℕ) (a : P = (p + q) % 6) (h : p = A % 6) : P = (A + q) % 6 := by
  subst h; omega

/-- The digits of `sumc` are the digitwise sums of the chosen terms. -/
lemma sumc_dig (t : ℕ → ℕ) (x : ℕ → Bool) (k : ℕ) :
    sumc t x k % 6 = (∑ j ∈ Finset.range k, if x j then t j % 6 else 0) % 6 ∧
    sumc t x k / 6 % 6 = (∑ j ∈ Finset.range k, if x j then t j / 6 % 6 else 0) % 6 ∧
    sumc t x k / 36 % 6 = (∑ j ∈ Finset.range k, if x j then t j / 36 % 6 else 0) % 6 ∧
    sumc t x k / 216 % 6 = (∑ j ∈ Finset.range k, if x j then t j / 216 % 6 else 0) % 6 := by
  induction k with
  | zero => simp [sumc]
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    obtain ⟨a0, a1, a2, a3⟩ := addc_dig (sumc t x k) (t k)
    simp only [sumc, Finset.sum_range_succ]
    cases hx : x k
    · simp only [Bool.false_eq_true, ite_false, add_zero]
      exact ⟨h0, h1, h2, h3⟩
    · simp only [ite_true]
      exact ⟨dstep _ _ _ _ a0 h0, dstep _ _ _ _ a1 h1, dstep _ _ _ _ a2 h2, dstep _ _ _ _ a3 h3⟩

/-- The index range `[0, 76)` splits into the three blocks of 19 terms, the four terms on
coordinate `12`, the four terms on coordinate `13` and the eleven final terms. -/
lemma split76 (f : ℕ → ℕ) : ∑ j ∈ Finset.range 76, f j =
    ∑ b ∈ Finset.range 3, ∑ k ∈ Finset.range 19, f (19 * b + k) +
    ∑ j ∈ Finset.range 4, f (57 + j) + ∑ j ∈ Finset.range 4, f (61 + j) +
    ∑ j ∈ Finset.range 11, f (65 + j) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceMul]
  omega

/-- The digits of `bcode`. -/
lemma bcode_dig (b j : ℕ) (hb : b < 3) (hj : j < 76) :
    bcode b j % 6 = sp j (4 * b) ∧ bcode b j / 6 % 6 = sp j (4 * b + 1) ∧
    bcode b j / 36 % 6 = sp j (4 * b + 2) ∧ bcode b j / 216 % 6 = sp j (4 * b + 3) := by
  have e0 := sp_lt j hj (4 * b) (by omega)
  have e1 := sp_lt j hj (4 * b + 1) (by omega)
  have e2 := sp_lt j hj (4 * b + 2) (by omega)
  have e3 := sp_lt j hj (4 * b + 3) (by omega)
  unfold bcode
  omega

/-- The digits of the code of a segment of block `b` are the coordinate sums of the selected
terms. -/
lemma seg_dig (b a n : ℕ) (hb : b < 3) (hn : a + n ≤ 76) (y x : ℕ → Bool) (t : ℕ → ℕ)
    (ht : ∀ k < n, t k = bcode b (a + k)) (hy : ∀ k < n, y k = x (a + k)) :
    sumc t y n % 6 = (∑ k ∈ Finset.range n, fx x (4 * b) (a + k)) % 6 ∧
    sumc t y n / 6 % 6 = (∑ k ∈ Finset.range n, fx x (4 * b + 1) (a + k)) % 6 ∧
    sumc t y n / 36 % 6 = (∑ k ∈ Finset.range n, fx x (4 * b + 2) (a + k)) % 6 ∧
    sumc t y n / 216 % 6 = (∑ k ∈ Finset.range n, fx x (4 * b + 3) (a + k)) % 6 := by
  obtain ⟨e0, e1, e2, e3⟩ := sumc_dig t y n
  have hk : ∀ k, k ∈ Finset.range n → k < n := fun k hk => Finset.mem_range.mp hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0]; congr 1; apply Finset.sum_congr rfl; intro k hk'
    have hk := hk k hk'
    have := (bcode_dig b (a + k) hb (by omega)).1
    simp only [fx, hy k hk, ht k hk, this]
  · rw [e1]; congr 1; apply Finset.sum_congr rfl; intro k hk'
    have hk := hk k hk'
    have := (bcode_dig b (a + k) hb (by omega)).2.1
    simp only [fx, hy k hk, ht k hk, this]
  · rw [e2]; congr 1; apply Finset.sum_congr rfl; intro k hk'
    have hk := hk k hk'
    have := (bcode_dig b (a + k) hb (by omega)).2.2.1
    simp only [fx, hy k hk, ht k hk, this]
  · rw [e3]; congr 1; apply Finset.sum_congr rfl; intro k hk'
    have hk := hk k hk'
    have := (bcode_dig b (a + k) hb (by omega)).2.2.2
    simp only [fx, hy k hk, ht k hk, this]

/-- A segment on which the coordinate `i` of every term vanishes contributes zero to that sum. -/
lemma seg_zero (x : ℕ → Bool) (i a n : ℕ) (h : ∀ k < n, sp (a + k) i = 0) :
    ∑ k ∈ Finset.range n, fx x i (a + k) = 0 :=
  Finset.sum_eq_zero (fun k hk => by simp [fx, h k (Finset.mem_range.mp hk)])

/-- Bit mask of a selection of the first `n` positions. -/
def mk (y : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => mk y n ||| (if y n then 2 ^ n else 0)

/-- Reading a bit of `mk`. -/
lemma mk_testBit (y : ℕ → Bool) (n k : ℕ) :
    (mk y n).testBit k = (decide (k < n) && y k) := by
  induction n with
  | zero => simp [mk]
  | succ n ih =>
    simp only [mk, Nat.testBit_or, ih]
    by_cases hk : k = n
    · subst hk
      cases hy : y k <;> simp [Nat.testBit_two_pow_self]
    · have h2 : (2 ^ n).testBit k = false := Nat.testBit_two_pow_of_ne (Ne.symm hk)
      have h3 : (k < n + 1) ↔ (k < n) := by omega
      cases hy : y n <;> simp [h2, h3]

/-- `mk` is below `2 ^ 11`. -/
lemma mk_lt (y : ℕ → Bool) (n : ℕ) : mk y n < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [mk_testBit]
  simp [Nat.not_lt.mpr hi]

/-! ### Zero-sumfreeness of the sequence -/

/-- Block pattern codes are below `6 ^ 4`. -/
theorem wt_lt : ∀ k < 19, wt k < 1296 := by decide +kernel

/-- The negative of the zero code is the zero code. -/
lemma negc_zero : negc 0 = 0 := by decide

/-- Digit helper: if `p` and `q` are residues of `A` and `B` and `A + B` is divisible by `6`
then so is `p + q`. -/
lemma dd (p q A B : ℕ) (ha : p = A % 6) (hb : q = B % 6) (e : (A + B) % 6 = 0) :
    (p + q) % 6 = 0 := by omega

/-- Digit helper for `negc_eq`. -/
lemma dneg (s u : ℕ) (hs : s < 6) (hu : u < 6) (h : (s + u) % 6 = 0) : s = (6 - u) % 6 := by
  omega

/-- If `s < 6 ^ 4` and `s` and `u` add to zero digitwise then `s` is `negc u`. -/
lemma negc_eq (s u : ℕ) (hs : s < 1296) (d0 : (s % 6 + u % 6) % 6 = 0)
    (d1 : (s / 6 % 6 + u / 6 % 6) % 6 = 0) (d2 : (s / 36 % 6 + u / 36 % 6) % 6 = 0)
    (d3 : (s / 216 % 6 + u / 216 % 6) % 6 = 0) : s = negc u := by
  have rs := repr1296 s hs
  have m0 : ∀ v : ℕ, v % 6 < 6 := fun v => Nat.mod_lt _ (by decide)
  have e0 := dneg (s % 6) (u % 6) (m0 _) (m0 _) d0
  have e1 := dneg (s / 6 % 6) (u / 6 % 6) (m0 _) (m0 _) d1
  have e2 := dneg (s / 36 % 6) (u / 36 % 6) (m0 _) (m0 _) d2
  have e3 := dneg (s / 216 % 6) (u / 216 % 6) (m0 _) (m0 _) d3
  unfold negc
  rw [← e0, ← e1, ← e2, ← e3]
  exact rs


/-- A sum of at most four unit terms cannot cancel a coordinate sum that is `1` mod 6. -/
lemma ufs_ne (S V : ℕ) (hS : S ≤ 4) (h : (S + V) % 6 = 0) : V % 6 ≠ 1 := by omega

/-- A count of at most 11 that is divisible by 6 is 0 or 6. -/
lemma pc6 (p : ℕ) (hp : p ≤ 11) (h : p % 6 = 0) : p = 0 ∨ p = 6 := by omega

/-- A sum of at most four unit terms that cancels a zero residue is itself zero. -/
lemma zero_of (S V : ℕ) (hS : S ≤ 4) (hV : V = 0) (h : (S + V) % 6 = 0) : S = 0 := by omega

/-- The sequence `Sp` is zero-sumfree: a selection whose coordinate sums are all divisible by
`6` selects nothing. -/
theorem zsf (x : ℕ → Bool)
    (h : ∀ i < 15, (∑ j ∈ Finset.range 76, fx x i j) % 6 = 0) : ∀ j < 76, x j = false := by
  have hs : ∀ i < 15, (∑ b ∈ Finset.range 3, ∑ k ∈ Finset.range 19, fx x i (19 * b + k) +
      ∑ j ∈ Finset.range 4, fx x i (57 + j) + ∑ j ∈ Finset.range 4, fx x i (61 + j) +
      ∑ j ∈ Finset.range 11, fx x i (65 + j)) % 6 = 0 := by
    intro i hi; rw [← split76 (fx x i)]; exact h i hi
  -- the three block coordinates systems
  have hblk : ∀ b < 3, ∀ d < 4,
      (∑ k ∈ Finset.range 19, fx x (4 * b + d) (19 * b + k) +
        ∑ k ∈ Finset.range 11, fx x (4 * b + d) (65 + k)) % 6 = 0 := by
    intro b hb d hd
    have h0 := hs (4 * b + d) (by omega)
    have hW : ∑ b' ∈ Finset.range 3, ∑ k ∈ Finset.range 19, fx x (4 * b + d) (19 * b' + k)
        = ∑ k ∈ Finset.range 19, fx x (4 * b + d) (19 * b + k) := by
      apply Finset.sum_eq_single_of_mem b (Finset.mem_range.mpr hb)
      intro b' hb' hne
      exact seg_zero x _ _ _ (fun k hk => wt_zero b' (Finset.mem_range.mp hb') k hk _ (by omega)
        (by omega))
    have hF1 : ∑ j ∈ Finset.range 4, fx x (4 * b + d) (57 + j) = 0 :=
      seg_zero x _ _ _ (fun k hk => by rw [f1_row k hk _ (by omega)]; simp; omega)
    have hF2 : ∑ j ∈ Finset.range 4, fx x (4 * b + d) (61 + j) = 0 :=
      seg_zero x _ _ _ (fun k hk => by rw [f2_row k hk _ (by omega)]; simp; omega)
    rw [hW, hF1, hF2] at h0
    simpa using h0
  have hF0 : (∑ k ∈ Finset.range 4, fx x 12 (57 + k) +
      ∑ k ∈ Finset.range 11, fx x 12 (65 + k)) % 6 = 0 := by
    have h0 := hs 12 (by omega)
    have hW : ∑ b' ∈ Finset.range 3, ∑ k ∈ Finset.range 19, fx x 12 (19 * b' + k) = 0 :=
      Finset.sum_eq_zero (fun b' hb' => seg_zero x _ _ _ (fun k hk =>
        wt_zero b' (Finset.mem_range.mp hb') k hk _ (by omega)
          (by have := Finset.mem_range.mp hb'; omega)))
    have hF2 : ∑ j ∈ Finset.range 4, fx x 12 (61 + j) = 0 :=
      seg_zero x _ _ _ (fun k hk => by rw [f2_row k hk _ (by omega)]; simp)
    rw [hW, hF2] at h0
    simpa using h0
  have hF1 : (∑ k ∈ Finset.range 4, fx x 13 (61 + k) +
      ∑ k ∈ Finset.range 11, fx x 13 (65 + k)) % 6 = 0 := by
    have h0 := hs 13 (by omega)
    have hW : ∑ b' ∈ Finset.range 3, ∑ k ∈ Finset.range 19, fx x 13 (19 * b' + k) = 0 :=
      Finset.sum_eq_zero (fun b' hb' => seg_zero x _ _ _ (fun k hk =>
        wt_zero b' (Finset.mem_range.mp hb') k hk _ (by omega)
          (by have := Finset.mem_range.mp hb'; omega)))
    have hF1 : ∑ j ∈ Finset.range 4, fx x 13 (57 + j) = 0 :=
      seg_zero x _ _ _ (fun k hk => by rw [f1_row k hk _ (by omega)]; simp)
    rw [hW, hF1] at h0
    simpa using h0
  have hU : (∑ k ∈ Finset.range 11, fx x 14 (65 + k)) % 6 = 0 := by
    have h0 := hs 14 (by omega)
    have hW : ∑ b' ∈ Finset.range 3, ∑ k ∈ Finset.range 19, fx x 14 (19 * b' + k) = 0 :=
      Finset.sum_eq_zero (fun b' hb' => seg_zero x _ _ _ (fun k hk =>
        wt_zero b' (Finset.mem_range.mp hb') k hk _ (by omega)
          (by have := Finset.mem_range.mp hb'; omega)))
    have hF1 : ∑ j ∈ Finset.range 4, fx x 14 (57 + j) = 0 :=
      seg_zero x _ _ _ (fun k hk => by rw [f1_row k hk _ (by omega)]; simp)
    have hF2 : ∑ j ∈ Finset.range 4, fx x 14 (61 + j) = 0 :=
      seg_zero x _ _ _ (fun k hk => by rw [f2_row k hk _ (by omega)]; simp)
    rw [hW, hF1, hF2] at h0
    simpa using h0
  -- the mask of the selection on the u-terms
  let m : ℕ := mk (fun k => x (65 + k)) 11
  have hm : ∀ k < 11, m.testBit k = x (65 + k) := by
    intro k hk; simp [m, mk_testBit, hk]
  have hm2 : m < 2048 := by
    have := mk_lt (fun k => x (65 + k)) 11; simpa using this
  have hcU : ∑ k ∈ Finset.range 11, fx x 14 (65 + k) = popc m := by
    unfold popc
    apply Finset.sum_congr rfl
    intro k hk
    have hk := Finset.mem_range.mp hk
    simp [fx, hm k hk, u_one k hk]
  have hufs0 : ufs 0 m = ∑ k ∈ Finset.range 11, fx x 12 (65 + k) := by
    unfold ufs
    apply Finset.sum_congr rfl
    intro k hk
    simp [fx, hm k (Finset.mem_range.mp hk)]
  have hufs1 : ufs 1 m = ∑ k ∈ Finset.range 11, fx x 13 (65 + k) := by
    unfold ufs
    apply Finset.sum_congr rfl
    intro k hk
    simp [fx, hm k (Finset.mem_range.mp hk)]
  have hle : ∀ (p : ℕ → Prop) [DecidablePred p] (n : ℕ),
      (∑ k ∈ Finset.range n, if p k then 1 else 0) ≤ n := by
    intro p _ n
    calc (∑ k ∈ Finset.range n, if p k then 1 else 0) ≤ ∑ k ∈ Finset.range n, 1 :=
          Finset.sum_le_sum (fun k _ => by split_ifs <;> simp)
      _ = n := by simp
  have hpopc_le : popc m ≤ 11 := by unfold popc; exact hle (fun k => m.testBit k = true) 11
  -- block equations
  have hblock : ∀ b < 3, sumc wt (fun k => x (19 * b + k)) 19 = negc (usum b m) := by
    intro b hb
    obtain ⟨a0, a1, a2, a3⟩ := seg_dig b (19 * b) 19 hb (by omega) (fun k => x (19 * b + k)) x wt
      (fun k hk => (wt_block b hb k hk).symm) (fun k _ => rfl)
    obtain ⟨u0, u1, u2, u3⟩ := seg_dig b 65 11 hb (by omega) (fun k => m.testBit k) x
      (fun k => bcode b (65 + k)) (fun k _ => rfl) (fun k hk => hm k hk)
    have e0 := hblk b hb 0 (by omega)
    have e1 := hblk b hb 1 (by omega)
    have e2 := hblk b hb 2 (by omega)
    have e3 := hblk b hb 3 (by omega)
    simp only [add_zero] at e0
    exact negc_eq _ _ (sumc_lt wt (fun k => x (19 * b + k)) 19) (dd _ _ _ _ a0 u0 e0)
      (dd _ _ _ _ a1 u1 e1) (dd _ _ _ _ a2 u2 e2) (dd _ _ _ _ a3 u3 e3)
  have hf1 : ∀ k < 4, fx x 12 (57 + k) = if x (57 + k) then 1 else 0 := by
    intro k hk; simp [fx, f1_row k hk 12 (by omega)]
  have hf2 : ∀ k < 4, fx x 13 (61 + k) = if x (61 + k) then 1 else 0 := by
    intro k hk; simp [fx, f2_row k hk 13 (by omega)]
  have hS1le : ∑ k ∈ Finset.range 4, fx x 12 (57 + k) ≤ 4 := by
    calc _ ≤ ∑ k ∈ Finset.range 4, 1 := Finset.sum_le_sum (fun k hk => by
          rw [hf1 k (Finset.mem_range.mp hk)]; split_ifs <;> simp)
      _ = 4 := by simp
  have hS2le : ∑ k ∈ Finset.range 4, fx x 13 (61 + k) ≤ 4 := by
    calc _ ≤ ∑ k ∈ Finset.range 4, 1 := Finset.sum_le_sum (fun k hk => by
          rw [hf2 k (Finset.mem_range.mp hk)]; split_ifs <;> simp)
      _ = 4 := by simp
  have hcU6 : popc m = 0 ∨ popc m = 6 := by
    have := hU; rw [hcU] at this; exact pc6 _ hpopc_le this
  rcases hcU6 with h0 | h6
  · -- no u-term selected
    have hu : ∀ k < 11, x (65 + k) = false := by
      intro k hk
      have h0' : ∑ k ∈ Finset.range 11, fx x 14 (65 + k) = 0 := by rw [hcU]; exact h0
      have := (Finset.sum_eq_zero_iff.mp h0') k (Finset.mem_range.mpr hk)
      simpa [fx, u_one k hk] using this
    have usum0 : ∀ b, usum b m = 0 := by
      intro b
      unfold usum
      apply sumc_zero
      intro k hk
      show m.testBit k = false
      rw [hm k hk]; exact hu k hk
    have hblk0 : ∀ b < 3, ∀ k < 19, x (19 * b + k) = false := by
      intro b hb k hk
      by_contra hne
      have hne' : ∃ j < 19, (fun k => x (19 * b + k)) j = true :=
        ⟨k, hk, by simpa using hne⟩
      have := nmask_sound wt (fun k => x (19 * b + k)) 19 hne' (fun j hj => wt_lt j hj)
      rw [hblock b hb, usum0 b, negc_zero, wt_nz] at this
      exact absurd this (by decide)
    have hF1z : ∀ k < 4, x (57 + k) = false := by
      have hV : ∑ k ∈ Finset.range 11, fx x 12 (65 + k) = 0 :=
        Finset.sum_eq_zero (fun k hk => by simp [fx, hu k (Finset.mem_range.mp hk)])
      have hS : ∑ k ∈ Finset.range 4, fx x 12 (57 + k) = 0 := zero_of _ _ hS1le hV hF0
      intro k hk
      have := (Finset.sum_eq_zero_iff.mp hS) k (Finset.mem_range.mpr hk)
      simpa [fx, f1_row k hk 12 (by omega)] using this
    have hF2z : ∀ k < 4, x (61 + k) = false := by
      have hV : ∑ k ∈ Finset.range 11, fx x 13 (65 + k) = 0 :=
        Finset.sum_eq_zero (fun k hk => by simp [fx, hu k (Finset.mem_range.mp hk)])
      have hS : ∑ k ∈ Finset.range 4, fx x 13 (61 + k) = 0 := zero_of _ _ hS2le hV hF1
      intro k hk
      have := (Finset.sum_eq_zero_iff.mp hS) k (Finset.mem_range.mpr hk)
      simpa [fx, f2_row k hk 13 (by omega)] using this
    intro j hj
    by_cases h1 : j < 57
    · have := hblk0 (j / 19) (by omega) (j % 19) (Nat.mod_lt _ (by omega))
      rwa [show 19 * (j / 19) + j % 19 = j by omega] at this
    · by_cases h2 : j < 61
      · have := hF1z (j - 57) (by omega)
        rwa [show 57 + (j - 57) = j by omega] at this
      · by_cases h3 : j < 65
        · have := hF2z (j - 61) (by omega)
          rwa [show 61 + (j - 61) = j by omega] at this
        · have := hu (j - 65) (by omega)
          rwa [show 65 + (j - 65) = j by omega] at this
  · -- six u-terms selected: impossible
    exfalso
    have hok := ucheck m hm2 h6
    have r : ∀ b < 3, Rw.testBit (negc (usum b m)) = true := by
      intro b hb
      rw [← hblock b hb]
      exact rmask_sound wt _ 19
    have hu0 : ufs 0 m % 6 ≠ 1 := by rw [hufs0]; exact ufs_ne _ _ hS1le hF0
    have hu1 : ufs 1 m % 6 ≠ 1 := by rw [hufs1]; exact ufs_ne _ _ hS2le hF1
    have r0 := r 0 (by omega)
    have r1 := r 1 (by omega)
    have r2 := r 2 (by omega)
    unfold okm at hok
    simp [r0, r1, r2, hu0, hu1] at hok


/-! ### The bipartite gadgets -/

def transformedTerms : List (List ℕ) :=
  [[0, 1, 0, 0, 0, 0, 2, 3, 0, 0, 0, 4, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0], [1, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 4], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1], [0, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 4, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 5, 0, 0, 0, 2], [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 0, 1, 1, 2], [0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 3, 0, 1, 1, 2], [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 1, 1, 1, 1], [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 1, 1, 1, 1], [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1], [1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1], [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 4]]

def inverse : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 0, 0, 0, 0, 0], [0, 5, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 5, 0, 0, 0, 1, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 5, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 1, 2, 5, 0, 0, 0, 0, 0, 5, 0, 0, 5, 1], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]


def spSmall (j i : ℕ) : ℕ := (transformedTerms.getD j []).getD i 0

def coef (i k : ℕ) : ℕ := (inverse.getD i []).getD k 0

lemma spSmall_lt (j i : ℕ) (hj : j < 76) (hi : i < 15) : spSmall j i < 6 := by
  exact (by decide +kernel : ∀ a < 76, ∀ b < 15, spSmall a b < 6) j hj i hi

lemma undo (j i : ℕ) (hj : j < 76) (hi : i < 15) :
    (∑ k ∈ Finset.range 15, coef i k * spSmall j k) % 6 = sp j i := by
  exact (by decide +kernel : ∀ a < 76, ∀ b < 15,
    (∑ k ∈ Finset.range 15, coef b k * spSmall a k) % 6 = sp a b) j hj i hi

def baseGad : List (List (ℕ × ℕ)) :=
  [
    [(26, 27), (26, 28), (26, 29), (26, 30), (26, 22), (26, 23), (1, 27), (7, 27),
     (11, 27), (15, 27), (16, 27), (6, 28), (7, 28), (11, 28), (15, 28), (16, 28),
     (6, 29), (11, 29), (15, 29), (16, 29), (17, 29), (7, 30), (11, 30), (15, 30),
     (16, 30), (17, 30)],
    [(11, 31), (15, 31), (16, 31), (17, 31), (18, 31), (19, 31)],
    [(11, 32), (15, 32), (16, 32), (17, 32), (18, 32), (19, 32)],
    [(11, 33), (15, 33), (16, 33), (17, 33), (18, 33), (19, 33)],
    [(7, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34)],
    [(7, 35), (15, 35), (16, 35), (17, 35), (18, 35), (19, 35)],
    [(7, 36), (11, 36), (15, 36), (16, 36), (17, 36), (18, 36)],
    [(7, 37), (11, 37), (15, 37), (16, 37), (17, 37), (18, 37)],
    [(7, 38), (11, 38), (15, 38), (16, 38), (17, 38), (18, 38)],
    [(6, 39), (7, 39), (15, 39), (16, 39), (17, 39), (18, 39)],
    [(6, 40), (7, 40), (15, 40), (16, 40), (17, 40), (18, 40)],
    [(6, 41), (7, 41), (11, 41), (15, 41), (16, 41), (17, 41)],
    [(6, 42), (7, 42), (11, 42), (15, 42), (16, 42), (17, 42)],
    [(6, 43), (7, 43), (11, 43), (15, 43), (16, 43), (17, 43)],
    [(1, 44), (6, 44), (7, 44), (15, 44), (16, 44), (17, 44)],
    [(1, 45), (6, 45), (7, 45), (15, 45), (16, 45), (17, 45)],
    [(1, 46), (6, 46), (7, 46), (11, 46), (15, 46), (16, 46)],
    [(1, 47), (6, 47), (7, 47), (11, 47), (15, 47), (16, 47)],
    [(1, 48), (6, 48), (7, 48), (11, 48), (15, 48), (16, 48)],
    [(49, 50), (49, 51), (49, 52), (49, 53), (49, 22), (49, 23), (0, 50), (9, 50),
     (13, 50), (14, 50), (15, 50), (5, 51), (9, 51), (13, 51), (14, 51), (15, 51),
     (5, 52), (13, 52), (14, 52), (15, 52), (16, 52), (9, 53), (13, 53), (14, 53),
     (15, 53), (16, 53)],
    [(13, 54), (14, 54), (15, 54), (16, 54), (17, 54), (18, 54)],
    [(13, 55), (14, 55), (15, 55), (16, 55), (17, 55), (18, 55)],
    [(13, 56), (14, 56), (15, 56), (16, 56), (17, 56), (18, 56)],
    [(9, 57), (15, 57), (16, 57), (17, 57), (18, 57), (19, 57)],
    [(9, 58), (15, 58), (16, 58), (17, 58), (18, 58), (19, 58)],
    [(9, 59), (13, 59), (14, 59), (15, 59), (16, 59), (17, 59)],
    [(9, 60), (13, 60), (14, 60), (15, 60), (16, 60), (17, 60)],
    [(9, 61), (13, 61), (14, 61), (15, 61), (16, 61), (17, 61)],
    [(5, 62), (9, 62), (15, 62), (16, 62), (17, 62), (18, 62)],
    [(5, 63), (9, 63), (15, 63), (16, 63), (17, 63), (18, 63)],
    [(5, 64), (9, 64), (13, 64), (14, 64), (15, 64), (16, 64)],
    [(5, 65), (9, 65), (13, 65), (14, 65), (15, 65), (16, 65)],
    [(5, 66), (9, 66), (13, 66), (14, 66), (15, 66), (16, 66)],
    [(0, 67), (5, 67), (9, 67), (15, 67), (16, 67), (17, 67)],
    [(0, 68), (5, 68), (9, 68), (15, 68), (16, 68), (17, 68)],
    [(0, 69), (5, 69), (9, 69), (13, 69), (14, 69), (15, 69)],
    [(0, 70), (5, 70), (9, 70), (13, 70), (14, 70), (15, 70)],
    [(0, 71), (5, 71), (9, 71), (13, 71), (14, 71), (15, 71)],
    [(72, 73), (72, 74), (72, 75), (72, 76), (72, 22), (72, 23), (2, 73), (12, 73),
     (14, 73), (15, 73), (16, 73), (4, 74), (12, 74), (15, 74), (16, 74), (17, 74),
     (4, 75), (12, 75), (15, 75), (16, 75), (17, 75), (8, 76), (12, 76), (15, 76),
     (16, 76), (17, 76)],
    [(12, 77), (15, 77), (16, 77), (17, 77), (18, 77), (19, 77)],
    [(12, 78), (15, 78), (16, 78), (17, 78), (18, 78), (19, 78)],
    [(12, 79), (15, 79), (16, 79), (17, 79), (18, 79), (19, 79)],
    [(8, 80), (15, 80), (16, 80), (17, 80), (18, 80), (19, 80)],
    [(8, 81), (15, 81), (16, 81), (17, 81), (18, 81), (19, 81)],
    [(8, 82), (12, 82), (15, 82), (16, 82), (17, 82), (18, 82)],
    [(8, 83), (12, 83), (15, 83), (16, 83), (17, 83), (18, 83)],
    [(8, 84), (12, 84), (15, 84), (16, 84), (17, 84), (18, 84)],
    [(4, 85), (14, 85), (15, 85), (16, 85), (17, 85), (18, 85)],
    [(4, 86), (14, 86), (15, 86), (16, 86), (17, 86), (18, 86)],
    [(4, 87), (12, 87), (14, 87), (15, 87), (16, 87), (17, 87)],
    [(4, 88), (12, 88), (14, 88), (15, 88), (16, 88), (17, 88)],
    [(4, 89), (12, 89), (14, 89), (15, 89), (16, 89), (17, 89)],
    [(2, 90), (4, 90), (15, 90), (16, 90), (17, 90), (18, 90)],
    [(2, 91), (4, 91), (15, 91), (16, 91), (17, 91), (18, 91)],
    [(2, 92), (4, 92), (12, 92), (15, 92), (16, 92), (17, 92)],
    [(2, 93), (4, 93), (12, 93), (15, 93), (16, 93), (17, 93)],
    [(2, 94), (4, 94), (12, 94), (15, 94), (16, 94), (17, 94)],
    [(10, 95), (14, 95), (15, 95), (16, 95), (17, 95), (18, 95)],
    [(10, 96), (14, 96), (15, 96), (16, 96), (17, 96), (18, 96)],
    [(10, 97), (14, 97), (15, 97), (16, 97), (17, 97), (18, 97)],
    [(10, 98), (14, 98), (15, 98), (16, 98), (17, 98), (18, 98)],
    [(14, 99), (15, 99), (16, 99), (17, 99), (18, 99), (19, 99)],
    [(14, 100), (15, 100), (16, 100), (17, 100), (18, 100), (19, 100)],
    [(14, 101), (15, 101), (16, 101), (17, 101), (18, 101), (19, 101)],
    [(14, 102), (15, 102), (16, 102), (17, 102), (18, 102), (19, 102)],
    [(103, 104), (103, 105), (103, 106), (103, 107), (103, 108), (103, 22), (3, 104), (10, 104),
     (15, 104), (16, 104), (17, 104), (8, 105), (10, 105), (15, 105), (16, 105), (17, 105),
     (10, 106), (14, 106), (15, 106), (16, 106), (17, 106), (10, 107), (14, 107), (15, 107),
     (16, 107), (17, 107), (10, 108), (15, 108), (16, 108), (17, 108), (18, 108)],
    [(109, 110), (109, 111), (109, 112), (109, 22), (109, 23), (109, 24), (3, 110), (10, 110),
     (12, 110), (14, 110), (15, 110), (6, 111), (10, 111), (13, 111), (15, 111), (16, 111),
     (8, 112), (10, 112), (14, 112), (15, 112), (16, 112)],
    [(113, 114), (113, 115), (113, 116), (113, 22), (113, 23), (113, 24), (1, 114), (10, 114),
     (12, 114), (14, 114), (15, 114), (3, 115), (10, 115), (13, 115), (15, 115), (16, 115),
     (8, 116), (10, 116), (14, 116), (15, 116), (16, 116)],
    [(117, 118), (117, 119), (117, 22), (117, 23), (117, 24), (117, 25), (3, 118), (10, 118),
     (11, 118), (13, 118), (15, 118), (8, 119), (10, 119), (12, 119), (14, 119), (15, 119)],
    [(120, 121), (120, 122), (120, 22), (120, 23), (120, 24), (120, 25), (3, 121), (10, 121),
     (11, 121), (13, 121), (15, 121), (8, 122), (10, 122), (12, 122), (14, 122), (15, 122)],
    [(3, 123), (5, 123), (8, 123), (11, 123), (12, 123), (14, 123)],
    [(0, 124), (3, 124), (8, 124), (11, 124), (12, 124), (14, 124)],
    [(3, 125), (8, 125), (11, 125), (12, 125), (13, 125), (14, 125)],
    [(3, 126), (8, 126), (11, 126), (12, 126), (13, 126), (14, 126)],
    [(3, 127), (4, 127), (11, 127), (13, 127), (15, 127), (16, 127)],
    [(128, 129), (128, 130), (128, 131), (128, 132), (128, 22), (128, 23), (2, 129), (13, 129),
     (14, 129), (15, 129), (16, 129), (3, 130), (14, 130), (15, 130), (16, 130), (17, 130),
     (8, 131), (14, 131), (15, 131), (16, 131), (17, 131), (11, 132), (14, 132), (15, 132),
     (16, 132), (17, 132)]
  ]

/-- Embedding of a base vertex into copy `c`: coordinate vertices and inner vertices are private
to the copy, vertices `15` through `25` are shared by all copies. -/
def emb (c v : ℕ) : ℕ :=
  if v < 15 then 15 * c + v else if v < 26 then 90 + (v - 15) else 101 + 107 * c + (v - 26)

/-- The gadget of the term `j`. -/
def bg (j : ℕ) : List (ℕ × ℕ) := baseGad.getD j []

/-- The number of edges of the gadget of the term `j`. -/
def gsz (j : ℕ) : ℕ := (bg j).length
/-- First endpoint of the `t`th edge of the gadget `j` in copy `c`. -/
def EA (c j t : ℕ) : ℕ := emb c ((bg j).getD t (0, 0)).1
/-- Second endpoint of the `t`th edge of the gadget `j` in copy `c`. -/
def EB (c j t : ℕ) : ℕ := emb c ((bg j).getD t (0, 0)).2

/-- The sum of `f` over `[0, n)` by recursion, suitable for kernel evaluation. -/
def sumR (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumR f n + f n

/-- `sumR` is the finite sum over `Finset.range`. -/
lemma sumR_eq (f : ℕ → ℕ) (n : ℕ) : sumR f n = ∑ t ∈ Finset.range n, f t := by
  induction n with
  | zero => simp [sumR]
  | succ n ih => simp [sumR, Finset.sum_range_succ, ih]

/-- Whether vertex `v` is an endpoint of the `t`th edge of gadget `j` in copy `c`. -/
def inc (v c j t : ℕ) : ℕ := if v = EA c j t ∨ v = EB c j t then 1 else 0
/-- The number of edges of gadget `j` in copy `c` meeting `v`. -/
def cnt (c j v : ℕ) : ℕ := sumR (fun t => inc v c j t) (gsz j)
/-- The degree of `v` in the whole graph. -/
def deg (v : ℕ) : ℕ := sumR (fun c => sumR (fun j => cnt c j v) 76) 6

/-- Number of gadget edges meeting the base vertex `v`. -/
def bcnt (v : ℕ) (g : List (ℕ × ℕ)) : ℕ := g.countP (fun e => decide (v = e.1 ∨ v = e.2))

set_option maxRecDepth 100000

/-- There are 76 gadgets. -/
theorem bg_len : baseGad.length = 76 := by decide +kernel

/-- Gadget edges are between distinct base vertices below 133. -/
theorem bf_valid : ∀ g ∈ baseGad, ∀ e ∈ g, e.1 < 133 ∧ e.2 < 133 ∧ e.1 ≠ e.2 := by decide +kernel

/-- Every gadget has an edge. -/
theorem bf_pos : ∀ g ∈ baseGad, 0 < g.length := by decide +kernel

def parents : List (List (ℕ × ℕ)) := [
  [(0, 0), (0, 26), (0, 26), (0, 26), (0, 26), (0, 26), (0, 27), (0, 27), (0, 27), (0, 27), (0, 27), (1, 28), (1, 28), (1, 28), (1, 28), (1, 28), (2, 29), (2, 29), (2, 29), (2, 29), (2, 29), (3, 30), (3, 30), (3, 30), (3, 30), (3, 30)],
  [(0, 0), (0, 31), (0, 31), (0, 31), (0, 31), (0, 31)],
  [(0, 0), (0, 32), (0, 32), (0, 32), (0, 32), (0, 32)],
  [(0, 0), (0, 33), (0, 33), (0, 33), (0, 33), (0, 33)],
  [(0, 0), (0, 34), (0, 34), (0, 34), (0, 34), (0, 34)],
  [(0, 0), (0, 35), (0, 35), (0, 35), (0, 35), (0, 35)],
  [(0, 0), (0, 36), (0, 36), (0, 36), (0, 36), (0, 36)],
  [(0, 0), (0, 37), (0, 37), (0, 37), (0, 37), (0, 37)],
  [(0, 0), (0, 38), (0, 38), (0, 38), (0, 38), (0, 38)],
  [(0, 0), (0, 39), (0, 39), (0, 39), (0, 39), (0, 39)],
  [(0, 0), (0, 40), (0, 40), (0, 40), (0, 40), (0, 40)],
  [(0, 0), (0, 41), (0, 41), (0, 41), (0, 41), (0, 41)],
  [(0, 0), (0, 42), (0, 42), (0, 42), (0, 42), (0, 42)],
  [(0, 0), (0, 43), (0, 43), (0, 43), (0, 43), (0, 43)],
  [(0, 0), (0, 44), (0, 44), (0, 44), (0, 44), (0, 44)],
  [(0, 0), (0, 45), (0, 45), (0, 45), (0, 45), (0, 45)],
  [(0, 0), (0, 46), (0, 46), (0, 46), (0, 46), (0, 46)],
  [(0, 0), (0, 47), (0, 47), (0, 47), (0, 47), (0, 47)],
  [(0, 0), (0, 48), (0, 48), (0, 48), (0, 48), (0, 48)],
  [(0, 0), (0, 49), (0, 49), (0, 49), (0, 49), (0, 49), (0, 50), (0, 50), (0, 50), (0, 50), (0, 50), (1, 51), (1, 51), (1, 51), (1, 51), (1, 51), (2, 52), (2, 52), (2, 52), (2, 52), (2, 52), (3, 53), (3, 53), (3, 53), (3, 53), (3, 53)],
  [(0, 0), (0, 54), (0, 54), (0, 54), (0, 54), (0, 54)],
  [(0, 0), (0, 55), (0, 55), (0, 55), (0, 55), (0, 55)],
  [(0, 0), (0, 56), (0, 56), (0, 56), (0, 56), (0, 56)],
  [(0, 0), (0, 57), (0, 57), (0, 57), (0, 57), (0, 57)],
  [(0, 0), (0, 58), (0, 58), (0, 58), (0, 58), (0, 58)],
  [(0, 0), (0, 59), (0, 59), (0, 59), (0, 59), (0, 59)],
  [(0, 0), (0, 60), (0, 60), (0, 60), (0, 60), (0, 60)],
  [(0, 0), (0, 61), (0, 61), (0, 61), (0, 61), (0, 61)],
  [(0, 0), (0, 62), (0, 62), (0, 62), (0, 62), (0, 62)],
  [(0, 0), (0, 63), (0, 63), (0, 63), (0, 63), (0, 63)],
  [(0, 0), (0, 64), (0, 64), (0, 64), (0, 64), (0, 64)],
  [(0, 0), (0, 65), (0, 65), (0, 65), (0, 65), (0, 65)],
  [(0, 0), (0, 66), (0, 66), (0, 66), (0, 66), (0, 66)],
  [(0, 0), (0, 67), (0, 67), (0, 67), (0, 67), (0, 67)],
  [(0, 0), (0, 68), (0, 68), (0, 68), (0, 68), (0, 68)],
  [(0, 0), (0, 69), (0, 69), (0, 69), (0, 69), (0, 69)],
  [(0, 0), (0, 70), (0, 70), (0, 70), (0, 70), (0, 70)],
  [(0, 0), (0, 71), (0, 71), (0, 71), (0, 71), (0, 71)],
  [(0, 0), (0, 72), (0, 72), (0, 72), (0, 72), (0, 72), (0, 73), (0, 73), (0, 73), (0, 73), (0, 73), (1, 74), (1, 74), (1, 74), (1, 74), (1, 74), (2, 75), (2, 75), (2, 75), (2, 75), (2, 75), (3, 76), (3, 76), (3, 76), (3, 76), (3, 76)],
  [(0, 0), (0, 77), (0, 77), (0, 77), (0, 77), (0, 77)],
  [(0, 0), (0, 78), (0, 78), (0, 78), (0, 78), (0, 78)],
  [(0, 0), (0, 79), (0, 79), (0, 79), (0, 79), (0, 79)],
  [(0, 0), (0, 80), (0, 80), (0, 80), (0, 80), (0, 80)],
  [(0, 0), (0, 81), (0, 81), (0, 81), (0, 81), (0, 81)],
  [(0, 0), (0, 82), (0, 82), (0, 82), (0, 82), (0, 82)],
  [(0, 0), (0, 83), (0, 83), (0, 83), (0, 83), (0, 83)],
  [(0, 0), (0, 84), (0, 84), (0, 84), (0, 84), (0, 84)],
  [(0, 0), (0, 85), (0, 85), (0, 85), (0, 85), (0, 85)],
  [(0, 0), (0, 86), (0, 86), (0, 86), (0, 86), (0, 86)],
  [(0, 0), (0, 87), (0, 87), (0, 87), (0, 87), (0, 87)],
  [(0, 0), (0, 88), (0, 88), (0, 88), (0, 88), (0, 88)],
  [(0, 0), (0, 89), (0, 89), (0, 89), (0, 89), (0, 89)],
  [(0, 0), (0, 90), (0, 90), (0, 90), (0, 90), (0, 90)],
  [(0, 0), (0, 91), (0, 91), (0, 91), (0, 91), (0, 91)],
  [(0, 0), (0, 92), (0, 92), (0, 92), (0, 92), (0, 92)],
  [(0, 0), (0, 93), (0, 93), (0, 93), (0, 93), (0, 93)],
  [(0, 0), (0, 94), (0, 94), (0, 94), (0, 94), (0, 94)],
  [(0, 0), (0, 95), (0, 95), (0, 95), (0, 95), (0, 95)],
  [(0, 0), (0, 96), (0, 96), (0, 96), (0, 96), (0, 96)],
  [(0, 0), (0, 97), (0, 97), (0, 97), (0, 97), (0, 97)],
  [(0, 0), (0, 98), (0, 98), (0, 98), (0, 98), (0, 98)],
  [(0, 0), (0, 99), (0, 99), (0, 99), (0, 99), (0, 99)],
  [(0, 0), (0, 100), (0, 100), (0, 100), (0, 100), (0, 100)],
  [(0, 0), (0, 101), (0, 101), (0, 101), (0, 101), (0, 101)],
  [(0, 0), (0, 102), (0, 102), (0, 102), (0, 102), (0, 102)],
  [(0, 0), (0, 103), (0, 103), (0, 103), (0, 103), (0, 103), (0, 104), (0, 104), (0, 104), (0, 104), (0, 104), (1, 105), (1, 105), (1, 105), (1, 105), (1, 105), (2, 106), (2, 106), (2, 106), (2, 106), (2, 106), (3, 107), (3, 107), (3, 107), (3, 107), (3, 107), (4, 108), (4, 108), (4, 108), (4, 108), (4, 108)],
  [(0, 0), (0, 109), (0, 109), (0, 109), (0, 109), (0, 109), (0, 110), (0, 110), (0, 110), (0, 110), (0, 110), (1, 111), (1, 111), (1, 111), (1, 111), (1, 111), (2, 112), (2, 112), (2, 112), (2, 112), (2, 112)],
  [(0, 0), (0, 113), (0, 113), (0, 113), (0, 113), (0, 113), (0, 114), (0, 114), (0, 114), (0, 114), (0, 114), (1, 115), (1, 115), (1, 115), (1, 115), (1, 115), (2, 116), (2, 116), (2, 116), (2, 116), (2, 116)],
  [(0, 0), (0, 117), (0, 117), (0, 117), (0, 117), (0, 117), (0, 118), (0, 118), (0, 118), (0, 118), (0, 118), (1, 119), (1, 119), (1, 119), (1, 119), (1, 119)],
  [(0, 0), (0, 120), (0, 120), (0, 120), (0, 120), (0, 120), (0, 121), (0, 121), (0, 121), (0, 121), (0, 121), (1, 122), (1, 122), (1, 122), (1, 122), (1, 122)],
  [(0, 0), (0, 123), (0, 123), (0, 123), (0, 123), (0, 123)],
  [(0, 0), (0, 124), (0, 124), (0, 124), (0, 124), (0, 124)],
  [(0, 0), (0, 125), (0, 125), (0, 125), (0, 125), (0, 125)],
  [(0, 0), (0, 126), (0, 126), (0, 126), (0, 126), (0, 126)],
  [(0, 0), (0, 127), (0, 127), (0, 127), (0, 127), (0, 127)],
  [(0, 0), (0, 128), (0, 128), (0, 128), (0, 128), (0, 128), (0, 129), (0, 129), (0, 129), (0, 129), (0, 129), (1, 130), (1, 130), (1, 130), (1, 130), (1, 130), (2, 131), (2, 131), (2, 131), (2, 131), (2, 131), (3, 132), (3, 132), (3, 132), (3, 132), (3, 132)]
]

def link (j t : ℕ) : ℕ × ℕ := (parents.getD j []).getD t (0,0)

/-- Every edge after the first touches an earlier edge at an inner vertex. -/
theorem bf_chain : ∀ j < 76, ∀ t < gsz j, 0 < t →
    let r := (link j t).1
    let v := (link j t).2
    r < t ∧ v < 133 ∧ 26 ≤ v ∧
      (v = ((bg j).getD r (0,0)).1 ∨ v = ((bg j).getD r (0,0)).2) ∧
      (v = ((bg j).getD t (0,0)).1 ∨ v = ((bg j).getD t (0,0)).2) := by decide +kernel

/-- Every inner base vertex has degree 6 over the 76 gadgets. -/
theorem bf_deg : ∀ v < 133, 26 ≤ v → sumR (fun j => bcnt v (bg j)) 76 = 6 := by decide +kernel

/-- The degree of a coordinate vertex in a gadget is the transformed term coordinate mod 6. -/
theorem bf_self : ∀ j < 76, ∀ i < 15, bcnt i (bg j) % 6 = spSmall j i := by decide +kernel

/-- The 76 gadgets have 611 edges together. -/
theorem bf_size : sumR gsz 76 = 611 := by decide +kernel

/-- `List.getD` stays in the list inside the length. -/
lemma getD_mem' {α : Type} (l : List α) (d : α) (t : ℕ) (h : t < l.length) : l.getD t d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/-- Gadgets are members of `baseGad`. -/
lemma bg_mem (j : ℕ) (hj : j < 76) : bg j ∈ baseGad := by
  have h : j < baseGad.length := by rw [bg_len]; exact hj
  unfold bg
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/-- `emb` lands below 743. -/
lemma emb_lt (c a : ℕ) (hc : c < 6) (ha : a < 133) : emb c a < 743 := by
  unfold emb; split_ifs <;> omega

/-- `emb c` is injective on the base vertices. -/
lemma emb_inj (c a b : ℕ) (hc : c < 6) (ha : a < 133) (hb : b < 133) (h : emb c a = emb c b) :
    a = b := by
  unfold emb at h; split_ifs at h <;> omega

/-- The preimage of an inner vertex under the embeddings: its copy and its base vertex. -/
lemma emb_inner (p c a : ℕ) (hp : 101 ≤ p) (hp2 : p < 743) (hc : c < 6) (ha : a < 133) :
    p = emb c a ↔ (c = (p - 101) / 107 ∧ a = 26 + (p - 101) % 107) := by
  unfold emb; split_ifs <;> omega

/-- The preimage of a coordinate vertex under the embeddings: its copy and its coordinate. -/
lemma emb_coord (c c' i a : ℕ) (hc : c < 6) (hc' : c' < 6) (hi : i < 15) (ha : a < 133) :
    15 * c + i = emb c' a ↔ (c' = c ∧ a = i) := by
  unfold emb; split_ifs <;> omega

/-- `List.countP` as a finite sum over positions. -/
lemma countP_sum {α : Type} (l : List α) (d : α) (p : α → Bool) :
    l.countP p = ∑ t ∈ Finset.range l.length, if p (l.getD t d) = true then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp

/-- `cnt` as a count over the base gadget. -/
lemma cnt_eq (c j v : ℕ) :
    cnt c j v = (bg j).countP (fun e => decide (v = emb c e.1 ∨ v = emb c e.2)) := by
  unfold cnt inc EA EB gsz
  rw [sumR_eq, countP_sum (bg j) (0, 0)]
  simp only [decide_eq_true_eq]

/-- Validity of the base gadgets. -/
lemma bg_valid (j : ℕ) (hj : j < 76) : ∀ e ∈ bg j, e.1 < 133 ∧ e.2 < 133 ∧ e.1 ≠ e.2 :=
  bf_valid _ (bg_mem j hj)

/-- Edge endpoints are distinct vertices below 743. -/
theorem k_valid : ∀ c < 6, ∀ j < 76, ∀ t < gsz j,
    EA c j t < 743 ∧ EB c j t < 743 ∧ EA c j t ≠ EB c j t := by
  intro c hc j hj t ht
  have hv := bg_valid j hj _ (getD_mem' (bg j) (0, 0) t ht)
  exact ⟨emb_lt c _ hc hv.1, emb_lt c _ hc hv.2.1, fun h => hv.2.2 (emb_inj c _ _ hc hv.1 hv.2.1 h)⟩

/-- All gadgets are nonempty. -/
theorem k_pos : ∀ j < 76, 0 < gsz j := fun j hj => bf_pos _ (bg_mem j hj)

/-- The four copies have 3666 edges. -/
theorem k_size : sumR (fun _ => sumR gsz 76) 6 = 3666 := by
  rw [bf_size]; decide


lemma k_chain : ∀ c < 6, ∀ j < 76, ∀ t < gsz j, 0 < t →
    ∃ r < t, ∃ p < 743, 101 ≤ p ∧ (p = EA c j r ∨ p = EB c j r) ∧
      (p = EA c j t ∨ p = EB c j t) := by
  intro c hc j hj t ht ht0
  obtain ⟨hr, hv, hsmall, ha, hb⟩ := bf_chain j hj t ht ht0
  refine ⟨(link j t).1, hr, emb c (link j t).2, emb_lt c _ hc hv, ?_, ?_, ?_⟩
  · unfold emb; split_ifs <;> omega
  · unfold EA EB
    rcases ha with h | h <;> rw [h] <;> simp
  · unfold EA EB
    rcases hb with h | h <;> rw [h] <;> simp

/-- The degree of a coordinate vertex in a gadget is the term coordinate mod 6. -/
theorem k_cnt_self : ∀ c < 6, ∀ j < 76, ∀ i < 15, cnt c j (15 * c + i) % 6 = spSmall j i := by
  intro c hc j hj i hi
  rw [← bf_self j hj i hi, cnt_eq]
  unfold bcnt
  congr 1
  apply List.countP_congr
  intro e he
  have hv := bg_valid j hj e he
  have h1 := emb_coord c c i e.1 hc hc hi hv.1
  have h2 := emb_coord c c i e.2 hc hc hi hv.2.1
  simp only [decide_eq_true_eq]
  rw [h1, h2]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl ⟨rfl, h.symm⟩
    · exact Or.inr ⟨rfl, h.symm⟩

/-- Edges of a different copy do not meet the coordinate vertices of copy `c`. -/
theorem k_cnt_other : ∀ c < 6, ∀ c' < 6, c' ≠ c → ∀ j < 76, ∀ i < 15,
    cnt c' j (15 * c + i) = 0 := by
  intro c hc c' hc' hne j hj i hi
  rw [cnt_eq, List.countP_eq_zero]
  intro e he
  have hv := bg_valid j hj e he
  have h1 := emb_coord c c' i e.1 hc hc' hi hv.1
  have h2 := emb_coord c c' i e.2 hc hc' hi hv.2.1
  simp only [decide_eq_true_eq]
  rw [h1, h2]
  rintro (⟨h', _⟩ | ⟨h', _⟩) <;> exact hne h'

/-- Every inner vertex has degree 6. -/
theorem k_deg : ∀ p < 743, 101 ≤ p → deg p = 6 := by
  intro p hp hp91
  have hc0 : (p - 101) / 107 < 6 := by omega
  have hv44 : 26 + (p - 101) % 107 < 133 := by omega
  have hcnt : ∀ c < 6, ∀ j < 76, cnt c j p =
      if c = (p - 101) / 107 then bcnt (26 + (p - 101) % 107) (bg j) else 0 := by
    intro c hc j hj
    rw [cnt_eq]
    split_ifs with h
    · unfold bcnt
      apply List.countP_congr
      intro e he
      have hv := bg_valid j hj e he
      have h1 := emb_inner p c e.1 hp91 hp hc hv.1
      have h2 := emb_inner p c e.2 hp91 hp hc hv.2.1
      simp only [decide_eq_true_eq]
      rw [h1, h2]
      constructor
      · rintro (⟨_, h'⟩ | ⟨_, h'⟩)
        · exact Or.inl h'.symm
        · exact Or.inr h'.symm
      · rintro (h' | h')
        · exact Or.inl ⟨h, h'.symm⟩
        · exact Or.inr ⟨h, h'.symm⟩
    · rw [List.countP_eq_zero]
      intro e he
      have hv := bg_valid j hj e he
      have h1 := emb_inner p c e.1 hp91 hp hc hv.1
      have h2 := emb_inner p c e.2 hp91 hp hc hv.2.1
      simp only [decide_eq_true_eq]
      rw [h1, h2]
      rintro (⟨h', _⟩ | ⟨h', _⟩) <;> exact h h'
  unfold deg
  rw [sumR_eq, Finset.sum_eq_single ((p - 101) / 107)]
  · have : sumR (fun j => cnt ((p - 101) / 107) j p) 76 =
        sumR (fun j => bcnt (26 + (p - 101) % 107) (bg j)) 76 := by
      rw [sumR_eq, sumR_eq]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hcnt _ hc0 j (Finset.mem_range.mp hj)]
      simp
    rw [this]
    exact bf_deg _ hv44 (by omega)
  · intro c hc hne
    rw [sumR_eq]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hcnt c (Finset.mem_range.mp hc) j (Finset.mem_range.mp hj)]
    simp [hne]
  · intro h
    exact absurd (Finset.mem_range.mpr hc0) h

/-! ### The graph -/

/-- The edges of the graph: a copy, a gadget and an edge of that gadget. -/
abbrev Edge : Type := Σ _ : Fin 6, Σ j : Fin 76, Fin (gsz j.val)

/-- The first endpoint of an edge as a natural number. -/
def endA (e : Edge) : ℕ := EA e.1.val e.2.1.val e.2.2.val
/-- The second endpoint of an edge as a natural number. -/
def endB (e : Edge) : ℕ := EB e.1.val e.2.1.val e.2.2.val

/-- The first endpoint is below 743. -/
lemma endA_lt (e : Edge) : endA e < 743 :=
  (k_valid e.1.val e.1.2 e.2.1.val e.2.1.2 e.2.2.val e.2.2.2).1

/-- The second endpoint is below 743. -/
lemma endB_lt (e : Edge) : endB e < 743 :=
  (k_valid e.1.val e.1.2 e.2.1.val e.2.1.2 e.2.2.val e.2.2.2).2.1

/-- The endpoints of an edge differ. -/
lemma endA_ne (e : Edge) : endA e ≠ endB e :=
  (k_valid e.1.val e.1.2 e.2.1.val e.2.1.2 e.2.2.val e.2.2.2).2.2

/-- The two endpoints of an edge of the gadget graph. -/
def ends (e : Edge) : Sym2 (Fin 743) := s(⟨endA e, endA_lt e⟩, ⟨endB e, endB_lt e⟩)

/-- The graph has no loops. -/
lemma ends_loopless (e : Edge) : ¬ (ends e).IsDiag := by
  unfold ends
  rw [Sym2.mk_isDiag_iff]
  intro h
  exact endA_ne e (congrArg Fin.val h)

/-- A vertex lies on an edge iff it is one of its endpoints. -/
lemma mem_ends (e : Edge) (v : Fin 743) : v ∈ ends e ↔ v.val = endA e ∨ v.val = endB e := by
  unfold ends
  rw [Sym2.mem_iff, Fin.ext_iff, Fin.ext_iff]

/-- Sums over `Edge` as nested sums over copy, gadget and position. -/
lemma sum_edge (g : ℕ → ℕ → ℕ → ℕ) :
    ∑ e : Edge, g e.1.val e.2.1.val e.2.2.val =
      sumR (fun c => sumR (fun j => sumR (fun t => g c j t) (gsz j)) 76) 6 := by
  have h1 : ∀ (c j : ℕ), ∑ t : Fin (gsz j), g c j t.val = sumR (fun t => g c j t) (gsz j) := by
    intro c j
    rw [sumR_eq]
    exact Fin.sum_univ_eq_sum_range (fun t => g c j t) (gsz j)
  have h2 : ∀ c : ℕ, ∑ j : Fin 76, sumR (fun t => g c j.val t) (gsz j.val) =
      sumR (fun j => sumR (fun t => g c j t) (gsz j)) 76 := by
    intro c
    rw [sumR_eq]
    exact Fin.sum_univ_eq_sum_range (fun j => sumR (fun t => g c j t) (gsz j)) 76
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_sigma, h1, h2]
  rw [sumR_eq]
  exact Fin.sum_univ_eq_sum_range (fun c => sumR (fun j => sumR (fun t => g c j t) (gsz j)) 76) 6

/-- The graph has 3666 edges. -/
theorem card_edge : Fintype.card Edge = 3666 := by
  rw [Fintype.card_eq_sum_ones]
  refine (sum_edge (fun _ _ _ => 1)).trans ?_
  decide +kernel

/-- The number of edges meeting `p` is `deg p`. -/
lemma card_inc (p : Fin 743) :
    (Finset.univ.filter fun e : Edge => p ∈ ends e).card = deg p.val := by
  rw [Finset.card_filter]
  have h := sum_edge (fun c j t => inc p.val c j t)
  simp only [mem_ends]
  exact h

/-- Sums of termwise congruent functions are congruent mod 6. -/
lemma sum_mod_congr {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i % 6 = g i % 6) : (∑ i ∈ s, f i) % 6 = (∑ i ∈ s, g i) % 6 := by
  rw [Finset.sum_nat_mod s 6 f, Finset.sum_nat_mod s 6 g]
  congr 1
  exact Finset.sum_congr rfl h

/-- The degree of `v` in a union of whole gadgets is a sum of `cnt`. -/
lemma deg_T_eq (selb : Fin 6 → Fin 76 → Bool) (T : Finset Edge)
    (hmem : ∀ e : Edge, e ∈ T ↔ selb e.1 e.2.1 = true) (v : Fin 743) :
    (T.filter (fun e => v ∈ ends e)).card =
      ∑ c : Fin 6, ∑ j : Fin 76, if selb c j = true then cnt c.val j.val v.val else 0 := by
  have h1 : T.filter (fun e => v ∈ ends e) =
      Finset.univ.filter (fun e : Edge => selb e.1 e.2.1 = true ∧ v ∈ ends e) := by
    ext e
    simp [hmem]
  rw [h1, Finset.card_filter]
  simp only [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hs : selb c j = true
  · simp only [hs, true_and, ite_true]
    unfold cnt
    rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun t => inc v.val c.val j.val t) (gsz j.val)]
    apply Finset.sum_congr rfl
    intro t _
    simp only [inc, mem_ends]
    rfl
  · simp [hs]

/-- Any nonempty edge set has a nondivisible degree away from the hub. -/
theorem no_divisible (T : Finset Edge) (hT : T.Nonempty) :
    ∃ v : Fin 743, (v.val < 90 ∨ 101 ≤ v.val) ∧ ¬ 6 ∣ (T.filter (fun e => v ∈ ends e)).card := by
  by_contra hcon
  push Not at hcon
  -- an inner vertex has degree exactly 6, so a divisible set takes all or none of its edges
  have hforce : ∀ (e1 e2 : Edge) (p : Fin 743), 101 ≤ p.val → p ∈ ends e1 → p ∈ ends e2 →
      (e1 ∈ T ↔ e2 ∈ T) := by
    intro e1 e2 p hp h1 h2
    have hcard : (Finset.univ.filter fun e : Edge => p ∈ ends e).card = 6 := by
      rw [card_inc]; exact k_deg p.val p.2 hp
    have hsub : T.filter (fun e => p ∈ ends e) ⊆
        Finset.univ.filter (fun e : Edge => p ∈ ends e) := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact he.2
    have hle := Finset.card_le_card hsub
    obtain ⟨k, hk⟩ := hcon p (by omega)
    rw [hcard] at hle
    have h06 : (T.filter (fun e => p ∈ ends e)).card = 0 ∨
        (T.filter (fun e => p ∈ ends e)).card = 6 := by omega
    rcases h06 with h0 | h6
    · have hnot : ∀ e, p ∈ ends e → e ∉ T := by
        intro e he heT
        have : e ∈ T.filter (fun e => p ∈ ends e) := Finset.mem_filter.mpr ⟨heT, he⟩
        rw [Finset.card_eq_zero.mp h0] at this
        simp at this
      exact ⟨fun h => absurd h (hnot e1 h1), fun h => absurd h (hnot e2 h2)⟩
    · have heq : T.filter (fun e => p ∈ ends e) =
          Finset.univ.filter (fun e : Edge => p ∈ ends e) :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hall : ∀ e, p ∈ ends e → e ∈ T := by
        intro e he
        have : e ∈ Finset.univ.filter (fun e : Edge => p ∈ ends e) := by simp [he]
        rw [← heq] at this
        exact (Finset.mem_filter.mp this).1
      exact ⟨fun _ => hall e2 h2, fun _ => hall e1 h1⟩
  -- chains of edges through inner vertices force whole gadgets
  have hgad : ∀ (c : Fin 6) (j : Fin 76) (t : ℕ) (ht : t < gsz j.val),
      ((⟨c, j, ⟨t, ht⟩⟩ : Edge) ∈ T ↔ (⟨c, j, ⟨0, k_pos j.val j.2⟩⟩ : Edge) ∈ T) := by
    intro c j t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      by_cases ht0 : t = 0
      · subst t
        exact Iff.rfl
      obtain ⟨r, hr, p, hp, hp', ha, hb⟩ := k_chain c.val c.2 j.val j.2 t ht (by omega)
      have hr' : r < gsz j.val := by omega
      exact (hforce ⟨c, j, ⟨t, ht⟩⟩ ⟨c, j, ⟨r, hr'⟩⟩ ⟨p, hp⟩ hp'
        ((mem_ends _ _).mpr hb) ((mem_ends _ _).mpr ha)).trans (ih r hr hr')
  let selb : Fin 6 → Fin 76 → Bool := fun c j =>
    decide ((⟨c, j, ⟨0, k_pos j.val j.2⟩⟩ : Edge) ∈ T)
  have hmem : ∀ e : Edge, e ∈ T ↔ selb e.1 e.2.1 = true := by
    rintro ⟨c, j, ⟨t, ht⟩⟩
    simp only [selb, decide_eq_true_eq]
    exact hgad c j t ht
  let xc : Fin 6 → ℕ → Bool := fun c j => if h : j < 76 then selb c ⟨j, h⟩ else false
  have hsel : ∀ c : Fin 6, ∀ i < 15,
      (∑ j ∈ Finset.range 76, (fun i j => if xc c j then spSmall j i else 0) i j) % 6 = 0 := by
    intro c i hi
    have hv : 15 * c.val + i < 743 := by have := c.2; omega
    have hdiv := hcon ⟨15 * c.val + i, hv⟩ (Or.inl (by
      show 15 * c.val + i < 90
      have := c.2
      omega))
    rw [deg_T_eq selb T hmem] at hdiv
    have hc : ∑ c' : Fin 6, ∑ j : Fin 76,
        (if selb c' j = true then cnt c'.val j.val (15 * c.val + i) else 0) =
        ∑ j : Fin 76, if selb c j = true then cnt c.val j.val (15 * c.val + i) else 0 := by
      apply Finset.sum_eq_single c
      · intro c' _ hne
        apply Finset.sum_eq_zero
        intro j _
        have : cnt c'.val j.val (15 * c.val + i) = 0 :=
          k_cnt_other c.val c.2 c'.val c'.2 (fun h => hne (Fin.ext h)) j.val j.2 i hi
        simp [this]
      · intro h
        exact absurd (Finset.mem_univ c) h
    have hdiv' : 6 ∣ ∑ j : Fin 76,
        if selb c j = true then cnt c.val j.val (15 * c.val + i) else 0 := by
      have := hdiv
      simp only at this
      rw [hc] at this
      exact this
    have hmod := sum_mod_congr (Finset.univ : Finset (Fin 76))
      (fun j => if selb c j = true then cnt c.val j.val (15 * c.val + i) else 0)
      (fun j => if selb c j = true then spSmall j.val i else 0) (by
        intro j _
        by_cases hs : selb c j = true
        · simp only [hs, ite_true]
          rw [k_cnt_self c.val c.2 j.val j.2 i hi]
          exact (Nat.mod_eq_of_lt (spSmall_lt j.val i j.2 hi)).symm
        · simp [hs])
    have hsum : (∑ j : Fin 76, if selb c j = true then spSmall j.val i else 0) =
        ∑ j ∈ Finset.range 76, (fun i j => if xc c j then spSmall j i else 0) i j := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun j => (fun i j => if xc c j then spSmall j i else 0) i j) 76]
      apply Finset.sum_congr rfl
      intro j _
      simp [xc]
    rw [← hsum, ← hmod]
    exact Nat.mod_eq_zero_of_dvd hdiv'
  have hOriginal : ∀ c : Fin 6, ∀ i < 15,
      (∑ j ∈ Finset.range 76, fx (xc c) i j) % 6 = 0 := by
    intro c i hi
    have hmod := sum_mod_congr (Finset.range 76) (fx (xc c) i)
      (fun j => ∑ k ∈ Finset.range 15, coef i k * (if xc c j then spSmall j k else 0)) (by
        intro j hj
        have hj' := Finset.mem_range.mp hj
        cases h : xc c j
        · simp [fx, h]
        · simpa [fx, h, Nat.mod_eq_of_lt (sp_lt j hj' i hi)] using (undo j i hj' hi).symm)
    rw [hmod, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hvanish :
        (∑ k ∈ Finset.range 15, (coef i k * ∑ j ∈ Finset.range 76,
          if xc c j then spSmall j k else 0) % 6) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hzero := hsel c k (Finset.mem_range.mp hk)
      rw [Nat.mul_mod, hzero]
      simp
    rw [Finset.sum_nat_mod, hvanish]
  obtain ⟨⟨c, j, ⟨t, ht⟩⟩, he⟩ := hT
  have h1 : selb c j = true := (hmem _).mp he
  have h2 : xc c j.val = false := zsf (xc c) (hOriginal c) j.val j.2
  have h3 : xc c j.val = selb c j := by simp [xc, j.2]
  rw [h3] at h2
  rw [h2] at h1
  exact Bool.false_ne_true h1


end AFKBipartite
