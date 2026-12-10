/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Core

@[expose] public section

namespace AFKAbsorbed

open AFKBipartite (sp sp_lt fx zsf)

/-! ### The bipartite gadgets -/

def transformedTerms : List (List ℕ) :=
  [[1, 1, 0, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0], [1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0], [1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0], [1, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 4, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 5, 0, 1, 5, 0, 0, 0, 2], [0, 0, 0, 1, 0, 0, 1, 2, 0, 1, 3, 0, 1, 1, 1], [1, 1, 0, 1, 0, 0, 0, 3, 0, 1, 3, 0, 2, 1, 1], [0, 0, 0, 1, 0, 0, 0, 2, 0, 1, 2, 1, 1, 1, 0], [0, 0, 0, 1, 0, 0, 0, 2, 0, 1, 2, 1, 1, 1, 0], [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1], [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1], [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0], [0, 0, 0, 1, 1, 0, 0, 0, 5, 1, 0, 1, 0, 1, 4], [0, 0, 1, 1, 5, 0, 0, 0, 0, 1, 0, 1, 0, 1, 4]]

def inverse : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 0, 0, 0, 0], [0, 5, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 5, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [5, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]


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
    [(26, 27), (26, 28), (26, 29), (26, 30), (26, 22), (26, 23), (0, 27), (7, 27),
     (11, 27), (15, 27), (16, 27), (1, 28), (11, 28), (12, 28), (15, 28), (16, 28),
     (6, 29), (11, 29), (15, 29), (16, 29), (17, 29), (6, 30), (11, 30), (15, 30),
     (16, 30), (17, 30)],
    [(11, 22)],
    [(11, 23)],
    [(11, 24)],
    [(7, 22)],
    [(7, 23)],
    [(7, 31), (11, 31), (15, 31), (16, 31), (17, 31), (18, 31)],
    [(7, 32), (11, 32), (15, 32), (16, 32), (17, 32), (18, 32)],
    [(7, 33), (11, 33), (15, 33), (16, 33), (17, 33), (18, 33)],
    [(6, 22)],
    [(6, 23)],
    [(6, 34), (11, 34), (15, 34), (16, 34), (17, 34), (18, 34)],
    [(6, 35), (11, 35), (15, 35), (16, 35), (17, 35), (18, 35)],
    [(6, 36), (11, 36), (15, 36), (16, 36), (17, 36), (18, 36)],
    [(0, 37), (1, 37), (6, 37), (12, 37), (15, 37), (16, 37)],
    [(0, 38), (1, 38), (6, 38), (12, 38), (15, 38), (16, 38)],
    [(0, 39), (1, 39), (6, 39), (11, 39), (12, 39), (15, 39)],
    [(0, 40), (1, 40), (6, 40), (11, 40), (12, 40), (15, 40)],
    [(0, 41), (1, 41), (6, 41), (11, 41), (12, 41), (15, 41)],
    [(42, 43), (42, 44), (42, 45), (42, 46), (42, 22), (42, 23), (0, 43), (13, 43),
     (15, 43), (16, 43), (17, 43), (5, 44), (13, 44), (15, 44), (16, 44), (17, 44),
     (5, 45), (13, 45), (15, 45), (16, 45), (17, 45), (9, 46), (13, 46), (15, 46),
     (16, 46), (17, 46)],
    [(13, 22)],
    [(13, 23)],
    [(13, 24)],
    [(9, 22)],
    [(9, 23)],
    [(9, 47), (13, 47), (15, 47), (16, 47), (17, 47), (18, 47)],
    [(9, 48), (13, 48), (15, 48), (16, 48), (17, 48), (18, 48)],
    [(9, 49), (13, 49), (15, 49), (16, 49), (17, 49), (18, 49)],
    [(5, 22)],
    [(5, 23)],
    [(5, 50), (13, 50), (15, 50), (16, 50), (17, 50), (18, 50)],
    [(5, 51), (13, 51), (15, 51), (16, 51), (17, 51), (18, 51)],
    [(5, 52), (13, 52), (15, 52), (16, 52), (17, 52), (18, 52)],
    [(0, 53), (5, 53), (15, 53), (16, 53), (17, 53), (18, 53)],
    [(0, 54), (5, 54), (15, 54), (16, 54), (17, 54), (18, 54)],
    [(0, 55), (5, 55), (13, 55), (15, 55), (16, 55), (17, 55)],
    [(0, 56), (5, 56), (13, 56), (15, 56), (16, 56), (17, 56)],
    [(0, 57), (5, 57), (13, 57), (15, 57), (16, 57), (17, 57)],
    [(58, 59), (58, 60), (58, 61), (58, 62), (58, 22), (58, 23), (2, 59), (12, 59),
     (15, 59), (16, 59), (17, 59), (4, 60), (12, 60), (15, 60), (16, 60), (17, 60),
     (8, 61), (12, 61), (15, 61), (16, 61), (17, 61), (12, 62), (15, 62), (16, 62),
     (17, 62), (18, 62)],
    [(12, 22)],
    [(12, 23)],
    [(12, 24)],
    [(8, 22)],
    [(8, 23)],
    [(8, 63), (12, 63), (15, 63), (16, 63), (17, 63), (18, 63)],
    [(8, 64), (12, 64), (15, 64), (16, 64), (17, 64), (18, 64)],
    [(8, 65), (12, 65), (15, 65), (16, 65), (17, 65), (18, 65)],
    [(4, 22)],
    [(4, 23)],
    [(4, 66), (12, 66), (15, 66), (16, 66), (17, 66), (18, 66)],
    [(4, 67), (12, 67), (15, 67), (16, 67), (17, 67), (18, 67)],
    [(4, 68), (12, 68), (15, 68), (16, 68), (17, 68), (18, 68)],
    [(2, 22)],
    [(2, 23)],
    [(2, 69), (12, 69), (15, 69), (16, 69), (17, 69), (18, 69)],
    [(2, 70), (12, 70), (15, 70), (16, 70), (17, 70), (18, 70)],
    [(2, 71), (12, 71), (15, 71), (16, 71), (17, 71), (18, 71)],
    [(7, 72), (10, 72), (14, 72), (15, 72), (16, 72), (17, 72)],
    [(7, 73), (10, 73), (14, 73), (15, 73), (16, 73), (17, 73)],
    [(7, 74), (10, 74), (14, 74), (15, 74), (16, 74), (17, 74)],
    [(7, 75), (10, 75), (14, 75), (15, 75), (16, 75), (17, 75)],
    [(14, 22)],
    [(14, 23)],
    [(14, 24)],
    [(14, 25)],
    [(76, 77), (76, 78), (76, 79), (76, 80), (76, 81), (76, 22), (3, 77), (7, 77),
     (10, 77), (15, 77), (16, 77), (7, 78), (9, 78), (10, 78), (15, 78), (16, 78),
     (7, 79), (10, 79), (14, 79), (15, 79), (16, 79), (7, 80), (10, 80), (14, 80),
     (15, 80), (16, 80), (7, 81), (10, 81), (15, 81), (16, 81), (17, 81)],
    [(82, 83), (82, 84), (82, 85), (82, 22), (82, 23), (82, 24), (3, 83), (7, 83),
     (10, 83), (13, 83), (15, 83), (6, 84), (9, 84), (10, 84), (14, 84), (15, 84),
     (7, 85), (10, 85), (12, 85), (15, 85), (16, 85)],
    [(86, 87), (86, 88), (86, 89), (86, 22), (86, 23), (86, 24), (0, 87), (7, 87),
     (9, 87), (10, 87), (13, 87), (1, 88), (7, 88), (10, 88), (12, 88), (14, 88),
     (3, 89), (7, 89), (10, 89), (12, 89), (15, 89)],
    [(90, 91), (90, 92), (90, 22), (90, 23), (90, 24), (90, 25), (3, 91), (7, 91),
     (10, 91), (11, 91), (13, 91), (7, 92), (9, 92), (10, 92), (12, 92), (15, 92)],
    [(93, 94), (93, 95), (93, 22), (93, 23), (93, 24), (93, 25), (3, 94), (7, 94),
     (10, 94), (11, 94), (13, 94), (7, 95), (9, 95), (10, 95), (12, 95), (15, 95)],
    [(3, 96), (5, 96), (11, 96), (12, 96), (14, 96), (15, 96)],
    [(0, 97), (3, 97), (9, 97), (11, 97), (12, 97), (14, 97)],
    [(3, 98), (9, 98), (11, 98), (12, 98), (13, 98), (15, 98)],
    [(3, 99), (9, 99), (11, 99), (12, 99), (13, 99), (15, 99)],
    [(100, 101), (100, 102), (100, 103), (100, 104), (100, 105), (100, 22), (3, 101), (8, 101),
     (14, 101), (15, 101), (16, 101), (4, 102), (8, 102), (14, 102), (15, 102), (16, 102),
     (8, 103), (9, 103), (14, 103), (15, 103), (16, 103), (8, 104), (11, 104), (14, 104),
     (15, 104), (16, 104), (8, 105), (13, 105), (15, 105), (16, 105), (17, 105)],
    [(106, 107), (106, 108), (106, 109), (106, 110), (106, 111), (106, 22), (2, 107), (4, 107),
     (14, 107), (15, 107), (16, 107), (3, 108), (4, 108), (14, 108), (15, 108), (16, 108),
     (4, 109), (9, 109), (14, 109), (15, 109), (16, 109), (4, 110), (11, 110), (14, 110),
     (15, 110), (16, 110), (4, 111), (13, 111), (15, 111), (16, 111), (17, 111)]
  ]

/-- Embedding of a base vertex into copy `c`: coordinate vertices and inner vertices are private
to the copy, vertices `15` through `25` are shared by all copies. -/
def emb (c v : ℕ) : ℕ :=
  if v < 15 then 15 * c + v else if v < 26 then 90 + (v - 15) else 101 + 86 * c + (v - 26)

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

/-- Gadget edges are between distinct base vertices below 112. -/
theorem bf_valid : ∀ g ∈ baseGad, ∀ e ∈ g, e.1 < 112 ∧ e.2 < 112 ∧ e.1 ≠ e.2 := by decide +kernel

/-- Every gadget has an edge. -/
theorem bf_pos : ∀ g ∈ baseGad, 0 < g.length := by decide +kernel

def parents : List (List (ℕ × ℕ)) := [
  [(0, 0), (0, 26), (0, 26), (0, 26), (0, 26), (0, 26), (0, 27), (0, 27), (0, 27), (0, 27), (0, 27), (1, 28), (1, 28), (1, 28), (1, 28), (1, 28), (2, 29), (2, 29), (2, 29), (2, 29), (2, 29), (3, 30), (3, 30), (3, 30), (3, 30), (3, 30)],
  [(0, 0)],
  [(0, 0)],
  [(0, 0)],
  [(0, 0)],
  [(0, 0)],
  [(0, 0), (0, 31), (0, 31), (0, 31), (0, 31), (0, 31)],
  [(0, 0), (0, 32), (0, 32), (0, 32), (0, 32), (0, 32)],
  [(0, 0), (0, 33), (0, 33), (0, 33), (0, 33), (0, 33)],
  [(0, 0)],
  [(0, 0)],
  [(0, 0), (0, 34), (0, 34), (0, 34), (0, 34), (0, 34)],
  [(0, 0), (0, 35), (0, 35), (0, 35), (0, 35), (0, 35)],
  [(0, 0), (0, 36), (0, 36), (0, 36), (0, 36), (0, 36)],
  [(0, 0), (0, 37), (0, 37), (0, 37), (0, 37), (0, 37)],
  [(0, 0), (0, 38), (0, 38), (0, 38), (0, 38), (0, 38)],
  [(0, 0), (0, 39), (0, 39), (0, 39), (0, 39), (0, 39)],
  [(0, 0), (0, 40), (0, 40), (0, 40), (0, 40), (0, 40)],
  [(0, 0), (0, 41), (0, 41), (0, 41), (0, 41), (0, 41)],
  [(0, 0), (0, 42), (0, 42), (0, 42), (0, 42), (0, 42), (0, 43), (0, 43), (0, 43), (0, 43), (0, 43), (1, 44), (1, 44), (1, 44), (1, 44), (1, 44), (2, 45), (2, 45), (2, 45), (2, 45), (2, 45), (3, 46), (3, 46), (3, 46), (3, 46), (3, 46)],
  [(0, 0)],
  [(0, 0)],
  [(0, 0)],
  [(0, 0)],
  [(0, 0)],
  [(0, 0), (0, 47), (0, 47), (0, 47), (0, 47), (0, 47)],
  [(0, 0), (0, 48), (0, 48), (0, 48), (0, 48), (0, 48)],
  [(0, 0), (0, 49), (0, 49), (0, 49), (0, 49), (0, 49)],
  [(0, 0)],
  [(0, 0)],
  [(0, 0), (0, 50), (0, 50), (0, 50), (0, 50), (0, 50)],
  [(0, 0), (0, 51), (0, 51), (0, 51), (0, 51), (0, 51)],
  [(0, 0), (0, 52), (0, 52), (0, 52), (0, 52), (0, 52)],
  [(0, 0), (0, 53), (0, 53), (0, 53), (0, 53), (0, 53)],
  [(0, 0), (0, 54), (0, 54), (0, 54), (0, 54), (0, 54)],
  [(0, 0), (0, 55), (0, 55), (0, 55), (0, 55), (0, 55)],
  [(0, 0), (0, 56), (0, 56), (0, 56), (0, 56), (0, 56)],
  [(0, 0), (0, 57), (0, 57), (0, 57), (0, 57), (0, 57)],
  [(0, 0), (0, 58), (0, 58), (0, 58), (0, 58), (0, 58), (0, 59), (0, 59), (0, 59), (0, 59), (0, 59), (1, 60), (1, 60), (1, 60), (1, 60), (1, 60), (2, 61), (2, 61), (2, 61), (2, 61), (2, 61), (3, 62), (3, 62), (3, 62), (3, 62), (3, 62)],
  [(0, 0)],
  [(0, 0)],
  [(0, 0)],
  [(0, 0)],
  [(0, 0)],
  [(0, 0), (0, 63), (0, 63), (0, 63), (0, 63), (0, 63)],
  [(0, 0), (0, 64), (0, 64), (0, 64), (0, 64), (0, 64)],
  [(0, 0), (0, 65), (0, 65), (0, 65), (0, 65), (0, 65)],
  [(0, 0)],
  [(0, 0)],
  [(0, 0), (0, 66), (0, 66), (0, 66), (0, 66), (0, 66)],
  [(0, 0), (0, 67), (0, 67), (0, 67), (0, 67), (0, 67)],
  [(0, 0), (0, 68), (0, 68), (0, 68), (0, 68), (0, 68)],
  [(0, 0)],
  [(0, 0)],
  [(0, 0), (0, 69), (0, 69), (0, 69), (0, 69), (0, 69)],
  [(0, 0), (0, 70), (0, 70), (0, 70), (0, 70), (0, 70)],
  [(0, 0), (0, 71), (0, 71), (0, 71), (0, 71), (0, 71)],
  [(0, 0), (0, 72), (0, 72), (0, 72), (0, 72), (0, 72)],
  [(0, 0), (0, 73), (0, 73), (0, 73), (0, 73), (0, 73)],
  [(0, 0), (0, 74), (0, 74), (0, 74), (0, 74), (0, 74)],
  [(0, 0), (0, 75), (0, 75), (0, 75), (0, 75), (0, 75)],
  [(0, 0)],
  [(0, 0)],
  [(0, 0)],
  [(0, 0)],
  [(0, 0), (0, 76), (0, 76), (0, 76), (0, 76), (0, 76), (0, 77), (0, 77), (0, 77), (0, 77), (0, 77), (1, 78), (1, 78), (1, 78), (1, 78), (1, 78), (2, 79), (2, 79), (2, 79), (2, 79), (2, 79), (3, 80), (3, 80), (3, 80), (3, 80), (3, 80), (4, 81), (4, 81), (4, 81), (4, 81), (4, 81)],
  [(0, 0), (0, 82), (0, 82), (0, 82), (0, 82), (0, 82), (0, 83), (0, 83), (0, 83), (0, 83), (0, 83), (1, 84), (1, 84), (1, 84), (1, 84), (1, 84), (2, 85), (2, 85), (2, 85), (2, 85), (2, 85)],
  [(0, 0), (0, 86), (0, 86), (0, 86), (0, 86), (0, 86), (0, 87), (0, 87), (0, 87), (0, 87), (0, 87), (1, 88), (1, 88), (1, 88), (1, 88), (1, 88), (2, 89), (2, 89), (2, 89), (2, 89), (2, 89)],
  [(0, 0), (0, 90), (0, 90), (0, 90), (0, 90), (0, 90), (0, 91), (0, 91), (0, 91), (0, 91), (0, 91), (1, 92), (1, 92), (1, 92), (1, 92), (1, 92)],
  [(0, 0), (0, 93), (0, 93), (0, 93), (0, 93), (0, 93), (0, 94), (0, 94), (0, 94), (0, 94), (0, 94), (1, 95), (1, 95), (1, 95), (1, 95), (1, 95)],
  [(0, 0), (0, 96), (0, 96), (0, 96), (0, 96), (0, 96)],
  [(0, 0), (0, 97), (0, 97), (0, 97), (0, 97), (0, 97)],
  [(0, 0), (0, 98), (0, 98), (0, 98), (0, 98), (0, 98)],
  [(0, 0), (0, 99), (0, 99), (0, 99), (0, 99), (0, 99)],
  [(0, 0), (0, 100), (0, 100), (0, 100), (0, 100), (0, 100), (0, 101), (0, 101), (0, 101), (0, 101), (0, 101), (1, 102), (1, 102), (1, 102), (1, 102), (1, 102), (2, 103), (2, 103), (2, 103), (2, 103), (2, 103), (3, 104), (3, 104), (3, 104), (3, 104), (3, 104), (4, 105), (4, 105), (4, 105), (4, 105), (4, 105)],
  [(0, 0), (0, 106), (0, 106), (0, 106), (0, 106), (0, 106), (0, 107), (0, 107), (0, 107), (0, 107), (0, 107), (1, 108), (1, 108), (1, 108), (1, 108), (1, 108), (2, 109), (2, 109), (2, 109), (2, 109), (2, 109), (3, 110), (3, 110), (3, 110), (3, 110), (3, 110), (4, 111), (4, 111), (4, 111), (4, 111), (4, 111)]
]

def link (j t : ℕ) : ℕ × ℕ := (parents.getD j []).getD t (0,0)

/-- Every edge after the first touches an earlier edge at an inner vertex. -/
theorem bf_chain : ∀ j < 76, ∀ t < gsz j, 0 < t →
    let r := (link j t).1
    let v := (link j t).2
    r < t ∧ v < 112 ∧ 26 ≤ v ∧
      (v = ((bg j).getD r (0,0)).1 ∨ v = ((bg j).getD r (0,0)).2) ∧
      (v = ((bg j).getD t (0,0)).1 ∨ v = ((bg j).getD t (0,0)).2) := by decide +kernel

/-- Every inner base vertex has degree 6 over the 76 gadgets. -/
theorem bf_deg : ∀ v < 112, 26 ≤ v → sumR (fun j => bcnt v (bg j)) 76 = 6 := by decide +kernel

/-- The degree of a coordinate vertex in a gadget is the transformed term coordinate mod 6. -/
theorem bf_self : ∀ j < 76, ∀ i < 15, bcnt i (bg j) % 6 = spSmall j i := by decide +kernel

/-- The 76 gadgets have 506 edges together. -/
theorem bf_size : sumR gsz 76 = 506 := by decide +kernel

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

/-- `emb` lands below 617. -/
lemma emb_lt (c a : ℕ) (hc : c < 6) (ha : a < 112) : emb c a < 617 := by
  unfold emb; split_ifs <;> omega

/-- `emb c` is injective on the base vertices. -/
lemma emb_inj (c a b : ℕ) (hc : c < 6) (ha : a < 112) (hb : b < 112) (h : emb c a = emb c b) :
    a = b := by
  unfold emb at h; split_ifs at h <;> omega

/-- The preimage of an inner vertex under the embeddings: its copy and its base vertex. -/
lemma emb_inner (p c a : ℕ) (hp : 101 ≤ p) (hp2 : p < 617) (hc : c < 6) (ha : a < 112) :
    p = emb c a ↔ (c = (p - 101) / 86 ∧ a = 26 + (p - 101) % 86) := by
  unfold emb; split_ifs <;> omega

/-- The preimage of a coordinate vertex under the embeddings: its copy and its coordinate. -/
lemma emb_coord (c c' i a : ℕ) (hc : c < 6) (hc' : c' < 6) (hi : i < 15) (ha : a < 112) :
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
lemma bg_valid (j : ℕ) (hj : j < 76) : ∀ e ∈ bg j, e.1 < 112 ∧ e.2 < 112 ∧ e.1 ≠ e.2 :=
  bf_valid _ (bg_mem j hj)

/-- Edge endpoints are distinct vertices below 617. -/
theorem k_valid : ∀ c < 6, ∀ j < 76, ∀ t < gsz j,
    EA c j t < 617 ∧ EB c j t < 617 ∧ EA c j t ≠ EB c j t := by
  intro c hc j hj t ht
  have hv := bg_valid j hj _ (getD_mem' (bg j) (0, 0) t ht)
  exact ⟨emb_lt c _ hc hv.1, emb_lt c _ hc hv.2.1, fun h => hv.2.2 (emb_inj c _ _ hc hv.1 hv.2.1 h)⟩

/-- All gadgets are nonempty. -/
theorem k_pos : ∀ j < 76, 0 < gsz j := fun j hj => bf_pos _ (bg_mem j hj)

/-- The four copies have 3036 edges. -/
theorem k_size : sumR (fun _ => sumR gsz 76) 6 = 3036 := by
  rw [bf_size]; decide


lemma k_chain : ∀ c < 6, ∀ j < 76, ∀ t < gsz j, 0 < t →
    ∃ r < t, ∃ p < 617, 101 ≤ p ∧ (p = EA c j r ∨ p = EB c j r) ∧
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
theorem k_deg : ∀ p < 617, 101 ≤ p → deg p = 6 := by
  intro p hp hp91
  have hc0 : (p - 101) / 86 < 6 := by omega
  have hv44 : 26 + (p - 101) % 86 < 112 := by omega
  have hcnt : ∀ c < 6, ∀ j < 76, cnt c j p =
      if c = (p - 101) / 86 then bcnt (26 + (p - 101) % 86) (bg j) else 0 := by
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
  rw [sumR_eq, Finset.sum_eq_single ((p - 101) / 86)]
  · have : sumR (fun j => cnt ((p - 101) / 86) j p) 76 =
        sumR (fun j => bcnt (26 + (p - 101) % 86) (bg j)) 76 := by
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

/-- The first endpoint is below 617. -/
lemma endA_lt (e : Edge) : endA e < 617 :=
  (k_valid e.1.val e.1.2 e.2.1.val e.2.1.2 e.2.2.val e.2.2.2).1

/-- The second endpoint is below 617. -/
lemma endB_lt (e : Edge) : endB e < 617 :=
  (k_valid e.1.val e.1.2 e.2.1.val e.2.1.2 e.2.2.val e.2.2.2).2.1

/-- The endpoints of an edge differ. -/
lemma endA_ne (e : Edge) : endA e ≠ endB e :=
  (k_valid e.1.val e.1.2 e.2.1.val e.2.1.2 e.2.2.val e.2.2.2).2.2

/-- The two endpoints of an edge of the gadget graph. -/
def ends (e : Edge) : Sym2 (Fin 617) := s(⟨endA e, endA_lt e⟩, ⟨endB e, endB_lt e⟩)

/-- The graph has no loops. -/
lemma ends_loopless (e : Edge) : ¬ (ends e).IsDiag := by
  unfold ends
  rw [Sym2.mk_isDiag_iff]
  intro h
  exact endA_ne e (congrArg Fin.val h)

/-- A vertex lies on an edge iff it is one of its endpoints. -/
lemma mem_ends (e : Edge) (v : Fin 617) : v ∈ ends e ↔ v.val = endA e ∨ v.val = endB e := by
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

/-- The graph has 3036 edges. -/
theorem card_edge : Fintype.card Edge = 3036 := by
  rw [Fintype.card_eq_sum_ones]
  refine (sum_edge (fun _ _ _ => 1)).trans ?_
  decide +kernel

/-- The number of edges meeting `p` is `deg p`. -/
lemma card_inc (p : Fin 617) :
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
    (hmem : ∀ e : Edge, e ∈ T ↔ selb e.1 e.2.1 = true) (v : Fin 617) :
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
    ∃ v : Fin 617, (v.val < 90 ∨ 101 ≤ v.val) ∧ ¬ 6 ∣ (T.filter (fun e => v ∈ ends e)).card := by
  by_contra hcon
  push Not at hcon
  -- an inner vertex has degree exactly 6, so a divisible set takes all or none of its edges
  have hforce : ∀ (e1 e2 : Edge) (p : Fin 617), 101 ≤ p.val → p ∈ ends e1 → p ∈ ends e2 →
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
    have hv : 15 * c.val + i < 617 := by have := c.2; omega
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


end AFKAbsorbed
