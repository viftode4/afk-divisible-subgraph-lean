/-
Copyright (c) 2026 Vlad George Iftode. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SLIME, directed by Vlad George Iftode
-/

module

import MathlibExt.Combinatorics.AlonFriedlandKalai

namespace MathlibExt.Combinatorics.AlonFriedlandKalai

/-- The Alon–Friedland–Kalai conjecture fails for `k = 6`. -/
example : ¬ AFKConjecture 6 := not_afk_six

/-- The counterexample has `1326 = 5 * 265 + 1` edges. -/
example : Fintype.card Edge = 1326 := card_edge

/-- No nonempty set of edges of the counterexample has all degrees divisible by `6`. -/
example (T : Finset Edge) (hT : T.Nonempty) :
    ∃ v : Fin 265, ¬ 6 ∣ (T.filter fun e => v ∈ ends e).card :=
  no_divisible T hT

end MathlibExt.Combinatorics.AlonFriedlandKalai
