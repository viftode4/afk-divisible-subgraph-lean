# The Alon–Friedland–Kalai conjecture is false for k = 6: a Lean 4 check

`MathlibExt/Combinatorics/AlonFriedlandKalai.lean` proves, in Lean 4 with Mathlib and **no `sorry`, no `native_decide`, no new axioms**, that the Alon–Friedland–Kalai conjecture (1984, Conjecture 3.7) is false for `k = 6`:

> every loopless multigraph with `n ≥ 3` vertices and more than `(k − 1)·n` edges has a nonempty subgraph in which every degree is divisible by `k`.

The counterexample is a loopless multigraph with **265 vertices and 1326 = 5·265 + 1 edges** in which no nonempty set of edges has all degrees divisible by 6. This is the counterexample of Bo Ning, arXiv:2612.06621, which uses a zero-sumfree sequence of length 76 in `(ℤ/6)^15` obtained from the construction of Gao, Geroldinger, Wang and Zeng, arXiv:2611.24775 (both unrefereed preprints). Here the graph and the whole argument are checked by the Lean kernel, down to the zero-sumfreeness of the 76 terms.

## What the Lean file states and proves

- `LGraph V E`, `LGraph.HasDivisibleSubgraph k G`, `AFKConjecture k`: the statement. A graph is a finite edge type with `ends : E → Sym2 V` and no diagonal pair (no loops, parallel edges allowed). `HasDivisibleSubgraph` asks for a nonempty finite set of edges `T` such that `k` divides the number of edges of `T` at every vertex.
- `Sp : List (List ℕ)`, `zsf`: the 76 terms (rows of 15 residues mod 6) and the proof that no nonempty subsequence has all 15 coordinate sums divisible by 6. The proof is block dynamic programming on bitmasks of reachable sums (`rmask`, `nmask`, `okm`), evaluated by `decide +kernel`, plus the 462 six-subsets of the 11 last terms (`ucheck`).
- `Edge`, `ends`, `card_edge`: the graph. Each term is a chain gadget on inner vertices of degree 6 that gives coordinate vertex `i` degree `≡ sp j i (mod 6)`; six copies share one vertex (`265` vertices), together `221` edges per copy, `1326` in all.
- `no_divisible`: no nonempty set of edges has all degrees divisible by 6. Inner vertices have degree 6, so a divisible set takes whole gadgets; on each copy the chosen terms sum to zero, so by `zsf` it is empty.
- `not_afk_six : ¬ AFKConjecture 6`.

## Challenge and Solution

`Challenge.lean` states the refutation with no new definitions (`AFK.not_afk_six`, proof `sorry`), and `Solution.lean` proves the same statement from the development above. `comparator.json` and `formalization.yaml` are in the layout of the Palomar registry; the workflow `palomar-preflight` runs Palomar's own mechanical check (Lean kernel plus two independent kernels) on a clean runner.

## Check it yourself

    lake exe cache get
    lake build            # builds the module, MathlibExtTest and AxiomCheck (prints the axioms)

`AxiomCheck.lean` prints `#print axioms` for `zsf`, `no_divisible` and `not_afk_six`. The GitHub workflow `check` runs the same on a clean runner (manual dispatch). Toolchain `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Building the module takes about one minute of CPU.

## Relation to the preprint

`Sp` is the sequence S′ of Section 4 of arXiv:2612.06621 (the 76-term sequence S of Gao, Geroldinger, Wang and Zeng specialised to exponent 6, with the change of coordinates `u ↦ u + f₁ + f₂ + f₃`). A script rebuilt S′ from the preprint's description and it agrees with the rows of `Sp` term by term, in the same order. The graph is the multigraph of Theorem 3(i) at `t = 6`: 15 coordinate vertices and 29 path vertices per copy, one shared vertex, `44·6 + 1 = 265` vertices and `221·6 = 1326` edges. Each term that is neither a unit vector nor a sum of two unit vectors is a path on `⌈(d − 2)/4⌉` new vertices (`d` its weight), as in Claim 1 there; the gadget lists in `baseGad` were written for this check. The proofs of zero-sumfreeness and of the absence of divisible subgraphs are our own and are checked here by the Lean kernel.

## What this does not claim

Only the multigraph counterexample for `k = 6` is formalized. The preprint's simple and simple bipartite counterexamples, its general reduction from zero-sumfree sequences to counterexamples for every `k`, and the positive cases of the conjecture are not touched.

Made by SLIME

## A smaller multigraph

The 259-vertex construction in
[`MathlibExt/Combinatorics/AlonFriedlandKalaiSmall.lean`](MathlibExt/Combinatorics/AlonFriedlandKalaiSmall.lean)
starts from Ning’s sequence `S′`. In zero-based coordinates, replace coordinate
`13` of each term by `x₁₃ + x₁₂ + 4x₁₄` modulo six. This change is invertible
and leaves the sequence zero-sumfree. The new representatives need 28 path
vertices per copy, down from 29. Each copy therefore has 43 vertices outside
the shared terminal and 216 edges. Six copies have **259 vertices and 1296
edges**, exactly `5 · 259 + 1`. The construction improves the witness
size in Ning’s Theorem 3(i) at `t = 6`. The least possible size remains undetermined.

Run `python3 certificates/check_afk_259.py` from the repository root to verify
the concrete gadget data. It recovers the original sequence from the graph’s
degree residues, checks that the original sequence is zero-sumfree, and
checks the graph counts and degree-six connectivity of the gadgets.

With `t` copies the counts are `43t + 1` vertices and `216t` edges. The
same zero-sum argument applies independently on each copy’s coordinate
vertices. Padding with vertices of degree five gives, for every `n ≥ 44`,
a graph of order `n` with `5n + floor((n − 1)/43) − 5` edges and no nonempty
6-divisible subgraph. This improves the asymptotic lower bound in Ning’s
Section 4 from `5 + 1/44` to `5 + 1/43` edges per vertex. The Lean file checks
the explicit case `t = 6`.
