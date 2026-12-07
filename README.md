# The Alon–Friedland–Kalai conjecture is false for k = 6: a Lean 4 check

`MathlibExt/Combinatorics/AlonFriedlandKalai.lean` proves, in Lean 4 with Mathlib and **no `sorry`, no `native_decide`, no new axioms**, that the Alon–Friedland–Kalai conjecture (1984, Conjecture 3.7) is false for `k = 6`:

> every loopless multigraph with `n ≥ 3` vertices and more than `(k − 1)·n` edges has a nonempty subgraph in which every degree is divisible by `k`.

The counterexample is a loopless multigraph with **265 vertices and 1326 = 5·265 + 1 edges** in which no nonempty set of edges has all degrees divisible by 6. This is the statement of Bo Ning, arXiv:2612.06621, whose construction uses the zero-sumfree sequence of length 76 in `(ℤ/6)^15` of Gao, Geroldinger, Wang and Zeng, arXiv:2611.24775 (both unrefereed preprints). Here the graph and the whole argument are checked by the Lean kernel, down to the zero-sumfreeness of the 76 terms.

## What the Lean file states and proves

- `LGraph V E`, `LGraph.HasDivisibleSubgraph k G`, `AFKConjecture k`: the statement. A graph is a finite edge type with `ends : E → Sym2 V` and no diagonal pair (no loops, parallel edges allowed). `HasDivisibleSubgraph` asks for a nonempty finite set of edges `T` such that `k` divides the number of edges of `T` at every vertex.
- `Sp : List (List ℕ)`, `zsf`: the 76 terms (rows of 15 residues mod 6) and the proof that no nonempty subsequence has all 15 coordinate sums divisible by 6. The proof is block dynamic programming on bitmasks of reachable sums (`rmask`, `nmask`, `okm`), evaluated by `decide +kernel`, plus the 462 six-subsets of the 11 last terms (`ucheck`).
- `Edge`, `ends`, `card_edge`: the graph. Each term is a chain gadget on inner vertices of degree 6 that gives coordinate vertex `i` degree `≡ sp j i (mod 6)`; six copies share one vertex (`265` vertices), together `221` edges per copy, `1326` in all.
- `no_divisible`: no nonempty set of edges has all degrees divisible by 6. Inner vertices have degree 6, so a divisible set takes whole gadgets; on each copy the chosen terms sum to zero, so by `zsf` it is empty.
- `not_afk_six : ¬ AFKConjecture 6`.

## Check it yourself

    lake exe cache get
    lake build            # builds the module, MathlibExtTest and AxiomCheck (prints the axioms)

`AxiomCheck.lean` prints `#print axioms` for `zsf`, `no_divisible` and `not_afk_six`. The GitHub workflow `check` runs the same on a clean runner (manual dispatch). Toolchain `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Building the module takes about one minute of CPU.

## What this does not claim

It formalizes the graph-level counterexample for `k = 6` only. The theorem is about the graph built from the 76 rows of `Sp` as they are written in the Lean file: that these rows are zero-sumfree, and that the graph has no nonempty divisible subgraph, are proved here and not taken from the preprints. The gadget graph is our own realization of a construction with the parameters in Ning's abstract; the preprint's own graph may differ in details. The positive cases of the conjecture are not touched.

Made by SLIME
