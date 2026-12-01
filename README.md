# Single-Chain Newton Polytopes of Postnikov–Stanley Polynomials (Lean 4)

This repository contains a standalone Lean 4.35.0 formalization proving the **all-$n$ "if" directions** of both halves of Conjecture 6.2 of Serena An, Katherine Tung, and Yuchong Zhang, *Newton polytopes of dual Schubert polynomials* (*Algebraic Combinatorics* 8(6), pp. 1459–1472, [`doi:10.5802/alco.450`](https://doi.org/10.5802/alco.450), [`arXiv:2411.16654`](https://arxiv.org/abs/2411.16654); numbered Conjecture 5.2 in `arXiv:2411.16654v1` and labelled (a) and (b) in Conjecture 1.1 of Kian C. Shah, [`arXiv:2611.37903v1`](https://arxiv.org/abs/2611.37903v1)), together with a **frozen-entry Bruhat interval isomorphism and SCNP-inheritance theorem** giving a partial result toward Shah Open Problem 1.

## Main statements

For permutations `u ≤ w` in strong Bruhat order on `S_n` (`Equiv.Perm (Fin n)`), let `k = invCount w - invCount u` be the Bruhat length. Each cover step `x ⋖ x * swap a b` (`a < b`) carries the linear edge label `stepLabel a b = ∑_{a ≤ c < b} X_c` in `MvPolynomial (Fin (n - 1)) ℚ`, and the **Postnikov–Stanley polynomial** is

```text
postnikovStanleyPoly u w = (k! : ℚ)⁻¹ • ∑ C : SaturatedChain u w, chainWeight C
```

Two formulations of the **single-chain Newton polytope (SCNP)** property are formalized:

- `HasSCNP u w`: some saturated chain `C : SaturatedChain u w` achieves real Newton polytope equality `newtonPolytope (chainWeight C) = newtonPolytope (postnikovStanleyPoly u w)` in `Fin (n - 1) → ℝ`.
- `HasSupportSCNP u w` (An–Tung–Zhang, Def. 3.1; Shah, Def. 1.3): some saturated chain `C : SaturatedChain u w` achieves monomial-support equality `(chainWeight C).support = (postnikovStanleyPoly u w).support`.

By An–Tung–Zhang Proposition 3.3 (saturated Newton polytopes), these two formulations are equivalent. Our proofs use only the elementary implication `HasSupportSCNP u w → HasSCNP u w` (`hasSCNP_of_hasSupportSCNP`) for the `4231`/`1324` theorems, and prove frozen-entry inheritance directly under both formulations.

Shah (`arXiv:2611.37903v1`, Theorem 2.1) disproved both **"only if"** directions of An–Tung–Zhang Conjecture 6.2 at `n = 6` and noted in Open Problem 1 that *"the 'if' part of Conjecture 1.1(b) is only confirmed by the data for `n ≤ 10`."*

The six compared theorems in `comparator.json` are:

1. `PostnikovStanley.exists_not_hasSCNP_of_contains_4231`: for every `n` and every `w ∈ S_n` containing `4231`, there exists `u ≤ w` in strong Bruhat order with `¬ HasSCNP u w`.
2. `PostnikovStanley.exists_not_hasSCNP_of_contains_1324`: for every `n` and every `u ∈ S_n` containing `1324`, there exists `w ≥ u` in strong Bruhat order with `¬ HasSCNP u w`.
3. `PostnikovStanley.exists_not_hasSupportSCNP_of_contains_4231`: same all-`n` `4231` theorem under `HasSupportSCNP`.
4. `PostnikovStanley.exists_not_hasSupportSCNP_of_contains_1324`: same all-`n` `1324` theorem under `HasSupportSCNP`.
5. `PostnikovStanley.bruhatLe_and_not_hasSCNP_of_frozen_insert`: if `BruhatLe σ π`, `¬ HasSCNP σ π`, and inserting value `v` at position `q` preserves `leftGreaterCount` at `q`, then `BruhatLe (insertPerm q v σ) (insertPerm q v π)` and `¬ HasSCNP (insertPerm q v σ) (insertPerm q v π)`.
6. `PostnikovStanley.bruhatLe_and_not_hasSupportSCNP_of_frozen_insert`: same frozen single-entry insertion inheritance directly under `HasSupportSCNP`.

Automatic boundary corollaries for prepending (`q = 0`), appending (`q = last`), inserting the minimum (`v = 0`), and inserting the maximum (`v = last`) are proved in `PostnikovStanley/FrozenEmbedding.lean`.

### Scope and remaining open problems

Non-frozen interior insertions for arbitrary bad patterns outside `4231`/`1324` (Shah Open Problem 1 in full generality), as well as determining whether Shah's eight minimal bad patterns for `n ≤ 10` form the complete pattern-avoidance basis for SCNP (Shah Open Problem 2), remain open and are outside this formalization.

## Repository layout

- `Challenge.lean`: minimal Mathlib-only statement module defining strong Bruhat order, Postnikov–Stanley polynomials, `HasSCNP`, `HasSupportSCNP`, pattern containment (`4231`, `1324`), `leftGreaterCount`, `insertPerm`, and the six compared theorems with `sorry`.
- `Solution.lean`: imports `PostnikovStanley` and supplies complete, sorry-free proofs using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `PostnikovStanley.lean`: root library module re-exporting all five modules.
- `PostnikovStanley/Defs.lean`: shared core definitions (`invCount`, `BruhatCoverStep`, `SaturatedChain`, `instFinite`, `instFintype`, `stepLabel`, `chainWeight`, `postnikovStanleyPoly`, `newtonPolytope`, `HasSCNP`, `HasSupportSCNP`, `ContainsPattern`, `pattern4231`, `pattern1324`, `leftGreaterCount`, `insertPerm`) matching `Challenge.lean` with identical minimal imports.
- `PostnikovStanley/Bruhat.lean`: exact length increment (`invCount_of_bruhatCoverStep`), constructive proof of Ehresmann's rank-matrix criterion (`bruhatLe_iff_rankLe`), and left-reversal (`revLeft`) / reverse-complement (`revConj`) symmetries.
- `PostnikovStanley/Polynomial.lean`: `stepLabel`, `chainWeight`, `postnikovStanleyPoly`, `newtonPolytope`, `HasSCNP`, `HasSupportSCNP`, the **Two-Window Obstruction** (`not_hasSCNP_of_two_windows`), and left-reversal invariance (`hasSCNP_revLeft_iff`, `hasSupportSCNP_revLeft_iff`; Shah Lemma 2.3).
- `PostnikovStanley/FrozenEmbedding.lean`: `ContainsPattern`, `pattern4231`, `pattern1324`, the **Frozen-Entry Lemma** (`frozen_entry_of_rankLe`), general `FrozenData` chain equivalence and supporting-face Newton polytope projections (`FrozenData.not_hasSCNP`, `FrozenData.not_hasSupportSCNP`), single-entry frozen insertion inheritance, and all four boundary corollaries.
- `PostnikovStanley/Pattern4231.lean`: minimal `4231` reduction to `Canonical4231 m`, the **4-Cycle Barrier** (`two_window_lower_bound`), left and right witness chains (`exists_witness_CL`, `exists_witness_CR`), and the four all-`n` `4231`/`1324` non-SCNP theorems.
- `comparator.json`: Palomar Comparator configuration.
- `formalization.yaml`: structured provenance, scope, automation, and review metadata (`version: v0.4`).
- `PROOF.md`: self-contained mathematical proof note with Lean declaration cross-references.

## Proof overview

See [PROOF.md](PROOF.md) for a self-contained mathematical exposition with full Lean cross-references.

1. **Frozen-Entry Bruhat Interval Isomorphism (`PostnikovStanley/FrozenEmbedding.lean`):** Whenever `u, w ∈ S_n` restrict on active positions `ePos` and active values `eVal` to `u', w' ∈ S_m` while every inactive position `q` satisfies `u q = w q` and `leftGreaterCount u q = leftGreaterCount w q`, Ehresmann's criterion freezes all inactive entries throughout `[u, w]` and induces a bijection `SaturatedChain u w ≃ SaturatedChain u' w'`. Zeroing inactive variables projects both monomial supports and real Newton polytopes onto a supporting face of the nonnegative orthant, proving inheritance of `¬ HasSCNP` and `¬ HasSupportSCNP`.
2. **Minimal `4231` Reduction (`PostnikovStanley/Pattern4231.lean`):** Given `w ∈ S_n` containing `4231`, pick an occurrence `(i₁ < i₂ < i₃ < i₄)` minimizing `(i₄ - i₁, i₃ - i₂)` and set `u = w * swap i₁ i₄ * swap i₂ i₃`. Every entry outside the box `{q | i₁ ≤ q ≤ i₄ ∧ w i₄ ≤ w q ≤ w i₁}` is frozen, reducing `[u, w]` to a `Canonical4231 m` interval of length `2m - 4` in `S_m` (`m ≥ 4`).
3. **4-Cycle Barrier and Two-Window Obstruction:** In any `Canonical4231 m` interval, rank constancy at `(p, v)` for `b < v ≤ c` forces `S_A` off position `m - 1`, forces `S_B` off position `0`, and creates a cyclic ordering contradiction if `b` and `c` both visit both endpoints, yielding `2m - 5 + |S_A| + |S_B| ≤ windowCount 0 (m - 2) C + windowCount 1 (m - 1) C` for every saturated chain `C`. Cyclic value shifts plus Ehresmann's criterion construct a left witness chain `C_L` attaining `windowCount 0 (m - 2) C_L = m - 3 + |S_A|`, reverse-complement conjugation `revConj` produces `C_R` attaining `windowCount 1 (m - 1) C_R = m - 3 + |S_B|`, and `not_hasSCNP_of_two_windows` proves `¬ HasSCNP`. Left-reversal symmetry (`w₀ * ·`) gives the `1324` theorem.

## Prior art and provenance

This package was extracted from [tomato414941/truth-mines](https://github.com/tomato414941/truth-mines/tree/e6d7badb249dfd03f5292ee224945a5435c04f36/TruthMines/PostnikovStanley) (commit `e6d7badb249dfd03f5292ee224945a5435c04f36`) and ported to Lean 4.35.0 module syntax for Palomar Registry verification.

- Serena An, Katherine Tung, and Yuchong Zhang ([`doi:10.5802/alco.450`](https://doi.org/10.5802/alco.450), [`arXiv:2411.16654`](https://arxiv.org/abs/2411.16654)) defined SCNP and posed Conjecture 6.2 (Conjecture 5.2 in `arXiv:2411.16654v1`).
- Kian C. Shah ([`arXiv:2611.37903v1`](https://arxiv.org/abs/2611.37903v1), 27 November 2026) disproved both "only if" directions at `n = 6`, verified the `4231` "if" direction computationally for `n ≤ 10`, and posed Open Problems 1–3.
- A prior-art check on 2026-12-01 across 8/8 venues (arXiv, OpenAlex, Palomar, LeftToSolve, GitHub issues/repos/code, upstream PRs/issues, plus Crossref verification of `doi:10.5802/alco.450` and primary source inspection of `arXiv:2411.16654`, `arXiv:2412.02051`, `arXiv:2611.37903v1`, and `the-omega-institute/trureturing`, which addressed only Shah Open Problem 3) found no prior proof or Lean 4 formalization of the all-`n` `4231`/`1324` non-SCNP theorems or frozen-entry SCNP inheritance. A clean search across indexed venues does not establish global novelty beyond those venues and query date.
- Independent AI review by Claude Fable 5.2 audited statement alignment and proof integrity against `arXiv:2411.16654` and `arXiv:2611.37903v1`; no independent human peer review has been performed.

## Building and verifying

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json --paranoid
```
