# Formalization of *Protocols for Univariate Sumcheck* (`arXiv:2505.00554`)

This package formalizes Malcom Mohamed's paper *Protocols for Univariate Sumcheck*
(`arXiv:2505.00554`) in Lean 4 (`v4.36.0`) using `Mathlib` and `CslibFrontier` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Scope summary:** All foundational identities (Sections 2 and 4.1), the multilinear-to-univariate
extension adaptor (Section 3, Protocol 2, Proposition 1, and Section 3.3 round reduction), the
corrected DGM univariate domain-identity protocol (Section 4.2, Protocol 3, and Proposition 2), and
the algebraic identities of the generalization sketch (Section 4.3, mixed-radix inverse Kronecker
map, Round-1 generalized check, Eq. (7) quotient decomposition existence & uniqueness, and the
triangular schedule prover-work bound `< 5.3`) are formalized and proved unconditionally without
`sorry`. For Section 4.3's direct reduction (Protocol 4, Proposition 3), we formalize the positive
`m = 1` case, the positive `m`-round reduction to the recursively folded functional `directFold`,
and the exact `{-1, 1}^m` hypercube sumcheck characterization of Protocol 4's verifier, together
with formal refutations showing that Proposition 3 as stated fails in both soundness and
completeness for every `m ≥ 2` and every finite field possessing a primitive `2^m`-th root of unity
(see `## Refuted Key Results` and `## Formalization Notes`).

## Source & Attribution

- **Title**: *Protocols for Univariate Sumcheck*
- **Author(s)**: Malcom Mohamed
- **Copyright**: Copyright © 2025 Malcom Mohamed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.00554 (`arXiv:2505.00554`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Proposition 3 (`prop:direct`, `main.tex:815-838`, `arXiv:2505.00554`) is refuted for all `m ≥ 2`
over every finite field `F` containing a primitive `2^m`-th root of unity `w` (all standing
hypotheses jointly witnessed on `ZMod 5` with `w = 2, m = 2` by
`Papers.arxiv_2505_00554.direct_standing_hypotheses_nonvacuous`):

- **Proposition 3 (`prop:direct`, `main.tex:815-838`, `arXiv:2505.00554`) — probability-1 soundness failure** (`Papers.arxiv_2505_00554.prop_direct_not_sound`): on `q = 1`, `g(u) = u²` (`d = 2`), `f₁(X) = X`, `s = 2^m`, the input claim lies outside `R` (since `∑_{i < 2^m} w^{2i} = 0 ≠ 2^m`), yet an explicit prover strategy causes Protocol 4's verifier (`directVerifier 2 m`) to accept and output a valid `R'` claim with exact probability `1`.
- **Proposition 3 (`prop:direct`, `main.tex:815-838`, `arXiv:2505.00554`) — universal completeness failure** (`Papers.arxiv_2505_00554.prop_direct_not_complete`, `Papers.arxiv_2505_00554.prop_direct_not_complete_two`): on `q = 1`, `g(u) = u²` (`d = 2`), `f₁(X) = X`, `s = 0` (`(claim₀, ()) ∈ R`), every prover strategy makes `directVerifier 2 m` output a valid `R'` claim with probability at most `2 * m / |F|` (strictly `< 1` whenever `2 * m < |F|`, which holds automatically for every finite field with a primitive 4th root of unity at `m = 2`).
- **Proposition 3 (`prop:direct`, `main.tex:815-838`, `arXiv:2505.00554`) — honest-prover failure even for linear `g(u) = u`** (`Papers.arxiv_2505_00554.prop_direct_honest_not_complete_linear`): at `m = 2`, `d = 1`, `f₁(X) = X`, `s = 0` (`∈ R`), the honest recursively folded evaluation `directFold w 2 X r` disagrees with `mlin[X](r)` on every `(r₀, r₁)` with `r₀ ≠ 0 ∧ r₁ ≠ 1`.
- **Proposition 3 (`prop:direct`, `main.tex:815-838`, `arXiv:2505.00554`) — non-representability as any `mlin` evaluation** (`Papers.arxiv_2505_00554.directFold_not_mlin_eval`): at `m = 2`, for `r₀ ≠ 0` and `r₁ ∉ {1, -1}`, the recursively folded functional `f ↦ directFold w 2 f r` is not equal to `f ↦ mlin[f](z)` for any `z ∈ F²`.

Downstream results not formalized (depend on refuted Proposition 3): multi-round generalized
reduction to `κ[f](r_1, ..., r_c)` for `c ≥ 2` (`main.tex:926, 933-943`).

## Formalization Notes

1. **Proposition 3 (`prop:direct`, `main.tex:815-838`, `arXiv:2505.00554`)**:
   In Protocol 4 (`proto:direct`, `main.tex:795-810`), the verifier only checks
   `p_k(1) + p_k(-1) = s_{k-1}` and sets `s_k = p_k(r_k)` in each round `k = 1, ..., m`, which is
   identically the multivariate sumcheck verifier over the hypercube `{-1, 1}^m`
   (`directVerifier_hypercube_sound`). For `m = 1`, the root-of-unity domain `{1, -1}` agrees with
   `{-1, 1}^1`, so Proposition 3 holds (`prop_direct_complete_one`, `prop_direct_sound_one`). For
   `m ≥ 2`, however, the univariate domain `{w^i | i < 2^m}` has `∑ w^{2i} = 0`, whereas
   `∑_{b ∈ {-1, 1}^m} b_1^2 = 2^m ≠ 0`, yielding probability-1 soundness failure
   (`Papers.arxiv_2505_00554.prop_direct_not_sound`) and universal completeness failure against
   every prover strategy (`Papers.arxiv_2505_00554.prop_direct_not_complete`,
   `Papers.arxiv_2505_00554.prop_direct_not_complete_two`; standing hypotheses witnessed by
   `Papers.arxiv_2505_00554.direct_standing_hypotheses_nonvacuous`). In addition, the honest
   recursive fold of `main.tex:800, 812, 878, 882` produces `directFold`, which matches Protocol 4
   with perfect completeness and soundness error `m * d / |F|` (`directReduction_fold_complete`,
   `directReduction_fold_sound`), but disagrees with `mlin[f](r)` even for linear `g(u) = u`
   (`Papers.arxiv_2505_00554.prop_direct_honest_not_complete_linear`) and does not match
   `mlin[f](z)` for any `z` (`Papers.arxiv_2505_00554.directFold_not_mlin_eval`).

2. **Intermediate degree bound in the proof of Proposition 1 (`main.tex:451-452`,
   `arXiv:2505.00554`)**:
   Proposition 1's asymptotic soundness claim `O(D / |F|)` holds unconditionally (for `2^m - 1 ≤ D`,
   `prop_mlex2unex_sound_le_two_mul` proves the exact bound `2 * D / |F|`, and
   `prop_mlex2unex_sound` proves `max (2^m - 1) (D + 2^(m-1)) / |F|` for all `D`). In the proof
   at `main.tex:451-452`, the intermediate single-check error is written as `≤ D / |F|`, treating
   `((1 ± X^(2^(m-1))) / 2) * f_{0,sq/no}` as degree `≤ D` rather than `≤ D + 2^(m-1)`. The
   witness `Papers.arxiv_2505_00554.mlex2unex_proof_bound_witness` constructs an explicit false
   statement over `ZMod 5` (`m = 2, D = 0`) that is accepted on two points `r ∈ {2, 3}`
   (probability `2/5 > 0 = D / |F|`).

3. **Intermediate degree bound and odd-index range in Proposition 2 (`main.tex:573, 624, 660, 717, 723`,
   `arXiv:2505.00554`)**:
   Proposition 2's asymptotic soundness claim `O(d m D / |F|)` holds unconditionally (for
   `2^m - 1 ≤ D`, `prop_dgm_sound_of_degBound_ge` proves the tighter bound
   `m * ((2 * D + 1) / (|F| - 1) + d / |F|)` because all `2 * d + 3` checks in a round share the
   single random nonzero point `x ∈ Fˣ`). In the proof at `main.tex:717, 723`, each check is
   bounded by `D / (|F| - 1)`, whereas clearing `x⁻¹` in `c(x) = x^(N - 1) * h(x⁻¹)` yields
   `X^D c(X) - X^(N - 1 + D) h(X⁻¹)` of degree up to `2 * D`. The witness
   `Papers.arxiv_2505_00554.dgm_degree_check_root_count_witness` exhibits polynomials
   `h, c` of degree `≤ D = 2` over `ZMod 7` with `deg(h) = 2 ≥ N = 1` whose degree check passes on
   `2 * D = 4 > D` nonzero points `{1, 2, 3, 4}`. Additionally, in `main.tex:573, 624, 660`, the
   odd-index sums over `j ∈ [0, ⌊d/2⌋]` evaluate `2j + 1 = d + 1 > d` when `d` is even; the
   formalization sums uniformly over `j ∈ [0, d]` split on `j % 2`, matching `g_j = 0` for `j > d`.

## Module Structure & Paper-to-Lean Map

| Paper Reference (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2505_00554.*`) |
| --- | --- | --- |
| §2 Preliminaries (`main.tex:243-348`) | `Defs.lean` | `BoundedPoly`, `polyOracle`, `polyVecOracle`, `dft_coeff_extraction`, `sum_eval_eq_card_mul_eval_zero`, `unex`, `mlex`, `evenPart`, `oddPart`, `iterFoldPoly`, `mlin`, `iterFoldPoly_eq_C_eval_mlin`, `eval_eq_eval_mlin_pow` |
| Protocol 1 (`proto:sumcheck`, `main.tex:312-326`) | `Defs.lean` | `domainPartialSum`, `domainRoundPoly`, `multivariateSumcheck`, `multivariateSumcheck_complete`, `multivariateSumcheck_sound` (recalled 1:1 from `Cslib.Interactive.Sumcheck`) |
| §3.1 CRT Interpolation (`eq:crt_interpolation`, `main.tex:380-382`) | `MlexToUnex.lean` | `squarePart`, `nonSquarePart`, `crt_interpolation`, `fold_unex_eq` |
| §3.2 Protocol 2 & Proposition 1 (`proto:mlex2unex`, `prop:mlex2unex`, `main.tex:391-462`) | `MlexToUnex.lean` | `MlexToUnexStmt`, `mlexToUnexRel`, `mlexToUnexReduction`, `mlexToUnex_queryBounded`, `prop_mlex2unex_complete`, `prop_mlex2unex_rbrSound`, `prop_mlex2unex_sound`, `prop_mlex2unex_sound_le_two_mul`, `prop_mlex2unex_metrics`, `mlex2unex_proof_bound_witness` |
| §3.3 Round Reduction (`sec:round_reduction`, `main.tex:496-512`) | `MlexToUnex.lean` | `EarlyStopStmt`, `earlyStop_eval_eq_foldedVec`, `roundReduction_log_bound` |
| §4.1–4.2 DGM Algebra & Flaw (`eq:dgmFlaw`, `eq:g_j`, `eq:dgmFix`, `eq:q_j`, `main.tex:526-646`) | `DGMAlgebra.lean` | `eval_eq_on_roots_iff_even_odd`, `composePoly`, `lineExpansionCoeff`, `composePoly_foldPoly`, `evenPart_oddPart_composePoly`, `dgm_original_flaw_witness`, `reversePoly`, `degCheckPoly`, `degree_lt_of_degCheckPoly_eq_zero`, `dgm_shift_quotient_identity`, `dgm_degree_corrected_identity` |
| §4.2 Protocol 3 & Proposition 2 (`proto:dgm`, `prop:dgm`, `main.tex:647-783`) | `DGMReduction.lean` | `DGMClaim`, `dgmRel`, `dgmRel_zero_iff`, `dgmRel_last_iff`, `dgmRoundQueryDecide_queryBounded`, `dgmRound`, `dgmReduction`, `dgmRound_complete`, `dgmRound_rbrSound`, `prop_dgm_complete`, `prop_dgm_sound`, `prop_dgm_sound_of_degBound_ge`, `prop_dgm_metrics`, `dgm_degree_check_root_count_witness` |
| §4.3 Protocol 4 & Proposition 3 (`proto:direct`, `prop:direct`, `main.tex:784-900`) | `DirectReduction.lean` | `mlin_eval_interp`, `directStepVec_eq_mlin`, `directFold`, `directReduction`, `directVerifier`, `directReduction_fold_complete`, `directReduction_fold_sound`, `prop_direct_complete_one`, `prop_direct_sound_one`, `directHyperReduction_complete`, `directVerifier_hypercube_sound`, `prop_direct_not_sound`, `prop_direct_not_complete`, `prop_direct_not_complete_two`, `prop_direct_honest_not_complete_linear`, `directFold_not_mlin_eval`, `direct_standing_hypotheses_nonvacuous` |
| §4.3 Generalization Sketch (`eq:quotients`, `main.tex:902-980`) | `DirectGeneralization.lean` | `kronBase`, `kron`, `eval_eq_eval_kron_pow`, `generalized_direct_round_sum`, `kron_quotient_decomposition`, `kron_quotient_decomposition_unique`, `triangular_sum_eq`, `triangular_work_sum_lt` |
| Joint Non-Vacuity Witnesses | `Witnesses.lean` | `prop_mlex2unex_nonvacuous`, `prop_dgm_nonvacuous`, `prop_direct_nonvacuous` |

## Upstream Reuse

This formalization builds directly on upstream `CslibFrontier` and `Mathlib` declarations:
- `CslibFrontier.Computability.Interactive.{Basic,Security,Plain,Sequential,Sumcheck}` (`OracleInterface`, `Spec`, `Verifier`, `Reduction`, `World.plain`, `Complete`, `RbrSound`, `Sound`, `Reduction.iterate`, `Complete.iterate`, `RbrSound.iterate`, `Sumcheck.proof`, `Sumcheck.proof_complete`, `Sumcheck.proof_sound`),
- `CslibFrontier.Languages.Probabilistic.QueryCount` (`Cslib.OracleComp.IsQueryBounded`),
- `CslibFrontier.Probability.PMF.{PolynomialAgreement,Uniform}` (`toOuterMeasure_uniformOfFintype_le_of_eval_eq`, `toOuterMeasure_uniformOfFintype`),
- `CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension` (`Cslib.BitString.multilinearExtension`, `indicatorPoly`, `bitPoint`, `eval_multilinearExtension`),
- `CslibFrontier.Foundations.Data.BitString.{Basic,Binary}` (`Cslib.BitString.equivFin`, `val_equivFin_cons`, `val_equivFin_eq_sum`),
- `CslibFrontier.Crypto.Protocols.FRI.Folding` (`polyComp`, `reconstructPoly`, `foldPoly`, `reconstructPoly_polyComp`, `degree_polyComp_lt`, `degree_foldPoly_lt`, `isPrimitiveRoot_pow_two_pow`),
- `Mathlib.LinearAlgebra.Lagrange`, `Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots`, `Mathlib.Algebra.Polynomial.Div`, and `Mathlib.Algebra.Field.ZMod`.
