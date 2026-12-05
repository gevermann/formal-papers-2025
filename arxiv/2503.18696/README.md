# Quantum Advantage in Testing (Local) Convexity and Monotonicity of Function (`arXiv:2503.18696`)

Lean 4 (`v4.36.0`) formalization of Nhat A. Nghiem, *Quantum Advantage in Testing (Local)
Convexity and Monotonicity of Function* (`arXiv:2503.18696`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms.

All sound definitions, block-encoding primitives (Definition 1 and Appendix A Lemmas 6–14), Quantum
Singular Value Transformation (Lemma 1), inner-product and multivariate polynomial evaluation
constructions (Lemmas 4–5 and Appendices C–D), and convexity/monotonicity spectral and Jensen
reductions (Sections 2–4) are formalized in `namespace Papers.arxiv_2503_18696`. Four key claims
in the source preprint are refuted unconditionally under all standing and local hypotheses by
public, `0-sorry` disproof theorems paired with non-vacuity witnesses and sharp positive repairs
(see `## Refuted Key Results` and `## Formalization Notes`). Downstream `O(log² n)` complexity
claims depending strictly on the refuted Lemma 2 are omitted.

## Source & Attribution

- **Title**: *Quantum Advantage in Testing (Local) Convexity and Monotonicity of Function*
- **Author(s)**: Nhat A. Nghiem
- **Copyright**: Copyright © 2025 Nhat A. Nghiem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.18696 (`arXiv:2503.18696`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

The following compiled claims from `main.tex` (`arXiv:2503.18696`)
are refuted unconditionally under standard Lean axioms under all standing and local hypotheses:

1. **Lemma 2 (`lemma: largestsmallest`, `main.tex:166-169`, `arXiv:2503.18696`)** — Disproved by
   `Papers.arxiv_2503_18696.refute_lemma_largestsmallest` (via the unconditional adversary lower
   bound `Papers.arxiv_2503_18696.blockEncoding_query_lower_bound`, with non-vacuity witnesses
   `Papers.arxiv_2503_18696.searchDiagMatrix_gap_zero` and
   `Papers.arxiv_2503_18696.searchDiagMatrix_gap_marked`). Any black-box quantum algorithm
   estimating the largest eigenvalue of an `n × n` positive-semidefinite Hermitian matrix with
   constant top spectral gap `1/2` to additive error `ε < 1/4` from a unitary block encoding
   requires `Ω(√n)` queries, refuting the claimed `O(T_A · ε⁻¹ · (log n + log ε⁻¹))` bound.
2. **Section 2.2 cyclic `ℳ₃` convexity criterion and shifted-matrix PSD claim (`main.tex:173, 178`,
   `arXiv:2503.18696`)** — Disproved by `Papers.arxiv_2503_18696.trace_matrixM3_eq_zero`,
   `Papers.arxiv_2503_18696.refute_sec22_M3_criterion_always_nonpos`,
   `Papers.arxiv_2503_18696.refute_sec22_M3_criterion_strictly_convex`, and
   `Papers.arxiv_2503_18696.refute_sec22_shifted_M3_psd` (under the standing-hypothesis witness
   `Papers.arxiv_2503_18696.sec2_standing_hypotheses_inhabited`). Because the cyclic difference
   matrix `ℳ₃` telescopes to trace `0`, its smallest eigenvalue is always `≤ 0` and strictly
   negative on every strictly convex polynomial over every strictly increasing grid of size
   `n ≥ 2`; furthermore, `(1/(2√n))(I - ℳ₃)` is not positive semidefinite for `n = 2`.
3. **Lemma 3 (`lemma: constructingm1`, `main.tex:174-177`, `arXiv:2503.18696`)** — Disproved by
   `Papers.arxiv_2503_18696.refute_lemma_constructingm1`. Under Section 2's standing hypotheses
   (`f(x) = (1/2) x²`, `𝒫 = 1/2`, `𝒬 = 1`, `n = 2`, `x = (-1/2, 1/2)`), the target matrix
   `(1/√2) ℳ₃` has operator norm `√2 > 1` and therefore admits no exact unitary block encoding of
   any ancilla dimension.
4. **Appendix B unscaled circulant difference matrix `L` (`sec: constructingm1`,
   `main.tex:375-380`, `arXiv:2503.18696`)** — Disproved by
   `Papers.arxiv_2503_18696.refute_circulantDiffL_blockEncoding`. For every `n ≥ 2`,
   `‖L e₀‖₂ = √2 > 1`, so `L` has operator norm at least `√2` and cannot be block-encoded without
   an extra subnormalization factor.

Downstream results not formalized (depend on refuted Lemma 2): the `O(log² n)` complexity claims
for second-derivative convexity testing (Section 2.1, `main.tex:170`), first-derivative convexity
testing (Section 2.2, `main.tex:178`), and monotonicity testing (Section 4, `main.tex:226`).

## Formalization Notes

During formalization of `arXiv:2503.18696`, several mathematical discrepancies in the compiled
source (`main.tex`) were identified and resolved with formal
witnesses and sharp repairs under standard Lean axioms:

- **Query complexity of largest-eigenvalue estimation (Lemma 2, `main.tex:166-169`)**: Lemma 2
  claims that given a unitary block encoding `U_A` of an `n × n` positive-semidefinite Hermitian
  matrix `A` with an `O(1)` gap between its two largest eigenvalues, `λ_max(A)` can be estimated to
  additive precision `ε` in `O(T_A · ε⁻¹ · (log n + log ε⁻¹))` time. For the unstructured-search
  diagonal family `A_x = diag(1/2, x_0, …, x_{N-1})` (`n = N + 1`, `x ∈ {0, 1}^N` of Hamming weight
  `0` or `1`), every `A_x` is Hermitian, PSD, has operator norm `≤ 1`, exact top spectral gap `1/2`,
  and an exact 1-ancilla unitary block encoding implementable with one phase-oracle query. Ambainis's
  adversary theorem (`Cslib.Quantum.one_sub_two_mul_sqrt_mul_sqrt_le_two_mul_of_neighbors`) yields
  `(1 - 2√(δ(1 - δ))) √N ≤ 2T` (`blockEncoding_query_lower_bound`), refuting the polylogarithmic
  claim (`refute_lemma_largestsmallest`). The spectral reductions in Sections 2.1 and 4 that precede
  the invocation of Lemma 2 are fully formalized (`exists_blockEncoding_shifted_M2`,
  `shifted_M2_posSemidef`, `shifted_M2_max_eigenvalue`, `exists_blockEncoding_shifted_M1_inc`,
  `exists_blockEncoding_shifted_M1_dec`, `shifted_M1_spectral_criteria`).
- **Cyclic wrap-around in `ℳ₃` (Section 2.2, `main.tex:173, 178`) and sharp repair**: Defining
  `ℳ₃ = (1/𝒫) ∑_{i=1}^n (f'(x_{i+1}) - f'(x_i)) |i-1⟩⟨i-1|` with cyclic wrap-around `x_{n+1} = x_1`
  forces `Tr(ℳ₃) = 0` (`trace_matrixM3_eq_zero`), making `λ_min(ℳ₃) > 0` impossible
  (`refute_sec22_M3_criterion_always_nonpos`) and strictly negative for strictly convex polynomials
  (`refute_sec22_M3_criterion_strictly_convex`). Moreover, `(1/(2√n))(I - ℳ₃)` is not PSD at `n = 2`
  (`refute_sec22_shifted_M3_psd`). Dropping the wrap-around term at index `n - 1` yields the sharp
  repair `nonCyclicDiffMatrix`, whose diagonal entries are all `≥ 0` iff `i ↦ f'(x_i)` is monotone
  (`nonCyclicDiffMatrix_nonneg_iff`).
- **Operator norm of `(1/√n) ℳ₃` and Appendix B's `L` (Lemma 3, `main.tex:174-177, 375-380`) and
  sharp repair**: Because `‖L‖ ≥ √2 > 1` for all `n ≥ 2` (`refute_circulantDiffL_blockEncoding`)
  and `‖(1/√2) ℳ₃‖ = √2 > 1` under the standing hypotheses (`refute_lemma_constructingm1`), neither
  `L` nor `(1/√n) ℳ₃` admits a factor-1 unitary block encoding. Introducing the tight `1/2` factor
  yields exact unitary block encodings of `(1/2) L` (`exists_blockEncoding_half_circulantDiffL`)
  and `(1/(2√n)) ℳ₃` (`exists_blockEncoding_half_sqrt_M3`) via the Appendix B pipeline.
- **Sample-vector norm scaling in Section 2 setup (`main.tex:140`)**: Amplitude-encoding a vector
  `x ∈ [-1/2, 1/2]^n` divides by `‖x‖₂`, which equals `√n / 2` on the constant `1/2` vector
  (`norm_half_vec_eq_sqrt_div_two`). Amplifying `diag(x) / ‖x‖₂` back to `diag(x)` via Lemma 12
  therefore requires QSVT degree `O(‖x‖₂ log(‖x‖₂ / ε))` (`exists_blockEncoding_diag_amplified`),
  scaling as `Θ(√n)` rather than `O(1)` when `‖x‖₂ = Θ(√n)`.
- **Sign of the `|1⟩⟨1|` entry in Sections 2.3 and 3 (`main.tex:188, 217`)**: Applying a polynomial
  `f` via QSVT (Section 2.3) or multivariate block encoding (Section 3) to `s σ_z = diag(s, -s)`
  produces `diag(f(s), f(-s))`, which disagrees with `f(s) σ_z = diag(f(s), -f(s))` whenever `f` is
  not odd (`refute_sec23_qsvt_sign_claim`, `refute_sec3_sign_claim`). However, the `|0⟩⟨0|` block
  still equals `f(s)` and amplitude extraction on `|anc₀⟩ ⊗ |0⟩` succeeds as intended
  (`sec23_jensen_amplitude_extract`, `sec3_jensen_eval_avg_appendixD`).
- **Lemma 4 (`main.tex:184-187`) vs. Appendix C (`main.tex:389-402`)**: Lemma 4 holds verbatim with
  exact factor `1` (`lemma_detaillambdax`) via direct conjugation `(I_a ⊗ U_λᴴ) U_X (I_a ⊗ U_λ) ⊗ σ_z`;
  the density-matrix circuit in Appendix C is also formalized faithfully and yields factor `1/4`
  (`appendixC_densityMatrix_blockEncoding`).

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2503_18696` | Status |
| :--- | :--- | :--- |
| Def. 1 & Eq. (action) (`L247-270`) | `IsExactBlockEncoding`, `IsBlockEncoding`, `isExactBlockEncoding_action_orthogonal`, `isExactBlockEncoding_self`, `isExactBlockEncoding_pad_ancilla`, `isExactBlockEncoding_pauliZ_kronecker_one` | Formalized |
| Lemma 1 (`lemma: theorem56`, `L143-154`) | `lemma_theorem56`, `lemma_theorem56_exact`, `lemma_theorem56_diagonal` | Formalized |
| Sec. 2 setup & Sec. 2.1 (`L140, 155-171`) | `norm_half_vec_eq_sqrt_div_two`, `exists_blockEncoding_diag_normalized`, `exists_blockEncoding_diag_amplified`, `exists_blockEncoding_polyDiag`, `exists_blockEncoding_M1`, `exists_blockEncoding_M2`, `exists_blockEncoding_shifted_M2`, `shifted_M2_posSemidef`, `shifted_M2_max_eigenvalue`, `poly_convexOn_of_deriv2_nonneg` | Formalized (`O(log² n)` claim omitted) |
| Lemma 2 (`lemma: largestsmallest`, `L166-169`) | `refute_lemma_largestsmallest`, `blockEncoding_query_lower_bound` | Refuted |
| Sec. 2.2 `ℳ₃` & Lemma 3 / App. B (`L172-179, 354-387`) | `trace_matrixM3_eq_zero`, `refute_sec22_M3_criterion_always_nonpos`, `refute_sec22_M3_criterion_strictly_convex`, `refute_sec22_shifted_M3_psd`, `refute_lemma_constructingm1`, `refute_circulantDiffL_blockEncoding`, `exists_blockEncoding_half_circulantDiffL`, `exists_blockEncoding_half_sqrt_M3`, `nonCyclicDiffMatrix_nonneg_iff` | Refuted + sharp repairs |
| Sec. 2.3, Lemma 4 & App. C (`L180-196, 389-402`) | `lemma_detaillambdax`, `appendixC_densityMatrix_blockEncoding`, `refute_sec23_qsvt_sign_claim`, `sec23_jensen_amplitude_extract`, `univariate_jensen_of_convexOn` | Formalized + sign note |
| Sec. 3, Lemma 5 & App. D (`L199-217, 404-406`) | `lemma_multivariatefunction_appendixD`, `lemma_multivariatefunction_weighted`, `lemma_multivariatefunction_approx`, `sec3_jensen_avg_eval`, `sec3_jensen_eval_avg_appendixD`, `refute_sec3_sign_claim`, `multivariate_jensen_of_convexOn` | Formalized + sign note |
| Sec. 4 (`L220-226`) | `exists_blockEncoding_shifted_M1_inc`, `exists_blockEncoding_shifted_M1_dec`, `shifted_M1_spectral_criteria`, `poly_monotoneOn_of_deriv_nonneg`, `poly_antitoneOn_of_deriv_nonpos` | Formalized (`O(log² n)` claim omitted) |
| Lemma 6 (`lemma: improveddme`, `L272-275`) | `exists_blockEncoding_densityMatrix` | Formalized |
| Lemma 7 (`lemma: product`, `L287-290`) | `exists_blockEncoding_mul`, `exists_blockEncoding_mul_approx` | Formalized |
| Lemma 8 (`lemma: tensorproduct`, `L292-297`) | `exists_blockEncoding_kronecker`, `exists_blockEncoding_piKronecker` | Formalized |
| Lemma 9 (`lemma: As`, `L299-302`) | `exists_blockEncoding_sparse` | Formalized |
| Lemma 10 (`lemma: sumencoding`, `L305-308`) | `exists_blockEncoding_lcu_signs`, `exists_blockEncoding_lcu_weighted` | Formalized |
| Lemma 11 (`lemma: scale`, `L310-321`) | `exists_blockEncoding_scale`, `exists_blockEncoding_scale_real` | Formalized |
| Lemma 12 (`lemma: amp_amp`, `L324-340`) | `lemma_amp_amp`, `exists_blockEncoding_amplify`, `exists_odd_amp_polynomial` | Formalized |
| Lemma 13 (`lemma: projector`, `L342-347`) | `exists_blockEncoding_projector` | Formalized |
| Lemma 14 (`lemma: diagonal`, `L348-351`) | `exists_blockEncoding_diagonal_of_statePrep`, `exists_blockEncoding_diagonal_of_statePrep_padded`, `bitwiseCnotCircuit` | Formalized |

## Modules

- `Papers/arxiv-2503.18696.lean`: top-level public re-export module.
- `Papers/arxiv-2503.18696/BlockEncoding.lean`: Definition 1, action identity, Corollaries 1–3, and Lemmas 6–8, 10–11, 13–14.
- `Papers/arxiv-2503.18696/SparseBlockEncoding.lean`: Lemma 9 (sparse-access block encoding).
- `Papers/arxiv-2503.18696/EigenvalueLowerBound.lean`: Ambainis adversary lower bound disproving Lemma 2.
- `Papers/arxiv-2503.18696/FejerRiesz.lean`: real Fejér–Riesz spectral factorization on `[-1, 1]`.
- `Papers/arxiv-2503.18696/QSP.lean`: reflection-convention Quantum Signal Processing theorem.
- `Papers/arxiv-2503.18696/QSVTCore.lean`: projector-controlled phase modulation and alternating QSVT sequences.
- `Papers/arxiv-2503.18696/ContractionDilation.lean`: Hermitian functional calculus, Powers–Størmer bound, and canonical contraction dilation.
- `Papers/arxiv-2503.18696/QSVT.lean`: Lemma 1 (QSVT polynomial transformation).
- `Papers/arxiv-2503.18696/AmpPoly.lean`: elementary Landau-kernel odd amplification polynomial approximation.
- `Papers/arxiv-2503.18696/Amplification.lean`: Lemma 12 (uniform singular value amplification).
- `Papers/arxiv-2503.18696/UnivariateConvexity.lean`: Sections 2, 4, Lemmas 3–4, Appendices B–C, unconditional refutations, and sharp repairs.
- `Papers/arxiv-2503.18696/MultivariateConvexity.lean`: Section 3, Lemma 5, Appendix D, and multivariate Jensen pipeline.

## Upstream Dependencies

- **`Mathlib`**: `Matrix.unitaryGroup`, `Matrix.IsHermitian.cfc`, `Matrix.PosSemidef`, `EuclideanSpace`, `Polynomial.Chebyshev.T`, `ConvexOn`, `MonotoneOn`, `AntitoneOn`, `intervalIntegral`.
- **`Cslib` & `CslibFrontier`**: `Cslib.Quantum.ket`, `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceLeft`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.Gate.hadamardMatrix`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate.cnot`, `Cslib.Quantum.phaseOracle`, `Cslib.Quantum.one_sub_two_mul_sqrt_mul_sqrt_le_two_mul_of_neighbors` (`CslibFrontier.Computability.QueryComplexity.Quantum.AmbainisAdversary`).
