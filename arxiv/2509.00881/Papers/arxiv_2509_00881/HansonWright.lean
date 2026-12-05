module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingvar Ziemann, "An Elementary Proof of the
   Hanson-Wright Inequality", arXiv:2509.00881, https://arxiv.org/abs/2509.00881. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00881.AuxiliaryLemmas

import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2509_00881.MartingaleComparison
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Elementary Proof of the Hanson–Wright Inequality: Main MGF and Tail Bounds

Synthesis of the hollow martingale-tower Gaussian comparison and auxiliary squared-variable moment
bounds to establish the main moment-generating function and two-regime tail inequalities of Ingvar
Ziemann (`arXiv:2509.00881v1`), proved under standard Lean axioms:

1. **Sub-Gaussian off-diagonal MGF bound**: combining the coordinate-by-coordinate Gaussian
   comparison (`mgf_quadForm_offDiag_le_gaussian`) on a canonical product Gaussian space with the
   spectral Gaussian hollow MGF bound (`gaussian_offDiag_quadForm_mgf_le`) yields nonnegative,
   two-sided, and reciprocal-interval exponential moment bounds for `quadForm A.offDiagPart X`
   (`offDiag_quadForm_mgf_le`, `offDiag_quadForm_mgf_le_of_abs_le`,
   `offDiag_quadForm_mgf_le_of_le_inv`).
2. **Centering decomposition and Cauchy–Schwarz MGF synthesis**: symmetrization and expectation
   splitting decompose `quadForm M X - ∫ quadForm M X` into a centered diagonal sum and a hollow
   quadratic form (`quadForm_sub_integral_eq_diag_add_offDiag`). For diagonal-free matrices, the
   hollow bound applies directly with constants `(c₁, c₂) = (2, 1)` without Cauchy–Schwarz
   (`hansonWright_mgf_le_of_isDiagFree`). For general matrices, applying `L²` Cauchy–Schwarz at
   `2 * lam` combines the diagonal and hollow bounds with `(c₁, c₂) = (20, 4)`
   (`hansonWright_mgf_le_general`), unified via `hansonWrightC1` and `hansonWrightC2` in
   `hansonWright_mgf_le`. All bounds hold for mutually independent `σ²`-sub-Gaussian coordinates on
   any finite index type, generalizing the identical-distribution hypothesis of the paper.
3. **Chernoff optimization and two-regime tail bounds**: evaluating the closed-endpoint two-sided
   MGF bound at `lam = min (t / (2 * c₁ * σ ^ 4 * frobeniusNormSq M)) (1 / (3 * c₂ * σ ^ 2 * ‖M‖))`
   yields the exact constants `4 * c₁` and `6 * c₂` in `hansonWright_tail_le`, along with
   diagonal-free and general specializations and degenerate `σ = 0 ∨ M = 0` almost-everywhere zero
   characterizations.
4. **`Fin n` vector-transpose form and intended-domain non-vacuity**:
   `dotProduct_mulVec_eq_quadForm` identifies `x ⬝ᵥ (M *ᵥ x)` with `quadForm M X`, yielding
   `hansonWright_mgf_le_fin` and `hansonWright_tail_le_fin`, and
   `exists_intended_domain_hansonWright_witness` exhibits concrete `2 × 2` Rademacher and Gaussian
   witnesses in both the diagonal-free and non-diagonal-free regimes with nontrivial `< 1` tail
   bounds.

## Main declarations

* `Papers.arxiv_2509_00881.offDiag_quadForm_mgf_le`,
  `Papers.arxiv_2509_00881.offDiag_quadForm_mgf_le_of_abs_le`,
  `Papers.arxiv_2509_00881.offDiag_quadForm_mgf_le_of_le_inv`.
* `Papers.arxiv_2509_00881.quadForm_sub_integral_eq_diag_add_offDiag`,
  `Papers.arxiv_2509_00881.hansonWright_mgf_le_of_isDiagFree_abs`,
  `Papers.arxiv_2509_00881.hansonWright_mgf_le_of_isDiagFree`,
  `Papers.arxiv_2509_00881.hansonWright_mgf_le_of_isDiagFree_Ico`,
  `Papers.arxiv_2509_00881.hansonWright_mgf_le_general_abs`,
  `Papers.arxiv_2509_00881.hansonWright_mgf_le_general`,
  `Papers.arxiv_2509_00881.hansonWright_mgf_le_general_Ico`.
* `Papers.arxiv_2509_00881.hansonWrightC1`, `Papers.arxiv_2509_00881.hansonWrightC2`,
  `Papers.arxiv_2509_00881.hansonWright_mgf_le_abs`,
  `Papers.arxiv_2509_00881.hansonWright_mgf_le`,
  `Papers.arxiv_2509_00881.hansonWright_mgf_le_Ico`.
* `Papers.arxiv_2509_00881.hansonWright_tail_le`,
  `Papers.arxiv_2509_00881.hansonWright_tail_le_of_isDiagFree`,
  `Papers.arxiv_2509_00881.hansonWright_tail_le_general`,
  `Papers.arxiv_2509_00881.quadForm_sub_integral_ae_eq_zero_of_eq_zero`,
  `Papers.arxiv_2509_00881.hansonWright_tail_eq_zero_of_eq_zero`.
* `Papers.arxiv_2509_00881.dotProduct_mulVec_eq_quadForm`,
  `Papers.arxiv_2509_00881.hansonWright_mgf_le_fin`,
  `Papers.arxiv_2509_00881.hansonWright_tail_le_fin`,
  `Papers.arxiv_2509_00881.exists_intended_domain_hansonWright_witness`.

## Source correspondence

* `sections/paper.tex`:
  * Section 2, equation (2.6) (`\label{eq:offdiag}`, lines 98–101) ↔ `offDiag_quadForm_mgf_le`,
    `offDiag_quadForm_mgf_le_of_abs_le`, `offDiag_quadForm_mgf_le_of_le_inv`.
  * Section 1, Theorem 1, equation (1.1) (lines 6–12) and Section 2, Cauchy–Schwarz synthesis
    (lines 119–136) ↔ `hansonWrightC1`, `hansonWrightC2`, `hansonWright_mgf_le_of_isDiagFree`,
    `hansonWright_mgf_le_general`, `hansonWright_mgf_le`, `hansonWright_mgf_le_Ico`,
    `hansonWright_mgf_le_fin`.
  * Section 1, Theorem 1, equation (1.2) (lines 13–17) ↔ `hansonWright_tail_le`,
    `hansonWright_tail_le_of_isDiagFree`, `hansonWright_tail_le_general`,
    `hansonWright_tail_le_fin`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00881

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator

/-! ### 1. Sub-Gaussian off-diagonal MGF bounds -/

section OffDiagMGF

private lemma offDiagPart_neg {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (-A).offDiagPart = -A.offDiagPart := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.offDiagPart_apply_diag]
  · simp [Matrix.offDiagPart_apply_of_ne, hij]

private lemma quadForm_neg {Ω ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (X : ι → Ω → ℝ) (ω : Ω) :
    quadForm (-A) X ω = -quadForm A X ω := by
  simp only [quadForm_def, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma frobeniusNormSq_neg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNormSq (-M) = frobeniusNormSq M := by
  simp only [frobeniusNormSq_def, Matrix.neg_apply, neg_sq]

private lemma isSymm_neg {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsSymm) : (-A).IsSymm := by
  ext i j
  simpa using congrArg Neg.neg (hA.apply i j)

/-- **Sub-Gaussian off-diagonal quadratic-form MGF bound**: for mutually independent
`σ²`-sub-Gaussian random variables `X`, symmetric `A : Matrix ι ι ℝ`, and `0 ≤ lam` with
`3 * σ ^ 2 * ‖A.offDiagPart‖ * lam ≤ 1`, `exp (lam * quadForm A.offDiagPart X)` is `P`-integrable
and its expectation is at most `exp (2 * lam ^ 2 * σ ^ 4 * frobeniusNormSq A.offDiagPart)`. -/
theorem offDiag_quadForm_mgf_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P) {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : 3 * σ ^ 2 * ‖A.offDiagPart‖ * lam ≤ 1) :
    Integrable (fun ω ↦ Real.exp (lam * quadForm A.offDiagPart X ω)) P ∧
      ∫ ω, Real.exp (lam * quadForm A.offDiagPart X ω) ∂P ≤
        Real.exp (2 * lam ^ 2 * σ ^ 4 * frobeniusNormSq A.offDiagPart) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let P' : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 v
  let G : ι → (ι → ℝ) → ℝ := fun i ω' ↦ ω' i
  have hindepG : iIndepFun G P' :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hG (i : ι) : HasLaw (G i) (gaussianReal 0 v) P' :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hgauss := gaussian_offDiag_quadForm_mgf_le hindepG hG hA hlam0 hlam
  have hcmp := mgf_quadForm_offDiag_le_gaussian hA hindep hX hindepG hG lam hgauss.1
  exact ⟨hcmp.1, hcmp.2.trans hgauss.2⟩

/-- **Two-sided sub-Gaussian off-diagonal quadratic-form MGF bound**: for mutually independent
`σ²`-sub-Gaussian random variables `X`, symmetric `A : Matrix ι ι ℝ`, and any real `lam` satisfying
`3 * σ ^ 2 * ‖A.offDiagPart‖ * |lam| ≤ 1`, `exp (lam * quadForm A.offDiagPart X)` is `P`-integrable
and its expectation is at most `exp (2 * lam ^ 2 * σ ^ 4 * frobeniusNormSq A.offDiagPart)`. -/
theorem offDiag_quadForm_mgf_le_of_abs_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P) {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) {lam : ℝ} (hlam : 3 * σ ^ 2 * ‖A.offDiagPart‖ * |lam| ≤ 1) :
    Integrable (fun ω ↦ Real.exp (lam * quadForm A.offDiagPart X ω)) P ∧
      ∫ ω, Real.exp (lam * quadForm A.offDiagPart X ω) ∂P ≤
        Real.exp (2 * lam ^ 2 * σ ^ 4 * frobeniusNormSq A.offDiagPart) := by
  rcases le_total 0 lam with hlam0 | hlam0
  · exact offDiag_quadForm_mgf_le hindep hX hA hlam0 (by rwa [abs_of_nonneg hlam0] at hlam)
  · have hneg := offDiag_quadForm_mgf_le hindep hX (isSymm_neg hA) (neg_nonneg.mpr hlam0)
      (by rwa [offDiagPart_neg, norm_neg, ← abs_of_nonpos hlam0])
    have hfun : (fun ω ↦ Real.exp ((-lam) * quadForm (-A).offDiagPart X ω)) =
        fun ω ↦ Real.exp (lam * quadForm A.offDiagPart X ω) := by
      funext ω
      rw [offDiagPart_neg, quadForm_neg]
      ring_nf
    rw [hfun, offDiagPart_neg, frobeniusNormSq_neg, neg_sq] at hneg
    exact hneg

/-- Reciprocal-interval specialization of `offDiag_quadForm_mgf_le` for `0 < σ`,
`A.offDiagPart ≠ 0`, and `lam ∈ [0, (3 * σ ^ 2 * ‖A.offDiagPart‖)⁻¹]`. -/
theorem offDiag_quadForm_mgf_le_of_le_inv {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P) (hσ : 0 < σ)
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (hA0 : A.offDiagPart ≠ 0) {lam : ℝ}
    (hlam : lam ∈ Icc 0 ((3 * σ ^ 2 * ‖A.offDiagPart‖)⁻¹)) :
    Integrable (fun ω ↦ Real.exp (lam * quadForm A.offDiagPart X ω)) P ∧
      ∫ ω, Real.exp (lam * quadForm A.offDiagPart X ω) ∂P ≤
        Real.exp (2 * lam ^ 2 * σ ^ 4 * frobeniusNormSq A.offDiagPart) := by
  have hnorm : 0 < ‖A.offDiagPart‖ := norm_pos_iff.mpr hA0
  have hpos : 0 < 3 * σ ^ 2 * ‖A.offDiagPart‖ := by positivity
  refine offDiag_quadForm_mgf_le hindep hX hA hlam.1 ?_
  calc 3 * σ ^ 2 * ‖A.offDiagPart‖ * lam
      ≤ 3 * σ ^ 2 * ‖A.offDiagPart‖ * (3 * σ ^ 2 * ‖A.offDiagPart‖)⁻¹ :=
        mul_le_mul_of_nonneg_left hlam.2 hpos.le
    _ = 1 := mul_inv_cancel₀ hpos.ne'

end OffDiagMGF

/-! ### 2. Centering decomposition, Cauchy–Schwarz synthesis, and unified MGF bounds -/

section HansonWrightMGF

/-- Replacing `M` by `symPart M` leaves the centered quadratic form unchanged. -/
theorem quadForm_sub_integral_symPart {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} (M : Matrix ι ι ℝ) (X : ι → Ω → ℝ) (ω : Ω) :
    quadForm (symPart M) X ω - ∫ ω', quadForm (symPart M) X ω' ∂P =
      quadForm M X ω - ∫ ω', quadForm M X ω' ∂P := by
  simp_rw [quadForm_symPart]

/-- Expectation of `quadForm M X` for mutually independent `σ²`-sub-Gaussian coordinates. -/
theorem integral_quadForm_eq_sum_diag_of_hasSubgaussianMGF {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P) (M : Matrix ι ι ℝ) :
    ∫ ω, quadForm M X ω ∂P = ∑ i : ι, M i i * ∫ ω, X i ω ^ 2 ∂P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact integral_quadForm_eq_sum_diag M hindep (fun i ↦ (hX i).integrable)
    (fun i ↦ ((hX i).memLp 2).integrable_sq) (fun i ↦ (hX i).integral_eq_zero)

/-- For mutually independent `σ²`-sub-Gaussian coordinates and a diagonal-free matrix `M`, the
expectation of `quadForm M X` vanishes. -/
theorem integral_quadForm_eq_zero_of_isDiagFree {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    {M : Matrix ι ι ℝ} (hM : IsDiagFree M) :
    ∫ ω, quadForm M X ω ∂P = 0 := by
  rw [integral_quadForm_eq_sum_diag_of_hasSubgaussianMGF hindep hX M]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [isDiagFree_iff.mp hM i]

/-- Decomposition of the centered quadratic form `quadForm M X ω - ∫ quadForm M X ∂P` into the
centered diagonal sum of `symPart M` plus the hollow quadratic form of `(symPart M).offDiagPart`. -/
theorem quadForm_sub_integral_eq_diag_add_offDiag {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    (M : Matrix ι ι ℝ) (ω : Ω) :
    quadForm M X ω - ∫ ω', quadForm M X ω' ∂P =
      (∑ i : ι, (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P) * symPart M i i) +
        quadForm (symPart M).offDiagPart X ω := by
  rw [← quadForm_sub_integral_symPart M X ω,
    integral_quadForm_eq_sum_diag_of_hasSubgaussianMGF hindep hX (symPart M),
    quadForm_eq_diag_add_offDiag (symPart M) X ω, ← sub_add_eq_add_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Two-sided diagonal-free Hanson–Wright MGF bound (`c₁ = 2`, `c₂ = 1`)**: when `M` is
diagonal-free and `3 * ‖M‖ * σ ^ 2 * |lam| ≤ 1`, no Cauchy–Schwarz step is needed and
`∫ exp (lam * (quadForm M X - ∫ quadForm M X)) ∂P ≤ exp (2 * lam ^ 2 * σ ^ 4 * frobeniusNormSq M)`.
-/
theorem hansonWright_mgf_le_of_isDiagFree_abs {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    {M : Matrix ι ι ℝ} (hM : IsDiagFree M) {lam : ℝ}
    (hlam : 3 * ‖M‖ * σ ^ 2 * |lam| ≤ 1) :
    Integrable (fun ω ↦ Real.exp (lam * (quadForm M X ω - ∫ ω', quadForm M X ω' ∂P))) P ∧
      ∫ ω, Real.exp (lam * (quadForm M X ω - ∫ ω', quadForm M X ω' ∂P)) ∂P ≤
        Real.exp (2 * lam ^ 2 * σ ^ 4 * frobeniusNormSq M) := by
  let A : Matrix ι ι ℝ := symPart M
  have hA_off : A.offDiagPart = A := symPart_eq_offDiagPart_of_isDiagFree hM
  have hcenter (ω : Ω) :
      quadForm M X ω - ∫ ω', quadForm M X ω' ∂P = quadForm A.offDiagPart X ω := by
    rw [integral_quadForm_eq_zero_of_isDiagFree hindep hX hM, sub_zero, hA_off,
      quadForm_symPart M X ω]
  have hop : 3 * σ ^ 2 * ‖A.offDiagPart‖ * |lam| ≤ 1 := by
    have hnorm : ‖A.offDiagPart‖ ≤ ‖M‖ := by
      rw [hA_off]
      exact l2_opNorm_symPart_le M
    calc 3 * σ ^ 2 * ‖A.offDiagPart‖ * |lam|
        ≤ 3 * σ ^ 2 * ‖M‖ * |lam| := by gcongr
      _ = 3 * ‖M‖ * σ ^ 2 * |lam| := by ring
      _ ≤ 1 := hlam
  have hoff := offDiag_quadForm_mgf_le_of_abs_le hindep hX (isSymm_symPart M) hop
  simp_rw [hcenter]
  refine ⟨hoff.1, hoff.2.trans (Real.exp_le_exp.mpr ?_)⟩
  have hfrob : frobeniusNormSq A.offDiagPart ≤ frobeniusNormSq M := by
    rw [hA_off]
    exact frobeniusNormSq_symPart_le M
  gcongr

/-- **Diagonal-free Hanson–Wright MGF bound (`c₁ = 2`, `c₂ = 1`)**: for `0 ≤ lam` with
`3 * ‖M‖ * σ ^ 2 * lam < 1`. -/
theorem hansonWright_mgf_le_of_isDiagFree {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P)
    {M : Matrix ι ι ℝ} (hM : IsDiagFree M) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : 3 * ‖M‖ * σ ^ 2 * lam < 1) :
    Integrable (fun ω ↦ Real.exp (lam * (quadForm M X ω - ∫ ω', quadForm M X ω' ∂P))) P ∧
      ∫ ω, Real.exp (lam * (quadForm M X ω - ∫ ω', quadForm M X ω' ∂P)) ∂P ≤
        Real.exp (2 * lam ^ 2 * σ ^ 4 * frobeniusNormSq M) :=
  hansonWright_mgf_le_of_isDiagFree_abs hindep hX hM (by rw [abs_of_nonneg hlam0]; exact hlam.le)

/-- Reciprocal half-open interval form of `hansonWright_mgf_le_of_isDiagFree` for `0 < σ`,
`M ≠ 0`, and `lam ∈ [0, 1 / (3 * ‖M‖ * σ ^ 2))`. -/
theorem hansonWright_mgf_le_of_isDiagFree_Ico {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P) (hσ : 0 < σ)
    {M : Matrix ι ι ℝ} (hM0 : M ≠ 0) (hM : IsDiagFree M) {lam : ℝ}
    (hlam : lam ∈ Ico 0 (1 / (3 * ‖M‖ * σ ^ 2))) :
    Integrable (fun ω ↦ Real.exp (lam * (quadForm M X ω - ∫ ω', quadForm M X ω' ∂P))) P ∧
      ∫ ω, Real.exp (lam * (quadForm M X ω - ∫ ω', quadForm M X ω' ∂P)) ∂P ≤
        Real.exp (2 * lam ^ 2 * σ ^ 4 * frobeniusNormSq M) := by
  have hnorm : 0 < ‖M‖ := norm_pos_iff.mpr hM0
  exact hansonWright_mgf_le_of_isDiagFree hindep hX hM hlam.1
    ((lt_div_iff₀' (by positivity)).mp hlam.2)

/-- **Two-sided general Hanson–Wright MGF bound (`c₁ = 20`, `c₂ = 4`)**: for any square matrix `M`
and real `lam` satisfying `12 * ‖M‖ * σ ^ 2 * |lam| ≤ 1`, combining the diagonal and hollow MGF
bounds at `2 * lam` via Cauchy–Schwarz yields
`∫ exp (lam * (quadForm M X - ∫ quadForm M X)) ∂P ≤ exp (20 * lam ^ 2 * σ ^ 4 * frobeniusNormSq M)`.
-/
theorem hansonWright_mgf_le_general_abs {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P) (M : Matrix ι ι ℝ)
    {lam : ℝ} (hlam : 12 * ‖M‖ * σ ^ 2 * |lam| ≤ 1) :
    Integrable (fun ω ↦ Real.exp (lam * (quadForm M X ω - ∫ ω', quadForm M X ω' ∂P))) P ∧
      ∫ ω, Real.exp (lam * (quadForm M X ω - ∫ ω', quadForm M X ω' ∂P)) ∂P ≤
        Real.exp (20 * lam ^ 2 * σ ^ 4 * frobeniusNormSq M) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let A : Matrix ι ι ℝ := symPart M
  let D : Ω → ℝ := fun ω ↦ ∑ i : ι, (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P) * A i i
  let O : Ω → ℝ := fun ω ↦ quadForm A.offDiagPart X ω
  have hA_op : ‖A‖ ≤ ‖M‖ := l2_opNorm_symPart_le M
  have hdiag_cond (i : ι) : 4 * |(2 * lam) * A i i| * σ ^ 2 ≤ 1 := by
    have hAi : |A i i| ≤ ‖M‖ := (Matrix.abs_diag_le_l2_opNorm A i).trans hA_op
    have hprod : |A i i| * σ ^ 2 * |lam| ≤ ‖M‖ * σ ^ 2 * |lam| := by gcongr
    have hnonneg : 0 ≤ ‖M‖ * σ ^ 2 * |lam| := by positivity
    calc 4 * |(2 * lam) * A i i| * σ ^ 2
        = 8 * (|A i i| * σ ^ 2 * |lam|) := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]; ring
      _ ≤ 12 * (‖M‖ * σ ^ 2 * |lam|) := by linarith
      _ = 12 * ‖M‖ * σ ^ 2 * |lam| := by ring
      _ ≤ 1 := hlam
  have hoff_cond : 3 * σ ^ 2 * ‖A.offDiagPart‖ * |2 * lam| ≤ 1 := by
    have hoff_op : ‖A.offDiagPart‖ ≤ 2 * ‖M‖ :=
      (l2_opNorm_offDiagPart_le_two_mul A).trans (by linarith)
    calc 3 * σ ^ 2 * ‖A.offDiagPart‖ * |2 * lam|
        = 6 * σ ^ 2 * ‖A.offDiagPart‖ * |lam| := by
          rw [abs_mul, abs_of_pos two_pos]; ring
      _ ≤ 6 * σ ^ 2 * (2 * ‖M‖) * |lam| := by gcongr
      _ = 12 * ‖M‖ * σ ^ 2 * |lam| := by ring
      _ ≤ 1 := hlam
  have hD := diag_quadForm_mgf_le hindep hX A hdiag_cond
  have hO := offDiag_quadForm_mgf_le_of_abs_le hindep hX (isSymm_symPart M) hoff_cond
  have hD_meas : AEMeasurable D P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (((hX i).aemeasurable.pow_const 2).sub_const _).mul_const (A i i)
  have hO_meas : AEMeasurable O P := by
    dsimp [O]
    simp_rw [quadForm_def]
    exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        (((hX i).aemeasurable.const_mul (A.offDiagPart i j)).mul (hX j).aemeasurable)
  have hsq_exp (W : Ω → ℝ) :
      (fun ω ↦ Real.exp (lam * W ω) ^ 2) = fun ω ↦ Real.exp ((2 * lam) * W ω) := by
    funext ω; rw [sq, ← Real.exp_add]; congr 1; ring
  have hf2 : MemLp (fun ω ↦ Real.exp (lam * D ω)) 2 P := by
    rw [memLp_two_iff_integrable_sq ((hD_meas.const_mul lam).exp.aestronglyMeasurable), hsq_exp]
    exact hD.1
  have hg2 : MemLp (fun ω ↦ Real.exp (lam * O ω)) 2 P := by
    rw [memLp_two_iff_integrable_sq ((hO_meas.const_mul lam).exp.aestronglyMeasurable), hsq_exp]
    exact hO.1
  have hsplit (ω : Ω) :
      Real.exp (lam * (quadForm M X ω - ∫ ω', quadForm M X ω' ∂P)) =
        Real.exp (lam * D ω) * Real.exp (lam * O ω) := by
    rw [quadForm_sub_integral_eq_diag_add_offDiag hindep hX M ω, mul_add, Real.exp_add]
  simp_rw [hsplit]
  refine ⟨hf2.integrable_mul hg2, ?_⟩
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) Real.HolderConjugate.two_two
    (.of_forall fun _ ↦ (Real.exp_pos _).le) (.of_forall fun _ ↦ (Real.exp_pos _).le)
    (by simpa using hf2) (by simpa using hg2)
  have hrpow2 (W : Ω → ℝ) :
      (fun ω ↦ Real.exp (lam * W ω) ^ (2 : ℝ)) = fun ω ↦ Real.exp ((2 * lam) * W ω) := by
    funext ω; rw [← Real.exp_mul]; congr 1; ring
  rw [hrpow2 D, hrpow2 O] at hcs
  have hintD_nn : 0 ≤ ∫ ω, Real.exp ((2 * lam) * D ω) ∂P :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hintO_nn : 0 ≤ ∫ ω, Real.exp ((2 * lam) * O ω) ∂P :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine hcs.trans ?_
  refine (mul_le_mul
    (Real.rpow_le_rpow hintD_nn hD.2 (by positivity))
    (Real.rpow_le_rpow hintO_nn hO.2 (by positivity))
    (Real.rpow_nonneg hintO_nn _)
    (Real.rpow_nonneg (Real.exp_nonneg _) _)).trans ?_
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hfrob_split := frobeniusNormSq_sub_offDiagPart_add_offDiagPart A
  have hfrob_sym := frobeniusNormSq_symPart_le M
  have hfrob_off_nn := frobeniusNormSq_nonneg A.offDiagPart
  have hls_nn : 0 ≤ lam ^ 2 * σ ^ 4 := by positivity
  calc 10 * (2 * lam) ^ 2 * σ ^ 4 * frobeniusNormSq (A - A.offDiagPart) * (1 / 2) +
        2 * (2 * lam) ^ 2 * σ ^ 4 * frobeniusNormSq A.offDiagPart * (1 / 2)
      = 20 * (lam ^ 2 * σ ^ 4) * frobeniusNormSq (A - A.offDiagPart) +
          4 * (lam ^ 2 * σ ^ 4) * frobeniusNormSq A.offDiagPart := by ring
    _ ≤ 20 * (lam ^ 2 * σ ^ 4) * frobeniusNormSq (A - A.offDiagPart) +
          20 * (lam ^ 2 * σ ^ 4) * frobeniusNormSq A.offDiagPart := by nlinarith
    _ = 20 * (lam ^ 2 * σ ^ 4) *
          (frobeniusNormSq (A - A.offDiagPart) + frobeniusNormSq A.offDiagPart) := by ring
    _ = 20 * (lam ^ 2 * σ ^ 4) * frobeniusNormSq A := by rw [hfrob_split]
    _ ≤ 20 * (lam ^ 2 * σ ^ 4) * frobeniusNormSq M :=
        mul_le_mul_of_nonneg_left hfrob_sym (by positivity)
    _ = 20 * lam ^ 2 * σ ^ 4 * frobeniusNormSq M := by ring

/-- **General Hanson–Wright MGF bound (`c₁ = 20`, `c₂ = 4`)**: for any square matrix `M` and
`0 ≤ lam` with `3 * 4 * ‖M‖ * σ ^ 2 * lam < 1`. -/
theorem hansonWright_mgf_le_general {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P) (M : Matrix ι ι ℝ)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : 3 * 4 * ‖M‖ * σ ^ 2 * lam < 1) :
    Integrable (fun ω ↦ Real.exp (lam * (quadForm M X ω - ∫ ω', quadForm M X ω' ∂P))) P ∧
      ∫ ω, Real.exp (lam * (quadForm M X ω - ∫ ω', quadForm M X ω' ∂P)) ∂P ≤
        Real.exp (20 * lam ^ 2 * σ ^ 4 * frobeniusNormSq M) :=
  hansonWright_mgf_le_general_abs hindep hX M (by rw [abs_of_nonneg hlam0]; linarith)

/-- Reciprocal half-open interval form of `hansonWright_mgf_le_general` for `0 < σ`, `M ≠ 0`, and
`lam ∈ [0, 1 / (3 * 4 * ‖M‖ * σ ^ 2))`. -/
theorem hansonWright_mgf_le_general_Ico {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P) (hσ : 0 < σ)
    {M : Matrix ι ι ℝ} (hM0 : M ≠ 0) {lam : ℝ}
    (hlam : lam ∈ Ico 0 (1 / (3 * 4 * ‖M‖ * σ ^ 2))) :
    Integrable (fun ω ↦ Real.exp (lam * (quadForm M X ω - ∫ ω', quadForm M X ω' ∂P))) P ∧
      ∫ ω, Real.exp (lam * (quadForm M X ω - ∫ ω', quadForm M X ω' ∂P)) ∂P ≤
        Real.exp (20 * lam ^ 2 * σ ^ 4 * frobeniusNormSq M) := by
  have hnorm : 0 < ‖M‖ := norm_pos_iff.mpr hM0
  exact hansonWright_mgf_le_general hindep hX M hlam.1
    ((lt_div_iff₀' (by positivity)).mp hlam.2)

/-- Variance-factor constant `c₁` in the Hanson–Wright moment-generating function and tail bounds:
`2` if `M` is diagonal-free and `20` otherwise. -/
noncomputable def hansonWrightC1 {ι : Type*} (M : Matrix ι ι ℝ) : ℝ := by
  classical exact if IsDiagFree M then 2 else 20

/-- Scale-factor constant `c₂` in the Hanson–Wright moment-generating function domain and tail
bounds: `1` if `M` is diagonal-free and `4` otherwise. -/
noncomputable def hansonWrightC2 {ι : Type*} (M : Matrix ι ι ℝ) : ℝ := by
  classical exact if IsDiagFree M then 1 else 4

/-- Unfolding characterization of `hansonWrightC1`. -/
lemma hansonWrightC1_def {ι : Type*} (M : Matrix ι ι ℝ) [Decidable (IsDiagFree M)] :
    hansonWrightC1 M = if IsDiagFree M then 2 else 20 := by
  unfold hansonWrightC1
  congr

/-- Unfolding characterization of `hansonWrightC2`. -/
lemma hansonWrightC2_def {ι : Type*} (M : Matrix ι ι ℝ) [Decidable (IsDiagFree M)] :
    hansonWrightC2 M = if IsDiagFree M then 1 else 4 := by
  unfold hansonWrightC2
  congr

/-- When `M` is diagonal-free, `hansonWrightC1 M = 2`. -/
lemma hansonWrightC1_of_isDiagFree {ι : Type*} {M : Matrix ι ι ℝ}
    (hM : IsDiagFree M) : hansonWrightC1 M = 2 := by
  classical rw [hansonWrightC1_def, ite_eq_left_iff.mpr fun h ↦ absurd hM h]

/-- When `M` is not diagonal-free, `hansonWrightC1 M = 20`. -/
lemma hansonWrightC1_of_not_isDiagFree {ι : Type*} {M : Matrix ι ι ℝ}
    (hM : ¬ IsDiagFree M) : hansonWrightC1 M = 20 := by
  classical rw [hansonWrightC1_def, ite_eq_right_iff.mpr fun h ↦ absurd h hM]

/-- When `M` is diagonal-free, `hansonWrightC2 M = 1`. -/
lemma hansonWrightC2_of_isDiagFree {ι : Type*} {M : Matrix ι ι ℝ}
    (hM : IsDiagFree M) : hansonWrightC2 M = 1 := by
  classical rw [hansonWrightC2_def, ite_eq_left_iff.mpr fun h ↦ absurd hM h]

/-- When `M` is not diagonal-free, `hansonWrightC2 M = 4`. -/
lemma hansonWrightC2_of_not_isDiagFree {ι : Type*} {M : Matrix ι ι ℝ}
    (hM : ¬ IsDiagFree M) : hansonWrightC2 M = 4 := by
  classical rw [hansonWrightC2_def, ite_eq_right_iff.mpr fun h ↦ absurd h hM]

/-- Value of `hansonWrightC1` on the zero matrix. -/
@[simp, grind =] lemma hansonWrightC1_zero {ι : Type*} :
    hansonWrightC1 (0 : Matrix ι ι ℝ) = 2 :=
  hansonWrightC1_of_isDiagFree isDiagFree_zero

/-- Value of `hansonWrightC2` on the zero matrix. -/
@[simp, grind =] lemma hansonWrightC2_zero {ι : Type*} :
    hansonWrightC2 (0 : Matrix ι ι ℝ) = 1 :=
  hansonWrightC2_of_isDiagFree isDiagFree_zero

/-- Negating a matrix preserves `hansonWrightC1`. -/
@[simp, grind =] lemma hansonWrightC1_neg {ι : Type*} (M : Matrix ι ι ℝ) :
    hansonWrightC1 (-M) = hansonWrightC1 M := by
  have hiff : IsDiagFree (-M) ↔ IsDiagFree M := by simp
  by_cases hM : IsDiagFree M
  · rw [hansonWrightC1_of_isDiagFree (hiff.mpr hM), hansonWrightC1_of_isDiagFree hM]
  · rw [hansonWrightC1_of_not_isDiagFree (mt hiff.mp hM), hansonWrightC1_of_not_isDiagFree hM]

/-- Negating a matrix preserves `hansonWrightC2`. -/
@[simp, grind =] lemma hansonWrightC2_neg {ι : Type*} (M : Matrix ι ι ℝ) :
    hansonWrightC2 (-M) = hansonWrightC2 M := by
  have hiff : IsDiagFree (-M) ↔ IsDiagFree M := by simp
  by_cases hM : IsDiagFree M
  · rw [hansonWrightC2_of_isDiagFree (hiff.mpr hM), hansonWrightC2_of_isDiagFree hM]
  · rw [hansonWrightC2_of_not_isDiagFree (mt hiff.mp hM), hansonWrightC2_of_not_isDiagFree hM]

/-- Value of `hansonWrightC1` on any hollow matrix `A.offDiagPart`. -/
@[simp, grind =] lemma hansonWrightC1_offDiagPart {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι ℝ) : hansonWrightC1 A.offDiagPart = 2 :=
  hansonWrightC1_of_isDiagFree (isDiagFree_offDiagPart A)

/-- Value of `hansonWrightC2` on any hollow matrix `A.offDiagPart`. -/
@[simp, grind =] lemma hansonWrightC2_offDiagPart {ι : Type*} [DecidableEq ι]
    (A : Matrix ι ι ℝ) : hansonWrightC2 A.offDiagPart = 1 :=
  hansonWrightC2_of_isDiagFree (isDiagFree_offDiagPart A)

/-- Positivity of `hansonWrightC1 M`. -/
lemma hansonWrightC1_pos {ι : Type*} (M : Matrix ι ι ℝ) : 0 < hansonWrightC1 M := by
  by_cases hM : IsDiagFree M
  · rw [hansonWrightC1_of_isDiagFree hM]; norm_num
  · rw [hansonWrightC1_of_not_isDiagFree hM]; norm_num

/-- Positivity of `hansonWrightC2 M`. -/
lemma hansonWrightC2_pos {ι : Type*} (M : Matrix ι ι ℝ) : 0 < hansonWrightC2 M := by
  by_cases hM : IsDiagFree M
  · rw [hansonWrightC2_of_isDiagFree hM]; norm_num
  · rw [hansonWrightC2_of_not_isDiagFree hM]; norm_num

/-- **Unified two-sided Hanson–Wright MGF bound**: for mutually independent `σ²`-sub-Gaussian
coordinates `X`, any matrix `M : Matrix ι ι ℝ`, and any real `lam` satisfying
`3 * hansonWrightC2 M * ‖M‖ * σ ^ 2 * |lam| ≤ 1`, `exp (lam * (quadForm M X - ∫ quadForm M X))` is
`P`-integrable and bounded in expectation by
`exp (hansonWrightC1 M * lam ^ 2 * σ ^ 4 * frobeniusNormSq M)`. -/
theorem hansonWright_mgf_le_abs {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P) {M : Matrix ι ι ℝ}
    {lam : ℝ} (hlam : 3 * hansonWrightC2 M * ‖M‖ * σ ^ 2 * |lam| ≤ 1) :
    Integrable (fun ω ↦ Real.exp (lam * (quadForm M X ω - ∫ ω', quadForm M X ω' ∂P))) P ∧
      ∫ ω, Real.exp (lam * (quadForm M X ω - ∫ ω', quadForm M X ω' ∂P)) ∂P ≤
        Real.exp (hansonWrightC1 M * lam ^ 2 * σ ^ 4 * frobeniusNormSq M) := by
  by_cases hM : IsDiagFree M
  · simp only [hansonWrightC1_of_isDiagFree hM, hansonWrightC2_of_isDiagFree hM, mul_one] at hlam ⊢
    exact hansonWright_mgf_le_of_isDiagFree_abs hindep hX hM hlam
  · simp only [hansonWrightC1_of_not_isDiagFree hM, hansonWrightC2_of_not_isDiagFree hM] at hlam ⊢
    exact hansonWright_mgf_le_general_abs hindep hX M (by linarith)

/-- **Unified Hanson–Wright MGF bound**: for mutually independent `σ²`-sub-Gaussian coordinates `X`,
any matrix `M : Matrix ι ι ℝ`, and `0 ≤ lam` with `3 * hansonWrightC2 M * ‖M‖ * σ ^ 2 * lam < 1`,
`exp (lam * (quadForm M X - ∫ quadForm M X))` is `P`-integrable and bounded in expectation by
`exp (hansonWrightC1 M * lam ^ 2 * σ ^ 4 * frobeniusNormSq M)`. -/
theorem hansonWright_mgf_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P) {M : Matrix ι ι ℝ}
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : 3 * hansonWrightC2 M * ‖M‖ * σ ^ 2 * lam < 1) :
    Integrable (fun ω ↦ Real.exp (lam * (quadForm M X ω - ∫ ω', quadForm M X ω' ∂P))) P ∧
      ∫ ω, Real.exp (lam * (quadForm M X ω - ∫ ω', quadForm M X ω' ∂P)) ∂P ≤
        Real.exp (hansonWrightC1 M * lam ^ 2 * σ ^ 4 * frobeniusNormSq M) :=
  hansonWright_mgf_le_abs hindep hX (by rw [abs_of_nonneg hlam0]; exact hlam.le)

/-- Reciprocal half-open interval form of `hansonWright_mgf_le` for `0 < σ`, `M ≠ 0`, and
`lam ∈ [0, 1 / (3 * hansonWrightC2 M * ‖M‖ * σ ^ 2))`. -/
theorem hansonWright_mgf_le_Ico {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P) (hσ : 0 < σ)
    {M : Matrix ι ι ℝ} (hM0 : M ≠ 0) {lam : ℝ}
    (hlam : lam ∈ Ico 0 (1 / (3 * hansonWrightC2 M * ‖M‖ * σ ^ 2))) :
    Integrable (fun ω ↦ Real.exp (lam * (quadForm M X ω - ∫ ω', quadForm M X ω' ∂P))) P ∧
      ∫ ω, Real.exp (lam * (quadForm M X ω - ∫ ω', quadForm M X ω' ∂P)) ∂P ≤
        Real.exp (hansonWrightC1 M * lam ^ 2 * σ ^ 4 * frobeniusNormSq M) := by
  have hnorm : 0 < ‖M‖ := norm_pos_iff.mpr hM0
  have hc2 : 0 < hansonWrightC2 M := hansonWrightC2_pos M
  exact hansonWright_mgf_le hindep hX hlam.1 ((lt_div_iff₀' (by positivity)).mp hlam.2)

end HansonWrightMGF

/-! ### 3. Two-regime Hanson–Wright tail bounds and degenerate edge cases -/

section HansonWrightTail

private lemma frobeniusNormSq_pos_of_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} (hM : M ≠ 0) : 0 < frobeniusNormSq M := by
  by_contra hle
  push Not at hle
  apply hM
  ext i j
  have hsum0 : ∑ a : m, ∑ b : n, M a b ^ 2 = 0 := by
    rw [← frobeniusNormSq_def]
    exact le_antisymm hle (frobeniusNormSq_nonneg M)
  have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hrow0 j (Finset.mem_univ j))

private lemma chernoff_quad_min_le {V B : ℝ} (t : ℝ) (hV : 0 < V) (hB : 0 < B) :
    -(min (t / (2 * V)) (1 / B)) * t + V * (min (t / (2 * V)) (1 / B)) ^ 2 ≤
      -min (t ^ 2 / (4 * V)) (t / (2 * B)) := by
  set lam := min (t / (2 * V)) (1 / B)
  rcases le_total (t / (2 * V)) (1 / B) with hle | hge
  · have hlam : lam = t / (2 * V) := min_eq_left hle
    have hid : -lam * t + V * lam ^ 2 = -(t ^ 2 / (4 * V)) := by
      rw [hlam]; field_simp [hV.ne']; ring
    rw [hid, neg_le_neg_iff]
    exact min_le_left _ _
  · have hlam : lam = 1 / B := min_eq_right hge
    have hVB : 2 * V ≤ t * B := by
      have h := (div_le_div_iff₀ hB (by positivity : 0 < 2 * V)).mp hge
      linarith
    have hbound : -lam * t + V * lam ^ 2 ≤ -(t / (2 * B)) := by
      rw [hlam]
      have hdiff : -(t / (2 * B)) - (-(1 / B) * t + V * (1 / B) ^ 2) =
          (t * B - 2 * V) / (2 * B ^ 2) := by
        field_simp [hB.ne']; ring
      have hnn : 0 ≤ (t * B - 2 * V) / (2 * B ^ 2) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    exact hbound.trans (neg_le_neg (min_le_right _ _))

private lemma two_sided_tail_of_mgf_quad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {V B t : ℝ} (hV : 0 < V) (hB : 0 < B) (ht : 0 ≤ t)
    (hmgf : ∀ lam : ℝ, B * |lam| ≤ 1 →
      Integrable (fun ω ↦ Real.exp (lam * Y ω)) P ∧
        ∫ ω, Real.exp (lam * Y ω) ∂P ≤ Real.exp (V * lam ^ 2)) :
    P.real {ω | t ≤ |Y ω|} ≤
      2 * Real.exp (-min (t ^ 2 / (4 * V)) (t / (2 * B))) := by
  set lam : ℝ := min (t / (2 * V)) (1 / B)
  have hlam0 : 0 ≤ lam :=
    le_min (div_nonneg ht (by positivity)) (div_nonneg zero_le_one hB.le)
  have hBlam : B * |lam| ≤ 1 := by
    rw [abs_of_nonneg hlam0]
    calc B * lam ≤ B * (1 / B) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le
      _ = 1 := mul_one_div_cancel hB.ne'
  have hopt : -lam * t + V * lam ^ 2 ≤ -min (t ^ 2 / (4 * V)) (t / (2 * B)) :=
    chernoff_quad_min_le t hV hB
  have hpos := hmgf lam hBlam
  have hupper : P.real {ω | t ≤ Y ω} ≤
      Real.exp (-min (t ^ 2 / (4 * V)) (t / (2 * B))) := by
    refine (measure_ge_le_exp_mul_mgf t hlam0 hpos.1).trans ?_
    have hmgf_le : mgf Y P lam ≤ Real.exp (V * lam ^ 2) := hpos.2
    refine (mul_le_mul_of_nonneg_left hmgf_le (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hopt
  have hneg := hmgf (-lam) (by rwa [abs_neg])
  have hfun_neg : (fun ω ↦ Real.exp (lam * (-Y ω))) =
      fun ω ↦ Real.exp ((-lam) * Y ω) := by
    funext ω; congr 1; ring
  have hlower : P.real {ω | t ≤ -Y ω} ≤
      Real.exp (-min (t ^ 2 / (4 * V)) (t / (2 * B))) := by
    have hint_neg : Integrable (fun ω ↦ Real.exp (lam * (-Y ω))) P := by
      rw [hfun_neg]; exact hneg.1
    refine (measure_ge_le_exp_mul_mgf (X := fun ω ↦ -Y ω) t hlam0 hint_neg).trans ?_
    have hmgf_neg_le : mgf (fun ω ↦ -Y ω) P lam ≤ Real.exp (V * lam ^ 2) := by
      change ∫ ω, Real.exp (lam * (-Y ω)) ∂P ≤ Real.exp (V * lam ^ 2)
      rw [hfun_neg]
      simpa only [neg_sq] using hneg.2
    refine (mul_le_mul_of_nonneg_left hmgf_neg_le (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hopt
  have hsub : {ω | t ≤ |Y ω|} ⊆ {ω | t ≤ Y ω} ∪ {ω | t ≤ -Y ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
    exact le_abs.mp hω
  calc P.real {ω | t ≤ |Y ω|}
      ≤ P.real ({ω | t ≤ Y ω} ∪ {ω | t ≤ -Y ω}) := measureReal_mono hsub
    _ ≤ P.real {ω | t ≤ Y ω} + P.real {ω | t ≤ -Y ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-min (t ^ 2 / (4 * V)) (t / (2 * B))) +
          Real.exp (-min (t ^ 2 / (4 * V)) (t / (2 * B))) := add_le_add hupper hlower
    _ = 2 * Real.exp (-min (t ^ 2 / (4 * V)) (t / (2 * B))) := by ring

/-- **Hanson–Wright tail inequality**: for mutually independent `σ²`-sub-Gaussian random variables
`X` (`0 < σ`), any nonzero matrix `M ≠ 0`, and `0 ≤ t`,
`P.real {ω | t ≤ |quadForm M X ω - ∫ quadForm M X ∂P|}` is bounded by
`2 * exp (-min (t ^ 2 / (4 * hansonWrightC1 M * σ ^ 4 * frobeniusNormSq M))
  (t / (6 * hansonWrightC2 M * σ ^ 2 * ‖M‖)))`. -/
theorem hansonWright_tail_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P) (hσ : 0 < σ)
    {M : Matrix ι ι ℝ} (hM0 : M ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |quadForm M X ω - ∫ ω', quadForm M X ω' ∂P|} ≤
      2 * Real.exp (-min (t ^ 2 / (4 * hansonWrightC1 M * σ ^ 4 * frobeniusNormSq M))
        (t / (6 * hansonWrightC2 M * σ ^ 2 * ‖M‖))) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hc1 : 0 < hansonWrightC1 M := hansonWrightC1_pos M
  have hc2 : 0 < hansonWrightC2 M := hansonWrightC2_pos M
  have hfrob : 0 < frobeniusNormSq M := frobeniusNormSq_pos_of_ne_zero hM0
  have hnorm : 0 < ‖M‖ := norm_pos_iff.mpr hM0
  let V : ℝ := hansonWrightC1 M * σ ^ 4 * frobeniusNormSq M
  let B : ℝ := 3 * hansonWrightC2 M * σ ^ 2 * ‖M‖
  have hV : 0 < V := by dsimp [V]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hbound := two_sided_tail_of_mgf_quad (P := P)
    (Y := fun ω ↦ quadForm M X ω - ∫ ω', quadForm M X ω' ∂P) hV hB ht fun lam hBlam ↦ by
      have hcond : 3 * hansonWrightC2 M * ‖M‖ * σ ^ 2 * |lam| ≤ 1 := by
        dsimp [B] at hBlam; linarith
      have h := hansonWright_mgf_le_abs hindep hX hcond
      refine ⟨h.1, h.2.trans_eq ?_⟩
      congr 1; dsimp [V]; ring
  refine hbound.trans_eq ?_
  rw [show 4 * V = 4 * hansonWrightC1 M * σ ^ 4 * frobeniusNormSq M by dsimp [V]; ring,
    show 2 * B = 6 * hansonWrightC2 M * σ ^ 2 * ‖M‖ by dsimp [B]; ring]

/-- **Diagonal-free Hanson–Wright tail inequality (`c₁ = 2`, `c₂ = 1`)**: for `0 < σ`, `M ≠ 0`,
`IsDiagFree M`, and `0 ≤ t`, the denominator constants specialize to `4 * 2 = 8` and `6 * 1 = 6`. -/
theorem hansonWright_tail_le_of_isDiagFree {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P) (hσ : 0 < σ)
    {M : Matrix ι ι ℝ} (hM0 : M ≠ 0) (hM : IsDiagFree M) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |quadForm M X ω - ∫ ω', quadForm M X ω' ∂P|} ≤
      2 * Real.exp (-min (t ^ 2 / (8 * σ ^ 4 * frobeniusNormSq M))
        (t / (6 * σ ^ 2 * ‖M‖))) := by
  refine (hansonWright_tail_le hindep hX hσ hM0 ht).trans_eq ?_
  rw [hansonWrightC1_of_isDiagFree hM, hansonWrightC2_of_isDiagFree hM,
    show (4 : ℝ) * 2 * σ ^ 4 * frobeniusNormSq M = 8 * σ ^ 4 * frobeniusNormSq M by ring,
    show (6 : ℝ) * 1 * σ ^ 2 * ‖M‖ = 6 * σ ^ 2 * ‖M‖ by ring]

/-- **General-matrix Hanson–Wright tail inequality (`c₁ = 20`, `c₂ = 4`)**: for `0 < σ`, `M ≠ 0`,
and `0 ≤ t`, the universal denominator constants `4 * 20 = 80` and `6 * 4 = 24` hold for every
nonzero matrix `M` without case-splitting on diagonal entries. -/
theorem hansonWright_tail_le_general {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P) (hσ : 0 < σ)
    {M : Matrix ι ι ℝ} (hM0 : M ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |quadForm M X ω - ∫ ω', quadForm M X ω' ∂P|} ≤
      2 * Real.exp (-min (t ^ 2 / (80 * σ ^ 4 * frobeniusNormSq M))
        (t / (24 * σ ^ 2 * ‖M‖))) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hfrob : 0 < frobeniusNormSq M := frobeniusNormSq_pos_of_ne_zero hM0
  have hnorm : 0 < ‖M‖ := norm_pos_iff.mpr hM0
  let V : ℝ := 20 * σ ^ 4 * frobeniusNormSq M
  let B : ℝ := 12 * σ ^ 2 * ‖M‖
  have hV : 0 < V := by dsimp [V]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hbound := two_sided_tail_of_mgf_quad (P := P)
    (Y := fun ω ↦ quadForm M X ω - ∫ ω', quadForm M X ω' ∂P) hV hB ht fun lam hBlam ↦ by
      have hcond : 12 * ‖M‖ * σ ^ 2 * |lam| ≤ 1 := by
        dsimp [B] at hBlam; linarith
      have h := hansonWright_mgf_le_general_abs hindep hX M hcond
      refine ⟨h.1, h.2.trans_eq ?_⟩
      congr 1; dsimp [V]; ring
  refine hbound.trans_eq ?_
  rw [show 4 * V = 80 * σ ^ 4 * frobeniusNormSq M by dsimp [V]; ring,
    show 2 * B = 24 * σ ^ 2 * ‖M‖ by dsimp [B]; ring]

/-- **Degenerate edge-case characterization**: when `σ = 0` or `M = 0`, the centered quadratic form
`quadForm M X - ∫ quadForm M X` vanishes `P`-almost everywhere. -/
theorem quadForm_sub_integral_ae_eq_zero_of_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P) {M : Matrix ι ι ℝ}
    (hdeg : σ = 0 ∨ M = 0) :
    (fun ω ↦ quadForm M X ω - ∫ ω', quadForm M X ω' ∂P) =ᵐ[P] 0 := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases hdeg with rfl | rfl
  · have hv0 : (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = 0 := by
      apply NNReal.eq; change (0 : ℝ) ^ 2 = 0; norm_num
    have hae_coord (i : ι) : X i =ᵐ[P] 0 :=
      (hv0 ▸ hX i : HasSubgaussianMGF (X i) 0 P).ae_eq_zero_of_hasSubgaussianMGF_zero
    have hae_quad : (fun ω ↦ quadForm M X ω) =ᵐ[P] 0 := by
      filter_upwards [ae_all_iff.mpr hae_coord] with ω hω
      simp [quadForm_def, show ∀ i, X i ω = 0 from hω]
    have hint0 : ∫ ω', quadForm M X ω' ∂P = 0 := by
      rw [integral_congr_ae hae_quad]
      simp
    filter_upwards [hae_quad] with ω hω
    change quadForm M X ω - ∫ ω', quadForm M X ω' ∂P = 0
    rw [hint0, sub_zero]
    exact hω
  · exact .of_forall fun ω ↦ by simp [quadForm_zero]

/-- When `σ = 0` or `M = 0`, the strict-threshold tail probability vanishes identically for every
`t > 0`. -/
theorem hansonWright_tail_eq_zero_of_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P) {M : Matrix ι ι ℝ}
    (hdeg : σ = 0 ∨ M = 0) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ |quadForm M X ω - ∫ ω', quadForm M X ω' ∂P|} = 0 := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hae := quadForm_sub_integral_ae_eq_zero_of_eq_zero hindep hX hdeg
  have hsub : {ω | t ≤ |quadForm M X ω - ∫ ω', quadForm M X ω' ∂P|} ⊆
      {ω | quadForm M X ω - ∫ ω', quadForm M X ω' ∂P ≠ 0} := fun ω hω h0 ↦ by
    simp only [Set.mem_ofPred_eq, h0, abs_zero] at hω
    linarith
  have hnull : P {ω | t ≤ |quadForm M X ω - ∫ ω', quadForm M X ω' ∂P|} = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  simp [Measure.real, hnull]

end HansonWrightTail

/-! ### 4. `Fin n` vector-transpose form (`Xᵀ M X`) and intended-domain non-vacuity witness -/

section FinSpecializationAndWitness

/-- Bridge between the vector-transpose bilinear product `x ⬝ᵥ (M *ᵥ x)` (`Xᵀ M X`) on `Fin n` and
`quadForm M X`. -/
theorem dotProduct_mulVec_eq_quadForm {Ω : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → Ω → ℝ) (ω : Ω) :
    (fun i ↦ X i ω) ⬝ᵥ (M *ᵥ fun i ↦ X i ω) = quadForm M X ω := by
  simp only [dotProduct, Matrix.mulVec, quadForm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **`Fin n` vector-transpose Hanson–Wright MGF bound**: for mutually independent `σ²`-sub-Gaussian
coordinates `X : Fin n → Ω → ℝ`, any `n × n` real matrix `M`, and `0 ≤ lam` with
`3 * hansonWrightC2 M * ‖M‖ * σ ^ 2 * lam < 1`. -/
theorem hansonWright_mgf_le_fin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P) {M : Matrix (Fin n) (Fin n) ℝ}
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : 3 * hansonWrightC2 M * ‖M‖ * σ ^ 2 * lam < 1) :
    Integrable (fun ω ↦ Real.exp (lam *
        ((fun i ↦ X i ω) ⬝ᵥ (M *ᵥ fun i ↦ X i ω) -
          ∫ ω', (fun i ↦ X i ω') ⬝ᵥ (M *ᵥ fun i ↦ X i ω') ∂P))) P ∧
      ∫ ω, Real.exp (lam *
        ((fun i ↦ X i ω) ⬝ᵥ (M *ᵥ fun i ↦ X i ω) -
          ∫ ω', (fun i ↦ X i ω') ⬝ᵥ (M *ᵥ fun i ↦ X i ω') ∂P)) ∂P ≤
        Real.exp (hansonWrightC1 M * lam ^ 2 * σ ^ 4 * frobeniusNormSq M) := by
  simp_rw [dotProduct_mulVec_eq_quadForm]
  exact hansonWright_mgf_le hindep hX hlam0 hlam

/-- **`Fin n` vector-transpose Hanson–Wright tail inequality**: for mutually independent
`σ²`-sub-Gaussian coordinates `X : Fin n → Ω → ℝ` (`0 < σ`), any nonzero `n × n` matrix `M ≠ 0`,
and `0 ≤ t`. -/
theorem hansonWright_tail_le_fin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} {σ : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) ⟨σ ^ 2, sq_nonneg σ⟩ P) (hσ : 0 < σ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM0 : M ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(fun i ↦ X i ω) ⬝ᵥ (M *ᵥ fun i ↦ X i ω) -
        ∫ ω', (fun i ↦ X i ω') ⬝ᵥ (M *ᵥ fun i ↦ X i ω') ∂P|} ≤
      2 * Real.exp (-min (t ^ 2 / (4 * hansonWrightC1 M * σ ^ 4 * frobeniusNormSq M))
        (t / (6 * hansonWrightC2 M * σ ^ 2 * ‖M‖))) := by
  simp_rw [dotProduct_mulVec_eq_quadForm]
  exact hansonWright_tail_le hindep hX hσ hM0 ht

private lemma two_mul_exp_neg_two_lt_one : 2 * Real.exp (-2 : ℝ) < 1 := by
  have hexp2 : (5 : ℝ) ≤ Real.exp 2 := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have hprod : Real.exp (-2 : ℝ) * Real.exp 2 = 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-2 : ℝ)]

/-- **Joint intended-domain non-vacuity witness**: exhibits on `Fin 2 → ℝ` both
1. mutually independent Rademacher coordinates with a nonzero, non-symmetric, diagonal-free `2 × 2`
   matrix `M₀` (`hansonWrightC1 M₀ = 2`, `hansonWrightC2 M₀ = 1`), a positive `lam₀ > 0` in the
   nonempty MGF interval `Ico 0 (1 / (3 * ‖M₀‖ * σ ^ 2))`, and a threshold `t₀ > 0` where the
   Hanson–Wright tail bound is strictly less than `1`; and
2. mutually independent standard Gaussian coordinates with a nonzero, non-symmetric `2 × 2` matrix
   `M₁` having both nonzero diagonal and nonzero off-diagonal entries (`¬ IsDiagFree M₁`,
   `M₁.offDiagPart ≠ 0`, `hansonWrightC1 M₁ = 20`, `hansonWrightC2 M₁ = 4`), a positive `lam₁ > 0`
   in its MGF domain, and a threshold `t₁ > 0` where the Hanson–Wright tail bound is strictly less
   than `1`. -/
theorem exists_intended_domain_hansonWright_witness :
    ∃ (P₀ P₁ : Measure (Fin 2 → ℝ)) (_ : IsProbabilityMeasure P₀) (_ : IsProbabilityMeasure P₁)
      (X₀ X₁ : Fin 2 → (Fin 2 → ℝ) → ℝ) (M₀ M₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (lam₀ lam₁ t₀ t₁ : ℝ),
      iIndepFun X₀ P₀ ∧ (∀ i, HasSubgaussianMGF (X₀ i) ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ P₀) ∧
      M₀ ≠ 0 ∧ ¬ M₀.IsSymm ∧ IsDiagFree M₀ ∧
      hansonWrightC1 M₀ = 2 ∧ hansonWrightC2 M₀ = 1 ∧
      0 < lam₀ ∧ lam₀ ∈ Ico 0 (1 / (3 * hansonWrightC2 M₀ * ‖M₀‖ * (1 : ℝ) ^ 2)) ∧
      0 < t₀ ∧ P₀.real {ω | t₀ ≤ |quadForm M₀ X₀ ω - ∫ ω', quadForm M₀ X₀ ω' ∂P₀|} < 1 ∧
      iIndepFun X₁ P₁ ∧ (∀ i, HasSubgaussianMGF (X₁ i) ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ P₁) ∧
      M₁ ≠ 0 ∧ ¬ M₁.IsSymm ∧ ¬ IsDiagFree M₁ ∧ M₁.offDiagPart ≠ 0 ∧
      hansonWrightC1 M₁ = 20 ∧ hansonWrightC2 M₁ = 4 ∧
      0 < lam₁ ∧ lam₁ ∈ Ico 0 (1 / (3 * hansonWrightC2 M₁ * ‖M₁‖ * (1 : ℝ) ^ 2)) ∧
      0 < t₁ ∧ P₁.real {ω | t₁ ≤ |quadForm M₁ X₁ ω - ∫ ω', quadForm M₁ X₁ ω' ∂P₁|} < 1 := by
  let P₀ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  let P₁ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  let M₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  let D₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![1, 0] : Fin 2 → ℝ)
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := D₁ + M₀
  have hv1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by
    apply NNReal.eq; change (1 : ℝ) ^ 2 = 1; norm_num
  have hindep₀ : iIndepFun X P₀ :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hindep₁ : iIndepFun X P₁ :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hX₀ (i : Fin 2) : HasSubgaussianMGF (X i) ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ P₀ := by
    rw [hv1]
    exact hasSubgaussianMGF_of_hasLaw_rademacherMeasure
      ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hX₁ (i : Fin 2) : HasSubgaussianMGF (X i) ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ P₁ := by
    rw [hv1]
    exact hasSubgaussianMGF_of_hasLaw_gaussianReal
      ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hM₀_ne : M₀ ≠ 0 := fun h ↦ by
    have h01 : M₀ 0 1 = 0 := by simp [h]
    norm_num [M₀] at h01
  have hM₀_nsymm : ¬ M₀.IsSymm := fun h ↦ by
    have h10 := h.apply 0 1
    norm_num [M₀] at h10
  have hM₀_df : IsDiagFree M₀ := by
    rw [isDiagFree_iff]
    intro i; fin_cases i <;> simp [M₀]
  have hfrob₀ : frobeniusNormSq M₀ = 1 := by
    rw [frobeniusNormSq_def, Fin.sum_univ_two]
    simp [Fin.sum_univ_two, M₀]
  have hgram₀ : M₀ᴴ * M₀ = Matrix.diagonal (![0, 1] : Fin 2 → ℝ) := by
    ext i j
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [M₀]
  have hvec01 : ‖(![0, 1] : Fin 2 → ℝ)‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm (![0, 1] : Fin 2 → ℝ) 1
  have hnorm₀ : ‖M₀‖ = 1 := by
    have hsq := Matrix.l2_opNorm_conjTranspose_mul_self M₀
    rw [hgram₀, Matrix.l2_opNorm_diagonal, hvec01] at hsq
    nlinarith [norm_nonneg M₀]
  have hvec10 : ‖(![1, 0] : Fin 2 → ℝ)‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0
  have hM₁_00 : M₁ 0 0 = 1 := by simp [M₁, D₁, M₀]
  have hM₁_ne : M₁ ≠ 0 := fun h ↦ by
    have h00 : M₁ 0 0 = 0 := by simp [h]
    linarith
  have hM₁_nsymm : ¬ M₁.IsSymm := fun h ↦ by
    have h10 := h.apply 0 1
    simp [M₁, D₁, M₀] at h10
  have hM₁_ndf : ¬ IsDiagFree M₁ := fun h ↦ by
    have h00 := isDiagFree_iff.mp h 0
    linarith
  have hM₁_off_ne : M₁.offDiagPart ≠ 0 := fun h ↦ by
    have h01 : M₁.offDiagPart 0 1 = 0 := by rw [h]; rfl
    rw [Matrix.offDiagPart_apply_of_ne M₁ (by decide)] at h01
    simp [M₁, D₁, M₀] at h01
  have hfrob₁ : frobeniusNormSq M₁ = 2 := by
    rw [frobeniusNormSq_def, Fin.sum_univ_two]
    simp [Fin.sum_univ_two, M₁, D₁, M₀]
    norm_num
  have hnorm₁_lo : 1 ≤ ‖M₁‖ := by
    have h := Matrix.abs_diag_le_l2_opNorm M₁ 0
    rwa [hM₁_00, abs_one] at h
  have hnorm₁_hi : ‖M₁‖ ≤ 2 := by
    calc ‖M₁‖ ≤ ‖D₁‖ + ‖M₀‖ := norm_add_le D₁ M₀
      _ = 1 + 1 := by rw [Matrix.l2_opNorm_diagonal, hvec10, hnorm₀]
      _ = 2 := by norm_num
  have htail₀ : P₀.real {ω | (20 : ℝ) ≤ |quadForm M₀ X ω - ∫ ω', quadForm M₀ X ω' ∂P₀|} < 1 := by
    have hle := hansonWright_tail_le hindep₀ hX₀ zero_lt_one hM₀_ne (by positivity : (0 : ℝ) ≤ 20)
    rw [hansonWrightC1_of_isDiagFree hM₀_df, hansonWrightC2_of_isDiagFree hM₀_df,
      hfrob₀, hnorm₀] at hle
    refine hle.trans_lt (lt_of_le_of_lt ?_ two_mul_exp_neg_two_lt_one)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    norm_num
  have htail₁ :
      P₁.real {ω | (100 : ℝ) ≤ |quadForm M₁ X ω - ∫ ω', quadForm M₁ X ω' ∂P₁|} < 1 := by
    have hle := hansonWright_tail_le hindep₁ hX₁ zero_lt_one hM₁_ne (by positivity : (0 : ℝ) ≤ 100)
    rw [hansonWrightC1_of_not_isDiagFree hM₁_ndf, hansonWrightC2_of_not_isDiagFree hM₁_ndf,
      hfrob₁] at hle
    refine hle.trans_lt (lt_of_le_of_lt ?_ two_mul_exp_neg_two_lt_one)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
    rw [neg_le_neg_iff, le_min_iff]
    refine ⟨by norm_num, ?_⟩
    have hden_pos : 0 < 6 * (4 : ℝ) * 1 ^ 2 * ‖M₁‖ := by positivity
    rw [le_div_iff₀ hden_pos]
    linarith
  refine ⟨P₀, P₁, inferInstance, inferInstance, X, X, M₀, M₁, 1 / 6, 1 / 30, 20, 100,
    hindep₀, hX₀, hM₀_ne, hM₀_nsymm, hM₀_df,
    hansonWrightC1_of_isDiagFree hM₀_df, hansonWrightC2_of_isDiagFree hM₀_df,
    by norm_num, ?_, by norm_num, htail₀,
    hindep₁, hX₁, hM₁_ne, hM₁_nsymm, hM₁_ndf, hM₁_off_ne,
    hansonWrightC1_of_not_isDiagFree hM₁_ndf, hansonWrightC2_of_not_isDiagFree hM₁_ndf,
    by norm_num, ?_, by norm_num, htail₁⟩
  · rw [hansonWrightC2_of_isDiagFree hM₀_df, hnorm₀]
    exact ⟨by norm_num, by norm_num⟩
  · rw [hansonWrightC2_of_not_isDiagFree hM₁_ndf]
    refine ⟨by norm_num, ?_⟩
    rw [lt_div_iff₀ (by positivity)]
    linarith

end FinSpecializationAndWitness

end Papers.arxiv_2509_00881

end
