module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "Distributionally Robust
   Safety Verification of Neural Networks via Worst-Case CVaR", arXiv:2509.17413 (v1),
   https://arxiv.org/abs/2509.17413. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2509_17413.FeedForwardSafety
public import Papers.arxiv_2509_17413.ReluQC

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Loop LTI Reachability, Ellipsoidal Equivalence, and Numerical Parameters

This module formalizes Section IV.A and Appendix C of Masako Kishida, *"Distributionally Robust
Safety Verification of Neural Networks via Worst-Case CVaR"*, `arXiv:2509.17413v1` (2025).

## Main declarations

* `ltiNextState`, `ltiOutputMatrix`, `ltiOutputMatrix_mulVec_elim`,
  `ANN.ltiReachabilityEllipsoid_of_lmi`: closed-loop discrete-time LTI reachability via
  ellipsoidal safe-set certification on canonical `NeuralNetwork.ANN`.
* `ellipsoidInputP`, `satisfiesRiskAwareQC_neg_ellipsoidInputP_iff`,
  `chebyshevEllipsoidTailBound`, `exists_momentMeasure_ellipsoid_tail_eq`,
  `mem_quadraticEllipsoid_smul_iff`, `chanceConstraint_ellipsoid_iff`,
  `ellipsoid_riskAware_iff_chanceConstraint`, `ellipsoid_safe_set_coincides_at_threshold`:
  Lemma IV.1 and Appendix C equivalence between risk-aware ellipsoidal input QCs and
  chance-constrained Chebyshev ellipsoids, tightness, and coincidence of `\eqref{eq:ell}` safe sets.
* `reachabilityA`, `reachabilityB`, `reachabilityK`, `reachabilityCov`, `reachabilityInputP`,
  `wcCvar_normSq_reachability`, `augQuadForm_neg_reachabilityInputP_one_le_zero_iff`,
  `reachabilityInputP_confidence_eq_riskAware`: Section IV.A numerical experiment parameters and
  input QC characterizations across norm-bounded, confidence-level, and risk-aware cases.

## Source correspondence

* Section IV.A: Closed-loop LTI reachability and numerical parameters (`2025TAC4.tex`,
  `\eqref{eq:LTI}`, lines 490–578).
* Lemma IV.1 and Appendix C: Equivalence between WC-CVaR and confidence-ellipsoid input sets
  (`2025TAC4.tex`, lines 559–567, 838–871).
-/

public section

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2509_17413

section BlockDiagHelper

private lemma quadForm_fromBlocks_diag {α : Type*} [Fintype α]
    (A : Matrix α α ℝ) (c : ℝ) (u : α → ℝ) (t : ℝ) :
    (Sum.elim u (fun _ : Unit ↦ t)) ⬝ᵥ
        Matrix.fromBlocks A 0 0 (Matrix.of fun _ _ ↦ c) *ᵥ
        (Sum.elim u (fun _ : Unit ↦ t)) =
      u ⬝ᵥ A *ᵥ u + c * t ^ 2 := by
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl,
    Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  ring

end BlockDiagHelper

/-! ### Section IV.A: Closed-Loop LTI Reachability, Lemma IV.1, and Numerical Parameters -/

section ReachabilityAndEquivalence

/-- Discrete-time closed-loop LTI state transition `x⁺ = A x + B f(x)`. -/
def ltiNextState {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (f : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  A *ᵥ x + B *ᵥ f x

theorem ltiNextState_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (f : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    ltiNextState A B f x = A *ᵥ x + B *ᵥ f x := by
  unfold ltiNextState; rfl

@[simp]
theorem ltiNextState_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (f : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) (i : Fin n) :
    ltiNextState A B f x i = (A *ᵥ x + B *ᵥ f x) i := by
  unfold ltiNextState; rfl

/-- Closed-loop output map matrix `C = [A  B]` mapping `[xᵀ  f(x)ᵀ]ᵀ` to `x⁺ = A x + B f(x)`. -/
def ltiOutputMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromCols A B

theorem ltiOutputMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    ltiOutputMatrix A B = Matrix.fromCols A B := by
  unfold ltiOutputMatrix; rfl

/-- Exact action `[A  B] [xᵀ  f(x)ᵀ]ᵀ = A x + B f(x)`. -/
@[simp]
theorem ltiOutputMatrix_mulVec_elim {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (fx : Fin m → ℝ) :
    ltiOutputMatrix A B *ᵥ Sum.elim x fx = A *ᵥ x + B *ᵥ fx := by
  rw [ltiOutputMatrix_def, Matrix.fromCols_mulVec_sumElim]

/-- **Closed-Loop LTI Ellipsoidal Reachability Certification (Section IV.A)**: if `E ≻ 0` and
`M_in(P) + M_mid(Q) + M_out(S([A  B], E)) ≤ 0` for `-P ∈ ℋ_x` and `Q ∈ 𝒬_φ`, then
`WC-CVaR_{𝒫(μ, Cov), ε}((x⁺)ᵀ E⁻¹ x⁺ - 1) ≤ 0` where `x⁺ = A x + B (Φ.realize φ x)`. -/
theorem ANN.ltiReachabilityEllipsoid_of_lmi
    (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ)
    {μ : EuclideanSpace ℝ (Fin Φ.inDim)} {Cov : Matrix (Fin Φ.inDim) (Fin Φ.inDim) ℝ}
    (hCov : Cov.PosSemidef) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hMeas : Measurable φ)
    {ℋ_x : Set (Matrix (Fin Φ.inDim ⊕ Unit) (Fin Φ.inDim ⊕ Unit) ℝ)}
    {𝒬_φ : Set (Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
      ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ)}
    {P : Matrix (Fin Φ.inDim ⊕ Unit) (Fin Φ.inDim ⊕ Unit) ℝ}
    {Q : Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
      ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ}
    (A : Matrix (Fin Φ.inDim) (Fin Φ.inDim) ℝ)
    (B : Matrix (Fin Φ.inDim) (Fin Φ.outDim) ℝ)
    {E : Matrix (Fin Φ.inDim) (Fin Φ.inDim) ℝ}
    (hIn : SatisfiesRiskAwareQCSet (momentAmbiguitySet μ Cov) ε ℋ_x)
    (hAct : SatisfiesActivationQC φ 𝒬_φ)
    (hP : -P ∈ ℋ_x) (hQ : Q ∈ 𝒬_φ) (hE : E.PosDef)
    (hLMI : ANN.liftInMatrix Φ P + ANN.liftMidMatrix Φ Q +
      ANN.liftOutMatrix Φ (ellipsoidSpecMatrix (ltiOutputMatrix A B) E) ≤ 0) :
    wcCvar (momentAmbiguitySet μ Cov) ε
      (fun x : EuclideanSpace ℝ (Fin Φ.inDim) ↦
        let xNext := ltiNextState A B (Φ.realize φ) x.ofLp
        xNext ⬝ᵥ E⁻¹ *ᵥ xNext - 1) ≤ 0 := by
  have h := ANN.ellipsoidSafeSet_of_lmi Φ φ hCov hε₀ hε₁ hMeas
    (ltiOutputMatrix A B) hIn hAct hP hQ hE hLMI
  have hEq :
      (fun x : EuclideanSpace ℝ (Fin Φ.inDim) ↦
        (ltiOutputMatrix A B *ᵥ Sum.elim x.ofLp (Φ.realize φ x.ofLp)) ⬝ᵥ E⁻¹ *ᵥ
          (ltiOutputMatrix A B *ᵥ Sum.elim x.ofLp (Φ.realize φ x.ofLp)) - 1) =
      fun x : EuclideanSpace ℝ (Fin Φ.inDim) ↦
        let xNext := ltiNextState A B (Φ.realize φ) x.ofLp
        xNext ⬝ᵥ E⁻¹ *ᵥ xNext - 1 := by
    ext x
    simp only [ltiOutputMatrix_mulVec_elim, ltiNextState_def]
  rwa [← hEq]

/-- Scaled-ellipsoid input QC matrix `P = diag(-Σ⁻¹, k)` so that
`[xᵀ  1] (-P) [xᵀ  1]ᵀ = xᵀ Σ⁻¹ x - k`. -/
def ellipsoidInputP {ι : Type*} [Fintype ι] [DecidableEq ι] (Cov : Matrix ι ι ℝ) (k : ℝ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks (-Cov⁻¹) 0 0 (Matrix.of fun _ _ ↦ k)

theorem ellipsoidInputP_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Cov : Matrix ι ι ℝ) (k : ℝ) :
    ellipsoidInputP Cov k = Matrix.fromBlocks (-Cov⁻¹) 0 0 (Matrix.of fun _ _ ↦ k) := by
  unfold ellipsoidInputP; rfl

private lemma isSymm_neg_ellipsoidInputP {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Cov : Matrix ι ι ℝ} (hCov : Cov.PosDef) (k : ℝ) :
    (-ellipsoidInputP Cov k).IsSymm := by
  have hCovInv : (Cov⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hCov.isHermitian.isSymm.eq]
  rw [ellipsoidInputP_def]
  ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [Matrix.transpose_apply, hCovInv.apply]

private lemma augQuadForm_neg_ellipsoidInputP {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Cov : Matrix ι ι ℝ) (k : ℝ) (x : ι → ℝ) :
    augQuadForm (-ellipsoidInputP Cov k) x = x ⬝ᵥ Cov⁻¹ *ᵥ x - k := by
  rw [augQuadForm_neg, augQuadForm_def, ellipsoidInputP_def, augVec_def,
    quadForm_fromBlocks_diag (-Cov⁻¹) k x 1, neg_mulVec, dotProduct_neg]
  ring

/-- Characterization of the scaled-ellipsoid input risk-aware QC: for `Cov ≻ 0` and
`0 < ε < 1`, `-ellipsoidInputP Cov k` is a valid risk-aware QC over `𝒫(0, Cov)` if and only if
`|ι| / ε ≤ k`. -/
theorem satisfiesRiskAwareQC_neg_ellipsoidInputP_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {Cov : Matrix ι ι ℝ} (hCov : Cov.PosDef) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (k : ℝ) :
    SatisfiesRiskAwareQC (ProbabilityTheory.momentAmbiguitySet (0 : EuclideanSpace ℝ ι) Cov) ε
        (-ellipsoidInputP Cov k) ↔
      (Fintype.card ι : ℝ) / ε ≤ k := by
  have hSymm : (-ellipsoidInputP Cov k).IsSymm := isSymm_neg_ellipsoidInputP hCov k
  rw [satisfiesRiskAwareQC_iff, and_iff_right hSymm]
  have hFun :
      (fun x : EuclideanSpace ℝ ι ↦ augQuadForm (-ellipsoidInputP Cov k) x.ofLp) =
        fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ Cov⁻¹ *ᵥ x.ofLp + (-k) := by
    ext x; rw [augQuadForm_neg_ellipsoidInputP]; ring
  rw [hFun, ProbabilityTheory.wcCvar_add_const
      (ProbabilityTheory.nonempty_momentAmbiguitySet hCov.posSemidef) (fun _ hP ↦ hP.1)
      hε₀ hε₁.le
      (fun P hP ↦ by
        simpa using ProbabilityTheory.integrable_quadForm_of_mem_momentAmbiguitySet hP Cov⁻¹ 0 0)
      (fun β ↦ by
        simpa using ProbabilityTheory.bddAbove_integral_posPart_quadForm_momentAmbiguitySet
          (0 : EuclideanSpace ℝ ι) Cov Cov⁻¹ 0 0 β)
      (-k),
    ProbabilityTheory.wcCvar_inv_cov_quadForm_eq hCov hε₀ hε₁]
  constructor <;> intro h <;> linarith

/-- **Multivariate Chebyshev Ellipsoid Tail Bound (Lemma 2 of Fazlyab et al. 2019)**: for any
probability measure `P ∈ 𝒫(0, Cov)` with `Cov ≻ 0` and any `k > 0`,
`P{x : xᵀ Cov⁻¹ x > k} ≤ |ι| / k`. -/
theorem chebyshevEllipsoidTailBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Cov : Matrix ι ι ℝ} (hCov : Cov.PosDef)
    {P : Measure (EuclideanSpace ℝ ι)}
    (hP : P ∈ ProbabilityTheory.momentAmbiguitySet (0 : EuclideanSpace ℝ ι) Cov)
    {k : ℝ} (hk : 0 < k) :
    P.real {x : EuclideanSpace ℝ ι | k < x.ofLp ⬝ᵥ Cov⁻¹ *ᵥ x.ofLp} ≤
      (Fintype.card ι : ℝ) / k := by
  have hprob := hP.1
  let f : EuclideanSpace ℝ ι → ℝ := fun x ↦ x.ofLp ⬝ᵥ Cov⁻¹ *ᵥ x.ofLp
  have hf_nn : 0 ≤ᵐ[P] f := Filter.Eventually.of_forall fun x ↦
    hCov.inv.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  have hf_int : Integrable f P := by
    simpa [f] using ProbabilityTheory.integrable_quadForm_of_mem_momentAmbiguitySet hP Cov⁻¹ 0 0
  have hMarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg hf_nn hf_int k
  have hmeas_le : P.real {x : EuclideanSpace ℝ ι | k < f x} ≤
      P.real {x : EuclideanSpace ℝ ι | k ≤ f x} :=
    MeasureTheory.measureReal_mono fun _ hx ↦ le_of_lt (Set.mem_ofPred_eq.mp hx)
  have hint : ∫ x, f x ∂P = (Fintype.card ι : ℝ) := by
    let M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ := Matrix.fromBlocks Cov⁻¹ 0 0 0
    have hpt : f = fun x : EuclideanSpace ℝ ι ↦
        (Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ))) ⬝ᵥ
          M *ᵥ (Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ))) := by
      ext x; simp [f, M, dotProduct, mulVec, Fintype.sum_sum_type]
    have haug : ProbabilityTheory.augmentedMomentMatrix (0 : EuclideanSpace ℝ ι) Cov =
        Matrix.fromBlocks Cov 0 0 (1 : Matrix Unit Unit ℝ) := by
      ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [ProbabilityTheory.augmentedMomentMatrix_def]
    have hCov_det : IsUnit Cov.det := isUnit_iff_ne_zero.mpr hCov.det_pos.ne'
    rw [hpt, ProbabilityTheory.integral_quadForm_eq_trace_augmentedMomentMatrix hP M, haug]
    dsimp only [M]
    simp [Matrix.fromBlocks_multiply, Matrix.trace, Fintype.sum_sum_type,
      Matrix.mul_nonsing_inv Cov hCov_det]
  have hmul : k * P.real {x : EuclideanSpace ℝ ι | k < f x} ≤ (Fintype.card ι : ℝ) :=
    (mul_le_mul_of_nonneg_left hmeas_le hk.le).trans (hMarkov.trans_eq hint)
  exact (le_div_iff₀' hk).mpr hmul

/-- **Sharpness of Chebyshev's Ellipsoid Tail Bound (Appendix C)**: when `|ι| < k` and `Cov ≻ 0`,
there exists a two-radius distribution `P* ∈ 𝒫(0, Cov)` achieving `P*{xᵀ Cov⁻¹ x = k} = |ι| / k`
(and hence `P*{xᵀ Cov⁻¹ x ≥ k} = |ι| / k`). -/
theorem exists_momentMeasure_ellipsoid_tail_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {Cov : Matrix ι ι ℝ} (hCov : Cov.PosDef) {k : ℝ}
    (hk : (Fintype.card ι : ℝ) < k) :
    ∃ P : Measure (EuclideanSpace ℝ ι),
      P ∈ ProbabilityTheory.momentAmbiguitySet (0 : EuclideanSpace ℝ ι) Cov ∧
      P {x : EuclideanSpace ℝ ι | x.ofLp ⬝ᵥ Cov⁻¹ *ᵥ x.ofLp = k} =
        ENNReal.ofReal ((Fintype.card ι : ℝ) / k) := by
  let d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : 0 < k := hd_pos.trans hk
  let ε' : ℝ := d / k
  obtain ⟨P, hP_in, hP_hi, _⟩ :=
    ProbabilityTheory.exists_twoRadius_extremal_measure hCov (div_pos hd_pos hk_pos)
      ((div_lt_one hk_pos).mpr hk)
  have hdk : d / ε' = k := by dsimp only [ε']; field_simp [hd_pos.ne', hk_pos.ne']
  exact ⟨P, hP_in, by simpa [d, hdk] using hP_hi⟩

/-- Scaled quadratic ellipsoid membership characterization: `x ∈ E(0, k • Cov)` iff
`xᵀ Cov⁻¹ x ≤ k`, for any `k > 0`. -/
theorem mem_quadraticEllipsoid_smul_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Cov : Matrix ι ι ℝ) {k : ℝ} (hk : 0 < k) (x : EuclideanSpace ℝ ι) :
    x ∈ Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ ι) (k • Cov) ↔
      x.ofLp ⬝ᵥ Cov⁻¹ *ᵥ x.ofLp ≤ k := by
  rw [Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero]
  by_cases hdet : IsUnit Cov.det
  · have hInv := @Matrix.inv_smul _ _ _ _ _ Cov k (invertibleOfNonzero hk.ne') hdet
    rw [hInv, invOf_eq_inv, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀ hk,
      mul_one]
  · have hdet0 : Cov.det = 0 := by
      by_contra hne
      exact hdet (isUnit_iff_ne_zero.mpr hne)
    have hkdet : ¬IsUnit (k • Cov).det := by
      rw [Matrix.det_smul, hdet0, mul_zero, isUnit_iff_ne_zero]
      exact not_not.mpr rfl
    rw [Matrix.nonsing_inv_apply_not_isUnit (k • Cov) hkdet,
      Matrix.nonsing_inv_apply_not_isUnit Cov hdet, zero_mulVec, dotProduct_zero]
    exact ⟨fun _ ↦ hk.le, fun _ ↦ zero_le_one⟩

/-- **Chance-Constrained Ellipsoid Characterization (Appendix C)**: for `Cov ≻ 0`, `k > 0`, and
`0 < p < 1`, every distribution `P ∈ 𝒫(0, Cov)` assigns probability at least `p` to the scaled
quadratic ellipsoid `Matrix.quadraticEllipsoid 0 (k • Cov)` if and only if `|ι| / (1 - p) ≤ k`. -/
theorem chanceConstraint_ellipsoid_iff {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Cov : Matrix ι ι ℝ} (hCov : Cov.PosDef) {k p : ℝ} (hk : 0 < k)
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    (∀ P ∈ momentAmbiguitySet (0 : EuclideanSpace ℝ ι) Cov,
      p ≤ P.real (Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ ι) (k • Cov))) ↔
      (Fintype.card ι : ℝ) / (1 - p) ≤ k := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  let S : Set (EuclideanSpace ℝ ι) :=
    Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ ι) (k • Cov)
  have hS_meas : MeasurableSet S := (Matrix.isClosed_quadraticEllipsoid _ _).measurableSet
  have hS_compl : Sᶜ = {x : EuclideanSpace ℝ ι | k < x.ofLp ⬝ᵥ Cov⁻¹ *ᵥ x.ofLp} := by
    ext x
    simp only [Set.mem_compl_iff, mem_quadraticEllipsoid_smul_iff Cov hk, not_le,
      Set.mem_ofPred_eq, S]
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    let d : ℝ := (Fintype.card ι : ℝ)
    have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
    have hd_lt : d < d / (1 - p) :=
      (lt_div_iff₀ h1p).mpr (mul_lt_of_lt_one_right hd_pos (by linarith))
    have hmax_lt : max k d < d / (1 - p) := max_lt hlt hd_lt
    let k' : ℝ := (max k d + d / (1 - p)) / 2
    have hk'_gt_max : max k d < k' := by dsimp only [k']; linarith
    have hk_lt_k' : k < k' := (le_max_left k d).trans_lt hk'_gt_max
    have hd_lt_k' : d < k' := (le_max_right k d).trans_lt hk'_gt_max
    have hk'_lt : k' < d / (1 - p) := by dsimp only [k']; linarith
    have hk'_pos : 0 < k' := hk.trans hk_lt_k'
    obtain ⟨P, hP_mem, hP_eq⟩ := exists_momentMeasure_ellipsoid_tail_eq hCov hd_lt_k'
    have : IsProbabilityMeasure P := hP_mem.1
    have hsub : {x : EuclideanSpace ℝ ι | x.ofLp ⬝ᵥ Cov⁻¹ *ᵥ x.ofLp = k'} ⊆ Sᶜ := by
      intro x hx
      rw [hS_compl, Set.mem_ofPred_eq]
      exact hx ▸ hk_lt_k'
    have htail_eq :
        P.real {x : EuclideanSpace ℝ ι | x.ofLp ⬝ᵥ Cov⁻¹ *ᵥ x.ofLp = k'} = d / k' := by
      rw [MeasureTheory.measureReal_def, hP_eq,
        ENNReal.toReal_ofReal (div_nonneg hd_pos.le hk'_pos.le)]
    have htail_le : d / k' ≤ P.real Sᶜ := htail_eq ▸ MeasureTheory.measureReal_mono hsub
    have hcompl : P.real Sᶜ = 1 - P.real S := by
      rw [MeasureTheory.measureReal_compl hS_meas, MeasureTheory.measureReal_def,
        MeasureTheory.measure_univ, ENNReal.toReal_one]
    have hP_ge := h P hP_mem
    have hdiv_le : d / k' ≤ 1 - p := by linarith
    have hle_k' : d / (1 - p) ≤ k' :=
      (div_le_iff₀ h1p).mpr (((div_le_iff₀ hk'_pos).mp hdiv_le).trans_eq (mul_comm _ _))
    linarith
  · intro hk_ge P hP_mem
    have : IsProbabilityMeasure P := hP_mem.1
    have hbound := chebyshevEllipsoidTailBound hCov hP_mem hk
    rw [← hS_compl, MeasureTheory.measureReal_compl hS_meas, MeasureTheory.measureReal_def,
      MeasureTheory.measure_univ, ENNReal.toReal_one] at hbound
    have hdiv_le : (Fintype.card ι : ℝ) / k ≤ 1 - p := by
      rw [div_le_iff₀ hk, mul_comm, ← div_le_iff₀ h1p]
      exact hk_ge
    linarith

/-- **Lemma IV.1 (Equivalence of Risk-Aware Input QC and Chance-Constrained Ellipsoid)**: for
`Cov ≻ 0`, `ε ∈ (0, 1)`, `k > 0`, and `ε = 1 - p`, the risk-aware input QC
`-ellipsoidInputP Cov k` over `𝒫(0, Cov)` holds at level `ε` if and only if the chance constraint
`∀ P ∈ 𝒫(0, Cov), p ≤ P.real (Matrix.quadraticEllipsoid 0 (k • Cov))` holds. -/
theorem ellipsoid_riskAware_iff_chanceConstraint {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {Cov : Matrix ι ι ℝ} (hCov : Cov.PosDef) {ε p k : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hk : 0 < k) (hmatch : ε = 1 - p) :
    SatisfiesRiskAwareQC (momentAmbiguitySet (0 : EuclideanSpace ℝ ι) Cov) ε
        (-ellipsoidInputP Cov k) ↔
      (∀ P ∈ momentAmbiguitySet (0 : EuclideanSpace ℝ ι) Cov,
        p ≤ P.real (Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ ι) (k • Cov))) := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : p < 1 := by linarith
  rw [satisfiesRiskAwareQC_neg_ellipsoidInputP_iff hCov hε₀ hε₁ k, hmatch]
  exact (chanceConstraint_ellipsoid_iff hCov hk hp₀ hp₁).symm

private lemma measurable_chain_realize {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    {φ : ℝ → ℝ} (hMeas : Measurable φ) :
    Measurable (c.realize φ) := by
  induction c with
  | single L => exact L.continuous_eval.measurable
  | cons head tail ih =>
    refine ih.comp ?_
    rw [measurable_pi_iff]; intro i
    exact hMeas.comp ((measurable_pi_apply i).comp head.continuous_eval.measurable)

private lemma measurable_ann_realize (Φ : NeuralNetwork.ANN) {φ : ℝ → ℝ} (hMeas : Measurable φ) :
    Measurable (Φ.realize φ) :=
  measurable_chain_realize Φ.chain hMeas

/-- **Coincidence of Minimum-Volume Ellipsoidal Safe Sets (`2025TAC4.tex:567`)**: for `Cov ≻ 0`,
`0 < ε < 1`, and `ε = 1 - p`, the threshold `kStar = |ι| / ε = |ι| / (1 - p)` is simultaneously
the exact minimal valid scale for the risk-aware QC `-ellipsoidInputP Cov k` and for the
chance-constrained Chebyshev ellipsoid `E(0, k • Cov)`, the two `\eqref{eq:ell}` LMI feasible sets
coincide, and any `(E⁻¹, Q)` in the feasible set yields the chance-constrained ellipsoid safe-set
probability bound at level `ε` (equivalently `p`). -/
theorem ellipsoid_safe_set_coincides_at_threshold {m_y : ℕ} (Φ : NeuralNetwork.ANN)
    [Nonempty (Fin Φ.inDim)] {Cov : Matrix (Fin Φ.inDim) (Fin Φ.inDim) ℝ} (hCov : Cov.PosDef)
    (C : Matrix (Fin m_y) (Fin Φ.inDim ⊕ Fin Φ.outDim) ℝ)
    {ε p : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hmatch : ε = 1 - p) :
    let kStar : ℝ := (Fintype.card (Fin Φ.inDim) : ℝ) / ε
    let kChance : ℝ := (Fintype.card (Fin Φ.inDim) : ℝ) / (1 - p)
    let feasibleSet (k : ℝ) :
        Set (Matrix (Fin m_y) (Fin m_y) ℝ ×
          Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
            ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ) :=
      {q | q.1.PosDef ∧
        ANN.liftInMatrix Φ (ellipsoidInputP Cov k) +
          ANN.liftMidMatrix Φ q.2 +
          ANN.liftOutMatrix Φ (Matrix.fromBlocks (Cᵀ * q.1 * C) 0 0 (-1)) ≤ 0}
    (kStar = kChance ∧
      (∀ k > 0,
        SatisfiesRiskAwareQC (momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin Φ.inDim)) Cov) ε
          (-ellipsoidInputP Cov k) ↔ kStar ≤ k) ∧
      (∀ k > 0,
        (∀ P ∈ momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin Φ.inDim)) Cov,
          p ≤ P.real
            (Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ (Fin Φ.inDim)) (k • Cov))) ↔
          kStar ≤ k)) ∧
    (feasibleSet kStar = feasibleSet kChance ∧
      ∀ (φ : ℝ → ℝ)
        (𝒬_φ : Set (Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
          ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ))
        (Q : Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
          ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ)
        (E : Matrix (Fin m_y) (Fin m_y) ℝ),
        Measurable φ → SatisfiesActivationQC φ 𝒬_φ → Q ∈ 𝒬_φ → E.PosDef →
          (E⁻¹, Q) ∈ feasibleSet kStar →
          ∀ P ∈ momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin Φ.inDim)) Cov,
            P.real {x : EuclideanSpace ℝ (Fin Φ.inDim) |
              WithLp.toLp 2 (C *ᵥ Sum.elim x.ofLp (Φ.realize φ x.ofLp)) ∉
                Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ (Fin m_y)) E} ≤ ε ∧
            p ≤ P.real {x : EuclideanSpace ℝ (Fin Φ.inDim) |
              WithLp.toLp 2 (C *ᵥ Sum.elim x.ofLp (Φ.realize φ x.ofLp)) ∈
                Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ (Fin m_y)) E}) := by
  dsimp only
  have hp₀ : 0 < p := by linarith
  have hp₁ : p < 1 := by linarith
  have hk_eq : (Fintype.card (Fin Φ.inDim) : ℝ) / ε =
      (Fintype.card (Fin Φ.inDim) : ℝ) / (1 - p) := by rw [hmatch]
  refine ⟨⟨hk_eq, ?_, ?_⟩, ?_, ?_⟩
  · intro k _
    exact satisfiesRiskAwareQC_neg_ellipsoidInputP_iff hCov hε₀ hε₁ k
  · intro k hk
    rw [hk_eq]
    exact chanceConstraint_ellipsoid_iff hCov hk hp₀ hp₁
  · rw [hk_eq]
  · intro φ 𝒬_φ Q E hMeas hAct hQ hE hmem P hP
    have hRisk : SatisfiesRiskAwareQC
        (momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin Φ.inDim)) Cov) ε
        (-ellipsoidInputP Cov ((Fintype.card (Fin Φ.inDim) : ℝ) / ε)) :=
      (satisfiesRiskAwareQC_neg_ellipsoidInputP_iff hCov hε₀ hε₁ _).mpr le_rfl
    have hIn : SatisfiesRiskAwareQCSet
        (momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin Φ.inDim)) Cov) ε
        {-ellipsoidInputP Cov ((Fintype.card (Fin Φ.inDim) : ℝ) / ε)} :=
      satisfiesRiskAwareQCSet_iff.mpr fun _ hH ↦ by
        rcases Set.mem_singleton_iff.mp hH with rfl; exact hRisk
    have hLMI : ANN.liftInMatrix Φ (ellipsoidInputP Cov ((Fintype.card (Fin Φ.inDim) : ℝ) / ε)) +
        ANN.liftMidMatrix Φ Q + ANN.liftOutMatrix Φ (ellipsoidSpecMatrix C E) ≤ 0 := by
      simpa [ellipsoidSpecMatrix_def] using hmem.2
    have hTail : P.real {x : EuclideanSpace ℝ (Fin Φ.inDim) |
        WithLp.toLp 2 (C *ᵥ Sum.elim x.ofLp (Φ.realize φ x.ofLp)) ∉
          Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ (Fin m_y)) E} ≤ ε :=
      ANN.measureReal_notMem_quadraticEllipsoid_le_of_lmi Φ φ hCov.posSemidef hε₀ hε₁ hMeas
        C hIn hAct (Set.mem_singleton _) hQ hE hLMI hP
    refine ⟨hTail, ?_⟩
    have : IsProbabilityMeasure P := hP.1
    let S : Set (EuclideanSpace ℝ (Fin Φ.inDim)) :=
      {x : EuclideanSpace ℝ (Fin Φ.inDim) |
        WithLp.toLp 2 (C *ᵥ Sum.elim x.ofLp (Φ.realize φ x.ofLp)) ∈
          Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ (Fin m_y)) E}
    have hS_eq : S = {x : EuclideanSpace ℝ (Fin Φ.inDim) |
        outputAugVec x.ofLp (Φ.realize φ x.ofLp) ⬝ᵥ
          ellipsoidSpecMatrix C E *ᵥ outputAugVec x.ofLp (Φ.realize φ x.ofLp) ≤ 0} := by
      ext x
      exact (ellipsoidSpecMatrix_quadForm_le_zero_iff_mem_quadraticEllipsoid C E x.ofLp
        (Φ.realize φ x.ofLp)).symm
    have hS_meas : MeasurableSet S := by
      rw [hS_eq]
      exact measurableSet_le
        (measurable_outputQuadForm (measurable_ann_realize Φ hMeas) (ellipsoidSpecMatrix C E))
        measurable_const
    have hCompl : P.real Sᶜ = 1 - P.real S := by
      rw [MeasureTheory.measureReal_compl hS_meas, MeasureTheory.measureReal_def,
        MeasureTheory.measure_univ, ENNReal.toReal_one]
    change P.real Sᶜ ≤ ε at hTail
    linarith

/-- Closed-loop LTI system matrix `A` from Section IV.A (`[[0.2, 0], [0.1, 0.3]]`). -/
def reachabilityA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0.2 | 0, 1 => 0 | 1, 0 => 0.1 | 1, 1 => 0.3

theorem reachabilityA_def :
    reachabilityA = Matrix.of fun i j ↦
      match i, j with | 0, 0 => (0.2 : ℝ) | 0, 1 => 0 | 1, 0 => 0.1 | 1, 1 => 0.3 := by
  unfold reachabilityA; rfl

@[simp]
theorem reachabilityA_apply (i j : Fin 2) :
    reachabilityA i j =
      match i, j with | 0, 0 => (0.2 : ℝ) | 0, 1 => 0 | 1, 0 => 0.1 | 1, 1 => 0.3 := by
  unfold reachabilityA; rfl

/-- Closed-loop LTI input matrix `B` from Section IV.A (`[-1; 0]`). -/
def reachabilityB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ match i with | 0 => -1 | 1 => 0

theorem reachabilityB_def :
    reachabilityB = Matrix.of fun i _ ↦ match i with | 0 => (-1 : ℝ) | 1 => 0 := by
  unfold reachabilityB; rfl

@[simp]
theorem reachabilityB_apply (i : Fin 2) (j : Fin 1) :
    reachabilityB i j = match i with | 0 => (-1 : ℝ) | 1 => 0 := by
  unfold reachabilityB; rfl

/-- Reference linear stabilizing feedback gain `K = [-1  2]` from Section IV.A. -/
def reachabilityK : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ match j with | 0 => -1 | 1 => 2

theorem reachabilityK_def :
    reachabilityK = Matrix.of fun _ j ↦ match j with | 0 => (-1 : ℝ) | 1 => 2 := by
  unfold reachabilityK; rfl

@[simp]
theorem reachabilityK_apply (i : Fin 1) (j : Fin 2) :
    reachabilityK i j = match j with | 0 => (-1 : ℝ) | 1 => 2 := by
  unfold reachabilityK; rfl

/-- Section IV.A input covariance matrix `Σ = (1 / 4) I_2`. -/
def reachabilityCov : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • 1

theorem reachabilityCov_def :
    reachabilityCov = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  unfold reachabilityCov; rfl

@[simp]
theorem reachabilityCov_apply (i j : Fin 2) :
    reachabilityCov i j = if i = j then (1 / 4 : ℝ) else 0 := by
  unfold reachabilityCov; by_cases hij : i = j <;> simp [hij]

/-- Positive definiteness of `reachabilityCov = (1 / 4) I_2`. -/
theorem posDef_reachabilityCov : reachabilityCov.PosDef := by
  rw [reachabilityCov_def]; exact Matrix.PosDef.one.smul (by norm_num)

/-- Section IV.A input QC matrix `P = diag(-I_2, r)`. -/
def reachabilityInputP (r : ℝ) : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ :=
  Matrix.fromBlocks (-1) 0 0 (Matrix.of fun _ _ ↦ r)

theorem reachabilityInputP_def (r : ℝ) :
    reachabilityInputP r = Matrix.fromBlocks (-1) 0 0 (Matrix.of fun _ _ ↦ r) := by
  unfold reachabilityInputP; rfl

private lemma isSymm_neg_reachabilityInputP (r : ℝ) : (-reachabilityInputP r).IsSymm := by
  rw [reachabilityInputP_def]
  ext (i | ⟨⟩) (j | ⟨⟩) <;> try rfl
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij, Ne.symm]

/-- Exact evaluation `WC-CVaR_{𝒫(0, (1/4)I_2), ε}(‖x‖²) = 1 / (2ε)` and exact input QC
satisfaction `-reachabilityInputP (1 / (2ε))` from Section IV.A. -/
theorem wcCvar_normSq_reachability {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    wcCvar (momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 2)) reachabilityCov) ε
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp ⬝ᵥ x.ofLp) = 1 / (2 * ε) ∧
      SatisfiesRiskAwareQC
        (momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 2)) reachabilityCov) ε
        (-reachabilityInputP (1 / (2 * ε))) := by
  have hCov : reachabilityCov.PosDef := posDef_reachabilityCov
  have hCovInv : reachabilityCov⁻¹ = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [reachabilityCov_def, Matrix.mul_apply, Fin.sum_univ_two]
  have hScale : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp ⬝ᵥ reachabilityCov⁻¹ *ᵥ x.ofLp) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (4 : ℝ) * (x.ofLp ⬝ᵥ x.ofLp) := by
    ext x; rw [hCovInv, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have hWC_inv := ProbabilityTheory.wcCvar_inv_cov_quadForm_eq hCov hε₀ hε₁
  have hmul : ProbabilityTheory.wcCvar
        (ProbabilityTheory.momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 2)) reachabilityCov) ε
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (4 : ℝ) * (x.ofLp ⬝ᵥ x.ofLp)) =
      4 * ProbabilityTheory.wcCvar
        (ProbabilityTheory.momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 2)) reachabilityCov) ε
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp ⬝ᵥ x.ofLp) :=
    ProbabilityTheory.wcCvar_const_mul
      (ProbabilityTheory.nonempty_momentAmbiguitySet hCov.posSemidef) (fun _ hP ↦ hP.1)
      hε₀ hε₁.le
      (fun P hP ↦ by
        simpa using ProbabilityTheory.integrable_quadForm_of_mem_momentAmbiguitySet hP 1 0 0)
      (fun β ↦ by
        simpa using ProbabilityTheory.bddAbove_integral_posPart_quadForm_momentAmbiguitySet
          (0 : EuclideanSpace ℝ (Fin 2)) reachabilityCov 1 0 0 β)
      (by norm_num)
  rw [hScale, hmul, show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num] at hWC_inv
  have hnormSq : ProbabilityTheory.wcCvar
      (ProbabilityTheory.momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 2)) reachabilityCov) ε
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp ⬝ᵥ x.ofLp) = 1 / (2 * ε) := by
    have hdiv : 2 / ε / 4 = 1 / (2 * ε) := by ring
    linarith
  have hQuad : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        augQuadForm (-reachabilityInputP (1 / (2 * ε))) x.ofLp) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp ⬝ᵥ x.ofLp + -(1 / (2 * ε)) := by
    ext x
    rw [augQuadForm_neg, augQuadForm_def, reachabilityInputP_def, augVec_def,
      quadForm_fromBlocks_diag (-1) (1 / (2 * ε)) x.ofLp 1, neg_mulVec, one_mulVec, dotProduct_neg]
    ring
  have hAdd := ProbabilityTheory.wcCvar_add_const
    (ProbabilityTheory.nonempty_momentAmbiguitySet hCov.posSemidef) (fun _ hP ↦ hP.1)
    hε₀ hε₁.le
    (fun P hP ↦ by
      simpa using ProbabilityTheory.integrable_quadForm_of_mem_momentAmbiguitySet hP 1 0 0)
    (fun β ↦ by
      simpa using ProbabilityTheory.bddAbove_integral_posPart_quadForm_momentAmbiguitySet
        (0 : EuclideanSpace ℝ (Fin 2)) reachabilityCov 1 0 0 β)
    (-(1 / (2 * ε)))
  have hAdd' : ProbabilityTheory.wcCvar
        (ProbabilityTheory.momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 2)) reachabilityCov) ε
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp ⬝ᵥ x.ofLp + -(1 / (2 * ε))) =
      ProbabilityTheory.wcCvar
        (ProbabilityTheory.momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 2)) reachabilityCov) ε
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp ⬝ᵥ x.ofLp) + -(1 / (2 * ε)) := by
    simpa [dotProduct, Fin.sum_univ_two] using hAdd
  refine ⟨hnormSq, ?_⟩
  rw [satisfiesRiskAwareQC_iff]
  refine ⟨isSymm_neg_reachabilityInputP (1 / (2 * ε)), ?_⟩
  rw [hQuad, hAdd', hnormSq]; linarith

/-- **Section IV.A Case 1 (Norm-Bounded `r = 1`)**: `-reachabilityInputP 1` encodes the Euclidean
unit-ball constraint `‖x‖² ≤ 1`. -/
theorem augQuadForm_neg_reachabilityInputP_one_le_zero_iff (x : Fin 2 → ℝ) :
    augQuadForm (-reachabilityInputP 1) x ≤ 0 ↔ x ⬝ᵥ x ≤ 1 := by
  rw [augQuadForm_neg, augQuadForm_def, reachabilityInputP_def, augVec_def,
    quadForm_fromBlocks_diag (-1) 1 x 1, neg_mulVec, one_mulVec, dotProduct_neg]
  simp only [one_pow, mul_one]
  constructor <;> intro h <;> linarith

private lemma reachabilityCov_inv :
    reachabilityCov⁻¹ = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [reachabilityCov_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma reachabilityInputP_eq_smul_ellipsoidInputP (ε : ℝ) :
    reachabilityInputP (1 / (2 * ε)) =
      (1 / 4 : ℝ) • ellipsoidInputP reachabilityCov (2 / ε) := by
  rw [reachabilityInputP_def, ellipsoidInputP_def, reachabilityCov_inv]
  ext (i | ⟨⟩) (j | ⟨⟩)
  · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.neg_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij]
  · simp
  · simp
  · simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, smul_eq_mul]
    rw [one_div, div_eq_mul_inv, mul_inv]
    ring

private lemma augQuadForm_neg_reachabilityInputP_eq_smul (ε : ℝ) (x : Fin 2 → ℝ) :
    augQuadForm (-reachabilityInputP (1 / (2 * ε))) x =
      (1 / 4 : ℝ) * augQuadForm (-ellipsoidInputP reachabilityCov (2 / ε)) x := by
  rw [reachabilityInputP_eq_smul_ellipsoidInputP ε, augQuadForm_neg, augQuadForm_neg,
    augQuadForm_def, augQuadForm_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- **Section IV.A Cases 2 and 3**: for `0 < ε < 1` and `ε = 1 - p` (`0 < p < 1`),
`reachabilityInputP (1 / (2 * ε))` equals `(1 / 4) • ellipsoidInputP reachabilityCov (2 / ε)`
with `1 / 4`-scaled quadratic form, satisfies `SatisfiesRiskAwareQC` at level `ε`, coincides with
`reachabilityInputP (1 / (2 * (1 - p)))`, and matches the chance-constrained Chebyshev ellipsoid
`E(0, (2 / (1 - p)) • reachabilityCov)` at confidence level `p`. -/
theorem reachabilityInputP_confidence_eq_riskAware {ε p : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hmatch : ε = 1 - p) :
    reachabilityInputP (1 / (2 * ε)) =
        (1 / 4 : ℝ) • ellipsoidInputP reachabilityCov (2 / ε) ∧
      (∀ x : Fin 2 → ℝ,
        augQuadForm (-reachabilityInputP (1 / (2 * ε))) x =
          (1 / 4 : ℝ) * augQuadForm (-ellipsoidInputP reachabilityCov (2 / ε)) x) ∧
      SatisfiesRiskAwareQC
        (momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 2)) reachabilityCov) ε
        (-reachabilityInputP (1 / (2 * ε))) ∧
      (∀ P ∈ momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 2)) reachabilityCov,
        p ≤ P.real (Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ (Fin 2))
          ((2 / (1 - p)) • reachabilityCov))) ∧
      reachabilityInputP (1 / (2 * (1 - p))) = reachabilityInputP (1 / (2 * ε)) := by
  have hEllRisk : SatisfiesRiskAwareQC
      (momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 2)) reachabilityCov) ε
      (-ellipsoidInputP reachabilityCov (2 / ε)) :=
    (satisfiesRiskAwareQC_neg_ellipsoidInputP_iff posDef_reachabilityCov hε₀ hε₁ (2 / ε)).mpr
      (by simp)
  have hChance : ∀ P ∈ momentAmbiguitySet (0 : EuclideanSpace ℝ (Fin 2)) reachabilityCov,
      p ≤ P.real (Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ (Fin 2))
        ((2 / (1 - p)) • reachabilityCov)) := by
    have hEq := (ellipsoid_riskAware_iff_chanceConstraint posDef_reachabilityCov hε₀ hε₁
      (by positivity : 0 < 2 / ε) hmatch).mp hEllRisk
    rwa [hmatch] at hEq
  refine ⟨reachabilityInputP_eq_smul_ellipsoidInputP ε,
    augQuadForm_neg_reachabilityInputP_eq_smul ε, (wcCvar_normSq_reachability hε₀ hε₁).2,
    hChance, by rw [hmatch]⟩

end ReachabilityAndEquivalence

end Papers.arxiv_2509_17413

end
