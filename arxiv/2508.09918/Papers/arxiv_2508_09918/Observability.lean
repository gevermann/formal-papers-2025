module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, Pablo Monzón,
   "Detectability via observability in a nonuniform framework: dual relationship with
   controllability and stabilizability", arXiv:2508.09918v1, https://arxiv.org/abs/2508.09918.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09918.Gramians

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Complete Controllability/Observability, Bounded Growth, and Uniform Framework

Complete controllability and observability, Loewner-order congruence helpers, Kalman's
bounded-growth condition, uniform bounded growth (UBG), and uniform complete controllability (UCC)
for `arXiv:2508.09918v1`.

## Main declarations

- **Loewner order and operator norm helpers**: `smul_one_le_iff_inner`, `le_smul_one_iff_inner`,
  `l2_opNorm_le_of_congruence_sandwich`, `congruence_sandwich_of_l2_opNorm`, `ctrlGramianAt`.
- **Complete controllability and observability**: `ControllableAt`,
  `IsCompletelyControllableOn`, `controllableAt_iff_exists_posDef_ctrlGramian`,
  `ObservableAt`, `IsCompletelyObservableOn`, `observableAt_iff_injective_output`.
- **Kalman condition, bounded growth, and uniform controllability**: `MapsBoundedToBounded`,
  `HasKalmanConditionOn`, `HasUBGOn`, `hasKalmanConditionOn_iff_hasUBGOn`,
  `HasUCCGramianBoundsAt`, `HasUCCForwardGramianBoundsAt`, `IsUCCOnAt`, `IsUCCOn`,
  `proposition_1_ucc_mono_sigma`, `proposition_1_ucc_kalman`, `proposition_2_ucc_iff`.

## Source correspondence

Corresponds to Sections 1.1 and 2.1 of Huerta & Monzón (`arXiv:2508.09918v1`):
- Section 1.1 & Definition 1: `ControllableAt`, `IsCompletelyControllableOn`,
  `controllableAt_iff_exists_posDef_ctrlGramian`, `ObservableAt`, `IsCompletelyObservableOn`,
  `observableAt_iff_injective_output`.
- Definition 2, Proposition 1,
  Definition 3, Proposition 2:
  `IsUCCOn`, `HasKalmanConditionOn`, `HasUBGOn`, `hasKalmanConditionOn_iff_hasUBGOn`,
  `proposition_1_ucc_mono_sigma`, `proposition_1_ucc_kalman`, `proposition_2_ucc_iff`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2508_09918

open Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Topology

/-! ### 1. Loewner Order, Operator Norm, and Generalized Gramian Helpers -/

section LoewnerHelpers

/-- Expression of the Euclidean quadratic form `⟪x, M x⟫` as a star-dot product. -/
lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    inner ℝ x (M.toEuclideanLin x) = star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

private lemma star_dotProduct_self_eq_norm_sq {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) :
    star x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  classical
  have h1 : inner ℝ x ((1 : Matrix ι ι ℝ).toEuclideanLin x) = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  simpa only [inner_toEuclideanLin_eq_dotProduct, Matrix.one_mulVec] using h1

/-- Quadratic-form characterization of `c • 1 ≤ M` for a Hermitian real matrix `M`. -/
lemma smul_one_le_iff_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (c : ℝ) :
    c • (1 : Matrix ι ι ℝ) ≤ M ↔
      ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ^ 2 ≤ inner ℝ x (M.toEuclideanLin x) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsymm : (M - c • (1 : Matrix ι ι ℝ)).IsHermitian :=
    hM.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c))
  simp only [hsymm, true_and]
  have hid : ∀ x : EuclideanSpace ℝ ι,
      star x.ofLp ⬝ᵥ (M - c • (1 : Matrix ι ι ℝ)) *ᵥ x.ofLp =
        inner ℝ x (M.toEuclideanLin x) - c * ‖x‖ ^ 2 := fun x ↦ by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, ← inner_toEuclideanLin_eq_dotProduct,
      star_dotProduct_self_eq_norm_sq]
  refine ⟨fun h x ↦ sub_nonneg.mp (hid x ▸ h x.ofLp), fun h v ↦ ?_⟩
  let x : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm v
  change 0 ≤ star x.ofLp ⬝ᵥ (M - c • (1 : Matrix ι ι ℝ)) *ᵥ x.ofLp
  rw [hid x]
  exact sub_nonneg.mpr (h x)

/-- Quadratic-form characterization of `M ≤ C • 1` for a Hermitian real matrix `M`. -/
lemma le_smul_one_iff_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (C : ℝ) :
    M ≤ C • (1 : Matrix ι ι ℝ) ↔
      ∀ x : EuclideanSpace ℝ ι, inner ℝ x (M.toEuclideanLin x) ≤ C * ‖x‖ ^ 2 := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsymm : (C • (1 : Matrix ι ι ℝ) - M).IsHermitian :=
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all C)).sub hM
  simp only [hsymm, true_and]
  have hid : ∀ x : EuclideanSpace ℝ ι,
      star x.ofLp ⬝ᵥ (C • (1 : Matrix ι ι ℝ) - M) *ᵥ x.ofLp =
        C * ‖x‖ ^ 2 - inner ℝ x (M.toEuclideanLin x) := fun x ↦ by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, ← inner_toEuclideanLin_eq_dotProduct,
      star_dotProduct_self_eq_norm_sq]
  refine ⟨fun h x ↦ sub_nonneg.mp (hid x ▸ h x.ofLp), fun h v ↦ ?_⟩
  let x : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm v
  change 0 ≤ star x.ofLp ⬝ᵥ (C • (1 : Matrix ι ι ℝ) - M) *ᵥ x.ofLp
  rw [hid x]
  exact sub_nonneg.mpr (h x)

/-- Upper bound `‖P‖ ≤ √C` from the Loewner inequality `P * Pᵀ ≤ C • 1`. -/
lemma l2_opNorm_le_sqrt_of_mul_transpose_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {C : ℝ} (hC : 0 ≤ C) (hP : P * Pᵀ ≤ C • (1 : Matrix ι ι ℝ)) :
    ‖P‖ ≤ Real.sqrt C := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial P] at hP
  rw [← Matrix.l2_opNorm_conjTranspose P, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg C) fun x ↦ ?_
  have hsymm : (P * Pᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self P
  have hquad := (le_smul_one_iff_inner hsymm C).mp hP x
  have hnorm_sq : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Pᴴ) x‖ ^ 2 =
      inner ℝ x ((P * Pᴴ).toEuclideanLin x) := by
    rw [← real_inner_self_eq_norm_sq]
    have h1 := Pᴴ.inner_toEuclideanLin_toEuclideanLin (1 : Matrix ι ι ℝ) x
    simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_one, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.id_apply] at h1
    exact h1
  have hsq : ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Pᴴ) x‖ ^ 2 ≤
      (Real.sqrt C * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC, hnorm_sq]
    exact hquad
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg x)) hsq

/-- Operator norm bound `‖P‖ ≤ √(C / c)` from `c • 1 ≤ W` and `P * W * Pᵀ ≤ C • 1`. -/
lemma l2_opNorm_le_of_congruence_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P W : Matrix ι ι ℝ} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hW_lo : c • (1 : Matrix ι ι ℝ) ≤ W)
    (hPWP : P * W * Pᵀ ≤ C • (1 : Matrix ι ι ℝ)) :
    ‖P‖ ≤ Real.sqrt (C / c) := by
  have h1 : c • (P * Pᵀ) ≤ P * W * Pᵀ := by
    have hmul := loewner_mul_transpose_mono hW_lo P
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using hmul
  have h2 : P * Pᵀ ≤ (C / c) • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.le_iff]
    have hdiff : (C / c) • (1 : Matrix ι ι ℝ) - P * Pᵀ =
        c⁻¹ • (C • (1 : Matrix ι ι ℝ) - c • (P * Pᵀ)) := by
      rw [smul_sub, smul_smul, inv_mul_eq_div, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rw [hdiff]
    exact (Matrix.le_iff.mp (h1.trans hPWP)).smul (inv_nonneg.mpr hc.le)
  exact l2_opNorm_le_sqrt_of_mul_transpose_le (div_nonneg hC hc.le) h2

/-- Transfer of two-sided scalar Loewner bounds across a congruence `P * W * Pᵀ` when
`P * Q = 1` with operator-norm bounds `‖P‖ ≤ M₁` and `‖Q‖ ≤ M₂`. -/
lemma congruence_sandwich_of_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q W : Matrix ι ι ℝ} {c C M₁ M₂ : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hM₂ : 0 < M₂)
    (hW : W.IsHermitian) (hlo : c • (1 : Matrix ι ι ℝ) ≤ W) (hhi : W ≤ C • (1 : Matrix ι ι ℝ))
    (hPQ : P * Q = 1) (hP_norm : ‖P‖ ≤ M₁) (hQ_norm : ‖Q‖ ≤ M₂) :
    (c / M₂ ^ 2) • (1 : Matrix ι ι ℝ) ≤ P * W * Pᵀ ∧
      P * W * Pᵀ ≤ (C * M₁ ^ 2) • (1 : Matrix ι ι ℝ) := by
  have hsymm : (P * W * Pᵀ).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_mul_conjTranspose P hW
  have hquad : ∀ x : EuclideanSpace ℝ ι,
      inner ℝ x ((P * W * Pᵀ).toEuclideanLin x) =
        inner ℝ (Pᵀ.toEuclideanLin x) (W.toEuclideanLin (Pᵀ.toEuclideanLin x)) := by
    intro x
    have h := Pᵀ.inner_toEuclideanLin_toEuclideanLin W x
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      h.symm
  rw [smul_one_le_iff_inner hsymm, le_smul_one_iff_inner hsymm]
  constructor
  · intro x
    let y : EuclideanSpace ℝ ι := Pᵀ.toEuclideanLin x
    have hx_eq : x = Qᵀ.toEuclideanLin y := by
      ext i
      change x.ofLp i = (Qᵀ *ᵥ (Pᵀ *ᵥ x.ofLp)) i
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPQ, Matrix.transpose_one,
        Matrix.one_mulVec]
    have hx_le : ‖x‖ ≤ M₂ * ‖y‖ := by
      calc ‖x‖ = ‖Qᵀ.toEuclideanLin y‖ := by rw [← hx_eq]
        _ ≤ ‖Qᵀ‖ * ‖y‖ := Matrix.l2_opNorm_mulVec Qᵀ y
        _ ≤ M₂ * ‖y‖ := by
              rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
                Matrix.l2_opNorm_conjTranspose]
              exact mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg y)
    have hnorm_sq : ‖x‖ ^ 2 / M₂ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hM₂)]
      calc ‖x‖ ^ 2 ≤ (M₂ * ‖y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg x) hx_le 2
        _ = ‖y‖ ^ 2 * M₂ ^ 2 := by ring
    have hW_lo := (smul_one_le_iff_inner hW c).mp hlo y
    rw [hquad x]
    calc (c / M₂ ^ 2) * ‖x‖ ^ 2 = c * (‖x‖ ^ 2 / M₂ ^ 2) := by ring
      _ ≤ c * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm_sq hc
      _ ≤ inner ℝ y (W.toEuclideanLin y) := hW_lo
  · intro x
    let y : EuclideanSpace ℝ ι := Pᵀ.toEuclideanLin x
    have hy_le : ‖y‖ ≤ M₁ * ‖x‖ := by
      calc ‖y‖ ≤ ‖Pᵀ‖ * ‖x‖ := Matrix.l2_opNorm_mulVec Pᵀ x
        _ ≤ M₁ * ‖x‖ := by
              rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
              exact mul_le_mul_of_nonneg_right hP_norm (norm_nonneg x)
    have hnorm_sq : ‖y‖ ^ 2 ≤ M₁ ^ 2 * ‖x‖ ^ 2 := by
      calc ‖y‖ ^ 2 ≤ (M₁ * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg y) hy_le 2
        _ = M₁ ^ 2 * ‖x‖ ^ 2 := by ring
    have hW_hi := (le_smul_one_iff_inner hW C).mp hhi y
    rw [hquad x]
    calc inner ℝ y (W.toEuclideanLin y) ≤ C * ‖y‖ ^ 2 := hW_hi
      _ ≤ C * (M₁ ^ 2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm_sq hC
      _ = (C * M₁ ^ 2) * ‖x‖ ^ 2 := by ring

/-- Generalized controllability Gramian anchored at reference time `r`:
`∫_a^b Φ_A(r, s) B(s) B(s)ᵀ Φ_A(r, s)ᵀ ds`. -/
noncomputable def ctrlGramianAt {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (r a b : ℝ) : Matrix ι ι ℝ :=
  ∫ s in a..b, transitionMatrix A r s * B s * (B s)ᵀ * (transitionMatrix A r s)ᵀ

/-- Anchoring `ctrlGramianAt` at the left endpoint `a` recovers `ctrlGramian A B a b`. -/
lemma ctrlGramianAt_self_left {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (a b : ℝ) :
    ctrlGramianAt A B a a b = ctrlGramian A B a b :=
  (ctrlGramian_def A B a b).symm

/-- Anchoring `ctrlGramianAt` at the right endpoint `b` recovers `ctrlForwardGramian A B a b`. -/
lemma ctrlGramianAt_self_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B) (a b : ℝ) :
    ctrlGramianAt A B b a b = ctrlForwardGramian A B a b :=
  (ctrlForwardGramian_eq_integral hA hB a b).symm

/-- Reference-time congruence law relating `ctrlGramianAt A B r₁ a b` to
`ctrlGramianAt A B r₂ a b`. -/
lemma ctrlGramianAt_congruence {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B) (r₁ r₂ a b : ℝ) :
    ctrlGramianAt A B r₁ a b =
      transitionMatrix A r₁ r₂ * ctrlGramianAt A B r₂ a b * (transitionMatrix A r₁ r₂)ᵀ := by
  have hint := (isLocallyBoundedMeasurable_ctrlIntegrand hA hB r₂).intervalIntegrable a b
  rw [ctrlGramianAt, ctrlGramianAt, const_mul_intervalIntegral (transitionMatrix A r₁ r₂) hint,
    intervalIntegral_mul_const (transitionMatrix A r₁ r₂)ᵀ
      ((isLocallyBoundedMeasurable_mul (isLocallyBoundedMeasurable_const _)
        (isLocallyBoundedMeasurable_ctrlIntegrand hA hB r₂)).intervalIntegrable a b)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  calc
    transitionMatrix A r₁ s * B s * (B s)ᵀ * (transitionMatrix A r₁ s)ᵀ
        = (transitionMatrix A r₁ r₂ * transitionMatrix A r₂ s) * B s * (B s)ᵀ *
            (transitionMatrix A r₁ r₂ * transitionMatrix A r₂ s)ᵀ := by
          rw [transitionMatrix_mul hA r₁ r₂ s]
    _ = transitionMatrix A r₁ r₂ *
          (transitionMatrix A r₂ s * B s * (B s)ᵀ * (transitionMatrix A r₂ s)ᵀ) *
          (transitionMatrix A r₁ r₂)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Positive semidefiniteness of `ctrlGramianAt A B r a b` for `a ≤ b`. -/
lemma posSemidef_ctrlGramianAt {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (r : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (ctrlGramianAt A B r a b).PosSemidef := by
  rw [ctrlGramianAt_congruence hA hB r a a b, ctrlGramianAt_self_left]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    (posSemidef_ctrlGramian hA hB hab).mul_mul_conjTranspose_same (transitionMatrix A r a)

/-- Domain additivity of `ctrlGramianAt` across adjacent intervals `[a, b]` and `[b, c]`. -/
lemma ctrlGramianAt_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B) (r a b c : ℝ) :
    ctrlGramianAt A B r a c = ctrlGramianAt A B r a b + ctrlGramianAt A B r b c := by
  have h1 := (isLocallyBoundedMeasurable_ctrlIntegrand hA hB r).intervalIntegrable a b
  have h2 := (isLocallyBoundedMeasurable_ctrlIntegrand hA hB r).intervalIntegrable b c
  exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm

/-- Loewner monotonicity of `ctrlGramianAt A B r a b` under enlarging `[a, b] ⊆ [a', b']`. -/
lemma ctrlGramianAt_mono_domain {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (r : ℝ) {a' a b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    ctrlGramianAt A B r a b ≤ ctrlGramianAt A B r a' b' := by
  have heq : ctrlGramianAt A B r a' b' =
      ctrlGramianAt A B r a b + (ctrlGramianAt A B r a' a + ctrlGramianAt A B r b b') := by
    rw [ctrlGramianAt_add hA hB r a' a b', ctrlGramianAt_add hA hB r a b b']
    abel
  rw [Matrix.le_iff, heq, add_sub_cancel_left]
  exact (posSemidef_ctrlGramianAt hA hB r ha).add (posSemidef_ctrlGramianAt hA hB r hb)

end LoewnerHelpers

/-! ### 2. Complete Controllability and Complete Observability -/

section CompleteControlObs

/-- A linear time-varying control system `\dot{x} = A(t) x + B(t) u` is controllable at time `t₀`
if every initial state `x₀` can be steered to `0` at some finite terminal time `tf > t₀` using a
locally bounded measurable control input `u`. -/
def ControllableAt {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (t₀ : ℝ) : Prop :=
  ∀ x₀ : EuclideanSpace ℝ ι, ∃ tf > t₀, ∃ u : ℝ → EuclideanSpace ℝ κ,
    IsLocallyBoundedMeasurable u ∧ ctrlTrajectory A B t₀ x₀ u tf = 0

/-- Definitional unfolding of `ControllableAt`. -/
theorem controllableAt_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (t₀ : ℝ) :
    ControllableAt A B t₀ ↔
      ∀ x₀ : EuclideanSpace ℝ ι, ∃ tf > t₀, ∃ u : ℝ → EuclideanSpace ℝ κ,
        IsLocallyBoundedMeasurable u ∧ ctrlTrajectory A B t₀ x₀ u tf = 0 :=
  Iff.rfl

@[simp, grind =]
theorem controllableAt_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (t₀ : ℝ) :
    ControllableAt A B t₀ ↔
      ∀ x₀ : EuclideanSpace ℝ ι, ∃ tf > t₀, ∃ u : ℝ → EuclideanSpace ℝ κ,
        IsLocallyBoundedMeasurable u ∧ ctrlTrajectory A B t₀ x₀ u tf = 0 :=
  Iff.rfl

/-- A linear time-varying control system is completely controllable on `J ⊆ ℝ` if it is
controllable at every time `t₀ ∈ J`. -/
def IsCompletelyControllableOn {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) : Prop :=
  ∀ t₀ ∈ J, ControllableAt A B t₀

/-- Definitional unfolding of `IsCompletelyControllableOn`. -/
theorem isCompletelyControllableOn_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) :
    IsCompletelyControllableOn A B J ↔ ∀ t₀ ∈ J, ControllableAt A B t₀ :=
  Iff.rfl

@[simp, grind =]
theorem isCompletelyControllableOn_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) :
    IsCompletelyControllableOn A B J ↔ ∀ t₀ ∈ J, ControllableAt A B t₀ :=
  Iff.rfl

/-- A linear time-varying observation system `\dot{x} = A(t) x`, `y = C(t) x` is observable at
time `t₀` if there exists `tf > t₀` such that the observability Gramian `M(t₀, tf)` is positive
definite. -/
def ObservableAt {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (t₀ : ℝ) : Prop :=
  ∃ tf > t₀, (obsGramian A C t₀ tf).PosDef

/-- Definitional unfolding of `ObservableAt`. -/
theorem observableAt_def {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (t₀ : ℝ) :
    ObservableAt A C t₀ ↔ ∃ tf > t₀, (obsGramian A C t₀ tf).PosDef :=
  Iff.rfl

@[simp, grind =]
theorem observableAt_iff {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (t₀ : ℝ) :
    ObservableAt A C t₀ ↔ ∃ tf > t₀, (obsGramian A C t₀ tf).PosDef :=
  Iff.rfl

/-- A linear time-varying observation system is completely observable on `J ⊆ ℝ` if it is
observable at every time `t₀ ∈ J`. -/
def IsCompletelyObservableOn {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) : Prop :=
  ∀ t₀ ∈ J, ObservableAt A C t₀

/-- Definitional unfolding of `IsCompletelyObservableOn`. -/
theorem isCompletelyObservableOn_def {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) :
    IsCompletelyObservableOn A C J ↔ ∀ t₀ ∈ J, ObservableAt A C t₀ :=
  Iff.rfl

@[simp, grind =]
theorem isCompletelyObservableOn_iff {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) :
    IsCompletelyObservableOn A C J ↔ ∀ t₀ ∈ J, ObservableAt A C t₀ :=
  Iff.rfl

private noncomputable def mulVecRightCLM {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
  ({ toFun := fun M ↦ M *ᵥ v
     map_add' := fun M N ↦ Matrix.add_mulVec M N v
     map_smul' := fun c M ↦ Matrix.smul_mulVec c M v } :
    Matrix ι ι ℝ →ₗ[ℝ] (ι → ℝ)).toContinuousLinearMap

private noncomputable def innerLeftCLM {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) : (ι → ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun v ↦ inner ℝ x ((EuclideanSpace.equiv ι ℝ).symm v)
     map_add' := fun u v ↦ by
       change inner ℝ x ((EuclideanSpace.equiv ι ℝ).symm (u + v)) =
         inner ℝ x ((EuclideanSpace.equiv ι ℝ).symm u) +
         inner ℝ x ((EuclideanSpace.equiv ι ℝ).symm v)
       rw [map_add, inner_add_right]
     map_smul' := fun c v ↦ by
       change inner ℝ x ((EuclideanSpace.equiv ι ℝ).symm (c • v)) =
         c * inner ℝ x ((EuclideanSpace.equiv ι ℝ).symm v)
       rw [map_smul, real_inner_smul_right] } :
    (ι → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma isLocallyBoundedMeasurable_pi_of_euclidean {ι : Type*} [Fintype ι]
    {f : ℝ → EuclideanSpace ℝ ι} (hf : IsLocallyBoundedMeasurable f) :
    IsLocallyBoundedMeasurable (fun t ↦ (f t).ofLp) := by
  classical
  refine ⟨(EuclideanSpace.equiv ι ℝ).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable,
    fun a b hab ↦ ?_⟩
  obtain ⟨K, hK⟩ := hf.exists_bound_Icc a b hab
  refine ⟨K, ?_⟩
  filter_upwards [hK] with t ht
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg (f t) |>.trans ht)).mpr fun i ↦
    (PiLp.norm_apply_le (f t) i).trans ht

private lemma eq_zero_of_ctrlTrajectory_eq_zero_of_inner_eq_zero
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {t₀ tf : ℝ} (htf : t₀ ≤ tf) {x₀ : EuclideanSpace ℝ ι} {u : ℝ → EuclideanSpace ℝ κ}
    (hu : IsLocallyBoundedMeasurable u)
    (htraj : ctrlTrajectory A B t₀ x₀ u tf = 0)
    (hgram : inner ℝ x₀ ((ctrlGramian A B t₀ tf).toEuclideanLin x₀) = 0) :
    x₀ = 0 := by
  have hint_vec : IntervalIntegrable
      (fun s ↦ transitionMatrix A t₀ s *ᵥ (B s *ᵥ u s)) volume t₀ tf :=
    (isLocallyBoundedMeasurable_pi_of_euclidean
      (isLocallyBoundedMeasurable_mulVec (isLocallyBoundedMeasurable_transitionMatrix_right hA t₀)
        (isLocallyBoundedMeasurable_mulVec hB hu))).intervalIntegrable t₀ tf
  have hx₀_eq : x₀ = - (EuclideanSpace.equiv ι ℝ).symm
      (∫ s in t₀..tf, transitionMatrix A t₀ s *ᵥ (B s *ᵥ u s)) := by
    have h1 := congrArg (EuclideanSpace.equiv ι ℝ) htraj
    change transitionMatrix A tf t₀ *ᵥ x₀.ofLp +
        transitionMatrix A tf t₀ *ᵥ
          (∫ s in t₀..tf, transitionMatrix A t₀ s *ᵥ (B s *ᵥ u s)) = 0 at h1
    have h2 := congrArg (transitionMatrix A t₀ tf *ᵥ ·) h1
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      transitionMatrix_mul_symm hA t₀ tf, Matrix.one_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h2
    ext i
    have hi := congrFun h2 i
    change x₀.ofLp i + ((EuclideanSpace.equiv ι ℝ).symm
        (∫ s in t₀..tf, transitionMatrix A t₀ s *ᵥ (B s *ᵥ u s))).ofLp i = 0 at hi
    simp only [PiLp.neg_apply]
    linarith
  let g : ℝ → ℝ := fun s ↦
    ‖(EuclideanSpace.equiv κ ℝ).symm ((B s)ᵀ *ᵥ (transitionMatrix A t₀ s)ᵀ *ᵥ x₀)‖ ^ 2
  have hg_cont_nn : ∀ s, 0 ≤ g s := fun s ↦ sq_nonneg _
  have hg_int : IntervalIntegrable g volume t₀ tf := by
    have hv : IsLocallyBoundedMeasurable (fun s ↦ (EuclideanSpace.equiv κ ℝ).symm
        ((B s)ᵀ *ᵥ (transitionMatrix A t₀ s)ᵀ *ᵥ x₀)) :=
      isLocallyBoundedMeasurable_mulVec (isLocallyBoundedMeasurable_transpose hB)
        (isLocallyBoundedMeasurable_mulVec
          (isLocallyBoundedMeasurable_transpose
            (isLocallyBoundedMeasurable_transitionMatrix_right hA t₀))
          (isLocallyBoundedMeasurable_const x₀))
    exact (isLocallyBoundedMeasurable_inner hv hv).congr_fun
      (fun s ↦ (real_inner_self_eq_norm_sq _).symm) |>.intervalIntegrable t₀ tf
  have hg_zero : ∫ s in t₀..tf, g s = 0 := by
    simpa only [g, ← inner_toEuclideanLin_ctrlGramian hA hB t₀ tf x₀] using hgram
  have hae : ∀ᵐ s ∂volume.restrict (Ioc t₀ tf), g s = 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall hg_cont_nn) hg_int.1).mp
      (by rwa [← intervalIntegral.integral_of_le htf])
  have hint_inner : inner ℝ x₀ ((EuclideanSpace.equiv ι ℝ).symm
      (∫ s in t₀..tf, transitionMatrix A t₀ s *ᵥ (B s *ᵥ u s))) = 0 := by
    have hcomm := (innerLeftCLM x₀).intervalIntegral_comp_comm hint_vec
    simp only [innerLeftCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk] at hcomm
    rw [← hcomm, intervalIntegral.integral_of_le htf]
    have hae_inner : (fun s ↦ inner ℝ x₀ ((EuclideanSpace.equiv ι ℝ).symm
        (transitionMatrix A t₀ s *ᵥ (B s *ᵥ u s)))) =ᵐ[volume.restrict (Ioc t₀ tf)] 0 := by
      filter_upwards [hae] with s hs
      have hv0 : (EuclideanSpace.equiv κ ℝ).symm
          ((B s)ᵀ *ᵥ (transitionMatrix A t₀ s)ᵀ *ᵥ x₀) = 0 := by
        rw [← norm_eq_zero]
        exact sq_eq_zero_iff.mp hs
      have hadj : inner ℝ x₀ ((EuclideanSpace.equiv ι ℝ).symm
          (transitionMatrix A t₀ s *ᵥ (B s *ᵥ u s))) =
          inner ℝ ((EuclideanSpace.equiv κ ℝ).symm
            ((B s)ᵀ *ᵥ (transitionMatrix A t₀ s)ᵀ *ᵥ x₀)) (u s) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        change (transitionMatrix A t₀ s *ᵥ (B s *ᵥ (u s).ofLp)) ⬝ᵥ star x₀.ofLp =
          (u s).ofLp ⬝ᵥ star ((B s)ᵀ *ᵥ (transitionMatrix A t₀ s)ᵀ *ᵥ x₀.ofLp)
        simp only [star_trivial, dotProduct_comm, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hadj, hv0, inner_zero_left]
      rfl
    exact MeasureTheory.integral_eq_zero_of_ae hae_inner
  have hnorm_sq : ‖x₀‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 2 [hx₀_eq]
    rw [inner_neg_right, hint_inner, neg_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)

/-- Nonnegativity of the quadratic form `⟪x, M x⟫` for a positive semidefinite real matrix `M`. -/
lemma inner_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x : EuclideanSpace ℝ ι) :
    0 ≤ inner ℝ x (M.toEuclideanLin x) := by
  have h := (smul_one_le_iff_inner hM.isHermitian 0).mp (by simpa using hM.nonneg) x
  simpa only [zero_mul] using h

/-- Monotonicity of the quadratic form `⟪x, M x⟫` with respect to the Loewner order `M ≤ N`. -/
lemma inner_mono_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℝ} (hMN : M ≤ N) (x : EuclideanSpace ℝ ι) :
    inner ℝ x (M.toEuclideanLin x) ≤ inner ℝ x (N.toEuclideanLin x) := by
  have hsub := inner_nonneg_of_posSemidef (Matrix.le_iff.mp hMN) x
  rw [map_sub, LinearMap.sub_apply, inner_sub_right] at hsub
  linarith

private noncomputable def ctrlNullSubmodule {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {t₀ t : ℝ} (ht : t₀ ≤ t) : Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {x | inner ℝ x ((ctrlGramian A B t₀ t).toEuclideanLin x) = 0}
  zero_mem' := by simp
  smul_mem' c x hx := by
    have hx' : inner ℝ x ((ctrlGramian A B t₀ t).toEuclideanLin x) = 0 := hx
    simp only [Set.mem_ofPred_eq, map_smul, real_inner_smul_left, real_inner_smul_right, hx',
      mul_zero]
  add_mem' {x z} hx hz := by
    have hpsd := posSemidef_ctrlGramian hA hB ht
    have hsymm : (ctrlGramian A B t₀ t).IsHermitian := hpsd.isHermitian
    have hsym_inner : inner ℝ z ((ctrlGramian A B t₀ t).toEuclideanLin x) =
        inner ℝ x ((ctrlGramian A B t₀ t).toEuclideanLin z) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      change (ctrlGramian A B t₀ t *ᵥ x.ofLp) ⬝ᵥ star z.ofLp =
        (ctrlGramian A B t₀ t *ᵥ z.ofLp) ⬝ᵥ star x.ofLp
      simp only [star_trivial]
      have hT : (ctrlGramian A B t₀ t)ᵀ = ctrlGramian A B t₀ t := hsymm.eq
      rw [dotProduct_comm _ z.ofLp, Matrix.dotProduct_mulVec, ← hT, Matrix.vecMul_transpose, hT]
    have h1 := inner_nonneg_of_posSemidef hpsd (x + z)
    have h2 := inner_nonneg_of_posSemidef hpsd (x - z)
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      hsym_inner] at h1 h2
    have hx' : inner ℝ x ((ctrlGramian A B t₀ t).toEuclideanLin x) = 0 := hx
    have hz' : inner ℝ z ((ctrlGramian A B t₀ t).toEuclideanLin z) = 0 := hz
    simp only [Set.mem_ofPred_eq, map_add, inner_add_left, inner_add_right, hsym_inner]
    linarith

/-- Characterization of controllability at `t₀`: `(A, B)` is controllable at `t₀` if and only
if there exists `tf > t₀` such that the controllability Gramian `W(t₀, tf)` is positive definite.
-/
theorem controllableAt_iff_exists_posDef_ctrlGramian {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B) (t₀ : ℝ) :
    ControllableAt A B t₀ ↔ ∃ tf > t₀, (ctrlGramian A B t₀ tf).PosDef := by
  constructor
  · intro hctrl
    have hmono_zero : ∀ s₁ s₂ : ℝ, t₀ ≤ s₁ → s₁ ≤ s₂ → ∀ z : EuclideanSpace ℝ ι,
        inner ℝ z ((ctrlGramian A B t₀ s₂).toEuclideanLin z) = 0 →
        inner ℝ z ((ctrlGramian A B t₀ s₁).toEuclideanLin z) = 0 :=
      fun s₁ s₂ hs₁ hs₁₂ z hz₂ ↦ le_antisymm
        (hz₂ ▸ inner_mono_of_le (ctrlGramian_mono_right hA hB hs₁₂) z)
        (inner_nonneg_of_posSemidef (posSemidef_ctrlGramian hA hB hs₁) z)
    have hex_next : ∀ t (ht : t > t₀), ctrlNullSubmodule hA hB (le_of_lt ht) ≠ ⊥ →
        ∃ t' ≥ t, ∃ ht' : t' > t₀,
          Module.finrank ℝ (ctrlNullSubmodule hA hB (le_of_lt ht')) <
            Module.finrank ℝ (ctrlNullSubmodule hA hB (le_of_lt ht)) := by
      intro t ht hne
      obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      obtain ⟨tf, htf, u, hu, htraj⟩ := hctrl x₀
      let t' := max t tf
      have ht' : t' > t₀ := lt_of_lt_of_le ht (le_max_left t tf)
      refine ⟨t', le_max_left t tf, ht', Submodule.finrank_lt_finrank_of_lt ?_⟩
      rw [IsConcreteLE.lt_iff_le_and_exists]
      exact ⟨fun z hz ↦ hmono_zero t t' (le_of_lt ht) (le_max_left t tf) z hz,
        ⟨x₀, hx₀_mem, fun hx₀_mem' ↦ hx₀_ne
          (eq_zero_of_ctrlTrajectory_eq_zero_of_inner_eq_zero hA hB (le_of_lt htf) hu htraj
            (hmono_zero tf t' (le_of_lt htf) (le_max_right t tf) x₀ hx₀_mem'))⟩⟩
    have hind : ∀ k : ℕ, ∃ t : ℝ, ∃ ht : t > t₀,
        ctrlNullSubmodule hA hB (le_of_lt ht) = ⊥ ∨
          Module.finrank ℝ (ctrlNullSubmodule hA hB (le_of_lt ht)) + k ≤ Fintype.card ι := by
      intro k
      induction k with
      | zero =>
        refine ⟨t₀ + 1, lt_add_one t₀, Or.inr ?_⟩
        simpa [finrank_euclideanSpace] using
          Submodule.finrank_le (ctrlNullSubmodule hA hB (le_of_lt (lt_add_one t₀)))
      | succ k ih =>
        obtain ⟨t, ht, hbot | hrank⟩ := ih
        · exact ⟨t, ht, Or.inl hbot⟩
        · by_cases hbot : ctrlNullSubmodule hA hB (le_of_lt ht) = ⊥
          · exact ⟨t, ht, Or.inl hbot⟩
          · obtain ⟨t', _, ht', hlt⟩ := hex_next t ht hbot
            exact ⟨t', ht', Or.inr (by omega)⟩
    obtain ⟨tf, htf, hbot | hrank⟩ := hind (Fintype.card ι + 1)
    · refine ⟨tf, htf, ?_⟩
      have hpsd := posSemidef_ctrlGramian hA hB (le_of_lt htf)
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hpsd.isHermitian, fun v hv ↦ ?_⟩
      let x : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm v
      have hx_ne : x ≠ 0 := fun h ↦ hv (by simpa [x] using congrArg (EuclideanSpace.equiv ι ℝ) h)
      have hnonneg := inner_nonneg_of_posSemidef hpsd x
      have hne_zero : inner ℝ x ((ctrlGramian A B t₀ tf).toEuclideanLin x) ≠ 0 := by
        intro hzero
        have hmem : x ∈ ctrlNullSubmodule hA hB (le_of_lt htf) := hzero
        rw [hbot, Submodule.mem_bot] at hmem
        exact hx_ne hmem
      change 0 < star x.ofLp ⬝ᵥ (ctrlGramian A B t₀ tf *ᵥ x.ofLp)
      rw [← inner_toEuclideanLin_eq_dotProduct]
      exact lt_of_le_of_ne hnonneg (Ne.symm hne_zero)
    · omega
  · rintro ⟨tf, htf, hW⟩ x₀
    let W := ctrlGramian A B t₀ tf
    let v : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm (W⁻¹ *ᵥ x₀)
    let u : ℝ → EuclideanSpace ℝ κ := fun s ↦
      (EuclideanSpace.equiv κ ℝ).symm (-(B s)ᵀ *ᵥ (transitionMatrix A t₀ s)ᵀ *ᵥ v)
    have hu : IsLocallyBoundedMeasurable u := by
      have hmat : IsLocallyBoundedMeasurable
          (fun s ↦ -(B s)ᵀ * (transitionMatrix A t₀ s)ᵀ) :=
        (isLocallyBoundedMeasurable_mul (isLocallyBoundedMeasurable_transpose hB)
          (isLocallyBoundedMeasurable_transpose
            (isLocallyBoundedMeasurable_transitionMatrix_right hA t₀))).neg.congr_fun
          fun s ↦ Matrix.neg_mul _ _
      refine (isLocallyBoundedMeasurable_mulVec hmat (isLocallyBoundedMeasurable_const v)).congr_fun
        fun s ↦ ?_
      simp only [u, Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
    refine ⟨tf, htf, u, hu, ?_⟩
    have hint_mat : IntervalIntegrable
        (fun s ↦ transitionMatrix A t₀ s * B s * (B s)ᵀ * (transitionMatrix A t₀ s)ᵀ)
        volume t₀ tf :=
      (isLocallyBoundedMeasurable_ctrlIntegrand hA hB t₀).intervalIntegrable t₀ tf
    have hint_eq : (∫ s in t₀..tf, transitionMatrix A t₀ s *ᵥ (B s *ᵥ u s)) = -x₀.ofLp := by
      have hcongr : (∫ s in t₀..tf, transitionMatrix A t₀ s *ᵥ (B s *ᵥ u s)) =
          ∫ s in t₀..tf,
            -((transitionMatrix A t₀ s * B s * (B s)ᵀ *
              (transitionMatrix A t₀ s)ᵀ) *ᵥ v.ofLp) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        change transitionMatrix A t₀ s *ᵥ
            (B s *ᵥ (-(B s)ᵀ *ᵥ (transitionMatrix A t₀ s)ᵀ *ᵥ v.ofLp)) =
          -((transitionMatrix A t₀ s * B s * (B s)ᵀ * (transitionMatrix A t₀ s)ᵀ) *ᵥ v.ofLp)
        simp only [Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]
      have hcomm := (mulVecRightCLM v.ofLp).intervalIntegral_comp_comm hint_mat
      simp only [mulVecRightCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk] at hcomm
      rw [hcongr, intervalIntegral.integral_neg, hcomm, ← ctrlGramian_def]
      have hW_inv : W * W⁻¹ = 1 := by
        let _ : Invertible W := hW.isUnit.invertible
        exact Matrix.mul_inv_of_invertible W
      change -(W *ᵥ (W⁻¹ *ᵥ x₀.ofLp)) = -x₀.ofLp
      rw [Matrix.mulVec_mulVec, hW_inv, Matrix.one_mulVec]
    rw [ctrlTrajectory_def, hint_eq, Matrix.mulVec_neg, add_neg_cancel, map_zero]

/-- Output-energy characterization of observability at `t₀`: `(A, C)` is observable at `t₀` if and
only if there exists `tf > t₀` such that every nonzero initial state produces strictly positive
output energy `∫ s in t₀..tf, ‖C(s) Φ_A(s, t₀) x₀‖² > 0`. -/
theorem observableAt_iff_injective_output {ι μ : Type*}
    [Fintype ι] [Fintype μ] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) (t₀ : ℝ) :
    ObservableAt A C t₀ ↔
      ∃ tf > t₀, ∀ x₀ : EuclideanSpace ℝ ι, x₀ ≠ 0 →
        0 < ∫ s in t₀..tf, ‖(EuclideanSpace.equiv μ ℝ).symm
          (C s *ᵥ transitionMatrix A s t₀ *ᵥ x₀)‖ ^ 2 := by
  refine exists_congr fun tf ↦ and_congr_right fun htf ↦ ?_
  have hpsd := posSemidef_obsGramian hA hC (le_of_lt htf)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  simp only [hpsd.isHermitian, true_and]
  constructor
  · intro h x₀ hx₀
    have hv : x₀.ofLp ≠ 0 := fun h0 ↦ hx₀ (by ext i; exact congrFun h0 i)
    have hpos := h hv
    rw [← inner_toEuclideanLin_eq_dotProduct,
      inner_toEuclideanLin_obsGramian hA hC t₀ tf x₀] at hpos
    exact hpos
  · intro h v hv
    let x₀ : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm v
    have hx₀ : x₀ ≠ 0 := fun h0 ↦ hv (by simpa [x₀] using congrArg (EuclideanSpace.equiv ι ℝ) h0)
    have hpos := h x₀ hx₀
    rw [← inner_toEuclideanLin_obsGramian hA hC t₀ tf x₀,
      inner_toEuclideanLin_eq_dotProduct] at hpos
    exact hpos

end CompleteControlObs

/-! ### 3. Kalman Condition, Bounded Growth, and Uniform Complete Controllability -/

section UniformControl

/-- A real function `α : ℝ → ℝ` maps bounded nonnegative intervals `[0, R]` into bounded-above
sets. -/
def MapsBoundedToBounded (α : ℝ → ℝ) : Prop :=
  ∀ R ≥ 0, BddAbove (α '' Icc 0 R)

/-- Definitional unfolding of `MapsBoundedToBounded`. -/
theorem mapsBoundedToBounded_def (α : ℝ → ℝ) :
    MapsBoundedToBounded α ↔ ∀ R ≥ 0, BddAbove (α '' Icc 0 R) :=
  Iff.rfl

@[simp, grind =]
theorem mapsBoundedToBounded_iff (α : ℝ → ℝ) :
    MapsBoundedToBounded α ↔ ∀ R ≥ 0, BddAbove (α '' Icc 0 R) :=
  Iff.rfl

/-- Constant functions map bounded nonnegative intervals to bounded-above sets. -/
lemma mapsBoundedToBounded_const (c : ℝ) : MapsBoundedToBounded (fun _ ↦ c) := by
  intro R _
  refine ⟨c, ?_⟩
  rintro y ⟨_, _, rfl⟩
  exact le_rfl

/-- Every monotone function maps bounded nonnegative intervals to bounded-above sets. -/
lemma mapsBoundedToBounded_of_monotone {α : ℝ → ℝ} (hα : Monotone α) :
    MapsBoundedToBounded α := by
  intro R _
  refine ⟨α R, ?_⟩
  rintro y ⟨r, hr, rfl⟩
  exact hα hr.2

/-- Exponential multiples `r ↦ K * exp (a * r)` belong to `MapsBoundedToBounded`. -/
lemma mapsBoundedToBounded_exp_mul (K a : ℝ) :
    MapsBoundedToBounded (fun r ↦ K * Real.exp (a * r)) := by
  intro R _
  refine ⟨max K 0 * Real.exp (max a 0 * R), ?_⟩
  rintro y ⟨r, hr, rfl⟩
  have hexp : Real.exp (a * r) ≤ Real.exp (max a 0 * R) := by
    refine Real.exp_le_exp.mpr ?_
    calc a * r ≤ max a 0 * r := mul_le_mul_of_nonneg_right (le_max_left a 0) hr.1
      _ ≤ max a 0 * R := mul_le_mul_of_nonneg_left hr.2 (le_max_right a 0)
  calc K * Real.exp (a * r)
      ≤ max K 0 * Real.exp (a * r) :=
        mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.exp_pos _).le
    _ ≤ max K 0 * Real.exp (max a 0 * R) :=
        mul_le_mul_of_nonneg_left hexp (le_max_right K 0)

/-- Sum closure for `MapsBoundedToBounded`. -/
lemma mapsBoundedToBounded_add {α β : ℝ → ℝ}
    (hα : MapsBoundedToBounded α) (hβ : MapsBoundedToBounded β) :
    MapsBoundedToBounded (fun r ↦ α r + β r) := by
  intro R hR
  obtain ⟨Ma, hMa⟩ := hα R hR
  obtain ⟨Mb, hMb⟩ := hβ R hR
  refine ⟨Ma + Mb, ?_⟩
  rintro y ⟨r, hr, rfl⟩
  exact add_le_add (hMa ⟨r, hr, rfl⟩) (hMb ⟨r, hr, rfl⟩)

/-- Product closure for nonnegative functions in `MapsBoundedToBounded`. -/
lemma mapsBoundedToBounded_mul_nonneg {α β : ℝ → ℝ}
    (hα : MapsBoundedToBounded α) (hβ : MapsBoundedToBounded β)
    (hα_nn : ∀ r ≥ 0, 0 ≤ α r) (hβ_nn : ∀ r ≥ 0, 0 ≤ β r) :
    MapsBoundedToBounded (fun r ↦ α r * β r) := by
  intro R hR
  obtain ⟨Ma, hMa⟩ := hα R hR
  obtain ⟨Mb, hMb⟩ := hβ R hR
  refine ⟨Ma * Mb, ?_⟩
  rintro y ⟨r, hr, rfl⟩
  exact mul_le_mul (hMa ⟨r, hr, rfl⟩) (hMb ⟨r, hr, rfl⟩) (hβ_nn r hr.1)
    ((hα_nn r hr.1).trans (hMa ⟨r, hr, rfl⟩))

/-- Pointwise maximum closure for `MapsBoundedToBounded`. -/
lemma mapsBoundedToBounded_max {α β : ℝ → ℝ}
    (hα : MapsBoundedToBounded α) (hβ : MapsBoundedToBounded β) :
    MapsBoundedToBounded (fun r ↦ max (α r) (β r)) := by
  intro R hR
  obtain ⟨Ma, hMa⟩ := hα R hR
  obtain ⟨Mb, hMb⟩ := hβ R hR
  refine ⟨max Ma Mb, ?_⟩
  rintro y ⟨r, hr, rfl⟩
  exact max_le_max (hMa ⟨r, hr, rfl⟩) (hMb ⟨r, hr, rfl⟩)

/-- Stepwise ceiling compositions `r ↦ f (max c ⌈r⌉)` belong to `MapsBoundedToBounded`. -/
lemma mapsBoundedToBounded_comp_natCeil (f : ℝ → ℝ) (c : ℝ) :
    MapsBoundedToBounded (fun r ↦ f (max c (Nat.ceil r : ℝ))) := by
  intro R _
  let s : Finset ℕ := Finset.range (Nat.ceil R + 1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨s.sup' hs (fun k : ℕ ↦ f (max c (k : ℝ))), ?_⟩
  rintro y ⟨r, hr, rfl⟩
  have hmem : Nat.ceil r ∈ s :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_mono hr.2))
  exact Finset.le_sup' (fun k : ℕ ↦ f (max c (k : ℝ))) hmem

/-- Monotone upper hull `r ↦ sSup (α '' [0, max r 0])` of a locally bounded function `α`. -/
noncomputable def monotoneHull (α : ℝ → ℝ) (r : ℝ) : ℝ :=
  sSup (α '' Icc 0 (max r 0))

/-- Any locally bounded function `α` is dominated on `[0, ∞)` by `monotoneHull α`. -/
lemma le_monotoneHull {α : ℝ → ℝ} (hα : MapsBoundedToBounded α) {r : ℝ} (hr : 0 ≤ r) :
    α r ≤ monotoneHull α r := by
  rw [monotoneHull, max_eq_left hr]
  exact le_csSup (hα r hr) ⟨r, ⟨hr, le_rfl⟩, rfl⟩

/-- `monotoneHull α` is monotone on `ℝ` whenever `α` satisfies `MapsBoundedToBounded`. -/
lemma monotoneHull_mono {α : ℝ → ℝ} (hα : MapsBoundedToBounded α) :
    Monotone (monotoneHull α) := fun _ _ hr ↦
  csSup_le_csSup (hα _ (le_max_right _ _)) ⟨_, 0, ⟨le_rfl, le_max_right _ _⟩, rfl⟩
    (image_mono (Icc_subset_Icc_right (max_le_max_right 0 hr)))

/-- Kalman's bounded-growth condition on `J ⊆ ℝ`: there exists a strictly positive function
`α : ℝ → ℝ` mapping bounded intervals `[0, R]` to bounded sets such that
`‖Φ_A(t, τ)‖ ≤ α(|t - τ|)` for all `t, τ ∈ J`. -/
def HasKalmanConditionOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (J : Set ℝ) : Prop :=
  ∃ α : ℝ → ℝ, (∀ r ≥ 0, 0 < α r) ∧ MapsBoundedToBounded α ∧
    ∀ t ∈ J, ∀ τ ∈ J, ‖transitionMatrix A t τ‖ ≤ α |t - τ|

/-- Definitional unfolding of `HasKalmanConditionOn`. -/
theorem hasKalmanConditionOn_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (J : Set ℝ) :
    HasKalmanConditionOn A J ↔
      ∃ α : ℝ → ℝ, (∀ r ≥ 0, 0 < α r) ∧ MapsBoundedToBounded α ∧
        ∀ t ∈ J, ∀ τ ∈ J, ‖transitionMatrix A t τ‖ ≤ α |t - τ| :=
  Iff.rfl

@[simp, grind =]
theorem hasKalmanConditionOn_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (J : Set ℝ) :
    HasKalmanConditionOn A J ↔
      ∃ α : ℝ → ℝ, (∀ r ≥ 0, 0 < α r) ∧ MapsBoundedToBounded α ∧
        ∀ t ∈ J, ∀ τ ∈ J, ‖transitionMatrix A t τ‖ ≤ α |t - τ| :=
  Iff.rfl

/-- Uniform bounded growth (UBG) on `J ⊆ ℝ`: there exist constants `K₀ > 0` and `a > 0` such that
`‖Φ_A(t, τ)‖ ≤ K₀ * exp (a * |t - τ|)` for all `t, τ ∈ J`. -/
def HasUBGOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (J : Set ℝ) : Prop :=
  ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ a : ℝ, 0 < a ∧ ∀ t ∈ J, ∀ τ ∈ J,
    ‖transitionMatrix A t τ‖ ≤ K₀ * Real.exp (a * |t - τ|)

/-- Definitional unfolding of `HasUBGOn`. -/
theorem hasUBGOn_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (J : Set ℝ) :
    HasUBGOn A J ↔
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ a : ℝ, 0 < a ∧ ∀ t ∈ J, ∀ τ ∈ J,
        ‖transitionMatrix A t τ‖ ≤ K₀ * Real.exp (a * |t - τ|) :=
  Iff.rfl

@[simp, grind =]
theorem hasUBGOn_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (J : Set ℝ) :
    HasUBGOn A J ↔
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ a : ℝ, 0 < a ∧ ∀ t ∈ J, ∀ τ ∈ J,
        ‖transitionMatrix A t τ‖ ≤ K₀ * Real.exp (a * |t - τ|) :=
  Iff.rfl

/-- Uniform bounded growth implies Kalman's condition on any `J ⊆ ℝ`. -/
theorem HasUBGOn.hasKalmanConditionOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {J : Set ℝ} (h : HasUBGOn A J) :
    HasKalmanConditionOn A J := by
  obtain ⟨K₀, hK₀, a, ha, hbound⟩ := h
  refine ⟨fun r ↦ K₀ * Real.exp (a * r), fun r _ ↦ mul_pos hK₀ (Real.exp_pos _),
    mapsBoundedToBounded_exp_mul K₀ a, hbound⟩

/-- Local short-step bound `‖Φ_A(u, v)‖ ≤ M` for `|u - v| ≤ σ` implies uniform bounded
growth on any order-connected set `J`. -/
lemma hasUBGOn_of_short_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A)
    {J : Set ℝ} [hJ : OrdConnected J] {σ M : ℝ} (hσ : 0 < σ) (hM : 1 ≤ M)
    (hshort : ∀ u ∈ J, ∀ v ∈ J, |u - v| ≤ σ → ‖transitionMatrix A u v‖ ≤ M) :
    HasUBGOn A J := by
  have hstep_N : ∀ N : ℕ, ∀ u ∈ J, ∀ v ∈ J, |u - v| ≤ ((N : ℝ) + 1) * σ →
      ‖transitionMatrix A u v‖ ≤ M ^ (N + 1) := by
    intro N
    induction N with
    | zero =>
      intro u hu v hv huv
      rw [Nat.cast_zero, zero_add, one_mul] at huv
      rw [pow_one]
      exact hshort u hu v hv huv
    | succ N ih =>
      intro u hu v hv huv
      rcases le_or_gt |u - v| (((N : ℝ) + 1) * σ) with hle | hgt
      · exact (ih u hu v hv hle).trans (pow_le_pow_right₀ hM (Nat.le_succ _))
      · have hN1 : 1 ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
        let w : ℝ := if v ≤ u then v + σ else v - σ
        have hw_mem : w ∈ J := by
          rcases le_total v u with hvu | huv_le
          · simp only [w, hvu, ↓reduceIte]
            rw [abs_of_nonneg (sub_nonneg.mpr hvu)] at hgt
            exact hJ.out hv hu ⟨by linarith, by nlinarith⟩
          · have hlt : u < v := lt_of_le_of_ne huv_le fun heq ↦ by
              rw [heq, sub_self, abs_zero] at hgt
              linarith [mul_pos (by linarith : 0 < (N : ℝ) + 1) hσ]
            simp only [w, not_le_of_gt hlt, ↓reduceIte]
            rw [abs_of_nonpos (sub_nonpos.mpr huv_le)] at hgt
            exact hJ.out hu hv ⟨by nlinarith, by linarith⟩
        have huw : |u - w| ≤ ((N : ℝ) + 1) * σ := by
          rcases le_total v u with hvu | huv_le
          · simp only [w, hvu, ↓reduceIte]
            rw [abs_of_nonneg (sub_nonneg.mpr hvu)] at hgt huv
            have hw_le_u : v + σ ≤ u := by nlinarith
            rw [abs_of_nonneg (sub_nonneg.mpr hw_le_u)]
            push_cast at huv
            linarith
          · have hlt : u < v := lt_of_le_of_ne huv_le fun heq ↦ by
              rw [heq, sub_self, abs_zero] at hgt
              linarith [mul_pos (by linarith : 0 < (N : ℝ) + 1) hσ]
            simp only [w, not_le_of_gt hlt, ↓reduceIte]
            rw [abs_of_nonpos (sub_nonpos.mpr huv_le)] at hgt huv
            have hu_le_w : u ≤ v - σ := by nlinarith
            rw [abs_of_nonpos (sub_nonpos.mpr hu_le_w)]
            push_cast at huv
            linarith
        have hwv : |w - v| ≤ σ := by
          rcases le_total v u with hvu | huv_le
          · simp [w, hvu, abs_of_nonneg hσ.le]
          · have hlt : u < v := lt_of_le_of_ne huv_le fun heq ↦ by
              rw [heq, sub_self, abs_zero] at hgt
              linarith [mul_pos (by linarith : 0 < (N : ℝ) + 1) hσ]
            simp [w, not_le_of_gt hlt, abs_of_nonneg hσ.le]
        rw [← transitionMatrix_mul hA u w v]
        exact (Matrix.l2_opNorm_mul _ _).trans
          ((mul_le_mul (ih u hu w hw_mem huw) (hshort w hw_mem v hv hwv)
            (norm_nonneg _) (pow_nonneg (by linarith) _)).trans_eq (pow_succ M _).symm)
  let a : ℝ := (Real.log M + 1) / σ
  have ha_pos : 0 < a := div_pos (by linarith [Real.log_nonneg hM]) hσ
  have hM_le_exp : M ≤ Real.exp (a * σ) := by
    rw [div_mul_cancel₀ _ hσ.ne', Real.exp_add, Real.exp_log (by linarith)]
    have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc M = M * 1 := (mul_one M).symm
      _ ≤ M * Real.exp 1 := mul_le_mul_of_nonneg_left hexp1 (by linarith)
  refine ⟨M, by linarith, a, ha_pos, fun t ht τ hτ ↦ ?_⟩
  let N : ℕ := Nat.floor (|t - τ| / σ)
  have hN_le : (N : ℝ) * σ ≤ |t - τ| := by
    rw [← le_div_iff₀ hσ]
    exact Nat.floor_le (div_nonneg (abs_nonneg _) hσ.le)
  have hlt_N1 : |t - τ| ≤ ((N : ℝ) + 1) * σ := by
    rw [← div_le_iff₀ hσ]
    exact (Nat.lt_floor_add_one (|t - τ| / σ)).le
  calc ‖transitionMatrix A t τ‖
      ≤ M ^ (N + 1) := hstep_N N t ht τ hτ hlt_N1
    _ = M * M ^ N := by rw [pow_succ']
    _ ≤ M * (Real.exp (a * σ)) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hM_le_exp N) (by linarith)
    _ = M * Real.exp (a * ((N : ℝ) * σ)) := by
        rw [← Real.exp_nat_mul]
        ring_nf
    _ ≤ M * Real.exp (a * |t - τ|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hN_le ha_pos.le))
          (by linarith)

/-- On any order-connected interval `J ⊆ ℝ`, Kalman's condition implies uniform bounded growth. -/
theorem HasKalmanConditionOn.hasUBGOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A)
    {J : Set ℝ} [OrdConnected J] (h : HasKalmanConditionOn A J) :
    HasUBGOn A J := by
  obtain ⟨α, hα_pos, hα_bdd, hbound⟩ := h
  obtain ⟨M, hM⟩ := hα_bdd 1 zero_le_one
  have hM_pos : 0 < M := lt_of_lt_of_le (hα_pos 0 le_rfl) (hM ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  exact hasUBGOn_of_short_step hA zero_lt_one (le_max_right M 1) fun u hu v hv huv ↦
    (hbound u hu v hv).trans ((hM ⟨|u - v|, ⟨abs_nonneg _, huv⟩, rfl⟩).trans (le_max_left M 1))

/-- Equivalence between Kalman's condition and uniform bounded growth on any order-connected
interval `J ⊆ ℝ` (including `univ`, `Ici 0`, and `Iic 0`). -/
theorem hasKalmanConditionOn_iff_hasUBGOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A)
    {J : Set ℝ} [OrdConnected J] :
    HasKalmanConditionOn A J ↔ HasUBGOn A J :=
  ⟨fun h ↦ h.hasUBGOn hA, fun h ↦ h.hasKalmanConditionOn⟩

/-- Two-sided uniform controllability bound on `W(t, t + σ)` for a fixed window `σ > 0`. -/
def HasUCCGramianBoundsAt {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) (σ : ℝ) : Prop :=
  0 < σ ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ α₁ : ℝ, 0 < α₁ ∧ ∀ t ∈ J,
    α₀ • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
    ctrlGramian A B t (t + σ) ≤ α₁ • (1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `HasUCCGramianBoundsAt`. -/
theorem hasUCCGramianBoundsAt_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) (σ : ℝ) :
    HasUCCGramianBoundsAt A B J σ ↔
      0 < σ ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ α₁ : ℝ, 0 < α₁ ∧ ∀ t ∈ J,
        α₀ • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
        ctrlGramian A B t (t + σ) ≤ α₁ • (1 : Matrix ι ι ℝ) :=
  Iff.rfl

@[simp, grind =]
theorem hasUCCGramianBoundsAt_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) (σ : ℝ) :
    HasUCCGramianBoundsAt A B J σ ↔
      0 < σ ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ α₁ : ℝ, 0 < α₁ ∧ ∀ t ∈ J,
        α₀ • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
        ctrlGramian A B t (t + σ) ≤ α₁ • (1 : Matrix ι ι ℝ) :=
  Iff.rfl

/-- Two-sided uniform controllability bound on `K(t, t + σ)` for a fixed window `σ > 0`. -/
def HasUCCForwardGramianBoundsAt {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) (σ : ℝ) : Prop :=
  0 < σ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ t ∈ J,
    β₀ • (1 : Matrix ι ι ℝ) ≤ ctrlForwardGramian A B t (t + σ) ∧
    ctrlForwardGramian A B t (t + σ) ≤ β₁ • (1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `HasUCCForwardGramianBoundsAt`. -/
theorem hasUCCForwardGramianBoundsAt_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) (σ : ℝ) :
    HasUCCForwardGramianBoundsAt A B J σ ↔
      0 < σ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ t ∈ J,
        β₀ • (1 : Matrix ι ι ℝ) ≤ ctrlForwardGramian A B t (t + σ) ∧
        ctrlForwardGramian A B t (t + σ) ≤ β₁ • (1 : Matrix ι ι ℝ) :=
  Iff.rfl

@[simp, grind =]
theorem hasUCCForwardGramianBoundsAt_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) (σ : ℝ) :
    HasUCCForwardGramianBoundsAt A B J σ ↔
      0 < σ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ t ∈ J,
        β₀ • (1 : Matrix ι ι ℝ) ≤ ctrlForwardGramian A B t (t + σ) ∧
        ctrlForwardGramian A B t (t + σ) ≤ β₁ • (1 : Matrix ι ι ℝ) :=
  Iff.rfl

/-- Uniform complete controllability (UCC) on `J ⊆ ℝ` with fixed window `σ > 0`. -/
def IsUCCOnAt {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) (σ : ℝ) : Prop :=
  0 < σ ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ α₁ : ℝ, 0 < α₁ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ β₁ : ℝ, 0 < β₁ ∧
    ∀ t ∈ J,
      α₀ • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
      ctrlGramian A B t (t + σ) ≤ α₁ • (1 : Matrix ι ι ℝ) ∧
      β₀ • (1 : Matrix ι ι ℝ) ≤ ctrlForwardGramian A B t (t + σ) ∧
      ctrlForwardGramian A B t (t + σ) ≤ β₁ • (1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `IsUCCOnAt`. -/
theorem isUCCOnAt_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) (σ : ℝ) :
    IsUCCOnAt A B J σ ↔
      0 < σ ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ α₁ : ℝ, 0 < α₁ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ β₁ : ℝ, 0 < β₁ ∧
        ∀ t ∈ J,
          α₀ • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
          ctrlGramian A B t (t + σ) ≤ α₁ • (1 : Matrix ι ι ℝ) ∧
          β₀ • (1 : Matrix ι ι ℝ) ≤ ctrlForwardGramian A B t (t + σ) ∧
          ctrlForwardGramian A B t (t + σ) ≤ β₁ • (1 : Matrix ι ι ℝ) :=
  Iff.rfl

@[simp, grind =]
theorem isUCCOnAt_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) (σ : ℝ) :
    IsUCCOnAt A B J σ ↔
      0 < σ ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ α₁ : ℝ, 0 < α₁ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ β₁ : ℝ, 0 < β₁ ∧
        ∀ t ∈ J,
          α₀ • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
          ctrlGramian A B t (t + σ) ≤ α₁ • (1 : Matrix ι ι ℝ) ∧
          β₀ • (1 : Matrix ι ι ℝ) ≤ ctrlForwardGramian A B t (t + σ) ∧
          ctrlForwardGramian A B t (t + σ) ≤ β₁ • (1 : Matrix ι ι ℝ) :=
  Iff.rfl

/-- Equivalence between `IsUCCOnAt` and the conjunction of `W` and `K` uniform bounds. -/
theorem isUCCOnAt_iff_bounds {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) (σ : ℝ) :
    IsUCCOnAt A B J σ ↔ HasUCCGramianBoundsAt A B J σ ∧ HasUCCForwardGramianBoundsAt A B J σ := by
  constructor
  · rintro ⟨hσ, α₀, hα₀, α₁, hα₁, β₀, hβ₀, β₁, hβ₁, h⟩
    exact ⟨⟨hσ, α₀, hα₀, α₁, hα₁, fun t ht ↦ ⟨(h t ht).1, (h t ht).2.1⟩⟩,
      ⟨hσ, β₀, hβ₀, β₁, hβ₁, fun t ht ↦ ⟨(h t ht).2.2.1, (h t ht).2.2.2⟩⟩⟩
  · rintro ⟨⟨hσ, α₀, hα₀, α₁, hα₁, hW⟩, ⟨_, β₀, hβ₀, β₁, hβ₁, hK⟩⟩
    exact ⟨hσ, α₀, hα₀, α₁, hα₁, β₀, hβ₀, β₁, hβ₁,
      fun t ht ↦ ⟨(hW t ht).1, (hW t ht).2, (hK t ht).1, (hK t ht).2⟩⟩

/-- Uniform complete controllability (UCC) on `J ⊆ ℝ`: there exist `σ > 0` and positive constants
`α₀, α₁, β₀, β₁` such that `α₀ I ≤ W(t, t + σ) ≤ α₁ I` and `β₀ I ≤ K(t, t + σ) ≤ β₁ I` for all
`t ∈ J`. -/
def IsUCCOn {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ α₁ : ℝ, 0 < α₁ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧
    ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ t ∈ J,
      α₀ • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
      ctrlGramian A B t (t + σ) ≤ α₁ • (1 : Matrix ι ι ℝ) ∧
      β₀ • (1 : Matrix ι ι ℝ) ≤ ctrlForwardGramian A B t (t + σ) ∧
      ctrlForwardGramian A B t (t + σ) ≤ β₁ • (1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `IsUCCOn`. -/
theorem isUCCOn_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) :
    IsUCCOn A B J ↔
      ∃ σ : ℝ, 0 < σ ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ α₁ : ℝ, 0 < α₁ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧
        ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ t ∈ J,
          α₀ • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
          ctrlGramian A B t (t + σ) ≤ α₁ • (1 : Matrix ι ι ℝ) ∧
          β₀ • (1 : Matrix ι ι ℝ) ≤ ctrlForwardGramian A B t (t + σ) ∧
          ctrlForwardGramian A B t (t + σ) ≤ β₁ • (1 : Matrix ι ι ℝ) :=
  Iff.rfl

@[simp, grind =]
theorem isUCCOn_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) :
    IsUCCOn A B J ↔
      ∃ σ : ℝ, 0 < σ ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ α₁ : ℝ, 0 < α₁ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧
        ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ t ∈ J,
          α₀ • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
          ctrlGramian A B t (t + σ) ≤ α₁ • (1 : Matrix ι ι ℝ) ∧
          β₀ • (1 : Matrix ι ι ℝ) ≤ ctrlForwardGramian A B t (t + σ) ∧
          ctrlForwardGramian A B t (t + σ) ≤ β₁ • (1 : Matrix ι ι ℝ) :=
  Iff.rfl

/-- Characterization of `IsUCCOn` by the existence of a window `σ` satisfying `IsUCCOnAt`. -/
theorem isUCCOn_iff_exists_isUCCOnAt {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) :
    IsUCCOn A B J ↔ ∃ σ, IsUCCOnAt A B J σ :=
  Iff.rfl

/-- Uniform operator-norm bound `‖Φ_A(t, τ)‖ ≤ M` for `t, τ` in a compact interval `[a, b]`. -/
lemma exists_bound_transitionMatrix_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (a b : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Icc a b, ∀ τ ∈ Icc a b, ‖transitionMatrix A t τ‖ ≤ M := by
  rcases lt_or_ge b a with hba | hab
  · exact ⟨1, le_rfl, fun t ht ↦ absurd (ht.1.trans ht.2) (not_le_of_gt hba)⟩
  obtain ⟨K, hK⟩ := hA.exists_bound_Icc a b hab
  let K' : ℝ := max K 0
  have hK' : 0 ≤ K' := le_max_right K 0
  refine ⟨Real.exp (K' * (b - a)), Real.one_le_exp (mul_nonneg hK' (sub_nonneg.mpr hab)),
    fun t ht τ hτ ↦ (norm_transitionMatrix_le_exp_integral hA t τ).trans
      (Real.exp_le_exp.mpr ?_)⟩
  have hmin_max : min t τ ≤ max t τ := min_le_max
  have hae : ∀ᵐ s ∂volume.restrict (Ioc (min t τ) (max t τ)), ‖A s‖ ≤ K' :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans
      (Icc_subset_Icc (le_min ht.1 hτ.1) (max_le ht.2 hτ.2))) le_rfl)
      (hK.mono fun _ hs ↦ hs.trans (le_max_left K 0))
  rw [intervalIntegral.integral_of_le hmin_max]
  calc ∫ s in Ioc (min t τ) (max t τ), ‖A s‖
      ≤ ∫ _ in Ioc (min t τ) (max t τ), K' := MeasureTheory.integral_mono_ae
        ((hA.norm.integrableOn_Icc (min t τ) (max t τ)).mono_set Ioc_subset_Icc_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hae
    _ = (max t τ - min t τ) * K' := by
        simp [MeasureTheory.integral_const, Real.volume_real_Ioc_of_le hmin_max]
    _ ≤ K' * (b - a) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith [le_min ht.1 hτ.1, max_le ht.2 hτ.2]) hK'

/-- Loewner upper bound of a positive-semidefinite matrix by its `L²` operator norm. -/
lemma posSemidef_le_norm_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    M ≤ ‖M‖ • (1 : Matrix ι ι ℝ) := by
  rw [le_smul_one_iff_inner hM.isHermitian]
  intro x
  calc inner ℝ x (M.toEuclideanLin x)
      ≤ ‖x‖ * ‖M.toEuclideanLin x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖M‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec M x) (norm_nonneg x)
    _ = ‖M‖ * ‖x‖ ^ 2 := by ring

/-- Uniform Loewner upper bound on `ctrlGramian A B u v` over `a ≤ u ≤ v ≤ b`. -/
lemma exists_bound_ctrlGramian_Icc {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      ctrlGramian A B u v ≤ C • (1 : Matrix ι ι ℝ) := by
  rcases lt_or_ge b a with hba | hab
  · exact ⟨0, le_rfl, fun u v hu _ _ ↦ absurd (hu.1.trans hu.2) (not_le_of_gt hba)⟩
  obtain ⟨M, hM1, hM⟩ := exists_bound_transitionMatrix_Icc hA a b
  have hpsd_ab := posSemidef_ctrlGramian hA hB hab
  let W₀ := ctrlGramian A B a b
  refine ⟨‖W₀‖ * M ^ 2, mul_nonneg (norm_nonneg _) (sq_nonneg _), fun u v hu hv _ ↦ ?_⟩
  have hle_ab : ctrlGramian A B u v ≤
      transitionMatrix A u a * W₀ * (transitionMatrix A u a)ᵀ := by
    dsimp only [W₀]
    rw [← ctrlGramianAt_self_left A B u v, ← ctrlGramianAt_self_left A B a b,
      ← ctrlGramianAt_congruence hA hB u a a b]
    exact ctrlGramianAt_mono_domain hA hB u hu.1 hv.2
  have hcongr := congruence_sandwich_of_l2_opNorm le_rfl (norm_nonneg W₀) (by linarith)
    hpsd_ab.isHermitian (by simpa using hpsd_ab.nonneg) (posSemidef_le_norm_smul_one hpsd_ab)
    (transitionMatrix_mul_symm hA u a) (hM u hu a ⟨le_rfl, hab⟩) (hM a ⟨le_rfl, hab⟩ u hu)
  exact hle_ab.trans hcongr.2

private lemma ucc_window_transition_bounds {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {J : Set ℝ} {σ α₀ α₁ β₀ β₁ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hβ₀ : 0 < β₀) (hβ₁ : 0 < β₁)
    (hJ : ∀ t ∈ J,
      α₀ • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
      ctrlGramian A B t (t + σ) ≤ α₁ • (1 : Matrix ι ι ℝ) ∧
      β₀ • (1 : Matrix ι ι ℝ) ≤ ctrlForwardGramian A B t (t + σ) ∧
      ctrlForwardGramian A B t (t + σ) ≤ β₁ • (1 : Matrix ι ι ℝ)) :
    (∀ u ∈ J, ‖transitionMatrix A (u + σ) u‖ ≤ Real.sqrt (β₁ / α₀)) ∧
    (∀ u ∈ J, ∀ v ∈ J, u + σ ∈ J → u ≤ v → v ≤ u + σ →
      ‖transitionMatrix A u v‖ ≤ Real.sqrt ((α₁ + (α₁ / β₀) * α₁) / α₀)) := by
  have hfwd : ∀ u ∈ J, ‖transitionMatrix A u (u + σ)‖ ≤ Real.sqrt (α₁ / β₀) := by
    intro u hu
    refine l2_opNorm_le_of_congruence_sandwich hβ₀ hα₁.le (hJ u hu).2.2.1 ?_
    have hcong := ctrlGramian_left_congruence hA B u u (u + σ)
    rw [transitionMatrix_self hA u, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hcong
    rw [← hcong]
    exact (hJ u hu).2.1
  refine ⟨fun u hu ↦ l2_opNorm_le_of_congruence_sandwich hα₀ hβ₁.le (hJ u hu).1
    (by simpa only [← ctrlForwardGramian_def] using (hJ u hu).2.2.2), ?_⟩
  intro u hu v hv huσ huv hvuσ
  have hP_le : ctrlGramianAt A B u v (v + σ) ≤
      ctrlGramian A B u (u + σ) +
        transitionMatrix A u (u + σ) * ctrlGramian A B (u + σ) (u + σ + σ) *
          (transitionMatrix A u (u + σ))ᵀ := by
    rw [← ctrlGramianAt_self_left A B u (u + σ),
      ← ctrlGramianAt_self_left A B (u + σ) (u + σ + σ),
      ← ctrlGramianAt_congruence hA hB u (u + σ) (u + σ) (u + σ + σ),
      ← ctrlGramianAt_add hA hB u u (u + σ) (u + σ + σ)]
    exact ctrlGramianAt_mono_domain hA hB u huv (by linarith)
  have hW2_psd := posSemidef_ctrlGramian hA hB (show u + σ ≤ u + σ + σ by linarith)
  have hterm2 := congruence_sandwich_of_l2_opNorm le_rfl hα₁.le
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖transitionMatrix A (u + σ) u‖))
    hW2_psd.isHermitian (by simpa using hW2_psd.nonneg) (hJ (u + σ) huσ).2.1
    (transitionMatrix_mul_symm hA u (u + σ)) (hfwd u hu) (le_max_right 1 _)
  rw [Real.sq_sqrt (div_nonneg hα₁.le hβ₀.le), mul_comm α₁ (α₁ / β₀)] at hterm2
  have hP_hi : ctrlGramianAt A B u v (v + σ) ≤ (α₁ + (α₁ / β₀) * α₁) • (1 : Matrix ι ι ℝ) := by
    calc ctrlGramianAt A B u v (v + σ)
        ≤ ctrlGramian A B u (u + σ) +
            transitionMatrix A u (u + σ) * ctrlGramian A B (u + σ) (u + σ + σ) *
              (transitionMatrix A u (u + σ))ᵀ := hP_le
      _ ≤ α₁ • (1 : Matrix ι ι ℝ) + ((α₁ / β₀) * α₁) • (1 : Matrix ι ι ℝ) :=
            add_le_add (hJ u hu).2.1 hterm2.2
      _ = (α₁ + (α₁ / β₀) * α₁) • (1 : Matrix ι ι ℝ) := (add_smul _ _ _).symm
  rw [ctrlGramianAt_congruence hA hB u v v (v + σ), ctrlGramianAt_self_left] at hP_hi
  exact l2_opNorm_le_of_congruence_sandwich hα₀ (by positivity) (hJ v hv).1 hP_hi

/-- Proposition 1 (ii): If `(A, B)` is uniformly completely controllable on
`J = univ`, `J = Ici c`, or `J = Iic c`, then `A` satisfies Kalman's condition and uniform
bounded growth on `J`. -/
theorem proposition_1_ucc_kalman {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {J : Set ℝ} (hJ_cases : J = univ ∨ (∃ c, J = Ici c) ∨ (∃ c, J = Iic c))
    (hucc : IsUCCOn A B J) :
    HasKalmanConditionOn A J ∧ HasUBGOn A J := by
  obtain ⟨σ, hσ, α₀, hα₀, α₁, hα₁, β₀, hβ₀, β₁, hβ₁, hJ⟩ := hucc
  have : OrdConnected J := by
    rcases hJ_cases with rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> infer_instance
  obtain ⟨hstep_fwd, hshort⟩ := ucc_window_transition_bounds hA hB hα₀ hα₁ hβ₀ hβ₁ hJ
  let C₁ := Real.sqrt (β₁ / α₀)
  let C₂ := Real.sqrt ((α₁ + (α₁ / β₀) * α₁) / α₀)
  let M_core : ℝ := max 1 (max C₂ (C₂ * C₁))
  have hM_core_ge1 : 1 ≤ M_core := le_max_left _ _
  have hcore : ∀ u v : ℝ, u ∈ J → v ∈ J → u + σ ∈ J → v + σ ∈ J → |u - v| ≤ σ →
      ‖transitionMatrix A u v‖ ≤ M_core := by
    intro u v hu hv huσ hvσ huv
    rcases le_total u v with huv_le | hvu_le
    · have hvuσ : v ≤ u + σ := by rw [abs_of_nonpos (sub_nonpos.mpr huv_le)] at huv; linarith
      exact (hshort u hu v hv huσ huv_le hvuσ).trans
        ((le_max_left C₂ _).trans (le_max_right 1 _))
    · have huvσ : u ≤ v + σ := by rw [abs_of_nonneg (sub_nonneg.mpr hvu_le)] at huv; linarith
      have hvσ_le : v + σ ≤ u + σ := by linarith
      rw [← transitionMatrix_mul hA u (v + σ) v]
      calc ‖transitionMatrix A u (v + σ) * transitionMatrix A (v + σ) v‖
          ≤ ‖transitionMatrix A u (v + σ)‖ * ‖transitionMatrix A (v + σ) v‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ C₂ * C₁ := mul_le_mul (hshort u hu (v + σ) hvσ huσ huvσ hvσ_le)
            (hstep_fwd v hv) (norm_nonneg _) (Real.sqrt_nonneg _)
        _ ≤ M_core := (le_max_right C₂ _).trans (le_max_right 1 _)
  have hubg : HasUBGOn A J := by
    rcases hJ_cases with rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact hasUBGOn_of_short_step hA hσ hM_core_ge1 fun u hu v hv huv ↦
        hcore u v hu hv trivial trivial huv
    · exact hasUBGOn_of_short_step hA hσ hM_core_ge1 fun u hu v hv huv ↦
        hcore u v hu hv (by change c ≤ u + σ; linarith [show c ≤ u from hu])
          (by change c ≤ v + σ; linarith [show c ≤ v from hv]) huv
    · obtain ⟨M_loc, _, hM_loc⟩ := exists_bound_transitionMatrix_Icc hA (c - 2 * σ) c
      refine hasUBGOn_of_short_step hA hσ (le_trans hM_core_ge1 (le_max_left _ M_loc))
        fun u hu v hv huv ↦ ?_
      have hu_le : u ≤ c := hu
      have hv_le : v ≤ c := hv
      rcases le_or_gt (max u v) (c - σ) with hmax | hmax
      · have hu_le' : u + σ ≤ c := by linarith [le_trans (le_max_left u v) hmax]
        have hv_le' : v + σ ≤ c := by linarith [le_trans (le_max_right u v) hmax]
        exact (hcore u v hu hv hu_le' hv_le' huv).trans (le_max_left _ _)
      · have habs := abs_sub_le_iff.mp huv
        have hu_mem : u ∈ Icc (c - 2 * σ) c :=
          ⟨by rcases lt_max_iff.mp hmax with h | h <;> linarith, hu_le⟩
        have hv_mem : v ∈ Icc (c - 2 * σ) c :=
          ⟨by rcases lt_max_iff.mp hmax with h | h <;> linarith, hv_le⟩
        exact (hM_loc u hu_mem v hv_mem).trans (le_max_right _ _)
  exact ⟨hubg.hasKalmanConditionOn, hubg⟩

/-- Uniform transition-matrix norm bound across a fixed forward shift `σ' ≥ 0` on
`univ`, `Ici c`, or `Iic c`. -/
lemma ub_transitionMatrix_shift_on_cases {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A)
    {J : Set ℝ} (hJ_cases : J = univ ∨ (∃ c, J = Ici c) ∨ (∃ c, J = Iic c))
    (hubg : HasUBGOn A J) (σ' : ℝ) (hσ' : 0 ≤ σ') :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ J,
      ‖transitionMatrix A (t + σ') t‖ ≤ M ∧ ‖transitionMatrix A t (t + σ')‖ ≤ M := by
  obtain ⟨K₀, _, a, _, hbound⟩ := hubg
  let M₁ := max 1 (K₀ * Real.exp (a * σ'))
  have hM₁ : 1 ≤ M₁ := le_max_left _ _
  rcases hJ_cases with rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩
  · refine ⟨M₁, hM₁, fun t _ ↦ ?_⟩
    have h1 := hbound (t + σ') trivial t trivial
    have h2 := hbound t trivial (t + σ') trivial
    simp only [add_sub_cancel_left, sub_add_cancel_left, abs_neg, abs_of_nonneg hσ'] at h1 h2
    exact ⟨h1.trans (le_max_right _ _), h2.trans (le_max_right _ _)⟩
  · refine ⟨M₁, hM₁, fun t ht ↦ ?_⟩
    have htσ : t + σ' ∈ Ici c := by change c ≤ t + σ'; linarith [show c ≤ t from ht]
    have h1 := hbound (t + σ') htσ t ht
    have h2 := hbound t ht (t + σ') htσ
    simp only [add_sub_cancel_left, sub_add_cancel_left, abs_neg, abs_of_nonneg hσ'] at h1 h2
    exact ⟨h1.trans (le_max_right _ _), h2.trans (le_max_right _ _)⟩
  · obtain ⟨M_loc, _, hM_loc⟩ := exists_bound_transitionMatrix_Icc hA (c - σ') (c + σ')
    refine ⟨max M₁ M_loc, hM₁.trans (le_max_left _ _), fun t ht ↦ ?_⟩
    have ht_le : t ≤ c := ht
    rcases le_or_gt (t + σ') c with htσ | htσ
    · have h1 := hbound (t + σ') htσ t ht
      have h2 := hbound t ht (t + σ') htσ
      simp only [add_sub_cancel_left, sub_add_cancel_left, abs_neg, abs_of_nonneg hσ'] at h1 h2
      exact ⟨h1.trans ((le_max_right _ _).trans (le_max_left _ _)),
        h2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
    · have ht_mem : t ∈ Icc (c - σ') (c + σ') := ⟨by linarith, by linarith⟩
      have htσ_mem : t + σ' ∈ Icc (c - σ') (c + σ') := ⟨by linarith, by linarith⟩
      exact ⟨(hM_loc (t + σ') htσ_mem t ht_mem).trans (le_max_right _ _),
        (hM_loc t ht_mem (t + σ') htσ_mem).trans (le_max_right _ _)⟩

/-- Proposition 1 (i): If `(A, B)` is uniformly completely controllable on
`J = univ`, `J = Ici c`, or `J = Iic c` with window `σ`, then it also satisfies the UCC
inequalities for any larger window `σ' ≥ σ`. -/
theorem proposition_1_ucc_mono_sigma {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {J : Set ℝ} (hJ_cases : J = univ ∨ (∃ c, J = Ici c) ∨ (∃ c, J = Iic c))
    {σ σ' : ℝ} (hucc : IsUCCOnAt A B J σ) (hσσ' : σ ≤ σ') :
    IsUCCOnAt A B J σ' := by
  obtain ⟨hσ, α₀, hα₀, α₁, hα₁, β₀, hβ₀, β₁, hβ₁, hJ⟩ := hucc
  have hσ' : 0 < σ' := lt_of_lt_of_le hσ hσσ'
  have hubg : HasUBGOn A J :=
    (proposition_1_ucc_kalman hA hB hJ_cases ⟨σ, hσ, α₀, hα₀, α₁, hα₁, β₀, hβ₀, β₁, hβ₁, hJ⟩).2
  obtain ⟨K₀, hK₀, a, ha, hbound⟩ := hubg
  let K : ℕ := Nat.ceil (σ' / σ) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hσ'_le : σ' ≤ (K : ℝ) * σ :=
    (div_le_iff₀ hσ).mp ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  have hsum_step : ∀ u : ℝ, (∀ j : ℕ, j < K → u + (j : ℝ) * σ ∈ J) →
      ctrlGramian A B u (u + (K : ℝ) * σ) ≤
        ((K : ℝ) * (α₁ * (K₀ * Real.exp (a * ((K : ℝ) * σ))) ^ 2)) • (1 : Matrix ι ι ℝ) := by
    intro u hu_shift
    have hK_chain : ∀ m : ℕ, m ≤ K →
        ctrlGramian A B u (u + (m : ℝ) * σ) ≤
          ((m : ℝ) * (α₁ * (K₀ * Real.exp (a * ((K : ℝ) * σ))) ^ 2)) • (1 : Matrix ι ι ℝ) := by
      intro m hm
      induction m with
      | zero =>
        simp [ctrlGramian_def]
      | succ m ih =>
        have hm_lt : m < K := hm
        have hum_mem : u + (m : ℝ) * σ ∈ J := hu_shift m hm_lt
        have heq_add : ctrlGramian A B u (u + ((m + 1 : ℕ) : ℝ) * σ) =
            ctrlGramian A B u (u + (m : ℝ) * σ) +
              transitionMatrix A u (u + (m : ℝ) * σ) *
                ctrlGramian A B (u + (m : ℝ) * σ) (u + (m : ℝ) * σ + σ) *
                (transitionMatrix A u (u + (m : ℝ) * σ))ᵀ := by
          have hadd_eq : u + ((m + 1 : ℕ) : ℝ) * σ = u + (m : ℝ) * σ + σ := by push_cast; ring
          rw [hadd_eq, ← ctrlGramianAt_self_left,
            ← ctrlGramianAt_self_left A B (u + (m : ℝ) * σ),
            ← ctrlGramianAt_congruence hA hB u (u + (m : ℝ) * σ)]
          exact ctrlGramianAt_add hA hB u u (u + (m : ℝ) * σ) (u + (m : ℝ) * σ + σ)
        have hΦ_norm : ‖transitionMatrix A u (u + (m : ℝ) * σ)‖ ≤
            K₀ * Real.exp (a * ((K : ℝ) * σ)) := by
          have hbd := hbound u (by simpa using hu_shift 0 hK_pos) (u + (m : ℝ) * σ) hum_mem
          have habs : |u - (u + (m : ℝ) * σ)| = (m : ℝ) * σ := by
            rw [show u - (u + (m : ℝ) * σ) = -((m : ℝ) * σ) by ring, abs_neg,
              abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hσ.le)]
          rw [habs] at hbd
          exact hbd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr hm_lt.le) hσ.le) ha.le)) hK₀.le)
        have hW_psd := posSemidef_ctrlGramian hA hB
          (show u + (m : ℝ) * σ ≤ u + (m : ℝ) * σ + σ by linarith)
        have hcongr := congruence_sandwich_of_l2_opNorm le_rfl hα₁.le
          (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖transitionMatrix A (u + (m : ℝ) * σ) u‖))
          hW_psd.isHermitian (by simpa using hW_psd.nonneg) (hJ _ hum_mem).2.1
          (transitionMatrix_mul_symm hA u (u + (m : ℝ) * σ)) hΦ_norm (le_max_right 1 _)
        rw [heq_add]
        calc ctrlGramian A B u (u + (m : ℝ) * σ) +
              transitionMatrix A u (u + (m : ℝ) * σ) *
                ctrlGramian A B (u + (m : ℝ) * σ) (u + (m : ℝ) * σ + σ) *
                (transitionMatrix A u (u + (m : ℝ) * σ))ᵀ
            ≤ ((m : ℝ) * (α₁ * (K₀ * Real.exp (a * ((K : ℝ) * σ))) ^ 2)) •
                (1 : Matrix ι ι ℝ) +
                (α₁ * (K₀ * Real.exp (a * ((K : ℝ) * σ))) ^ 2) • (1 : Matrix ι ι ℝ) :=
              add_le_add (ih (Nat.le_of_succ_le hm)) hcongr.2
          _ = (((m + 1 : ℕ) : ℝ) * (α₁ * (K₀ * Real.exp (a * ((K : ℝ) * σ))) ^ 2)) •
                (1 : Matrix ι ι ℝ) := by rw [← add_smul]; congr 1; push_cast; ring
    exact hK_chain K le_rfl
  let C_sum := (K : ℝ) * (α₁ * (K₀ * Real.exp (a * ((K : ℝ) * σ))) ^ 2)
  have hC_sum_pos : 0 < C_sum := by positivity
  have hW_bounds : ∃ α₁' : ℝ, 0 < α₁' ∧ ∀ t ∈ J,
      α₀ • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ') ∧
      ctrlGramian A B t (t + σ') ≤ α₁' • (1 : Matrix ι ι ℝ) := by
    rcases hJ_cases with rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩
    · refine ⟨C_sum, hC_sum_pos, fun t _ ↦
        ⟨(hJ t trivial).1.trans (ctrlGramian_mono_right hA hB (by linarith)),
         (ctrlGramian_mono_right hA hB (by linarith)).trans
           (hsum_step t fun _ _ ↦ trivial)⟩⟩
    · refine ⟨C_sum, hC_sum_pos, fun t ht ↦
        ⟨(hJ t ht).1.trans (ctrlGramian_mono_right hA hB (by linarith)),
         (ctrlGramian_mono_right hA hB (by linarith)).trans
           (hsum_step t fun j _ ↦ by
             change c ≤ t + (j : ℝ) * σ
             linarith [show c ≤ t from ht, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hσ.le])⟩⟩
    · obtain ⟨C_loc, _, hC_loc⟩ := exists_bound_ctrlGramian_Icc hA hB (c - (K : ℝ) * σ) (c + σ')
      refine ⟨max C_sum (C_loc + 1), lt_of_lt_of_le hC_sum_pos (le_max_left _ _), fun t ht ↦ ?_⟩
      refine ⟨(hJ t ht).1.trans (ctrlGramian_mono_right hA hB (by linarith)), ?_⟩
      have ht_le : t ≤ c := ht
      rcases le_or_gt t (c - (K : ℝ) * σ) with ht_lo | ht_gt
      · refine (ctrlGramian_mono_right hA hB (by linarith)).trans
          ((hsum_step t fun j hj ↦ ?_).trans (smul_le_smul_of_nonneg_right
            (le_max_left _ _) (Matrix.PosSemidef.one.nonneg)))
        have hj_le := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hσ.le
        change t + (j : ℝ) * σ ≤ c; linarith
      · exact (hC_loc t (t + σ') ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ (by linarith)).trans
          (smul_le_smul_of_nonneg_right ((by linarith : C_loc ≤ C_loc + 1).trans
            (le_max_right _ _)) (Matrix.PosSemidef.one.nonneg))
  obtain ⟨α₁', hα₁', hW_bounds⟩ := hW_bounds
  obtain ⟨M_shift, _, hM_shift⟩ :=
    ub_transitionMatrix_shift_on_cases hA hJ_cases ⟨K₀, hK₀, a, ha, hbound⟩ σ' hσ'.le
  refine ⟨hσ', α₀, hα₀, α₁', hα₁', α₀ / M_shift ^ 2, div_pos hα₀ (sq_pos_of_pos (by linarith)),
    α₁' * M_shift ^ 2, mul_pos hα₁' (sq_pos_of_pos (by linarith)), fun t ht ↦ ?_⟩
  have hW_psd := posSemidef_ctrlGramian hA hB (show t ≤ t + σ' by linarith)
  have hcongr := congruence_sandwich_of_l2_opNorm hα₀.le hα₁'.le (by linarith)
    hW_psd.isHermitian (hW_bounds t ht).1 (hW_bounds t ht).2
    (transitionMatrix_mul_symm hA (t + σ') t) (hM_shift t ht).1 (hM_shift t ht).2
  rw [ctrlForwardGramian_def]
  exact ⟨(hW_bounds t ht).1, (hW_bounds t ht).2, hcongr.1, hcongr.2⟩

/-- Proposition 2: On `J = univ`, `J = Ici c`, or `J = Iic c` and for any fixed
window `σ > 0`, any two of the uniform controllability `W` bound, the uniform controllability `K`
bound, and Kalman's bounded-growth condition imply the third. -/
theorem proposition_2_ucc_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {J : Set ℝ} (hJ_cases : J = univ ∨ (∃ c, J = Ici c) ∨ (∃ c, J = Iic c)) (σ : ℝ) :
    ((HasUCCGramianBoundsAt A B J σ ∧ HasUCCForwardGramianBoundsAt A B J σ →
        HasKalmanConditionOn A J) ∧
      (HasUCCGramianBoundsAt A B J σ ∧ HasKalmanConditionOn A J →
        HasUCCForwardGramianBoundsAt A B J σ) ∧
      (HasUCCForwardGramianBoundsAt A B J σ ∧ HasKalmanConditionOn A J →
        HasUCCGramianBoundsAt A B J σ)) := by
  have : OrdConnected J := by
    rcases hJ_cases with rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> infer_instance
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hW, hK⟩
    exact (proposition_1_ucc_kalman hA hB hJ_cases
      ⟨σ, (isUCCOnAt_iff_bounds A B J σ).mpr ⟨hW, hK⟩⟩).1
  · rintro ⟨⟨hσ, α₀, hα₀, α₁, hα₁, hW⟩, hkal⟩
    obtain ⟨M, _, hM⟩ := ub_transitionMatrix_shift_on_cases hA hJ_cases (hkal.hasUBGOn hA) σ hσ.le
    refine ⟨hσ, α₀ / M ^ 2, div_pos hα₀ (sq_pos_of_pos (by linarith)),
      α₁ * M ^ 2, mul_pos hα₁ (sq_pos_of_pos (by linarith)), fun t ht ↦ ?_⟩
    have hW_psd := posSemidef_ctrlGramian hA hB (show t ≤ t + σ by linarith)
    have hcongr := congruence_sandwich_of_l2_opNorm hα₀.le hα₁.le (by linarith)
      hW_psd.isHermitian (hW t ht).1 (hW t ht).2
      (transitionMatrix_mul_symm hA (t + σ) t) (hM t ht).1 (hM t ht).2
    simpa only [ctrlForwardGramian_def] using hcongr
  · rintro ⟨⟨hσ, β₀, hβ₀, β₁, hβ₁, hK⟩, hkal⟩
    obtain ⟨M, _, hM⟩ := ub_transitionMatrix_shift_on_cases hA hJ_cases (hkal.hasUBGOn hA) σ hσ.le
    refine ⟨hσ, β₀ / M ^ 2, div_pos hβ₀ (sq_pos_of_pos (by linarith)),
      β₁ * M ^ 2, mul_pos hβ₁ (sq_pos_of_pos (by linarith)), fun t ht ↦ ?_⟩
    have hK_psd := posSemidef_ctrlForwardGramian hA hB (show t ≤ t + σ by linarith)
    have hcongr := congruence_sandwich_of_l2_opNorm hβ₀.le hβ₁.le (by linarith)
      hK_psd.isHermitian (hK t ht).1 (hK t ht).2
      (transitionMatrix_mul_symm hA t (t + σ)) (hM t ht).2 (hM t ht).1
    have hW_eq : ctrlGramian A B t (t + σ) =
        transitionMatrix A t (t + σ) * ctrlForwardGramian A B t (t + σ) *
          (transitionMatrix A t (t + σ))ᵀ := by
      have hcong := ctrlGramian_left_congruence hA B t t (t + σ)
      rw [transitionMatrix_self hA t, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hcong
      exact hcong
    rwa [hW_eq]

end UniformControl

end Papers.arxiv_2508_09918

