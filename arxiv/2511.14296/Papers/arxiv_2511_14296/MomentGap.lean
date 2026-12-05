module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Roman Firt, Kristel
   Michielsen, "Empirical Quantum Advantage in Constrained Optimization from Encoded Unitary
   Designs", arXiv:2511.14296 (v1), https://arxiv.org/abs/2511.14296. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.UnitaryDesign.OverlapAnticoncentration
public import Papers.arxiv_2511_14296.Kernel

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Moment-Operator Spectral Gap and Exponential Convergence to Unitary 2-Designs

This module formalizes the iterated random-circuit convolution measure, Hilbert–Schmidt
(Frobenius) geometry of two-copy operators, the second-moment superoperator and its Haar
fixed-point projection, exponential convergence from a strictly positive moment-operator gap
$\Delta_2 = 1 - \lambda_* > 0$, compactness and strict-convexity gap criteria, and telescoping
perturbation bounds under approximate per-layer twirls from Appendix `\ref{subsec:moment-gap}`
(`app_ceqaoa.tex:378–425`) of `arXiv:2511.14296v1` under standard Lean axioms.

## Main declarations

- **Iterated circuit convolution**: `iteratedCircuitMeasure`,
  `isProbabilityMeasure_iteratedCircuitMeasure`, `measureTensorTwirl_iteratedCircuitMeasure_succ`,
  `measureTensorTwirl_iteratedCircuitMeasure_iterate`, `norm_measureTensorTwirl_le`.
- **Frobenius / Hilbert–Schmidt norm & operator-norm equivalence**: `frobeniusNorm`,
  `frobeniusNorm_sq_eq_re_trace`, `frobeniusNorm_eq_sqrt_re_trace`,
  `frobeniusNorm_unitary_mul_left`, `frobeniusNorm_unitary_mul_right`,
  `frobeniusNorm_unitary_conj`, `l2_opNorm_le_frobeniusNorm`,
  `frobeniusNorm_le_sqrt_card_mul_l2_opNorm`, `frobeniusNorm_twoCopy_le_card_mul_l2_opNorm`.
- **Haar fixed-point projection & moment-operator gap**:
  `measureTensorTwirl_haarTensorTwirl`, `haarTensorTwirl_idem`,
  `haarTensorTwirl_measureTensorTwirl`, `frobeniusNorm_sq_eq_haarTensorTwirl_add_sub`,
  `secondMomentContraction`, `momentOperatorGap`,
  `frobeniusNorm_measureTensorTwirl_iterated_sub_le`,
  `isApproxUnitaryDesign_iteratedCircuitMeasure_of_gap`,
  `isApproxUnitaryDesign_iteratedCircuitMeasure_of_log_depth`.
- **Strict contraction criterion & perturbation**:
  `eq_integral_ae_of_frobeniusNorm_integral_eq_one`,
  `momentOperatorGap_pos_of_strict_contraction`,
  `norm_measureTensorTwirl_iteratedCircuitMeasure_sub_le`,
  `isApproxUnitaryDesign_iteratedCircuitMeasure_of_two_step_gap`.

## Source correspondence
- `app_ceqaoa.tex` lines 378–425.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2511_14296

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixGroups

/-! ### 1. Iterated random-circuit convolution law -/

section IteratedCircuit

private def mulLeftRightCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ A * X * B
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    (‖A‖ * ‖B‖) fun X ↦ by
      change ‖A * X * B‖ ≤ (‖A‖ * ‖B‖) * ‖X‖
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      exact (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
        (norm_nonneg _)).trans_eq (by ring)

private lemma mul_integral_mul {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    {μ : Measure α} {f : α → Matrix ι ι ℂ} (hf : Integrable f μ) (A B : Matrix ι ι ℂ) :
    A * (∫ x, f x ∂μ) * B = ∫ x, A * f x * B ∂μ :=
  ((mulLeftRightCLM A B).integral_comp_comm hf).symm

private lemma conjTranspose_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
    ← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp hU

private lemma l2_opNorm_unitary_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hU]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

private lemma piKronecker_unitary_mem {d : Type*} [Fintype d] [DecidableEq d] (k : ℕ)
    (U : Matrix.unitaryGroup d ℂ) :
    Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) ∈
      Matrix.unitaryGroup (Fin k → d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
  have hU : (U : Matrix d d ℂ) * (U : Matrix d d ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.mul_star_self_of_mem U.2
  simp [hU]

private lemma real_smul_matrix_eq {ι : Type*} (r : ℝ) (O : Matrix ι ι ℂ) :
    r • O = (r : ℂ) • O := by
  ext i j; simp [Complex.real_smul]

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Distribution of the depth-$L$ product $U_L \cdots U_1$ of i.i.d. random unitaries drawn from
$\mu$ on `Matrix.unitaryGroup d ℂ` (`main-ce-qaoa.tex:1579`, `app_ceqaoa.tex:381`). -/
def iteratedCircuitMeasure (μ : Measure (Matrix.unitaryGroup d ℂ)) :
    ℕ → Measure (Matrix.unitaryGroup d ℂ)
  | 0 => Measure.dirac 1
  | L + 1 => (μ.prod (iteratedCircuitMeasure μ L)).map (fun p ↦ p.1 * p.2)

/-- Depth-$0$ iterated circuit measure is the point mass at the identity unitary. -/
@[simp] theorem iteratedCircuitMeasure_zero (μ : Measure (Matrix.unitaryGroup d ℂ)) :
    iteratedCircuitMeasure μ 0 = Measure.dirac 1 := rfl

/-- Depth-$(L + 1)$ iterated circuit measure is the multiplicative convolution of $\mu$ with the
depth-$L$ measure. -/
theorem iteratedCircuitMeasure_succ (μ : Measure (Matrix.unitaryGroup d ℂ)) (L : ℕ) :
    iteratedCircuitMeasure μ (L + 1) =
      (μ.prod (iteratedCircuitMeasure μ L)).map (fun p ↦ p.1 * p.2) := rfl

/-- If $\mu$ is a probability measure on `Matrix.unitaryGroup d ℂ`, then every depth-$L$ iterated
circuit distribution `iteratedCircuitMeasure μ L` is a probability measure. -/
instance isProbabilityMeasure_iteratedCircuitMeasure
    (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ] (L : ℕ) :
    IsProbabilityMeasure (iteratedCircuitMeasure μ L) := by
  induction L with
  | zero => rw [iteratedCircuitMeasure_zero]; infer_instance
  | succ L _ =>
    rw [iteratedCircuitMeasure_succ]
    exact (Measure.isProbabilityMeasure_map_iff continuous_mul.measurable.aemeasurable).mpr
      inferInstance

/-- Tensor twirl against `Measure.dirac 1` is the identity superoperator. -/
@[simp] theorem measureTensorTwirl_dirac_one (k : ℕ) (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    Matrix.measureTensorTwirl (Measure.dirac (1 : Matrix.unitaryGroup d ℂ)) k O = O := by
  rw [Matrix.measureTensorTwirl_def, integral_dirac]; simp

/-- Depth-$0$ tensor twirl is the identity superoperator. -/
theorem measureTensorTwirl_iteratedCircuitMeasure_zero
    (μ : Measure (Matrix.unitaryGroup d ℂ)) (k : ℕ) (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    Matrix.measureTensorTwirl (iteratedCircuitMeasure μ 0) k O = O :=
  measureTensorTwirl_dirac_one k O

/-- Linearity of `Matrix.measureTensorTwirl` in the observable: addition. -/
theorem measureTensorTwirl_add (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure μ]
    (k : ℕ) (O₁ O₂ : Matrix (Fin k → d) (Fin k → d) ℂ) :
    Matrix.measureTensorTwirl μ k (O₁ + O₂) =
      Matrix.measureTensorTwirl μ k O₁ + Matrix.measureTensorTwirl μ k O₂ := by
  rw [Matrix.measureTensorTwirl_def, Matrix.measureTensorTwirl_def, Matrix.measureTensorTwirl_def,
    ← integral_add (Matrix.integrable_unitaryGroup_piKronecker_conj_measure μ k O₁)
      (Matrix.integrable_unitaryGroup_piKronecker_conj_measure μ k O₂)]
  congr 1; funext U; simp [Matrix.mul_add, Matrix.add_mul]

/-- Linearity of `Matrix.measureTensorTwirl` in the observable: subtraction. -/
theorem measureTensorTwirl_sub (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure μ]
    (k : ℕ) (O₁ O₂ : Matrix (Fin k → d) (Fin k → d) ℂ) :
    Matrix.measureTensorTwirl μ k (O₁ - O₂) =
      Matrix.measureTensorTwirl μ k O₁ - Matrix.measureTensorTwirl μ k O₂ := by
  rw [Matrix.measureTensorTwirl_def, Matrix.measureTensorTwirl_def, Matrix.measureTensorTwirl_def,
    ← integral_sub (Matrix.integrable_unitaryGroup_piKronecker_conj_measure μ k O₁)
      (Matrix.integrable_unitaryGroup_piKronecker_conj_measure μ k O₂)]
  congr 1; funext U; simp [Matrix.mul_sub, Matrix.sub_mul]

/-- Linearity of `Matrix.measureTensorTwirl` in the observable: complex scalar multiplication. -/
theorem measureTensorTwirl_smul (μ : Measure (Matrix.unitaryGroup d ℂ))
    (k : ℕ) (c : ℂ) (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    Matrix.measureTensorTwirl μ k (c • O) = c • Matrix.measureTensorTwirl μ k O := by
  rw [Matrix.measureTensorTwirl_def, Matrix.measureTensorTwirl_def, ← integral_smul]
  congr 1; funext U; simp

@[simp] theorem measureTensorTwirl_zero (μ : Measure (Matrix.unitaryGroup d ℂ))
    (k : ℕ) : Matrix.measureTensorTwirl μ k (0 : Matrix (Fin k → d) (Fin k → d) ℂ) = 0 := by
  rw [Matrix.measureTensorTwirl_def]; simp

/-- Non-expansiveness of `Matrix.measureTensorTwirl` in Euclidean operator norm under any
probability measure. -/
theorem norm_measureTensorTwirl_le (μ : Measure (Matrix.unitaryGroup d ℂ))
    [IsProbabilityMeasure μ] (k : ℕ) (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    ‖Matrix.measureTensorTwirl μ k O‖ ≤ ‖O‖ := by
  rw [Matrix.measureTensorTwirl_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : ∀ U : Matrix.unitaryGroup d ℂ,
      ‖Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
        (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ‖ ≤ ‖O‖ := fun U ↦ by
    set V := Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ))
    have hV : ‖V‖ ≤ 1 := l2_opNorm_unitary_le_one (piKronecker_unitary_mem k U)
    have hVh : ‖Vᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
    calc ‖V * O * Vᴴ‖
        ≤ ‖V‖ * ‖O‖ * ‖Vᴴ‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * ‖O‖ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hV (norm_nonneg O)) hVh
            (norm_nonneg _) (by positivity)
      _ = ‖O‖ := by ring
  calc (∫ U, ‖Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
          (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ‖ ∂μ)
      ≤ ∫ _U, ‖O‖ ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hle)
    _ = ‖O‖ := by simp

/-- Semigroup composition of $k$-fold tensor twirling under circuit convolution: one additional
i.i.d. layer applies `Matrix.measureTensorTwirl μ k` to the depth-$L$ twirl. -/
theorem measureTensorTwirl_iteratedCircuitMeasure_succ
    (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ] (L k : ℕ)
    (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    Matrix.measureTensorTwirl (iteratedCircuitMeasure μ (L + 1)) k O =
      Matrix.measureTensorTwirl μ k
        (Matrix.measureTensorTwirl (iteratedCircuitMeasure μ L) k O) := by
  let ν := iteratedCircuitMeasure μ L
  let φ : Matrix.unitaryGroup d ℂ → Matrix (Fin k → d) (Fin k → d) ℂ :=
    fun U ↦ Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ))
  have hφ_mul : ∀ U V : Matrix.unitaryGroup d ℂ, φ (U * V) = φ U * φ V := fun U V ↦ by
    simp [φ, Matrix.piKronecker_mul]
  let g : Matrix.unitaryGroup d ℂ → Matrix (Fin k → d) (Fin k → d) ℂ :=
    fun W ↦ φ W * O * (φ W)ᴴ
  have hg_cont : Continuous g := Matrix.continuous_unitaryGroup_piKronecker_conj k O
  rw [iteratedCircuitMeasure_succ, Matrix.measureTensorTwirl_def,
    integral_map continuous_mul.measurable.aemeasurable hg_cont.aestronglyMeasurable]
  have hprod_int : Integrable (fun p : Matrix.unitaryGroup d ℂ × Matrix.unitaryGroup d ℂ ↦
      g (p.1 * p.2)) (μ.prod ν) :=
    (hg_cont.comp continuous_mul).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hprod_int, Matrix.measureTensorTwirl_def, Matrix.measureTensorTwirl_def]
  congr 1; funext U
  rw [mul_integral_mul (Matrix.integrable_unitaryGroup_piKronecker_conj_measure ν k O)
    (φ U) (φ U)ᴴ]
  congr 1; funext V
  change φ (U * V) * O * (φ (U * V))ᴴ = φ U * (φ V * O * (φ V)ᴴ) * (φ U)ᴴ
  rw [hφ_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The depth-$L$ tensor twirl equals the $L$-fold iterate `(Matrix.measureTensorTwirl μ k)^[L]`. -/
theorem measureTensorTwirl_iteratedCircuitMeasure_iterate
    (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ] (L k : ℕ)
    (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    Matrix.measureTensorTwirl (iteratedCircuitMeasure μ L) k O =
      (Matrix.measureTensorTwirl μ k)^[L] O := by
  induction L generalizing O with
  | zero => exact measureTensorTwirl_iteratedCircuitMeasure_zero μ k O
  | succ L ih =>
    rw [Function.iterate_succ_apply', measureTensorTwirl_iteratedCircuitMeasure_succ, ih]

end IteratedCircuit

/-! ### 2. Frobenius / Hilbert–Schmidt geometry and operator-norm bounds -/

section FrobeniusGeometry

private def matToEuclid {ι : Type*} :
    Matrix ι ι ℂ →ₗ[ℂ] EuclideanSpace ℂ (ι × ι) where
  toFun A := WithLp.toLp 2 (fun p : ι × ι ↦ A p.1 p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def euclidToMat {ι : Type*} :
    EuclideanSpace ℂ (ι × ι) →ₗ[ℂ] Matrix ι ι ℂ where
  toFun v := Matrix.of fun i j ↦ v.ofLp (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma euclidToMat_matToEuclid {ι : Type*} (A : Matrix ι ι ℂ) :
    euclidToMat (matToEuclid A) = A := by ext i j; rfl

private lemma matToEuclid_euclidToMat {ι : Type*}
    (v : EuclideanSpace ℂ (ι × ι)) : matToEuclid (euclidToMat v) = v := by ext p; rfl

private lemma continuous_matToEuclid {ι : Type*} :
    Continuous (matToEuclid (ι := ι)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ ?_)
  exact (continuous_apply p.2).comp (continuous_apply p.1)

private lemma continuous_euclidToMat {ι : Type*} :
    Continuous (euclidToMat (ι := ι)) := by
  refine continuous_matrix fun i j ↦ ?_
  exact (continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _)

private def matToEuclidCLM {ι : Type*} [Fintype ι] :
    Matrix ι ι ℂ →L[ℝ] EuclideanSpace ℂ (ι × ι) :=
  (matToEuclid (ι := ι).restrictScalars ℝ).toContinuousLinearMap

private lemma inner_matToEuclid {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    ⟪matToEuclid A, matToEuclid B⟫_ℂ = (Aᴴ * B).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change B j i * star (A j i) = star (A j i) * B j i
  exact mul_comm _ _

/-- Hilbert–Schmidt / Frobenius norm $\|A\|_F = \sqrt{\sum_{i, j} \|A_{ij}\|^2}$ of a complex
square matrix, kept distinct from `Matrix.Norms.L2Operator` so both norms coexist cleanly. -/
def frobeniusNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2)

theorem frobeniusNorm_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobeniusNorm A = Real.sqrt (∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2) := rfl

private lemma norm_matToEuclid {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    ‖matToEuclid A‖ = frobeniusNorm A := by
  have hsq : ‖matToEuclid A‖ ^ 2 = frobeniusNorm A ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, frobeniusNorm_def,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq

@[simp] theorem frobeniusNorm_zero {ι : Type*} [Fintype ι] :
    frobeniusNorm (0 : Matrix ι ι ℂ) = 0 := by
  rw [← norm_matToEuclid, map_zero, norm_zero]

theorem frobeniusNorm_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    0 ≤ frobeniusNorm A := Real.sqrt_nonneg _

@[simp] theorem frobeniusNorm_eq_zero_iff {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} :
    frobeniusNorm A = 0 ↔ A = 0 := by
  rw [← norm_matToEuclid, norm_eq_zero]
  exact ⟨fun h ↦ by rw [← euclidToMat_matToEuclid A, h, map_zero],
    fun h ↦ by rw [h, map_zero]⟩

theorem frobeniusNorm_pos_iff {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} :
    0 < frobeniusNorm A ↔ A ≠ 0 :=
  ⟨fun h h0 ↦ by simp [h0] at h,
    fun h ↦ lt_of_le_of_ne (frobeniusNorm_nonneg A) (Ne.symm (mt frobeniusNorm_eq_zero_iff.mp h))⟩

@[simp] theorem frobeniusNorm_neg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobeniusNorm (-A) = frobeniusNorm A := by
  rw [← norm_matToEuclid, map_neg, norm_neg, norm_matToEuclid]

theorem frobeniusNorm_smul {ι : Type*} [Fintype ι] (c : ℂ) (A : Matrix ι ι ℂ) :
    frobeniusNorm (c • A) = ‖c‖ * frobeniusNorm A := by
  rw [← norm_matToEuclid, map_smul, norm_smul, norm_matToEuclid]

theorem frobeniusNorm_add_le {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  rw [← norm_matToEuclid, ← norm_matToEuclid, ← norm_matToEuclid, map_add]
  exact norm_add_le _ _

theorem frobeniusNorm_sub_le {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    frobeniusNorm (A - B) ≤ frobeniusNorm A + frobeniusNorm B := by
  rw [← norm_matToEuclid, ← norm_matToEuclid, ← norm_matToEuclid, map_sub]
  exact norm_sub_le _ _

/-- Squared Frobenius norm equals $\sum_{i, j} \|A_{ij}\|^2$. -/
theorem frobeniusNorm_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobeniusNorm A ^ 2 = ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Squared Frobenius norm equals $\mathrm{Re}\,\mathrm{Tr}(A^\dagger A)$. -/
theorem frobeniusNorm_sq_eq_re_trace {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobeniusNorm A ^ 2 = ((Aᴴ * A).trace).re := by
  rw [← norm_matToEuclid, norm_sq_eq_re_inner (𝕜 := ℂ), inner_matToEuclid]
  rfl

/-- Explicit trace formula `frobeniusNorm A = √(Re Tr(Aᴴ * A))`. -/
theorem frobeniusNorm_eq_sqrt_re_trace {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobeniusNorm A = Real.sqrt ((Aᴴ * A).trace).re := by
  rw [← frobeniusNorm_sq_eq_re_trace, Real.sqrt_sq (frobeniusNorm_nonneg A)]

@[simp] theorem frobeniusNorm_conjTranspose {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobeniusNorm Aᴴ = frobeniusNorm A := by
  refine (sq_eq_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
  rw [frobeniusNorm_sq, frobeniusNorm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.conjTranspose_apply]

theorem continuous_frobeniusNorm {ι : Type*} [Fintype ι] :
    Continuous (frobeniusNorm (ι := ι)) := by
  have heq : frobeniusNorm (ι := ι) = fun A ↦ ‖matToEuclid A‖ :=
    funext fun A ↦ (norm_matToEuclid A).symm
  rw [heq]
  exact continuous_norm.comp continuous_matToEuclid

/-- Left unitary invariance of `frobeniusNorm`. -/
theorem frobeniusNorm_unitary_mul_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    frobeniusNorm (U * A) = frobeniusNorm A := by
  have hUU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mul_self_of_mem hU
  refine (sq_eq_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
  rw [frobeniusNorm_sq_eq_re_trace, frobeniusNorm_sq_eq_re_trace, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hUU, Matrix.one_mul]

/-- Right unitary invariance of `frobeniusNorm`. -/
theorem frobeniusNorm_unitary_mul_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {V : Matrix ι ι ℂ} (hV : V ∈ Matrix.unitaryGroup ι ℂ) :
    frobeniusNorm (A * V) = frobeniusNorm A := by
  rw [← frobeniusNorm_conjTranspose (A * V), Matrix.conjTranspose_mul,
    frobeniusNorm_unitary_mul_left (conjTranspose_mem_unitaryGroup hV), frobeniusNorm_conjTranspose]

/-- Two-sided unitary invariance of `frobeniusNorm`: $\|U A V\|_F = \|A\|_F$. -/
theorem frobeniusNorm_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U V : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hV : V ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    frobeniusNorm (U * A * V) = frobeniusNorm A := by
  rw [frobeniusNorm_unitary_mul_right _ hV, frobeniusNorm_unitary_mul_left hU]

/-- Spectral-norm bound $\|A\|_{\mathrm{op}} \le \|A\|_F$. -/
theorem l2_opNorm_le_frobeniusNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ‖A‖ ≤ frobeniusNorm A := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobeniusNorm_nonneg A) fun v ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A v‖ ^ 2 ≤
      (frobeniusNorm A * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, frobeniusNorm_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let row_i : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun j ↦ star (A i j))
    have hinner : (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A v).ofLp i = ⟪row_i, v⟫_ℂ := by
      rw [PiLp.inner_apply]
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change A i j * v.ofLp j = v.ofLp j * star (star (A i j))
      rw [star_star, mul_comm]
    have hrow_sq : ‖row_i‖ ^ 2 = ∑ j : ι, ‖A i j‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, row_i]
    rw [hinner]
    calc ‖⟪row_i, v⟫_ℂ‖ ^ 2
        ≤ (‖row_i‖ * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm row_i v) 2
      _ = (∑ j : ι, ‖A i j‖ ^ 2) * ‖v‖ ^ 2 := by rw [mul_pow, hrow_sq]
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A v),
    mul_nonneg (frobeniusNorm_nonneg A) (norm_nonneg v)]

/-- Reverse norm bound $\|A\|_F \le \sqrt{|\iota|}\,\|A\|_{\mathrm{op}}$. -/
theorem frobeniusNorm_le_sqrt_card_mul_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    frobeniusNorm A ≤ Real.sqrt (Fintype.card ι) * ‖A‖ := by
  have hsq : frobeniusNorm A ^ 2 ≤ (Real.sqrt (Fintype.card ι) * ‖A‖) ^ 2 := by
    rw [frobeniusNorm_sq, Finset.sum_comm, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hcol : ∀ j : ι, ∑ i : ι, ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 := fun j ↦ by
      let ej : EuclideanSpace ℂ ι := EuclideanSpace.single j 1
      have hej : ‖ej‖ = 1 := by simp [ej]
      have hval : ∀ i : ι, (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ej).ofLp i = A i j :=
        fun i ↦ by simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, ej]
      have hsum : ∑ i : ι, ‖A i j‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A ej‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hval]
      rw [hsum]
      have hb := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm ej
      rw [Matrix.l2_opNorm_toEuclideanCLM, hej, mul_one] at hb
      exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    calc ∑ j : ι, ∑ i : ι, ‖A i j‖ ^ 2
        ≤ ∑ _j : ι, ‖A‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
      _ = (Fintype.card ι : ℝ) * ‖A‖ ^ 2 := by simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg A))

/-- On the two-copy space `Fin 2 → d`, $\|O\|_F \le |d|\,\|O\|_{\mathrm{op}}$. -/
theorem frobeniusNorm_twoCopy_le_card_mul_l2_opNorm {d : Type*} [Fintype d] [DecidableEq d]
    (O : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    frobeniusNorm O ≤ (Fintype.card d : ℝ) * ‖O‖ := by
  have h := frobeniusNorm_le_sqrt_card_mul_l2_opNorm O
  have hcard : (Fintype.card (Fin 2 → d) : ℝ) = (Fintype.card d : ℝ) ^ 2 := by simp
  rwa [hcard, Real.sqrt_sq (Nat.cast_nonneg _)] at h

/-- Triangle inequality for Bochner integrals under `frobeniusNorm`. -/
theorem frobeniusNorm_integral_le {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    {μ : Measure α} {f : α → Matrix ι ι ℂ} (hf : Integrable f μ) :
    frobeniusNorm (∫ x, f x ∂μ) ≤ ∫ x, frobeniusNorm (f x) ∂μ := by
  rw [← norm_matToEuclid]
  have hcomm : matToEuclid (∫ x, f x ∂μ) = ∫ x, matToEuclid (f x) ∂μ :=
    ((matToEuclidCLM (ι := ι)).integral_comp_comm hf).symm
  rw [hcomm]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1; funext x; exact norm_matToEuclid (f x)

end FrobeniusGeometry

/-! ### 3. Haar fixed-point projection & moment-operator spectral gap (`\ref{subsec:moment-gap}`) -/

section MomentOperatorGap

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Linearity of `Matrix.haarTensorTwirl`: addition. -/
theorem haarTensorTwirl_add (k : ℕ) (O₁ O₂ : Matrix (Fin k → d) (Fin k → d) ℂ) :
    Matrix.haarTensorTwirl k (O₁ + O₂) =
      Matrix.haarTensorTwirl k O₁ + Matrix.haarTensorTwirl k O₂ := by
  rw [← Matrix.measureTensorTwirl_haarProb, ← Matrix.measureTensorTwirl_haarProb,
    ← Matrix.measureTensorTwirl_haarProb, measureTensorTwirl_add]

/-- Linearity of `Matrix.haarTensorTwirl`: subtraction. -/
theorem haarTensorTwirl_sub (k : ℕ) (O₁ O₂ : Matrix (Fin k → d) (Fin k → d) ℂ) :
    Matrix.haarTensorTwirl k (O₁ - O₂) =
      Matrix.haarTensorTwirl k O₁ - Matrix.haarTensorTwirl k O₂ := by
  rw [← Matrix.measureTensorTwirl_haarProb, ← Matrix.measureTensorTwirl_haarProb,
    ← Matrix.measureTensorTwirl_haarProb, measureTensorTwirl_sub]

/-- Linearity of `Matrix.haarTensorTwirl`: scalar multiplication. -/
theorem haarTensorTwirl_smul (k : ℕ) (c : ℂ) (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    Matrix.haarTensorTwirl k (c • O) = c • Matrix.haarTensorTwirl k O := by
  rw [← Matrix.measureTensorTwirl_haarProb, ← Matrix.measureTensorTwirl_haarProb,
    measureTensorTwirl_smul]

@[simp] theorem haarTensorTwirl_zero (k : ℕ) :
    Matrix.haarTensorTwirl k (0 : Matrix (Fin k → d) (Fin k → d) ℂ) = 0 := by
  rw [← Matrix.measureTensorTwirl_haarProb, measureTensorTwirl_zero]

/-- Any probability-measure twirl fixes the range of `Matrix.haarTensorTwirl`. -/
@[simp] theorem measureTensorTwirl_haarTensorTwirl
    (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ] (k : ℕ)
    (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    Matrix.measureTensorTwirl μ k (Matrix.haarTensorTwirl k O) = Matrix.haarTensorTwirl k O := by
  rw [Matrix.measureTensorTwirl_def]
  have hfun : (fun U : Matrix.unitaryGroup d ℂ ↦
      Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * Matrix.haarTensorTwirl k O *
        (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) =
      fun _ ↦ Matrix.haarTensorTwirl k O :=
    funext fun U ↦ Matrix.unitary_piKronecker_conj_haarTensorTwirl k O U
  rw [hfun, integral_const, probReal_univ, one_smul]

/-- `Matrix.haarTensorTwirl k` is an idempotent projection (`M_k^Haar ∘ M_k^Haar = M_k^Haar`). -/
@[simp] theorem haarTensorTwirl_idem (k : ℕ) (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    Matrix.haarTensorTwirl k (Matrix.haarTensorTwirl k O) = Matrix.haarTensorTwirl k O := by
  rw [← Matrix.measureTensorTwirl_haarProb, measureTensorTwirl_haarTensorTwirl]

private def haarTensorTwirlCLM (k : ℕ) :
    Matrix (Fin k → d) (Fin k → d) ℂ →L[ℝ] Matrix (Fin k → d) (Fin k → d) ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.haarTensorTwirl k
      map_add' := haarTensorTwirl_add k
      map_smul' := fun r O ↦ by
        rw [RingHom.id_apply, real_smul_matrix_eq, haarTensorTwirl_smul, ← real_smul_matrix_eq] }
    1 fun O ↦ by
      change ‖Matrix.haarTensorTwirl k O‖ ≤ 1 * ‖O‖
      rw [one_mul, ← Matrix.measureTensorTwirl_haarProb]
      exact norm_measureTensorTwirl_le _ k O

/-- Right absorption of `Matrix.measureTensorTwirl` by `Matrix.haarTensorTwirl`. -/
@[simp] theorem haarTensorTwirl_measureTensorTwirl
    (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ] (k : ℕ)
    (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    Matrix.haarTensorTwirl k (Matrix.measureTensorTwirl μ k O) = Matrix.haarTensorTwirl k O := by
  rw [Matrix.measureTensorTwirl_def]
  have hcomm : Matrix.haarTensorTwirl k
      (∫ U : Matrix.unitaryGroup d ℂ,
        Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
          (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ ∂μ) =
      ∫ U : Matrix.unitaryGroup d ℂ,
        Matrix.haarTensorTwirl k
          (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
            (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) ∂μ :=
    ((haarTensorTwirlCLM k).integral_comp_comm
      (Matrix.integrable_unitaryGroup_piKronecker_conj_measure μ k O)).symm
  rw [hcomm]
  have hunit : ∀ U : Matrix.unitaryGroup d ℂ,
      Matrix.haarTensorTwirl k
        (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
          (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) =
        Matrix.haarTensorTwirl k O := fun U ↦ by
    rw [Matrix.haarTensorTwirl_def, Matrix.haarTensorTwirl_def]
    let φ : Matrix.unitaryGroup d ℂ → Matrix (Fin k → d) (Fin k → d) ℂ :=
      fun W ↦ Matrix.piKronecker (fun _ : Fin k ↦ (W : Matrix d d ℂ))
    have hφ_mul : ∀ V W : Matrix.unitaryGroup d ℂ, φ (V * W) = φ V * φ W := fun V W ↦ by
      simp [φ, Matrix.piKronecker_mul]
    let f : Matrix.unitaryGroup d ℂ → Matrix (Fin k → d) (Fin k → d) ℂ :=
      fun W ↦ φ W * O * (φ W)ᴴ
    have hmul : (fun V : Matrix.unitaryGroup d ℂ ↦ φ V * (φ U * O * (φ U)ᴴ) * (φ V)ᴴ) =
        fun V ↦ f (V * U) := funext fun V ↦ by
      dsimp only [f]
      rw [hφ_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    change (∫ V, φ V * (φ U * O * (φ U)ᴴ) * (φ V)ᴴ ∂_) = ∫ V, f V ∂_
    rw [hmul]
    exact Matrix.integral_unitaryGroup_mul_right f U
  simp_rw [hunit]
  rw [integral_const, probReal_univ, one_smul]

/-- Non-expansiveness of `Matrix.measureTensorTwirl` in `frobeniusNorm` under any probability
measure. -/
theorem frobeniusNorm_measureTensorTwirl_le
    (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ] (k : ℕ)
    (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    frobeniusNorm (Matrix.measureTensorTwirl μ k O) ≤ frobeniusNorm O := by
  rw [Matrix.measureTensorTwirl_def]
  refine (frobeniusNorm_integral_le
    (Matrix.integrable_unitaryGroup_piKronecker_conj_measure μ k O)).trans ?_
  have hconst : (fun U : Matrix.unitaryGroup d ℂ ↦
      frobeniusNorm (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
        (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ)) =
      fun _ ↦ frobeniusNorm O := funext fun U ↦ by
    have hU := piKronecker_unitary_mem k U
    exact frobeniusNorm_unitary_conj hU (conjTranspose_mem_unitaryGroup hU) O
  rw [hconst, integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- Self-adjointness of `Matrix.haarTensorTwirl` with respect to the Hilbert–Schmidt pairing
`Tr(Xᴴ * Y)`. -/
theorem trace_conjTranspose_haarTensorTwirl_mul (k : ℕ)
    (X Y : Matrix (Fin k → d) (Fin k → d) ℂ) :
    ((Matrix.haarTensorTwirl k X)ᴴ * Y).trace =
      (Xᴴ * Matrix.haarTensorTwirl k Y).trace := by
  let trCLM : Matrix (Fin k → d) (Fin k → d) ℂ →L[ℂ] ℂ :=
    LinearMap.mkContinuous (Matrix.traceLinearMap (Fin k → d) ℂ ℂ) (Fintype.card (Fin k → d))
      Matrix.norm_trace_le_card_mul_l2_opNorm
  let ctCLM : Matrix (Fin k → d) (Fin k → d) ℂ →L[ℝ] Matrix (Fin k → d) (Fin k → d) ℂ :=
    LinearMap.mkContinuous
      { toFun := Matrix.conjTranspose
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun r A ↦ by
          rw [RingHom.id_apply, real_smul_matrix_eq, Matrix.conjTranspose_smul, Complex.star_def,
            Complex.conj_ofReal, ← real_smul_matrix_eq] }
      1 fun A ↦ by change ‖Aᴴ‖ ≤ 1 * ‖A‖; rw [one_mul, Matrix.l2_opNorm_conjTranspose]
  have hct : (Matrix.haarTensorTwirl k X)ᴴ =
      ∫ U : Matrix.unitaryGroup d ℂ,
        Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * Xᴴ *
          (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ
            ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by
    rw [Matrix.haarTensorTwirl_def]
    change ctCLM (∫ U, _ ∂_) = _
    rw [(ctCLM.integral_comp_comm (Matrix.integrable_unitaryGroup_piKronecker_conj k X)).symm]
    congr 1; funext U
    change (_ * X * _)ᴴ = _
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hint1 : Integrable (fun U : Matrix.unitaryGroup d ℂ ↦
      1 * (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * Xᴴ *
        (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) * Y)
          (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) :=
    ((mulLeftRightCLM 1 Y).continuous.comp
      (Matrix.continuous_unitaryGroup_piKronecker_conj k Xᴴ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun U : Matrix.unitaryGroup d ℂ ↦
      Xᴴ * (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * Y *
        (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) * 1)
          (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) :=
    ((mulLeftRightCLM Xᴴ 1).continuous.comp
      (Matrix.continuous_unitaryGroup_piKronecker_conj k Y)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have tr_int : ∀ {f : Matrix.unitaryGroup d ℂ → Matrix (Fin k → d) (Fin k → d) ℂ},
      Integrable f (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) →
      (∫ U, f U ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)).trace =
        ∫ U, (f U).trace ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) :=
    fun hf ↦ (trCLM.integral_comp_comm hf).symm
  rw [hct, ← Matrix.one_mul (∫ U, _ ∂_),
    mul_integral_mul (Matrix.integrable_unitaryGroup_piKronecker_conj k Xᴴ) 1 Y,
    tr_int hint1, Matrix.haarTensorTwirl_def, ← Matrix.mul_one (Xᴴ * ∫ U, _ ∂_),
    mul_integral_mul (Matrix.integrable_unitaryGroup_piKronecker_conj k Y) Xᴴ 1,
    tr_int hint2]
  symm
  refine (Matrix.integral_unitaryGroup_inv
    (fun U : Matrix.unitaryGroup d ℂ ↦
      (Xᴴ * (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * Y *
        (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) * 1).trace)).symm.trans ?_
  congr 1; funext U
  have hinv : (U⁻¹ : Matrix.unitaryGroup d ℂ).1 = (U : Matrix d d ℂ)ᴴ :=
    Matrix.star_eq_conjTranspose (U : Matrix d d ℂ) ▸ rfl
  simp only [Matrix.one_mul, Matrix.mul_one, hinv, Matrix.piKronecker_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  rw [Matrix.trace_mul_comm Xᴴ, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm (Matrix.piKronecker fun _ : Fin k ↦ (U : Matrix d d ℂ)ᴴ),
    Matrix.mul_assoc, Matrix.trace_mul_comm Y]

/-- Orthogonal Pythagorean decomposition of `frobeniusNorm` across `Matrix.haarTensorTwirl k`. -/
theorem frobeniusNorm_sq_eq_haarTensorTwirl_add_sub (k : ℕ)
    (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    frobeniusNorm O ^ 2 =
      frobeniusNorm (Matrix.haarTensorTwirl k O) ^ 2 +
        frobeniusNorm (O - Matrix.haarTensorTwirl k O) ^ 2 := by
  let P := Matrix.haarTensorTwirl k O
  let Q := O - P
  have horth : ⟪matToEuclid P, matToEuclid Q⟫_ℂ = 0 := by
    rw [inner_matToEuclid, trace_conjTranspose_haarTensorTwirl_mul]
    simp [Q, P, haarTensorTwirl_sub, haarTensorTwirl_idem]
  have hsum : matToEuclid O = matToEuclid P + matToEuclid Q := by rw [← map_add]; simp [P, Q]
  rw [← norm_matToEuclid O, ← norm_matToEuclid P, ← norm_matToEuclid Q, hsum,
    norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]

theorem frobeniusNorm_sub_haarTensorTwirl_le (k : ℕ)
    (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    frobeniusNorm (O - Matrix.haarTensorTwirl k O) ≤ frobeniusNorm O := by
  refine le_of_sq_le_sq ?_ (frobeniusNorm_nonneg O)
  rw [frobeniusNorm_sq_eq_haarTensorTwirl_add_sub k O]
  linarith [sq_nonneg (frobeniusNorm (Matrix.haarTensorTwirl k O))]

/-- Second-moment contraction factor $\lambda_*(\mu) = \sup_{\|X\|_F \le 1}
\|\Phi_\mu^{(2)}(X) - \Phi_{\mathrm{Haar}}^{(2)}(X)\|_F$ (`app_ceqaoa.tex:396–401`). -/
def secondMomentContraction (μ : Measure (Matrix.unitaryGroup d ℂ)) : ℝ :=
  sSup ((fun X : Matrix (Fin 2 → d) (Fin 2 → d) ℂ ↦
    frobeniusNorm (Matrix.measureTensorTwirl μ 2 X - Matrix.haarTensorTwirl 2 X)) ''
      {X | frobeniusNorm X ≤ 1})

/-- Moment-operator spectral gap $\Delta_2(\mu) = 1 - \lambda_*(\mu)$ (`app_ceqaoa.tex:398`). -/
def momentOperatorGap (μ : Measure (Matrix.unitaryGroup d ℂ)) : ℝ :=
  1 - secondMomentContraction μ

theorem momentOperatorGap_def (μ : Measure (Matrix.unitaryGroup d ℂ)) :
    momentOperatorGap μ = 1 - secondMomentContraction μ := rfl

private lemma zero_mem_secondMomentContraction_image (μ : Measure (Matrix.unitaryGroup d ℂ)) :
    (0 : ℝ) ∈ (fun X : Matrix (Fin 2 → d) (Fin 2 → d) ℂ ↦
      frobeniusNorm (Matrix.measureTensorTwirl μ 2 X - Matrix.haarTensorTwirl 2 X)) ''
        {X | frobeniusNorm X ≤ 1} :=
  ⟨0, by simp, by simp⟩

private lemma secondMomentContraction_mem_le_one
    (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ]
    {y : ℝ} (hy : y ∈ (fun X : Matrix (Fin 2 → d) (Fin 2 → d) ℂ ↦
      frobeniusNorm (Matrix.measureTensorTwirl μ 2 X - Matrix.haarTensorTwirl 2 X)) ''
        {X | frobeniusNorm X ≤ 1}) : y ≤ 1 := by
  rcases hy with ⟨X, hX, rfl⟩
  dsimp only
  rw [show Matrix.measureTensorTwirl μ 2 X - Matrix.haarTensorTwirl 2 X =
      Matrix.measureTensorTwirl μ 2 (X - Matrix.haarTensorTwirl 2 X) by
    rw [measureTensorTwirl_sub, measureTensorTwirl_haarTensorTwirl]]
  exact (frobeniusNorm_measureTensorTwirl_le μ 2 _).trans
    ((frobeniusNorm_sub_haarTensorTwirl_le 2 X).trans hX)

private lemma bddAbove_secondMomentContraction_set
    (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ] :
    BddAbove ((fun X : Matrix (Fin 2 → d) (Fin 2 → d) ℂ ↦
      frobeniusNorm (Matrix.measureTensorTwirl μ 2 X - Matrix.haarTensorTwirl 2 X)) ''
        {X | frobeniusNorm X ≤ 1}) :=
  ⟨1, fun _ hy ↦ secondMomentContraction_mem_le_one μ hy⟩

/-- `secondMomentContraction μ` is nonnegative for every probability measure $\mu$. -/
theorem secondMomentContraction_nonneg (μ : Measure (Matrix.unitaryGroup d ℂ))
    [IsProbabilityMeasure μ] : 0 ≤ secondMomentContraction μ :=
  le_csSup (bddAbove_secondMomentContraction_set μ) (zero_mem_secondMomentContraction_image μ)

/-- `secondMomentContraction μ ≤ 1` for every probability measure $\mu$. -/
theorem secondMomentContraction_le_one (μ : Measure (Matrix.unitaryGroup d ℂ))
    [IsProbabilityMeasure μ] : secondMomentContraction μ ≤ 1 :=
  csSup_le ⟨0, zero_mem_secondMomentContraction_image μ⟩ fun _ ↦
    secondMomentContraction_mem_le_one μ

/-- `0 ≤ momentOperatorGap μ` for every probability measure $\mu$. -/
theorem momentOperatorGap_nonneg (μ : Measure (Matrix.unitaryGroup d ℂ))
    [IsProbabilityMeasure μ] : 0 ≤ momentOperatorGap μ :=
  sub_nonneg.mpr (secondMomentContraction_le_one μ)

/-- One-step Frobenius contraction bound by `secondMomentContraction μ`. -/
theorem frobeniusNorm_measureTensorTwirl_sub_haarTensorTwirl_le
    (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ]
    (X : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    frobeniusNorm (Matrix.measureTensorTwirl μ 2 X - Matrix.haarTensorTwirl 2 X) ≤
      secondMomentContraction μ * frobeniusNorm X := by
  by_cases hX : X = 0
  · subst hX; simp
  · have hr : 0 < frobeniusNorm X := frobeniusNorm_pos_iff.mpr hX
    let Y : Matrix (Fin 2 → d) (Fin 2 → d) ℂ := ((frobeniusNorm X : ℂ)⁻¹) • X
    have hY_norm : frobeniusNorm Y ≤ 1 := by
      simp [Y, frobeniusNorm_smul, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
    have hmem : frobeniusNorm (Matrix.measureTensorTwirl μ 2 Y - Matrix.haarTensorTwirl 2 Y) ≤
        secondMomentContraction μ :=
      le_csSup (bddAbove_secondMomentContraction_set μ) ⟨Y, hY_norm, rfl⟩
    have hscale : frobeniusNorm (Matrix.measureTensorTwirl μ 2 Y - Matrix.haarTensorTwirl 2 Y) =
        (frobeniusNorm X)⁻¹ *
          frobeniusNorm (Matrix.measureTensorTwirl μ 2 X - Matrix.haarTensorTwirl 2 X) := by
      simp [Y, measureTensorTwirl_smul, haarTensorTwirl_smul, ← smul_sub, frobeniusNorm_smul,
        abs_of_pos hr]
    rw [hscale] at hmem
    linarith [(inv_mul_le_iff₀ hr).mp hmem]

/-- **Exponential convergence of iterated second moments (`app_ceqaoa.tex:408`)**: if
`secondMomentContraction μ ≤ 1 - Δ₂`, then after $L$ i.i.d. layers the Frobenius distance to the
Haar second moment contracts by $(1 - \Delta_2)^L$. -/
theorem frobeniusNorm_measureTensorTwirl_iterated_sub_le
    (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ]
    {Δ₂ : ℝ} (hgap : secondMomentContraction μ ≤ 1 - Δ₂) (L : ℕ)
    (O : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    frobeniusNorm (Matrix.measureTensorTwirl (iteratedCircuitMeasure μ L) 2 O -
      Matrix.haarTensorTwirl 2 O) ≤
        (1 - Δ₂) ^ L * frobeniusNorm (O - Matrix.haarTensorTwirl 2 O) := by
  have h1_nn : 0 ≤ 1 - Δ₂ := (secondMomentContraction_nonneg μ).trans hgap
  induction L with
  | zero => simp
  | succ L ih =>
    set D_L := Matrix.measureTensorTwirl (iteratedCircuitMeasure μ L) 2 O -
      Matrix.haarTensorTwirl 2 O
    have hstep : Matrix.measureTensorTwirl (iteratedCircuitMeasure μ (L + 1)) 2 O -
        Matrix.haarTensorTwirl 2 O =
        Matrix.measureTensorTwirl μ 2 D_L - Matrix.haarTensorTwirl 2 D_L := by
      rw [measureTensorTwirl_iteratedCircuitMeasure_succ]
      simp [D_L, measureTensorTwirl_sub, haarTensorTwirl_sub]
    rw [hstep, pow_succ']
    calc frobeniusNorm (Matrix.measureTensorTwirl μ 2 D_L - Matrix.haarTensorTwirl 2 D_L)
        ≤ secondMomentContraction μ * frobeniusNorm D_L :=
          frobeniusNorm_measureTensorTwirl_sub_haarTensorTwirl_le μ D_L
      _ ≤ (1 - Δ₂) * ((1 - Δ₂) ^ L * frobeniusNorm (O - Matrix.haarTensorTwirl 2 O)) :=
          mul_le_mul hgap ih (frobeniusNorm_nonneg _) h1_nn
      _ = (1 - Δ₂) * (1 - Δ₂) ^ L * frobeniusNorm (O - Matrix.haarTensorTwirl 2 O) := by ring

/-- **Approximate unitary 2-design from a moment-operator gap (`app_ceqaoa.tex:408–412`)**:
for any probability measure $\mu$ with `secondMomentContraction μ ≤ 1 - Δ₂`, the depth-$L$ circuit
law is a `(|d| * (1 - Δ₂)^L)`-approximate unitary $2$-design. -/
theorem isApproxUnitaryDesign_iteratedCircuitMeasure_of_gap
    (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ]
    {Δ₂ : ℝ} (hgap : secondMomentContraction μ ≤ 1 - Δ₂) (L : ℕ) :
    Matrix.IsApproxUnitaryDesign 2 ((Fintype.card d : ℝ) * (1 - Δ₂) ^ L)
      (iteratedCircuitMeasure μ L) := by
  have h1_nn : 0 ≤ 1 - Δ₂ := (secondMomentContraction_nonneg μ).trans hgap
  rw [Matrix.isApproxUnitaryDesign_def]
  refine ⟨inferInstance, mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1_nn L), fun O ↦ ?_⟩
  calc ‖Matrix.measureTensorTwirl (iteratedCircuitMeasure μ L) 2 O -
          Matrix.haarTensorTwirl 2 O‖
      ≤ frobeniusNorm (Matrix.measureTensorTwirl (iteratedCircuitMeasure μ L) 2 O -
          Matrix.haarTensorTwirl 2 O) := l2_opNorm_le_frobeniusNorm _
    _ ≤ (1 - Δ₂) ^ L * frobeniusNorm (O - Matrix.haarTensorTwirl 2 O) :=
          frobeniusNorm_measureTensorTwirl_iterated_sub_le μ hgap L O
    _ ≤ (1 - Δ₂) ^ L * frobeniusNorm O :=
          mul_le_mul_of_nonneg_left (frobeniusNorm_sub_haarTensorTwirl_le 2 O) (pow_nonneg h1_nn L)
    _ ≤ (1 - Δ₂) ^ L * ((Fintype.card d : ℝ) * ‖O‖) :=
          mul_le_mul_of_nonneg_left (frobeniusNorm_twoCopy_le_card_mul_l2_opNorm O)
            (pow_nonneg h1_nn L)
    _ = ((Fintype.card d : ℝ) * (1 - Δ₂) ^ L) * ‖O‖ := by ring

/-- **Logarithmic circuit-depth bound (`app_ceqaoa.tex:420–423`)**: if $\Delta_2 > 0$ with
`secondMomentContraction μ ≤ 1 - Δ₂`, then for any $\varepsilon > 0$ and depth
$L \ge \lceil \Delta_2^{-1} \log(|d| / \varepsilon) \rceil$, `iteratedCircuitMeasure μ L` is an
$\varepsilon$-approximate unitary $2$-design. -/
theorem isApproxUnitaryDesign_iteratedCircuitMeasure_of_log_depth [Nonempty d]
    (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ]
    {Δ₂ ε : ℝ} (hΔ : 0 < Δ₂) (hε : 0 < ε) (hgap : secondMomentContraction μ ≤ 1 - Δ₂)
    {L : ℕ} (hL : Nat.ceil (Δ₂⁻¹ * Real.log ((Fintype.card d : ℝ) / ε)) ≤ L) :
    Matrix.IsApproxUnitaryDesign 2 ε (iteratedCircuitMeasure μ L) := by
  refine (isApproxUnitaryDesign_iteratedCircuitMeasure_of_gap μ hgap L).mono ?_
  set D : ℝ := (Fintype.card d : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  have h1_nn : 0 ≤ 1 - Δ₂ := (secondMomentContraction_nonneg μ).trans hgap
  have hLr : Δ₂⁻¹ * Real.log (D / ε) ≤ (L : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hL)
  have hexp_arg : -Δ₂ * (L : ℝ) ≤ Real.log (ε / D) := by
    have hmul : Real.log (D / ε) ≤ Δ₂ * (L : ℝ) := (inv_mul_le_iff₀ hΔ).mp hLr
    have hlog_inv : -Real.log (D / ε) = Real.log (ε / D) := by
      rw [← Real.log_inv, inv_div]
    linarith
  calc D * (1 - Δ₂) ^ L
      ≤ D * (Real.exp (-Δ₂)) ^ L := by
        gcongr
        linarith [Real.add_one_le_exp (-Δ₂)]
    _ = D * Real.exp (-Δ₂ * (L : ℝ)) := by
        rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ D * Real.exp (Real.log (ε / D)) := by
        gcongr
    _ = ε := by
        rw [Real.exp_log (div_pos hε hD), mul_div_cancel₀ _ hD.ne']

end MomentOperatorGap

/-! ### 4. Strict contraction criterion, strict convexity, and layerwise perturbation -/

section ContractionAndPerturbation

/-- **Strict-convexity / Cauchy–Schwarz equality lemma**: if a probability average of matrices of
Frobenius norm at most $1$ has Frobenius norm $1$, then the integrand equals its expectation
almost everywhere. -/
theorem eq_integral_ae_of_frobeniusNorm_integral_eq_one
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → Matrix ι ι ℂ} (hf : Integrable f μ)
    (hle : ∀ᵐ x ∂μ, frobeniusNorm (f x) ≤ 1)
    (heq : frobeniusNorm (∫ x, f x ∂μ) = 1) :
    ∀ᵐ x ∂μ, f x = ∫ z, f z ∂μ := by
  let u : α → EuclideanSpace ℂ (ι × ι) := fun x ↦ matToEuclid (f x)
  have hu_int : Integrable u μ := (matToEuclidCLM (ι := ι)).integrable_comp hf
  let y : EuclideanSpace ℂ (ι × ι) := matToEuclid (∫ x, f x ∂μ)
  have hy_eq : y = ∫ x, u x ∂μ := ((matToEuclidCLM (ι := ι)).integral_comp_comm hf).symm
  have hy_norm : ‖y‖ = 1 := by rw [norm_matToEuclid, heq]
  have hu_le : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1 := hle.mono fun x hx ↦ by rwa [norm_matToEuclid]
  let φ : EuclideanSpace ℂ (ι × ι) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ (⟪y, v⟫_ℂ).re
        map_add' := fun v₁ v₂ ↦ by rw [inner_add_right, Complex.add_re]
        map_smul' := fun r v ↦ by
          have hrv : r • v = (r : ℂ) • v := by ext p; simp [Complex.real_smul]
          rw [RingHom.id_apply, hrv, inner_smul_right, Complex.re_ofReal_mul, smul_eq_mul] }
      ‖y‖ fun v ↦ (Complex.abs_re_le_norm _).trans (norm_inner_le_norm y v)
  have hφ_int : Integrable (fun x ↦ (⟪y, u x⟫_ℂ).re) μ := φ.integrable_comp hu_int
  have hφ_mean : (∫ x, (⟪y, u x⟫_ℂ).re ∂μ) = 1 := by
    change (∫ x, φ (u x) ∂μ) = 1
    rw [φ.integral_comp_comm hu_int, ← hy_eq]
    change RCLike.re ⟪y, y⟫_ℂ = 1
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ), hy_norm, one_pow]
  have hg_int : Integrable (fun x ↦ 1 - (⟪y, u x⟫_ℂ).re) μ := (integrable_const 1).sub hφ_int
  have hg_nn : ∀ᵐ x ∂μ, 0 ≤ 1 - (⟪y, u x⟫_ℂ).re := hu_le.mono fun x hx ↦ by
    have hcs : (⟪y, u x⟫_ℂ).re ≤ 1 :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
        ((norm_inner_le_norm y (u x)).trans (by rw [hy_norm, one_mul]; exact hx)))
    linarith
  have hg_zero : (∫ x, (1 - (⟪y, u x⟫_ℂ).re) ∂μ) = 0 := by
    rw [integral_sub (integrable_const 1) hφ_int, integral_const, smul_eq_mul, probReal_univ,
      one_mul, hφ_mean, sub_self]
  have hae_re : ∀ᵐ x ∂μ, 1 - (⟪y, u x⟫_ℂ).re = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hg_zero
  filter_upwards [hu_le, hae_re] with x hx hre
  have hsub_sq : ‖u x - y‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hy_norm]
    have hsymm : (⟪u x, y⟫_ℂ).re = (⟪y, u x⟫_ℂ).re := by
      rw [← inner_conj_symm (u x) y, Complex.conj_re]
    have hx_sq : ‖u x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u x)]
    change ‖u x‖ ^ 2 - 2 * (⟪u x, y⟫_ℂ).re + 1 ^ 2 ≤ 0
    linarith
  have hux : u x = y := sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (u x - y)]))
  calc f x = euclidToMat (u x) := (euclidToMat_matToEuclid (f x)).symm
    _ = euclidToMat y := by rw [hux]
    _ = ∫ z, f z ∂μ := euclidToMat_matToEuclid _

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Strict contraction implies positive moment-operator gap (`\ref{subsec:moment-gap}`)**:
if every nonzero operator $X$ in $\ker(\Phi_{\mathrm{Haar}}^{(2)})$ is strictly contracted in
Frobenius norm by $\Phi_\mu^{(2)}$, then $\lambda_*(\mu) < 1$ and $\Delta_2(\mu) > 0$. -/
theorem momentOperatorGap_pos_of_strict_contraction
    (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ]
    (hstrict : ∀ X : Matrix (Fin 2 → d) (Fin 2 → d) ℂ,
      X ≠ 0 → Matrix.haarTensorTwirl 2 X = 0 →
        frobeniusNorm (Matrix.measureTensorTwirl μ 2 X) < frobeniusNorm X) :
    secondMomentContraction μ < 1 ∧ 0 < momentOperatorGap μ := by
  suffices hlt : secondMomentContraction μ < 1 from ⟨hlt, sub_pos.mpr hlt⟩
  let S : Set (Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :=
    {X | Matrix.haarTensorTwirl 2 X = 0 ∧ frobeniusNorm X = 1}
  by_cases hS : S.Nonempty
  · have hcomp_euclid : IsCompact
        {v : EuclideanSpace ℂ ((Fin 2 → d) × (Fin 2 → d)) |
          Matrix.haarTensorTwirl 2 (euclidToMat v) = 0 ∧ ‖v‖ = 1} := by
      have heq_set : {v : EuclideanSpace ℂ ((Fin 2 → d) × (Fin 2 → d)) |
          Matrix.haarTensorTwirl 2 (euclidToMat v) = 0 ∧ ‖v‖ = 1} =
          Metric.sphere 0 1 ∩
            {v | Matrix.haarTensorTwirl 2 (euclidToMat v) = 0} := by
        ext v; simp [and_comm]
      rw [heq_set]
      refine (isCompact_sphere (0 : EuclideanSpace ℂ ((Fin 2 → d) × (Fin 2 → d))) 1).inter_right ?_
      exact isClosed_eq ((haarTensorTwirlCLM 2).continuous.comp continuous_euclidToMat)
        continuous_const
    have hS_img : S = euclidToMat '' {v |
        Matrix.haarTensorTwirl 2 (euclidToMat v) = 0 ∧ ‖v‖ = 1} := by
      ext X; simp only [S, Set.mem_ofPred_eq, Set.mem_image]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨matToEuclid X, ?_, euclidToMat_matToEuclid X⟩, ?_⟩
      · rw [euclidToMat_matToEuclid, norm_matToEuclid]; exact ⟨h1, h2⟩
      · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
        rw [← norm_matToEuclid, matToEuclid_euclidToMat]; exact ⟨h1, h2⟩
    have hS_comp : IsCompact S := hS_img ▸ hcomp_euclid.image continuous_euclidToMat
    let twirlCLM : Matrix (Fin 2 → d) (Fin 2 → d) ℂ →L[ℝ] Matrix (Fin 2 → d) (Fin 2 → d) ℂ :=
      LinearMap.mkContinuous
        { toFun := Matrix.measureTensorTwirl μ 2
          map_add' := measureTensorTwirl_add μ 2
          map_smul' := fun r O ↦ by
            rw [RingHom.id_apply, real_smul_matrix_eq, measureTensorTwirl_smul,
              ← real_smul_matrix_eq] }
        1 fun O ↦ by
          change ‖Matrix.measureTensorTwirl μ 2 O‖ ≤ 1 * ‖O‖
          rw [one_mul]; exact norm_measureTensorTwirl_le μ 2 O
    have hcont : Continuous (fun X ↦ frobeniusNorm (Matrix.measureTensorTwirl μ 2 X)) :=
      continuous_frobeniusNorm.comp twirlCLM.continuous
    obtain ⟨X₀, hX₀, hmax⟩ := hS_comp.exists_isMaxOn hS hcont.continuousOn
    set c := frobeniusNorm (Matrix.measureTensorTwirl μ 2 X₀)
    have hc_lt : c < 1 := by
      have hne : X₀ ≠ 0 := by intro h0; have := hX₀.2; simp [h0] at this
      simpa [c, hX₀.2] using hstrict X₀ hne hX₀.1
    have hbound : secondMomentContraction μ ≤ max c 0 := by
      refine csSup_le ⟨0, zero_mem_secondMomentContraction_image μ⟩ ?_
      rintro _ ⟨X, hX, rfl⟩
      dsimp only
      let Y := X - Matrix.haarTensorTwirl 2 X
      have hY_haar : Matrix.haarTensorTwirl 2 Y = 0 := by
        simp [Y, haarTensorTwirl_sub, haarTensorTwirl_idem]
      have hY_norm : frobeniusNorm Y ≤ 1 := (frobeniusNorm_sub_haarTensorTwirl_le 2 X).trans hX
      have hdiff : Matrix.measureTensorTwirl μ 2 X - Matrix.haarTensorTwirl 2 X =
          Matrix.measureTensorTwirl μ 2 Y := by
        simp [Y, measureTensorTwirl_sub, measureTensorTwirl_haarTensorTwirl]
      rw [hdiff]
      by_cases hY0 : Y = 0
      · simp [hY0]
      · have hr : 0 < frobeniusNorm Y := frobeniusNorm_pos_iff.mpr hY0
        let Y₁ := ((frobeniusNorm Y : ℂ)⁻¹) • Y
        have hY₁_mem : Y₁ ∈ S := by
          refine ⟨by simp [Y₁, haarTensorTwirl_smul, hY_haar], ?_⟩
          simp [Y₁, frobeniusNorm_smul, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
        have hY₁_le : frobeniusNorm (Matrix.measureTensorTwirl μ 2 Y₁) ≤ c := hmax hY₁_mem
        have hscale : frobeniusNorm (Matrix.measureTensorTwirl μ 2 Y) =
            frobeniusNorm Y * frobeniusNorm (Matrix.measureTensorTwirl μ 2 Y₁) := by
          simp [Y₁, measureTensorTwirl_smul, frobeniusNorm_smul, abs_of_pos hr,
            mul_inv_cancel_left₀ hr.ne']
        rw [hscale]
        calc frobeniusNorm Y * frobeniusNorm (Matrix.measureTensorTwirl μ 2 Y₁)
            ≤ 1 * c := mul_le_mul hY_norm hY₁_le (frobeniusNorm_nonneg _) zero_le_one
          _ ≤ max c 0 := by rw [one_mul]; exact le_max_left c 0
    exact hbound.trans_lt (max_lt hc_lt zero_lt_one)
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    have hall_zero : ∀ X : Matrix (Fin 2 → d) (Fin 2 → d) ℂ,
        Matrix.measureTensorTwirl μ 2 X - Matrix.haarTensorTwirl 2 X = 0 := fun X ↦ by
      let Y := X - Matrix.haarTensorTwirl 2 X
      have hY_haar : Matrix.haarTensorTwirl 2 Y = 0 := by
        simp [Y, haarTensorTwirl_sub, haarTensorTwirl_idem]
      have hY0 : Y = 0 := by
        by_contra hne
        have hr : 0 < frobeniusNorm Y := frobeniusNorm_pos_iff.mpr hne
        let Y₁ := ((frobeniusNorm Y : ℂ)⁻¹) • Y
        have hmem : Y₁ ∈ S := ⟨by simp [Y₁, haarTensorTwirl_smul, hY_haar],
          by simp [Y₁, frobeniusNorm_smul, abs_of_pos hr, inv_mul_cancel₀ hr.ne']⟩
        rw [hS] at hmem; exact hmem
      calc Matrix.measureTensorTwirl μ 2 X - Matrix.haarTensorTwirl 2 X
          = Matrix.measureTensorTwirl μ 2 Y := by
              simp [Y, measureTensorTwirl_sub, measureTensorTwirl_haarTensorTwirl]
        _ = 0 := by simp [hY0]
    have hc0 : secondMomentContraction μ ≤ 0 := by
      refine csSup_le ⟨0, zero_mem_secondMomentContraction_image μ⟩ ?_
      rintro _ ⟨X, _, rfl⟩; simp [hall_zero X]
    exact hc0.trans_lt zero_lt_one

/-- **Telescoping perturbation bound for iterated circuits (`main-ce-qaoa.tex:1568, 1614`)**:
if two single-layer probability laws $\mu, \nu$ have $k$-moment twirls within operator-norm
distance $\delta$, then their depth-$L$ iterated twirls remain within $L \cdot \delta$. -/
theorem norm_measureTensorTwirl_iteratedCircuitMeasure_sub_le
    (μ ν : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ O : Matrix (Fin k → d) (Fin k → d) ℂ,
      ‖Matrix.measureTensorTwirl μ k O - Matrix.measureTensorTwirl ν k O‖ ≤ δ * ‖O‖)
    (L : ℕ) (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    ‖Matrix.measureTensorTwirl (iteratedCircuitMeasure μ L) k O -
      Matrix.measureTensorTwirl (iteratedCircuitMeasure ν L) k O‖ ≤ (L : ℝ) * δ * ‖O‖ := by
  induction L with
  | zero => simp
  | succ L ih =>
    set A := Matrix.measureTensorTwirl (iteratedCircuitMeasure μ L) k O
    set B := Matrix.measureTensorTwirl (iteratedCircuitMeasure ν L) k O
    rw [measureTensorTwirl_iteratedCircuitMeasure_succ,
      measureTensorTwirl_iteratedCircuitMeasure_succ]
    have hsplit : Matrix.measureTensorTwirl μ k A - Matrix.measureTensorTwirl ν k B =
        Matrix.measureTensorTwirl μ k (A - B) +
          (Matrix.measureTensorTwirl μ k B - Matrix.measureTensorTwirl ν k B) := by
      rw [measureTensorTwirl_sub]; abel
    have hB_norm : ‖B‖ ≤ ‖O‖ := norm_measureTensorTwirl_le (iteratedCircuitMeasure ν L) k O
    rw [hsplit]
    calc ‖Matrix.measureTensorTwirl μ k (A - B) +
            (Matrix.measureTensorTwirl μ k B - Matrix.measureTensorTwirl ν k B)‖
        ≤ ‖Matrix.measureTensorTwirl μ k (A - B)‖ +
            ‖Matrix.measureTensorTwirl μ k B - Matrix.measureTensorTwirl ν k B‖ := norm_add_le _ _
      _ ≤ ‖A - B‖ + δ * ‖B‖ := add_le_add (norm_measureTensorTwirl_le μ k (A - B)) (hstep B)
      _ ≤ (L : ℝ) * δ * ‖O‖ + δ * ‖O‖ :=
          add_le_add ih (mul_le_mul_of_nonneg_left hB_norm hδ)
      _ = ((L + 1 : ℕ) : ℝ) * δ * ‖O‖ := by push_cast; ring

/-- Combined two-step moment-operator gap and single-layer perturbation convergence theorem
(`main-ce-qaoa.tex:1612–1620`, `app_ceqaoa.tex:408–423`). -/
theorem isApproxUnitaryDesign_iteratedCircuitMeasure_of_two_step_gap [Nonempty d]
    (μ ν : Measure (Matrix.unitaryGroup d ℂ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hgap : 0 < momentOperatorGap (iteratedCircuitMeasure ν 2))
    (hstep : ∀ O : Matrix (Fin 2 → d) (Fin 2 → d) ℂ,
      ‖Matrix.measureTensorTwirl μ 2 O - Matrix.measureTensorTwirl ν 2 O‖ ≤ δ * ‖O‖)
    {K : ℕ}
    (hK : Nat.ceil ((momentOperatorGap (iteratedCircuitMeasure ν 2))⁻¹ *
      Real.log (2 * (Fintype.card d : ℝ) / ε)) ≤ K)
    (hpert : ((2 * K : ℕ) : ℝ) * δ ≤ ε / 2) :
    Matrix.IsApproxUnitaryDesign 2 ε (iteratedCircuitMeasure μ (2 * K)) := by
  have htwirl_eq : ∀ (j : ℕ) (O : Matrix (Fin 2 → d) (Fin 2 → d) ℂ),
      Matrix.measureTensorTwirl (iteratedCircuitMeasure ν (2 * j)) 2 O =
        Matrix.measureTensorTwirl (iteratedCircuitMeasure (iteratedCircuitMeasure ν 2) j) 2 O := by
    intro j; induction j with
    | zero => intro O; simp
    | succ j ih =>
      intro O
      rw [Nat.mul_succ, measureTensorTwirl_iteratedCircuitMeasure_succ,
        measureTensorTwirl_iteratedCircuitMeasure_succ, ih,
        measureTensorTwirl_iteratedCircuitMeasure_succ,
        measureTensorTwirl_iteratedCircuitMeasure_succ,
        measureTensorTwirl_iteratedCircuitMeasure_succ,
        measureTensorTwirl_iteratedCircuitMeasure_zero]
  have hideal := isApproxUnitaryDesign_iteratedCircuitMeasure_of_log_depth
    (iteratedCircuitMeasure ν 2) hgap (half_pos hε) (by rw [momentOperatorGap_def]; linarith)
    (L := K) (by rwa [div_div_eq_mul_div, mul_comm _ (2 : ℝ)])
  obtain ⟨_, _, hideal_bd⟩ := (Matrix.isApproxUnitaryDesign_def 2 (ε / 2) _).mp hideal
  rw [Matrix.isApproxUnitaryDesign_def]
  refine ⟨inferInstance, hε.le, fun O ↦ ?_⟩
  have h1 := norm_measureTensorTwirl_iteratedCircuitMeasure_sub_le μ ν hδ hstep (2 * K) O
  have h2 := hideal_bd O
  rw [← htwirl_eq K O] at h2
  calc ‖Matrix.measureTensorTwirl (iteratedCircuitMeasure μ (2 * K)) 2 O -
          Matrix.haarTensorTwirl 2 O‖
      ≤ ‖Matrix.measureTensorTwirl (iteratedCircuitMeasure μ (2 * K)) 2 O -
          Matrix.measureTensorTwirl (iteratedCircuitMeasure ν (2 * K)) 2 O‖ +
        ‖Matrix.measureTensorTwirl (iteratedCircuitMeasure ν (2 * K)) 2 O -
          Matrix.haarTensorTwirl 2 O‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ((2 * K : ℕ) : ℝ) * δ * ‖O‖ + ε / 2 * ‖O‖ := add_le_add h1 h2
    _ ≤ ε / 2 * ‖O‖ + ε / 2 * ‖O‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hpert (norm_nonneg O)) le_rfl
    _ = ε * ‖O‖ := by ring

end ContractionAndPerturbation

end Papers.arxiv_2511_14296
