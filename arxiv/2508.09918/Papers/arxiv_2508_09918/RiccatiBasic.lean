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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2508_09918.Observability

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Carathéodory Differential Riccati Equation and Completion-of-Squares LQR Identity

Foundational Riccati theory for shifted linear time-varying control systems
`\dot{z} = (A(t) + \mathcal{L} I) z + B(t) u`: algebraic and Loewner-order helpers, integral and
absolutely continuous formulations of the differential Riccati equation, the shifted state-energy
Gramian, and the completion-of-squares LQR identity with backward propagation of positive
semidefiniteness.

## Main declarations

- **Matrix and Loewner helpers**: `integrableOn_Icc_of_continuousOn`, `mulVecBilin`,
  `inner_toEuclideanLin_dotProduct`, `inner_toEuclideanLin_transpose_left`,
  `posSemidef_iff_inner_toEuclideanLin`, `loewner_le_iff_inner_toEuclideanLin`,
  `norm_le_of_posSemidef_le`, `clampMatrix`, `clampMatrix_def`, `clampMatrix_eq_self`,
  `norm_clampMatrix_le`, `norm_clampMatrix_sub_le`, `continuous_clampMatrix`,
  `intervalIntegrable_trace`, `trace_intervalIntegral`.
- **Differential Riccati equation**: `riccatiRHS`, `riccatiRHS_def`, `riccatiRHS_apply`,
  `transpose_riccatiRHS`, `IsRiccatiSolutionOn`, `isRiccatiSolutionOn_def`,
  `isRiccatiSolutionOn_iff`, `isRiccatiSolutionOn_iff_absolutelyContinuousOnInterval`,
  `IsRiccatiSolutionOn.mono`, `IsRiccatiSolutionOn.transpose`, `IsRiccatiSolution`,
  `isRiccatiSolution_def`, `isRiccatiSolution_iff`, `continuous_of_isRiccatiSolution`,
  `absolutelyContinuousOnInterval_of_isRiccatiSolution`,
  `ae_hasDerivAt_of_isRiccatiSolution`.
- **State-energy Gramian and completion of squares**: `stateEnergyGramian`,
  `stateEnergyGramian_def`, `stateEnergyGramian_apply`, `stateEnergyGramian_eq_obsGramian`,
  `transpose_stateEnergyGramian`, `posSemidef_stateEnergyGramian`,
  `inner_toEuclideanLin_stateEnergyGramian`, `riccati_completion_of_squares`,
  `riccati_optimal_cost_eq`, `posSemidef_of_isRiccatiSolutionOn`,
  `inner_toEuclideanLin_le_of_isRiccatiSolutionOn`,
  `le_stateEnergyGramian_of_isRiccatiSolutionOn`.

## Source correspondence

Corresponds to the shifted differential Riccati equation (Equation (6.1)) and
associated LQR value identities in Section 6.1 of Huerta & Monzón (`arXiv:2508.09918v1`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2508_09918

open Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal Topology

/-! ### Algebraic, Measure-Theoretic, and Matrix Helpers -/

section Helpers

/-- Any function continuous on `[a, b]` admits a globally locally bounded measurable extension
agreeing with it on `[a, b]`. -/
lemma integrableOn_Icc_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∃ g : ℝ → E, IsLocallyBoundedMeasurable g ∧ EqOn f g (Icc a b) := by
  let f₀ : Icc a b → E := fun t ↦ f t.1
  let g : ℝ → E := IccExtend hab f₀
  exact ⟨g, isLocallyBoundedMeasurable_of_continuous
      ((continuousOn_iff_continuous_domRestrict.mp hf).Icc_extend'),
    fun t ht ↦ (IccExtend_of_mem hab f₀ ht).symm⟩

/-- Bilinear matrix-vector multiplication on `EuclideanSpace ℝ κ` is bounded. -/
lemma mulVecBilin {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] :
    IsBoundedBilinearMap ℝ
      (fun p : Matrix ι κ ℝ × EuclideanSpace ℝ κ ↦
        (EuclideanSpace.equiv ι ℝ).symm (p.1 *ᵥ p.2.ofLp)) :=
  { add_left := fun X Y v ↦ by ext i; simp [Matrix.add_mulVec]
    smul_left := fun c X v ↦ by ext i; simp [Matrix.smul_mulVec]
    add_right := fun X u v ↦ by ext i; simp [Matrix.mulVec_add]
    smul_right := fun c X v ↦ by ext i; simp [Matrix.mulVec_smul]
    bound := ⟨1, zero_lt_one, fun X v ↦ by simpa using Matrix.l2_opNorm_mulVec X v⟩ }

private noncomputable def mulVecRightCLM {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (x : EuclideanSpace ℝ κ) : Matrix ι κ ℝ →L[ℝ] EuclideanSpace ℝ ι :=
  ({ toFun := fun M ↦ (EuclideanSpace.equiv ι ℝ).symm (M *ᵥ x.ofLp)
     map_add' := fun M N ↦ mulVecBilin.add_left M N x
     map_smul' := fun c M ↦ mulVecBilin.smul_left c M x } :
    Matrix ι κ ℝ →ₗ[ℝ] EuclideanSpace ℝ ι).toContinuousLinearMap

private lemma ofLp_euclideanEquiv_symm {ι : Type*} (v : ι → ℝ) :
    ((EuclideanSpace.equiv ι ℝ).symm v).ofLp = v :=
  rfl

/-- Expresses `⟪x, M y⟫` in `EuclideanSpace ℝ ι` as the dot product `x ⬝ᵥ (M *ᵥ y)`. -/
lemma inner_toEuclideanLin_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    inner ℝ x (M.toEuclideanLin y) = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe,
    Matrix.inner_toEuclideanCLM]

/-- Adjoint identity `⟪M x, y⟫ = ⟪x, Mᵀ y⟫` in `EuclideanSpace ℝ ι`. -/
lemma inner_toEuclideanLin_transpose_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    inner ℝ (M.toEuclideanLin x) y = inner ℝ x (Mᵀ.toEuclideanLin y) := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.adjoint_toEuclideanCLM,
    ContinuousLinearMap.adjoint_inner_right]

/-- Characterization of real matrix positive semidefiniteness by symmetry and nonnegative
quadratic form on `EuclideanSpace ℝ ι`. -/
lemma posSemidef_iff_inner_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    M.PosSemidef ↔
      Mᵀ = M ∧ ∀ x : EuclideanSpace ℝ ι, 0 ≤ inner ℝ x (M.toEuclideanLin x) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h v ↦ ?_⟩
  · rw [inner_toEuclideanLin_dotProduct]; exact h x.ofLp
  · have hv := h ((EuclideanSpace.equiv ι ℝ).symm v)
    rwa [inner_toEuclideanLin_dotProduct] at hv

/-- Characterization of the Loewner order `M ≤ N` between symmetric real matrices by their
quadratic forms on `EuclideanSpace ℝ ι`. -/
lemma loewner_le_iff_inner_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℝ} (hM : Mᵀ = M) (hN : Nᵀ = N) :
    M ≤ N ↔
      ∀ x : EuclideanSpace ℝ ι,
        inner ℝ x (M.toEuclideanLin x) ≤ inner ℝ x (N.toEuclideanLin x) := by
  rw [Matrix.le_iff, posSemidef_iff_inner_toEuclideanLin]
  have hsym : (N - M)ᵀ = N - M := by rw [Matrix.transpose_sub, hN, hM]
  simp only [hsym, true_and, map_sub, LinearMap.sub_apply, inner_sub_right, sub_nonneg]

/-- Monotonicity of the `L²` operator norm under `0 ≤ M ≤ N` in the Loewner order. -/
lemma norm_le_of_posSemidef_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℝ} (hM : M.PosSemidef) (hMN : M ≤ N) : ‖M‖ ≤ ‖N‖ := by
  by_cases hne : Nonempty ι
  · let : Nonempty ι := hne
    rw [hM.l2_opNorm_eq_eigenvalues₀_zero]
    let idx := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))) ⟨0, Fintype.card_pos⟩
    let v : EuclideanSpace ℝ ι := hM.isHermitian.eigenvectorBasis idx
    have hv : ‖v‖ = 1 := hM.isHermitian.eigenvectorBasis.norm_eq_one idx
    have heig : M.toEuclideanLin v =
        (hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) • v := by
      have h0 : hM.isHermitian.eigenvalues idx =
          hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
        simp [Matrix.IsHermitian.eigenvalues, idx]
      rw [← h0]; apply WithLp.ofLp_injective 2
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul, v] using
        hM.isHermitian.mulVec_eigenvectorBasis idx
    have hM_sym : Mᵀ = M := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian
    have hN_sym : Nᵀ = N := by
      have hNM := (Matrix.le_iff.mp hMN).isHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_sub, hM_sym] at hNM
      exact sub_left_inj.mp hNM
    have hle := (loewner_le_iff_inner_toEuclideanLin hM_sym hN_sym).mp hMN v
    rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at hle
    calc hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
        ≤ inner ℝ v (N.toEuclideanLin v) := hle
      _ ≤ ‖v‖ * ‖N.toEuclideanLin v‖ := real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖N‖ * ‖v‖) := by gcongr; exact Matrix.l2_opNorm_mulVec N v
      _ = ‖N‖ := by rw [hv]; ring
  · rw [not_nonempty_iff] at hne; rw [Subsingleton.elim M N]

private lemma l2_opNorm_le_card_mul_entry_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hM : ∀ i j : ι, |M i j| ≤ ε) :
    ‖M‖ ≤ (Fintype.card ι : ℝ) * ε := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg _) hε) fun x ↦ ?_
  rw [Matrix.toEuclideanCLM_apply]
  have hsq : ‖M.toEuclideanLin x‖ ^ 2 ≤ ((Fintype.card ι : ℝ) * ε * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : ι, ‖(M *ᵥ x.ofLp) i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ε ^ 2 * ‖x‖ ^ 2 := by
      intro i
      rw [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (M i) x.ofLp
      have hsum_M : ∑ j : ι, M i j ^ 2 ≤ (Fintype.card ι : ℝ) * ε ^ 2 := by
        calc ∑ j : ι, M i j ^ 2
            ≤ ∑ _j : ι, ε ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
          _ = (Fintype.card ι : ℝ) * ε ^ 2 := by simp
      have hsum_x : ∑ j : ι, x.ofLp j ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
      rw [hsum_x] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hsum_M (sq_nonneg _))
    exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hε) (norm_nonneg _)) hsq

/-- Entrywise truncation of a matrix `M` to the closed interval `[-R, R]`, used to construct
globally Lipschitz truncations of the quadratic Riccati right-hand side. -/
@[expose]
noncomputable def clampMatrix {ι : Type*} (R : ℝ) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ max (-R) (min R (M i j))

/-- Definitional unfolding of `clampMatrix`. -/
theorem clampMatrix_def {ι : Type*} (R : ℝ) (M : Matrix ι ι ℝ) :
    clampMatrix R M = Matrix.of fun i j ↦ max (-R) (min R (M i j)) :=
  rfl

/-- `clampMatrix R M = M` whenever the `L²` operator norm of `M` is at most `R`. -/
lemma clampMatrix_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ℝ} {M : Matrix ι ι ℝ} (hM : ‖M‖ ≤ R) : clampMatrix R M = M := by
  ext i j
  have hij := abs_le.mp ((Matrix.norm_apply_le_l2_opNorm M i j).trans hM)
  simp [clampMatrix_def, min_eq_right hij.2, max_eq_right hij.1]

/-- Operator-norm bound on `clampMatrix R M` in terms of `Fintype.card ι` and `R ≥ 0`. -/
lemma norm_clampMatrix_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ℝ} (hR : 0 ≤ R) (M : Matrix ι ι ℝ) :
    ‖clampMatrix R M‖ ≤ (Fintype.card ι : ℝ) * R :=
  l2_opNorm_le_card_mul_entry_bound _ hR fun _ _ ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hR) (min_le_left _ _)⟩

/-- Global Lipschitz bound for `clampMatrix R` in the `L²` operator norm. -/
lemma norm_clampMatrix_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ℝ) (M N : Matrix ι ι ℝ) :
    ‖clampMatrix R M - clampMatrix R N‖ ≤ (Fintype.card ι : ℝ) * ‖M - N‖ := by
  refine l2_opNorm_le_card_mul_entry_bound _ (norm_nonneg _) fun i j ↦ ?_
  have hmin : |min R (M i j) - min R (N i j)| ≤ |M i j - N i j| := by
    rcases le_total R (M i j) with h1 | h1 <;> rcases le_total R (N i j) with h2 | h2
    · simp [min_eq_left h1, min_eq_left h2]
    · rw [min_eq_left h1, min_eq_right h2, abs_sub_le_iff]
      constructor <;> linarith [le_abs_self (M i j - N i j), neg_abs_le (M i j - N i j)]
    · rw [min_eq_right h1, min_eq_left h2, abs_sub_le_iff]
      constructor <;> linarith [le_abs_self (M i j - N i j), neg_abs_le (M i j - N i j)]
    · simp [min_eq_right h1, min_eq_right h2]
  change |max (-R) (min R (M i j)) - max (-R) (min R (N i j))| ≤ ‖M - N‖
  rw [max_comm (-R), max_comm (-R)]
  exact ((abs_max_sub_max_le_abs _ _ _).trans hmin).trans
    (Matrix.norm_apply_le_l2_opNorm (M - N) i j)

/-- Continuity of `clampMatrix R` on `Matrix ι ι ℝ`. -/
lemma continuous_clampMatrix {ι : Type*} (R : ℝ) :
    Continuous (clampMatrix (ι := ι) R) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_const.max (continuous_const.min ((continuous_apply j).comp (continuous_apply i)))

private noncomputable def traceCLM {ι : Type*} [Fintype ι] :
    Matrix ι ι ℝ →L[ℝ] ℝ :=
  (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap

/-- Interval integrability of the matrix trace `s ↦ (f s).trace`. -/
lemma intervalIntegrable_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s ↦ (f s).trace) volume a b := by
  simpa only [traceCLM, LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply] using
    ⟨(traceCLM (ι := ι)).integrable_comp hf.1, (traceCLM (ι := ι)).integrable_comp hf.2⟩

/-- Commutation of matrix trace with `intervalIntegral`. -/
lemma trace_intervalIntegral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ s in a..b, f s).trace = ∫ s in a..b, (f s).trace := by
  simpa only [traceCLM, LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply] using
    ((traceCLM (ι := ι)).intervalIntegral_comp_comm hf).symm

end Helpers

/-! ### 1. Differential Riccati Equation -/

section DifferentialRiccati

/-- Right-hand side of the shifted differential Riccati equation:
`F(s, P) = -((A(s) + ℒ I)ᵀ P + P (A(s) + ℒ I) - P B(s) B(s)ᵀ P + I)`. -/
@[expose]
def riccatiRHS {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ s : ℝ) (P : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  -((A s + ℒ • 1)ᵀ * P + P * (A s + ℒ • 1) - P * B s * (B s)ᵀ * P + 1)

/-- Definitional unfolding of `riccatiRHS`. -/
theorem riccatiRHS_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ s : ℝ) (P : Matrix ι ι ℝ) :
    riccatiRHS A B ℒ s P =
      -((A s + ℒ • 1)ᵀ * P + P * (A s + ℒ • 1) - P * B s * (B s)ᵀ * P + 1) :=
  rfl

/-- Evaluation formula for `riccatiRHS`. -/
theorem riccatiRHS_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ s : ℝ) (P : Matrix ι ι ℝ) :
    riccatiRHS A B ℒ s P =
      -((A s + ℒ • 1)ᵀ * P + P * (A s + ℒ • 1) - P * B s * (B s)ᵀ * P + 1) :=
  rfl

/-- Transpose symmetry of `riccatiRHS`: `(F(s, P))ᵀ = F(s, Pᵀ)`. -/
@[simp, grind =]
theorem transpose_riccatiRHS {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ s : ℝ) (P : Matrix ι ι ℝ) :
    (riccatiRHS A B ℒ s P)ᵀ = riccatiRHS A B ℒ s Pᵀ := by
  simp only [riccatiRHS_apply, Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.transpose_one,
    Matrix.mul_assoc]
  abel

/-- Carathéodory solution predicate for the differential Riccati equation on a compact interval
`[a, b]`: `S` is continuous on `[a, b]` and satisfies the backward integral equation
`S(t) = S(b) - ∫_t^b F(s, S(s)) ds` for all `t ∈ [a, b]`. -/
@[expose]
def IsRiccatiSolutionOn {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ : ℝ)
    (S : ℝ → Matrix ι ι ℝ) (a b : ℝ) : Prop :=
  ContinuousOn S (Icc a b) ∧
    ∀ t ∈ Icc a b, S t = S b - ∫ s in t..b, riccatiRHS A B ℒ s (S s)

/-- Definitional unfolding of `IsRiccatiSolutionOn`. -/
theorem isRiccatiSolutionOn_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ : ℝ)
    (S : ℝ → Matrix ι ι ℝ) (a b : ℝ) :
    IsRiccatiSolutionOn A B ℒ S a b ↔
      ContinuousOn S (Icc a b) ∧
        ∀ t ∈ Icc a b, S t = S b - ∫ s in t..b, riccatiRHS A B ℒ s (S s) :=
  Iff.rfl

@[simp, grind =]
theorem isRiccatiSolutionOn_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ : ℝ)
    (S : ℝ → Matrix ι ι ℝ) (a b : ℝ) :
    IsRiccatiSolutionOn A B ℒ S a b ↔
      ContinuousOn S (Icc a b) ∧
        ∀ t ∈ Icc a b, S t = S b - ∫ s in t..b, riccatiRHS A B ℒ s (S s) :=
  Iff.rfl

/-- Local bounded measurability of the Riccati right-hand side `s ↦ riccatiRHS A B ℒ s (S s)`. -/
lemma isLocallyBoundedMeasurable_riccatiRHS {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    {S : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A)
    (hB : IsLocallyBoundedMeasurable B) (hS : IsLocallyBoundedMeasurable S) (ℒ : ℝ) :
    IsLocallyBoundedMeasurable (fun s ↦ riccatiRHS A B ℒ s (S s)) := by
  have hAℒ : IsLocallyBoundedMeasurable (fun s ↦ A s + ℒ • 1) :=
    hA.add (isLocallyBoundedMeasurable_const _)
  have h1 := isLocallyBoundedMeasurable_mul (isLocallyBoundedMeasurable_transpose hAℒ) hS
  have h2 := isLocallyBoundedMeasurable_mul hS hAℒ
  have h3 := isLocallyBoundedMeasurable_mul
    (isLocallyBoundedMeasurable_mul (isLocallyBoundedMeasurable_mul hS hB)
      (isLocallyBoundedMeasurable_transpose hB)) hS
  exact ((h1.add h2).sub h3).add (isLocallyBoundedMeasurable_const _) |>.neg

/-- Integrability on `[a, b]` of `s ↦ riccatiRHS A B ℒ s (S s)` for continuous `S` on `[a, b]`.
-/
lemma integrableOn_riccatiRHS_of_continuousOn {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    {S : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (hS : ContinuousOn S (Icc a b)) (ℒ : ℝ) :
    IntegrableOn (fun s ↦ riccatiRHS A B ℒ s (S s)) (Icc a b) := by
  obtain ⟨S_ext, hS_ext, hEq⟩ := integrableOn_Icc_of_continuousOn hab hS
  exact (isLocallyBoundedMeasurable_riccatiRHS hA hB hS_ext ℒ |>.integrableOn_Icc a b).congr_fun
    (fun s hs ↦ by simp only [hEq hs]) measurableSet_Icc

/-- Equivalence between the integral Riccati equation and absolute continuity with almost
everywhere differentiability on `[a, b]`. -/
theorem isRiccatiSolutionOn_iff_absolutelyContinuousOnInterval {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {ℒ : ℝ}
    {S : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B) :
    IsRiccatiSolutionOn A B ℒ S a b ↔
      AbsolutelyContinuousOnInterval S a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt S (riccatiRHS A B ℒ t (S t)) t := by
  constructor
  · rintro ⟨hcont, hint⟩
    exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      hab (integrableOn_riccatiRHS_of_continuousOn hab hA hB hcont ℒ)).mpr hint
  · rintro ⟨hac, hderiv⟩
    have hcont : ContinuousOn S (Icc a b) := by
      simpa only [uIcc_of_le hab] using hac.continuousOn
    exact ⟨hcont,
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        hab (integrableOn_riccatiRHS_of_continuousOn hab hA hB hcont ℒ)).mp ⟨hac, hderiv⟩⟩

/-- Restriction of a Riccati solution on `[a, b]` to a subinterval `[c, d] ⊆ [a, b]`. -/
theorem IsRiccatiSolutionOn.mono {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    {ℒ : ℝ} {S : ℝ → Matrix ι ι ℝ} {a b c d : ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (hS : IsRiccatiSolutionOn A B ℒ S a b) (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) :
    IsRiccatiSolutionOn A B ℒ S c d := by
  have hab : a ≤ b :=
    (hsub (left_mem_Icc.mpr hcd)).1.trans (hcd.trans (hsub (right_mem_Icc.mpr hcd)).2)
  have hint := integrableOn_riccatiRHS_of_continuousOn hab hA hB hS.1 ℒ
  refine ⟨hS.1.mono hsub, fun t ht ↦ ?_⟩
  have ht_ab : t ∈ Icc a b := hsub ht
  have hd_ab : d ∈ Icc a b := hsub (right_mem_Icc.mpr hcd)
  have hi_td : IntervalIntegrable (fun s ↦ riccatiRHS A B ℒ s (S s)) volume t d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (hint.mono_set (Icc_subset_Icc ht_ab.1 hd_ab.2))
  have hi_db : IntervalIntegrable (fun s ↦ riccatiRHS A B ℒ s (S s)) volume d b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hd_ab.2).mpr
      (hint.mono_set (Icc_subset_Icc hd_ab.1 le_rfl))
  rw [hS.2 t ht_ab, hS.2 d hd_ab, ← intervalIntegral.integral_add_adjacent_intervals hi_td hi_db]
  abel

/-- Pointwise transpose of a Riccati solution is again a Riccati solution. -/
theorem IsRiccatiSolutionOn.transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    {ℒ : ℝ} {S : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (hS : IsRiccatiSolutionOn A B ℒ S a b) :
    IsRiccatiSolutionOn A B ℒ (fun t ↦ (S t)ᵀ) a b := by
  let tCLM : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
    ({ toFun := Matrix.transpose
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ).toContinuousLinearMap
  refine ⟨tCLM.continuous.comp_continuousOn hS.1, fun t ht ↦ ?_⟩
  dsimp only
  have hint : IntervalIntegrable (fun s ↦ riccatiRHS A B ℒ s (S s)) volume t b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      ((integrableOn_riccatiRHS_of_continuousOn hab hA hB hS.1 ℒ).mono_set
        (Icc_subset_Icc ht.1 le_rfl))
  rw [hS.2 t ht, Matrix.transpose_sub, transpose_intervalIntegral hint]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ transpose_riccatiRHS A B ℒ s (S s)

/-- Global Carathéodory solution predicate for the differential Riccati equation on `ℝ`. -/
@[expose]
def IsRiccatiSolution {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ : ℝ)
    (S : ℝ → Matrix ι ι ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → IsRiccatiSolutionOn A B ℒ S a b

/-- Definitional unfolding of `IsRiccatiSolution`. -/
theorem isRiccatiSolution_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ : ℝ)
    (S : ℝ → Matrix ι ι ℝ) :
    IsRiccatiSolution A B ℒ S ↔ ∀ a b : ℝ, a ≤ b → IsRiccatiSolutionOn A B ℒ S a b :=
  Iff.rfl

@[simp, grind =]
theorem isRiccatiSolution_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (ℒ : ℝ)
    (S : ℝ → Matrix ι ι ℝ) :
    IsRiccatiSolution A B ℒ S ↔ ∀ a b : ℝ, a ≤ b → IsRiccatiSolutionOn A B ℒ S a b :=
  Iff.rfl

/-- Every global Riccati solution is continuous on `ℝ`. -/
theorem continuous_of_isRiccatiSolution {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {ℒ : ℝ} {S : ℝ → Matrix ι ι ℝ}
    (hS : IsRiccatiSolution A B ℒ S) : Continuous S :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hS (t - 1) (t + 1) (by linarith)).1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Every global Riccati solution is absolutely continuous on every compact interval `[a, b]`. -/
theorem absolutelyContinuousOnInterval_of_isRiccatiSolution {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {ℒ : ℝ} {S : ℝ → Matrix ι ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (hS : IsRiccatiSolution A B ℒ S) (a b : ℝ) :
    AbsolutelyContinuousOnInterval S a b := by
  rcases le_total a b with hab | hba
  · exact ((isRiccatiSolutionOn_iff_absolutelyContinuousOnInterval hab hA hB).mp
      (hS a b hab)).1
  · exact ((isRiccatiSolutionOn_iff_absolutelyContinuousOnInterval hba hA hB).mp
      (hS b a hba)).1.symm

/-- Every global Riccati solution satisfies the differential Riccati equation almost everywhere
on `ℝ`. -/
theorem ae_hasDerivAt_of_isRiccatiSolution {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    {ℒ : ℝ} {S : ℝ → Matrix ι ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (hS : IsRiccatiSolution A B ℒ S) :
    ∀ᵐ t, HasDerivAt S (riccatiRHS A B ℒ t (S t)) t := by
  have hN : ∀ N : ℕ, ∀ᵐ t, t ∈ Ioo (-N : ℝ) N →
      HasDerivAt S (riccatiRHS A B ℒ t (S t)) t := by
    intro N
    have hle : (-N : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hae := ((isRiccatiSolutionOn_iff_absolutelyContinuousOnInterval hle hA hB).mp
      (hS (-N : ℝ) N hle)).2
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with t ht ht_mem
    exact ht (Ioo_subset_Icc_self ht_mem)
  filter_upwards [ae_all_iff.mpr hN] with t ht
  obtain ⟨N, _⟩ := exists_nat_gt |t|
  exact ht N ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

end DifferentialRiccati

/-! ### 2. Completion-of-Squares LQR Identity -/

section CompletionOfSquares

/-- Shifted state-energy observability Gramian
`Y(a, b) = ∫_a^b Φ_{A + ℒ I}(s, a)ᵀ Φ_{A + ℒ I}(s, a) ds`. -/
@[expose]
noncomputable def stateEnergyGramian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (ℒ a b : ℝ) : Matrix ι ι ℝ :=
  ∫ s in a..b,
    (transitionMatrix (fun r ↦ A r + ℒ • 1) s a)ᵀ *
      transitionMatrix (fun r ↦ A r + ℒ • 1) s a

/-- Definitional unfolding of `stateEnergyGramian`. -/
theorem stateEnergyGramian_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (ℒ a b : ℝ) :
    stateEnergyGramian A ℒ a b =
      ∫ s in a..b,
        (transitionMatrix (fun r ↦ A r + ℒ • 1) s a)ᵀ *
          transitionMatrix (fun r ↦ A r + ℒ • 1) s a :=
  rfl

/-- Evaluation formula for `stateEnergyGramian`. -/
theorem stateEnergyGramian_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (ℒ a b : ℝ) :
    stateEnergyGramian A ℒ a b =
      ∫ s in a..b,
        (transitionMatrix (fun r ↦ A r + ℒ • 1) s a)ᵀ *
          transitionMatrix (fun r ↦ A r + ℒ • 1) s a :=
  rfl

/-- `stateEnergyGramian A ℒ a b` equals the observability Gramian of `(A + ℒ I, I)`. -/
theorem stateEnergyGramian_eq_obsGramian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (ℒ a b : ℝ) :
    stateEnergyGramian A ℒ a b =
      obsGramian (fun r ↦ A r + ℒ • 1) (fun _ : ℝ ↦ (1 : Matrix ι ι ℝ)) a b := by
  rw [stateEnergyGramian_def, obsGramian_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [Matrix.transpose_one, Matrix.mul_one]

/-- Symmetry of `stateEnergyGramian`: `(Y(a, b))ᵀ = Y(a, b)`. -/
@[simp, grind =]
theorem transpose_stateEnergyGramian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (ℒ a b : ℝ) :
    (stateEnergyGramian A ℒ a b)ᵀ = stateEnergyGramian A ℒ a b := by
  have hAℒ := hA.add (isLocallyBoundedMeasurable_const (ℒ • (1 : Matrix ι ι ℝ)))
  have hint := (isLocallyBoundedMeasurable_mul
    (isLocallyBoundedMeasurable_transpose (isLocallyBoundedMeasurable_transitionMatrix_left hAℒ a))
    (isLocallyBoundedMeasurable_transitionMatrix_left hAℒ a)).intervalIntegrable a b
  rw [stateEnergyGramian_def, transpose_intervalIntegral hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Positive semidefiniteness of `stateEnergyGramian A ℒ a b` for `a ≤ b`. -/
theorem posSemidef_stateEnergyGramian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (ℒ : ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    (stateEnergyGramian A ℒ a b).PosSemidef := by
  rw [stateEnergyGramian_eq_obsGramian]
  exact posSemidef_obsGramian (hA.add (isLocallyBoundedMeasurable_const _))
    (isLocallyBoundedMeasurable_const _) hab

/-- Quadratic-form formula for `stateEnergyGramian`:
`⟪x, Y(a, b) x⟫ = ∫_a^b ‖Φ_{A + ℒ I}(s, a) x‖² ds`. -/
theorem inner_toEuclideanLin_stateEnergyGramian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) (ℒ a b : ℝ)
    (x : EuclideanSpace ℝ ι) :
    inner ℝ x ((stateEnergyGramian A ℒ a b).toEuclideanLin x) =
      ∫ s in a..b, ‖(EuclideanSpace.equiv ι ℝ).symm
        (transitionMatrix (fun r ↦ A r + ℒ • 1) s a *ᵥ x.ofLp)‖ ^ 2 := by
  rw [stateEnergyGramian_eq_obsGramian, inner_toEuclideanLin_obsGramian
    (hA.add (isLocallyBoundedMeasurable_const _)) (isLocallyBoundedMeasurable_const _) a b x]
  exact intervalIntegral.integral_congr fun s _ ↦ by simp only [Matrix.one_mulVec]

/-- **Completion-of-squares LQR identity** for any symmetric Carathéodory solution `S` of the
shifted differential Riccati equation and any controlled trajectory `z` on `[a, b]`. -/
theorem riccati_completion_of_squares {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {ℒ : ℝ}
    {S : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (hS : IsRiccatiSolutionOn A B ℒ S a b)
    (hS_sym : ∀ t ∈ Icc a b, (S t)ᵀ = S t)
    {z : ℝ → EuclideanSpace ℝ ι} {u : ℝ → EuclideanSpace ℝ κ}
    (hu : IsLocallyBoundedMeasurable u) (hz_cont : ContinuousOn z (Icc a b))
    (hz_sol : ∀ t ∈ Icc a b,
      z t = z a + ∫ s in a..t,
        (EuclideanSpace.equiv ι ℝ).symm ((A s + ℒ • 1) *ᵥ (z s).ofLp + B s *ᵥ (u s).ofLp)) :
    ∀ t ∈ Icc a b,
      inner ℝ (z t) ((S t).toEuclideanLin (z t)) =
        inner ℝ (z b) ((S b).toEuclideanLin (z b)) +
          ∫ s in t..b,
            (‖z s‖ ^ 2 + ‖u s‖ ^ 2 -
              ‖(EuclideanSpace.equiv κ ℝ).symm
                ((u s).ofLp + (B s)ᵀ *ᵥ (S s *ᵥ (z s).ofLp))‖ ^ 2) := by
  obtain ⟨hS_ac, hS_deriv⟩ :=
    (isRiccatiSolutionOn_iff_absolutelyContinuousOnInterval hab hA hB).mp hS
  obtain ⟨z_ext, hz_ext, hz_eq⟩ := integrableOn_Icc_of_continuousOn hab hz_cont
  let Aℒ : ℝ → Matrix ι ι ℝ := fun s ↦ A s + ℒ • 1
  have hAℒ : IsLocallyBoundedMeasurable Aℒ := hA.add (isLocallyBoundedMeasurable_const _)
  let g : ℝ → EuclideanSpace ℝ ι := fun s ↦
    (EuclideanSpace.equiv ι ℝ).symm (Aℒ s *ᵥ (z s).ofLp + B s *ᵥ (u s).ofLp)
  have hg_int : IntegrableOn g (Icc a b) := by
    have hg_ext : IsLocallyBoundedMeasurable (fun s ↦
        (EuclideanSpace.equiv ι ℝ).symm (Aℒ s *ᵥ (z_ext s).ofLp + B s *ᵥ (u s).ofLp)) := by
      simpa only [map_add] using (isLocallyBoundedMeasurable_mulVec hAℒ hz_ext).add
        (isLocallyBoundedMeasurable_mulVec hB hu)
    exact (hg_ext.integrableOn_Icc a b).congr_fun
      (fun s hs ↦ by simp only [g, hz_eq hs]) measurableSet_Icc
  obtain ⟨hz_ac, hz_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab hg_int).mpr hz_sol
  let L : Matrix ι ι ℝ →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    ({ toFun := fun M ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M
       map_add' := fun M N ↦ map_add (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) M N
       map_smul' := fun c M ↦ map_smul (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) c M } :
      Matrix ι ι ℝ →ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)).toContinuousLinearMap
  let V : ℝ → ℝ := fun s ↦ inner ℝ (z s) ((S s).toEuclideanLin (z s))
  have hV_ac : AbsolutelyContinuousOnInterval V a b := by
    have hSz_ac : AbsolutelyContinuousOnInterval (fun s ↦ (L (S s)) (z s)) a b :=
      ((L.lipschitzWith.comp_absolutelyContinuousOnInterval hS_ac).prodMk hz_ac).comp_of_contDiffAt
        (φ := fun p : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦
          p.1 p.2)
        fun _ _ ↦ isBoundedBilinearMap_apply.contDiff.contDiffAt.of_le le_top
    exact (hz_ac.prodMk hSz_ac).comp_of_contDiffAt
      (φ := fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ inner ℝ q.1 q.2)
      fun _ _ ↦ contDiff_inner.contDiffAt.of_le le_top
  intro t ht
  have hsub_tb : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
  have hV_ac_tb : AbsolutelyContinuousOnInterval V t b :=
    hV_ac.mono (by rw [uIcc_of_le ht.2, uIcc_of_le hab]; exact hsub_tb)
  have hftc : ∫ s in t..b, deriv V s = V b - V t := hV_ac_tb.integral_deriv_eq_sub
  let integrand : ℝ → ℝ := fun s ↦
    ‖z s‖ ^ 2 + ‖u s‖ ^ 2 -
      ‖(EuclideanSpace.equiv κ ℝ).symm ((u s).ofLp + (B s)ᵀ *ᵥ (S s *ᵥ (z s).ofLp))‖ ^ 2
  have hae_deriv : ∀ᵐ s, s ∈ uIoc t b → deriv V s = -integrand s := by
    rw [uIoc_of_le ht.2]
    have hS_tb := (ae_restrict_iff' measurableSet_Icc).mp
      (ae_restrict_of_ae_restrict_of_subset hsub_tb hS_deriv)
    have hz_tb := (ae_restrict_iff' measurableSet_Icc).mp
      (ae_restrict_of_ae_restrict_of_subset hsub_tb hz_deriv)
    filter_upwards [hS_tb, hz_tb] with s hsS hsz hs_mem
    have hs_Icc : s ∈ Icc a b := hsub_tb (Ioc_subset_Icc_self hs_mem)
    have hSz_deriv : HasDerivAt (fun r ↦ (L (S r)) (z r))
        ((L (riccatiRHS A B ℒ s (S s))) (z s) + (L (S s)) (g s)) s :=
      (L.hasFDerivAt.comp_hasDerivAt s (hsS (Ioc_subset_Icc_self hs_mem))).clm_apply
        (hsz (Ioc_subset_Icc_self hs_mem))
    have hV_s : HasDerivAt V
        (inner ℝ (z s) ((riccatiRHS A B ℒ s (S s)).toEuclideanLin (z s) +
            (S s).toEuclideanLin (g s)) +
          inner ℝ (g s) ((S s).toEuclideanLin (z s))) s := by
      simpa only [V, L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.toEuclideanCLM_apply] using (hsz (Ioc_subset_Icc_self hs_mem)).inner ℝ hSz_deriv
    rw [hV_s.deriv]
    have hsym : (S s)ᵀ = S s := hS_sym s hs_Icc
    set zs := z s; set us := u s; set Ss := S s; set As := Aℒ s; set Bs := B s
    set ws : EuclideanSpace ℝ κ := (EuclideanSpace.equiv κ ℝ).symm (Bsᵀ *ᵥ (Ss *ᵥ zs.ofLp))
    have h12 : inner ℝ (g s) (Ss.toEuclideanLin zs) = inner ℝ zs (Ss.toEuclideanLin (g s)) := by
      rw [real_inner_comm, inner_toEuclideanLin_transpose_left, hsym]
    have hSg : inner ℝ zs (Ss.toEuclideanLin (g s)) =
        zs.ofLp ⬝ᵥ (Ss *ᵥ (As *ᵥ zs.ofLp)) + zs.ofLp ⬝ᵥ (Ss *ᵥ (Bs *ᵥ us.ofLp)) := by
      rw [inner_toEuclideanLin_dotProduct]
      simp only [g, As, Bs, zs, us, ofLp_euclideanEquiv_symm, Matrix.mulVec_add, dotProduct_add]
    have hric : inner ℝ zs ((riccatiRHS A B ℒ s Ss).toEuclideanLin zs) =
        -(zs.ofLp ⬝ᵥ (Asᵀ *ᵥ (Ss *ᵥ zs.ofLp))) - zs.ofLp ⬝ᵥ (Ss *ᵥ (As *ᵥ zs.ofLp)) +
          zs.ofLp ⬝ᵥ (Ss *ᵥ (Bs *ᵥ (Bsᵀ *ᵥ (Ss *ᵥ zs.ofLp)))) -
          zs.ofLp ⬝ᵥ zs.ofLp := by
      rw [inner_toEuclideanLin_dotProduct, riccatiRHS_apply]
      change zs.ofLp ⬝ᵥ (-(Asᵀ * Ss + Ss * As - Ss * Bs * Bsᵀ * Ss + 1) *ᵥ zs.ofLp) = _
      simp only [Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_neg, dotProduct_add, dotProduct_sub]
      ring
    have hAs_comm : zs.ofLp ⬝ᵥ (Asᵀ *ᵥ (Ss *ᵥ zs.ofLp)) =
        zs.ofLp ⬝ᵥ (Ss *ᵥ (As *ᵥ zs.ofLp)) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm,
        ← hsym, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hsym]
    have hw_norm : ‖ws‖ ^ 2 = zs.ofLp ⬝ᵥ (Ss *ᵥ (Bs *ᵥ (Bsᵀ *ᵥ (Ss *ᵥ zs.ofLp)))) := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [ws, star_trivial, ofLp_euclideanEquiv_symm]
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
        ← hsym, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hsym]
    have hwu_inner : inner ℝ ws us = zs.ofLp ⬝ᵥ (Ss *ᵥ (Bs *ᵥ us.ofLp)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [ws, star_trivial, ofLp_euclideanEquiv_symm]
      rw [dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
        ← hsym, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hsym]
    have hz_norm : ‖zs‖ ^ 2 = zs.ofLp ⬝ᵥ zs.ofLp := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
    have huw_norm : ‖(EuclideanSpace.equiv κ ℝ).symm (us.ofLp + Bsᵀ *ᵥ (Ss *ᵥ zs.ofLp))‖ ^ 2 =
        ‖us‖ ^ 2 + 2 * inner ℝ ws us + ‖ws‖ ^ 2 := by
      have heq : (EuclideanSpace.equiv κ ℝ).symm (us.ofLp + Bsᵀ *ᵥ (Ss *ᵥ zs.ofLp)) = us + ws := by
        ext i; simp [ws]
      rw [heq, norm_add_sq_real, real_inner_comm us ws]
    rw [inner_add_right, h12, hSg, hric, hAs_comm]
    dsimp only [integrand]
    rw [huw_norm, hw_norm, hwu_inner, hz_norm]
    ring
  rw [intervalIntegral.integral_congr_ae hae_deriv, intervalIntegral.integral_neg] at hftc
  change V t = V b + ∫ s in t..b, integrand s
  linarith

private lemma exists_closedLoop_trajectory {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {ℒ : ℝ}
    {S : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (hS : ContinuousOn S (Icc a b)) {t₀ : ℝ}
    (x₀ : EuclideanSpace ℝ ι) :
    ∃ (z : ℝ → EuclideanSpace ℝ ι) (u : ℝ → EuclideanSpace ℝ κ),
      IsLocallyBoundedMeasurable u ∧ ContinuousOn z (Icc a b) ∧ z t₀ = x₀ ∧
      (∀ s ∈ Icc a b, u s = (EuclideanSpace.equiv κ ℝ).symm (-((B s)ᵀ *ᵥ (S s *ᵥ (z s).ofLp)))) ∧
      (∀ t ∈ Icc a b,
        z t = z a + ∫ s in a..t,
          (EuclideanSpace.equiv ι ℝ).symm ((A s + ℒ • 1) *ᵥ (z s).ofLp + B s *ᵥ (u s).ofLp)) := by
  obtain ⟨S_ext, hS_ext, hS_eq⟩ := integrableOn_Icc_of_continuousOn hab hS
  let A_cl : ℝ → Matrix ι ι ℝ := fun r ↦ A r + ℒ • 1 - B r * (B r)ᵀ * S_ext r
  have hA_cl : IsLocallyBoundedMeasurable A_cl :=
    (hA.add (isLocallyBoundedMeasurable_const _)).sub
      (isLocallyBoundedMeasurable_mul
        (isLocallyBoundedMeasurable_mul hB (isLocallyBoundedMeasurable_transpose hB)) hS_ext)
  let z : ℝ → EuclideanSpace ℝ ι := fun s ↦ mulVecRightCLM x₀ (transitionMatrix A_cl s t₀)
  let u : ℝ → EuclideanSpace ℝ κ :=
    fun s ↦ (EuclideanSpace.equiv κ ℝ).symm (-((B s)ᵀ *ᵥ (S_ext s *ᵥ (z s).ofLp)))
  have hz_cont : Continuous z :=
    (mulVecRightCLM x₀).continuous.comp (continuous_transitionMatrix_left hA_cl t₀)
  have hu_loc : IsLocallyBoundedMeasurable u :=
    (isLocallyBoundedMeasurable_mulVec (isLocallyBoundedMeasurable_transpose hB)
      (isLocallyBoundedMeasurable_mulVec hS_ext
        (isLocallyBoundedMeasurable_of_continuous hz_cont))).neg
  refine ⟨z, u, hu_loc, hz_cont.continuousOn, ?_, fun s hs ↦ by simp only [u, hS_eq hs],
    fun t ht ↦ ?_⟩
  · simp [z, mulVecRightCLM, transitionMatrix_self hA_cl t₀]
  · have hint : IntervalIntegrable (fun s ↦ A_cl s * transitionMatrix A_cl s t₀) volume a t :=
      (isLocallyBoundedMeasurable_mul hA_cl
        (isLocallyBoundedMeasurable_transitionMatrix_left hA_cl t₀)).intervalIntegrable a t
    have hΦ := congrArg (mulVecRightCLM x₀) (transitionMatrix_eq_add_integral hA_cl t₀ a t)
    rw [map_add, ← (mulVecRightCLM x₀).intervalIntegral_comp_comm hint] at hΦ
    change z t = z a + ∫ s in a..t, (mulVecRightCLM x₀) (A_cl s * transitionMatrix A_cl s t₀) at hΦ
    rw [hΦ]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [mulVecRightCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, A_cl, u, z, ← Matrix.mulVec_mulVec]
    congr 1
    change (A s + ℒ • 1 - B s * (B s)ᵀ * S_ext s) *ᵥ (transitionMatrix A_cl s t₀ *ᵥ x₀.ofLp) =
      (A s + ℒ • 1) *ᵥ (transitionMatrix A_cl s t₀ *ᵥ x₀.ofLp) +
        B s *ᵥ (-((B s)ᵀ *ᵥ (S_ext s *ᵥ (transitionMatrix A_cl s t₀ *ᵥ x₀.ofLp))))
    rw [Matrix.sub_mulVec, Matrix.mulVec_neg, sub_eq_add_neg]
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]

/-- Optimal closed-loop LQR value identity along the feedback trajectory `u = -Bᵀ S z`. -/
theorem riccati_optimal_cost_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {ℒ : ℝ}
    {S : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (hS : IsRiccatiSolutionOn A B ℒ S a b)
    (hS_sym : ∀ t ∈ Icc a b, (S t)ᵀ = S t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (x₀ : EuclideanSpace ℝ ι) :
    ∃ (z : ℝ → EuclideanSpace ℝ ι) (u : ℝ → EuclideanSpace ℝ κ),
      IsLocallyBoundedMeasurable u ∧ ContinuousOn z (Icc a b) ∧ z t₀ = x₀ ∧
      (∀ s ∈ Icc a b, u s = (EuclideanSpace.equiv κ ℝ).symm (-((B s)ᵀ *ᵥ (S s *ᵥ (z s).ofLp)))) ∧
      (∀ t ∈ Icc a b,
        z t = z a + ∫ s in a..t,
          (EuclideanSpace.equiv ι ℝ).symm ((A s + ℒ • 1) *ᵥ (z s).ofLp + B s *ᵥ (u s).ofLp)) ∧
      inner ℝ x₀ ((S t₀).toEuclideanLin x₀) =
        inner ℝ (z b) ((S b).toEuclideanLin (z b)) +
          ∫ s in t₀..b, (‖z s‖ ^ 2 + ‖u s‖ ^ 2) := by
  obtain ⟨z, u, hu, hz_cont, hzt₀, hu_eq, hz_sol⟩ :=
    exists_closedLoop_trajectory hab hA hB hS.1 (t₀ := t₀) x₀
  refine ⟨z, u, hu, hz_cont, hzt₀, hu_eq, hz_sol, ?_⟩
  have hcomp := riccati_completion_of_squares hab hA hB hS hS_sym hu hz_cont hz_sol t₀ ht₀
  rw [hzt₀] at hcomp
  rw [hcomp]
  congr 1
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
  rw [uIoc_of_le ht₀.2, mem_Ioc] at hs
  rw [hu_eq s ⟨ht₀.1.trans hs.1.le, hs.2⟩]
  simp

/-- Backward propagation of positive semidefiniteness for symmetric Riccati solutions:
if `S(b)` is positive semidefinite, then `S(t)` is positive semidefinite for all `t ∈ [a, b]`. -/
theorem posSemidef_of_isRiccatiSolutionOn {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {ℒ : ℝ}
    {S : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (hS : IsRiccatiSolutionOn A B ℒ S a b)
    (hS_sym : ∀ t ∈ Icc a b, (S t)ᵀ = S t) (hSb : (S b).PosSemidef) :
    ∀ t ∈ Icc a b, (S t).PosSemidef := by
  intro t ht
  rw [posSemidef_iff_inner_toEuclideanLin]
  refine ⟨hS_sym t ht, fun x ↦ ?_⟩
  obtain ⟨z, u, _, _, _, _, _, hcost⟩ := riccati_optimal_cost_eq hab hA hB hS hS_sym ht x
  rw [hcost]
  exact add_nonneg (inner_nonneg_of_posSemidef hSb (z b))
    (intervalIntegral.integral_nonneg ht.2 fun s _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Zero-control quadratic-form upper bound for symmetric Riccati solutions on `[a, b]`. -/
theorem inner_toEuclideanLin_le_of_isRiccatiSolutionOn {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {ℒ : ℝ}
    {S : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (hS : IsRiccatiSolutionOn A B ℒ S a b)
    (hS_sym : ∀ t ∈ Icc a b, (S t)ᵀ = S t)
    {t : ℝ} (ht : t ∈ Icc a b) (x : EuclideanSpace ℝ ι) :
    inner ℝ x ((S t).toEuclideanLin x) ≤
      inner ℝ ((EuclideanSpace.equiv ι ℝ).symm
        (transitionMatrix (fun r ↦ A r + ℒ • 1) b t *ᵥ x.ofLp))
        ((S b).toEuclideanLin ((EuclideanSpace.equiv ι ℝ).symm
          (transitionMatrix (fun r ↦ A r + ℒ • 1) b t *ᵥ x.ofLp))) +
      inner ℝ x ((stateEnergyGramian A ℒ t b).toEuclideanLin x) := by
  let Aℒ : ℝ → Matrix ι ι ℝ := fun r ↦ A r + ℒ • 1
  have hAℒ : IsLocallyBoundedMeasurable Aℒ := hA.add (isLocallyBoundedMeasurable_const _)
  let z : ℝ → EuclideanSpace ℝ ι := fun s ↦ mulVecRightCLM x (transitionMatrix Aℒ s t)
  let u : ℝ → EuclideanSpace ℝ κ := fun _ ↦ 0
  have hz_cont : Continuous z :=
    (mulVecRightCLM x).continuous.comp (continuous_transitionMatrix_left hAℒ t)
  have hz_sol : ∀ r ∈ Icc a b,
      z r = z a + ∫ s in a..r,
        (EuclideanSpace.equiv ι ℝ).symm ((A s + ℒ • 1) *ᵥ (z s).ofLp + B s *ᵥ (u s).ofLp) := by
    intro r _
    have hint : IntervalIntegrable (fun s ↦ Aℒ s * transitionMatrix Aℒ s t) volume a r :=
      (isLocallyBoundedMeasurable_mul hAℒ
        (isLocallyBoundedMeasurable_transitionMatrix_left hAℒ t)).intervalIntegrable a r
    have hΦ := congrArg (mulVecRightCLM x) (transitionMatrix_eq_add_integral hAℒ t a r)
    rw [map_add, ← (mulVecRightCLM x).intervalIntegral_comp_comm hint] at hΦ
    change z r = z a + ∫ s in a..r, (mulVecRightCLM x) (Aℒ s * transitionMatrix Aℒ s t) at hΦ
    rw [hΦ]
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by
      simp [mulVecRightCLM, u, z, Aℒ, ← Matrix.mulVec_mulVec]
  have hcomp := riccati_completion_of_squares hab hA hB hS hS_sym
    (isLocallyBoundedMeasurable_const (0 : EuclideanSpace ℝ κ)) hz_cont.continuousOn hz_sol t ht
  have hzt : z t = x := by simp [z, mulVecRightCLM, transitionMatrix_self hAℒ t]
  have hzb : z b = (EuclideanSpace.equiv ι ℝ).symm
      (transitionMatrix (fun r ↦ A r + ℒ • 1) b t *ᵥ x.ofLp) := rfl
  rw [hzt, hzb] at hcomp
  rw [hcomp, inner_toEuclideanLin_stateEnergyGramian hA ℒ t b x]
  gcongr
  obtain ⟨S_ext, hS_ext, hS_eq⟩ := integrableOn_Icc_of_continuousOn hab hS.1
  have hloc := isLocallyBoundedMeasurable_mulVec (isLocallyBoundedMeasurable_transpose hB)
    (isLocallyBoundedMeasurable_mulVec hS_ext (isLocallyBoundedMeasurable_of_continuous hz_cont))
  have hloc_sq : IsLocallyBoundedMeasurable (fun s ↦ ‖(EuclideanSpace.equiv κ ℝ).symm
      ((B s)ᵀ *ᵥ (S_ext s *ᵥ (z s).ofLp))‖ ^ 2) := by
    simpa only [sq, smul_eq_mul, ofLp_euclideanEquiv_symm] using hloc.norm.smul_fun hloc.norm
  have hint_pos : IntervalIntegrable
      (fun s ↦ ‖(EuclideanSpace.equiv κ ℝ).symm
        ((u s).ofLp + (B s)ᵀ *ᵥ (S s *ᵥ (z s).ofLp))‖ ^ 2) volume t b := by
    refine (hloc_sq.intervalIntegrable t b).congr fun s hs ↦ ?_
    rw [uIoc_of_le ht.2, mem_Ioc] at hs
    simp [u, hS_eq ⟨ht.1.trans hs.1.le, hs.2⟩]
  have hzn := (isLocallyBoundedMeasurable_of_continuous hz_cont).norm
  have hzn_sq : IsLocallyBoundedMeasurable (fun s ↦ ‖z s‖ ^ 2) := by
    simpa only [sq, smul_eq_mul] using hzn.smul_fun hzn
  have hint_z : IntervalIntegrable (fun s ↦ ‖z s‖ ^ 2) volume t b :=
    hzn_sq.intervalIntegrable t b
  have hint_u : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume t b := by
    simp [u]
  refine intervalIntegral.integral_mono_on ht.2 ((hint_z.add hint_u).sub hint_pos) hint_z
    fun s _ ↦ ?_
  change ‖z s‖ ^ 2 + ‖(0 : EuclideanSpace ℝ κ)‖ ^ 2 -
      ‖(EuclideanSpace.equiv κ ℝ).symm
        ((0 : EuclideanSpace ℝ κ).ofLp + (B s)ᵀ *ᵥ (S s *ᵥ (z s).ofLp))‖ ^ 2 ≤ ‖z s‖ ^ 2
  simp only [norm_zero, zero_pow two_ne_zero, add_zero, sub_le_self_iff, sq_nonneg]

/-- State-energy Gramian Loewner upper bound when `S(b) = 0`:
for `t ∈ [a, b]`, `S(t) ≤ stateEnergyGramian A ℒ t b`. -/
theorem le_stateEnergyGramian_of_isRiccatiSolutionOn {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {ℒ : ℝ}
    {S : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (hS : IsRiccatiSolutionOn A B ℒ S a b)
    (hS_sym : ∀ t ∈ Icc a b, (S t)ᵀ = S t) (hSb : S b = 0) :
    ∀ t ∈ Icc a b, S t ≤ stateEnergyGramian A ℒ t b := by
  intro t ht
  rw [loewner_le_iff_inner_toEuclideanLin (hS_sym t ht) (transpose_stateEnergyGramian hA ℒ t b)]
  intro x
  simpa [hSb] using inner_toEuclideanLin_le_of_isRiccatiSolutionOn hab hA hB hS hS_sym ht x

end CompletionOfSquares

end Papers.arxiv_2508_09918
