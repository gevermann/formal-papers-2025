module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amlan Sinha, Ryne Beeson, "Bi-Level Optimal
   Control Framework For Missed-Thrust-Design With First-Order Bounds On Maximum
   Missed-Thrust-Duration", arXiv:2512.18984, https://arxiv.org/abs/2512.18984v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18984.ContinuousLQRNecessity

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Basic

/-!
# Continuous-Time Single-Level MTE BOC and Bilevel Equivalence

Formalizes the continuous-time single-level missed-thrust optimal control (BOC) formulation on
`[0, 1]` and its bidirectional equivalence with the bi-level missed-thrust LQR tracking problem
from `arXiv:2512.18984v1` (Section 3.2):

## Main declarations

* `IsContinuousMTESingleLevel`: continuous-time single-level missed-thrust optimal control
  feasibility (`eq:mte mpcc`), combining admissible nominal reference trajectories under `Cref ≤ 0`
  with pre-outage nominal lock on `[0, min (τ₁ ω) 1]`, zero control on `singleOutageSet τ₁ τ₂ ω`,
  single-MTE realization dynamics, path constraints `Cω ω ≤ 0`, and post-outage LQR KKT costates
  `μ ω` on `[min (τ₂ ω) 1, 1]`.
* `isContinuousMTESingleLevel_recovery_of_le_one` and
  `isContinuousMTESingleLevel_nominal_of_one_lt`: recovery-regime (`τ₂ ω ≤ 1`) and zero-outage
  nominal-regime (`1 < τ₁ ω`) specializations.
* `isBilevelMTEFeasible_of_isContinuousMTESingleLevel`: single-level to bi-level feasibility
  sufficiency bridge.
* `exists_postOutageCostate_ae_of_isBilevelMTEFeasible` and
  `exists_isContinuousMTESingleLevel_of_isBilevelMTEFeasible`: bi-level to single-level KKT
  necessity bridges.
* `exists_continuousMTESingleLevel_witness`: explicit `1 × 1` witness simultaneously inhabiting
  `IsContinuousMTESingleLevel` and `IsBilevelMTEFeasible` with nontrivial outage `[1/4, 1/2)`.

## Source correspondence

* `sections/methodology.tex`: Eq. `eq:mte LL cost`–`eq:mte mpcc` (lines 167–279) in
  `arXiv:2512.18984v1`.

## Formalization Notes

* Post-outage stationarity in `eq:mte mpcc` retains the nominal reference control `uRef`
  (`R (uω - uRef) + Bᵀ μ = 0`; see `README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology intervalIntegral

namespace Papers.arxiv_2512_18984

section ContinuousMTESingleLevelAndBridge

private lemma quadForm_nonneg {k : Type*} [Fintype k] {S : Matrix k k ℝ}
    (hS : S.PosSemidef) (v : k → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff_lqr {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) (v : m → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 :=
  ⟨fun h ↦ hS.mulVec_injective (by
      simpa using hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)),
    fun h ↦ by simp [h]⟩

private lemma eq_feedback_expr_of_stat {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {R : Matrix m m ℝ} (hR : R.PosDef) {B : Matrix n m ℝ} {uRef u : m → ℝ} {μ : n → ℝ}
    (h : R *ᵥ (u - uRef) + Bᵀ *ᵥ μ = 0) :
    u = uRef - R⁻¹ *ᵥ Bᵀ *ᵥ μ := by
  have hmul := congrArg (R⁻¹ *ᵥ ·) (eq_neg_of_add_eq_zero_left h)
  have hRu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hRu, Matrix.one_mulVec,
    Matrix.mulVec_neg] at hmul
  calc u = uRef + (u - uRef) := (add_sub_cancel _ _).symm
    _ = uRef - R⁻¹ *ᵥ Bᵀ *ᵥ μ := by rw [hmul, sub_eq_add_neg]

private lemma continuous_quadForm {k : Type*} [Fintype k] (Q : Matrix k k ℝ) :
    Continuous (fun x : EuclideanSpace ℝ k ↦ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)) := by
  have hof := (EuclideanSpace.equiv k ℝ).continuous
  exact continuous_finsetSum Finset.univ
    (f := fun i (x : EuclideanSpace ℝ k) ↦ x.ofLp i * (Q *ᵥ x.ofLp) i) fun i _ ↦
    ((continuous_apply i).comp hof).mul (continuous_finsetSum Finset.univ
      (f := fun j (x : EuclideanSpace ℝ k) ↦ Q i j * x.ofLp j) fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp hof))

private lemma continuousOn_quadForm {n : Type*} [Fintype n] (Q : Matrix n n ℝ)
    {S : Set ℝ} {x : ℝ → EuclideanSpace ℝ n} (hx : ContinuousOn x S) :
    ContinuousOn (fun t ↦ (x t).ofLp ⬝ᵥ (Q *ᵥ (x t).ofLp)) S :=
  (continuous_quadForm Q).comp_continuousOn hx

private lemma continuous_mulVec_const {n m : Type*} [Fintype m] (M : Matrix n m ℝ) :
    Continuous (fun v : m → ℝ ↦ M *ᵥ v) :=
  continuous_pi fun i ↦ continuous_finsetSum Finset.univ (f := fun j (v : m → ℝ) ↦ M i j * v j)
    fun j _ ↦ continuous_const.mul (continuous_apply j)

private lemma continuous_transpose_mulVec_pair {n m : Type*} [Fintype n] :
    Continuous (fun p : Matrix n m ℝ × (n → ℝ) ↦ p.1ᵀ *ᵥ p.2) :=
  continuous_pi fun i ↦ continuous_finsetSum Finset.univ
    (f := fun j (p : Matrix n m ℝ × (n → ℝ)) ↦ p.1 j i * p.2 j) fun j _ ↦
    (((continuous_apply i).comp (continuous_apply j :
      Continuous fun M : Matrix n m ℝ ↦ M j)).comp continuous_fst).mul
      ((continuous_apply j).comp continuous_snd)

private noncomputable def matrixMulVecCLM {n m : Type*} [Fintype m]
    (M : Matrix n m ℝ) : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ n :=
  { toLinearMap :=
      { toFun := fun x ↦ WithLp.toLp 2 (M *ᵥ x.ofLp)
        map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul] }
    cont := (EuclideanSpace.equiv n ℝ).symm.continuous.comp (continuous_pi fun i ↦
      continuous_finsetSum Finset.univ (f := fun j (x : EuclideanSpace ℝ m) ↦ M i j * x.ofLp j)
        fun j _ ↦ Continuous.mul continuous_const
          ((continuous_apply j).comp (EuclideanSpace.equiv m ℝ).continuous)) }

private lemma matrixMulVecCLM_apply {n m : Type*} [Fintype m]
    (M : Matrix n m ℝ) (x : EuclideanSpace ℝ m) :
    matrixMulVecCLM M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := rfl

private lemma norm_toLp_two_le_sum {n : Type*} [Fintype n] (w : n → ℝ) :
    ‖WithLp.toLp 2 w‖ ≤ ∑ i : n, |w i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  calc ∑ i : n, ‖w i‖ ^ 2 = ∑ i : n, |w i| * |w i| :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq]
    _ ≤ (∑ i : n, |w i|) ^ 2 := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
        exact Finset.single_le_sum (f := fun j ↦ |w i| * |w j|)
          (fun j _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)

private lemma matrixMulVecCLM_norm_le {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) : ‖matrixMulVecCLM M‖ ≤ ∑ i : n, ∑ j : m, |M i j| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun x ↦ ?_
  calc ‖matrixMulVecCLM M x‖ ≤ ∑ i : n, |(M *ᵥ x.ofLp) i| := norm_toLp_two_le_sum (M *ᵥ x.ofLp)
    _ ≤ ∑ i : n, ∑ j : m, |M i j| * ‖x‖ := Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left
            (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j) (abs_nonneg _))
    _ = (∑ i : n, ∑ j : m, |M i j|) * ‖x‖ := by simp only [← Finset.sum_mul]

private lemma continuousOn_matrixMulVecCLM {n m : Type*} [Fintype n] [Fintype m]
    {M : ℝ → Matrix n m ℝ} {s : Set ℝ} (hM : ContinuousOn M s) :
    ContinuousOn (fun t ↦ matrixMulVecCLM (M t)) s ∧
      ∀ t, ‖matrixMulVecCLM (M t)‖ ≤ ∑ i : n, ∑ j : m, |M t i j| := by
  refine ⟨fun t₀ ht₀ ↦ ?_, fun t ↦ matrixMulVecCLM_norm_le (M t)⟩
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Tendsto (fun t ↦ ∑ i : n, ∑ j : m, |M t i j - M t₀ i j|) (𝓝[s] t₀) (𝓝 0) := by
    rw [← show (∑ _i : n, ∑ _j : m, (0 : ℝ)) = 0 from by simp]
    exact tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ by
      have hij : ContinuousWithinAt (fun t ↦ M t i j) s t₀ :=
        ((continuous_apply j).comp (continuous_apply i :
          Continuous fun A : Matrix n m ℝ ↦ A i)).continuousAt.comp_continuousWithinAt (hM t₀ ht₀)
      simpa only [sub_self, abs_zero] using (hij.sub_const (M t₀ i j)).abs
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hsum
  rw [show matrixMulVecCLM (M t) - matrixMulVecCLM (M t₀) = matrixMulVecCLM (M t - M t₀) by
    ext x i; simp [matrixMulVecCLM_apply, Matrix.sub_mulVec]]
  exact matrixMulVecCLM_norm_le (M t - M t₀)

section SingleLevelDefs

/-- Continuous-time single-level missed-thrust optimal control formulation: admissible nominal
reference `(ξRef, uRef)` under path constraints `Cref ≤ 0`, paired for each realization `ω : Ω`
with pre-outage nominal lock on `[0, min (τ₁ ω) 1]`, zero thrust on `singleOutageSet τ₁ τ₂ ω`,
single-MTE realization dynamics, piecewise-continuous recovery control under path constraints
`Cω ω ≤ 0`, and post-outage LQR KKT costate `μ ω` on `[min (τ₂ ω) 1, 1]`. -/
def IsContinuousMTESingleLevel {Ω n m ιCref ιCω : Type*} [Fintype n] [Fintype m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ)
    (Ξ₀ Ξ₁ : Set (EuclideanSpace ℝ n)) (Uref : Set (m → ℝ))
    (Cref : EuclideanSpace ℝ n → (m → ℝ) → ιCref → ℝ)
    (Cω : Ω → EuclideanSpace ℝ n → (m → ℝ) → ιCω → ℝ)
    (τ₁ τ₂ : Ω → ℝ) (ξRef : ℝ → EuclideanSpace ℝ n) (uRef : ℝ → m → ℝ)
    (ξω : Ω → ℝ → EuclideanSpace ℝ n) (uω : Ω → ℝ → m → ℝ) (μ : Ω → ℝ → n → ℝ) : Prop :=
  IsRefAdmissible (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp)) (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u))
    Ξ₀ Ξ₁ Uref ξRef uRef ∧
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ i : ιCref, Cref (ξRef t) (uRef t) i ≤ 0) ∧
  ∀ ω : Ω, 0 ≤ τ₁ ω ∧ τ₁ ω ≤ τ₂ ω ∧ ξω ω 0 ∈ Ξ₀ ∧ ξω ω 0 = ξRef 0 ∧ ξω ω 1 ∈ Ξ₁ ∧
    (∀ t ∈ Icc (0 : ℝ) (min (τ₁ ω) 1), ξω ω t = ξRef t) ∧
    (∀ t ∈ Ico (0 : ℝ) (min (τ₁ ω) 1), uω ω t = uRef t) ∧
    (∀ t ∈ singleOutageSet τ₁ τ₂ ω, uω ω t = 0) ∧
    IsSingleMTERealizationTrajectory (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp))
      (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u)) (ξRef 0) (τ₁ ω) (τ₂ ω) uRef (uω ω) (ξω ω) ∧
    IsPiecewiseContinuousOn (uω ω) (Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ i : ιCω, Cω ω (ξω ω t) (uω ω t) i ≤ 0) ∧
    ContinuousOn (μ ω) (Icc (min (τ₂ ω) 1) 1) ∧
    μ ω 1 = Qf *ᵥ (ξω ω 1 - ξRef 1).ofLp ∧
    (∃ Fμ : Finset ℝ, ∀ t ∈ Ioo (min (τ₂ ω) 1) 1 \ (Fμ : Set ℝ),
      HasDerivAt (μ ω) (-((A t)ᵀ *ᵥ μ ω t + Q *ᵥ (ξω ω t - ξRef t).ofLp)) t) ∧
    (∀ t ∈ Icc (min (τ₂ ω) 1) 1, R *ᵥ (uω ω t - uRef t) + (B t)ᵀ *ᵥ μ ω t = 0)

/-- Definitional characterization of `IsContinuousMTESingleLevel`. -/
theorem isContinuousMTESingleLevel_def {Ω n m ιCref ιCω : Type*} [Fintype n] [Fintype m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ)
    (Ξ₀ Ξ₁ : Set (EuclideanSpace ℝ n)) (Uref : Set (m → ℝ))
    (Cref : EuclideanSpace ℝ n → (m → ℝ) → ιCref → ℝ)
    (Cω : Ω → EuclideanSpace ℝ n → (m → ℝ) → ιCω → ℝ)
    (τ₁ τ₂ : Ω → ℝ) (ξRef : ℝ → EuclideanSpace ℝ n) (uRef : ℝ → m → ℝ)
    (ξω : Ω → ℝ → EuclideanSpace ℝ n) (uω : Ω → ℝ → m → ℝ) (μ : Ω → ℝ → n → ℝ) :
    IsContinuousMTESingleLevel A B Q Qf R Ξ₀ Ξ₁ Uref Cref Cω τ₁ τ₂ ξRef uRef ξω uω μ =
      (IsRefAdmissible (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp))
        (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u)) Ξ₀ Ξ₁ Uref ξRef uRef ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i : ιCref, Cref (ξRef t) (uRef t) i ≤ 0) ∧
      ∀ ω : Ω, 0 ≤ τ₁ ω ∧ τ₁ ω ≤ τ₂ ω ∧ ξω ω 0 ∈ Ξ₀ ∧ ξω ω 0 = ξRef 0 ∧ ξω ω 1 ∈ Ξ₁ ∧
        (∀ t ∈ Icc (0 : ℝ) (min (τ₁ ω) 1), ξω ω t = ξRef t) ∧
        (∀ t ∈ Ico (0 : ℝ) (min (τ₁ ω) 1), uω ω t = uRef t) ∧
        (∀ t ∈ singleOutageSet τ₁ τ₂ ω, uω ω t = 0) ∧
        IsSingleMTERealizationTrajectory (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp))
          (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u)) (ξRef 0) (τ₁ ω) (τ₂ ω) uRef (uω ω) (ξω ω) ∧
        IsPiecewiseContinuousOn (uω ω) (Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ i : ιCω, Cω ω (ξω ω t) (uω ω t) i ≤ 0) ∧
        ContinuousOn (μ ω) (Icc (min (τ₂ ω) 1) 1) ∧
        μ ω 1 = Qf *ᵥ (ξω ω 1 - ξRef 1).ofLp ∧
        (∃ Fμ : Finset ℝ, ∀ t ∈ Ioo (min (τ₂ ω) 1) 1 \ (Fμ : Set ℝ),
          HasDerivAt (μ ω) (-((A t)ᵀ *ᵥ μ ω t + Q *ᵥ (ξω ω t - ξRef t).ofLp)) t) ∧
        (∀ t ∈ Icc (min (τ₂ ω) 1) 1, R *ᵥ (uω ω t - uRef t) + (B t)ᵀ *ᵥ μ ω t = 0)) := by rfl

@[simp, grind =] theorem isContinuousMTESingleLevel_iff {Ω n m ιCref ιCω : Type*}
    [Fintype n] [Fintype m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (Q Qf : Matrix n n ℝ) (R : Matrix m m ℝ)
    (Ξ₀ Ξ₁ : Set (EuclideanSpace ℝ n)) (Uref : Set (m → ℝ))
    (Cref : EuclideanSpace ℝ n → (m → ℝ) → ιCref → ℝ)
    (Cω : Ω → EuclideanSpace ℝ n → (m → ℝ) → ιCω → ℝ)
    (τ₁ τ₂ : Ω → ℝ) (ξRef : ℝ → EuclideanSpace ℝ n) (uRef : ℝ → m → ℝ)
    (ξω : Ω → ℝ → EuclideanSpace ℝ n) (uω : Ω → ℝ → m → ℝ) (μ : Ω → ℝ → n → ℝ) :
    IsContinuousMTESingleLevel A B Q Qf R Ξ₀ Ξ₁ Uref Cref Cω τ₁ τ₂ ξRef uRef ξω uω μ ↔
      IsRefAdmissible (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp))
        (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u)) Ξ₀ Ξ₁ Uref ξRef uRef ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i : ιCref, Cref (ξRef t) (uRef t) i ≤ 0) ∧
      ∀ ω : Ω, 0 ≤ τ₁ ω ∧ τ₁ ω ≤ τ₂ ω ∧ ξω ω 0 ∈ Ξ₀ ∧ ξω ω 0 = ξRef 0 ∧ ξω ω 1 ∈ Ξ₁ ∧
        (∀ t ∈ Icc (0 : ℝ) (min (τ₁ ω) 1), ξω ω t = ξRef t) ∧
        (∀ t ∈ Ico (0 : ℝ) (min (τ₁ ω) 1), uω ω t = uRef t) ∧
        (∀ t ∈ singleOutageSet τ₁ τ₂ ω, uω ω t = 0) ∧
        IsSingleMTERealizationTrajectory (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp))
          (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u)) (ξRef 0) (τ₁ ω) (τ₂ ω) uRef (uω ω) (ξω ω) ∧
        IsPiecewiseContinuousOn (uω ω) (Icc (0 : ℝ) 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ i : ιCω, Cω ω (ξω ω t) (uω ω t) i ≤ 0) ∧
        ContinuousOn (μ ω) (Icc (min (τ₂ ω) 1) 1) ∧
        μ ω 1 = Qf *ᵥ (ξω ω 1 - ξRef 1).ofLp ∧
        (∃ Fμ : Finset ℝ, ∀ t ∈ Ioo (min (τ₂ ω) 1) 1 \ (Fμ : Set ℝ),
          HasDerivAt (μ ω) (-((A t)ᵀ *ᵥ μ ω t + Q *ᵥ (ξω ω t - ξRef t).ofLp)) t) ∧
        (∀ t ∈ Icc (min (τ₂ ω) 1) 1, R *ᵥ (uω ω t - uRef t) + (B t)ᵀ *ᵥ μ ω t = 0) := by rfl

/-- Post-outage recovery regime (`τ₂ ω ≤ 1`) of `IsContinuousMTESingleLevel`: `μ ω` satisfies
the KKT conditions on `[τ₂ ω, 1]` and `uω ω` follows `llLQRFeedback` on `[τ₂ ω, 1]`. -/
theorem isContinuousMTESingleLevel_recovery_of_le_one {Ω n m ιCref ιCω : Type*}
    [Fintype n] [Fintype m] [DecidableEq m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) {Ξ₀ Ξ₁ : Set (EuclideanSpace ℝ n)} {Uref : Set (m → ℝ)}
    {Cref : EuclideanSpace ℝ n → (m → ℝ) → ιCref → ℝ}
    {Cω : Ω → EuclideanSpace ℝ n → (m → ℝ) → ιCω → ℝ}
    {τ₁ τ₂ : Ω → ℝ} {ξRef : ℝ → EuclideanSpace ℝ n} {uRef : ℝ → m → ℝ}
    {ξω : Ω → ℝ → EuclideanSpace ℝ n} {uω : Ω → ℝ → m → ℝ} {μ : Ω → ℝ → n → ℝ}
    (hsingle : IsContinuousMTESingleLevel A B Q Qf R Ξ₀ Ξ₁ Uref Cref Cω τ₁ τ₂ ξRef uRef ξω uω μ)
    {ω : Ω} (hτ₂ : τ₂ ω ≤ 1) :
    ContinuousOn (μ ω) (Icc (τ₂ ω) 1) ∧ μ ω 1 = Qf *ᵥ (ξω ω 1 - ξRef 1).ofLp ∧
    (∃ Fμ : Finset ℝ, ∀ t ∈ Ioo (τ₂ ω) 1 \ (Fμ : Set ℝ),
      HasDerivAt (μ ω) (-((A t)ᵀ *ᵥ μ ω t + Q *ᵥ (ξω ω t - ξRef t).ofLp)) t) ∧
    (∀ t ∈ Icc (τ₂ ω) 1, R *ᵥ (uω ω t - uRef t) + (B t)ᵀ *ᵥ μ ω t = 0 ∧
      uω ω t = llLQRFeedback R B uRef (μ ω) (singleOutageSet τ₁ τ₂ ω) t) := by
  obtain ⟨-, -, hω⟩ := (isContinuousMTESingleLevel_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
    hsingle
  obtain ⟨hτ₁, hτ₁₂, -, -, -, -, -, -, -, -, -, hμ_cont, hμ_1, hμ_deriv, hstat⟩ := hω ω
  rw [min_eq_left hτ₂] at hμ_cont hμ_deriv hstat
  refine ⟨hμ_cont, hμ_1, hμ_deriv, fun t ht ↦ ⟨hstat t ht, ?_⟩⟩
  have ht_avail : t ∈ availSet (singleOutageSet τ₁ τ₂ ω) := (mem_availSet_iff _ _).mpr
    ⟨⟨(hτ₁.trans hτ₁₂).trans ht.1, ht.2⟩, fun h ↦ by
      rw [mem_singleOutageSet_iff] at h; linarith [ht.1, h.2]⟩
  rw [llLQRFeedback_of_mem_availSet R B uRef (μ ω) ht_avail]
  exact eq_feedback_expr_of_stat hR (hstat t ht)

/-- Zero-outage nominal regime (`1 < τ₁ ω`) of `IsContinuousMTESingleLevel`: `ξω ω` matches
`ξRef` on `[0, 1]`, `μ ω 1 = 0`, and `uω ω` matches `uRef` on all of `[0, 1]`. -/
theorem isContinuousMTESingleLevel_nominal_of_one_lt {Ω n m ιCref ιCω : Type*}
    [Fintype n] [Fintype m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) {Ξ₀ Ξ₁ : Set (EuclideanSpace ℝ n)} {Uref : Set (m → ℝ)}
    {Cref : EuclideanSpace ℝ n → (m → ℝ) → ιCref → ℝ}
    {Cω : Ω → EuclideanSpace ℝ n → (m → ℝ) → ιCω → ℝ}
    {τ₁ τ₂ : Ω → ℝ} {ξRef : ℝ → EuclideanSpace ℝ n} {uRef : ℝ → m → ℝ}
    {ξω : Ω → ℝ → EuclideanSpace ℝ n} {uω : Ω → ℝ → m → ℝ} {μ : Ω → ℝ → n → ℝ}
    (hsingle : IsContinuousMTESingleLevel A B Q Qf R Ξ₀ Ξ₁ Uref Cref Cω τ₁ τ₂ ξRef uRef ξω uω μ)
    {ω : Ω} (hτ₁ : 1 < τ₁ ω) :
    μ ω 1 = 0 ∧ (∀ t ∈ Icc (0 : ℝ) 1, ξω ω t = ξRef t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, uω ω t = uRef t) := by
  obtain ⟨-, -, hω⟩ := (isContinuousMTESingleLevel_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
    hsingle
  obtain ⟨-, hτ₁₂, -, -, -, hξ_pre, hu_pre, -, -, -, -, -, hμ_1, -, hstat⟩ := hω ω
  rw [min_eq_right hτ₁.le] at hξ_pre hu_pre
  rw [min_eq_right (hτ₁.le.trans hτ₁₂)] at hstat
  have hμ1_zero : μ ω 1 = 0 := by
    rw [hμ_1, hξ_pre 1 ⟨zero_le_one, le_rfl⟩, sub_self]; simp
  refine ⟨hμ1_zero, hξ_pre, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hs := hstat 1 ⟨le_rfl, le_rfl⟩
    rw [hμ1_zero, Matrix.mulVec_zero, add_zero] at hs
    exact sub_eq_zero.mp (hR.mulVec_injective (by simpa using hs))
  · exact hu_pre t ⟨ht.1, hlt⟩

end SingleLevelDefs

section BilevelBridges

private lemma hasDerivAt_singleMTERealization_recovery_off_finset {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {g : ℝ → E → U → E} {ξ₀ : E} {τ₁ τ₂ : ℝ} {uRef uω : ℝ → U} {ξω : ℝ → E}
    (hξ : IsSingleMTERealizationTrajectory f g ξ₀ τ₁ τ₂ uRef uω ξω)
    {F : Finset ℝ} {t : ℝ} (ht01 : t ∈ Ioo (0 : ℝ) 1) (ht_rec : τ₂ < t) (htF : t ∉ (F : Set ℝ))
    (hf_cont : ContinuousOn (fun s ↦ f s (ξω s)) (Ioo (0 : ℝ) 1))
    (hg_cont : ContinuousOn (fun s ↦ g s (ξω s) (uω s))
      ((Ioo (0 : ℝ) 1 ∩ Ioi τ₂) \ (F : Set ℝ))) :
    HasDerivAt ξω (f t (ξω t) + g t (ξω t) (uω t)) t := by
  rw [isSingleMTERealizationTrajectory_def] at hξ
  obtain ⟨hτ₁, hτ₁₂, -, hf_int, -, hg_int, hsol⟩ := hξ
  have hopen : IsOpen ((Ioo (0 : ℝ) 1 ∩ Ioi τ₂) \ (F : Set ℝ)) :=
    (isOpen_Ioo.inter isOpen_Ioi).sdiff F.finite_toSet.isClosed
  have ht_u : t ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht01
  have hτ₂_u : τ₂ ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact ⟨hτ₁.trans hτ₁₂, ht_rec.le.trans ht01.2.le⟩
  have hdf := intervalIntegral.integral_hasDerivAt_right
    (hf_int.mono_set (uIcc_subset_uIcc_left ht_u))
    (hf_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht01)
    (hf_cont.continuousAt (isOpen_Ioo.mem_nhds ht01))
  have hdg := intervalIntegral.integral_hasDerivAt_right
    (hg_int.mono_set (uIcc_subset_uIcc hτ₂_u ht_u))
    (hg_cont.stronglyMeasurableAtFilter hopen t ⟨⟨ht01, ht_rec⟩, htF⟩)
    (hg_cont.continuousAt (hopen.mem_nhds ⟨⟨ht01, ht_rec⟩, htF⟩))
  let c : E := ξ₀ + ∫ r in (0 : ℝ)..τ₁, g r (ξω r) (uRef r)
  refine ((hdf.const_add c).add hdg).congr_of_eventuallyEq ?_
  filter_upwards [Filter.inter_mem (Ioo_mem_nhds ht01.1 ht01.2) (Ioi_mem_nhds ht_rec)] with s hs
  have hs_eq := hsol s (Ioo_subset_Icc_self hs.1)
  rw [min_eq_left (hτ₁₂.trans hs.2.le), min_eq_left hs.2.le] at hs_eq
  rw [hs_eq]; dsimp [c]; abel

private lemma eqOn_of_singleMTE_pre_recovery {n m : Type*} [Fintype n] [Fintype m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} (hA_cont : ContinuousOn A (Icc 0 1))
    {ξ₀ : EuclideanSpace ℝ n} {τ₁ τ₂ : ℝ} {uRef u₁ u₂ : ℝ → m → ℝ}
    {ξ₁ ξ₂ : ℝ → EuclideanSpace ℝ n}
    (h1 : IsSingleMTERealizationTrajectory (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp))
      (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u)) ξ₀ τ₁ τ₂ uRef u₁ ξ₁)
    (h2 : IsSingleMTERealizationTrajectory (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp))
      (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u)) ξ₀ τ₁ τ₂ uRef u₂ ξ₂) :
    EqOn ξ₁ ξ₂ (Icc 0 (min τ₂ 1)) := by
  rw [isSingleMTERealizationTrajectory_def] at h1 h2
  obtain ⟨hτ₁, hτ₁₂, h1_cont, -, hBu_int, -, h1_sol⟩ := h1
  obtain ⟨-, -, h2_cont, -, -, -, h2_sol⟩ := h2
  let a : ℝ := min τ₂ 1
  have ha0 : 0 ≤ a := le_min (hτ₁.trans hτ₁₂) zero_le_one
  have ha1 : a ≤ 1 := min_le_right _ _
  let A_clm : ℝ → (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) := fun t ↦ matrixMulVecCLM (A t)
  have hA_clm_cont : ContinuousOn A_clm (Icc 0 a) :=
    (continuousOn_matrixMulVecCLM hA_cont).1.mono (Icc_subset_Icc_right ha1)
  let b : ℝ → EuclideanSpace ℝ n := (Iic τ₁).indicator (fun s ↦ WithLp.toLp 2 (B s *ᵥ uRef s))
  have hb_int : IntegrableOn b (Icc 0 a) :=
    (((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hBu_int).indicator
      measurableSet_Iic).mono_set (Icc_subset_Icc_right ha1)
  have hlip := ODE.isCaratheodoryLipschitzOn_linear ha0
    (hA_clm_cont.aestronglyMeasurable measurableSet_Icc) hA_clm_cont.norm.integrableOn_Icc hb_int
  have hint_b : ∀ t ∈ Icc 0 a, (∫ s in (0 : ℝ)..min τ₁ t, WithLp.toLp 2 (B s *ᵥ uRef s)) =
      ∫ s in (0 : ℝ)..t, b s := by
    intro t ht; rcases le_or_gt t τ₁ with htτ | hτt
    · rw [min_eq_right htτ]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      exact (indicator_of_mem (mem_Iic.mpr (hs.2.trans htτ))
        (fun s ↦ WithLp.toLp 2 (B s *ᵥ uRef s))).symm
    · rw [min_eq_left hτt.le]
      have hb_iv : IntervalIntegrable b volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hb_int.mono_set (Icc_subset_Icc_right ht.2))
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hb_iv.mono_set ((uIcc_of_le hτ₁).symm ▸ (uIcc_of_le ht.1).symm ▸
          Icc_subset_Icc_right hτt.le))
        (hb_iv.mono_set ((uIcc_of_le hτt.le).symm ▸ (uIcc_of_le ht.1).symm ▸
          Icc_subset_Icc_left hτ₁))
      have hz : ∫ s in τ₁..t, b s = 0 := by
        rw [← intervalIntegral.integral_zero (a := τ₁) (b := t)]
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le hτt.le] at hs; exact indicator_of_notMem (not_le_of_gt hs.1) _
      have heq1 : ∫ s in (0 : ℝ)..τ₁, b s = ∫ s in (0 : ℝ)..τ₁, WithLp.toLp 2 (B s *ᵥ uRef s) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hτ₁] at hs; exact indicator_of_mem (mem_Iic.mpr hs.2) _
      rw [← hsp, heq1, hz, add_zero]
  have hsol_on : ∀ {u : ℝ → m → ℝ} {ξ : ℝ → EuclideanSpace ℝ n}, ContinuousOn ξ (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, ξ t = ξ₀ + (∫ s in (0 : ℝ)..t, WithLp.toLp 2 (A s *ᵥ (ξ s).ofLp)) +
        (∫ s in (0 : ℝ)..min τ₁ t, WithLp.toLp 2 (B s *ᵥ uRef s)) +
        ∫ s in min τ₂ t..t, WithLp.toLp 2 (B s *ᵥ u s)) →
      EqOn ξ (hlip.forwardSol ξ₀) (Icc 0 a) := fun {u ξ} hξ_cont hsol ↦ by
    refine hlip.eqOn_forwardSol_of_eq_add_intervalIntegral
      (hξ_cont.mono (Icc_subset_Icc_right ha1)) fun t ht ↦ ?_
    have hA_iv : IntervalIntegrable (fun s ↦ A_clm s (ξ s)) volume 0 t :=
      ((hA_clm_cont.clm_apply (hξ_cont.mono (Icc_subset_Icc_right ha1))).intervalIntegrable_of_Icc
        ha0).mono_set ((uIcc_of_le ht.1).symm ▸ (uIcc_of_le ha0).symm ▸ Icc_subset_Icc_right ht.2)
    have hb_iv : IntervalIntegrable b volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hb_int.mono_set (Icc_subset_Icc_right ht.2))
    have hs := hsol t ⟨ht.1, ht.2.trans ha1⟩; simp_rw [← matrixMulVecCLM_apply] at hs
    rw [min_eq_right (ht.2.trans (min_le_left _ _)), intervalIntegral.integral_same, add_zero,
      hint_b t ht, add_assoc, ← intervalIntegral.integral_add hA_iv hb_iv] at hs
    exact hs
  exact fun t ht ↦ (hsol_on h1_cont h1_sol ht).trans (hsol_on h2_cont h2_sol ht).symm

private lemma isPiecewiseAdmissibleProcess_sub_ref_of_singleMTE {n m : Type*}
    [Fintype n] [Fintype m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hA_cont : ContinuousOn A (Icc 0 1)) (hB_cont : ContinuousOn B (Icc 0 1))
    {ξRef : ℝ → EuclideanSpace ℝ n} {uRef : ℝ → m → ℝ}
    (href : IsRefTrajectory (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp))
      (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u)) (ξRef 0) ξRef uRef)
    (huRef_pc : IsPiecewiseContinuousOn uRef (Icc 0 1))
    {τ₁ τ₂ : ℝ} {ξ : ℝ → EuclideanSpace ℝ n} {u : ℝ → m → ℝ}
    (hξ : IsSingleMTERealizationTrajectory (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp))
      (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u)) (ξRef 0) τ₁ τ₂ uRef u ξ)
    (hu_pc : IsPiecewiseContinuousOn u (Icc 0 1)) (hτ₂_le : τ₂ ≤ 1)
    (hL_int :
      IntervalIntegrable (fun t ↦ llLQRRunCost Q R uRef t (ξ t - ξRef t) (u t)) volume 0 1) :
    Dynamics.IsPiecewiseAdmissibleProcess (llLQRDyn A B uRef) (llLQRRunCost Q R uRef)
      Set.univ τ₂ 1 (ξ τ₂ - ξRef τ₂) (fun t ↦ ξ t - ξRef t) u := by
  have hτ₂0 : 0 ≤ τ₂ := hξ.1.trans hξ.2.1
  have hsub_u : uIcc τ₂ 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hτ₂_le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hτ₂0
  have hdyn_eq : ∀ t, llLQRDyn A B uRef t (ξ t - ξRef t) (u t) =
      (WithLp.toLp 2 (A t *ᵥ (ξ t).ofLp) + WithLp.toLp 2 (B t *ᵥ u t)) -
        (WithLp.toLp 2 (A t *ᵥ (ξRef t).ofLp) + WithLp.toLp 2 (B t *ᵥ uRef t)) := fun t ↦ by
    ext i
    simp only [llLQRDyn_apply, show (ξ t - ξRef t).ofLp = (ξ t).ofLp - (ξRef t).ofLp from rfl,
      Matrix.mulVec_sub, PiLp.add_apply, PiLp.sub_apply, Pi.add_apply, Pi.sub_apply]
    ring
  have hA_clm := (continuousOn_matrixMulVecCLM hA_cont).1
  have hB_clm := (continuousOn_matrixMulVecCLM hB_cont).1
  rw [isPiecewiseContinuousOn_iff] at huRef_pc hu_pc
  obtain ⟨F_ref, hF_ref⟩ := huRef_pc; obtain ⟨F_u, hF_u⟩ := hu_pc
  refine ⟨rfl, (hξ.2.2.1.sub href.1).mono (Icc_subset_Icc_left hτ₂0), fun _ _ ↦ trivial,
    (by simp_rw [hdyn_eq]; exact ((hξ.2.2.2.1.add hξ.2.2.2.2.2.1).sub
      (href.2.1.add href.2.2.1)).mono_set hsub_u),
    hL_int.mono_set hsub_u, F_ref ∪ F_u, fun t ht ↦ ?_⟩
  simp only [Set.mem_sdiff, mem_Ioo, Finset.mem_coe, Finset.mem_union, not_or] at ht
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hτ₂0 ht.1.1, ht.1.2⟩
  have hopen_ref : IsOpen (Ioo (0 : ℝ) 1 \ (F_ref : Set ℝ)) :=
    isOpen_Ioo.sdiff F_ref.finite_toSet.isClosed
  have hsub_rec1 : (Ioo (0 : ℝ) 1 ∩ Ioi τ₂) \ (F_u : Set ℝ) ⊆ Icc 0 1 :=
    fun s hs ↦ Ioo_subset_Icc_self hs.1.1
  have hsub_rec2 : (Ioo (0 : ℝ) 1 ∩ Ioi τ₂) \ (F_u : Set ℝ) ⊆ Icc 0 1 \ (F_u : Set ℝ) :=
    fun s hs ↦ ⟨Ioo_subset_Icc_self hs.1.1, hs.2⟩
  have hd_ξ := hasDerivAt_singleMTERealization_recovery_off_finset hξ ht01 ht.1.1 ht.2.2
    ((hA_clm.clm_apply hξ.2.2.1).mono Ioo_subset_Icc_self)
    ((hB_clm.mono hsub_rec1).clm_apply
      ((EuclideanSpace.equiv m ℝ).symm.continuous.comp_continuousOn (hF_u.mono hsub_rec2)))
  have hd_ref := hasDerivAt_refTrajectory href hopen_ref Set.sdiff_subset ⟨ht01, ht.2.1⟩
    ((hA_clm.clm_apply href.1).mono (Set.sdiff_subset.trans Ioo_subset_Icc_self))
    ((hB_clm.mono (Set.sdiff_subset.trans Ioo_subset_Icc_self)).clm_apply
      ((EuclideanSpace.equiv m ℝ).symm.continuous.comp_continuousOn
        (hF_ref.mono (sdiff_subset_sdiff_left Ioo_subset_Icc_self))))
  exact (hd_ξ.sub hd_ref).congr_deriv (hdyn_eq t).symm

/-- Single-level to bi-level feasibility bridge: under `Q, Qf ⪰ 0`, `R ≻ 0`, continuous `(A, B)`,
and square-integrable `uRef`, every solution `(ξRef, uRef, ξω, uω, μ)` of
`IsContinuousMTESingleLevel` with `Ξ₁ = univ` satisfies `IsBilevelMTEFeasible` for the lower-level
LQR tracking objective. -/
theorem isBilevelMTEFeasible_of_isContinuousMTESingleLevel {Ω n m ιCref ιCω : Type*}
    [Fintype n] [Fintype m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hA_cont : ContinuousOn A (Icc 0 1)) (hB_cont : ContinuousOn B (Icc 0 1))
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    {Ξ₀ : Set (EuclideanSpace ℝ n)} {Uref : Set (m → ℝ)}
    {Cref : EuclideanSpace ℝ n → (m → ℝ) → ιCref → ℝ}
    {Cω : Ω → EuclideanSpace ℝ n → (m → ℝ) → ιCω → ℝ}
    {τ₁ τ₂ : Ω → ℝ} {ξRef : ℝ → EuclideanSpace ℝ n} {uRef : ℝ → m → ℝ}
    {ξω : Ω → ℝ → EuclideanSpace ℝ n} {uω : Ω → ℝ → m → ℝ} {μ : Ω → ℝ → n → ℝ}
    (huRef_l2 : IntervalIntegrable (fun t ↦ ‖uRef t‖ ^ 2) volume 0 1)
    (hsingle : IsContinuousMTESingleLevel A B Q Qf R Ξ₀ Set.univ Uref Cref Cω τ₁ τ₂
      ξRef uRef ξω uω μ) :
    IsBilevelMTEFeasible
      (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp)) (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u))
      Ξ₀ Set.univ Uref (fun _ ↦ Set.univ) τ₁ τ₂
      (fun _ uRef' t ξ u ↦ llLQRRunCost Q R uRef' t (ξ - ξRef t) u)
      (fun ξ1Ref ξ1ω ↦ llLQRTermCost Qf (ξ1ω - ξ1Ref)) ξRef uRef ξω uω := by
  obtain ⟨href_adm, -, hω_all⟩ :=
    (isContinuousMTESingleLevel_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hsingle
  have huRef_pc := href_adm.2.2.2.1
  have href := href_adm.2.2.2.2
  refine ⟨href_adm, fun ω ↦ ?_⟩
  obtain ⟨hτ₁, hτ₁₂, hξω0_mem, -, -, -, hu_pre, hu_out, hξ_single, huω_pc, -,
    hμ_cont, hμ_1, hμ_deriv, hstat⟩ := hω_all ω
  let a₁ : ℝ := min (τ₁ ω) 1; let a₂ : ℝ := min (τ₂ ω) 1
  have ha₁0 : 0 ≤ a₁ := le_min hτ₁ zero_le_one
  have ha₁₂ : a₁ ≤ a₂ := min_le_min_right 1 hτ₁₂
  have ha₂0 : 0 ≤ a₂ := ha₁0.trans ha₁₂
  have ha₂1 : a₂ ≤ 1 := min_le_right _ _
  have hu_err_l2 : IntervalIntegrable (fun s ↦ ‖uω ω s - uRef s‖ ^ 2) volume 0 1 := by
    have h1 : IntervalIntegrable (fun s ↦ ‖uω ω s - uRef s‖ ^ 2) volume 0 a₁ := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
      rw [uIoc_of_le ha₁0]
      filter_upwards [show ∀ᵐ s ∂volume, s ≠ a₁ by rw [ae_iff]; simp] with s hne hs
      simp [hu_pre s ⟨hs.1.le, lt_of_le_of_ne hs.2 hne⟩]
    have h2 : IntervalIntegrable (fun s ↦ ‖uω ω s - uRef s‖ ^ 2) volume a₁ a₂ := by
      refine (huRef_l2.mono_set (by
        rw [uIcc_of_le ha₁₂, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc ha₁0 ha₂1)).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
      rw [uIoc_of_le ha₁₂]
      filter_upwards [show ∀ᵐ s ∂volume, s ≠ a₂ by rw [ae_iff]; simp] with s hne hs
      have hlt : s < a₂ := lt_of_le_of_ne hs.2 hne
      have hsτ₁ : τ₁ ω ≤ s := by
        by_cases h1' : τ₁ ω ≤ 1
        · rw [show a₁ = τ₁ ω from min_eq_left h1'] at hs; exact hs.1.le
        · linarith [show a₁ = 1 from min_eq_right (le_of_not_ge h1'), hs.1, hlt.trans_le ha₂1]
      have hout_s := hu_out s
        ((mem_singleOutageSet_iff _ _ _ _).mpr ⟨hsτ₁, lt_of_lt_of_le hlt (min_le_left _ _)⟩)
      simp [hout_s]
    have h3 : IntervalIntegrable (fun s ↦ ‖uω ω s - uRef s‖ ^ 2) volume a₂ 1 := by
      classical
      have hc : ContinuousOn (fun s ↦ ‖-(R⁻¹ *ᵥ ((B s)ᵀ *ᵥ μ ω s))‖ ^ 2) (Icc a₂ 1) :=
        ((continuous_pow 2).comp continuous_norm).comp_continuousOn
          ((continuous_mulVec_const R⁻¹).neg.comp_continuousOn
            (continuous_transpose_mulVec_pair.comp_continuousOn
              ((hB_cont.mono (Icc_subset_Icc_left ha₂0)).prodMk hμ_cont)))
      refine (hc.intervalIntegrable_of_Icc (μ := volume) ha₂1).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
      rw [uIoc_of_le ha₂1]
      filter_upwards with s hs
      have hfb := eq_feedback_expr_of_stat hR (hstat s (Ioc_subset_Icc_self hs))
      have hsub : uω ω s - uRef s = -(R⁻¹ *ᵥ ((B s)ᵀ *ᵥ μ ω s)) := by
        rw [hfb, Matrix.mulVec_mulVec]; ext i; simp [sub_eq_add_neg, add_comm]
      rw [hsub]
    exact (h1.trans h2).trans h3
  have hLω_int : IntervalIntegrable
      (fun s ↦ llLQRRunCost Q R uRef s (ξω ω s - ξRef s) (uω ω s)) volume 0 1 := by
    simp_rw [llLQRRunCost_apply]
    exact ((continuousOn_quadForm Q (hξ_single.2.2.1.sub href.1)).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one).add
      (intervalIntegrable_dotProduct_mulVec_of_l2 zero_le_one R
        (isPiecewiseContinuousOn_sub huω_pc huRef_pc)
        (isPiecewiseContinuousOn_sub huω_pc huRef_pc) hu_err_l2 hu_err_l2)
  refine ⟨⟨hξω0_mem, trivial, fun _ _ ↦ trivial, huω_pc, hu_out, hξ_single⟩, hLω_int, ?_⟩
  intro ξ' u' hfeas' hL'_int
  obtain ⟨-, -, -, hu'_pc, hu'_out, hξ'_single⟩ := hfeas'
  have heq_pre : EqOn (ξω ω) ξ' (Icc 0 a₂) :=
    eqOn_of_singleMTE_pre_recovery hA_cont hξ_single hξ'_single
  have hpre_le : ∫ s in (0 : ℝ)..a₂, llLQRRunCost Q R uRef s (ξω ω s - ξRef s) (uω ω s) ≤
      ∫ s in (0 : ℝ)..a₂, llLQRRunCost Q R uRef s (ξ' s - ξRef s) (u' s) := by
    have hLω_0a₁ := hLω_int.mono_set (by
      rw [uIcc_of_le ha₁0, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right (ha₁₂.trans ha₂1))
    have hLω_a₁₂ := hLω_int.mono_set (by
      rw [uIcc_of_le ha₁₂, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha₁0 ha₂1)
    have hL'_0a₁ := hL'_int.mono_set (by
      rw [uIcc_of_le ha₁0, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right (ha₁₂.trans ha₂1))
    have hL'_a₁₂ := hL'_int.mono_set (by
      rw [uIcc_of_le ha₁₂, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha₁0 ha₂1)
    rw [← intervalIntegral.integral_add_adjacent_intervals hLω_0a₁ hLω_a₁₂,
      ← intervalIntegral.integral_add_adjacent_intervals hL'_0a₁ hL'_a₁₂]
    refine add_le_add ?_ ?_
    · rw [intervalIntegral.integral_of_le ha₁0, intervalIntegral.integral_of_le ha₁0]
      refine setIntegral_mono_ae_restrict hLω_0a₁.1 hL'_0a₁.1
        ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
      filter_upwards [show ∀ᵐ s ∂volume, s ≠ a₁ by rw [ae_iff]; simp] with s hne hs
      have hlt : s < a₁ := lt_of_le_of_ne hs.2 hne
      simp only [llLQRRunCost_apply, heq_pre ⟨hs.1.le, hlt.le.trans ha₁₂⟩,
        hu_pre s ⟨hs.1.le, hlt⟩, sub_self, zero_dotProduct, add_zero, le_add_iff_nonneg_right]
      exact quadForm_nonneg hR.posSemidef _
    · refine le_of_eq (intervalIntegral.integral_congr_ae ?_)
      rw [uIoc_of_le ha₁₂]
      filter_upwards [show ∀ᵐ s ∂volume, s ≠ a₂ by rw [ae_iff]; simp] with s hne hs
      have hlt : s < a₂ := lt_of_le_of_ne hs.2 hne
      have hsτ₁ : τ₁ ω ≤ s := by
        by_cases h1 : τ₁ ω ≤ 1
        · rw [show a₁ = τ₁ ω from min_eq_left h1] at hs; exact hs.1.le
        · linarith [show a₁ = 1 from min_eq_right (le_of_not_ge h1), hs.1, hlt.trans_le ha₂1]
      have hsτ₂ : s < τ₂ ω := lt_of_lt_of_le hlt (min_le_left _ _)
      simp only [llLQRRunCost_apply, heq_pre ⟨ha₁0.trans hs.1.le, hlt.le⟩,
        hu_out s ((mem_singleOutageSet_iff _ _ _ _).mpr ⟨hsτ₁, hsτ₂⟩), hu'_out s ⟨hsτ₁, hsτ₂⟩]
  simp only [Dynamics.bolzaCost_apply]
  rcases le_or_gt 1 (τ₂ ω) with hτ₂_ge | hτ₂_lt
  · have ha₂_eq : a₂ = 1 := min_eq_right hτ₂_ge
    rw [ha₂_eq] at hpre_le heq_pre
    rw [heq_pre ⟨zero_le_one, le_rfl⟩]; linarith
  · have ha₂_eq : a₂ = τ₂ ω := min_eq_left hτ₂_lt.le
    rw [ha₂_eq] at hpre_le heq_pre
    rw [min_eq_left hτ₂_lt.le] at hμ_cont hμ_deriv hstat
    have hτ₂0 : 0 ≤ τ₂ ω := hτ₁.trans hτ₁₂
    have hsub_u : uIcc (τ₂ ω) 1 ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hτ₂_lt.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hτ₂0
    have hsub_pre : uIcc 0 (τ₂ ω) ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hτ₂0, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hτ₂_lt.le
    have herr_ofLp : ContinuousOn (fun t ↦ (ξω ω t - ξRef t).ofLp) (Icc (τ₂ ω) 1) :=
      (EuclideanSpace.equiv n ℝ).continuous.comp_continuousOn
        ((hξ_single.2.2.1.sub href.1).mono (Icc_subset_Icc_left hτ₂0))
    have hμ'_int : IntervalIntegrable
        (fun t ↦ -((A t)ᵀ *ᵥ μ ω t + Q *ᵥ (ξω ω t - ξRef t).ofLp)) volume (τ₂ ω) 1 :=
      ((continuous_transpose_mulVec_pair.comp_continuousOn
        ((hA_cont.mono (Icc_subset_Icc_left hτ₂0)).prodMk hμ_cont)).add
        ((continuous_mulVec_const Q).comp_continuousOn
          herr_ofLp)).neg.intervalIntegrable_of_Icc (μ := volume) hτ₂_lt.le
    have hadm' := isPiecewiseAdmissibleProcess_sub_ref_of_singleMTE hA_cont hB_cont
      href huRef_pc hξ'_single hu'_pc hτ₂_lt.le hL'_int
    rw [← heq_pre ⟨hτ₂0, le_rfl⟩] at hadm'
    obtain ⟨Fμ, hFμ_deriv⟩ := hμ_deriv
    have hpost := llLQR_bolza_le_of_kkt_on (outage := ∅) hτ₂_lt.le hQ hQf hR
      (isPiecewiseAdmissibleProcess_sub_ref_of_singleMTE hA_cont hB_cont
        href huRef_pc hξ_single huω_pc hτ₂_lt.le hLω_int)
      hadm' (fun _ h ↦ False.elim h) (fun _ h ↦ False.elim h)
      hμ_cont hμ'_int hFμ_deriv (fun t ht ↦ hstat t (Ioo_subset_Icc_self ht.1)) hμ_1
    simp only [Dynamics.bolzaCost_apply] at hpost
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hLω_int.mono_set hsub_pre) (hLω_int.mono_set hsub_u),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hL'_int.mono_set hsub_pre) (hL'_int.mono_set hsub_u)]
    linarith

private lemma eqOn_of_ae_eq_Ioo_continuousOn {U : Type*} [TopologicalSpace U] [T2Space U]
    {a b : ℝ} (hab : a < b) {S : Set ℝ} (hIoo : Ioo a b ⊆ S) (hIcc : S ⊆ Icc a b)
    {f g : ℝ → U} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo a b)), f t = g t) : EqOn f g S := by
  intro t ht; by_contra hne
  obtain ⟨U₁, U₂, hU₁, hU₂, hf1, hg2, hdisj⟩ := t2_separation hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.1
    (Filter.inter_mem ((hf t ht) (hU₁.mem_nhds hf1)) ((hg t ht) (hU₂.mem_nhds hg2)))
  have hsub : Metric.ball t r ∩ Ioo a b ⊆ {s | f s ≠ g s} := fun s hs heq ↦ by
    have hmem := hr_sub ⟨hs.1, hIoo hs.2⟩
    have hf2 : f s ∈ U₂ := by rw [heq]; exact hmem.2
    exact hdisj.le_bot ⟨hmem.1, hf2⟩
  have hopen : IsOpen (Metric.ball t r ∩ Ioo a b) := Metric.isOpen_ball.inter isOpen_Ioo
  have hne_ball : (Metric.ball t r ∩ Ioo a b).Nonempty := by
    have ht_cc := hIcc ht
    rcases lt_or_ge t ((a + b) / 2) with hlt | hge
    · refine ⟨min (t + r / 2) ((a + b) / 2), ?_, ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        refine ⟨by linarith [le_min (by linarith : t ≤ t + r / 2) hlt.le], ?_⟩
        linarith [min_le_left (t + r / 2) ((a + b) / 2)]
      · exact lt_min (by linarith [ht_cc.1]) (by linarith)
      · exact (min_le_right _ _).trans_lt (by linarith)
    · refine ⟨max (t - r / 2) ((a + b) / 2), ?_, ?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        refine ⟨by linarith [le_max_left (t - r / 2) ((a + b) / 2)], ?_⟩
        linarith [max_le (by linarith : t - r / 2 ≤ t) hge]
      · exact (by linarith : a < (a + b) / 2).trans_le (le_max_right _ _)
      · exact max_lt (by linarith [ht_cc.2]) (by linarith)
  have hpos : 0 < volume (Metric.ball t r ∩ Ioo a b) := hopen.measure_pos volume hne_ball
  have hzero : volume ({s | f s ≠ g s} ∩ Ioo a b) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Ioo]; exact ae_iff.1 hae
  have hinc : Metric.ball t r ∩ Ioo a b ⊆ {s | f s ≠ g s} ∩ Ioo a b :=
    fun s hs ↦ ⟨hsub hs, hs.2⟩
  exact hpos.ne' (measure_mono_null hinc hzero)

private lemma bilevel_ae_uω_eq_uRef_pre_outage {Ω n m : Type*} [Fintype n] [Fintype m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef)
    {Ξ₀ : Set (EuclideanSpace ℝ n)} {Uref : Set (m → ℝ)}
    {τ₁ τ₂ : Ω → ℝ} {ξRef : ℝ → EuclideanSpace ℝ n} {uRef : ℝ → m → ℝ}
    {ξω : Ω → ℝ → EuclideanSpace ℝ n} {uω : Ω → ℝ → m → ℝ}
    (hbi : IsBilevelMTEFeasible
      (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp)) (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u))
      Ξ₀ Set.univ Uref (fun _ ↦ Set.univ) τ₁ τ₂
      (fun _ uRef' t ξ u ↦ llLQRRunCost Q R uRef' t (ξ - ξRef t) u)
      (fun ξ1Ref ξ1ω ↦ llLQRTermCost Qf (ξ1ω - ξ1Ref)) ξRef uRef ξω uω)
    {ω : Ω} (ha_pos : 0 < min (τ₁ ω) 1) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) (min (τ₁ ω) 1))), uω ω t = uRef t := by
  classical
  obtain ⟨⟨-, -, -, huRef_pc, href⟩, hω_all⟩ := hbi
  obtain ⟨hfeas, hLω_int, hopt⟩ := hω_all ω
  obtain ⟨h0, h1, -, huω_pc, huω_out, hξ_single⟩ := hfeas
  let a : ℝ := min (τ₁ ω) 1
  have ha1 : a ≤ 1 := min_le_right _ _
  have hsub_0a : uIcc 0 a ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le ha_pos.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ha1
  have hsub_a1 : uIcc a 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le ha1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left ha_pos.le
  let u' : ℝ → m → ℝ := fun t ↦ if t < a then uRef t else uω ω t
  have hu'_pc : IsPiecewiseContinuousOn u' (Icc 0 1) :=
    isPiecewiseContinuousOn_ite_lt (huRef_pc.mono (Icc_subset_Icc_right ha1))
      (huω_pc.mono (Icc_subset_Icc_left ha_pos.le))
  have hu'_out : ∀ t ∈ Ico (τ₁ ω) (τ₂ ω), u' t = 0 := fun t ht ↦ by
    have hna : ¬(t < a) := not_lt.mpr ((min_le_left _ _).trans ht.1)
    simp [u', hna, huω_out t ht]
  have hBu'_int : IntervalIntegrable (fun s ↦ WithLp.toLp 2 (B s *ᵥ u' s)) volume 0 1 := by
    have h1' : IntervalIntegrable (fun s ↦ WithLp.toLp 2 (B s *ᵥ u' s)) volume 0 a := by
      refine (href.2.2.1.mono_set hsub_0a).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
      rw [uIoc_of_le ha_pos.le]
      filter_upwards [show ∀ᵐ s ∂volume, s ≠ a by rw [ae_iff]; simp] with s hne hs
      have hlt : s < a := lt_of_le_of_ne hs.2 hne
      simp [u', hlt]
    have h2' : IntervalIntegrable (fun s ↦ WithLp.toLp 2 (B s *ᵥ u' s)) volume a 1 := by
      refine (hξ_single.2.2.2.2.2.1.mono_set hsub_a1).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
      rw [uIoc_of_le ha1]
      filter_upwards with s hs; simp [u', not_lt.mpr hs.1.le]
    exact h1'.trans h2'
  have hξ'_single : IsSingleMTERealizationTrajectory
      (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp)) (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u))
      (ξRef 0) (τ₁ ω) (τ₂ ω) uRef u' (ξω ω) := by
    refine ⟨hξ_single.1, hξ_single.2.1, hξ_single.2.2.1, hξ_single.2.2.2.1,
      hξ_single.2.2.2.2.1, hBu'_int, fun t ht ↦ ?_⟩
    rw [hξ_single.2.2.2.2.2.2 t ht]; congr 1
    rcases le_or_gt t (τ₂ ω) with htτ₂ | hτ₂t
    · rw [min_eq_right htτ₂, intervalIntegral.integral_same, intervalIntegral.integral_same]
    · rw [min_eq_left hτ₂t.le]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hτ₂t.le] at hs
      have hna : ¬(s < a) := not_lt.mpr (((min_le_left _ _).trans hξ_single.2.1).trans hs.1)
      simp [u', hna]
  have hQ_int : IntervalIntegrable
      (fun t ↦ (ξω ω t - ξRef t).ofLp ⬝ᵥ (Q *ᵥ (ξω ω t - ξRef t).ofLp)) volume 0 1 :=
    (continuousOn_quadForm Q (hξ_single.2.2.1.sub href.1)).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
  have hL'_int : IntervalIntegrable
      (fun s ↦ llLQRRunCost Q R uRef s (ξω ω s - ξRef s) (u' s)) volume 0 1 := by
    have h1' : IntervalIntegrable
        (fun s ↦ llLQRRunCost Q R uRef s (ξω ω s - ξRef s) (u' s)) volume 0 a := by
      refine (hQ_int.mono_set hsub_0a).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
      rw [uIoc_of_le ha_pos.le]
      filter_upwards [show ∀ᵐ s ∂volume, s ≠ a by rw [ae_iff]; simp] with s hne hs
      have hlt : s < a := lt_of_le_of_ne hs.2 hne
      simp [llLQRRunCost_apply, u', hlt]
    have h2' : IntervalIntegrable
        (fun s ↦ llLQRRunCost Q R uRef s (ξω ω s - ξRef s) (u' s)) volume a 1 := by
      refine (hLω_int.mono_set hsub_a1).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
      rw [uIoc_of_le ha1]
      filter_upwards with s hs; simp [llLQRRunCost_apply, u', not_lt.mpr hs.1.le]
    exact h1'.trans h2'
  have hle := hopt (ξω ω) u' ⟨h0, h1, fun _ _ ↦ trivial, hu'_pc, hu'_out, hξ'_single⟩ hL'_int
  simp only [Dynamics.bolzaCost_apply] at hle
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hLω_int.mono_set hsub_0a) (hLω_int.mono_set hsub_a1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hL'_int.mono_set hsub_0a) (hL'_int.mono_set hsub_a1)] at hle
  have ha1_eq : ∫ s in a..1, llLQRRunCost Q R uRef s (ξω ω s - ξRef s) (u' s) =
      ∫ s in a..1, llLQRRunCost Q R uRef s (ξω ω s - ξRef s) (uω ω s) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ha1]
    filter_upwards with s hs; simp [u', not_lt.mpr hs.1.le]
  have h0a_eq : ∫ s in (0 : ℝ)..a, llLQRRunCost Q R uRef s (ξω ω s - ξRef s) (u' s) =
      ∫ s in (0 : ℝ)..a, (ξω ω s - ξRef s).ofLp ⬝ᵥ (Q *ᵥ (ξω ω s - ξRef s).ofLp) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ha_pos.le]
    filter_upwards [show ∀ᵐ s ∂volume, s ≠ a by rw [ae_iff]; simp] with s hne hs
    have hlt : s < a := lt_of_le_of_ne hs.2 hne
    simp [llLQRRunCost_apply, u', hlt]
  have hR_int : IntervalIntegrable
      (fun s ↦ (uω ω s - uRef s) ⬝ᵥ (R *ᵥ (uω ω s - uRef s))) volume 0 a := by
    simpa [llLQRRunCost_apply] using (hLω_int.mono_set hsub_0a).sub (hQ_int.mono_set hsub_0a)
  have hsplit : ∫ s in (0 : ℝ)..a, llLQRRunCost Q R uRef s (ξω ω s - ξRef s) (uω ω s) =
      (∫ s in (0 : ℝ)..a, (ξω ω s - ξRef s).ofLp ⬝ᵥ (Q *ᵥ (ξω ω s - ξRef s).ofLp)) +
        ∫ s in (0 : ℝ)..a, (uω ω s - uRef s) ⬝ᵥ (R *ᵥ (uω ω s - uRef s)) := by
    simp_rw [llLQRRunCost_apply]
    exact intervalIntegral.integral_add (hQ_int.mono_set hsub_0a) hR_int
  have hR_zero : ∫ s in (0 : ℝ)..a, (uω ω s - uRef s) ⬝ᵥ (R *ᵥ (uω ω s - uRef s)) = 0 :=
    le_antisymm (by linarith) (intervalIntegral.integral_nonneg ha_pos.le fun s _ ↦
      quadForm_nonneg hR.posSemidef _)
  have hR_nn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc (0 : ℝ) a)]
      fun s ↦ (uω ω s - uRef s) ⬝ᵥ (R *ᵥ (uω ω s - uRef s)) :=
    Filter.Eventually.of_forall fun s ↦ quadForm_nonneg hR.posSemidef _
  exact Filter.Eventually.mono (ae_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
    ((intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae ha_pos.le hR_nn hR_int).1 hR_zero))
    fun s hs ↦ sub_eq_zero.1 ((posDef_quad_eq_zero_iff_lqr hR _).1 hs)

private lemma bilevel_postOutage_kkt_of_lt_one {Ω n m : Type*} [Fintype n] [Fintype m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hA_cont : ContinuousOn A (Icc 0 1)) (hB_cont : ContinuousOn B (Icc 0 1))
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    {Ξ₀ : Set (EuclideanSpace ℝ n)} {Uref : Set (m → ℝ)}
    {τ₁ τ₂ : Ω → ℝ} {ξRef : ℝ → EuclideanSpace ℝ n} {uRef : ℝ → m → ℝ}
    {ξω : Ω → ℝ → EuclideanSpace ℝ n} {uω : Ω → ℝ → m → ℝ}
    (hbi : IsBilevelMTEFeasible
      (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp)) (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u))
      Ξ₀ Set.univ Uref (fun _ ↦ Set.univ) τ₁ τ₂
      (fun _ uRef' t ξ u ↦ llLQRRunCost Q R uRef' t (ξ - ξRef t) u)
      (fun ξ1Ref ξ1ω ↦ llLQRTermCost Qf (ξ1ω - ξ1Ref)) ξRef uRef ξω uω)
    {ω : Ω} (hτ₂_lt : τ₂ ω < 1) :
    ∃ μω : ℝ → n → ℝ, ContinuousOn μω (Icc (τ₂ ω) 1) ∧
      μω 1 = Qf *ᵥ (ξω ω 1 - ξRef 1).ofLp ∧
      (∀ t ∈ Icc (τ₂ ω) 1, HasDerivAt μω (-((A t)ᵀ *ᵥ μω t + Q *ᵥ (ξω ω t - ξRef t).ofLp)) t) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo (τ₂ ω) 1)),
        R *ᵥ (uω ω t - uRef t) + (B t)ᵀ *ᵥ μω t = 0) := by
  classical
  obtain ⟨⟨-, -, -, huRef_pc, href⟩, hω_all⟩ := hbi
  obtain ⟨hfeas, hLω_int, hopt⟩ := hω_all ω
  obtain ⟨h0, -, -, huω_pc, huω_out, hξ_single⟩ := hfeas
  have hτ₂0 : 0 ≤ τ₂ ω := hξ_single.1.trans hξ_single.2.1
  have hsub_0τ₂ : uIcc 0 (τ₂ ω) ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hτ₂0, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hτ₂_lt.le
  have hsub_τ₂1 : uIcc (τ₂ ω) 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hτ₂_lt.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hτ₂0
  have hA_post := (continuousOn_matrixMulVecCLM (hA_cont.mono (Icc_subset_Icc_left hτ₂0))).1
  obtain ⟨μω, hμ_cont, hμ_1, hμ_deriv, -, hstat⟩ := llLQR_kkt_on_Icc (outage := ∅) hτ₂_lt
    hQ hQf hR (hA_cont.mono (Icc_subset_Icc_left hτ₂0)) (hB_cont.mono (Icc_subset_Icc_left hτ₂0))
    (huRef_pc.mono (Icc_subset_Icc_left hτ₂0))
    (isPiecewiseAdmissibleProcess_sub_ref_of_singleMTE hA_cont hB_cont
      href huRef_pc hξ_single huω_pc hτ₂_lt.le hLω_int)
    (huω_pc.mono (Icc_subset_Icc_left hτ₂0)) (fun _ h ↦ False.elim h)
    (fun e' u' hadm' hu'_pc _ ↦ by
      obtain ⟨he'_init, he'_cont, -, hd'_int, hL'_int, F_e, hde'⟩ := hadm'
      let ξg : ℝ → EuclideanSpace ℝ n := fun t ↦ if t ≤ τ₂ ω then ξω ω t else ξRef t + e' t
      let ug : ℝ → m → ℝ := fun t ↦ if t ≤ τ₂ ω then uω ω t else u' t
      have hAe'_int :
          IntervalIntegrable (fun s ↦ WithLp.toLp 2 (A s *ᵥ (e' s).ofLp)) volume (τ₂ ω) 1 :=
        (hA_post.clm_apply he'_cont).intervalIntegrable_of_Icc (μ := volume) hτ₂_lt.le
      have hξg_cont : ContinuousOn ξg (Icc 0 1) := by
        rw [← Icc_union_Icc_eq_Icc hτ₂0 hτ₂_lt.le]
        refine ContinuousOn.union_of_isClosed
          (hξ_single.2.2.1.mono (Icc_subset_Icc_right hτ₂_lt.le) |>.congr fun t ht ↦
            ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h)
          ((href.1.mono (Icc_subset_Icc_left hτ₂0) |>.add he'_cont).congr fun t ht ↦ by
            rcases eq_or_lt_of_le ht.1 with rfl | hlt
            · simp [ξg, he'_init]
            · simp [ξg, hlt.not_ge]) isClosed_Icc isClosed_Icc
      have hug_pc : IsPiecewiseContinuousOn ug (Icc 0 1) :=
        isPiecewiseContinuousOn_ite_le (huω_pc.mono (Icc_subset_Icc_right hτ₂_lt.le)) hu'_pc
      have hug_out : ∀ t ∈ Ico (τ₁ ω) (τ₂ ω), ug t = 0 := fun t ht ↦ by
        simp [ug, ht.2.le, huω_out t ht]
      have hBu'_int :
          IntervalIntegrable (fun s ↦ WithLp.toLp 2 (B s *ᵥ u' s)) volume (τ₂ ω) 1 := by
        have hdyn_u : ∀ s, WithLp.toLp 2 (B s *ᵥ u' s) =
            llLQRDyn A B uRef s (e' s) (u' s) -
              WithLp.toLp 2 (A s *ᵥ (e' s).ofLp) + WithLp.toLp 2 (B s *ᵥ uRef s) := fun s ↦ by
          ext i
          simp only [llLQRDyn_apply, Matrix.mulVec_sub, PiLp.sub_apply, PiLp.add_apply,
            Pi.add_apply, Pi.sub_apply]
          ring
        simp_rw [hdyn_u]
        exact (hd'_int.sub hAe'_int).add (href.2.2.1.mono_set hsub_τ₂1)
      have hBug_int : IntervalIntegrable (fun s ↦ WithLp.toLp 2 (B s *ᵥ ug s)) volume 0 1 := by
        have h1 : IntervalIntegrable (fun s ↦ WithLp.toLp 2 (B s *ᵥ ug s)) volume 0 (τ₂ ω) :=
          (hξ_single.2.2.2.2.2.1.mono_set hsub_0τ₂).congr_ae
            ((ae_restrict_iff' measurableSet_uIoc).mpr (by
              rw [uIoc_of_le hτ₂0]
              filter_upwards with s hs; simp [ug, hs.2]))
        have h2 : IntervalIntegrable (fun s ↦ WithLp.toLp 2 (B s *ᵥ ug s)) volume (τ₂ ω) 1 :=
          hBu'_int.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (by
            rw [uIoc_of_le hτ₂_lt.le]
            filter_upwards with s hs; simp [ug, not_le.mpr hs.1]))
        exact h1.trans h2
      have hA_g :
          IntervalIntegrable (fun s ↦ WithLp.toLp 2 (A s *ᵥ (ξg s).ofLp)) volume 0 1 :=
        ((continuousOn_matrixMulVecCLM hA_cont).1.clm_apply
          hξg_cont).intervalIntegrable_of_Icc (μ := volume) zero_le_one
      have hξg_single : IsSingleMTERealizationTrajectory
          (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp)) (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u))
          (ξRef 0) (τ₁ ω) (τ₂ ω) uRef ug ξg := by
        refine ⟨hξ_single.1, hξ_single.2.1, hξg_cont, hA_g,
          hξ_single.2.2.2.2.1, hBug_int, fun t ht ↦ ?_⟩
        rcases le_or_gt t (τ₂ ω) with htτ₂ | hτ₂t
        · have hs := hξ_single.2.2.2.2.2.2 t ht
          rw [min_eq_right htτ₂, intervalIntegral.integral_same, add_zero] at hs ⊢
          simp only [ξg, htτ₂, ↓reduceIte]; rw [hs]; congr 2
          refine intervalIntegral.integral_congr fun s hs_i ↦ ?_
          rw [uIcc_of_le ht.1] at hs_i
          dsimp only [ξg]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hs_i.2.trans htτ₂) h]
        · have hsub_τ₂t : uIcc (τ₂ ω) t ⊆ uIcc (0 : ℝ) 1 := by
            rw [uIcc_of_le hτ₂t.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hτ₂0 ht.2
          have hsub_u' : uIcc (τ₂ ω) t ⊆ uIcc (τ₂ ω) 1 := by
            rw [uIcc_of_le hτ₂t.le, uIcc_of_le hτ₂_lt.le]; exact Icc_subset_Icc_right ht.2
          rw [min_eq_left (hξ_single.2.1.trans hτ₂t.le), min_eq_left hτ₂t.le,
            ← intervalIntegral.integral_add_adjacent_intervals
              (hA_g.mono_set hsub_0τ₂) (hA_g.mono_set hsub_τ₂t)]
          have h0τ₂ := hξ_single.2.2.2.2.2.2 (τ₂ ω) ⟨hτ₂0, hτ₂_lt.le⟩
          rw [min_eq_left hξ_single.2.1, min_eq_right le_rfl, intervalIntegral.integral_same,
            add_zero] at h0τ₂
          have hA_0 : ∫ s in (0 : ℝ)..τ₂ ω, WithLp.toLp 2 (A s *ᵥ (ξg s).ofLp) =
              ∫ s in (0 : ℝ)..τ₂ ω, WithLp.toLp 2 (A s *ᵥ (ξω ω s).ofLp) :=
            intervalIntegral.integral_congr fun s hs_i ↦ by
              rw [uIcc_of_le hτ₂0] at hs_i
              dsimp only [ξg]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_i.2 h]
          have ha_e := hAe'_int.mono_set hsub_u'
          have hb_du : IntervalIntegrable
              (fun s ↦ WithLp.toLp 2 (B s *ᵥ (u' s - uRef s))) volume (τ₂ ω) t := by
            have heq_du : ∀ s, WithLp.toLp 2 (B s *ᵥ (u' s - uRef s)) =
                llLQRDyn A B uRef s (e' s) (u' s) - WithLp.toLp 2 (A s *ᵥ (e' s).ofLp) :=
              fun s ↦ by ext i; simp [llLQRDyn_apply]
            simp_rw [heq_du]; exact (hd'_int.sub hAe'_int).mono_set hsub_u'
          have hA_1 : ∫ s in τ₂ ω..t, WithLp.toLp 2 (A s *ᵥ (ξg s).ofLp) =
              (∫ s in τ₂ ω..t, WithLp.toLp 2 (A s *ᵥ (ξRef s).ofLp)) +
                ∫ s in τ₂ ω..t, WithLp.toLp 2 (A s *ᵥ (e' s).ofLp) := by
            rw [← intervalIntegral.integral_add (href.2.1.mono_set hsub_τ₂t) ha_e]
            refine intervalIntegral.integral_congr_ae ?_
            rw [uIoc_of_le hτ₂t.le]
            filter_upwards with s hs_i
            have hna : ¬(s ≤ τ₂ ω) := not_le.mpr hs_i.1
            ext i; simp [ξg, hna, Matrix.mulVec_add]
          have hB_1 : ∫ s in τ₂ ω..t, WithLp.toLp 2 (B s *ᵥ ug s) =
              (∫ s in τ₂ ω..t, WithLp.toLp 2 (B s *ᵥ uRef s)) +
                ∫ s in τ₂ ω..t, WithLp.toLp 2 (B s *ᵥ (u' s - uRef s)) := by
            rw [← intervalIntegral.integral_add (href.2.2.1.mono_set hsub_τ₂t) hb_du]
            refine intervalIntegral.integral_congr_ae ?_
            rw [uIoc_of_le hτ₂t.le]
            filter_upwards with s hs_i
            have hna : ¬(s ≤ τ₂ ω) := not_le.mpr hs_i.1
            ext i; simp [ug, hna, Matrix.mulVec_sub]
          have href_t := href.2.2.2 t ht
          have href_τ₂ := href.2.2.2 (τ₂ ω) ⟨hτ₂0, hτ₂_lt.le⟩
          rw [← intervalIntegral.integral_add_adjacent_intervals
              (href.2.1.mono_set hsub_0τ₂) (href.2.1.mono_set hsub_τ₂t),
            ← intervalIntegral.integral_add_adjacent_intervals
              (href.2.2.1.mono_set hsub_0τ₂) (href.2.2.1.mono_set hsub_τ₂t)] at href_t
          have he'_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F_e)
            ((uIcc_of_le hτ₂t.le).symm ▸ he'_cont.mono (Icc_subset_Icc_right ht.2))
            (fun s hs_i ↦ by
              rw [min_eq_left hτ₂t.le, max_eq_right hτ₂t.le] at hs_i
              exact hde' s ⟨⟨hs_i.1.1, hs_i.1.2.trans_le ht.2⟩, hs_i.2⟩)
            (hd'_int.mono_set hsub_u')
          have he'_split : ∫ s in τ₂ ω..t, llLQRDyn A B uRef s (e' s) (u' s) =
              (∫ s in τ₂ ω..t, WithLp.toLp 2 (A s *ᵥ (e' s).ofLp)) +
                ∫ s in τ₂ ω..t, WithLp.toLp 2 (B s *ᵥ (u' s - uRef s)) := by
            rw [← intervalIntegral.integral_add ha_e hb_du]
            refine intervalIntegral.integral_congr fun s _ ↦ ?_; ext i; simp [llLQRDyn_apply]
          simp only [ξg, not_le.mpr hτ₂t, ↓reduceIte]
          rw [hA_0, hA_1, hB_1]; rw [he'_split, he'_init] at he'_ftc
          dsimp only at h0τ₂ href_t href_τ₂
          exact (calc ξRef 0 + ((∫ s in (0 : ℝ)..τ₂ ω, WithLp.toLp 2 (A s *ᵥ (ξω ω s).ofLp)) +
                ((∫ s in τ₂ ω..t, WithLp.toLp 2 (A s *ᵥ (ξRef s).ofLp)) +
                  ∫ s in τ₂ ω..t, WithLp.toLp 2 (A s *ᵥ (e' s).ofLp))) +
              (∫ s in (0 : ℝ)..τ₁ ω, WithLp.toLp 2 (B s *ᵥ uRef s)) +
              ((∫ s in τ₂ ω..t, WithLp.toLp 2 (B s *ᵥ uRef s)) +
                ∫ s in τ₂ ω..t, WithLp.toLp 2 (B s *ᵥ (u' s - uRef s)))
              = (ξRef 0 + (∫ s in (0 : ℝ)..τ₂ ω, WithLp.toLp 2 (A s *ᵥ (ξω ω s).ofLp)) +
                  ∫ s in (0 : ℝ)..τ₁ ω, WithLp.toLp 2 (B s *ᵥ uRef s)) +
                ((∫ s in τ₂ ω..t, WithLp.toLp 2 (A s *ᵥ (ξRef s).ofLp)) +
                  ∫ s in τ₂ ω..t, WithLp.toLp 2 (B s *ᵥ uRef s)) +
                ((∫ s in τ₂ ω..t, WithLp.toLp 2 (A s *ᵥ (e' s).ofLp)) +
                  ∫ s in τ₂ ω..t, WithLp.toLp 2 (B s *ᵥ (u' s - uRef s))) := by abel
            _ = ξω ω (τ₂ ω) + (ξRef t - ξRef (τ₂ ω)) +
                (e' t - (ξω ω (τ₂ ω) - ξRef (τ₂ ω))) := by
                rw [← h0τ₂, he'_ftc, href_t, href_τ₂]; abel
            _ = ξRef t + e' t := by abel).symm
      have hLg_int : IntervalIntegrable
          (fun s ↦ llLQRRunCost Q R uRef s (ξg s - ξRef s) (ug s)) volume 0 1 := by
        have h1 : IntervalIntegrable
            (fun s ↦ llLQRRunCost Q R uRef s (ξg s - ξRef s) (ug s)) volume 0 (τ₂ ω) :=
          (hLω_int.mono_set hsub_0τ₂).congr_ae
            ((ae_restrict_iff' measurableSet_uIoc).mpr (by
              rw [uIoc_of_le hτ₂0]
              filter_upwards with s hs; simp [ξg, ug, hs.2]))
        have h2 : IntervalIntegrable
            (fun s ↦ llLQRRunCost Q R uRef s (ξg s - ξRef s) (ug s)) volume (τ₂ ω) 1 :=
          hL'_int.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (by
            rw [uIoc_of_le hτ₂_lt.le]
            filter_upwards with s hs; simp [ξg, ug, not_le.mpr hs.1]))
        exact h1.trans h2
      have hle := hopt ξg ug
        ⟨by simp [ξg, hτ₂0, h0], trivial, fun _ _ ↦ trivial, hug_pc, hug_out, hξg_single⟩ hLg_int
      simp only [Dynamics.bolzaCost_apply] at hle ⊢
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hLω_int.mono_set hsub_0τ₂) (hLω_int.mono_set hsub_τ₂1),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hLg_int.mono_set hsub_0τ₂) (hLg_int.mono_set hsub_τ₂1)] at hle
      have h0τ₂_eq : ∫ s in (0 : ℝ)..τ₂ ω, llLQRRunCost Q R uRef s (ξg s - ξRef s) (ug s) =
          ∫ s in (0 : ℝ)..τ₂ ω, llLQRRunCost Q R uRef s (ξω ω s - ξRef s) (uω ω s) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hτ₂0]
        filter_upwards with s hs; simp [ξg, ug, hs.2]
      have hτ₂1_eq : ∫ s in τ₂ ω..1, llLQRRunCost Q R uRef s (ξg s - ξRef s) (ug s) =
          ∫ s in τ₂ ω..1, llLQRRunCost Q R uRef s (e' s) (u' s) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hτ₂_lt.le]
        filter_upwards with s hs; simp [ξg, ug, not_le.mpr hs.1]
      have h1_eq : ξg 1 - ξRef 1 = e' 1 := by simp [ξg, not_le.mpr hτ₂_lt]
      rw [h0τ₂_eq, hτ₂1_eq, h1_eq] at hle; linarith)
  have hψ_pc : IsPiecewiseContinuousOn
      ((∅ : Set ℝ)ᶜ.indicator (fun t ↦ R *ᵥ (uω ω t - uRef t) + (B t)ᵀ *ᵥ μω t))
      (Icc (τ₂ ω) 1) := by
    rw [compl_empty, indicator_univ, isPiecewiseContinuousOn_iff]
    rw [isPiecewiseContinuousOn_iff] at huω_pc huRef_pc
    obtain ⟨F₁, hF₁⟩ := huω_pc; obtain ⟨F₂, hF₂⟩ := huRef_pc
    have hsub1 : Icc (τ₂ ω) 1 \ ((F₁ ∪ F₂ : Finset ℝ) : Set ℝ) ⊆ Icc 0 1 \ (F₁ : Set ℝ) :=
      fun s hs ↦ ⟨Icc_subset_Icc_left hτ₂0 hs.1,
        fun h ↦ hs.2 (Finset.mem_coe.mpr (Finset.mem_union_left F₂ h))⟩
    have hsub2 : Icc (τ₂ ω) 1 \ ((F₁ ∪ F₂ : Finset ℝ) : Set ℝ) ⊆ Icc 0 1 \ (F₂ : Set ℝ) :=
      fun s hs ↦ ⟨Icc_subset_Icc_left hτ₂0 hs.1,
        fun h ↦ hs.2 (Finset.mem_coe.mpr (Finset.mem_union_right F₁ h))⟩
    exact ⟨F₁ ∪ F₂, ((continuous_mulVec_const R).comp_continuousOn
      ((hF₁.mono hsub1).sub (hF₂.mono hsub2))).add
      (continuous_transpose_mulVec_pair.comp_continuousOn
        ((hB_cont.mono (Set.sdiff_subset.trans (Icc_subset_Icc_left hτ₂0))).prodMk
          (hμ_cont.mono Set.sdiff_subset)))⟩
  exact ⟨μω, hμ_cont, hμ_1, hμ_deriv,
    (hstat hψ_pc).1.mono fun _ ht ↦ ht fun h ↦ False.elim h⟩

/-- Bi-level to post-outage LQR KKT necessity: when `τ₂ ω ≤ 1` for every realization `ω`, any
solution of `IsBilevelMTEFeasible` with `Ξ₁ = univ` and `Uω = univ` admits post-outage costates
`μ ω` on `[τ₂ ω, 1]` satisfying the terminal condition, adjoint ODE, and almost-everywhere
stationarity on `(τ₂ ω, 1)`. -/
theorem exists_postOutageCostate_ae_of_isBilevelMTEFeasible {Ω n m : Type*}
    [Fintype n] [Fintype m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hA_cont : ContinuousOn A (Icc 0 1)) (hB_cont : ContinuousOn B (Icc 0 1))
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    {Ξ₀ : Set (EuclideanSpace ℝ n)} {Uref : Set (m → ℝ)}
    {τ₁ τ₂ : Ω → ℝ} {ξRef : ℝ → EuclideanSpace ℝ n} {uRef : ℝ → m → ℝ}
    {ξω : Ω → ℝ → EuclideanSpace ℝ n} {uω : Ω → ℝ → m → ℝ}
    (hbi : IsBilevelMTEFeasible
      (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp)) (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u))
      Ξ₀ Set.univ Uref (fun _ ↦ Set.univ) τ₁ τ₂
      (fun _ uRef' t ξ u ↦ llLQRRunCost Q R uRef' t (ξ - ξRef t) u)
      (fun ξ1Ref ξ1ω ↦ llLQRTermCost Qf (ξ1ω - ξ1Ref)) ξRef uRef ξω uω)
    (hτ₂_le : ∀ ω : Ω, τ₂ ω ≤ 1) :
    ∃ μ : Ω → ℝ → n → ℝ, ∀ ω : Ω,
      ContinuousOn (μ ω) (Icc (τ₂ ω) 1) ∧
      μ ω 1 = Qf *ᵥ (ξω ω 1 - ξRef 1).ofLp ∧
      (∀ t ∈ Icc (τ₂ ω) 1,
        HasDerivAt (μ ω) (-((A t)ᵀ *ᵥ μ ω t + Q *ᵥ (ξω ω t - ξRef t).ofLp)) t) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo (τ₂ ω) 1)),
        R *ᵥ (uω ω t - uRef t) + (B t)ᵀ *ᵥ μ ω t = 0) := by
  classical
  have hex : ∀ ω : Ω, ∃ μω : ℝ → n → ℝ,
      ContinuousOn μω (Icc (τ₂ ω) 1) ∧ μω 1 = Qf *ᵥ (ξω ω 1 - ξRef 1).ofLp ∧
      (∀ t ∈ Icc (τ₂ ω) 1,
        HasDerivAt μω (-((A t)ᵀ *ᵥ μω t + Q *ᵥ (ξω ω t - ξRef t).ofLp)) t) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo (τ₂ ω) 1)),
        R *ᵥ (uω ω t - uRef t) + (B t)ᵀ *ᵥ μω t = 0) := fun ω ↦ by
    rcases lt_or_eq_of_le (hτ₂_le ω) with hlt | heq
    · exact bilevel_postOutage_kkt_of_lt_one hA_cont hB_cont hQ hQf hR hbi hlt
    · let μ₁ : n → ℝ := Qf *ᵥ (ξω ω 1 - ξRef 1).ofLp
      let d₁ : n → ℝ := -((A 1)ᵀ *ᵥ μ₁ + Q *ᵥ (ξω ω 1 - ξRef 1).ofLp)
      refine ⟨fun t ↦ μ₁ + (t - 1) • d₁,
        (continuous_const.add ((continuous_id.sub continuous_const).smul
          continuous_const)).continuousOn,
        by simp [μ₁], fun t ht ↦ ?_, by rw [heq, Ioo_self]; simp⟩
      have ht1 : t = 1 := le_antisymm ht.2 (heq ▸ ht.1)
      subst ht1
      have hd : HasDerivAt (fun t : ℝ ↦ μ₁ + (t - 1) • d₁) d₁ (1 : ℝ) := by
        simpa using (((hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)).smul_const d₁).const_add μ₁
      exact hd.congr_deriv (by simp [μ₁, d₁])
  exact ⟨fun ω ↦ (hex ω).choose, fun ω ↦ (hex ω).choose_spec⟩

/-- Bi-level to single-level MTE BOC necessity bridge: when `τ₂ ω < 1`, `uRef` is continuous on
`[0, 1]`, and `uω ω` is continuous on the pre-outage interval `[0, min (τ₁ ω) 1)` and post-outage
recovery interval `[min (τ₂ ω) 1, 1]`, any solution of `IsBilevelMTEFeasible` satisfying path
constraints `(Cref, Cω)` admits post-outage costates `μ` such that `(ξRef, uRef, ξω, uω, μ)`
solves `IsContinuousMTESingleLevel`. -/
theorem exists_isContinuousMTESingleLevel_of_isBilevelMTEFeasible
    {Ω n m ιCref ιCω : Type*} [Fintype n] [Fintype m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {Q Qf : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hA_cont : ContinuousOn A (Icc 0 1)) (hB_cont : ContinuousOn B (Icc 0 1))
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    {Ξ₀ : Set (EuclideanSpace ℝ n)} {Uref : Set (m → ℝ)}
    {Cref : EuclideanSpace ℝ n → (m → ℝ) → ιCref → ℝ}
    {Cω : Ω → EuclideanSpace ℝ n → (m → ℝ) → ιCω → ℝ}
    {τ₁ τ₂ : Ω → ℝ} {ξRef : ℝ → EuclideanSpace ℝ n} {uRef : ℝ → m → ℝ}
    {ξω : Ω → ℝ → EuclideanSpace ℝ n} {uω : Ω → ℝ → m → ℝ}
    (hbi : IsBilevelMTEFeasible
      (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp)) (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u))
      Ξ₀ Set.univ Uref (fun _ ↦ Set.univ) τ₁ τ₂
      (fun _ uRef' t ξ u ↦ llLQRRunCost Q R uRef' t (ξ - ξRef t) u)
      (fun ξ1Ref ξ1ω ↦ llLQRTermCost Qf (ξ1ω - ξ1Ref)) ξRef uRef ξω uω)
    (hτ₂_lt : ∀ ω : Ω, τ₂ ω < 1)
    (hCref : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : ιCref, Cref (ξRef t) (uRef t) i ≤ 0)
    (hCω : ∀ ω : Ω, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : ιCω, Cω ω (ξω ω t) (uω ω t) i ≤ 0)
    (huRef_cont : ContinuousOn uRef (Icc 0 1))
    (huω_pre_cont : ∀ ω : Ω, ContinuousOn (uω ω) (Ico 0 (min (τ₁ ω) 1)))
    (huω_post_cont : ∀ ω : Ω, ContinuousOn (uω ω) (Icc (min (τ₂ ω) 1) 1)) :
    ∃ μ : Ω → ℝ → n → ℝ,
      IsContinuousMTESingleLevel A B Q Qf R Ξ₀ Set.univ Uref Cref Cω τ₁ τ₂ ξRef uRef ξω uω μ := by
  obtain ⟨μ, hμ_all⟩ := exists_postOutageCostate_ae_of_isBilevelMTEFeasible
    hA_cont hB_cont hQ hQf hR hbi fun ω ↦ (hτ₂_lt ω).le
  have href_adm := hbi.1
  have hω_all := hbi.2
  have href := href_adm.2.2.2.2
  refine ⟨μ, (isContinuousMTESingleLevel_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨href_adm, hCref, fun ω ↦ ?_⟩⟩
  obtain ⟨hfeas, -, -⟩ := hω_all ω
  obtain ⟨h0, -, -, huω_pc, huω_out, hξ_single⟩ := hfeas
  obtain ⟨hμ_cont, hμ_1, hμ_deriv, hstat_ae⟩ := hμ_all ω
  have hτ₁ : 0 ≤ τ₁ ω := hξ_single.1
  have hτ₁₂ : τ₁ ω ≤ τ₂ ω := hξ_single.2.1
  have hξ_pre : ∀ t ∈ Icc (0 : ℝ) (min (τ₁ ω) 1), ξω ω t = ξRef t := by
    let a : ℝ := min (τ₁ ω) 1
    have ha0 : 0 ≤ a := le_min hτ₁ zero_le_one
    have ha1 : a ≤ 1 := min_le_right _ _
    let A_clm : ℝ → (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) := fun t ↦ matrixMulVecCLM (A t)
    have hA_clm_cont : ContinuousOn A_clm (Icc 0 a) :=
      (continuousOn_matrixMulVecCLM hA_cont).1.mono (Icc_subset_Icc_right ha1)
    let b : ℝ → EuclideanSpace ℝ n := fun s ↦ WithLp.toLp 2 (B s *ᵥ uRef s)
    have hb_int : IntegrableOn b (Icc 0 a) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp href.2.2.1).mono_set
        (Icc_subset_Icc_right ha1)
    have hlip := ODE.isCaratheodoryLipschitzOn_linear ha0
      (hA_clm_cont.aestronglyMeasurable measurableSet_Icc) hA_clm_cont.norm.integrableOn_Icc hb_int
    have h1 : EqOn (ξω ω) (hlip.forwardSol (ξRef 0)) (Icc 0 a) :=
      hlip.eqOn_forwardSol_of_eq_add_intervalIntegral
        (hξ_single.2.2.1.mono (Icc_subset_Icc_right ha1)) fun t ht ↦ by
          have hsub_t : uIcc 0 t ⊆ uIcc 0 a :=
            (uIcc_of_le ht.1).symm ▸ (uIcc_of_le ha0).symm ▸ Icc_subset_Icc_right ht.2
          have hA_iv := ((hA_clm_cont.clm_apply
            (hξ_single.2.2.1.mono (Icc_subset_Icc_right ha1))).intervalIntegrable_of_Icc
            (μ := volume) ha0).mono_set hsub_t
          have hb_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (hb_int.mono_set (Icc_subset_Icc_right ht.2))
          have hs := isSingleMTERealizationTrajectory_pre_outage hξ_single ht.1 (ht.2.trans ha1)
            (ht.2.trans (min_le_left _ _))
          simp_rw [← matrixMulVecCLM_apply] at hs
          rwa [add_assoc, ← intervalIntegral.integral_add hA_iv hb_iv] at hs
    have h2 : EqOn ξRef (hlip.forwardSol (ξRef 0)) (Icc 0 a) :=
      hlip.eqOn_forwardSol_of_eq_add_intervalIntegral
        (href.1.mono (Icc_subset_Icc_right ha1)) fun t ht ↦ by
          have hsub_t : uIcc 0 t ⊆ uIcc 0 a :=
            (uIcc_of_le ht.1).symm ▸ (uIcc_of_le ha0).symm ▸ Icc_subset_Icc_right ht.2
          have hA_iv := ((hA_clm_cont.clm_apply
            (href.1.mono (Icc_subset_Icc_right ha1))).intervalIntegrable_of_Icc
            (μ := volume) ha0).mono_set hsub_t
          have hb_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (hb_int.mono_set (Icc_subset_Icc_right ht.2))
          have hs := href.2.2.2 t ⟨ht.1, ht.2.trans ha1⟩
          dsimp only at hs; simp_rw [← matrixMulVecCLM_apply] at hs
          rwa [add_assoc, ← intervalIntegral.integral_add hA_iv hb_iv] at hs
    exact fun t ht ↦ (h1 ht).trans (h2 ht).symm
  have hu_pre : ∀ t ∈ Ico (0 : ℝ) (min (τ₁ ω) 1), uω ω t = uRef t := by
    let a : ℝ := min (τ₁ ω) 1
    rcases eq_or_lt_of_le (le_min hτ₁ zero_le_one) with ha0 | ha_pos
    · intro t ht; rw [← ha0] at ht; exact False.elim (not_lt_of_ge ht.1 ht.2)
    · exact eqOn_of_ae_eq_Ioo_continuousOn ha_pos Ioo_subset_Ico_self Ico_subset_Icc_self
        (huω_pre_cont ω)
        (huRef_cont.mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right (min_le_right _ _))))
        (bilevel_ae_uω_eq_uRef_pre_outage hR hbi ha_pos)
  have hstat_pt :
      ∀ t ∈ Icc (min (τ₂ ω) 1) 1, R *ᵥ (uω ω t - uRef t) + (B t)ᵀ *ᵥ μ ω t = 0 := by
    have huω_post := huω_post_cont ω
    rw [min_eq_left (hτ₂_lt ω).le] at huω_post ⊢
    have hr_cont :
        ContinuousOn (fun t ↦ R *ᵥ (uω ω t - uRef t) + (B t)ᵀ *ᵥ μ ω t) (Icc (τ₂ ω) 1) :=
      ((continuous_mulVec_const R).comp_continuousOn
        (huω_post.sub (huRef_cont.mono (Icc_subset_Icc_left (hτ₁.trans hτ₁₂))))).add
        (continuous_transpose_mulVec_pair.comp_continuousOn
          ((hB_cont.mono (Icc_subset_Icc_left (hτ₁.trans hτ₁₂))).prodMk hμ_cont))
    exact eqOn_of_ae_eq_Ioo_continuousOn (hτ₂_lt ω) Ioo_subset_Icc_self Subset.rfl
      hr_cont continuousOn_const hstat_ae
  refine ⟨hτ₁, hτ₁₂, h0, isSingleMTERealizationTrajectory_zero hξ_single, trivial,
    hξ_pre, hu_pre, huω_out, hξ_single, huω_pc, hCω ω, ?_, hμ_1, ⟨∅, ?_⟩, hstat_pt⟩
  · rwa [min_eq_left (hτ₂_lt ω).le]
  · rw [min_eq_left (hτ₂_lt ω).le]; exact fun t ht ↦ hμ_deriv t (Ioo_subset_Icc_self ht.1)

/-- Explicit `1 × 1` (`Fin 1`) trajectory and costate witness with `A = 0`, `B = 1`, `Q = 0`,
`Qf = 1`, `R = 1`, `Ξ₀ = {0}`, `Ξ₁ = univ`, `Uref = univ`, constant nominal control `uRef = 1`
(`ξRef t = t`), single outage `[1/4, 1/2)`, piecewise recovery control `uω = 1` on `[0, 1/4)`,
`0` on `[1/4, 1/2)`, `7/6` on `[1/2, 1]`, and constant post-outage costate `μ = -1/6` satisfying
`IsContinuousMTESingleLevel` and `IsBilevelMTEFeasible` simultaneously. -/
theorem exists_continuousMTESingleLevel_witness :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Qf : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ξ₀ : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let Cref : EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) → Empty → ℝ := fun _ _ e ↦ e.elim
    let Cω : PUnit → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) → Empty → ℝ := fun _ _ _ e ↦ e.elim
    let τ₁ : PUnit → ℝ := fun _ ↦ 1 / 4
    let τ₂ : PUnit → ℝ := fun _ ↦ 1 / 2
    let ξRef : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
    let uRef : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    let ξω : PUnit → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun _ t ↦ WithLp.toLp 2 (fun _ ↦ min (1 / 4) t + (7 / 6) * (t - min (1 / 2) t))
    let uω : PUnit → ℝ → Fin 1 → ℝ :=
      fun _ t _ ↦ if t < 1 / 4 then 1 else if t < 1 / 2 then 0 else 7 / 6
    let μ : PUnit → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ -(1 / 6)
    IsContinuousMTESingleLevel A B Q Qf R Ξ₀ Set.univ Set.univ Cref Cω τ₁ τ₂ ξRef uRef ξω uω μ ∧
      IsBilevelMTEFeasible
        (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp)) (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u))
        Ξ₀ Set.univ Set.univ (fun _ ↦ Set.univ) τ₁ τ₂
        (fun _ uRef' t ξ u ↦ llLQRRunCost Q R uRef' t (ξ - ξRef t) u)
        (fun ξ1Ref ξ1ω ↦ llLQRTermCost Qf (ξ1ω - ξ1Ref)) ξRef uRef ξω uω := by
  intro A B Q Qf R Ξ₀ Cref Cω τ₁ τ₂ ξRef uRef ξω uω μ
  have href : IsRefTrajectory
      (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp)) (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u))
      (ξRef 0) ξRef uRef := by
    rw [isRefTrajectory_def]
    refine ⟨((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_id)).continuousOn,
      (by simp only [A, Matrix.zero_mulVec, WithLp.toLp_zero]; exact intervalIntegrable_const),
      (by dsimp only [B, uRef]; exact intervalIntegrable_const), fun t _ ↦ ?_⟩
    ext i; simp [ξRef, A, B, uRef]
  have href_adm : IsRefAdmissible
      (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp)) (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u))
      Ξ₀ Set.univ Set.univ ξRef uRef := by
    rw [isRefAdmissible_def]
    exact ⟨Set.mem_singleton_iff.mpr (by ext i; simp [ξRef]), trivial, fun _ _ ↦ trivial,
      isPiecewiseContinuousOn_of_continuousOn continuousOn_const, href⟩
  have hsingle : IsContinuousMTESingleLevel
      A B Q Qf R Ξ₀ Set.univ Set.univ Cref Cω τ₁ τ₂ ξRef uRef ξω uω μ := by
    refine (isContinuousMTESingleLevel_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨href_adm, fun _ _ e ↦ e.elim, fun _ ↦ ?_⟩
    have hξ_cont : ContinuousOn (ξω PUnit.unit) (Icc 0 1) :=
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦
        (continuous_const.min continuous_id).add (continuous_const.mul
          (continuous_id.sub (continuous_const.min continuous_id))))).continuousOn
    have hu_pc : IsPiecewiseContinuousOn (uω PUnit.unit) (Icc 0 1) := by
      have heq : uω PUnit.unit = fun t ↦ if t < 1 / 4 then (fun _ ↦ 1)
          else if t < 1 / 2 then (fun _ ↦ 0) else (fun _ ↦ 7 / 6) := by
        ext t i; dsimp only [uω]; split_ifs <;> rfl
      rw [heq]
      exact isPiecewiseContinuousOn_ite_lt
        (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
        (isPiecewiseContinuousOn_ite_lt
          (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
          (isPiecewiseContinuousOn_of_continuousOn continuousOn_const))
    have hsingle_traj : IsSingleMTERealizationTrajectory
        (fun t x ↦ WithLp.toLp 2 (A t *ᵥ x.ofLp)) (fun t _ u ↦ WithLp.toLp 2 (B t *ᵥ u))
        (ξRef 0) (τ₁ PUnit.unit) (τ₂ PUnit.unit) uRef (uω PUnit.unit) (ξω PUnit.unit) := by
      rw [isSingleMTERealizationTrajectory_def]
      refine ⟨by norm_num, by norm_num, hξ_cont,
        (by simp only [A, Matrix.zero_mulVec, WithLp.toLp_zero]; exact intervalIntegrable_const),
        (by dsimp only [B, uRef]; exact intervalIntegrable_const), ?_, fun t _ ↦ ?_⟩
      · have h1 : IntervalIntegrable
            (fun s ↦ WithLp.toLp 2 (B s *ᵥ uω PUnit.unit s)) volume 0 (1 / 4) :=
          (intervalIntegrable_const (c := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))).congr_ae
            ((ae_restrict_iff' measurableSet_uIoc).mpr (by
              rw [uIoc_of_le (by norm_num)]
              filter_upwards [show ∀ᵐ s ∂volume, s ≠ (1 / 4 : ℝ) by rw [ae_iff]; simp]
                with s hne hs
              have hlt : s < 1 / 4 := lt_of_le_of_ne hs.2 hne
              ext i; dsimp only [B, uω]
              rw [Matrix.one_mulVec, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]))
        have h2 : IntervalIntegrable
            (fun s ↦ WithLp.toLp 2 (B s *ᵥ uω PUnit.unit s)) volume (1 / 4) (1 / 2) :=
          (intervalIntegrable_const (c := (0 : EuclideanSpace ℝ (Fin 1)))).congr_ae
            ((ae_restrict_iff' measurableSet_uIoc).mpr (by
              rw [uIoc_of_le (by norm_num)]
              filter_upwards [show ∀ᵐ s ∂volume, s ≠ (1 / 2 : ℝ) by rw [ae_iff]; simp]
                with s hne hs
              have hlt : s < 1 / 2 := lt_of_le_of_ne hs.2 hne
              ext i; dsimp only [B, uω]
              simp only [Matrix.one_mulVec, PiLp.zero_apply]
              split_ifs <;> linarith [hs.1, hlt]))
        have h3 : IntervalIntegrable
            (fun s ↦ WithLp.toLp 2 (B s *ᵥ uω PUnit.unit s)) volume (1 / 2) 1 :=
          (intervalIntegrable_const (c := WithLp.toLp 2 (fun _ : Fin 1 ↦ (7 / 6 : ℝ)))).congr_ae
            ((ae_restrict_iff' measurableSet_uIoc).mpr (by
              rw [uIoc_of_le (by norm_num)]
              filter_upwards with s hs
              ext i; dsimp only [B, uω]
              rw [Matrix.one_mulVec]; split_ifs <;> linarith [hs.1]))
        exact (h1.trans h2).trans h3
      · ext i
        simp only [ξω, ξRef, A, B, uRef, uω, τ₁, τ₂, Matrix.zero_mulVec, WithLp.toLp_zero,
          Matrix.one_mulVec, intervalIntegral.integral_zero, add_zero]
        have hB_ref : ∫ _ in (0 : ℝ)..min (1 / 4) t, WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) =
            WithLp.toLp 2 (fun _ ↦ min (1 / 4) t) := by
          ext j; simp [intervalIntegral.integral_const, smul_eq_mul]
        have hB_rec : ∫ s in min (1 / 2) t..t,
            WithLp.toLp 2
              (fun _ : Fin 1 ↦ if s < 1 / 4 then 1 else if s < 1 / 2 then 0 else 7 / 6) =
            WithLp.toLp 2 (fun _ ↦ (7 / 6) * (t - min (1 / 2) t)) := by
          rcases le_or_gt t (1 / 2) with ht2 | ht2
          · rw [min_eq_right ht2, intervalIntegral.integral_same]; ext j; simp
          · rw [min_eq_left ht2.le]
            have heq : ∫ s in (1 / 2 : ℝ)..t,
                WithLp.toLp 2
                  (fun _ : Fin 1 ↦ if s < 1 / 4 then 1 else if s < 1 / 2 then 0 else 7 / 6) =
                ∫ _ in (1 / 2 : ℝ)..t, WithLp.toLp 2 (fun _ : Fin 1 ↦ (7 / 6 : ℝ)) := by
              refine intervalIntegral.integral_congr_ae ?_
              rw [uIoc_of_le ht2.le]
              filter_upwards with s hs
              ext j; dsimp only; split_ifs <;> linarith [hs.1]
            rw [heq]; ext j; simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [hB_ref, hB_rec]; simp
    refine ⟨by norm_num, by norm_num,
      Set.mem_singleton_iff.mpr (by ext i; simp [ξω]),
      by ext i; simp [ξω, ξRef], trivial,
      fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, hsingle_traj, hu_pc, fun _ _ e ↦ e.elim,
      continuousOn_const, ?_, ⟨∅, fun t _ ↦ ?_⟩, fun t ht ↦ ?_⟩
    · dsimp only [τ₁] at ht; rw [min_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 1)] at ht
      ext i; dsimp only [ξω, ξRef]
      rw [min_eq_right ht.2, min_eq_right (ht.2.trans (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))]
      ring
    · dsimp only [τ₁] at ht; rw [min_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 1)] at ht
      ext i; dsimp only [uω, uRef]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
    · rw [mem_singleOutageSet_iff] at ht; dsimp only [τ₁, τ₂] at ht
      ext i; dsimp only [uω, Pi.zero_apply]; split_ifs <;> linarith [ht.1, ht.2]
    · ext i; dsimp only [μ, Qf, ξω, ξRef]; rw [Matrix.one_mulVec]
      change -(1 / 6 : ℝ) = min (1 / 4) 1 + 7 / 6 * (1 - min (1 / 2) 1) - 1; norm_num
    · have hz : -((A t)ᵀ *ᵥ μ PUnit.unit t + Q *ᵥ (ξω PUnit.unit t - ξRef t).ofLp) = 0 := by
        ext i; simp [A, Q]
      rw [hz]; exact hasDerivAt_const t _
    · dsimp only [τ₂] at ht; rw [min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
      ext i; dsimp only [R, B, uω, uRef, μ]
      simp only [Matrix.one_mulVec, Matrix.transpose_one, Pi.add_apply, Pi.sub_apply,
        Pi.zero_apply]
      split_ifs <;> linarith [ht.1]
  exact ⟨hsingle, isBilevelMTEFeasible_of_isContinuousMTESingleLevel
    continuousOn_const continuousOn_const Matrix.PosSemidef.zero Matrix.PosSemidef.one
    Matrix.PosDef.one (by dsimp only [uRef]; exact intervalIntegrable_const) hsingle⟩

end BilevelBridges

end ContinuousMTESingleLevelAndBridge

end Papers.arxiv_2512_18984
