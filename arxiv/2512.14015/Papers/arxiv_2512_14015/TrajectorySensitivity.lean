module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Limin Xu, Zhen Huang, Zhennan Zhou, "Frozen
   Gaussian sampling algorithms for simulating Markovian open quantum systems in the
   semiclassical regime", arXiv:2512.14015 (v1), https://arxiv.org/abs/2512.14015v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DifferentialLyapunov
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2512_14015.Defs
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# 1D Open-System Trajectory Sensitivity and Covariance Flow Bounds

This module formalizes the 1D open-system center dynamics, global trajectory sensitivity,
variational linear ODE Grönwall estimate, and trajectory-dependent covariance flow bounds used in
Section 4.3 of Xu, Huang, and Zhou (`arXiv:2512.14015v1`), developed under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2512_14015.centerField1D`, `centerFieldLipConst`, `centerFlow1D`: 1D
  open-system phase-space drift field (`eq:q_dynamics_open`, `eq:p_dynamics_open`), explicit
  Lipschitz constant, and global flow on `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`.
* `Papers.arxiv_2512_14015.driftBound1D`, `covFlow1D`, `covFlowBound1D`: uniform operator-norm
  drift bound, trajectory-dependent 1D differential Lyapunov covariance flow `Σ(z, t)`, and
  explicit uniform norm envelope.

## Main results

* `Papers.arxiv_2512_14015.lipschitzWith_of_abs_deriv_le`, `lipschitzWith_centerField1D`:
  global Lipschitz continuity of `V'` and `centerField1D` under the subquadratic condition.
* `Papers.arxiv_2512_14015.hasDerivAt_centerFlow1D_q`, `hasDerivAt_centerFlow1D_p`,
  `norm_centerFlow1D_sub_le`, `norm_variational_le_of_subquadratic`: open-system center ODEs,
  global initial-condition sensitivity, and variational ODE Grönwall bound.
* `Papers.arxiv_2512_14015.posDef_covFlow1D`, `norm_covFlow1D_le`,
  `exists_lower_coercivity_covFlow1D`, `norm_covFlow1D_sub_le_of_drift_diff`,
  `continuous_covFlow1D_init`, `exists_lipschitz_covFlow1D_at`: positive definiteness, uniform
  upper and lower coercivity bounds, drift-perturbation comparison, continuity, and Lipschitz
  sensitivity of `z ↦ covFlow1D ... z t`.
-/

public section

namespace Matrix
export PaperLib.Matrix
  (diffLyapunovSol diffLyapunovSol_def diffLyapunovSol_zero continuous_diffLyapunovSol
    hasDerivAt_diffLyapunovSol isSymm_diffLyapunovSol posDef_diffLyapunovSol)
end Matrix

namespace Papers.arxiv_2512_14015

open scoped Matrix Matrix.Norms.Operator NNReal

/-! ### Private Euclidean and matrix helpers -/

private lemma norm_euclidean1D_le_abs_sum (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    ‖v‖ ≤ |v (Sum.inl 0)| + |v (Sum.inr 0)| := by
  have hsq : ‖v‖ ^ 2 = (v (Sum.inl 0)) ^ 2 + (v (Sum.inr 0)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fintype.sum_sum_type]
  have hnonneg : 0 ≤ |v (Sum.inl 0)| + |v (Sum.inr 0)| := by positivity
  nlinarith [sq_nonneg (‖v‖ - (|v (Sum.inl 0)| + |v (Sum.inr 0)|)),
    sq_abs (v (Sum.inl 0)), sq_abs (v (Sum.inr 0)),
    mul_nonneg (abs_nonneg (v (Sum.inl 0))) (abs_nonneg (v (Sum.inr 0))), norm_nonneg v]

private lemma abs_inl_le_norm_euclidean1D (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    |v (Sum.inl 0)| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (Sum.inl 0)

private lemma abs_inr_le_norm_euclidean1D (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    |v (Sum.inr 0)| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (Sum.inr 0)

private lemma matrix_1D_linfty_opNorm_le (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) {C : ℝ}
    (h0 : |M (Sum.inl 0) (Sum.inl 0)| + |M (Sum.inl 0) (Sum.inr 0)| ≤ C)
    (h1 : |M (Sum.inr 0) (Sum.inl 0)| + |M (Sum.inr 0) (Sum.inr 0)| ≤ C) :
    ‖M‖ ≤ C := by
  rw [Matrix.linfty_opNorm_def]
  have hC : 0 ≤ C := le_trans (by positivity) h0
  change (((Finset.univ : Finset (Fin 1 ⊕ Fin 1)).sup fun i ↦
    ∑ j : Fin 1 ⊕ Fin 1, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤ ((⟨C, hC⟩ : ℝ≥0) : ℝ)
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_)
  cases i with
  | inl j =>
    fin_cases j; refine NNReal.coe_le_coe.mp ?_
    change (∑ k : Fin 1 ⊕ Fin 1, ‖M (Sum.inl 0) k‖) ≤ C
    simpa [Fintype.sum_sum_type, Real.norm_eq_abs] using h0
  | inr j =>
    fin_cases j; refine NNReal.coe_le_coe.mp ?_
    change (∑ k : Fin 1 ⊕ Fin 1, ‖M (Sum.inr 0) k‖) ≤ C
    simpa [Fintype.sum_sum_type, Real.norm_eq_abs] using h1

section MatrixCLMHelpers

attribute [local instance] Matrix.linftyOpTopologicalSpace

private def transposeCLM1D :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ →L[ℝ]
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  { toLinearMap := (Matrix.transposeLinearEquiv (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ ℝ).toLinearMap
    cont := by rw [Matrix.linftyOpTopologicalSpace_eq]; exact continuous_id.matrix_transpose }

private def quadFormCLM1D (w : Fin 1 ⊕ Fin 1 → ℝ) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ →L[ℝ] ℝ :=
  { toFun := fun N ↦ w ⬝ᵥ (N *ᵥ w)
    map_add' := fun N₁ N₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
    map_smul' := fun c N ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
    cont := by
      rw [Matrix.linftyOpTopologicalSpace_eq]
      exact Continuous.dotProduct continuous_const (continuous_id.matrix_mulVec continuous_const) }

private lemma transposeCLM_1D_hasDerivAt {f : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ}
    {f' : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s)ᵀ) f'ᵀ t :=
  transposeCLM1D.hasFDerivAt.comp_hasDerivAt t hf

end MatrixCLMHelpers

private lemma continuous_lyapunovDriftMatrix_1D (γ : ℂ) (μ : ℝ) {X : Type*} [TopologicalSpace X]
    {g : X → ℝ} (hg : Continuous g) :
    Continuous (fun x ↦ lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
      (Matrix.of fun (_ _ : Fin 1) ↦ g x)) := by
  refine continuous_matrix fun i j ↦ ?_
  cases i <;> cases j
  · simp only [lyapunovDriftMatrix_inl_inl]; exact continuous_const
  · simp only [lyapunovDriftMatrix_inl_inr]; exact continuous_const
  · simpa only [lyapunovDriftMatrix_inr_inl, Matrix.of_apply, Function.comp_def] using
      continuous_neg.comp hg
  · simp only [lyapunovDriftMatrix_inr_inr]; exact continuous_const

/-! ### 1D open-system center vector field and global flow -/

/-- 1D open-system phase-space center vector field
`(q, p) ↦ (p + (Im γ + μ) q, -V'(q) + (Im γ - μ) p)`
(`eq:q_dynamics_open`, `eq:p_dynamics_open`). -/
noncomputable def centerField1D (V' : ℝ → ℝ) (γ : ℂ) (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  WithLp.toLp 2 (Sum.elim
    (fun _ ↦ z (Sum.inr 0) + (γ.im + μ) * z (Sum.inl 0))
    (fun _ ↦ -V' (z (Sum.inl 0)) + (γ.im - μ) * z (Sum.inr 0)))

theorem centerField1D_def (V' : ℝ → ℝ) (γ : ℂ) (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    centerField1D V' γ μ z =
      WithLp.toLp 2 (Sum.elim
        (fun _ ↦ z (Sum.inr 0) + (γ.im + μ) * z (Sum.inl 0))
        (fun _ ↦ -V' (z (Sum.inl 0)) + (γ.im - μ) * z (Sum.inr 0))) :=
  (rfl)

@[simp]
theorem centerField1D_inl (V' : ℝ → ℝ) (γ : ℂ) (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (i : Fin 1) :
    centerField1D V' γ μ z (Sum.inl i) = z (Sum.inr 0) + (γ.im + μ) * z (Sum.inl 0) :=
  (rfl)

@[simp]
theorem centerField1D_inr (V' : ℝ → ℝ) (γ : ℂ) (μ : ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (i : Fin 1) :
    centerField1D V' γ μ z (Sum.inr i) = -V' (z (Sum.inl 0)) + (γ.im - μ) * z (Sum.inr 0) :=
  (rfl)

/-- A globally differentiable real function whose derivative is bounded by `C_V` is
`C_V`-Lipschitz. -/
theorem lipschitzWith_of_abs_deriv_le {V' V'' : ℝ → ℝ} {C_V : ℝ} (hCV : 0 ≤ C_V)
    (hderiv : ∀ q, HasDerivAt V' (V'' q) q) (hbound : ∀ q, |V'' q| ≤ C_V) :
    LipschitzWith ⟨C_V, hCV⟩ V' := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun q ↦ (hderiv q).differentiableAt) fun q ↦ ?_
  rw [(hderiv q).deriv]
  refine NNReal.coe_le_coe.mp ?_
  change ‖V'' q‖ ≤ C_V
  simpa [Real.norm_eq_abs] using hbound q

/-- Explicit uniform upper bound `|Im γ + μ| + |Im γ - μ| + 1 + max C_V 0` on both the 1D
open-system center vector field Lipschitz constant and the 1D Lyapunov drift matrix norm. -/
noncomputable def driftBound1D (C_V : ℝ) (γ : ℂ) (μ : ℝ) : ℝ :=
  |γ.im + μ| + |γ.im - μ| + 1 + max C_V 0

theorem driftBound1D_def (C_V : ℝ) (γ : ℂ) (μ : ℝ) :
    driftBound1D C_V γ μ = |γ.im + μ| + |γ.im - μ| + 1 + max C_V 0 :=
  (rfl)

theorem driftBound1D_pos (C_V : ℝ) (γ : ℂ) (μ : ℝ) : 0 < driftBound1D C_V γ μ := by
  rw [driftBound1D_def]
  linarith [abs_nonneg (γ.im + μ), abs_nonneg (γ.im - μ), le_max_right C_V 0]

/-- Explicit `ℝ≥0` Lipschitz constant for `centerField1D` under a `C_V`-Lipschitz potential
gradient. -/
noncomputable def centerFieldLipConst (C_V : ℝ) (γ : ℂ) (μ : ℝ) : ℝ≥0 :=
  Real.toNNReal (driftBound1D C_V γ μ)

theorem centerFieldLipConst_def (C_V : ℝ) (γ : ℂ) (μ : ℝ) :
    centerFieldLipConst C_V γ μ = Real.toNNReal (driftBound1D C_V γ μ) :=
  (rfl)

@[simp]
theorem coe_centerFieldLipConst (C_V : ℝ) (γ : ℂ) (μ : ℝ) :
    (centerFieldLipConst C_V γ μ : ℝ) = driftBound1D C_V γ μ := by
  rw [centerFieldLipConst_def, Real.coe_toNNReal _ (driftBound1D_pos C_V γ μ).le]

/-- Global Lipschitz continuity of `centerField1D` when `V'` is globally `K_V`-Lipschitz. -/
theorem lipschitzWith_centerField1D {V' : ℝ → ℝ} {K_V : ℝ≥0} (hV' : LipschitzWith K_V V')
    (γ : ℂ) (μ : ℝ) :
    LipschitzWith (centerFieldLipConst K_V γ μ) (centerField1D V' γ μ) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, coe_centerFieldLipConst, driftBound1D_def]
  have hq : |z₁ (Sum.inl 0) - z₂ (Sum.inl 0)| ≤ ‖z₁ - z₂‖ := abs_inl_le_norm_euclidean1D (z₁ - z₂)
  have hp : |z₁ (Sum.inr 0) - z₂ (Sum.inr 0)| ≤ ‖z₁ - z₂‖ := abs_inr_le_norm_euclidean1D (z₁ - z₂)
  have hV : |V' (z₁ (Sum.inl 0)) - V' (z₂ (Sum.inl 0))| ≤ (K_V : ℝ) * ‖z₁ - z₂‖ := by
    have h1 := hV'.dist_le_mul (z₁ (Sum.inl 0)) (z₂ (Sum.inl 0))
    rw [Real.dist_eq, Real.dist_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hq K_V.coe_nonneg)
  have hinl : |(centerField1D V' γ μ z₁ - centerField1D V' γ μ z₂) (Sum.inl 0)| ≤
      (1 + |γ.im + μ|) * ‖z₁ - z₂‖ := by
    have hdiff : (centerField1D V' γ μ z₁ - centerField1D V' γ μ z₂) (Sum.inl 0) =
        (z₁ (Sum.inr 0) - z₂ (Sum.inr 0)) + (γ.im + μ) * (z₁ (Sum.inl 0) - z₂ (Sum.inl 0)) := by
      simp only [PiLp.sub_apply, centerField1D_inl]; ring
    rw [hdiff]
    have htri := abs_add_le (z₁ (Sum.inr 0) - z₂ (Sum.inr 0))
      ((γ.im + μ) * (z₁ (Sum.inl 0) - z₂ (Sum.inl 0)))
    rw [abs_mul] at htri
    nlinarith [mul_le_mul_of_nonneg_left hq (abs_nonneg (γ.im + μ))]
  have hinr : |(centerField1D V' γ μ z₁ - centerField1D V' γ μ z₂) (Sum.inr 0)| ≤
      ((K_V : ℝ) + |γ.im - μ|) * ‖z₁ - z₂‖ := by
    have hdiff : (centerField1D V' γ μ z₁ - centerField1D V' γ μ z₂) (Sum.inr 0) =
        -(V' (z₁ (Sum.inl 0)) - V' (z₂ (Sum.inl 0))) +
          (γ.im - μ) * (z₁ (Sum.inr 0) - z₂ (Sum.inr 0)) := by
      simp only [PiLp.sub_apply, centerField1D_inr]; ring
    rw [hdiff]
    have htri := abs_add_le (-(V' (z₁ (Sum.inl 0)) - V' (z₂ (Sum.inl 0))))
      ((γ.im - μ) * (z₁ (Sum.inr 0) - z₂ (Sum.inr 0)))
    rw [abs_neg, abs_mul] at htri
    nlinarith [mul_le_mul_of_nonneg_left hp (abs_nonneg (γ.im - μ))]
  have hsum := norm_euclidean1D_le_abs_sum (centerField1D V' γ μ z₁ - centerField1D V' γ μ z₂)
  rw [max_eq_left K_V.coe_nonneg]
  linarith

/-- Global phase-space center flow solving `eq:q_dynamics_open` and `eq:p_dynamics_open`. -/
noncomputable def centerFlow1D (V' : ℝ → ℝ) (γ : ℂ) (μ : ℝ) {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ))
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  ODE.globalSolution (centerField1D V' γ μ) hL z t

theorem centerFlow1D_def (V' : ℝ → ℝ) (γ : ℂ) (μ : ℝ) {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ))
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    centerFlow1D V' γ μ hL z t = ODE.globalSolution (centerField1D V' γ μ) hL z t :=
  (rfl)

@[simp]
theorem centerFlow1D_zero (V' : ℝ → ℝ) (γ : ℂ) (μ : ℝ) {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ))
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    centerFlow1D V' γ μ hL z 0 = z :=
  ODE.globalSolution_zero (centerField1D V' γ μ) hL z

/-- `centerFlow1D` satisfies the 1D open-system center ODE at every time `t`. -/
theorem hasDerivAt_centerFlow1D (V' : ℝ → ℝ) (γ : ℂ) (μ : ℝ) {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ))
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    HasDerivAt (centerFlow1D V' γ μ hL z)
      (centerField1D V' γ μ (centerFlow1D V' γ μ hL z t)) t :=
  ODE.hasDerivAt_globalSolution (centerField1D V' γ μ) hL z t

/-- Position component ODE `dq/dt = p + (Im γ + μ) q` (`eq:q_dynamics_open`). -/
theorem hasDerivAt_centerFlow1D_q (V' : ℝ → ℝ) (γ : ℂ) (μ : ℝ) {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ))
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    HasDerivAt (fun s ↦ centerFlow1D V' γ μ hL z s (Sum.inl 0))
      (centerFlow1D V' γ μ hL z t (Sum.inr 0) +
        (γ.im + μ) * centerFlow1D V' γ μ hL z t (Sum.inl 0)) t := by
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (0 : Fin 1))).hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_centerFlow1D V' γ μ hL z t)
  simpa only [Function.comp_def, EuclideanSpace.proj, PiLp.proj_apply,
    centerField1D_inl] using hproj

/-- Momentum component ODE `dp/dt = -V'(q) + (Im γ - μ) p` (`eq:p_dynamics_open`). -/
theorem hasDerivAt_centerFlow1D_p (V' : ℝ → ℝ) (γ : ℂ) (μ : ℝ) {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ))
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    HasDerivAt (fun s ↦ centerFlow1D V' γ μ hL z s (Sum.inr 0))
      (-V' (centerFlow1D V' γ μ hL z t (Sum.inl 0)) +
        (γ.im - μ) * centerFlow1D V' γ μ hL z t (Sum.inr 0)) t := by
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (0 : Fin 1))).hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_centerFlow1D V' γ μ hL z t)
  simpa only [Function.comp_def, EuclideanSpace.proj, PiLp.proj_apply,
    centerField1D_inr] using hproj

/-- Uniqueness of global solutions to the 1D open-system center ODE. -/
theorem eq_centerFlow1D (V' : ℝ → ℝ) (γ : ℂ) (μ : ℝ) {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ))
    {ξ : ℝ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)}
    (hξ : ∀ t, HasDerivAt ξ (centerField1D V' γ μ (ξ t)) t) :
    ξ = centerFlow1D V' γ μ hL (ξ 0) :=
  ODE.eq_globalSolution (centerField1D V' γ μ) hL hξ

/-- Joint continuity of the 1D center flow `(t, z) ↦ centerFlow1D ... z t`. -/
theorem continuous_centerFlow1D (V' : ℝ → ℝ) (γ : ℂ) (μ : ℝ) {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      centerFlow1D V' γ μ hL p.2 p.1) :=
  ODE.continuous_globalSolution (centerField1D V' γ μ) hL

/-- Continuity of `centerFlow1D` in the initial phase-space point `z`. -/
theorem continuous_centerFlow1D_init (V' : ℝ → ℝ) (γ : ℂ) (μ : ℝ) {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ)) (t : ℝ) :
    Continuous (fun z ↦ centerFlow1D V' γ μ hL z t) :=
  (continuous_centerFlow1D V' γ μ hL).comp (continuous_const.prodMk continuous_id)

/-- Continuity of `centerFlow1D` in time `t`. -/
theorem continuous_centerFlow1D_time (V' : ℝ → ℝ) (γ : ℂ) (μ : ℝ) {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ)) (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    Continuous (fun t ↦ centerFlow1D V' γ μ hL z t) :=
  ODE.continuous_globalSolution_apply (centerField1D V' γ μ) hL z

/-! ### Global trajectory sensitivity and variational ODE -/

/-- Global exponential Grönwall sensitivity of `centerFlow1D` to initial conditions. -/
theorem norm_centerFlow1D_sub_le (V' : ℝ → ℝ) (γ : ℂ) (μ : ℝ) {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ))
    (z₁ z₂ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    ‖centerFlow1D V' γ μ hL z₁ t - centerFlow1D V' γ μ hL z₂ t‖ ≤
      Real.exp ((K : ℝ) * |t|) * ‖z₁ - z₂‖ := by
  have h := ODE.dist_globalSolution_le (centerField1D V' γ μ) hL z₁ z₂ t
  rw [dist_eq_norm, dist_eq_norm, mul_comm] at h
  exact h

/-- Componentwise position sensitivity bound for `centerFlow1D`. -/
theorem abs_centerFlow1D_q_sub_le (V' : ℝ → ℝ) (γ : ℂ) (μ : ℝ) {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ))
    (z₁ z₂ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    |centerFlow1D V' γ μ hL z₁ t (Sum.inl 0) - centerFlow1D V' γ μ hL z₂ t (Sum.inl 0)| ≤
      Real.exp ((K : ℝ) * |t|) * ‖z₁ - z₂‖ :=
  (abs_inl_le_norm_euclidean1D
    (centerFlow1D V' γ μ hL z₁ t - centerFlow1D V' γ μ hL z₂ t)).trans
    (norm_centerFlow1D_sub_le V' γ μ hL z₁ z₂ t)

/-- Componentwise momentum sensitivity bound for `centerFlow1D`. -/
theorem abs_centerFlow1D_p_sub_le (V' : ℝ → ℝ) (γ : ℂ) (μ : ℝ) {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ))
    (z₁ z₂ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    |centerFlow1D V' γ μ hL z₁ t (Sum.inr 0) - centerFlow1D V' γ μ hL z₂ t (Sum.inr 0)| ≤
      Real.exp ((K : ℝ) * |t|) * ‖z₁ - z₂‖ :=
  (abs_inr_le_norm_euclidean1D
    (centerFlow1D V' γ μ hL z₁ t - centerFlow1D V' γ μ hL z₂ t)).trans
    (norm_centerFlow1D_sub_le V' γ μ hL z₁ z₂ t)

/-- Variational linear ODE Grönwall bound under the subquadratic condition `|V''(q)| ≤ C_V`. -/
theorem norm_variational_le_of_subquadratic {γ : ℂ} {μ C_V : ℝ} {V'' q : ℝ → ℝ}
    {χ : ℝ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)}
    (hV'' : ∀ r, |V'' r| ≤ C_V)
    (hχ : ∀ s, HasDerivAt χ
      ((lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
        (Matrix.of fun (_ _ : Fin 1) ↦ V'' (q s))).toEuclideanLin (χ s)) s)
    (t : ℝ) :
    ‖χ t‖ ≤ Real.exp (driftBound1D C_V γ μ * |t|) * ‖χ 0‖ := by
  have ht0 : (0 : ℝ) ∈ Set.Icc (-|t|) |t| := ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩
  have hbound : ∀ s ∈ Set.Icc (-|t|) |t|,
      ‖(lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
        (Matrix.of fun (_ _ : Fin 1) ↦ V'' (q s))).toEuclideanLin (χ s)‖ ≤
      driftBound1D C_V γ μ * ‖χ s‖ + 0 := by
    intro s _
    set v := (lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
      (Matrix.of fun (_ _ : Fin 1) ↦ V'' (q s))).toEuclideanLin (χ s)
    have hq : |χ s (Sum.inl 0)| ≤ ‖χ s‖ := abs_inl_le_norm_euclidean1D (χ s)
    have hp : |χ s (Sum.inr 0)| ≤ ‖χ s‖ := abs_inr_le_norm_euclidean1D (χ s)
    have hvinl : v (Sum.inl 0) = (γ.im + μ) * χ s (Sum.inl 0) + χ s (Sum.inr 0) := by
      simp [v, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hvinr : v (Sum.inr 0) = -V'' (q s) * χ s (Sum.inl 0) + (γ.im - μ) * χ s (Sum.inr 0) := by
      simp [v, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have h1 : |v (Sum.inl 0)| ≤ (|γ.im + μ| + 1) * ‖χ s‖ := by
      rw [hvinl]
      have htri := abs_add_le ((γ.im + μ) * χ s (Sum.inl 0)) (χ s (Sum.inr 0))
      rw [abs_mul] at htri
      nlinarith [mul_le_mul_of_nonneg_left hq (abs_nonneg (γ.im + μ))]
    have h2 : |v (Sum.inr 0)| ≤ (max C_V 0 + |γ.im - μ|) * ‖χ s‖ := by
      rw [hvinr]
      have htri := abs_add_le (-V'' (q s) * χ s (Sum.inl 0)) ((γ.im - μ) * χ s (Sum.inr 0))
      rw [abs_mul, abs_neg, abs_mul] at htri
      nlinarith [mul_le_mul ((hV'' (q s)).trans (le_max_left C_V 0)) hq
        (abs_nonneg _) (le_max_right C_V 0),
        mul_le_mul_of_nonneg_left hp (abs_nonneg (γ.im - μ))]
    rw [add_zero, driftBound1D_def]
    linarith [norm_euclidean1D_le_abs_sum v]
  have hg := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le ht0
    (fun s _ ↦ (hχ s).hasDerivWithinAt) le_rfl hbound t ⟨neg_abs_le t, le_abs_self t⟩
  simpa only [sub_zero, gronwallBound_ε0, mul_comm] using hg

/-! ### 1D trajectory-dependent covariance flow and uniform bounds -/

/-- Trajectory-dependent 1D covariance flow `Σ(z, t)` solving the differential Lyapunov equation
along the open-system center trajectory `centerFlow1D ... z`. -/
noncomputable def covFlow1D (α β : ℝ) (γ : ℂ) (μ : ℝ) (V' V'' : ℝ → ℝ) {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ))
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.diffLyapunovSol
    (fun s ↦ lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
      (Matrix.of fun (_ _ : Fin 1) ↦ V'' (centerFlow1D V' γ μ hL z s (Sum.inl 0))))
    (fun _ ↦ diffusionDiffMatrix (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ γ))
    S₀ t

theorem covFlow1D_def (α β : ℝ) (γ : ℂ) (μ : ℝ) (V' V'' : ℝ → ℝ) {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ))
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    covFlow1D α β γ μ V' V'' hL S₀ z t =
      Matrix.diffLyapunovSol
        (fun s ↦ lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
          (Matrix.of fun (_ _ : Fin 1) ↦ V'' (centerFlow1D V' γ μ hL z s (Sum.inl 0))))
        (fun _ ↦ diffusionDiffMatrix (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ γ))
        S₀ t :=
  (rfl)

@[simp]
theorem covFlow1D_zero (α β : ℝ) (γ : ℂ) (μ : ℝ) (V' V'' : ℝ → ℝ) {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ))
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    covFlow1D α β γ μ V' V'' hL S₀ z 0 = S₀ := by
  rw [covFlow1D_def, Matrix.diffLyapunovSol_zero]

private lemma continuous_drift1D_time {γ : ℂ} {μ : ℝ} {V' V'' : ℝ → ℝ} {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ)) (hV'' : Continuous V'')
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    Continuous (fun s ↦ lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
      (Matrix.of fun (_ _ : Fin 1) ↦ V'' (centerFlow1D V' γ μ hL z s (Sum.inl 0)))) :=
  continuous_lyapunovDriftMatrix_1D γ μ (hV''.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (0 : Fin 1))).continuous.comp
      (continuous_centerFlow1D_time V' γ μ hL z)))

/-- Continuity of `t ↦ covFlow1D ... z t`. -/
theorem continuous_covFlow1D_time (α β : ℝ) {γ : ℂ} {μ : ℝ} {V' V'' : ℝ → ℝ} {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ)) (hV'' : Continuous V'')
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    Continuous (covFlow1D α β γ μ V' V'' hL S₀ z) :=
  Matrix.continuous_diffLyapunovSol (continuous_drift1D_time hL hV'' z) continuous_const S₀

/-- Symmetry preservation of `covFlow1D`. -/
theorem isSymm_covFlow1D (α β : ℝ) {γ : ℂ} {μ : ℝ} {V' V'' : ℝ → ℝ} {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ)) (hV'' : Continuous V'')
    {S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS₀ : S₀.IsSymm)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    (covFlow1D α β γ μ V' V'' hL S₀ z t).IsSymm :=
  Matrix.isSymm_diffLyapunovSol (continuous_drift1D_time hL hV'' z) continuous_const hS₀
    (fun _ ↦ isSymm_diffusionDiffMatrix _ _ _) t

/-- Positive definiteness of `covFlow1D` for `t ≥ 0` under physical dissipation parameters. -/
theorem posDef_covFlow1D {α β : ℝ} {γ : ℂ} {μ : ℝ} {V' V'' : ℝ → ℝ} {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ)) (hV'' : Continuous V'')
    {S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS₀ : S₀.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : γ.re ^ 2 ≤ α * β)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) {t : ℝ} (ht : 0 ≤ t) :
    (covFlow1D α β γ μ V' V'' hL S₀ z t).PosDef :=
  Matrix.posDef_diffLyapunovSol (continuous_drift1D_time hL hV'' z) continuous_const hS₀
    (fun _ _ ↦ posSemidef_diffusionDiffMatrix (fun _ ↦ hα) (fun _ ↦ hβ) (fun _ ↦ hγ)) ht

/-- `covFlow1D` satisfies the differential Lyapunov equation at every time `t`. -/
theorem hasDerivAt_covFlow1D (α β : ℝ) {γ : ℂ} {μ : ℝ} {V' V'' : ℝ → ℝ} {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ)) (hV'' : Continuous V'')
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    HasDerivAt (covFlow1D α β γ μ V' V'' hL S₀ z)
      (lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
          (Matrix.of fun (_ _ : Fin 1) ↦ V'' (centerFlow1D V' γ μ hL z t (Sum.inl 0))) *
        covFlow1D α β γ μ V' V'' hL S₀ z t +
      covFlow1D α β γ μ V' V'' hL S₀ z t *
        (lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
          (Matrix.of fun (_ _ : Fin 1) ↦ V'' (centerFlow1D V' γ μ hL z t (Sum.inl 0))))ᵀ +
      diffusionDiffMatrix (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ γ)) t :=
  Matrix.hasDerivAt_diffLyapunovSol (continuous_drift1D_time hL hV'' z) continuous_const S₀ t

/-- Uniform operator-norm bound on the 1D Lyapunov drift matrix when `|h| ≤ C_V`. -/
theorem norm_lyapunovDriftMatrix_1D_le {γ : ℂ} {μ h C_V : ℝ} (hh : |h| ≤ C_V) :
    ‖lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
      (Matrix.of fun (_ _ : Fin 1) ↦ h)‖ ≤ driftBound1D C_V γ μ := by
  refine matrix_1D_linfty_opNorm_le _ ?_ ?_
  · simp only [lyapunovDriftMatrix_inl_inl, lyapunovDriftMatrix_inl_inr, ↓reduceIte, abs_one,
      driftBound1D_def]
    linarith [abs_nonneg (γ.im - μ), le_max_right C_V 0]
  · simp only [lyapunovDriftMatrix_inr_inl, lyapunovDriftMatrix_inr_inr, Matrix.of_apply,
      ↓reduceIte, abs_neg, driftBound1D_def]
    linarith [abs_nonneg (γ.im + μ), hh.trans (le_max_left C_V 0)]

/-- Uniform operator-norm bound on the transpose of the 1D Lyapunov drift matrix
when `|h| ≤ C_V`. -/
theorem norm_transpose_lyapunovDriftMatrix_1D_le {γ : ℂ} {μ h C_V : ℝ} (hh : |h| ≤ C_V) :
    ‖(lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
      (Matrix.of fun (_ _ : Fin 1) ↦ h))ᵀ‖ ≤ driftBound1D C_V γ μ := by
  refine matrix_1D_linfty_opNorm_le _ ?_ ?_
  · simp only [Matrix.transpose_apply, lyapunovDriftMatrix_inl_inl, lyapunovDriftMatrix_inr_inl,
      Matrix.of_apply, ↓reduceIte, abs_neg, driftBound1D_def]
    linarith [abs_nonneg (γ.im - μ), hh.trans (le_max_left C_V 0)]
  · simp only [Matrix.transpose_apply, lyapunovDriftMatrix_inl_inr, lyapunovDriftMatrix_inr_inr,
      ↓reduceIte, abs_one, driftBound1D_def]
    linarith [abs_nonneg (γ.im + μ), le_max_right C_V 0]

/-- Operator-norm bound on the difference of two 1D Lyapunov drift matrices. -/
theorem norm_lyapunovDriftMatrix_1D_sub_le (γ : ℂ) (μ h₁ h₂ : ℝ) :
    ‖lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
        (Matrix.of fun (_ _ : Fin 1) ↦ h₁) -
      lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
        (Matrix.of fun (_ _ : Fin 1) ↦ h₂)‖ ≤ |h₁ - h₂| := by
  refine matrix_1D_linfty_opNorm_le _ (by simp) ?_
  simp only [Matrix.sub_apply, lyapunovDriftMatrix_inr_inl, lyapunovDriftMatrix_inr_inr,
    Matrix.of_apply, ↓reduceIte, sub_self, abs_zero, add_zero]
  rw [show -h₁ - -h₂ = -(h₁ - h₂) by ring, abs_neg]

/-- Operator-norm bound on the transpose of the difference of two 1D Lyapunov drift matrices. -/
theorem norm_transpose_lyapunovDriftMatrix_1D_sub_le (γ : ℂ) (μ h₁ h₂ : ℝ) :
    ‖(lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
        (Matrix.of fun (_ _ : Fin 1) ↦ h₁) -
      lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
        (Matrix.of fun (_ _ : Fin 1) ↦ h₂))ᵀ‖ ≤ |h₁ - h₂| := by
  refine matrix_1D_linfty_opNorm_le _ ?_ (by simp)
  simp only [Matrix.transpose_apply, Matrix.sub_apply, lyapunovDriftMatrix_inl_inl,
    lyapunovDriftMatrix_inr_inl, Matrix.of_apply, ↓reduceIte, sub_self, abs_zero, zero_add]
  rw [show -h₁ - -h₂ = -(h₁ - h₂) by ring, abs_neg]

/-- Explicit uniform upper envelope for `‖covFlow1D ... z t‖`. -/
noncomputable def covFlowBound1D (α β : ℝ) (γ : ℂ) (μ C_V : ℝ)
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (t : ℝ) : ℝ :=
  (‖S₀‖ + ‖diffusionDiffMatrix (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ γ)‖ *
      |t|) *
    Real.exp (2 * driftBound1D C_V γ μ * |t|)

theorem covFlowBound1D_def (α β : ℝ) (γ : ℂ) (μ C_V : ℝ)
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (t : ℝ) :
    covFlowBound1D α β γ μ C_V S₀ t =
      (‖S₀‖ +
        ‖diffusionDiffMatrix (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ γ)‖ * |t|) *
        Real.exp (2 * driftBound1D C_V γ μ * |t|) :=
  (rfl)

theorem covFlowBound1D_nonneg (α β : ℝ) (γ : ℂ) (μ C_V : ℝ)
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (t : ℝ) :
    0 ≤ covFlowBound1D α β γ μ C_V S₀ t := by
  rw [covFlowBound1D_def]; positivity

/-- Uniform operator-norm bound on `covFlow1D ... z t` independent of the initial center `z`. -/
theorem norm_covFlow1D_le (α β : ℝ) {γ : ℂ} {μ C_V : ℝ} {V' V'' : ℝ → ℝ} {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ))
    (hV''_cont : Continuous V'') (hV''_bdd : ∀ q, |V'' q| ≤ C_V)
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (t : ℝ) :
    ‖covFlow1D α β γ μ V' V'' hL S₀ z t‖ ≤ covFlowBound1D α β γ μ C_V S₀ t := by
  set D := diffusionDiffMatrix (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ γ)
  set K_A := driftBound1D C_V γ μ
  have hKA_pos : 0 < K_A := driftBound1D_pos C_V γ μ
  have ht0 : (0 : ℝ) ∈ Set.Icc (-|t|) |t| := ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩
  have hbound : ∀ s ∈ Set.Icc (-|t|) |t|,
      ‖lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
          (Matrix.of fun (_ _ : Fin 1) ↦ V'' (centerFlow1D V' γ μ hL z s (Sum.inl 0))) *
        covFlow1D α β γ μ V' V'' hL S₀ z s +
      covFlow1D α β γ μ V' V'' hL S₀ z s *
        (lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
          (Matrix.of fun (_ _ : Fin 1) ↦ V'' (centerFlow1D V' γ μ hL z s (Sum.inl 0))))ᵀ + D‖ ≤
      (2 * K_A) * ‖covFlow1D α β γ μ V' V'' hL S₀ z s‖ + ‖D‖ := fun s _ ↦ by
    set A := lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
      (Matrix.of fun (_ _ : Fin 1) ↦ V'' (centerFlow1D V' γ μ hL z s (Sum.inl 0)))
    set Ss := covFlow1D α β γ μ V' V'' hL S₀ z s
    have hA : ‖A‖ ≤ K_A := norm_lyapunovDriftMatrix_1D_le (hV''_bdd _)
    have hAT : ‖Aᵀ‖ ≤ K_A := norm_transpose_lyapunovDriftMatrix_1D_le (hV''_bdd _)
    linarith [norm_add_le (A * Ss + Ss * Aᵀ) D, norm_add_le (A * Ss) (Ss * Aᵀ),
      Matrix.linfty_opNorm_mul A Ss, Matrix.linfty_opNorm_mul Ss Aᵀ,
      mul_le_mul_of_nonneg_right hA (norm_nonneg Ss),
      mul_le_mul_of_nonneg_left hAT (norm_nonneg Ss)]
  have hg := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le ht0
    (fun s _ ↦ (hasDerivAt_covFlow1D α β hL hV''_cont S₀ z s).hasDerivWithinAt)
    (by rw [covFlow1D_zero]) hbound t ⟨neg_abs_le t, le_abs_self t⟩
  rw [sub_zero, gronwallBound_of_K_ne_0 (by positivity : 2 * K_A ≠ 0)] at hg
  dsimp only at hg
  have hzero := TauCeti.gronwallBound_zero_le_mul_exp (K := 2 * K_A) (ε := ‖D‖) (x := |t|)
    (by positivity) (norm_nonneg D)
  rw [gronwallBound_of_K_ne_0 (by positivity : 2 * K_A ≠ 0)] at hzero
  simp only [zero_mul, zero_add] at hzero
  rw [covFlowBound1D_def]
  linarith

private lemma exists_pos_quadForm_ge_of_posDef
    {S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS₀ : S₀.PosDef) :
    ∃ c₀ > 0, ∀ w : Fin 1 ⊕ Fin 1 → ℝ, c₀ * ‖w‖ ^ 2 ≤ w ⬝ᵥ (S₀ *ᵥ w) := by
  let f : (Fin 1 ⊕ Fin 1 → ℝ) → ℝ := fun w ↦ w ⬝ᵥ (S₀ *ᵥ w)
  have hf_cont : Continuous f :=
    Continuous.dotProduct continuous_id (continuous_const.matrix_mulVec continuous_id)
  have hne : (Metric.sphere (0 : Fin 1 ⊕ Fin 1 → ℝ) 1).Nonempty :=
    ⟨fun _ ↦ 1, by
      rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
      simp [Finset.sup_const Finset.univ_nonempty]⟩
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
    (isCompact_sphere (0 : Fin 1 ⊕ Fin 1 → ℝ) 1).exists_isMinOn hne hf_cont.continuousOn
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hw₀_mem; norm_num at hw₀_mem
  refine ⟨f w₀, by simpa [f, star_trivial] using hS₀.dotProduct_mulVec_pos hw₀_ne, fun w ↦ ?_⟩
  by_cases hw : w = 0
  · subst hw; simp [f]
  · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    set u : Fin 1 ⊕ Fin 1 → ℝ := ‖w‖⁻¹ • w
    have hu_mem : u ∈ Metric.sphere (0 : Fin 1 ⊕ Fin 1 → ℝ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
    have hmin : f w₀ ≤ ‖w‖⁻¹ ^ 2 * f w := by
      simpa [f, u, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        mul_assoc, mul_left_comm, sq] using hw₀_min hu_mem
    calc f w₀ * ‖w‖ ^ 2 ≤ ‖w‖⁻¹ ^ 2 * f w * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖w‖)
      _ = f w := by field_simp [hnorm_pos.ne']

/-- Uniform lower coercivity of `covFlow1D` on `Fin 1 ⊕ Fin 1 → ℝ` (independent of `z`). -/
theorem exists_lower_coercivity_covFlow1D {α β : ℝ} {γ : ℂ} {μ C_V : ℝ}
    {V' V'' : ℝ → ℝ} {K : ℝ≥0} (hL : LipschitzWith K (centerField1D V' γ μ))
    (hV''_cont : Continuous V'') (hV''_bdd : ∀ q, |V'' q| ≤ C_V)
    {S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS₀ : S₀.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : γ.re ^ 2 ≤ α * β)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ lam > 0, ∀ (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (v : Fin 1 ⊕ Fin 1 → ℝ),
      lam * ‖v‖ ^ 2 ≤ v ⬝ᵥ (covFlow1D α β γ μ V' V'' hL S₀ z t *ᵥ v) := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_pos_quadForm_ge_of_posDef hS₀
  set K_A := driftBound1D C_V γ μ
  refine ⟨c₀ * Real.exp (-(2 * K_A * t)), by positivity, fun z v ↦ ?_⟩
  set A : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun s ↦
    lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
      (Matrix.of fun (_ _ : Fin 1) ↦ V'' (centerFlow1D V' γ μ hL z s (Sum.inl 0)))
  set D := diffusionDiffMatrix (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ γ)
  have hA_cont : Continuous A := continuous_drift1D_time hL hV''_cont z
  set Φ := TauCeti.dysonSeriesLeft A
  set Ψ := TauCeti.dysonSeries (-A)
  set G : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun s ↦ Ψ s * D * (Ψ s)ᵀ
  set w : Fin 1 ⊕ Fin 1 → ℝ := (Φ t)ᵀ *ᵥ v
  have hinvT : (Ψ t)ᵀ * (Φ t)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA_cont t,
      Matrix.transpose_one]
  have hΨT_deriv : ∀ s, HasDerivAt (fun r ↦ (Ψ r)ᵀ) (-((A s)ᵀ * (Ψ s)ᵀ)) s := fun s ↦
    (transposeCLM_1D_hasDerivAt (TauCeti.hasDerivAt_dysonSeries hA_cont.neg s)).congr_deriv
      (by simp [Ψ, Pi.neg_apply, Matrix.transpose_mul])
  have hΨT_bound : ‖(Ψ t)ᵀ‖ ≤ Real.exp (K_A * t) := by
    have hinit : ‖(Ψ 0)ᵀ‖ ≤ 1 := by
      rw [show Ψ 0 = 1 from TauCeti.dysonSeries_zero (-A), Matrix.transpose_one, norm_one]
    have hb : ∀ s ∈ Set.Icc 0 t, ‖-((A s)ᵀ * (Ψ s)ᵀ)‖ ≤ K_A * ‖(Ψ s)ᵀ‖ + 0 := fun s _ ↦ by
      rw [add_zero, norm_neg]
      exact (Matrix.linfty_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (norm_transpose_lyapunovDriftMatrix_1D_le (hV''_bdd _))
          (norm_nonneg _))
    have hg := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
      (⟨le_rfl, ht⟩ : (0 : ℝ) ∈ Set.Icc 0 t)
      (fun s _ ↦ (hΨT_deriv s).hasDerivWithinAt) hinit hb t ⟨ht, le_rfl⟩
    simpa only [sub_zero, abs_of_nonneg ht, gronwallBound_ε0, one_mul] using hg
  have hv_norm : ‖v‖ ≤ Real.exp (K_A * t) * ‖w‖ := by
    calc ‖v‖ = ‖(Ψ t)ᵀ *ᵥ w‖ := by rw [Matrix.mulVec_mulVec, hinvT, Matrix.one_mulVec]
      _ ≤ ‖(Ψ t)ᵀ‖ * ‖w‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ Real.exp (K_A * t) * ‖w‖ := mul_le_mul_of_nonneg_right hΨT_bound (norm_nonneg w)
  have hw_sq : Real.exp (-(2 * K_A * t)) * ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg v) hv_norm 2
    rw [mul_pow, ← Real.exp_nat_mul] at hsq
    have hexp : Real.exp (-(2 * K_A * t)) * Real.exp ((2 : ℕ) * (K_A * t)) = 1 := by
      rw [← Real.exp_add]; push_cast
      rw [show -(2 * K_A * t) + 2 * (K_A * t) = 0 by ring, Real.exp_zero]
    calc Real.exp (-(2 * K_A * t)) * ‖v‖ ^ 2
        ≤ Real.exp (-(2 * K_A * t)) * (Real.exp ((2 : ℕ) * (K_A * t)) * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
      _ = (Real.exp (-(2 * K_A * t)) * Real.exp ((2 : ℕ) * (K_A * t))) * ‖w‖ ^ 2 := by ring
      _ = ‖w‖ ^ 2 := by rw [hexp, one_mul]
  have hΨ_cont : Continuous Ψ := TauCeti.continuous_dysonSeries hA_cont.neg
  have hG_cont : Continuous G := (hΨ_cont.mul continuous_const).mul hΨ_cont.matrix_transpose
  have hG_int := hG_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 t
  have hint_nonneg : 0 ≤ w ⬝ᵥ ((∫ s in (0 : ℝ)..t, G s) *ᵥ w) := by
    have hD_psd : D.PosSemidef :=
      posSemidef_diffusionDiffMatrix (fun _ ↦ hα) (fun _ ↦ hβ) (fun _ ↦ hγ)
    change 0 ≤ quadFormCLM1D w (∫ s in (0 : ℝ)..t, G s)
    rw [← (quadFormCLM1D w).intervalIntegral_comp_comm hG_int]
    refine intervalIntegral.integral_nonneg ht fun s _ ↦ ?_
    have heq : quadFormCLM1D w (G s) = ((Ψ s)ᵀ *ᵥ w) ⬝ᵥ (D *ᵥ ((Ψ s)ᵀ *ᵥ w)) := by
      change w ⬝ᵥ ((Ψ s * D * (Ψ s)ᵀ) *ᵥ w) = _
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [heq]
    simpa [star_trivial] using hD_psd.dotProduct_mulVec_nonneg ((Ψ s)ᵀ *ᵥ w)
  have hquad : v ⬝ᵥ (covFlow1D α β γ μ V' V'' hL S₀ z t *ᵥ v) =
      w ⬝ᵥ (S₀ *ᵥ w) + w ⬝ᵥ ((∫ s in (0 : ℝ)..t, G s) *ᵥ w) := by
    rw [covFlow1D_def, Matrix.diffLyapunovSol_def, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.add_mulVec, dotProduct_add]
  rw [hquad]
  nlinarith [hc₀ w]

/-- Uniform lower coercivity of `covFlow1D` on `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`. -/
theorem exists_lower_coercivity_covFlow1D_euclidean {α β : ℝ} {γ : ℂ} {μ C_V : ℝ}
    {V' V'' : ℝ → ℝ} {K : ℝ≥0} (hL : LipschitzWith K (centerField1D V' γ μ))
    (hV''_cont : Continuous V'') (hV''_bdd : ∀ q, |V'' q| ≤ C_V)
    {S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS₀ : S₀.PosDef)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : γ.re ^ 2 ≤ α * β)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ lam > 0, ∀ (z v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
      lam * ‖v‖ ^ 2 ≤ inner ℝ v ((covFlow1D α β γ μ V' V'' hL S₀ z t).toEuclideanLin v) := by
  obtain ⟨lam, hlam_pos, hlam⟩ :=
    exists_lower_coercivity_covFlow1D hL hV''_cont hV''_bdd hS₀ hα hβ hγ ht
  refine ⟨lam / 2, half_pos hlam_pos, fun z v ↦ ?_⟩
  have hnorm_sq : ‖v‖ ^ 2 ≤ 2 * ‖v.ofLp‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h0 : (v.ofLp (Sum.inl 0)) ^ 2 ≤ ‖v.ofLp‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v.ofLp (Sum.inl 0)) 2
    have h1 : (v.ofLp (Sum.inr 0)) ^ 2 ≤ ‖v.ofLp‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v.ofLp (Sum.inr 0)) 2
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    linarith
  have hinner : inner ℝ v ((covFlow1D α β γ μ V' V'' hL S₀ z t).toEuclideanLin v) =
      v.ofLp ⬝ᵥ (covFlow1D α β γ μ V' V'' hL S₀ z t *ᵥ v.ofLp) := by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.toLpLin_apply, mul_comm]
  rw [hinner]
  nlinarith [hlam z v.ofLp]

/-- Grönwall drift-comparison estimate for `covFlow1D` between two initial centers `z₁` and `z₂`. -/
theorem norm_covFlow1D_sub_le_of_drift_diff (α β : ℝ) {γ : ℂ} {μ C_V : ℝ}
    {V' V'' : ℝ → ℝ} {K : ℝ≥0} (hL : LipschitzWith K (centerField1D V' γ μ))
    (hV''_cont : Continuous V'') (hV''_bdd : ∀ q, |V'' q| ≤ C_V)
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (z₁ z₂ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) {t δ : ℝ} (ht : 0 ≤ t) (hδ_nonneg : 0 ≤ δ)
    (hδ : ∀ s ∈ Set.Icc 0 t,
      |V'' (centerFlow1D V' γ μ hL z₁ s (Sum.inl 0)) -
        V'' (centerFlow1D V' γ μ hL z₂ s (Sum.inl 0))| ≤ δ) :
    ‖covFlow1D α β γ μ V' V'' hL S₀ z₁ t - covFlow1D α β γ μ V' V'' hL S₀ z₂ t‖ ≤
      (2 * covFlowBound1D α β γ μ C_V S₀ t * δ) * t *
        Real.exp (2 * driftBound1D C_V γ μ * t) := by
  set K_A := driftBound1D C_V γ μ
  set M_S := covFlowBound1D α β γ μ C_V S₀ t
  set A₁ : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun s ↦
    lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
      (Matrix.of fun (_ _ : Fin 1) ↦ V'' (centerFlow1D V' γ μ hL z₁ s (Sum.inl 0)))
  set A₂ : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun s ↦
    lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
      (Matrix.of fun (_ _ : Fin 1) ↦ V'' (centerFlow1D V' γ μ hL z₂ s (Sum.inl 0)))
  set S₁ := covFlow1D α β γ μ V' V'' hL S₀ z₁
  set S₂ := covFlow1D α β γ μ V' V'' hL S₀ z₂
  set Δ : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun s ↦ S₁ s - S₂ s
  have hKA_nn : 0 ≤ K_A := (driftBound1D_pos C_V γ μ).le
  have hM_nn : 0 ≤ M_S := covFlowBound1D_nonneg α β γ μ C_V S₀ t
  have hΔ_deriv : ∀ s, HasDerivAt Δ
      (A₁ s * Δ s + Δ s * (A₁ s)ᵀ + (A₁ s - A₂ s) * S₂ s + S₂ s * (A₁ s - A₂ s)ᵀ) s := fun s ↦ by
    refine ((hasDerivAt_covFlow1D α β hL hV''_cont S₀ z₁ s).sub
      (hasDerivAt_covFlow1D α β hL hV''_cont S₀ z₂ s)).congr_deriv ?_
    simp only [Δ, Matrix.transpose_sub]; noncomm_ring
  have hS₂_bound : ∀ s ∈ Set.Icc 0 t, ‖S₂ s‖ ≤ M_S := fun s hs ↦ by
    refine (norm_covFlow1D_le α β hL hV''_cont hV''_bdd S₀ z₂ s).trans ?_
    dsimp only [M_S]
    rw [covFlowBound1D_def, covFlowBound1D_def, abs_of_nonneg hs.1, abs_of_nonneg ht]
    exact mul_le_mul
      (add_le_add_right (mul_le_mul_of_nonneg_left hs.2 (norm_nonneg _)) _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
      (Real.exp_pos _).le (by positivity)
  have hbound : ∀ s ∈ Set.Icc 0 t,
      ‖A₁ s * Δ s + Δ s * (A₁ s)ᵀ + (A₁ s - A₂ s) * S₂ s + S₂ s * (A₁ s - A₂ s)ᵀ‖ ≤
      (2 * K_A) * ‖Δ s‖ + (2 * M_S * δ) := fun s hs ↦ by
    have hA₁ : ‖A₁ s‖ ≤ K_A := norm_lyapunovDriftMatrix_1D_le (hV''_bdd _)
    have hA₁T : ‖(A₁ s)ᵀ‖ ≤ K_A := norm_transpose_lyapunovDriftMatrix_1D_le (hV''_bdd _)
    have hM := hS₂_bound s hs
    have hdA : ‖A₁ s - A₂ s‖ ≤ δ :=
      (norm_lyapunovDriftMatrix_1D_sub_le γ μ _ _).trans (hδ s hs)
    have hdAT : ‖(A₁ s - A₂ s)ᵀ‖ ≤ δ :=
      (norm_transpose_lyapunovDriftMatrix_1D_sub_le γ μ _ _).trans (hδ s hs)
    linarith [
      norm_add_le (A₁ s * Δ s + Δ s * (A₁ s)ᵀ + (A₁ s - A₂ s) * S₂ s) (S₂ s * (A₁ s - A₂ s)ᵀ),
      norm_add_le (A₁ s * Δ s + Δ s * (A₁ s)ᵀ) ((A₁ s - A₂ s) * S₂ s),
      norm_add_le (A₁ s * Δ s) (Δ s * (A₁ s)ᵀ),
      Matrix.linfty_opNorm_mul (A₁ s) (Δ s), Matrix.linfty_opNorm_mul (Δ s) (A₁ s)ᵀ,
      Matrix.linfty_opNorm_mul (A₁ s - A₂ s) (S₂ s),
      Matrix.linfty_opNorm_mul (S₂ s) (A₁ s - A₂ s)ᵀ,
      mul_le_mul_of_nonneg_right hA₁ (norm_nonneg (Δ s)),
      mul_le_mul_of_nonneg_left hA₁T (norm_nonneg (Δ s)),
      mul_le_mul hdA hM (norm_nonneg (S₂ s)) hδ_nonneg,
      mul_le_mul hM hdAT (norm_nonneg _) hM_nn]
  have hg := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
    (⟨le_rfl, ht⟩ : (0 : ℝ) ∈ Set.Icc 0 t)
    (fun s _ ↦ (hΔ_deriv s).hasDerivWithinAt) (show ‖Δ 0‖ ≤ 0 by simp [Δ, S₁, S₂])
    hbound t ⟨ht, le_rfl⟩
  rw [sub_zero, abs_of_nonneg ht] at hg
  exact hg.trans (TauCeti.gronwallBound_zero_le_mul_exp (by positivity : 0 ≤ 2 * K_A)
    (by positivity : 0 ≤ 2 * M_S * δ))

/-- Continuity of `z ↦ covFlow1D ... z t` in the initial phase-space point `z`. -/
theorem continuous_covFlow1D_init (α β : ℝ) {γ : ℂ} {μ : ℝ} {V' V'' : ℝ → ℝ} {K : ℝ≥0}
    (hL : LipschitzWith K (centerField1D V' γ μ)) (hV'' : Continuous V'')
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (t : ℝ) :
    Continuous (fun z ↦ covFlow1D α β γ μ V' V'' hL S₀ z t) := by
  let p : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ →
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    fun z s ↦ lyapunovDriftMatrix (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ μ)
      (Matrix.of fun (_ _ : Fin 1) ↦ V'' (centerFlow1D V' γ μ hL z s (Sum.inl 0)))
  have hp_cont : Continuous (Function.uncurry p) :=
    continuous_lyapunovDriftMatrix_1D γ μ (hV''.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (0 : Fin 1))).continuous.comp
        ((continuous_centerFlow1D V' γ μ hL).comp continuous_swap)))
  have hΦt_cont : Continuous (fun z ↦ TauCeti.dysonSeriesLeft (p z) t) :=
    (TauCeti.continuous_parametric_dysonSeriesLeft hp_cont).comp
      (continuous_id.prodMk continuous_const)
  have hΨ_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) × ℝ ↦
      TauCeti.dysonSeries (-p q.1) q.2) :=
    TauCeti.continuous_parametric_dysonSeries (p := fun z ↦ -p z) hp_cont.neg
  set D := diffusionDiffMatrix (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ γ)
  have hInt_cont : Continuous (fun z ↦ ∫ s in (0 : ℝ)..t,
      TauCeti.dysonSeries (-p z) s * D * (TauCeti.dysonSeries (-p z) s)ᵀ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z s ↦ TauCeti.dysonSeries (-p z) s * D * (TauCeti.dysonSeries (-p z) s)ᵀ)
      ((hΨ_cont.mul continuous_const).mul hΨ_cont.matrix_transpose) 0 t
  have hfun : (fun z ↦ covFlow1D α β γ μ V' V'' hL S₀ z t) =
      fun z ↦ TauCeti.dysonSeriesLeft (p z) t *
        (S₀ + ∫ s in (0 : ℝ)..t,
          TauCeti.dysonSeries (-p z) s * D * (TauCeti.dysonSeries (-p z) s)ᵀ) *
        (TauCeti.dysonSeriesLeft (p z) t)ᵀ := by
    ext z i j; simp [covFlow1D_def, Matrix.diffLyapunovSol_def, p, D]
  rw [hfun]
  exact (hΦt_cont.mul (continuous_const.add hInt_cont)).mul hΦt_cont.matrix_transpose

/-- Pointwise-at-`z₀` Lipschitz sensitivity of `z ↦ covFlow1D ... z t` under the subquadratic
condition and local Lipschitzness of `V''`. -/
theorem exists_lipschitz_covFlow1D_at (α β : ℝ) {γ : ℂ} {μ C_V : ℝ}
    {V' V'' : ℝ → ℝ} {K : ℝ≥0} (hL : LipschitzWith K (centerField1D V' γ μ))
    (hV''_bdd : ∀ q, |V'' q| ≤ C_V) (hV''_loc : LocallyLipschitz V'')
    (S₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ L_S ≥ 0, ∀ z,
      ‖covFlow1D α β γ μ V' V'' hL S₀ z t - covFlow1D α β γ μ V' V'' hL S₀ z₀ t‖ ≤
        L_S * ‖z - z₀‖ := by
  have hV''_cont : Continuous V'' := hV''_loc.continuous
  have hq₀_cont : Continuous (fun s : ℝ ↦ (centerFlow1D V' γ μ hL z₀ s (Sum.inl 0) : ℝ)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (0 : Fin 1))).continuous.comp
      (continuous_centerFlow1D_time V' γ μ hL z₀)
  obtain ⟨R₀, hR₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    hq₀_cont.continuousOn
  set R : ℝ := max R₀ 0 + Real.exp ((K : ℝ) * t)
  obtain ⟨K_loc, hK_loc⟩ :=
    hV''_loc.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (s := Set.Icc (-R) R) isCompact_Icc
  set M_S := covFlowBound1D α β γ μ C_V S₀ t
  set C₁ : ℝ := 2 * M_S * ((K_loc : ℝ) * Real.exp ((K : ℝ) * t)) * t *
    Real.exp (2 * driftBound1D C_V γ μ * t)
  have hM_nn : 0 ≤ M_S := covFlowBound1D_nonneg α β γ μ C_V S₀ t
  have hC₁_nn : 0 ≤ C₁ := by positivity
  refine ⟨max C₁ (2 * M_S), le_trans hC₁_nn (le_max_left _ _), fun z ↦ ?_⟩
  by_cases hz : ‖z - z₀‖ ≤ 1
  · have hδ : ∀ s ∈ Set.Icc 0 t,
        |V'' (centerFlow1D V' γ μ hL z s (Sum.inl 0)) -
          V'' (centerFlow1D V' γ μ hL z₀ s (Sum.inl 0))| ≤
        ((K_loc : ℝ) * Real.exp ((K : ℝ) * t)) * ‖z - z₀‖ := fun s hs ↦ by
      have hq₀_abs : |centerFlow1D V' γ μ hL z₀ s (Sum.inl 0)| ≤ max R₀ 0 := by
        have hR₀s : |centerFlow1D V' γ μ hL z₀ s (Sum.inl 0)| ≤ R₀ := by
          simpa [Real.norm_eq_abs] using hR₀ s hs
        exact hR₀s.trans (le_max_left R₀ 0)
      have hexp_le : Real.exp ((K : ℝ) * |s|) ≤ Real.exp ((K : ℝ) * t) := by
        rw [abs_of_nonneg hs.1]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 K.coe_nonneg)
      have hdiff_q : |centerFlow1D V' γ μ hL z s (Sum.inl 0) -
          centerFlow1D V' γ μ hL z₀ s (Sum.inl 0)| ≤ Real.exp ((K : ℝ) * t) * ‖z - z₀‖ :=
        (abs_centerFlow1D_q_sub_le V' γ μ hL z z₀ s).trans
          (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _))
      have hq₀_mem : centerFlow1D V' γ μ hL z₀ s (Sum.inl 0) ∈ Set.Icc (-R) R :=
        abs_le.mp (hq₀_abs.trans (by linarith [Real.exp_pos ((K : ℝ) * t)]))
      have hq_mem : centerFlow1D V' γ μ hL z s (Sum.inl 0) ∈ Set.Icc (-R) R := by
        refine abs_le.mp ?_
        have htri := abs_add_le (centerFlow1D V' γ μ hL z₀ s (Sum.inl 0))
          (centerFlow1D V' γ μ hL z s (Sum.inl 0) - centerFlow1D V' γ μ hL z₀ s (Sum.inl 0))
        have hstep : Real.exp ((K : ℝ) * t) * ‖z - z₀‖ ≤ Real.exp ((K : ℝ) * t) := by
          simpa using mul_le_mul_of_nonneg_left hz (Real.exp_pos ((K : ℝ) * t)).le
        simp only [add_sub_cancel] at htri
        linarith
      have hlip := hK_loc.dist_le_mul _ hq_mem _ hq₀_mem
      rw [Real.dist_eq, Real.dist_eq] at hlip
      nlinarith [mul_le_mul_of_nonneg_left hdiff_q K_loc.coe_nonneg]
    have hcomp := norm_covFlow1D_sub_le_of_drift_diff α β hL hV''_cont hV''_bdd
      S₀ z z₀ ht (by positivity) hδ
    have hC₁_eq : (2 * M_S * (((K_loc : ℝ) * Real.exp ((K : ℝ) * t)) * ‖z - z₀‖)) * t *
        Real.exp (2 * driftBound1D C_V γ μ * t) = C₁ * ‖z - z₀‖ := by
      simp only [C₁]; ring
    rw [hC₁_eq] at hcomp
    exact hcomp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · push Not at hz
    have htri : ‖covFlow1D α β γ μ V' V'' hL S₀ z t - covFlow1D α β γ μ V' V'' hL S₀ z₀ t‖ ≤
        2 * M_S := by
      linarith [norm_covFlow1D_le α β hL hV''_cont hV''_bdd S₀ z t,
        norm_covFlow1D_le α β hL hV''_cont hV''_bdd S₀ z₀ t,
        norm_sub_le (covFlow1D α β γ μ V' V'' hL S₀ z t) (covFlow1D α β γ μ V' V'' hL S₀ z₀ t)]
    have hstep : 2 * M_S ≤ 2 * M_S * ‖z - z₀‖ := by
      simpa using mul_le_mul_of_nonneg_left hz.le (by positivity : 0 ≤ 2 * M_S)
    exact (htri.trans hstep).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Papers.arxiv_2512_14015
