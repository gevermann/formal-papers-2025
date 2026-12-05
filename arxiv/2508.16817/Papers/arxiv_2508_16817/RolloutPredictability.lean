module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xavier Gonzalez, Leo Kozachkov, David M. Zoltowski, Kenneth L. Clarkson, and Scott W. Linderman,
"Predictability Enables Parallelization of Nonlinear State Space Models", arXiv:2508.16817
(2026-02-07 source snapshot), https://arxiv.org/abs/2508.16817. Original paper copyright (c)
2025-2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.PolyakLojasiewiczSGD
public import Papers.arxiv_2508_16817.Conditioning
public import Papers.arxiv_2508_16817.Defs
public import Papers.arxiv_2508_16817.LyapunovModel
public import Papers.arxiv_2508_16817.QuadraticBasin
public import Papers.arxiv_2508_16817.SSMRegularity

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Rollout Largest Lyapunov Exponents, Contractive SSMs, and Predictability

Operator-norm Largest Lyapunov Exponent (LLE) producers, induced operator-norm bridges via linear
equivalences, rollout predictability and unpredictability predicates at `s₀`, chaotic horizon
bounds, contractive nonlinear RNN/SSM parameterizations (including unconditional predictability of
autonomous scalar $\tanh$-reparameterized models), and a joint intended-domain non-vacuity witness
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Operator-norm LLE producers & induced norm bridge**: `lleAtWrt_of_exp_bounds`,
  `lleAtWrt_const_smul_id`, `opNorm_conjOpEquiv_eq_sSup`.
- **Rollout predictability & unpredictability at `s₀`**: `ssmRolloutWrt`, `ssmFDerivAt`,
  `IsPredictableAtWrt`, `IsUnpredictableAtWrt`, `not_isUnpredictableAtWrt_of_isPredictableAtWrt`,
  `isUnpredictableAtWrt_iff_not_isPredictableAtWrt_of_exists`, `ssmRollout`, `ssmJacobianAt`,
  `IsPredictableAt`, `IsUnpredictableAt`, `isPredictableAt_iff_wrt`, `isUnpredictableAt_iff_wrt`,
  `not_isUnpredictableAt_of_isPredictableAt`,
  `isUnpredictableAt_iff_not_isPredictableAt_of_exists`.
- **Chaotic horizon & contractive SSM parameterizations**: `chaotic_time_horizon_bound`,
  `rnnActStep_eq_elementwiseActStep`, `isPredictableLLE_of_rnnActStep_contraction`,
  `isPredictableAt_of_rnnStep_contraction`, `isPredictableAt_of_rnnActStep_contraction`,
  `isPredictableAt_of_tanh_reparam`, `isPredictableAt_tanh_reparam_autonomous`.
- **Joint intended-domain non-vacuity witness**: `nonvacuous_ssmRegularity_witness`.

## Formalization notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2508_16817

/-! ### Section 1: Operator-Norm LLE Producers & Induced Operator-Norm Bridge -/

section OperatorNormLLE

/-- Two-sided exponential operator-norm envelopes
`b * exp (lam * T) ≤ ‖prefixOpProd A T‖ ≤ a * exp (lam * T)` with `0 < b, a` eventually as
`T → ∞` yield `lleAtWrt A lam`. -/
theorem lleAtWrt_of_exp_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℕ → E →L[ℝ] E} {a b lam : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hbound : ∀ᶠ T : ℕ in Filter.atTop,
      b * Real.exp (lam * T) ≤ ‖prefixOpProd A T‖ ∧
        ‖prefixOpProd A T‖ ≤ a * Real.exp (lam * T)) :
    lleAtWrt A lam := by
  have hlim (c : ℝ) : Filter.Tendsto (fun T : ℕ ↦ Real.log c / (T : ℝ) + lam)
      Filter.atTop (nhds lam) := by
    simpa only [zero_add] using
      ((tendsto_const_nhds (x := Real.log c)).div_atTop tendsto_natCast_atTop_atTop).add
        (tendsto_const_nhds (x := lam))
  have hlog_div : ∀ (c : ℝ), 0 < c → ∀ {T : ℕ}, 0 < T →
      (1 / (T : ℝ)) * Real.log (c * Real.exp (lam * T)) = Real.log c / (T : ℝ) + lam := by
    intro c hc T hT
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
    field_simp [(Nat.cast_pos.mpr hT).ne']
  refine ⟨hbound.mono fun T hT ↦ lt_of_lt_of_le (mul_pos hb (Real.exp_pos _)) hT.1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim b) (hlim a) ?_ ?_⟩
  · filter_upwards [hbound, Filter.eventually_ge_atTop 1] with T hT hT1
    rw [← hlog_div b hb hT1]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos hb (Real.exp_pos _)) hT.1)
      (by positivity)
  · filter_upwards [hbound, Filter.eventually_ge_atTop 1] with T hT hT1
    rw [← hlog_div a ha hT1]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (lt_of_lt_of_le (mul_pos hb (Real.exp_pos _)) hT.1) hT.2) (by positivity)

/-- For `[Nontrivial E]` and `c ≠ 0`, `fun _ ↦ c • ContinuousLinearMap.id ℝ E` has
operator-norm LLE `Real.log |c|`. -/
theorem lleAtWrt_const_smul_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {c : ℝ} (hc : c ≠ 0) :
    lleAtWrt (fun _ ↦ c • ContinuousLinearMap.id ℝ E) (Real.log |c|) := by
  refine lleAtWrt_of_exp_bounds zero_lt_one zero_lt_one (Filter.Eventually.of_forall fun T ↦ ?_)
  have hpow : (c • ContinuousLinearMap.id ℝ E) ^ T = (c ^ T) • ContinuousLinearMap.id ℝ E := by
    induction T with
    | zero => rw [pow_zero, pow_zero, one_smul]; rfl
    | succ T ih =>
      rw [pow_succ', ih, ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp, smul_smul, pow_succ']
  have hnorm : ‖prefixOpProd (fun _ ↦ c • ContinuousLinearMap.id ℝ E) T‖ = |c| ^ T := by
    rw [prefixOpProd_const, hpow, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id,
      mul_one, abs_pow]
  have hexp : 1 * Real.exp (Real.log |c| * T) = |c| ^ T := by
    rw [one_mul, mul_comm, Real.exp_nat_mul, Real.exp_log (abs_pos.mpr hc)]
  exact ⟨(hnorm.trans hexp.symm).ge, (hnorm.trans hexp.symm).le⟩

/-- Operator norm of `conjOpEquiv Φ A` as the supremum of `‖Φ (A x)‖ / ‖Φ x‖` over `x ≠ 0`. -/
theorem opNorm_conjOpEquiv_eq_sSup {D : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : EuclideanSpace ℝ (Fin D) ≃L[ℝ] E) (A : Matrix (Fin D) (Fin D) ℝ) :
    ‖conjOpEquiv Φ A‖ = sSup { r : ℝ | ∃ x : EuclideanSpace ℝ (Fin D), x ≠ 0 ∧
      r = ‖Φ (A.toEuclideanLin x)‖ / ‖Φ x‖ } := by
  let S : Set ℝ := { r : ℝ | ∃ x : EuclideanSpace ℝ (Fin D), x ≠ 0 ∧
    r = ‖Φ (A.toEuclideanLin x)‖ / ‖Φ x‖ }
  have hS_ub : ∀ r ∈ S, r ≤ ‖conjOpEquiv Φ A‖ := by
    rintro r ⟨x, hx, rfl⟩
    have hy : 0 < ‖Φ x‖ := norm_pos_iff.mpr fun h ↦ hx (Φ.injective (h.trans (map_zero Φ).symm))
    have hc : conjOpEquiv Φ A (Φ x) = Φ (A.toEuclideanLin x) := by
      rw [conjOpEquiv_apply, Φ.symm_apply_apply, Matrix.toEuclideanCLM_apply]
    exact (div_le_iff₀ hy).mpr (hc ▸ (conjOpEquiv Φ A).le_opNorm (Φ x))
  refine le_antisymm ?_ (Real.sSup_le hS_ub (norm_nonneg _))
  refine ContinuousLinearMap.opNorm_le_bound _
    (Real.sSup_nonneg (by rintro r ⟨x, -, rfl⟩; positivity)) fun y ↦ ?_
  by_cases hy : y = 0
  · subst hy; simp
  · let x : EuclideanSpace ℝ (Fin D) := Φ.symm y
    have hx : x ≠ 0 := fun h ↦ hy (by simpa [x] using congr_arg Φ h)
    have hc : conjOpEquiv Φ A y = Φ (A.toEuclideanLin x) := by
      rw [conjOpEquiv_apply, Matrix.toEuclideanCLM_apply]
    have hle : ‖conjOpEquiv Φ A y‖ / ‖y‖ ≤ sSup S := by
      rw [hc, ← Φ.apply_symm_apply y]; exact le_csSup ⟨‖conjOpEquiv Φ A‖, hS_ub⟩ ⟨x, hx, rfl⟩
    exact (div_le_iff₀ (norm_pos_iff.mpr hy)).mp hle

end OperatorNormLLE

/-! ### Section 2: Rollout Predictability and Unpredictability at `s₀` -/

section RolloutPredictability

section GeneralSeq
variable {E : Type*}

/-- Sequential rollout states `s_t` of `f : ℕ → E → E` starting from `s₀ : E`. -/
@[expose] def ssmRolloutWrt (f : ℕ → E → E) (s₀ : E) : ℕ → E
  | 0 => s₀
  | t + 1 => f t (ssmRolloutWrt f s₀ t)
theorem ssmRolloutWrt_def (f : ℕ → E → E) (s₀ : E) :
    ssmRolloutWrt f s₀ 0 = s₀ ∧ ∀ t, ssmRolloutWrt f s₀ (t + 1) = f t (ssmRolloutWrt f s₀ t) :=
  ⟨rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem ssmRolloutWrt_zero (f : ℕ → E → E) (s₀ : E) :
    ssmRolloutWrt f s₀ 0 = s₀ := rfl
@[simp, grind =] theorem ssmRolloutWrt_succ (f : ℕ → E → E) (s₀ : E) (t : ℕ) :
    ssmRolloutWrt f s₀ (t + 1) = f t (ssmRolloutWrt f s₀ t) := rfl

end GeneralSeq

section GeneralNormedRollout
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fréchet derivative operator of `f t` evaluated along `ssmRolloutWrt f s₀ t`. -/
@[expose] noncomputable def ssmFDerivAt (f : ℕ → E → E) (s₀ : E) (t : ℕ) : E →L[ℝ] E :=
  fderiv ℝ (f t) (ssmRolloutWrt f s₀ t)
theorem ssmFDerivAt_def (f : ℕ → E → E) (s₀ : E) (t : ℕ) :
    ssmFDerivAt f s₀ t = fderiv ℝ (f t) (ssmRolloutWrt f s₀ t) := rfl

/-- Operator-norm predictability predicate for `f : ℕ → E → E` initialized at `s₀`. -/
@[expose] def IsPredictableAtWrt (f : ℕ → E → E) (s₀ : E) : Prop :=
  IsPredictableLLEWrt (ssmFDerivAt f s₀)
theorem isPredictableAtWrt_def (f : ℕ → E → E) (s₀ : E) :
    IsPredictableAtWrt f s₀ ↔ IsPredictableLLEWrt (ssmFDerivAt f s₀) := Iff.rfl
@[simp, grind =] theorem isPredictableAtWrt_iff {f : ℕ → E → E} {s₀ : E} :
    IsPredictableAtWrt f s₀ ↔ IsPredictableLLEWrt (ssmFDerivAt f s₀) := Iff.rfl

/-- Operator-norm unpredictability predicate for `f : ℕ → E → E` initialized at `s₀`. -/
@[expose] def IsUnpredictableAtWrt (f : ℕ → E → E) (s₀ : E) : Prop :=
  IsUnpredictableLLEWrt (ssmFDerivAt f s₀)
theorem isUnpredictableAtWrt_def (f : ℕ → E → E) (s₀ : E) :
    IsUnpredictableAtWrt f s₀ ↔ IsUnpredictableLLEWrt (ssmFDerivAt f s₀) := Iff.rfl
@[simp, grind =] theorem isUnpredictableAtWrt_iff {f : ℕ → E → E} {s₀ : E} :
    IsUnpredictableAtWrt f s₀ ↔ IsUnpredictableLLEWrt (ssmFDerivAt f s₀) := Iff.rfl

/-- Operator-norm predictability and unpredictability at `s₀` are mutually exclusive. -/
theorem not_isUnpredictableAtWrt_of_isPredictableAtWrt {f : ℕ → E → E} {s₀ : E}
    (h : IsPredictableAtWrt f s₀) : ¬ IsUnpredictableAtWrt f s₀ :=
  not_isUnpredictableLLEWrt_of_isPredictableLLEWrt h

/-- When `ssmFDerivAt f s₀` admits an extended LLE, `IsUnpredictableAtWrt` matches
`¬ IsPredictableAtWrt`. -/
theorem isUnpredictableAtWrt_iff_not_isPredictableAtWrt_of_exists {f : ℕ → E → E} {s₀ : E}
    (hex : ∃ lam : EReal, lleERealAtWrt (ssmFDerivAt f s₀) lam) :
    IsUnpredictableAtWrt f s₀ ↔ ¬ IsPredictableAtWrt f s₀ :=
  isUnpredictableLLEWrt_iff_not_isPredictableLLEWrt_of_exists hex

end GeneralNormedRollout

section EuclideanRollout
variable {D : ℕ}

/-- Sequential rollout states `s_t` of `f` on `EuclideanSpace ℝ (Fin D)` from `s₀`. -/
@[expose] def ssmRollout (f : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) : ℕ → EuclideanSpace ℝ (Fin D)
  | 0 => s₀
  | t + 1 => f t (ssmRollout f s₀ t)
theorem ssmRollout_def (f : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) :
    ssmRollout f s₀ 0 = s₀ ∧ ∀ t, ssmRollout f s₀ (t + 1) = f t (ssmRollout f s₀ t) :=
  ⟨rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem ssmRollout_zero
    (f : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) : ssmRollout f s₀ 0 = s₀ := rfl
@[simp, grind =] theorem ssmRollout_succ
    (f : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (t : ℕ) :
    ssmRollout f s₀ (t + 1) = f t (ssmRollout f s₀ t) := rfl

/-- Step Jacobian matrix of `f t` along `ssmRollout f s₀ t`. -/
@[expose] noncomputable def ssmJacobianAt
    (f : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (t : ℕ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ (f t) (ssmRollout f s₀ t) : _ →ₗ[ℝ] _)
theorem ssmJacobianAt_def (f : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (t : ℕ) :
    ssmJacobianAt f s₀ t =
      Matrix.toEuclideanLin.symm (fderiv ℝ (f t) (ssmRollout f s₀ t) : _ →ₗ[ℝ] _) := rfl

/-- Predictability predicate for a discrete-time nonlinear SSM `f` initialized at `s₀`. -/
@[expose] noncomputable def IsPredictableAt
    (f : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) : Prop := IsPredictableLLE (ssmJacobianAt f s₀)
theorem isPredictableAt_def (f : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) :
    IsPredictableAt f s₀ ↔ IsPredictableLLE (ssmJacobianAt f s₀) := Iff.rfl
@[simp, grind =] theorem isPredictableAt_iff
    {f : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {s₀ : EuclideanSpace ℝ (Fin D)} :
    IsPredictableAt f s₀ ↔ IsPredictableLLE (ssmJacobianAt f s₀) := Iff.rfl

/-- Unpredictability predicate for a discrete-time nonlinear SSM `f` initialized at `s₀`. -/
@[expose] noncomputable def IsUnpredictableAt
    (f : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) : Prop := IsUnpredictableLLE (ssmJacobianAt f s₀)
theorem isUnpredictableAt_def (f : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) :
    IsUnpredictableAt f s₀ ↔ IsUnpredictableLLE (ssmJacobianAt f s₀) := Iff.rfl
@[simp, grind =] theorem isUnpredictableAt_iff
    {f : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {s₀ : EuclideanSpace ℝ (Fin D)} :
    IsUnpredictableAt f s₀ ↔ IsUnpredictableLLE (ssmJacobianAt f s₀) := Iff.rfl

private lemma ssmRollout_eq_wrt (f : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) (t : ℕ) : ssmRollout f s₀ t = ssmRolloutWrt f s₀ t := by
  induction t with | zero => rfl | succ t ih => rw [ssmRollout_succ, ssmRolloutWrt_succ, ih]

private lemma toEuclideanCLM_ssmJacobianAt
    (f : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) :
    (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (ssmJacobianAt f s₀ t)) = ssmFDerivAt f s₀ := by
  ext1 t; ext1 x
  rw [ssmJacobianAt_def, ssmFDerivAt_def, ssmRollout_eq_wrt f s₀ t, Matrix.toEuclideanCLM_apply]
  exact DFunLike.congr_fun (Matrix.toEuclideanLin.apply_symm_apply _) x

/-- Euclidean rollout predictability `IsPredictableAt f s₀` coincides with `IsPredictableAtWrt`. -/
theorem isPredictableAt_iff_wrt (f : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) : IsPredictableAt f s₀ ↔ IsPredictableAtWrt f s₀ := by
  rw [isPredictableAt_iff, isPredictableAtWrt_iff, isPredictableLLE_iff_wrt,
    toEuclideanCLM_ssmJacobianAt]

/-- Euclidean rollout unpredictability `IsUnpredictableAt f s₀` coincides with
`IsUnpredictableAtWrt`. -/
theorem isUnpredictableAt_iff_wrt (f : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (s₀ : EuclideanSpace ℝ (Fin D)) : IsUnpredictableAt f s₀ ↔ IsUnpredictableAtWrt f s₀ := by
  rw [isUnpredictableAt_iff, isUnpredictableAtWrt_iff, isUnpredictableLLE_iff_wrt,
    toEuclideanCLM_ssmJacobianAt]

/-- Predictability and unpredictability at `s₀` are mutually exclusive. -/
theorem not_isUnpredictableAt_of_isPredictableAt
    {f : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {s₀ : EuclideanSpace ℝ (Fin D)} (h : IsPredictableAt f s₀) : ¬ IsUnpredictableAt f s₀ :=
  not_isUnpredictableLLE_of_isPredictableLLE h

/-- When `ssmJacobianAt f s₀` admits an extended LLE, `IsUnpredictableAt` matches
`¬ IsPredictableAt`. -/
theorem isUnpredictableAt_iff_not_isPredictableAt_of_exists
    {f : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {s₀ : EuclideanSpace ℝ (Fin D)}
    (hex : ∃ lam : EReal, lleERealAt (ssmJacobianAt f s₀) lam) :
    IsUnpredictableAt f s₀ ↔ ¬ IsPredictableAt f s₀ :=
  isUnpredictableLLE_iff_not_isPredictableLLE_of_exists hex

end EuclideanRollout

end RolloutPredictability

/-! ### Section 3: Chaotic Time Horizon & Contractive Parameterizations -/

section ChaoticHorizonAndContractive

private lemma abs_inv_cosh_sq_le_one (z : ℝ) : |(Real.cosh z)⁻¹ ^ 2| ≤ 1 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  simpa only [one_pow] using pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos z).le)
    (inv_le_one_of_one_le₀ (Real.one_le_cosh z)) 2

private lemma toEuclideanLin_symm_clm {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) :
    Matrix.toEuclideanLin.symm (Matrix.toEuclideanCLM (𝕜 := ℝ) M : _ →ₗ[ℝ] _) = M :=
  Matrix.toEuclideanLin.symm_apply_apply M

/-- **Chaotic prediction-horizon lower bound**: if `c * exp (lam * t) * δ ≤ err t` with
`lam, c, δ, Δ > 0`, then `err t ≥ Δ` whenever `(1 / lam) * log (Δ / (c * δ)) ≤ t`. -/
theorem chaotic_time_horizon_bound {lam c δ Δ : ℝ}
    (hlam : 0 < lam) (hc : 0 < c) (hδ : 0 < δ) (hΔ : 0 < Δ)
    {err : ℕ → ℝ} (herr : ∀ t : ℕ, c * Real.exp (lam * t) * δ ≤ err t)
    {t : ℕ} (ht : (1 / lam) * Real.log (Δ / (c * δ)) ≤ (t : ℝ)) : Δ ≤ err t := by
  have hcδ : 0 < c * δ := mul_pos hc hδ
  have h1 := mul_le_mul_of_nonneg_left ht hlam.le
  rw [← mul_assoc, mul_one_div_cancel hlam.ne', one_mul] at h1
  have hexp : Δ / (c * δ) ≤ Real.exp (lam * (t : ℝ)) := by
    simpa only [Real.exp_log (div_pos hΔ hcδ)] using Real.exp_le_exp.mpr h1
  exact ((div_le_iff₀ hcδ).mp hexp).trans_eq (by ring) |>.trans (herr t)

/-- `rnnActStep W u s` is the `Real.tanh` instance of `elementwiseActStep`. -/
theorem rnnActStep_eq_elementwiseActStep {D : ℕ} (W : Matrix (Fin D) (Fin D) ℝ)
    (u s : EuclideanSpace ℝ (Fin D)) :
    rnnActStep W u s = elementwiseActStep Real.tanh W u s := rfl

/-- For any weight matrix `W` with `‖W‖ < 1`, any `rnnActStep` Jacobian sequence admitting an
extended LLE `lam : EReal` is predictable. -/
theorem isPredictableLLE_of_rnnActStep_contraction {D : ℕ}
    {W : Matrix (Fin D) (Fin D) ℝ} (hW_norm : ‖W‖ < 1)
    (u s : ℕ → EuclideanSpace ℝ (Fin D)) {lam : EReal}
    (hlam : lleERealAt
      (fun t ↦ Matrix.diagonal
        (fun i ↦ (Real.cosh ((Matrix.toEuclideanCLM (𝕜 := ℝ) W (s t) + u t) i))⁻¹ ^ 2) * W)
      lam) :
    IsPredictableLLE
      (fun t ↦ Matrix.diagonal
        (fun i ↦ (Real.cosh ((Matrix.toEuclideanCLM (𝕜 := ℝ) W (s t) + u t) i))⁻¹ ^ 2) * W) :=
  isPredictableLLE_of_norm_lt_one (norm_nonneg W) hW_norm
    (fun t ↦ l2_opNorm_diagonal_mul_le W
      (fun i ↦ abs_inv_cosh_sq_le_one ((Matrix.toEuclideanCLM (𝕜 := ℝ) W (s t) + u t) i))) hlam

/-- Predictability at `s₀` for a contractive `rnnStep` model (`‖W‖ < 1`) whenever its rollout
Jacobian sequence admits an extended LLE `lam`. -/
theorem isPredictableAt_of_rnnStep_contraction {D : ℕ}
    {W : Matrix (Fin D) (Fin D) ℝ} (hW_norm : ‖W‖ < 1)
    (u : ℕ → EuclideanSpace ℝ (Fin D)) (s₀ : EuclideanSpace ℝ (Fin D)) {lam : EReal}
    (hlam : lleERealAt (ssmJacobianAt (fun t ↦ rnnStep W (u t)) s₀) lam) :
    IsPredictableAt (fun t ↦ rnnStep W (u t)) s₀ := by
  let s := ssmRollout (fun t ↦ rnnStep W (u t)) s₀
  have hjac : ssmJacobianAt (fun t ↦ rnnStep W (u t)) s₀ =
      fun t ↦ W * Matrix.diagonal (fun i ↦ (Real.cosh (s t i))⁻¹ ^ 2) := by
    ext1 t; rw [ssmJacobianAt_def, fderiv_rnnStep, toEuclideanLin_symm_clm]
  rw [isPredictableAt_iff, hjac]
  exact isPredictableLLE_of_rnnStep_contraction hW_norm s (hjac ▸ hlam)

/-- Predictability at `s₀` for a contractive `rnnActStep` model (`‖W‖ < 1`) whenever its rollout
Jacobian sequence admits an extended LLE `lam`. -/
theorem isPredictableAt_of_rnnActStep_contraction {D : ℕ}
    {W : Matrix (Fin D) (Fin D) ℝ} (hW_norm : ‖W‖ < 1)
    (u : ℕ → EuclideanSpace ℝ (Fin D)) (s₀ : EuclideanSpace ℝ (Fin D)) {lam : EReal}
    (hlam : lleERealAt (ssmJacobianAt (fun t ↦ rnnActStep W (u t)) s₀) lam) :
    IsPredictableAt (fun t ↦ rnnActStep W (u t)) s₀ := by
  let s := ssmRollout (fun t ↦ rnnActStep W (u t)) s₀
  have hjac : ssmJacobianAt (fun t ↦ rnnActStep W (u t)) s₀ = fun t ↦ Matrix.diagonal
      (fun i ↦ (Real.cosh ((Matrix.toEuclideanCLM (𝕜 := ℝ) W (s t) + u t) i))⁻¹ ^ 2) * W := by
    ext1 t; rw [ssmJacobianAt_def, fderiv_rnnActStep, toEuclideanLin_symm_clm]
  rw [isPredictableAt_iff, hjac]
  exact isPredictableLLE_of_rnnActStep_contraction hW_norm u s (hjac ▸ hlam)

private lemma ssmJacobianAt_tanh_reparam (b : ℝ) (u : ℕ → ℝ) (s₀ : EuclideanSpace ℝ (Fin 1)) :
    let f : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ Real.tanh (Real.tanh b * x 0 + u t)
    ssmJacobianAt f s₀ = fun t ↦
      (deriv (fun s ↦ Real.tanh (Real.tanh b * s + u t)) (ssmRollout f s₀ t 0)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro f
  have hf_eq : ∀ t : ℕ, f t = rnnActStep ((Real.tanh b : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (WithLp.toLp 2 fun _ : Fin 1 ↦ u t) := fun t ↦ by
    ext z i; rw [Fin.eq_zero i]; simp [f, rnnActStep_apply, tanhVec_apply]
  ext1 t; rw [ssmJacobianAt_def, hf_eq t, fderiv_rnnActStep, toEuclideanLin_symm_clm]
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, deriv_tanh_reparam]; simp [mul_comm]

/-- Predictability at `s₀` for the scalar $\tanh$-reparameterized SSM
`x ↦ tanh (tanh b * x 0 + u t)` (unconditionally at `b = 0`, and whenever an extended LLE exists
for general `b : ℝ`). -/
theorem isPredictableAt_of_tanh_reparam (b : ℝ) (u : ℕ → ℝ) (s₀ : EuclideanSpace ℝ (Fin 1)) :
    let f : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ Real.tanh (Real.tanh b * x 0 + u t)
    (b = 0 → IsPredictableAt f s₀) ∧
      (∀ lam : EReal, lleERealAt (ssmJacobianAt f s₀) lam → IsPredictableAt f s₀) := by
  intro f; rw [isPredictableAt_iff, ssmJacobianAt_tanh_reparam b u s₀]
  exact isPredictableLLE_of_tanh_reparam b u (fun t ↦ ssmRollout f s₀ t 0)

/-- **Unconditional predictability of autonomous scalar $\tanh$-reparameterized SSMs**: for all
`b, u : ℝ` and initial state `s₀ : EuclideanSpace ℝ (Fin 1)`, the autonomous dynamics
`x ↦ tanh (tanh b * x 0 + u)` is predictable at `s₀` without any assumed LLE hypothesis. -/
theorem isPredictableAt_tanh_reparam_autonomous (b u : ℝ) (s₀ : EuclideanSpace ℝ (Fin 1)) :
    IsPredictableAt
      (fun _ (x : EuclideanSpace ℝ (Fin 1)) ↦
        WithLp.toLp 2 fun _ : Fin 1 ↦ Real.tanh (Real.tanh b * x 0 + u)) s₀ := by
  let f : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ Real.tanh (Real.tanh b * x 0 + u)
  change IsPredictableAt f s₀
  by_cases hb0 : b = 0
  · exact (isPredictableAt_of_tanh_reparam b (fun _ ↦ u) s₀).1 hb0
  · let g : ℝ → ℝ := fun z ↦ Real.tanh (Real.tanh b * z + u)
    let x : ℕ → ℝ := fun t ↦ ssmRollout f s₀ t 0
    have hdist : ∀ t : ℕ, dist (x t) (x (t + 1)) ≤ |x 1 - x 0| * |Real.tanh b| ^ t := fun t ↦ by
      induction t with
      | zero => rw [Real.dist_eq, pow_zero, mul_one, abs_sub_comm]
      | succ t ih =>
        rw [show x (t + 2) = g (x (t + 1)) from rfl, show x (t + 1) = g (x t) from rfl,
          Real.dist_eq]
        exact (abs_tanh_reparam_sub_le b u (x t) (x (t + 1))).trans
          ((mul_le_mul_of_nonneg_left ih (abs_nonneg _)).trans_eq (by rw [← Real.dist_eq]; ring))
    obtain ⟨xLim, hxLim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _
      (abs_lt.mpr ⟨Real.neg_one_lt_tanh b, Real.tanh_lt_one b⟩) hdist)
    have hc_lim : Filter.Tendsto (fun t ↦ deriv g (x t)) Filter.atTop (nhds (deriv g xLim)) := by
      dsimp only [g]
      simp_rw [deriv_tanh_reparam b u]
      have hcosh : Real.cosh (Real.tanh b * xLim + u) ≠ 0 := (Real.cosh_pos _).ne'
      exact (by fun_prop (disch := assumption) : ContinuousAt
        (fun z : ℝ ↦ Real.tanh b * (Real.cosh (Real.tanh b * z + u))⁻¹ ^ 2) xLim).tendsto.comp
        hxLim
    have htanh_ne : Real.tanh b ≠ 0 :=
      fun h ↦ hb0 (Real.tanh_strictMono.injective (h.trans Real.tanh_zero.symm))
    have hdz : ∀ z : ℝ, deriv g z ≠ 0 := fun z ↦ by
      rw [deriv_tanh_reparam]
      exact mul_ne_zero htanh_ne (pow_ne_zero 2 (inv_ne_zero (Real.cosh_pos _).ne'))
    have hcLim_pos : 0 < |deriv g xLim| := abs_pos.mpr (hdz xLim)
    have hlog_lim : Filter.Tendsto (fun t : ℕ ↦ Real.log |deriv g (x t)|)
        Filter.atTop (nhds (Real.log |deriv g xLim|)) :=
      ((Real.continuousAt_log hcLim_pos.ne').comp continuous_abs.continuousAt).tendsto.comp hc_lim
    let J : ℕ → Matrix (Fin 1) (Fin 1) ℝ := ssmJacobianAt f s₀
    have hprod_eq : ∀ T : ℕ, prefixMatProd J T =
        (∏ t ∈ Finset.range T, deriv g (x t)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun T ↦ by
      induction T with
      | zero => simp
      | succ T ih =>
        have hJT : J T = deriv g (x T) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
          congr_fun (ssmJacobianAt_tanh_reparam b (fun _ ↦ u) s₀) T
        rw [prefixMatProd_succ, ih, hJT, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          smul_smul, Finset.prod_range_succ, mul_comm]
    have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := le_antisymm Matrix.l2_opNorm_one_le
      (by rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
          simpa only [Real.norm_eq_abs, abs_one] using
            norm_le_pi_norm (fun _ : Fin 1 ↦ (1 : ℝ)) 0)
    have hnorm_prod : ∀ T : ℕ, ‖prefixMatProd J T‖ = ∏ t ∈ Finset.range T, |deriv g (x t)| :=
      fun T ↦ by
        rw [hprod_eq T, ← Matrix.l2_opNorm_toEuclideanCLM, map_smul, norm_smul,
          Real.norm_eq_abs, Matrix.l2_opNorm_toEuclideanCLM, hnorm1, mul_one, Finset.abs_prod]
    have hlle : lleAt J (Real.log |deriv g xLim|) :=
      ⟨Filter.Eventually.of_forall fun T ↦ by
        rw [hnorm_prod T]; exact Finset.prod_pos fun t _ ↦ abs_pos.mpr (hdz (x t)),
       hlog_lim.cesaro.congr fun T ↦ by
        rw [hnorm_prod T, Real.log_prod fun t _ ↦ (abs_pos.mpr (hdz (x t))).ne', one_div]⟩
    exact isPredictableAt_iff.mpr ((isPredictableLLE_iff_of_lleAt hlle).mpr
      (Real.log_neg hcLim_pos (abs_deriv_tanh_reparam_lt_one b u xLim)))

end ChaoticHorizonAndContractive

/-! ### Section 4: Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

private lemma abs_tanh_le_abs (y : ℝ) : |Real.tanh y| ≤ |y| := by
  have hbd : ∀ z ∈ Set.univ, ‖deriv Real.tanh z‖ ≤ (1 : ℝ) := fun z _ ↦ by
    rw [(Real.hasDerivAt_tanh z).deriv, Real.norm_eq_abs, one_div, ← inv_pow]
    exact abs_inv_cosh_sq_le_one z
  simpa only [Real.norm_eq_abs, sub_zero, Real.tanh_zero, one_mul] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (Real.hasDerivAt_tanh z).differentiableAt) hbd (Set.mem_univ 0) (Set.mem_univ y)

private lemma lleAt_quarter_rnnActStep :
    let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ rnnActStep W 0
    let s₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 2]
    lleAt (ssmJacobianAt fSeq s₀) (Real.log (1 / 4)) := by
  intro W fSeq s₀
  let J : ℕ → Matrix (Fin 2) (Fin 2) ℝ := ssmJacobianAt fSeq s₀
  let d : ℕ → Fin 2 → ℝ := fun t i ↦
    (1 / 4 : ℝ) * (1 - Real.tanh ((1 / 4 : ℝ) * ssmRollout fSeq s₀ t i) ^ 2)
  have hJ_diag : ∀ t : ℕ, J t = Matrix.diagonal (d t) := fun t ↦ by
    dsimp only [J, d]
    rw [ssmJacobianAt_def, fderiv_rnnActStep, toEuclideanLin_symm_clm]
    ext i j; by_cases hij : i = j
    · subst hij; simp [W, Real.one_sub_tanh_sq, one_div, inv_pow, mul_comm]
    · simp [W, hij]
  have hd_pos : ∀ t i, 0 < d t i := fun t i ↦ by
    have habs := abs_lt.mpr ⟨Real.neg_one_lt_tanh ((1 / 4 : ℝ) * ssmRollout fSeq s₀ t i),
      Real.tanh_lt_one ((1 / 4 : ℝ) * ssmRollout fSeq s₀ t i)⟩
    have hsq : Real.tanh ((1 / 4 : ℝ) * ssmRollout fSeq s₀ t i) ^ 2 < 1 := by
      rw [← sq_abs]; simpa only [one_pow] using pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
    exact mul_pos (by norm_num) (sub_pos.mpr hsq)
  have hs_coord : ∀ t : ℕ, |ssmRollout fSeq s₀ t 0| ≤ (1 / 4 : ℝ) ^ t := fun t ↦ by
    induction t with
    | zero => simp [s₀]
    | succ t ih =>
      rw [show ssmRollout fSeq s₀ (t + 1) 0 = Real.tanh ((1 / 4 : ℝ) * ssmRollout fSeq s₀ t 0) by
        simp [fSeq, rnnActStep_apply, tanhVec_apply, W], pow_succ']
      refine (abs_tanh_le_abs _).trans ?_
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left ih (by norm_num)
  have hs_lim : Filter.Tendsto (fun t : ℕ ↦ ssmRollout fSeq s₀ t 0) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hs_coord
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
  have hlog_cesaro : Filter.Tendsto
      (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, Real.log (d t 0))
      Filter.atTop (nhds (Real.log (1 / 4))) := by
    have hcont : ContinuousAt
        (fun z : ℝ ↦ (1 / 4 : ℝ) * (1 - Real.tanh ((1 / 4 : ℝ) * z) ^ 2)) 0 := by fun_prop
    have hd_lim : Filter.Tendsto (fun t : ℕ ↦ d t 0) Filter.atTop (nhds (1 / 4)) := by
      simpa [Function.comp_def, d] using hcont.tendsto.comp hs_lim
    simpa only [one_div, Function.comp_def] using
      ((Real.continuousAt_log (by norm_num)).tendsto.comp hd_lim).cesaro
  have hprod_eq : ∀ T : ℕ,
      prefixMatProd J T = Matrix.diagonal (fun i ↦ ∏ t ∈ Finset.range T, d t i) := fun T ↦ by
    induction T with
    | zero => simp [Matrix.diagonal_one]
    | succ T ih =>
      rw [prefixMatProd_succ, ih, hJ_diag T, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; rw [Finset.prod_range_succ, mul_comm]
  have hprod_lb : ∀ T : ℕ, ∏ t ∈ Finset.range T, d t 0 ≤ ‖prefixMatProd J T‖ := fun T ↦ by
    rw [hprod_eq T, Matrix.l2_opNorm_diagonal]
    have hp : 0 < ∏ t ∈ Finset.range T, d t 0 := Finset.prod_pos fun t _ ↦ hd_pos t 0
    simpa only [Real.norm_of_nonneg hp.le] using
      norm_le_pi_norm (fun i : Fin 2 ↦ ∏ t ∈ Finset.range T, d t i) 0
  have hprod_pos : ∀ T : ℕ, 0 < ‖prefixMatProd J T‖ :=
    fun T ↦ (Finset.prod_pos fun t _ ↦ hd_pos t 0).trans_le (hprod_lb T)
  refine ⟨Filter.Eventually.of_forall hprod_pos,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlog_cesaro tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1] with T _
    have hp : 0 < ∏ t ∈ Finset.range T, d t 0 := Finset.prod_pos fun t _ ↦ hd_pos t 0
    rw [← Real.log_prod fun t _ ↦ (hd_pos t 0).ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hp (hprod_lb T)) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with T _
    have hTpos : (0 : ℝ) < T := by positivity
    have hJ_le : ∀ t : ℕ, ‖J t‖ ≤ 1 / 4 := fun t ↦ by
      rw [hJ_diag t, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i; rw [Real.norm_of_nonneg (hd_pos t i).le]
      dsimp only [d]; linarith [sq_nonneg (Real.tanh ((1 / 4 : ℝ) * ssmRollout fSeq s₀ t i))]
    have hlog := Real.log_le_log (hprod_pos T) (norm_prefixMatProd_le_pow (by norm_num) hJ_le T)
    rw [Real.log_pow] at hlog
    exact (mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr hTpos.le)).trans_eq
      (by field_simp [hTpos.ne'])

/-- **Joint intended-domain non-vacuity witness on `D = 2, T = 2`**: for `W = (1 / 4) • 1`,
`f _ := rnnActStep W 0`, and `s₀ = WithLp.toLp 2 ![1, 2]`, the system simultaneously satisfies
`0 < meritPLConst fFin Set.univ`, `Optimization.IsPolyakLojasiewiczOn`, `lleAtWrt` with
`Real.log (1 / 4)`, `IsPredictableAt`, `IsPredictableAtWrt`, and `¬ IsUnpredictableAt`. -/
theorem nonvacuous_ssmRegularity_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let fFin : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ rnnActStep W 0
    let fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ rnnActStep W 0
    let s₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 2]
    0 < meritPLConst fFin Set.univ ∧
      Optimization.IsPolyakLojasiewiczOn (meritPLConst fFin Set.univ) 0 Set.univ (merit fFin s₀)
        (fun s ↦ (residualJacobian fFin s)ᵀ.toEuclideanLin (residual fFin s₀ s)) ∧
      lleAtWrt (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (ssmJacobianAt fSeq s₀ t))
        (Real.log (1 / 4)) ∧
      IsPredictableAt fSeq s₀ ∧
      IsPredictableAtWrt fSeq s₀ ∧
      ¬ IsUnpredictableAt fSeq s₀ := by
  dsimp only
  let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let fFin : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ rnnActStep W 0
  let fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ rnnActStep W 0
  let s₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 2]
  have hW_norm : ‖W‖ ≤ 1 / 4 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
      Matrix.l2_opNorm_toEuclideanCLM]
    linarith [Matrix.l2_opNorm_one_le (𝕜 := ℝ) (n := Fin 2)]
  have hstep : ∀ (t : Fin 2) (s : EuclideanSpace ℝ (Fin 2 × Fin 2)),
      0 < t.val → s ∈ Set.univ → ‖stepJacobian fFin t (prevState 0 s t)‖ ≤ (1 / 4 : ℝ) :=
    fun t s _ _ ↦ by
      rw [← Matrix.l2_opNorm_toEuclideanCLM, toEuclideanCLM_stepJacobian]
      exact (norm_fderiv_rnnActStep_le W 0 (prevState 0 s t)).trans hW_norm
  have hμ : 0 < meritPLConst fFin Set.univ :=
    meritPLConst_pos_of_bounded_spectral_norm fFin Set.univ (by norm_num) (by norm_num)
      Set.univ_nonempty (by norm_num) hstep
  have hdiff : ∀ s ∈ Set.univ, ∀ t : Fin 2, DifferentiableAt ℝ (fFin t) (prevState s₀ s t) :=
    fun s _ t ↦ (hasFDerivAt_rnnActStep W 0 (prevState s₀ s t)).differentiableAt
  have hopl : Optimization.IsPolyakLojasiewiczOn (meritPLConst fFin Set.univ) 0 Set.univ
      (merit fFin s₀) (fun s ↦ (residualJacobian fFin s)ᵀ.toEuclideanLin (residual fFin s₀ s)) :=
    merit_isPolyakLojasiewiczOn fFin s₀ Set.univ Set.univ_nonempty hμ hdiff
  have hJ_lle : lleAt (ssmJacobianAt fSeq s₀) (Real.log (1 / 4)) := lleAt_quarter_rnnActStep
  have hPred : IsPredictableAt fSeq s₀ :=
    isPredictableAt_of_rnnActStep_contraction (hW_norm.trans_lt (by norm_num)) (fun _ ↦ 0) s₀
      ((lleAt_iff_lleERealAt (J := ssmJacobianAt fSeq s₀) (lam := Real.log (1 / 4))).mp hJ_lle)
  exact ⟨hμ, hopl,
    (lleAt_iff_lleAtWrt (ssmJacobianAt fSeq s₀) (Real.log (1 / 4))).mp hJ_lle,
    hPred, (isPredictableAt_iff_wrt fSeq s₀).mp hPred,
    not_isUnpredictableAt_of_isPredictableAt hPred⟩

end NonVacuity

end Papers.arxiv_2508_16817
