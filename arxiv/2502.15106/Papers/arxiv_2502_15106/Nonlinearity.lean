/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2502_15106.Defs
public import Papers.arxiv_2502_15106.PotentialCalculus

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Zero

/-!
# Higher-Order Boussinesq System: Nonlinearity Estimates, Fréchet Calculus, and Example (a)

Functional estimates for the variational nonlinearity `F : ℝ⁴ → ℝ` (`K`, `N`, `J_ω`, `P_ω` on
`EnergySpace = H²(ℝ) × H²(ℝ)`), weak-to-classical Euler–Lagrange equivalence `\eqref{trav-eqs}`,
and Model Example (a) for Capistrano-Filho, Muñoz, and Quintero (`arXiv:2502.15106`, 2025-11-15,
`5-KdV-existence-numerics-R2.tex`, Lemma 2.1 `\label{esf-lev-2021}` iv–vii and lines 238–394).

## Main declarations

* `Papers.arxiv_2502_15106.integrable_F_jet1`,
  `Papers.arxiv_2502_15106.lemma_2_1_iv_ge`, `Papers.arxiv_2502_15106.lemma_2_1_iv_le`,
  `Papers.arxiv_2502_15106.lemma_2_1_v`, `Papers.arxiv_2502_15106.lemma_2_1_vi`,
  `Papers.arxiv_2502_15106.lemma_2_1_vii`: functional Lemma 2.1.
* `Papers.arxiv_2502_15106.hasFDerivAt_K`, `Papers.arxiv_2502_15106.hasFDerivAt_N`,
  `Papers.arxiv_2502_15106.hasFDerivAt_Jω`, `Papers.arxiv_2502_15106.hasFDerivAt_Pω`,
  `Papers.arxiv_2502_15106.fderiv_Jω_apply_self`: `C¹` Fréchet calculus on `EnergySpace`.
* `Papers.arxiv_2502_15106.integral_fderiv_F_eq_H1Var_H2Var`,
  `Papers.arxiv_2502_15106.isWeakTravelingWave_iff_classical`: Euler–Lagrange integration by
  parts and weak-to-classical equivalence with `\eqref{trav-eqs}`.
* `Papers.arxiv_2502_15106.F_exA`, `Papers.arxiv_2502_15106.F_exA_satisfies_assumptions`:
  Model Example (a) verification.

## Formalization notes

None in this module.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2502_15106

private lemma rpow_add_one_of_pos {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    x ^ (q + 1) = x ^ q * x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [Real.zero_rpow (by linarith), mul_zero]
  · rw [Real.rpow_add hxpos, Real.rpow_one]

private lemma rpow_add_two_of_pos {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    x ^ (q + 2) = x ^ q * x ^ 2 := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [Real.zero_rpow (by linarith), zero_pow (by norm_num), mul_zero]
  · rw [Real.rpow_add hxpos, Real.rpow_two]

private lemma rpow_add_one_shift {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    x ^ (q + 2) = x ^ (q + 1) * x := by
  rw [show q + 2 = (q + 1) + 1 by ring]
  exact rpow_add_one_of_pos hx (by linarith)

/-! ### Section B: `EnergySpace` Jet Bounds, Integrability, and Fréchet `C¹` Calculus -/

private lemma lp_top_ae_abs_le_norm (f : Lp ℝ ⊤ (volume : Measure ℝ)) :
    ∀ᵐ x ∂(volume : Measure ℝ), |f x| ≤ ‖f‖ := by
  filter_upwards [ae_le_eLpNormEssSup (f := (f : ℝ → ℝ)) (μ := (volume : Measure ℝ))] with x hx
  have hlt : eLpNormEssSup (f : ℝ → ℝ) volume ≠ ⊤ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]; exact (Lp.eLpNorm_lt_top f).ne
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f), ← Real.norm_eq_abs,
    ← ENNReal.toReal_ofReal (norm_nonneg (f x)), ofReal_norm]; exact ENNReal.toReal_mono hlt hx
private def jet1LInftyConst : ℝ := Real.sqrt (‖h2ToLInftyL‖ ^ 2 + ‖h2DerivToLInftyL‖ ^ 2 + 1)
private lemma jet1LInftyConst_pos : 0 < jet1LInftyConst := Real.sqrt_pos.mpr (by positivity)
private lemma jet1_ae_norm_le (u : EnergySpace) :
    ∀ᵐ x ∂(volume : Measure ℝ), ‖jet1 u x‖ ≤ jet1LInftyConst * ‖u‖ := by
  filter_upwards [(h2ToLInftyL_ae_eq u.fst).symm.and (lp_top_ae_abs_le_norm (h2ToLInftyL u.fst)),
    (h2DerivToLInftyL_ae_eq u.fst).symm.and (lp_top_ae_abs_le_norm (h2DerivToLInftyL u.fst)),
    (h2ToLInftyL_ae_eq u.snd).symm.and (lp_top_ae_abs_le_norm (h2ToLInftyL u.snd)),
    (h2DerivToLInftyL_ae_eq u.snd).symm.and (lp_top_ae_abs_le_norm (h2DerivToLInftyL u.snd))]
    with x ⟨e1, b1⟩ ⟨e2, b2⟩ ⟨e3, b3⟩ ⟨e4, b4⟩
  have hb1 := e1 ▸ b1.trans (h2ToLInftyL.le_opNorm u.fst)
  have hb2 := e2 ▸ b2.trans (h2DerivToLInftyL.le_opNorm u.fst)
  have hb3 := e3 ▸ b3.trans (h2ToLInftyL.le_opNorm u.snd)
  have hb4 := e4 ▸ b4.trans (h2DerivToLInftyL.le_opNorm u.snd)
  have hsq : ‖jet1 u x‖ ^ 2 ≤ (jet1LInftyConst * ‖u‖) ^ 2 := by
    rw [norm_sq_jet1, mul_pow, jet1LInftyConst, Real.sq_sqrt (by positivity), norm_sq_energySpace]
    have s1 := (sq_abs (h2ValueL u.fst x)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hb1 2)
    have s2 := (sq_abs (h2DerivL u.fst x)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hb2 2)
    have s3 := (sq_abs (h2ValueL u.snd x)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hb3 2)
    have s4 := (sq_abs (h2DerivL u.snd x)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hb4 2)
    nlinarith [sq_nonneg ‖u.fst‖, sq_nonneg ‖u.snd‖]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg jet1LInftyConst_pos.le (norm_nonneg u))).mp hsq
/-- Uniform `L^∞` Sobolev bound on the 1-jet `jet1 u` on `EnergySpace`. -/
theorem exists_jet1_linfty_const :
    ∃ C_inf > 0, ∀ u : EnergySpace, ∀ᵐ x ∂(volume : Measure ℝ), ‖jet1 u x‖ ≤ C_inf * ‖u‖ :=
  ⟨jet1LInftyConst, jet1LInftyConst_pos, jet1_ae_norm_le⟩
/-- Squared Euclidean norm of `jet1 u` is integrable on `ℝ`. -/
theorem integrable_norm_sq_jet1 (u : EnergySpace) :
    Integrable (fun x ↦ ‖jet1 u x‖ ^ 2) (volume : Measure ℝ) := by
  refine (integrable_sigmaDensity u).mono' ((aestronglyMeasurable_jet1 u).norm.pow 2)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_sq_jet1, sigmaDensity_def]
  nlinarith [sq_nonneg (h2SecondDerivL u.fst x), sq_nonneg (h2SecondDerivL u.snd x)]
/-- `L²` bound `∫ ‖jet1 u x‖² dx ≤ ‖u‖²`. -/
theorem integral_norm_sq_jet1_le (u : EnergySpace) : ∫ x, ‖jet1 u x‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [← integral_sigmaDensity_eq_norm_sq u]
  refine integral_mono (integrable_norm_sq_jet1 u) (integrable_sigmaDensity u) fun x ↦ ?_
  rw [norm_sq_jet1, sigmaDensity_def]
  nlinarith [sq_nonneg (h2SecondDerivL u.fst x), sq_nonneg (h2SecondDerivL u.snd x)]
private lemma memLp_norm_jet1 (u : EnergySpace) :
    MemLp (fun x ↦ ‖jet1 u x‖) 2 (volume : Measure ℝ) :=
  (memLp_two_iff_integrable_sq (aestronglyMeasurable_jet1 u).norm).mpr (integrable_norm_sq_jet1 u)
private lemma integrable_norm_jet1_mul (u v : EnergySpace) :
    Integrable (fun x ↦ ‖jet1 u x‖ * ‖jet1 v x‖) (volume : Measure ℝ) := by
  refine (L2.integrable_inner (𝕜 := ℝ) (μ := (volume : Measure ℝ))
    ((memLp_norm_jet1 u).toLp _) ((memLp_norm_jet1 v).toLp _)).congr ?_
  filter_upwards [(memLp_norm_jet1 u).coeFn_toLp, (memLp_norm_jet1 v).coeFn_toLp] with x hx hy
  simp only [RCLike.inner_apply, conj_trivial, hx, hy, mul_comm]
private lemma integral_norm_jet1_mul_le_sqrt (u v : EnergySpace) :
    ∫ x, ‖jet1 u x‖ * ‖jet1 v x‖ ≤ ‖u‖ * Real.sqrt (∫ x, ‖jet1 v x‖ ^ 2) := by
  let fu := (memLp_norm_jet1 u).toLp (fun x ↦ ‖jet1 u x‖)
  let fv := (memLp_norm_jet1 v).toLp (fun x ↦ ‖jet1 v x‖)
  have heq : ∫ x, ‖jet1 u x‖ * ‖jet1 v x‖ = ⟪fu, fv⟫_ℝ := by
    rw [L2.inner_def (𝕜 := ℝ)]; refine integral_congr_ae ?_
    filter_upwards [(memLp_norm_jet1 u).coeFn_toLp, (memLp_norm_jet1 v).coeFn_toLp] with x hx hy
    simp only [fu, fv, RCLike.inner_apply, conj_trivial, hx, hy, mul_comm]
  have hsq : ∀ w : EnergySpace, ‖(memLp_norm_jet1 w).toLp (fun x ↦ ‖jet1 w x‖)‖ ^ 2 =
      ∫ x, ‖jet1 w x‖ ^ 2 := fun w ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def (𝕜 := ℝ)]; refine integral_congr_ae ?_
    filter_upwards [(memLp_norm_jet1 w).coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx, sq]
  have hnu : ‖fu‖ ≤ ‖u‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hsq u).le.trans (integral_norm_sq_jet1_le u))
  have hnv : ‖fv‖ = Real.sqrt (∫ x, ‖jet1 v x‖ ^ 2) := by
    rw [← hsq v, Real.sqrt_sq (norm_nonneg _)]
  rw [heq, ← hnv]
  exact (real_inner_le_norm fu fv).trans (mul_le_mul_of_nonneg_right hnu (norm_nonneg fv))
private lemma integral_norm_jet1_mul_le (u v : EnergySpace) :
    ∫ x, ‖jet1 u x‖ * ‖jet1 v x‖ ≤ ‖u‖ * ‖v‖ :=
  (integral_norm_jet1_mul_le_sqrt u v).trans (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt (integral_norm_sq_jet1_le v)).trans_eq (Real.sqrt_sq (norm_nonneg v)))
    (norm_nonneg u))
private lemma integrable_of_jet1_rpow_bound {f : ℝ → ℝ} {u : EnergySpace} {q₁ q₂ M : ℝ}
    (hf : AEStronglyMeasurable f (volume : Measure ℝ)) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hM : 0 ≤ M)
    (hbd : ∀ᵐ x ∂(volume : Measure ℝ),
      |f x| ≤ M * (‖jet1 u x‖ ^ (q₁ + 2) + ‖jet1 u x‖ ^ (q₂ + 2))) :
    Integrable f (volume : Measure ℝ) := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
  set K₀ := M * ((jet1LInftyConst * ‖u‖) ^ q₁ + (jet1LInftyConst * ‖u‖) ^ q₂)
  refine ((integrable_norm_sq_jet1 u).const_mul K₀).mono' hf ?_
  filter_upwards [hbd, jet1_ae_norm_le u] with x hx hinf; rw [Real.norm_eq_abs]; refine hx.trans ?_
  rw [rpow_add_two_of_pos (norm_nonneg _) hq₁, rpow_add_two_of_pos (norm_nonneg _) hq₂]
  have hsum := add_le_add (Real.rpow_le_rpow (norm_nonneg _) hinf hq₁.le)
    (Real.rpow_le_rpow (norm_nonneg _) hinf hq₂.le)
  calc M * (‖jet1 u x‖ ^ q₁ * ‖jet1 u x‖ ^ 2 + ‖jet1 u x‖ ^ q₂ * ‖jet1 u x‖ ^ 2)
      = M * (‖jet1 u x‖ ^ q₁ + ‖jet1 u x‖ ^ q₂) * ‖jet1 u x‖ ^ 2 := by ring
    _ ≤ K₀ * ‖jet1 u x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hM) (sq_nonneg _)
section
variable {F : R4 → ℝ} {p q₁ q₂ C : ℝ}
  (hF : ContDiff ℝ 2 F) (hp : 0 < p)
  (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
  (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
  (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
include hF hp hFa hq₁ hq₁₂ hC hFb
private lemma fderiv_F_bound (w : R4) :
    ‖fderiv ℝ F w‖ ≤ C * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1)) := norm_fderiv_le_of_hessian_bound hF
    (fderiv_zero_eq_zero_of_assumptions hF hp hFa hq₁ hq₁₂ hC hFb) hq₁ hq₁₂ hC hFb w
private lemma fderiv_G_bound (w : R4) :
    ‖fderiv ℝ (radialDeriv F) w‖ ≤ 2 * C * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1)) :=
  norm_fderiv_radialDeriv_le_of_hessian_bound hF
    (fderiv_zero_eq_zero_of_assumptions hF hp hFa hq₁ hq₁₂ hC hFb) hq₁ hq₁₂ hC hFb w
/-- `x ↦ F (jet1 u x)` is integrable on `ℝ` for every `u ∈ EnergySpace`. -/
theorem integrable_F_jet1 (hF0 : F 0 = 0) (u : EnergySpace) :
    Integrable (fun x ↦ F (jet1 u x)) (volume : Measure ℝ) := integrable_of_jet1_rpow_bound
    (hF.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_jet1 u)) hq₁ hq₁₂ hC.le
    (Eventually.of_forall fun _ ↦ abs_F_le_of_hessian_bound hF hF0
      (fderiv_zero_eq_zero_of_assumptions hF hp hFa hq₁ hq₁₂ hC hFb) hq₁ hq₁₂ hC hFb _)
/-- `x ↦ G (jet1 u x)` is integrable on `ℝ` for every `u ∈ EnergySpace`. -/
theorem integrable_radialDeriv_jet1 (u : EnergySpace) :
    Integrable (fun x ↦ radialDeriv F (jet1 u x)) (volume : Measure ℝ) :=
  integrable_of_jet1_rpow_bound ((contDiff_one_radialDeriv hF).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_jet1 u)) hq₁ hq₁₂ hC.le
    (Eventually.of_forall fun _ ↦ abs_radialDeriv_le_of_hessian_bound hF
      (fderiv_zero_eq_zero_of_assumptions hF hp hFa hq₁ hq₁₂ hC hFb) hq₁ hq₁₂ hC hFb _)
/-- `x ↦ (jet1 u x) · ∇G (jet1 u x)` is integrable on `ℝ` for every `u ∈ EnergySpace`. -/
theorem integrable_radialDeriv_radialDeriv_jet1 (u : EnergySpace) :
    Integrable (fun x ↦ radialDeriv (radialDeriv F) (jet1 u x)) (volume : Measure ℝ) := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
  have hcont : Continuous (radialDeriv (radialDeriv F)) := by
    have heq : radialDeriv (radialDeriv F) = fun w ↦ fderiv ℝ (radialDeriv F) w w :=
      funext (radialDeriv_def _); rw [heq]
    exact ((contDiff_one_radialDeriv hF).continuous_fderiv one_ne_zero).clm_apply continuous_id
  refine integrable_of_jet1_rpow_bound (u := u) (M := 2 * C)
    (hcont.comp_aestronglyMeasurable (aestronglyMeasurable_jet1 u)) hq₁ hq₁₂ (by linarith)
    (Eventually.of_forall fun x ↦ ?_)
  rw [radialDeriv_def, ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right
    (fderiv_G_bound hF hp hFa hq₁ hq₁₂ hC hFb _) (norm_nonneg _)).trans_eq ?_)
  rw [rpow_add_one_shift (norm_nonneg _) hq₁, rpow_add_one_shift (norm_nonneg _) hq₂]; ring
/-- **Lemma 2.1 (iv)** (`α ≥ 1`): `α^{p + 2} N(u) ≤ N(α u)`. -/
theorem lemma_2_1_iv_ge {α : ℝ}
    (hα : 1 ≤ α) (u : EnergySpace) : α ^ (p + 2) * N F u ≤ N F (α • u) := by
  rw [N_def, N_def, ← integral_const_mul]
  refine integral_mono_ae ((integrable_radialDeriv_jet1 hF hp hFa hq₁ hq₁₂ hC hFb u).const_mul _)
    (integrable_radialDeriv_jet1 hF hp hFa hq₁ hq₁₂ hC hFb (α • u)) ?_
  filter_upwards [jet1_smul_ae α u] with x hx; rw [hx]; exact lemma_2_1_ii_G_ge hF hFa hα _
/-- **Lemma 2.1 (iv)** (`0 < α ≤ 1`): `N(α u) ≤ α^{p + 2} N(u)`. -/
theorem lemma_2_1_iv_le {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (u : EnergySpace) : N F (α • u) ≤ α ^ (p + 2) * N F u := by
  rw [N_def, N_def, ← integral_const_mul]
  refine integral_mono_ae (integrable_radialDeriv_jet1 hF hp hFa hq₁ hq₁₂ hC hFb (α • u))
    ((integrable_radialDeriv_jet1 hF hp hFa hq₁ hq₁₂ hC hFb u).const_mul _) ?_
  filter_upwards [jet1_smul_ae α u] with x hx; rw [hx]; exact lemma_2_1_ii_G_le hF hFa hα₀ hα₁ _
/-- **Lemma 2.1 (v)**: `(p + 2) K(u) ≤ N(u)`. -/
theorem lemma_2_1_v (hF0 : F 0 = 0) (u : EnergySpace) :
    (p + 2) * K F u ≤ N F u := by
  rw [K_def, N_def, ← integral_const_mul]
  exact integral_mono ((integrable_F_jet1 hF hp hFa hq₁ hq₁₂ hC hFb hF0 u).const_mul _)
    (integrable_radialDeriv_jet1 hF hp hFa hq₁ hq₁₂ hC hFb u)
    fun x ↦ lemma_2_1_i hF hF0 hp hFa (jet1 u x)
/-- Functional radial monotonicity of `α ↦ (1 / (p + 2)) N(α u) - K(α u)` on `[0, ∞)`. -/
theorem monotoneOn_div_N_sub_K (hF0 : F 0 = 0) (u : EnergySpace) :
    MonotoneOn (fun α : ℝ ↦ (1 / (p + 2)) * N F (α • u) - K F (α • u)) (Ici 0) := by
  intro α hα β hβ hαβ; dsimp only
  rw [N_def, N_def, K_def, K_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((integrable_radialDeriv_jet1 hF hp hFa hq₁ hq₁₂ hC hFb _).const_mul _)
      (integrable_F_jet1 hF hp hFa hq₁ hq₁₂ hC hFb hF0 _),
    ← integral_sub ((integrable_radialDeriv_jet1 hF hp hFa hq₁ hq₁₂ hC hFb _).const_mul _)
      (integrable_F_jet1 hF hp hFa hq₁ hq₁₂ hC hFb hF0 _)]
  refine integral_mono_ae
    (((integrable_radialDeriv_jet1 hF hp hFa hq₁ hq₁₂ hC hFb _).const_mul _).sub
      (integrable_F_jet1 hF hp hFa hq₁ hq₁₂ hC hFb hF0 _))
    (((integrable_radialDeriv_jet1 hF hp hFa hq₁ hq₁₂ hC hFb _).const_mul _).sub
      (integrable_F_jet1 hF hp hFa hq₁ hq₁₂ hC hFb hF0 _)) ?_
  filter_upwards [jet1_smul_ae α u, jet1_smul_ae β u] with x hxα hxβ
  rw [hxα, hxβ]; exact monotoneOn_div_radialDeriv_sub_F hF hp hFa (jet1 u x) hα hβ hαβ
end
/-! ### Unified `C¹` Potential Framework and Fréchet Derivatives of `K`, `N`, `J_ω`, `P_ω` -/
private lemma exists_fderiv_dist_le_mul_norm_add {H : R4 → ℝ} {q₁ q₂ M₀ : ℝ}
    (hH : ContDiff ℝ 1 H) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hM₀ : 0 < M₀)
    (hH' : ∀ w : R4, ‖fderiv ℝ H w‖ ≤ M₀ * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1)))
    {R ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ y z : R4, ‖y‖ ≤ R → ‖z‖ ≤ R → ‖y - z‖ ≤ ρ →
      ‖fderiv ℝ H y - fderiv ℝ H z‖ ≤ ε * (‖y‖ + ‖z‖) := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂; set δ := min 1 ((ε / (4 * M₀)) ^ (1 / q₁))
  have hδpos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hδpow : M₀ * (δ ^ q₁ + δ ^ q₂) ≤ ε / 2 := by
    have h1 : δ ^ q₁ ≤ ε / (4 * M₀) :=
      (Real.rpow_le_rpow hδpos.le (min_le_right _ _) hq₁.le).trans_eq
        (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq₁.ne', Real.rpow_one])
    have h2 : δ ^ q₂ ≤ δ ^ q₁ :=
      Real.rpow_le_rpow_of_exponent_ge' hδpos.le (min_le_left _ _) hq₁.le hq₁₂
    calc M₀ * (δ ^ q₁ + δ ^ q₂) ≤ M₀ * (2 * (ε / (4 * M₀))) :=
          mul_le_mul_of_nonneg_left (by linarith) hM₀.le
      _ = ε / 2 := by field_simp [hM₀.ne']; ring
  obtain ⟨ρ, hρpos, hρ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : R4) R).uniformContinuousOn_of_continuous
      (hH.continuous_fderiv one_ne_zero).continuousOn) (ε * δ) (mul_pos hε hδpos)
  refine ⟨ρ / 2, half_pos hρpos, fun y z hy hz hyz ↦ ?_⟩
  by_cases hsum : ‖y‖ + ‖z‖ ≤ δ
  · have hbd : ∀ w : R4, ‖w‖ ≤ δ → ‖fderiv ℝ H w‖ ≤ (ε / 2) * ‖w‖ := fun w hw ↦ by
      refine (hH' w).trans ?_
      rw [rpow_add_one_of_pos (norm_nonneg w) hq₁, rpow_add_one_of_pos (norm_nonneg w) hq₂]
      calc M₀ * (‖w‖ ^ q₁ * ‖w‖ + ‖w‖ ^ q₂ * ‖w‖) = M₀ * (‖w‖ ^ q₁ + ‖w‖ ^ q₂) * ‖w‖ := by ring
        _ ≤ M₀ * (δ ^ q₁ + δ ^ q₂) * ‖w‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_rpow (norm_nonneg w) hw hq₁.le)
              (Real.rpow_le_rpow (norm_nonneg w) hw hq₂.le)) hM₀.le) (norm_nonneg w)
        _ ≤ (ε / 2) * ‖w‖ := mul_le_mul_of_nonneg_right hδpow (norm_nonneg w)
    calc ‖fderiv ℝ H y - fderiv ℝ H z‖ ≤ ‖fderiv ℝ H y‖ + ‖fderiv ℝ H z‖ := norm_sub_le _ _
      _ ≤ (ε / 2) * ‖y‖ + (ε / 2) * ‖z‖ :=
          add_le_add (hbd y (by linarith [norm_nonneg z])) (hbd z (by linarith [norm_nonneg y]))
      _ ≤ ε * (‖y‖ + ‖z‖) := by nlinarith [norm_nonneg y, norm_nonneg z]
  · have hsum' : δ < ‖y‖ + ‖z‖ := not_le.mp hsum
    have hlt := hρ y (by rwa [Metric.mem_closedBall, dist_zero_right])
      z (by rwa [Metric.mem_closedBall, dist_zero_right]) (by rw [dist_eq_norm]; linarith)
    rw [dist_eq_norm] at hlt; exact hlt.le.trans (mul_le_mul_of_nonneg_left hsum'.le hε.le)
private lemma norm_fderiv_H_jet1_ae_le {H : R4 → ℝ} {q₁ q₂ M₀ : ℝ}
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hM₀ : 0 < M₀)
    (hH' : ∀ w : R4, ‖fderiv ℝ H w‖ ≤ M₀ * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1))) (u h : EnergySpace) :
    ∀ᵐ x ∂(volume : Measure ℝ), ‖fderiv ℝ H (jet1 u x) (jet1 h x)‖ ≤
      M₀ * ((jet1LInftyConst * ‖u‖) ^ q₁ + (jet1LInftyConst * ‖u‖) ^ q₂) *
        (‖jet1 u x‖ * ‖jet1 h x‖) := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
  filter_upwards [jet1_ae_norm_le u] with x hinf
  calc ‖fderiv ℝ H (jet1 u x) (jet1 h x)‖
      ≤ M₀ * (‖jet1 u x‖ ^ (q₁ + 1) + ‖jet1 u x‖ ^ (q₂ + 1)) * ‖jet1 h x‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hH' _) (norm_nonneg _))
    _ = M₀ * (‖jet1 u x‖ ^ q₁ + ‖jet1 u x‖ ^ q₂) * (‖jet1 u x‖ * ‖jet1 h x‖) := by
        rw [rpow_add_one_of_pos (norm_nonneg _) hq₁, rpow_add_one_of_pos (norm_nonneg _) hq₂]; ring
    _ ≤ M₀ * ((jet1LInftyConst * ‖u‖) ^ q₁ + (jet1LInftyConst * ‖u‖) ^ q₂) *
          (‖jet1 u x‖ * ‖jet1 h x‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
          (Real.rpow_le_rpow (norm_nonneg _) hinf hq₁.le)
          (Real.rpow_le_rpow (norm_nonneg _) hinf hq₂.le)) hM₀.le)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
private lemma integrable_fderiv_H_jet1 {H : R4 → ℝ} {q₁ q₂ M₀ : ℝ}
    (hH : ContDiff ℝ 1 H) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hM₀ : 0 < M₀)
    (hH' : ∀ w : R4, ‖fderiv ℝ H w‖ ≤ M₀ * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1))) (u h : EnergySpace) :
    Integrable (fun x ↦ fderiv ℝ H (jet1 u x) (jet1 h x)) (volume : Measure ℝ) :=
  ((integrable_norm_jet1_mul u h).const_mul _).mono'
    (Continuous.comp_aestronglyMeasurable (g := fun p : (R4 →L[ℝ] ℝ) × R4 ↦ p.1 p.2)
      (continuous_fst.clm_apply continuous_snd)
      (((hH.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable
        (aestronglyMeasurable_jet1 u)).prodMk (aestronglyMeasurable_jet1 h)))
    (norm_fderiv_H_jet1_ae_le hq₁ hq₁₂ hM₀ hH' u h)
private def potentialDerivCLM {H : R4 → ℝ} {q₁ q₂ M₀ : ℝ}
    (hH : ContDiff ℝ 1 H) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hM₀ : 0 < M₀)
    (hH' : ∀ w : R4, ‖fderiv ℝ H w‖ ≤ M₀ * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1)))
    (u : EnergySpace) : EnergySpace →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ x, fderiv ℝ H (jet1 u x) (jet1 h x), map_add' := fun h₁ h₂ ↦ by
        rw [← integral_add (integrable_fderiv_H_jet1 hH hq₁ hq₁₂ hM₀ hH' u h₁)
          (integrable_fderiv_H_jet1 hH hq₁ hq₁₂ hM₀ hH' u h₂)]; exact integral_congr_ae
          ((jet1_add_ae h₁ h₂).mono fun x hx ↦ by dsimp only; rw [hx, map_add])
      map_smul' := fun t h ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae
          ((jet1_smul_ae t h).mono fun x hx ↦ by dsimp only; rw [hx, map_smul, smul_eq_mul]) }
    (M₀ * ((jet1LInftyConst * ‖u‖) ^ q₁ + (jet1LInftyConst * ‖u‖) ^ q₂) * ‖u‖) fun h ↦ by
      set K₀ := M₀ * ((jet1LInftyConst * ‖u‖) ^ q₁ + (jet1LInftyConst * ‖u‖) ^ q₂)
      have hK0 : 0 ≤ K₀ := mul_nonneg hM₀.le (add_nonneg
        (Real.rpow_nonneg (mul_nonneg jet1LInftyConst_pos.le (norm_nonneg u)) _)
        (Real.rpow_nonneg (mul_nonneg jet1LInftyConst_pos.le (norm_nonneg u)) _))
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
        (integrable_fderiv_H_jet1 hH hq₁ hq₁₂ hM₀ hH' u h).norm
        ((integrable_norm_jet1_mul u h).const_mul K₀)
        (norm_fderiv_H_jet1_ae_le hq₁ hq₁₂ hM₀ hH' u h)).trans ?_); rw [integral_const_mul]
      calc K₀ * ∫ x, ‖jet1 u x‖ * ‖jet1 h x‖
          ≤ K₀ * (‖u‖ * ‖h‖) := mul_le_mul_of_nonneg_left (integral_norm_jet1_mul_le u h) hK0
        _ = K₀ * ‖u‖ * ‖h‖ := by ring
private lemma potentialDerivCLM_apply {H : R4 → ℝ} {q₁ q₂ M₀ : ℝ}
    (hH : ContDiff ℝ 1 H) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hM₀ : 0 < M₀)
    (hH' : ∀ w : R4, ‖fderiv ℝ H w‖ ≤ M₀ * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1))) (u h : EnergySpace) :
    potentialDerivCLM hH hq₁ hq₁₂ hM₀ hH' u h = ∫ x, fderiv ℝ H (jet1 u x) (jet1 h x) := rfl
private lemma integrable_H_jet1 {H : R4 → ℝ} {q₁ q₂ M₀ : ℝ}
    (hH : ContDiff ℝ 1 H) (hH0 : H 0 = 0) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hM₀ : 0 < M₀)
    (hH' : ∀ w : R4, ‖fderiv ℝ H w‖ ≤ M₀ * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1))) (u : EnergySpace) :
    Integrable (fun x ↦ H (jet1 u x)) (volume : Measure ℝ) := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
  refine integrable_of_jet1_rpow_bound (u := u) (M := M₀)
    (hH.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_jet1 u)) hq₁ hq₁₂ hM₀.le
    (Eventually.of_forall fun x ↦ ?_)
  have hmvt := (convex_closedBall (0 : R4) ‖jet1 u x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ hH.differentiable one_ne_zero y)
    (fun y hy ↦ (hH' y).trans (mul_le_mul_of_nonneg_left (add_le_add
      (Real.rpow_le_rpow (norm_nonneg y) (by simpa [Metric.mem_closedBall] using hy) (by linarith))
      (Real.rpow_le_rpow (norm_nonneg y) (by simpa [Metric.mem_closedBall] using hy) (by linarith)))
      hM₀.le)) (Metric.mem_closedBall_self (norm_nonneg _))
    (show jet1 u x ∈ Metric.closedBall (0 : R4) ‖jet1 u x‖ by simp [Metric.mem_closedBall])
  rw [hH0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt; refine hmvt.trans_eq ?_
  rw [rpow_add_one_shift (norm_nonneg _) hq₁, rpow_add_one_shift (norm_nonneg _) hq₂]; ring
private lemma hasFDerivAt_potential {H : R4 → ℝ} {q₁ q₂ M₀ : ℝ}
    (hH : ContDiff ℝ 1 H) (hH0 : H 0 = 0) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hM₀ : 0 < M₀)
    (hH' : ∀ w : R4, ‖fderiv ℝ H w‖ ≤ M₀ * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1))) (u : EnergySpace) :
    HasFDerivAt (fun v : EnergySpace ↦ ∫ x, H (jet1 v x))
      (potentialDerivCLM hH hq₁ hq₁₂ hM₀ hH' u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  set R := jet1LInftyConst * (‖u‖ + 1)
  set ε := c / (2 * ‖u‖ + 1); have hε : 0 < ε := div_pos hc (by positivity)
  obtain ⟨ρ, hρpos, hρ⟩ := exists_fderiv_dist_le_mul_norm_add hH hq₁ hq₁₂ hM₀ hH' (R := R) hε
  filter_upwards [Metric.ball_mem_nhds (0 : EnergySpace)
    (lt_min zero_lt_one (div_pos hρpos jet1LInftyConst_pos))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hh (min_le_left _ _))
  have hhρ : jet1LInftyConst * ‖h‖ ≤ ρ := by
    linarith [(lt_div_iff₀ jet1LInftyConst_pos).mp (lt_of_lt_of_le hh (min_le_right _ _))]
  have hint1 := integrable_H_jet1 hH hH0 hq₁ hq₁₂ hM₀ hH' (u + h)
  have hint2 := integrable_H_jet1 hH hH0 hq₁ hq₁₂ hM₀ hH' u
  have hint12 : Integrable (fun x ↦ H (jet1 (u + h) x) - H (jet1 u x)) volume := hint1.sub hint2
  have hint3 := integrable_fderiv_H_jet1 hH hq₁ hq₁₂ hM₀ hH' u h
  have hdiff_eq : (∫ x, H (jet1 (u + h) x)) - (∫ x, H (jet1 u x)) -
      potentialDerivCLM hH hq₁ hq₁₂ hM₀ hH' u h =
      ∫ x, (H (jet1 (u + h) x) - H (jet1 u x) - fderiv ℝ H (jet1 u x) (jet1 h x)) := by
    rw [potentialDerivCLM_apply, ← integral_sub hint1 hint2, ← integral_sub hint12 hint3]
  rw [hdiff_eq]; refine (norm_integral_le_integral_norm _).trans ?_
  have hint_dom := (((integrable_norm_jet1_mul u h).const_mul 2).add
    (integrable_norm_sq_jet1 h)).const_mul ε
  have hle : ∫ x, ‖H (jet1 (u + h) x) - H (jet1 u x) - fderiv ℝ H (jet1 u x) (jet1 h x)‖ ≤
      ∫ x, ε * (2 * (‖jet1 u x‖ * ‖jet1 h x‖) + ‖jet1 h x‖ ^ 2) := by
    refine integral_mono_ae (hint12.sub hint3).norm hint_dom ?_
    filter_upwards [jet1_add_ae u h, jet1_ae_norm_le u, jet1_ae_norm_le h] with x hadd hu_inf hh_inf
    rw [hadd]
    have hseg : ∀ y ∈ segment ℝ (jet1 u x) (jet1 u x + jet1 h x),
        ‖fderiv ℝ H y - fderiv ℝ H (jet1 u x)‖ ≤ ε * (2 * ‖jet1 u x‖ + ‖jet1 h x‖) := by
      intro y hy; rw [segment_eq_image] at hy; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hy; dsimp only
      have hy_eq : (1 - t) • jet1 u x + t • (jet1 u x + jet1 h x) = jet1 u x + t • jet1 h x := by
        module
      rw [hy_eq]
      have hy_sub : ‖jet1 u x + t • jet1 h x - jet1 u x‖ ≤ ‖jet1 h x‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
        exact mul_le_of_le_one_left (norm_nonneg _) ht1
      have hy_norm : ‖jet1 u x + t • jet1 h x‖ ≤ ‖jet1 u x‖ + ‖jet1 h x‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg ht0]
        exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) ht1)
      have h1 : ‖jet1 u x + t • jet1 h x‖ ≤ R := hy_norm.trans
        ((add_le_add hu_inf hh_inf).trans (by simp only [R]; nlinarith [jet1LInftyConst_pos]))
      have h2 : ‖jet1 u x‖ ≤ R := hu_inf.trans (by simp only [R]; nlinarith [jet1LInftyConst_pos])
      refine (hρ _ _ h1 h2 (hy_sub.trans (hh_inf.trans hhρ))).trans
        (mul_le_mul_of_nonneg_left (by linarith [hy_norm]) hε.le)
    have hmvt :=
      (convex_segment (jet1 u x) (jet1 u x + jet1 h x)).norm_image_sub_le_of_norm_fderiv_le'
        (fun y _ ↦ hH.differentiable one_ne_zero y) hseg (left_mem_segment _ _ _)
        (right_mem_segment _ _ _)
    rw [add_sub_cancel_left] at hmvt; exact hmvt.trans_eq (by ring)
  refine hle.trans ?_
  rw [integral_const_mul, integral_add ((integrable_norm_jet1_mul u h).const_mul 2)
    (integrable_norm_sq_jet1 h), integral_const_mul]
  have h1 := integral_norm_jet1_mul_le u h; have h2 := integral_norm_sq_jet1_le h
  have hinner : 2 * (∫ x, ‖jet1 u x‖ * ‖jet1 h x‖) + ∫ x, ‖jet1 h x‖ ^ 2 ≤ (2 * ‖u‖ + 1) * ‖h‖ := by
    nlinarith [norm_nonneg h, norm_nonneg u]
  calc ε * ((2 * ∫ x, ‖jet1 u x‖ * ‖jet1 h x‖) + ∫ x, ‖jet1 h x‖ ^ 2)
      ≤ ε * ((2 * ‖u‖ + 1) * ‖h‖) := mul_le_mul_of_nonneg_left hinner hε.le
    _ = c * ‖h‖ := by simp only [ε]; field_simp [show (2 * ‖u‖ + 1 : ℝ) ≠ 0 by positivity]
private lemma continuous_potentialDerivCLM {H : R4 → ℝ} {q₁ q₂ M₀ : ℝ}
    (hH : ContDiff ℝ 1 H) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hM₀ : 0 < M₀)
    (hH' : ∀ w : R4, ‖fderiv ℝ H w‖ ≤ M₀ * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1))) :
    Continuous (potentialDerivCLM hH hq₁ hq₁₂ hM₀ hH') := by
  rw [Metric.continuous_iff]; intro u ε hε; set R := jet1LInftyConst * (‖u‖ + 1)
  set η := (ε / 2) / (2 * ‖u‖ + 1); have hη : 0 < η := div_pos (half_pos hε) (by positivity)
  obtain ⟨ρ, hρpos, hρ⟩ := exists_fderiv_dist_le_mul_norm_add hH hq₁ hq₁₂ hM₀ hH' (R := R) hη
  refine ⟨min 1 (ρ / jet1LInftyConst), lt_min zero_lt_one (div_pos hρpos jet1LInftyConst_pos), ?_⟩
  intro v hv; rw [dist_eq_norm] at hv ⊢
  have hv1 : ‖v - u‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hv (min_le_left _ _))
  have hvρ : jet1LInftyConst * ‖v - u‖ ≤ ρ := by
    linarith [(lt_div_iff₀ jet1LInftyConst_pos).mp (lt_of_lt_of_le hv (min_le_right _ _))]
  have hvn : ‖v‖ ≤ ‖u‖ + 1 := by
    have := norm_sub_le (v - u) (-u); simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
    linarith
  have hop : ‖potentialDerivCLM hH hq₁ hq₁₂ hM₀ hH' v - potentialDerivCLM hH hq₁ hq₁₂ hM₀ hH' u‖ ≤
      ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun h ↦ ?_
    rw [sub_apply, potentialDerivCLM_apply, potentialDerivCLM_apply,
      ← integral_sub (integrable_fderiv_H_jet1 hH hq₁ hq₁₂ hM₀ hH' v h)
        (integrable_fderiv_H_jet1 hH hq₁ hq₁₂ hM₀ hH' u h)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint_dom := ((integrable_norm_jet1_mul v h).add (integrable_norm_jet1_mul u h)).const_mul η
    have hle : ∫ x, ‖fderiv ℝ H (jet1 v x) (jet1 h x) - fderiv ℝ H (jet1 u x) (jet1 h x)‖ ≤
        ∫ x, η * (‖jet1 v x‖ * ‖jet1 h x‖ + ‖jet1 u x‖ * ‖jet1 h x‖) := by
      refine integral_mono_ae ((integrable_fderiv_H_jet1 hH hq₁ hq₁₂ hM₀ hH' v h).sub
        (integrable_fderiv_H_jet1 hH hq₁ hq₁₂ hM₀ hH' u h)).norm hint_dom ?_
      filter_upwards [jet1_ae_norm_le v, jet1_ae_norm_le u, jet1_ae_norm_le (v - u),
        jet1_sub_ae v u] with x hv_inf hu_inf hvu_inf hsub
      have h1 : ‖jet1 v x‖ ≤ R := hv_inf.trans (by simp only [R]; nlinarith [jet1LInftyConst_pos])
      have h2 : ‖jet1 u x‖ ≤ R := hu_inf.trans (by simp only [R]; nlinarith [jet1LInftyConst_pos])
      have h3 : ‖jet1 v x - jet1 u x‖ ≤ ρ := by rw [← hsub]; exact hvu_inf.trans hvρ
      have hdiff := hρ (jet1 v x) (jet1 u x) h1 h2 h3
      have hsub' : fderiv ℝ H (jet1 v x) (jet1 h x) - fderiv ℝ H (jet1 u x) (jet1 h x) =
          (fderiv ℝ H (jet1 v x) - fderiv ℝ H (jet1 u x)) (jet1 h x) := rfl
      rw [hsub']; exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)).trans_eq (by ring))
    refine hle.trans ?_
    rw [integral_const_mul,
      integral_add (integrable_norm_jet1_mul v h) (integrable_norm_jet1_mul u h)]
    have hsum : (∫ x, ‖jet1 v x‖ * ‖jet1 h x‖) + ∫ x, ‖jet1 u x‖ * ‖jet1 h x‖ ≤
        (2 * ‖u‖ + 1) * ‖h‖ := by
      nlinarith [integral_norm_jet1_mul_le v h, integral_norm_jet1_mul_le u h, norm_nonneg h]
    calc η * ((∫ x, ‖jet1 v x‖ * ‖jet1 h x‖) + ∫ x, ‖jet1 u x‖ * ‖jet1 h x‖)
        ≤ η * ((2 * ‖u‖ + 1) * ‖h‖) := mul_le_mul_of_nonneg_left hsum hη.le
      _ = ε / 2 * ‖h‖ := by simp only [η]; field_simp [show (2 * ‖u‖ + 1 : ℝ) ≠ 0 by positivity]
  linarith
private lemma abs_potential_sub_le {H : R4 → ℝ} {q₁ q₂ M₀ M : ℝ}
    (hH : ContDiff ℝ 1 H) (hH0 : H 0 = 0) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hM₀ : 0 < M₀)
    (hH' : ∀ w : R4, ‖fderiv ℝ H w‖ ≤ M₀ * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1)))
    (hM : 0 ≤ M) {u v : EnergySpace} (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    |(∫ x, H (jet1 u x)) - ∫ x, H (jet1 v x)| ≤
      M₀ * ((jet1LInftyConst * M) ^ q₁ + (jet1LInftyConst * M) ^ q₂) * (2 * M) *
        Real.sqrt (∫ x, ‖jet1 (u - v) x‖ ^ 2) := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
  set R := jet1LInftyConst * M; have hR : 0 ≤ R := mul_nonneg jet1LInftyConst_pos.le hM
  set L := M₀ * (R ^ q₁ + R ^ q₂)
  have hL : 0 ≤ L := mul_nonneg hM₀.le (add_nonneg (Real.rpow_nonneg hR _) (Real.rpow_nonneg hR _))
  rw [← integral_sub (integrable_H_jet1 hH hH0 hq₁ hq₁₂ hM₀ hH' u)
    (integrable_H_jet1 hH hH0 hq₁ hq₁₂ hM₀ hH' v), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint_dom := ((integrable_norm_jet1_mul u (u - v)).add
    (integrable_norm_jet1_mul v (u - v))).const_mul L
  have hle : ∫ x, ‖H (jet1 u x) - H (jet1 v x)‖ ≤
      ∫ x, L * (‖jet1 u x‖ * ‖jet1 (u - v) x‖ + ‖jet1 v x‖ * ‖jet1 (u - v) x‖) := by
    refine integral_mono_ae ((integrable_H_jet1 hH hH0 hq₁ hq₁₂ hM₀ hH' u).sub
      (integrable_H_jet1 hH hH0 hq₁ hq₁₂ hM₀ hH' v)).norm hint_dom ?_
    filter_upwards [jet1_ae_norm_le u, jet1_ae_norm_le v, jet1_sub_ae u v] with x hu_inf hv_inf hsub
    set r := max ‖jet1 u x‖ ‖jet1 v x‖
    have hrR : r ≤ R := max_le (hu_inf.trans (mul_le_mul_of_nonneg_left hu jet1LInftyConst_pos.le))
      (hv_inf.trans (mul_le_mul_of_nonneg_left hv jet1LInftyConst_pos.le))
    have hbd : ∀ y ∈ Metric.closedBall (0 : R4) r,
        ‖fderiv ℝ H y‖ ≤ L * (‖jet1 u x‖ + ‖jet1 v x‖) := fun y hy ↦ by
      have hyr : ‖y‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
      have hyR : ‖y‖ ≤ R := hyr.trans hrR
      have hysum : ‖y‖ ≤ ‖jet1 u x‖ + ‖jet1 v x‖ := hyr.trans (max_le
        (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
      refine (hH' y).trans ?_
      rw [rpow_add_one_of_pos (norm_nonneg y) hq₁, rpow_add_one_of_pos (norm_nonneg y) hq₂]
      calc M₀ * (‖y‖ ^ q₁ * ‖y‖ + ‖y‖ ^ q₂ * ‖y‖) = M₀ * (‖y‖ ^ q₁ + ‖y‖ ^ q₂) * ‖y‖ := by ring
        _ ≤ L * (‖jet1 u x‖ + ‖jet1 v x‖) := mul_le_mul (mul_le_mul_of_nonneg_left
            (add_le_add (Real.rpow_le_rpow (norm_nonneg y) hyR hq₁.le)
              (Real.rpow_le_rpow (norm_nonneg y) hyR hq₂.le)) hM₀.le) hysum (norm_nonneg y) hL
    have hmvt := (convex_closedBall (0 : R4) r).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hH.differentiable one_ne_zero y) hbd
      (show jet1 v x ∈ Metric.closedBall (0 : R4) r by
        simpa only [Metric.mem_closedBall, dist_zero_right] using le_max_right _ _)
      (show jet1 u x ∈ Metric.closedBall (0 : R4) r by
        simpa only [Metric.mem_closedBall, dist_zero_right] using le_max_left _ _)
    rw [← hsub] at hmvt; exact hmvt.trans_eq (by ring)
  refine hle.trans ?_
  rw [integral_const_mul, integral_add (integrable_norm_jet1_mul u (u - v))
    (integrable_norm_jet1_mul v (u - v))]
  have hsum : (∫ x, ‖jet1 u x‖ * ‖jet1 (u - v) x‖) + ∫ x, ‖jet1 v x‖ * ‖jet1 (u - v) x‖ ≤
      (2 * M) * Real.sqrt (∫ x, ‖jet1 (u - v) x‖ ^ 2) := by
    nlinarith [integral_norm_jet1_mul_le_sqrt u (u - v), integral_norm_jet1_mul_le_sqrt v (u - v),
      Real.sqrt_nonneg (∫ x, ‖jet1 (u - v) x‖ ^ 2)]
  calc L * ((∫ x, ‖jet1 u x‖ * ‖jet1 (u - v) x‖) + ∫ x, ‖jet1 v x‖ * ‖jet1 (u - v) x‖)
      ≤ L * ((2 * M) * Real.sqrt (∫ x, ‖jet1 (u - v) x‖ ^ 2)) := mul_le_mul_of_nonneg_left hsum hL
    _ = L * (2 * M) * Real.sqrt (∫ x, ‖jet1 (u - v) x‖ ^ 2) := by ring
private lemma radial_lip_of_potential {H : R4 → ℝ} {q₁ q₂ M₀ : ℝ}
    (hH : ContDiff ℝ 1 H) (hH0 : H 0 = 0) (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hM₀ : 0 < M₀)
    (hH' : ∀ w : R4, ‖fderiv ℝ H w‖ ≤ M₀ * (‖w‖ ^ (q₁ + 1) + ‖w‖ ^ (q₂ + 1))) (M : ℝ) :
    ∃ C_M > 0, ∀ u : EnergySpace, ‖u‖ ≤ M → ∀ α : ℝ, 1 ≤ α → α ≤ 2 →
      |(∫ x, H (jet1 (α • u) x)) - ∫ x, H (jet1 u x)| ≤ C_M * |α - 1| := by
  set M' := max M 0; have hM' : 0 ≤ M' := le_max_right _ _
  set K₁ := M₀ * ((jet1LInftyConst * (2 * M')) ^ q₁ + (jet1LInftyConst * (2 * M')) ^ q₂) *
    (2 * (2 * M')); have hK₁ : 0 ≤ K₁ := mul_nonneg (mul_nonneg hM₀.le (add_nonneg
    (Real.rpow_nonneg (mul_nonneg jet1LInftyConst_pos.le (by linarith)) _)
    (Real.rpow_nonneg (mul_nonneg jet1LInftyConst_pos.le (by linarith)) _))) (by linarith)
  refine ⟨K₁ * M' + 1, by nlinarith, fun u hu α hα1 hα2 ↦ ?_⟩
  have huM' : ‖u‖ ≤ M' := hu.trans (le_max_left _ _); have hαu : ‖α • u‖ ≤ 2 * M' := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith [norm_nonneg u]
  have h1 := abs_potential_sub_le hH hH0 hq₁ hq₁₂ hM₀ hH' (by linarith : 0 ≤ 2 * M')
    hαu (by linarith : ‖u‖ ≤ 2 * M')
  have hsqrt : Real.sqrt (∫ x, ‖jet1 (α • u - u) x‖ ^ 2) ≤ M' * |α - 1| := by
    rw [show α • u - u = (α - 1) • u by rw [sub_smul, one_smul]]
    refine (Real.sqrt_le_sqrt (integral_norm_sq_jet1_le ((α - 1) • u))).trans ?_
    rw [Real.sqrt_sq (norm_nonneg _), norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right huM' (abs_nonneg _)
  calc |(∫ x, H (jet1 (α • u) x)) - ∫ x, H (jet1 u x)|
      ≤ K₁ * Real.sqrt (∫ x, ‖jet1 (α • u - u) x‖ ^ 2) := h1
    _ ≤ K₁ * (M' * |α - 1|) := mul_le_mul_of_nonneg_left hsqrt hK₁
    _ ≤ (K₁ * M' + 1) * |α - 1| := by nlinarith [abs_nonneg (α - 1)]
section
variable {F : R4 → ℝ} {p q₁ q₂ C : ℝ}
  (hF : ContDiff ℝ 2 F) (hp : 0 < p)
  (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
  (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
  (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
include hF hp hFa hq₁ hq₁₂ hC hFb
/-- Continuous linear map realizing the Fréchet derivative `K'(u)` on `EnergySpace`. -/
def KDerivCLM (u : EnergySpace) : EnergySpace →L[ℝ] ℝ :=
  potentialDerivCLM (hF.of_le (by norm_num)) hq₁ hq₁₂ hC
    (fderiv_F_bound hF hp hFa hq₁ hq₁₂ hC hFb) u
/-- Fréchet differentiability of `K F` on `EnergySpace`. -/
theorem hasFDerivAt_K (hF0 : F 0 = 0)
    (u : EnergySpace) : HasFDerivAt (K F) (KDerivCLM hF hp hFa hq₁ hq₁₂ hC hFb u) u := by
  have heq : K F = fun v ↦ ∫ x, F (jet1 v x) := funext (K_def F)
  rw [heq]; exact hasFDerivAt_potential (hF.of_le (by norm_num)) hF0 hq₁ hq₁₂ hC
    (fderiv_F_bound hF hp hFa hq₁ hq₁₂ hC hFb) u
/-- Evaluation of `fderiv ℝ (K F) u h`. -/
theorem fderiv_K_apply (hF0 : F 0 = 0)
    (u h : EnergySpace) : fderiv ℝ (K F) u h = ∫ x, fderiv ℝ F (jet1 u x) (jet1 h x) := by
  rw [(hasFDerivAt_K hF hp hFa hq₁ hq₁₂ hC hFb hF0 u).fderiv, KDerivCLM, potentialDerivCLM_apply]
/-- Self-evaluation `⟨K'(u), u⟩ = N(u)`. -/
theorem fderiv_K_apply_self (hF0 : F 0 = 0) (u : EnergySpace) : fderiv ℝ (K F) u u = N F u := by
  rw [fderiv_K_apply hF hp hFa hq₁ hq₁₂ hC hFb hF0 u u, N_def]; simp_rw [radialDeriv_def]
/-- Continuity of `fderiv ℝ (K F)` on `EnergySpace`. -/
theorem continuous_fderiv_K (hF0 : F 0 = 0) : Continuous (fderiv ℝ (K F)) := by
  have heq : fderiv ℝ (K F) = KDerivCLM hF hp hFa hq₁ hq₁₂ hC hFb :=
    funext fun u ↦ (hasFDerivAt_K hF hp hFa hq₁ hq₁₂ hC hFb hF0 u).fderiv
  rw [heq]; exact continuous_potentialDerivCLM (hF.of_le (by norm_num)) hq₁ hq₁₂ hC
    (fderiv_F_bound hF hp hFa hq₁ hq₁₂ hC hFb)
/-- `K F` is `C¹` on `EnergySpace`. -/
theorem contDiff_one_K (hF0 : F 0 = 0) : ContDiff ℝ 1 (K F) := contDiff_one_iff_fderiv.mpr
    ⟨fun u ↦ (hasFDerivAt_K hF hp hFa hq₁ hq₁₂ hC hFb hF0 u).differentiableAt,
      continuous_fderiv_K hF hp hFa hq₁ hq₁₂ hC hFb hF0⟩
/-- Continuous linear map realizing the Fréchet derivative `N'(u)` on `EnergySpace`. -/
def NDerivCLM (u : EnergySpace) : EnergySpace →L[ℝ] ℝ :=
  potentialDerivCLM (contDiff_one_radialDeriv hF) hq₁ hq₁₂ (by linarith : 0 < 2 * C)
    (fderiv_G_bound hF hp hFa hq₁ hq₁₂ hC hFb) u
/-- Fréchet differentiability of `N F` on `EnergySpace`. -/
theorem hasFDerivAt_N
    (u : EnergySpace) : HasFDerivAt (N F) (NDerivCLM hF hp hFa hq₁ hq₁₂ hC hFb u) u := by
  have heq : N F = fun v ↦ ∫ x, radialDeriv F (jet1 v x) := funext (N_def F)
  rw [heq]; exact hasFDerivAt_potential (contDiff_one_radialDeriv hF) (radialDeriv_zero F) hq₁ hq₁₂
    (by linarith : 0 < 2 * C) (fderiv_G_bound hF hp hFa hq₁ hq₁₂ hC hFb) u
/-- Evaluation of `fderiv ℝ (N F) u h`. -/
theorem fderiv_N_apply (u h : EnergySpace) :
    fderiv ℝ (N F) u h = ∫ x, fderiv ℝ (radialDeriv F) (jet1 u x) (jet1 h x) := by
  rw [(hasFDerivAt_N hF hp hFa hq₁ hq₁₂ hC hFb u).fderiv, NDerivCLM, potentialDerivCLM_apply]
/-- Self-evaluation `⟨N'(u), u⟩ = ∫ (jet1 u) · ∇G(jet1 u) dx`. -/
theorem fderiv_N_apply_self
    (u : EnergySpace) : fderiv ℝ (N F) u u = ∫ x, radialDeriv (radialDeriv F) (jet1 u x) := by
  rw [fderiv_N_apply hF hp hFa hq₁ hq₁₂ hC hFb u u]; simp_rw [radialDeriv_def]
/-- Continuity of `fderiv ℝ (N F)` on `EnergySpace`. -/
theorem continuous_fderiv_N : Continuous (fderiv ℝ (N F)) := by
  have heq : fderiv ℝ (N F) = NDerivCLM hF hp hFa hq₁ hq₁₂ hC hFb :=
    funext fun u ↦ (hasFDerivAt_N hF hp hFa hq₁ hq₁₂ hC hFb u).fderiv
  rw [heq]; exact continuous_potentialDerivCLM (contDiff_one_radialDeriv hF) hq₁ hq₁₂
    (by linarith : 0 < 2 * C) (fderiv_G_bound hF hp hFa hq₁ hq₁₂ hC hFb)
/-- `N F` is `C¹` on `EnergySpace`. -/
theorem contDiff_one_N : ContDiff ℝ 1 (N F) :=
  contDiff_one_iff_fderiv.mpr ⟨fun u ↦ (hasFDerivAt_N hF hp hFa hq₁ hq₁₂ hC hFb u).differentiableAt,
      continuous_fderiv_N hF hp hFa hq₁ hq₁₂ hC hFb⟩
/-- Fréchet derivative of the action `J_ω` on `EnergySpace`. -/
theorem hasFDerivAt_Jω (hF0 : F 0 = 0) (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) :
    HasFDerivAt (Jω a b c a₂ b₂ c₂ ω F)
      (BωCLM a b c a₂ b₂ c₂ ω u - KDerivCLM hF hp hFa hq₁ hq₁₂ hC hFb u) u := by
  have heq : Jω a b c a₂ b₂ c₂ ω F = fun v ↦ (1 / 2 : ℝ) * Iω a b c a₂ b₂ c₂ ω v - K F v :=
    funext (Jω_def a b c a₂ b₂ c₂ ω F)
  rw [heq]
  convert ((hasFDerivAt_Iω a b c a₂ b₂ c₂ ω u).const_mul (1 / 2 : ℝ)).sub
    (hasFDerivAt_K hF hp hFa hq₁ hq₁₂ hC hFb hF0 u) using 1
  ext h; simp only [sub_apply, smul_apply, smul_eq_mul]; ring
/-- `J_ω` is `C¹` on `EnergySpace`. -/
theorem contDiff_one_Jω (hF0 : F 0 = 0) (a b c a₂ b₂ c₂ ω : ℝ) :
    ContDiff ℝ 1 (Jω a b c a₂ b₂ c₂ ω F) := by
  have heq : Jω a b c a₂ b₂ c₂ ω F = fun v ↦ (1 / 2 : ℝ) * Iω a b c a₂ b₂ c₂ ω v - K F v :=
    funext (Jω_def a b c a₂ b₂ c₂ ω F)
  rw [heq]; exact (contDiff_const.mul ((contDiff_Iω a b c a₂ b₂ c₂ ω).of_le le_top)).sub
    (contDiff_one_K hF hp hFa hq₁ hq₁₂ hC hFb hF0)
/-- Evaluation `⟨J_ω'(u), h⟩ = B_ω(u, h) - ∫ DF(jet1 u)(jet1 h) dx`. -/
theorem fderiv_Jω_apply (hF0 : F 0 = 0) (a b c a₂ b₂ c₂ ω : ℝ) (u h : EnergySpace) :
    fderiv ℝ (Jω a b c a₂ b₂ c₂ ω F) u h =
      Bω a b c a₂ b₂ c₂ ω u h - ∫ x, fderiv ℝ F (jet1 u x) (jet1 h x) := by
  rw [(hasFDerivAt_Jω hF hp hFa hq₁ hq₁₂ hC hFb hF0 a b c a₂ b₂ c₂ ω u).fderiv,
    sub_apply, BωCLM_apply, KDerivCLM, potentialDerivCLM_apply]
/-- Self-evaluation `⟨J_ω'(u), u⟩ = P_ω(u)` (Equation `\eqref{P_w}`). -/
theorem fderiv_Jω_apply_self (hF0 : F 0 = 0) (a b c a₂ b₂ c₂ ω : ℝ)
    (u : EnergySpace) : fderiv ℝ (Jω a b c a₂ b₂ c₂ ω F) u u = Pω a b c a₂ b₂ c₂ ω F u := by
  rw [fderiv_Jω_apply hF hp hFa hq₁ hq₁₂ hC hFb hF0 a b c a₂ b₂ c₂ ω u u,
    Bω_self, Pω_def, N_def]; simp_rw [radialDeriv_def]
/-- Fréchet derivative of the Nehari functional `P_ω` on `EnergySpace`. -/
theorem hasFDerivAt_Pω (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) :
    HasFDerivAt (Pω a b c a₂ b₂ c₂ ω F)
      ((2 : ℝ) • BωCLM a b c a₂ b₂ c₂ ω u - NDerivCLM hF hp hFa hq₁ hq₁₂ hC hFb u) u := by
  have heq : Pω a b c a₂ b₂ c₂ ω F = fun v ↦ Iω a b c a₂ b₂ c₂ ω v - N F v :=
    funext (Pω_def a b c a₂ b₂ c₂ ω F)
  rw [heq]
  exact (hasFDerivAt_Iω a b c a₂ b₂ c₂ ω u).sub (hasFDerivAt_N hF hp hFa hq₁ hq₁₂ hC hFb u)
/-- `P_ω` is `C¹` on `EnergySpace`. -/
theorem contDiff_one_Pω (a b c a₂ b₂ c₂ ω : ℝ) :
    ContDiff ℝ 1 (Pω a b c a₂ b₂ c₂ ω F) := by
  have heq : Pω a b c a₂ b₂ c₂ ω F = fun v ↦ Iω a b c a₂ b₂ c₂ ω v - N F v :=
    funext (Pω_def a b c a₂ b₂ c₂ ω F)
  rw [heq]; exact ((contDiff_Iω a b c a₂ b₂ c₂ ω).of_le le_top).sub
    (contDiff_one_N hF hp hFa hq₁ hq₁₂ hC hFb)
/-- Evaluation `⟨P_ω'(u), h⟩ = 2 B_ω(u, h) - ∫ DG(jet1 u)(jet1 h) dx`. -/
theorem fderiv_Pω_apply (a b c a₂ b₂ c₂ ω : ℝ) (u h : EnergySpace) :
    fderiv ℝ (Pω a b c a₂ b₂ c₂ ω F) u h =
      2 * Bω a b c a₂ b₂ c₂ ω u h - ∫ x, fderiv ℝ (radialDeriv F) (jet1 u x) (jet1 h x) := by
  rw [(hasFDerivAt_Pω hF hp hFa hq₁ hq₁₂ hC hFb a b c a₂ b₂ c₂ ω u).fderiv,
    sub_apply, smul_apply, smul_eq_mul, BωCLM_apply, NDerivCLM, potentialDerivCLM_apply]
/-- Self-evaluation `⟨P_ω'(u), u⟩ = 2 I_ω(u) - ⟨N'(u), u⟩`. -/
theorem fderiv_Pω_apply_self (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) :
    fderiv ℝ (Pω a b c a₂ b₂ c₂ ω F) u u = 2 * Iω a b c a₂ b₂ c₂ ω u - fderiv ℝ (N F) u u := by
  rw [fderiv_Pω_apply hF hp hFa hq₁ hq₁₂ hC hFb a b c a₂ b₂ c₂ ω u u,
    Bω_self, fderiv_N_apply hF hp hFa hq₁ hq₁₂ hC hFb u u]
/-- **Lemma 2.1 (vi)**: `(p + 2) N(u) ≤ ⟨N'(u), u⟩`. -/
theorem lemma_2_1_vi (u : EnergySpace) : (p + 2) * N F u ≤ fderiv ℝ (N F) u u := by
  rw [fderiv_N_apply_self hF hp hFa hq₁ hq₁₂ hC hFb u, N_def, ← integral_const_mul]
  exact integral_mono ((integrable_radialDeriv_jet1 hF hp hFa hq₁ hq₁₂ hC hFb u).const_mul _)
    (integrable_radialDeriv_radialDeriv_jet1 hF hp hFa hq₁ hq₁₂ hC hFb u) fun x ↦ hFa (jet1 u x)
/-- **Lemma 2.1 (vii)**:
`|N(u)| + |K(u)| + |⟨N'(u), u⟩| ≤ C' (‖u‖^{q₁ + 2} + ‖u‖^{q₂ + 2})`. -/
theorem lemma_2_1_vii (hF0 : F 0 = 0) : ∃ C' > 0, ∀ u : EnergySpace,
      |N F u| + |K F u| + |fderiv ℝ (N F) u u| ≤ C' * (‖u‖ ^ (q₁ + 2) + ‖u‖ ^ (q₂ + 2)) := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq₁₂
  set M := max (jet1LInftyConst ^ q₁) (jet1LInftyConst ^ q₂); have hMpos : 0 < M :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos jet1LInftyConst_pos q₁) (le_max_left _ _)
  refine ⟨4 * C * M, by positivity, fun u ↦ ?_⟩
  have hN := integrable_radialDeriv_jet1 hF hp hFa hq₁ hq₁₂ hC hFb u
  have hK := integrable_F_jet1 hF hp hFa hq₁ hq₁₂ hC hFb hF0 u
  have hG2 := integrable_radialDeriv_radialDeriv_jet1 hF hp hFa hq₁ hq₁₂ hC hFb u
  rw [N_def, K_def, fderiv_N_apply_self hF hp hFa hq₁ hq₁₂ hC hFb u]
  have h1 : |∫ x, radialDeriv F (jet1 u x)| ≤ ∫ x, |radialDeriv F (jet1 u x)| := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x ↦ radialDeriv F (jet1 u x))
  have h2 : |∫ x, F (jet1 u x)| ≤ ∫ x, |F (jet1 u x)| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ F (jet1 u x))
  have h3 : |∫ x, radialDeriv (radialDeriv F) (jet1 u x)| ≤
      ∫ x, |radialDeriv (radialDeriv F) (jet1 u x)| := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x ↦ radialDeriv (radialDeriv F) (jet1 u x))
  have hKN : Integrable (fun x ↦ |F (jet1 u x)| + |radialDeriv F (jet1 u x)|) volume :=
    hK.abs.add hN.abs
  have hsum : (∫ x, |F (jet1 u x)|) + (∫ x, |radialDeriv F (jet1 u x)|) +
      ∫ x, |radialDeriv (radialDeriv F) (jet1 u x)| =
      ∫ x, (|F (jet1 u x)| + |radialDeriv F (jet1 u x)| +
        |radialDeriv (radialDeriv F) (jet1 u x)|) := by
    rw [← integral_add hK.abs hN.abs, ← integral_add hKN hG2.abs]
  set K₀ := 4 * C * ((jet1LInftyConst * ‖u‖) ^ q₁ + (jet1LInftyConst * ‖u‖) ^ q₂)
  have hmono : ∫ x, (|F (jet1 u x)| + |radialDeriv F (jet1 u x)| +
      |radialDeriv (radialDeriv F) (jet1 u x)|) ≤ ∫ x, K₀ * ‖jet1 u x‖ ^ 2 := by
    refine integral_mono_ae (hKN.add hG2.abs) ((integrable_norm_sq_jet1 u).const_mul K₀) ?_
    filter_upwards [jet1_ae_norm_le u] with x hinf
    refine (lemma_2_1_iii hF hF0 hp hFa hq₁ hq₁₂ hC hFb (jet1 u x)).trans ?_
    rw [rpow_add_two_of_pos (norm_nonneg _) hq₁, rpow_add_two_of_pos (norm_nonneg _) hq₂]
    calc 4 * C * (‖jet1 u x‖ ^ q₁ * ‖jet1 u x‖ ^ 2 + ‖jet1 u x‖ ^ q₂ * ‖jet1 u x‖ ^ 2)
        = 4 * C * (‖jet1 u x‖ ^ q₁ + ‖jet1 u x‖ ^ q₂) * ‖jet1 u x‖ ^ 2 := by ring
      _ ≤ K₀ * ‖jet1 u x‖ ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hinf hq₁.le)
            (Real.rpow_le_rpow (norm_nonneg _) hinf hq₂.le)) (by positivity)) (sq_nonneg _)
  have hK0nn : 0 ≤ K₀ := mul_nonneg (by positivity) (add_nonneg
    (Real.rpow_nonneg (mul_nonneg jet1LInftyConst_pos.le (norm_nonneg u)) _)
    (Real.rpow_nonneg (mul_nonneg jet1LInftyConst_pos.le (norm_nonneg u)) _))
  have hfin : K₀ * ‖u‖ ^ 2 ≤ 4 * C * M * (‖u‖ ^ (q₁ + 2) + ‖u‖ ^ (q₂ + 2)) := by
    have hm1 : jet1LInftyConst ^ q₁ ≤ M := le_max_left _ _
    have hm2 : jet1LInftyConst ^ q₂ ≤ M := le_max_right _ _
    simp only [K₀]; rw [Real.mul_rpow jet1LInftyConst_pos.le (norm_nonneg u),
      Real.mul_rpow jet1LInftyConst_pos.le (norm_nonneg u),
      rpow_add_two_of_pos (norm_nonneg u) hq₁, rpow_add_two_of_pos (norm_nonneg u) hq₂]
    have hadd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right hm1 (Real.rpow_nonneg (norm_nonneg u) q₁))
      (mul_le_mul_of_nonneg_right hm2 (Real.rpow_nonneg (norm_nonneg u) q₂)))
      (by positivity : (0 : ℝ) ≤ 4 * C)) (sq_nonneg ‖u‖); linarith
  have hint_le : ∫ x, K₀ * ‖jet1 u x‖ ^ 2 ≤ K₀ * ‖u‖ ^ 2 := by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (integral_norm_sq_jet1_le u) hK0nn
  linarith

/-! ### Sequential Convergence and Uniform Radial Continuity of `K` and `N` -/
/-- Sequential convergence `K(u_n) → K(u₀)` from uniform `X`-boundedness and `L²` jet
convergence. -/
theorem tendsto_K_of_tendsto_jet1 (hF0 : F 0 = 0)
    {u : ℕ → EnergySpace} {u₀ : EnergySpace} (hbound : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M)
    (hjet : Tendsto (fun n ↦ ∫ x, ‖jet1 (u n - u₀) x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ K F (u n)) atTop (𝓝 (K F u₀)) := by
  obtain ⟨M₀, hM₀⟩ := hbound; set M := max M₀ ‖u₀‖
  have hM : 0 ≤ M := le_trans (norm_nonneg u₀) (le_max_right _ _)
  set L := C * ((jet1LInftyConst * M) ^ q₁ + (jet1LInftyConst * M) ^ q₂) * (2 * M)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n ↦ L * Real.sqrt (∫ x, ‖jet1 (u n - u₀) x‖ ^ 2))
    (fun n ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · rw [Real.norm_eq_abs, K_def, K_def]
    exact abs_potential_sub_le (hF.of_le (by norm_num)) hF0 hq₁ hq₁₂ hC
      (fderiv_F_bound hF hp hFa hq₁ hq₁₂ hC hFb) hM ((hM₀ n).trans (le_max_left _ _))
      (le_max_right _ _)
  · simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero] using
      (Real.continuous_sqrt.tendsto 0 |>.comp hjet).const_mul L
/-- Sequential convergence `N(u_n) → N(u₀)` from uniform `X`-boundedness and `L²` jet
convergence. -/
theorem tendsto_N_of_tendsto_jet1
    {u : ℕ → EnergySpace} {u₀ : EnergySpace} (hbound : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M)
    (hjet : Tendsto (fun n ↦ ∫ x, ‖jet1 (u n - u₀) x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ N F (u n)) atTop (𝓝 (N F u₀)) := by
  obtain ⟨M₀, hM₀⟩ := hbound; set M := max M₀ ‖u₀‖
  have hM : 0 ≤ M := le_trans (norm_nonneg u₀) (le_max_right _ _)
  set L := 2 * C * ((jet1LInftyConst * M) ^ q₁ + (jet1LInftyConst * M) ^ q₂) * (2 * M)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n ↦ L * Real.sqrt (∫ x, ‖jet1 (u n - u₀) x‖ ^ 2))
    (fun n ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · rw [Real.norm_eq_abs, N_def, N_def]
    exact abs_potential_sub_le (contDiff_one_radialDeriv hF) (radialDeriv_zero F) hq₁ hq₁₂
      (by linarith) (fderiv_G_bound hF hp hFa hq₁ hq₁₂ hC hFb) hM
      ((hM₀ n).trans (le_max_left _ _)) (le_max_right _ _)
  · simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero] using
      (Real.continuous_sqrt.tendsto 0 |>.comp hjet).const_mul L
/-- Uniform radial Lipschitz continuity of `K` on bounded subsets of `EnergySpace`,
for `α ∈ [1, 2]`. -/
theorem abs_K_smul_sub_le (hF0 : F 0 = 0) (M : ℝ) :
    ∃ C_M > 0, ∀ u : EnergySpace, ‖u‖ ≤ M → ∀ α : ℝ, 1 ≤ α → α ≤ 2 →
      |K F (α • u) - K F u| ≤ C_M * |α - 1| := by
  simpa only [K_def] using radial_lip_of_potential (hF.of_le (by norm_num)) hF0 hq₁ hq₁₂ hC
    (fderiv_F_bound hF hp hFa hq₁ hq₁₂ hC hFb) M
/-- Uniform radial Lipschitz continuity of `N` on bounded subsets of `EnergySpace`,
for `α ∈ [1, 2]`. -/
theorem abs_N_smul_sub_le (M : ℝ) : ∃ C_M > 0, ∀ u : EnergySpace, ‖u‖ ≤ M → ∀ α : ℝ, 1 ≤ α → α ≤ 2 →
      |N F (α • u) - N F u| ≤ C_M * |α - 1| := by
  simpa only [N_def] using radial_lip_of_potential (contDiff_one_radialDeriv hF)
    (radialDeriv_zero F) hq₁ hq₁₂ (by linarith) (fderiv_G_bound hF hp hFa hq₁ hq₁₂ hC hFb) M
end
/-! ### Homogeneity Identity, Classical Euler–Lagrange Form, and Example (a) -/
/-- Euler homogeneity identity (line 389): if `F` is `(p + 2)`-homogeneous on `(0, ∞)`, then
`G(w) = (p + 2) F(w)`. -/
theorem radialDeriv_eq_of_homogeneous {F : R4 → ℝ} {p : ℝ} {w : R4} (hF : DifferentiableAt ℝ F w)
    (hhom : ∀ t : ℝ, 0 < t → F (t • w) = t ^ (p + 2) * F w) : radialDeriv F w = (p + 2) * F w := by
  have h1 : DifferentiableAt ℝ F ((1 : ℝ) • w) := by rwa [one_smul]
  have hL : HasDerivAt (fun t : ℝ ↦ F (t • w)) (radialDeriv F w) 1 := by
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • w) w 1 := by
      simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const w
    have hc := h1.hasFDerivAt.comp_hasDerivAt 1 hsmul
    change HasDerivAt (fun t : ℝ ↦ F (t • w)) (fderiv ℝ F ((1 : ℝ) • w) w) 1 at hc
    simpa only [one_smul, radialDeriv_def] using hc
  have hR : HasDerivAt (fun t : ℝ ↦ t ^ (p + 2) * F w) ((p + 2) * F w) 1 := by
    simpa only [Real.one_rpow, mul_one] using
      (Real.hasDerivAt_rpow_const (p := p + 2) (Or.inl one_ne_zero)).mul_const (F w)
  exact hL.unique (hR.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun t ht ↦ hhom t ht))
private lemma integral_deriv_eq_zero_of_compactSupport {h : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) : ∫ x : ℝ, deriv h x = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ); set A := max R 0 + 1
  have hzero : ∀ x : ℝ, A ≤ |x| → h x = 0 ∧ deriv h x = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport h := fun hmem ↦ by
      have hdist : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hmem
      rw [Real.norm_eq_abs] at hdist; linarith [le_max_left R 0]
    exact ⟨image_eq_zero_of_notMem_tsupport hnot,
      image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (tsupport_deriv_subset hm))⟩
  have heq : ∫ x : ℝ, deriv h x = ∫ x in Ioc (-A) A, deriv h x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ (hzero x (by
      rcases le_or_gt x (-A) with h1 | h1
      · exact (le_neg.mp h1).trans (neg_le_abs x)
      · exact (not_le.mp fun h2 ↦ hx ⟨h1, h2⟩).le.trans (le_abs_self x))).2).symm
  rw [heq, ← intervalIntegral.integral_of_le (by linarith [le_max_right R 0] : -A ≤ A),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hh.differentiable one_ne_zero x).hasDerivAt)
      ((hh.continuous_deriv le_rfl).intervalIntegrable _ _)]
  rw [(hzero A (le_abs_self A)).1, (hzero (-A) (by rw [abs_neg]; exact le_abs_self A)).1, sub_self]
/-- Classical Euler–Lagrange integration-by-parts identity relating the Fréchet derivative of `K`
to the variational nonlinearities `H1Var` and `H2Var` (lines 238–250). -/
theorem integral_fderiv_F_eq_H1Var_H2Var {F : R4 → ℝ} (hF : ContDiff ℝ 2 F)
    {ψ v φ₁ φ₂ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hv : ContDiff ℝ 2 v)
    (hφ₁ : ContDiff ℝ 1 φ₁) (hφ₂ : ContDiff ℝ 1 φ₂)
    (hs₁ : HasCompactSupport φ₁) (hs₂ : HasCompactSupport φ₂) :
    ∫ x : ℝ, fderiv ℝ F (WithLp.toLp 2 ![ψ x, deriv ψ x, v x, deriv v x])
        (WithLp.toLp 2 ![φ₁ x, deriv φ₁ x, φ₂ x, deriv φ₂ x]) =
      ∫ x : ℝ, (H1Var F (ψ x) (deriv ψ x) (deriv (deriv ψ) x) (v x) (deriv v x)
          (deriv (deriv v) x) * φ₁ x +
        H2Var F (ψ x) (deriv ψ x) (deriv (deriv ψ) x) (v x) (deriv v x)
          (deriv (deriv v) x) * φ₂ x) := by
  let L4 : (Fin 4 → ℝ) →L[ℝ] R4 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.toContinuousLinearMap
  have hL4_eq : ∀ a b c d : ℝ,
      (WithLp.toLp 2 ![a, b, c, d] : R4) = a • eR4 0 + b • eR4 1 + c • eR4 2 + d • eR4 3 := by
    intro a b c d; ext i; fin_cases i <;> simp [eR4_def, EuclideanSpace.single]
  let γ : ℝ → R4 := fun x ↦ L4 ![ψ x, deriv ψ x, v x, deriv v x]
  let γ' : ℝ → R4 := fun x ↦
    L4 ![deriv ψ x, deriv (deriv ψ) x, deriv v x, deriv (deriv v) x]
  have hγ_val : ∀ x, γ x = WithLp.toLp 2 ![ψ x, deriv ψ x, v x, deriv v x] := fun _ ↦ rfl
  have hγ'_val : ∀ x, γ' x = deriv ψ x • eR4 0 + deriv (deriv ψ) x • eR4 1 +
      deriv v x • eR4 2 + deriv (deriv v) x • eR4 3 := fun x ↦ hL4_eq _ _ _ _
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hvec_c1 : ContDiff ℝ 1 (fun x ↦ (![ψ x, deriv ψ x, v x, deriv v x] : Fin 4 → ℝ)) :=
    contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact hψ1
      · exact hψ.deriv'
      · exact hv1
      · exact hv.deriv'
  have hvec_deriv : ∀ x, HasDerivAt (fun t ↦ (![ψ t, deriv ψ t, v t, deriv v t] : Fin 4 → ℝ))
      ![deriv ψ x, deriv (deriv ψ) x, deriv v x, deriv (deriv v) x] x := fun x ↦
    hasDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact (hψ1.differentiable one_ne_zero x).hasDerivAt
      · exact (hψ.deriv'.differentiable one_ne_zero x).hasDerivAt
      · exact (hv1.differentiable one_ne_zero x).hasDerivAt
      · exact (hv.deriv'.differentiable one_ne_zero x).hasDerivAt
  have hF'c1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
  have hcomp_c1 : ∀ i : Fin 4, ContDiff ℝ 1 (fun x ↦ fderiv ℝ F (γ x) (eR4 i)) := fun i ↦
    (hF'c1.comp (L4.contDiff.comp hvec_c1)).clm_apply contDiff_const
  have hcomp_deriv : ∀ (i : Fin 4) (x : ℝ), HasDerivAt (fun t ↦ fderiv ℝ F (γ t) (eR4 i))
        (fderiv ℝ (fderiv ℝ F) (γ x) (γ' x) (eR4 i)) x := fun i x ↦ by
    have h1 := (hF'c1.differentiable one_ne_zero (γ x)).hasFDerivAt.comp_hasDerivAt x
      (L4.hasFDerivAt.comp_hasDerivAt x (hvec_deriv x))
    convert h1.clm_apply (hasDerivAt_const x (eR4 i)) using 1
    · rfl
    · simp only [map_zero, add_zero]; rfl
  let g₁ : ℝ → ℝ := fun x ↦ fderiv ℝ F (γ x) (eR4 1)
  let g₃ : ℝ → ℝ := fun x ↦ fderiv ℝ F (γ x) (eR4 3)
  have hH1 : ∀ x, H1Var F (ψ x) (deriv ψ x) (deriv (deriv ψ) x) (v x) (deriv v x)
      (deriv (deriv v) x) = fderiv ℝ F (γ x) (eR4 0) - deriv g₁ x := fun x ↦ by
    rw [H1Var_def]; dsimp only; change _ = fderiv ℝ F (γ x) (eR4 0) -
      deriv (fun t ↦ fderiv ℝ F (γ t) (eR4 1)) x
    rw [(hcomp_deriv 1 x).deriv, hγ'_val x, hγ_val x]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring
  have hH2 : ∀ x, H2Var F (ψ x) (deriv ψ x) (deriv (deriv ψ) x) (v x) (deriv v x)
      (deriv (deriv v) x) = fderiv ℝ F (γ x) (eR4 2) - deriv g₃ x := fun x ↦ by
    rw [H2Var_def]; dsimp only; change _ = fderiv ℝ F (γ x) (eR4 2) -
      deriv (fun t ↦ fderiv ℝ F (γ t) (eR4 3)) x
    rw [(hcomp_deriv 3 x).deriv, hγ'_val x, hγ_val x]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring
  have hibp : ∀ (g φ : ℝ → ℝ), ContDiff ℝ 1 g → ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, (deriv g x * φ x + g x * deriv φ x) = 0 := fun g φ hg hφ hsp ↦
    (integral_congr_ae (Eventually.of_forall fun x ↦
      (((hg.differentiable one_ne_zero x).hasDerivAt.mul
        (hφ.differentiable one_ne_zero x).hasDerivAt).deriv).symm)).trans
      (integral_deriv_eq_zero_of_compactSupport (hg.mul hφ) hsp.mul_left)
  have hint_c : ∀ (a b : ℝ → ℝ), Continuous a → Continuous b → HasCompactSupport b →
      Integrable (fun x ↦ a x * b x) (volume : Measure ℝ) := fun a b ha hb hsb ↦
    (ha.mul hb).integrable_of_hasCompactSupport hsb.mul_left
  have i1 := hint_c (fun x ↦ fderiv ℝ F (γ x) (eR4 0)) φ₁ (hcomp_c1 0).continuous hφ₁.continuous hs₁
  have i2 := hint_c g₁ (deriv φ₁) (hcomp_c1 1).continuous (hφ₁.continuous_deriv le_rfl) hs₁.deriv
  have i3 := hint_c (fun x ↦ fderiv ℝ F (γ x) (eR4 2)) φ₂ (hcomp_c1 2).continuous hφ₂.continuous hs₂
  have i4 := hint_c g₃ (deriv φ₂) (hcomp_c1 3).continuous (hφ₂.continuous_deriv le_rfl) hs₂.deriv
  have i5 := hint_c (deriv g₁) φ₁ ((hcomp_c1 1).continuous_deriv le_rfl) hφ₁.continuous hs₁
  have i6 := hint_c (deriv g₃) φ₂ ((hcomp_c1 3).continuous_deriv le_rfl) hφ₂.continuous hs₂
  have intL : Integrable (fun x ↦ fderiv ℝ F (WithLp.toLp 2 ![ψ x, deriv ψ x, v x, deriv v x])
      (WithLp.toLp 2 ![φ₁ x, deriv φ₁ x, φ₂ x, deriv φ₂ x])) volume :=
    ((i1.add i2).add (i3.add i4)).congr (Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply]; rw [← hγ_val x, hL4_eq];
      simp only [g₁, g₃, map_add, map_smul, smul_eq_mul]; ring)
  have intR : Integrable (fun x ↦ H1Var F (ψ x) (deriv ψ x) (deriv (deriv ψ) x) (v x) (deriv v x)
      (deriv (deriv v) x) * φ₁ x + H2Var F (ψ x) (deriv ψ x) (deriv (deriv ψ) x) (v x) (deriv v x)
      (deriv (deriv v) x) * φ₂ x) volume :=
    ((i1.sub i5).add (i3.sub i6)).congr (Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply, Pi.sub_apply]; rw [hH1 x, hH2 x]; ring)
  have hdiff : ∫ x : ℝ, (fderiv ℝ F (WithLp.toLp 2 ![ψ x, deriv ψ x, v x, deriv v x])
        (WithLp.toLp 2 ![φ₁ x, deriv φ₁ x, φ₂ x, deriv φ₂ x]) -
      (H1Var F (ψ x) (deriv ψ x) (deriv (deriv ψ) x) (v x) (deriv v x) (deriv (deriv v) x) * φ₁ x +
        H2Var F (ψ x) (deriv ψ x) (deriv (deriv ψ) x) (v x) (deriv v x)
          (deriv (deriv v) x) * φ₂ x)) = 0 := by
    have hpt : (fun x ↦ fderiv ℝ F (WithLp.toLp 2 ![ψ x, deriv ψ x, v x, deriv v x])
          (WithLp.toLp 2 ![φ₁ x, deriv φ₁ x, φ₂ x, deriv φ₂ x]) -
        (H1Var F (ψ x) (deriv ψ x) (deriv (deriv ψ) x) (v x) (deriv v x)
            (deriv (deriv v) x) * φ₁ x +
          H2Var F (ψ x) (deriv ψ x) (deriv (deriv ψ) x) (v x) (deriv v x)
            (deriv (deriv v) x) * φ₂ x)) = fun x ↦ (deriv g₁ x * φ₁ x + g₁ x * deriv φ₁ x) +
          (deriv g₃ x * φ₂ x + g₃ x * deriv φ₂ x) := funext fun x ↦ by
      rw [← hγ_val x, hL4_eq, hH1 x, hH2 x]; simp only [g₁, g₃, map_add, map_smul, smul_eq_mul];
      ring
    rw [hpt]; refine (integral_add (i5.add i2) (i6.add i4)).trans ?_; simp only [Pi.add_apply]
    rw [hibp g₁ φ₁ (hcomp_c1 1) hφ₁ hs₁, hibp g₃ φ₂ (hcomp_c1 3) hφ₂ hs₂, add_zero]
  exact sub_eq_zero.mp ((integral_sub intL intR).symm.trans hdiff)

private lemma continuous_HVar_comp {F : R4 → ℝ} (hF : ContDiff ℝ 2 F)
    {ψ v : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hv : ContDiff ℝ 2 v) :
    Continuous (fun x : ℝ ↦ H1Var F (ψ x) (deriv ψ x) (iteratedDeriv 2 ψ x)
      (v x) (deriv v x) (iteratedDeriv 2 v x)) ∧
    Continuous (fun x : ℝ ↦ H2Var F (ψ x) (deriv ψ x) (iteratedDeriv 2 ψ x)
      (v x) (deriv v x) (iteratedDeriv 2 v x)) := by
  let L4 : (Fin 4 → ℝ) →L[ℝ] R4 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.toContinuousLinearMap
  let γ : ℝ → R4 := fun x ↦ L4 ![ψ x, deriv ψ x, v x, deriv v x]
  have hψ1 := (hψ.of_le (by norm_num)).continuous_deriv le_rfl
  have hv1 := (hv.of_le (by norm_num)).continuous_deriv le_rfl
  have hψ2 := hψ.continuous_iteratedDeriv (m := 2) (by norm_num)
  have hv2 := hv.continuous_iteratedDeriv (m := 2) (by norm_num)
  have hγ : Continuous γ := L4.continuous.comp (continuous_pi fun i ↦ by
    fin_cases i <;> [exact hψ.continuous; exact hψ1; exact hv.continuous; exact hv1])
  have hD1 : ∀ i : Fin 4, Continuous (fun x ↦ fderiv ℝ F (γ x) (eR4 i)) := fun i ↦
    ((hF.continuous_fderiv (by norm_num)).comp hγ).clm_apply continuous_const
  have hD2 : ∀ i j : Fin 4,
      Continuous (fun x ↦ fderiv ℝ (fderiv ℝ F) (γ x) (eR4 i) (eR4 j)) := fun i j ↦
    ((((hF.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
      (by norm_num)).comp hγ).clm_apply continuous_const).clm_apply continuous_const
  refine ⟨?_, ?_⟩
  · simp_rw [H1Var_def]; exact ((((hD1 0).sub (hψ1.mul (hD2 0 1))).sub
      (hψ2.mul (hD2 1 1))).sub (hv1.mul (hD2 2 1))).sub (hv2.mul (hD2 3 1))
  · simp_rw [H2Var_def]; exact ((((hD1 2).sub (hψ1.mul (hD2 0 3))).sub
      (hψ2.mul (hD2 1 3))).sub (hv1.mul (hD2 2 3))).sub (hv2.mul (hD2 3 3))

private lemma eq_zero_of_continuous_integral_testFunction_mul_eq_zero {E : ℝ → ℝ}
    (hE : Continuous E) (hint : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), ∫ x : ℝ, E x * (φ : ℝ → ℝ) x = 0)
    (x₀ : ℝ) : E x₀ = 0 := by
  have hpos_imp : ∀ {g : ℝ → ℝ}, Continuous g →
      (∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), ∫ x : ℝ, g x * (φ : ℝ → ℝ) x = 0) →
      0 < g x₀ → False := fun {g} hg hgi hx₀ ↦ by
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hg.continuousAt (g x₀) hx₀
    let b : ContDiffBump x₀ := ⟨r / 2, r, by positivity, by linarith⟩
    have hnn : ∀ x : ℝ, 0 ≤ g x * b x := fun x ↦ by
      by_cases hx : x ∈ Metric.ball x₀ r
      · have hlt : g x₀ - g x < g x₀ := (le_abs_self _).trans_lt
          (by simpa only [Real.dist_eq, abs_sub_comm] using hr_ball hx)
        exact mul_nonneg (by linarith) b.nonneg
      · rw [b.zero_of_le_dist (by simpa [b, Metric.mem_ball] using hx), mul_zero]
    have hae := (integral_eq_zero_iff_of_nonneg hnn ((hg.mul
      b.continuous).integrable_of_hasCompactSupport b.hasCompactSupport.mul_left)).mp
      (hgi ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩)
    have heq := congrFun ((Continuous.ae_eq_iff_eq (volume : Measure ℝ)
      (hg.mul b.continuous) continuous_zero).mp hae) x₀
    dsimp only [Pi.mul_apply, Pi.zero_apply] at heq
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)), mul_one] at heq
    linarith
  rcases lt_trichotomy (E x₀) 0 with hneg | hzero | hpos
  · exact False.elim (hpos_imp hE.neg (fun φ ↦ by
      simpa only [Pi.neg_apply, neg_mul, integral_neg, neg_eq_zero] using hint φ)
      (neg_pos.mpr hneg))
  · exact hzero
  · exact False.elim (hpos_imp hE hint hpos)

private lemma ofTestFunction_h2_ae (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    let w := TauCeti.Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ))
      (Omega := (⊤ : Opens ℝ)) (p := (2 : ℝ≥0∞)) 2 φ
    (h2ValueL w : ℝ → ℝ) =ᵐ[volume] (φ : ℝ → ℝ) ∧
    (h2DerivL w : ℝ → ℝ) =ᵐ[volume] deriv (φ : ℝ → ℝ) ∧
    (h2SecondDerivL w : ℝ → ℝ) =ᵐ[volume] deriv (deriv (φ : ℝ → ℝ)) := by
  intro w
  have htop : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [(TauCeti.testFunctionLp_apply_ae (mu := (volume : Measure ℝ))
      (Omega := (⊤ : Opens ℝ)) 2 φ).filter_mono (ae_mono htop.ge)] with x hx
    rw [TauCeti.coeFn_h2ValueL, TauCeti.Wkp.value_ofTestFunctionₗ]; exact hx
  · have hw1' : TauCeti.Wkp.lowerOrder 1 w =
        TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) (⊤ : Opens ℝ) 2 φ :=
      (TauCeti.Wkp.lowerOrder_ofTestFunctionₗ 1 φ).trans (congrFun (congrArg DFunLike.coe
        (TauCeti.Wkp.ofTestFunctionₗ_one (mu := (volume : Measure ℝ))
          (Omega := (⊤ : Opens ℝ)) (p := (2 : ℝ≥0∞)))) φ)
    filter_upwards [TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae
      (mu := (volume : Measure ℝ)) (p := 2) φ] with x hx
    rw [TauCeti.h2DerivL_apply, TauCeti.h2ToH1L_eq_lowerOrder, hw1',
      TauCeti.coeFn_h1DerivL, hx, gradient_eq_deriv, RCLike.conj_to_real]
  · filter_upwards [TauCeti.h2SecondDerivL_ae w,
      (TauCeti.iteratedGradientTestFunctionLp_apply_ae (mu := (volume : Measure ℝ))
        (Omega := (⊤ : Opens ℝ)) 2 1 φ).filter_mono (ae_mono htop.ge)] with x h1 h2
    rw [h1, TauCeti.Wkp.iteratedGradient_ofTestFunctionₗ, h2,
      TauCeti.iteratedGradientTestFunction_succ, TauCeti.iteratedGradientTestFunction_zero,
      show (fun y : ℝ ↦ gradient (φ : ℝ → ℝ) y) = deriv (φ : ℝ → ℝ) from funext fun y ↦ by
        rw [gradient_eq_deriv, RCLike.conj_to_real],
      fderiv_eq_smul_deriv, smul_eq_mul, one_mul]

private lemma bω_ofTestFunction_fst_eq (a b c a₂ b₂ c₂ ω : ℝ)
    {ψ v : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ) (hv : ContDiff ℝ 4 v)
    (hψ0 : MemLp ψ 2 (volume : Measure ℝ)) (hψ1 : MemLp (deriv ψ) 2 (volume : Measure ℝ))
    (hψ2 : MemLp (deriv (deriv ψ)) 2 (volume : Measure ℝ))
    (hv0 : MemLp v 2 (volume : Measure ℝ)) (hv1 : MemLp (deriv v) 2 (volume : Measure ℝ))
    (hv2 : MemLp (deriv (deriv v)) 2 (volume : Measure ℝ)) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    let uψ := TauCeti.h2OfContDiff (hψ.of_le (by norm_num)) hψ0 hψ1 hψ2
    let uv := TauCeti.h2OfContDiff (hv.of_le (by norm_num)) hv0 hv1 hv2
    let w := TauCeti.Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ))
      (Omega := (⊤ : Opens ℝ)) (p := (2 : ℝ≥0∞)) 2 φ
    Bω a b c a₂ b₂ c₂ ω (energyMk uψ uv) (energyMk w 0) =
      ∫ x : ℝ, (-ω * (v x - b * iteratedDeriv 2 v x + b₂ * iteratedDeriv 4 v x) +
        (ψ x + c * iteratedDeriv 2 ψ x + c₂ * iteratedDeriv 4 ψ x)) * (φ : ℝ → ℝ) x := by
  intro uψ uv w
  have hint_c : ∀ (g h : ℝ → ℝ), Continuous g → Continuous h → HasCompactSupport h →
      Integrable (fun x ↦ g x * h x) volume := fun g h hg hh hsh ↦
    (hg.mul hh).integrable_of_hasCompactSupport hsh.mul_left
  have hibp : ∀ (g φ : ℝ → ℝ), ContDiff ℝ 1 g → ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x : ℝ, g x * deriv φ x = -∫ x : ℝ, deriv g x * φ x := fun g φ hg hφ hsp ↦ by
    have hsum := (integral_congr_ae (Eventually.of_forall fun x ↦
      (((hg.differentiable one_ne_zero x).hasDerivAt.mul
        (hφ.differentiable one_ne_zero x).hasDerivAt).deriv).symm)).trans
      (integral_deriv_eq_zero_of_compactSupport (hg.mul hφ) hsp.mul_left)
    rw [integral_add (hint_c _ _ (hg.continuous_deriv le_rfl) hφ.continuous hsp)
      (hint_c _ _ hg.continuous (hφ.continuous_deriv le_rfl) hsp.deriv)] at hsum
    linarith
  have h2eq : ∀ f : ℝ → ℝ, iteratedDeriv 2 f = deriv (deriv f) := fun f ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have h4eq : ∀ f : ℝ → ℝ, iteratedDeriv 4 f = deriv (deriv (deriv (deriv f))) := fun f ↦ by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ,
      show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, h2eq f]
  have hpair : ∀ {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
      (hf0 : MemLp f 2 (volume : Measure ℝ)) (hf1 : MemLp (deriv f) 2 (volume : Measure ℝ))
      (hf2 : MemLp (deriv (deriv f)) 2 (volume : Measure ℝ)),
      ⟪h2ValueL (TauCeti.h2OfContDiff (hf.of_le (by norm_num)) hf0 hf1 hf2), h2ValueL w⟫_ℝ =
        ∫ x : ℝ, f x * (φ : ℝ → ℝ) x ∧
      ⟪h2DerivL (TauCeti.h2OfContDiff (hf.of_le (by norm_num)) hf0 hf1 hf2), h2DerivL w⟫_ℝ =
        -∫ x : ℝ, iteratedDeriv 2 f x * (φ : ℝ → ℝ) x ∧
      ⟪h2SecondDerivL (TauCeti.h2OfContDiff (hf.of_le (by norm_num)) hf0 hf1 hf2),
          h2SecondDerivL w⟫_ℝ = ∫ x : ℝ, iteratedDeriv 4 f x * (φ : ℝ → ℝ) x :=
            fun {f} hf hf0 hf1 hf2 ↦ by
    obtain ⟨hw0, hw1, hw2⟩ := ofTestFunction_h2_ae φ
    have hfd1 : ContDiff ℝ 3 (deriv f) := (hf.of_le (by norm_num)).deriv'
    have hfd2 : ContDiff ℝ 2 (deriv (deriv f)) := (hfd1.of_le (by norm_num)).deriv'
    have hfd3 : ContDiff ℝ 1 (deriv (deriv (deriv f))) := (hfd2.of_le (by norm_num)).deriv'
    have hφ1 : ContDiff ℝ 1 (φ : ℝ → ℝ) :=
      φ.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
    have hφ2 : ContDiff ℝ 2 (φ : ℝ → ℝ) :=
      φ.contDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
    have hφd1 : ContDiff ℝ 1 (deriv (φ : ℝ → ℝ)) := hφ2.deriv'
    refine ⟨?_, ?_, ?_⟩
    · rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [TauCeti.h2ValueL_h2OfContDiff_ae (hf.of_le (by norm_num)) hf0 hf1 hf2,
        hw0] with x hx1 hx2; rw [RCLike.inner_apply, conj_trivial, hx1, hx2, mul_comm]
    · rw [L2.inner_def, show ∫ x : ℝ, inner ℝ
          (h2DerivL (TauCeti.h2OfContDiff (hf.of_le (by norm_num)) hf0 hf1 hf2) x)
          (h2DerivL w x) = ∫ x : ℝ, deriv f x * deriv (φ : ℝ → ℝ) x from integral_congr_ae (by
        filter_upwards [TauCeti.h2DerivL_h2OfContDiff_ae (hf.of_le (by norm_num)) hf0 hf1 hf2,
          hw1] with x hx1 hx2; rw [RCLike.inner_apply, conj_trivial, hx1, hx2, mul_comm]), h2eq f]
      exact hibp (deriv f) (φ : ℝ → ℝ) (hfd1.of_le (by norm_num)) hφ1 φ.hasCompactSupport
    · rw [L2.inner_def, show ∫ x : ℝ, inner ℝ
          (h2SecondDerivL (TauCeti.h2OfContDiff (hf.of_le (by norm_num)) hf0 hf1 hf2) x)
          (h2SecondDerivL w x) =
          ∫ x : ℝ, deriv (deriv f) x * deriv (deriv (φ : ℝ → ℝ)) x from integral_congr_ae (by
        filter_upwards [TauCeti.h2SecondDerivL_h2OfContDiff_ae (hf.of_le (by norm_num))
          hf0 hf1 hf2, hw2] with x hx1 hx2; rw [RCLike.inner_apply, conj_trivial, hx1, hx2,
            mul_comm]),
        h4eq f, hibp (deriv (deriv f)) (deriv (φ : ℝ → ℝ)) (hfd2.of_le (by norm_num)) hφd1
          φ.hasCompactSupport.deriv,
        hibp (deriv (deriv (deriv f))) (φ : ℝ → ℝ) hfd3 hφ1 φ.hasCompactSupport, neg_neg]
  obtain ⟨pψ0, pψ1, pψ2⟩ := hpair hψ hψ0 hψ1 hψ2
  obtain ⟨pv0, pv1, pv2⟩ := hpair hv hv0 hv1 hv2
  have iψ0 := hint_c ψ _ hψ.continuous φ.contDiff.continuous φ.hasCompactSupport
  have iψ2 := hint_c (iteratedDeriv 2 ψ) _ (hψ.continuous_iteratedDeriv (m := 2) (by norm_num))
    φ.contDiff.continuous φ.hasCompactSupport
  have iψ4 := hint_c (iteratedDeriv 4 ψ) _ (hψ.continuous_iteratedDeriv (m := 4) (by norm_num))
    φ.contDiff.continuous φ.hasCompactSupport
  have iv0 := hint_c v _ hv.continuous φ.contDiff.continuous φ.hasCompactSupport
  have iv2 := hint_c (iteratedDeriv 2 v) _ (hv.continuous_iteratedDeriv (m := 2) (by norm_num))
    φ.contDiff.continuous φ.hasCompactSupport
  have iv4 := hint_c (iteratedDeriv 4 v) _ (hv.continuous_iteratedDeriv (m := 4) (by norm_num))
    φ.contDiff.continuous φ.hasCompactSupport
  rw [Bω_def, energyMk_fst, energyMk_snd, energyMk_fst, energyMk_snd]
  simp only [map_zero, inner_zero_right, add_zero, zero_add]
  rw [pψ0, pψ1, pψ2, pv0, pv1, pv2]
  have hL1 : ∫ x : ℝ, (ψ x * (φ : ℝ → ℝ) x + c * (iteratedDeriv 2 ψ x * (φ : ℝ → ℝ) x) +
      c₂ * (iteratedDeriv 4 ψ x * (φ : ℝ → ℝ) x)) =
      (∫ x, ψ x * (φ : ℝ → ℝ) x) + c * (∫ x, iteratedDeriv 2 ψ x * (φ : ℝ → ℝ) x) +
      c₂ * (∫ x, iteratedDeriv 4 ψ x * (φ : ℝ → ℝ) x) := by
    rw [integral_add _ (iψ4.const_mul c₂),
      integral_add iψ0 (iψ2.const_mul c), integral_const_mul c, integral_const_mul c₂]
    exact iψ0.add (iψ2.const_mul c)
  have hL2 : ∫ x : ℝ, (v x * (φ : ℝ → ℝ) x - b * (iteratedDeriv 2 v x * (φ : ℝ → ℝ) x) +
      b₂ * (iteratedDeriv 4 v x * (φ : ℝ → ℝ) x)) =
      (∫ x, v x * (φ : ℝ → ℝ) x) - b * (∫ x, iteratedDeriv 2 v x * (φ : ℝ → ℝ) x) +
      b₂ * (∫ x, iteratedDeriv 4 v x * (φ : ℝ → ℝ) x) := by
    rw [integral_add _ (iv4.const_mul b₂),
      integral_sub iv0 (iv2.const_mul b), integral_const_mul b, integral_const_mul b₂]
    exact iv0.sub (iv2.const_mul b)
  have hL : ∫ x : ℝ, (-ω * (v x - b * iteratedDeriv 2 v x + b₂ * iteratedDeriv 4 v x) +
        (ψ x + c * iteratedDeriv 2 ψ x + c₂ * iteratedDeriv 4 ψ x)) * (φ : ℝ → ℝ) x =
      (∫ x : ℝ, (ψ x * (φ : ℝ → ℝ) x + c * (iteratedDeriv 2 ψ x * (φ : ℝ → ℝ) x) +
        c₂ * (iteratedDeriv 4 ψ x * (φ : ℝ → ℝ) x))) -
      ω * (∫ x : ℝ, (v x * (φ : ℝ → ℝ) x - b * (iteratedDeriv 2 v x * (φ : ℝ → ℝ) x) +
        b₂ * (iteratedDeriv 4 v x * (φ : ℝ → ℝ) x))) := by
    rw [show (fun x : ℝ ↦ (-ω * (v x - b * iteratedDeriv 2 v x + b₂ * iteratedDeriv 4 v x) +
          (ψ x + c * iteratedDeriv 2 ψ x + c₂ * iteratedDeriv 4 ψ x)) * (φ : ℝ → ℝ) x) =
        fun x ↦ (ψ x * (φ : ℝ → ℝ) x + c * (iteratedDeriv 2 ψ x * (φ : ℝ → ℝ) x) +
          c₂ * (iteratedDeriv 4 ψ x * (φ : ℝ → ℝ) x)) -
          ω * (v x * (φ : ℝ → ℝ) x - b * (iteratedDeriv 2 v x * (φ : ℝ → ℝ) x) +
            b₂ * (iteratedDeriv 4 v x * (φ : ℝ → ℝ) x)) from funext fun x ↦ by ring,
      integral_sub _ _, integral_const_mul ω]
    · exact (iψ0.add (iψ2.const_mul c)).add (iψ4.const_mul c₂)
    · exact ((iv0.sub (iv2.const_mul b)).add (iv4.const_mul b₂)).const_mul ω
  rw [hL, hL1, hL2]; ring

/-- **Weak-to-classical Euler–Lagrange equivalence** (`\eqref{trav-eqs}`, lines 280–321): a
sufficiently regular pair `(ψ, v) ∈ H²(ℝ) × H²(ℝ)` with `ψ, v ∈ C⁴(ℝ)` is a weak traveling-wave
solution (`fderiv ℝ (J_ω F) (ψ, v) = 0`) if and only if `(ψ, v)` solves the coupled fifth-order
ordinary differential system `\eqref{trav-eqs}` pointwise on `ℝ`. -/
theorem isWeakTravelingWave_iff_classical {F : R4 → ℝ} (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0)
    {p q₁ q₂ C : ℝ} (hp : 0 < p)
    (hFa : ∀ w : R4, (p + 2) * radialDeriv F w ≤ radialDeriv (radialDeriv F) w)
    (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) (hC : 0 < C)
    (hFb : ∀ w : R4, ‖fderiv ℝ (fderiv ℝ F) w‖ ≤ C * (‖w‖ ^ q₁ + ‖w‖ ^ q₂))
    (a b c a₂ b₂ c₂ ω : ℝ) {ψ v : ℝ → ℝ} (hψ : ContDiff ℝ 4 ψ) (hv : ContDiff ℝ 4 v)
    (hψ0 : MemLp ψ 2 (volume : Measure ℝ)) (hψ1 : MemLp (deriv ψ) 2 (volume : Measure ℝ))
    (hψ2 : MemLp (deriv (deriv ψ)) 2 (volume : Measure ℝ))
    (hv0 : MemLp v 2 (volume : Measure ℝ)) (hv1 : MemLp (deriv v) 2 (volume : Measure ℝ))
    (hv2 : MemLp (deriv (deriv v)) 2 (volume : Measure ℝ)) :
    IsWeakTravelingWave a b c a₂ b₂ c₂ ω F
      (energyMk (TauCeti.h2OfContDiff (hψ.of_le (by norm_num)) hψ0 hψ1 hψ2)
        (TauCeti.h2OfContDiff (hv.of_le (by norm_num)) hv0 hv1 hv2)) ↔
    (∀ x : ℝ, -ω * (v x - b * iteratedDeriv 2 v x + b₂ * iteratedDeriv 4 v x) +
        (ψ x + c * iteratedDeriv 2 ψ x + c₂ * iteratedDeriv 4 ψ x) -
        H1Var F (ψ x) (deriv ψ x) (iteratedDeriv 2 ψ x) (v x) (deriv v x) (iteratedDeriv 2 v x) =
      0) ∧
    (∀ x : ℝ, -ω * (ψ x - b * iteratedDeriv 2 ψ x + b₂ * iteratedDeriv 4 ψ x) +
        (v x + a * iteratedDeriv 2 v x + a₂ * iteratedDeriv 4 v x) -
        H2Var F (ψ x) (deriv ψ x) (iteratedDeriv 2 ψ x) (v x) (deriv v x) (iteratedDeriv 2 v x) =
      0) := by
  let uψ := TauCeti.h2OfContDiff (hψ.of_le (by norm_num)) hψ0 hψ1 hψ2
  let uv := TauCeti.h2OfContDiff (hv.of_le (by norm_num)) hv0 hv1 hv2
  let u := energyMk uψ uv
  let E₁ : ℝ → ℝ := fun x ↦ -ω * (v x - b * iteratedDeriv 2 v x + b₂ * iteratedDeriv 4 v x) +
    (ψ x + c * iteratedDeriv 2 ψ x + c₂ * iteratedDeriv 4 ψ x) -
    H1Var F (ψ x) (deriv ψ x) (iteratedDeriv 2 ψ x) (v x) (deriv v x) (iteratedDeriv 2 v x)
  let E₂ : ℝ → ℝ := fun x ↦ -ω * (ψ x - b * iteratedDeriv 2 ψ x + b₂ * iteratedDeriv 4 ψ x) +
    (v x + a * iteratedDeriv 2 v x + a₂ * iteratedDeriv 4 v x) -
    H2Var F (ψ x) (deriv ψ x) (iteratedDeriv 2 ψ x) (v x) (deriv v x) (iteratedDeriv 2 v x)
  have h2eq : ∀ f : ℝ → ℝ, iteratedDeriv 2 f = deriv (deriv f) := fun f ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  obtain ⟨hH1_cont, hH2_cont⟩ :=
    continuous_HVar_comp hF (hψ.of_le (by norm_num)) (hv.of_le (by norm_num))
  have hlin_cont : ∀ {f g : ℝ → ℝ} (c₀ c₂₀ : ℝ), ContDiff ℝ 4 f → ContDiff ℝ 4 g →
      Continuous (fun x : ℝ ↦ -ω * (g x - b * iteratedDeriv 2 g x + b₂ * iteratedDeriv 4 g x) +
        (f x + c₀ * iteratedDeriv 2 f x + c₂₀ * iteratedDeriv 4 f x)) := fun c₀ c₂₀ hf hg ↦
    (continuous_const.mul ((hg.continuous.sub (continuous_const.mul
      (hg.continuous_iteratedDeriv (m := 2) (by norm_num)))).add (continuous_const.mul
      (hg.continuous_iteratedDeriv (m := 4) (by norm_num))))).add ((hf.continuous.add
      (continuous_const.mul (hf.continuous_iteratedDeriv (m := 2) (by norm_num)))).add
      (continuous_const.mul (hf.continuous_iteratedDeriv (m := 4) (by norm_num))))
  have hE1_cont : Continuous E₁ := (hlin_cont c c₂ hψ hv).sub hH1_cont
  have hE2_cont : Continuous E₂ := (hlin_cont a a₂ hv hψ).sub hH2_cont
  have htest : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      let w := TauCeti.Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ))
        (Omega := (⊤ : Opens ℝ)) (p := (2 : ℝ≥0∞)) 2 φ
      fderiv ℝ (Jω a b c a₂ b₂ c₂ ω F) u (energyMk w 0) = ∫ x : ℝ, E₁ x * (φ : ℝ → ℝ) x ∧
      fderiv ℝ (Jω a b c a₂ b₂ c₂ ω F) u (energyMk 0 w) = ∫ x : ℝ, E₂ x * (φ : ℝ → ℝ) x := by
    intro φ w
    have hB1 := bω_ofTestFunction_fst_eq a b c a₂ b₂ c₂ ω hψ hv hψ0 hψ1 hψ2 hv0 hv1 hv2 φ
    have hB2 : Bω a b c a₂ b₂ c₂ ω (energyMk uψ uv) (energyMk 0 w) =
        ∫ x : ℝ, (-ω * (ψ x - b * iteratedDeriv 2 ψ x + b₂ * iteratedDeriv 4 ψ x) +
          (v x + a * iteratedDeriv 2 v x + a₂ * iteratedDeriv 4 v x)) * (φ : ℝ → ℝ) x := by
      have hswap : Bω a b c a₂ b₂ c₂ ω (energyMk uψ uv) (energyMk 0 w) =
          Bω c b a c₂ b₂ a₂ ω (energyMk uv uψ) (energyMk w 0) := by
        rw [Bω_def, energyMk_fst, energyMk_snd, energyMk_fst, energyMk_snd]
        rw [Bω_def, energyMk_fst, energyMk_snd, energyMk_fst, energyMk_snd]
        simp only [map_zero, inner_zero_right]; ring
      exact hswap.trans (bω_ofTestFunction_fst_eq c b a c₂ b₂ a₂ ω hv hψ hv0 hv1 hv2
        hψ0 hψ1 hψ2 φ)
    obtain ⟨hw0, hw1, _⟩ := ofTestFunction_h2_ae φ
    have hz0 : (h2ValueL (0 : H2R) : ℝ → ℝ) =ᵐ[volume] (0 : ℝ → ℝ) :=
      map_zero h2ValueL ▸ Lp.coeFn_zero ℝ 2 volume
    have hz1 : (h2DerivL (0 : H2R) : ℝ → ℝ) =ᵐ[volume] deriv (0 : ℝ → ℝ) := by
      rw [map_zero, deriv_zero]; exact Lp.coeFn_zero ℝ 2 volume
    have hK_pair : ∀ (φ₁ φ₂ : ℝ → ℝ) (w₁ w₂ : H2R),
        ContDiff ℝ 1 φ₁ → ContDiff ℝ 1 φ₂ → HasCompactSupport φ₁ → HasCompactSupport φ₂ →
        (h2ValueL w₁ : ℝ → ℝ) =ᵐ[volume] φ₁ → (h2DerivL w₁ : ℝ → ℝ) =ᵐ[volume] deriv φ₁ →
        (h2ValueL w₂ : ℝ → ℝ) =ᵐ[volume] φ₂ → (h2DerivL w₂ : ℝ → ℝ) =ᵐ[volume] deriv φ₂ →
        ∫ x : ℝ, fderiv ℝ F (jet1 u x) (jet1 (energyMk w₁ w₂) x) =
          ∫ x : ℝ, (H1Var F (ψ x) (deriv ψ x) (iteratedDeriv 2 ψ x)
              (v x) (deriv v x) (iteratedDeriv 2 v x) * φ₁ x +
            H2Var F (ψ x) (deriv ψ x) (iteratedDeriv 2 ψ x)
              (v x) (deriv v x) (iteratedDeriv 2 v x) * φ₂ x) :=
      fun φ₁ φ₂ w₁ w₂ h1 h2 hs1 hs2 hv1' hd1' hv2' hd2' ↦ by
        have hae : (fun x : ℝ ↦ fderiv ℝ F (jet1 u x) (jet1 (energyMk w₁ w₂) x)) =ᵐ[volume]
            fun x : ℝ ↦ fderiv ℝ F (WithLp.toLp 2 ![ψ x, deriv ψ x, v x, deriv v x])
              (WithLp.toLp 2 ![φ₁ x, deriv φ₁ x, φ₂ x, deriv φ₂ x]) := by
          filter_upwards [TauCeti.h2ValueL_h2OfContDiff_ae (hψ.of_le (by norm_num)) hψ0 hψ1 hψ2,
            TauCeti.h2DerivL_h2OfContDiff_ae (hψ.of_le (by norm_num)) hψ0 hψ1 hψ2,
            TauCeti.h2ValueL_h2OfContDiff_ae (hv.of_le (by norm_num)) hv0 hv1 hv2,
            TauCeti.h2DerivL_h2OfContDiff_ae (hv.of_le (by norm_num)) hv0 hv1 hv2,
            hv1', hd1', hv2', hd2'] with x a1 a2 a3 a4 b1 b2 b3 b4
          dsimp only [u, uψ, uv]
          rw [jet1_def, jet1_def, energyMk_fst, energyMk_snd, energyMk_fst, energyMk_snd,
            a1, a2, a3, a4, b1, b2, b3, b4]
        rw [integral_congr_ae hae, integral_fderiv_F_eq_H1Var_H2Var hF (hψ.of_le (by norm_num))
          (hv.of_le (by norm_num)) h1 h2 hs1 hs2]
        simp_rw [h2eq]
    have hi_sub : ∀ {L H : ℝ → ℝ}, Continuous L → Continuous H →
        ∫ x, (L x - H x) * (φ : ℝ → ℝ) x =
          (∫ x, L x * (φ : ℝ → ℝ) x) - ∫ x, H x * (φ : ℝ → ℝ) x := fun hL hH ↦
      (integral_congr_ae (Eventually.of_forall fun x ↦ by ring)).trans (integral_sub
        ((hL.mul φ.contDiff.continuous).integrable_of_hasCompactSupport
          φ.hasCompactSupport.mul_left)
        ((hH.mul φ.contDiff.continuous).integrable_of_hasCompactSupport
          φ.hasCompactSupport.mul_left))
    have hφ1 : ContDiff ℝ 1 (φ : ℝ → ℝ) :=
      φ.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
    refine ⟨?_, ?_⟩
    · have hK1 := hK_pair (φ : ℝ → ℝ) (0 : ℝ → ℝ) w 0 hφ1 contDiff_const φ.hasCompactSupport
        HasCompactSupport.zero hw0 hw1 hz0 hz1
      simp only [Pi.zero_apply, mul_zero, add_zero] at hK1
      rw [fderiv_Jω_apply hF hp hFa hq₁ hq₁₂ hC hFb hF0 a b c a₂ b₂ c₂ ω u (energyMk w 0),
        hB1, hK1, ← hi_sub (hlin_cont c c₂ hψ hv) hH1_cont]
    · have hK2 := hK_pair (0 : ℝ → ℝ) (φ : ℝ → ℝ) 0 w contDiff_const hφ1
        HasCompactSupport.zero φ.hasCompactSupport hz0 hz1 hw0 hw1
      simp only [Pi.zero_apply, mul_zero, zero_add] at hK2
      rw [fderiv_Jω_apply hF hp hFa hq₁ hq₁₂ hC hFb hF0 a b c a₂ b₂ c₂ ω u (energyMk 0 w),
        hB2, hK2, ← hi_sub (hlin_cont a a₂ hv hψ) hH2_cont]
  constructor
  · intro hweak; rw [isWeakTravelingWave_def] at hweak
    exact ⟨fun x₀ ↦ eq_zero_of_continuous_integral_testFunction_mul_eq_zero hE1_cont
        (fun φ ↦ by rw [← (htest φ).1, hweak, zero_apply]) x₀,
      fun x₀ ↦ eq_zero_of_continuous_integral_testFunction_mul_eq_zero hE2_cont
        (fun φ ↦ by rw [← (htest φ).2, hweak, zero_apply]) x₀⟩
  · rintro ⟨h1, h2⟩; rw [isWeakTravelingWave_def]
    have hd := TauCeti.Wkp.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure ℝ))
      (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top 2
    have hmk_cont : Continuous (fun p : H2R × H2R ↦ energyMk p.1 p.2) :=
      Metric.continuous_iff.mpr fun p ε hε ↦ ⟨ε / 2, half_pos hε, fun q hq ↦ by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff] at hq
        rw [dist_eq_norm, ← energyMk_sub]
        have hsq : ‖energyMk (q.1 - p.1) (q.2 - p.2)‖ ^ 2 < ε ^ 2 := by
          rw [norm_sq_energySpace, energyMk_fst, energyMk_snd]
          nlinarith [norm_nonneg (q.1 - p.1), norm_nonneg (q.2 - p.2), hq.1, hq.2]
        nlinarith [norm_nonneg (energyMk (q.1 - p.1) (q.2 - p.2)), hε]⟩
    have hzero_on : ∀ (g : H2R → EnergySpace), Continuous g →
        (∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), fderiv ℝ (Jω a b c a₂ b₂ c₂ ω F) u
          (g (TauCeti.Wkp.ofTestFunctionₗ (mu := (volume : Measure ℝ))
            (Omega := (⊤ : Opens ℝ)) (p := (2 : ℝ≥0∞)) 2 φ)) = 0) →
        ∀ w : H2R, fderiv ℝ (Jω a b c a₂ b₂ c₂ ω F) u (g w) = 0 := fun g hg hφ ↦
      congrFun (((fderiv ℝ (Jω a b c a₂ b₂ c₂ ω F) u).continuous.comp hg).ext_on
        hd continuous_zero (by rintro _ ⟨φ, rfl⟩; exact hφ φ))
    have hfst := hzero_on (fun w ↦ energyMk w 0)
      (hmk_cont.comp (continuous_id.prodMk continuous_const)) fun φ ↦ by
        rw [(htest φ).1]; dsimp only [E₁]; simp_rw [h1, zero_mul, integral_zero]
    have hsnd := hzero_on (fun w ↦ energyMk 0 w)
      (hmk_cont.comp (continuous_const.prodMk continuous_id)) fun φ ↦ by
        rw [(htest φ).2]; dsimp only [E₂]; simp_rw [h2, zero_mul, integral_zero]
    ext h; have hsplit : h = energyMk h.fst 0 + energyMk 0 h.snd := energySpace_ext
      (by rw [← energyMk_add, energyMk_fst, add_zero])
      (by rw [← energyMk_add, energyMk_snd, zero_add])
    rw [hsplit, map_add, hfst h.fst, hsnd h.snd, add_zero, zero_apply]

end Papers.arxiv_2502_15106

