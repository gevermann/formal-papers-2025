module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.ScoreProjectionBounds

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-!
# Uniform Score Projection, Tangent Projector Limit, and Vanishing-Density Erratum

Formalizes Section 3 Theorem 1 (`thm:uniformScoreProjectionJacobian`), Section 3 Corollary 2,
the unit-circle uniform-measure non-vacuity witness, and the $\mathbb{S}^1$ vanishing-density
erratum counterexample from `arXiv:2509.23357v2` inside `namespace Papers.«arxiv-2509.23357»`
under standard Lean axioms.

## Main declarations

- `uniformScoreProjectionJacobian`, `uniformScoreProjectionJacobian_tweedie`,
  `projUniformApprox_of_scoreUniformApprox`: repaired Section 3 Theorem 1 under strict positivity
  $\rho > 0$ on $\mathcal{M}$ and its `ProjUniformApprox` / `ScoreUniformApprox` bridge.
- `tendsto_scoreProjector_tangentProj`: Section 3 Corollary 2,
  $P_\sigma(x) \to \mathrm{P}_{\mathrm{T}_x\mathcal{M}}$ as $\sigma \to 0^+$ for $x \in
  \mathcal{M}$.
- `manifoldVolume_unitCircle_univ`, `unitCircleUniformMeasure`,
  `isProbabilityMeasure_unitCircleUniformMeasure`, `hasSmoothManifoldDensity_unitCircle_uniform`,
  `unitCircle_uniformScoreProjection_witness`: unit-circle uniform measure and joint witness.
- `unitCircleVanishingDensity`, `unitCircleVanishingMeasure`,
  `erratum_uniformScoreProjection_vanishingDensity`: counterexample on $\mathbb{S}^1$ with
  $\rho_0(y) = (2\pi)^{-1}(1 - y_0)$ and $\mathrm{supp}\,\mu_0 = \mathbb{S}^1$ where
  $\rho_0(1, 0) = 0$ and $\langle e_2, P_\sigma(e_1) e_2\rangle \ge 2 \neq 1$, refuting Theorem 1
  and Corollary 2 without $\forall p \in \mathcal{M},\ 0 < \rho(p)$
  (`iclr2026_conference_camera.tex:497,2028`).
-/

public section

namespace Papers.arxiv_2509_23357

open Asymptotics Filter Function Manifold MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient Manifold Matrix NNReal RealInnerProductSpace Topology

noncomputable section

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev E2 (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-! ### 1. Monotonicity, Tail Decay, Derivative Bounds, and Uniform Monge-Chart Setup -/

private lemma laplaceFirstOrderError_nonneg {k : ℕ} {det r c Δ C lamMin f0 n1 σ : ℝ}
    (hC : 0 ≤ C) (hn1 : 0 ≤ n1) (hσ : 0 < σ) :
    0 ≤ laplaceFirstOrderError k det r c Δ C lamMin f0 n1 σ := by
  rw [laplaceFirstOrderError_def]; have := gaussianNormConst_pos k hσ.ne'
  have := gaussianTailG0_nonneg k (Real.sqrt lamMin * min (r / σ) |Real.log σ|); positivity

private lemma laplaceSecondOrderError_nonneg {k : ℕ} {det r c Δ C lamMin mH n1 σ : ℝ}
    (hdet : 0 ≤ det) (hC : 0 ≤ C) (hmH : 0 ≤ mH) (hn1 : 0 ≤ n1) (hσ : 0 < σ) :
    0 ≤ laplaceSecondOrderError k det r c Δ C lamMin mH n1 σ := by
  rw [laplaceSecondOrderError_def]; have := gaussianNormConst_pos (2 * k) hσ.ne'
  have := gaussianTailG0_nonneg k (Real.sqrt lamMin * min (r / σ) |Real.log σ|)
  have := gaussianTailG2_nonneg k (Real.sqrt lamMin * min (r / σ) |Real.log σ|); positivity

private lemma laplaceFirstOrderError_mono {k : ℕ}
    {det₁ det₂ r c Δ C lamMin f₁ f₂ n₁ n₂ σ : ℝ}
    (hdet : det₁ ≤ det₂) (hC : 0 ≤ C) (hf : |f₁| ≤ f₂) (hn₁ : 0 ≤ n₁) (hn : n₁ ≤ n₂)
    (hσ : 0 < σ) :
    laplaceFirstOrderError k det₁ r c Δ C lamMin f₁ n₁ σ ≤
      laplaceFirstOrderError k det₂ r c Δ C lamMin f₂ n₂ σ := by
  have := gaussianNormConst_pos k hσ.ne'; have hf₂ : 0 ≤ f₂ := (abs_nonneg f₁).trans hf
  have := gaussianTailG0_nonneg k (Real.sqrt lamMin * min (r / σ) |Real.log σ|)
  have : 0 ≤ 2 * C * σ * |Real.log σ| ^ 3 +
      gaussianTailG0 k (Real.sqrt lamMin * min (r / σ) |Real.log σ|) := by positivity
  simp only [laplaceFirstOrderError_def, abs_of_nonneg hf₂]; gcongr

private lemma laplaceSecondOrderError_mono {k : ℕ}
    {det₁ det₂ r c Δ C lamMin m₁ m₂ n₁ n₂ σ : ℝ}
    (hdet₁ : 0 ≤ det₁) (hdet : det₁ ≤ det₂) (hC : 0 ≤ C)
    (hm : m₁ ≤ m₂) (hn₁ : 0 ≤ n₁) (hn : n₁ ≤ n₂) (hσ : 0 < σ) :
    laplaceSecondOrderError k det₁ r c Δ C lamMin m₁ n₁ σ ≤
      laplaceSecondOrderError k det₂ r c Δ C lamMin m₂ n₂ σ := by
  have := gaussianNormConst_pos (2 * k) hσ.ne'; have hdet₂ : 0 ≤ det₂ := hdet₁.trans hdet
  have := gaussianTailG0_nonneg k (Real.sqrt lamMin * min (r / σ) |Real.log σ|)
  have := gaussianTailG2_nonneg k (Real.sqrt lamMin * min (r / σ) |Real.log σ|)
  have : 0 ≤ 4 * Real.sqrt 2 * (k : ℝ) * C * σ * |Real.log σ| ^ 3 +
      gaussianTailG2 k (Real.sqrt lamMin * min (r / σ) |Real.log σ|) +
      (k : ℝ) * gaussianTailG0 k (Real.sqrt lamMin * min (r / σ) |Real.log σ|) := by positivity
  simp only [laplaceSecondOrderError_def]; gcongr

private lemma tendsto_mul_abs_log_cube_zero :
    Tendsto (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) (𝓝[>] 0) (𝓝 0) := by
  have h64 : Tendsto (fun σ : ℝ ↦ 64 * σ ^ ((1 : ℝ) / 4)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (fun σ : ℝ ↦ 64 * σ ^ ((1 : ℝ) / 4)) 0 := continuousAt_const.mul
      (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inr (by norm_num)))
    simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 4 ≠ 0)] using
      h0.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h64
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun σ hσ ↦
      mul_nonneg hσ.1.le (pow_nonneg (abs_nonneg _) 3))
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun σ hσ ↦
      mul_abs_log_cube_le_rpow_quarter hσ.1 hσ.2)

private lemma inv_pow_mul_exp_neg_div_isBigO (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (fun σ : ℝ ↦ (σ ^ m)⁻¹ * Real.exp (-δ / (2 * σ ^ 2))) =O[𝓝[>] (0 : ℝ)]
      (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) := by
  let N : ℕ := m + 1; let B : ℝ := (Nat.factorial N : ℝ) * (2 / δ) ^ N
  refine IsBigO.of_bound B ?_
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with σ hσ
  have hσ_pos := hσ.1; have hσ_lt1 := hσ.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  set u : ℝ := δ / (2 * σ ^ 2); have hu_pos : 0 < u := div_pos hδ (by positivity)
  have hfac : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hexp_neg : Real.exp (-u) ≤ B * (σ ^ 2) ^ N := by
    rw [Real.exp_neg]; refine (inv_anti₀ (div_pos (pow_pos hu_pos N) hfac)
      (Real.pow_div_factorial_le_exp u hu_pos.le N)).trans_eq ?_
    dsimp [u, B]; rw [inv_div, div_pow, div_pow, mul_pow]; field_simp [hδ.ne', hσ_pos.ne', hfac.ne']
  have hpow : (σ ^ m)⁻¹ * (σ ^ 2) ^ N = σ ^ (m + 2) := by
    rw [← pow_mul, show 2 * N = m + (m + 2) by dsimp [N]; omega, pow_add]; field_simp [hσ_pos.ne']
  have hlog_ge : 1 ≤ |Real.log σ| ^ 3 := one_le_pow₀ (by
    linarith [neg_le_abs (Real.log σ),
      (show Real.log σ < -1 by simpa [Real.log_exp] using Real.log_lt_log hσ_pos hσ.2)])
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (σ ^ m)⁻¹ * Real.exp (-δ / (2 * σ ^ 2))
      = (σ ^ m)⁻¹ * Real.exp (-u) := by dsimp [u]; rw [← neg_div]
    _ ≤ (σ ^ m)⁻¹ * (B * (σ ^ 2) ^ N) := mul_le_mul_of_nonneg_left hexp_neg (by positivity)
    _ = B * σ ^ (m + 2) := by rw [← mul_assoc, mul_comm (σ ^ m)⁻¹ B, mul_assoc, hpow]
    _ ≤ B * (σ * |Real.log σ| ^ 3) := mul_le_mul_of_nonneg_left
        (((pow_le_pow_of_le_one hσ_pos.le hσ_lt1.le (by omega)).trans_eq (pow_one σ)).trans
          (le_mul_of_one_le_right hσ_pos.le hlog_ge)) (by positivity)

private lemma opNorm_prodHessianMatrix_le {k : ℕ} {f : E2 k → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ‖fderiv ℝ (fderiv ℝ f) (0, 0)‖ ≤ C) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (prodHessianMatrix f (0, 0))‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  set Av := Matrix.toEuclideanCLM (𝕜 := ℝ) (prodHessianMatrix f (0, 0)) v
  by_cases hAv : Av = 0; · rw [hAv, norm_zero]; positivity
  have hpe : ∀ u : EuclideanSpace ℝ (Fin k ⊕ Fin k),
      ‖EuclideanSpace.sumEquivProd (𝕜 := ℝ) u‖ ≤ ‖u‖ := fun u ↦ by
    have hsq : ‖u‖ ^ 2 = ‖(EuclideanSpace.sumEquivProd (𝕜 := ℝ) u).1‖ ^ 2 +
        ‖(EuclideanSpace.sumEquivProd (𝕜 := ℝ) u).2‖ ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]; rfl
    rw [Prod.norm_def, ← Real.sqrt_sq (norm_nonneg u), hsq]
    exact max_le (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
  have hsq : ‖Av‖ * ‖Av‖ ≤ C * ‖v‖ * ‖Av‖ := by
    rw [← sq, ← real_inner_self_eq_norm_sq Av]
    have h1 := inner_prodHessianMatrix_toEuclideanLin f (0, 0)
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) Av) (EuclideanSpace.sumEquivProd (𝕜 := ℝ) v)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at h1
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)] at h1; change ⟪Av, Av⟫ = _ at h1; rw [h1]
    have h2 : ‖fderiv ℝ (fderiv ℝ f) (0, 0) (EuclideanSpace.sumEquivProd (𝕜 := ℝ) Av)
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) v)‖ ≤ C * ‖Av‖ * ‖v‖ :=
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hf (norm_nonneg _))) (norm_nonneg _))).trans
        (by gcongr <;> exact hpe _)
    exact ((le_abs_self _).trans h2).trans_eq (by ring)
  exact le_of_mul_le_mul_right hsq (norm_pos_iff.mpr hAv)

private lemma mul_c2_bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (hU : IsOpen U) {u v : X → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    {Mu0 Mu1 Mu2 Mv0 Mv1 Mv2 : ℝ} (hMu0 : 0 ≤ Mu0) (hMu1 : 0 ≤ Mu1) (hMu2 : 0 ≤ Mu2)
    (hMv0 : 0 ≤ Mv0) (hMv1 : 0 ≤ Mv1) (hMv2 : 0 ≤ Mv2)
    (hu0 : ∀ z ∈ U, |u z| ≤ Mu0) (hu1 : ∀ z ∈ U, ‖fderiv ℝ u z‖ ≤ Mu1)
    (hu2 : ∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ Mu2)
    (hv0 : ∀ z ∈ U, |v z| ≤ Mv0) (hv1 : ∀ z ∈ U, ‖fderiv ℝ v z‖ ≤ Mv1)
    (hv2 : ∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ v) z‖ ≤ Mv2) :
    ∀ z ∈ U, |u z * v z| ≤ Mu0 * Mv0 ∧ ‖fderiv ℝ (u * v) z‖ ≤ Mu0 * Mv1 + Mv0 * Mu1 ∧
      ‖fderiv ℝ (fderiv ℝ (u * v)) z‖ ≤ Mu0 * Mv2 + Mv0 * Mu2 + 2 * Mu1 * Mv1 := fun z hz ↦ by
  have hua := hu.contDiffAt (hU.mem_nhds hz); have hva := hv.contDiffAt (hU.mem_nhds hz)
  refine ⟨by rw [abs_mul]; exact mul_le_mul (hu0 z hz) (hv0 z hz) (abs_nonneg _) hMu0, ?_, ?_⟩
  · rw [((hua.differentiableAt (by decide)).hasFDerivAt.mul
      (hva.differentiableAt (by decide)).hasFDerivAt).fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (hu0 z hz) (hv1 z hz) (norm_nonneg _) hMu0
    · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul (hv0 z hz) (hu1 z hz) (norm_nonneg _) hMv0
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
    rw [Real.norm_eq_abs, TauCeti.fderiv_fderiv_mul_apply hua hva a b]
    have hn : ∀ (f : X → ℝ) (Mf : ℝ) (w : X),
        ‖fderiv ℝ f z‖ ≤ Mf → |fderiv ℝ f z w| ≤ Mf * ‖w‖ := fun _ _ w hf ↦
      (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg w))
    have hbn : ∀ (f : X → ℝ) (Mf : ℝ),
        ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ Mf → |fderiv ℝ (fderiv ℝ f) z a b| ≤ Mf * ‖a‖ * ‖b‖ :=
      fun _ _ hf ↦ (ContinuousLinearMap.le_opNorm _ b).trans
        (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ a).trans
          (mul_le_mul_of_nonneg_right hf (norm_nonneg a))) (norm_nonneg b))
    have h1 := mul_le_mul (hu0 z hz) (hbn v Mv2 (hv2 z hz)) (abs_nonneg _) hMu0
    have h2 := mul_le_mul (hv0 z hz) (hbn u Mu2 (hu2 z hz)) (abs_nonneg _) hMv0
    have h3 := mul_le_mul (hn u Mu1 a (hu1 z hz)) (hn v Mv1 b (hv1 z hz))
      (abs_nonneg _) (by positivity)
    have h4 := mul_le_mul (hn v Mv1 a (hv1 z hz)) (hn u Mu1 b (hu1 z hz))
      (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h1 h2 h3 h4
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)).trans_eq (by ring)

private lemma iter2_eq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (z : X) :
    ‖iteratedFDeriv ℝ 2 f z‖ = ‖fderiv ℝ (fderiv ℝ f) z‖ := by
  rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ), norm_iteratedFDeriv_one]

private lemma iter3_eq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (z : X) :
    ‖iteratedFDeriv ℝ 3 f z‖ = ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ := by
  rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ), iter2_eq]

private lemma abs_coord_sub {d : ℕ} (y x : E d) (l : Fin d) : |y l - x l| ≤ ‖y - x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) l

private lemma uniform_barF2_and_rem_bounds {d k : ℕ}
    {V : Set (E k)} (hV_open : IsOpen V) {r η M_bound R_ext M_lam0 M_lam1 M_lam2 : ℝ}
    (hη : 0 < η) (hηr : η ≤ r) (hball : Metric.ball (0 : E k) r ⊆ V)
    (hMb : 0 ≤ M_bound) (hR : 0 ≤ R_ext) (hL0 : 0 ≤ M_lam0) (hL1 : 0 ≤ M_lam1) (hL2 : 0 ≤ M_lam2)
    {ψ : E k → E d} (hψ_cd : ContDiffOn ℝ 3 ψ V)
    (hψ_bnd : ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ z ∈ V, ‖iteratedFDeriv ℝ m ψ z‖ ≤ M_bound)
    {lam : E k → ℝ} (hlam_cd : ContDiffOn ℝ 2 lam V)
    (hlam_bnd : ∀ z ∈ V, |lam z| ≤ M_lam0 ∧ ‖fderiv ℝ lam z‖ ≤ M_lam1 ∧
      ‖fderiv ℝ (fderiv ℝ lam) z‖ ≤ M_lam2)
    {x : E d} (hψx : ∀ z ∈ V, ‖ψ z - x‖ ≤ R_ext) :
    let M_u0 := M_lam0 * R_ext; let M_u1 := M_lam0 * M_bound + R_ext * M_lam1
    let M_u2 := M_lam0 * M_bound + R_ext * M_lam2 + 2 * M_lam1 * M_bound
    let M_a0 := M_u0 * M_lam0; let M_a1 := M_u0 * M_lam1 + M_lam0 * M_u1
    let M_a2 := M_u0 * M_lam2 + M_lam0 * M_u2 + 2 * M_u1 * M_lam1
    let C_f2 := M_a0 * (2 * M_bound) / 6 + M_a1 * (2 * M_bound) / 2 + M_a2 * (2 * M_bound)
    let M_H0 := M_a0 * (2 * M_bound) + 2 * M_a1 * (2 * M_bound)
    (∀ z ∈ Metric.ball (0 : E k) η, |laplaceFirstRemainder lam z| ≤ M_lam1 * ‖z‖) ∧
    (∀ l : Fin d, ∀ z ∈ Metric.ball (0 : E k) η,
      |laplaceFirstRemainder (fun z ↦ lam z * (ψ z l - x l)) z| ≤ M_u1 * ‖z‖) ∧
    (∀ j l : Fin d, ∀ z : E2 k, Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) < η →
      |laplaceSecondRemainder (barF2 ψ lam x j l) z| ≤
        C_f2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ ((3 : ℝ) / 2)) ∧
    (∀ j l : Fin d, ‖fderiv ℝ (fderiv ℝ (barF2 ψ lam x j l)) (0, 0)‖ ≤ M_H0) := by
  intro M_u0 M_u1 M_u2 M_a0 M_a1 M_a2 C_f2 M_H0
  have hBηV : Metric.ball (0 : E k) η ⊆ V := (Metric.ball_subset_ball hηr).trans hball
  have hVV : IsOpen (V ×ˢ V) := hV_open.prod hV_open
  have h00VV : ((0 : E k), (0 : E k)) ∈ V ×ˢ V :=
    mk_mem_prod (hBηV (Metric.mem_ball_self hη)) (hBηV (Metric.mem_ball_self hη))
  have hcoord : ∀ l : Fin d, ContDiffOn ℝ 3 (fun z : E k ↦ ψ z l - x l) V ∧
      ∀ z ∈ V, |ψ z l - x l| ≤ R_ext ∧
        ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ‖iteratedFDeriv ℝ m (fun w ↦ ψ w l - x l) z‖ ≤ M_bound :=
    fun l ↦ by
      let L : E d →L[ℝ] ℝ := EuclideanSpace.proj l
      have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        rw [one_mul]; exact PiLp.norm_apply_le v l
      refine ⟨(L.contDiff.contDiffOn.comp hψ_cd (mapsTo_image _ _)).sub contDiffOn_const,
        fun z hz ↦ ⟨(abs_coord_sub (ψ z) x l).trans (hψx z hz), fun m hm1 hm3 ↦ ?_⟩⟩
      have hψ_at : ContDiffAt ℝ (m : ℕ) ψ z :=
        (hψ_cd.contDiffAt (hV_open.mem_nhds hz)).of_le (by exact_mod_cast hm3)
      have heq : iteratedFDeriv ℝ m (fun w ↦ ψ w l - x l) z = iteratedFDeriv ℝ m (L ∘ ψ) z := by
        change iteratedFDeriv ℝ m ((L ∘ ψ) - fun _ ↦ x l) z = _
        rw [iteratedFDeriv_sub_apply (L.contDiff.contDiffAt.comp z hψ_at) contDiffAt_const,
          congrFun (iteratedFDeriv_const_of_ne (by omega : m ≠ 0) (x l)) z, Pi.zero_apply,
          sub_zero]
      rw [heq, L.iteratedFDeriv_comp_left hψ_at le_rfl]
      exact ((L.norm_compContinuousMultilinearMap_le _).trans
        ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (one_mul _))).trans
        (hψ_bnd m hm1 hm3 z hz)
  have hf1_bnds : ∀ l : Fin d, ContDiffOn ℝ 2 (fun z : E k ↦ lam z * (ψ z l - x l)) V ∧
      ∀ z ∈ V, |lam z * (ψ z l - x l)| ≤ M_u0 ∧
        ‖fderiv ℝ (fun w ↦ lam w * (ψ w l - x l)) z‖ ≤ M_u1 ∧
        ‖fderiv ℝ (fderiv ℝ (fun w ↦ lam w * (ψ w l - x l))) z‖ ≤ M_u2 := fun l ↦
    ⟨hlam_cd.mul ((hcoord l).1.of_le (by norm_num)),
      mul_c2_bounds hV_open hlam_cd ((hcoord l).1.of_le (by norm_num)) hL0 hL1 hL2 hR hMb hMb
        (fun z hz ↦ (hlam_bnd z hz).1) (fun z hz ↦ (hlam_bnd z hz).2.1)
        (fun z hz ↦ (hlam_bnd z hz).2.2) (fun z hz ↦ ((hcoord l).2 z hz).1)
        (fun z hz ↦ by
          rw [← norm_iteratedFDeriv_one]; exact ((hcoord l).2 z hz).2 1 (by decide) (by decide))
        (fun z hz ↦ by
          rw [← iter2_eq]; exact ((hcoord l).2 z hz).2 2 (by decide) (by decide))⟩
  have hcomp_f1 : ∀ {g : E k → ℝ} {M1 M2 : ℝ},
      (∀ z ∈ V, ‖fderiv ℝ g z‖ ≤ M1 ∧ ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M2) →
      (∀ z ∈ V ×ˢ V, ‖fderiv ℝ (g ∘ Prod.fst) z‖ ≤ M1 ∧
          ‖fderiv ℝ (fderiv ℝ (g ∘ Prod.fst)) z‖ ≤ M2) ∧
      (∀ z ∈ V ×ˢ V, ‖fderiv ℝ (g ∘ Prod.snd) z‖ ≤ M1 ∧
          ‖fderiv ℝ (fderiv ℝ (g ∘ Prod.snd)) z‖ ≤ M2) := fun hg ↦
    ⟨fun z hz ↦ ⟨by
        rw [← norm_iteratedFDeriv_one]; exact (TauCeti.norm_iteratedFDeriv_comp_fst_le z).trans
          (by rw [norm_iteratedFDeriv_one]; exact (hg z.1 hz.1).1),
      by rw [← iter2_eq]; exact (TauCeti.norm_iteratedFDeriv_comp_fst_le z).trans
          (by rw [iter2_eq]; exact (hg z.1 hz.1).2)⟩,
     fun z hz ↦ ⟨by
        rw [← norm_iteratedFDeriv_one]; exact (TauCeti.norm_iteratedFDeriv_comp_snd_le z).trans
          (by rw [norm_iteratedFDeriv_one]; exact (hg z.2 hz.2).1),
      by rw [← iter2_eq]; exact (TauCeti.norm_iteratedFDeriv_comp_snd_le z).trans
          (by rw [iter2_eq]; exact (hg z.2 hz.2).2)⟩⟩
  have hpair : ∀ j l : Fin d,
      (∀ z : E2 k, Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) < η →
        |laplaceSecondRemainder (barF2 ψ lam x j l) z| ≤
          C_f2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ ((3 : ℝ) / 2)) ∧
      ‖fderiv ℝ (fderiv ℝ (barF2 ψ lam x j l)) (0, 0)‖ ≤ M_H0 := fun j l ↦ by
    let u : E k → ℝ := fun z ↦ lam z * (ψ z j - x j)
    let vl : E k → ℝ := fun z ↦ ψ z l - x l
    let a : E2 k → ℝ := fun z ↦ lam z.1 * lam z.2 * (ψ z.1 j - x j)
    let b : E2 k → ℝ := fun z ↦ ψ z.1 l - ψ z.2 l
    have hprod_eq : barF2 ψ lam x j l = a * b := by
      ext w; simp only [barF2_def, Pi.mul_apply, a, b]; ring
    have hu1_cd : ContDiffOn ℝ 2 (u ∘ Prod.fst) (V ×ˢ V) :=
      (hf1_bnds j).1.comp contDiffOn_fst (fun _ hz ↦ hz.1)
    have hl2_cd : ContDiffOn ℝ 2 (lam ∘ Prod.snd) (V ×ˢ V) :=
      hlam_cd.comp contDiffOn_snd (fun _ hz ↦ hz.2)
    have ha_eq : a = (u ∘ Prod.fst) * (lam ∘ Prod.snd) := by
      ext z; simp only [a, u, Pi.mul_apply, comp_apply]; ring
    have hb_eq : b = vl ∘ Prod.fst - vl ∘ Prod.snd := by ext z; simp [b, vl]
    have hb1_cd : ContDiffOn ℝ 3 (vl ∘ Prod.fst) (V ×ˢ V) :=
      (hcoord l).1.comp contDiffOn_fst (fun _ hz ↦ hz.1)
    have hb2_cd : ContDiffOn ℝ 3 (vl ∘ Prod.snd) (V ×ˢ V) :=
      (hcoord l).1.comp contDiffOn_snd (fun _ hz ↦ hz.2)
    have ha_cd : ContDiffOn ℝ 2 a (V ×ˢ V) := ha_eq ▸ hu1_cd.mul hl2_cd
    have hb_cd : ContDiffOn ℝ 3 b (V ×ˢ V) := hb_eq ▸ hb1_cd.sub hb2_cd
    have hu1_d := (hcomp_f1 fun z hz ↦ ((hf1_bnds j).2 z hz).2).1
    have hl2_d := (hcomp_f1 fun z hz ↦ (hlam_bnd z hz).2).2
    have ha_b : ∀ z ∈ V ×ˢ V,
        |a z| ≤ M_a0 ∧ ‖fderiv ℝ a z‖ ≤ M_a1 ∧ ‖fderiv ℝ (fderiv ℝ a) z‖ ≤ M_a2 := by
      rw [ha_eq]
      exact mul_c2_bounds hVV hu1_cd hl2_cd (by positivity) (by positivity) (by positivity)
        hL0 hL1 hL2 (fun z hz ↦ ((hf1_bnds j).2 z.1 hz.1).1) (fun z hz ↦ (hu1_d z hz).1)
        (fun z hz ↦ (hu1_d z hz).2) (fun z hz ↦ (hlam_bnd z.2 hz.2).1)
        (fun z hz ↦ (hl2_d z hz).1) (fun z hz ↦ (hl2_d z hz).2)
    have hb_b : ∀ z ∈ V ×ˢ V, ‖fderiv ℝ b z‖ ≤ 2 * M_bound ∧
        ‖fderiv ℝ (fderiv ℝ b) z‖ ≤ 2 * M_bound ∧
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ b)) z‖ ≤ 2 * M_bound := fun z hz ↦ by
      have hiter_b : ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ‖iteratedFDeriv ℝ m b z‖ ≤ 2 * M_bound :=
        fun m hm1 hm3 ↦ by
          have hm3' : (m : ℕ∞ω) ≤ (3 : ℕ∞ω) := by exact_mod_cast hm3
          rw [hb_eq, iteratedFDeriv_sub_apply ((hb1_cd.contDiffAt (hVV.mem_nhds hz)).of_le hm3')
            ((hb2_cd.contDiffAt (hVV.mem_nhds hz)).of_le hm3')]
          calc ‖iteratedFDeriv ℝ m (vl ∘ Prod.fst) z - iteratedFDeriv ℝ m (vl ∘ Prod.snd) z‖
              ≤ ‖iteratedFDeriv ℝ m (vl ∘ Prod.fst) z‖ +
                  ‖iteratedFDeriv ℝ m (vl ∘ Prod.snd) z‖ := norm_sub_le _ _
            _ ≤ ‖iteratedFDeriv ℝ m vl z.1‖ + ‖iteratedFDeriv ℝ m vl z.2‖ :=
                add_le_add (TauCeti.norm_iteratedFDeriv_comp_fst_le z)
                  (TauCeti.norm_iteratedFDeriv_comp_snd_le z)
            _ ≤ M_bound + M_bound :=
                add_le_add (((hcoord l).2 z.1 hz.1).2 m hm1 hm3)
                  (((hcoord l).2 z.2 hz.2).2 m hm1 hm3)
            _ = 2 * M_bound := by ring
      exact ⟨by rw [← norm_iteratedFDeriv_one]; exact hiter_b 1 (by decide) (by decide),
        by rw [← iter2_eq]; exact hiter_b 2 (by decide) (by decide),
        by rw [← iter3_eq]; exact hiter_b 3 (by decide) (by decide)⟩
    refine ⟨fun z hz_sq ↦ ?_, ?_⟩
    · have hBη2 : Metric.ball (0 : E2 k) η ⊆ V ×ˢ V := fun w hw ↦
        ⟨hBηV (mem_ball_zero_iff.mpr
            ((le_max_left ‖w.1‖ ‖w.2‖).trans_lt (mem_ball_zero_iff.mp hw))),
         hBηV (mem_ball_zero_iff.mpr
            ((le_max_right ‖w.1‖ ‖w.2‖).trans_lt (mem_ball_zero_iff.mp hw)))⟩
      have hle_sqrt : ‖z‖ ≤ Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
        rw [Prod.norm_def]
        exact max_le (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
          (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))
      have h1 := abs_laplaceSecondRemainder_mul_le (ha_cd.mono hBη2) (hb_cd.mono hBη2)
        (sub_self (ψ 0 l)) (fun w hw ↦ (ha_b w (hBη2 hw)).2.2) (fun w hw ↦ (hb_b w (hBη2 hw)).1)
        (fun w hw ↦ (hb_b w (hBη2 hw)).2.1) (fun w hw ↦ (hb_b w (hBη2 hw)).2.2)
        (mem_ball_zero_iff.mpr (hle_sqrt.trans_lt hz_sq))
      rw [← hprod_eq] at h1
      have hcoeff : |a (0, 0)| * (2 * M_bound) / 6 + ‖fderiv ℝ a (0, 0)‖ * (2 * M_bound) / 2 +
          M_a2 * (2 * M_bound) ≤ C_f2 := by
        have ha0 := ha_b (0, 0) h00VV; dsimp only [C_f2]; gcongr; exacts [ha0.1, ha0.2.1]
      have hnorm_cub : ‖z‖ ^ 3 ≤ (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ ((3 : ℝ) / 2) :=
        (pow_le_pow_left₀ (norm_nonneg _) hle_sqrt 3).trans_eq (by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num)
      exact h1.trans (mul_le_mul hcoeff hnorm_cub (by positivity) (by positivity))
    · rw [hprod_eq]
      have ha0 := ha_cd.contDiffAt (hVV.mem_nhds h00VV)
      have hb0 := (hb_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).contDiffAt (hVV.mem_nhds h00VV)
      have hba0 := ha_b (0, 0) h00VV; have hbb0 := hb_b (0, 0) h00VV
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      rw [Real.norm_eq_abs, TauCeti.fderiv_fderiv_mul_apply ha0 hb0 v w]
      simp only [b, sub_self, zero_mul, add_zero]
      have hn : ∀ (g : E2 k → ℝ) (Mg : ℝ) (u : E2 k),
          ‖fderiv ℝ g (0, 0)‖ ≤ Mg → |fderiv ℝ g (0, 0) u| ≤ Mg * ‖u‖ := fun _ _ u hg ↦
        (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg u))
      have hbd2 : |fderiv ℝ (fderiv ℝ b) (0, 0) v w| ≤ 2 * M_bound * ‖v‖ * ‖w‖ :=
        ((ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right
          ((ContinuousLinearMap.le_opNorm _ v).trans
            (mul_le_mul_of_nonneg_right hbb0.2.1 (norm_nonneg v)))
          (norm_nonneg w))).trans_eq (by ring)
      have h1 := mul_le_mul hba0.1 hbd2 (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (hn a M_a1 v hba0.2.1) (hn b (2 * M_bound) w hbb0.1)
        (abs_nonneg _) (by positivity)
      have h3 := mul_le_mul (hn b (2 * M_bound) v hbb0.1) (hn a M_a1 w hba0.2.1)
        (abs_nonneg _) (by positivity)
      rw [← abs_mul] at h1 h2 h3
      exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
        ).trans_eq (by dsimp only [M_H0]; ring)
  exact ⟨fun z hz ↦ abs_laplaceFirstRemainder_le
      (((hlam_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableOn one_ne_zero).mono hBηV)
      (fun y hy ↦ (hlam_bnd y (hBηV hy)).2.1) hz,
    fun l z hz ↦ abs_laplaceFirstRemainder_le
      ((((hf1_bnds l).1.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableOn one_ne_zero).mono
        hBηV) (fun y hy ↦ ((hf1_bnds l).2 y (hBηV hy)).2.1) hz,
    fun j l ↦ (hpair j l).1, fun j l ↦ (hpair j l).2⟩

private lemma normDet_fderiv_mongeChart_comp_zero {d k : ℕ} {τ₀ M_bound : ℝ} {M : Set (E d)}
    (hM : InManifoldClass k 3 τ₀ M_bound M) {p : E d} (hp : p ∈ M)
    (e : E k ≃ₗᵢ[ℝ] tangentSubspace M p) :
    (fderiv ℝ (mongeChart M p ∘ e) 0).normDet = 1 := by
  let ψ : E k → E d := mongeChart M p ∘ e; let eCLM : E k →L[ℝ] tangentSubspace M p := e
  have hmcd : DifferentiableAt ℝ (mongeChart M p) (e 0) := by
    rw [map_zero]; exact (mongeChart_cdAt0 (m := 2) hM (by decide) hp).differentiableAt (by decide)
  have hfd : ∀ u : E k, fderiv ℝ ψ 0 u = (e u : E d) := fun u ↦ by
    dsimp only [ψ]
    rw [fderiv_comp (0 : E k) hmcd eCLM.differentiableAt, ContinuousLinearMap.comp_apply,
      show (⇑e : E k → tangentSubspace M p) = ⇑eCLM from rfl, eCLM.hasFDerivAt.fderiv, map_zero,
      fderiv_mongeChart_zero hM (by decide) hp]; rfl
  have hgram : (fderiv ℝ ψ 0).adjoint.comp (fderiv ℝ ψ 0) = ContinuousLinearMap.id ℝ (E k) := by
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.id_apply, hfd u, hfd v]; exact e.inner_map_map u v
  have hsq : (fderiv ℝ ψ 0).normDet ^ 2 = 1 := by
    simpa [hgram, ContinuousLinearMap.det] using ContinuousLinearMap.normDet_sq (fderiv ℝ ψ 0)
  nlinarith [LinearMap.normDet_nonneg (fderiv ℝ ψ 0).toLinearMap]

private lemma hasSmoothManifoldDensity_support_and_restrict {d k : ℕ} {r : ℕ∞ω}
    {M U : Set (E d)} (hM_meas : MeasurableSet M) (hU_meas : MeasurableSet U) (hUM : U ⊆ M)
    {μ : Measure (E d)} {ρ : E d → ℝ} (hμ : HasSmoothManifoldDensity k r M μ ρ) :
    μ Mᶜ = 0 ∧
      μ.restrict U = (manifoldVolume k U).withDensity (fun y ↦ ENNReal.ofReal (ρ y)) ∧
      ContinuousOn ρ U := by
  have hcont : ContinuousOn ρ M := fun y hy ↦ by
    obtain ⟨W, hW, hyW, g, hg, heq⟩ := hμ.2.2 y hy
    refine ((hg.continuousOn.continuousAt (hW.mem_nhds hyW)).continuousWithinAt
      ).congr_of_eventuallyEq ?_ (heq ⟨hy, hyW⟩)
    filter_upwards [nhdsWithin_le_nhds (hW.mem_nhds hyW), self_mem_nhdsWithin] with w hwW hwM
    exact heq ⟨hwM, hwW⟩
  exact ⟨by rw [hμ.1, withDensity_apply _ hM_meas.compl, manifoldVolume_def,
      Measure.restrict_restrict hM_meas.compl, compl_inter_self, Measure.restrict_empty,
      lintegral_zero_measure],
    by rw [hμ.1, MeasureTheory.restrict_withDensity hU_meas, manifoldVolume_def, manifoldVolume_def,
      Measure.restrict_restrict hU_meas, inter_eq_left.mpr hUM], hcont.mono hUM⟩

private lemma chart_L1_bounds {d k : ℕ} {U : Set (E d)} {V : Set (E k)}
    (hV_open : IsOpen V) {ψ : E k → E d} (hψ_cd : ContDiffOn ℝ 3 ψ V) (hψ_inj : InjOn ψ V)
    (hψ_imm : ∀ z ∈ V, Injective (fderiv ℝ ψ z)) (hU_eq : U = ψ '' V)
    {μ : Measure (E d)} [IsProbabilityMeasure μ] {ρ : E d → ℝ}
    (hμ_U : μ.restrict U = (manifoldVolume k U).withDensity (fun y ↦ ENNReal.ofReal (ρ y)))
    (hρ_nn : ∀ y ∈ U, 0 ≤ ρ y) (hρ_cont : ContinuousOn ρ U)
    (hlam_cd : ContDiffOn ℝ 2 (localPullbackDensity ψ ρ) V)
    {x : E d} {D : ℝ} (hD : 0 ≤ D) (hμ_sq : Integrable (fun y ↦ ‖y - x‖ ^ 2) μ)
    (hmom1 : centeredMoment μ x 1 ≤ D) (hmom2 : centeredMoment μ x 2 ≤ D ^ 2) :
    let lam := localPullbackDensity ψ ρ
    (∫ z in V, ‖lam z‖ ≤ 1) ∧
    (∀ l : Fin d, ∫ z in V, ‖lam z * (ψ z l - x l)‖ ≤ D) ∧
    (∀ j l : Fin d, ∫ z in V ×ˢ V, ‖barF2 ψ lam x j l z‖ ≤ 2 * D ^ 2) := by
  intro lam
  have hψ_diff : ∀ z ∈ V, DifferentiableAt ℝ ψ z := fun z hz ↦
    (hψ_cd.contDiffAt (hV_open.mem_nhds hz)).differentiableAt (by norm_num)
  have hlam_nn : ∀ z ∈ V, 0 ≤ lam z := fun z hz ↦
    mul_nonneg (LinearMap.normDet_nonneg _) (hρ_nn _ (hU_eq ▸ ⟨z, hz, rfl⟩))
  have hμ1 : Integrable (fun y : E d ↦ ‖y - x‖) μ := integrable_norm_sub_of_sq hμ_sq
  have hcov := fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E d → F} ↦
    integrableOn_and_integral_chart hV_open hψ_diff hψ_inj hψ_imm hU_eq hμ_U hρ_nn hρ_cont g
  have hL1_f0 : ∫ z in V, ‖lam z‖ ≤ 1 := by
    have h1 := (hcov (g := fun _ : E d ↦ (1 : ℝ))).2
    simp only [smul_eq_mul, mul_one, integral_const, MeasurableSet.univ, measureReal_restrict_apply,
      univ_inter] at h1
    rw [setIntegral_congr_fun hV_open.measurableSet fun z hz ↦
      Real.norm_of_nonneg (hlam_nn z hz), ← h1]
    exact (measureReal_mono (subset_univ U)).trans_eq probReal_univ
  have hL1_norm1 : ∫ z in V, lam z * ‖ψ z - x‖ ≤ D := by
    have h1 := (hcov (g := fun y : E d ↦ ‖y - x‖)).2; simp only [smul_eq_mul] at h1; rw [← h1]
    exact (setIntegral_le_integral hμ1 (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans
      (by simpa [centeredMoment_def, pow_one] using hmom1)
  have hL1_norm2 : ∫ z in V, lam z * ‖ψ z - x‖ ^ 2 ≤ D ^ 2 := by
    have h1 := (hcov (g := fun y : E d ↦ ‖y - x‖ ^ 2)).2; simp only [smul_eq_mul] at h1; rw [← h1]
    exact (setIntegral_le_integral hμ_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans
      (by simpa [centeredMoment_def] using hmom2)
  have hf0_i : IntegrableOn lam V volume := by
    simpa [lam, smul_eq_mul, mul_one] using
      (hcov (g := fun _ : E d ↦ (1 : ℝ))).1.mp (integrable_const (1 : ℝ)).integrableOn
  have ha_i : IntegrableOn (fun z : E k ↦ lam z * ‖ψ z - x‖ ^ 2) V volume := by
    simpa [lam, smul_eq_mul] using (hcov (g := fun y : E d ↦ ‖y - x‖ ^ 2)).1.mp hμ_sq.integrableOn
  have hb_i : IntegrableOn (fun z : E k ↦ lam z * ‖ψ z - x‖) V volume := by
    simpa [lam, smul_eq_mul] using (hcov (g := fun y : E d ↦ ‖y - x‖)).1.mp hμ1.integrableOn
  refine ⟨hL1_f0, fun l ↦ ?_, fun j l ↦ ?_⟩
  · have hf1_int : IntegrableOn (fun z : E k ↦ ‖lam z * (ψ z l - x l)‖) V volume :=
      ((hcov (g := fun y : E d ↦ y l - x l)).1.mp (hμ1.mono'
        ((EuclideanSpace.proj l).continuous.comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ abs_coord_sub y x l)).integrableOn).norm
    refine (setIntegral_mono_on hf1_int hb_i hV_open.measurableSet fun z hz ↦ ?_).trans hL1_norm1
    rw [norm_mul, Real.norm_of_nonneg (hlam_nn z hz), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_coord_sub (ψ z) x l) (hlam_nn z hz)
  · have hprod_i : ∀ {f g : E k → ℝ}, IntegrableOn f V volume → IntegrableOn g V volume →
        IntegrableOn (fun z : E2 k ↦ f z.1 * g z.2) (V ×ˢ V) volume := fun hf hg ↦ by
      rw [Measure.volume_eq_prod]; change Integrable _ ((volume.prod volume).restrict (V ×ˢ V))
      rw [← Measure.prod_restrict]; exact hf.mul_prod hg
    have hprod_int : ∀ (f g : E k → ℝ),
        ∫ z in V ×ˢ V, f z.1 * g z.2 = (∫ z in V, f z) * (∫ z in V, g z) := fun f g ↦ by
      rw [Measure.volume_eq_prod]; change ∫ z, _ ∂((volume.prod volume).restrict (V ×ˢ V)) = _
      rw [← Measure.prod_restrict]; exact integral_prod_mul f g
    have hp1 := hprod_i ha_i hf0_i; have hp2 := hprod_i hb_i hb_i
    have hpt : ∀ z ∈ V ×ˢ V, ‖barF2 ψ lam x j l z‖ ≤
        (lam z.1 * ‖ψ z.1 - x‖ ^ 2) * lam z.2 + (lam z.1 * ‖ψ z.1 - x‖) * (lam z.2 * ‖ψ z.2 - x‖) :=
      fun z hz ↦ by
        rw [Real.norm_eq_abs, barF2_def, abs_mul,
          abs_of_nonneg (mul_nonneg (hlam_nn z.1 hz.1) (hlam_nn z.2 hz.2))]
        have htri : |(ψ z.1 j - x j) * (ψ z.1 l - x l) - (ψ z.1 j - x j) * (ψ z.2 l - x l)| ≤
            ‖ψ z.1 - x‖ ^ 2 + ‖ψ z.1 - x‖ * ‖ψ z.2 - x‖ := by
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact (mul_le_mul (abs_coord_sub _ _ j) (abs_coord_sub _ _ l)
              (abs_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm
          · rw [abs_mul]; exact mul_le_mul (abs_coord_sub _ _ j) (abs_coord_sub _ _ l)
              (abs_nonneg _) (norm_nonneg _)
        exact (mul_le_mul_of_nonneg_left htri (mul_nonneg (hlam_nn z.1 hz.1)
          (hlam_nn z.2 hz.2))).trans_eq (by ring)
    have hcont_f2 : ContinuousOn (barF2 ψ lam x j l) (V ×ˢ V) := by
      have hc : ∀ m : Fin d, ContinuousOn (fun z : E k ↦ ψ z m - x m) V := fun m ↦
        ((EuclideanSpace.proj m).continuous.comp_continuousOn hψ_cd.continuousOn).sub
          continuousOn_const
      rw [show barF2 ψ lam x j l = _ from funext (barF2_def ψ lam x j l)]
      exact ((hlam_cd.continuousOn.comp (continuousOn_fst (s := V ×ˢ V)) (fun _ hz ↦ hz.1)).mul
        (hlam_cd.continuousOn.comp (continuousOn_snd (s := V ×ˢ V)) (fun _ hz ↦ hz.2))).mul
        ((((hc j).comp (continuousOn_fst (s := V ×ˢ V)) (fun _ hz ↦ hz.1)).mul
          ((hc l).comp (continuousOn_fst (s := V ×ˢ V)) (fun _ hz ↦ hz.1))).sub
          (((hc j).comp (continuousOn_fst (s := V ×ˢ V)) (fun _ hz ↦ hz.1)).mul
            ((hc l).comp (continuousOn_snd (s := V ×ˢ V)) (fun _ hz ↦ hz.2))))
    have hf2_int : IntegrableOn (fun z : E2 k ↦ ‖barF2 ψ lam x j l z‖) (V ×ˢ V) volume :=
      (hp1.add hp2).mono' (hcont_f2.norm.aestronglyMeasurable (hV_open.prod hV_open).measurableSet)
        (ae_restrict_of_forall_mem (hV_open.prod hV_open).measurableSet fun z hz ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt z hz)
    have h1 := setIntegral_mono_on hf2_int (hp1.add hp2) (hV_open.prod hV_open).measurableSet hpt
    simp only [Pi.add_apply] at h1
    rw [integral_add hp1 hp2,
      hprod_int (fun z ↦ lam z * ‖ψ z - x‖ ^ 2) lam,
      hprod_int (fun z ↦ lam z * ‖ψ z - x‖) (fun z ↦ lam z * ‖ψ z - x‖)] at h1
    have hlam_int_le : ∫ z in V, lam z ≤ 1 := by
      rwa [setIntegral_congr_fun hV_open.measurableSet fun z hz ↦
        Real.norm_of_nonneg (hlam_nn z hz)] at hL1_f0
    have hnn0 : 0 ≤ ∫ z in V, lam z := setIntegral_nonneg hV_open.measurableSet hlam_nn
    have hnn2 : 0 ≤ ∫ z in V, lam z * ‖ψ z - x‖ :=
      setIntegral_nonneg hV_open.measurableSet fun z hz ↦ mul_nonneg (hlam_nn z hz) (norm_nonneg _)
    nlinarith [mul_le_mul hL1_norm2 hlam_int_le hnn0 (sq_nonneg D),
      mul_le_mul hL1_norm1 hL1_norm1 hnn2 hD]

/-! ### 2. Main Theorem 1, Tweedie Form, Approximation Bridge, and Corollary 2 -/

/-- Section 3 Theorem 1 (`thm:uniformScoreProjectionJacobian`, repaired with strict positivity
`∀ p ∈ M, 0 < ρ p`): on a compact $C^3$ embedded submanifold $\mathcal{M} \subseteq \mathbb{R}^d$
with strictly positive $C^3$ manifold density $\rho$, the denoising posterior mean and scaled
posterior covariance uniformly approximate $\pi(x)$ and $\pi'(x)$ at rate
$O(\sigma\lvert\log\sigma\rvert^3)$ across $\mathcal{T}(\tau)$ for any
$\tau \in (0, \tau_{\mathcal{M}})$. -/
theorem uniformScoreProjectionJacobian {d k : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM_ne : M.Nonempty) (hM_cpt : IsCompact M)
    (hM_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 3 k M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : HasSmoothManifoldDensity k 3 M μ ρ) (hρ_pos : ∀ p ∈ M, 0 < ρ p)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M) :
    ∃ K > 0, ∃ σBar > 0, ∀ σ ∈ Set.Ioo 0 σBar, ∀ x ∈ tubularNhbd M τ,
      ‖posteriorMean μ σ x - Metric.nearestPointProj M x‖ ≤ K * (σ * |Real.log σ| ^ 3) ∧
      ‖(1 / σ ^ 2) • posteriorCov μ σ x - projJacobian M x‖ ≤ K * (σ * |Real.log σ| ^ 3) := by
  obtain ⟨M_bound, hMb_pos, hM⟩ :=
    exists_inManifoldClass_of_isCompact hM_ne hM_cpt hM_sub (by decide : 2 ≤ 3) hτ_pos.le hτ_lt
  obtain ⟨r_ρ, hr_ρ, hr_ρ_le, rhoMin, rhoMax, M_lam0, M_lam1, M_lam2,
      hrhoMin, hrho_le, hL0, hL1, hL2, hρ_bnds, hchart_lam⟩ :=
    exists_uniform_density_ball_bounds hM hμ hρ_pos
  set r := r_ρ; set η := r_ρ / 2; have hη : 0 < η := half_pos hr_ρ
  have hηr : η ≤ r := by dsimp only [η, r]; linarith
  set c := (1 / 2 : ℝ) * ((1 - τ * invReach M) / (1 + τ * invReach M))
  have hc : 0 < c := by simpa [c] using tubeDistance_bound_pos hτ_pos.le hτ_lt zero_lt_one
  set Δ := c * η ^ 2; have hΔ : 0 < Δ := by positivity
  set δ := 2 * c * r ^ 2; have hδ : 0 < δ := by positivity
  set lamMin := 1 - τ * invReach M
  have hlamMin : 0 < lamMin := sub_pos.mpr (mul_invReach_lt_one hτ_pos.le hτ_lt)
  set R_ext := τ + (8 / 7 : ℝ) * mongeRadius M M_bound
  have hR_ext : 0 ≤ R_ext := by have := (mongeRadius_pos hM).le; positivity
  set D := Metric.diam M + τ; have hD_pos : 0 < D := by linarith [Metric.diam_nonneg (s := M)]
  set Ch3 := 3 * M_bound ^ 2 + R_ext * M_bound
  set M_u0 := M_lam0 * R_ext; set M_u1 := M_lam0 * M_bound + R_ext * M_lam1
  set M_u2 := M_lam0 * M_bound + R_ext * M_lam2 + 2 * M_lam1 * M_bound
  set M_a0 := M_u0 * M_lam0; set M_a1 := M_u0 * M_lam1 + M_lam0 * M_u1
  set M_a2 := M_u0 * M_lam2 + M_lam0 * M_u2 + 2 * M_u1 * M_lam1
  set C_f2 := M_a0 * (2 * M_bound) / 6 + M_a1 * (2 * M_bound) / 2 + M_a2 * (2 * M_bound)
  set M_H := lamMin⁻¹ * (M_a0 * (2 * M_bound) + 2 * M_a1 * (2 * M_bound))
  set C := max 1 (max (Ch3 / 6) (max M_lam1 (max M_u1 C_f2)))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let f : ℝ → ℝ := fun σ ↦ σ * |Real.log σ| ^ 3
  let E1₀_u := laplaceFirstOrderError k ((2 : ℝ) ^ k) r c Δ C lamMin rhoMax 1
  let E1₁_u := laplaceFirstOrderError k ((2 : ℝ) ^ k) r c Δ C lamMin (rhoMax * τ) D
  let E2₂_u := laplaceSecondOrderError k ((2 : ℝ) ^ k) r c Δ C lamMin M_H (2 * D ^ 2)
  let Ups_u : ℝ → ℝ := fun σ ↦
    (Real.sqrt ((2 : ℝ) ^ k) / gaussianNormConst k σ) * Real.exp (-δ / (2 * σ ^ 2))
  let Cross_u : ℝ → ℝ := fun σ ↦
    4 * ((2 : ℝ) ^ k / gaussianNormConst k σ ^ 2 * Real.exp (-δ / (2 * σ ^ 2)) *
      (D ^ 2 + D ^ 2)) / (rhoMin ^ 2 * σ ^ 2)
  let RHS1 : ℝ → ℝ := fun σ ↦
    2 * (E1₀_u σ * τ + Real.sqrt d * E1₁_u σ + (τ + D) * Ups_u σ) / rhoMin
  let RHS2 : ℝ → ℝ := fun σ ↦
    4 * (d : ℝ) * (E2₂_u σ / σ ^ 2) / rhoMin ^ 2 + Cross_u σ +
      12 * ((E1₀_u σ + Ups_u σ) / rhoMin) * lamMin⁻¹
  have hE10_O : E1₀_u =O[𝓝[>] 0] f :=
    laplaceFirstOrderError_isBigO k ((2 : ℝ) ^ k) r c Δ C lamMin rhoMax 1 hr_ρ hc hΔ hlamMin
  have hE11_O : E1₁_u =O[𝓝[>] 0] f :=
    laplaceFirstOrderError_isBigO k ((2 : ℝ) ^ k) r c Δ C lamMin (rhoMax * τ) D hr_ρ hc hΔ hlamMin
  have hE22_O : (fun σ ↦ E2₂_u σ / σ ^ 2) =O[𝓝[>] 0] f :=
    laplaceSecondOrderError_div_sq_isBigO k ((2 : ℝ) ^ k) r c Δ C lamMin M_H (2 * D ^ 2)
      hr_ρ hc hΔ hlamMin
  have hUps_O : Ups_u =O[𝓝[>] 0] f := by
    refine ((inv_pow_mul_exp_neg_div_isBigO k hδ).const_mul_left
      (Real.sqrt ((2 : ℝ) ^ k) * ((2 * Real.pi) ^ ((k : ℝ) / 2))⁻¹)).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    dsimp only [Ups_u]; rw [gaussianNormConst_eq_pow_mul k (mem_Ioi.mp hσ)]; ring
  have hCross_O : Cross_u =O[𝓝[>] 0] f := by
    let cC := 4 * (2 : ℝ) ^ k * ((2 * Real.pi) ^ (k : ℝ))⁻¹ * (D ^ 2 + D ^ 2) / rhoMin ^ 2
    refine ((inv_pow_mul_exp_neg_div_isBigO (2 * k + 2) hδ).const_mul_left cC).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ_pos := mem_Ioi.mp hσ
    have hpi_pos : (0 : ℝ) < (2 * Real.pi) ^ (k : ℝ) := Real.rpow_pos_of_pos (by positivity) k
    dsimp only [Cross_u, cC]
    rw [gaussianNormConst_eq_pow_mul k hσ_pos, mul_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ _),
      ← Real.rpow_mul (by positivity), Nat.cast_ofNat, show ((k : ℝ) / 2) * 2 = (k : ℝ) by ring,
      ← pow_mul, show k * 2 = 2 * k by ring, pow_add]
    field_simp [hrhoMin.ne', hσ_pos.ne', hpi_pos.ne']
  have hRHS1_O : RHS1 =O[𝓝[>] 0] f :=
    ((((hE10_O.const_mul_left τ).add (hE11_O.const_mul_left (Real.sqrt d))).add
      (hUps_O.const_mul_left (τ + D))).const_mul_left (2 / rhoMin)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [RHS1]; ring) EventuallyEq.rfl
  have hRHS2_O : RHS2 =O[𝓝[>] 0] f :=
    (((hE22_O.const_mul_left (4 * (d : ℝ) / rhoMin ^ 2)).add hCross_O).add
      ((hE10_O.add hUps_O).const_mul_left (12 * lamMin⁻¹ / rhoMin))).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [RHS2]; ring) EventuallyEq.rfl
  obtain ⟨σ₁, hσ₁, hT0_Ioo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((by simpa [zero_div] using
      ((hE10_O.add hUps_O).trans_tendsto tendsto_mul_abs_log_cube_zero).div_const rhoMin :
      Tendsto (fun σ ↦ (E1₀_u σ + Ups_u σ) / rhoMin) (𝓝[>] 0) (𝓝 0)).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨K₁, hK₁_ev⟩ := hRHS1_O.bound; obtain ⟨K₂, hK₂_ev⟩ := hRHS2_O.bound
  obtain ⟨σ₂, hσ₂, hK₁_Ioo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hK₁_ev
  obtain ⟨σ₃, hσ₃, hK₂_Ioo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hK₂_ev
  set σBar0 := min (laplaceSigmaBar η C) (laplaceSecondSigmaBar η C)
  have hσBar0 : 0 < σBar0 := lt_min (laplaceSigmaBar_pos hη hC) (laplaceSecondSigmaBar_pos hη hC)
  set σBar := min σBar0 (min σ₁ (min σ₂ σ₃)); set K := max 1 (max K₁ K₂)
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), σBar,
    lt_min hσBar0 (lt_min hσ₁ (lt_min hσ₂ hσ₃)), fun σ hσ x hx ↦ ?_⟩
  have hσ_1 : σ ∈ Ioo 0 (laplaceSigmaBar η C) :=
    ⟨hσ.1, lt_of_lt_of_le hσ.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hσ_2 : σ ∈ Ioo 0 (laplaceSecondSigmaBar η C) :=
    ⟨hσ.1, lt_of_lt_of_le hσ.2 ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hσ_T0 : (E1₀_u σ + Ups_u σ) / rhoMin ≤ 1 / 2 :=
    hT0_Ioo ⟨hσ.1, lt_of_lt_of_le hσ.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hσ_K1 : ‖RHS1 σ‖ ≤ K₁ * ‖f σ‖ := hK₁_Ioo ⟨hσ.1, lt_of_lt_of_le hσ.2
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hσ_K2 : ‖RHS2 σ‖ ≤ K₂ * ‖f σ‖ := hK₂_Ioo ⟨hσ.1, lt_of_lt_of_le hσ.2
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hf_nn : 0 ≤ f σ := mul_nonneg hσ.1.le (pow_nonneg (abs_nonneg _) 3)
  set p := Metric.nearestPointProj M x
  have hpM : p ∈ M := nearestPointProj_mem_of_mem_tubularNhbd hM_ne hM_cpt.isClosed hτ_lt.le hx
  have hpx_le : ‖p - x‖ ≤ τ := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact (dist_nearestPointProj_lt_of_mem_tubularNhbd hM_ne hM_cpt.isClosed hτ_lt.le hx).le
  have hdim : Module.finrank ℝ (tangentSubspace M p) = k := by
    rw [tangentSubspace_def]; exact hM_sub.finrank_submanifoldTangentSubspace (by norm_num) hpM
  let e : E k ≃ₗᵢ[ℝ] tangentSubspace M p :=
    ((stdOrthonormalBasis ℝ (tangentSubspace M p)).reindex (finCongr hdim)).repr.symm
  set V : Set (E k) := Metric.ball 0 r; let ψ : E k → E d := mongeChart M p ∘ e
  set U : Set (E d) := ψ '' V; let h : E k → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖x - ψ z‖ ^ 2
  set SigmaM := hessianMatrix h 0; let lam : E k → ℝ := localPullbackDensity ψ ρ
  have hmap_e : MapsTo e V (Metric.ball (0 : tangentSubspace M p) (mongeRadius M M_bound)) :=
    fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right, e.norm_map]
      exact (mem_ball_zero_iff.mp hz).trans_le hr_ρ_le
  have hψ_cd : ContDiffOn ℝ 3 ψ V :=
    ((hM.2.2.2.2.2.2 p hpM).1.of_le (by norm_num)).comp e.contDiff.contDiffOn hmap_e
  have hψ_bnd : ∀ m : ℕ, 1 ≤ m → m ≤ 3 → ∀ z ∈ V, ‖iteratedFDeriv ℝ m ψ z‖ ≤ M_bound :=
    fun m hm1 hm3 z hz ↦ by
      rw [e.norm_iteratedFDeriv_comp_right (mongeChart M p) z m]
      exact (hM.2.2.2.2.2.2 p hpM).2 m hm1 hm3 (e z) (hmap_e hz)
  have hψ_inj : InjOn ψ V := fun z₁ hz₁ z₂ hz₂ heq ↦
    e.injective (injOn_mongeChart_ball hM (by decide) hpM (hmap_e hz₁) (hmap_e hz₂) heq)
  have hψ_imm : ∀ z ∈ V, Injective (fderiv ℝ ψ z) := fun z hz ↦ by
    have hmcd : DifferentiableAt ℝ (mongeChart M p) (e z) :=
      ((hM.2.2.2.2.2.2 p hpM).1.contDiffAt
        (Metric.isOpen_ball.mem_nhds (hmap_e hz))).differentiableAt (by simp)
    let eL : E k →L[ℝ] tangentSubspace M p := e
    rw [show fderiv ℝ ψ z = (fderiv ℝ (mongeChart M p) (e z)).comp eL from
      (hmcd.hasFDerivAt.comp z eL.hasFDerivAt).fderiv]
    exact (injective_fderiv_mongeChart hM (by decide) hpM (hmap_e hz)).comp e.injective
  have hψ0 : ψ 0 = p := by
    dsimp only [ψ]; rw [comp_apply, map_zero, mongeChart_apply_zero hM (by decide) hpM]
  have hUM : U ⊆ M := by rintro _ ⟨z, hz, rfl⟩; exact mongeChart_mem hM (by decide) hpM (hmap_e hz)
  obtain ⟨hμ_supp, hμ_U, hρ_cont⟩ := hasSmoothManifoldDensity_support_and_restrict
    hM_cpt.isClosed.measurableSet
    (measurableSet_image_of_isOpen Metric.isOpen_ball hψ_cd.continuousOn) hUM hμ
  obtain ⟨hρψ_cd, hlam_cd, hlam_bnd⟩ := hchart_lam hpM e
  have hψx : ∀ z ∈ V, ‖ψ z - x‖ ≤ R_ext := fun z hz ↦ by
    have h87 := ((lem_divolManifold_part1 hM (by decide) hpM).2 (e z) (hmap_e hz)).2
    rw [e.norm_map] at h87
    have hψp : ‖ψ z - p‖ ≤ (8 / 7 : ℝ) * mongeRadius M M_bound :=
      h87.trans (mul_le_mul_of_nonneg_left ((mem_ball_zero_iff.mp hz).le.trans hr_ρ_le)
        (by norm_num))
    calc ‖ψ z - x‖ = ‖(ψ z - p) + (p - x)‖ := by congr 1; abel
      _ ≤ ‖ψ z - p‖ + ‖p - x‖ := norm_add_le _ _
      _ ≤ R_ext := by dsimp only [R_ext]; linarith
  have hnorm_ae : ∀ᵐ y ∂μ, ‖y - x‖ ≤ D := (ae_iff.mpr hμ_supp).mono fun y hy ↦ by
    have hyd : ‖y - p‖ ≤ Metric.diam M := by
      rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hM_cpt.isBounded hy hpM
    calc ‖y - x‖ = ‖(y - p) + (p - x)‖ := by congr 1; abel
      _ ≤ ‖y - p‖ + ‖p - x‖ := norm_add_le _ _
      _ ≤ D := by dsimp only [D]; linarith
  have hμ_sq : Integrable (fun y : E d ↦ ‖y - x‖ ^ 2) μ :=
    Integrable.of_bound (by fun_prop) (D ^ 2) (hnorm_ae.mono fun y hy ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hy 2)
  have hmom1 : centeredMoment μ x 1 ≤ D := by
    rw [centeredMoment_def]
    exact (integral_mono_ae (by simpa [pow_one] using integrable_norm_sub_of_sq hμ_sq)
      (integrable_const D)
        (hnorm_ae.mono fun y hy ↦ by simpa [pow_one] using hy)).trans_eq (by simp)
  have hmom2 : centeredMoment μ x 2 ≤ D ^ 2 := by
    rw [centeredMoment_def]
    exact (integral_mono_ae hμ_sq (integrable_const (D ^ 2))
      (hnorm_ae.mono fun y hy ↦ pow_le_pow_left₀ (norm_nonneg _) hy 2)).trans_eq (by simp)
  have hmin_M : ∀ y ∈ M, ‖x - ψ 0‖ ≤ ‖x - y‖ := fun y hy ↦ by
    rw [hψ0, ← dist_eq_norm, ← dist_eq_norm]
    exact (Metric.mem_metricProjSet_iff_norm.mp
      (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet
        (tubularNhbd_subset_unpSet hM_ne hM_cpt.isClosed hτ_lt.le hx))).2 y hy
  obtain ⟨-, hh_cd3_big, hh_d3⟩ := chart_thirdFDeriv_le hM hτ_lt hpM e hx rfl
  obtain ⟨-, hquad_big⟩ := chart_sqDist_quadraticGrowth hM hτ_pos.le hτ_lt hpM e hx rfl
  obtain ⟨hsep_V, hδ_M⟩ :=
    chart_sqDist_outer_separation hM hτ_pos.le hτ_lt hpM e hx rfl hr_ρ hr_ρ_le hη
  obtain ⟨-, hquad_S, -, hS_pd, hdet_le1, hdet_le2, hP0_eq, hP0_norm⟩ :=
    hessianMatrix_chartSqDist_bounds hM hτ_pos.le hτ_lt hpM e hx rfl
  have hSigma_det_le : SigmaM.det ≤ (2 : ℝ) ^ k := hdet_le1.trans hdet_le2
  obtain ⟨hrem_f0_0, hrem_f1_0, hrem_f2_0, hbarF2_d2⟩ :=
    uniform_barF2_and_rem_bounds Metric.isOpen_ball hη hηr subset_rfl hMb_pos.le hR_ext
      hL0 hL1 hL2 hψ_cd hψ_bnd hlam_cd hlam_bnd hψx
  have hrem_h : ∀ z ∈ Metric.ball (0 : E k) η, |laplaceSecondRemainder h z| ≤ C * ‖z‖ ^ 3 :=
    fun z hz ↦ (abs_laplaceSecondRemainder_le
      (hh_cd3_big.mono (Metric.ball_subset_ball (hηr.trans hr_ρ_le)))
      (fun y hy ↦ hh_d3 y (Metric.ball_subset_ball (hηr.trans hr_ρ_le) hy)) hz).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
  have hrem_f0 : ∀ z ∈ Metric.ball (0 : E k) η, |laplaceFirstRemainder lam z| ≤ C * ‖z‖ :=
    fun z hz ↦ (hrem_f0_0 z hz).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))) (norm_nonneg _))
  have hrem_f1 : ∀ l : Fin d, ∀ z ∈ Metric.ball (0 : E k) η,
      |laplaceFirstRemainder (fun z ↦ lam z * (ψ z l - x l)) z| ≤ C * ‖z‖ := fun l z hz ↦
    (hrem_f1_0 l z hz).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) (norm_nonneg _))
  have hrem_f2 : ∀ j l : Fin d, ∀ z : E2 k, Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) < η →
      |laplaceSecondRemainder (barF2 ψ lam x j l) z| ≤
        C * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ^ ((3 : ℝ) / 2) := fun j l z hz ↦
    (hrem_f2_0 j l z hz).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) (by positivity))
  have hlam0_eq : lam 0 = ρ p := by
    dsimp only [lam]
    rw [localPullbackDensity_def, normDet_fderiv_mongeChart_comp_zero hM hpM e, one_mul, hψ0]
  have hlam0_ge : rhoMin ≤ lam 0 := hlam0_eq ▸ (hρ_bnds p hpM).1
  have hlam0_le : lam 0 ≤ rhoMax := hlam0_eq ▸ (hρ_bnds p hpM).2
  have hlam0_pos : 0 < lam 0 := hrhoMin.trans_le hlam0_ge
  obtain ⟨hL1_f0, hL1_f1, hL1_f2⟩ := chart_L1_bounds Metric.isOpen_ball hψ_cd hψ_inj hψ_imm rfl
    hμ_U (fun y hy ↦ hμ.2.1 y (hUM hy)) hρ_cont hlam_cd hD_pos.le hμ_sq hmom1 hmom2
  have hMH_le : ∀ j l : Fin d, whitenedProdHessianNorm (barF2 ψ lam x j l) h ≤ M_H := fun j l ↦
    (whitenedProdHessianNorm_le (barF2 ψ lam x j l) hS_pd hlamMin (fun w ↦ (hquad_S w).1)).trans
      (mul_le_mul_of_nonneg_left (opNorm_prodHessianMatrix_le (by positivity) (hbarF2_d2 j l))
        (inv_nonneg.mpr hlamMin.le))
  have hE10_le : laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam 0) (∫ z in V, ‖lam z‖) σ ≤
      E1₀_u σ :=
    laplaceFirstOrderError_mono hSigma_det_le hC.le (by rw [abs_of_pos hlam0_pos]; exact hlam0_le)
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ norm_nonneg _) hL1_f0 hσ.1
  have hUps_le : localUpsilon σ SigmaM δ ≤ Ups_u σ := by
    rw [localUpsilon_def]; dsimp only [Ups_u]; have := gaussianNormConst_pos k hσ.1.ne'; gcongr
  have hE10_pt_nn : 0 ≤ laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam 0)
      (∫ z in V, ‖lam z‖) σ :=
    laplaceFirstOrderError_nonneg hC.le
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ norm_nonneg _) hσ.1
  have hUps_pt_nn : 0 ≤ localUpsilon σ SigmaM δ := by
    rw [localUpsilon_def]; have := gaussianNormConst_pos k hσ.1.ne'; positivity
  have hT0_half : (laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam 0)
        (∫ z in V, ‖lam z‖) σ + localUpsilon σ SigmaM δ) / lam 0 ≤ 1 / 2 :=
    (div_le_div₀ (by linarith) (add_le_add hE10_le hUps_le) hrhoMin hlam0_ge).trans hσ_T0
  have hpt := localScoreProjectionJacobian_at hUM hM_cpt.isClosed.measurableSet hμ_supp
    Metric.isOpen_ball hr_ρ subset_rfl hψ_cd hψ_inj hψ_imm rfl hμ_U
    (fun y hy ↦ hμ.2.1 y (hUM hy)) hρ_cont hρψ_cd (by rw [hψ0]; exact hρ_pos p hpM) hμ_sq hmin_M
    hδ_M hη hηr hC hc hΔ hlamMin (fun w ↦ (hquad_S w).1)
    (fun z hz ↦ hquad_big z (Metric.ball_subset_ball (hηr.trans hr_ρ_le) hz))
    hsep_V hrem_h hrem_f0 hrem_f1 hrem_f2 hσ_1 hσ_2 hT0_half
  have hE11_le : (if h0 : (Finset.univ : Finset (Fin d)).Nonempty then
      Finset.univ.sup' h0 fun l ↦
        laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam 0 * (ψ 0 l - x l))
          (∫ z in V, ‖lam z * (ψ z l - x l)‖) σ else 0) ≤ E1₁_u σ := by
    by_cases h0 : (Finset.univ : Finset (Fin d)).Nonempty
    · simp only [h0, ↓reduceDIte]
      refine Finset.sup'_le h0 _ fun l _ ↦
        laplaceFirstOrderError_mono hSigma_det_le hC.le ?_
          (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ norm_nonneg _)
          (hL1_f1 l) hσ.1
      rw [abs_mul, abs_of_pos hlam0_pos, hψ0]
      exact mul_le_mul hlam0_le ((abs_coord_sub p x l).trans hpx_le) (abs_nonneg _)
        (hrhoMin.le.trans hrho_le)
    · simp only [h0, ↓reduceDIte]; exact laplaceFirstOrderError_nonneg hC.le hD_pos.le hσ.1
  have hE22_le : (if h0 : (Finset.univ : Finset (Fin d × Fin d)).Nonempty then
      Finset.univ.sup' h0 fun q ↦
        laplaceSecondOrderError k SigmaM.det r c Δ C lamMin
          (whitenedProdHessianNorm (barF2 ψ lam x q.1 q.2) h)
          (∫ z in V ×ˢ V, ‖barF2 ψ lam x q.1 q.2 z‖) σ else 0) ≤ E2₂_u σ := by
    by_cases h0 : (Finset.univ : Finset (Fin d × Fin d)).Nonempty
    · simp only [h0, ↓reduceDIte]
      refine Finset.sup'_le h0 _ fun q _ ↦
        laplaceSecondOrderError_mono hS_pd.det_pos.le hSigma_det_le hC.le (hMH_le q.1 q.2)
          (setIntegral_nonneg (Metric.isOpen_ball.prod Metric.isOpen_ball).measurableSet
            fun _ _ ↦ norm_nonneg _) (hL1_f2 q.1 q.2) hσ.1
    · simp only [h0, ↓reduceDIte]
      exact laplaceSecondOrderError_nonneg (by positivity) hC.le (by positivity)
        (by positivity) hσ.1
  have : 0 < σ := hσ.1
  have : 0 ≤ E1₀_u σ := laplaceFirstOrderError_nonneg hC.le zero_le_one hσ.1
  have : 0 ≤ E1₁_u σ := laplaceFirstOrderError_nonneg hC.le hD_pos.le hσ.1
  have : 0 ≤ E2₂_u σ :=
    laplaceSecondOrderError_nonneg (by positivity) hC.le (by positivity) (by positivity) hσ.1
  have : 0 ≤ Ups_u σ := by dsimp only [Ups_u]; have := gaussianNormConst_pos k hσ.1.ne'; positivity
  have hRHS1_le : RHS1 σ ≤ K * f σ := (le_abs_self _).trans (hσ_K1.trans (by
    rw [Real.norm_of_nonneg hf_nn]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hf_nn))
  have hRHS2_le : RHS2 σ ≤ K * f σ := (le_abs_self _).trans (hσ_K2.trans (by
    rw [Real.norm_of_nonneg hf_nn]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hf_nn))
  refine ⟨?_, ?_⟩
  · have hb1 := hpt.1; rw [hψ0] at hb1
    have hE11_le' : (if h0 : (Finset.univ : Finset (Fin d)).Nonempty then
        Finset.univ.sup' h0 fun l ↦
          laplaceFirstOrderError k SigmaM.det r c Δ C lamMin (lam 0 * (p l - x l))
            (∫ z in V, ‖lam z * (ψ z l - x l)‖) σ else 0) ≤ E1₁_u σ := by
      simpa only [hψ0] using hE11_le
    refine hb1.trans ((?_ : _ ≤ RHS1 σ).trans hRHS1_le)
    dsimp only [RHS1]; have := centeredMoment_nonneg μ x 1; gcongr
  · have hb2 := hpt.2; rw [hP0_eq] at hb2
    refine hb2.trans ((?_ : _ ≤ RHS2 σ).trans hRHS2_le)
    dsimp only [RHS2, Cross_u]
    have := gaussianNormConst_pos k hσ.1.ne'; have := hS_pd.det_pos.le
    have := centeredMoment_nonneg μ x 2
    have : rhoMin ^ 2 ≤ lam 0 ^ 2 := pow_le_pow_left₀ hrhoMin.le hlam0_ge 2
    have : centeredMoment μ x 1 ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (centeredMoment_nonneg μ x 1) hmom1 2
    have : ‖projJacobian M x‖ ≤ lamMin⁻¹ := hP0_eq ▸ hP0_norm
    exact add_le_add (add_le_add (by gcongr) (by gcongr)) (by gcongr)

/-- Tweedie-score / `ProjUniformApprox` form of Section 3 Theorem 1
(`thm:uniformScoreProjectionJacobian`). -/
theorem uniformScoreProjectionJacobian_tweedie {d k : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM_ne : M.Nonempty) (hM_cpt : IsCompact M)
    (hM_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 3 k M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : HasSmoothManifoldDensity k 3 M μ ρ) (hρ_pos : ∀ p ∈ M, 0 < ρ p)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_lt : ENNReal.ofReal τ < Metric.federerReachEdist M) :
    ∃ K > 0, ∃ σBar > 0, ∀ σ ∈ Set.Ioo 0 σBar,
      ProjUniformApprox M τ (K * (σ * |Real.log σ| ^ 3)) (tweedieScore μ σ) := by
  obtain ⟨K, hK, σBar, hσBar, hbound⟩ :=
    uniformScoreProjectionJacobian hM_ne hM_cpt hM_sub hμ hρ_pos hτ_pos hτ_lt
  refine ⟨K, hK, σBar, hσBar, fun σ hσ x hx ↦ ?_⟩
  rw [tweedieScore_eq_posteriorMean hσ.1 x, fderiv_tweedieScore_eq_scoreProjector hσ.1 x,
    scoreProjector_eq_inv_sq_posteriorCov hσ.1 x]
  exact hbound σ hσ x hx

/-- Triangle-inequality bridge: a score approximation `ScoreUniformApprox μ σ M τ ε s` combined
with `ProjUniformApprox M τ δ (tweedieScore μ σ)` yields `ProjUniformApprox M τ (ε + δ) s`. -/
theorem projUniformApprox_of_scoreUniformApprox {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {σ : ℝ} (hσ : 0 < σ) {M : Set (EuclideanSpace ℝ (Fin d))} {τ ε δ : ℝ}
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs : ScoreUniformApprox μ σ M τ ε s)
    (ht : ProjUniformApprox M τ δ (tweedieScore μ σ)) :
    ProjUniformApprox M τ (ε + δ) s := fun x hx ↦ by
  obtain ⟨hs1, hs2⟩ := hs x hx; obtain ⟨ht1, ht2⟩ := ht x hx
  rw [fderiv_tweedieScore_eq_scoreProjector hσ x] at ht2
  exact ⟨(show s x - Metric.nearestPointProj M x =
      (s x - tweedieScore μ σ x) + (tweedieScore μ σ x - Metric.nearestPointProj M x) by abel) ▸
      (norm_add_le _ _).trans (add_le_add hs1 ht1),
    (show fderiv ℝ s x - projJacobian M x =
      (fderiv ℝ s x - scoreProjector μ σ x) + (scoreProjector μ σ x - projJacobian M x) by abel) ▸
      (norm_add_le _ _).trans (add_le_add hs2 ht2)⟩

/-- Section 3 Corollary 2 (repaired with strict positivity `∀ p ∈ M, 0 < ρ p`): at every
$x \in \mathcal{M}$, the score projector $P_\sigma(x) = I + \sigma^2 \nabla^2\log p_\sigma(x)$
converges in operator norm to the orthogonal tangent projection
$\mathrm{P}_{\mathrm{T}_x\mathcal{M}}$ as $\sigma \to 0^+$. -/
theorem tendsto_scoreProjector_tangentProj {d k : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM_ne : M.Nonempty) (hM_cpt : IsCompact M)
    (hM_sub : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 3 k M)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : HasSmoothManifoldDensity k 3 M μ ρ) (hρ_pos : ∀ p ∈ M, 0 < ρ p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M) :
    Filter.Tendsto (fun σ ↦ scoreProjector μ σ x) (𝓝[>] 0) (𝓝 (tangentProj M x)) := by
  have hreach_pos : 0 < Metric.federerReachEdist M :=
    federerReachEdist_pos_of_isCompact_isEmbeddedSubmanifold hM_cpt
      (Manifold.isEmbeddedSubmanifold_mono_regularity (by norm_num) hM_sub)
  obtain ⟨τ, hτ_pos, hτ_lt⟩ : ∃ τ > 0, ENNReal.ofReal τ < Metric.federerReachEdist M := by
    rcases eq_or_ne (Metric.federerReachEdist M) ⊤ with htop | htop
    · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
    · have hR_pos : 0 < Metric.federerReach M := by
        rw [Metric.federerReach_def]; exact ENNReal.toReal_pos hreach_pos.ne' htop
      exact ⟨Metric.federerReach M / 2, half_pos hR_pos, by
        rw [← Metric.ofReal_federerReach htop]
        exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr (half_lt_self hR_pos)⟩
  obtain ⟨M_bound, -, hM⟩ :=
    exists_inManifoldClass_of_isCompact hM_ne hM_cpt hM_sub (by decide : 2 ≤ 3) hτ_pos.le hτ_lt
  obtain ⟨K, -, σBar, hσBar, hbound⟩ :=
    uniformScoreProjectionJacobian_tweedie hM_ne hM_cpt hM_sub hμ hρ_pos hτ_pos hτ_lt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [mul_zero] using tendsto_mul_abs_log_cube_zero.const_mul K)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsGT hσBar] with σ hσ
  have h2 := (hbound σ hσ x (self_subset_tubularNhbd M hτ_pos hx)).2
  rwa [fderiv_tweedieScore_eq_scoreProjector hσ.1 x, projJacobian_of_mem hM (by decide) hx] at h2

end

end Papers.arxiv_2509_23357
