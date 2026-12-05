module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushen Huang, Yifan Sun, "Proximal Flow
   Inspired Multi-Step Methods", arXiv:2501.08146v1, https://arxiv.org/abs/2501.08146v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2501_08146.ProximalFlow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Log-Sum Penalty (LSP) Example for Proximal Flow

Formalization of the nonconvex log-sum penalty (LSP) example in Section 2.5 (`dynsystem.tex`,
lines 490--522) of Yushen Huang and Yifan Sun, *Proximal Flow Inspired Multi-Step Methods*
(`arXiv:2501.08146v1`), in Lean under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `lspLoss`, `lspSmoothPart`, `lspL1Part`, `lspLoss_eq_add`: the LSP objective
  `F(x) = \sum_i \log(1 + |x_i| / \theta)` and its DC/composite split into a
  `\theta^{-2}`-smooth part and a convex `\ell_1` part for all dimensions `n`.
- `isLSmooth_lspSmoothPart`, `convexOn_lspL1Part`, `lspLoss_isWeaklyConvex`: regularity of the
  composite splitting (`\theta^{-2}`-smoothness of `lspSmoothPart \theta`, convexity of
  `lspL1Part \theta`, and `\theta^{-2}`-weak convexity of `lspLoss \theta`).
- `tendsto_proxOp_sub_div_lspLoss`, `lspLoss_proximalFlow_existsUnique`: well-definedness and
  global existence/uniqueness of the LSP proximal flow trajectory.
- `lspCoordObj`, `lspProxCoord`, `proxOp_lspLoss_eq_zero`, `proxOp_lspLoss_eq_lspProxCoord`,
  `proxOp_lspLoss_eq_lspProxCoord_of_lt`, `proxOp_lspLoss_eq_zero_of_lt`,
  `proxOp_lspLoss_eq_zero_of_disc_le`, `proxOp_lspLoss_eq_zero_of_root_nonpos`: exact
  coordinatewise evaluation and sharp 1D global minimizer characterization of
  `proxOp (lspLoss \theta) \beta x`.
- `lspFlowRHS`, `proxFlowRHS_lspLoss_apply`, `proxFlowRHS_lspLoss_eq`,
  `tendsto_proxOp_sub_div_lspLoss_eq_lspFlowRHS`, `not_continuousAt_proxFlowRHS_lspLoss_zero`:
  exact piecewise formula for `proxFlowRHS (lspLoss \theta)` and discontinuity at `0`.
- `counterexample_lspProx_extra_theta`, `counterexample_lspProx_negative_coord`,
  `counterexample_lspProx_guard_insufficient`: counterexamples to the stated piecewise proximal
  formula in `dynsystem.tex` (lines 500--503).

## Source correspondence (`dynsystem.tex`)

- Lines 490--495: `lspLoss`, `lspSmoothPart`, `lspL1Part`, `lspLoss_eq_add`,
  `isLSmooth_lspSmoothPart`, `convexOn_lspL1Part`, `tendsto_proxOp_sub_div_lspLoss`,
  `lspLoss_proximalFlow_existsUnique`.
- Lines 496--514: `lspCoordObj`, `lspProxCoord`, `proxOp_lspLoss_eq_zero`,
  `proxOp_lspLoss_eq_lspProxCoord`, `proxOp_lspLoss_eq_lspProxCoord_of_lt`,
  `proxOp_lspLoss_eq_zero_of_lt`, `proxOp_lspLoss_eq_zero_of_disc_le`,
  `proxOp_lspLoss_eq_zero_of_root_nonpos`.
- Lines 515--522: `lspFlowRHS`, `proxFlowRHS_lspLoss_apply`,
  `proxFlowRHS_lspLoss_eq`, `tendsto_proxOp_sub_div_lspLoss_eq_lspFlowRHS`,
  `not_continuousAt_proxFlowRHS_lspLoss_zero`.

## Formalization Notes

1. **LSP proximal formula (`dynsystem.tex`, lines 500--503)**: the stated piecewise formula for
   `\mathrm{prox}_{\beta F}(x)_i` has three discrepancies: (i) an extra factor `\theta` in the
   discriminant `4\theta\beta` (should be `4\beta`, `counterexample_lspProx_extra_theta`);
   (ii) an un-signed guard `x_i - \theta \ge \sqrt{\cdots}` and un-abs'd `x_i` term that forces
   `0` whenever `x_i < 0` (`counterexample_lspProx_negative_coord`); and (iii) non-sufficiency of
   the guard `|x_i| - \theta \ge \sqrt{(|x_i| + \theta)^2 - 4\beta}` even for `x_i > 0` with the
   corrected discriminant, since at `\theta = 1, \beta = 10, x_0 = 6` the positive critical point
   `4` has strictly larger objective than `0` (`counterexample_lspProx_guard_insufficient`).
-/

public section
noncomputable section

open Filter Metric Set Topology
open NonsmoothOptimization (clarkeGradSet)
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_08146

private abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

/-! ### Section 1: LSP Objective, Composite Splitting, and Regularity -/

/-- The `\theta^{-2}`-smooth component of the LSP objective:
`g(x) = \sum_i (\log(1 + |x_i| / \theta) - |x_i| / \theta)`. -/
@[expose] def lspSmoothPart (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (Real.log (1 + |x i| / θ) - |x i| / θ)

/-- Definitional unfolding of `lspSmoothPart`. -/
theorem lspSmoothPart_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lspSmoothPart θ x = ∑ i : Fin n, (Real.log (1 + |x i| / θ) - |x i| / θ) := rfl

/-- The convex `\ell_1` component of the LSP objective: `h(x) = \theta^{-1} \|x\|_1`. -/
@[expose] def lspL1Part (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := θ⁻¹ * l1Norm x

/-- Definitional unfolding of `lspL1Part`. -/
theorem lspL1Part_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lspL1Part θ x = θ⁻¹ * l1Norm x := rfl

/-- Composite splitting `lspLoss \theta = lspSmoothPart \theta + lspL1Part \theta`. -/
theorem lspLoss_eq_add (θ : ℝ) :
    (lspLoss θ : EuclideanSpace ℝ (Fin n) → ℝ) = lspSmoothPart θ + lspL1Part θ := by
  ext x
  simp only [Pi.add_apply, lspLoss_def, lspSmoothPart_def, lspL1Part_def, l1Norm_def,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_eq_inv_mul]; ring

private lemma hasDerivAt_lspCoordSmooth {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + |s| / θ) - |s| / θ)
      (-t / (θ * (θ + |t|))) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have ht' : 0 < -t := neg_pos.2 ht
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + (-s) / θ) (-θ⁻¹) t := by
      simpa [neg_div] using ((hasDerivAt_id t).neg.div_const θ).const_add (1 : ℝ)
    have h2 := (h1.log (by positivity)).sub ((hasDerivAt_id t).neg.div_const θ)
    refine (h2.congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds ht] with s hs; simp [abs_of_neg hs])).congr_deriv ?_
    rw [abs_of_neg ht]; field_simp [show θ + -t ≠ 0 by linarith]; ring
  · simp only [neg_zero, zero_div]; rw [hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
      ((by simpa using (continuous_abs.tendsto (0 : ℝ)).div_const (θ ^ 2) :
        Tendsto (fun s : ℝ ↦ |s| / θ ^ 2) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
    rw [slope_def_field, abs_zero, zero_div, add_zero, Real.log_one, sub_self, sub_zero,
      sub_zero, Real.norm_eq_abs, abs_div]
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |s| / θ)
    have hinv := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + |s| / θ)⁻¹)
    rw [Real.log_inv] at hinv; rw [abs_of_nonpos (by linarith)]
    have hle_den : |s| / θ - Real.log (1 + |s| / θ) ≤ |s| ^ 2 / θ ^ 2 := by
      have hsub : 1 - (1 + |s| / θ)⁻¹ = |s| / θ - (|s| / θ) ^ 2 / (1 + |s| / θ) := by
        field_simp; ring
      have hdiv : (|s| / θ) ^ 2 / (1 + |s| / θ) ≤ |s| ^ 2 / θ ^ 2 := by
        have h1le : 1 ≤ 1 + |s| / θ := by linarith [div_nonneg (abs_nonneg s) hθ.le]
        simpa [div_pow] using div_le_self (sq_nonneg (|s| / θ)) h1le
      linarith
    have hmul := mul_le_mul_of_nonneg_right hle_den (sq_nonneg θ)
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hθ).ne'] at hmul
    rw [div_le_div_iff₀ (abs_pos.2 hs) (sq_pos_of_pos hθ)]
    nlinarith [abs_nonneg s]
  · have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s / θ) θ⁻¹ t := by
      simpa using ((hasDerivAt_id t).div_const θ).const_add (1 : ℝ)
    have h2 := (h1.log (by positivity)).sub ((hasDerivAt_id t).div_const θ)
    refine (h2.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with s hs; simp [abs_of_pos hs])).congr_deriv ?_
    rw [abs_of_pos ht]; field_simp; ring

private lemma abs_lspCoordDeriv_sub_le {θ : ℝ} (hθ : 0 < θ) (s t : ℝ) :
    |-s / (θ * (θ + |s|)) - -t / (θ * (θ + |t|))| ≤ θ⁻¹ ^ 2 * |s - t| := by
  let f : ℝ → ℝ := fun u ↦ u / (θ * (θ + |u|))
  have hf_neg : ∀ u, f (-u) = -f u := fun u ↦ by simp only [f, abs_neg]; ring
  have hf_nn : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → f b - f a ≤ θ⁻¹ ^ 2 * (b - a) ∧ 0 ≤ f b - f a := by
    intro a b ha hab; have hb : 0 ≤ b := ha.trans hab
    have heq : f b - f a = (b - a) / ((θ + b) * (θ + a)) := by
      simp only [f, abs_of_nonneg ha, abs_of_nonneg hb]; field_simp; ring
    rw [heq]; refine ⟨?_, div_nonneg (sub_nonneg.2 hab) (by positivity)⟩
    rw [div_eq_inv_mul, inv_pow]
    have hden_ge : θ ^ 2 ≤ (θ + b) * (θ + a) := by
      nlinarith [mul_nonneg ha hb, mul_nonneg hθ.le ha, mul_nonneg hθ.le hb]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hθ) hden_ge) (sub_nonneg.2 hab)
  have hgen : ∀ {a b : ℝ}, a ≤ b → 0 ≤ f b - f a ∧ f b - f a ≤ θ⁻¹ ^ 2 * (b - a) := by
    intro a b hab
    rcases le_total 0 a with ha | ha
    · exact ⟨(hf_nn ha hab).2, (hf_nn ha hab).1⟩
    · rcases le_total 0 b with hb | hb
      · have h1 := hf_nn (le_refl 0) hb; have h2 := hf_nn (le_refl 0) (neg_nonneg.2 ha)
        have h0 : f 0 = 0 := by simp [f]
        rw [h0, sub_zero] at h1 h2; rw [show a = -(-a) by ring, hf_neg]
        exact ⟨by linarith, by linarith⟩
      · have h := hf_nn (neg_nonneg.2 hb) (neg_le_neg hab)
        rw [hf_neg, hf_neg] at h
        exact ⟨by linarith, by linarith⟩
  rw [show -s / (θ * (θ + |s|)) - -t / (θ * (θ + |t|)) = f t - f s by simp only [f]; ring]
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (hgen hst).1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    exact (hgen hst).2
  · rw [abs_sub_comm, abs_of_nonneg (hgen hts).1, abs_of_nonneg (sub_nonneg.2 hts)]
    exact (hgen hts).2

/-- Exact Fréchet gradient of `lspSmoothPart \theta`. -/
theorem hasGradientAt_lspSmoothPart {θ : ℝ} (hθ : 0 < θ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (lspSmoothPart θ)
      (WithLp.toLp 2 (fun i ↦ -x i / (θ * (θ + |x i|)))) x := by
  let c : Fin n → (Eucl n →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
  have hsum : HasFDerivAt (lspSmoothPart θ)
      (∑ i : Fin n, (-x i / (θ * (θ + |x i|))) • c i) x := by
    change HasFDerivAt (fun z : Eucl n ↦ ∑ i : Fin n,
      ((fun s : ℝ ↦ Real.log (1 + |s| / θ) - |s| / θ) ∘ c i) z) _ x
    exact HasFDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_lspCoordSmooth hθ (c i x)).comp_hasFDerivAt x (c i).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hsum.congr_fderiv ?_
  ext v
  simp only [c, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- `lspSmoothPart \theta` is `\theta^{-2}`-smooth on `EuclideanSpace ℝ (Fin n)` for all `n`. -/
theorem isLSmooth_lspSmoothPart {θ : ℝ} (hθ : 0 < θ) :
    IsLSmooth (θ⁻¹ ^ 2) (lspSmoothPart θ : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [isLSmooth_iff]
  refine ⟨fun x ↦ (hasGradientAt_lspSmoothPart hθ x).differentiableAt, fun x y ↦ ?_⟩
  rw [(hasGradientAt_lspSmoothPart hθ x).gradient, (hasGradientAt_lspSmoothPart hθ y).gradient]
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sq_nonneg θ⁻¹) (norm_nonneg _))]
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [← mul_pow]
  exact sq_le_sq.2 (by
    rw [abs_mul, abs_of_nonneg (sq_nonneg θ⁻¹)]
    exact abs_lspCoordDeriv_sub_le hθ (x i) (y i))

/-- `lspL1Part \theta` is globally convex on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_lspL1Part {θ : ℝ} (hθ : 0 < θ) :
    ConvexOn ℝ Set.univ (lspL1Part θ : EuclideanSpace ℝ (Fin n) → ℝ) := by
  convert (convexOn_l1Norm (n := n)).smul (inv_nonneg.2 hθ.le) using 1
  ext x; simp [lspL1Part_def]

/-- `lspLoss \theta` is `\theta^{-2}`-weakly convex on `EuclideanSpace ℝ (Fin n)`. -/
theorem lspLoss_isWeaklyConvex {θ : ℝ} (hθ : 0 < θ) :
    NonsmoothOptimization.IsWeaklyConvex (θ⁻¹ ^ 2)
      (lspLoss θ : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [lspLoss_eq_add θ]
  exact composite_isWeaklyConvex (isLSmooth_lspSmoothPart hθ) (convexOn_lspL1Part hθ)

/-- `lspLoss \theta` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_lspLoss {θ : ℝ} (hθ : 0 < θ) :
    Continuous (lspLoss θ : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [lspLoss_eq_add θ]
  exact (isLSmooth_lspSmoothPart hθ).continuous.add
    (continuous_of_convexOn_euclid (convexOn_lspL1Part hθ))

/-- Well-definedness of the proximal flow limit for `lspLoss \theta`. -/
theorem tendsto_proxOp_sub_div_lspLoss {θ : ℝ} (hθ : 0 < θ) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun β : ℝ ↦ β⁻¹ • (proxOp (lspLoss θ) β x - x)) (𝓝[>] 0)
      (𝓝 (proxFlowRHS (lspLoss θ) x)) := by
  rw [lspLoss_eq_add θ]
  exact tendsto_proxOp_sub_div_proxFlowRHS (isLSmooth_lspSmoothPart hθ)
    (convexOn_lspL1Part hθ) x

/-- Existence and uniqueness of global solutions to the LSP proximal flow ODE. -/
theorem lspLoss_proximalFlow_existsUnique {θ : ℝ} (hθ : 0 < θ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    let u := proxFlowTraj (θ⁻¹ ^ 2) (lspLoss θ) x₀
    u 0 = x₀ ∧
      TauCeti.IsEVISolution (-(θ⁻¹ ^ 2)) (fun z ↦ (lspLoss θ z : EReal)) u ∧
      IsProxFlowRightSol (lspLoss θ) u ∧
      IsProxFlowAESol (lspLoss θ) u ∧
      ODE.IsDiffInclusionSol (clarkeGradSet (lspLoss θ)) u ∧
      TauCeti.IsSubdifferentialGradientCurve (-(θ⁻¹ ^ 2)) (fun z ↦ (lspLoss θ z : EReal)) u ∧
      (∀ v : ℝ → EuclideanSpace ℝ (Fin n), v 0 = x₀ →
        ODE.IsDiffInclusionSol (clarkeGradSet (lspLoss θ)) v → ∀ t ≥ 0, v t = u t) ∧
      (∀ v : ℝ → EuclideanSpace ℝ (Fin n), v 0 = x₀ →
        IsProxFlowRightSol (lspLoss θ) v → ∀ t ≥ 0, v t = u t) := by
  have hmax : max (θ⁻¹ ^ 2) 0 = θ⁻¹ ^ 2 := max_eq_left (sq_nonneg _)
  have h := proximalFlow_existsUnique (isLSmooth_lspSmoothPart hθ) (convexOn_lspL1Part hθ) x₀
  rw [← lspLoss_eq_add θ, hmax] at h
  exact h

/-! ### Section 2: Exact Elementwise Proximal Operator of the LSP Objective -/

/-- The 1D proximal subproblem objective `u \mapsto \log(1 + |u| / \theta) + (u - r)^2 / (2\beta)`.
-/
@[expose] def lspCoordObj (θ β r u : ℝ) : ℝ :=
  Real.log (1 + |u| / θ) + (u - r) ^ 2 / (2 * β)

/-- Definitional unfolding of `lspCoordObj`. -/
theorem lspCoordObj_def (θ β r u : ℝ) :
    lspCoordObj θ β r u = Real.log (1 + |u| / θ) + (u - r) ^ 2 / (2 * β) := rfl

/-- Closed-form nonzero branch for the 1D LSP proximal point:
`\mathrm{sign}(r) \cdot (|r| - \theta + \sqrt{(|r| + \theta)^2 - 4\beta}) / 2`. -/
@[expose] def lspProxCoord (θ β r : ℝ) : ℝ :=
  Real.sign r * ((|r| - θ + Real.sqrt ((|r| + θ) ^ 2 - 4 * β)) / 2)

/-- Definitional unfolding of `lspProxCoord`. -/
theorem lspProxCoord_def (θ β r : ℝ) :
    lspProxCoord θ β r =
      Real.sign r * ((|r| - θ + Real.sqrt ((|r| + θ) ^ 2 - 4 * β)) / 2) := rfl

private lemma lspCoordObj_neg (θ β r u : ℝ) :
    lspCoordObj θ β (-r) (-u) = lspCoordObj θ β r u := by
  simp only [lspCoordObj_def, abs_neg, show -u - -r = -(u - r) by ring, neg_sq]

private lemma lspCoordObj_neg_gt_pos {β r u : ℝ} (hβ : 0 < β) (hr : 0 < r) (hu : u < 0) (θ : ℝ) :
    lspCoordObj θ β r (-u) < lspCoordObj θ β r u := by
  simp only [lspCoordObj_def, abs_neg]
  rw [add_lt_add_iff_left, div_lt_div_iff_of_pos_right (by positivity)]; nlinarith

private lemma strict_lt_of_pos_deriv_Ioo {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 < f' x) : f a < f b := by
  obtain ⟨c, hcIoo, hce⟩ := exists_hasDerivAt_eq_slope f f' hab hc hd
  have hpc := hpos c hcIoo
  rw [hce, div_pos_iff_of_pos_right (sub_pos.2 hab)] at hpc; linarith

private lemma strict_lt_of_neg_deriv_Ioo {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ Ioo a b, f' x < 0) : f b < f a := by
  obtain ⟨c, hcIoo, hce⟩ := exists_hasDerivAt_eq_slope f f' hab hc hd
  have hnc := hneg c hcIoo; have hsub : 0 < b - a := sub_pos.2 hab
  have hmul : f b - f a = f' c * (b - a) := by rw [hce, div_mul_cancel₀ _ hsub.ne']
  nlinarith

private lemma lspCoordSmooth_hasDerivAt {θ β r : ℝ} (hθ : 0 < θ) (hβ : 0 < β) {u : ℝ}
    (hu : 0 ≤ u) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + s / θ) + (s - r) ^ 2 / (2 * β))
      ((u ^ 2 + (θ - r) * u + (β - θ * r)) / (β * (θ + u))) u := by
  have h1u : 1 + u / θ ≠ 0 := by linarith [div_nonneg hu hθ.le]
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s / θ)) (1 / θ / (1 + u / θ)) u :=
    (((hasDerivAt_id u).div_const θ).const_add (1 : ℝ)).log h1u
  have hsq : HasDerivAt (fun s : ℝ ↦ (s - r) ^ 2 / (2 * β))
      ((2 * (u - r) ^ 1 * 1) / (2 * β)) u :=
    (((hasDerivAt_id u).sub_const r).pow 2).div_const (2 * β)
  refine (hlog.add hsq).congr_deriv ?_
  have htu : θ + u ≠ 0 := by linarith
  field_simp [hθ.ne', hβ.ne', htu]; ring

private lemma lspCoord_quadratic_factor {θ β r u : ℝ} (hdisc : 4 * β ≤ (r + θ) ^ 2) :
    u ^ 2 + (θ - r) * u + (β - θ * r) =
      (u - ((r - θ - Real.sqrt ((r + θ) ^ 2 - 4 * β)) / 2)) *
        (u - ((r - θ + Real.sqrt ((r + θ) ^ 2 - 4 * β)) / 2)) := by
  have hsq : Real.sqrt ((r + θ) ^ 2 - 4 * β) ^ 2 = (r + θ) ^ 2 - 4 * β :=
    Real.sq_sqrt (sub_nonneg.2 hdisc)
  linarith [show 4 * (u ^ 2 + (θ - r) * u + (β - θ * r)) -
      4 * ((u - ((r - θ - Real.sqrt ((r + θ) ^ 2 - 4 * β)) / 2)) *
        (u - ((r - θ + Real.sqrt ((r + θ) ^ 2 - 4 * β)) / 2))) =
      Real.sqrt ((r + θ) ^ 2 - 4 * β) ^ 2 - ((r + θ) ^ 2 - 4 * β) by ring]

private lemma lspCoord_psi_strictMono {θ β r : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hdisc : 4 * β < (r + θ) ^ 2)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbranch : ((r - θ + Real.sqrt ((r + θ) ^ 2 - 4 * β)) / 2) ≤ a ∨
      b ≤ ((r - θ - Real.sqrt ((r + θ) ^ 2 - 4 * β)) / 2)) :
    lspCoordObj θ β r a < lspCoordObj θ β r b := by
  set ψ : ℝ → ℝ := fun s ↦ Real.log (1 + s / θ) + (s - r) ^ 2 / (2 * β)
  have hψ : ∀ {s : ℝ}, 0 ≤ s → lspCoordObj θ β r s = ψ s := fun hs ↦ by
    simp only [lspCoordObj_def, ψ, abs_of_nonneg hs]
  rw [hψ ha, hψ (ha.trans hab.le)]
  refine strict_lt_of_pos_deriv_Ioo hab
    (fun s hs ↦ (lspCoordSmooth_hasDerivAt hθ hβ (ha.trans hs.1)).continuousAt.continuousWithinAt)
    (fun s hs ↦ lspCoordSmooth_hasDerivAt hθ hβ (ha.trans hs.1.le)) fun s hs ↦ ?_
  have hs_nn : 0 ≤ s := ha.trans hs.1.le
  refine div_pos ?_ (by positivity)
  rw [lspCoord_quadratic_factor hdisc.le]
  rcases hbranch with hhi | hlo
  · exact mul_pos (by linarith [hs.1, Real.sqrt_nonneg ((r + θ) ^ 2 - 4 * β)]) (by linarith [hs.1])
  · exact mul_pos_of_neg_of_neg (by linarith [hs.2])
      (by linarith [hs.2, Real.sqrt_nonneg ((r + θ) ^ 2 - 4 * β)])

private lemma lspCoord_psi_strictAnti {θ β r : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hdisc : 4 * β < (r + θ) ^ 2) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hlo : ((r - θ - Real.sqrt ((r + θ) ^ 2 - 4 * β)) / 2) ≤ a)
    (hhi : b ≤ ((r - θ + Real.sqrt ((r + θ) ^ 2 - 4 * β)) / 2)) :
    lspCoordObj θ β r b < lspCoordObj θ β r a := by
  set ψ : ℝ → ℝ := fun s ↦ Real.log (1 + s / θ) + (s - r) ^ 2 / (2 * β)
  have hψ : ∀ {s : ℝ}, 0 ≤ s → lspCoordObj θ β r s = ψ s := fun hs ↦ by
    simp only [lspCoordObj_def, ψ, abs_of_nonneg hs]
  rw [hψ ha, hψ (ha.trans hab.le)]
  refine strict_lt_of_neg_deriv_Ioo hab
    (fun s hs ↦ (lspCoordSmooth_hasDerivAt hθ hβ (ha.trans hs.1)).continuousAt.continuousWithinAt)
    (fun s hs ↦ lspCoordSmooth_hasDerivAt hθ hβ (ha.trans hs.1.le)) fun s hs ↦ ?_
  have hs_nn : 0 ≤ s := ha.trans hs.1.le
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  rw [lspCoord_quadratic_factor hdisc.le]
  exact mul_neg_of_pos_of_neg (by linarith [hs.1]) (by linarith [hs.2])

/-- At `r = 0`, `0` is the strict global minimizer of `lspCoordObj \theta \beta 0` for all
`\theta > 0, \beta > 0`. -/
theorem lspCoordObj_zero_strictMin {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) {u : ℝ} (hu : u ≠ 0) :
    lspCoordObj θ β 0 0 < lspCoordObj θ β 0 u := by
  simp only [lspCoordObj_def, abs_zero, zero_div, add_zero, Real.log_one, sub_zero, zero_pow
    two_ne_zero]
  have hlog : 0 ≤ Real.log (1 + |u| / θ) :=
    Real.log_nonneg (by linarith [div_nonneg (abs_nonneg u) hθ.le])
  have hsq : 0 < u ^ 2 / (2 * β) := div_pos (sq_pos_iff.2 hu) (by positivity)
  linarith

/-- Sharp global minimality of the positive critical point `u_+` on `ℝ` when `r > 0`,
`4\beta < (r + \theta)^2`, `u_+ > 0`, and `u_+` strictly beats `0`. -/
theorem lspCoordObj_pos_strictMin {θ β r : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hr : 0 < r)
    (hdisc : 4 * β < (r + θ) ^ 2)
    (hpos : 0 < (r - θ + Real.sqrt ((r + θ) ^ 2 - 4 * β)) / 2)
    (hbeat : lspCoordObj θ β r ((r - θ + Real.sqrt ((r + θ) ^ 2 - 4 * β)) / 2) <
      lspCoordObj θ β r 0) {u : ℝ}
    (hu : u ≠ (r - θ + Real.sqrt ((r + θ) ^ 2 - 4 * β)) / 2) :
    lspCoordObj θ β r ((r - θ + Real.sqrt ((r + θ) ^ 2 - 4 * β)) / 2) < lspCoordObj θ β r u := by
  set uPlus := (r - θ + Real.sqrt ((r + θ) ^ 2 - 4 * β)) / 2
  set uMinus := (r - θ - Real.sqrt ((r + θ) ^ 2 - 4 * β)) / 2
  have hnonneg : ∀ v : ℝ, 0 ≤ v → v ≠ uPlus → lspCoordObj θ β r uPlus < lspCoordObj θ β r v := by
    intro v hv hvn
    rcases lt_or_gt_of_ne hvn with hlt | hgt
    · rcases le_or_gt uMinus 0 with hm | hm
      · exact lspCoord_psi_strictAnti hθ hβ hdisc hv hlt (hm.trans hv) le_rfl
      · rcases le_or_gt v uMinus with hvm | hmv
        · rcases hv.eq_or_lt with rfl | hv_pos
          · exact hbeat
          · exact hbeat.trans (lspCoord_psi_strictMono hθ hβ hdisc le_rfl hv_pos (Or.inr hvm))
        · exact lspCoord_psi_strictAnti hθ hβ hdisc hv hlt hmv.le le_rfl
    · exact lspCoord_psi_strictMono hθ hβ hdisc hpos.le hgt (Or.inl le_rfl)
  rcases le_or_gt 0 u with hu0 | hu0
  · exact hnonneg u hu0 hu
  · have hneg := lspCoordObj_neg_gt_pos hβ hr hu0 θ
    rcases eq_or_ne (-u) uPlus with heq | hne
    · rw [← heq]; exact hneg
    · exact (hnonneg (-u) (neg_nonneg.2 hu0.le) hne).trans hneg

private lemma strict_lt_of_nonneg_deriv_Ioo_split {θ β r : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hdisc : (r + θ) ^ 2 ≤ 4 * β) {u : ℝ} (hu : 0 < u) :
    lspCoordObj θ β r 0 < lspCoordObj θ β r u := by
  set ψ : ℝ → ℝ := fun s ↦ Real.log (1 + s / θ) + (s - r) ^ 2 / (2 * β)
  have hψ : ∀ {s : ℝ}, 0 ≤ s → lspCoordObj θ β r s = ψ s := fun hs ↦ by
    simp only [lspCoordObj_def, ψ, abs_of_nonneg hs]
  rw [hψ le_rfl, hψ hu.le]
  have hfac : ∀ s : ℝ, s ^ 2 + (θ - r) * s + (β - θ * r) =
      (s - (r - θ) / 2) ^ 2 + (4 * β - (r + θ) ^ 2) / 4 := fun s ↦ by ring
  have hderiv_pos : ∀ {a b : ℝ}, 0 ≤ a → a < b →
      (∀ s ∈ Ioo a b, s ≠ (r - θ) / 2) → ψ a < ψ b := fun ha hab hne ↦ by
    refine strict_lt_of_pos_deriv_Ioo hab
      (fun s hs ↦ (lspCoordSmooth_hasDerivAt hθ hβ (ha.trans hs.1)).continuousAt.continuousWithinAt)
      (fun s hs ↦ lspCoordSmooth_hasDerivAt hθ hβ (ha.trans hs.1.le)) fun s hs ↦ ?_
    refine div_pos ?_ (by positivity [ha.trans hs.1.le])
    rw [hfac s]
    have hsq : 0 < (s - (r - θ) / 2) ^ 2 := sq_pos_iff.2 (sub_ne_zero.2 (hne s hs))
    have hd : 0 ≤ (4 * β - (r + θ) ^ 2) / 4 := by linarith
    linarith
  set m : ℝ := (r - θ) / 2
  by_cases hm : m ∈ Ioo 0 u
  · exact (hderiv_pos le_rfl hm.1 fun _ h ↦ h.2.ne).trans
      (hderiv_pos hm.1.le hm.2 fun _ h ↦ h.1.ne')
  · exact hderiv_pos le_rfl hu fun _ h heq ↦ hm (heq ▸ h)

private lemma lspCoordObj_zero_strictMin_of_disc_le {θ β r : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hdisc : (|r| + θ) ^ 2 ≤ 4 * β) {u : ℝ} (hu : u ≠ 0) :
    lspCoordObj θ β r 0 < lspCoordObj θ β r u := by
  have hpos : ∀ {a : ℝ}, (a + θ) ^ 2 ≤ 4 * β → 0 ≤ a → ∀ {v : ℝ}, v ≠ 0 →
      lspCoordObj θ β a 0 < lspCoordObj θ β a v := fun ha_disc ha v hv ↦ by
    rcases hv.lt_or_gt with hv_neg | hv_pos
    · rcases ha.eq_or_lt with rfl | ha_pos
      · exact lspCoordObj_zero_strictMin hθ hβ hv
      · exact (strict_lt_of_nonneg_deriv_Ioo_split hθ hβ ha_disc (neg_pos.2 hv_neg)).trans
          (lspCoordObj_neg_gt_pos hβ ha_pos hv_neg θ)
    · exact strict_lt_of_nonneg_deriv_Ioo_split hθ hβ ha_disc hv_pos
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr] at hdisc; exact hpos hdisc hr hu
  · rw [abs_of_neg hr] at hdisc
    have h1 := lspCoordObj_neg θ β r 0
    have h2 := lspCoordObj_neg θ β r u
    rw [neg_zero] at h1
    rw [← h1, ← h2]
    exact hpos hdisc (neg_pos.2 hr).le (neg_ne_zero.2 hu)

private lemma lspCoordObj_pos_zero_strictMin_of_root_nonpos {θ β r : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (hr : 0 < r) (hdisc : 4 * β < (r + θ) ^ 2)
    (hroot : (r - θ + Real.sqrt ((r + θ) ^ 2 - 4 * β)) / 2 ≤ 0) {u : ℝ} (hu : u ≠ 0) :
    lspCoordObj θ β r 0 < lspCoordObj θ β r u := by
  rcases hu.lt_or_gt with hu_neg | hu_pos
  · exact (lspCoord_psi_strictMono hθ hβ hdisc le_rfl (neg_pos.2 hu_neg) (Or.inl hroot)).trans
      (lspCoordObj_neg_gt_pos hβ hr hu_neg θ)
  · exact lspCoord_psi_strictMono hθ hβ hdisc le_rfl hu_pos (Or.inl hroot)

/-- Sharp global minimality of `0` on `ℝ` when `r > 0`, `4\beta < (r + \theta)^2`, and `0` strictly
beats `u_+`. -/
theorem lspCoordObj_pos_zero_strictMin_of_lt {θ β r : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hr : 0 < r)
    (hdisc : 4 * β < (r + θ) ^ 2)
    (hbeat : lspCoordObj θ β r 0 <
      lspCoordObj θ β r ((r - θ + Real.sqrt ((r + θ) ^ 2 - 4 * β)) / 2)) {u : ℝ} (hu : u ≠ 0) :
    lspCoordObj θ β r 0 < lspCoordObj θ β r u := by
  set uPlus := (r - θ + Real.sqrt ((r + θ) ^ 2 - 4 * β)) / 2
  set uMinus := (r - θ - Real.sqrt ((r + θ) ^ 2 - 4 * β)) / 2
  have hnonneg : ∀ v : ℝ, 0 < v → lspCoordObj θ β r 0 < lspCoordObj θ β r v := by
    intro v hv
    rcases le_or_gt uPlus 0 with hp | hp
    · exact lspCoord_psi_strictMono hθ hβ hdisc le_rfl hv (Or.inl hp)
    · have hm : 0 < uMinus := by
        by_contra hle; push Not at hle
        have := lspCoord_psi_strictAnti hθ hβ hdisc le_rfl hp hle le_rfl; linarith
      rcases le_or_gt v uMinus with hvm | hmv
      · exact lspCoord_psi_strictMono hθ hβ hdisc le_rfl hv (Or.inr hvm)
      · rcases lt_trichotomy v uPlus with hvp | rfl | hvp
        · exact hbeat.trans (lspCoord_psi_strictAnti hθ hβ hdisc hv.le hvp hmv.le le_rfl)
        · exact hbeat
        · exact hbeat.trans (lspCoord_psi_strictMono hθ hβ hdisc hp.le hvp (Or.inl le_rfl))
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · exact (hnonneg (-u) (neg_pos.2 hu0)).trans (lspCoordObj_neg_gt_pos hβ hr hu0 θ)
  · exact (hu rfl).elim
  · exact hnonneg u hu0

/-- When `r \ne 0` and `0 < \beta < \theta |r|`, `lspProxCoord \theta \beta r` is the strict global
minimizer of `lspCoordObj \theta \beta r` on `ℝ`. -/
theorem lspCoordObj_strictMin_of_lt {θ β r : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hr : r ≠ 0)
    (hsmall : β < θ * |r|) {u : ℝ} (hu : u ≠ lspProxCoord θ β r) :
    lspCoordObj θ β r (lspProxCoord θ β r) < lspCoordObj θ β r u := by
  have hpos_core : ∀ {a : ℝ} (ha : 0 < a) (hsa : β < θ * a) {v : ℝ}
      (hv : v ≠ (a - θ + Real.sqrt ((a + θ) ^ 2 - 4 * β)) / 2),
      lspCoordObj θ β a ((a - θ + Real.sqrt ((a + θ) ^ 2 - 4 * β)) / 2) <
        lspCoordObj θ β a v := by
    intro a ha hsa v hv
    have hdisc : 4 * β < (a + θ) ^ 2 := by nlinarith [sq_nonneg (a - θ)]
    have hs_gt : |a - θ| < Real.sqrt ((a + θ) ^ 2 - 4 * β) := by
      rw [← Real.sqrt_sq (abs_nonneg (a - θ))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [sq_abs]; nlinarith)
    have hup : 0 < (a - θ + Real.sqrt ((a + θ) ^ 2 - 4 * β)) / 2 := by
      linarith [(abs_lt.1 hs_gt).1]
    have hum : (a - θ - Real.sqrt ((a + θ) ^ 2 - 4 * β)) / 2 < 0 := by
      linarith [(abs_lt.1 hs_gt).2]
    exact lspCoordObj_pos_strictMin hθ hβ ha hdisc hup
      (lspCoord_psi_strictAnti hθ hβ hdisc le_rfl hup hum.le le_rfl) hv
  rcases hr.lt_or_gt with hneg | hpos
  · have hp_eq : lspProxCoord θ β r = -((-r - θ + Real.sqrt ((-r + θ) ^ 2 - 4 * β)) / 2) := by
      rw [lspProxCoord_def, Real.sign_of_neg hneg, abs_of_neg hneg]; ring
    rw [hp_eq]
    have heq1 : lspCoordObj θ β r (-((-r - θ + Real.sqrt ((-r + θ) ^ 2 - 4 * β)) / 2)) =
        lspCoordObj θ β (-r) ((-r - θ + Real.sqrt ((-r + θ) ^ 2 - 4 * β)) / 2) := by
      simpa using (lspCoordObj_neg θ β (-r) ((-r - θ + Real.sqrt ((-r + θ) ^ 2 - 4 * β)) / 2))
    have heq2 : lspCoordObj θ β r u = lspCoordObj θ β (-r) (-u) := by
      simpa using (lspCoordObj_neg θ β (-r) (-u))
    rw [heq1, heq2]
    refine hpos_core (neg_pos.2 hneg) (by rwa [abs_of_neg hneg] at hsmall) ?_
    intro heq; apply hu; rw [hp_eq]; linarith
  · have hp_eq : lspProxCoord θ β r = (r - θ + Real.sqrt ((r + θ) ^ 2 - 4 * β)) / 2 := by
      rw [lspProxCoord_def, Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]
    rw [hp_eq] at hu ⊢
    exact hpos_core hpos (by rwa [abs_of_pos hpos] at hsmall) hu

private lemma exists_min_lspCoordObj {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (r : ℝ) :
    ∃ u₀ : ℝ, ∀ u : ℝ, lspCoordObj θ β r u₀ ≤ lspCoordObj θ β r u := by
  let R : ℝ := 2 * |r| + 1
  have h0_mem : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith [abs_nonneg r], by linarith [abs_nonneg r]⟩
  have hcont : ContinuousOn (lspCoordObj θ β r) (Icc (-R) R) :=
    (Continuous.add (Continuous.log (by fun_prop) fun u ↦ by positivity) (by fun_prop)).continuousOn
  obtain ⟨u₀, _, hu₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0_mem⟩ hcont
  refine ⟨u₀, fun u ↦ ?_⟩
  by_cases hu : u ∈ Icc (-R) R
  · exact hu₀_min hu
  · refine (hu₀_min h0_mem).trans ?_
    have hgt : R < |u| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with h1 | h2
      · rw [abs_of_neg (by linarith [abs_nonneg r])]; linarith
      · rw [abs_of_pos (by linarith [abs_nonneg r])]; linarith
    have habs : |r| < |u - r| := by
      linarith [sub_le_iff_le_add.2 (by simpa [sub_add_cancel] using abs_add_le (u - r) r)]
    have hsq : r ^ 2 ≤ (u - r) ^ 2 := by
      rw [← sq_abs r, ← sq_abs (u - r)]; exact sq_le_sq.2 (by rw [abs_abs, abs_abs]; exact habs.le)
    have hlog : 0 ≤ Real.log (1 + |u| / θ) :=
      Real.log_nonneg (by linarith [div_nonneg (abs_nonneg u) hθ.le])
    simp only [lspCoordObj_def, abs_zero, zero_div, add_zero, Real.log_one, zero_sub, neg_sq]
    linarith [div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 2 * β)]

private lemma proxOp_lspLoss_coord_eq_of_strictMin {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (x : Eucl n) {i : Fin n} {u₀ : ℝ}
    (hstrict : ∀ u : ℝ, u ≠ u₀ → lspCoordObj θ β (x i) u₀ < lspCoordObj θ β (x i) u) :
    proxOp (lspLoss θ) β x i = u₀ := by
  let φ : Eucl n → EReal := fun z ↦ (lspLoss θ z : EReal)
  let γ : ℝ≥0 := Real.toNNReal β
  have hγ : 0 < γ := Real.toNNReal_pos.2 hβ
  have hγ_coe : (γ : ℝ) = β := Real.coe_toNNReal β hβ.le
  have hsum_eq : ∀ z : Eucl n, lspLoss θ z + ‖x - z‖ ^ 2 / (2 * β) =
      ∑ j : Fin n, lspCoordObj θ β (x j) (z j) := fun z ↦ by
    rw [lspLoss_def, EuclideanSpace.norm_sq_eq, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [lspCoordObj_def, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [show (x j - z j) ^ 2 = (z j - x j) ^ 2 by ring]
  choose umin hmin using fun j : Fin n ↦ exists_min_lspCoordObj hθ hβ (x j)
  let p₀ : Eucl n := WithLp.toLp 2 umin
  have hp₀_mem : p₀ ∈ TauCeti.moreauYosidaResolvent φ γ x := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, dist_eq_norm, dist_eq_norm,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hγ_coe, hsum_eq, hsum_eq]
    exact Finset.sum_le_sum fun j _ ↦ hmin j (z j)
  have hp_mem : proxOp (lspLoss θ) β x ∈ TauCeti.moreauYosidaResolvent φ γ x := by
    rw [proxOp_def]; exact TauCeti.proximalMap_mem_of_nonempty ⟨p₀, hp₀_mem⟩
  set p := proxOp (lspLoss θ) β x
  let p' : Eucl n := WithLp.toLp 2 (Function.update (fun j ↦ p j) i u₀)
  have hle := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hγ hp_mem p'
  rw [dist_eq_norm, dist_eq_norm, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    hγ_coe, hsum_eq, hsum_eq] at hle
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j ↦ lspCoordObj θ β (x j) (p' j)) (Finset.mem_univ i)] at hle
  have hrest : ∑ j ∈ Finset.univ.erase i, lspCoordObj θ β (x j) (p j) =
      ∑ j ∈ Finset.univ.erase i, lspCoordObj θ β (x j) (p' j) :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp [p', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hpi : p' i = u₀ := by simp [p']
  rw [hrest, hpi] at hle
  by_contra hne
  exact absurd (hstrict (p i) hne) (not_lt.2 (le_of_add_le_add_right hle))

/-- At `x_i = 0`, `proxOp (lspLoss \theta) \beta x i = 0` for all `\theta > 0` and `\beta > 0`. -/
theorem proxOp_lspLoss_eq_zero {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : x i = 0) :
    proxOp (lspLoss θ) β x i = 0 :=
  proxOp_lspLoss_coord_eq_of_strictMin hθ hβ x fun _ hu ↦ by
    simpa [hi] using lspCoordObj_zero_strictMin hθ hβ hu

/-- Closed-form elementwise LSP proximal operator for all `0 < \beta < \theta |x_i|`. -/
theorem proxOp_lspLoss_eq_lspProxCoord {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : x i ≠ 0) (hsmall : β < θ * |x i|) :
    proxOp (lspLoss θ) β x i = lspProxCoord θ β (x i) :=
  proxOp_lspLoss_coord_eq_of_strictMin hθ hβ x fun _ hu ↦
    lspCoordObj_strictMin_of_lt hθ hβ hi hsmall hu

/-- Sharp elementwise LSP proximal formula when the positive critical point strictly beats `0`. -/
theorem proxOp_lspLoss_eq_lspProxCoord_of_lt {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : x i ≠ 0)
    (hdisc : 4 * β < (|x i| + θ) ^ 2)
    (hpos : 0 < (|x i| - θ + Real.sqrt ((|x i| + θ) ^ 2 - 4 * β)) / 2)
    (hbeat : lspCoordObj θ β |x i| ((|x i| - θ + Real.sqrt ((|x i| + θ) ^ 2 - 4 * β)) / 2) <
      lspCoordObj θ β |x i| 0) :
    proxOp (lspLoss θ) β x i = lspProxCoord θ β (x i) := by
  refine proxOp_lspLoss_coord_eq_of_strictMin hθ hβ x fun u hu ↦ ?_
  rcases hi.lt_or_gt with hneg | hpos_x
  · have hp_eq : lspProxCoord θ β (x i) =
        -((|x i| - θ + Real.sqrt ((|x i| + θ) ^ 2 - 4 * β)) / 2) := by
      rw [lspProxCoord_def, Real.sign_of_neg hneg]; ring
    rw [hp_eq]
    have heq1 : lspCoordObj θ β (x i)
        (-((|x i| - θ + Real.sqrt ((|x i| + θ) ^ 2 - 4 * β)) / 2)) =
        lspCoordObj θ β |x i| ((|x i| - θ + Real.sqrt ((|x i| + θ) ^ 2 - 4 * β)) / 2) := by
      rw [abs_of_neg hneg]
      simpa using (lspCoordObj_neg θ β (-(x i))
        ((-(x i) - θ + Real.sqrt ((-(x i) + θ) ^ 2 - 4 * β)) / 2))
    have heq2 : lspCoordObj θ β (x i) u = lspCoordObj θ β |x i| (-u) := by
      rw [abs_of_neg hneg]; simpa using (lspCoordObj_neg θ β (-(x i)) (-u))
    rw [heq1, heq2]
    refine lspCoordObj_pos_strictMin hθ hβ (abs_pos.2 hi) hdisc hpos hbeat ?_
    intro heq; apply hu; rw [hp_eq]; linarith
  · have hp_eq : lspProxCoord θ β (x i) =
        (x i - θ + Real.sqrt ((x i + θ) ^ 2 - 4 * β)) / 2 := by
      rw [lspProxCoord_def, Real.sign_of_pos hpos_x, abs_of_pos hpos_x, one_mul]
    rw [abs_of_pos hpos_x] at hdisc hpos hbeat; rw [hp_eq] at hu ⊢
    exact lspCoordObj_pos_strictMin hθ hβ hpos_x hdisc hpos hbeat hu

/-- Sharp elementwise LSP proximal collapse to `0` for `x_i ≠ 0` when `4\beta < (|x_i| + \theta)^2`
and `0` strictly beats the outer critical point. -/
theorem proxOp_lspLoss_eq_zero_of_lt {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : x i ≠ 0)
    (hdisc : 4 * β < (|x i| + θ) ^ 2)
    (hbeat : lspCoordObj θ β |x i| 0 <
      lspCoordObj θ β |x i| ((|x i| - θ + Real.sqrt ((|x i| + θ) ^ 2 - 4 * β)) / 2)) :
    proxOp (lspLoss θ) β x i = 0 := by
  refine proxOp_lspLoss_coord_eq_of_strictMin hθ hβ x fun u hu ↦ ?_
  rcases hi.lt_or_gt with hneg | hpos
  · have h0 : lspCoordObj θ β (x i) 0 = lspCoordObj θ β |x i| 0 := by
      simpa [abs_of_neg hneg] using lspCoordObj_neg θ β (-(x i)) 0
    have heq : lspCoordObj θ β (x i) u = lspCoordObj θ β |x i| (-u) := by
      simpa [abs_of_neg hneg] using lspCoordObj_neg θ β (-(x i)) (-u)
    rw [h0, heq]
    exact lspCoordObj_pos_zero_strictMin_of_lt hθ hβ (abs_pos.2 hi) hdisc hbeat (neg_ne_zero.2 hu)
  · rw [abs_of_pos hpos] at hdisc hbeat
    exact lspCoordObj_pos_zero_strictMin_of_lt hθ hβ hpos hdisc hbeat hu

/-- Elementwise LSP proximal collapse to `0` whenever `(|x_i| + \theta)^2 \le 4\beta`. -/
theorem proxOp_lspLoss_eq_zero_of_disc_le {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hdisc : (|x i| + θ) ^ 2 ≤ 4 * β) :
    proxOp (lspLoss θ) β x i = 0 :=
  proxOp_lspLoss_coord_eq_of_strictMin hθ hβ x fun _ hu ↦
    lspCoordObj_zero_strictMin_of_disc_le hθ hβ hdisc hu

/-- Elementwise LSP proximal collapse to `0` whenever `4\beta < (|x_i| + \theta)^2` and the outer
critical point satisfies `(|x_i| - \theta + \sqrt{(|x_i| + \theta)^2 - 4\beta}) / 2 \le 0`. -/
theorem proxOp_lspLoss_eq_zero_of_root_nonpos {θ β : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hdisc : 4 * β < (|x i| + θ) ^ 2)
    (hroot : (|x i| - θ + Real.sqrt ((|x i| + θ) ^ 2 - 4 * β)) / 2 ≤ 0) :
    proxOp (lspLoss θ) β x i = 0 := by
  by_cases hi : x i = 0
  · exact proxOp_lspLoss_eq_zero hθ hβ x hi
  · refine proxOp_lspLoss_coord_eq_of_strictMin hθ hβ x fun u hu ↦ ?_
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · have h0 : lspCoordObj θ β (x i) 0 = lspCoordObj θ β |x i| 0 := by
        simpa [abs_of_neg hneg] using lspCoordObj_neg θ β (-(x i)) 0
      have heq : lspCoordObj θ β (x i) u = lspCoordObj θ β |x i| (-u) := by
        simpa [abs_of_neg hneg] using lspCoordObj_neg θ β (-(x i)) (-u)
      rw [h0, heq]
      exact lspCoordObj_pos_zero_strictMin_of_root_nonpos hθ hβ (abs_pos.2 hi) hdisc hroot
        (neg_ne_zero.2 hu)
    · rw [abs_of_pos hpos] at hdisc hroot
      exact lspCoordObj_pos_zero_strictMin_of_root_nonpos hθ hβ hpos hdisc hroot hu

/-! ### Section 3: Explicit LSP Proximal Flow Vector Field -/

/-- Explicit piecewise vector field for the LSP proximal flow:
`-\mathrm{sign}(x_i) / (\theta + |x_i|)` for `x_i \ne 0` and `0` for `x_i = 0`. -/
@[expose] def lspFlowRHS (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ if x i = 0 then 0 else -(Real.sign (x i)) / (θ + |x i|))

/-- Coordinate formula for `lspFlowRHS`. -/
@[simp, grind =] theorem lspFlowRHS_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    lspFlowRHS θ x i = if x i = 0 then 0 else -(Real.sign (x i)) / (θ + |x i|) := rfl

private lemma sign_mul_abs_eq (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt, one_mul]

/-- Explicit coordinate formula for `proxFlowRHS (lspLoss \theta) x`. -/
theorem proxFlowRHS_lspLoss_apply {θ : ℝ} (hθ : 0 < θ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    proxFlowRHS (lspLoss θ) x i = if x i = 0 then 0 else -(Real.sign (x i)) / (θ + |x i|) := by
  have hlim : Tendsto (fun β : ℝ ↦ β⁻¹ * (proxOp (lspLoss θ) β x i - x i)) (𝓝[>] 0)
      (𝓝 (proxFlowRHS (lspLoss θ) x i)) := by
    have hc := ((EuclideanSpace.proj i).continuous.continuousAt.tendsto).comp
      (tendsto_proxOp_sub_div_lspLoss hθ x)
    exact hc.congr fun β ↦ by simp [PiLp.smul_apply, PiLp.sub_apply]
  by_cases hi : x i = 0
  · rw [ite_eq_left hi]
    have h0 : Tendsto (fun β : ℝ ↦ β⁻¹ * (proxOp (lspLoss θ) β x i - x i)) (𝓝[>] 0)
        (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun β (hβ : 0 < β) ↦ by
        dsimp only; rw [proxOp_lspLoss_eq_zero hθ hβ x hi, hi, sub_zero, mul_zero])
    exact tendsto_nhds_unique hlim h0
  · rw [ite_eq_right hi]
    set r := |x i|; have hr : 0 < r := abs_pos.2 hi
    let g : ℝ → ℝ := fun β ↦ -(2 * Real.sign (x i)) / (Real.sqrt ((r + θ) ^ 2 - 4 * β) + (r + θ))
    have hcongr : ∀ᶠ β in 𝓝[>] 0, β⁻¹ * (proxOp (lspLoss θ) β x i - x i) = g β := by
      filter_upwards [Ioo_mem_nhdsGT (mul_pos hθ hr)] with β hβ
      rw [proxOp_lspLoss_eq_lspProxCoord hθ hβ.1 x hi hβ.2, lspProxCoord_def]
      set D := (r + θ) ^ 2 - 4 * β
      have hD : 0 < D := by nlinarith [sq_nonneg (r - θ), hβ.2]
      have hden : Real.sqrt D + (r + θ) ≠ 0 := by positivity [Real.sqrt_nonneg D]
      have hrat : (r - θ + Real.sqrt D) / 2 - r = -2 * β / (Real.sqrt D + (r + θ)) := by
        rw [eq_div_iff hden]; nlinarith [Real.sq_sqrt hD.le]
      calc β⁻¹ * (Real.sign (x i) * ((r - θ + Real.sqrt D) / 2) - x i)
          = β⁻¹ * (Real.sign (x i) * ((r - θ + Real.sqrt D) / 2) - Real.sign (x i) * r) := by
            rw [sign_mul_abs_eq (x i)]
        _ = β⁻¹ * (Real.sign (x i) * (-2 * β / (Real.sqrt D + (r + θ)))) := by
            rw [← mul_sub, hrat]
        _ = g β := by dsimp only [g, D]; field_simp [hβ.1.ne', hden]
    have hcont : ContinuousAt g 0 := ContinuousAt.div continuousAt_const
      ((Continuous.continuousAt (by fun_prop)).add continuousAt_const) (by
        simp only [mul_zero, sub_zero, Real.sqrt_sq (by positivity : 0 ≤ r + θ)]; positivity)
    have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 (-(Real.sign (x i)) / (θ + |x i|))) := by
      have ht : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hval : g 0 = -(Real.sign (x i)) / (θ + |x i|) := by
        simp only [g, mul_zero, sub_zero, Real.sqrt_sq (by positivity : 0 ≤ r + θ)]
        have htr : θ + r ≠ 0 := by positivity
        field_simp [htr]; ring
      rwa [hval] at ht
    exact tendsto_nhds_unique hlim (hg_lim.congr' (hcongr.mono fun _ h ↦ h.symm))

/-- Vector form of the LSP proximal flow right-hand side. -/
theorem proxFlowRHS_lspLoss_eq {θ : ℝ} (hθ : 0 < θ) (x : EuclideanSpace ℝ (Fin n)) :
    proxFlowRHS (lspLoss θ) x = lspFlowRHS θ x := by
  ext i; exact proxFlowRHS_lspLoss_apply hθ x i

/-- Direct proximal limit yielding `lspFlowRHS \theta x`. -/
theorem tendsto_proxOp_sub_div_lspLoss_eq_lspFlowRHS {θ : ℝ} (hθ : 0 < θ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun β : ℝ ↦ β⁻¹ • (proxOp (lspLoss θ) β x - x)) (𝓝[>] 0)
      (𝓝 (lspFlowRHS θ x)) := by
  rw [← proxFlowRHS_lspLoss_eq hθ x]; exact tendsto_proxOp_sub_div_lspLoss hθ x

/-- For `n \ge 1`, `proxFlowRHS (lspLoss \theta)` is discontinuous at `0`. -/
theorem not_continuousAt_proxFlowRHS_lspLoss_zero [NeZero n] {θ : ℝ} (hθ : 0 < θ) :
    ¬ ContinuousAt (proxFlowRHS (lspLoss θ) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      0 := by
  intro hc
  have hcoord : ContinuousAt (fun x : Eucl n ↦ proxFlowRHS (lspLoss θ) x 0) 0 :=
    (EuclideanSpace.proj 0).continuous.continuousAt.comp hc
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hseq : Tendsto (fun k : ℕ ↦ EuclideanSpace.single (0 : Fin n) (((k : ℝ) + 1)⁻¹))
      atTop (𝓝 (0 : Eucl n)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hinv.congr' (Eventually.of_forall fun k ↦ Eq.symm ?_)
    dsimp only
    have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    rw [← sq_eq_sq₀ (norm_nonneg _) hk.le, EuclideanSpace.norm_sq_eq,
      Finset.sum_eq_single (0 : Fin n) (fun _ _ hj ↦ by simp [EuclideanSpace.single, hj.symm])
        (fun hi ↦ (hi (Finset.mem_univ 0)).elim)]
    simp [EuclideanSpace.single, Real.norm_eq_abs, sq_abs]
  have hval := hcoord.tendsto.comp hseq
  have h0 : proxFlowRHS (lspLoss θ) (0 : Eucl n) 0 = 0 := by
    rw [proxFlowRHS_lspLoss_apply hθ]; simp
  have hnonzero : Tendsto (fun k : ℕ ↦ proxFlowRHS (lspLoss θ)
      (EuclideanSpace.single (0 : Fin n) (((k : ℝ) + 1)⁻¹)) 0) atTop (𝓝 (-θ⁻¹)) := by
    have heq : (fun k : ℕ ↦ proxFlowRHS (lspLoss θ)
        (EuclideanSpace.single (0 : Fin n) (((k : ℝ) + 1)⁻¹)) 0) =
        fun k : ℕ ↦ -1 / (θ + ((k : ℝ) + 1)⁻¹) := by
      ext k; have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      rw [proxFlowRHS_lspLoss_apply hθ]
      simp [EuclideanSpace.single, hk.ne', Real.sign_of_pos hk, abs_of_pos hk]
    rw [heq]
    have hlim : Tendsto (fun k : ℕ ↦ -1 / (θ + ((k : ℝ) + 1)⁻¹)) atTop (𝓝 (-1 / (θ + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hinv) (by linarith)
    simpa [div_eq_mul_inv] using hlim
  have hcontr := tendsto_nhds_unique hval hnonzero
  rw [h0] at hcontr; exact (neg_ne_zero.2 (inv_ne_zero hθ.ne')).symm hcontr

/-! ### Section 4: Counterexamples to Piecewise LSP Proximal Formula -/

/-- Counterexample showing the extra factor `\theta` in `4\theta\beta` breaks the LSP proximal
formula: at `\theta = 2, \beta = 1, x = (10)`, `10 - 2 \ge \sqrt{(10 + 2)^2 - 4 \cdot 2 \cdot 1}`
fails and `(8 + \sqrt{136})/2` differs from the true proximal point `4 + \sqrt{35}`. -/
theorem counterexample_lspProx_extra_theta :
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 10
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < (2 : ℝ) ^ 2 ∧
      proxOp (lspLoss 2) 1 x 0 = 4 + Real.sqrt 35 ∧
      ((Real.sqrt ((10 + 2) ^ 2 - 4 * 2 * 1) - 2 + 10) / 2) * Real.sign 10 ≠
        proxOp (lspLoss 2) 1 x 0 ∧
      ¬ ((10 : ℝ) - 2 ≥ Real.sqrt ((10 + 2) ^ 2 - 4 * 2 * 1)) ∧
      lspCoordObj 2 1 10 (proxOp (lspLoss 2) 1 x 0) < lspCoordObj 2 1 10 0 ∧
      lspCoordObj 2 1 10 (proxOp (lspLoss 2) 1 x 0) <
        lspCoordObj 2 1 10
          (((Real.sqrt ((10 + 2) ^ 2 - 4 * 2 * 1) - 2 + 10) / 2) * Real.sign 10) := by
  let x : Eucl 1 := EuclideanSpace.single 0 10
  have hx0 : x 0 = 10 := by simp [x, EuclideanSpace.single]
  have hpc : lspProxCoord 2 1 10 = 4 + Real.sqrt 35 := by
    rw [lspProxCoord_def, abs_of_pos (by norm_num : (0 : ℝ) < 10),
      Real.sign_of_pos (by norm_num : (0 : ℝ) < 10), one_mul,
      show (10 + 2 : ℝ) ^ 2 - 4 * 1 = 2 ^ 2 * 35 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  have hprox : proxOp (lspLoss 2) 1 x 0 = 4 + Real.sqrt 35 := by
    rw [proxOp_lspLoss_eq_lspProxCoord (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1) x
      (by rw [hx0]; norm_num) (by rw [hx0]; norm_num), hx0, hpc]
  have hpaper_ne : ((Real.sqrt ((10 + 2) ^ 2 - 4 * 2 * 1) - 2 + 10) / 2) * Real.sign 10 ≠
      proxOp (lspLoss 2) 1 x 0 := by
    rw [hprox, Real.sign_of_pos (by norm_num : (0 : ℝ) < 10), mul_one]
    have hlt : Real.sqrt 136 < 2 * Real.sqrt 35 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [show ((10 + 2 : ℝ) ^ 2 - 4 * 2 * 1) = 136 by norm_num]
    intro h; linarith
  have hcond : ¬ ((10 : ℝ) - 2 ≥ Real.sqrt ((10 + 2) ^ 2 - 4 * 2 * 1)) := by
    intro h
    have h8 : Real.sqrt 64 < Real.sqrt ((10 + 2) ^ 2 - 4 * 2 * 1) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h8; linarith
  have hmin : ∀ u : ℝ, u ≠ 4 + Real.sqrt 35 →
      lspCoordObj 2 1 10 (4 + Real.sqrt 35) < lspCoordObj 2 1 10 u := fun u hu ↦ by
    have hm := lspCoordObj_strictMin_of_lt (θ := 2) (β := 1) (r := 10) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (u := u) (by rwa [hpc])
    rwa [hpc] at hm
  refine ⟨by norm_num, by norm_num, by norm_num, hprox, hpaper_ne, hcond, ?_, ?_⟩
  · rw [hprox]; exact hmin 0 (by positivity)
  · rw [hprox] at hpaper_ne ⊢; exact hmin _ hpaper_ne

/-- Counterexample showing sign and guard failure for `x_i < 0`: at `\theta = 2, \beta = 1,
x = (-10)`, `x_0 - \theta < 0 \le \sqrt{\cdots}` fails (both with `4\theta\beta` and with `4\beta`),
whereas the true proximal point is `-(4 + \sqrt{35})` with strictly smaller objective than `0`. -/
theorem counterexample_lspProx_negative_coord :
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-10)
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < (2 : ℝ) ^ 2 ∧ x 0 < 0 ∧
      ¬ (x 0 - 2 ≥ Real.sqrt ((x 0 + 2) ^ 2 - 4 * 2 * 1)) ∧
      ¬ (x 0 - 2 ≥ Real.sqrt ((x 0 + 2) ^ 2 - 4 * 1)) ∧
      proxOp (lspLoss 2) 1 x 0 = -(4 + Real.sqrt 35) ∧
      proxOp (lspLoss 2) 1 x 0 ≠ 0 ∧
      lspCoordObj 2 1 (-10) (proxOp (lspLoss 2) 1 x 0) < lspCoordObj 2 1 (-10) 0 := by
  let x : Eucl 1 := EuclideanSpace.single 0 (-10)
  have hx0 : x 0 = -10 := by simp [x, EuclideanSpace.single]
  have hpc : lspProxCoord 2 1 (-10) = -(4 + Real.sqrt 35) := by
    rw [lspProxCoord_def, abs_of_neg (by norm_num : (-10 : ℝ) < 0),
      Real.sign_of_neg (by norm_num : (-10 : ℝ) < 0),
      show (-(-10 : ℝ) + 2) ^ 2 - 4 * 1 = 2 ^ 2 * 35 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  have hprox : proxOp (lspLoss 2) 1 x 0 = -(4 + Real.sqrt 35) := by
    rw [proxOp_lspLoss_eq_lspProxCoord (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1) x
      (by rw [hx0]; norm_num) (by rw [hx0]; norm_num), hx0, hpc]
  have hbeat : lspCoordObj 2 1 (-10) (-(4 + Real.sqrt 35)) < lspCoordObj 2 1 (-10) 0 := by
    have hm := lspCoordObj_strictMin_of_lt (θ := 2) (β := 1) (r := -10) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (u := 0)
      (by rw [hpc]; linarith [Real.sqrt_nonneg 35])
    rwa [hpc] at hm
  refine ⟨by norm_num, by norm_num, by norm_num, by rw [hx0]; norm_num,
    fun h ↦ by linarith [Real.sqrt_nonneg ((x 0 + 2) ^ 2 - 4 * 2 * 1), hx0],
    fun h ↦ by linarith [Real.sqrt_nonneg ((x 0 + 2) ^ 2 - 4 * 1), hx0],
    hprox, ?_, by rwa [hprox]⟩
  rw [hprox]; linarith [Real.sqrt_nonneg 35]

/-- Counterexample showing non-sufficiency of the guard
`x_i - \theta \ge \sqrt{(x_i + \theta)^2 - 4\beta}` even for `x_i > 0` with the corrected
discriminant: at `\theta = 1, \beta = 10, x = (6)`, the guard holds and the nonzero branch yields
`4`, yet `0` achieves strictly lower objective (`\log 5 + 1/5 > 9/5`), so
`proxOp (lspLoss 1) 10 x = 0`. -/
theorem counterexample_lspProx_guard_insufficient :
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 6
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 10 ∧ 0 < x 0 ∧
      x 0 - 1 ≥ Real.sqrt ((x 0 + 1) ^ 2 - 4 * 10) ∧
      ((Real.sqrt ((x 0 + 1) ^ 2 - 4 * 10) - 1 + x 0) / 2) * Real.sign (x 0) = 4 ∧
      lspCoordObj 1 10 6 0 < lspCoordObj 1 10 6 4 ∧
      proxOp (lspLoss 1) 10 x = 0 := by
  let x : Eucl 1 := EuclideanSpace.single 0 6
  have hx0 : x 0 = 6 := by simp [x, EuclideanSpace.single]
  have hlog5 : (8 : ℝ) / 5 < Real.log 5 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h5 : Real.exp (8 / 5) ^ 5 < (5 : ℝ) ^ 5 := by
      have hexp : Real.exp (8 / 5) ^ 5 = Real.exp 1 ^ 8 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      rw [hexp]
      have hpow : Real.exp 1 ^ 8 < (2.72 : ℝ) ^ 8 :=
        pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le
          (by norm_num)
      linarith [show (2.72 : ℝ) ^ 8 < 5 ^ 5 by norm_num]
    exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) h5
  have hbeat : lspCoordObj 1 10 6 0 < lspCoordObj 1 10 6 4 := by
    simp only [lspCoordObj_def, abs_zero, add_zero, Real.log_one, zero_sub, neg_sq,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), div_one]
    linarith
  have hsqrt9 : Real.sqrt ((6 + 1 : ℝ) ^ 2 - 4 * 10) = 3 := by
    rw [show (6 + 1 : ℝ) ^ 2 - 4 * 10 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h0 : proxOp (lspLoss 1) 10 x = 0 := by
    ext i; obtain rfl : i = 0 := Fin.eq_zero i
    refine proxOp_lspLoss_eq_zero_of_lt (by norm_num) (by norm_num) x (by rw [hx0]; norm_num)
      (by rw [hx0, abs_of_pos (by norm_num)]; norm_num) ?_
    rw [hx0, abs_of_pos (by norm_num), hsqrt9, show (6 - 1 + (3 : ℝ)) / 2 = 4 by norm_num]
    exact hbeat
  refine ⟨by norm_num, by norm_num, by rw [hx0]; norm_num, ?_, ?_, hbeat, h0⟩
  · rw [hx0, hsqrt9]; norm_num
  · rw [hx0, hsqrt9, Real.sign_of_pos (by norm_num : (0 : ℝ) < 6)]; norm_num

end Papers.arxiv_2501_08146
