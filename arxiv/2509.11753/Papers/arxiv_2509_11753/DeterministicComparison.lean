module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bernardi, Alberto Lanconelli, "A
   note on Tricomi-type partial differential equations with white noise initial condition",
   arXiv:2509.11753v1, https://arxiv.org/abs/2509.11753v1, DOI:
   https://doi.org/10.1016/j.jde.2026.114176. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Compactness.Compact

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Deterministic Cauchy Problems for Comparison

Deterministic PDE results for Section 3 (`(3.1)`–`(3.6)`) and Section 1 (`(1.14)`–`(1.16)`):
1. Perturbed Tricomi problem `v_{tt} = t^2 v_{xx} - v_x`, explicit integral formula,
   uniqueness, singular kernel `tricomiPerturbedKernel`, `L^p` (`1 ≤ p < 2`) and `∉ L^2`.
2. Classical wave problem `u_{tt} = u_{xx}` (`waveSol`, `waveKernel`, uniqueness, `L^2`).
3. Perturbed wave problem `v_{tt} = v_{xx} + v_x` (`wavePerturbedSol` via `Real.besselJ 0`
   and `Complex.regularizedHGFun`, uniqueness, `L^2` membership, and exact `L^2` norm).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_11753

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

/-! ### Private Calculus, Transport, and Energy-Cone Helpers -/

private lemma abs_sub_le_of_mem_uIcc {a d r : ℝ} (hr : r ∈ uIcc a (a + d)) : |r - a| ≤ |d| := by
  rcases mem_uIcc.mp hr with ⟨_, _⟩ | ⟨_, _⟩ <;>
    exact abs_le.mpr ⟨by linarith [abs_nonneg d, neg_abs_le d],
      by linarith [abs_nonneg d, le_abs_self d]⟩

private lemma norm_sub_linear_le {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    {a d c ε : ℝ} (hb : ∀ r ∈ uIcc a (a + d), ‖f' r - c‖ ≤ ε) :
    ‖f (a + d) - f a - d * c‖ ≤ ε * ‖d‖ := by
  let u : ℝ → ℝ := fun s ↦ f s - s * c
  have hdu : ∀ s ∈ uIcc a (a + d), HasDerivWithinAt u (f' s - c) (uIcc a (a + d)) s :=
    fun s _ ↦ ((hf s).fun_sub (((hasDerivAt_id' s).mul_const c).congr_deriv
      (one_mul c))).hasDerivWithinAt
  have hm := (convex_uIcc a (a + d)).norm_image_sub_le_of_norm_hasDerivWithin_le hdu hb
    left_mem_uIcc right_mem_uIcc
  rwa [show u (a + d) - u a = f (a + d) - f a - d * c from by dsimp [u]; ring,
    show ‖a + d - a‖ = ‖d‖ from by ring_nf] at hm

private lemma hasFDerivAt_of_partials {g gt gx : ℝ → ℝ → ℝ} (p : ℝ × ℝ)
    (hgt_c : ContinuousAt (Function.uncurry gt) p)
    (hgx_c : ContinuousAt (Function.uncurry gx) p)
    (hdt : ∀ t x, HasDerivAt (fun s ↦ g s x) (gt t x) t)
    (hdx : ∀ t x, HasDerivAt (fun y ↦ g t y) (gx t x) x) :
    HasFDerivAt (Function.uncurry g)
      (gt p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        gx p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  rcases p with ⟨t₀, x₀⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨δ₁, hδ₁, ht_b⟩ := Metric.continuousAt_iff.mp hgt_c (c / 2) (half_pos hc)
  obtain ⟨δ₂, hδ₂, hx_b⟩ := Metric.continuousAt_iff.mp hgx_c (c / 2) (half_pos hc)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (lt_min hδ₁ hδ₂)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have h1 : ‖g (t₀ + h.1) (x₀ + h.2) - g t₀ (x₀ + h.2) - h.1 * gt t₀ x₀‖ ≤ c / 2 * ‖h.1‖ := by
    refine norm_sub_linear_le (fun s ↦ hdt s (x₀ + h.2)) fun s hs ↦ ?_
    rw [Real.norm_eq_abs, ← Real.dist_eq]; refine (ht_b (x := (s, x₀ + h.2)) ?_).le
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
    exact max_lt ((abs_sub_le_of_mem_uIcc hs).trans (le_max_left _ _) |>.trans_lt
      (hh.trans_le (min_le_left _ _)))
      ((le_max_right _ _).trans_lt (hh.trans_le (min_le_left _ _)))
  have h2 : ‖g t₀ (x₀ + h.2) - g t₀ x₀ - h.2 * gx t₀ x₀‖ ≤ c / 2 * ‖h.2‖ := by
    refine norm_sub_linear_le (hdx t₀) fun r hr ↦ ?_
    rw [Real.norm_eq_abs, ← Real.dist_eq]; refine (hx_b (x := (t₀, r)) ?_).le
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
    exact max_lt hδ₂ ((abs_sub_le_of_mem_uIcc hr).trans (le_max_right _ _) |>.trans_lt
      (hh.trans_le (min_le_right _ _)))
  have hsp : Function.uncurry g ((t₀, x₀) + h) - g t₀ x₀ - (h.1 * gt t₀ x₀ + h.2 * gx t₀ x₀) =
      (g (t₀ + h.1) (x₀ + h.2) - g t₀ (x₀ + h.2) - h.1 * gt t₀ x₀) +
        (g t₀ (x₀ + h.2) - g t₀ x₀ - h.2 * gx t₀ x₀) := by
    rw [show (t₀, x₀) + h = (t₀ + h.1, x₀ + h.2) from rfl, Function.uncurry_apply_pair]; ring
  simp only [Function.uncurry_apply_pair, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_comm (gt t₀ x₀) h.1, mul_comm (gx t₀ x₀) h.2]
  have hc2 : 0 ≤ c / 2 := (half_pos hc).le
  calc ‖Function.uncurry g ((t₀, x₀) + h) - g t₀ x₀ - (h.1 * gt t₀ x₀ + h.2 * gx t₀ x₀)‖
      ≤ ‖g (t₀ + h.1) (x₀ + h.2) - g t₀ (x₀ + h.2) - h.1 * gt t₀ x₀‖ +
          ‖g t₀ (x₀ + h.2) - g t₀ x₀ - h.2 * gx t₀ x₀‖ := by rw [hsp]; exact norm_add_le _ _
    _ ≤ c / 2 * ‖h.1‖ + c / 2 * ‖h.2‖ := add_le_add h1 h2
    _ ≤ c / 2 * ‖h‖ + c / 2 * ‖h‖ := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hc2)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hc2)
    _ = c * ‖h‖ := by ring

private lemma contDiff_two_of_partials {g gt gx : ℝ → ℝ → ℝ}
    (hgt : ContDiff ℝ 1 (Function.uncurry gt)) (hgx : ContDiff ℝ 1 (Function.uncurry gx))
    (hdt : ∀ t x, HasDerivAt (fun s ↦ g s x) (gt t x) t)
    (hdx : ∀ t x, HasDerivAt (fun y ↦ g t y) (gx t x) x) :
    ContDiff ℝ 2 (Function.uncurry g) := by
  rw [show (2 : ℕ∞ω) = ((1 : ℕ) : ℕ∞ω) + 1 by norm_cast, contDiff_succ_iff_hasFDerivAt]
  exact ⟨fun p ↦ gt p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      gx p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ,
    (hgt.smul contDiff_const).add (hgx.smul contDiff_const),
    fun p ↦ hasFDerivAt_of_partials p hgt.continuous.continuousAt hgx.continuous.continuousAt
      hdt hdx⟩

private lemma contDiff_one_moving_integral_of_smooth {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {M : (ℝ × ℝ) × ℝ → ℝ} (hM : ContDiff ℝ 1 M) :
    ContDiff ℝ 1 (Function.uncurry fun t x ↦ ∫ y in (x - t)..(x + t), φ y * M ((t, x), y)) := by
  have heq : (Function.uncurry fun t x ↦ ∫ y in (x - t)..(x + t), φ y * M ((t, x), y)) =
      fun p : ℝ × ℝ ↦ p.1 * ∫ θ in (-1 : ℝ)..1,
        φ (p.2 + p.1 * θ) * M (p, p.2 + p.1 * θ) := by
    ext ⟨t, x⟩; simp only [Function.uncurry_apply_pair]
    simpa [smul_eq_mul, sub_eq_add_neg, mul_neg, mul_one] using
      (intervalIntegral.smul_integral_comp_add_mul
        (fun y ↦ φ y * M ((t, x), y)) t x (a := -1) (b := 1)).symm
  rw [heq]
  have harg : ContDiff ℝ (1 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2 + q.1.1 * q.2) :=
    contDiff_fst.snd.add (contDiff_fst.fst.mul contDiff_snd)
  exact contDiff_fst.mul
    ((hφ.comp harg).mul (hM.comp (contDiff_fst.prodMk harg))).parametric_intervalIntegral

private lemma hasDerivAt_moving_integral_fst {φ : ℝ → ℝ} (hφ : Continuous φ)
    {K Kt : ℝ → ℝ → ℝ → ℝ} (hK : Continuous fun p : (ℝ × ℝ) × ℝ ↦ K p.1.1 p.1.2 p.2)
    (hKt : Continuous fun p : (ℝ × ℝ) × ℝ ↦ Kt p.1.1 p.1.2 p.2)
    (hdKt : ∀ t x y, HasDerivAt (fun s ↦ K s x y) (Kt t x y) t) (t x : ℝ) :
    HasDerivAt (fun s ↦ ∫ y in (x - s)..(x + s), φ y * K s x y)
      (φ (x + t) * K t x (x + t) + φ (x - t) * K t x (x - t) +
        ∫ y in (x - t)..(x + t), φ y * Kt t x y) t := by
  let A : ℝ := x - |t| - 2; let B : ℝ := x + |t| + 2
  have hF : ContinuousOn (Function.uncurry fun y s ↦ φ y * K s x y)
      (Icc A B ×ˢ Icc (t - 1) (t + 1)) := ((hφ.comp continuous_fst).mul
    (hK.comp ((continuous_snd.prodMk continuous_const).prodMk continuous_fst))).continuousOn
  have hFt : ContinuousOn (Function.uncurry fun y s ↦ φ y * Kt s x y)
      (Icc A B ×ˢ Icc (t - 1) (t + 1)) := ((hφ.comp continuous_fst).mul
    (hKt.comp ((continuous_snd.prodMk continuous_const).prodMk continuous_fst))).continuousOn
  have hball : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ∀ᶠ s in 𝓝 t, x + σ * s ∈ Icc A B := fun {σ} hσ ↦ by
    filter_upwards [Metric.ball_mem_nhds t one_pos] with s hs
    have hst : |s| < |t| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hs; linarith [abs_sub_abs_le_abs_sub s t]
    rcases hσ with rfl | rfl <;>
      exact ⟨by dsimp [A]; linarith [le_abs_self s, neg_abs_le s],
        by dsimp [B]; linarith [le_abs_self s, neg_abs_le s]⟩
  exact (intervalIntegral.hasDerivAt_integral_of_continuousOn one_pos hF hFt
    (fun y _ s _ ↦ (hdKt s x y).const_mul (φ y))
    (by simpa [sub_eq_add_neg] using hball (Or.inr rfl))
    (by simpa using hball (Or.inl rfl))
    ((hasDerivAt_id' t).const_sub x) ((hasDerivAt_id' t).const_add x)).congr_deriv (by ring)

private lemma hasDerivAt_moving_integral_snd {φ : ℝ → ℝ} (hφ : Continuous φ)
    {K Kx : ℝ → ℝ → ℝ → ℝ} (hK : Continuous fun p : (ℝ × ℝ) × ℝ ↦ K p.1.1 p.1.2 p.2)
    (hKx : Continuous fun p : (ℝ × ℝ) × ℝ ↦ Kx p.1.1 p.1.2 p.2)
    (hdKx : ∀ t x y, HasDerivAt (fun z ↦ K t z y) (Kx t x y) x) (t x : ℝ) :
    HasDerivAt (fun z ↦ ∫ y in (z - t)..(z + t), φ y * K t z y)
      (φ (x + t) * K t x (x + t) - φ (x - t) * K t x (x - t) +
        ∫ y in (x - t)..(x + t), φ y * Kx t x y) x := by
  let A : ℝ := x - |t| - 2; let B : ℝ := x + |t| + 2
  have hF : ContinuousOn (Function.uncurry fun y z ↦ φ y * K t z y)
      (Icc A B ×ˢ Icc (x - 1) (x + 1)) := ((hφ.comp continuous_fst).mul
    (hK.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst))).continuousOn
  have hFx : ContinuousOn (Function.uncurry fun y z ↦ φ y * Kx t z y)
      (Icc A B ×ˢ Icc (x - 1) (x + 1)) := ((hφ.comp continuous_fst).mul
    (hKx.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst))).continuousOn
  have hball : ∀ σ : ℝ, |σ| ≤ |t| → ∀ᶠ z in 𝓝 x, z + σ ∈ Icc A B := fun σ hσ ↦ by
    filter_upwards [Metric.ball_mem_nhds x one_pos] with z hz
    rw [Metric.mem_ball, Real.dist_eq] at hz
    exact ⟨by dsimp [A]; linarith [abs_lt.mp hz, abs_le.mp hσ],
      by dsimp [B]; linarith [abs_lt.mp hz, abs_le.mp hσ]⟩
  exact (intervalIntegral.hasDerivAt_integral_of_continuousOn one_pos hF hFx
    (fun y _ z _ ↦ (hdKx t z y).const_mul (φ y))
    (by simpa [sub_eq_add_neg] using hball (-t) (by rw [abs_neg]))
    (hball t le_rfl) ((hasDerivAt_id' x).sub_const t)
    ((hasDerivAt_id' x).add_const t)).congr_deriv (by ring)

private lemma eq_of_continuousOn_Icc_hasDerivAt_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn g (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt g 0 s) : g b = g a := by
  have hdiff : DifferentiableOn ℝ g (interior (Icc a b)) :=
    fun s hs ↦ (hd s (by rwa [interior_Icc] at hs)).differentiableAt.differentiableWithinAt
  have hz : ∀ s ∈ interior (Icc a b), deriv g s = 0 :=
    fun s hs ↦ by rw [interior_Icc] at hs; exact (hd s hs).deriv
  exact le_antisymm
    ((antitoneOn_of_deriv_nonpos (convex_Icc a b) hc hdiff fun s hs ↦ (hz s hs).le)
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
    ((monotoneOn_of_deriv_nonneg (convex_Icc a b) hc hdiff fun s hs ↦ (hz s hs).ge)
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)

private def dt (w : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  fderivWithin ℝ (Function.uncurry w) (Ici 0 ×ˢ univ) (t, x) (1, 0)

private def dx (w : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  fderivWithin ℝ (Function.uncurry w) (Ici 0 ×ˢ univ) (t, x) (0, 1)

private lemma dt_dx_continuousOn {w : ℝ → ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 (Function.uncurry w) (Ici 0 ×ˢ univ)) :
    ContinuousOn (Function.uncurry (dt w)) (Ici 0 ×ˢ univ) ∧
      ContinuousOn (Function.uncurry (dx w)) (Ici 0 ×ˢ univ) := by
  have hL : ContDiffOn ℝ 1 (fderivWithin ℝ (Function.uncurry w) (Ici 0 ×ˢ univ))
      (Ici 0 ×ˢ univ) :=
    hw.fderivWithin ((uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ) (by norm_num)
  exact ⟨(((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      hL).continuousOn).congr fun _ _ ↦ rfl,
    (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
      hL).continuousOn).congr fun _ _ ↦ rfl⟩

private lemma dt_dx_zero {w : ℝ → ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 (Function.uncurry w) (Ici 0 ×ˢ univ)) (hw0 : ∀ x : ℝ, w 0 x = 0)
    (hwt0 : ∀ x : ℝ, HasDerivWithinAt (fun s ↦ w s x) 0 (Ici 0) 0) (x : ℝ) :
    dt w 0 x = 0 ∧ dx w 0 x = 0 := by
  have hfd := ((hw.differentiableOn (by norm_num)) ((0 : ℝ), x)
    (Set.mem_prod.mpr ⟨le_rfl, mem_univ x⟩)).hasFDerivWithinAt
  have hdt0 : HasDerivWithinAt (fun s ↦ w s x) (dt w 0 x) (Ici 0) 0 :=
    hfd.comp_hasDerivWithinAt (l := Function.uncurry w) (0 : ℝ)
      ((hasDerivWithinAt_id (0 : ℝ) (Ici 0)).prodMk (hasDerivWithinAt_const (0 : ℝ) (Ici 0) x))
      fun s hs ↦ Set.mem_prod.mpr ⟨hs, mem_univ x⟩
  have hdx0 : HasDerivAt (fun y ↦ w 0 y) (dx w 0 x) x :=
    (hfd.comp_hasDerivWithinAt (l := Function.uncurry w) x
      ((hasDerivAt_const x (0 : ℝ)).prodMk (hasDerivAt_id' x)).hasDerivWithinAt
      fun y _ ↦ Set.mem_prod.mpr ⟨le_rfl, mem_univ y⟩).hasDerivAt univ_mem
  have hud : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := (uniqueDiffOn_Ici 0) 0 le_rfl
  exact ⟨(hdt0.derivWithin hud).symm.trans ((hwt0 x).derivWithin hud),
    hdx0.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hw0))⟩

private lemma partials_pos {w : ℝ → ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 (Function.uncurry w) (Ici 0 ×ˢ univ)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (dt w)) (t, x) ∧
      ContDiffAt ℝ 1 (Function.uncurry (dx w)) (t, x) ∧
      fderiv ℝ (Function.uncurry w) (t, x) (1, 0) = dt w t x ∧
      fderiv ℝ (Function.uncurry w) (t, x) (0, 1) = dx w t x ∧
      HasDerivAt (fun s ↦ w s x) (dt w t x) t ∧ HasDerivAt (fun y ↦ w t y) (dx w t x) x ∧
      fderiv ℝ (Function.uncurry (dt w)) (t, x) (1, 0) =
        deriv (fun s ↦ deriv (fun r ↦ w r x) s) t ∧
      fderiv ℝ (Function.uncurry (dx w)) (t, x) (0, 1) =
        deriv (fun y ↦ deriv (fun z ↦ w t z) y) x ∧
      fderiv ℝ (Function.uncurry (dt w)) (t, x) (0, 1) =
        fderiv ℝ (Function.uncurry (dx w)) (t, x) (1, 0) ∧
      HasDerivAt (fun s ↦ dt w s x) (fderiv ℝ (Function.uncurry (dt w)) (t, x) (1, 0)) t ∧
      HasDerivAt (fun y ↦ dt w t y) (fderiv ℝ (Function.uncurry (dt w)) (t, x) (0, 1)) x ∧
      HasDerivAt (fun s ↦ dx w s x) (fderiv ℝ (Function.uncurry (dx w)) (t, x) (1, 0)) t ∧
      HasDerivAt (fun y ↦ dx w t y) (fderiv ℝ (Function.uncurry (dx w)) (t, x) (0, 1)) x := by
  let S : Set (ℝ × ℝ) := Ici 0 ×ˢ univ
  let L : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fderivWithin ℝ (Function.uncurry w) S
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hL_cd : ContDiffOn ℝ 1 L S := hw.fderivWithin hS (by norm_num)
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hnhds : ∀ {r : ℝ}, 0 < r → ∀ y : ℝ, S ∈ 𝓝 (r, y) := fun {r} hr y ↦
    mem_of_superset (hopen.mem_nhds (x := (r, y)) ⟨hr, mem_univ y⟩)
      (prod_mono Ioi_subset_Ici_self Subset.rfl)
  have hw_at : ContDiffAt ℝ 2 (Function.uncurry w) (t, x) := hw.contDiffAt (hnhds ht x)
  have hcd_clm : ∀ v : ℝ × ℝ, ContDiffOn ℝ 1 (fun q ↦ L q v) S := fun v ↦
    ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn hL_cd).congr fun _ _ ↦ rfl
  have hdt_at : ContDiffAt ℝ 1 (Function.uncurry (dt w)) (t, x) :=
    (hcd_clm (1, 0)).contDiffAt (hnhds ht x)
  have hdx_at : ContDiffAt ℝ 1 (Function.uncurry (dx w)) (t, x) :=
    (hcd_clm (0, 1)).contDiffAt (hnhds ht x)
  have hL_eq : ∀ {r : ℝ}, 0 < r → ∀ y : ℝ, L (r, y) = fderiv ℝ (Function.uncurry w) (r, y) :=
    fun {r} hr y ↦ fderivWithin_eq_fderiv (hS.uniqueDiffWithinAt ⟨hr.le, mem_univ y⟩)
      ((hw.contDiffAt (hnhds hr y)).differentiableAt (by norm_num))
  have hdir : ∀ {f : ℝ → ℝ → ℝ} {r y : ℝ}, ContDiffAt ℝ 1 (Function.uncurry f) (r, y) →
      HasDerivAt (fun s ↦ f s y) (fderiv ℝ (Function.uncurry f) (r, y) (1, 0)) r ∧
      HasDerivAt (fun z ↦ f r z) (fderiv ℝ (Function.uncurry f) (r, y) (0, 1)) y := by
    intro f r y hf; have hfd := (hf.differentiableAt one_ne_zero).hasFDerivAt
    exact ⟨hfd.comp_hasDerivAt (l := Function.uncurry f) r
        ((hasDerivAt_id' r).prodMk (hasDerivAt_const r y)),
      hfd.comp_hasDerivAt (l := Function.uncurry f) y
        ((hasDerivAt_const y r).prodMk (hasDerivAt_id' y))⟩
  have hdt_pt : ∀ {r : ℝ}, 0 < r → ∀ y : ℝ, HasDerivAt (fun s ↦ w s y) (dt w r y) r := by
    intro r hr y; have h := (hdir ((hw.contDiffAt (hnhds hr y)).of_le (by norm_num))).1
    rwa [show fderiv ℝ (Function.uncurry w) (r, y) (1, 0) = dt w r y from
      congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ ↦ T (1, 0)) (hL_eq hr y).symm] at h
  have hdx_pt : ∀ {r : ℝ}, 0 < r → ∀ y : ℝ, HasDerivAt (fun z ↦ w r z) (dx w r y) y := by
    intro r hr y; have h := (hdir ((hw.contDiffAt (hnhds hr y)).of_le (by norm_num))).2
    rwa [show fderiv ℝ (Function.uncurry w) (r, y) (0, 1) = dx w r y from
      congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ ↦ T (0, 1)) (hL_eq hr y).symm] at h
  have hL_ev : L =ᶠ[𝓝 (t, x)] fderiv ℝ (Function.uncurry w) :=
    Eventually.mono (hopen.mem_nhds (x := (t, x)) ⟨ht, mem_univ x⟩) fun q hq ↦ hL_eq hq.1 q.2
  have hsymm : fderiv ℝ (Function.uncurry (dt w)) (t, x) (0, 1) =
      fderiv ℝ (Function.uncurry (dx w)) (t, x) (1, 0) := by
    have hfn : ∀ v : ℝ × ℝ, fderiv ℝ (fun q ↦ fderiv ℝ (Function.uncurry w) q v) (t, x) =
        (ContinuousLinearMap.apply ℝ ℝ v).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry w)) (t, x)) :=
      fun v ↦ ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (t, x)
        ((hw_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
    have he1 : Function.uncurry (dt w) =ᶠ[𝓝 (t, x)]
        fun q ↦ fderiv ℝ (Function.uncurry w) q (1, 0) :=
      Eventually.mono hL_ev fun q hq ↦ congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ ↦ T (1, 0)) hq
    have he2 : Function.uncurry (dx w) =ᶠ[𝓝 (t, x)]
        fun q ↦ fderiv ℝ (Function.uncurry w) q (0, 1) :=
      Eventually.mono hL_ev fun q hq ↦ congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ ↦ T (0, 1)) hq
    rw [he1.fderiv_eq, he2.fderiv_eq, hfn (1, 0), hfn (0, 1)]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.apply_apply]
    exact (hw_at.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hdt_ev : deriv (fun r ↦ w r x) =ᶠ[𝓝 t] fun r ↦ dt w r x :=
    Eventually.mono (isOpen_Ioi.mem_nhds ht) fun _ hr ↦ (hdt_pt hr x).deriv
  have hdx_ev : deriv (fun z ↦ w t z) =ᶠ[𝓝 x] fun z ↦ dx w t z :=
    Eventually.of_forall fun z ↦ (hdx_pt ht z).deriv
  obtain ⟨hdtt, hdtx⟩ := hdir hdt_at; obtain ⟨hdxt, hdxx⟩ := hdir hdx_at
  exact ⟨hdt_at, hdx_at, congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ ↦ T (1, 0)) (hL_eq ht x).symm,
    congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ ↦ T (0, 1)) (hL_eq ht x).symm, hdt_pt ht x, hdx_pt ht x,
    hdtt.deriv.symm.trans hdt_ev.deriv_eq.symm, hdxx.deriv.symm.trans hdx_ev.deriv_eq.symm,
    hsymm, hdtt, hdtx, hdxt, hdxx⟩

private lemma second_deriv_sub_of_contDiffOn {u₁ u₂ : ℝ → ℝ → ℝ}
    (h₁ : ContDiffOn ℝ 2 (Function.uncurry u₁) (Ici 0 ×ˢ univ))
    (h₂ : ContDiffOn ℝ 2 (Function.uncurry u₂) (Ici 0 ×ˢ univ)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ u₁ r x - u₂ r x) s) t =
      deriv (fun s ↦ deriv (fun r ↦ u₁ r x) s) t - deriv (fun s ↦ deriv (fun r ↦ u₂ r x) s) t ∧
    deriv (fun y ↦ deriv (fun z ↦ u₁ t z - u₂ t z) y) x =
      deriv (fun y ↦ deriv (fun z ↦ u₁ t z) y) x - deriv (fun y ↦ deriv (fun z ↦ u₂ t z) y) x ∧
    deriv (fun z ↦ u₁ t z - u₂ t z) x =
      deriv (fun z ↦ u₁ t z) x - deriv (fun z ↦ u₂ t z) x := by
  have hsub : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ⊆ Ici 0 ×ˢ univ :=
    prod_mono Ioi_subset_Ici_self Subset.rfl
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hcd_t : ∀ {u : ℝ → ℝ → ℝ}, ContDiffOn ℝ 2 (Function.uncurry u) (Ici 0 ×ˢ univ) →
      ∀ {r : ℝ}, 0 < r → ContDiffAt ℝ 2 (fun s ↦ u s x) r := fun {u} hu {r} hr ↦
    (hu.contDiffAt (mem_of_superset (hopen.mem_nhds (x := (r, x)) ⟨hr, mem_univ x⟩) hsub)).comp r
      (contDiffAt_id.prodMk contDiffAt_const)
  have hcd_x : ∀ {u : ℝ → ℝ → ℝ}, ContDiffOn ℝ 2 (Function.uncurry u) (Ici 0 ×ˢ univ) →
      ∀ y : ℝ, ContDiffAt ℝ 2 (fun z ↦ u t z) y := fun {u} hu y ↦
    (hu.contDiffAt (mem_of_superset (hopen.mem_nhds (x := (t, y)) ⟨ht, mem_univ y⟩) hsub)).comp y
      (contDiffAt_const.prodMk contDiffAt_id)
  have hd1_ev : deriv (fun s ↦ u₁ s x - u₂ s x) =ᶠ[𝓝 t]
      fun r ↦ deriv (fun s ↦ u₁ s x) r - deriv (fun s ↦ u₂ s x) r :=
    Eventually.mono (isOpen_Ioi.mem_nhds ht) fun r hr ↦ deriv_fun_sub
      ((hcd_t h₁ hr).differentiableAt (by norm_num))
      ((hcd_t h₂ hr).differentiableAt (by norm_num))
  have hdx_eq : ∀ y : ℝ, deriv (fun z ↦ u₁ t z - u₂ t z) y =
      deriv (fun z ↦ u₁ t z) y - deriv (fun z ↦ u₂ t z) y := fun y ↦ deriv_fun_sub
    ((hcd_x h₁ y).differentiableAt (by norm_num)) ((hcd_x h₂ y).differentiableAt (by norm_num))
  refine ⟨?_, ?_, hdx_eq x⟩
  · rw [hd1_ev.deriv_eq]
    exact deriv_fun_sub (((hcd_t h₁ ht).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero)
      (((hcd_t h₂ ht).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero)
  · simp_rw [hdx_eq]
    exact deriv_fun_sub (((hcd_x h₁ x).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero)
      (((hcd_x h₂ x).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero)

private lemma unique_of_transport {w : ℝ → ℝ → ℝ} (c C c' : ℝ → ℝ)
    (hc_cont : Continuous c) (hC_cont : Continuous C)
    (hC : ∀ s, HasDerivAt C (c s) s) (hc' : ∀ s, HasDerivAt c (c' s) s)
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) (Ici 0 ×ˢ univ)) (hw0 : ∀ x : ℝ, w 0 x = 0)
    (hwt0 : ∀ x : ℝ, HasDerivWithinAt (fun s ↦ w s x) 0 (Ici 0) 0)
    (hw_pde : ∀ t : ℝ, 0 < t → ∀ x : ℝ, deriv (fun s ↦ deriv (fun r ↦ w r x) s) t =
      c t ^ 2 * deriv (fun y ↦ deriv (fun z ↦ w t z) y) x - c' t * deriv (fun z ↦ w t z) x) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, w t x = 0 := by
  obtain ⟨hwt_cont, hwx_cont⟩ := dt_dx_continuousOn hw_cd
  let q : ℝ → ℝ → ℝ := fun t x ↦ dt w t x + c t * dx w t x
  have hq_cont : ContinuousOn (Function.uncurry q) (Ici 0 ×ˢ univ) :=
    hwt_cont.add ((hc_cont.comp continuous_fst).continuousOn.mul hwx_cont)
  have hq_zero : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, q t x = 0 := by
    intro t ht x; rcases ht.eq_or_lt with rfl | ht_pos
    · obtain ⟨h0t, h0x⟩ := dt_dx_zero hw_cd hw0 hwt0 x; simp [q, h0t, h0x]
    · let γ : ℝ → ℝ × ℝ := fun s ↦ (s, x + C t - C s)
      have hconst := eq_of_continuousOn_Icc_hasDerivAt_zero ht_pos.le
        (hq_cont.comp (continuous_id.prodMk (continuous_const.sub hC_cont)).continuousOn
          fun s hs ↦ ⟨hs.1, mem_univ _⟩) (fun s hs ↦ by
        obtain ⟨hwt_at, hwx_at, _, _, _, hdx, hwt_t, hwx_x, hsymm, _, _, _, _⟩ :=
          partials_pos hw_cd hs.1 (x + C t - C s)
        have hγ : HasDerivAt γ (1, -c s) s :=
          (hasDerivAt_id' s).prodMk (((hC s).const_sub (x + C t)).congr_deriv (by ring))
        have hdt_γ := (hwt_at.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
          (l := Function.uncurry (dt w)) s hγ
        have hdx_γ := (hwx_at.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
          (l := Function.uncurry (dx w)) s hγ
        refine (hdt_γ.fun_add ((hc' s).mul hdx_γ)).congr_deriv ?_
        have hdecomp : ((1 : ℝ), -c s) = (1, 0) + (-c s) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        change fderiv ℝ (Function.uncurry (dt w)) (s, x + C t - C s) (1, -c s) +
          (c' s * dx w s (x + C t - C s) +
            c s * fderiv ℝ (Function.uncurry (dx w)) (s, x + C t - C s) (1, -c s)) = 0
        rw [hdecomp, map_add, map_smul, smul_eq_mul, map_add, map_smul, smul_eq_mul,
          hwt_t, hwx_x, hsymm, hdx.deriv.symm, hw_pde s hs.1 (x + C t - C s)]; ring)
      obtain ⟨h0t, h0x⟩ := dt_dx_zero hw_cd hw0 hwt0 (x + C t - C 0)
      simpa [γ, q, h0t, h0x] using hconst
  intro t ht x; rcases ht.eq_or_lt with rfl | ht_pos
  · exact hw0 x
  · let γ : ℝ → ℝ × ℝ := fun s ↦ (s, x - C t + C s)
    have hconst := eq_of_continuousOn_Icc_hasDerivAt_zero ht_pos.le
      (hw_cd.continuousOn.comp (continuous_id.prodMk (continuous_const.add hC_cont)).continuousOn
        fun s hs ↦ ⟨hs.1, mem_univ _⟩) (fun s hs ↦ by
      have hw_at := (hw_cd.contDiffAt (mem_of_superset
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds (x := γ s) ⟨hs.1, mem_univ _⟩)
        (prod_mono Ioi_subset_Ici_self Subset.rfl))).differentiableAt (by norm_num)
      refine (hw_at.hasFDerivAt.comp_hasDerivAt (l := Function.uncurry w) s
        ((hasDerivAt_id' s).prodMk ((hC s).const_add (x - C t)))).congr_deriv ?_
      obtain ⟨_, _, hwt_eq, hwx_eq, _, _, _, _, _, _, _, _, _⟩ :=
        partials_pos hw_cd hs.1 (x - C t + C s)
      have hdecomp : ((1 : ℝ), c s) = (1, 0) + c s • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      change fderiv ℝ (Function.uncurry w) (s, x - C t + C s) (1, c s) = 0
      rw [hdecomp, map_add, map_smul, smul_eq_mul, hwt_eq, hwx_eq]
      exact hq_zero s hs.1.le (x - C t + C s))
    simpa [γ, hw0] using hconst

private def kgDens (w : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  dt w t x ^ 2 + dx w t x ^ 2 + (1 / 4 : ℝ) * w t x ^ 2

private lemma kleinGordon_dens_hasDerivAt {w : ℝ → ℝ → ℝ}
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) (Ici 0 ×ˢ univ))
    (hw_pde : ∀ t : ℝ, 0 < t → ∀ x : ℝ, deriv (fun s ↦ deriv (fun r ↦ w r x) s) t =
      deriv (fun y ↦ deriv (fun z ↦ w t z) y) x - (1 / 4 : ℝ) * w t x)
    {s : ℝ} (hs : 0 < s) (x : ℝ) : HasDerivAt (fun τ ↦ kgDens w τ x)
      (2 * (dt w s x * (fderiv ℝ (Function.uncurry (dx w)) (s, x) (0, 1) - (1 / 4 : ℝ) * w s x) +
        dx w s x * fderiv ℝ (Function.uncurry (dt w)) (s, x) (0, 1) +
        (1 / 4 : ℝ) * w s x * dt w s x)) s := by
  obtain ⟨_, _, _, _, hdt, _, hwt_t, hwx_x, hsymm, hdtt, _, hdxt, _⟩ := partials_pos hw_cd hs x
  have h2t : fderiv ℝ (Function.uncurry (dt w)) (s, x) (1, 0) =
      fderiv ℝ (Function.uncurry (dx w)) (s, x) (0, 1) - (1 / 4 : ℝ) * w s x := by
    rw [hwt_t, hwx_x, hw_pde s hs x]
  refine (((hdtt.pow 2).fun_add (hdxt.pow 2)).fun_add
    ((hdt.pow 2).const_mul (1 / 4 : ℝ))).congr_deriv ?_
  rw [h2t, ← hsymm]; ring

private lemma kleinGordon_energy_deriv {w : ℝ → ℝ → ℝ}
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) (Ici 0 ×ˢ univ))
    (hw_pde : ∀ t : ℝ, 0 < t → ∀ x : ℝ, deriv (fun s ↦ deriv (fun r ↦ w r x) s) t =
      deriv (fun y ↦ deriv (fun z ↦ w t z) y) x - (1 / 4 : ℝ) * w t x)
    (hwt_cont : ContinuousOn (Function.uncurry (dt w)) (Ici 0 ×ˢ univ))
    (hwx_cont : ContinuousOn (Function.uncurry (dx w)) (Ici 0 ×ˢ univ))
    (hI_cont : ContinuousOn (Function.uncurry (kgDens w)) (Ici 0 ×ˢ univ))
    {T x₀ t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∃ e' : ℝ, HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * ∫ x in (x₀ - (T - s))..(x₀ + (T - s)), kgDens w s x) e' t ∧
      e' ≤ 0 := by
  let A : ℝ := x₀ - T - 1; let B : ℝ := x₀ + T + 1; let δ : ℝ := t / 2
  have hδ : 0 < δ := half_pos ht.1
  let Ft : ℝ → ℝ → ℝ := fun x s ↦
    2 * (dt w s x * (fderiv ℝ (Function.uncurry (dx w)) (s, x) (0, 1) - (1 / 4 : ℝ) * w s x) +
      dx w s x * fderiv ℝ (Function.uncurry (dt w)) (s, x) (0, 1) +
      (1 / 4 : ℝ) * w s x * dt w s x)
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hsub_swap : MapsTo Prod.swap (Icc A B ×ˢ Icc (t - δ) (t + δ)) (Ioi 0 ×ˢ univ) := by
    intro p hp; have hp1 : t - δ ≤ p.2 := hp.2.1
    dsimp [δ] at hp1; change 0 < p.2 ∧ p.1 ∈ univ; exact ⟨by linarith [ht.1], mem_univ _⟩
  have hm_swap : MapsTo Prod.swap (Icc A B ×ˢ Icc (t - δ) (t + δ)) (Ici 0 ×ˢ univ) :=
    fun p hp ↦ ⟨(hsub_swap hp).1.le, mem_univ _⟩
  have hF_cont : ContinuousOn (Function.uncurry fun x s ↦ kgDens w s x)
      (Icc A B ×ˢ Icc (t - δ) (t + δ)) := hI_cont.comp continuous_swap.continuousOn hm_swap
  have hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc (t - δ) (t + δ)) := by
    have hv01 : ContinuousOn (fun _ : ℝ × ℝ ↦ ((0 : ℝ), (1 : ℝ))) (Ioi 0 ×ˢ univ) :=
      continuousOn_const
    have hwt_cd : ContDiffOn ℝ 1 (Function.uncurry (dt w)) (Ioi 0 ×ˢ univ) :=
      fun p hp ↦ (partials_pos hw_cd hp.1 p.2).1.contDiffWithinAt
    have hwx_cd : ContDiffOn ℝ 1 (Function.uncurry (dx w)) (Ioi 0 ×ˢ univ) :=
      fun p hp ↦ (partials_pos hw_cd hp.1 p.2).2.1.contDiffWithinAt
    have hwt_x := ((hwt_cd.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply hv01).comp
      continuous_swap.continuousOn hsub_swap
    have hwx_x := ((hwx_cd.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply hv01).comp
      continuous_swap.continuousOn hsub_swap
    have hwt_s := hwt_cont.comp continuous_swap.continuousOn hm_swap
    have hwx_s := hwx_cont.comp continuous_swap.continuousOn hm_swap
    have hw_s := hw_cd.continuousOn.comp continuous_swap.continuousOn hm_swap
    exact continuousOn_const.mul (((hwt_s.mul (hwx_x.sub
      (continuousOn_const.mul hw_s))).add (hwx_s.mul hwt_x)).add
      ((continuousOn_const.mul hw_s).mul hwt_s))
  have hmem_cone : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ∀ᶠ s in 𝓝 t, x₀ + σ * (T - s) ∈ Icc A B := by
    intro σ hσ; filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs; have hst := abs_lt.mp hs; dsimp [δ] at hst
    rcases hσ with rfl | rfl <;> exact ⟨by dsimp [A]; linarith [ht.1, ht.2, hst.1, hst.2],
      by dsimp [B]; linarith [ht.1, ht.2, hst.1, hst.2]⟩
  have hE_d := (intervalIntegral.hasDerivAt_integral_of_continuousOn hδ hF_cont hFt_cont
    (fun x _ s hs ↦ kleinGordon_dens_hasDerivAt hw_cd hw_pde
      (by have hs1 : t - δ ≤ s := hs.1; dsimp [δ] at hs1; linarith [ht.1]) x)
    (by simpa [sub_eq_add_neg] using hmem_cone (Or.inr rfl))
    (by simpa using hmem_cone (Or.inl rfl))
    ((hasDerivAt_id' t).const_sub T |>.const_sub x₀)
    ((hasDerivAt_id' t).const_sub T |>.const_add x₀)).const_mul (1 / 2 : ℝ)
  let r0 := x₀ - (T - t); let s0 := x₀ + (T - t)
  have hftc : ∫ x in r0..s0, Ft x t = 2 * (dt w t s0 * dx w t s0 - dt w t r0 * dx w t r0) := by
    have hprod : ∀ x ∈ uIcc r0 s0,
        HasDerivAt (fun y ↦ dt w t y * dx w t y) (Ft x t / 2) x := fun x _ ↦ by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hdtx, _, hdxx⟩ := partials_pos hw_cd ht.1 x
      exact (hdtx.mul hdxx).congr_deriv (by dsimp [Ft]; ring)
    have hcont_t : ContinuousOn (fun x ↦ Ft x t / 2) (uIcc r0 s0) :=
      (hFt_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
        ⟨uIcc_subset_Icc
          ⟨by dsimp [A, r0]; linarith [ht.1, ht.2], by dsimp [B, r0]; linarith [ht.1, ht.2]⟩
          ⟨by dsimp [A, s0]; linarith [ht.1, ht.2], by dsimp [B, s0]; linarith [ht.1, ht.2]⟩ hx,
          by linarith [hδ.le], by linarith [hδ.le]⟩).div_const 2
    rw [show ∫ x in r0..s0, Ft x t = (2 : ℝ) * ∫ x in r0..s0, Ft x t / 2 by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hprod hcont_t.intervalIntegrable]
  refine ⟨_, hE_d, ?_⟩; rw [hftc]
  have hle : (1 / 2 : ℝ) * (-(kgDens w t s0) - kgDens w t r0 +
      2 * (dt w t s0 * dx w t s0 - dt w t r0 * dx w t r0)) ≤ 0 := by
    dsimp [kgDens]
    nlinarith [sq_nonneg (dt w t s0 - dx w t s0), sq_nonneg (dt w t r0 + dx w t r0),
      sq_nonneg (w t s0), sq_nonneg (w t r0)]
  exact (le_of_eq (by dsimp [r0, s0]; ring)).trans hle

private lemma kleinGordon_unique {w : ℝ → ℝ → ℝ}
    (hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) (Ici 0 ×ˢ univ)) (hw0 : ∀ x : ℝ, w 0 x = 0)
    (hwt0 : ∀ x : ℝ, HasDerivWithinAt (fun s ↦ w s x) 0 (Ici 0) 0)
    (hw_pde : ∀ t : ℝ, 0 < t → ∀ x : ℝ, deriv (fun s ↦ deriv (fun r ↦ w r x) s) t =
      deriv (fun y ↦ deriv (fun z ↦ w t z) y) x - (1 / 4 : ℝ) * w t x) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, w t x = 0 := by
  obtain ⟨hwt_cont, hwx_cont⟩ := dt_dx_continuousOn hw_cd
  intro t₀ ht₀ x₀
  let T : ℝ := t₀ + 1; have hT : 0 < T := by dsimp [T]; linarith
  let E : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ∫ x in (x₀ - (T - t))..(x₀ + (T - t)), kgDens w t x
  have hI_cont : ContinuousOn (Function.uncurry (kgDens w)) (Ici 0 ×ˢ univ) :=
    ((hwt_cont.pow 2).add (hwx_cont.pow 2)).add
      (continuousOn_const.mul (hw_cd.continuousOn.pow 2))
  let A : ℝ := x₀ - T - 1; let B : ℝ := x₀ + T + 1
  have hI_swap : ContinuousOn (Function.uncurry fun x t ↦ kgDens w t x) (Icc A B ×ˢ Icc 0 T) :=
    hI_cont.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2.1, mem_univ _⟩
  have hE_cont : ContinuousOn E (Icc 0 T) := continuousOn_const.mul
    (intervalIntegral.continuousOn_integral_of_continuousOn hI_swap
      (continuous_const.sub (continuous_const.sub continuous_id)).continuousOn
      (continuous_const.add (continuous_const.sub continuous_id)).continuousOn
      (fun t ht ↦ ⟨by dsimp [A]; linarith [ht.1, ht.2], by dsimp [B]; linarith [ht.1, ht.2]⟩)
      (fun t ht ↦ ⟨by dsimp [A]; linarith [ht.1, ht.2], by dsimp [B]; linarith [ht.1, ht.2]⟩))
  have hE_deriv : ∀ t ∈ Ioo 0 T, ∃ e' : ℝ, HasDerivAt E e' t ∧ e' ≤ 0 :=
    fun t ht ↦ kleinGordon_energy_deriv hw_cd hw_pde hwt_cont hwx_cont hI_cont ht
  have hE_anti : AntitoneOn E (Icc 0 T) := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hE_cont
    (fun t ht ↦ (hE_deriv t
      (by rwa [interior_Icc] at ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht; obtain ⟨e', he', he'_le⟩ := hE_deriv t ht; rwa [he'.deriv])
  have hE0 : E 0 = 0 := by
    have hzero : ∫ x in (x₀ - (T - 0))..(x₀ + (T - 0)), kgDens w 0 x = 0 := by
      trans ∫ _ in (x₀ - (T - 0))..(x₀ + (T - 0)), (0 : ℝ)
      · refine intervalIntegral.integral_congr fun x _ ↦ ?_
        obtain ⟨h0t, h0x⟩ := dt_dx_zero hw_cd hw0 hwt0 x; simp [kgDens, h0t, h0x, hw0 x]
      · simp
    dsimp [E]; rw [hzero, mul_zero]
  have hEt₀_le : E t₀ ≤ 0 :=
    (hE_anti ⟨le_rfl, hT.le⟩ ⟨ht₀, by dsimp [T]; linarith⟩ ht₀).trans_eq hE0
  have hEt₀_nn : 0 ≤ E t₀ := mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg
    (by dsimp [T]; linarith) fun x _ ↦ by dsimp [kgDens]; positivity)
  have h_int_0 : ∫ x in (x₀ - 1)..(x₀ + 1), kgDens w t₀ x = 0 := by
    have hEt : E t₀ = (1 / 2 : ℝ) * ∫ x in (x₀ - 1)..(x₀ + 1), kgDens w t₀ x := by
      dsimp [E, T]; ring_nf
    linarith [le_antisymm hEt₀_le hEt₀_nn]
  have hd_cont : Continuous (fun x ↦ kgDens w t₀ x) :=
    hI_cont.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht₀, mem_univ x⟩
  have h_ae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by linarith)
    (Eventually.of_forall fun x ↦ by dsimp [kgDens]; positivity)
    (hd_cont.intervalIntegrable _ _)).mp h_int_0
  have h_meas0 : volume {x ∈ Ioo (x₀ - 1) (x₀ + 1) | kgDens w t₀ x ≠ 0} = 0 := by
    have h_ae' : ∀ᵐ x ∂volume.restrict (Ioo (x₀ - 1) (x₀ + 1)), kgDens w t₀ x = 0 :=
      ae_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl) h_ae
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at h_ae'
    simpa [not_imp, mem_Ioo, and_assoc] using h_ae'
  have h_dens0 : kgDens w t₀ x₀ = 0 := by
    by_contra hne
    have h_open : IsOpen {x ∈ Ioo (x₀ - 1) (x₀ + 1) | kgDens w t₀ x ≠ 0} :=
      isOpen_Ioo.inter (isClosed_singleton.isOpen_compl.preimage hd_cont)
    exact Set.eq_empty_iff_forall_notMem.mp ((h_open.measure_eq_zero_iff volume).mp h_meas0) x₀
      ⟨⟨by linarith, by linarith⟩, hne⟩
  dsimp [kgDens] at h_dens0; nlinarith [sq_nonneg (dt w t₀ x₀), sq_nonneg (dx w t₀ x₀)]

private lemma hasCompactSupport_of_ite_indicator {t a b : ℝ} {f g : ℝ → ℝ}
    (h : g = fun y ↦ if t ≤ 0 then 0 else Set.indicator (Icc a b) f y) :
    HasCompactSupport g := by
  subst h; by_cases ht : t ≤ 0
  · rw [show (fun y ↦ if t ≤ 0 then 0 else Set.indicator (Icc a b) f y) = 0 from
      funext fun y ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h]; exact HasCompactSupport.zero
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
      fun y hy ↦ ?_
    rw [Function.mem_support] at hy; simp only [ht, ↓reduceIte] at hy
    exact Set.mem_of_indicator_ne_zero hy

private lemma intervalIntegral_eq_integral_indicator {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ y in a..b, f y = ∫ y, Set.indicator (Icc a b) f y := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_set Ioo_ae_eq_Icc, ← integral_indicator measurableSet_Icc]

private lemma preimage_addLeft_Ioo (a r : ℝ) :
    (fun u : ℝ ↦ a + u) ⁻¹' Ioo a (a + r) = Ioo 0 r := by
  ext u; simp only [mem_preimage, mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-! ### 1. Perturbed Tricomi Deterministic Problem `\eqref{tricomi ++}` -/

/-- Classical solution predicate for the perturbed Tricomi Cauchy problem `\eqref{tricomi ++}`:
`v_{tt}(t, x) = t^2 v_{xx}(t, x) - v_x(t, x)` with `v(0, x) = 0`, `v_t(0, x) = φ(x)`. -/
def IsClassicalTricomiPerturbedSol (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry u) (Ici 0 ×ˢ univ) ∧
    (∀ x : ℝ, u 0 x = 0 ∧ HasDerivWithinAt (fun s ↦ u s x) (φ x) (Ici 0) 0) ∧
    ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      deriv (fun s ↦ deriv (fun r ↦ u r x) s) t =
        t ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u t z) y) x - deriv (fun z ↦ u t z) x

theorem isClassicalTricomiPerturbedSol_def :
    IsClassicalTricomiPerturbedSol = fun (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) ↦
      ContDiffOn ℝ 2 (Function.uncurry u) (Ici 0 ×ˢ univ) ∧
        (∀ x : ℝ, u 0 x = 0 ∧ HasDerivWithinAt (fun s ↦ u s x) (φ x) (Ici 0) 0) ∧
        ∀ t : ℝ, 0 < t → ∀ x : ℝ, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t =
          t ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u t z) y) x - deriv (fun z ↦ u t z) x := by rfl

@[simp]
theorem isClassicalTricomiPerturbedSol_iff (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsClassicalTricomiPerturbedSol φ u ↔
      ContDiffOn ℝ 2 (Function.uncurry u) (Ici 0 ×ˢ univ) ∧
        (∀ x : ℝ, u 0 x = 0 ∧ HasDerivWithinAt (fun s ↦ u s x) (φ x) (Ici 0) 0) ∧
        ∀ t : ℝ, 0 < t → ∀ x : ℝ, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t =
          t ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u t z) y) x - deriv (fun z ↦ u t z) x := by rfl

/-- Explicit solution `\eqref{v}` for the perturbed Tricomi problem:
`v(t, x) = ∫_0^t φ(x - t^2/2 + z^2) dz`. -/
def tricomiPerturbedSol (φ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..t, φ (x - t ^ 2 / 2 + z ^ 2)

theorem tricomiPerturbedSol_def :
    tricomiPerturbedSol = fun (φ : ℝ → ℝ) (t x : ℝ) ↦
      ∫ z in (0 : ℝ)..t, φ (x - t ^ 2 / 2 + z ^ 2) := by rfl

@[simp]
theorem tricomiPerturbedSol_apply (φ : ℝ → ℝ) (t x : ℝ) :
    tricomiPerturbedSol φ t x = ∫ z in (0 : ℝ)..t, φ (x - t ^ 2 / 2 + z ^ 2) := by rfl

/-- For `φ ∈ C^2(ℝ)`, `tricomiPerturbedSol φ` solves `\eqref{tricomi ++}` classically. -/
theorem tricomiPerturbedSol_isClassical {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    IsClassicalTricomiPerturbedSol φ (tricomiPerturbedSol φ) := by
  have hφd : Differentiable ℝ φ := (hφ.of_le (by norm_num)).differentiable one_ne_zero
  have hφ'cd : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ∞ω) + 1) φ by
      simpa [show ((1 : ℕ∞ω) + 1) = 2 by norm_num] using hφ)).2.2
  have hφ'd : Differentiable ℝ (deriv φ) := hφ'cd.differentiable one_ne_zero
  have hφ''_cont : Continuous (deriv (deriv φ)) := hφ'cd.continuous_deriv_one
  let u : ℝ → ℝ → ℝ := tricomiPerturbedSol φ
  have hcd : ContDiff ℝ 2 (Function.uncurry u) := by
    have heq : Function.uncurry u = fun p : ℝ × ℝ ↦
        p.1 * ∫ θ in (0 : ℝ)..1, φ (p.2 - p.1 ^ 2 / 2 + (p.1 * θ) ^ 2) := by
      ext ⟨t, x⟩; simp only [Function.uncurry_apply_pair, u, tricomiPerturbedSol_apply]
      simpa [smul_eq_mul, mul_zero, mul_one] using (intervalIntegral.smul_integral_comp_mul_left
        (fun z ↦ φ (x - t ^ 2 / 2 + z ^ 2)) t (a := 0) (b := 1)).symm
    rw [heq]
    have hf : ContDiff ℝ (2 : ℕ∞)
        (fun q : (ℝ × ℝ) × ℝ ↦ φ (q.1.2 - q.1.1 ^ 2 / 2 + (q.1.1 * q.2) ^ 2)) :=
      hφ.comp (by fun_prop)
    exact contDiff_fst.mul hf.parametric_intervalIntegral
  have hint_upper : ∀ {g : ℝ → ℝ}, Differentiable ℝ g → Continuous (deriv g) → ∀ t x : ℝ,
      HasDerivAt (fun s ↦ ∫ z in (0 : ℝ)..s, g (x - s ^ 2 / 2 + z ^ 2))
        (g (x + t ^ 2 / 2) - t * ∫ z in (0 : ℝ)..t, deriv g (x - t ^ 2 / 2 + z ^ 2)) t := by
    intro g hg hg' t x
    let A : ℝ := -|t| - 2; let B : ℝ := |t| + 2
    let F : ℝ → ℝ → ℝ := fun z s ↦ g (x - s ^ 2 / 2 + z ^ 2)
    let Ft : ℝ → ℝ → ℝ := fun z s ↦ deriv g (x - s ^ 2 / 2 + z ^ 2) * (-s)
    have harg_c : Continuous fun p : ℝ × ℝ ↦ x - p.2 ^ 2 / 2 + p.1 ^ 2 :=
      (continuous_const.sub ((continuous_snd.pow 2).div_const 2)).add (continuous_fst.pow 2)
    have hF_c : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc (t - 1) (t + 1)) :=
      (hg.continuous.comp harg_c).continuousOn
    have hFt_c : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc (t - 1) (t + 1)) :=
      ((hg'.comp harg_c).mul continuous_snd.neg).continuousOn
    have hball : ∀ᶠ s in 𝓝 t, s ∈ Icc A B := by
      filter_upwards [Metric.ball_mem_nhds t one_pos] with s hs
      have hst : |s| < |t| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hs; linarith [abs_sub_abs_le_abs_sub s t]
      exact ⟨by dsimp [A]; linarith [neg_abs_le s], by dsimp [B]; linarith [le_abs_self s]⟩
    have h := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn one_pos hF_c hFt_c
      (fun z _ s _ ↦ ((hg (x - s ^ 2 / 2 + z ^ 2)).hasDerivAt.comp (h₂ := g) s
        ((((hasDerivAt_pow 2 s).div_const 2).const_sub x).add_const (z ^ 2))).congr_deriv
        (by dsimp [Ft]; ring))
      (a := (0 : ℝ)) ⟨by dsimp [A]; linarith [abs_nonneg t],
        by dsimp [B]; linarith [abs_nonneg t]⟩
      hball (hasDerivAt_id' t)
    refine h.congr_deriv ?_
    simp only [F, Ft, mul_one, intervalIntegral.integral_mul_const,
      show x - t ^ 2 / 2 + t ^ 2 = x + t ^ 2 / 2 by ring]; ring
  let ut : ℝ → ℝ → ℝ := fun t x ↦
    φ (x + t ^ 2 / 2) - t * ∫ z in (0 : ℝ)..t, deriv φ (x - t ^ 2 / 2 + z ^ 2)
  have hut : ∀ t x, HasDerivAt (fun s ↦ u s x) (ut t x) t := fun t x ↦
    hint_upper hφd hφ'cd.continuous t x
  have hutt : ∀ t x, HasDerivAt (fun s ↦ ut s x)
      (-(∫ z in (0 : ℝ)..t, deriv φ (x - t ^ 2 / 2 + z ^ 2)) +
        t ^ 2 * ∫ z in (0 : ℝ)..t, deriv (deriv φ) (x - t ^ 2 / 2 + z ^ 2)) t := fun t x ↦ by
    have hbnd : HasDerivAt (fun s ↦ φ (x + s ^ 2 / 2)) (t * deriv φ (x + t ^ 2 / 2)) t :=
      ((hφd (x + t ^ 2 / 2)).hasDerivAt.comp t
        (((hasDerivAt_pow 2 t).div_const 2).const_add x)).congr_deriv (by ring)
    exact (hbnd.fun_sub ((hasDerivAt_id' t).mul (hint_upper hφ'd hφ''_cont t x))).congr_deriv
      (by ring)
  let ux : ℝ → ℝ → ℝ := fun t x ↦ ∫ z in (0 : ℝ)..t, deriv φ (x - t ^ 2 / 2 + z ^ 2)
  have hconst_int : ∀ {g : ℝ → ℝ}, Differentiable ℝ g → Continuous (deriv g) → ∀ t x : ℝ,
      HasDerivAt (fun y ↦ ∫ z in (0 : ℝ)..t, g (y - t ^ 2 / 2 + z ^ 2))
        (∫ z in (0 : ℝ)..t, deriv g (x - t ^ 2 / 2 + z ^ 2)) x := by
    intro g hg hg' t x
    let A : ℝ := -|t| - 1; let B : ℝ := |t| + 1
    let F : ℝ → ℝ → ℝ := fun z y ↦ g (y - t ^ 2 / 2 + z ^ 2)
    let Fx : ℝ → ℝ → ℝ := fun z y ↦ deriv g (y - t ^ 2 / 2 + z ^ 2)
    have harg_x : Continuous fun p : ℝ × ℝ ↦ p.2 - t ^ 2 / 2 + p.1 ^ 2 :=
      (continuous_snd.sub continuous_const).add (continuous_fst.pow 2)
    have hF_c : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc (x - 1) (x + 1)) :=
      (hg.continuous.comp harg_x).continuousOn
    have hFx_c : ContinuousOn (Function.uncurry Fx) (Icc A B ×ˢ Icc (x - 1) (x + 1)) :=
      (hg'.comp harg_x).continuousOn
    have h := intervalIntegral.hasDerivAt_integral_of_continuousOn one_pos hF_c hFx_c
      (fun z _ y _ ↦ ((hg (y - t ^ 2 / 2 + z ^ 2)).hasDerivAt.comp (h₂ := g) y
        (((hasDerivAt_id' y).sub_const (t ^ 2 / 2)).add_const (z ^ 2))).congr_deriv (by ring))
      (Eventually.of_forall fun _ ↦
        ⟨by dsimp [A]; linarith [abs_nonneg t], by dsimp [B]; linarith [abs_nonneg t]⟩)
      (Eventually.of_forall fun _ ↦
        ⟨by dsimp [A]; linarith [neg_abs_le t], by dsimp [B]; linarith [le_abs_self t]⟩)
      (hasDerivAt_const x (0 : ℝ)) (hasDerivAt_const x t)
    simpa [F, Fx] using h
  refine ⟨hcd.contDiffOn, fun x ↦ ⟨by simp, ?_⟩, fun t _ x ↦ ?_⟩
  · exact ((hut 0 x).hasDerivWithinAt (s := Ici 0)).congr_deriv (by simp [ut])
  · rw [show deriv (fun r ↦ u r x) = fun r ↦ ut r x from funext fun r ↦ (hut r x).deriv,
      show deriv (fun z ↦ u t z) = fun z ↦ ux t z from
        funext fun z ↦ (hconst_int hφd hφ'cd.continuous t z).deriv,
      (hutt t x).deriv, (hconst_int hφ'd hφ''_cont t x).deriv]
    dsimp [ux]; ring

/-- Uniqueness for classical solutions to `\eqref{tricomi ++}` via transport factorization
`(∂_t - t ∂_x)(∂_t + t ∂_x) w = w_{tt} - t^2 w_{xx} + w_x = 0`. -/
theorem isClassicalTricomiPerturbedSol_unique {φ : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (h₁ : IsClassicalTricomiPerturbedSol φ u₁) (h₂ : IsClassicalTricomiPerturbedSol φ u₂) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, u₁ t x = u₂ t x := by
  let w : ℝ → ℝ → ℝ := fun t x ↦ u₁ t x - u₂ t x
  have hw_pde : ∀ t : ℝ, 0 < t → ∀ x : ℝ, deriv (fun s ↦ deriv (fun r ↦ w r x) s) t =
      t ^ 2 * deriv (fun y ↦ deriv (fun z ↦ w t z) y) x - 1 * deriv (fun z ↦ w t z) x := by
    intro t ht x; obtain ⟨ht2, hx2, hx1⟩ := second_deriv_sub_of_contDiffOn h₁.1 h₂.1 ht x
    rw [ht2, hx2, hx1, h₁.2.2 t ht x, h₂.2.2 t ht x]; ring
  have hw0 := unique_of_transport (w := w) (fun s ↦ s) (fun s ↦ s ^ 2 / 2) (fun _ ↦ 1)
    continuous_id (by fun_prop) (fun s ↦ ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring))
    hasDerivAt_id' (h₁.1.sub h₂.1) (fun x ↦ by simp [w, (h₁.2.1 x).1, (h₂.2.1 x).1])
    (fun x ↦ ((h₁.2.1 x).2.fun_sub (h₂.2.1 x).2).congr_deriv (sub_self (φ x))) hw_pde
  exact fun t ht x ↦ sub_eq_zero.mp (hw0 t ht x)

/-- Singular integral kernel `\eqref{za}` for the perturbed Tricomi problem:
`K(t, x, y) = 1_{ [x - t^2/2, x + t^2/2] }(y) / (2 √(y - x + t^2/2))` for `t > 0`, and `0` for
`t ≤ 0`. -/
def tricomiPerturbedKernel (t x y : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else Set.indicator (Set.Icc (x - t ^ 2 / 2) (x + t ^ 2 / 2))
    (fun y ↦ 1 / (2 * Real.sqrt (y - x + t ^ 2 / 2))) y

theorem tricomiPerturbedKernel_def :
    tricomiPerturbedKernel = fun (t x y : ℝ) ↦
      if t ≤ 0 then 0 else Set.indicator (Set.Icc (x - t ^ 2 / 2) (x + t ^ 2 / 2))
        (fun y ↦ 1 / (2 * Real.sqrt (y - x + t ^ 2 / 2))) y := by rfl

@[simp]
theorem tricomiPerturbedKernel_apply (t x y : ℝ) :
    tricomiPerturbedKernel t x y =
      if t ≤ 0 then 0 else Set.indicator (Set.Icc (x - t ^ 2 / 2) (x + t ^ 2 / 2))
        (fun y ↦ (2 * Real.sqrt (y - x + t ^ 2 / 2))⁻¹) y := by
  simp only [tricomiPerturbedKernel_def, one_div]

theorem tricomiPerturbedKernel_nonneg (t x y : ℝ) : 0 ≤ tricomiPerturbedKernel t x y := by
  rw [tricomiPerturbedKernel_apply]; split_ifs
  · exact le_rfl
  · apply Set.indicator_nonneg; intro _ _; positivity

theorem tricomiPerturbedKernel_hasCompactSupport (t x : ℝ) :
    HasCompactSupport (tricomiPerturbedKernel t x) :=
  hasCompactSupport_of_ite_indicator (funext fun y ↦ tricomiPerturbedKernel_apply t x y)

private lemma tricomiPerturbedKernel_eq_indicator {t : ℝ} (ht : 0 < t) (x : ℝ) :
    tricomiPerturbedKernel t x = Set.indicator (Icc (x - t ^ 2 / 2) (x + t ^ 2 / 2))
      (fun y ↦ (2 * Real.sqrt (y - (x - t ^ 2 / 2)))⁻¹) := by
  ext y
  simp only [tricomiPerturbedKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h ht.not_ge)]
  congr 1; ext z; ring_nf

/-- Kernel representation `\eqref{v 2}` on `[x - t^2/2, x + t^2/2]`. -/
theorem tricomiPerturbedSol_eq_intervalIntegral (φ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    tricomiPerturbedSol φ t x =
      ∫ y in (x - t ^ 2 / 2)..(x + t ^ 2 / 2), φ y * tricomiPerturbedKernel t x y := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [tricomiPerturbedSol_apply]
  · let a : ℝ := x - t ^ 2 / 2; let b : ℝ := x + t ^ 2 / 2
    have hab : a ≤ b := by dsimp [a, b]; linarith [sq_nonneg t]
    let g : ℝ → ℝ := fun z ↦ a + z ^ 2
    have himg : g '' Ioo 0 t = Ioo a b := by
      ext y; simp only [mem_image, mem_Ioo, g]
      refine ⟨fun ⟨z, ⟨hz0, hzt⟩, hy⟩ ↦ ?_, fun ⟨hya, hyb⟩ ↦ ?_⟩
      · have hz2 : z ^ 2 < t ^ 2 := sq_lt_sq' (by linarith) hzt
        exact ⟨by linarith [sq_pos_of_pos hz0], by dsimp [a, b] at *; linarith⟩
      · refine ⟨Real.sqrt (y - a), ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩, ?_⟩
        · have : y - a < t ^ 2 := by dsimp [a, b] at *; linarith
          simpa [Real.sqrt_sq ht_pos.le] using Real.sqrt_lt_sqrt (by linarith) this
        · rw [Real.sq_sqrt (by linarith)]; ring
    have hinj : InjOn g (Ioo 0 t) := fun u hu v hv huv ↦ by
      have : u ^ 2 = v ^ 2 := by dsimp [g] at huv; linarith
      nlinarith [hu.1, hv.1]
    have hderiv : ∀ z ∈ Ioo 0 t, HasDerivWithinAt g (2 * z) (Ioo 0 t) z := fun z _ ↦
      (((hasDerivAt_pow 2 z).const_add a).congr_deriv (by ring)).hasDerivWithinAt
    have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      hderiv hinj (fun y ↦ φ y * tricomiPerturbedKernel t x y)
    rw [himg] at hsub
    have hcongr : ∫ z in Ioo 0 t, |2 * z| • (φ (g z) * tricomiPerturbedKernel t x (g z)) =
        ∫ z in Ioo 0 t, φ (x - t ^ 2 / 2 + z ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
      have hmem : g z ∈ Icc a b := by
        have hz2 : z ^ 2 < t ^ 2 := sq_lt_sq' (by linarith [hz.1]) hz.2
        exact ⟨by dsimp [g, a]; linarith [sq_nonneg z], by dsimp [g, a, b]; linarith⟩
      rw [tricomiPerturbedKernel_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht_pos)),
        Set.indicator_of_mem hmem, abs_of_pos (mul_pos two_pos hz.1), smul_eq_mul,
        show g z - x + t ^ 2 / 2 = z ^ 2 by dsimp [g, a]; ring, Real.sqrt_sq hz.1.le,
        show g z = x - t ^ 2 / 2 + z ^ 2 from rfl]
      have hz0 : z ≠ 0 := hz.1.ne'; field_simp [hz0]
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, hsub, hcongr,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_pos.le,
      tricomiPerturbedSol_apply]

/-- Full-line Bochner integral kernel representation for `\eqref{v 2}`. -/
theorem tricomiPerturbedSol_eq_integral (φ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    tricomiPerturbedSol φ t x = ∫ y, φ y * tricomiPerturbedKernel t x y := by
  rw [tricomiPerturbedSol_eq_intervalIntegral φ ht x]
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [tricomiPerturbedKernel_apply]
  · rw [intervalIntegral_eq_integral_indicator (by linarith [sq_nonneg t])]
    congr 1; ext y
    by_cases hy : y ∈ Icc (x - t ^ 2 / 2) (x + t ^ 2 / 2) <;>
      simp [tricomiPerturbedKernel_apply, ht_pos.not_ge, hy]

/-- For every `p ∈ [1, 2)`, `tricomiPerturbedKernel t x` belongs to `L^p(ℝ)`. -/
theorem tricomiPerturbedKernel_memLp (t x : ℝ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    MemLp (tricomiPerturbedKernel t x) (ENNReal.ofReal p) volume := by
  by_cases ht : t ≤ 0
  · have hzero : tricomiPerturbedKernel t x = 0 := by
      ext y; simp [tricomiPerturbedKernel_apply, ht]
    rw [hzero]; exact MemLp.zero
  · have ht_pos : 0 < t := lt_of_not_ge ht
    let a : ℝ := x - t ^ 2 / 2; let b : ℝ := x + t ^ 2 / 2
    have hmeas : Measurable fun y : ℝ ↦ (2 * Real.sqrt (y - a))⁻¹ :=
      (measurable_const.mul ((measurable_id.sub_const a).sqrt)).inv
    have hp_pos : 0 < p := by linarith
    rw [tricomiPerturbedKernel_eq_indicator ht_pos x,
      memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet,
      ← integrable_norm_rpow_iff hmeas.aestronglyMeasurable (by simp [hp_pos])
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le]
    change IntegrableOn (fun y ↦ ‖(2 * Real.sqrt (y - a))⁻¹‖ ^ p) (Icc a b) volume
    rw [integrableOn_Icc_iff_integrableOn_Ioo, show b = a + t ^ 2 by dsimp [a, b]; ring]
    have hpow : IntegrableOn (fun u : ℝ ↦ u ^ (-p / 2)) (Ioo 0 (t ^ 2)) volume := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff (sq_pos_of_pos ht_pos)]; linarith
    have hmp := (measurePreserving_add_left volume a).integrableOn_comp_preimage
      (f := fun y : ℝ ↦ (y - a) ^ (-p / 2)) (s := Ioo a (a + t ^ 2))
      (measurableEmbedding_addLeft a)
    rw [preimage_addLeft_Ioo] at hmp
    refine IntegrableOn.congr_fun
      ((hmp.mp (hpow.congr_fun (fun u _ ↦ by simp) measurableSet_Ioo)).const_mul
        ((2 : ℝ) ^ (-p))) (fun y hy ↦ ?_) measurableSet_Ioo
    have hy0 : 0 < y - a := by linarith [hy.1]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), Real.inv_rpow (by positivity),
      Real.mul_rpow two_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hy0.le,
      show (1 / 2 : ℝ) * p = -(-p / 2) by ring, Real.rpow_neg hy0.le, Real.rpow_neg two_pos.le,
      mul_inv, inv_inv, mul_comm]

/-- `tricomiPerturbedKernel t x` is integrable on `ℝ` for all `t, x`. -/
theorem tricomiPerturbedKernel_integrable (t x : ℝ) :
    Integrable (tricomiPerturbedKernel t x) volume := by
  have h := tricomiPerturbedKernel_memLp t x (p := 1) le_rfl (by norm_num)
  rw [ENNReal.ofReal_one] at h; exact memLp_one_iff_integrable.mp h

/-- For every `t > 0` and `x : ℝ`, `tricomiPerturbedKernel t x ∉ L^2(ℝ)`. -/
theorem tricomiPerturbedKernel_not_memLp_two {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ¬ MemLp (tricomiPerturbedKernel t x) 2 volume := by
  intro hmem; let a : ℝ := x - t ^ 2 / 2; let b : ℝ := x + t ^ 2 / 2
  have hmeas : Measurable (tricomiPerturbedKernel t x) := by
    rw [tricomiPerturbedKernel_eq_indicator ht x]
    exact ((measurable_const.mul ((measurable_id.sub_const a).sqrt)).inv).indicator
      measurableSet_Icc
  have hsq_oo : IntegrableOn (fun y ↦ (1 / 4 : ℝ) * (y - a) ^ (-1 : ℝ)) (Ioo a b) volume := by
    refine (((memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mp hmem).integrableOn
      (s := Ioo a b)).congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    have hy0 : 0 < y - a := by linarith [hy.1]
    have hmem_cc : y ∈ Icc a b := ⟨hy.1.le, hy.2.le⟩
    dsimp only
    rw [tricomiPerturbedKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht)),
      Set.indicator_of_mem hmem_cc, show y - x + t ^ 2 / 2 = y - a by dsimp [a]; ring,
      inv_pow, mul_pow, Real.sq_sqrt hy0.le, Real.rpow_neg_one]
    have hne : y - a ≠ 0 := hy0.ne'; field_simp [hne]; ring
  have hinv_oo : IntegrableOn (fun y ↦ (y - a) ^ (-1 : ℝ)) (Ioo a (a + t ^ 2)) volume := by
    rw [← show b = a + t ^ 2 by dsimp [a, b]; ring]
    exact IntegrableOn.congr_fun (hsq_oo.const_mul 4) (fun _ _ ↦ by ring) measurableSet_Ioo
  have hmp := (measurePreserving_add_left volume a).integrableOn_comp_preimage
    (f := fun y ↦ (y - a) ^ (-1 : ℝ)) (s := Ioo a (a + t ^ 2)) (measurableEmbedding_addLeft a)
  rw [preimage_addLeft_Ioo] at hmp
  have htrans : IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Ioo 0 (t ^ 2)) volume :=
    (hmp.mpr hinv_oo).congr_fun (fun u _ ↦ by simp) measurableSet_Ioo
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff (sq_pos_of_pos ht)] at htrans; linarith

/-! ### 2. Classical Wave Deterministic Problem `\eqref{wave}` -/

/-- Classical solution predicate for the wave Cauchy problem `\eqref{wave}`:
`u_{tt}(t, x) = u_{xx}(t, x)` with `u(0, x) = 0`, `u_t(0, x) = φ(x)`. -/
def IsClassicalWaveSol (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry u) (Ici 0 ×ˢ univ) ∧
    (∀ x : ℝ, u 0 x = 0 ∧ HasDerivWithinAt (fun s ↦ u s x) (φ x) (Ici 0) 0) ∧
    ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (fun y ↦ deriv (fun z ↦ u t z) y) x

theorem isClassicalWaveSol_def :
    IsClassicalWaveSol = fun (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) ↦
      ContDiffOn ℝ 2 (Function.uncurry u) (Ici 0 ×ˢ univ) ∧
        (∀ x : ℝ, u 0 x = 0 ∧ HasDerivWithinAt (fun s ↦ u s x) (φ x) (Ici 0) 0) ∧
        ∀ t : ℝ, 0 < t → ∀ x : ℝ, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t =
          deriv (fun y ↦ deriv (fun z ↦ u t z) y) x := by rfl

@[simp]
theorem isClassicalWaveSol_iff (φ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsClassicalWaveSol φ u ↔
      ContDiffOn ℝ 2 (Function.uncurry u) (Ici 0 ×ˢ univ) ∧
        (∀ x : ℝ, u 0 x = 0 ∧ HasDerivWithinAt (fun s ↦ u s x) (φ x) (Ici 0) 0) ∧
        ∀ t : ℝ, 0 < t → ∀ x : ℝ, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t =
          deriv (fun y ↦ deriv (fun z ↦ u t z) y) x := by rfl

/-- Integral kernel for the classical wave equation: `(1/2) 1_{[x - t, x + t]}(y)` for `t > 0`. -/
def waveKernel (t x y : ℝ) : ℝ :=
  if t ≤ 0 then 0 else Set.indicator (Set.Icc (x - t) (x + t)) (fun _ ↦ 1 / 2) y

theorem waveKernel_def :
    waveKernel = fun (t x y : ℝ) ↦
      if t ≤ 0 then 0 else Set.indicator (Set.Icc (x - t) (x + t)) (fun _ ↦ 1 / 2) y := by rfl

@[simp]
theorem waveKernel_apply (t x y : ℝ) :
    waveKernel t x y =
      if t ≤ 0 then 0 else Set.indicator (Set.Icc (x - t) (x + t)) (fun _ ↦ (2 : ℝ)⁻¹) y := by
  simp only [waveKernel_def, one_div]

theorem waveKernel_nonneg (t x y : ℝ) : 0 ≤ waveKernel t x y := by
  rw [waveKernel_apply]; split_ifs
  · exact le_rfl
  · apply Set.indicator_nonneg; intro _ _; positivity

theorem waveKernel_hasCompactSupport (t x : ℝ) : HasCompactSupport (waveKernel t x) :=
  hasCompactSupport_of_ite_indicator (funext fun y ↦ waveKernel_apply t x y)

theorem waveKernel_memLp_two (t x : ℝ) : MemLp (waveKernel t x) 2 volume := by
  by_cases ht : t ≤ 0
  · have hzero : waveKernel t x = 0 := by ext y; simp [waveKernel_apply, ht]
    rw [hzero]; exact MemLp.zero
  · have hk : waveKernel t x = Set.indicator (Icc (x - t) (x + t)) (fun _ ↦ (2 : ℝ)⁻¹) := by
      ext y; simp [waveKernel_apply, ht]
    rw [hk]
    exact TauCeti.memLp_indicator_of_continuousOn_of_norm_le measurableSet_Icc
      (by simp) continuousOn_const (M := 1 / 2) fun y _ ↦ by norm_num

/-- D'Alembert solution formula for `\eqref{wave}`:
`u(t, x) = (1/2) ∫_{x - t}^{x + t} φ(y) dy`. -/
def waveSol (φ : ℝ → ℝ) (t x : ℝ) : ℝ := (1 / 2 : ℝ) * ∫ y in (x - t)..(x + t), φ y

theorem waveSol_def :
    waveSol = fun (φ : ℝ → ℝ) (t x : ℝ) ↦ (1 / 2 : ℝ) * ∫ y in (x - t)..(x + t), φ y := by rfl

@[simp]
theorem waveSol_apply (φ : ℝ → ℝ) (t x : ℝ) :
    waveSol φ t x = (2 : ℝ)⁻¹ * ∫ y in (x - t)..(x + t), φ y := by
  simp only [waveSol_def, one_div]

/-- For `φ ∈ C^1(ℝ)`, `waveSol φ` is a classical solution to `\eqref{wave}`. -/
theorem waveSol_isClassical {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    IsClassicalWaveSol φ (waveSol φ) := by
  let F : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, φ s
  have hF_deriv : ∀ y, HasDerivAt F (φ y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hφ.continuous.intervalIntegrable 0 y)
      (hφ.continuous.stronglyMeasurableAtFilter volume (𝓝 y)) hφ.continuous.continuousAt
  have hF_cd : ContDiff ℝ 2 F := by
    rw [show (2 : ℕ∞ω) = ((1 : ℕ) : ℕ∞ω) + 1 by norm_cast, contDiff_succ_iff_deriv]
    exact ⟨fun y ↦ (hF_deriv y).differentiableAt, by simp,
      by simpa [show deriv F = φ from funext fun y ↦ (hF_deriv y).deriv] using hφ⟩
  have hF_diff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hsol_eq : Function.uncurry (waveSol φ) =
      fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * (F (p.2 + p.1) - F (p.2 - p.1)) := by
    ext ⟨t, x⟩; simp only [Function.uncurry_apply_pair, waveSol_def, F]
    rw [intervalIntegral.integral_interval_sub_left (hφ.continuous.intervalIntegrable 0 (x + t))
      (hφ.continuous.intervalIntegrable 0 (x - t))]
  have hut : ∀ t x, HasDerivAt (fun s ↦ waveSol φ s x)
      ((1 / 2 : ℝ) * (φ (x + t) + φ (x - t))) t := fun t x ↦ by
    rw [show (fun s ↦ waveSol φ s x) = fun s ↦ (1 / 2 : ℝ) * (F (x + s) - F (x - s)) from
      funext fun s ↦ congrArg (fun f : ℝ × ℝ → ℝ ↦ f (s, x)) hsol_eq]
    exact (((hF_deriv (x + t)).comp t ((hasDerivAt_id' t).const_add x)).fun_sub
      ((hF_deriv (x - t)).comp t ((hasDerivAt_id' t).const_sub x))).const_mul (1 / 2 : ℝ)
      |>.congr_deriv (by ring)
  have hux : ∀ t x, HasDerivAt (fun y ↦ waveSol φ t y)
      ((1 / 2 : ℝ) * (φ (x + t) - φ (x - t))) x := fun t x ↦ by
    rw [show (fun y ↦ waveSol φ t y) = fun y ↦ (1 / 2 : ℝ) * (F (y + t) - F (y - t)) from
      funext fun y ↦ congrArg (fun f : ℝ × ℝ → ℝ ↦ f (t, y)) hsol_eq]
    exact (((hF_deriv (x + t)).comp x ((hasDerivAt_id' x).add_const t)).fun_sub
      ((hF_deriv (x - t)).comp x ((hasDerivAt_id' x).sub_const t))).const_mul (1 / 2 : ℝ)
      |>.congr_deriv (by ring)
  refine ⟨?_, fun x ↦ ⟨by simp [waveSol_def],
      ((hut 0 x).congr_deriv (by ring)).hasDerivWithinAt (s := Ici 0)⟩, fun t _ x ↦ ?_⟩
  · rw [hsol_eq]
    exact (contDiff_const.mul ((hF_cd.comp (contDiff_snd.add contDiff_fst)).sub
      (hF_cd.comp (contDiff_snd.sub contDiff_fst)))).contDiffOn
  · have hdtt : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (φ (x + s) + φ (x - s)))
        ((1 / 2 : ℝ) * (deriv φ (x + t) - deriv φ (x - t))) t :=
      (((hF_diff (x + t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_add x)).fun_add
        ((hF_diff (x - t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub x))).const_mul
        (1 / 2 : ℝ) |>.congr_deriv (by ring)
    have hdxx : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * (φ (y + t) - φ (y - t)))
        ((1 / 2 : ℝ) * (deriv φ (x + t) - deriv φ (x - t))) x :=
      (((hF_diff (x + t)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const t)).fun_sub
        ((hF_diff (x - t)).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const t))).const_mul
        (1 / 2 : ℝ) |>.congr_deriv (by ring)
    rw [show deriv (fun r ↦ waveSol φ r x) = fun r ↦ (1 / 2 : ℝ) * (φ (x + r) + φ (x - r)) from
        funext fun r ↦ (hut r x).deriv,
      show deriv (fun z ↦ waveSol φ t z) = fun z ↦ (1 / 2 : ℝ) * (φ (z + t) - φ (z - t)) from
        funext fun z ↦ (hux t z).deriv, hdtt.deriv, hdxx.deriv]

/-- Uniqueness for classical solutions to `\eqref{wave}` via characteristic factorization
`(∂_t - ∂_x)(∂_t + ∂_x) w = w_{tt} - w_{xx} = 0`. -/
theorem isClassicalWaveSol_unique {φ : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (h₁ : IsClassicalWaveSol φ u₁) (h₂ : IsClassicalWaveSol φ u₂) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, u₁ t x = u₂ t x := by
  let w : ℝ → ℝ → ℝ := fun t x ↦ u₁ t x - u₂ t x
  have hw_pde : ∀ t : ℝ, 0 < t → ∀ x : ℝ, deriv (fun s ↦ deriv (fun r ↦ w r x) s) t =
      (1 : ℝ) ^ 2 * deriv (fun y ↦ deriv (fun z ↦ w t z) y) x -
        0 * deriv (fun z ↦ w t z) x := by
    intro t ht x; obtain ⟨ht2, hx2, _⟩ := second_deriv_sub_of_contDiffOn h₁.1 h₂.1 ht x
    rw [ht2, hx2, h₁.2.2 t ht x, h₂.2.2 t ht x]; ring
  have hw0 := unique_of_transport (w := w) (fun _ ↦ 1) (fun s ↦ s) (fun _ ↦ 0)
    continuous_const continuous_id (fun s ↦ hasDerivAt_id' s) (fun s ↦ hasDerivAt_const s 1)
    (h₁.1.sub h₂.1) (fun x ↦ by simp [w, (h₁.2.1 x).1, (h₂.2.1 x).1])
    (fun x ↦ ((h₁.2.1 x).2.fun_sub (h₂.2.1 x).2).congr_deriv (sub_self (φ x))) hw_pde
  exact fun t ht x ↦ sub_eq_zero.mp (hw0 t ht x)

theorem waveSol_eq_integral (φ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    waveSol φ t x = ∫ y, φ y * waveKernel t x y := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [waveSol_apply, waveKernel_apply]
  · rw [waveSol_def]; dsimp only
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral_eq_integral_indicator (by linarith)]
    congr 1; ext y
    by_cases hy : y ∈ Icc (x - t) (x + t) <;>
      simp [waveKernel_apply, ht_pos.not_ge, hy, mul_comm, one_div]

/-! ### 3. Perturbed Wave Deterministic Problem `\eqref{wave +}` -/

/-- Classical solution predicate for the perturbed wave Cauchy problem `\eqref{wave +}`:
`v_{tt}(t, x) = v_{xx}(t, x) + v_x(t, x)` with `v(0, x) = 0`, `v_t(0, x) = φ(x)`. -/
def IsClassicalWavePerturbedSol (φ : ℝ → ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry v) (Ici 0 ×ˢ univ) ∧
    (∀ x : ℝ, v 0 x = 0 ∧ HasDerivWithinAt (fun s ↦ v s x) (φ x) (Ici 0) 0) ∧
    ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      deriv (fun s ↦ deriv (fun r ↦ v r x) s) t =
        deriv (fun y ↦ deriv (fun z ↦ v t z) y) x + deriv (fun z ↦ v t z) x

theorem isClassicalWavePerturbedSol_def :
    IsClassicalWavePerturbedSol = fun (φ : ℝ → ℝ) (v : ℝ → ℝ → ℝ) ↦
      ContDiffOn ℝ 2 (Function.uncurry v) (Ici 0 ×ˢ univ) ∧
        (∀ x : ℝ, v 0 x = 0 ∧ HasDerivWithinAt (fun s ↦ v s x) (φ x) (Ici 0) 0) ∧
        ∀ t : ℝ, 0 < t → ∀ x : ℝ, deriv (fun s ↦ deriv (fun r ↦ v r x) s) t =
          deriv (fun y ↦ deriv (fun z ↦ v t z) y) x + deriv (fun z ↦ v t z) x := by rfl

@[simp]
theorem isClassicalWavePerturbedSol_iff (φ : ℝ → ℝ) (v : ℝ → ℝ → ℝ) :
    IsClassicalWavePerturbedSol φ v ↔
      ContDiffOn ℝ 2 (Function.uncurry v) (Ici 0 ×ˢ univ) ∧
        (∀ x : ℝ, v 0 x = 0 ∧ HasDerivWithinAt (fun s ↦ v s x) (φ x) (Ici 0) 0) ∧
        ∀ t : ℝ, 0 < t → ∀ x : ℝ, deriv (fun s ↦ deriv (fun r ↦ v r x) s) t =
          deriv (fun y ↦ deriv (fun z ↦ v t z) y) x + deriv (fun z ↦ v t z) x := by rfl

/-- Integral kernel for the perturbed wave equation `\eqref{wave +}`:
`(1/2) e^{(y-x)/2} J_0((1/2) √(t^2 - (x-y)^2)) 1_{[x-t, x+t]}(y)` for `t > 0`. -/
def wavePerturbedKernel (t x y : ℝ) : ℝ :=
  if t ≤ 0 then 0 else Set.indicator (Set.Icc (x - t) (x + t))
    (fun y ↦ (1 / 2 : ℝ) * Real.exp ((y - x) / 2) *
      Real.besselJ 0 ((1 / 2 : ℝ) * Real.sqrt (t ^ 2 - (x - y) ^ 2))) y

theorem wavePerturbedKernel_def :
    wavePerturbedKernel = fun (t x y : ℝ) ↦
      if t ≤ 0 then 0 else Set.indicator (Set.Icc (x - t) (x + t))
        (fun y ↦ (1 / 2 : ℝ) * Real.exp ((y - x) / 2) *
          Real.besselJ 0 ((1 / 2 : ℝ) * Real.sqrt (t ^ 2 - (x - y) ^ 2))) y := by rfl

@[simp]
theorem wavePerturbedKernel_apply (t x y : ℝ) :
    wavePerturbedKernel t x y =
      if t ≤ 0 then 0 else Set.indicator (Set.Icc (x - t) (x + t))
        (fun y ↦ (2 : ℝ)⁻¹ * Real.exp ((y - x) / 2) *
          Real.besselJ 0 ((2 : ℝ)⁻¹ * Real.sqrt (t ^ 2 - (x - y) ^ 2))) y := by
  simp only [wavePerturbedKernel_def, one_div]

theorem wavePerturbedKernel_hasCompactSupport (t x : ℝ) :
    HasCompactSupport (wavePerturbedKernel t x) :=
  hasCompactSupport_of_ite_indicator (funext fun y ↦ wavePerturbedKernel_apply t x y)

theorem wavePerturbedKernel_memLp_two (t x : ℝ) : MemLp (wavePerturbedKernel t x) 2 volume := by
  by_cases ht : t ≤ 0
  · have hzero : wavePerturbedKernel t x = 0 := by ext y; simp [wavePerturbedKernel_apply, ht]
    rw [hzero]; exact MemLp.zero
  · have hk : wavePerturbedKernel t x = Set.indicator (Icc (x - t) (x + t))
        (fun y ↦ (2 : ℝ)⁻¹ * Real.exp ((y - x) / 2) *
          Real.besselJ 0 ((2 : ℝ)⁻¹ * Real.sqrt (t ^ 2 - (x - y) ^ 2))) := by
      ext y; simp [wavePerturbedKernel_apply, ht]
    rw [hk]
    have hbessel : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_int 0
    have hcont : Continuous fun y : ℝ ↦ (2 : ℝ)⁻¹ * Real.exp ((y - x) / 2) *
        Real.besselJ 0 ((2 : ℝ)⁻¹ * Real.sqrt (t ^ 2 - (x - y) ^ 2)) :=
      (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_id.sub continuous_const).div_const 2))).mul
        (hbessel.comp (continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.sub ((continuous_const.sub continuous_id).pow 2)))))
    refine TauCeti.memLp_indicator_of_continuousOn_of_norm_le measurableSet_Icc
      (by simp) hcont.continuousOn (M := (1 / 2 : ℝ) * Real.exp (t / 2)) fun y hy ↦ ?_
    have hy_ub : (y - x) / 2 ≤ t / 2 := by linarith [hy.2]
    have hJ : |Real.besselJ 0 ((2 : ℝ)⁻¹ * Real.sqrt (t ^ 2 - (x - y) ^ 2))| ≤ 1 := by
      simpa using Real.abs_besselJ_int_le_one 0 ((2 : ℝ)⁻¹ * Real.sqrt (t ^ 2 - (x - y) ^ 2))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity),
      abs_of_pos (Real.exp_pos _)]
    calc (2 : ℝ)⁻¹ * Real.exp ((y - x) / 2) *
          |Real.besselJ 0 ((2 : ℝ)⁻¹ * Real.sqrt (t ^ 2 - (x - y) ^ 2))|
        ≤ (2 : ℝ)⁻¹ * Real.exp (t / 2) * 1 := by gcongr
      _ = (1 / 2 : ℝ) * Real.exp (t / 2) := by ring

/-- Explicit Bessel-`J_0` solution formula for `\eqref{wave +}`:
`v(t, x) = ∫_{x - t}^{x + t} φ(y) · (1/2) e^{(y - x)/2} J_0((1/2) √(t^2 - (x - y)^2)) dy`. -/
def wavePerturbedSol (φ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y in (x - t)..(x + t), φ y * ((1 / 2 : ℝ) * Real.exp ((y - x) / 2) *
    Real.besselJ 0 ((1 / 2 : ℝ) * Real.sqrt (t ^ 2 - (x - y) ^ 2)))

theorem wavePerturbedSol_def :
    wavePerturbedSol = fun (φ : ℝ → ℝ) (t x : ℝ) ↦
      ∫ y in (x - t)..(x + t), φ y * ((1 / 2 : ℝ) * Real.exp ((y - x) / 2) *
        Real.besselJ 0 ((1 / 2 : ℝ) * Real.sqrt (t ^ 2 - (x - y) ^ 2))) := by rfl

@[simp]
theorem wavePerturbedSol_apply (φ : ℝ → ℝ) (t x : ℝ) :
    wavePerturbedSol φ t x =
      ∫ y in (x - t)..(x + t), φ y * ((2 : ℝ)⁻¹ * Real.exp ((y - x) / 2) *
        Real.besselJ 0 ((2 : ℝ)⁻¹ * Real.sqrt (t ^ 2 - (x - y) ^ 2))) := by
  simp only [wavePerturbedSol_def, one_div]

private def hgfKernel0 (w : ℝ) : ℝ := (Complex.regularizedHGFun 0 {1} ((-w / 16 : ℝ) : ℂ)).re
private def hgfKernel1 (w : ℝ) : ℝ :=
  (-1 / 16 : ℝ) * (Complex.regularizedHGFun 0 {2} ((-w / 16 : ℝ) : ℂ)).re
private def hgfKernel2 (w : ℝ) : ℝ :=
  (1 / 256 : ℝ) * (Complex.regularizedHGFun 0 {3} ((-w / 16 : ℝ) : ℂ)).re

private lemma contDiff_regularizedHGFun_re (b : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ ↦ (Complex.regularizedHGFun 0 {(b : ℂ)} (y : ℂ)).re) :=
  Complex.reCLM.contDiff.comp (((contDiffOn_univ.mp
    (Complex.analyticOnNhd_regularizedHGFun_zero.contDiffOn uniqueDiffOn_univ)).restrict_scalars
      ℝ).comp Complex.ofRealCLM.contDiff)

private lemma hgfKernel0_contDiff : ContDiff ℝ ∞ hgfKernel0 :=
  (contDiff_regularizedHGFun_re 1).comp (contDiff_id.neg.div_const 16)

private lemma hgfKernel1_contDiff : ContDiff ℝ ∞ hgfKernel1 :=
  contDiff_const.mul ((contDiff_regularizedHGFun_re 2).comp (contDiff_id.neg.div_const 16))

private lemma hgfKernel2_contDiff : ContDiff ℝ ∞ hgfKernel2 :=
  contDiff_const.mul ((contDiff_regularizedHGFun_re 3).comp (contDiff_id.neg.div_const 16))

private lemma hgfKernel0_zero : hgfKernel0 0 = 1 := by
  dsimp [hgfKernel0]; rw [neg_zero, zero_div]; simp

private lemma hgfKernel1_zero : hgfKernel1 0 = -1 / 16 := by
  dsimp [hgfKernel1]; rw [neg_zero, zero_div]; simp

private lemma hasDerivAt_hgfKernel0 (w : ℝ) : HasDerivAt hgfKernel0 (hgfKernel1 w) w := by
  have h0 : hgfKernel0 =
      (fun y : ℝ ↦ (Complex.regularizedHGFun 0 {((1 : ℝ) : ℂ)} (y : ℂ)).re) ∘
        fun w ↦ -w / 16 := by ext y; simp [hgfKernel0]
  rw [h0]
  exact ((Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re 1 (-w / 16)).comp w
    ((hasDerivAt_id' w).neg.div_const 16)).congr_deriv (by dsimp [hgfKernel1]; norm_num; ring)

private lemma hasDerivAt_hgfKernel1 (w : ℝ) : HasDerivAt hgfKernel1 (hgfKernel2 w) w := by
  have h1 : hgfKernel1 = fun w ↦ (-1 / 16 : ℝ) *
      ((fun y : ℝ ↦ (Complex.regularizedHGFun 0 {((2 : ℝ) : ℂ)} (y : ℂ)).re) ∘
        fun w ↦ -w / 16) w := by ext y; simp [hgfKernel1]
  rw [h1]
  exact (((Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re 2 (-w / 16)).comp w
    ((hasDerivAt_id' w).neg.div_const 16)).const_mul (-1 / 16 : ℝ)).congr_deriv
    (by dsimp [hgfKernel2]; norm_num; ring)

private lemma hgfKernel_ode (w : ℝ) :
    16 * w * hgfKernel2 w + 16 * hgfKernel1 w + hgfKernel0 w = 0 := by
  have h := congrArg Complex.re
    (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul 1 ((-w / 16 : ℝ) : ℂ))
  have h12 : (1 : ℂ) + 1 = (2 : ℂ) := by norm_num
  have h13 : (1 : ℂ) + 2 = (3 : ℂ) := by norm_num
  have hre_mul : (((-w / 16 : ℝ) : ℂ) *
      Complex.regularizedHGFun 0 {3} ((-w / 16 : ℝ) : ℂ)).re =
      (-w / 16 : ℝ) * (Complex.regularizedHGFun 0 {3} ((-w / 16 : ℝ) : ℂ)).re := by
    simp [Complex.mul_re]
  rw [Complex.add_re, one_mul, h12, h13, hre_mul] at h
  dsimp [hgfKernel0, hgfKernel1, hgfKernel2]; linarith

private lemma besselJ_zero_half_sqrt_eq {w : ℝ} (hw : 0 ≤ w) :
    Real.besselJ 0 ((1 / 2 : ℝ) * Real.sqrt w) = hgfKernel0 w := by
  have hsq : -(1 / 2 * Real.sqrt w / 2) ^ 2 = -w / 16 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hw]; ring
  rw [Real.besselJ_eq_rpow_mul, Real.rpow_zero, one_mul]
  simp only [hgfKernel0, zero_add, Complex.ofReal_one, hsq]

/-- For `φ ∈ C^1(ℝ)`, `wavePerturbedSol φ` is a classical solution to `\eqref{wave +}`. -/
theorem wavePerturbedSol_isClassical {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    IsClassicalWavePerturbedSol φ (wavePerturbedSol φ) := by
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  let K : ℝ → ℝ → ℝ → ℝ := fun t x y ↦
    (1 / 2 : ℝ) * Real.exp ((y - x) / 2) * hgfKernel0 (t ^ 2 - (x - y) ^ 2)
  let Kt : ℝ → ℝ → ℝ → ℝ := fun t x y ↦
    t * Real.exp ((y - x) / 2) * hgfKernel1 (t ^ 2 - (x - y) ^ 2)
  let Ktt : ℝ → ℝ → ℝ → ℝ := fun t x y ↦
    Real.exp ((y - x) / 2) * hgfKernel1 (t ^ 2 - (x - y) ^ 2) +
      2 * t ^ 2 * Real.exp ((y - x) / 2) * hgfKernel2 (t ^ 2 - (x - y) ^ 2)
  let Kx : ℝ → ℝ → ℝ → ℝ := fun t x y ↦
    Real.exp ((y - x) / 2) * (-(1 / 4 : ℝ) * hgfKernel0 (t ^ 2 - (x - y) ^ 2) +
      (y - x) * hgfKernel1 (t ^ 2 - (x - y) ^ 2))
  let Kxx : ℝ → ℝ → ℝ → ℝ := fun t x y ↦
    Real.exp ((y - x) / 2) * ((1 / 8 : ℝ) * hgfKernel0 (t ^ 2 - (x - y) ^ 2) +
      (-(y - x) - 1) * hgfKernel1 (t ^ 2 - (x - y) ^ 2) +
      2 * (y - x) ^ 2 * hgfKernel2 (t ^ 2 - (x - y) ^ 2))
  have he_cd : ContDiff ℝ 1 fun p : (ℝ × ℝ) × ℝ ↦ Real.exp ((p.2 - p.1.2) / 2) :=
    Real.contDiff_exp.comp ((contDiff_snd.sub contDiff_fst.snd).div_const 2)
  have hw_cd : ContDiff ℝ 1 fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 ^ 2 - (p.1.2 - p.2) ^ 2 :=
    (contDiff_fst.fst.pow 2).sub ((contDiff_fst.snd.sub contDiff_snd).pow 2)
  have hK_cd : ContDiff ℝ 1 fun p : (ℝ × ℝ) × ℝ ↦ K p.1.1 p.1.2 p.2 :=
    (contDiff_const.mul he_cd).mul ((hgfKernel0_contDiff.of_le (by simp)).comp hw_cd)
  have hKt_cd : ContDiff ℝ 1 fun p : (ℝ × ℝ) × ℝ ↦ Kt p.1.1 p.1.2 p.2 :=
    (contDiff_fst.fst.mul he_cd).mul ((hgfKernel1_contDiff.of_le (by simp)).comp hw_cd)
  have hKx_cd : ContDiff ℝ 1 fun p : (ℝ × ℝ) × ℝ ↦ Kx p.1.1 p.1.2 p.2 :=
    he_cd.mul ((contDiff_const.mul ((hgfKernel0_contDiff.of_le (by simp)).comp hw_cd)).add
      ((contDiff_snd.sub contDiff_fst.snd).mul
        ((hgfKernel1_contDiff.of_le (by simp)).comp hw_cd)))
  have hKtt_cont : Continuous fun p : (ℝ × ℝ) × ℝ ↦ Ktt p.1.1 p.1.2 p.2 :=
    (he_cd.continuous.mul (hgfKernel1_contDiff.continuous.comp hw_cd.continuous)).add
      (((continuous_const.mul (continuous_fst.fst.pow 2)).mul he_cd.continuous).mul
        (hgfKernel2_contDiff.continuous.comp hw_cd.continuous))
  have hKxx_cont : Continuous fun p : (ℝ × ℝ) × ℝ ↦ Kxx p.1.1 p.1.2 p.2 :=
    he_cd.continuous.mul
      (((continuous_const.mul (hgfKernel0_contDiff.continuous.comp hw_cd.continuous)).add
        (((continuous_snd.sub continuous_fst.snd).neg.sub continuous_const).mul
          (hgfKernel1_contDiff.continuous.comp hw_cd.continuous))).add
        ((continuous_const.mul ((continuous_snd.sub continuous_fst.snd).pow 2)).mul
          (hgfKernel2_contDiff.continuous.comp hw_cd.continuous)))
  have hw_t : ∀ t x y : ℝ, HasDerivAt (fun s ↦ s ^ 2 - (x - y) ^ 2) (2 * t) t := fun t x y ↦
    ((hasDerivAt_pow 2 t).sub_const _).congr_deriv (by norm_num)
  have hw_x : ∀ t x y : ℝ, HasDerivAt (fun z ↦ t ^ 2 - (z - y) ^ 2) (2 * (y - x)) x :=
    fun t x y ↦ ((((hasDerivAt_id' x).sub_const y).pow 2).const_sub (t ^ 2)).congr_deriv (by ring)
  have hdKt : ∀ t x y, HasDerivAt (fun s ↦ K s x y) (Kt t x y) t := fun t x y ↦
    (((hasDerivAt_hgfKernel0 (t ^ 2 - (x - y) ^ 2)).comp (h₂ := hgfKernel0) t
      (hw_t t x y)).const_mul ((1 / 2 : ℝ) * Real.exp ((y - x) / 2))).congr_deriv
      (by dsimp [Kt]; ring)
  have hdKtt : ∀ t x y, HasDerivAt (fun s ↦ Kt s x y) (Ktt t x y) t := fun t x y ↦
    (((hasDerivAt_id' t).mul_const (Real.exp ((y - x) / 2))).mul
      ((hasDerivAt_hgfKernel1 (t ^ 2 - (x - y) ^ 2)).comp (h₂ := hgfKernel1) t
        (hw_t t x y))).congr_deriv (by dsimp [Ktt]; ring)
  have hdKx : ∀ t x y, HasDerivAt (fun z ↦ K t z y) (Kx t x y) x := fun t x y ↦ by
    have hexp : HasDerivAt (fun z ↦ (1 / 2 : ℝ) * Real.exp ((y - z) / 2))
        (-(1 / 4 : ℝ) * Real.exp ((y - x) / 2)) x :=
      (((((hasDerivAt_id' x).const_sub y).div_const 2).exp).const_mul (1 / 2 : ℝ)).congr_deriv
        (by ring)
    exact (hexp.mul ((hasDerivAt_hgfKernel0 (t ^ 2 - (x - y) ^ 2)).comp
      (h₂ := hgfKernel0) x (hw_x t x y))).congr_deriv (by dsimp [Kx]; ring)
  have hdKxx : ∀ t x y, HasDerivAt (fun z ↦ Kx t z y) (Kxx t x y) x := fun t x y ↦ by
    have hexp : HasDerivAt (fun z ↦ Real.exp ((y - z) / 2))
        (-(1 / 2 : ℝ) * Real.exp ((y - x) / 2)) x :=
      ((((hasDerivAt_id' x).const_sub y).div_const 2).exp).congr_deriv (by ring)
    have hbr : HasDerivAt (fun z ↦ -(1 / 4 : ℝ) * hgfKernel0 (t ^ 2 - (z - y) ^ 2) +
          (y - z) * hgfKernel1 (t ^ 2 - (z - y) ^ 2))
        (-(1 / 4 : ℝ) * (hgfKernel1 (t ^ 2 - (x - y) ^ 2) * (2 * (y - x))) -
          hgfKernel1 (t ^ 2 - (x - y) ^ 2) +
          (y - x) * (hgfKernel2 (t ^ 2 - (x - y) ^ 2) * (2 * (y - x)))) x :=
      ((((hasDerivAt_hgfKernel0 (t ^ 2 - (x - y) ^ 2)).comp (h₂ := hgfKernel0) x
        (hw_x t x y)).const_mul (-(1 / 4 : ℝ))).fun_add
        (((hasDerivAt_id' x).const_sub y).mul
          ((hasDerivAt_hgfKernel1 (t ^ 2 - (x - y) ^ 2)).comp
            (h₂ := hgfKernel1) x (hw_x t x y)))).congr_deriv
        (by dsimp only [Function.comp_def]; ring)
    exact (hexp.mul hbr).congr_deriv (by dsimp [Kxx]; ring)
  have hsol_eq : ∀ t x, wavePerturbedSol φ t x = ∫ y in (x - t)..(x + t), φ y * K t x y := by
    intro t x; rw [wavePerturbedSol_def]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    refine congrArg (φ y * ·) (congrArg _ (besselJ_zero_half_sqrt_eq ?_))
    have habs : |x - y| ≤ |t| := by
      rcases mem_uIcc.mp hy with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact abs_le.mpr ⟨by linarith [neg_abs_le t, le_abs_self t],
          by linarith [neg_abs_le t, le_abs_self t]⟩
    nlinarith [sq_abs (x - y), sq_abs t, sq_le_sq.mpr habs]
  have hKp : ∀ t x, K t x (x + t) = (1 / 2 : ℝ) * Real.exp (t / 2) := fun t x ↦ by
    dsimp [K]; rw [show x + t - x = t by ring,
      show t ^ 2 - (x - (x + t)) ^ 2 = 0 by ring, hgfKernel0_zero]; ring
  have hKm : ∀ t x, K t x (x - t) = (1 / 2 : ℝ) * Real.exp (-t / 2) := fun t x ↦ by
    dsimp [K]; rw [show x - t - x = -t by ring,
      show t ^ 2 - (x - (x - t)) ^ 2 = 0 by ring, hgfKernel0_zero]; ring
  let vt : ℝ → ℝ → ℝ := fun t x ↦
    (1 / 2 : ℝ) * (Real.exp (t / 2) * φ (x + t) + Real.exp (-t / 2) * φ (x - t)) +
      ∫ y in (x - t)..(x + t), φ y * Kt t x y
  let vx : ℝ → ℝ → ℝ := fun t x ↦
    (1 / 2 : ℝ) * (Real.exp (t / 2) * φ (x + t) - Real.exp (-t / 2) * φ (x - t)) +
      ∫ y in (x - t)..(x + t), φ y * Kx t x y
  have hvt : ∀ t x, HasDerivAt (fun s ↦ wavePerturbedSol φ s x) (vt t x) t := fun t x ↦ by
    rw [show (fun s ↦ wavePerturbedSol φ s x) = fun s ↦ ∫ y in (x - s)..(x + s), φ y * K s x y
      from funext fun s ↦ hsol_eq s x]
    refine (hasDerivAt_moving_integral_fst hφ_cont hK_cd.continuous hKt_cd.continuous hdKt t
      x).congr_deriv (by rw [hKp, hKm]; dsimp [vt]; ring)
  have hvx : ∀ t x, HasDerivAt (fun z ↦ wavePerturbedSol φ t z) (vx t x) x := fun t x ↦ by
    rw [show (fun z ↦ wavePerturbedSol φ t z) = fun z ↦ ∫ y in (z - t)..(z + t), φ y * K t z y
      from funext fun z ↦ hsol_eq t z]
    refine (hasDerivAt_moving_integral_snd hφ_cont hK_cd.continuous hKx_cd.continuous hdKx t
      x).congr_deriv (by rw [hKp, hKm]; dsimp [vx]; ring)
  have hbnd_p := (Real.contDiff_exp.comp (contDiff_fst.div_const 2)).mul
    (hφ.comp (contDiff_snd.add contDiff_fst))
  have hbnd_m := (Real.contDiff_exp.comp (contDiff_fst.neg.div_const 2)).mul
    (hφ.comp (contDiff_snd.sub contDiff_fst))
  have hcd : ContDiff ℝ 2 (Function.uncurry (wavePerturbedSol φ)) := contDiff_two_of_partials
    ((contDiff_const.mul (hbnd_p.add hbnd_m)).add
      (contDiff_one_moving_integral_of_smooth hφ hKt_cd))
    ((contDiff_const.mul (hbnd_p.sub hbnd_m)).add
      (contDiff_one_moving_integral_of_smooth hφ hKx_cd))
    hvt hvx
  refine ⟨hcd.contDiffOn, fun x ↦ ⟨by simp [wavePerturbedSol_def],
      ((hvt 0 x).congr_deriv (by simp [vt]; ring)).hasDerivWithinAt (s := Ici 0)⟩, fun t _ x ↦ ?_⟩
  have hvtt_d : HasDerivAt (fun s ↦ vt s x)
      ((1 / 4 : ℝ) * (Real.exp (t / 2) * φ (x + t) - Real.exp (-t / 2) * φ (x - t)) +
        (1 / 2 : ℝ) * (Real.exp (t / 2) * deriv φ (x + t) - Real.exp (-t / 2) * deriv φ (x - t)) -
        (t / 16 : ℝ) * (Real.exp (t / 2) * φ (x + t) + Real.exp (-t / 2) * φ (x - t)) +
        ∫ y in (x - t)..(x + t), φ y * Ktt t x y) t := by
    have he1 : HasDerivAt (fun s ↦ Real.exp (s / 2) * φ (x + s))
        ((1 / 2 : ℝ) * Real.exp (t / 2) * φ (x + t) + Real.exp (t / 2) * deriv φ (x + t)) t :=
      ((((hasDerivAt_id' t).div_const 2).exp).mul
        ((hφ_diff (x + t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_add x))).congr_deriv
        (by dsimp only [Function.comp_def]; ring)
    have he2 : HasDerivAt (fun s ↦ Real.exp (-s / 2) * φ (x - s))
        (-(1 / 2 : ℝ) * Real.exp (-t / 2) * φ (x - t) - Real.exp (-t / 2) * deriv φ (x - t)) t :=
      ((((hasDerivAt_id' t).neg.div_const 2).exp).mul
        ((hφ_diff (x - t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub x))).congr_deriv
        (by dsimp only [Pi.neg_apply, Function.comp_def]; ring)
    have hint := hasDerivAt_moving_integral_fst hφ_cont hKt_cd.continuous hKtt_cont hdKtt t x
    rw [show Kt t x (x + t) = -(t / 16) * Real.exp (t / 2) from by
        dsimp [Kt]; rw [show x + t - x = t by ring,
          show t ^ 2 - (x - (x + t)) ^ 2 = 0 by ring, hgfKernel1_zero]; ring,
      show Kt t x (x - t) = -(t / 16) * Real.exp (-t / 2) from by
        dsimp [Kt]; rw [show x - t - x = -t by ring,
          show t ^ 2 - (x - (x - t)) ^ 2 = 0 by ring, hgfKernel1_zero]; ring] at hint
    exact (((he1.fun_add he2).const_mul (1 / 2 : ℝ)).fun_add hint).congr_deriv (by ring)
  have hvxx_d : HasDerivAt (fun z ↦ vx t z)
      ((1 / 2 : ℝ) * (Real.exp (t / 2) * deriv φ (x + t) - Real.exp (-t / 2) * deriv φ (x - t)) -
        Real.exp (t / 2) * (1 / 4 + t / 16) * φ (x + t) -
        Real.exp (-t / 2) * (-1 / 4 + t / 16) * φ (x - t) +
        ∫ y in (x - t)..(x + t), φ y * Kxx t x y) x := by
    have he1 : HasDerivAt (fun z ↦ Real.exp (t / 2) * φ (z + t))
        (Real.exp (t / 2) * deriv φ (x + t)) x := (((hφ_diff (x + t)).hasDerivAt.comp x
      ((hasDerivAt_id' x).add_const t)).const_mul (Real.exp (t / 2))).congr_deriv (by ring)
    have he2 : HasDerivAt (fun z ↦ Real.exp (-t / 2) * φ (z - t))
        (Real.exp (-t / 2) * deriv φ (x - t)) x := (((hφ_diff (x - t)).hasDerivAt.comp x
      ((hasDerivAt_id' x).sub_const t)).const_mul (Real.exp (-t / 2))).congr_deriv (by ring)
    have hint := hasDerivAt_moving_integral_snd hφ_cont hKx_cd.continuous hKxx_cont hdKxx t x
    rw [show Kx t x (x + t) = -Real.exp (t / 2) * (1 / 4 + t / 16) from by
        dsimp [Kx]; rw [show x + t - x = t by ring,
          show t ^ 2 - (x - (x + t)) ^ 2 = 0 by ring, hgfKernel0_zero, hgfKernel1_zero]; ring,
      show Kx t x (x - t) = Real.exp (-t / 2) * (-1 / 4 + t / 16) from by
        dsimp [Kx]; rw [show x - t - x = -t by ring,
          show t ^ 2 - (x - (x - t)) ^ 2 = 0 by ring, hgfKernel0_zero, hgfKernel1_zero]
        ring] at hint
    exact (((he1.fun_sub he2).const_mul (1 / 2 : ℝ)).fun_add hint).congr_deriv (by ring)
  rw [show deriv (fun r ↦ wavePerturbedSol φ r x) = fun r ↦ vt r x from
      funext fun r ↦ (hvt r x).deriv,
    show deriv (fun z ↦ wavePerturbedSol φ t z) = fun z ↦ vx t z from
      funext fun z ↦ (hvx t z).deriv, hvtt_d.deriv, hvxx_d.deriv]
  have hint_eq : ∫ y in (x - t)..(x + t), φ y * Ktt t x y =
      (∫ y in (x - t)..(x + t), φ y * Kxx t x y) +
        ∫ y in (x - t)..(x + t), φ y * Kx t x y := by
    have h1 : IntervalIntegrable (fun y ↦ φ y * Kxx t x y) volume (x - t) (x + t) :=
      (hφ_cont.mul (hKxx_cont.comp ((continuous_const.prodMk continuous_const).prodMk
        continuous_id))).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun y ↦ φ y * Kx t x y) volume (x - t) (x + t) :=
      (hφ_cont.mul (hKx_cd.continuous.comp ((continuous_const.prodMk continuous_const).prodMk
        continuous_id))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hpt : Ktt t x y = Kxx t x y + Kx t x y := by
      dsimp [Ktt, Kxx, Kx]
      linear_combination (Real.exp ((y - x) / 2) / 8) * hgfKernel_ode (t ^ 2 - (x - y) ^ 2)
    rw [hpt]; ring
  rw [hint_eq]; dsimp [vx]; ring

/-- Uniqueness for classical solutions to `\eqref{wave +}` via transformation
`w(t, x) = e^{x/2} v(t, x)` (`w_{tt} = w_{xx} - (1/4) w`) and characteristic-cone energy. -/
theorem isClassicalWavePerturbedSol_unique {φ : ℝ → ℝ} {v₁ v₂ : ℝ → ℝ → ℝ}
    (h₁ : IsClassicalWavePerturbedSol φ v₁) (h₂ : IsClassicalWavePerturbedSol φ v₂) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, v₁ t x = v₂ t x := by
  let v : ℝ → ℝ → ℝ := fun t x ↦ v₁ t x - v₂ t x
  have hv_cd : ContDiffOn ℝ 2 (Function.uncurry v) (Ici 0 ×ˢ univ) := h₁.1.sub h₂.1
  have hv0 : ∀ x : ℝ, v 0 x = 0 := fun x ↦ by simp [v, (h₁.2.1 x).1, (h₂.2.1 x).1]
  have hv_pde : ∀ t : ℝ, 0 < t → ∀ x : ℝ, deriv (fun s ↦ deriv (fun r ↦ v r x) s) t =
      deriv (fun y ↦ deriv (fun z ↦ v t z) y) x + deriv (fun z ↦ v t z) x := by
    intro t ht x; obtain ⟨ht2, hx2, hx1⟩ := second_deriv_sub_of_contDiffOn h₁.1 h₂.1 ht x
    rw [ht2, hx2, hx1, h₁.2.2 t ht x, h₂.2.2 t ht x]; ring
  let w : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (x / 2) * v t x
  have hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) (Ici 0 ×ˢ univ) :=
    (((Real.contDiff_exp.comp (contDiff_snd.div_const 2)).contDiffOn).mul hv_cd).congr
      fun _ _ ↦ rfl
  have hw_pde : ∀ t : ℝ, 0 < t → ∀ x : ℝ, deriv (fun s ↦ deriv (fun r ↦ w r x) s) t =
      deriv (fun y ↦ deriv (fun z ↦ w t z) y) x - (1 / 4 : ℝ) * w t x := by
    intro t ht x
    have hwt2 : deriv (fun s ↦ deriv (fun r ↦ w r x) s) t =
        Real.exp (x / 2) * deriv (fun s ↦ deriv (fun r ↦ v r x) s) t := by
      rw [show deriv (fun r ↦ w r x) = fun r ↦ Real.exp (x / 2) * deriv (fun s ↦ v s x) r from
        funext fun r ↦ deriv_const_mul_field (Real.exp (x / 2))]
      exact deriv_const_mul_field (Real.exp (x / 2))
    have hvx_cd : ∀ z : ℝ, ContDiffAt ℝ 2 (fun y ↦ v t y) z := fun z ↦
      (hv_cd.contDiffAt (mem_of_superset
        ((isOpen_Ioi.prod isOpen_univ).mem_nhds (x := (t, z)) ⟨ht, mem_univ z⟩)
        (prod_mono Ioi_subset_Ici_self Subset.rfl))).comp z
        (contDiffAt_const.prodMk contDiffAt_id)
    have hwx_eq : deriv (fun z ↦ w t z) =
        fun z ↦ Real.exp (z / 2) * ((1 / 2 : ℝ) * v t z + deriv (fun y ↦ v t y) z) := funext
      fun z ↦ ((((hasDerivAt_id' z).div_const 2).exp).mul
        ((hvx_cd z).differentiableAt (by norm_num)).hasDerivAt).congr_deriv (by ring) |>.deriv
    have hwx2 : HasDerivAt (fun z ↦ Real.exp (z / 2) *
        ((1 / 2 : ℝ) * v t z + deriv (fun y ↦ v t y) z))
        (Real.exp (x / 2) * ((1 / 4 : ℝ) * v t x + deriv (fun y ↦ v t y) x +
          deriv (fun y ↦ deriv (fun z ↦ v t z) y) x)) x :=
      (((hasDerivAt_id' x).div_const 2).exp.mul
        ((((hvx_cd x).differentiableAt (by norm_num)).hasDerivAt.const_mul (1 / 2 : ℝ)).fun_add
          (((hvx_cd x).derivWithin (m := 1) le_rfl).differentiableAt
            one_ne_zero).hasDerivAt)).congr_deriv (by ring)
    rw [hwt2, hwx_eq, hwx2.deriv, hv_pde t ht x]; dsimp [w]; ring
  have hw_zero := kleinGordon_unique hw_cd (fun x ↦ by simp [w, hv0 x]) (fun x ↦ by
    simpa [w] using (((h₁.2.1 x).2.fun_sub (h₂.2.1 x).2).congr_deriv
      (sub_self (φ x))).const_mul (Real.exp (x / 2))) hw_pde
  exact fun t ht x ↦
    sub_eq_zero.mp ((mul_eq_zero.mp (hw_zero t ht x)).resolve_left (Real.exp_pos (x / 2)).ne')

/-- Full-line Bochner integral representation for `\eqref{wave +}`. -/
theorem wavePerturbedSol_eq_integral (φ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    wavePerturbedSol φ t x = ∫ y, φ y * wavePerturbedKernel t x y := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [wavePerturbedSol_apply, wavePerturbedKernel_apply]
  · rw [wavePerturbedSol_apply, intervalIntegral_eq_integral_indicator (by linarith)]
    congr 1; ext y
    by_cases hy : y ∈ Icc (x - t) (x + t) <;>
      simp [wavePerturbedKernel_apply, ht_pos.not_ge, hy]

/-- Exact `L^2(ℝ)` norm squared of `wavePerturbedKernel t x` for `t > 0`. -/
theorem wavePerturbedKernel_l2_norm_sq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ y, wavePerturbedKernel t x y ^ 2 =
      (1 / 4 : ℝ) * ∫ y in (x - t)..(x + t),
        Real.exp (y - x) *
          Real.besselJ 0 ((1 / 2 : ℝ) * Real.sqrt (t ^ 2 - (x - y) ^ 2)) ^ 2 := by
  have hk_sq : (fun y ↦ wavePerturbedKernel t x y ^ 2) =
      Set.indicator (Icc (x - t) (x + t)) (fun y ↦ (1 / 4 : ℝ) * Real.exp (y - x) *
        Real.besselJ 0 ((1 / 2 : ℝ) * Real.sqrt (t ^ 2 - (x - y) ^ 2)) ^ 2) := by
    ext y
    rw [wavePerturbedKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht))]
    by_cases hy : y ∈ Icc (x - t) (x + t)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      have hexp : Real.exp ((y - x) / 2) ^ 2 = Real.exp (y - x) := by
        rw [sq, ← Real.exp_add]; ring_nf
      rw [mul_pow, mul_pow, hexp]; ring
    · simp [hy]
  rw [hk_sq, ← intervalIntegral_eq_integral_indicator (by linarith),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun y _ ↦ by ring

end Papers.arxiv_2509_11753

end
