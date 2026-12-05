module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21227.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Characteristic Fubini Identities and Integral Helpers

Interval-integrability, exponential Lipschitz, and characteristic Fubini identities over triangles
and rectangles for the rigid rod wave equation, formalized from Simão Correia, José Natário, and
Jorge Drumond Silva, *"Elastic rigid rod in an expanding universe"*, `arXiv:2507.21227v1`.

## Main declarations

- `Papers.«arxiv-2507.21227».tri_char_fubini`,
  `Papers.«arxiv-2507.21227».leftward_char_fubini`: general Fubini theorem on measurable
  characteristic subdomains and leftward-characteristic decomposition on `[τ₁, τ₂] × [0, 1]`.
- `Papers.«arxiv-2507.21227».rect_leftward_char_fubini`,
  `Papers.«arxiv-2507.21227».rect_rightward_char_fubini`,
  `Papers.«arxiv-2507.21227».rect_potential_sub_eq_of_char`: rectangle characteristic Fubini
  identities and Green-type boundary cancellation on `[τ₀, τ] × [a, b]`.
- `Papers.«arxiv-2507.21227».ii_Icc`, `ii_rod`, `ii_sub`, `ii_rod_sub`, `ii_slice`,
  `cont_rodIntegral`, `abs_exp_sub_exp_le`, `half_sq_eq_integral_mul`,
  `strip_integral_partialTauOn_eq_Ici`, `timeMonotone_integral_nonneg`: shared integral and
  regularity helpers.

## Source correspondence

- `Expanding_rod.tex`, Section 3 (`\label{section3}`) and Appendix B (`\label{appendixB}`):
  characteristic integration by Fubini's theorem along `λ ± τ = const`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval Topology

/-! ### 1. Interval Integrability, Continuity, and Elementary Bounds -/

/-- A function continuous on `[a, b]` with `a ≤ b` is interval integrable on `a..b`. -/
theorem ii_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable g volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab hg

/-- A function continuous on `rodInterval = [0, 1]` is interval integrable on `0..1`. -/
theorem ii_rod {g : ℝ → ℝ} (hg : ContinuousOn g rodInterval) :
    IntervalIntegrable g volume 0 1 :=
  ii_Icc zero_le_one (by rwa [← rodInterval_def])

/-- Restriction of interval integrability from `[c, d]` to a subinterval `[a, b]`. -/
theorem ii_sub {g : ℝ → ℝ} {a b c d : ℝ} (h : IntervalIntegrable g volume c d)
    (hab : a ≤ b) (hcd : c ≤ d) (hsub : Set.Icc a b ⊆ Set.Icc c d) :
    IntervalIntegrable g volume a b :=
  h.mono_set (by rw [Set.uIcc_of_le hcd, Set.uIcc_of_le hab]; exact hsub)

/-- Restriction of interval integrability on `[0, 1]` to a subinterval `[a, b] ⊆ [0, 1]`. -/
theorem ii_rod_sub {g : ℝ → ℝ} {a b : ℝ} (h : IntervalIntegrable g volume 0 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable g volume a b :=
  ii_sub h hab zero_le_one (Set.Icc_subset_Icc ha hb)

/-- Spatial slice `y ↦ φ (τ, y)` of a function continuous on `J ×ˢ rodInterval` is integrable. -/
theorem ii_slice {J : Set ℝ} {φ : ℝ × ℝ → ℝ} (hφ : ContinuousOn φ (J ×ˢ rodInterval))
    {τ : ℝ} (hτ : τ ∈ J) : IntervalIntegrable (fun y ↦ φ (τ, y)) volume 0 1 :=
  ii_rod (hφ.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨hτ, hy⟩)

/-- Continuity of parameter-dependent rod integrals `τ ↦ ∫ y in 0..1, φ (τ, y)` on `J`. -/
theorem cont_rodIntegral {J : Set ℝ} {φ : ℝ × ℝ → ℝ}
    (hφ : ContinuousOn φ (J ×ˢ rodInterval)) :
    ContinuousOn (fun τ ↦ ∫ y in (0 : ℝ)..1, φ (τ, y)) J := by
  rw [Metric.continuousOn_iff]; intro τ₀ hτ₀ ε hε
  have hpt : ∀ y : ℝ, ∃ δ > 0, y ∈ rodInterval → ∀ τ ∈ J, |τ - τ₀| < δ →
      ∀ z ∈ rodInterval, |z - y| < δ → |φ (τ, z) - φ (τ₀, y)| < ε / 4 := fun y ↦ by
    by_cases hy : y ∈ rodInterval
    · obtain ⟨δ, hδ, hb⟩ :=
        Metric.continuousWithinAt_iff.mp (hφ (τ₀, y) ⟨hτ₀, hy⟩) (ε / 4) (by linarith)
      exact ⟨δ, hδ, fun _ τ hτ hτd z hz hzd ↦ hb (x := (τ, z)) ⟨hτ, hz⟩
        (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hτd (by simpa using hzd))⟩
    · exact ⟨1, zero_lt_one, fun hy' ↦ False.elim (hy hy')⟩
  choose δ hδpos hδb using hpt
  rcases isCompact_rodInterval.elim_nhds_subcover (fun y ↦ Metric.ball y (δ y))
      (fun y _ ↦ Metric.ball_mem_nhds y (hδpos y)) with ⟨S, hSsub, hScov⟩
  obtain ⟨y₀, hy₀S, _⟩ := Set.mem_iUnion₂.mp (hScov zero_mem_rodInterval)
  have hSne : S.Nonempty := ⟨y₀, hy₀S⟩
  refine ⟨S.inf' hSne δ, (Finset.lt_inf'_iff hSne).mpr fun y _ ↦ hδpos y, fun τ hτ hτd ↦ ?_⟩
  have hpt2 : ∀ z ∈ rodInterval, |φ (τ, z) - φ (τ₀, z)| ≤ ε / 2 := fun z hz ↦ by
    rcases Set.mem_iUnion₂.mp (hScov hz) with ⟨y, hyS, hzy⟩
    have h1 := hδb y (hSsub y hyS) τ hτ (lt_of_lt_of_le hτd (Finset.inf'_le δ hyS))
      z hz (Metric.mem_ball.mp hzy)
    have h2 := hδb y (hSsub y hyS) τ₀ hτ₀ (by simp [hδpos y]) z hz (Metric.mem_ball.mp hzy)
    have htri := abs_sub_le (φ (τ, z)) (φ (τ₀, y)) (φ (τ₀, z))
    rw [abs_sub_comm (φ (τ₀, y)) (φ (τ₀, z))] at htri; linarith
  have hiτ := ii_slice hφ hτ; have hi0 := ii_slice hφ hτ₀
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hiτ hi0]
  have hle := intervalIntegral.integral_mono_on zero_le_one (hiτ.sub hi0).abs
    intervalIntegrable_const fun z hz ↦ hpt2 z (by rwa [rodInterval_def])
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hle
  exact ((intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans hle).trans_lt
    (half_lt_self hε)

/-- Exponential Lipschitz bound `|exp a - exp b| ≤ exp C * |a - b|` for `a, b ≤ C`. -/
theorem abs_exp_sub_exp_le {a b C : ℝ} (ha : a ≤ C) (hb : b ≤ C) :
    |Real.exp a - Real.exp b| ≤ Real.exp C * |a - b| := by
  have hle : ∀ x y : ℝ, y ≤ x → x ≤ C → Real.exp x - Real.exp y ≤ Real.exp C * (x - y) :=
    fun x y hyx hxC ↦ by
      have h1 : 1 + (y - x) ≤ Real.exp (y - x) := by linarith [Real.add_one_le_exp (y - x)]
      calc Real.exp x - Real.exp y = Real.exp x * (1 - Real.exp (y - x)) := by
            rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
        _ ≤ Real.exp x * (x - y) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos x).le
        _ ≤ Real.exp C * (x - y) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxC) (sub_nonneg.mpr hyx)
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact hle a b h ha
  · rw [abs_sub_comm (Real.exp a), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact hle b a h hb

/-- Fundamental theorem of calculus for `(1 / 2) * f ^ 2` when `f` is an integral of `g`. -/
theorem half_sq_eq_integral_mul {f g : ℝ → ℝ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (hf : ContinuousOn f (Set.Icc s₁ s₂)) (hg : ContinuousOn g (Set.Icc s₁ s₂))
    (hftc : ∀ r ∈ Set.Icc s₁ s₂, f r = f s₁ + ∫ s in s₁..r, g s) :
    1 / 2 * f s₂ ^ 2 - 1 / 2 * f s₁ ^ 2 = ∫ s in s₁..s₂, f s * g s := by
  have hg_int := ii_Icc hs hg
  have hsq_deriv : ∀ r ∈ Set.Ioo s₁ s₂, HasDerivAt (fun x ↦ 1 / 2 * f x ^ 2) (f r * g r) r := by
    intro r hr; have hIcc := Icc_mem_nhds hr.1 hr.2
    have hf_d : HasDerivAt f (g r) r :=
      ((intervalIntegral.integral_hasDerivAt_right
        (ii_sub hg_int hr.1.le hs (Set.Icc_subset_Icc_right hr.2.le))
        ((hg.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
        ((hg r (Set.Ioo_subset_Icc_self hr)).continuousAt hIcc)).const_add
          (f s₁)).congr_of_eventuallyEq
          (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Icc s₁ s₂, hIcc, hftc⟩)
    convert (hf_d.pow 2).const_mul (1 / 2 : ℝ) using 1; ring
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    (continuousOn_const.mul (hf.pow 2)) hsq_deriv (ii_Icc hs (hf.mul hg))).symm

/-- Agreement of `∫ τ₁..τ₂ ∫ 0..1 ∂_τ K * exp(-2u)` on `stripDomain T` and `[0, ∞) × [0, 1]`. -/
theorem strip_integral_partialTauOn_eq_Ici {K : ℝ × ℝ → ℝ} (u : ℝ × ℝ → ℝ) {T : ℝ≥0∞}
    (hT : 0 < T) (hK : ContDiffOn ℝ 1 K nonnegHalfPlaneStrip) {τ₁ τ₂ : ℝ} (h0 : 0 ≤ τ₁)
    (hτ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ∈ timeInterval T) :
    ContDiffOn ℝ 1 K (stripDomain T) ∧
      (∫ s in τ₁..τ₂, ∫ y in (0 : ℝ)..1,
          partialTauOn (timeInterval T) K (s, y) * Real.exp (-2 * u (s, y))) =
        ∫ s in τ₁..τ₂, ∫ y in (0 : ℝ)..1,
          partialTauOn (Set.Ici 0) K (s, y) * Real.exp (-2 * u (s, y)) := by
  have hsub : timeInterval T ⊆ Set.Ici 0 := fun _ hs ↦ (mem_timeInterval_iff.mp hs).1
  have hK_strip : ContDiffOn ℝ 1 K (stripDomain T) := by
    refine hK.mono ?_; rw [stripDomain_def, nonnegHalfPlaneStrip_def]
    exact Set.prod_mono hsub Subset.rfl
  refine ⟨hK_strip, intervalIntegral.integral_congr fun s hs ↦
    intervalIntegral.integral_congr fun y hy ↦ ?_⟩
  rw [Set.uIcc_of_le hτ] at hs; rw [Set.uIcc_of_le zero_le_one] at hy
  have hK_nhp : ContDiffOn ℝ 1 K (Set.Ici 0 ×ˢ rodInterval) := by rwa [← nonnegHalfPlaneStrip_def]
  rw [partialTauOn_mono (uniqueDiffOn_timeInterval hT) (uniqueDiffOn_Ici 0) hsub hK_nhp
    ⟨Icc_subset_timeInterval hτ₂ ⟨h0.trans hs.1, hs.2⟩, by rwa [rodInterval_def]⟩]

/-- Nonnegativity of `∫ τ₁..τ₂ ∫ 0..1 ∂_τ K * exp(-2u)` when `∂_τ K ≥ 0` on `[0, ∞) × [0, 1]`. -/
theorem timeMonotone_integral_nonneg {K : ℝ × ℝ → ℝ} (u : ℝ × ℝ → ℝ)
    (hK : ∀ p ∈ nonnegHalfPlaneStrip, 0 ≤ partialTauOn (Set.Ici 0) K p)
    {τ₁ τ₂ : ℝ} (h0 : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) :
    0 ≤ ∫ s in τ₁..τ₂, ∫ y in (0 : ℝ)..1,
      partialTauOn (Set.Ici 0) K (s, y) * Real.exp (-2 * u (s, y)) :=
  intervalIntegral.integral_nonneg hτ fun s hs ↦
    intervalIntegral.integral_nonneg zero_le_one fun y hy ↦ mul_nonneg (hK (s, y) (by
      rw [mem_nonnegHalfPlaneStrip_iff, mem_rodInterval_iff]; exact ⟨h0.trans hs.1, hy⟩))
      (Real.exp_pos _).le

/-! ### 2. Triangular and Leftward-Characteristic Fubini Identities -/

/-- General Fubini identity for a continuous function restricted to a compact measurable subset `K`
intersected with a measurable set `S` inside `[a, b] × [τ₁, τ₂]`. -/
theorem tri_char_fubini {a b τ₁ τ₂ : ℝ} (hab : a ≤ b) (hτ : τ₁ ≤ τ₂)
    {φ : ℝ × ℝ → ℝ} {K S : Set (ℝ × ℝ)} (hKc : IsCompact K) (hKm : MeasurableSet K)
    (hSm : MeasurableSet S) (hφ : ContinuousOn φ K) {outer inner : ℝ → ℝ}
    (houter : ∀ y ∈ Set.Ioc a b, outer y = ∫ s in τ₁..τ₂, (S.indicator (K.indicator φ)) (y, s))
    (hinner : ∀ s ∈ Set.Ioc τ₁ τ₂,
      (∫ y in a..b, (S.indicator (K.indicator φ)) (y, s)) = inner s) :
    (∫ y in a..b, outer y) = (∫ s in τ₁..τ₂, inner s) ∧
      IntervalIntegrable outer volume a b ∧ IntervalIntegrable inner volume τ₁ τ₂ := by
  let H := S.indicator (K.indicator φ)
  have hH_int : IntegrableOn H (Set.Ioc a b ×ˢ Set.Ioc τ₁ τ₂) :=
    ((hφ.integrableOn_compact hKc).integrable_indicator hKm).indicator hSm |>.integrableOn
  have hH_prod : Integrable H
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc τ₁ τ₂))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have h1 : (∫ y in a..b, outer y) = ∫ y in a..b, ∫ s in τ₁..τ₂, H (y, s) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc houter
  have h2 : (∫ y in a..b, ∫ s in τ₁..τ₂, H (y, s)) = ∫ s in τ₁..τ₂, ∫ y in a..b, H (y, s) :=
    intervalIntegral_intervalIntegral_swap (F := fun y s ↦ H (y, s))
      (by rw [Set.uIoc_of_le hab, Set.uIoc_of_le hτ]; exact hH_int)
  have h3 : (∫ s in τ₁..τ₂, ∫ y in a..b, H (y, s)) = ∫ s in τ₁..τ₂, inner s := by
    rw [intervalIntegral.integral_of_le hτ, intervalIntegral.integral_of_le hτ]
    exact setIntegral_congr_fun measurableSet_Ioc hinner
  have hintO : IntervalIntegrable outer volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine hH_prod.integral_prod_left.congr ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun y hy ↦ ?_))
    change (∫ s in Set.Ioc τ₁ τ₂, H (y, s)) = outer y
    rw [← intervalIntegral.integral_of_le hτ]; exact (houter y hy).symm
  have hintI : IntervalIntegrable inner volume τ₁ τ₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ]
    refine hH_prod.integral_prod_right.congr ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun s hs ↦ ?_))
    change (∫ y in Set.Ioc a b, H (y, s)) = inner s
    rw [← intervalIntegral.integral_of_le hab]; exact hinner s hs
  exact ⟨h1.trans (h2.trans h3), hintO, hintI⟩

/-- Leftward-characteristic Fubini decomposition on `[τ₁, τ₂] × [0, 1]` when `τ₂ - τ₁ ≤ 1`. -/
theorem leftward_char_fubini {f : ℝ × ℝ → ℝ} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    (hstep : τ₂ - τ₁ ≤ 1) (hf : ContinuousOn f (Set.Icc τ₁ τ₂ ×ˢ rodInterval)) :
    (∫ y in (0 : ℝ)..(1 - (τ₂ - τ₁)), ∫ s in τ₁..τ₂, f (s, y + τ₂ - s)) +
        (∫ y in (1 - (τ₂ - τ₁))..1, ∫ s in (τ₂ - (1 - y))..τ₂, f (s, y + τ₂ - s)) +
        (∫ z in (0 : ℝ)..(τ₂ - τ₁), ∫ s in τ₁..(τ₁ + z), f (s, z + τ₁ - s)) =
      ∫ s in τ₁..τ₂, ∫ x in (0 : ℝ)..1, f (s, x) := by
  let h : ℝ := τ₂ - τ₁
  have hh0 : 0 ≤ h := sub_nonneg.mpr hτ
  have h1h0 : 0 ≤ 1 - h := sub_nonneg.mpr hstep
  have h1h1 : 1 - h ≤ 1 := sub_le_self 1 hh0
  let φ₁ : ℝ × ℝ → ℝ := fun p ↦ f (p.2, p.1 + τ₂ - p.2)
  let S₁ : Set (ℝ × ℝ) := {p | τ₂ - (1 - p.1) < p.2}
  let K₁ : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc τ₁ τ₂ ∩ {p | τ₂ - (1 - p.1) ≤ p.2}
  have hS₁_cl : IsClosed {p : ℝ × ℝ | τ₂ - (1 - p.1) ≤ p.2} :=
    isClosed_le (continuous_const.sub (continuous_const.sub continuous_fst)) continuous_snd
  have hS₁_m : MeasurableSet S₁ := measurableSet_lt
    (continuous_const.sub (continuous_const.sub continuous_fst)).measurable
    continuous_snd.measurable
  have hφ₁ : ContinuousOn φ₁ K₁ := hf.comp
    (continuousOn_snd.prodMk ((continuousOn_fst.add continuousOn_const).sub continuousOn_snd))
    fun ⟨y, s⟩ ⟨⟨hy, hs⟩, hle⟩ ↦ ⟨hs, mem_rodInterval_iff.mpr
      ⟨by change 0 ≤ y + τ₂ - s; linarith [hy.1, hs.2],
       by change τ₂ - (1 - y) ≤ s at hle; change y + τ₂ - s ≤ 1; linarith⟩⟩
  let out₁ : ℝ → ℝ := fun y ↦ ∫ s in (max τ₁ (τ₂ - (1 - y)))..τ₂, f (s, y + τ₂ - s)
  obtain ⟨hp1, hintO1, hint1⟩ := tri_char_fubini zero_le_one hτ
    ((isCompact_Icc.prod isCompact_Icc).inter_right hS₁_cl)
    ((isClosed_Icc.prod isClosed_Icc).inter hS₁_cl).measurableSet hS₁_m hφ₁
    (outer := out₁) (inner := fun s ↦ ∫ x in (τ₂ - s)..1, f (s, x))
    (fun y hy ↦ by
      have hmax_le : max τ₁ (τ₂ - (1 - y)) ≤ τ₂ := max_le hτ (by linarith [hy.2])
      dsimp only [out₁]
      rw [intervalIntegral.integral_of_le hmax_le, intervalIntegral.integral_of_le hτ,
        ← Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_left (b := τ₂) (le_max_left _ _)),
        ← setIntegral_indicator measurableSet_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      by_cases hm : τ₂ - (1 - y) < s
      · rw [Set.indicator_of_mem (⟨max_lt hs.1 hm, hs.2⟩ :
            s ∈ Set.Ioc (max τ₁ (τ₂ - (1 - y))) τ₂),
          Set.indicator_of_mem (show (y, s) ∈ S₁ from hm), Set.indicator_of_mem
          (show (y, s) ∈ K₁ from ⟨⟨⟨hy.1.le, hy.2⟩, ⟨hs.1.le, hs.2⟩⟩, hm.le⟩)]
      · rw [Set.indicator_of_notMem
            (fun (h' : s ∈ Set.Ioc (max τ₁ (τ₂ - (1 - y))) τ₂) ↦
              hm (lt_of_le_of_lt (le_max_right _ _) h'.1)),
          Set.indicator_of_notMem (show (y, s) ∉ S₁ from hm)])
    (fun s hs ↦ by
      have hlo : 0 ≤ s + 1 - τ₂ := by dsimp only [h] at *; linarith [hs.1, hstep]
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hcongr : (∫ y in Set.Ioc 0 1, (S₁.indicator (K₁.indicator φ₁)) (y, s)) =
          ∫ y in Set.Ioc 0 1, (Set.Ioc 0 (s + 1 - τ₂)).indicator
            (fun y ↦ f (s, y + (τ₂ - s))) y := by
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [ae_iff.mpr (by simp : volume {y | ¬(y ≠ s + 1 - τ₂)} = 0)] with y hne hy
        by_cases hlt : y < s + 1 - τ₂
        · have hm : τ₂ - (1 - y) < s := by linarith
          rw [Set.indicator_of_mem (show (y, s) ∈ S₁ from hm), Set.indicator_of_mem
            (show (y, s) ∈ K₁ from ⟨⟨⟨hy.1.le, hy.2⟩, ⟨hs.1.le, hs.2⟩⟩, hm.le⟩),
            Set.indicator_of_mem (show y ∈ Set.Ioc 0 (s + 1 - τ₂) from ⟨hy.1, hlt.le⟩)]
          dsimp only [φ₁]; ring_nf
        · rw [Set.indicator_of_notMem (show (y, s) ∉ S₁ from fun h' ↦
              hlt (lt_of_lt_of_le (by change τ₂ - (1 - y) < s at h'; linarith) le_rfl)),
            Set.indicator_of_notMem (show y ∉ Set.Ioc 0 (s + 1 - τ₂) from
              fun ⟨_, hle⟩ ↦ hlt (lt_of_le_of_ne hle hne))]
      rw [hcongr, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc le_rfl (by linarith [hs.2])),
        ← intervalIntegral.integral_of_le hlo,
        intervalIntegral.integral_comp_add_right (fun x ↦ f (s, x)) (τ₂ - s)]
      simp only [zero_add]; ring_nf)
  have hout1 : (∫ y in (0 : ℝ)..(1 - h), out₁ y) =
      ∫ y in (0 : ℝ)..(1 - h), ∫ s in τ₁..τ₂, f (s, y + τ₂ - s) :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le h1h0] at hy
      dsimp only [out₁]; rw [max_eq_left (by dsimp only [h] at *; linarith [hy.2])]
  have hout2 : (∫ y in (1 - h)..1, out₁ y) =
      ∫ y in (1 - h)..1, ∫ s in (τ₂ - (1 - y))..τ₂, f (s, y + τ₂ - s) :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le h1h1] at hy
      dsimp only [out₁]; rw [max_eq_right (by dsimp only [h] at *; linarith [hy.1])]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (ii_sub hintO1 h1h0 zero_le_one (Set.Icc_subset_Icc_right h1h1))
    (ii_sub hintO1 h1h1 zero_le_one (Set.Icc_subset_Icc_left h1h0))
  let φ₃ : ℝ × ℝ → ℝ := fun p ↦ f (p.2, p.1 + τ₁ - p.2)
  let S₃ : Set (ℝ × ℝ) := {p | p.2 ≤ τ₁ + p.1}
  let K₃ : Set (ℝ × ℝ) := Set.Icc 0 h ×ˢ Set.Icc τ₁ τ₂ ∩ S₃
  have hS₃_cl : IsClosed S₃ := isClosed_le continuous_snd (continuous_const.add continuous_fst)
  have hφ₃ : ContinuousOn φ₃ K₃ := hf.comp
    (continuousOn_snd.prodMk ((continuousOn_fst.add continuousOn_const).sub continuousOn_snd))
    fun ⟨z, s⟩ ⟨⟨hz, hs⟩, hle⟩ ↦ ⟨hs, mem_rodInterval_iff.mpr
      ⟨by change s ≤ τ₁ + z at hle; change 0 ≤ z + τ₁ - s; linarith,
       by change z + τ₁ - s ≤ 1; linarith [hz.2, hs.1]⟩⟩
  obtain ⟨hp3, _, hint3⟩ := tri_char_fubini hh0 hτ
    ((isCompact_Icc.prod isCompact_Icc).inter_right hS₃_cl)
    ((isClosed_Icc.prod isClosed_Icc).inter hS₃_cl).measurableSet hS₃_cl.measurableSet hφ₃
    (outer := fun z ↦ ∫ s in τ₁..(τ₁ + z), f (s, z + τ₁ - s))
    (inner := fun s ↦ ∫ x in (0 : ℝ)..(τ₂ - s), f (s, x))
    (fun z hz ↦ by
      rw [intervalIntegral.integral_of_le (by linarith [hz.1]), intervalIntegral.integral_of_le hτ,
        ← Set.inter_eq_self_of_subset_right (show Set.Ioc τ₁ (τ₁ + z) ⊆ Set.Ioc τ₁ τ₂ from
          Set.Ioc_subset_Ioc le_rfl (by dsimp only [h] at hz; linarith [hz.2])),
        ← setIntegral_indicator measurableSet_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      by_cases hm : s ≤ τ₁ + z
      · rw [Set.indicator_of_mem (⟨hs.1, hm⟩ : s ∈ Set.Ioc τ₁ (τ₁ + z)),
          Set.indicator_of_mem (show (z, s) ∈ S₃ from hm),
          Set.indicator_of_mem (show (z, s) ∈ K₃ from ⟨⟨⟨hz.1.le, hz.2⟩, ⟨hs.1.le, hs.2⟩⟩, hm⟩)]
      · rw [Set.indicator_of_notMem (fun h' ↦ hm h'.2 : s ∉ Set.Ioc τ₁ (τ₁ + z)),
          Set.indicator_of_notMem (show (z, s) ∉ S₃ from hm)])
    (fun s hs ↦ by
      have hlo : s - τ₁ ≤ h := by dsimp only [h] at *; linarith [hs.2]
      rw [intervalIntegral.integral_of_le hh0]
      have hcongr : (∫ z in Set.Ioc 0 h, (S₃.indicator (K₃.indicator φ₃)) (z, s)) =
          ∫ z in Set.Ioc 0 h, (Set.Ioc (s - τ₁) h).indicator
            (fun z ↦ f (s, z + (τ₁ - s))) z := by
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [ae_iff.mpr (by simp : volume {z | ¬(z ≠ s - τ₁)} = 0)] with z hne hz
        by_cases hlt : s - τ₁ < z
        · have hm : s ≤ τ₁ + z := by linarith
          rw [Set.indicator_of_mem (show (z, s) ∈ S₃ from hm), Set.indicator_of_mem
            (show (z, s) ∈ K₃ from ⟨⟨⟨hz.1.le, hz.2⟩, ⟨hs.1.le, hs.2⟩⟩, hm⟩),
            Set.indicator_of_mem (show z ∈ Set.Ioc (s - τ₁) h from ⟨hlt, hz.2⟩)]
          dsimp only [φ₃]; ring_nf
        · rw [Set.indicator_of_notMem (show (z, s) ∉ S₃ from fun hm' ↦ by
              change s ≤ τ₁ + z at hm'; exact hlt (lt_of_le_of_ne (by linarith) hne.symm)),
            Set.indicator_of_notMem (show z ∉ Set.Ioc (s - τ₁) h from fun ⟨h1, _⟩ ↦ hlt h1)]
      rw [hcongr, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_left (by linarith [hs.1])),
        ← intervalIntegral.integral_of_le hlo,
        intervalIntegral.integral_comp_add_right (fun x ↦ f (s, x)) (τ₁ - s)]
      simp only [h]; ring_nf)
  change (∫ y in (0 : ℝ)..(1 - h), ∫ s in τ₁..τ₂, f (s, y + τ₂ - s)) +
      (∫ y in (1 - h)..1, ∫ s in (τ₂ - (1 - y))..τ₂, f (s, y + τ₂ - s)) +
      (∫ z in (0 : ℝ)..h, ∫ s in τ₁..(τ₁ + z), f (s, z + τ₁ - s)) =
    ∫ s in τ₁..τ₂, ∫ x in (0 : ℝ)..1, f (s, x)
  rw [← hout1, ← hout2, hsplit, hp1, hp3, ← intervalIntegral.integral_add hint1 hint3]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hτ] at hs
  have hf_s : IntervalIntegrable (fun x ↦ f (s, x)) volume 0 1 :=
    ii_rod (hf.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hs, hx⟩)
  have h0a : 0 ≤ τ₂ - s := sub_nonneg.mpr hs.2
  have ha1 : τ₂ - s ≤ 1 := by linarith [hs.1, hstep]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (ii_rod_sub hf_s le_rfl h0a ha1) (ii_rod_sub hf_s h0a ha1 le_rfl)]

/-! ### 3. Rectangle Characteristic Fubini Identities -/

/-- Rectangle characteristic Fubini identity for a continuous field `v` satisfying the leftward
characteristic integral relation `v(s₂, ξ - s₂) - v(s₁, ξ - s₁) = -∫ s₁..s₂ F(s, ξ - s)` on
`[τ₀, τ] × [a, b]`. -/
theorem rect_leftward_char_fubini {F v : ℝ × ℝ → ℝ} {τ₀ τ a b : ℝ}
    (hτ : τ₀ ≤ τ) (hab : a ≤ b)
    (hF : ContinuousOn F (Set.Icc τ₀ τ ×ˢ Set.Icc a b))
    (hv : ContinuousOn v (Set.Icc τ₀ τ ×ˢ Set.Icc a b))
    (hwave : ∀ ⦃s₁ s₂ ξ : ℝ⦄, s₁ ≤ s₂ → s₁ ∈ Set.Icc τ₀ τ → s₂ ∈ Set.Icc τ₀ τ →
      ξ - s₁ ∈ Set.Icc a b → ξ - s₂ ∈ Set.Icc a b →
      v (s₂, ξ - s₂) - v (s₁, ξ - s₁) = -∫ s in s₁..s₂, F (s, ξ - s)) :
    (∫ y in a..b, v (τ, y)) + (∫ s in τ₀..τ, v (s, a)) -
        (∫ y in a..b, v (τ₀, y)) - (∫ s in τ₀..τ, v (s, b)) =
      -∫ s in τ₀..τ, ∫ y in a..b, F (s, y) := by
  have hξ_le : a + τ₀ ≤ b + τ := add_le_add hab hτ
  let φ : ℝ × ℝ → ℝ := fun p ↦ F (p.2, p.1 - p.2)
  let K : Set (ℝ × ℝ) :=
    Set.Icc (a + τ₀) (b + τ) ×ˢ Set.Icc τ₀ τ ∩ {p | a + p.2 ≤ p.1 ∧ p.1 ≤ b + p.2}
  have hK2_cl : IsClosed {p : ℝ × ℝ | a + p.2 ≤ p.1 ∧ p.1 ≤ b + p.2} :=
    (isClosed_le (continuous_const.add continuous_snd) continuous_fst).inter
      (isClosed_le continuous_fst (continuous_const.add continuous_snd))
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right hK2_cl
  have hKm : MeasurableSet K := ((isClosed_Icc.prod isClosed_Icc).inter hK2_cl).measurableSet
  have hφ : ContinuousOn φ K := hF.comp
    (continuousOn_snd.prodMk (continuousOn_fst.sub continuousOn_snd))
    fun ⟨ξ, s⟩ ⟨⟨_, hs⟩, ha_le, hb_le⟩ ↦ ⟨hs, by
      dsimp only at ha_le hb_le; exact ⟨by linarith, by linarith⟩⟩
  let out : ℝ → ℝ := fun ξ ↦ ∫ s in (max τ₀ (ξ - b))..(min τ (ξ - a)), F (s, ξ - s)
  obtain ⟨hp, _, _⟩ := tri_char_fubini hξ_le hτ hKc hKm MeasurableSet.univ hφ
    (outer := out) (inner := fun s ↦ ∫ y in a..b, F (s, y))
    (fun ξ hξ ↦ by
      let lo := max τ₀ (ξ - b); let hi := min τ (ξ - a)
      have hlo_hi : lo ≤ hi := max_le (le_min hτ (by linarith [hξ.1]))
        (le_min (by linarith [hξ.2]) (by linarith [hab]))
      have hcongr : (∫ s in Set.Ioc τ₀ τ, (Set.univ.indicator (K.indicator φ)) (ξ, s)) =
          ∫ s in Set.Ioc τ₀ τ, (Set.Ioc lo hi).indicator (fun s ↦ F (s, ξ - s)) s := by
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [ae_iff.mpr (by simp : volume {s : ℝ | ¬(s ≠ lo)} = 0)] with s hne hs
        by_cases hm : lo < s ∧ s ≤ hi
        · have hsK : (ξ, s) ∈ K := ⟨⟨⟨hξ.1.le, hξ.2⟩, ⟨hs.1.le, hs.2⟩⟩,
            ⟨by linarith [hm.2, min_le_right τ (ξ - a)],
             by linarith [hm.1, le_max_right τ₀ (ξ - b)]⟩⟩
          rw [Set.indicator_univ, Set.indicator_of_mem hsK, Set.indicator_of_mem hm]
        · have hnotK : (ξ, s) ∉ K := by
            rintro ⟨_, ha_le, hb_le⟩; apply hm
            refine ⟨lt_of_le_of_ne (max_le hs.1.le (by linarith)) hne.symm,
              le_min hs.2 (by linarith)⟩
          rw [Set.indicator_univ, Set.indicator_of_notMem hnotK, Set.indicator_of_notMem hm]
      dsimp only [out]
      rw [intervalIntegral.integral_of_le hlo_hi, intervalIntegral.integral_of_le hτ, hcongr,
        setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right
          (Set.Ioc_subset_Ioc (le_max_left _ _) (min_le_left _ _))])
    (fun s hs ↦ by
      have hcongr : (∫ ξ in Set.Ioc (a + τ₀) (b + τ),
            (Set.univ.indicator (K.indicator φ)) (ξ, s)) =
          ∫ ξ in Set.Ioc (a + τ₀) (b + τ),
            (Set.Ioc (a + s) (b + s)).indicator (fun ξ ↦ F (s, ξ - s)) ξ := by
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [ae_iff.mpr (by simp : volume {ξ : ℝ | ¬(ξ ≠ a + s)} = 0)] with ξ hne hξ
        by_cases hm : a + s < ξ ∧ ξ ≤ b + s
        · have hξK : (ξ, s) ∈ K := ⟨⟨⟨hξ.1.le, hξ.2⟩, ⟨hs.1.le, hs.2⟩⟩, ⟨hm.1.le, hm.2⟩⟩
          rw [Set.indicator_univ, Set.indicator_of_mem hξK, Set.indicator_of_mem hm]
        · have hnotK : (ξ, s) ∉ K := by
            rintro ⟨_, ha_le, hb_le⟩; exact hm ⟨lt_of_le_of_ne ha_le hne.symm, hb_le⟩
          rw [Set.indicator_univ, Set.indicator_of_notMem hnotK, Set.indicator_of_notMem hm]
      rw [intervalIntegral.integral_of_le hξ_le, hcongr, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc (by linarith [hs.1])
          (by linarith [hs.2])), ← intervalIntegral.integral_of_le (by linarith : a + s ≤ b + s),
        intervalIntegral.integral_comp_sub_right (fun y ↦ F (s, y)) s]
      simp only [add_sub_cancel_right])
  let g₁ : ℝ → ℝ := fun ξ ↦ v (max τ₀ (ξ - b), ξ - max τ₀ (ξ - b))
  let g₂ : ℝ → ℝ := fun ξ ↦ v (min τ (ξ - a), ξ - min τ (ξ - a))
  have hg₁_cont : ContinuousOn g₁ (Set.Icc (a + τ₀) (b + τ)) := by
    refine hv.comp ((continuousOn_const.sup (continuousOn_id.sub continuousOn_const)).prodMk
      (continuousOn_id.sub (continuousOn_const.sup (continuousOn_id.sub continuousOn_const)))) ?_
    intro ξ hξ
    refine ⟨⟨le_max_left _ _, max_le hτ (by linarith [hξ.2])⟩,
      ⟨?_, by linarith [le_max_right τ₀ (ξ - b)]⟩⟩
    have : max τ₀ (ξ - b) ≤ ξ - a := max_le (by linarith [hξ.1]) (by linarith [hab])
    linarith
  have hg₂_cont : ContinuousOn g₂ (Set.Icc (a + τ₀) (b + τ)) := by
    refine hv.comp ((continuousOn_const.inf (continuousOn_id.sub continuousOn_const)).prodMk
      (continuousOn_id.sub (continuousOn_const.inf (continuousOn_id.sub continuousOn_const)))) ?_
    intro ξ hξ
    refine ⟨⟨le_min hτ (by linarith [hξ.1]), min_le_left _ _⟩,
      ⟨by linarith [min_le_right τ (ξ - a)], ?_⟩⟩
    have : ξ - b ≤ min τ (ξ - a) := le_min (by linarith [hξ.2]) (by linarith [hab])
    linarith
  have hout_eq : ∀ ξ ∈ Set.Icc (a + τ₀) (b + τ), out ξ = g₁ ξ - g₂ ξ := fun ξ hξ ↦ by
    have hlo_hi : max τ₀ (ξ - b) ≤ min τ (ξ - a) := max_le (le_min hτ (by linarith [hξ.1]))
      (le_min (by linarith [hξ.2]) (by linarith [hab]))
    have hw := hwave hlo_hi ⟨le_max_left _ _, max_le hτ (by linarith [hξ.2])⟩
      ⟨le_min hτ (by linarith [hξ.1]), min_le_left _ _⟩
      ⟨by have h1 : max τ₀ (ξ - b) ≤ ξ - a := max_le (by linarith [hξ.1]) (by linarith [hab])
          linarith,
       by linarith [le_max_right τ₀ (ξ - b)]⟩
      ⟨by linarith [min_le_right τ (ξ - a)],
       by have h2 : ξ - b ≤ min τ (ξ - a) := le_min (by linarith [hξ.2]) (by linarith [hab])
          linarith⟩
    dsimp only [out, g₁, g₂] at *; linarith
  have hint_g₁ := ii_Icc hξ_le hg₁_cont
  have hint_g₂ := ii_Icc hξ_le hg₂_cont
  have hsub_out : (∫ ξ in (a + τ₀)..(b + τ), out ξ) =
      (∫ ξ in (a + τ₀)..(b + τ), g₁ ξ) - ∫ ξ in (a + τ₀)..(b + τ), g₂ ξ := by
    rw [← intervalIntegral.integral_sub hint_g₁ hint_g₂]
    refine intervalIntegral.integral_congr fun ξ hξ ↦
      hout_eq ξ (by rwa [Set.uIcc_of_le hξ_le] at hξ)
  have hg₁_split := intervalIntegral.integral_add_adjacent_intervals
    (ii_sub hint_g₁ (by linarith : a + τ₀ ≤ b + τ₀) hξ_le (Set.Icc_subset_Icc_right (by linarith)))
    (ii_sub hint_g₁ (by linarith : b + τ₀ ≤ b + τ) hξ_le (Set.Icc_subset_Icc_left (by linarith)))
  have hg₁_left : (∫ ξ in (a + τ₀)..(b + τ₀), g₁ ξ) = ∫ y in a..b, v (τ₀, y) := by
    have hc : (∫ ξ in (a + τ₀)..(b + τ₀), g₁ ξ) = ∫ ξ in (a + τ₀)..(b + τ₀), v (τ₀, ξ - τ₀) :=
      intervalIntegral.integral_congr fun ξ hξ ↦ by
        rw [Set.uIcc_of_le (by linarith : a + τ₀ ≤ b + τ₀)] at hξ
        dsimp only [g₁]; rw [max_eq_left (by linarith [hξ.2])]
    rw [hc, intervalIntegral.integral_comp_sub_right (fun y ↦ v (τ₀, y)) τ₀]
    simp only [add_sub_cancel_right]
  have hg₁_right : (∫ ξ in (b + τ₀)..(b + τ), g₁ ξ) = ∫ s in τ₀..τ, v (s, b) := by
    have hc : (∫ ξ in (b + τ₀)..(b + τ), g₁ ξ) = ∫ ξ in (b + τ₀)..(b + τ), v (ξ - b, b) :=
      intervalIntegral.integral_congr fun ξ hξ ↦ by
        rw [Set.uIcc_of_le (by linarith : b + τ₀ ≤ b + τ)] at hξ
        dsimp only [g₁]; rw [max_eq_right (by linarith [hξ.1]), sub_sub_cancel]
    rw [hc, intervalIntegral.integral_comp_sub_right (fun s ↦ v (s, b)) b]
    simp only [add_sub_cancel_left]
  have hg₂_split := intervalIntegral.integral_add_adjacent_intervals
    (ii_sub hint_g₂ (by linarith : a + τ₀ ≤ a + τ) hξ_le (Set.Icc_subset_Icc_right (by linarith)))
    (ii_sub hint_g₂ (by linarith : a + τ ≤ b + τ) hξ_le (Set.Icc_subset_Icc_left (by linarith)))
  have hg₂_left : (∫ ξ in (a + τ₀)..(a + τ), g₂ ξ) = ∫ s in τ₀..τ, v (s, a) := by
    have hc : (∫ ξ in (a + τ₀)..(a + τ), g₂ ξ) = ∫ ξ in (a + τ₀)..(a + τ), v (ξ - a, a) :=
      intervalIntegral.integral_congr fun ξ hξ ↦ by
        rw [Set.uIcc_of_le (by linarith : a + τ₀ ≤ a + τ)] at hξ
        dsimp only [g₂]; rw [min_eq_right (by linarith [hξ.2]), sub_sub_cancel]
    rw [hc, intervalIntegral.integral_comp_sub_right (fun s ↦ v (s, a)) a]
    simp only [add_sub_cancel_left]
  have hg₂_right : (∫ ξ in (a + τ)..(b + τ), g₂ ξ) = ∫ y in a..b, v (τ, y) := by
    have hc : (∫ ξ in (a + τ)..(b + τ), g₂ ξ) = ∫ ξ in (a + τ)..(b + τ), v (τ, ξ - τ) :=
      intervalIntegral.integral_congr fun ξ hξ ↦ by
        rw [Set.uIcc_of_le (by linarith : a + τ ≤ b + τ)] at hξ
        dsimp only [g₂]; rw [min_eq_left (by linarith [hξ.1])]
    rw [hc, intervalIntegral.integral_comp_sub_right (fun y ↦ v (τ, y)) τ]
    simp only [add_sub_cancel_right]
  linarith

/-- Rectangle characteristic Fubini identity for a continuous field `w` satisfying the rightward
characteristic integral relation `w(s₂, η + s₂) - w(s₁, η + s₁) = -∫ s₁..s₂ F(s, η + s)` on
`[τ₀, τ] × [a, b]`. -/
theorem rect_rightward_char_fubini {F w : ℝ × ℝ → ℝ} {τ₀ τ a b : ℝ}
    (hτ : τ₀ ≤ τ) (hab : a ≤ b)
    (hF : ContinuousOn F (Set.Icc τ₀ τ ×ˢ Set.Icc a b))
    (hw : ContinuousOn w (Set.Icc τ₀ τ ×ˢ Set.Icc a b))
    (hwave : ∀ ⦃s₁ s₂ η : ℝ⦄, s₁ ≤ s₂ → s₁ ∈ Set.Icc τ₀ τ → s₂ ∈ Set.Icc τ₀ τ →
      η + s₁ ∈ Set.Icc a b → η + s₂ ∈ Set.Icc a b →
      w (s₂, η + s₂) - w (s₁, η + s₁) = -∫ s in s₁..s₂, F (s, η + s)) :
    (∫ y in a..b, w (τ, y)) + (∫ s in τ₀..τ, w (s, b)) -
        (∫ y in a..b, w (τ₀, y)) - (∫ s in τ₀..τ, w (s, a)) =
      -∫ s in τ₀..τ, ∫ y in a..b, F (s, y) := by
  let v : ℝ × ℝ → ℝ := fun p ↦ w (p.1, a + b - p.2)
  let F_rev : ℝ × ℝ → ℝ := fun p ↦ F (p.1, a + b - p.2)
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.1, a + b - p.2))
      (Set.Icc τ₀ τ ×ˢ Set.Icc a b) (Set.Icc τ₀ τ ×ˢ Set.Icc a b) :=
    fun ⟨_, _⟩ ⟨hs, hy⟩ ↦ ⟨hs, by linarith [hy.2], by linarith [hy.1]⟩
  have hrev_cont : Continuous (fun p : ℝ × ℝ ↦ (p.1, a + b - p.2)) :=
    continuous_fst.prodMk (continuous_const.sub continuous_snd)
  have hres := rect_leftward_char_fubini hτ hab
    (hF.comp hrev_cont.continuousOn hmaps : ContinuousOn F_rev _)
    (hw.comp hrev_cont.continuousOn hmaps : ContinuousOn v _)
    (fun s₁ s₂ ξ hs hs₁ hs₂ hy₁ hy₂ ↦ by
      have hw' := hwave (η := a + b - ξ) hs hs₁ hs₂
        ⟨by linarith [hy₁.2], by linarith [hy₁.1]⟩ ⟨by linarith [hy₂.2], by linarith [hy₂.1]⟩
      dsimp only [v, F_rev, Function.comp_def]
      rw [show a + b - (ξ - s₂) = a + b - ξ + s₂ by ring,
        show a + b - (ξ - s₁) = a + b - ξ + s₁ by ring, hw']
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      ring_nf)
  have hflip_y : ∀ s : ℝ, (∫ y in a..b, w (s, a + b - y)) = ∫ y in a..b, w (s, y) := fun s ↦ by
    have hc := intervalIntegral.integral_comp_sub_left (fun y ↦ w (s, y)) (a + b) (a := a) (b := b)
    simpa [show a + b - b = a by ring, show a + b - a = b by ring] using hc
  have hflip_F : (∫ s in τ₀..τ, ∫ y in a..b, F_rev (s, y)) =
      ∫ s in τ₀..τ, ∫ y in a..b, F (s, y) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      have hc := intervalIntegral.integral_comp_sub_left (fun y ↦ F (s, y)) (a + b)
        (a := a) (b := b)
      simpa [F_rev, show a + b - b = a by ring, show a + b - a = b by ring] using hc
  dsimp only [v, Function.comp_def] at hres
  rw [hflip_y τ, hflip_y τ₀, hflip_F, show a + b - a = b by ring,
    show a + b - b = a by ring] at hres
  exact hres

/-- Rectangle potential boundary cancellation for a pair `(v, w)` satisfying the leftward and
rightward characteristic integral equations with common source `F` on `[τ₀, τ] × [a, b]`. -/
theorem rect_potential_sub_eq_of_char {F v w : ℝ × ℝ → ℝ} {τ₀ τ a b : ℝ}
    (hτ : τ₀ ≤ τ) (hab : a ≤ b)
    (hF : ContinuousOn F (Set.Icc τ₀ τ ×ˢ Set.Icc a b))
    (hv : ContinuousOn v (Set.Icc τ₀ τ ×ˢ Set.Icc a b))
    (hw : ContinuousOn w (Set.Icc τ₀ τ ×ˢ Set.Icc a b))
    (hv_wave : ∀ ⦃s₁ s₂ ξ : ℝ⦄, s₁ ≤ s₂ → s₁ ∈ Set.Icc τ₀ τ → s₂ ∈ Set.Icc τ₀ τ →
      ξ - s₁ ∈ Set.Icc a b → ξ - s₂ ∈ Set.Icc a b →
      v (s₂, ξ - s₂) - v (s₁, ξ - s₁) = -∫ s in s₁..s₂, F (s, ξ - s))
    (hw_wave : ∀ ⦃s₁ s₂ η : ℝ⦄, s₁ ≤ s₂ → s₁ ∈ Set.Icc τ₀ τ → s₂ ∈ Set.Icc τ₀ τ →
      η + s₁ ∈ Set.Icc a b → η + s₂ ∈ Set.Icc a b →
      w (s₂, η + s₂) - w (s₁, η + s₁) = -∫ s in s₁..s₂, F (s, η + s)) :
    (∫ y in a..b, (v (τ, y) - w (τ, y))) - (∫ y in a..b, (v (τ₀, y) - w (τ₀, y))) +
        (∫ s in τ₀..τ, (v (s, a) + w (s, a))) - (∫ s in τ₀..τ, (v (s, b) + w (s, b))) = 0 := by
  have hl := rect_leftward_char_fubini hτ hab hF hv hv_wave
  have hr := rect_rightward_char_fubini hτ hab hF hw hw_wave
  have hiv : ∀ s ∈ Set.Icc τ₀ τ, IntervalIntegrable (fun y ↦ v (s, y)) volume a b := fun s hs ↦
    ii_Icc hab (hv.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hs, hy⟩)
  have hiw : ∀ s ∈ Set.Icc τ₀ τ, IntervalIntegrable (fun y ↦ w (s, y)) volume a b := fun s hs ↦
    ii_Icc hab (hw.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hs, hy⟩)
  have his_v : ∀ y ∈ Set.Icc a b, IntervalIntegrable (fun s ↦ v (s, y)) volume τ₀ τ := fun y hy ↦
    ii_Icc hτ (hv.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hy⟩)
  have his_w : ∀ y ∈ Set.Icc a b, IntervalIntegrable (fun s ↦ w (s, y)) volume τ₀ τ := fun y hy ↦
    ii_Icc hτ (hw.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hy⟩)
  rw [intervalIntegral.integral_sub (hiv τ ⟨hτ, le_rfl⟩) (hiw τ ⟨hτ, le_rfl⟩),
    intervalIntegral.integral_sub (hiv τ₀ ⟨le_rfl, hτ⟩) (hiw τ₀ ⟨le_rfl, hτ⟩),
    intervalIntegral.integral_add (his_v a ⟨le_rfl, hab⟩) (his_w a ⟨le_rfl, hab⟩),
    intervalIntegral.integral_add (his_v b ⟨hab, le_rfl⟩) (his_w b ⟨hab, le_rfl⟩)]
  linarith

end Papers.arxiv_2507_21227
