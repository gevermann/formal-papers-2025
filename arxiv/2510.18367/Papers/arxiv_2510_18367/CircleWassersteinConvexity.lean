module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Otani, Takeru Matsuda, "Wasserstein
   projection estimators for circular distributions", arXiv:2510.18367,
   https://arxiv.org/abs/2510.18367. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18367.CircleWasserstein
public import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.Monotone

/-!
# Convexity and Continuity of the Circular Wasserstein Quantile Shift Objective

Formalization of the convexity and continuity properties of the quantile-shift objective
`α ↦ ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - shiftedPeriodicQuantile ν α u| ^ p` (`1 ≤ p`)
from Section 2.1 of Otani and Matsuda, *Wasserstein projection estimators for circular
distributions* (`arXiv:2510.18367v2`, line 153), together with the circle-pair unfolding helper
used in the `L^p` quantile representation.

All statements are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main statements

* `Papers.arxiv_2510_18367.convexOn_integral_rpow_periodicQuantile_sub`: convexity in the
  quantile shift `α` (`1 ≤ p`, `West_circle_arxiv_v2.tex`, line 153).
* `Papers.arxiv_2510_18367.continuous_integral_rpow_periodicQuantile_sub`: continuity in `α`.
* `Papers.arxiv_2510_18367.tendsto_integral_rpow_periodicQuantile_sub`: joint sequential
  continuity in `(α, p)` for `0 < p₀`.
* `Papers.arxiv_2510_18367.unfoldCirclePair` and
  `Papers.arxiv_2510_18367.no_span_gt_two_pi_of_cyclicallyMonotone`: fundamental-domain
  unfolding and no-wraparound span bound from cyclical monotonicity.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_18367

local instance instFactTwoPiPosFormulaConvex : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Submodularity, midpoint convexity, and continuity in the shift `α` -/

/-- For `1 ≤ p`, the map `t ↦ |t| ^ p` is convex on `ℝ`. -/
private theorem convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| ^ p) := by
  have hconv_abs : ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t|) := by
    have h := ((convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)).add
      (((-LinearMap.id (R := ℝ) (M := ℝ)).convexOn convex_univ).sup
        (convexOn_const 0 convex_univ))
    convert h using 1; ext t; rcases le_total 0 t with ht | ht <;>
      simp [abs_of_nonneg, abs_of_nonpos, ht]
  have himg : (fun t : ℝ ↦ |t|) '' Set.univ = Ici (0 : ℝ) := by
    ext x; simp only [mem_image, mem_univ, true_and, mem_Ici]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ abs_nonneg t, fun hx ↦ ⟨x, abs_of_nonneg hx⟩⟩
  have huniv : Set.univ ∩ (fun t : ℝ ↦ |t|) ⁻¹' Ici (0 : ℝ) = Set.univ := by ext; simp
  simpa [Function.comp_def, huniv] using
    (himg ▸ convexOn_rpow hp : ConvexOn ℝ ((fun t : ℝ ↦ |t|) '' Set.univ) (fun x : ℝ ↦ x ^ p)).comp
      hconv_abs (himg ▸ fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy (zero_lt_one.trans_le hp).le)

/-- Submodularity of `(x, y) ↦ |x - y| ^ p` on `ℝ × ℝ` for `1 ≤ p`. -/
private theorem abs_sub_rpow_submodular {p : ℝ} (hp : 1 ≤ p)
    {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) :
    |x₁ - y₁| ^ p + |x₀ - y₀| ^ p ≤ |x₁ - y₀| ^ p + |x₀ - y₁| ^ p := by
  set s := (x₁ - x₀) + (y₁ - y₀)
  rcases eq_or_lt_of_le (add_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)) with hs0 | hs_pos
  · have hx_eq : x₀ = x₁ := by linarith
    have hy_eq : y₀ = y₁ := by linarith
    rw [hx_eq, hy_eq]
  · set θ := (x₁ - x₀) / s
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx) hs_pos.le
    have h1θ0 : 0 ≤ 1 - θ := by rw [sub_nonneg, div_le_one hs_pos]; linarith
    have hcomb1 : (1 - θ) * (x₀ - y₁) + θ * (x₁ - y₀) = x₁ - y₁ := by
      have hmul : θ * s = x₁ - x₀ := div_mul_cancel₀ _ hs_pos.ne'
      have h1mul : (1 - θ) * s = y₁ - y₀ := by linarith
      calc (1 - θ) * (x₀ - y₁) + θ * (x₁ - y₀) = (x₀ - y₁) + θ * s := by ring
        _ = (x₀ - y₁) + (x₁ - x₀) := by rw [hmul]
        _ = x₁ - y₁ := by ring
    have hcomb2 : θ * (x₀ - y₁) + (1 - θ) * (x₁ - y₀) = x₀ - y₀ := by linarith
    have hc := convexOn_abs_rpow hp
    have h1 := hc.2 (mem_univ (x₀ - y₁)) (mem_univ (x₁ - y₀)) h1θ0 hθ0 (by ring)
    have h2 := hc.2 (mem_univ (x₀ - y₁)) (mem_univ (x₁ - y₀)) hθ0 h1θ0 (by ring)
    simp only [smul_eq_mul] at h1 h2
    rw [hcomb1] at h1
    rw [hcomb2] at h2
    linarith

/-- For any `β, α : ℝ`, `u ↦ |periodicQuantile μ (u + β) - periodicQuantile ν (u + α)| ^ p`
is `1`-periodic on `ℝ`. -/
theorem periodic_abs_sub_periodicQuantile_shift_rpow
    (μ ν : Measure (AddCircle (2 * π)))
    (p β α : ℝ) :
    Function.Periodic
      (fun u : ℝ ↦ |periodicQuantile μ (u + β) - periodicQuantile ν (u + α)| ^ p) 1 := by
  intro u
  dsimp only
  have h1 : u + 1 + β = (u + β) + 1 := by ring
  have h2 : u + 1 + α = (u + α) + 1 := by ring
  rw [h1, h2, periodicQuantile_add_one, periodicQuantile_add_one]
  congr 2; ring

/-- Uniform bound on `|periodicQuantile μ (u + β) - periodicQuantile ν (u + α)| ^ p` for
`u ∈ (0, 1)` and `α ∈ [-R, R]`. -/
private theorem abs_sub_periodicQuantile_shift_rpow_le
    (μ ν : Measure (AddCircle (2 * π)))
    {p : ℝ} (hp0 : 0 ≤ p) {R β α u : ℝ} (hα : α ∈ Icc (-R) R) (hu0 : 0 < u) (hu1 : u < 1) :
    |periodicQuantile μ (u + β) - periodicQuantile ν (u + α)| ^ p ≤
      ((|periodicQuantile μ β| + |periodicQuantile μ (1 + β)|) +
        (|periodicQuantile ν (-R)| + |periodicQuantile ν (1 + R)|)) ^ p := by
  have h1_lo := monotone_periodicQuantile μ (by linarith : β ≤ u + β)
  have h1_hi := monotone_periodicQuantile μ (by linarith : u + β ≤ 1 + β)
  have h2_lo := monotone_periodicQuantile ν (by linarith [hα.1] : -R ≤ u + α)
  have h2_hi := monotone_periodicQuantile ν (by linarith [hα.2] : u + α ≤ 1 + R)
  have habs1 : |periodicQuantile μ (u + β)| ≤
      |periodicQuantile μ β| + |periodicQuantile μ (1 + β)| := by
    rw [abs_le]; constructor <;>
      linarith [neg_abs_le (periodicQuantile μ β), le_abs_self (periodicQuantile μ (1 + β)),
        abs_nonneg (periodicQuantile μ β), abs_nonneg (periodicQuantile μ (1 + β))]
  have habs2 : |periodicQuantile ν (u + α)| ≤
      |periodicQuantile ν (-R)| + |periodicQuantile ν (1 + R)| := by
    rw [abs_le]; constructor <;>
      linarith [neg_abs_le (periodicQuantile ν (-R)), le_abs_self (periodicQuantile ν (1 + R)),
        abs_nonneg (periodicQuantile ν (-R)), abs_nonneg (periodicQuantile ν (1 + R))]
  exact Real.rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans (add_le_add habs1 habs2)) hp0

/-- Integrability on `(0, 1)` of
`u ↦ |periodicQuantile μ (u + β) - periodicQuantile ν (u + α)| ^ p`. -/
theorem integrableOn_abs_sub_periodicQuantile_shift_rpow
    (μ ν : Measure (AddCircle (2 * π)))
    {p : ℝ} (hp0 : 0 ≤ p) (β α : ℝ) :
    IntegrableOn (fun u : ℝ ↦ |periodicQuantile μ (u + β) - periodicQuantile ν (u + α)| ^ p)
      (Ioo (0 : ℝ) 1) := by
  have hmeas : AEMeasurable
      (fun u : ℝ ↦ |periodicQuantile μ (u + β) - periodicQuantile ν (u + α)| ^ p)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((((measurable_periodicQuantile μ).comp (measurable_id'.add_const β)).sub
      ((measurable_periodicQuantile ν).comp (measurable_id'.add_const α))).norm.pow_const
      p).aemeasurable
  set C : ℝ := ((|periodicQuantile μ β| + |periodicQuantile μ (1 + β)|) +
    (|periodicQuantile ν (-|α|)| + |periodicQuantile ν (1 + |α|)|)) ^ p
  refine Integrable.mono' (integrableOn_const (C := C) (hs := measure_Ioo_lt_top.ne))
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact abs_sub_periodicQuantile_shift_rpow_le μ ν hp0 ⟨neg_abs_le α, le_abs_self α⟩ hu.1 hu.2

/-- Interval integrability on `0..1` of
`u ↦ |periodicQuantile μ (u + β) - periodicQuantile ν (u + α)| ^ p`. -/
private theorem intervalIntegrable_abs_sub_periodicQuantile_shift_rpow
    (μ ν : Measure (AddCircle (2 * π)))
    {p : ℝ} (hp0 : 0 ≤ p) (β α : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ |periodicQuantile μ (u + β) - periodicQuantile ν (u + α)| ^ p)
      volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    (integrableOn_abs_sub_periodicQuantile_shift_rpow μ ν hp0 β α)

/-- Shifting both quantile arguments by `-δ` leaves the `0..1` interval integral invariant. -/
private theorem integral_shift_sub_periodicQuantile_rpow
    (μ ν : Measure (AddCircle (2 * π)))
    (p β α δ : ℝ) :
    (∫ u in (0 : ℝ)..1, |periodicQuantile μ (u + (β - δ)) - periodicQuantile ν (u + (α - δ))| ^ p) =
      ∫ u in (0 : ℝ)..1, |periodicQuantile μ (u + β) - periodicQuantile ν (u + α)| ^ p := by
  have hsub := intervalIntegral.integral_comp_sub_right (a := (0 : ℝ)) (b := 1)
    (fun u : ℝ ↦ |periodicQuantile μ (u + β) - periodicQuantile ν (u + α)| ^ p) δ
  simp only [zero_sub] at hsub
  have hper :=
    (periodic_abs_sub_periodicQuantile_shift_rpow μ ν p β α).intervalIntegral_add_eq (-δ) 0
  rw [zero_add, show (-δ : ℝ) + 1 = 1 - δ by ring] at hper
  rw [← hper, ← hsub]
  exact intervalIntegral.integral_congr fun u _ ↦ by
    congr 2; rw [show u - δ + β = u + (β - δ) by ring, show u - δ + α = u + (α - δ) by ring]

/-- Midpoint convexity of
`α ↦ ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - periodicQuantile ν (u + α)| ^ p` for `1 ≤ p`. -/
private theorem midpoint_convex_integral_rpow_periodicQuantile_sub
    (μ ν : Measure (AddCircle (2 * π)))
    {p : ℝ} (hp : 1 ≤ p) (α h : ℝ) :
    2 * ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - periodicQuantile ν (u + α)| ^ p ≤
      (∫ u in (0 : ℝ)..1, |periodicQuantile μ u - periodicQuantile ν (u + (α + h))| ^ p) +
      ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - periodicQuantile ν (u + (α - h))| ^ p := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  suffices hpos : ∀ δ : ℝ, 0 ≤ δ →
      2 * ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - periodicQuantile ν (u + α)| ^ p ≤
        (∫ u in (0 : ℝ)..1, |periodicQuantile μ u - periodicQuantile ν (u + (α + δ))| ^ p) +
        ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - periodicQuantile ν (u + (α - δ))| ^ p by
    rcases le_or_gt 0 h with hh | hh
    · exact hpos h hh
    · have hneg := hpos (-h) (by linarith)
      rw [show α + (-h) = α - h by ring, show α - (-h) = α + h by ring] at hneg; linarith
  intro δ hδ
  have hshift1 : (∫ u in (0 : ℝ)..1,
      |periodicQuantile μ (u + (-δ)) - periodicQuantile ν (u + α)| ^ p) =
      ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - periodicQuantile ν (u + (α + δ))| ^ p := by
    simpa [sub_self, add_sub_cancel] using
      integral_shift_sub_periodicQuantile_rpow μ ν p 0 (α + δ) δ
  have hshift2 : (∫ u in (0 : ℝ)..1,
      |periodicQuantile μ (u + (-δ)) - periodicQuantile ν (u + (α - δ))| ^ p) =
      ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - periodicQuantile ν (u + α)| ^ p := by
    simpa using integral_shift_sub_periodicQuantile_rpow μ ν p 0 α δ
  have hint_a : IntervalIntegrable
      (fun u : ℝ ↦ |periodicQuantile μ u - periodicQuantile ν (u + α)| ^ p) volume 0 1 := by
    simpa using intervalIntegrable_abs_sub_periodicQuantile_shift_rpow μ ν hp0 0 α
  have hint_b := intervalIntegrable_abs_sub_periodicQuantile_shift_rpow μ ν hp0 (-δ) (α - δ)
  have hint_c : IntervalIntegrable
      (fun u : ℝ ↦ |periodicQuantile μ u - periodicQuantile ν (u + (α - δ))| ^ p) volume 0 1 := by
    simpa using intervalIntegrable_abs_sub_periodicQuantile_shift_rpow μ ν hp0 0 (α - δ)
  have hint_d := intervalIntegrable_abs_sub_periodicQuantile_shift_rpow μ ν hp0 (-δ) α
  have hint_mono := intervalIntegral.integral_mono_on zero_le_one (hint_a.add hint_b)
    (hint_c.add hint_d) fun u _ ↦ abs_sub_rpow_submodular hp
      (monotone_periodicQuantile μ (by linarith)) (monotone_periodicQuantile ν (by linarith))
  rw [intervalIntegral.integral_add hint_a hint_b,
    intervalIntegral.integral_add hint_c hint_d, hshift2, hshift1] at hint_mono
  linarith

/-- Dyadic-rational convexity on `[0, 1]` from midpoint convexity. -/
private theorem dyadic_convex_of_midpoint_convex {F : ℝ → ℝ}
    (hmid : ∀ x y : ℝ, F ((x + y) / 2) ≤ (F x + F y) / 2)
    (x y : ℝ) (n : ℕ) :
    ∀ k : ℕ, k ≤ 2 ^ n →
      F ((1 - (k : ℝ) / (2 : ℝ) ^ n) * x + ((k : ℝ) / (2 : ℝ) ^ n) * y) ≤
        (1 - (k : ℝ) / (2 : ℝ) ^ n) * F x + ((k : ℝ) / (2 : ℝ) ^ n) * F y := by
  induction n with
  | zero => intro k hk; interval_cases k <;> simp
  | succ n ih =>
    intro k hk
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : m ≤ 2 ^ n := by rw [pow_succ'] at hk; omega
      rw [show ((m + m : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (m : ℝ) / (2 : ℝ) ^ n by
        push_cast; rw [pow_succ']; field_simp [h2n.ne']; ring]
      exact ih m hm
    · have hm1 : m + 1 ≤ 2 ^ n := by rw [pow_succ'] at hk; omega
      set t₀ := (m : ℝ) / (2 : ℝ) ^ n
      set t₁ := ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      set t := ((2 * m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
      have ht_mid : t = (t₀ + t₁) / 2 := by
        dsimp only [t, t₀, t₁]; push_cast; rw [pow_succ']; field_simp [h2n.ne']; ring
      rw [show (1 - t) * x + t * y =
        (((1 - t₀) * x + t₀ * y) + ((1 - t₁) * x + t₁ * y)) / 2 by rw [ht_mid]; ring]
      have hstep := hmid ((1 - t₀) * x + t₀ * y) ((1 - t₁) * x + t₁ * y)
      have ih0 := ih m (Nat.le_of_succ_le hm1)
      have ih1 := ih (m + 1) hm1
      linarith [show (((1 - t₀) * F x + t₀ * F y) + ((1 - t₁) * F x + t₁ * F y)) / 2 =
        (1 - t) * F x + t * F y by rw [ht_mid]; ring]

/-- Joint sequential continuity of
`(α, p) ↦ ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - periodicQuantile ν (u + α)| ^ p` for
`0 < p₀`, proved via dominated convergence and a.e. continuity of monotone functions. -/
theorem tendsto_integral_rpow_periodicQuantile_sub
    (μ ν : Measure (AddCircle (2 * π)))
    {αs ps : ℕ → ℝ} {α₀ p₀ : ℝ}
    (hαs : Tendsto αs atTop (𝓝 α₀)) (hps : Tendsto ps atTop (𝓝 p₀))
    (hps_nn : ∀ n : ℕ, 0 ≤ ps n) (hp₀_pos : 0 < p₀) :
    Tendsto
      (fun n ↦ ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - periodicQuantile ν (u + αs n)| ^ ps n)
      atTop
      (𝓝 (∫ u in (0 : ℝ)..1, |periodicQuantile μ u - periodicQuantile ν (u + α₀)| ^ p₀)) := by
  have heq_int : ∀ (α p : ℝ),
      (∫ u in (0 : ℝ)..1, |periodicQuantile μ u - periodicQuantile ν (u + α)| ^ p) =
      ∫ u in Ioo (0 : ℝ) 1, |periodicQuantile μ u - periodicQuantile ν (u + α)| ^ p := fun α p ↦ by
    rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  simp_rw [heq_int]
  set R : ℝ := |α₀| + 1
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hαs 1 zero_lt_one
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hps 1 zero_lt_one
  let N : ℕ := max N₁ N₂
  let β : ℕ → ℝ := fun n ↦ αs (n + N)
  let qs : ℕ → ℝ := fun n ↦ ps (n + N)
  have hβ_tendsto : Tendsto β atTop (𝓝 α₀) := hαs.comp (tendsto_add_atTop_nat N)
  have hqs_tendsto : Tendsto qs atTop (𝓝 p₀) := hps.comp (tendsto_add_atTop_nat N)
  have hβ_mem : ∀ n : ℕ, β n ∈ Icc (-R) R := fun n ↦ by
    have hdist := hN₁ (n + N) ((le_max_left N₁ N₂).trans (Nat.le_add_left N n))
    rw [Real.dist_eq, abs_lt] at hdist
    exact ⟨by linarith [neg_abs_le α₀], by linarith [le_abs_self α₀]⟩
  have hqs_mem : ∀ n : ℕ, qs n ∈ Icc (0 : ℝ) (p₀ + 1) := fun n ↦ by
    have hdist := hN₂ (n + N) ((le_max_right N₁ N₂).trans (Nat.le_add_left N n))
    rw [Real.dist_eq, abs_lt] at hdist
    exact ⟨hps_nn (n + N), by linarith⟩
  set B : ℝ := (|periodicQuantile μ 0| + |periodicQuantile μ 1|) +
    (|periodicQuantile ν (-R)| + |periodicQuantile ν (1 + R)|)
  set C : ℝ := max 1 (B ^ (p₀ + 1))
  have hae_lim : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun n ↦ |periodicQuantile μ u - periodicQuantile ν (u + β n)| ^ qs n) atTop
        (𝓝 (|periodicQuantile μ u - periodicQuantile ν (u + α₀)| ^ p₀)) := by
    have hdisc : {x : ℝ | ¬ ContinuousAt (periodicQuantile ν) x}.Countable :=
      (monotone_periodicQuantile ν).countable_not_continuousAt
    have hpre_null : volume ((fun u : ℝ ↦ u + α₀) ⁻¹'
        {x : ℝ | ¬ ContinuousAt (periodicQuantile ν) x}) = 0 := by
      have hma := Measure.map_apply (μ := volume) (measurable_id'.add_const α₀) hdisc.measurableSet
      rw [(measurePreserving_add_right volume α₀).map_eq] at hma
      exact hma.symm.trans (hdisc.measure_zero volume)
    have hae_cont : ∀ᵐ u ∂volume, ContinuousAt (periodicQuantile ν) (u + α₀) := by
      rw [ae_iff]; simpa using hpre_null
    filter_upwards [ae_restrict_of_ae hae_cont] with u hu
    exact ((tendsto_const_nhds.sub (hu.tendsto.comp (tendsto_const_nhds.add hβ_tendsto))).abs).rpow
      hqs_tendsto (Or.inr hp₀_pos)
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ C)
    (Filter.Eventually.of_forall fun n ↦ by
      simpa using (integrableOn_abs_sub_periodicQuantile_shift_rpow μ ν (hqs_mem n).1 0
        (β n)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun n ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hb1 : |periodicQuantile μ u - periodicQuantile ν (u + β n)| ≤ B := by
        simpa using abs_sub_periodicQuantile_shift_rpow_le μ ν zero_le_one (β := 0)
          (hβ_mem n) hu.1 hu.2
      set t := |periodicQuantile μ u - periodicQuantile ν (u + β n)|
      rcases le_total t 1 with ht1 | ht1
      · exact (Real.rpow_le_one (abs_nonneg _) ht1 (hqs_mem n).1).trans (le_max_left _ _)
      · exact ((Real.rpow_le_rpow_of_exponent_le ht1 (hqs_mem n).2).trans
          (Real.rpow_le_rpow (zero_le_one.trans ht1) hb1 (by positivity))).trans
          (le_max_right _ _))
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hae_lim
  exact (tendsto_add_atTop_iff_nat N).mp hdct

/-- Continuity of `α ↦ ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - periodicQuantile ν (u + α)| ^ p`
on `ℝ` for `1 ≤ p`, proved via dominated convergence and a.e. continuity of monotone functions. -/
theorem continuous_integral_rpow_periodicQuantile_sub
    (μ ν : Measure (AddCircle (2 * π)))
    {p : ℝ} (hp : 1 ≤ p) :
    Continuous fun α : ℝ ↦
      ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - periodicQuantile ν (u + α)| ^ p := by
  rw [continuous_iff_seqContinuous]
  exact fun _ _ hαs ↦ tendsto_integral_rpow_periodicQuantile_sub μ ν hαs tendsto_const_nhds
    (fun _ ↦ zero_le_one.trans hp) (zero_lt_one.trans_le hp)

/-- **Convexity in the shift parameter `α` (`West_circle_arxiv_v2.tex`, line 153).**
For `1 ≤ p`, the map
`α ↦ ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - shiftedPeriodicQuantile ν α u| ^ p` is convex on
`ℝ`. -/
theorem convexOn_integral_rpow_periodicQuantile_sub
    (μ ν : Measure (AddCircle (2 * π)))
    {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ fun α : ℝ ↦
      ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - shiftedPeriodicQuantile ν α u| ^ p := by
  set F : ℝ → ℝ := fun α ↦
    ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - periodicQuantile ν (u + α)| ^ p
  rw [show (fun α : ℝ ↦
      ∫ u in (0 : ℝ)..1, |periodicQuantile μ u - shiftedPeriodicQuantile ν α u| ^ p) = F from
    funext fun α ↦ by simp only [F, shiftedPeriodicQuantile_eq]]
  have hmid : ∀ x y : ℝ, F ((x + y) / 2) ≤ (F x + F y) / 2 := fun x y ↦ by
    have hm := midpoint_convex_integral_rpow_periodicQuantile_sub μ ν hp ((x + y) / 2) ((x - y) / 2)
    rw [show (x + y) / 2 + (x - y) / 2 = x by ring,
      show (x + y) / 2 - (x - y) / 2 = y by ring] at hm
    dsimp only [F]; linarith
  have hcont : Continuous F := continuous_integral_rpow_periodicQuantile_sub μ ν hp
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let k : ℕ → ℕ := fun n ↦ ⌊b * (2 : ℝ) ^ n⌋₊
  let d : ℕ → ℝ := fun n ↦ (k n : ℝ) / (2 : ℝ) ^ n
  have hk_le : ∀ n : ℕ, k n ≤ 2 ^ n := fun n ↦ by
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
    exact Nat.floor_le_of_le (by rw [Nat.cast_pow, Nat.cast_ofNat]; nlinarith)
  have hd_tendsto : Tendsto d atTop (𝓝 b) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
    have hd_le : d n ≤ b := (div_le_iff₀ h2n).mpr (Nat.floor_le (mul_nonneg hb h2n.le))
    have hb_lt : b < d n + (1 / 2 : ℝ) ^ n :=
      ((lt_div_iff₀ h2n).mpr (Nat.lt_floor_add_one _)).trans_eq (by
        dsimp only [d]; rw [one_div_pow]; ring)
    have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have ha_eq : 1 - b = a := by linarith
  have hlhs_tendsto : Tendsto (fun n ↦ F ((1 - d n) * x + d n * y)) atTop
      (𝓝 (F (a * x + b * y))) := by
    rw [← ha_eq]; exact hcont.continuousAt.tendsto.comp
      (((tendsto_const_nhds.sub hd_tendsto).mul tendsto_const_nhds).add
        (hd_tendsto.mul tendsto_const_nhds))
  have hrhs_tendsto : Tendsto (fun n ↦ (1 - d n) * F x + d n * F y) atTop
      (𝓝 (a * F x + b * F y)) := by
    rw [← ha_eq]; exact ((tendsto_const_nhds.sub hd_tendsto).mul tendsto_const_nhds).add
      (hd_tendsto.mul tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto
    (Filter.Eventually.of_forall fun n ↦
      dyadic_convex_of_midpoint_convex hmid x y n (k n) (hk_le n))

/-! ### Unfolding circle couplings -/

/-- Unfold a pair `(θ₁, θ₂)` on `AddCircle (2 * π) × AddCircle (2 * π)` to `(x, y')` in
`[0, 2 * π) × [-π, 3 * π]` minimizing `|x - y'|` among `2 * π`-translates of `y₀`. -/
def unfoldCirclePair (z : AddCircle (2 * π) × AddCircle (2 * π)) : ℝ × ℝ :=
  let x := (AddCircle.equivIco (2 * π) 0 z.1 : ℝ)
  let y₀ := (AddCircle.equivIco (2 * π) 0 z.2 : ℝ)
  (x, y₀ + 2 * π * round ((2 * π)⁻¹ * (x - y₀)))

/-- Defining formula for `unfoldCirclePair`. -/
theorem unfoldCirclePair_def (z : AddCircle (2 * π) × AddCircle (2 * π)) :
    unfoldCirclePair z =
      let x := (AddCircle.equivIco (2 * π) 0 z.1 : ℝ)
      let y₀ := (AddCircle.equivIco (2 * π) 0 z.2 : ℝ)
      (x, y₀ + 2 * π * round ((2 * π)⁻¹ * (x - y₀))) := by
  rw [unfoldCirclePair]

/-- Measurability of `unfoldCirclePair`. -/
@[fun_prop]
theorem measurable_unfoldCirclePair : Measurable unfoldCirclePair := by
  have hx : Measurable fun z : AddCircle (2 * π) × AddCircle (2 * π) ↦
      (AddCircle.equivIco (2 * π) 0 z.1 : ℝ) := measurable_equivIco_addCircle.comp measurable_fst
  have hy : Measurable fun z : AddCircle (2 * π) × AddCircle (2 * π) ↦
      (AddCircle.equivIco (2 * π) 0 z.2 : ℝ) := measurable_equivIco_addCircle.comp measurable_snd
  have hfl_m : Measurable (Int.floor : ℝ → ℤ) :=
    Monotone.measurable fun _ _ h ↦ Int.floor_mono h
  have hround : Measurable (round : ℝ → ℤ) := by
    have heq : (round : ℝ → ℤ) = fun t : ℝ ↦ ⌊t + 1 / 2⌋ := funext round_eq
    rw [heq]; exact hfl_m.comp (measurable_id'.add_const (1 / 2))
  exact hx.prodMk (hy.add (measurable_const.mul
    (measurable_from_top.comp (hround.comp (measurable_const.mul (hx.sub hy))))))

/-- Geometric properties of `unfoldCirclePair z`: chart membership, quotient projection, exact
distance realization, and range `[-π, 3 * π]`. -/
theorem unfoldCirclePair_properties (z : AddCircle (2 * π) × AddCircle (2 * π)) :
    (unfoldCirclePair z).1 ∈ Ico (0 : ℝ) (2 * π) ∧
    ((unfoldCirclePair z).1 : AddCircle (2 * π)) = z.1 ∧
    ((unfoldCirclePair z).2 : AddCircle (2 * π)) = z.2 ∧
    |(unfoldCirclePair z).1 - (unfoldCirclePair z).2| = dist z.1 z.2 ∧
    (unfoldCirclePair z).2 ∈ Icc (-π) (3 * π) := by
  rw [unfoldCirclePair_def]
  have h2pi : 0 < 2 * π := Real.two_pi_pos
  have hx_mem : (AddCircle.equivIco (2 * π) 0 z.1 : ℝ) ∈ Ico (0 : ℝ) (2 * π) := by
    simpa [zero_add] using (AddCircle.equivIco (2 * π) 0 z.1).2
  have hx_coe : (((AddCircle.equivIco (2 * π) 0 z.1 : ℝ) : AddCircle (2 * π))) = z.1 :=
    AddCircle.coe_equivIco
  have hy_coe : (((AddCircle.equivIco (2 * π) 0 z.2 : ℝ) : AddCircle (2 * π))) = z.2 :=
    AddCircle.coe_equivIco
  set x := (AddCircle.equivIco (2 * π) 0 z.1 : ℝ)
  set y₀ := (AddCircle.equivIco (2 * π) 0 z.2 : ℝ)
  set k := round ((2 * π)⁻¹ * (x - y₀))
  have hper : (((y₀ + 2 * π * (k : ℝ)) : ℝ) : AddCircle (2 * π)) = z.2 := by
    have hk_zero : (((k • (2 * π) : ℝ) : AddCircle (2 * π))) = 0 :=
      (AddCircle.coe_eq_zero_iff (2 * π)).mpr ⟨k, rfl⟩
    rw [show y₀ + 2 * π * (k : ℝ) = y₀ + (k • (2 * π) : ℝ) by rw [zsmul_eq_mul]; ring,
      QuotientAddGroup.mk_add, hy_coe, hk_zero, add_zero]
  have hdist : |x - (y₀ + 2 * π * (k : ℝ))| = dist z.1 z.2 := by
    rw [← hx_coe, ← hy_coe, dist_eq_norm, ← QuotientAddGroup.mk_sub,
      AddCircle.norm_eq' (2 * π) h2pi,
      show x - (y₀ + 2 * π * (k : ℝ)) = (2 * π) * ((2 * π)⁻¹ * (x - y₀) - (k : ℝ)) by
        have hmul := mul_inv_cancel_left₀ h2pi.ne' (x - y₀); linarith,
      abs_mul, abs_of_pos h2pi]
  have hdist_le : |x - (y₀ + 2 * π * (k : ℝ))| ≤ π := hdist.trans_le (dist_addCircle_le_pi z.1 z.2)
  rw [abs_le] at hdist_le
  exact ⟨hx_mem, hx_coe, hper, hdist,
    ⟨by linarith [hx_mem.1, hdist_le.1], by linarith [hx_mem.2, hdist_le.2]⟩⟩

/-- Strict convexity inequality on `[0, ∞)` for `t ↦ t ^ p` (`1 < p`): if `0 ≤ x, y, u, v`,
`x + y ≤ u + v`, and `x, y < max u v`, then `x ^ p + y ^ p < u ^ p + v ^ p`. -/
private theorem rpow_add_rpow_lt_of_sum_le_of_max_lt {p : ℝ} (hp : 1 < p)
    {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hsum : x + y ≤ u + v) (hxM : x < max u v) (hyM : y < max u v) :
    x ^ p + y ^ p < u ^ p + v ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set M := max u v
  set m := min u v
  have hmM_sum : m + M = u + v := min_add_max u v
  have hm_nn : 0 ≤ m := le_min hu hv
  have hsum_rpow_eq : m ^ p + M ^ p = u ^ p + v ^ p := by
    rcases le_total u v with huv | hvu
    · simp [m, M, min_eq_left huv, max_eq_right huv]
    · simp [m, M, min_eq_right hvu, max_eq_left hvu, add_comm]
  rw [← hsum_rpow_eq]
  rcases le_or_gt (max x y) m with hle_m | hgt_m
  · have h1 : x ^ p ≤ m ^ p := Real.rpow_le_rpow hx ((le_max_left _ _).trans hle_m) hp0.le
    have h2 : y ^ p < M ^ p := Real.rpow_lt_rpow hy hyM hp0
    linarith
  · have hm_lt_M : m < M := hgt_m.trans (max_lt hxM hyM)
    set a := max x y
    set b := min x y
    have hab_sum : b + a = x + y := min_add_max x y
    have hab_rpow : b ^ p + a ^ p = x ^ p + y ^ p := by
      rcases le_total x y with h | h
      · simp [a, b, max_eq_right h, min_eq_left h]
      · simp [a, b, max_eq_left h, min_eq_right h, add_comm]
    rw [← hab_rpow]
    have ha_gt_m : m < a := hgt_m
    have ha_lt_M : a < M := max_lt hxM hyM
    have hba_le : b + a ≤ m + M := by linarith [hmM_sum, hab_sum, hsum]
    have hb_nn : 0 ≤ b := le_min hx hy
    have hsconv := strictConvexOn_rpow hp
    set θ := (a - m) / (M - m)
    have hθ_pos : 0 < θ := div_pos (sub_pos.mpr ha_gt_m) (sub_pos.mpr hm_lt_M)
    have h1θ_pos : 0 < 1 - θ := by
      rw [sub_pos, div_lt_one (sub_pos.mpr hm_lt_M)]
      linarith
    have ha_comb : (1 - θ) * m + θ * M = a := by
      have hmul : θ * (M - m) = a - m := div_mul_cancel₀ _ (sub_pos.mpr hm_lt_M).ne'
      linarith
    have hc_a : a ^ p < (1 - θ) * m ^ p + θ * M ^ p := by
      have h := hsconv.2 hm_nn (hm_nn.trans hm_lt_M.le) hm_lt_M.ne h1θ_pos hθ_pos (by ring)
      simp only [smul_eq_mul] at h
      rwa [ha_comb] at h
    have hb_le_comb : b ≤ θ * m + (1 - θ) * M := by linarith [hba_le, ha_comb]
    have hc_b : b ^ p ≤ θ * m ^ p + (1 - θ) * M ^ p := by
      calc b ^ p ≤ (θ * m + (1 - θ) * M) ^ p := Real.rpow_le_rpow hb_nn hb_le_comb hp0.le
        _ ≤ θ * m ^ p + (1 - θ) * M ^ p := by
          have h := (convexOn_rpow hp.le).2 hm_nn (hm_nn.trans hm_lt_M.le)
            hθ_pos.le h1θ_pos.le (by ring)
          simpa only [smul_eq_mul] using h
    linarith

/-- **No-wraparound span bound from 2-cyclical monotonicity.**
If `S ⊆ AddCircle (2 * π) × AddCircle (2 * π)` is cyclically monotone for `dist ^ p` (`1 < p`),
then the unfolded second coordinates of any two points in `S` differ by at most `2 * π`. -/
theorem no_span_gt_two_pi_of_cyclicallyMonotone
    {p : ℝ} (hp : 1 < p) {S : Set (AddCircle (2 * π) × AddCircle (2 * π))}
    (hcm : TauCeti.IsCyclicallyMonotone
      (fun z : AddCircle (2 * π) × AddCircle (2 * π) ↦ dist z.1 z.2 ^ p) S)
    {z₁ z₂ : AddCircle (2 * π) × AddCircle (2 * π)} (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) :
    (unfoldCirclePair z₂).2 - (unfoldCirclePair z₁).2 ≤ 2 * π := by
  by_contra hgt
  push Not at hgt
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨hx₁_mem, hx₁_coe, hy₁_coe, hd₁, _⟩ := unfoldCirclePair_properties z₁
  obtain ⟨hx₂_mem, hx₂_coe, hy₂_coe, hd₂, _⟩ := unfoldCirclePair_properties z₂
  let x₁ := (unfoldCirclePair z₁).1
  let y₁ := (unfoldCirclePair z₁).2
  let x₂ := (unfoldCirclePair z₂).1
  let y₂ := (unfoldCirclePair z₂).2
  change 2 * π < y₂ - y₁ at hgt
  let A := x₁ + 2 * π - y₂
  let B := x₂ - 2 * π - y₁
  have hA_lt : A < |x₁ - y₁| := by dsimp only [A]; linarith [le_abs_self (x₁ - y₁)]
  have hA_gt : -|x₂ - y₂| < A := by
    dsimp only [A]; linarith [neg_le_abs (x₂ - y₂), hx₁_mem.1, hx₂_mem.2]
  have hB_lt : B < |x₁ - y₁| := by
    dsimp only [B]; linarith [le_abs_self (x₁ - y₁), hx₁_mem.1, hx₂_mem.2]
  have hB_gt : -|x₂ - y₂| < B := by dsimp only [B]; linarith [neg_le_abs (x₂ - y₂)]
  have hAB_sum : |A| + |B| ≤ |x₁ - y₁| + |x₂ - y₂| := by
    rcases le_or_gt 0 A with hA0 | hA0 <;> rcases le_or_gt 0 B with hB0 | hB0
    · rw [abs_of_nonneg hA0, abs_of_nonneg hB0]
      have hsum : A + B = (x₁ - y₁) + (x₂ - y₂) := by dsimp only [A, B]; ring
      linarith [le_abs_self (x₁ - y₁), le_abs_self (x₂ - y₂)]
    · rw [abs_of_nonneg hA0, abs_of_neg hB0]; linarith
    · rw [abs_of_neg hA0, abs_of_nonneg hB0]; linarith
    · rw [abs_of_neg hA0, abs_of_neg hB0]
      have hsum : -A + -B = -(x₁ - y₁) + -(x₂ - y₂) := by dsimp only [A, B]; ring
      linarith [neg_le_abs (x₁ - y₁), neg_le_abs (x₂ - y₂)]
  have hA_lt_M : |A| < max |x₁ - y₁| |x₂ - y₂| := by
    rw [abs_lt]; exact ⟨by linarith [le_max_right |x₁ - y₁| |x₂ - y₂|],
      hA_lt.trans_le (le_max_left _ _)⟩
  have hB_lt_M : |B| < max |x₁ - y₁| |x₂ - y₂| := by
    rw [abs_lt]; exact ⟨by linarith [le_max_right |x₁ - y₁| |x₂ - y₂|],
      hB_lt.trans_le (le_max_left _ _)⟩
  have hAB_rpow : |A| ^ p + |B| ^ p < |x₁ - y₁| ^ p + |x₂ - y₂| ^ p :=
    rpow_add_rpow_lt_of_sum_le_of_max_lt hp (abs_nonneg _) (abs_nonneg _)
      (abs_nonneg _) (abs_nonneg _) hAB_sum hA_lt_M hB_lt_M
  have hd_cross1 : dist z₁.1 z₂.2 ≤ |A| := by
    rw [← hx₁_coe, ← hy₂_coe]
    have h := dist_coe_addCircle_le_abs_sub_int x₁ y₂ (-1)
    have hrew : x₁ - y₂ - 2 * π * ((-1 : ℤ) : ℝ) = A := by dsimp only [A]; push_cast; ring
    rwa [hrew] at h
  have hd_cross2 : dist z₂.1 z₁.2 ≤ |B| := by
    rw [← hx₂_coe, ← hy₁_coe]
    have h := dist_coe_addCircle_le_abs_sub_int x₂ y₁ 1
    have hrew : x₂ - y₁ - 2 * π * ((1 : ℤ) : ℝ) = B := by dsimp only [B]; push_cast; ring
    rwa [hrew] at h
  have hswap := hcm.add_le_add_swap hz₁ hz₂
  dsimp only at hswap
  have h1 : dist z₁.1 z₂.2 ^ p ≤ |A| ^ p := Real.rpow_le_rpow dist_nonneg hd_cross1 hp0.le
  have h2 : dist z₂.1 z₁.2 ^ p ≤ |B| ^ p := Real.rpow_le_rpow dist_nonneg hd_cross2 hp0.le
  rw [← hd₁, ← hd₂] at hswap
  linarith

end Papers.arxiv_2510_18367
