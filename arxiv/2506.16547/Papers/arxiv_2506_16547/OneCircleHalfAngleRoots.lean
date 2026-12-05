module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Giblin, Alexander Wettig, "Envelopes
   of lines, unfoldings and breaking symmetry", arXiv:2506.16547,
   https://arxiv.org/abs/2506.16547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Half-Angle Root Count for One-Circle Self-Crossings (`OneCircleHalfAngleRoots`)

Analytical root-counting step for Theorem 2.1(iii) (`\label{th}(iii)`) of Giblin and Wettig
(`arXiv:2506.16547`): for coprime integers $2 \le p < q$, the equation
$q|\sin(p\theta)| = p|\sin(q\theta)|$ with $\sin(p\theta) \ne 0$ has exactly $p - 1$ solutions
$\theta \in (0, \pi/2)$.

## Main declarations

* `Papers.arxiv_2506_16547.oneCircle_halfAngleRoots_ncard`: exact cardinality $p - 1$ of
  $\{\theta \in (0, \pi/2) \mid q|\sin(p\theta)| = p|\sin(q\theta)| \wedge \sin(p\theta) \ne 0\}$
  for coprime $2 \le p < q$.

## Source correspondence

* `Wettig-Giblin.tex` (`arXiv:2506.16547`):
  * Theorem `\label{th}`(iii) half-angle root count: `oneCircle_halfAngleRoots_ncard`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2506_16547

public section

/-! ### 1. Monotonicity of `sin x / x` and root-freeness on the initial subinterval -/

private lemma sin_sub_mul_cos_pos {x : ℝ} (hx0 : 0 < x) (hxpi : x ≤ Real.pi / 2) :
    0 < Real.sin x - x * Real.cos x := by
  let h : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hcont : ContinuousOn h (Set.Icc 0 x) := by fun_prop
  have hderiv : ∀ t ∈ Set.Ioo 0 x, HasDerivAt h (t * Real.sin t) t := by
    intro t _
    have hd : HasDerivAt h (Real.cos t - (1 * Real.cos t + t * (-Real.sin t))) t :=
      (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
    convert hd using 1
    ring
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope h (fun t ↦ t * Real.sin t) hx0 hcont hderiv
  have h0 : h 0 = 0 := by simp [h]
  rw [h0, sub_zero, sub_zero] at hslope
  have hc_pos : 0 < c * Real.sin c :=
    mul_pos hc.1 (Real.sin_pos_of_pos_of_lt_pi hc.1 (by linarith [hc.2, hxpi, Real.pi_pos]))
  have hx_eq : h x = (c * Real.sin c) * x := (div_eq_iff (ne_of_gt hx0)).mp hslope.symm
  dsimp [h] at hx_eq
  rw [hx_eq]
  exact mul_pos hc_pos hx0

private lemma sin_div_strictAntiOn :
    StrictAntiOn (fun x : ℝ ↦ Real.sin x / x) (Set.Ioc (0 : ℝ) (Real.pi / 2)) := by
  intro u hu v hv huv
  let f : ℝ → ℝ := fun t ↦ Real.sin t / t
  have hcont : ContinuousOn f (Set.Icc u v) := by
    intro t ht
    exact Real.differentiableAt_sin.continuousAt.continuousWithinAt.div
      continuousAt_id.continuousWithinAt (ne_of_gt (lt_of_lt_of_le hu.1 ht.1))
  have hderiv : ∀ t ∈ Set.Ioo u v,
      HasDerivAt f ((Real.cos t * t - Real.sin t * 1) / t ^ 2) t := by
    intro t ht
    exact (Real.hasDerivAt_sin t).div (hasDerivAt_id t) (ne_of_gt (lt_trans hu.1 ht.1))
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope f
      (fun t ↦ (Real.cos t * t - Real.sin t * 1) / t ^ 2) huv hcont hderiv
  have hc_pos : 0 < c := lt_trans hu.1 hc.1
  have hc_le : c ≤ Real.pi / 2 := le_of_lt (lt_of_lt_of_le hc.2 hv.2)
  have hnum_neg : Real.cos c * c - Real.sin c * 1 < 0 := by
    have := sin_sub_mul_cos_pos hc_pos hc_le
    linarith
  have hd_neg : (Real.cos c * c - Real.sin c * 1) / c ^ 2 < 0 :=
    div_neg_of_neg_of_pos hnum_neg (sq_pos_of_ne_zero (ne_of_gt hc_pos))
  have hdiff_neg : f v - f u < 0 := by
    have := (div_eq_iff (ne_of_gt (sub_pos.mpr huv))).mp hslope.symm
    rw [this]
    exact mul_neg_of_neg_of_pos hd_neg (sub_pos.mpr huv)
  dsimp [f] at hdiff_neg
  linarith

private lemma oneCircle_subinterval_zero_pos {p q : ℕ} (hp : 0 < p) (hpq : p < q)
    {u : ℝ} (hu0 : 0 < u) (hupi : u ≤ Real.pi / 2) :
    0 < (q : ℝ) * Real.sin u - (p : ℝ) * |Real.sin (((q : ℝ) / p) * u)| := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (lt_trans hp hpq)
  have hp_lt_q : (p : ℝ) < q := Nat.cast_lt.mpr hpq
  set c : ℝ := (p : ℝ) / q * (Real.pi / 2)
  have hc0 : 0 < c := mul_pos (div_pos hp_pos hq_pos) (half_pos Real.pi_pos)
  have hc_lt : c < Real.pi / 2 := by
    have h1 : (p : ℝ) / q < 1 := (div_lt_one hq_pos).mpr hp_lt_q
    have hpi_pos : 0 < Real.pi / 2 := half_pos Real.pi_pos
    calc (p : ℝ) / q * (Real.pi / 2) < 1 * (Real.pi / 2) :=
          mul_lt_mul_of_pos_right h1 hpi_pos
      _ = Real.pi / 2 := one_mul _
  have hc_key : (p : ℝ) < (q : ℝ) * Real.sin c := by
    have hdiv : Real.sin (Real.pi / 2) / (Real.pi / 2) < Real.sin c / c :=
      sin_div_strictAntiOn ⟨hc0, le_of_lt hc_lt⟩ ⟨half_pos Real.pi_pos, le_rfl⟩ hc_lt
    rw [Real.sin_pi_div_two] at hdiv
    have h1 : 1 * c < Real.sin c * (Real.pi / 2) :=
      (div_lt_div_iff₀ (half_pos Real.pi_pos) hc0).mp hdiv
    have h2 : (q : ℝ) * c = (p : ℝ) * (Real.pi / 2) := by
      dsimp [c]; field_simp [ne_of_gt hq_pos]
    nlinarith [Real.pi_pos]
  by_cases huc : u ≤ c
  · set v : ℝ := ((q : ℝ) / p) * u
    have hv_pos : 0 < v := mul_pos (div_pos hq_pos hp_pos) hu0
    have hv_le : v ≤ Real.pi / 2 := by
      have : ((q : ℝ) / p) * c = Real.pi / 2 := by
        dsimp [c]; field_simp [ne_of_gt hp_pos, ne_of_gt hq_pos]
      nlinarith [div_pos hq_pos hp_pos]
    have huv : u < v := by
      have h1 : 1 < (q : ℝ) / p := (one_lt_div hp_pos).mpr hp_lt_q
      nlinarith
    have hdiv : Real.sin v / v < Real.sin u / u :=
      sin_div_strictAntiOn ⟨hu0, le_trans (le_of_lt huv) hv_le⟩ ⟨hv_pos, hv_le⟩ huv
    have h1 : Real.sin v * u < Real.sin u * v := (div_lt_div_iff₀ hv_pos hu0).mp hdiv
    have h2 : (p : ℝ) * v = (q : ℝ) * u := by
      dsimp [v]; field_simp [ne_of_gt hp_pos]
    have hsin_v_nonneg : 0 ≤ Real.sin v :=
      Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hv_pos) (by linarith [Real.pi_pos])
    rw [abs_of_nonneg hsin_v_nonneg]
    have h3 : (p : ℝ) * Real.sin v * u < (q : ℝ) * Real.sin u * u := by
      calc (p : ℝ) * Real.sin v * u = (p : ℝ) * (Real.sin v * u) := by ring
        _ < (p : ℝ) * (Real.sin u * v) := mul_lt_mul_of_pos_left h1 hp_pos
        _ = ((p : ℝ) * v) * Real.sin u := by ring
        _ = (q : ℝ) * Real.sin u * u := by rw [h2]; ring
    have h4 : (p : ℝ) * Real.sin v < (q : ℝ) * Real.sin u :=
      lt_of_mul_lt_mul_right h3 (le_of_lt hu0)
    linarith
  · push Not at huc
    have hsin_mono : Real.sin c < Real.sin u :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], le_of_lt hc_lt⟩
        ⟨by linarith [Real.pi_pos], hupi⟩ huc
    have habs_le : (p : ℝ) * |Real.sin (((q : ℝ) / p) * u)| ≤ (p : ℝ) := by
      nlinarith [Real.abs_sin_le_one (((q : ℝ) / p) * u)]
    nlinarith

/-! ### 2. Unique root per half-subinterval via IVT and strict derivative at roots -/

private noncomputable def subintervalGap (p q j : ℕ) (u : ℝ) : ℝ :=
  (q : ℝ) * Real.sin u -
    (p : ℝ) * |Real.sin (((j : ℝ) * q * Real.pi + (q : ℝ) * u) / p)|

private lemma continuous_subintervalGap (p q j : ℕ) :
    Continuous (subintervalGap p q j) := by
  unfold subintervalGap
  refine (continuous_const.mul Real.continuous_sin).sub (continuous_const.mul ?_)
  exact continuous_abs.comp (Real.continuous_sin.comp (by continuity))

private lemma hasDerivAt_subintervalGap_of_sin_ne_zero {p q j : ℕ} (hp : 0 < p) {r : ℝ}
    (hsin : Real.sin (((j : ℝ) * q * Real.pi + (q : ℝ) * r) / p) ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      HasDerivAt (subintervalGap p q j)
        ((q : ℝ) * (Real.cos r - s * Real.cos (((j : ℝ) * q * Real.pi + (q : ℝ) * r) / p))) r := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  set φ : ℝ → ℝ := fun u ↦ ((j : ℝ) * q * Real.pi + (q : ℝ) * u) / p
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ ((q : ℝ) / p) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ ↦ (j : ℝ) * q * Real.pi + (q : ℝ) * t)
        (0 + (q : ℝ) * 1) u :=
      (hasDerivAt_const u ((j : ℝ) * q * Real.pi)).add ((hasDerivAt_id u).const_mul (q : ℝ))
    convert h1.div_const (p : ℝ) using 1
    ring
  rcases lt_trichotomy (Real.sin (φ r)) 0 with hneg | hzero | hpos
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have hev : ∀ᶠ u in nhds r, Real.sin (φ u) < 0 :=
      (Real.continuous_sin.comp (by continuity : Continuous φ)).continuousAt.eventually
        (gt_mem_nhds hneg)
    have hcongr : subintervalGap p q j =ᶠ[nhds r]
        fun u ↦ (q : ℝ) * Real.sin u + (p : ℝ) * Real.sin (φ u) := by
      filter_upwards [hev] with u hu
      simp only [subintervalGap, φ, abs_of_neg hu]
      ring
    have hd1 : HasDerivAt (fun u ↦ (q : ℝ) * Real.sin u) ((q : ℝ) * Real.cos r) r :=
      (Real.hasDerivAt_sin r).const_mul (q : ℝ)
    have hd2 : HasDerivAt (fun u ↦ (p : ℝ) * Real.sin (φ u))
        ((p : ℝ) * (Real.cos (φ r) * ((q : ℝ) / p))) r :=
      ((Real.hasDerivAt_sin (φ r)).comp r (hφ_deriv r)).const_mul (p : ℝ)
    have hd := (hd1.add hd2).congr_of_eventuallyEq hcongr
    have hval : (q : ℝ) * Real.cos r + (p : ℝ) * (Real.cos (φ r) * ((q : ℝ) / p)) =
        (q : ℝ) * (Real.cos r - -1 * Real.cos (φ r)) := by
      field_simp [hp0]; ring
    rwa [hval] at hd
  · exact False.elim (hsin hzero)
  · refine ⟨1, Or.inl rfl, ?_⟩
    have hev : ∀ᶠ u in nhds r, 0 < Real.sin (φ u) :=
      (Real.continuous_sin.comp (by continuity : Continuous φ)).continuousAt.eventually
        (lt_mem_nhds hpos)
    have hcongr : subintervalGap p q j =ᶠ[nhds r]
        fun u ↦ (q : ℝ) * Real.sin u - (p : ℝ) * Real.sin (φ u) := by
      filter_upwards [hev] with u hu
      simp only [subintervalGap, φ, abs_of_pos hu]
    have hd1 : HasDerivAt (fun u ↦ (q : ℝ) * Real.sin u) ((q : ℝ) * Real.cos r) r :=
      (Real.hasDerivAt_sin r).const_mul (q : ℝ)
    have hd2 : HasDerivAt (fun u ↦ (p : ℝ) * Real.sin (φ u))
        ((p : ℝ) * (Real.cos (φ r) * ((q : ℝ) / p))) r :=
      ((Real.hasDerivAt_sin (φ r)).comp r (hφ_deriv r)).const_mul (p : ℝ)
    have hd := (hd1.sub hd2).congr_of_eventuallyEq hcongr
    have hval : (q : ℝ) * Real.cos r - (p : ℝ) * (Real.cos (φ r) * ((q : ℝ) / p)) =
        (q : ℝ) * (Real.cos r - 1 * Real.cos (φ r)) := by
      field_simp [hp0]
    rwa [hval] at hd

private lemma subintervalGap_deriv_pos_at_root {p q j : ℕ} (hp : 0 < p) (hpq : p < q)
    {r : ℝ} (hr0 : 0 < r) (hrpi : r < Real.pi / 2)
    (hroot : subintervalGap p q j r = 0) :
    ∃ d > 0, HasDerivAt (subintervalGap p q j) d r := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (lt_trans hp hpq)
  have hp_lt_q : (p : ℝ) < q := Nat.cast_lt.mpr hpq
  set φ : ℝ := ((j : ℝ) * q * Real.pi + (q : ℝ) * r) / p
  have hsin_r : 0 < Real.sin r :=
    Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith [Real.pi_pos])
  have hcos_r : 0 < Real.cos r :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hrpi⟩
  have hsin_eq : (p : ℝ) * |Real.sin φ| = (q : ℝ) * Real.sin r := by
    have : (q : ℝ) * Real.sin r - (p : ℝ) * |Real.sin φ| = 0 := hroot
    linarith
  have hsin_φ_ne : Real.sin φ ≠ 0 := by
    intro h0
    rw [h0, abs_zero, mul_zero] at hsin_eq
    nlinarith
  obtain ⟨s, hs, hd⟩ := hasDerivAt_subintervalGap_of_sin_ne_zero hp hsin_φ_ne
  have hcos_lt : |Real.cos φ| < Real.cos r := by
    have hsq1 : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
    have hsq2 : Real.sin r ^ 2 + Real.cos r ^ 2 = 1 := Real.sin_sq_add_cos_sq r
    have habs_sq : (p : ℝ) ^ 2 * Real.sin φ ^ 2 = (q : ℝ) ^ 2 * Real.sin r ^ 2 := by
      have := congrArg (fun x ↦ x ^ 2) hsin_eq
      simpa [mul_pow, sq_abs] using this
    have hp_sq_lt : (p : ℝ) ^ 2 < (q : ℝ) ^ 2 := by nlinarith
    have hsin_r_sq : 0 < Real.sin r ^ 2 := sq_pos_of_ne_zero (ne_of_gt hsin_r)
    have hsin_gt : Real.sin r ^ 2 < Real.sin φ ^ 2 := by
      have : (p : ℝ) ^ 2 * Real.sin r ^ 2 < (p : ℝ) ^ 2 * Real.sin φ ^ 2 := by
        nlinarith
      exact lt_of_mul_lt_mul_left this (sq_nonneg _)
    have hcos_sq : Real.cos φ ^ 2 < Real.cos r ^ 2 := by linarith
    have habs_cos : |Real.cos φ| ^ 2 < Real.cos r ^ 2 := by simpa [sq_abs] using hcos_sq
    nlinarith [abs_nonneg (Real.cos φ)]
  have hs_bound : s * Real.cos φ ≤ |Real.cos φ| := by
    rcases hs with rfl | rfl
    · simpa using le_abs_self (Real.cos φ)
    · simpa using neg_le_abs (Real.cos φ)
  refine ⟨(q : ℝ) * (Real.cos r - s * Real.cos φ), ?_, hd⟩
  exact mul_pos hq_pos (by linarith)

private lemma subintervalGap_deriv_neg_at_root {p q j : ℕ} (hp : 0 < p) (hpq : p < q)
    {r : ℝ} (hrpi : Real.pi / 2 < r) (hr2 : r < Real.pi)
    (hroot : subintervalGap p q j r = 0) :
    ∃ d < 0, HasDerivAt (subintervalGap p q j) d r := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (lt_trans hp hpq)
  have hp_lt_q : (p : ℝ) < q := Nat.cast_lt.mpr hpq
  set φ : ℝ := ((j : ℝ) * q * Real.pi + (q : ℝ) * r) / p
  have hsin_r : 0 < Real.sin r :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hr2
  have hcos_r : Real.cos r < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hrpi (by linarith [Real.pi_pos])
  have hsin_eq : (p : ℝ) * |Real.sin φ| = (q : ℝ) * Real.sin r := by
    have : (q : ℝ) * Real.sin r - (p : ℝ) * |Real.sin φ| = 0 := hroot
    linarith
  have hsin_φ_ne : Real.sin φ ≠ 0 := by
    intro h0
    rw [h0, abs_zero, mul_zero] at hsin_eq
    nlinarith
  obtain ⟨s, hs, hd⟩ := hasDerivAt_subintervalGap_of_sin_ne_zero hp hsin_φ_ne
  have hcos_lt : |Real.cos φ| < -Real.cos r := by
    have hsq1 : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
    have hsq2 : Real.sin r ^ 2 + Real.cos r ^ 2 = 1 := Real.sin_sq_add_cos_sq r
    have habs_sq : (p : ℝ) ^ 2 * Real.sin φ ^ 2 = (q : ℝ) ^ 2 * Real.sin r ^ 2 := by
      have := congrArg (fun x ↦ x ^ 2) hsin_eq
      simpa [mul_pow, sq_abs] using this
    have hp_sq_lt : (p : ℝ) ^ 2 < (q : ℝ) ^ 2 := by nlinarith
    have hsin_r_sq : 0 < Real.sin r ^ 2 := sq_pos_of_ne_zero (ne_of_gt hsin_r)
    have hsin_gt : Real.sin r ^ 2 < Real.sin φ ^ 2 := by
      have : (p : ℝ) ^ 2 * Real.sin r ^ 2 < (p : ℝ) ^ 2 * Real.sin φ ^ 2 := by
        nlinarith
      exact lt_of_mul_lt_mul_left this (sq_nonneg _)
    have hcos_sq : Real.cos φ ^ 2 < Real.cos r ^ 2 := by linarith
    have habs_cos : |Real.cos φ| ^ 2 < (-Real.cos r) ^ 2 := by
      simpa [sq_abs] using hcos_sq
    nlinarith [abs_nonneg (Real.cos φ)]
  have hs_bound : -|Real.cos φ| ≤ s * Real.cos φ := by
    rcases hs with rfl | rfl
    · simpa using neg_abs_le (Real.cos φ)
    · have := le_abs_self (Real.cos φ); linarith
  refine ⟨(q : ℝ) * (Real.cos r - s * Real.cos φ), ?_, hd⟩
  exact mul_neg_of_pos_of_neg hq_pos (by linarith)

private lemma at_most_one_root_of_deriv_pos {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hderiv : ∀ r ∈ Set.Ioo a b, f r = 0 → ∃ d > 0, HasDerivAt f d r) :
    ∀ r₁ ∈ Set.Ioo a b, ∀ r₂ ∈ Set.Ioo a b, f r₁ = 0 → f r₂ = 0 → r₁ = r₂ := by
  suffices hlt : ∀ r₁ ∈ Set.Ioo a b, ∀ r₂ ∈ Set.Ioo a b,
      r₁ < r₂ → f r₁ = 0 → f r₂ = 0 → False by
    intro r₁ hr₁ r₂ hr₂ h1 h2
    rcases lt_trichotomy r₁ r₂ with h | rfl | h
    · exact False.elim (hlt r₁ hr₁ r₂ hr₂ h h1 h2)
    · rfl
    · exact False.elim (hlt r₂ hr₂ r₁ hr₁ h h2 h1)
  intro r₁ hr₁ r₂ hr₂ hr12 h1 h2
  let Z : Set ℝ := {x ∈ Set.Ioc r₁ r₂ | f x = 0}
  have hZ_ne : Z.Nonempty := ⟨r₂, ⟨hr12, le_rfl⟩, h2⟩
  have hZ_bdd : BddBelow Z := ⟨r₁, fun x hx ↦ le_of_lt hx.1.1⟩
  let r₀ : ℝ := sInf Z
  have hr₀_ge : r₁ ≤ r₀ := le_csInf hZ_ne (fun x hx ↦ le_of_lt hx.1.1)
  have hr₀_le : r₀ ≤ r₂ := csInf_le hZ_bdd ⟨⟨hr12, le_rfl⟩, h2⟩
  have hZ_closed : IsClosed {x ∈ Set.Icc r₁ r₂ | f x = 0} :=
    isClosed_Icc.inter (isClosed_eq hf continuous_const)
  obtain ⟨u, _, hu_tend, hu_mem⟩ := exists_seq_tendsto_sInf hZ_ne hZ_bdd
  have hr₀_mem_Icc : r₀ ∈ {x ∈ Set.Icc r₁ r₂ | f x = 0} :=
    hZ_closed.mem_of_tendsto hu_tend
      (Filter.Eventually.of_forall fun n ↦
        ⟨⟨le_of_lt (hu_mem n).1.1, (hu_mem n).1.2⟩, (hu_mem n).2⟩)
  have hf_r₀ : f r₀ = 0 := hr₀_mem_Icc.2
  obtain ⟨d₁, hd₁_pos, hd₁⟩ := hderiv r₁ hr₁ h1
  have htend₁ :=
    Metric.tendsto_nhdsWithin_nhds.mp hd₁.tendsto_slope_zero (d₁ / 2) (half_pos hd₁_pos)
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := htend₁
  have hright_pos : ∀ x : ℝ, r₁ < x → x - r₁ < ε₁ → 0 < f x := by
    intro x hgt hlt_eps
    have ht0 : 0 < x - r₁ := sub_pos.mpr hgt
    have hmem : x - r₁ ∈ ({0} : Set ℝ)ᶜ := ne_of_gt ht0
    have hdist : dist (x - r₁) 0 < ε₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact hlt_eps
    have hsl := hε₁ hmem hdist
    simp only [smul_eq_mul, add_sub_cancel, h1, sub_zero, Real.dist_eq, abs_lt] at hsl
    have hpos_div : 0 < (x - r₁)⁻¹ * f x := by linarith [hsl.1]
    have : 0 < (x - r₁) * ((x - r₁)⁻¹ * f x) := mul_pos ht0 hpos_div
    rwa [mul_inv_cancel_left₀ (ne_of_gt ht0)] at this
  have hr₀_gt : r₁ < r₀ := by
    by_contra hle
    have heq : r₀ = r₁ := le_antisymm (not_lt.mp hle) hr₀_ge
    have hlt_inf : sInf Z < r₁ + min ε₁ (r₂ - r₁) := by
      have : r₁ < r₁ + min ε₁ (r₂ - r₁) := by linarith [lt_min hε₁_pos (sub_pos.mpr hr12)]
      linarith [show sInf Z = r₁ from heq]
    obtain ⟨z, hz, hz_lt⟩ := (csInf_lt_iff hZ_bdd hZ_ne).mp hlt_inf
    have hlt_eps : z - r₁ < ε₁ := by
      have h1' : min ε₁ (r₂ - r₁) ≤ ε₁ := min_le_left _ _
      linarith
    have := hright_pos z hz.1.1 hlt_eps
    linarith [hz.2]
  have hno_zero_Ioo : ∀ x ∈ Set.Ioo r₁ r₀, f x ≠ 0 := by
    intro x hx hfx
    have hxZ : x ∈ Z := ⟨⟨hx.1, le_trans (le_of_lt hx.2) hr₀_le⟩, hfx⟩
    linarith [csInf_le hZ_bdd hxZ, hx.2]
  obtain ⟨d₀, hd₀_pos, hd₀⟩ :=
    hderiv r₀ ⟨lt_trans hr₁.1 hr₀_gt, lt_of_le_of_lt hr₀_le hr₂.2⟩ hf_r₀
  have htend₀ :=
    Metric.tendsto_nhdsWithin_nhds.mp hd₀.tendsto_slope_zero (d₀ / 2) (half_pos hd₀_pos)
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := htend₀
  have hleft_neg : ∀ x : ℝ, x < r₀ → r₀ - x < ε₀ → f x < 0 := by
    intro x hlt_x hlt_eps
    have ht0 : x - r₀ < 0 := sub_neg.mpr hlt_x
    have hmem : x - r₀ ∈ ({0} : Set ℝ)ᶜ := ne_of_lt ht0
    have hdist : dist (x - r₀) 0 < ε₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg ht0]; linarith
    have hsl := hε₀ hmem hdist
    simp only [smul_eq_mul, add_sub_cancel, hf_r₀, sub_zero, Real.dist_eq, abs_lt] at hsl
    have hpos_div : 0 < (x - r₀)⁻¹ * f x := by linarith [hsl.1]
    have : (x - r₀) * ((x - r₀)⁻¹ * f x) < 0 := mul_neg_of_neg_of_pos ht0 hpos_div
    rwa [mul_inv_cancel_left₀ (ne_of_lt ht0)] at this
  let δ := min (min ε₁ ε₀) ((r₀ - r₁) / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min hε₁_pos hε₀_pos) (half_pos (sub_pos.mpr hr₀_gt))
  let x₁ := r₁ + δ / 2
  let x₂ := r₀ - δ / 2
  have hx₁_pos : 0 < f x₁ := by
    apply hright_pos x₁ (by dsimp [x₁]; linarith)
    dsimp [x₁]
    have h1' : min (min ε₁ ε₀) ((r₀ - r₁) / 2) ≤ min ε₁ ε₀ := min_le_left _ _
    have h2' : min ε₁ ε₀ ≤ ε₁ := min_le_left _ _
    linarith
  have hx₂_neg : f x₂ < 0 := by
    apply hleft_neg x₂ (by dsimp [x₂]; linarith)
    dsimp [x₂]
    have h1' : min (min ε₁ ε₀) ((r₀ - r₁) / 2) ≤ min ε₁ ε₀ := min_le_left _ _
    have h2' : min ε₁ ε₀ ≤ ε₀ := min_le_right _ _
    linarith
  have hx₁₂ : x₁ ≤ x₂ := by
    dsimp [x₁, x₂]
    have h1' : min (min ε₁ ε₀) ((r₀ - r₁) / 2) ≤ (r₀ - r₁) / 2 := min_le_right _ _
    linarith
  obtain ⟨z, hz_mem, hfz⟩ := intermediate_value_Icc' hx₁₂ hf.continuousOn
    ⟨le_of_lt hx₂_neg, le_of_lt hx₁_pos⟩
  apply hno_zero_Ioo z ⟨?_, ?_⟩ hfz
  · dsimp [x₁] at hz_mem; linarith [hz_mem.1]
  · dsimp [x₂] at hz_mem; linarith [hz_mem.2]

private lemma at_most_one_root_of_deriv_neg {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hderiv : ∀ r ∈ Set.Ioo a b, f r = 0 → ∃ d < 0, HasDerivAt f d r) :
    ∀ r₁ ∈ Set.Ioo a b, ∀ r₂ ∈ Set.Ioo a b, f r₁ = 0 → f r₂ = 0 → r₁ = r₂ := by
  intro r₁ hr₁ r₂ hr₂ h1 h2
  refine at_most_one_root_of_deriv_pos hf.neg (fun r hr hfr ↦ ?_) r₁ hr₁ r₂ hr₂
    (by simp [h1]) (by simp [h2])
  obtain ⟨d, hd_neg, hd⟩ := hderiv r hr (by simpa using hfr)
  exact ⟨-d, neg_pos.mpr hd_neg, hd.neg⟩

private lemma subintervalGap_mid_pos {p q j : ℕ} (hp : 0 < p) (hpq : p < q) :
    0 < subintervalGap p q j (Real.pi / 2) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hp_lt_q : (p : ℝ) < q := Nat.cast_lt.mpr hpq
  unfold subintervalGap
  rw [Real.sin_pi_div_two]
  nlinarith [Real.abs_sin_le_one (((j : ℝ) * q * Real.pi + (q : ℝ) * (Real.pi / 2)) / p)]

private lemma subintervalGap_endpoint_neg {p q k : ℕ} (hp : 0 < p) (hcop : Nat.Coprime p q)
    (hk0 : 0 < k) (hkp : k < p) :
    subintervalGap p q k 0 < 0 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  unfold subintervalGap
  rw [Real.sin_zero, mul_zero, zero_sub, add_zero]
  have hsin_ne : Real.sin (((k : ℝ) * q * Real.pi) / p) ≠ 0 := by
    intro h0
    rw [Real.sin_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    have hp0 : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
    have heq_real : (k : ℝ) * q * Real.pi = (n : ℝ) * Real.pi * p := by
      have := (div_eq_iff hp0).mp hn.symm
      linarith
    have heq_real' : ((k * q : ℕ) : ℝ) = ((n * (p : ℤ) : ℤ) : ℝ) := by
      have := mul_right_cancel₀ Real.pi_ne_zero
        (by linarith : ((k : ℝ) * q) * Real.pi = ((n : ℝ) * p) * Real.pi)
      push_cast; linarith
    have heq_int : ((k * q : ℕ) : ℤ) = n * (p : ℤ) := Int.cast_inj.mp heq_real'
    have hdvd : (p : ℤ) ∣ ((k * q : ℕ) : ℤ) := ⟨n, by linarith⟩
    have hdvd_nat : p ∣ k * q := Int.ofNat_dvd.mp hdvd
    have hdvd_k : p ∣ k := hcop.dvd_of_dvd_mul_right hdvd_nat
    exact Nat.not_dvd_of_pos_of_lt hk0 hkp hdvd_k
  exact neg_lt_zero.mpr (mul_pos hp_pos (abs_pos.mpr hsin_ne))

private lemma subintervalGap_pi_neg {p q j : ℕ} (hp : 0 < p) (hcop : Nat.Coprime p q)
    (hjp : j + 1 < p) :
    subintervalGap p q j Real.pi < 0 := by
  have heq : subintervalGap p q j Real.pi = subintervalGap p q (j + 1) 0 := by
    unfold subintervalGap
    rw [Real.sin_pi, Real.sin_zero]
    congr 2
    push_cast
    ring_nf
  rw [heq]
  exact subintervalGap_endpoint_neg hp hcop (Nat.succ_pos j) hjp

private lemma subintervalGap_zero_no_left_root {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), subintervalGap p q 0 u ≠ 0 := by
  intro u hu h0
  have hpos := oneCircle_subinterval_zero_pos hp hpq hu.1 (le_of_lt hu.2)
  have heq : subintervalGap p q 0 u =
      (q : ℝ) * Real.sin u - (p : ℝ) * |Real.sin (((q : ℝ) / p) * u)| := by
    unfold subintervalGap
    congr 2
    ring_nf
  linarith

/-- For coprime integers $2 \le p < q$, the equation $q|\sin(p\theta)| = p|\sin(q\theta)|$ with
$\sin(p\theta) \ne 0$ has exactly $p - 1$ solutions $\theta \in (0, \pi/2)$. -/
theorem oneCircle_halfAngleRoots_ncard {p q : ℕ} (hp2 : 2 ≤ p) (hpq : p < q)
    (hcop : Nat.Coprime p q) :
    {θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) |
      (q : ℝ) * |Real.sin ((p : ℝ) * θ)| = (p : ℝ) * |Real.sin ((q : ℝ) * θ)| ∧
        Real.sin ((p : ℝ) * θ) ≠ 0}.ncard = p - 1 := by
  have hp : 0 < p := lt_of_lt_of_le Nat.zero_lt_two hp2
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  let Θ : Set ℝ := {θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) |
    (q : ℝ) * |Real.sin ((p : ℝ) * θ)| = (p : ℝ) * |Real.sin ((q : ℝ) * θ)| ∧
      Real.sin ((p : ℝ) * θ) ≠ 0}
  change Θ.ncard = p - 1
  let valid : ℕ × Bool → Prop := fun js ↦
    (js.1 = 0 ∧ js.2 = false) ∨
    (1 ≤ js.1 ∧ js.1 < p / 2) ∨
    (p % 2 = 1 ∧ js.1 = p / 2 ∧ js.2 = true)
  let V : Set (ℕ × Bool) := {js | valid js}
  have hV_card : V.ncard = p - 1 := by
    have hV_eq : V =
        {(0, false)} ∪
        ((Finset.Ico 1 (p / 2) : Set ℕ) ×ˢ (Set.univ : Set Bool)) ∪
        (if p % 2 = 1 then {(p / 2, true)} else ∅) := by
      ext ⟨j, s⟩
      simp only [V, valid, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
        Prod.mk.injEq, Set.mem_prod, Finset.coe_Ico, Set.mem_Ico, Set.mem_univ, and_true]
      split_ifs with hodd
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq]
        constructor
        · rintro (h | h | ⟨_, h2, h3⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨h2, h3⟩
        · rintro ((h | h) | ⟨h2, h3⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨hodd, h2, h3⟩)
      · simp only [Set.mem_empty_iff_false, or_false]
        constructor
        · rintro (h | h | ⟨h1, _⟩)
          · exact Or.inl h
          · exact Or.inr h
          · exact False.elim (hodd h1)
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
    rw [hV_eq]
    have hdisj1 :
        Disjoint {(0, false)} ((Finset.Ico 1 (p / 2) : Set ℕ) ×ˢ (Set.univ : Set Bool)) := by
      rw [Set.disjoint_left]
      intro ⟨j, s⟩ h1 h2
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h1
      simp only [Set.mem_prod, Finset.coe_Ico, Set.mem_Ico] at h2
      omega
    have hdisj2 :
        Disjoint ({(0, false)} ∪ ((Finset.Ico 1 (p / 2) : Set ℕ) ×ˢ (Set.univ : Set Bool)))
          (if p % 2 = 1 then {(p / 2, true)} else ∅) := by
      split_ifs with hodd
      · rw [Set.disjoint_left]
        intro ⟨j, s⟩ h1 h2
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h2
        simp only [Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod,
          Finset.coe_Ico, Set.mem_Ico] at h1
        omega
      · exact disjoint_bot_right
    have hfin1 : ({(0, false)} : Set (ℕ × Bool)).Finite := Set.finite_singleton _
    have hfin2 : (((Finset.Ico 1 (p / 2) : Set ℕ) ×ˢ (Set.univ : Set Bool))).Finite :=
      (Finset.finite_toSet _).prod Set.finite_univ
    have hfin3 : (if p % 2 = 1 then ({(p / 2, true)} : Set (ℕ × Bool)) else ∅).Finite := by
      split_ifs <;> simp
    have hbool_univ : (Set.univ : Set Bool) = {true, false} := by
      ext b; cases b <;> simp
    have hbool_ne : (true : Bool) ≠ false := by decide
    have hbool_card : (Set.univ : Set Bool).ncard = 2 := by
      rw [hbool_univ, Set.ncard_pair hbool_ne]
    rw [Set.ncard_union_eq hdisj2 (hfin1.union hfin2) hfin3,
      Set.ncard_union_eq hdisj1 hfin1 hfin2,
      Set.ncard_singleton, Set.ncard_prod, Set.ncard_coe_finset, Nat.card_Ico, hbool_card]
    have h3 : (if p % 2 = 1 then ({(p / 2, true)} : Set (ℕ × Bool)) else ∅).ncard = p % 2 := by
      split_ifs with hodd
      · rw [Set.ncard_singleton, hodd]
      · rw [Set.ncard_empty]; omega
    rw [h3]
    omega
  have hex_unique : ∀ js ∈ V, ∃! θ ∈ Θ,
      ⌊(p : ℝ) * θ / Real.pi⌋₊ = js.1 ∧
      (js.2 = true ↔ (p : ℝ) * θ - (js.1 : ℝ) * Real.pi < Real.pi / 2) := by
    rintro ⟨j, s⟩ hjs
    have hjp_le : j ≤ p / 2 := by
      rcases hjs with ⟨hj0, _⟩ | ⟨_, h2⟩ | ⟨_, hj_eq, _⟩ <;> omega
    have hjp_lt : j < p := by omega
    have hu_ex : ∃! u : ℝ, u ∈ Set.Ioo (0 : ℝ) Real.pi ∧
        (s = true → u < Real.pi / 2) ∧ (s = false → Real.pi / 2 < u) ∧
        subintervalGap p q j u = 0 := by
      cases s
      · have hj1_lt : j + 1 < p := by
          rcases hjs with ⟨hj0, _⟩ | ⟨_, h2⟩ | ⟨_, _, h3⟩
          · omega
          · omega
          · cases h3
        have hmid := subintervalGap_mid_pos (j := j) hp hpq
        have hpi := subintervalGap_pi_neg hp hcop hj1_lt
        obtain ⟨u, hu_mem, hfu⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos])
          (continuous_subintervalGap p q j).continuousOn ⟨le_of_lt hpi, le_of_lt hmid⟩
        have hu_gt : Real.pi / 2 < u := by
          by_contra hle
          have heq : u = Real.pi / 2 := le_antisymm (not_lt.mp hle) hu_mem.1
          rw [heq] at hfu; linarith
        have hu_lt : u < Real.pi := by
          by_contra hge
          have heq : u = Real.pi := le_antisymm hu_mem.2 (not_lt.mp hge)
          rw [heq] at hfu; linarith
        refine ⟨u, ⟨⟨by linarith [Real.pi_pos], hu_lt⟩, by simp, fun _ ↦ hu_gt, hfu⟩, ?_⟩
        rintro v ⟨hv, _, hvs, hfv⟩
        exact at_most_one_root_of_deriv_neg (continuous_subintervalGap p q j)
          (fun r hr hfr ↦ subintervalGap_deriv_neg_at_root hp hpq hr.1 hr.2 hfr)
          v ⟨hvs rfl, hv.2⟩ u ⟨hu_gt, hu_lt⟩ hfv hfu
      · have hj_pos : 0 < j := by
          rcases hjs with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, hj_eq, _⟩
          · cases h2
          · exact h1
          · omega
        have h0 := subintervalGap_endpoint_neg hp hcop hj_pos hjp_lt
        have hmid := subintervalGap_mid_pos (j := j) hp hpq
        obtain ⟨u, hu_mem, hfu⟩ := intermediate_value_Icc (by linarith [Real.pi_pos])
          (continuous_subintervalGap p q j).continuousOn ⟨le_of_lt h0, le_of_lt hmid⟩
        have hu_gt : 0 < u := by
          by_contra hle
          have heq : u = 0 := le_antisymm (not_lt.mp hle) hu_mem.1
          rw [heq] at hfu; linarith
        have hu_lt : u < Real.pi / 2 := by
          by_contra hge
          have heq : u = Real.pi / 2 := le_antisymm hu_mem.2 (not_lt.mp hge)
          rw [heq] at hfu; linarith
        refine ⟨u, ⟨⟨hu_gt, by linarith [Real.pi_pos]⟩, fun _ ↦ hu_lt, by simp, hfu⟩, ?_⟩
        rintro v ⟨hv, hvs, _, hfv⟩
        exact at_most_one_root_of_deriv_pos (continuous_subintervalGap p q j)
          (fun r hr hfr ↦ subintervalGap_deriv_pos_at_root hp hpq hr.1 hr.2 hfr)
          v ⟨hv.1, hvs rfl⟩ u ⟨hu_gt, hu_lt⟩ hfv hfu
    obtain ⟨u, ⟨hu_Ioo, hus_t, hus_f, hfu⟩, hu_uniq⟩ := hu_ex
    let θ := ((j : ℝ) * Real.pi + u) / p
    have hθ_mem : θ ∈ Θ := by
      have hpθ : (p : ℝ) * θ = (j : ℝ) * Real.pi + u := by
        dsimp [θ]; field_simp [ne_of_gt hp_pos]
      have hθ0 : 0 < θ := by
        dsimp [θ]
        exact div_pos (add_pos_of_nonneg_of_pos
          (mul_nonneg (Nat.cast_nonneg j) (le_of_lt Real.pi_pos)) hu_Ioo.1) hp_pos
      have hθpi2 : θ < Real.pi / 2 := by
        rw [div_lt_div_iff₀ hp_pos two_pos]
        cases s
        · have hj1_le : (j + 1 : ℕ) ≤ p / 2 := by
            rcases hjs with ⟨hj0, _⟩ | ⟨_, h2⟩ | ⟨_, _, h3⟩
            · omega
            · omega
            · cases h3
          have h1 : ((j + 1 : ℕ) : ℝ) * 2 ≤ (p : ℝ) := by
            exact_mod_cast (by omega : (j + 1) * 2 ≤ p)
          push_cast at h1
          nlinarith [hu_Ioo.2, Real.pi_pos]
        · have h1 : (j : ℝ) * 2 + 1 ≤ (p : ℝ) := by
            rcases hjs with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, hj_eq, _⟩
            · cases h2
            · exact_mod_cast (by omega : j * 2 + 1 ≤ p)
            · simp only at hj_eq; rw [hj_eq]; exact_mod_cast (by omega : p / 2 * 2 + 1 ≤ p)
          have hu_lt := hus_t rfl
          nlinarith [Real.pi_pos]
      have hsin_p : |Real.sin ((p : ℝ) * θ)| = Real.sin u := by
        have hpθ_int : (p : ℝ) * θ = u + (j : ℤ) * Real.pi := by push_cast; linarith [hpθ]
        rw [hpθ_int, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
          one_mul, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hu_Ioo.1 hu_Ioo.2)]
      have hsin_p_ne : Real.sin ((p : ℝ) * θ) ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hsin_p
        linarith [Real.sin_pos_of_pos_of_lt_pi hu_Ioo.1 hu_Ioo.2]
      have hsin_q : |Real.sin ((q : ℝ) * θ)| =
          |Real.sin (((j : ℝ) * q * Real.pi + (q : ℝ) * u) / p)| := by
        congr 2; dsimp [θ]; ring
      refine ⟨⟨hθ0, hθpi2⟩, ?_, hsin_p_ne⟩
      rw [hsin_p, hsin_q]
      have : (q : ℝ) * Real.sin u -
          (p : ℝ) * |Real.sin (((j : ℝ) * q * Real.pi + (q : ℝ) * u) / p)| = 0 := hfu
      linarith
    have hpθ_eq : (p : ℝ) * θ = (j : ℝ) * Real.pi + u := by
      dsimp [θ]; field_simp [ne_of_gt hp_pos]
    have hfloor : ⌊(p : ℝ) * θ / Real.pi⌋₊ = j := by
      rw [Nat.floor_eq_iff (div_nonneg (mul_nonneg (le_of_lt hp_pos) (le_of_lt hθ_mem.1.1))
        (le_of_lt Real.pi_pos))]
      constructor
      · rw [le_div_iff₀ Real.pi_pos, hpθ_eq]
        linarith [hu_Ioo.1]
      · rw [div_lt_iff₀ Real.pi_pos, hpθ_eq]
        linarith [hu_Ioo.2]
    have hside : s = true ↔ (p : ℝ) * θ - (j : ℝ) * Real.pi < Real.pi / 2 := by
      have hdiff : (p : ℝ) * θ - (j : ℝ) * Real.pi = u := by linarith [hpθ_eq]
      rw [hdiff]
      cases s
      · simp; linarith [hus_f rfl]
      · simp [hus_t rfl]
    refine ⟨θ, ⟨hθ_mem, hfloor, hside⟩, ?_⟩
    rintro θ' ⟨hθ'_mem, hfloor', hside'⟩
    simp only at hfloor' hside'
    let u' := (p : ℝ) * θ' - (j : ℝ) * Real.pi
    have hu'_bounds : u' ∈ Set.Ioo (0 : ℝ) Real.pi := by
      have hf1 :=
        (Nat.floor_eq_iff (div_nonneg (mul_nonneg (le_of_lt hp_pos) (le_of_lt hθ'_mem.1.1))
          (le_of_lt Real.pi_pos))).mp hfloor'
      have hge : (j : ℝ) * Real.pi ≤ (p : ℝ) * θ' := (le_div_iff₀ Real.pi_pos).mp hf1.1
      have hlt : (p : ℝ) * θ' < ((j : ℝ) + 1) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hf1.2
      refine ⟨?_, by dsimp [u']; linarith⟩
      by_contra hle
      have heq : (p : ℝ) * θ' = (j : ℝ) * Real.pi :=
        le_antisymm (by dsimp [u'] at hle; linarith) hge
      apply hθ'_mem.2.2
      rw [heq, Real.sin_nat_mul_pi]
    have hgap' : subintervalGap p q j u' = 0 := by
      unfold subintervalGap
      have hsin_p' : |Real.sin ((p : ℝ) * θ')| = Real.sin u' := by
        have hpθ' : (p : ℝ) * θ' = u' + (j : ℤ) * Real.pi := by dsimp [u']; push_cast; ring
        rw [hpθ', Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
          one_mul, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hu'_bounds.1 hu'_bounds.2)]
      have hsin_q' : |Real.sin (((j : ℝ) * q * Real.pi + (q : ℝ) * u') / p)| =
          |Real.sin ((q : ℝ) * θ')| := by
        congr 2; dsimp [u']; field_simp [ne_of_gt hp_pos]; ring
      rw [← hsin_p', hsin_q']
      linarith [hθ'_mem.2.1]
    have hside_false : s = false → Real.pi / 2 < u' := by
      intro hs
      have hnot : ¬ u' < Real.pi / 2 := by
        intro hlt
        have := hside'.mpr hlt
        rw [hs] at this
        cases this
      have hne : u' ≠ Real.pi / 2 := by
        intro heq
        rw [heq] at hgap'
        linarith [subintervalGap_mid_pos (j := j) hp hpq]
      exact lt_of_le_of_ne (not_lt.mp hnot) hne.symm
    have hu'_eq := hu_uniq u' ⟨hu'_bounds, fun hs ↦ hside'.mp hs, hside_false, hgap'⟩
    have : (p : ℝ) * θ' = (p : ℝ) * θ := by
      linarith [hpθ_eq, show (p : ℝ) * θ' - (j : ℝ) * Real.pi = u from hu'_eq]
    exact mul_left_cancel₀ (ne_of_gt hp_pos) this
  let f : ℝ → ℕ × Bool := fun θ ↦
    (⌊(p : ℝ) * θ / Real.pi⌋₊,
      decide ((p : ℝ) * θ - (⌊(p : ℝ) * θ / Real.pi⌋₊ : ℝ) * Real.pi < Real.pi / 2))
  have hf_mem : ∀ θ ∈ Θ, f θ ∈ V := by
    intro θ hθ
    have hnonneg : 0 ≤ (p : ℝ) * θ / Real.pi :=
      div_nonneg (mul_nonneg (le_of_lt hp_pos) (le_of_lt hθ.1.1)) (le_of_lt Real.pi_pos)
    have hf1 := (Nat.floor_eq_iff hnonneg).mp rfl
    have hge : (⌊(p : ℝ) * θ / Real.pi⌋₊ : ℝ) * Real.pi ≤ (p : ℝ) * θ :=
      (le_div_iff₀ Real.pi_pos).mp hf1.1
    have hne_end : (⌊(p : ℝ) * θ / Real.pi⌋₊ : ℝ) * Real.pi ≠ (p : ℝ) * θ := by
      intro heq; apply hθ.2.2; rw [← heq, Real.sin_nat_mul_pi]
    have hu_gt : 0 < (p : ℝ) * θ - (⌊(p : ℝ) * θ / Real.pi⌋₊ : ℝ) * Real.pi :=
      sub_pos.mpr (lt_of_le_of_ne hge hne_end)
    have hpθ_lt : (p : ℝ) * θ < (p : ℝ) * (Real.pi / 2) := mul_lt_mul_of_pos_left hθ.1.2 hp_pos
    have hj_lt_half : (⌊(p : ℝ) * θ / Real.pi⌋₊ : ℝ) < (p : ℝ) / 2 := by nlinarith [Real.pi_pos]
    have hj_le : ⌊(p : ℝ) * θ / Real.pi⌋₊ ≤ p / 2 := by
      have : ⌊(p : ℝ) * θ / Real.pi⌋₊ * 2 < p := by
        exact_mod_cast (by linarith : (⌊(p : ℝ) * θ / Real.pi⌋₊ : ℝ) * 2 < p)
      omega
    simp only [V, valid, Set.mem_ofPred_eq, f]
    by_cases hj0 : ⌊(p : ℝ) * θ / Real.pi⌋₊ = 0
    · left
      refine ⟨hj0, ?_⟩
      rw [hj0, Nat.cast_zero, zero_mul, sub_zero, decide_eq_false_iff_not]
      intro hlt_mid
      exact subintervalGap_zero_no_left_root hp hpq ((p : ℝ) * θ)
        ⟨by simpa [hj0] using hu_gt, hlt_mid⟩ (by
          unfold subintervalGap
          have hsin_p : |Real.sin ((p : ℝ) * θ)| = Real.sin ((p : ℝ) * θ) :=
            abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by simpa [hj0] using hu_gt)
              (by linarith [Real.pi_pos]))
          have hsin_q :
              |Real.sin (((0 : ℕ) * (q : ℝ) * Real.pi + (q : ℝ) * ((p : ℝ) * θ)) / p)| =
              |Real.sin ((q : ℝ) * θ)| := by
            congr 2; field_simp [ne_of_gt hp_pos]; ring
          rw [hsin_q, ← hsin_p]
          linarith [hθ.2.1])
    · by_cases hjp2 : ⌊(p : ℝ) * θ / Real.pi⌋₊ < p / 2
      · exact Or.inr (Or.inl ⟨Nat.pos_of_ne_zero hj0, hjp2⟩)
      · have hj_eq : ⌊(p : ℝ) * θ / Real.pi⌋₊ = p / 2 := le_antisymm hj_le (not_lt.mp hjp2)
        have hodd : p % 2 = 1 := by
          by_contra heven
          have hp_eq : p = 2 * ⌊(p : ℝ) * θ / Real.pi⌋₊ := by omega
          have : (p : ℝ) * (Real.pi / 2) = (⌊(p : ℝ) * θ / Real.pi⌋₊ : ℝ) * Real.pi := by
            have hp_cast : (p : ℝ) = 2 * (⌊(p : ℝ) * θ / Real.pi⌋₊ : ℝ) := by exact_mod_cast hp_eq
            conv_lhs => rw [hp_cast]
            ring_nf
          linarith [hge, hpθ_lt]
        right; right
        refine ⟨hodd, hj_eq, ?_⟩
        rw [decide_eq_true_eq]
        have hp_eq : (p : ℝ) = 2 * (⌊(p : ℝ) * θ / Real.pi⌋₊ : ℝ) + 1 := by
          have : p = 2 * ⌊(p : ℝ) * θ / Real.pi⌋₊ + 1 := by omega
          exact_mod_cast this
        nlinarith [Real.pi_pos, hpθ_lt]
  have hf_inj : Set.InjOn f Θ := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have h1 := Prod.mk.inj heq
    obtain ⟨θ, _, huniq⟩ := hex_unique (f θ₁) (hf_mem θ₁ hθ₁)
    have heq1 : θ₁ = θ := huniq θ₁ ⟨hθ₁, rfl, by simp [f]⟩
    have heq2 : θ₂ = θ := huniq θ₂ ⟨hθ₂, h1.1.symm, by
      dsimp [f]
      have hdec :
          decide ((p : ℝ) * θ₁ - (⌊(p : ℝ) * θ₁ / Real.pi⌋₊ : ℝ) * Real.pi < Real.pi / 2) =
          decide ((p : ℝ) * θ₂ - (⌊(p : ℝ) * θ₁ / Real.pi⌋₊ : ℝ) * Real.pi < Real.pi / 2) := by
        simpa [f, ← h1.1] using h1.2
      exact decide_eq_decide.mp hdec⟩
    exact heq1.trans heq2.symm
  rw [Set.ncard_congr (fun θ _ ↦ f θ) hf_mem (fun θ₁ θ₂ hθ₁ hθ₂ heq ↦ hf_inj hθ₁ hθ₂ heq)
    (fun js hjs ↦ by
      obtain ⟨θ, ⟨hθ, hf1, hf2⟩, _⟩ := hex_unique js hjs
      refine ⟨θ, hθ, ?_⟩
      ext
      · exact hf1
      · dsimp [f]
        rw [hf1]
        cases hjs2 : js.2
        · rw [decide_eq_false_iff_not]
          intro hlt
          have := hf2.mpr hlt
          rw [hjs2] at this
          cases this
        · rw [decide_eq_true_eq]
          exact hf2.mp hjs2), hV_card]

end

end Papers.arxiv_2506_16547
