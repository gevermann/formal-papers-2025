module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Coresets for
   Farthest Point Problems in Hyperbolic Space", arXiv:2510.27491,
   https://arxiv.org/abs/2510.27491. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.GromovProduct
public import Papers.arxiv_2510_27491.PoincareBall
public import Papers.arxiv_2510_27491.SmallDiameter
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gromov Hyperbolic Spaces, Thin Triangles, and Approximate Diametral Midpoints

Formalization of Section 5 of Eunku Park and Antoine Vigneron,
*Coresets for Farthest Point Problems in Hyperbolic Space* (`arXiv:2510.27491`), including:

* Proposition 10: `(𝔹^D, d_H)` is `(log 3)`-hyperbolic.
* Lemma 11: Chepoi et al.'s 4-point inequality.
* Corollary 12: Linear-time `2δ`-additive diameter approximation `(â, b̂)`.
* Proposition 13: Sharp repair (`4δ`-thin triangles in any geodesic
  `δ`-hyperbolic space) paired with a compiling counterexample (`TightSpanC5`, the injective hull
  of the 5-cycle `C_5`) refuting the literal `2δ`-thin bound in the preprint.
* Proposition 14: Every geodesic triangle in `(𝔹^D, d_H)` is `(log 3)`-thin
  (in fact `arcosh(3 / 2)`-thin).
* Lemma 15: Proximity `δ + 2δ'` of the exact diametral midpoint `m*`
  to every farthest-point geodesic `[q, f_P(q)]`.
* Lemma 16: Proximity `3δ + 4δ'` of the approximate diametral midpoint
  `m̂` to every farthest-point geodesic `[q, f_P(q)]`, and `< 8` (in fact `≤ 7 log 3`) in `𝔹^D`.

## Main definitions

* `Papers.arxiv_2510_27491.IsDeltaHyperbolic`: Gromov `δ`-hyperbolicity via
  `Metric.gromovProduct` (Equation (4)).
* `Papers.arxiv_2510_27491.IsThinTriangle` and `Papers.arxiv_2510_27491.AllTrianglesThin`:
  Comparison-tripod `δ'`-thinness of geodesic triangles.
* `Papers.arxiv_2510_27491.TightSpanC5`: The tight span (injective hull) `E(C_5) ⊂ (Fin 5 → ℝ)`
  equipped with the `ℓ^∞` metric, witnessing sharpness of `4δ`-thinness.

## Main results

* `Papers.arxiv_2510_27491.proposition_HDthin`: Proposition 14.
* `Papers.arxiv_2510_27491.proposition_HDhyperbolicity`:
  Proposition 10.
* `Papers.arxiv_2510_27491.lemma_chepoi`: Lemma 11.
* `Papers.arxiv_2510_27491.corollary_chepoi`: Corollary 12.
* `Papers.arxiv_2510_27491.proposition_thintriangles_four_delta` and
  `Papers.arxiv_2510_27491.proposition_thintriangles_two_delta_counterexample`:
  Sharp `4δ`-thin repair and counterexample to literal `2δ`-thin for Proposition 13.
* `Papers.arxiv_2510_27491.lemma_farthest_main`: Lemma 15.
* `Papers.arxiv_2510_27491.lemma_farthest2` and
  `Papers.arxiv_2510_27491.lemma_farthest2_poincareBall`: Lemma 16.
-/

public section

namespace Papers.arxiv_2510_27491

open Real

/-! ### Gromov `δ`-Hyperbolicity and Thin Geodesic Triangles -/

/-- A metric space `(X, d)` is `δ`-hyperbolic (Equation (4)) if
`(u | w)_t ≥ min{(u | v)_t, (v | w)_t} - δ` for all `t, u, v, w ∈ X`. -/
@[expose] def IsDeltaHyperbolic (X : Type*) [PseudoMetricSpace X] (δ : ℝ) : Prop :=
  ∀ t u v w : X,
    min (Metric.gromovProduct t u v) (Metric.gromovProduct t v w) - δ ≤
      Metric.gromovProduct t u w

theorem IsDeltaHyperbolic.nonneg {X : Type*} [PseudoMetricSpace X] [Nonempty X] {δ : ℝ}
    (h : IsDeltaHyperbolic X δ) : 0 ≤ δ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx := h x x x x
  simp only [Metric.gromovProduct_self_left, min_self, zero_sub] at hx
  linarith

theorem IsDeltaHyperbolic.mono {X : Type*} [PseudoMetricSpace X] {δ δ' : ℝ}
    (h : IsDeltaHyperbolic X δ) (hle : δ ≤ δ') : IsDeltaHyperbolic X δ' :=
  fun t u v w => le_trans (sub_le_sub_left hle _) (h t u v w)

theorem isDeltaHyperbolic_of_four_point {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (h4 : ∀ a b c e : X,
      dist a b + dist c e ≤ max (dist a c + dist b e) (dist a e + dist b c) + 2 * δ) :
    IsDeltaHyperbolic X δ := by
  intro t u v w
  rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq, Metric.gromovProduct_eq]
  have h := h4 u w t v
  rw [dist_comm u t, dist_comm w t, dist_comm w v] at h
  have h' : dist u w + dist t v - 2 * δ ≤ max (dist t u + dist v w) (dist u v + dist t w) := by
    linarith
  rcases le_max_iff.mp h' with h1 | h2
  · exact le_trans (sub_le_sub_right (min_le_right _ _) δ) (by linarith)
  · exact le_trans (sub_le_sub_right (min_le_left _ _) δ) (by linarith)

/-- A geodesic triangle `[u, v, w]` with sides `γuv`, `γvw`, `γuw` is `δ'`-thin if any two points
on adjacent sides mapping to the same point on the comparison tripod are within distance `δ'`. -/
@[expose] def IsThinTriangle {X : Type*} [PseudoMetricSpace X] (δ' : ℝ)
    (u v w : X) (γuv γvw γuw : ℝ → X) : Prop :=
  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist u (γuv s) = dist u (γuw t) → dist u (γuv s) ≤ Metric.gromovProduct u v w →
    dist (γuv s) (γuw t) ≤ δ') ∧
  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist v (γuv s) = dist v (γvw t) → dist v (γuv s) ≤ Metric.gromovProduct v u w →
    dist (γuv s) (γvw t) ≤ δ') ∧
  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist w (γuw s) = dist w (γvw t) → dist w (γuw s) ≤ Metric.gromovProduct w u v →
    dist (γuw s) (γvw t) ≤ δ')

/-- Every geodesic triangle in `(X, d)` is `δ'`-thin. -/
@[expose] def AllTrianglesThin (X : Type*) [PseudoMetricSpace X] (δ' : ℝ) : Prop :=
  ∀ (u v w : X) (γuv γvw γuw : ℝ → X),
    TauCeti.IsGeodesicSegment γuv u v →
    TauCeti.IsGeodesicSegment γvw v w →
    TauCeti.IsGeodesicSegment γuw u w →
    IsThinTriangle δ' u v w γuv γvw γuw

theorem AllTrianglesThin.mono {X : Type*} [PseudoMetricSpace X] {δ₁ δ₂ : ℝ}
    (h : AllTrianglesThin X δ₁) (hle : δ₁ ≤ δ₂) : AllTrianglesThin X δ₂ := by
  intro u v w γuv γvw γuw huv hvw huw
  obtain ⟨h1, h2, h3⟩ := h u v w γuv γvw γuw huv hvw huw
  exact ⟨fun s hs t ht heq hgp => le_trans (h1 s hs t ht heq hgp) hle,
    fun s hs t ht heq hgp => le_trans (h2 s hs t ht heq hgp) hle,
    fun s hs t ht heq hgp => le_trans (h3 s hs t ht heq hgp) hle⟩

private theorem allTrianglesThin_of_corner {X : Type*} [PseudoMetricSpace X] {δ' : ℝ}
    (hcorner : ∀ (u v w : X) (γuv γuw : ℝ → X),
      TauCeti.IsGeodesicSegment γuv u v → TauCeti.IsGeodesicSegment γuw u w →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dist u (γuv s) = dist u (γuw t) → dist u (γuv s) ≤ Metric.gromovProduct u v w →
        dist (γuv s) (γuw t) ≤ δ') :
    AllTrianglesThin X δ' := by
  intro u v w γuv γvw γuw huv hvw huw
  refine ⟨hcorner u v w γuv γuw huv huw, ?_, ?_⟩
  · intro s hs t ht heq hgp
    have h1 := hcorner v u w (fun x => γuv (1 - x)) γvw huv.reverse hvw (1 - s)
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ t ht
    simp only [sub_sub_cancel] at h1
    exact h1 heq hgp
  · intro s hs t ht heq hgp
    have h1 := hcorner w u v (fun x => γuw (1 - x)) (fun x => γvw (1 - x)) huw.reverse hvw.reverse
      (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simp only [sub_sub_cancel] at h1
    exact h1 heq hgp

/-- Helper: given a geodesic segment `γ` from `x` to `y` and `r ∈ [0, d(x, y)]`, there exists
`t ∈ [0, 1]` with `dist x (γ t) = r` and `dist (γ t) y = dist x y - r`. -/
theorem exists_param_on_geodesic {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {x y : X} (hγ : TauCeti.IsGeodesicSegment γ x y)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ dist x y) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (γ t) = r ∧ dist (γ t) y = dist x y - r := by
  by_cases hd0 : dist x y = 0
  · have hr_eq : r = 0 := le_antisymm (by linarith) hr0
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · rw [hγ.source, dist_self, hr_eq]
    · rw [hγ.source, hd0, hr_eq, sub_zero]
  · have hd : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    refine ⟨r / dist x y, ⟨div_nonneg hr0 hd.le, (div_le_one hd).mpr hr1⟩, ?_, ?_⟩
    · rw [hγ.dist_source_apply ⟨div_nonneg hr0 hd.le, (div_le_one hd).mpr hr1⟩,
        div_mul_cancel₀ r hd.ne']
    · rw [hγ.dist_apply_target ⟨div_nonneg hr0 hd.le, (div_le_one hd).mpr hr1⟩,
        sub_mul, one_mul, div_mul_cancel₀ r hd.ne']

/-! ### Propositions 14 and 10 -/

private theorem two_mul_sinh_mul_sinh_le_sinh_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * Real.sinh x * Real.sinh y ≤ Real.sinh (x + y) := by
  rw [Real.sinh_add]
  have hsx : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx
  have hsy : 0 ≤ Real.sinh y := Real.sinh_nonneg_iff.mpr hy
  have hcx : Real.sinh x ≤ Real.cosh x := (Real.sinh_lt_cosh x).le
  have hcy : Real.sinh y ≤ Real.cosh y := (Real.sinh_lt_cosh y).le
  nlinarith

/-- Sharp triangle thinness in `(𝔹^D, d_H)`: every geodesic triangle is `arcosh(3 / 2)`-thin. -/
theorem poincareBall_triangles_arcosh_three_halves_thin (D : ℕ) :
    AllTrianglesThin (PoincareBall D) (Real.arcosh (3 / 2)) := by
  apply allTrianglesThin_of_corner
  intro u v w γuv γuw huv huw s hs t ht heq hgp
  set τ := dist u (γuv s)
  have hτ0 : 0 ≤ τ := dist_nonneg
  have harc0 : 0 ≤ Real.arcosh (3 / 2) := Real.arcosh_nonneg (by norm_num)
  by_cases hτz : τ = 0
  · have hs_eq : γuv s = u := (dist_eq_zero.mp hτz).symm
    have ht_eq : γuw t = u := (dist_eq_zero.mp (by linarith)).symm
    rw [hs_eq, ht_eq, dist_self]
    exact harc0
  · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτz)
    set c := dist u v
    set b := dist u w
    set a := dist v w
    set x := Metric.gromovProduct u v w
    set y := Metric.gromovProduct v u w
    set z := Metric.gromovProduct w u v
    have hx_ge : τ ≤ x := hgp
    have hx0 : 0 < x := lt_of_lt_of_le hτ_pos hx_ge
    have hy0 : 0 ≤ y := Metric.gromovProduct_nonneg v u w
    have hz0 : 0 ≤ z := Metric.gromovProduct_nonneg w u v
    have hc_eq : c = x + y := by
      have := Metric.gromovProduct_add_gromovProduct₁₂ (x := u) (y := v) (z := w)
      linarith
    have hb_eq : b = x + z := by
      have := Metric.gromovProduct_add_gromovProduct₁₃ (x := u) (y := v) (z := w)
      rw [Metric.gromovProduct_comm w v u] at this
      linarith
    have ha_eq : a = y + z := by
      have := Metric.gromovProduct_add_gromovProduct₁₂ (x := v) (y := w) (z := u)
      rw [Metric.gromovProduct_comm v w u, Metric.gromovProduct_comm w v u] at this
      linarith
    have hc_pos : 0 < c := by linarith
    have hb_pos : 0 < b := by linarith
    have huv_ne : u ≠ v := fun h => by
      dsimp only [c] at hc_pos; rw [h, dist_self] at hc_pos; exact lt_irrefl 0 hc_pos
    have huw_ne : u ≠ w := fun h => by
      dsimp only [b] at hb_pos; rw [h, dist_self] at hb_pos; exact lt_irrefl 0 hb_pos
    have hsc : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc_pos
    have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb_pos
    have hs_val : s * c = τ := (huv.dist_source_apply hs).symm
    have ht_val : t * b = τ := by rw [← huw.dist_source_apply ht, ← heq]
    have h1s_val : (1 - s) * c = c - τ := by linarith
    have h1t_val : (1 - t) * b = b - τ := by linarith
    have hγuv_hyp : PoincareBall.toHyperboloid (γuv s) =
        (Real.sinh (c - τ) / Real.sinh c) • PoincareBall.toHyperboloid u +
          (Real.sinh τ / Real.sinh c) • PoincareBall.toHyperboloid v := by
      rw [PoincareBall.eq_geodesic_of_isGeodesicSegment huv hs,
        PoincareBall.toHyperboloid_geodesic huv_ne s]
      change (Real.sinh ((1 - s) * c) / Real.sinh c) • PoincareBall.toHyperboloid u +
        (Real.sinh (s * c) / Real.sinh c) • PoincareBall.toHyperboloid v = _
      rw [h1s_val, hs_val]
    have hγuw_hyp : PoincareBall.toHyperboloid (γuw t) =
        (Real.sinh (b - τ) / Real.sinh b) • PoincareBall.toHyperboloid u +
          (Real.sinh τ / Real.sinh b) • PoincareBall.toHyperboloid w := by
      rw [PoincareBall.eq_geodesic_of_isGeodesicSegment huw ht,
        PoincareBall.toHyperboloid_geodesic huw_ne t]
      change (Real.sinh ((1 - t) * b) / Real.sinh b) • PoincareBall.toHyperboloid u +
        (Real.sinh (t * b) / Real.sinh b) • PoincareBall.toHyperboloid w = _
      rw [h1t_val, ht_val]
    -- Compute cosh(dist (γuv s) (γuw t)) = 1 + 2 sinh(τ)² sinh(y) sinh(z) / (sinh b * sinh c).
    have hcosh_eq : Real.cosh (dist (γuv s) (γuw t)) =
        1 + 2 * Real.sinh τ ^ 2 * Real.sinh y * Real.sinh z / (Real.sinh b * Real.sinh c) := by
      rw [PoincareBall.cosh_dist, hγuv_hyp, hγuw_hyp]
      set p := PoincareBall.toHyperboloid u
      set q := PoincareBall.toHyperboloid v
      set r := PoincareBall.toHyperboloid w
      have hpp : PoincareBall.lorentzInner p p = 1 := u.lorentzInner_self_toHyperboloid
      have hpq : PoincareBall.lorentzInner p q = Real.cosh c := (PoincareBall.cosh_dist u v).symm
      have hpr : PoincareBall.lorentzInner p r = Real.cosh b := (PoincareBall.cosh_dist u w).symm
      have hqr : PoincareBall.lorentzInner q r = Real.cosh a := (PoincareBall.cosh_dist v w).symm
      rw [PoincareBall.lorentzInner_add_left, PoincareBall.lorentzInner_add_right,
        PoincareBall.lorentzInner_add_right, PoincareBall.lorentzInner_smul_left,
        PoincareBall.lorentzInner_smul_left, PoincareBall.lorentzInner_smul_left,
        PoincareBall.lorentzInner_smul_left, PoincareBall.lorentzInner_smul_right,
        PoincareBall.lorentzInner_smul_right, PoincareBall.lorentzInner_smul_right,
        PoincareBall.lorentzInner_smul_right, PoincareBall.lorentzInner_comm q p,
        hpp, hpq, hpr, hqr]
      rw [Real.sinh_sub c τ, Real.sinh_sub b τ]
      have ha_cosh : Real.cosh a =
          Real.cosh b * Real.cosh c - Real.sinh b * Real.sinh c +
            2 * Real.sinh y * Real.sinh z := by
        have hbc_sub : b - c = z - y := by linarith
        have h1 : Real.cosh (b - c) = Real.cosh b * Real.cosh c - Real.sinh b * Real.sinh c :=
          Real.cosh_sub b c
        have h2 : Real.cosh (z - y) = Real.cosh z * Real.cosh y - Real.sinh z * Real.sinh y :=
          Real.cosh_sub z y
        have h3 : Real.cosh (y + z) = Real.cosh y * Real.cosh z + Real.sinh y * Real.sinh z :=
          Real.cosh_add y z
        rw [ha_eq, h3]
        rw [hbc_sub] at h1
        linarith
      rw [ha_cosh]
      have hτ_id := Real.cosh_sq_sub_sinh_sq τ
      have hb_id := Real.cosh_sq_sub_sinh_sq b
      have hc_id := Real.cosh_sq_sub_sinh_sq c
      set sb := Real.sinh b; set cb := Real.cosh b
      set sc := Real.sinh c; set cc := Real.cosh c
      set sτ := Real.sinh τ; set cτ := Real.cosh τ
      set sy := Real.sinh y; set sz := Real.sinh z
      field_simp [hsb.ne', hsc.ne']
      have hpoly :
          (sc * cτ - cc * sτ) * (sb * cτ - cb * sτ) +
            (sc * cτ - cc * sτ) * sτ * cb +
            sτ * (sb * cτ - cb * sτ) * cc +
            sτ * sτ * (cb * cc - sb * sc + 2 * sy * sz) -
            (sb * sc + 2 * sτ ^ 2 * sy * sz) =
          sb * sc * (cτ ^ 2 - sτ ^ 2 - 1) := by ring
      have hτ0' : cτ ^ 2 - sτ ^ 2 - 1 = 0 := by linarith
      rw [hτ0', mul_zero] at hpoly
      linarith
    -- Apply sinh(x + y) ≥ 2 sinh x sinh y and sinh(x + z) ≥ 2 sinh x sinh z!
    have hsb_ge : 2 * Real.sinh x * Real.sinh z ≤ Real.sinh b := by
      rw [hb_eq]; exact two_mul_sinh_mul_sinh_le_sinh_add hx0.le hz0
    have hsc_ge : 2 * Real.sinh x * Real.sinh y ≤ Real.sinh c := by
      rw [hc_eq]; exact two_mul_sinh_mul_sinh_le_sinh_add hx0.le hy0
    have hsx_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx0
    have hsτ_le : Real.sinh τ ≤ Real.sinh x := Real.sinh_le_sinh.mpr hx_ge
    have hsτ_nn : 0 ≤ Real.sinh τ := Real.sinh_nonneg_iff.mpr hτ0
    have hsy_nn : 0 ≤ Real.sinh y := Real.sinh_nonneg_iff.mpr hy0
    have hsz_nn : 0 ≤ Real.sinh z := Real.sinh_nonneg_iff.mpr hz0
    have hprod_ge : 4 * Real.sinh x ^ 2 * Real.sinh y * Real.sinh z ≤
        Real.sinh b * Real.sinh c := by
      have hm := mul_le_mul hsb_ge hsc_ge (by positivity) hsb.le
      linarith
    have hnum_le : 2 * Real.sinh τ ^ 2 * Real.sinh y * Real.sinh z ≤
        (1 / 2 : ℝ) * (Real.sinh b * Real.sinh c) := by
      have hsq : Real.sinh τ ^ 2 ≤ Real.sinh x ^ 2 := by nlinarith
      have h1 : 2 * Real.sinh τ ^ 2 * Real.sinh y * Real.sinh z ≤
          2 * Real.sinh x ^ 2 * Real.sinh y * Real.sinh z := by
        have hsyz : 0 ≤ Real.sinh y * Real.sinh z := mul_nonneg hsy_nn hsz_nn
        nlinarith
      linarith
    have hcosh_le : Real.cosh (dist (γuv s) (γuw t)) ≤ 3 / 2 := by
      rw [hcosh_eq]
      have hdiv : 2 * Real.sinh τ ^ 2 * Real.sinh y * Real.sinh z / (Real.sinh b * Real.sinh c) ≤
          1 / 2 := (div_le_iff₀ (mul_pos hsb hsc)).mpr hnum_le
      linarith
    calc dist (γuv s) (γuw t)
        = Real.arcosh (Real.cosh (dist (γuv s) (γuw t))) :=
          (Real.arcosh_cosh dist_nonneg).symm
      _ ≤ Real.arcosh (3 / 2) :=
          (Real.arcosh_le_arcosh (Real.cosh_pos _) (by norm_num)).mpr hcosh_le

theorem arcosh_three_halves_lt_log_three : Real.arcosh (3 / 2 : ℝ) < Real.log 3 := by
  have hlog_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hcosh_log : Real.cosh (Real.log 3) = 5 / 3 := by
    rw [Real.cosh_eq, Real.exp_log (by norm_num), Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [← Real.arcosh_cosh hlog_pos.le, hcosh_log]
  exact (Real.arcosh_lt_arcosh (by norm_num) (by norm_num)).mpr (by norm_num)

/-- **Proposition 14:** Every geodesic triangle in `(𝔹^D, d_H)` is
`(log 3)`-thin. -/
theorem proposition_HDthin (D : ℕ) : AllTrianglesThin (PoincareBall D) (Real.log 3) :=
  (poincareBall_triangles_arcosh_three_halves_thin D).mono arcosh_three_halves_lt_log_three.le

/-- Any geodesic metric space in which all geodesic triangles are `δ'`-thin is `δ'`-hyperbolic. -/
theorem isDeltaHyperbolic_of_allTrianglesThin {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] {δ' : ℝ} (hthin : AllTrianglesThin X δ') :
    IsDeltaHyperbolic X δ' := by
  intro t u v w
  set m := min (Metric.gromovProduct t u v) (Metric.gromovProduct t v w)
  have hm0 : 0 ≤ m := le_min (Metric.gromovProduct_nonneg t u v) (Metric.gromovProduct_nonneg t v w)
  have hm_tu : m ≤ dist t u :=
    le_trans (min_le_left _ _) (Metric.gromovProduct_le_dist_left t u v)
  have hm_tv : m ≤ dist t v :=
    le_trans (min_le_left _ _) (Metric.gromovProduct_le_dist_right t u v)
  have hm_tw : m ≤ dist t w :=
    le_trans (min_le_right _ _) (Metric.gromovProduct_le_dist_right t v w)
  obtain ⟨γtu, htu⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment t u
  obtain ⟨γtv, htv⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment t v
  obtain ⟨γtw, htw⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment t w
  obtain ⟨γuv, huv⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment u v
  obtain ⟨γvw, hvw⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment v w
  obtain ⟨s₁, hs₁, hd₁_l, hd₁_r⟩ := exists_param_on_geodesic htu hm0 hm_tu
  obtain ⟨s₂, hs₂, hd₂_l, _⟩ := exists_param_on_geodesic htv hm0 hm_tv
  obtain ⟨s₃, hs₃, hd₃_l, hd₃_r⟩ := exists_param_on_geodesic htw hm0 hm_tw
  have h12 : dist (γtu s₁) (γtv s₂) ≤ δ' :=
    (hthin t u v γtu γuv γtv htu huv htv).1 s₁ hs₁ s₂ hs₂ (by linarith) (by
      rw [hd₁_l]; exact min_le_left _ _)
  have h23 : dist (γtv s₂) (γtw s₃) ≤ δ' :=
    (hthin t v w γtv γvw γtw htv hvw htw).1 s₂ hs₂ s₃ hs₃ (by linarith) (by
      rw [hd₂_l]; exact min_le_right _ _)
  have h13 : dist (γtu s₁) (γtw s₃) ≤ 2 * δ' := by
    have := dist_triangle (γtu s₁) (γtv s₂) (γtw s₃)
    linarith
  have huw_le : dist u w ≤ dist t u + dist t w - 2 * m + 2 * δ' := by
    have ht1 := dist_triangle u (γtu s₁) w
    have ht2 := dist_triangle (γtu s₁) (γtw s₃) w
    rw [dist_comm u (γtu s₁)] at ht1
    linarith
  rw [Metric.gromovProduct_eq]
  linarith

/-- **Proposition 10:** The Poincaré ball `(𝔹^D, d_H)` is
`(log 3)`-hyperbolic (in fact `arcosh(3 / 2)`-hyperbolic). -/
theorem proposition_HDhyperbolicity (D : ℕ) : IsDeltaHyperbolic (PoincareBall D) (Real.log 3) :=
  isDeltaHyperbolic_of_allTrianglesThin (proposition_HDthin D)

/-! ### Lemma 11 and Corollary 12 -/

/-- **Lemma 11 (`\label{lem:Chepoi}`, Chepoi et al. 2008):** For any four points `s, t, u, v` in a
`δ`-hyperbolic space `(X, d)`, if `d(s, t) ≥ max{d(s, u), d(s, v)}`, then
`d(u, v) ≤ max{d(t, u), d(t, v)} + 2δ`. -/
theorem lemma_chepoi {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (hX : IsDeltaHyperbolic X δ) {s t u v : X}
    (hst : max (dist s u) (dist s v) ≤ dist s t) :
    dist u v ≤ max (dist t u) (dist t v) + 2 * δ := by
  have hsu : dist s u ≤ dist s t := le_trans (le_max_left _ _) hst
  have hsv : dist s v ≤ dist s t := le_trans (le_max_right _ _) hst
  rcases le_total (Metric.gromovProduct s v t) (Metric.gromovProduct s u t) with hle | hle
  · have hhyp := hX s u t v
    rw [Metric.gromovProduct_comm s t v, min_eq_right hle,
      Metric.gromovProduct_eq, Metric.gromovProduct_eq] at hhyp
    rw [dist_comm v t] at hhyp
    linarith [le_max_right (dist t u) (dist t v)]
  · have hhyp := hX s v t u
    rw [Metric.gromovProduct_comm s t u, min_eq_right hle, Metric.gromovProduct_comm s v u,
      Metric.gromovProduct_eq, Metric.gromovProduct_eq] at hhyp
    rw [dist_comm u t] at hhyp
    linarith [le_max_left (dist t u) (dist t v)]

/-- **Corollary 12:** In a `δ`-hyperbolic space `(X, d)`, if `â = f_P(p₁)`
and `b̂ = f_P(â)` for any `p₁ ∈ P`, then `d(â, b̂) ≤ diam(P) ≤ d(â, b̂) + 2δ`. -/
theorem corollary_chepoi {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (hX : IsDeltaHyperbolic X δ) {P : Finset X} (hP : P.Nonempty) (p₁ : X) :
    let aHat := farthestPoint P hP p₁
    let bHat := farthestPoint P hP aHat
    dist aHat bHat ≤ pointSetDiam P ∧ pointSetDiam P ≤ dist aHat bHat + 2 * δ := by
  set aHat := farthestPoint P hP p₁
  set bHat := farthestPoint P hP aHat
  have haHat : aHat ∈ P := farthestPoint_mem P hP p₁
  have hbHat : bHat ∈ P := farthestPoint_mem P hP aHat
  refine ⟨dist_le_pointSetDiam haHat hbHat, ?_⟩
  obtain ⟨aStar, bStar, haStar, hbStar, hdiam⟩ := exists_isDiametralPair hP
  have hmax_p1 : max (dist p₁ aStar) (dist p₁ bStar) ≤ dist p₁ aHat :=
    max_le (le_dist_farthestPoint P hP p₁ haStar) (le_dist_farthestPoint P hP p₁ hbStar)
  have hchep := lemma_chepoi hX hmax_p1
  have hmax_aHat : max (dist aHat aStar) (dist aHat bStar) ≤ dist aHat bHat :=
    max_le (le_dist_farthestPoint P hP aHat haStar) (le_dist_farthestPoint P hP aHat hbStar)
  rw [← hdiam]
  linarith

/-! ### Proposition 13: Sharp `4δ`-Thin Repair and `2δ` Disproof -/

/-- **Proposition 13 (sharp repair):** If `(X, d)` is a geodesic
`δ`-hyperbolic metric space, then every geodesic triangle in `(X, d)` is `4δ`-thin (Gromov 1987,
Proposition 6.3C; Bridson–Haefliger, Ch. III.H, Prop. 1.22). See
`proposition_thintriangles_two_delta_counterexample` for a disproof of the literal `2δ`-thin claim
in the preprint. -/
theorem proposition_thintriangles_four_delta {X : Type*} [PseudoMetricSpace X]
    {δ : ℝ} (hX : IsDeltaHyperbolic X δ) :
    AllTrianglesThin X (4 * δ) := by
  apply allTrianglesThin_of_corner
  intro u v w γuv γuw huv huw s hs t ht heq hgp
  set τ := dist u (γuv s)
  have hgp_sv : Metric.gromovProduct u (γuv s) v = τ := by
    rw [Metric.gromovProduct_eq, huv.dist_source_apply hs, huv.dist_apply_target hs]
    have h1 : s * dist u v = τ := (huv.dist_source_apply hs).symm
    linarith
  have hgp_wt : Metric.gromovProduct u w (γuw t) = τ := by
    rw [Metric.gromovProduct_eq, huw.dist_source_apply ht, dist_comm w (γuw t),
      huw.dist_apply_target ht]
    have h1 : t * dist u w = τ := by rw [← huw.dist_source_apply ht, ← heq]
    linarith
  have hstep1 : τ - δ ≤ Metric.gromovProduct u (γuv s) w := by
    have h := hX u (γuv s) v w
    rw [hgp_sv, min_eq_left hgp] at h
    exact h
  have hstep2 : τ - 2 * δ ≤ Metric.gromovProduct u (γuv s) (γuw t) := by
    have h := hX u (γuv s) w (γuw t)
    rw [hgp_wt] at h
    have hδ0 : 0 ≤ δ := by
      have := hX u u u u
      simp only [Metric.gromovProduct_self_left, min_self, zero_sub] at this
      linarith
    have hmin : τ - δ ≤ min (Metric.gromovProduct u (γuv s) w) τ :=
      le_min hstep1 (by linarith)
    linarith
  rw [Metric.gromovProduct_eq, ← heq] at hstep2
  linarith

/-! #### Counterexample to Literal `2δ`-Thinness: The Tight Span `E(C_5)` -/

/-- Natural-number shortest-path distance on the 5-cycle `C_5` (values in `{0, 1, 2}`). -/
private def c5DistNat (i j : Fin 5) : ℕ :=
  match (i.val + 5 - j.val) % 5 with
  | 0 => 0
  | 1 => 1
  | 4 => 1
  | _ => 2

/-- Shortest-path metric on the 5-cycle `C_5` (values in `{0, 1, 2}`). -/
def c5Dist (i j : Fin 5) : ℝ := (c5DistNat i j : ℝ)

private theorem c5Dist_self (i : Fin 5) : c5Dist i i = 0 := by
  have h : c5DistNat i i = 0 := by revert i; decide
  simp [c5Dist, h]

private theorem c5Dist_comm (i j : Fin 5) : c5Dist i j = c5Dist j i := by
  have h : c5DistNat i j = c5DistNat j i := by revert i j; decide
  simp [c5Dist, h]

private theorem c5Dist_nonneg (i j : Fin 5) : 0 ≤ c5Dist i j := Nat.cast_nonneg _

private theorem c5Dist_triangle (i j k : Fin 5) : c5Dist i k ≤ c5Dist i j + c5Dist j k := by
  have h : c5DistNat i k ≤ c5DistNat i j + c5DistNat j k := by revert i j k; decide
  rw [c5Dist, c5Dist, c5Dist]
  exact_mod_cast h

private theorem c5Dist_four_point (a b c e : Fin 5) :
    c5Dist a b + c5Dist c e ≤ max (c5Dist a c + c5Dist b e) (c5Dist a e + c5Dist b c) + 1 := by
  have h : c5DistNat a b + c5DistNat c e ≤
      max (c5DistNat a c + c5DistNat b e) (c5DistNat a e + c5DistNat b c) + 1 := by
    revert a b c e; decide
  have hcast : ((c5DistNat a b + c5DistNat c e : ℕ) : ℝ) ≤
      ((max (c5DistNat a c + c5DistNat b e) (c5DistNat a e + c5DistNat b c) + 1 : ℕ) : ℝ) := by
    exact_mod_cast h
  simpa only [c5Dist, Nat.cast_add, Nat.cast_max, Nat.cast_one] using hcast

/-- The tight span (injective hull) `E(C_5)` of the 5-cycle `C_5`, realized as a subset of
`(Fin 5 → ℝ)` with the `ℓ^∞` metric (`Pi.instMetricSpace`). -/
@[ext]
structure TightSpanC5 : Type where
  /-- Coordinate distances to the 5 vertices of `C_5`. -/
  val : Fin 5 → ℝ
  /-- Tightness equation: each coordinate is the supremum of `c5Dist i j - val j`. -/
  tight : ∀ i : Fin 5,
    val i = Finset.univ.sup' Finset.univ_nonempty (fun j => c5Dist i j - val j)

theorem TightSpanC5.val_injective : Function.Injective TightSpanC5.val := fun _ _ h =>
  TightSpanC5.ext h

noncomputable instance instMetricSpaceTightSpanC5 : MetricSpace TightSpanC5 :=
  MetricSpace.induced TightSpanC5.val TightSpanC5.val_injective inferInstance

theorem TightSpanC5.dist_eq (f g : TightSpanC5) : dist f g = dist f.val g.val := by rfl

private theorem tightSpanC5_ge {f : TightSpanC5} (i j : Fin 5) :
    c5Dist i j ≤ f.val i + f.val j := by
  have h := f.tight i
  have hle : c5Dist i j - f.val j ≤
      Finset.univ.sup' Finset.univ_nonempty (fun k => c5Dist i k - f.val k) :=
    Finset.le_sup' (fun k => c5Dist i k - f.val k) (Finset.mem_univ j)
  linarith

private theorem tightSpanC5_exists_eq (f : TightSpanC5) (i : Fin 5) :
    ∃ j : Fin 5, f.val i + f.val j = c5Dist i j := by
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => c5Dist i k - f.val k)
  exact ⟨j, by linarith [f.tight i]⟩

private theorem tightSpanC5_nonneg (f : TightSpanC5) (i : Fin 5) : 0 ≤ f.val i := by
  have h := tightSpanC5_ge (f := f) i i
  rw [c5Dist_self] at h
  linarith

private theorem tightSpanC5_dist_eq_sup (f g : TightSpanC5) :
    dist f g = Finset.univ.sup' Finset.univ_nonempty (fun i => |f.val i - g.val i|) := by
  rw [TightSpanC5.dist_eq]
  refine le_antisymm ?_ ?_
  · have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => |f.val i - g.val i|) :=
      le_trans (abs_nonneg _)
        (Finset.le_sup' (fun i => |f.val i - g.val i|) (Finset.mem_univ (0 : Fin 5)))
    rw [dist_pi_le_iff hnn]
    intro i
    rw [Real.dist_eq]
    exact Finset.le_sup' (fun k => |f.val k - g.val k|) (Finset.mem_univ i)
  · rw [Finset.sup'_le_iff]
    intro i _
    simpa [Real.dist_eq] using dist_le_pi_dist f.val g.val i

/-- Single-coordinate greedy lowering operator on `Fin 5 → ℝ`, used to construct a 1-Lipschitz
retraction onto `TightSpanC5`. -/
private noncomputable def lowerCoord (k : Fin 5) (p : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun i => if i = k then max 0 (Finset.univ.sup' Finset.univ_nonempty
    (fun j => if j = k then 0 else c5Dist k j - p j)) else p i

private theorem lowerCoord_le {k : Fin 5} {p : Fin 5 → ℝ}
    (hp : ∀ i j, c5Dist i j ≤ p i + p j) (i : Fin 5) :
    lowerCoord k p i ≤ p i := by
  unfold lowerCoord
  split_ifs with h
  · subst h
    refine max_le (by have := hp i i; rw [c5Dist_self] at this; linarith) ?_
    rw [Finset.sup'_le_iff]
    intro j _
    split_ifs
    · have := hp i i; rw [c5Dist_self] at this; linarith
    · linarith [hp i j]
  · exact le_rfl

private theorem lowerCoord_preserves_delta {k : Fin 5} {p : Fin 5 → ℝ}
    (hp : ∀ i j, c5Dist i j ≤ p i + p j) (i j : Fin 5) :
    c5Dist i j ≤ lowerCoord k p i + lowerCoord k p j := by
  by_cases hi : i = k
  · rw [hi]
    by_cases hj : j = k
    · rw [hj, c5Dist_self]
      have h0 : 0 ≤ lowerCoord k p k := by simp [lowerCoord]
      linarith
    · have hlk : lowerCoord k p k = max 0 (Finset.univ.sup' Finset.univ_nonempty
          (fun m => if m = k then 0 else c5Dist k m - p m)) := by simp [lowerCoord]
      have hlj : lowerCoord k p j = p j := by simp [lowerCoord, hj]
      rw [hlk, hlj]
      have hle : c5Dist k j - p j ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun m => if m = k then 0 else c5Dist k m - p m) := by
        have := Finset.le_sup' (fun m => if m = k then 0 else c5Dist k m - p m) (Finset.mem_univ j)
        simp only [hj, ↓reduceIte] at this
        exact this
      linarith [le_max_right (0 : ℝ) (Finset.univ.sup' Finset.univ_nonempty
        (fun m => if m = k then 0 else c5Dist k m - p m))]
  · by_cases hj : j = k
    · rw [hj]
      have hlk : lowerCoord k p k = max 0 (Finset.univ.sup' Finset.univ_nonempty
          (fun m => if m = k then 0 else c5Dist k m - p m)) := by simp [lowerCoord]
      have hli : lowerCoord k p i = p i := by simp [lowerCoord, hi]
      rw [hlk, hli, c5Dist_comm i k]
      have hle : c5Dist k i - p i ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun m => if m = k then 0 else c5Dist k m - p m) := by
        have := Finset.le_sup' (fun m => if m = k then 0 else c5Dist k m - p m) (Finset.mem_univ i)
        simp only [hi, ↓reduceIte] at this
        exact this
      linarith [le_max_right (0 : ℝ) (Finset.univ.sup' Finset.univ_nonempty
        (fun m => if m = k then 0 else c5Dist k m - p m))]
    · have hli : lowerCoord k p i = p i := by simp [lowerCoord, hi]
      have hlj : lowerCoord k p j = p j := by simp [lowerCoord, hj]
      rw [hli, hlj]
      exact hp i j

private theorem lowerCoord_attains {k : Fin 5} {p : Fin 5 → ℝ}
    (hp : ∀ i j, c5Dist i j ≤ p i + p j) :
    lowerCoord k p k =
      Finset.univ.sup' Finset.univ_nonempty (fun j => c5Dist k j - lowerCoord k p j) := by
  have hdel := lowerCoord_preserves_delta (k := k) hp
  set S := Finset.univ.sup' Finset.univ_nonempty (fun j => if j = k then 0 else c5Dist k j - p j)
  have hlk : lowerCoord k p k = max 0 S := by simp [lowerCoord, S]
  have h0_le_sup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun j => c5Dist k j - lowerCoord k p j) := by
    by_cases hS : S ≤ 0
    · have hval : lowerCoord k p k = 0 := by rw [hlk, max_eq_left hS]
      have hle := Finset.le_sup' (fun j => c5Dist k j - lowerCoord k p j) (Finset.mem_univ k)
      rw [c5Dist_self, hval, sub_zero] at hle
      exact hle
    · push Not at hS
      obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun r => if r = k then 0 else c5Dist k r - p r)
      have hmk : m ≠ k := by
        intro heq; rw [heq] at hm; simp only [↓reduceIte] at hm; linarith
      have hle' := Finset.le_sup' (fun r => c5Dist k r - lowerCoord k p r) (Finset.mem_univ m)
      have hlm : lowerCoord k p m = p m := by simp [lowerCoord, hmk]
      rw [hlm] at hle'
      simp only [hmk, ↓reduceIte] at hm
      linarith
  apply le_antisymm
  · rw [hlk]
    refine max_le h0_le_sup ?_
    rw [Finset.sup'_le_iff]
    intro j _
    split_ifs with hjk
    · exact h0_le_sup
    · have hle' := Finset.le_sup' (fun m => c5Dist k m - lowerCoord k p m) (Finset.mem_univ j)
      have hlj : lowerCoord k p j = p j := by simp [lowerCoord, hjk]
      rwa [hlj] at hle'
  · rw [Finset.sup'_le_iff]
    intro j _
    linarith [hdel k j]

private theorem lowerCoord_fixes_tight (k : Fin 5) (f : TightSpanC5) :
    lowerCoord k f.val = f.val := by
  funext i
  unfold lowerCoord
  split_ifs with hik
  · rw [hik]
    apply le_antisymm
    · refine max_le (tightSpanC5_nonneg f k) ?_
      rw [Finset.sup'_le_iff]
      intro j _
      split_ifs
      · exact tightSpanC5_nonneg f k
      · linarith [tightSpanC5_ge (f := f) k j]
    · obtain ⟨j, hj⟩ := tightSpanC5_exists_eq f k
      by_cases hjk : j = k
      · rw [hjk, c5Dist_self] at hj
        have h0 : f.val k = 0 := by linarith [tightSpanC5_nonneg f k]
        rw [h0]
        exact le_max_left _ _
      · have hle := Finset.le_sup' (fun m => if m = k then 0 else c5Dist k m - f.val m)
          (Finset.mem_univ j)
        simp only [hjk, ↓reduceIte] at hle
        exact le_trans (by linarith) (le_max_right 0 _)
  · rfl

private theorem lowerCoord_dist_le (k : Fin 5) (p q : Fin 5 → ℝ) :
    dist (lowerCoord k p) (lowerCoord k q) ≤ dist p q := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  unfold lowerCoord
  split_ifs with hik
  · subst hik
    set Sp := Finset.univ.sup' Finset.univ_nonempty
      (fun j => if j = i then 0 else c5Dist i j - p j)
    set Sq := Finset.univ.sup' Finset.univ_nonempty
      (fun j => if j = i then 0 else c5Dist i j - q j)
    have hSp : Sp ≤ Sq + dist p q := by
      rw [Finset.sup'_le_iff]
      intro j _
      have hle := Finset.le_sup' (fun m => if m = i then 0 else c5Dist i m - q m)
        (Finset.mem_univ j)
      split_ifs at hle ⊢
      · linarith [dist_nonneg (x := p) (y := q)]
      · have hj : |p j - q j| ≤ dist p q := by
          simpa [Real.dist_eq] using dist_le_pi_dist p q j
        linarith [neg_abs_le (p j - q j)]
    have hSq : Sq ≤ Sp + dist p q := by
      rw [Finset.sup'_le_iff]
      intro j _
      have hle := Finset.le_sup' (fun m => if m = i then 0 else c5Dist i m - p m)
        (Finset.mem_univ j)
      split_ifs at hle ⊢
      · linarith [dist_nonneg (x := p) (y := q)]
      · have hj : |p j - q j| ≤ dist p q := by
          simpa [Real.dist_eq] using dist_le_pi_dist p q j
        linarith [le_abs_self (p j - q j)]
    rw [Real.dist_eq, abs_le]
    constructor
    · have : max 0 Sq ≤ max 0 Sp + dist p q :=
        max_le (by linarith [le_max_left (0 : ℝ) Sp, dist_nonneg (x := p) (y := q)])
          (by linarith [le_max_right (0 : ℝ) Sp])
      linarith
    · have : max 0 Sp ≤ max 0 Sq + dist p q :=
        max_le (by linarith [le_max_left (0 : ℝ) Sq, dist_nonneg (x := p) (y := q)])
          (by linarith [le_max_right (0 : ℝ) Sq])
      linarith
  · exact dist_le_pi_dist p q i

/-- 5-step greedy 1-Lipschitz retraction `R : Δ(C_5) → TightSpanC5`. -/
private noncomputable def retractC5Fun (p : Fin 5 → ℝ) : Fin 5 → ℝ :=
  lowerCoord 4 (lowerCoord 3 (lowerCoord 2 (lowerCoord 1 (lowerCoord 0 p))))

private theorem retractC5Fun_mem {p : Fin 5 → ℝ} (hp : ∀ i j, c5Dist i j ≤ p i + p j) :
    ∀ i : Fin 5, retractC5Fun p i =
      Finset.univ.sup' Finset.univ_nonempty (fun j => c5Dist i j - retractC5Fun p j) := by
  set p1 := lowerCoord 0 p
  set p2 := lowerCoord 1 p1
  set p3 := lowerCoord 2 p2
  set p4 := lowerCoord 3 p3
  set p5 := lowerCoord 4 p4
  have h1 : ∀ i j, c5Dist i j ≤ p1 i + p1 j := lowerCoord_preserves_delta hp
  have h2 : ∀ i j, c5Dist i j ≤ p2 i + p2 j := lowerCoord_preserves_delta h1
  have h3 : ∀ i j, c5Dist i j ≤ p3 i + p3 j := lowerCoord_preserves_delta h2
  have h4 : ∀ i j, c5Dist i j ≤ p4 i + p4 j := lowerCoord_preserves_delta h3
  have h5 : ∀ i j, c5Dist i j ≤ p5 i + p5 j := lowerCoord_preserves_delta h4
  have hle_step : ∀ {k : Fin 5} {q : Fin 5 → ℝ},
      (∀ i j, c5Dist i j ≤ q i + q j) → ∀ {i : Fin 5}, i ≠ k →
      q i = Finset.univ.sup' Finset.univ_nonempty (fun j => c5Dist i j - q j) →
      lowerCoord k q i =
        Finset.univ.sup' Finset.univ_nonempty (fun j => c5Dist i j - lowerCoord k q j) := by
    intro k q hq i hik hi_eq
    have hq_next := lowerCoord_preserves_delta (k := k) hq
    apply le_antisymm
    · have heq : lowerCoord k q i = q i := by simp [lowerCoord, hik]
      rw [heq, hi_eq, Finset.sup'_le_iff]
      intro j _
      have hj : lowerCoord k q j ≤ q j := lowerCoord_le hq j
      have hle := Finset.le_sup' (fun m => c5Dist i m - lowerCoord k q m) (Finset.mem_univ j)
      linarith
    · rw [Finset.sup'_le_iff]
      intro j _
      linarith [hq_next i j]
  have ha0 : p1 0 = Finset.univ.sup' Finset.univ_nonempty (fun j => c5Dist 0 j - p1 j) :=
    lowerCoord_attains hp
  have ha1 : p2 1 = Finset.univ.sup' Finset.univ_nonempty (fun j => c5Dist 1 j - p2 j) :=
    lowerCoord_attains h1
  have ha2 : p3 2 = Finset.univ.sup' Finset.univ_nonempty (fun j => c5Dist 2 j - p3 j) :=
    lowerCoord_attains h2
  have ha3 : p4 3 = Finset.univ.sup' Finset.univ_nonempty (fun j => c5Dist 3 j - p4 j) :=
    lowerCoord_attains h3
  have ha4 : p5 4 = Finset.univ.sup' Finset.univ_nonempty (fun j => c5Dist 4 j - p5 j) :=
    lowerCoord_attains h4
  intro i
  fin_cases i
  · exact hle_step h4 (by decide) (hle_step h3 (by decide) (hle_step h2 (by decide)
      (hle_step h1 (by decide) ha0)))
  · exact hle_step h4 (by decide) (hle_step h3 (by decide) (hle_step h2 (by decide) ha1))
  · exact hle_step h4 (by decide) (hle_step h3 (by decide) ha2)
  · exact hle_step h4 (by decide) ha3
  · exact ha4

private theorem retractC5Fun_fixes (f : TightSpanC5) : retractC5Fun f.val = f.val := by
  unfold retractC5Fun
  rw [lowerCoord_fixes_tight, lowerCoord_fixes_tight, lowerCoord_fixes_tight,
    lowerCoord_fixes_tight, lowerCoord_fixes_tight]

private theorem retractC5Fun_dist_le (p q : Fin 5 → ℝ) :
    dist (retractC5Fun p) (retractC5Fun q) ≤ dist p q := by
  unfold retractC5Fun
  exact le_trans (lowerCoord_dist_le 4 _ _) <|
    le_trans (lowerCoord_dist_le 3 _ _) <|
    le_trans (lowerCoord_dist_le 2 _ _) <|
    le_trans (lowerCoord_dist_le 1 _ _) (lowerCoord_dist_le 0 _ _)

/-- `TightSpanC5` is a geodesic metric space (`TauCeti.IsGeodesicSpace`). -/
instance instIsGeodesicSpaceTightSpanC5 : TauCeti.IsGeodesicSpace TightSpanC5 where
  exists_isGeodesicSegment f g := by
    let mix : ℝ → Fin 5 → ℝ := fun t i => (1 - t) * f.val i + t * g.val i
    have hmix_delta : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j, c5Dist i j ≤ mix t i + mix t j := by
      intro t ht i j
      have hf := tightSpanC5_ge (f := f) i j
      have hg := tightSpanC5_ge (f := g) i j
      dsimp only [mix]
      nlinarith [ht.1, ht.2]
    let γ : ℝ → TightSpanC5 := fun t =>
      if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        ⟨retractC5Fun (mix t), retractC5Fun_mem (hmix_delta t ht)⟩
      else f
    refine ⟨γ, TauCeti.isGeodesicSegment_of_dist_le ?_ ?_ ?_⟩
    · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      apply TightSpanC5.ext
      simp only [γ, h0, ↓reduceDIte]
      have hm0 : mix 0 = f.val := by funext i; simp [mix]
      rw [hm0, retractC5Fun_fixes]
    · have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      apply TightSpanC5.ext
      simp only [γ, h1, ↓reduceDIte]
      have hm1 : mix 1 = g.val := by funext i; simp [mix]
      rw [hm1, retractC5Fun_fixes]
    · intro s hs t ht hst
      rw [TightSpanC5.dist_eq, TightSpanC5.dist_eq]
      simp only [γ, hs, ht, ↓reduceDIte]
      calc dist (retractC5Fun (mix s)) (retractC5Fun (mix t))
          ≤ dist (mix s) (mix t) := retractC5Fun_dist_le _ _
        _ ≤ (t - s) * dist f.val g.val := by
            rw [dist_pi_le_iff (mul_nonneg (sub_nonneg.mpr hst) dist_nonneg)]
            intro i
            rw [Real.dist_eq]
            have hdiff : mix s i - mix t i = (t - s) * (f.val i - g.val i) := by
              dsimp only [mix]; ring
            rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hst)]
            have hi : |f.val i - g.val i| ≤ dist f.val g.val := by
              simpa [Real.dist_eq] using dist_le_pi_dist f.val g.val i
            exact mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hst)

/-- `TightSpanC5` is `(1 / 2)`-hyperbolic (Lang 2013, Prop. 1.3 specialized to `C_5`). -/
theorem isDeltaHyperbolic_tightSpanC5 : IsDeltaHyperbolic TightSpanC5 (1 / 2) := by
  apply isDeltaHyperbolic_of_four_point
  intro f₁ f₂ f₃ f₄
  have hexists_max : ∀ f g : TightSpanC5, ∃ x : Fin 5, |f.val x - g.val x| = dist f g := by
    intro f g
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => |f.val i - g.val i|)
    exact ⟨x, by rw [tightSpanC5_dist_eq_sup, hx]⟩
  have hmain : ∀ a b c e : TightSpanC5, ∀ x₁ x₃ : Fin 5,
      a.val x₁ - b.val x₁ = dist a b → c.val x₃ - e.val x₃ = dist c e →
      dist a b + dist c e ≤ max (dist a c + dist b e) (dist a e + dist b c) + 1 := by
    intro a b c e x₁ x₃ h1 h3
    obtain ⟨y₁, hy₁⟩ := tightSpanC5_exists_eq a x₁
    obtain ⟨y₃, hy₃⟩ := tightSpanC5_exists_eq c x₃
    have h4 := c5Dist_four_point x₁ y₁ x₃ y₃
    have h4' : c5Dist x₁ y₁ + c5Dist x₃ y₃ - 1 ≤
        max (c5Dist x₁ x₃ + c5Dist y₁ y₃) (c5Dist x₁ y₃ + c5Dist y₁ x₃) := by linarith
    have hstep : ∀ (p q : TightSpanC5) (i j : Fin 5),
        c5Dist i j - p.val i - q.val j ≤ dist p q := by
      intro p q i j
      have hge := tightSpanC5_ge (f := p) i j
      have hdiff : |p.val j - q.val j| ≤ dist p q := by
        rw [TightSpanC5.dist_eq]
        simpa [Real.dist_eq] using dist_le_pi_dist p.val q.val j
      linarith [le_abs_self (p.val j - q.val j)]
    rcases le_max_iff.mp h4' with hc1 | hc2
    · have hbe := hstep b e x₁ x₃
      have hac := hstep a c y₁ y₃
      linarith [le_max_left (dist a c + dist b e) (dist a e + dist b c)]
    · have hbc := hstep b c x₁ y₃
      have hae := hstep a e y₁ x₃
      linarith [le_max_right (dist a c + dist b e) (dist a e + dist b c)]
  obtain ⟨x₁, hx₁⟩ := hexists_max f₁ f₂
  obtain ⟨x₃, hx₃⟩ := hexists_max f₃ f₄
  have hgoal_eq : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [hgoal_eq]
  rcases le_or_gt 0 (f₁.val x₁ - f₂.val x₁) with h1 | h1 <;>
    rcases le_or_gt 0 (f₃.val x₃ - f₄.val x₃) with h3 | h3
  · rw [abs_of_nonneg h1] at hx₁; rw [abs_of_nonneg h3] at hx₃
    exact hmain f₁ f₂ f₃ f₄ x₁ x₃ hx₁ hx₃
  · rw [abs_of_nonneg h1] at hx₁; rw [abs_of_neg h3] at hx₃
    have h := hmain f₁ f₂ f₄ f₃ x₁ x₃ hx₁ (by rw [dist_comm]; linarith)
    rw [dist_comm f₄ f₃, max_comm] at h
    exact h
  · rw [abs_of_neg h1] at hx₁; rw [abs_of_nonneg h3] at hx₃
    have h := hmain f₂ f₁ f₃ f₄ x₁ x₃ (by rw [dist_comm]; linarith) hx₃
    rw [dist_comm f₂ f₁, add_comm (dist f₂ f₃), add_comm (dist f₂ f₄), max_comm] at h
    exact h
  · rw [abs_of_neg h1] at hx₁; rw [abs_of_neg h3] at hx₃
    have h := hmain f₂ f₁ f₄ f₃ x₁ x₃ (by rw [dist_comm]; linarith) (by rw [dist_comm]; linarith)
    rw [dist_comm f₂ f₁, dist_comm f₄ f₃, add_comm (dist f₂ f₄), add_comm (dist f₂ f₃)] at h
    exact h

/-- Embedding of vertex `k : Fin 5` of `C_5` into `TightSpanC5`. -/
private def c5Vertex (k : Fin 5) : TightSpanC5 where
  val := fun i => c5Dist k i
  tight := by
    intro i
    apply le_antisymm
    · have hle := Finset.le_sup' (fun j => c5Dist i j - c5Dist k j) (Finset.mem_univ k)
      rw [c5Dist_self, sub_zero, c5Dist_comm] at hle
      exact hle
    · rw [Finset.sup'_le_iff]
      intro j _
      have htri := c5Dist_triangle i k j
      rw [c5Dist_comm i k] at htri
      linarith

private theorem dist_c5Vertex (k m : Fin 5) : dist (c5Vertex k) (c5Vertex m) = c5Dist k m := by
  rw [tightSpanC5_dist_eq_sup]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    simp only [c5Vertex, abs_le]
    have h1 := c5Dist_triangle k m i
    have h2 := c5Dist_triangle m k i
    rw [c5Dist_comm m k] at h2
    exact ⟨by linarith, by linarith⟩
  · have hle := Finset.le_sup' (fun i => |(c5Vertex k).val i - (c5Vertex m).val i|)
      (Finset.mem_univ k)
    have hval : |(c5Vertex k).val k - (c5Vertex m).val k| = c5Dist k m := by
      simp [c5Vertex, c5Dist_self, c5Dist_comm m k, abs_of_nonneg (c5Dist_nonneg k m)]
    linarith

/-- Piecewise-linear geodesic segment `v_a → v_b → v_c` in `TightSpanC5` when `a-b-c` is a path
of length `2` in `C_5`. -/
private theorem exists_c5TwoEdgeGeodesic (a b c : Fin 5)
    (hab : c5Dist a b = 1) (hbc : c5Dist b c = 1) (hac : c5Dist a c = 2) :
    ∃ γ : ℝ → TightSpanC5,
      TauCeti.IsGeodesicSegment γ (c5Vertex a) (c5Vertex c) ∧ γ (1 / 2) = c5Vertex b := by
  obtain ⟨γ₁, hγ₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (c5Vertex a) (c5Vertex b)
  obtain ⟨γ₂, hγ₂⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (c5Vertex b) (c5Vertex c)
  let γ : ℝ → TightSpanC5 := fun t => if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  refine ⟨γ, TauCeti.isGeodesicSegment_of_dist_le ?_ ?_ ?_, ?_⟩
  · simp [γ, hγ₁.source]
  · dsimp only [γ]
    split_ifs with h
    · exfalso; linarith
    · rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num]; exact hγ₂.target
  · intro s hs t ht hst
    have hd1 : dist (c5Vertex a) (c5Vertex b) = 1 := by rw [dist_c5Vertex, hab]
    have hd2 : dist (c5Vertex b) (c5Vertex c) = 1 := by rw [dist_c5Vertex, hbc]
    have hd3 : dist (c5Vertex a) (c5Vertex c) = 2 := by rw [dist_c5Vertex, hac]
    rw [hd3]
    dsimp only [γ]
    split_ifs with h1 h2 h2
    · rw [hγ₁.dist_eq (2 * s) ⟨by linarith [hs.1], by linarith⟩
        (2 * t) ⟨by linarith [ht.1], by linarith⟩, hd1, mul_one,
        abs_of_nonpos (by linarith)]
      linarith
    · have htri := dist_triangle (γ₁ (2 * s)) (c5Vertex b) (γ₂ (2 * t - 1))
      have ha1 : dist (γ₁ (2 * s)) (c5Vertex b) = (1 - 2 * s) * 1 := by
        rw [hγ₁.dist_apply_target ⟨by linarith [hs.1], by linarith⟩, hd1]
      have ha2 : dist (c5Vertex b) (γ₂ (2 * t - 1)) = (2 * t - 1) * 1 := by
        rw [hγ₂.dist_source_apply ⟨by linarith, by linarith [ht.2]⟩, hd2]
      linarith
    · linarith
    · rw [hγ₂.dist_eq (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
        (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩, hd2, mul_one,
        abs_of_nonpos (by linarith)]
      linarith
  · dsimp only [γ]
    split_ifs with h
    · rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]; exact hγ₁.target
    · exfalso; exact h le_rfl

/-- **Counterexample to literal Proposition 13:** The tight span
`TightSpanC5` of the 5-cycle `C_5` is a geodesic `(1 / 2)`-hyperbolic metric space containing a
geodesic triangle `[v₀, v₂, v₃]` with tripod-equivalent points `v₁ ∈ [v₀, v₂]` and `v₄ ∈ [v₀, v₃]`
at distance `2 = 4δ > 1 = 2δ`. Hence `2δ`-thinness fails (and `4δ` is sharp). -/
theorem proposition_thintriangles_two_delta_counterexample :
    ∃ (X : Type) (_ : MetricSpace X) (_ : TauCeti.IsGeodesicSpace X) (δ : ℝ),
      0 < δ ∧ IsDeltaHyperbolic X δ ∧ ¬ AllTrianglesThin X (2 * δ) := by
  refine ⟨TightSpanC5, instMetricSpaceTightSpanC5, instIsGeodesicSpaceTightSpanC5, 1 / 2,
    by norm_num, isDeltaHyperbolic_tightSpanC5, ?_⟩
  intro hthin
  obtain ⟨γ02, hγ02, hmid02⟩ := exists_c5TwoEdgeGeodesic 0 1 2
    (by simp [c5Dist, c5DistNat]) (by simp [c5Dist, c5DistNat]) (by simp [c5Dist, c5DistNat])
  obtain ⟨γ03, hγ03, hmid03⟩ := exists_c5TwoEdgeGeodesic 0 4 3
    (by simp [c5Dist, c5DistNat]) (by simp [c5Dist, c5DistNat]) (by simp [c5Dist, c5DistNat])
  obtain ⟨γ23, hγ23⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (c5Vertex 2) (c5Vertex 3)
  have htri := (hthin (c5Vertex 0) (c5Vertex 2) (c5Vertex 3) γ02 γ23 γ03 hγ02 hγ23 hγ03).1
    (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hmid02, hmid03] at htri
  have hd01 : dist (c5Vertex 0) (c5Vertex 1) = 1 := by rw [dist_c5Vertex]; simp [c5Dist, c5DistNat]
  have hd04 : dist (c5Vertex 0) (c5Vertex 4) = 1 := by rw [dist_c5Vertex]; simp [c5Dist, c5DistNat]
  have hd02 : dist (c5Vertex 0) (c5Vertex 2) = 2 := by rw [dist_c5Vertex]; simp [c5Dist, c5DistNat]
  have hd03 : dist (c5Vertex 0) (c5Vertex 3) = 2 := by rw [dist_c5Vertex]; simp [c5Dist, c5DistNat]
  have hd23 : dist (c5Vertex 2) (c5Vertex 3) = 1 := by rw [dist_c5Vertex]; simp [c5Dist, c5DistNat]
  have hd14 : dist (c5Vertex 1) (c5Vertex 4) = 2 := by rw [dist_c5Vertex]; simp [c5Dist, c5DistNat]
  have hgp : Metric.gromovProduct (c5Vertex 0) (c5Vertex 2) (c5Vertex 3) = 3 / 2 := by
    rw [Metric.gromovProduct_eq, hd02, hd03, hd23]; norm_num
  have hle := htri (by linarith) (by linarith)
  linarith

/-! ### Lemmas 15 and 16 -/

/-- Existence of the parameter `t ∈ [0, 1]` on a geodesic `[q', q]` at distance `diam(P) / 2 - δ`
from `q' = f_P(q)`, whenever `2 * δ ≤ diam(P)`. -/
theorem exists_param_diam_half_sub_delta {X : Type*} [PseudoMetricSpace X] {δ : ℝ}
    (hδ : 0 ≤ δ) {P : Finset X} (hP : P.Nonempty) (hdiam : 2 * δ ≤ pointSetDiam P)
    (q : X) {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ (farthestPoint P hP q) q) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, dist (farthestPoint P hP q) (γ t) = pointSetDiam P / 2 - δ := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_isDiametralPair hP
  have hle_qq' : pointSetDiam P / 2 ≤ dist (farthestPoint P hP q) q := by
    have htri := dist_triangle a q b
    have h1 := le_dist_farthestPoint P hP q ha
    have h2 := le_dist_farthestPoint P hP q hb
    rw [dist_comm a q] at htri
    rw [dist_comm (farthestPoint P hP q) q]
    linarith
  obtain ⟨t, ht, hdist, _⟩ :=
    exists_param_on_geodesic hγ (r := pointSetDiam P / 2 - δ) (by linarith) (by linarith)
  exact ⟨t, ht, hdist⟩

/-- **Lemma 15:** Let `(X, d)` be a geodesic `δ`-hyperbolic space in
which every geodesic triangle is `δ'`-thin, `P ⊂ X` nonempty finite with diametral pair `(a*, b*)`
and midpoint `m*` of `[a*, b*]`, `q ∈ X`, and `q' = f_P(q)`. Then the point `m` along `[q', q]` at
distance `diam(P) / 2 - δ` from `q'` satisfies `d(m, m*) ≤ δ + 2δ'`. -/
theorem lemma_farthest_main {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
    {δ δ' : ℝ} (hX : IsDeltaHyperbolic X δ) (hthin : AllTrianglesThin X δ')
    {P : Finset X} (hP : P.Nonempty) {aStar bStar : X} (hdiam : IsDiametralPair P aStar bStar)
    {γStar : ℝ → X} (hγStar : TauCeti.IsGeodesicSegment γStar aStar bStar)
    (q : X) {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ (farthestPoint P hP q) q)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hm : dist (farthestPoint P hP q) (γ t) = pointSetDiam P / 2 - δ) :
    dist (γ t) (γStar (1 / 2)) ≤ δ + 2 * δ' := by
  set q' := farthestPoint P hP q
  have hq'_mem : q' ∈ P := farthestPoint_mem P hP q
  have hδ0 : 0 ≤ δ := by
    have := hX q q q q
    simp only [Metric.gromovProduct_self_left, min_self, zero_sub] at this
    linarith
  have hhalf_ge : 0 ≤ pointSetDiam P / 2 - δ := by
    rw [← hm]; exact dist_nonneg
  -- Handle symmetry between aStar and bStar via a general oriented helper!
  have haux : ∀ (a b : X) (γab : ℝ → X),
      IsDiametralPair P a b → TauCeti.IsGeodesicSegment γab a b →
      dist a q' ≤ dist b q' → dist (γ t) (γab (1 / 2)) ≤ δ + 2 * δ' := by
    intro a b γab hab hγab hle_ab
    have hmax_q : max (dist q a) (dist q b) ≤ dist q q' :=
      max_le (le_dist_farthestPoint P hP q hab.1) (le_dist_farthestPoint P hP q hab.2.1)
    have hchep := lemma_chepoi hX hmax_q
    rw [hab.2.2, dist_comm q' a, dist_comm q' b, max_eq_right hle_ab] at hchep
    have hbq'_le : dist b q' ≤ pointSetDiam P := dist_le_pointSetDiam hab.2.1 hq'_mem
    -- Also dist b q' ≥ diam(P) / 2 by triangle inequality!
    have hbq'_ge_half : pointSetDiam P / 2 ≤ dist b q' := by
      have htri := dist_triangle a q' b
      rw [dist_comm q' b] at htri
      linarith [hab.2.2]
    obtain ⟨γbq', hγbq'⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment b q'
    obtain ⟨γqb, hγqb⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment q b
    obtain ⟨γaq', hγaq'⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment a q'
    -- m₁ on [q', b] (= γbq'.reverse) at distance diam(P) / 2 - δ from q'.
    obtain ⟨s₁, hs₁, hm1_q', hm1_b⟩ :=
      exists_param_on_geodesic hγbq'.reverse hhalf_ge (by rw [dist_comm]; linarith)
    set m₁ := γbq' (1 - s₁)
    have hm1_eq : m₁ = γbq' (1 - s₁) := rfl
    have hgp1 : pointSetDiam P / 2 - δ ≤ Metric.gromovProduct q' b q := by
      rw [Metric.gromovProduct_eq, dist_comm q' b, dist_comm q' q]
      have h1 : dist q b ≤ dist q q' := le_dist_farthestPoint P hP q hab.2.1
      rw [dist_comm b q]
      linarith
    have hmm1 : dist (γ t) m₁ ≤ δ' := by
      have htri := (hthin q' q b γ γqb (fun x => γbq' (1 - x)) hγ hγqb hγbq'.reverse).1
        t ht s₁ hs₁ (by linarith) (by rw [hm, Metric.gromovProduct_comm]; exact hgp1)
      exact htri
    -- m₂ on [b, q'] at distance diam(P) / 2 from b.
    obtain ⟨s₂, hs₂, hm2_b, _⟩ :=
      exists_param_on_geodesic hγbq' (by linarith [pointSetDiam_nonneg P]) hbq'_ge_half
    set m₂ := γbq' s₂
    have hgp2 : pointSetDiam P / 2 ≤ Metric.gromovProduct b a q' := by
      rw [Metric.gromovProduct_eq, dist_comm b a, hab.2.2]
      linarith
    have hm2_star : dist m₂ (γab (1 / 2)) ≤ δ' := by
      have hmid_dist : dist b (γab (1 / 2)) = pointSetDiam P / 2 := by
        rw [dist_comm, hγab.dist_apply_target ⟨by norm_num, by norm_num⟩, hab.2.2]
        ring
      have htri := (hthin b q' a γbq' (fun x => γaq' (1 - x)) (fun x => γab (1 - x))
        hγbq' hγaq'.reverse hγab.reverse).1 s₂ hs₂ (1 / 2) ⟨by norm_num, by norm_num⟩
        (by
          change dist b m₂ = dist b (γab (1 - 1 / 2))
          rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hm2_b, hmid_dist])
        (by rw [Metric.gromovProduct_comm]; exact le_trans (by linarith) hgp2)
      dsimp only at htri
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rwa [hhalf] at htri
    -- Bound dist m₁ m₂ ≤ δ along the geodesic segment γbq'!
    have hm1m2 : dist m₁ m₂ ≤ δ := by
      have hs1' : 1 - s₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩
      have h1_dist : (1 - s₁) * dist b q' = dist b q' - (pointSetDiam P / 2 - δ) := by
        have := hγbq'.dist_source_apply hs1'
        have hm1_b' : dist (γbq' (1 - s₁)) b = dist b q' - (pointSetDiam P / 2 - δ) := by
          simpa [dist_comm q' b] using hm1_b
        rw [dist_comm] at hm1_b'
        linarith
      have h2_dist : s₂ * dist b q' = pointSetDiam P / 2 := by
        rw [← hγbq'.dist_source_apply hs₂, hm2_b]
      rw [hγbq'.dist_eq (1 - s₁) hs1' s₂ hs₂]
      have heq_mul : |1 - s₁ - s₂| * dist b q' =
          |(1 - s₁) * dist b q' - s₂ * dist b q'| := by
        rw [← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
      rw [heq_mul, h1_dist, h2_dist, abs_le]
      exact ⟨by linarith, by linarith⟩
    have htri1 := dist_triangle (γ t) m₁ (γab (1 / 2))
    have htri2 := dist_triangle m₁ m₂ (γab (1 / 2))
    linarith
  rcases le_total (dist aStar q') (dist bStar q') with hle | hle
  · exact haux aStar bStar γStar hdiam hγStar hle
  · have hdiam_rev : IsDiametralPair P bStar aStar :=
      ⟨hdiam.2.1, hdiam.1, by rw [dist_comm]; exact hdiam.2.2⟩
    have h := haux bStar aStar (fun x => γStar (1 - x)) hdiam_rev hγStar.reverse hle
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rwa [hhalf] at h

/-- **Lemma 16:** Under the hypotheses of Lemma 15, let `â = f_P(p₁)`,
`b̂ = f_P(â)`, and `m̂` be the midpoint of `[â, b̂]`. The point `m` along `[q', q]` at distance
`diam(P) / 2 - δ` from `q' = f_P(q)` satisfies `d(m, m̂) ≤ 3δ + 4δ'`. -/
theorem lemma_farthest2 {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X]
    {δ δ' : ℝ} (hX : IsDeltaHyperbolic X δ) (hthin : AllTrianglesThin X δ')
    {P : Finset X} (hP : P.Nonempty) (p₁ : X)
    {γApprox : ℝ → X}
    (hγApprox : TauCeti.IsGeodesicSegment γApprox
      (farthestPoint P hP p₁) (farthestPoint P hP (farthestPoint P hP p₁)))
    (q : X) {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ (farthestPoint P hP q) q)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hm : dist (farthestPoint P hP q) (γ t) = pointSetDiam P / 2 - δ) :
    dist (γ t) (γApprox (1 / 2)) ≤ 3 * δ + 4 * δ' := by
  set aHat := farthestPoint P hP p₁
  set bHat := farthestPoint P hP aHat
  obtain ⟨aStar, bStar, hdiam⟩ := exists_isDiametralPair hP
  obtain ⟨γStar, hγStar⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment aStar bStar
  have hchep := corollary_chepoi hX hP p₁
  have h1 : dist (γ t) (γStar (1 / 2)) ≤ δ + 2 * δ' :=
    lemma_farthest_main hX hthin hP hdiam hγStar q hγ ht hm
  have hhalf_ge : 0 ≤ pointSetDiam P / 2 - δ := by rw [← hm]; exact dist_nonneg
  have hhalf_le : pointSetDiam P / 2 - δ ≤ dist bHat aHat := by
    rw [dist_comm]; linarith [hchep.2]
  obtain ⟨s₃, hs₃, hm3_dist, _⟩ :=
    exists_param_on_geodesic hγApprox.reverse hhalf_ge hhalf_le
  have h2 : dist (γApprox (1 - s₃)) (γStar (1 / 2)) ≤ δ + 2 * δ' :=
    lemma_farthest_main hX hthin hP hdiam hγStar aHat hγApprox.reverse hs₃ hm3_dist
  have h3 : dist (γApprox (1 - s₃)) (γApprox (1 / 2)) ≤ δ := by
    have hs3' : 1 - s₃ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs₃.2], by linarith [hs₃.1]⟩
    have hm3_from_b : s₃ * dist aHat bHat = pointSetDiam P / 2 - δ := by
      have := hγApprox.dist_apply_target hs3'
      rw [sub_sub_cancel, dist_comm] at this
      linarith [hm3_dist]
    rw [hγApprox.dist_eq (1 - s₃) hs3' (1 / 2) ⟨by norm_num, by norm_num⟩]
    have heq : |1 - s₃ - 1 / 2| * dist aHat bHat =
        |dist aHat bHat / 2 - s₃ * dist aHat bHat| := by
      have h1' : (1 - s₃ - 1 / 2) * dist aHat bHat =
          dist aHat bHat / 2 - s₃ * dist aHat bHat := by ring
      rw [← h1', abs_mul, abs_of_nonneg (dist_nonneg (x := aHat) (y := bHat))]
    rw [heq, hm3_from_b, abs_le]
    exact ⟨by linarith [hchep.1, hchep.2], by linarith [hchep.1, hchep.2]⟩
  have ht1 := dist_triangle (γ t) (γStar (1 / 2)) (γApprox (1 - s₃))
  have ht2 := dist_triangle (γ t) (γApprox (1 - s₃)) (γApprox (1 / 2))
  rw [dist_comm (γStar (1 / 2)) (γApprox (1 - s₃))] at ht1
  linarith

theorem seven_mul_log_three_lt_eight : 7 * Real.log 3 < 8 := by
  have h3_7 : (3 : ℝ) ^ 7 = 2187 := by norm_num
  have hexp1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (2187 : ℝ) < Real.exp 8 := by
    have h1 : (2187 : ℝ) < (2.718 : ℝ) ^ 8 := by norm_num
    have h2 : (2.718 : ℝ) ^ 8 < Real.exp 1 ^ 8 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have h3 : Real.exp 1 ^ 8 = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hlog : Real.log ((3 : ℝ) ^ 7) < 8 := by
    rw [Real.log_lt_iff_lt_exp (by positivity), h3_7]
    exact hpow
  rwa [Real.log_pow] at hlog

/-- Specialization of **Lemma 16** to `(𝔹^D, d_H)`:
`d_H(m, m̂) ≤ 7 * log 3 < 8`. -/
theorem lemma_farthest2_poincareBall {D : ℕ} {P : Finset (PoincareBall D)} (hP : P.Nonempty)
    (p₁ : PoincareBall D)
    {γApprox : ℝ → PoincareBall D}
    (hγApprox : TauCeti.IsGeodesicSegment γApprox
      (farthestPoint P hP p₁) (farthestPoint P hP (farthestPoint P hP p₁)))
    (q : PoincareBall D) {γ : ℝ → PoincareBall D}
    (hγ : TauCeti.IsGeodesicSegment γ (farthestPoint P hP q) q)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hm : dist (farthestPoint P hP q) (γ t) = pointSetDiam P / 2 - Real.log 3) :
    dist (γ t) (γApprox (1 / 2)) ≤ 7 * Real.log 3 ∧ dist (γ t) (γApprox (1 / 2)) < 8 := by
  have h := lemma_farthest2 (proposition_HDhyperbolicity D) (proposition_HDthin D) hP p₁ hγApprox
    q hγ ht hm
  have h7 : dist (γ t) (γApprox (1 / 2)) ≤ 7 * Real.log 3 := by linarith
  exact ⟨h7, lt_of_le_of_lt h7 seven_mul_log_three_lt_eight⟩

end Papers.arxiv_2510_27491

end
