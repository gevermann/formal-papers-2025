module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin R. Putland, "The cycloid as
   brachistochrone: A one-page proof, from first principles, without calculus", arXiv:2507.22548
   (v1), https://arxiv.org/abs/2507.22548v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22548.Brachistochrone
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Strict Interior Descent and Descending-Branch Uniqueness

Proves that any admissible gravitational path from $O = (0, 0)$ to $Z = P_a(\theta_Z)$
($\theta_Z \in (0, 2\pi]$) achieving the minimum transit time $T = \theta_Z \sqrt{a / g}$ stays
strictly below $y = 0$ on the open interval $(0, T)$, and coincides identically with the inverted
cycloid trajectory on any descending segment $[0, t_1]$ ($t_1 \le \pi\sqrt{a/g}$) synchronized
with the rightward cycloidal wavefront.

## Main declarations

- `Papers.arxiv_2507_22548.interior_height_neg_of_least_time`: Any least-time gravitational path
  satisfies $-2a \le \gamma(t)_1 \le 0$ on $[0, T]$ and $\gamma(t)_1 < 0$ on $(0, T)$.
- `Papers.arxiv_2507_22548.descending_eq_cycloid`: Uniqueness of the descending cycloid
  trajectory on $[0, t_1]$ ($t_1 \le \pi\sqrt{a/g}$) from wavefront equality at $t_1$.

## Source correspondence

- `brach2.tex` lines 81–84 and 126–154 (Path of least time).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22548

lemma hasDerivAt_arccos_one_add_div {a g y : ℝ} (ha : 0 < a)
    (hy_low : -2 * a < y) (hy_high : y < 0) :
    HasDerivAt (fun t ↦ Real.arccos (1 + t / a) * Real.sqrt (a / g))
      (-(1 / Real.sqrt (-y * (2 * a + y))) * Real.sqrt (a / g)) y := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  let s : ℝ → ℝ := fun t ↦ 1 + t / a
  have hs_deriv : HasDerivAt s (1 / a) y := by
    have hd : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + t * a⁻¹) (0 + 1 * a⁻¹) y :=
      (hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_id y).mul_const a⁻¹)
    convert hd using 1
    · ext t; simp [s, div_eq_mul_inv]
    · ring
  have hs_gt : -1 < s y := by
    dsimp only [s]
    have h1 : (-2 * a) / a < y / a := div_lt_div_of_pos_right hy_low ha
    have h2 : (-2 * a) / a = -2 := by field_simp
    linarith
  have hs_lt : s y < 1 := by
    dsimp only [s]
    have h1 : y / a < 0 / a := div_lt_div_of_pos_right hy_high ha
    rw [zero_div] at h1
    linarith
  have h1_sub_sq : 1 - (s y) ^ 2 = (-y * (2 * a + y)) / a ^ 2 := by
    dsimp only [s]; field_simp; ring
  have harc : HasDerivAt (fun t ↦ Real.arccos (s t))
      (-(1 / Real.sqrt (1 - (s y) ^ 2)) * (1 / a)) y :=
    (Real.hasDerivAt_arccos (ne_of_gt hs_gt) (ne_of_lt hs_lt)).comp y hs_deriv
  refine (harc.mul_const (Real.sqrt (a / g))).congr_deriv ?_
  congr 1
  have hy_neg : 0 < -y := by linarith
  have h2ay_pos : 0 < 2 * a + y := by linarith
  have hsqrt_eq : Real.sqrt (1 - (s y) ^ 2) = Real.sqrt (-y * (2 * a + y)) / a := by
    rw [h1_sub_sq, Real.sqrt_div (by nlinarith), Real.sqrt_sq (le_of_lt ha)]
  rw [hsqrt_eq]
  have hprod_ne : Real.sqrt (-y * (2 * a + y)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (mul_pos hy_neg h2ay_pos))
  field_simp

private lemma horizontal_disp_interval_bound {T s₁ s₂ v_max : ℝ} {γ : ℝ → Plane}
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ T)
    (hcont : ContinuousOn γ (Set.Icc 0 T))
    (hspeed : ∀ t ∈ Set.Ioo s₁ s₂,
      HasDerivAt γ (deriv γ t) t ∧ ‖deriv γ t‖ ≤ v_max) :
    γ s₂ 0 - γ s₁ 0 ≤ v_max * (s₂ - s₁) := by
  let f : ℝ → ℝ := fun t ↦ γ t 0 - v_max * t
  have hf_cont : ContinuousOn f (Set.Icc s₁ s₂) := by
    have h0 : ContinuousOn (fun t ↦ γ t 0) (Set.Icc s₁ s₂) :=
      ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_continuousOn
        hcont).mono (Set.Icc_subset_Icc hs₁ hs₂)
    exact h0.sub (continuous_const.mul continuous_id).continuousOn
  have hf_deriv : ∀ t ∈ Set.Ioo s₁ s₂, HasDerivAt f (deriv γ t 0 - v_max) t := by
    intro t ht
    have hd0 : HasDerivAt (fun s ↦ γ s 0) (deriv γ t 0) t :=
      (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        t (hspeed t ht).1
    have hlin : HasDerivAt (fun s : ℝ ↦ v_max * s) v_max t := by
      simpa using (hasDerivAt_id t).const_mul v_max
    exact hd0.sub hlin
  have hf_anti : AntitoneOn f (Set.Icc s₁ s₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s₁ s₂) hf_cont
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact (hf_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hf_deriv t ht).deriv, sub_nonpos]
      have hcoord_le : deriv γ t 0 ≤ ‖deriv γ t‖ := by
        calc deriv γ t 0 ≤ |deriv γ t 0| := le_abs_self _
          _ = ‖deriv γ t 0‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖deriv γ t‖ := PiLp.norm_apply_le (deriv γ t) 0
      linarith [(hspeed t ht).2]
  have hle := hf_anti ⟨le_refl s₁, hs₁₂⟩ ⟨hs₁₂, le_rfl⟩ hs₁₂
  dsimp only [f] at hle
  linarith

private lemma horizontal_disp_strict_lt_left_of_zero {a g T t₀ : ℝ} {γ : ℝ → Plane}
    (ha : 0 < a) (hg : 0 < g) (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ T)
    (hcont : ContinuousOn γ (Set.Icc 0 T))
    (hstrip : ∀ t ∈ Set.Icc 0 T, -2 * a ≤ γ t 1)
    (hnonpos : ∀ t ∈ Set.Icc 0 T, γ t 1 ≤ 0)
    (hderiv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt γ (deriv γ t) t ∧ ‖deriv γ t‖ = gravitationalSpeed g (γ t 1))
    (hzero : γ t₀ 1 = 0) :
    γ t₀ 0 - γ 0 0 < matchingHorizontalSpeed g a * t₀ := by
  have hu_pos : 0 < matchingHorizontalSpeed g a := matchingHorizontalSpeed_pos hg ha
  have hy_cont : ContinuousOn (fun t ↦ γ t 1) (Set.Icc 0 T) :=
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_continuousOn hcont
  have hnhds : ∀ᶠ t in nhdsWithin t₀ (Set.Icc 0 T), -a < γ t 1 := by
    have h1 := (hy_cont t₀ ⟨le_of_lt ht₀_pos, ht₀_le⟩).tendsto
    rw [hzero] at h1
    exact h1.eventually (eventually_gt_nhds (by linarith))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    (nhdsWithin_hasBasis Metric.nhds_basis_ball (Set.Icc 0 T)).eventually_iff.mp hnhds
  set t₁ : ℝ := max 0 (t₀ - δ / 2)
  have ht₁_lt : t₁ < t₀ := max_lt ht₀_pos (by linarith)
  have ht₁_nonneg : 0 ≤ t₁ := le_max_left 0 _
  have ht₁_le_T : t₁ ≤ T := le_trans (le_of_lt ht₁_lt) ht₀_le
  have hd1 : γ t₁ 0 - γ 0 0 ≤ matchingHorizontalSpeed g a * (t₁ - 0) := by
    refine horizontal_disp_interval_bound le_rfl ht₁_nonneg ht₁_le_T hcont
      (fun t ht ↦ ?_)
    have ht_in : t ∈ Set.Ioo 0 T := ⟨ht.1, lt_of_lt_of_le ht.2 ht₁_le_T⟩
    refine ⟨(hderiv t ht_in).1, ?_⟩
    rw [(hderiv t ht_in).2, gravitationalSpeed_eq, matchingHorizontalSpeed_eq]
    have hb1 := hstrip t ⟨le_of_lt ht_in.1, le_of_lt ht_in.2⟩
    have hb2 := hnonpos t ⟨le_of_lt ht_in.1, le_of_lt ht_in.2⟩
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hd2 : γ t₀ 0 - γ t₁ 0 ≤ Real.sqrt (2 * g * a) * (t₀ - t₁) := by
    refine horizontal_disp_interval_bound ht₁_nonneg (le_of_lt ht₁_lt) ht₀_le
      hcont (fun t ht ↦ ?_)
    have ht_in : t ∈ Set.Ioo 0 T := ⟨lt_of_le_of_lt ht₁_nonneg ht.1, lt_of_lt_of_le ht.2 ht₀_le⟩
    refine ⟨(hderiv t ht_in).1, ?_⟩
    rw [(hderiv t ht_in).2, gravitationalSpeed_eq]
    have hmem_ball : t ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [ht.2])]
      have hge : t₀ - δ / 2 ≤ t₁ := le_max_right 0 _
      linarith [ht.1]
    have hgt_neg_a : -a < γ t 1 :=
      hδ_ball ⟨hmem_ball, ⟨le_of_lt ht_in.1, le_of_lt ht_in.2⟩⟩
    have hb2 := hnonpos t ⟨le_of_lt ht_in.1, le_of_lt ht_in.2⟩
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsp_lt : Real.sqrt (2 * g * a) < matchingHorizontalSpeed g a := by
    rw [matchingHorizontalSpeed_eq]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hmul_lt : Real.sqrt (2 * g * a) * (t₀ - t₁) < matchingHorizontalSpeed g a * (t₀ - t₁) :=
    mul_lt_mul_of_pos_right hsp_lt (by linarith)
  linarith

private lemma horizontal_disp_strict_lt_right_of_zero {a g T t₁ : ℝ} {γ : ℝ → Plane}
    (ha : 0 < a) (hg : 0 < g) (ht₁_nonneg : 0 ≤ t₁) (ht₁_lt : t₁ < T)
    (hcont : ContinuousOn γ (Set.Icc 0 T))
    (hstrip : ∀ t ∈ Set.Icc 0 T, -2 * a ≤ γ t 1)
    (hnonpos : ∀ t ∈ Set.Icc 0 T, γ t 1 ≤ 0)
    (hderiv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt γ (deriv γ t) t ∧ ‖deriv γ t‖ = gravitationalSpeed g (γ t 1))
    (hzero : γ t₁ 1 = 0) :
    γ T 0 - γ t₁ 0 < matchingHorizontalSpeed g a * (T - t₁) := by
  have hu_pos : 0 < matchingHorizontalSpeed g a := matchingHorizontalSpeed_pos hg ha
  have hy_cont : ContinuousOn (fun t ↦ γ t 1) (Set.Icc 0 T) :=
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_continuousOn hcont
  have hnhds : ∀ᶠ t in nhdsWithin t₁ (Set.Icc 0 T), -a < γ t 1 := by
    have h1 := (hy_cont t₁ ⟨ht₁_nonneg, le_of_lt ht₁_lt⟩).tendsto
    rw [hzero] at h1
    exact h1.eventually (eventually_gt_nhds (by linarith))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    (nhdsWithin_hasBasis Metric.nhds_basis_ball (Set.Icc 0 T)).eventually_iff.mp hnhds
  set t₂ : ℝ := min T (t₁ + δ / 2)
  have ht₁_lt_t₂ : t₁ < t₂ := lt_min ht₁_lt (by linarith)
  have ht₂_le_T : t₂ ≤ T := min_le_left T _
  have hd1 : γ t₂ 0 - γ t₁ 0 ≤ Real.sqrt (2 * g * a) * (t₂ - t₁) := by
    refine horizontal_disp_interval_bound ht₁_nonneg (le_of_lt ht₁_lt_t₂)
      ht₂_le_T hcont (fun t ht ↦ ?_)
    have ht_in : t ∈ Set.Ioo 0 T := ⟨lt_of_le_of_lt ht₁_nonneg ht.1, lt_of_lt_of_le ht.2 ht₂_le_T⟩
    refine ⟨(hderiv t ht_in).1, ?_⟩
    rw [(hderiv t ht_in).2, gravitationalSpeed_eq]
    have hmem_ball : t ∈ Metric.ball t₁ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [ht.1])]
      have hle : t₂ ≤ t₁ + δ / 2 := min_le_right T _
      linarith [ht.2]
    have hgt_neg_a : -a < γ t 1 :=
      hδ_ball ⟨hmem_ball, ⟨le_of_lt ht_in.1, le_of_lt ht_in.2⟩⟩
    have hb2 := hnonpos t ⟨le_of_lt ht_in.1, le_of_lt ht_in.2⟩
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hd2 : γ T 0 - γ t₂ 0 ≤ matchingHorizontalSpeed g a * (T - t₂) := by
    refine horizontal_disp_interval_bound
      (le_trans ht₁_nonneg (le_of_lt ht₁_lt_t₂)) ht₂_le_T le_rfl hcont (fun t ht ↦ ?_)
    have ht_in : t ∈ Set.Ioo 0 T :=
      ⟨lt_of_le_of_lt (le_trans ht₁_nonneg (le_of_lt ht₁_lt_t₂)) ht.1, ht.2⟩
    refine ⟨(hderiv t ht_in).1, ?_⟩
    rw [(hderiv t ht_in).2, gravitationalSpeed_eq, matchingHorizontalSpeed_eq]
    have hb1 := hstrip t ⟨le_of_lt ht_in.1, le_of_lt ht_in.2⟩
    have hb2 := hnonpos t ⟨le_of_lt ht_in.1, le_of_lt ht_in.2⟩
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsp_lt : Real.sqrt (2 * g * a) < matchingHorizontalSpeed g a := by
    rw [matchingHorizontalSpeed_eq]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hmul_lt : Real.sqrt (2 * g * a) * (t₂ - t₁) < matchingHorizontalSpeed g a * (t₂ - t₁) :=
    mul_lt_mul_of_pos_right hsp_lt (by linarith)
  linarith

private lemma shifted_isGravitationalPath {g T t₁ : ℝ} {Z : Plane} {γ : ℝ → Plane}
    (ht₁_pos : 0 < t₁) (ht₁_lt : t₁ < T)
    (hpath : IsGravitationalPath g T Z γ) (hzero : γ t₁ 1 = 0) :
    IsGravitationalPath g (T - t₁) (Z - vec2 (γ t₁ 0) 0)
      (fun s ↦ γ (t₁ + s) - vec2 (γ t₁ 0) 0) := by
  rw [isGravitationalPath_iff] at hpath ⊢
  obtain ⟨_, hcont, _, hγT, hnonpos, hderiv⟩ := hpath
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ContinuousOn (fun s ↦ γ (t₁ + s)) (Set.Icc 0 (T - t₁)) :=
      hcont.comp (continuous_const.add continuous_id).continuousOn
        (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    exact h1.sub continuousOn_const
  · rw [add_zero]
    exact plane_ext (by simp [vec2_zero]) (by simp [vec2_one, hzero])
  · have hadd : t₁ + (T - t₁) = T := by ring
    rw [hadd, hγT]
  · intro s hs
    simp only [PiLp.sub_apply, vec2_one, sub_zero]
    exact hnonpos (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro s hs
    have hs_in : t₁ + s ∈ Set.Ioo 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hd_add : HasDerivAt (fun r : ℝ ↦ t₁ + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add t₁
    have hd_comp : HasDerivAt (fun r ↦ γ (t₁ + r) - vec2 (γ t₁ 0) 0)
        (deriv γ (t₁ + s)) s := by
      have hd_g : HasDerivAt (fun r ↦ γ (t₁ + r)) ((1 : ℝ) • deriv γ (t₁ + s)) s :=
        ((hderiv (t₁ + s) hs_in).1).scomp s hd_add
      rw [one_smul] at hd_g
      exact hd_g.sub_const (vec2 (γ t₁ 0) 0)
    rw [hd_comp.deriv]
    refine ⟨hd_comp, ?_⟩
    simp only [PiLp.sub_apply, vec2_one, sub_zero]
    exact (hderiv (t₁ + s) hs_in).2

private lemma prefix_isGravitationalPath {g T t₁ : ℝ} {Z : Plane} {γ : ℝ → Plane}
    (ht₁_pos : 0 < t₁) (ht₁_le : t₁ ≤ T) (hpath : IsGravitationalPath g T Z γ) :
    IsGravitationalPath g t₁ (γ t₁) γ := by
  rw [isGravitationalPath_iff] at hpath ⊢
  obtain ⟨_, hcont, hγ0, _, hnonpos, hderiv⟩ := hpath
  exact ⟨ht₁_pos, hcont.mono (Set.Icc_subset_Icc_right ht₁_le), hγ0, rfl,
    fun t ht ↦ hnonpos t ⟨ht.1, le_trans ht.2 ht₁_le⟩,
    fun t ht ↦ hderiv t ⟨ht.1, lt_of_lt_of_le ht.2 ht₁_le⟩⟩

/-- Any admissible gravitational path to $Z = P_a(\theta_Z)$ ($\theta_Z \in (0, 2\pi]$) achieving
the minimum time $T = \theta_Z \sqrt{a / g}$ stays inside $[-2a, 0]$ on $[0, T]$ and strictly
below the horizontal line $y = 0$ on $(0, T)$. -/
theorem interior_height_neg_of_least_time {g a θZ T : ℝ} {γ : ℝ → Plane}
    (hg : 0 < g) (ha : 0 < a) (hθ0 : 0 < θZ) (hθ2pi : θZ ≤ 2 * Real.pi)
    (hpath : IsGravitationalPath g T (invertedCycloid a θZ) γ)
    (heq_time : T = θZ * Real.sqrt (a / g)) :
    (∀ t ∈ Set.Icc 0 T, -2 * a ≤ γ t 1) ∧
    (∀ t ∈ Set.Ioo 0 T, γ t 1 < 0) := by
  have ⟨hstrip, hbot_imp⟩ := strip_and_bottom_of_least_time hg ha hθ0 hθ2pi hpath heq_time
  refine ⟨hstrip, ?_⟩
  have hpath' := hpath
  rw [isGravitationalPath_iff] at hpath'
  obtain ⟨hT_pos, hcont, hγ0, hγT, hnonpos, hderiv⟩ := hpath'
  have hu_pos : 0 < matchingHorizontalSpeed g a := matchingHorizontalSpeed_pos hg ha
  have hu_eq : matchingHorizontalSpeed g a = 2 * Real.sqrt g * Real.sqrt a := by
    rw [matchingHorizontalSpeed_eq]
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
      Real.sqrt_mul (le_of_lt hg)]
    ring
  have huT_eq : matchingHorizontalSpeed g a * T = 2 * a * θZ := by
    rw [heq_time, hu_eq, Real.sqrt_div (le_of_lt ha)]
    have hg_ne : Real.sqrt g ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg)
    have ha_ne : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
    have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
    field_simp
    nlinarith
  intro t₁ ht₁
  rcases lt_or_eq_of_le (hnonpos t₁ ⟨le_of_lt ht₁.1, le_of_lt ht₁.2⟩) with hlt | hzero
  · exact hlt
  · exfalso
    have hdx_left := horizontal_disp_strict_lt_left_of_zero ha hg ht₁.1 (le_of_lt ht₁.2)
      hcont hstrip hnonpos hderiv hzero
    rw [hγ0, origin2_zero, sub_zero] at hdx_left
    let γ_shift : ℝ → Plane := fun s ↦ γ (t₁ + s) - vec2 (γ t₁ 0) 0
    have hshift := shifted_isGravitationalPath ht₁.1 ht₁.2 hpath hzero
    have hshift' := hshift
    rw [isGravitationalPath_iff] at hshift'
    obtain ⟨_, hscont, hs0, hsT, hsnonpos, hsderiv⟩ := hshift'
    rcases le_total θZ Real.pi with hθpi | hθpi
    · have hyZ_neg : (invertedCycloid a θZ - vec2 (γ t₁ 0) 0) 1 < 0 := by
        simp only [PiLp.sub_apply, vec2_one, sub_zero, invertedCycloid_one_coord]
        have hθ2 : 2 * (θZ / 2) = θZ := by ring
        have hcos : Real.cos θZ = 1 - 2 * Real.sin (θZ / 2) ^ 2 := by
          have h1 := Real.cos_two_mul (θZ / 2)
          have h2 := Real.sin_sq_add_cos_sq (θZ / 2)
          rw [hθ2] at h1; linarith
        have hsin : 0 < Real.sin (θZ / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [hcos]; nlinarith [sq_pos_of_pos hsin]
      let S : Set ℝ := {s ∈ Set.Icc 0 (T - t₁) | γ_shift s 1 = 0}
      have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, by linarith [ht₁.2]⟩, by
        dsimp only [γ_shift]; rw [hs0, origin2_one]⟩
      have hS_bdd : BddAbove S := ⟨T - t₁, fun s hs ↦ hs.1.2⟩
      have hS_closed : IsClosed S := by
        have h1 : ContinuousOn (fun s ↦ γ_shift s 1) (Set.Icc 0 (T - t₁)) :=
          (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_continuousOn hscont
        exact h1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      let s₀ : ℝ := sSup S
      have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have hs₀_lt : s₀ < T - t₁ := by
        rcases lt_or_eq_of_le hs₀_mem.1.2 with hlt | heq
        · exact hlt
        · exfalso
          have h1 := hs₀_mem.2
          dsimp only [γ_shift] at h1
          rw [heq, hsT] at h1
          linarith
      have hneg_after : ∀ s ∈ Set.Ioo s₀ (T - t₁), γ_shift s 1 < 0 := by
        intro s hs
        have hle := hsnonpos s ⟨le_trans hs₀_mem.1.1 (le_of_lt hs.1), le_of_lt hs.2⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          have hmem : s ∈ S := ⟨⟨le_trans hs₀_mem.1.1 (le_of_lt hs.1), le_of_lt hs.2⟩, heq⟩
          have hle_sup := le_csSup hS_bdd hmem
          linarith [hs.1]
      have hstrip_s : ∀ s ∈ Set.Icc 0 (T - t₁), -2 * a ≤ γ_shift s 1 := by
        intro s hs
        dsimp only [γ_shift]
        simp only [PiLp.sub_apply, vec2_one, sub_zero]
        exact hstrip (t₁ + s) ⟨by linarith [ht₁.1, hs.1], by linarith [hs.2]⟩
      have hb1 : wavefrontTimeRight a g (γ_shift s₀) - wavefrontTimeRight a g origin2 ≤ s₀ := by
        have hx := horizontal_displacement_le_speed_time hg hs₀_mem.1.1 hs₀_mem.1.2 hscont
          (fun s hs ↦ ⟨hstrip_s s hs, hsnonpos s hs⟩) hsderiv
        rw [hs0, origin2_zero] at hx
        have hwf : wavefrontTimeRight a g (γ_shift s₀) =
            (γ_shift s₀ 0 - a * Real.pi) / matchingHorizontalSpeed g a := by
          rw [wavefrontTimeRight_eq, hs₀_mem.2, wavefrontProfile_at_zero ha]
        rw [hwf, wavefrontTimeRight_origin ha]
        have hdiff : (γ_shift s₀ 0 - a * Real.pi) / matchingHorizontalSpeed g a -
            -(a * Real.pi) / matchingHorizontalSpeed g a =
            γ_shift s₀ 0 / matchingHorizontalSpeed g a := by ring
        rw [hdiff, div_le_iff₀ hu_pos]; linarith
      have hb2 : wavefrontTimeRight a g (invertedCycloid a θZ - vec2 (γ t₁ 0) 0) -
          wavefrontTimeRight a g (γ_shift s₀) ≤ T - t₁ - s₀ := by
        rw [← hsT]
        exact wavefrontTimeRight_interval_bound ha hg hs₀_mem.1.1 (le_of_lt hs₀_lt) le_rfl
          hscont (fun s hs ↦ hstrip_s s ⟨le_trans hs₀_mem.1.1 hs.1, hs.2⟩)
          hneg_after hsderiv
      have hdiff_wf : wavefrontTimeRight a g (invertedCycloid a θZ - vec2 (γ t₁ 0) 0) -
          wavefrontTimeRight a g origin2 =
          (wavefrontTimeRight a g (invertedCycloid a θZ) - wavefrontTimeRight a g origin2) -
          γ t₁ 0 / matchingHorizontalSpeed g a := by
        rw [wavefrontTimeRight_eq, wavefrontTimeRight_eq, wavefrontTimeRight_eq]
        simp only [PiLp.sub_apply, vec2_zero, vec2_one, sub_zero]
        ring
      rw [wavefrontTimeRight_invertedCycloid ha hg (le_of_lt hθ0) hθpi, ← heq_time] at hdiff_wf
      have hle_T : T - γ t₁ 0 / matchingHorizontalSpeed g a ≤ T - t₁ := by linarith
      have hle_u : t₁ ≤ γ t₁ 0 / matchingHorizontalSpeed g a := by linarith
      rw [le_div_iff₀ hu_pos] at hle_u
      linarith
    · obtain ⟨tB, htB_mem, htB_eq⟩ := hbot_imp hθpi
      rcases lt_trichotomy t₁ tB with hltB | rfl | hgtB
      · have hwf_s := two_branch_wavefront_lower_bound hg ha hshift
          (fun s hs ↦ by
            dsimp only [γ_shift]
            simp only [PiLp.sub_apply, vec2_one, sub_zero]
            exact hstrip (t₁ + s) ⟨by linarith [ht₁.1, hs.1], by linarith [hs.2]⟩)
          ⟨tB - t₁, ⟨by linarith, by linarith [htB_mem.2]⟩, by
            dsimp only [γ_shift]
            simp only [PiLp.sub_apply, vec2_one, sub_zero, add_sub_cancel, htB_eq]⟩
        rw [scaledWavefrontTime_eq] at hwf_s
        simp only [PiLp.sub_apply, vec2_zero, vec2_one, sub_zero] at hwf_s
        have hsc_rel : (invertedCycloid a θZ 0 - γ t₁ 0 + a * Real.pi +
            wavefrontProfile a (invertedCycloid a θZ 1)) / matchingHorizontalSpeed g a =
            scaledWavefrontTime g (invertedCycloid a θZ 0) (invertedCycloid a θZ 1) a -
            γ t₁ 0 / matchingHorizontalSpeed g a := by
          rw [scaledWavefrontTime_eq]; ring
        rw [hsc_rel, (scaledWavefrontTime_ge_ascending hg ha ha hθpi hθ2pi (by
          rw [invertedCycloid_one_coord]; nlinarith [Real.neg_one_le_cos θZ])).2.mpr rfl,
          ← heq_time] at hwf_s
        have hle_u : t₁ ≤ γ t₁ 0 / matchingHorizontalSpeed g a := by linarith
        rw [le_div_iff₀ hu_pos] at hle_u
        linarith
      · rw [hzero] at htB_eq; linarith
      · have hdx_right := horizontal_disp_strict_lt_right_of_zero ha hg (le_of_lt ht₁.1) ht₁.2
          hcont hstrip hnonpos hderiv hzero
        rw [hγT, invertedCycloid_zero_coord] at hdx_right
        have hp_path : IsGravitationalPath g t₁ (vec2 (γ t₁ 0) 0) γ := by
          have hp := prefix_isGravitationalPath ht₁.1 (le_of_lt ht₁.2) hpath
          have hpt : γ t₁ = vec2 (γ t₁ 0) 0 := plane_ext rfl hzero
          rwa [hpt] at hp
        have hwf_p := two_branch_wavefront_lower_bound hg ha hp_path
          (fun t ht ↦ hstrip t ⟨ht.1, le_trans ht.2 (le_of_lt ht₁.2)⟩)
          ⟨tB, ⟨htB_mem.1, le_of_lt hgtB⟩, htB_eq⟩
        rw [scaledWavefrontTime_eq, vec2_zero, vec2_one, wavefrontProfile_at_zero ha,
          div_le_iff₀ hu_pos] at hwf_p
        have hsin_nonpos : Real.sin θZ ≤ 0 := by
          have h1 : 0 ≤ Real.sin (θZ - Real.pi) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          rw [Real.sin_sub_pi] at h1
          linarith
        nlinarith

private lemma descending_ode_eq_cycloid {a g T t₁ : ℝ} {γ : ℝ → Plane}
    (ha : 0 < a) (hg : 0 < g) (ht₁_pos : 0 < t₁) (ht₁_pi : t₁ ≤ Real.pi * Real.sqrt (a / g))
    (ht₁_le : t₁ ≤ T) (hcont : ContinuousOn γ (Set.Icc 0 T))
    (hγ0 : γ 0 = origin2)
    (hstrip : ∀ t ∈ Set.Icc 0 t₁, -2 * a ≤ γ t 1)
    (hnonpos : ∀ t ∈ Set.Icc 0 t₁, γ t 1 ≤ 0)
    (hstrict_low : ∀ t ∈ Set.Ioo 0 t₁, -2 * a < γ t 1)
    (hneg : ∀ t ∈ Set.Ioo 0 t₁, γ t 1 < 0)
    (hderiv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt γ (deriv γ t) t ∧ ‖deriv γ t‖ = gravitationalSpeed g (γ t 1))
    (hwf_end : wavefrontTimeRight a g (γ t₁) - wavefrontTimeRight a g origin2 = t₁) :
    ∀ t ∈ Set.Icc 0 t₁, γ t = cycloidTrajectory a g t := by
  have hu_pos : 0 < matchingHorizontalSpeed g a := matchingHorizontalSpeed_pos hg ha
  have hu_eq : matchingHorizontalSpeed g a = 2 * Real.sqrt g * Real.sqrt a := by
    rw [matchingHorizontalSpeed_eq]
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
      Real.sqrt_mul (le_of_lt hg)]
    ring
  have hwf_all : ∀ t ∈ Set.Icc 0 t₁,
      wavefrontTimeRight a g (γ t) - wavefrontTimeRight a g origin2 = t := by
    intro t ht
    have hb1 : wavefrontTimeRight a g (γ t) - wavefrontTimeRight a g (γ 0) ≤ t - 0 := by
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · simp
      · exact wavefrontTimeRight_interval_bound ha hg le_rfl (le_of_lt hpos)
          (le_trans ht.2 ht₁_le) hcont (fun s hs ↦ hstrip s ⟨hs.1, le_trans hs.2 ht.2⟩)
          (fun s hs ↦ hneg s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩) hderiv
    have hb2 : wavefrontTimeRight a g (γ t₁) - wavefrontTimeRight a g (γ t) ≤ t₁ - t := by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · simp
      · exact wavefrontTimeRight_interval_bound ha hg ht.1 (le_of_lt hlt) ht₁_le hcont
          (fun s hs ↦ hstrip s ⟨le_trans ht.1 hs.1, hs.2⟩)
          (fun s hs ↦ hneg s ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩) hderiv
    rw [hγ0] at hb1
    linarith
  let φ : ℝ → ℝ := fun t ↦ Real.arccos (1 + γ t 1 / a) * Real.sqrt (a / g) - t
  have hφ_cont : ContinuousOn φ (Set.Icc 0 t₁) := by
    have h1 : ContinuousOn (fun t ↦ γ t 1) (Set.Icc 0 t₁) :=
      ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_continuousOn
        hcont).mono (Set.Icc_subset_Icc_right ht₁_le)
    have h2 : ContinuousOn (fun t ↦ 1 + γ t 1 / a) (Set.Icc 0 t₁) :=
      continuousOn_const.add (h1.div_const a)
    exact ((Real.continuous_arccos.comp_continuousOn h2).mul_const _).sub continuousOn_id
  have hφ_deriv : ∀ t ∈ Set.Ioo 0 t₁, HasDerivAt φ 0 t := by
    intro t ht
    have ht_in : t ∈ Set.Ioo 0 T := ⟨ht.1, lt_of_lt_of_le ht.2 ht₁_le⟩
    have hy_low := hstrict_low t ht
    have hy_neg := hneg t ht
    have hwf_d := hasDerivAt_wavefrontTimeRight_le_one ha hg (le_of_lt hy_low) hy_neg
      (hderiv t ht_in).1 (hderiv t ht_in).2
    have hwf_zero : HasDerivAt
        (fun s ↦ wavefrontTimeRight a g (γ s) - wavefrontTimeRight a g origin2 - s)
        ((deriv γ t 0 - wavefrontProfileDeriv a (γ t 1) * deriv γ t 1) /
          matchingHorizontalSpeed g a - 1) t :=
      (hwf_d.1.sub_const _).sub (hasDerivAt_id t)
    have hnhds : (fun s ↦ wavefrontTimeRight a g (γ s) - wavefrontTimeRight a g origin2 - s)
        =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      linarith [hwf_all s ⟨le_of_lt hs.1, le_of_lt hs.2⟩]
    have hd0_val : (deriv γ t 0 - wavefrontProfileDeriv a (γ t 1) * deriv γ t 1) /
        matchingHorizontalSpeed g a - 1 = 0 :=
      (hwf_zero.congr_of_eventuallyEq hnhds.symm).unique (hasDerivAt_const t (0 : ℝ))
    have hdx_eq : deriv γ t 0 =
        matchingHorizontalSpeed g a + wavefrontProfileDeriv a (γ t 1) * deriv γ t 1 := by
      rw [sub_eq_zero, div_eq_one_iff_eq (ne_of_gt hu_pos)] at hd0_val
      linarith
    have hnorm_sq : deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 = -2 * g * γ t 1 := by
      have hn := (hderiv t ht_in).2
      have hsq : ‖deriv γ t‖ ^ 2 = deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      rw [← hsq, hn, gravitationalSpeed_eq, Real.sq_sqrt (by nlinarith)]
    have heik := wavefrontProfileDeriv_eikonal_eq ha hg (le_of_lt hy_low) hy_neg
    have hneg_2gy_ne : -2 * g * γ t 1 ≠ 0 := by nlinarith
    have hprod_eik : (1 + wavefrontProfileDeriv a (γ t 1) ^ 2) * (-2 * g * γ t 1) =
        matchingHorizontalSpeed g a ^ 2 := by
      have hu2_ne : matchingHorizontalSpeed g a ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hu_pos)
      rw [div_eq_div_iff hu2_ne hneg_2gy_ne, one_mul] at heik
      exact heik
    have hsq_lin : (matchingHorizontalSpeed g a * deriv γ t 1 +
        wavefrontProfileDeriv a (γ t 1) * (-2 * g * γ t 1)) ^ 2 = 0 := by
      have h1 : (1 + wavefrontProfileDeriv a (γ t 1) ^ 2) *
          (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) =
          matchingHorizontalSpeed g a ^ 2 := by
        rw [hnorm_sq, hprod_eik]
      rw [hdx_eq] at h1
      have hpos_den : (1 + wavefrontProfileDeriv a (γ t 1) ^ 2) ≠ 0 := by positivity
      have hsub1 : ((1 + wavefrontProfileDeriv a (γ t 1) ^ 2) * deriv γ t 1 +
            wavefrontProfileDeriv a (γ t 1) * matchingHorizontalSpeed g a) ^ 2 =
          (1 + wavefrontProfileDeriv a (γ t 1) ^ 2) *
            ((matchingHorizontalSpeed g a +
              wavefrontProfileDeriv a (γ t 1) * deriv γ t 1) ^ 2 + deriv γ t 1 ^ 2) -
            matchingHorizontalSpeed g a ^ 2 := by ring
      have hzero_sq : ((1 + wavefrontProfileDeriv a (γ t 1) ^ 2) * deriv γ t 1 +
            wavefrontProfileDeriv a (γ t 1) * matchingHorizontalSpeed g a) ^ 2 = 0 := by
        rw [hsub1, h1, sub_self]
      have hlin1 : (1 + wavefrontProfileDeriv a (γ t 1) ^ 2) * deriv γ t 1 +
          wavefrontProfileDeriv a (γ t 1) * matchingHorizontalSpeed g a = 0 :=
        sq_eq_zero_iff.mp hzero_sq
      have hmul_u : matchingHorizontalSpeed g a *
          ((1 + wavefrontProfileDeriv a (γ t 1) ^ 2) * deriv γ t 1 +
            wavefrontProfileDeriv a (γ t 1) * matchingHorizontalSpeed g a) =
          (1 + wavefrontProfileDeriv a (γ t 1) ^ 2) *
            (matchingHorizontalSpeed g a * deriv γ t 1 +
              wavefrontProfileDeriv a (γ t 1) * (-2 * g * γ t 1)) := by
        linear_combination (wavefrontProfileDeriv a (γ t 1)) * hprod_eik.symm
      rw [hlin1, mul_zero] at hmul_u
      rcases mul_eq_zero.mp hmul_u.symm with hden0 | hlin0
      · exact absurd hden0 hpos_den
      · rw [hlin0, sq_eq_zero_iff]
    have hlin_zero : matchingHorizontalSpeed g a * deriv γ t 1 +
        wavefrontProfileDeriv a (γ t 1) * (-2 * g * γ t 1) = 0 :=
      sq_eq_zero_iff.mp hsq_lin
    have hy_deriv : HasDerivAt (fun s ↦ γ s 1) (deriv γ t 1) t :=
      (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
        t (hderiv t ht_in).1
    have harc_deriv :=
      (hasDerivAt_arccos_one_add_div (g := g) ha hy_low hy_neg).comp t hy_deriv
    have hφ_d : HasDerivAt φ
        ((-(1 / Real.sqrt (-γ t 1 * (2 * a + γ t 1))) * Real.sqrt (a / g)) *
          deriv γ t 1 - 1) t := harc_deriv.sub (hasDerivAt_id t)
    refine hφ_d.congr_deriv ?_
    rw [sub_eq_zero]
    rw [wavefrontProfileDeriv_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hy_low h)] at hlin_zero
    have hneg_y : 0 < -γ t 1 := by linarith
    have h2ay : 0 < 2 * a + γ t 1 := by linarith
    have hdiv_sqrt : Real.sqrt ((2 * a + γ t 1) / -γ t 1) =
        Real.sqrt (2 * a + γ t 1) / Real.sqrt (-γ t 1) :=
      Real.sqrt_div (le_of_lt h2ay) (-γ t 1)
    have hmul_sqrt : Real.sqrt (-γ t 1 * (2 * a + γ t 1)) =
        Real.sqrt (-γ t 1) * Real.sqrt (2 * a + γ t 1) :=
      Real.sqrt_mul (le_of_lt hneg_y) (2 * a + γ t 1)
    rw [hdiv_sqrt, hu_eq] at hlin_zero
    rw [hmul_sqrt, Real.sqrt_div (le_of_lt ha)]
    have hs_g : Real.sqrt g ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg)
    have hs_a : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha)
    have hs_ny : Real.sqrt (-γ t 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hneg_y)
    have hs_2ay : Real.sqrt (2 * a + γ t 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2ay)
    have hsq_ny : Real.sqrt (-γ t 1) ^ 2 = -γ t 1 := Real.sq_sqrt (le_of_lt hneg_y)
    have hvy_eq : deriv γ t 1 =
        -(Real.sqrt (2 * a + γ t 1) * Real.sqrt (-γ t 1) * Real.sqrt g / Real.sqrt a) := by
      have h1 : (2 * Real.sqrt g * Real.sqrt a) * deriv γ t 1 =
          -(Real.sqrt (2 * a + γ t 1) / Real.sqrt (-γ t 1) * (-2 * g * γ t 1)) := by linarith
      have h2 : -2 * g * γ t 1 = 2 * (Real.sqrt g ^ 2) * (Real.sqrt (-γ t 1) ^ 2) := by
        rw [Real.sq_sqrt (le_of_lt hg), hsq_ny]; ring
      rw [h2] at h1
      field_simp at h1 ⊢
      linarith
    rw [hvy_eq]
    field_simp
  have hφ_mono : MonotoneOn φ (Set.Icc 0 t₁) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t₁) hφ_cont
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hφ_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hφ_deriv t ht).deriv])
  have hφ_anti : AntitoneOn φ (Set.Icc 0 t₁) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁) hφ_cont
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hφ_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hφ_deriv t ht).deriv])
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]
    rw [hγ0, origin2_one, zero_div, add_zero, Real.arccos_one, zero_mul, sub_zero]
  have hinv_sqrt : Real.sqrt (a / g) * Real.sqrt (g / a) = 1 := by
    rw [← Real.sqrt_mul (le_of_lt (div_pos ha hg)),
      div_mul_div_cancel₀ (ne_of_gt hg), div_self (ne_of_gt ha), Real.sqrt_one]
  intro t ht
  have hφ_eq : φ t = 0 := by
    have hle1 := hφ_mono ⟨le_rfl, le_of_lt ht₁_pos⟩ ht ht.1
    have hle2 := hφ_anti ⟨le_rfl, le_of_lt ht₁_pos⟩ ht ht.1
    linarith
  have harc_eq : Real.arccos (1 + γ t 1 / a) = t * Real.sqrt (g / a) := by
    dsimp only [φ] at hφ_eq
    have hsub : Real.arccos (1 + γ t 1 / a) * Real.sqrt (a / g) = t := by linarith
    calc Real.arccos (1 + γ t 1 / a)
        = Real.arccos (1 + γ t 1 / a) * Real.sqrt (a / g) * Real.sqrt (g / a) := by
          rw [mul_assoc, hinv_sqrt, mul_one]
      _ = t * Real.sqrt (g / a) := by rw [hsub]
  have hy_eq : γ t 1 = cycloidTrajectory a g t 1 := by
    have hcos := congrArg Real.cos harc_eq
    have hb1 := hstrip t ht
    have hb2 := hnonpos t ht
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hdom1 : -1 ≤ 1 + γ t 1 / a := by
      have h1 : (-2 * a) / a ≤ γ t 1 / a := div_le_div_of_nonneg_right hb1 (le_of_lt ha)
      have h2 : (-2 * a) / a = -2 := by field_simp
      linarith
    have hdom2 : 1 + γ t 1 / a ≤ 1 := by
      have h1 : γ t 1 / a ≤ 0 / a := div_le_div_of_nonneg_right hb2 (le_of_lt ha)
      rw [zero_div] at h1
      linarith
    rw [Real.cos_arccos hdom1 hdom2] at hcos
    rw [cycloidTrajectory_eq, invertedCycloid_one_coord]
    have hmul := congrArg (fun x ↦ a * x) hcos
    dsimp only at hmul
    have hsimp : a * (1 + γ t 1 / a) = a + γ t 1 := by field_simp
    linarith
  have hx_eq : γ t 0 = cycloidTrajectory a g t 0 := by
    have hθ_nonneg : 0 ≤ t * Real.sqrt (g / a) :=
      mul_nonneg ht.1 (Real.sqrt_nonneg _)
    have hθ_le_pi : t * Real.sqrt (g / a) ≤ Real.pi := by
      calc t * Real.sqrt (g / a) ≤ t₁ * Real.sqrt (g / a) :=
            mul_le_mul_of_nonneg_right ht.2 (Real.sqrt_nonneg _)
        _ ≤ Real.pi * Real.sqrt (a / g) * Real.sqrt (g / a) :=
            mul_le_mul_of_nonneg_right ht₁_pi (Real.sqrt_nonneg _)
        _ = Real.pi := by rw [mul_assoc, hinv_sqrt, mul_one]
    have hwf_c := wavefrontTimeRight_invertedCycloid ha hg hθ_nonneg hθ_le_pi
    rw [mul_assoc, mul_comm (Real.sqrt (g / a)) _, hinv_sqrt, mul_one,
      ← cycloidTrajectory_eq] at hwf_c
    have hwf_eq : wavefrontTimeRight a g (γ t) =
        wavefrontTimeRight a g (cycloidTrajectory a g t) := by
      linarith [hwf_all t ht]
    rw [wavefrontTimeRight_eq, wavefrontTimeRight_eq, hy_eq,
      div_eq_div_iff (ne_of_gt hu_pos) (ne_of_gt hu_pos)] at hwf_eq
    have hsub_eq := mul_right_cancel₀ (ne_of_gt hu_pos) hwf_eq
    linarith
  exact plane_ext hx_eq hy_eq

/-- Uniqueness of the descending cycloid trajectory on any initial interval $[0, t_1]$ with
$0 < t_1 \le \pi\sqrt{a/g}$ achieving rightward wavefront equality at $t_1$. -/
theorem descending_eq_cycloid {a g T t₁ : ℝ} {γ : ℝ → Plane}
    (ha : 0 < a) (hg : 0 < g) (ht₁_pos : 0 < t₁) (ht₁_pi : t₁ ≤ Real.pi * Real.sqrt (a / g))
    (ht₁_le : t₁ ≤ T) (hcont : ContinuousOn γ (Set.Icc 0 T))
    (hγ0 : γ 0 = origin2)
    (hstrip : ∀ t ∈ Set.Icc 0 t₁, -2 * a ≤ γ t 1)
    (hnonpos : ∀ t ∈ Set.Icc 0 t₁, γ t 1 ≤ 0)
    (hneg : ∀ t ∈ Set.Ioo 0 t₁, γ t 1 < 0)
    (hderiv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt γ (deriv γ t) t ∧ ‖deriv γ t‖ = gravitationalSpeed g (γ t 1))
    (hwf_end : wavefrontTimeRight a g (γ t₁) - wavefrontTimeRight a g origin2 = t₁) :
    ∀ t ∈ Set.Icc 0 t₁, γ t = cycloidTrajectory a g t := by
  let B : Set ℝ := {s ∈ Set.Icc 0 t₁ | γ s 1 = -2 * a}
  by_cases hB : B.Nonempty
  · have hB_bdd : BddBelow B := ⟨0, fun s hs ↦ hs.1.1⟩
    have hB_closed : IsClosed B := by
      have h1 : ContinuousOn (fun s ↦ γ s 1) (Set.Icc 0 t₁) :=
        ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.comp_continuousOn
          hcont).mono (Set.Icc_subset_Icc_right ht₁_le)
      exact h1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    let t_star : ℝ := sInf B
    have ht_star_mem : t_star ∈ B := hB_closed.csInf_mem hB hB_bdd
    have ht_star_pos : 0 < t_star := by
      rcases eq_or_lt_of_le ht_star_mem.1.1 with heq | hpos
      · exfalso
        have h1 := ht_star_mem.2
        rw [← heq, hγ0, origin2_one] at h1
        linarith
      · exact hpos
    have hstrict_star : ∀ r ∈ Set.Ioo 0 t_star, -2 * a < γ r 1 := by
      intro r hr
      have hle := hstrip r ⟨le_of_lt hr.1, le_trans (le_of_lt hr.2) ht_star_mem.1.2⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        have hmem : r ∈ B :=
          ⟨⟨le_of_lt hr.1, le_trans (le_of_lt hr.2) ht_star_mem.1.2⟩, heq.symm⟩
        have hle_inf := csInf_le hB_bdd hmem
        linarith [hr.2]
    have hwf_star :
        wavefrontTimeRight a g (γ t_star) - wavefrontTimeRight a g origin2 = t_star := by
      have hb1 : wavefrontTimeRight a g (γ t_star) - wavefrontTimeRight a g (γ 0) ≤ t_star := by
        simpa using wavefrontTimeRight_interval_bound ha hg le_rfl (le_of_lt ht_star_pos)
          (le_trans ht_star_mem.1.2 ht₁_le) hcont
          (fun s hs ↦ hstrip s ⟨hs.1, le_trans hs.2 ht_star_mem.1.2⟩)
          (fun s hs ↦ hneg s ⟨hs.1, lt_of_lt_of_le hs.2 ht_star_mem.1.2⟩) hderiv
      have hb2 : wavefrontTimeRight a g (γ t₁) - wavefrontTimeRight a g (γ t_star) ≤
          t₁ - t_star := by
        rcases eq_or_lt_of_le ht_star_mem.1.2 with heq | hlt
        · simp [heq]
        · exact wavefrontTimeRight_interval_bound ha hg (le_of_lt ht_star_pos) (le_of_lt hlt)
            ht₁_le hcont (fun s hs ↦ hstrip s ⟨le_trans (le_of_lt ht_star_pos) hs.1, hs.2⟩)
            (fun s hs ↦ hneg s ⟨lt_trans ht_star_pos hs.1, hs.2⟩) hderiv
      rw [hγ0] at hb1
      linarith
    have h_on_star := descending_ode_eq_cycloid ha hg ht_star_pos
      (le_trans ht_star_mem.1.2 ht₁_pi) (le_trans ht_star_mem.1.2 ht₁_le) hcont hγ0
      (fun s hs ↦ hstrip s ⟨hs.1, le_trans hs.2 ht_star_mem.1.2⟩)
      (fun s hs ↦ hnonpos s ⟨hs.1, le_trans hs.2 ht_star_mem.1.2⟩)
      hstrict_star (fun s hs ↦ hneg s ⟨hs.1, lt_of_lt_of_le hs.2 ht_star_mem.1.2⟩)
      hderiv hwf_star
    have hbot_star := congrArg (fun p : Plane ↦ p 1)
      (h_on_star t_star ⟨le_of_lt ht_star_pos, le_rfl⟩)
    rw [ht_star_mem.2, cycloidTrajectory_eq, invertedCycloid_one_coord] at hbot_star
    have hcos_neg1 : Real.cos (t_star * Real.sqrt (g / a)) = -1 := by nlinarith
    have hinv_sqrt : Real.sqrt (a / g) * Real.sqrt (g / a) = 1 := by
      rw [← Real.sqrt_mul (le_of_lt (div_pos ha hg)),
        div_mul_div_cancel₀ (ne_of_gt hg), div_self (ne_of_gt ha), Real.sqrt_one]
    have hθ_le_pi : t_star * Real.sqrt (g / a) ≤ Real.pi := by
      calc t_star * Real.sqrt (g / a) ≤ t₁ * Real.sqrt (g / a) :=
            mul_le_mul_of_nonneg_right ht_star_mem.1.2 (Real.sqrt_nonneg _)
        _ ≤ Real.pi * Real.sqrt (a / g) * Real.sqrt (g / a) :=
            mul_le_mul_of_nonneg_right ht₁_pi (Real.sqrt_nonneg _)
        _ = Real.pi := by rw [mul_assoc, hinv_sqrt, mul_one]
    have harc := congrArg Real.arccos hcos_neg1
    rw [Real.arccos_cos (mul_nonneg (le_of_lt ht_star_pos) (Real.sqrt_nonneg _)) hθ_le_pi,
      Real.arccos_neg_one] at harc
    have ht_star_ge : Real.pi * Real.sqrt (a / g) ≤ t_star := le_of_eq (by
      calc Real.pi * Real.sqrt (a / g)
          = (t_star * Real.sqrt (g / a)) * Real.sqrt (a / g) := by rw [harc]
        _ = t_star * (Real.sqrt (a / g) * Real.sqrt (g / a)) := by ring
        _ = t_star := by rw [hinv_sqrt, mul_one])
    have ht_star_eq : t_star = t₁ := le_antisymm ht_star_mem.1.2 (le_trans ht₁_pi ht_star_ge)
    intro t ht
    rw [← ht_star_eq] at ht
    exact h_on_star t ht
  · refine descending_ode_eq_cycloid ha hg ht₁_pos ht₁_pi ht₁_le hcont hγ0 hstrip hnonpos
      (fun r hr ↦ ?_) hneg hderiv hwf_end
    have hle := hstrip r ⟨le_of_lt hr.1, le_of_lt hr.2⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      exact hB ⟨r, ⟨le_of_lt hr.1, le_of_lt hr.2⟩, heq.symm⟩

end Papers.arxiv_2507_22548
