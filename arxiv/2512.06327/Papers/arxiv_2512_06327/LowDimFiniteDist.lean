module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsen Galstyan, Alexey Tuzhilin, "Curves in
   hyperspaces obtained by intersection of $r$-neighborhoods with a fixed subset",
   arXiv:2512.06327, https://arxiv.org/abs/2512.06327. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06327.Preliminaries
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Finiteness of Hausdorff Distance in Normed Spaces of Dimension at Most Two

This module formalizes under standard Lean axioms the finite-dimensionality finiteness theorem
for $F_r(A, B) = B_r(A) \cap B$ in real normed spaces of dimension at most $2$, together with its
supporting ray-exclusion and segment-accessibility lemmas, a non-vacuity witness in the Euclidean
plane, and witnesses for two proof-step gaps in the source argument.

## Main declarations

- `Papers.arxiv_2512_06327.finite_mem_closedRay_of_cthickening`,
  `Papers.arxiv_2512_06327.eventually_notMem_closedRay_of_cthickening`
- `Papers.arxiv_2512_06327.closedRay_subset_cthickening_of_tendsto`,
  `Papers.arxiv_2512_06327.halfOpenSegmentRight_proj_subset_of_convex`,
  `Papers.arxiv_2512_06327.closedRay_subset_cthickening_and_halfOpenSegmentRight_subset`
- `Papers.arxiv_2512_06327.hausdorffEDist_thickeningInter_ne_top_of_finrank_le_two`,
  `Papers.arxiv_2512_06327.hausdorffEDist_thickeningInter_lt_top_of_finrank_le_two`,
  `Papers.arxiv_2512_06327.hyperspace_edist_thickeningInter_ne_top_of_finrank_le_two`
- `Papers.arxiv_2512_06327.nonvacuity_halfPlane_quadrant_thickeningInter`
- `Papers.arxiv_2512_06327.norm_equiv_coord_step_counterexample`,
  `Papers.arxiv_2512_06327.property_corner_chord_slope_counterexample`

## Source correspondence

In `sn-article.tex` (Section 2.2.3 `\label{sec:finite_dist}`, lines
476–583):
- `\label{lem:out_of_ray}`: `finite_mem_closedRay_of_cthickening`,
  `eventually_notMem_closedRay_of_cthickening`.
- `\label{lem:l_in_M_r}`: `closedRay_subset_cthickening_of_tendsto`,
  `halfOpenSegmentRight_proj_subset_of_convex`,
  `closedRay_subset_cthickening_and_halfOpenSegmentRight_subset`.
- `\label{thm_lem_2}`: `hausdorffEDist_thickeningInter_ne_top_of_finrank_le_two`,
  `hausdorffEDist_thickeningInter_lt_top_of_finrank_le_two`,
  `hyperspace_edist_thickeningInter_ne_top_of_finrank_le_two`.

## Formalization Notes

The statement of `\label{thm_lem_2}` in `arXiv:2512.06327` (`sn-article.tex`, lines 478–483) is
true as stated (for finite-dimensional real normed spaces of dimension at most `2`), and we prove
it completely under standard Lean axioms. Two intermediate steps in its source proof require
refinement:
1. **Missing norm-equivalence constant (`sn-article.tex`, lines 538 and 572)**: choosing an inner
   product with orthonormal basis $(e_1, e_2)$ and demanding only $x_i^1 - x_{i-1}^1 > \delta$ does
   not force $p_i^1 > 0$ from $|x_i\,p_i| < \delta$ in the ambient normed space metric, unless
   $\delta$ is scaled by the norm-equivalence constant relating $|u^1|$ to $\|u\|$; see
   `norm_equiv_coord_step_counterexample`.
2. **Chord angles along the subsequence (`sn-article.tex`, lines 532–539 and 580)**: the
   conditions stated in `\label{corner}` ($\alpha_i \in (0, \pi / 2)$ strictly decreasing
   to $0$, $x_i^1$ and $\|x_i\|$ strictly increasing to $\infty$, and $x_i^1 - x_{i-1}^1 > \delta$)
   do not imply that the angle between $[x_i, x_{i+1}]$ and $l_a$ tends to $0$; see
   `property_corner_chord_slope_counterexample`. The proof repairs this directly by extracting the
   subsequence so that $x_{i+1}^1 \ge \max(2 x_i^1,\, x_i^1 + C \delta)$, $x_i^2 < x_{i+1}^1$, and
   $x_{i+1}^2 < x_{i+1}^1$.
-/

@[expose] public section

open Filter Metric Module PaperLib Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2512_06327

/-! ### Helper Lemmas on Translations, Coordinates, and Unbounded Distance -/

section Helpers

private lemma vadd_cthickening {X : Type*} [NormedAddCommGroup X] (c : X) (r : ℝ) (S : Set X) :
    c +ᵥ Metric.cthickening r S = Metric.cthickening r (c +ᵥ S) := by
  ext y
  simp only [mem_vadd_set, Metric.mem_cthickening_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [Metric.infEDist_vadd]
  · intro hy
    refine ⟨(-c) +ᵥ y, ?_, by simp⟩
    rwa [← Metric.infEDist_vadd c, vadd_neg_vadd]

private lemma vadd_thickening {X : Type*} [NormedAddCommGroup X] (c : X) (r : ℝ) (S : Set X) :
    c +ᵥ Metric.thickening r S = Metric.thickening r (c +ᵥ S) := by
  ext y
  simp only [mem_vadd_set, Metric.mem_thickening_iff_infEDist_lt]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [Metric.infEDist_vadd]
  · intro hy
    refine ⟨(-c) +ᵥ y, ?_, by simp⟩
    rwa [← Metric.infEDist_vadd c, vadd_neg_vadd]

private lemma vadd_thickeningInter {X : Type*} [NormedAddCommGroup X] (c : X) (A B : Set X)
    (r : ℝ) :
    c +ᵥ thickeningInter A B r = thickeningInter (c +ᵥ A) (c +ᵥ B) r := by
  ext y
  simp only [mem_vadd_set, mem_thickeningInter, ← vadd_cthickening]
  constructor
  · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
    exact ⟨⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩
  · rintro ⟨⟨x₁, hx₁, h₁⟩, ⟨x₂, hx₂, h₂⟩⟩
    have hx_eq : x₁ = x₂ := vadd_left_cancel c (h₁.trans h₂.symm)
    exact ⟨x₁, ⟨hx₁, hx_eq ▸ hx₂⟩, h₁⟩

private lemma exists_seq_of_hausdorffEDist_thickeningInter_eq_top {X : Type*}
    [NormedAddCommGroup X] {A B : Set X} {r s : ℝ} (hsr : s < r) {a : X}
    (ha : a ∈ thickeningInter A B s)
    (htop : Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B s) = ⊤) :
    ∃ x : ℕ → X,
      (∀ i, x i ∈ thickeningInter A B r) ∧
      (∀ i, x i ∉ thickeningInter A B s) ∧
      (∀ i, 0 < ‖x i - a‖) ∧
      Filter.Tendsto (fun i ↦ Metric.infDist (x i) (thickeningInter A B s))
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun i ↦ ‖x i - a‖) Filter.atTop Filter.atTop := by
  let F_r : Set X := thickeningInter A B r
  let F_s : Set X := thickeningInter A B s
  have hsub : F_s ⊆ F_r := thickeningInter_mono A B hsr.le
  have hFs_ne : F_s.Nonempty := ⟨a, ha⟩
  have hx_ex (n : ℕ) : ∃ z ∈ F_r, (n : ℝ≥0∞) < Metric.infEDist z F_s := by
    by_contra hall
    push Not at hall
    have hle : Metric.hausdorffEDist F_r F_s ≤ (n : ℝ≥0∞) :=
      Metric.hausdorffEDist_le_of_infEDist hall fun y hy ↦ by
        rw [Metric.infEDist_zero_of_mem (hsub hy)]
        exact bot_le
    rw [htop] at hle
    exact ENNReal.natCast_ne_top n (top_unique hle)
  let x : ℕ → X := fun n ↦ Classical.choose (hx_ex n)
  have hx_r (n : ℕ) : x n ∈ F_r := (Classical.choose_spec (hx_ex n)).1
  have hx_gt (n : ℕ) : (n : ℝ≥0∞) < Metric.infEDist (x n) F_s :=
    (Classical.choose_spec (hx_ex n)).2
  have hx_pos_edist (n : ℕ) : 0 < Metric.infEDist (x n) F_s :=
    lt_of_le_of_lt bot_le (hx_gt n)
  have hx_not_s (n : ℕ) : x n ∉ F_s := by
    intro hmem
    have h0 := Metric.infEDist_zero_of_mem hmem
    have hpos := hx_pos_edist n
    rw [h0] at hpos
    exact lt_irrefl 0 hpos
  have hx_infDist_gt (n : ℕ) : (n : ℝ) < Metric.infDist (x n) F_s := by
    have hne : Metric.infEDist (x n) F_s ≠ ⊤ := Metric.infEDist_ne_top hFs_ne
    simpa [Metric.infDist] using ENNReal.toReal_strict_mono hne (hx_gt n)
  have hx_infDist_pos (n : ℕ) : 0 < Metric.infDist (x n) F_s :=
    ENNReal.toReal_pos (hx_pos_edist n).ne' (Metric.infEDist_ne_top hFs_ne)
  have hx_le_norm (n : ℕ) : Metric.infDist (x n) F_s ≤ ‖x n - a‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem ha
  have hx_norm_pos (n : ℕ) : 0 < ‖x n - a‖ := (hx_infDist_pos n).trans_le (hx_le_norm n)
  have htend_inf :
      Filter.Tendsto (fun n ↦ Metric.infDist (x n) F_s) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ (hx_infDist_gt n).le) tendsto_natCast_atTop_atTop
  exact ⟨x, hx_r, hx_not_s, hx_norm_pos, htend_inf,
    Filter.tendsto_atTop_mono hx_le_norm htend_inf⟩

private lemma tendsto_prod_coords_of_dir_tendsto {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {x : ℕ → X} {a y : X} (Φ : X ≃L[ℝ] (ℝ × ℝ)) (hΦy : Φ y = (1, 0))
    (hnorm : Filter.Tendsto (fun i ↦ ‖x i - a‖) Filter.atTop Filter.atTop)
    (hdir : Filter.Tendsto (fun i ↦ ‖x i - a‖⁻¹ • (x i - a)) Filter.atTop (𝓝 y)) :
    Filter.Tendsto (fun i ↦ ‖x i - a‖⁻¹ * (Φ (x i - a)).1) Filter.atTop (𝓝 1) ∧
      Filter.Tendsto (fun i ↦ (Φ (x i - a)).1) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun i ↦ (Φ (x i - a)).2 / (Φ (x i - a)).1) Filter.atTop (𝓝 0) := by
  let u₁ : ℕ → ℝ := fun i ↦ (Φ (x i - a)).1
  let u₂ : ℕ → ℝ := fun i ↦ (Φ (x i - a)).2
  have hΦ_dir :
      Filter.Tendsto (fun i ↦ (‖x i - a‖⁻¹ * u₁ i, ‖x i - a‖⁻¹ * u₂ i))
        Filter.atTop (𝓝 (1, 0)) := by
    have hcomp :
        Filter.Tendsto (fun i ↦ Φ (‖x i - a‖⁻¹ • (x i - a))) Filter.atTop (𝓝 (1, 0)) :=
      hΦy ▸ (Φ.continuous.tendsto y).comp hdir
    refine hcomp.congr fun i ↦ ?_
    rw [map_smul, Prod.smul_mk, smul_eq_mul, smul_eq_mul]
  have h1_lim : Filter.Tendsto (fun i ↦ ‖x i - a‖⁻¹ * u₁ i) Filter.atTop (𝓝 1) :=
    continuous_fst.continuousAt.tendsto.comp hΦ_dir
  have h2_lim : Filter.Tendsto (fun i ↦ ‖x i - a‖⁻¹ * u₂ i) Filter.atTop (𝓝 0) :=
    continuous_snd.continuousAt.tendsto.comp hΦ_dir
  have hu₁_lim : Filter.Tendsto u₁ Filter.atTop Filter.atTop := by
    have hhalf : Filter.Tendsto (fun i ↦ ‖x i - a‖ * (1 / 2 : ℝ)) Filter.atTop Filter.atTop :=
      hnorm.atTop_mul_const (by norm_num)
    refine Filter.tendsto_atTop_mono' _ ?_ hhalf
    have hhalf_lt : (1 / 2 : ℝ) < 1 := by norm_num
    have hge : ∀ᶠ i in Filter.atTop, (1 / 2 : ℝ) ≤ ‖x i - a‖⁻¹ * u₁ i :=
      h1_lim.eventually (le_mem_nhds hhalf_lt)
    filter_upwards [hge, hnorm.eventually_gt_atTop 0] with i hi_ge hi_pos
    calc
      ‖x i - a‖ * (1 / 2 : ℝ) ≤ ‖x i - a‖ * (‖x i - a‖⁻¹ * u₁ i) :=
        mul_le_mul_of_nonneg_left hi_ge hi_pos.le
      _ = u₁ i := by rw [← mul_assoc, mul_inv_cancel₀ hi_pos.ne', one_mul]
  have hratio_lim : Filter.Tendsto (fun i ↦ u₂ i / u₁ i) Filter.atTop (𝓝 0) := by
    have hdiv :
        Filter.Tendsto (fun i ↦ (‖x i - a‖⁻¹ * u₂ i) / (‖x i - a‖⁻¹ * u₁ i))
          Filter.atTop (𝓝 (0 / 1)) :=
      h2_lim.div h1_lim one_ne_zero
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hnorm.eventually_gt_atTop 0] with i hi_pos
    rw [mul_div_mul_left _ _ (inv_ne_zero hi_pos.ne')]
  exact ⟨h1_lim, hu₁_lim, hratio_lim⟩

private lemma prod_fst_abs_sub_le_opNorm_dist {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (Φ : X ≃L[ℝ] (ℝ × ℝ)) (v w : X) :
    |(Φ v).1 - (Φ w).1| ≤ ‖(Φ : X →L[ℝ] (ℝ × ℝ))‖ * dist v w := by
  have hsub : (Φ v).1 - (Φ w).1 = (Φ (v - w)).1 := by
    rw [map_sub]
    rfl
  rw [hsub]
  calc
    |(Φ (v - w)).1| ≤ ‖Φ (v - w)‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact le_max_left _ _
    _ ≤ ‖(Φ : X →L[ℝ] (ℝ × ℝ))‖ * ‖v - w‖ := Φ.toContinuousLinearMap.le_opNorm _
    _ = ‖(Φ : X →L[ℝ] (ℝ × ℝ))‖ * dist v w := by rw [dist_eq_norm]

private lemma prod_snd_abs_sub_le_opNorm_dist {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (Φ : X ≃L[ℝ] (ℝ × ℝ)) (v w : X) :
    |(Φ v).2 - (Φ w).2| ≤ ‖(Φ : X →L[ℝ] (ℝ × ℝ))‖ * dist v w := by
  have hsub : (Φ v).2 - (Φ w).2 = (Φ (v - w)).2 := by
    rw [map_sub]
    rfl
  rw [hsub]
  calc
    |(Φ (v - w)).2| ≤ ‖Φ (v - w)‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact le_max_right _ _
    _ ≤ ‖(Φ : X →L[ℝ] (ℝ × ℝ))‖ * ‖v - w‖ := Φ.toContinuousLinearMap.le_opNorm _
    _ = ‖(Φ : X →L[ℝ] (ℝ × ℝ))‖ * dist v w := by rw [dist_eq_norm]

end Helpers

/-! ### Ray Exclusion and Coordinate-Projection Lemmas -/

section RayLemmas

/-- **Ray exclusion**: if `A` is convex in a real normed space, `0 ≤ s < r`,
`a ∈ Metric.cthickening s A`, `y ≠ 0`, and a sequence `x : ℕ → X` lies in
`Metric.cthickening r A \ Metric.cthickening s A` with `‖x i - a‖ → ∞`, then `x i` eventually
leaves the ray `closedRay a y`. -/
theorem eventually_notMem_closedRay_of_cthickening {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {A : Set X} (hA_conv : Convex ℝ A) {r s : ℝ} (hs0 : 0 ≤ s)
    (hsr : s < r) {a y : X} (ha : a ∈ Metric.cthickening s A) (hy : y ≠ 0) {x : ℕ → X}
    (hx_r : ∀ i, x i ∈ Metric.cthickening r A) (hx_s : ∀ i, x i ∉ Metric.cthickening s A)
    (hnorm : Filter.Tendsto (fun i ↦ ‖x i - a‖) Filter.atTop Filter.atTop) :
    ∀ᶠ i in Filter.atTop, x i ∉ closedRay a y := by
  by_contra hnot
  have hfreq : ∃ᶠ i in Filter.atTop, x i ∈ closedRay a y := by
    simpa only [Filter.not_eventually, not_not] using hnot
  obtain ⟨i₀, hi₀⟩ := hfreq.exists
  have hray_r : closedRay a y ⊆ Metric.cthickening r A := by
    rintro p ⟨t, ht, rfl⟩
    change a + t • y ∈ Metric.cthickening r A
    have hev : ∀ᶠ i in Filter.atTop, t * ‖y‖ ≤ ‖x i - a‖ :=
      hnorm.eventually_ge_atTop (t * ‖y‖)
    obtain ⟨i, hi_ray, hi_norm⟩ := (hfreq.and_eventually hev).exists
    obtain ⟨ti, hti, hxi⟩ := mem_closedRay.mp hi_ray
    have hsub : x i - a = ti • y := by
      rw [← hxi]
      abel
    have hnorm_eq : ‖x i - a‖ = ti * ‖y‖ := by
      rw [hsub, norm_smul, Real.norm_of_nonneg hti]
    rw [hnorm_eq] at hi_norm
    have hti_ge : t ≤ ti := le_of_mul_le_mul_right hi_norm (norm_pos_iff.mpr hy)
    rcases hti.eq_or_lt with rfl | hti_pos
    · have ht0 : t = 0 := le_antisymm hti_ge ht
      simpa [ht0] using Metric.cthickening_mono hsr.le A ha
    · have ha_r : a ∈ Metric.cthickening r A := Metric.cthickening_mono hsr.le A ha
      have hconv_r : Convex ℝ (Metric.cthickening r A) := convex_cthickening hA_conv r
      have hα0 : 0 ≤ t / ti := div_nonneg ht hti_pos.le
      have hα1 : t / ti ≤ 1 := (div_le_one hti_pos).mpr hti_ge
      have hcomb : (1 - t / ti) • a + (t / ti) • x i = a + t • y := by
        rw [← hxi]
        have hmul : (t / ti) * ti = t := div_mul_cancel₀ t hti_pos.ne'
        calc
          (1 - t / ti) • a + (t / ti) • (a + ti • y)
              = a + ((t / ti) * ti) • y := by module
          _ = a + t • y := by rw [hmul]
      rw [← hcomb]
      exact hconv_r ha_r (hx_r i) (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 (t / ti))
  have hsub_rs :
      closedRay a y ⊆ Metric.cthickening (r - s) (Metric.cthickening s A) := by
    rwa [cthickening_cthickening_eq_add A (sub_nonneg.mpr hsr.le) hs0, sub_add_cancel]
  have hray_s : closedRay a y ⊆ Metric.cthickening s A :=
    closedRay_subset_of_subset_cthickening Metric.isClosed_cthickening
      (convex_cthickening hA_conv s) ha (sub_nonneg.mpr hsr.le) hsub_rs
  exact hx_s i₀ (hray_s hi₀)

/-- Finiteness-of-indices form of `eventually_notMem_closedRay_of_cthickening`. -/
theorem finite_mem_closedRay_of_cthickening {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {A : Set X} (hA_conv : Convex ℝ A) {r s : ℝ} (hs0 : 0 ≤ s)
    (hsr : s < r) {a y : X} (ha : a ∈ Metric.cthickening s A) (hy : y ≠ 0) {x : ℕ → X}
    (hx_r : ∀ i, x i ∈ Metric.cthickening r A) (hx_s : ∀ i, x i ∉ Metric.cthickening s A)
    (hnorm : Filter.Tendsto (fun i ↦ ‖x i - a‖) Filter.atTop Filter.atTop) :
    {i : ℕ | x i ∈ closedRay a y}.Finite := by
  have hev :=
    eventually_notMem_closedRay_of_cthickening hA_conv hs0 hsr ha hy hx_r hx_s hnorm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine (Finset.finite_toSet (Finset.range N)).subset fun i hi ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  exact hN i (not_lt.mp hge) hi

/-- First part of the limiting-ray inclusion lemma: if `A` is convex, `0 ≤ s < r`,
`a ∈ Metric.cthickening s A`, and `x i ∈ Metric.cthickening r A` satisfies `‖x i - a‖ → ∞` and
`‖x i - a‖⁻¹ • (x i - a) → y`, then the entire ray `closedRay a y` lies in
`Metric.cthickening s A`. -/
theorem closedRay_subset_cthickening_of_tendsto {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {A : Set X} (hA_conv : Convex ℝ A) {r s : ℝ} (hs0 : 0 ≤ s)
    (hsr : s < r) {a y : X} (ha : a ∈ Metric.cthickening s A) {x : ℕ → X}
    (hx_r : ∀ i, x i ∈ Metric.cthickening r A)
    (hnorm : Filter.Tendsto (fun i ↦ ‖x i - a‖) Filter.atTop Filter.atTop)
    (hdir : Filter.Tendsto (fun i ↦ ‖x i - a‖⁻¹ • (x i - a)) Filter.atTop (𝓝 y)) :
    closedRay a y ⊆ Metric.cthickening s A := by
  have hray_r : closedRay a y ⊆ Metric.cthickening r A := by
    rintro p ⟨t, ht, rfl⟩
    have ha_r : a ∈ Metric.cthickening r A := Metric.cthickening_mono hsr.le A ha
    have hconv_r : Convex ℝ (Metric.cthickening r A) := convex_cthickening hA_conv r
    let v : ℕ → X := fun i ↦ a + t • (‖x i - a‖⁻¹ • (x i - a))
    have hv_tend : Filter.Tendsto v Filter.atTop (𝓝 (a + t • y)) :=
      tendsto_const_nhds.add (hdir.const_smul t)
    have hv_mem : ∀ᶠ i in Filter.atTop, v i ∈ Metric.cthickening r A := by
      filter_upwards [hnorm.eventually_ge_atTop (max t 1)] with i hi
      have hpos : 0 < ‖x i - a‖ := zero_lt_one.trans_le ((le_max_right t 1).trans hi)
      let α : ℝ := t / ‖x i - a‖
      have hα0 : 0 ≤ α := div_nonneg ht hpos.le
      have hα1 : α ≤ 1 := (div_le_one hpos).mpr ((le_max_left t 1).trans hi)
      have hv_eq : (1 - α) • a + α • x i = v i := by
        dsimp [α, v]
        rw [div_eq_mul_inv, mul_comm, ← smul_smul]
        module
      rw [← hv_eq]
      exact hconv_r ha_r (hx_r i) (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)
    exact Metric.isClosed_cthickening.mem_of_tendsto hv_tend hv_mem
  have hsub_rs :
      closedRay a y ⊆ Metric.cthickening (r - s) (Metric.cthickening s A) := by
    rwa [cthickening_cthickening_eq_add A (sub_nonneg.mpr hsr.le) hs0, sub_add_cancel]
  exact closedRay_subset_of_subset_cthickening Metric.isClosed_cthickening
    (convex_cthickening hA_conv s) ha (sub_nonneg.mpr hsr.le) hsub_rs

/-- Second part of the limiting-ray accessibility lemma: in coordinate equivalence
`Φ : X ≃L[ℝ] (ℝ × ℝ)` with `Φ y = (1, 0)`, if `B` is convex with `a ∈ B`, `x i ∈ B` has
positive `Φ`-coordinates, `‖x i - a‖ → ∞`, and `‖x i - a‖⁻¹ • (x i - a) → y`, then for every `i`
the half-open segment `[x i, a + (Φ (x i - a)).1 • y)` is contained in `B`. -/
theorem halfOpenSegmentRight_proj_subset_of_convex {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {B : Set X} (hB_conv : Convex ℝ B) {a y : X} (ha : a ∈ B)
    (Φ : X ≃L[ℝ] (ℝ × ℝ)) (hΦy : Φ y = (1, 0)) {x : ℕ → X} (hx_B : ∀ i, x i ∈ B)
    (hnorm : Filter.Tendsto (fun i ↦ ‖x i - a‖) Filter.atTop Filter.atTop)
    (hdir : Filter.Tendsto (fun i ↦ ‖x i - a‖⁻¹ • (x i - a)) Filter.atTop (𝓝 y))
    (hu₁ : ∀ i, 0 < (Φ (x i - a)).1) (hu₂ : ∀ i, 0 < (Φ (x i - a)).2) (i : ℕ) :
    halfOpenSegmentRight (x i) (a + (Φ (x i - a)).1 • y) ⊆ B := by
  let u₁ : ℕ → ℝ := fun j ↦ (Φ (x j - a)).1
  let u₂ : ℕ → ℝ := fun j ↦ (Φ (x j - a)).2
  obtain ⟨_, hu₁_lim, hratio_lim⟩ := tendsto_prod_coords_of_dir_tendsto Φ hΦy hnorm hdir
  intro z hz
  obtain ⟨l, ⟨hl0, hl1⟩, rfl⟩ := mem_halfOpenSegmentRight.mp hz
  rcases hl0.eq_or_lt with rfl | hl_pos
  · simpa using hx_B i
  · let t : ℝ := u₁ i
    have ht_pos : 0 < t := hu₁ i
    have hui2_pos : 0 < u₂ i := hu₂ i
    have htarget_pos : 0 < (1 - l) * u₂ i := mul_pos (sub_pos.mpr hl1) hui2_pos
    have ht_ratio_lim : Filter.Tendsto (fun j ↦ t * (u₂ j / u₁ j)) Filter.atTop (𝓝 0) := by
      simpa [u₁, u₂] using hratio_lim.const_mul t
    obtain ⟨j, hj_small, hj_large⟩ :=
      ((ht_ratio_lim.eventually (gt_mem_nhds htarget_pos)).and
        (hu₁_lim.eventually_ge_atTop t)).exists
    have huj_pos : 0 < u₁ j := ht_pos.trans_le hj_large
    let s₀ : ℝ := t / u₁ j
    let v : X := (1 - s₀) • a + s₀ • x j
    have hv_mem : v ∈ B :=
      hB_conv ha (hx_B j) (sub_nonneg.mpr ((div_le_one huj_pos).mpr hj_large))
        (div_nonneg ht_pos.le huj_pos.le) (sub_add_cancel 1 s₀)
    let w₂ : ℝ := t * (u₂ j / u₁ j)
    have hden_pos : 0 < u₂ i - w₂ := by nlinarith
    let θ : ℝ := (l * u₂ i) / (u₂ i - w₂)
    have hθ0 : 0 ≤ θ := div_nonneg (mul_nonneg hl_pos.le hui2_pos.le) hden_pos.le
    have hθ1 : θ ≤ 1 := by
      rw [div_le_one hden_pos]
      have hw₂_pos : 0 < w₂ := mul_pos ht_pos (div_pos (hu₂ j) huj_pos)
      linarith
    have hΦ_v : Φ (v - a) = (t, w₂) := by
      have hva : v - a = s₀ • (x j - a) := by
        dsimp [v]
        module
      rw [hva, map_smul, Prod.smul_mk, smul_eq_mul, smul_eq_mul]
      ext
      · change s₀ * u₁ j = t
        dsimp [s₀]
        exact div_mul_cancel₀ t huj_pos.ne'
      · change s₀ * u₂ j = w₂
        dsimp [s₀, w₂]
        ring
    have hΦ_z : Φ (((1 - l) • x i + l • (a + u₁ i • y)) - a) = (t, (1 - l) * u₂ i) := by
      have hsub : ((1 - l) • x i + l • (a + u₁ i • y)) - a =
          (1 - l) • (x i - a) + (l * t) • y := by
        dsimp [t]
        module
      rw [hsub, map_add, map_smul, map_smul, hΦy]
      ext
      · change (1 - l) * u₁ i + (l * t) * 1 = t
        dsimp [t]
        ring
      · change (1 - l) * u₂ i + (l * t) * 0 = (1 - l) * u₂ i
        ring
    have hΦ_comb : Φ (((1 - θ) • x i + θ • v) - a) = (t, (1 - l) * u₂ i) := by
      have hsub : ((1 - θ) • x i + θ • v) - a = (1 - θ) • (x i - a) + θ • (v - a) := by
        module
      rw [hsub, map_add, map_smul, map_smul, hΦ_v]
      ext
      · change (1 - θ) * u₁ i + θ * t = t
        dsimp [t]
        ring
      · change (1 - θ) * u₂ i + θ * w₂ = (1 - l) * u₂ i
        dsimp [θ]
        field_simp [hden_pos.ne']
        ring
    have hz_eq : (1 - l) • x i + l • (a + u₁ i • y) = (1 - θ) • x i + θ • v :=
      sub_left_inj.mp (Φ.injective (hΦ_z.trans hΦ_comb.symm))
    change (1 - l) • x i + l • (a + (Φ (x i - a)).1 • y) ∈ B
    rw [show (Φ (x i - a)).1 = u₁ i from rfl, hz_eq]
    exact hB_conv (hx_B i) hv_mem (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)

/-- Combined statement of the limiting-ray inclusion and half-open segment accessibility lemma. -/
theorem closedRay_subset_cthickening_and_halfOpenSegmentRight_subset {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {A B : Set X} (hA_conv : Convex ℝ A)
    (hB_conv : Convex ℝ B) {r s : ℝ} (hs0 : 0 ≤ s) (hsr : s < r) {a y : X}
    (ha_thick : a ∈ Metric.cthickening s A) (ha_B : a ∈ B) (Φ : X ≃L[ℝ] (ℝ × ℝ))
    (hΦy : Φ y = (1, 0)) {x : ℕ → X} (hx_r : ∀ i, x i ∈ Metric.cthickening r A)
    (hx_B : ∀ i, x i ∈ B)
    (hnorm : Filter.Tendsto (fun i ↦ ‖x i - a‖) Filter.atTop Filter.atTop)
    (hdir : Filter.Tendsto (fun i ↦ ‖x i - a‖⁻¹ • (x i - a)) Filter.atTop (𝓝 y))
    (hu₁ : ∀ i, 0 < (Φ (x i - a)).1) (hu₂ : ∀ i, 0 < (Φ (x i - a)).2) :
    closedRay a y ⊆ Metric.cthickening s A ∧
      ∀ i, halfOpenSegmentRight (x i) (a + (Φ (x i - a)).1 • y) ⊆ B :=
  ⟨closedRay_subset_cthickening_of_tendsto hA_conv hs0 hsr ha_thick hx_r hnorm hdir,
    halfOpenSegmentRight_proj_subset_of_convex hB_conv ha_B Φ hΦy hx_B hnorm hdir hu₁ hu₂⟩

end RayLemmas

/-! ### Finiteness of Hausdorff Distance in Dimension at Most Two -/

section LowDimTheorem

private def finTwoToProdLinearEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    ext <;> rfl
  map_add' f g := rfl
  map_smul' c f := rfl

private lemma exists_continuousLinearEquiv_prod_of_finrank_eq_two {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim2 : Module.finrank ℝ X = 2) {y : X} (hy : y ≠ 0) :
    ∃ Φ : X ≃L[ℝ] (ℝ × ℝ), Φ y = (1, 0) := by
  have hspan_fin : Module.finrank ℝ (ℝ ∙ y) = 1 := finrank_span_singleton hy
  have hspan_ne_top : (ℝ ∙ y) ≠ ⊤ := by
    intro htop
    have hfin := congrArg (fun S : Submodule ℝ X ↦ Module.finrank ℝ S) htop
    rw [hspan_fin, finrank_top, hdim2] at hfin
    omega
  have hz_ex : ∃ z : X, z ∉ (ℝ ∙ y) := by
    by_contra hno
    push Not at hno
    exact hspan_ne_top (eq_top_iff.mpr fun z _ ↦ hno z)
  obtain ⟨z, hz⟩ := hz_ex
  have hli : LinearIndependent ℝ ![y, z] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • y + c 1 • z = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hmem : z ∈ (ℝ ∙ y) := Submodule.mem_span_singleton.mpr ⟨-(c 0 / c 1), by
        have hz_eq : z = -(c 0 / c 1) • y := by
          have : c 1 • z = -(c 0 • y) := eq_neg_of_add_eq_zero_right hc'
          calc
            z = (c 1)⁻¹ • (c 1 • z) := (inv_smul_smul₀ h1 z).symm
            _ = (c 1)⁻¹ • (-(c 0 • y)) := by rw [this]
            _ = -(c 0 / c 1) • y := by
              rw [smul_neg, smul_smul, div_eq_inv_mul, neg_smul]
        exact hz_eq.symm⟩
      exact hz hmem
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero, smul_eq_zero] at hc'
      exact hc'.resolve_right hy
    intro i
    fin_cases i <;> assumption
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim2])
  let e : X ≃ₗ[ℝ] (ℝ × ℝ) := b.equivFun.trans finTwoToProdLinearEquiv
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  change e y = (1, 0)
  have hy_b : y = b 0 := by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  rw [hy_b]
  dsimp [e, finTwoToProdLinearEquiv]
  simp

private lemma hausdorffEDist_thickeningInter_ne_top_of_finrank_eq_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim0 : Module.finrank ℝ X = 0) {A B : Set X} (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    {r s : ℝ} (hr : Metric.setDist A B < r) (hs : Metric.setDist A B < s) :
    Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B s) ≠ ⊤ := by
  have : Subsingleton X := Module.finrank_zero_iff.mp hdim0
  obtain ⟨xr, hxr⟩ := thickeningInter_nonempty hA_ne hB_ne hr
  obtain ⟨xs, hxs⟩ := thickeningInter_nonempty hA_ne hB_ne hs
  have hle : Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B s) ≤ 0 :=
    Metric.hausdorffEDist_le_of_mem_edist
      (fun x _ ↦ ⟨xs, hxs, by rw [Subsingleton.elim x xs, edist_self]⟩)
      (fun y _ ↦ ⟨xr, hxr, by rw [Subsingleton.elim y xr, edist_self]⟩)
  exact ne_top_of_le_ne_top ENNReal.zero_ne_top hle

private lemma hausdorffEDist_thickeningInter_ne_top_of_finrank_eq_one {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim1 : Module.finrank ℝ X = 1) {A B : Set X} (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) {r s : ℝ} (hs : Metric.setDist A B < s) (hsr : s < r) :
    Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B s) ≠ ⊤ := by
  intro htop
  obtain ⟨a, ha_thick, ha_B⟩ := thickening_inter_nonempty hA_ne hB_ne hs
  have ha_cthick : a ∈ Metric.cthickening s A :=
    Metric.thickening_subset_cthickening s A ha_thick
  have ha_Fs : a ∈ thickeningInter A B s := ⟨ha_cthick, ha_B⟩
  have hs0 : 0 ≤ s := le_trans (Metric.setDist_nonneg A B) hs.le
  obtain ⟨x, hx_r, hx_not_s, _, _, htend_norm⟩ :=
    exists_seq_of_hausdorffEDist_thickeningInter_eq_top hsr ha_Fs htop
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : X, e₀ ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.mp (hdim1 ▸ Nat.zero_lt_one)
  have hspan : (ℝ ∙ e₀) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton he₀, hdim1])
  have hx_mul (i : ℕ) : ∃ c : ℝ, c • e₀ = x i - a :=
    Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top)
  have h_split (i : ℕ) : x i ∈ closedRay a e₀ ∨ x i ∈ closedRay a (-e₀) := by
    obtain ⟨c, hc⟩ := hx_mul i
    rcases le_total 0 c with hc0 | hc0
    · refine Or.inl ⟨c, hc0, ?_⟩
      change a + c • e₀ = x i
      rw [hc]
      abel
    · refine Or.inr ⟨-c, neg_nonneg.mpr hc0, ?_⟩
      change a + (-c) • (-e₀) = x i
      rw [neg_smul, smul_neg, neg_neg, hc]
      abel
  have hfreq_or :
      (∃ᶠ i in Filter.atTop, x i ∈ closedRay a e₀) ∨
        (∃ᶠ i in Filter.atTop, x i ∈ closedRay a (-e₀)) := by
    by_contra hno
    push Not at hno
    have h1 : ∀ᶠ i in Filter.atTop, x i ∉ closedRay a e₀ := by
      simpa only [Filter.not_frequently] using hno.1
    have h2 : ∀ᶠ i in Filter.atTop, x i ∉ closedRay a (-e₀) := by
      simpa only [Filter.not_frequently] using hno.2
    obtain ⟨i, hi1, hi2⟩ := (h1.and h2).exists
    exact (h_split i).elim hi1 hi2
  have hx_cthick_r (i : ℕ) : x i ∈ Metric.cthickening r A := (hx_r i).1
  have hx_not_cthick_s (i : ℕ) : x i ∉ Metric.cthickening s A :=
    fun hmem ↦ hx_not_s i ⟨hmem, (hx_r i).2⟩
  rcases hfreq_or with hfreq | hfreq
  · have hev := eventually_notMem_closedRay_of_cthickening hA_conv hs0 hsr ha_cthick he₀
      hx_cthick_r hx_not_cthick_s htend_norm
    obtain ⟨i, hi1, hi2⟩ := (hfreq.and_eventually hev).exists
    exact hi2 hi1
  · have hev := eventually_notMem_closedRay_of_cthickening hA_conv hs0 hsr ha_cthick
      (neg_ne_zero.mpr he₀) hx_cthick_r hx_not_cthick_s htend_norm
    obtain ⟨i, hi1, hi2⟩ := (hfreq.and_eventually hev).exists
    exact hi2 hi1

private lemma hausdorffEDist_thickeningInter_ne_top_of_finrank_eq_two_zero {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim2 : Module.finrank ℝ X = 2) {A B : Set X} (hA_conv : Convex ℝ A)
    (hB_conv : Convex ℝ B) {r s : ℝ} (hsr : s < r)
    (h0_thick : (0 : X) ∈ Metric.thickening s A) (h0_B : (0 : X) ∈ B) :
    Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B s) ≠ ⊤ := by
  intro htop
  have h0_cthick : (0 : X) ∈ Metric.cthickening s A :=
    Metric.thickening_subset_cthickening s A h0_thick
  have hs_pos : 0 < s := by
    obtain ⟨a₀, _, hdist⟩ := Metric.mem_thickening_iff.mp h0_thick
    exact dist_nonneg.trans_lt hdist
  have hs0 : 0 ≤ s := hs_pos.le
  have h0_Fs : (0 : X) ∈ thickeningInter A B s := ⟨h0_cthick, h0_B⟩
  obtain ⟨x₀, hx₀_r, hx₀_not_s, hx₀_norm_pos, htend₀_inf, htend₀_norm⟩ :=
    exists_seq_of_hausdorffEDist_thickeningInter_eq_top hsr h0_Fs htop
  let dir₀ : ℕ → X := fun i ↦ ‖x₀ i‖⁻¹ • x₀ i
  have hdir₀_sph (i : ℕ) : dir₀ i ∈ Metric.sphere (0 : X) 1 := by
    have hpos : 0 < ‖x₀ i‖ := by simpa using hx₀_norm_pos i
    simp [dir₀, norm_smul, inv_mul_cancel₀ hpos.ne']
  obtain ⟨y, hy_sph, ψ, hψ_mono, hdir_lim⟩ :=
    (isCompact_sphere (0 : X) 1).tendsto_subseq hdir₀_sph
  have hy_norm : ‖y‖ = 1 := by simpa using hy_sph
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hy_norm
    norm_num at hy_norm
  let x₁ : ℕ → X := fun i ↦ x₀ (ψ i)
  have hx₁_r (i : ℕ) : x₁ i ∈ Metric.cthickening r A := (hx₀_r (ψ i)).1
  have hx₁_B (i : ℕ) : x₁ i ∈ B := (hx₀_r (ψ i)).2
  have hx₁_not_s (i : ℕ) : x₁ i ∉ Metric.cthickening s A :=
    fun hmem ↦ hx₀_not_s (ψ i) ⟨hmem, hx₁_B i⟩
  have hnorm₁ : Filter.Tendsto (fun i ↦ ‖x₁ i - 0‖) Filter.atTop Filter.atTop :=
    htend₀_norm.comp hψ_mono.tendsto_atTop
  have hdir₁ : Filter.Tendsto (fun i ↦ ‖x₁ i - 0‖⁻¹ • (x₁ i - 0)) Filter.atTop (𝓝 y) :=
    hdir_lim.congr fun i ↦ by simp [x₁, dir₀]
  have hinf₁ :
      Filter.Tendsto (fun i ↦ Metric.infDist (x₁ i) (thickeningInter A B s))
        Filter.atTop Filter.atTop :=
    htend₀_inf.comp hψ_mono.tendsto_atTop
  have hev_out : ∀ᶠ i in Filter.atTop, x₁ i ∉ closedRay 0 y :=
    eventually_notMem_closedRay_of_cthickening hA_conv hs0 hsr h0_cthick hy_ne hx₁_r hx₁_not_s
      hnorm₁
  have hray_a : closedRay (0 : X) y ⊆ Metric.cthickening s A :=
    closedRay_subset_cthickening_of_tendsto hA_conv hs0 hsr h0_cthick hx₁_r hnorm₁ hdir₁
  obtain ⟨Φ₀, hΦ₀y⟩ := exists_continuousLinearEquiv_prod_of_finrank_eq_two hdim2 hy_ne
  obtain ⟨hΦ₀_1_lim, _, _⟩ := tendsto_prod_coords_of_dir_tendsto Φ₀ hΦ₀y hnorm₁ hdir₁
  have hΦ₀_1_pos : ∀ᶠ i in Filter.atTop, 0 < (Φ₀ (x₁ i)).1 := by
    filter_upwards [hΦ₀_1_lim.eventually (lt_mem_nhds one_pos),
      hnorm₁.eventually_gt_atTop 0] with i hi_pos hn_pos
    have hn_pos' : 0 < ‖x₁ i‖ := by simpa using hn_pos
    have hi_pos' : 0 < ‖x₁ i‖⁻¹ * (Φ₀ (x₁ i)).1 := by simpa using hi_pos
    exact pos_of_mul_pos_right hi_pos' (inv_nonneg.mpr hn_pos'.le)
  have hΦ₀_2_ne : ∀ᶠ i in Filter.atTop, (Φ₀ (x₁ i)).2 ≠ 0 := by
    filter_upwards [hev_out, hΦ₀_1_pos] with i hi_out hi_1 h2_zero
    apply hi_out
    refine ⟨(Φ₀ (x₁ i)).1, hi_1.le, ?_⟩
    change 0 + (Φ₀ (x₁ i)).1 • y = x₁ i
    apply Φ₀.injective
    rw [zero_add, map_smul, hΦ₀y, Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one, mul_zero]
    ext
    · rfl
    · exact h2_zero.symm
  have hsign :
      (∃ᶠ i in Filter.atTop, 0 < (Φ₀ (x₁ i)).2) ∨
        (∃ᶠ i in Filter.atTop, (Φ₀ (x₁ i)).2 < 0) := by
    by_contra hno
    push Not at hno
    have hle : ∀ᶠ i in Filter.atTop, (Φ₀ (x₁ i)).2 ≤ 0 := by
      simpa only [Filter.not_frequently, not_lt] using hno.1
    have hge : ∀ᶠ i in Filter.atTop, 0 ≤ (Φ₀ (x₁ i)).2 := by
      simpa only [Filter.not_frequently, not_lt] using hno.2
    obtain ⟨i, h1, h2, h3⟩ := (hle.and (hge.and hΦ₀_2_ne)).exists
    exact h3 (le_antisymm h1 h2)
  let reflEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p ↦ (p.1, -p.2), invFun := fun p ↦ (p.1, -p.2),
        left_inv := fun p ↦ by ext <;> simp, right_inv := fun p ↦ by ext <;> simp,
        map_add' := fun p q ↦ by ext <;> simp [add_comm],
        map_smul' := fun c p ↦ by ext <;> simp }
  have ⟨Φ, hΦy, hfreq_pos2⟩ :
      ∃ Φ : X ≃L[ℝ] (ℝ × ℝ), Φ y = (1, 0) ∧ ∃ᶠ i in Filter.atTop, 0 < (Φ (x₁ i)).2 := by
    rcases hsign with hpos | hneg
    · exact ⟨Φ₀, hΦ₀y, hpos⟩
    · refine ⟨Φ₀.trans reflEquiv, ?_, hneg.mono fun i hi ↦ ?_⟩
      · change reflEquiv (Φ₀ y) = (1, 0)
        rw [hΦ₀y]
        ext <;> simp [reflEquiv]
      · change 0 < -(Φ₀ (x₁ i)).2
        linarith
  let c₁ : ℕ → ℝ := fun i ↦ (Φ (x₁ i)).1
  let c₂ : ℕ → ℝ := fun i ↦ (Φ (x₁ i)).2
  obtain ⟨_, hc₁_lim_raw, hratio_lim_raw⟩ := tendsto_prod_coords_of_dir_tendsto Φ hΦy hnorm₁ hdir₁
  have hc₁_lim : Filter.Tendsto c₁ Filter.atTop Filter.atTop := by simpa [c₁] using hc₁_lim_raw
  have hratio_lim : Filter.Tendsto (fun i ↦ c₂ i / c₁ i) Filter.atTop (𝓝 0) := by
    simpa [c₁, c₂] using hratio_lim_raw
  let C : ℝ := ‖(Φ : X →L[ℝ] (ℝ × ℝ))‖
  let δ : ℝ := r - s + 1
  have hδ_pos : 0 < δ := by linarith
  have hk0_ex : ∃ k : ℕ, 0 < c₁ k ∧ 0 < c₂ k ∧ c₂ k < c₁ k := by
    obtain ⟨k, hk2, hk1, hk_rat⟩ :=
      (hfreq_pos2.and_eventually ((hc₁_lim.eventually_gt_atTop 0).and
        (hratio_lim.eventually (gt_mem_nhds one_pos)))).exists
    exact ⟨k, hk1, hk2, (div_lt_one hk1).mp hk_rat⟩
  have hstep : ∀ k : ℕ,
      ∃ k' : ℕ, k < k' ∧ 0 < c₁ k' ∧ 0 < c₂ k' ∧ c₂ k' < c₁ k' ∧
        2 * c₁ k ≤ c₁ k' ∧ c₁ k + C * δ < c₁ k' ∧ c₂ k < c₁ k' := by
    intro k
    have hev_c1 : ∀ᶠ m in Filter.atTop,
        max (max (2 * c₁ k) (c₁ k + C * δ + 1)) (max 1 (c₂ k + 1)) ≤ c₁ m :=
      hc₁_lim.eventually_ge_atTop _
    obtain ⟨m, hm2, hm_gt, hm_c1, hm_rat⟩ :=
      (hfreq_pos2.and_eventually ((Filter.eventually_gt_atTop k).and
        (hev_c1.and (hratio_lim.eventually (gt_mem_nhds one_pos))))).exists
    have hm1_pos : 0 < c₁ m :=
      lt_of_lt_of_le one_pos ((le_max_left _ _).trans ((le_max_right _ _).trans hm_c1))
    exact ⟨m, hm_gt, hm1_pos, hm2, (div_lt_one hm1_pos).mp hm_rat,
      (le_max_left _ _).trans ((le_max_left _ _).trans hm_c1),
      by linarith [(le_max_right _ _).trans ((le_max_left _ _).trans hm_c1)],
      by linarith [(le_max_right _ _).trans ((le_max_right _ _).trans hm_c1)]⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose hk0_ex) (fun _ prev ↦ Classical.choose (hstep prev))
  have hφ_good : ∀ i : ℕ, 0 < c₁ (φ i) ∧ 0 < c₂ (φ i) ∧ c₂ (φ i) < c₁ (φ i) := by
    intro i
    induction i with
    | zero => exact Classical.choose_spec hk0_ex
    | succ i _ =>
      have hs := Classical.choose_spec (hstep (φ i))
      exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  have hφ_step (i : ℕ) :
      φ i < φ (i + 1) ∧ 2 * c₁ (φ i) ≤ c₁ (φ (i + 1)) ∧
        c₁ (φ i) + C * δ < c₁ (φ (i + 1)) ∧ c₂ (φ i) < c₁ (φ (i + 1)) := by
    have hs := Classical.choose_spec (hstep (φ i))
    exact ⟨hs.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩
  have hφ_strictMono : StrictMono φ := strictMono_nat_of_lt_succ fun i ↦ (hφ_step i).1
  let u : ℕ → X := fun i ↦ x₁ (φ i)
  let u₁ : ℕ → ℝ := fun i ↦ (Φ (u i)).1
  let u₂ : ℕ → ℝ := fun i ↦ (Φ (u i)).2
  have hu₁_pos (i : ℕ) : 0 < u₁ i := (hφ_good i).1
  have hu₂_pos (i : ℕ) : 0 < u₂ i := (hφ_good i).2.1
  have hu₂_lt (i : ℕ) : u₂ i < u₁ i := (hφ_good i).2.2
  have hu₁_mono : Monotone u₁ := by
    refine monotone_nat_of_le_succ fun i ↦ ?_
    linarith [(hφ_step i).2.1, hu₁_pos i]
  have hslope (i : ℕ) : |u₂ (i + 1) - u₂ i| ≤ 2 * (u₁ (i + 1) - u₁ i) := by
    have h1 : u₂ (i + 1) < u₁ (i + 1) := hu₂_lt (i + 1)
    have h2 : u₂ i < u₁ (i + 1) := (hφ_step i).2.2.2
    have h3 : 2 * u₁ i ≤ u₁ (i + 1) := (hφ_step i).2.1
    have habs : |u₂ (i + 1) - u₂ i| ≤ u₁ (i + 1) :=
      abs_sub_le_iff.mpr ⟨by linarith [hu₂_pos i], by linarith [hu₂_pos (i + 1)]⟩
    linarith
  have hu_norm : Filter.Tendsto (fun i ↦ ‖u i - 0‖) Filter.atTop Filter.atTop :=
    hnorm₁.comp hφ_strictMono.tendsto_atTop
  have hu_dir : Filter.Tendsto (fun i ↦ ‖u i - 0‖⁻¹ • (u i - 0)) Filter.atTop (𝓝 y) :=
    hdir₁.comp hφ_strictMono.tendsto_atTop
  have hseg_B : ∀ i, halfOpenSegmentRight (u i) (0 + (Φ (u i - 0)).1 • y) ⊆ B :=
    halfOpenSegmentRight_proj_subset_of_convex hB_conv h0_B Φ hΦy (fun i ↦ hx₁_B (φ i))
      hu_norm hu_dir (fun i ↦ by simpa using hu₁_pos i) (fun i ↦ by simpa using hu₂_pos i)
  have hcont_smul : Continuous (fun t : ℝ ↦ t • u 0) := by fun_prop
  have hnhds0 : (fun t : ℝ ↦ t • u 0) ⁻¹' Metric.thickening s A ∈ 𝓝 (0 : ℝ) := by
    refine hcont_smul.continuousAt.preimage_mem_nhds ?_
    simpa using Metric.isOpen_thickening.mem_nhds h0_thick
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds0
  let θ : ℝ := min (1 / 2 : ℝ) (ε / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (half_pos hε_pos)
  have hθ_lt_one : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let q : X := θ • u 0
  have hq_thick : q ∈ Metric.thickening s A := by
    apply hε_ball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hθ_pos.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hε_pos)
  have hq_cthick : q ∈ Metric.cthickening s A :=
    Metric.thickening_subset_cthickening s A hq_thick
  have hray_q : closedRay q y ⊆ Metric.cthickening s A :=
    closedRay_subset_of_isClosed (convex_cthickening hA_conv s) Metric.isClosed_cthickening
      hq_cthick hray_a
  let q₁ : ℝ := (Φ q).1
  let q₂ : ℝ := (Φ q).2
  have hq₁_eq : q₁ = θ * u₁ 0 := by
    change (Φ (θ • u 0)).1 = θ * (Φ (u 0)).1
    rw [map_smul, Prod.smul_mk, smul_eq_mul]
  have hq₂_eq : q₂ = θ * u₂ 0 := by
    change (Φ (θ • u 0)).2 = θ * (Φ (u 0)).2
    rw [map_smul, Prod.smul_mk, smul_eq_mul, smul_eq_mul]
  have hq₁_lt : q₁ < u₁ 0 := by
    rw [hq₁_eq]
    nlinarith [hu₁_pos 0]
  have hq₂_pos : 0 < q₂ := by
    rw [hq₂_eq]
    exact mul_pos hθ_pos (hu₂_pos 0)
  have hΦ_q_eq : Φ q = (q₁, q₂) := rfl
  have hq₂_lt_u₂ (i : ℕ) : q₂ < u₂ i := by
    by_contra hle
    push Not at hle
    have hq₁_lt_i : q₁ < u₁ i := hq₁_lt.trans_le (hu₁_mono (Nat.zero_le i))
    let a' : X := u₁ i • y
    let q' : X := q + (u₁ i - q₁) • y
    have ha'_mem : a' ∈ Metric.cthickening s A :=
      hray_a ⟨u₁ i, (hu₁_pos i).le, by simp [a']⟩
    have hq'_mem : q' ∈ Metric.cthickening s A :=
      hray_q ⟨u₁ i - q₁, sub_nonneg.mpr hq₁_lt_i.le, rfl⟩
    let α : ℝ := u₂ i / q₂
    have hΦ_a' : Φ a' = (u₁ i, 0) := by
      dsimp [a']
      rw [map_smul, hΦy, Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one, mul_zero]
    have hΦ_q' : Φ q' = (u₁ i, q₂) := by
      dsimp [q']
      rw [map_add, hΦ_q_eq, map_smul Φ (u₁ i - q₁) y, hΦy]
      ext
      · change q₁ + (u₁ i - q₁) * 1 = u₁ i
        ring
      · change q₂ + (u₁ i - q₁) * 0 = q₂
        ring
    have hu_eq : u i = (1 - α) • a' + α • q' := by
      apply Φ.injective
      rw [map_add, map_smul Φ (1 - α) a', map_smul Φ α q', hΦ_a', hΦ_q']
      ext
      · change u₁ i = (1 - α) * u₁ i + α * u₁ i
        ring
      · change u₂ i = (1 - α) * 0 + α * q₂
        dsimp [α]
        rw [mul_zero, zero_add, div_mul_cancel₀ _ hq₂_pos.ne']
    have hu_mem : u i ∈ Metric.cthickening s A := by
      rw [hu_eq]
      exact (convex_cthickening hA_conv s) ha'_mem hq'_mem
        (sub_nonneg.mpr ((div_le_one hq₂_pos).mpr hle))
        (div_nonneg (hu₂_pos i).le hq₂_pos.le) (sub_add_cancel 1 α)
    exact hx₁_not_s (φ i) hu_mem
  let M_inv : ℝ := ‖(Φ.symm : (ℝ × ℝ) →L[ℝ] X)‖
  have hbound : ∀ j : ℕ,
      Metric.infDist (u (j + 1)) (thickeningInter A B s) ≤ δ + M_inv * (3 * C * δ) := by
    intro j
    have hu_cthick_rs :
        u (j + 1) ∈ Metric.cthickening (r - s) (Metric.cthickening s A) := by
      have hu_r : u (j + 1) ∈ Metric.cthickening r A := hx₁_r (φ (j + 1))
      rwa [cthickening_cthickening_eq_add A (sub_nonneg.mpr hsr.le) hs0, sub_add_cancel]
    have hinf_le : Metric.infDist (u (j + 1)) (Metric.cthickening s A) ≤ r - s := by
      have heq :=
        cthickening_eq_setOf_infDist_le (X := X) (A := Metric.cthickening s A) ⟨0, h0_cthick⟩
          (sub_nonneg.mpr hsr.le)
      rw [heq] at hu_cthick_rs
      exact hu_cthick_rs
    obtain ⟨p_raw, hp_raw_mem, hp_raw_dist⟩ :=
      (Metric.infDist_lt_iff (r := δ) ⟨0, h0_cthick⟩).mp (hinf_le.trans_lt (by linarith))
    have hp_raw_1_bound : |(Φ p_raw).1 - u₁ (j + 1)| ≤ C * δ :=
      (prod_fst_abs_sub_le_opNorm_dist Φ p_raw (u (j + 1))).trans
        (mul_le_mul_of_nonneg_left (dist_comm (u (j + 1)) p_raw ▸ hp_raw_dist.le)
          (norm_nonneg _))
    have hp_raw_1_gt : u₁ j < (Φ p_raw).1 := by
      have hstep1 : u₁ j + C * δ < u₁ (j + 1) := (hφ_step j).2.2.1
      linarith [(abs_le.mp hp_raw_1_bound).1]
    have hp_raw_1_lt : (Φ p_raw).1 < u₁ (j + 2) := by
      have hstep2 : u₁ (j + 1) + C * δ < u₁ (j + 2) := (hφ_step (j + 1)).2.2.1
      linarith [(abs_le.mp hp_raw_1_bound).2]
    have hp_ex :
        ∃ p : X, p ∈ Metric.cthickening s A ∧ dist (u (j + 1)) p < δ ∧
          u₁ j < (Φ p).1 ∧ (Φ p).1 < u₁ (j + 2) ∧ 0 < (Φ p).2 := by
      rcases lt_or_ge 0 (Φ p_raw).2 with hp2_pos | hp2_le
      · exact ⟨p_raw, hp_raw_mem, hp_raw_dist, hp_raw_1_gt, hp_raw_1_lt, hp2_pos⟩
      · have hq2_lt_u : q₂ < u₂ (j + 1) := hq₂_lt_u₂ (j + 1)
        have hden_pos : 0 < u₂ (j + 1) - (Φ p_raw).2 := by linarith
        let τ : ℝ := (q₂ - (Φ p_raw).2) / (u₂ (j + 1) - (Φ p_raw).2)
        have hτ0 : 0 < τ := div_pos (by linarith) hden_pos
        have hτ1 : τ < 1 := (div_lt_one hden_pos).mpr (by linarith)
        let p : X := (1 - τ) • p_raw + τ • u (j + 1)
        have hp2_eq : (Φ p).2 = q₂ := by
          dsimp [p]
          rw [map_add, map_smul, map_smul]
          change (1 - τ) * (Φ p_raw).2 + τ * u₂ (j + 1) = q₂
          dsimp [τ]
          field_simp [hden_pos.ne']
          ring
        have hp1_eq : (Φ p).1 = (1 - τ) * (Φ p_raw).1 + τ * u₁ (j + 1) := by
          dsimp [p]
          rw [map_add, map_smul, map_smul]
          rfl
        have hp1_gt : u₁ j < (Φ p).1 := by
          have hu_gt : u₁ j < u₁ (j + 1) := by linarith [(hφ_step j).2.1, hu₁_pos j]
          rw [hp1_eq]
          nlinarith
        have hp1_lt : (Φ p).1 < u₁ (j + 2) := by
          have hu_lt : u₁ (j + 1) < u₁ (j + 2) := by
            linarith [(hφ_step (j + 1)).2.1, hu₁_pos (j + 1)]
          rw [hp1_eq]
          nlinarith
        have hq1_lt_p1 : q₁ < (Φ p).1 :=
          hq₁_lt.trans_le ((hu₁_mono (Nat.zero_le j)).trans hp1_gt.le)
        have hp_mem : p ∈ Metric.cthickening s A := by
          apply hray_q
          refine ⟨(Φ p).1 - q₁, sub_nonneg.mpr hq1_lt_p1.le, ?_⟩
          apply Φ.injective
          rw [map_add, hΦ_q_eq, map_smul Φ ((Φ p).1 - q₁) y, hΦy]
          ext
          · change q₁ + ((Φ p).1 - q₁) * 1 = (Φ p).1
            ring
          · change q₂ + ((Φ p).1 - q₁) * 0 = (Φ p).2
            rw [hp2_eq, mul_zero, add_zero]
        have hp_dist : dist (u (j + 1)) p < δ := by
          have hsub : u (j + 1) - p = (1 - τ) • (u (j + 1) - p_raw) := by
            dsimp [p]
            module
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hτ1.le),
            ← dist_eq_norm]
          calc
            (1 - τ) * dist (u (j + 1)) p_raw ≤ 1 * dist (u (j + 1)) p_raw :=
              mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
            _ < δ := by simpa using hp_raw_dist
        exact ⟨p, hp_mem, hp_dist, hp1_gt, hp1_lt, hp2_eq.symm ▸ hq₂_pos⟩
    obtain ⟨p, hp_cthick, hp_dist, hp1_gt, hp1_lt, hp2_pos⟩ := hp_ex
    let p₁ : ℝ := (Φ p).1
    let p₂ : ℝ := (Φ p).2
    have hp1_diff : |p₁ - u₁ (j + 1)| ≤ C * δ :=
      (prod_fst_abs_sub_le_opNorm_dist Φ p (u (j + 1))).trans
        (mul_le_mul_of_nonneg_left (dist_comm (u (j + 1)) p ▸ hp_dist.le) (norm_nonneg _))
    have hp2_diff : |p₂ - u₂ (j + 1)| ≤ C * δ :=
      (prod_snd_abs_sub_le_opNorm_dist Φ p (u (j + 1))).trans
        (mul_le_mul_of_nonneg_left (dist_comm (u (j + 1)) p ▸ hp_dist.le) (norm_nonneg _))
    have hk_ex :
        ∃ k : ℕ, (k = j ∨ k = j + 1) ∧ u₁ k ≤ p₁ ∧ p₁ ≤ u₁ (k + 1) := by
      rcases le_total p₁ (u₁ (j + 1)) with hp_le | hp_ge
      · exact ⟨j, Or.inl rfl, hp1_gt.le, hp_le⟩
      · exact ⟨j + 1, Or.inr rfl, hp_ge, hp1_lt.le⟩
    obtain ⟨k, hkj, hk_le, hk_ge⟩ := hk_ex
    have huk_den_pos : 0 < u₁ (k + 1) - u₁ k := by linarith [(hφ_step k).2.1, hu₁_pos k]
    let α : ℝ := (p₁ - u₁ k) / (u₁ (k + 1) - u₁ k)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hk_le) huk_den_pos.le
    have hα1 : α ≤ 1 := (div_le_one huk_den_pos).mpr (by linarith)
    let g_val : ℝ := (1 - α) * u₂ k + α * u₂ (k + 1)
    have hg_pos : 0 < g_val := by
      rcases hα0.eq_or_lt with h0 | hpos
      · simp [g_val, h0.symm, hu₂_pos k]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hα1) (hu₂_pos k).le)
          (mul_pos hpos (hu₂_pos (k + 1)))
    have hp1_eq_comb : p₁ = (1 - α) * u₁ k + α * u₁ (k + 1) := by
      dsimp [α]
      field_simp [huk_den_pos.ne']
      ring
    have hz_in_B : ∀ y_coord : ℝ, 0 < y_coord → y_coord ≤ g_val → Φ.symm (p₁, y_coord) ∈ B := by
      intro y_coord hy_pos hy_le
      let θ_y : ℝ := y_coord / g_val
      have hθy_pos : 0 < θ_y := div_pos hy_pos hg_pos
      have hθy_le : θ_y ≤ 1 := (div_le_one hg_pos).mpr hy_le
      let h_pt : ℕ → X := fun m ↦ 0 + (Φ (u m - 0)).1 • y
      have h_pt_Φ (m : ℕ) : Φ (h_pt m) = (u₁ m, 0) := by
        dsimp [h_pt]
        rw [zero_add, map_smul, hΦy, Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one, mul_zero]
        simp [u₁]
      let w : ℕ → X := fun m ↦ (1 - (1 - θ_y)) • u m + (1 - θ_y) • h_pt m
      have hw_B (m : ℕ) : w m ∈ B :=
        hseg_B m ⟨1 - θ_y, ⟨sub_nonneg.mpr hθy_le, sub_lt_self 1 hθy_pos⟩, rfl⟩
      have hΦ_w (m : ℕ) : Φ (w m) = (u₁ m, θ_y * u₂ m) := by
        dsimp [w]
        rw [map_add, map_smul Φ (1 - (1 - θ_y)) (u m), map_smul Φ (1 - θ_y) (h_pt m), h_pt_Φ m]
        ext
        · change (1 - (1 - θ_y)) * u₁ m + (1 - θ_y) * u₁ m = u₁ m; ring
        · change (1 - (1 - θ_y)) * u₂ m + (1 - θ_y) * 0 = θ_y * u₂ m; ring
      have hz_eq : Φ.symm (p₁, y_coord) = (1 - α) • w k + α • w (k + 1) := by
        apply Φ.injective
        rw [Φ.apply_symm_apply, map_add, map_smul Φ (1 - α) (w k), map_smul Φ α (w (k + 1)),
          hΦ_w k, hΦ_w (k + 1)]
        ext
        · change p₁ = (1 - α) * u₁ k + α * u₁ (k + 1); exact hp1_eq_comb
        · change y_coord = (1 - α) * (θ_y * u₂ k) + α * (θ_y * u₂ (k + 1))
          have hmul : θ_y * g_val = y_coord := div_mul_cancel₀ y_coord hg_pos.ne'
          calc
            y_coord = θ_y * ((1 - α) * u₂ k + α * u₂ (k + 1)) := hmul.symm
            _ = (1 - α) * (θ_y * u₂ k) + α * (θ_y * u₂ (k + 1)) := by ring
      rw [hz_eq]
      exact hB_conv (hw_B k) (hw_B (k + 1)) (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)
    rcases le_or_gt p₂ g_val with hp_le_g | hg_lt_p
    · have hp_B : p ∈ B := by simpa [p₁, p₂] using hz_in_B p₂ hp2_pos hp_le_g
      have hle1 : Metric.infDist (u (j + 1)) (thickeningInter A B s) ≤ δ :=
        (Metric.infDist_le_dist_of_mem (s := thickeningInter A B s) ⟨hp_cthick, hp_B⟩).trans
          hp_dist.le
      have hnonneg : 0 ≤ M_inv * (3 * C * δ) := by positivity
      linarith
    · let t_pt : X := Φ.symm (p₁, g_val)
      have ht_B : t_pt ∈ B := hz_in_B g_val hg_pos le_rfl
      have ht_cthick : t_pt ∈ Metric.cthickening s A := by
        let q_pt : X := p₁ • y
        have hq_pt_mem : q_pt ∈ Metric.cthickening s A :=
          hray_a ⟨p₁, ((hu₁_pos j).trans hp1_gt).le, by simp [q_pt]⟩
        let β : ℝ := g_val / p₂
        have hΦ_q_pt : Φ q_pt = (p₁, 0) := by
          dsimp [q_pt]
          rw [map_smul, hΦy, Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one, mul_zero]
        have ht_eq : t_pt = (1 - β) • q_pt + β • p := by
          apply Φ.injective
          rw [Φ.apply_symm_apply, map_add, map_smul Φ (1 - β) q_pt, map_smul Φ β p, hΦ_q_pt]
          ext
          · change p₁ = (1 - β) * p₁ + β * p₁; ring
          · change g_val = (1 - β) * 0 + β * p₂
            dsimp [β]
            rw [mul_zero, zero_add, div_mul_cancel₀ _ hp2_pos.ne']
        rw [ht_eq]
        exact (convex_cthickening hA_conv s) hq_pt_mem hp_cthick
          (sub_nonneg.mpr ((div_le_one hp2_pos).mpr hg_lt_p.le))
          (div_nonneg hg_pos.le hp2_pos.le) (sub_add_cancel 1 β)
      have hg_diff : |g_val - u₂ (j + 1)| ≤ 2 * |p₁ - u₁ (j + 1)| := by
        rcases hkj with rfl | rfl
        · have hg_sub : g_val - u₂ (k + 1) = (1 - α) * (u₂ k - u₂ (k + 1)) := by
            dsimp [g_val]; ring
          have hp_sub : p₁ - u₁ (k + 1) = (1 - α) * (u₁ k - u₁ (k + 1)) := by
            rw [hp1_eq_comb]; ring
          rw [hg_sub, hp_sub, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1)]
          have hslope_symm : |u₂ k - u₂ (k + 1)| ≤ 2 * |u₁ k - u₁ (k + 1)| := by
            rw [abs_sub_comm (u₂ k), abs_sub_comm (u₁ k), abs_of_pos huk_den_pos]
            exact hslope k
          nlinarith [sub_nonneg.mpr hα1]
        · have hg_sub : g_val - u₂ (j + 1) = α * (u₂ (j + 2) - u₂ (j + 1)) := by
            dsimp [g_val]; ring
          have hp_sub : p₁ - u₁ (j + 1) = α * (u₁ (j + 2) - u₁ (j + 1)) := by
            rw [hp1_eq_comb]; ring
          rw [hg_sub, hp_sub, abs_mul, abs_mul, abs_of_nonneg hα0]
          have hslope' : |u₂ (j + 2) - u₂ (j + 1)| ≤ 2 * |u₁ (j + 2) - u₁ (j + 1)| := by
            rw [abs_of_pos huk_den_pos]
            exact hslope (j + 1)
          nlinarith
      have hp_t_g : p₂ - g_val ≤ 3 * C * δ := by
        have h1 : p₂ - u₂ (j + 1) ≤ C * δ := (abs_le.mp hp2_diff).2
        have h2 : u₂ (j + 1) - g_val ≤ 2 * (C * δ) := by
          have : |g_val - u₂ (j + 1)| ≤ 2 * (C * δ) := hg_diff.trans (by linarith)
          linarith [(abs_le.mp this).1]
        linarith
      have hdist_pt : dist p t_pt ≤ M_inv * (3 * C * δ) := by
        have hp_symm : p = Φ.symm (p₁, p₂) := (Φ.symm_apply_apply p).symm
        calc
          dist p t_pt = dist (Φ.symm (p₁, p₂)) (Φ.symm (p₁, g_val)) := by rw [hp_symm]
          _ = ‖Φ.symm ((p₁, p₂) - (p₁, g_val))‖ := by rw [dist_eq_norm, ← map_sub]
          _ ≤ M_inv * ‖(p₁, p₂) - (p₁, g_val)‖ := Φ.symm.toContinuousLinearMap.le_opNorm _
          _ = M_inv * (p₂ - g_val) := by
            have hnorm_p : ‖(p₁, p₂) - (p₁, g_val)‖ = p₂ - g_val := by
              rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
              change max |p₁ - p₁| |p₂ - g_val| = p₂ - g_val
              rw [sub_self, abs_zero, abs_of_pos (sub_pos.mpr hg_lt_p)]
              exact max_eq_right (sub_pos.mpr hg_lt_p).le
            rw [hnorm_p]
          _ ≤ M_inv * (3 * C * δ) := mul_le_mul_of_nonneg_left hp_t_g (norm_nonneg _)
      calc
        Metric.infDist (u (j + 1)) (thickeningInter A B s)
            ≤ dist (u (j + 1)) t_pt :=
              Metric.infDist_le_dist_of_mem (s := thickeningInter A B s) ⟨ht_cthick, ht_B⟩
        _ ≤ dist (u (j + 1)) p + dist p t_pt := dist_triangle _ _ _
        _ ≤ δ + M_inv * (3 * C * δ) := add_le_add hp_dist.le hdist_pt
  have hu_inf :
      Filter.Tendsto (fun j ↦ Metric.infDist (u (j + 1)) (thickeningInter A B s))
        Filter.atTop Filter.atTop :=
    hinf₁.comp (hφ_strictMono.tendsto_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  obtain ⟨j, hj⟩ := (hu_inf.eventually_gt_atTop (δ + M_inv * (3 * C * δ))).exists
  exact hj.not_ge (hbound j)

private lemma hausdorffEDist_thickeningInter_ne_top_of_finrank_eq_two {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim2 : Module.finrank ℝ X = 2) {A B : Set X} (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B) {r s : ℝ} (hs : Metric.setDist A B < s)
    (hsr : s < r) :
    Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B s) ≠ ⊤ := by
  obtain ⟨a, ha_thick, ha_B⟩ := thickening_inter_nonempty hA_ne hB_ne hs
  let A' : Set X := (-a) +ᵥ A
  let B' : Set X := (-a) +ᵥ B
  have h0_thick : (0 : X) ∈ Metric.thickening s A' := by
    rw [← vadd_thickening]
    exact ⟨a, ha_thick, by simp⟩
  have h0_B : (0 : X) ∈ B' := ⟨a, ha_B, by simp⟩
  have hmain :=
    hausdorffEDist_thickeningInter_ne_top_of_finrank_eq_two_zero hdim2 (hA_conv.vadd (-a))
      (hB_conv.vadd (-a)) hsr h0_thick h0_B
  have heq :
      Metric.hausdorffEDist (thickeningInter A' B' r) (thickeningInter A' B' s) =
        Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B s) := by
    dsimp [A', B']
    rw [← vadd_thickeningInter, ← vadd_thickeningInter]
    exact Metric.hausdorffEDist_image (isometry_vadd X (-a))
  rwa [heq] at hmain

/-- In any finite-dimensional real normed space `X` with `Module.finrank ℝ X ≤ 2`, if `A` and `B`
are nonempty convex subsets, then for all `r, s > Metric.setDist A B` the extended Hausdorff
distance between `thickeningInter A B r` and `thickeningInter A B s` is finite. -/
theorem hausdorffEDist_thickeningInter_ne_top_of_finrank_le_two
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    {r s : ℝ} (hr : Metric.setDist A B < r) (hs : Metric.setDist A B < s) :
    Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B s) ≠ ⊤ := by
  have hdim_cases :
      Module.finrank ℝ X = 0 ∨ Module.finrank ℝ X = 1 ∨ Module.finrank ℝ X = 2 := by
    omega
  rcases hdim_cases with hdim0 | hdim1 | hdim2
  · exact hausdorffEDist_thickeningInter_ne_top_of_finrank_eq_zero hdim0 hA_ne hB_ne hr hs
  · rcases lt_trichotomy s r with hsr | rfl | hrs
    · exact hausdorffEDist_thickeningInter_ne_top_of_finrank_eq_one hdim1 hA_ne hA_conv hB_ne
        hs hsr
    · simp
    · rw [Metric.hausdorffEDist_comm]
      exact hausdorffEDist_thickeningInter_ne_top_of_finrank_eq_one hdim1 hA_ne hA_conv hB_ne
        hr hrs
  · rcases lt_trichotomy s r with hsr | rfl | hrs
    · exact hausdorffEDist_thickeningInter_ne_top_of_finrank_eq_two hdim2 hA_ne hA_conv hB_ne
        hB_conv hs hsr
    · simp
    · rw [Metric.hausdorffEDist_comm]
      exact hausdorffEDist_thickeningInter_ne_top_of_finrank_eq_two hdim2 hA_ne hA_conv hB_ne
        hB_conv hr hrs

/-- Order-form restatement of `hausdorffEDist_thickeningInter_ne_top_of_finrank_le_two`. -/
theorem hausdorffEDist_thickeningInter_lt_top_of_finrank_le_two
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    {r s : ℝ} (hr : Metric.setDist A B < r) (hs : Metric.setDist A B < s) :
    Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B s) < ⊤ :=
  lt_top_iff_ne_top.mpr
    (hausdorffEDist_thickeningInter_ne_top_of_finrank_le_two hdim hA_ne hA_conv hB_ne hB_conv hr hs)

/-- Hyperspace distance finiteness in `Hyperspace X` when `Module.finrank ℝ X ≤ 2`. -/
theorem hyperspace_edist_thickeningInter_ne_top_of_finrank_le_two
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    (r s : Set.Ioi (Metric.setDist A B)) :
    edist (thickeningInterHyperspace hA_ne hB_ne r)
      (thickeningInterHyperspace hA_ne hB_ne s) ≠ ⊤ := by
  simpa using hausdorffEDist_thickeningInter_ne_top_of_finrank_le_two
    hdim hA_ne hA_conv hB_ne hB_conv r.2 s.2

end LowDimTheorem

/-! ### Non-Vacuity Witness and Source Proof-Step Counterexamples -/

section Witnesses

/-- Non-vacuity witness in `EuclideanSpace ℝ (Fin 2)`: the lower half-plane `{p | p 1 ≤ 0}` and
the shifted quadrant `{p | 0 ≤ p 0 ∧ 1 ≤ p 1}` are disjoint, nonempty, convex, and give unbounded
intersections `thickeningInter A B r`, while their pairwise extended Hausdorff distances remain
finite for all `1 < r, s`. -/
theorem nonvacuity_halfPlane_quadrant_thickeningInter :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 ≤ 0}
    let B : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 0 ∧ 1 ≤ p 1}
    A.Nonempty ∧ Convex ℝ A ∧ B.Nonempty ∧ Convex ℝ B ∧ Disjoint A B ∧
      Metric.setDist A B = 1 ∧
      (∀ t : ℝ, 0 ≤ t →
        (WithLp.toLp 2 ![t, 3 / 2] : EuclideanSpace ℝ (Fin 2)) ∈ thickeningInter A B 2) ∧
      (∀ r s : ℝ, 1 < r → 1 < s →
        Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B s) ≠ ⊤) := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 ≤ 0}
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 0 ∧ 1 ≤ p 1}
  have hA_ne : A.Nonempty := ⟨0, by simp [A]⟩
  have hB_ne : B.Nonempty := ⟨WithLp.toLp 2 ![0, 1], by simp [B]⟩
  have hA_conv : Convex ℝ A := by
    intro x hx y hy a b ha hb hab
    change (a • x + b • y) 1 ≤ 0
    have hlin : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
    rw [hlin]
    nlinarith [show x 1 ≤ 0 from hx, show y 1 ≤ 0 from hy]
  have hB_conv : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · have hlin : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
      rw [hlin]
      exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
    · have hlin : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
      rw [hlin]
      nlinarith [hx.2, hy.2]
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro p hpA hpB
    have h1 : p 1 ≤ 0 := hpA
    have h2 : 1 ≤ p 1 := hpB.2
    linarith
  have hsetDist : Metric.setDist A B = 1 := by
    refine le_antisymm ?_ ?_
    · have h01 : dist (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![0, 1]) = 1 := by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
        simp
      exact (Metric.setDist_le_dist_of_mem (show (0 : EuclideanSpace ℝ (Fin 2)) ∈ A by simp [A])
        (show (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ B by simp [B])).trans h01.le
    · refine (Metric.le_setDist_iff hA_ne hB_ne).mpr fun a ha b hb ↦ ?_
      have h1 : 1 ≤ b 1 - a 1 := by linarith [show a 1 ≤ 0 from ha, show 1 ≤ b 1 from hb.2]
      have hcoord : |b 1 - a 1| ≤ dist b a := by
        simpa [dist_eq_norm] using PiLp.norm_apply_le (b - a) 1
      rw [dist_comm] at hcoord
      exact (h1.trans (le_abs_self _)).trans hcoord
  refine ⟨hA_ne, hA_conv, hB_ne, hB_conv, hdisj, hsetDist, ?_, ?_⟩
  · intro t ht
    refine ⟨?_, ⟨ht, by norm_num⟩⟩
    rw [mem_cthickening_iff]
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
    have ha : a ∈ A := by simp [A, a]
    refine (Metric.infEDist_le_edist_of_mem ha).trans ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdist : dist (WithLp.toLp 2 ![t, 3 / 2] : EuclideanSpace ℝ (Fin 2)) a = 3 / 2 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [a, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, abs_zero,
        zero_pow two_ne_zero, zero_add, sub_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      rw [Real.sqrt_sq (by norm_num)]
    linarith
  · intro r s hr hs
    exact hausdorffEDist_thickeningInter_ne_top_of_finrank_le_two
      (by rw [finrank_euclideanSpace_fin]) hA_ne hA_conv hB_ne hB_conv
      (hsetDist ▸ hr) (hsetDist ▸ hs)

/-- Counterexample to the unscaled coordinate-step implication: in `ℝ × ℝ` equipped with its
product norm `max |u₁| |u₂|` and the symmetric positive-definite bilinear inner product
`b u v = 4 * u.1 * v.1 + u.2 * v.2`, the vectors `e₁ = (1 / 2, 0)` and `e₂ = (0, 1)` form a
`b`-orthonormal basis, `x₁ = (3 / 2) • e₁ + e₂` satisfies `b (x₁ - 0) e₁ = 3 / 2 > 1 = δ`, and
`p₁ = (-1 / 4) • e₁ + e₂` satisfies `dist x₁ p₁ < 1 = δ`, yet the first `e₁`-coordinate of
`p₁` is negative (`b p₁ e₁ = -1 / 4 < 0`). Scaling the threshold by the norm-equivalence constant
`C` repairs this step. -/
theorem norm_equiv_coord_step_counterexample :
    ∃ (b : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (e₁ e₂ x₁ p₁ : ℝ × ℝ) (δ : ℝ),
      (∀ u v, b u v = b v u) ∧ (∀ u v w, b (u + v) w = b u w + b v w) ∧
      (∀ (c : ℝ) u v, b (c • u) v = c * b u v) ∧ (∀ u, u ≠ 0 → 0 < b u u) ∧
      b e₁ e₁ = 1 ∧ b e₂ e₂ = 1 ∧ b e₁ e₂ = 0 ∧
      0 < δ ∧ δ < b (x₁ - 0) e₁ ∧ dist x₁ p₁ < δ ∧ b p₁ e₁ < 0 := by
  let b : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun u v ↦ 4 * u.1 * v.1 + u.2 * v.2
  let e₁ : ℝ × ℝ := (1 / 2, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  let x₁ : ℝ × ℝ := (3 / 2 : ℝ) • e₁ + (1 : ℝ) • e₂
  let p₁ : ℝ × ℝ := (-1 / 4 : ℝ) • e₁ + (1 : ℝ) • e₂
  refine ⟨b, e₁, e₂, x₁, p₁, 1, fun u v ↦ by dsimp [b]; ring, fun u v w ↦ by dsimp [b]; ring,
    fun c u v ↦ by dsimp [b]; ring, ?_, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · intro u hu
    dsimp [b]
    by_cases h1 : u.1 = 0
    · have hsq : 0 < u.2 * u.2 := mul_self_pos.mpr (fun h2 ↦ hu (Prod.ext h1 h2))
      linarith [show 4 * u.1 * u.1 = 0 by simp [h1]]
    · linarith [mul_self_pos.mpr h1, mul_self_nonneg u.2]
  · norm_num [b, e₁]
  · norm_num [b, e₂]
  · norm_num [b, e₁, e₂]
  · norm_num [b, e₁, e₂, x₁]
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; dsimp [x₁, p₁, e₁, e₂]; norm_num
  · norm_num [b, e₁, e₂, p₁]

private lemma one_le_pow_bounds {n : ℝ} (hn : 1 ≤ n) :
    1 ≤ n ^ 2 ∧ n ≤ n ^ 3 ∧ n ≤ n ^ 4 := by
  have h2 : 1 ≤ n ^ 2 := by nlinarith
  have h3 : n ≤ n ^ 3 := by nlinarith
  exact ⟨h2, h3, by nlinarith⟩

private noncomputable def cornerSeq : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | m' + 1 =>
    let n : ℝ := (m' / 2 + 1 : ℕ)
    if m' % 2 = 0 then
      WithLp.toLp 2 ![10 * n ^ 4, 5 * n ^ 3]
    else
      WithLp.toLp 2 ![10 * n ^ 4 + 2, (10 * n ^ 4 + 2) * (1 / (2 * n) - 1 / (8 * n ^ 3))]

private lemma cornerSeq_odd (k : ℕ) :
    cornerSeq (2 * k + 1) =
      WithLp.toLp 2 ![10 * ((k : ℝ) + 1) ^ 4, 5 * ((k : ℝ) + 1) ^ 3] := by
  have hev : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  simp [cornerSeq, hev, hdiv]

private lemma cornerSeq_even (k : ℕ) :
    cornerSeq (2 * k + 2) =
      WithLp.toLp 2 ![10 * ((k : ℝ) + 1) ^ 4 + 2,
        (10 * ((k : ℝ) + 1) ^ 4 + 2) *
          (1 / (2 * ((k : ℝ) + 1)) - 1 / (8 * ((k : ℝ) + 1) ^ 3))] := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  change cornerSeq ((2 * k + 1) + 1) = _
  simp [cornerSeq, hdiv]

private lemma cornerSeq_odd_0 (k : ℕ) :
    cornerSeq (2 * k + 1) 0 = 10 * ((k : ℝ) + 1) ^ 4 := by rw [cornerSeq_odd]; rfl

private lemma cornerSeq_odd_1 (k : ℕ) :
    cornerSeq (2 * k + 1) 1 = 5 * ((k : ℝ) + 1) ^ 3 := by rw [cornerSeq_odd]; rfl

private lemma cornerSeq_even_0 (k : ℕ) :
    cornerSeq (2 * k + 2) 0 = 10 * ((k : ℝ) + 1) ^ 4 + 2 := by rw [cornerSeq_even]; rfl

private lemma cornerSeq_even_1 (k : ℕ) :
    cornerSeq (2 * k + 2) 1 =
      (10 * ((k : ℝ) + 1) ^ 4 + 2) *
        (1 / (2 * ((k : ℝ) + 1)) - 1 / (8 * ((k : ℝ) + 1) ^ 3)) := by
  rw [cornerSeq_even]; rfl

private lemma cornerSeq_ratio_odd (k : ℕ) :
    cornerSeq (2 * k + 1) 1 / cornerSeq (2 * k + 1) 0 = 1 / (2 * ((k : ℝ) + 1)) := by
  rw [cornerSeq_odd_0, cornerSeq_odd_1]
  have hn : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  field_simp; ring

private lemma cornerSeq_ratio_even (k : ℕ) :
    cornerSeq (2 * k + 2) 1 / cornerSeq (2 * k + 2) 0 =
      1 / (2 * ((k : ℝ) + 1)) - 1 / (8 * ((k : ℝ) + 1) ^ 3) := by
  rw [cornerSeq_even_0, cornerSeq_even_1]
  have hn : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact mul_div_cancel_left₀ _ (by positivity)

private lemma cornerSeq_x0_ge_nat (i : ℕ) : (i : ℝ) ≤ cornerSeq i 0 := by
  rcases i with _ | i
  · simp [cornerSeq]
  · rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · rw [cornerSeq_odd_0]
      have hpow := (one_le_pow_bounds (n := (k : ℝ) + 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) k])).2.2
      push_cast; linarith
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, cornerSeq_even_0]
      have hpow := (one_le_pow_bounds (n := (k : ℝ) + 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) k])).2.2
      push_cast; linarith

private lemma cornerSeq_chord_slope_le (k : ℕ) :
    (cornerSeq (2 * k + 2) 1 - cornerSeq (2 * k + 1) 1) /
        (cornerSeq (2 * k + 2) 0 - cornerSeq (2 * k + 1) 0) ≤
      -1 / 4 := by
  rw [cornerSeq_even_0, cornerSeq_even_1, cornerSeq_odd_0, cornerSeq_odd_1]
  set n : ℝ := (k : ℝ) + 1
  have hn : 1 ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have heq :
      ((10 * n ^ 4 + 2) * (1 / (2 * n) - 1 / (8 * n ^ 3)) - 5 * n ^ 3) /
          (10 * n ^ 4 + 2 - 10 * n ^ 4) =
        (-5 / 4 * n + 1 / n - 1 / (4 * n ^ 3)) / 2 := by
    field_simp; ring
  rw [heq]
  rcases k with _ | k
  · have hn1 : n = 1 := by simp [n]
    rw [hn1]; norm_num
  · have hn2 : 2 ≤ n := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      dsimp [n]; push_cast; linarith
    have hinv_le : 1 / n ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hpos3 : 0 < 1 / (4 * n ^ 3) := by positivity
    linarith

/-- Counterexample to the naive decreasing-angle chord-slope implication: in
`EuclideanSpace ℝ (Fin 2)`, `cornerSeq` satisfies `x 0 = 0`, positive first-quadrant coordinates
for `i ≥ 1`, `x (i + 1) 0 - x i 0 > 1` for all `i`, strictly decreasing oriented angles
`Real.arctan (x (i + 1) 1 / x (i + 1) 0) ∈ (0, π / 2)` converging to `0`, and strictly increasing
norms `‖x i‖ → ∞`, yet the chord angles
`Real.arctan ((x (i + 1) 1 - x i 1) / (x (i + 1) 0 - x i 0))` do not converge to `0` (for every
`k`, the slope from `x (2 * k + 1)` to `x (2 * k + 2)` is at most `-1 / 4`). -/
theorem property_corner_chord_slope_counterexample :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
      x 0 = 0 ∧
      (∀ i, 0 < x (i + 1) 0 ∧ 0 < x (i + 1) 1) ∧
      (∀ i, 1 < x (i + 1) 0 - x i 0) ∧
      Filter.Tendsto (fun i ↦ x i 0) Filter.atTop Filter.atTop ∧
      (∀ i, 0 < Real.arctan (x (i + 1) 1 / x (i + 1) 0) ∧
        Real.arctan (x (i + 1) 1 / x (i + 1) 0) < Real.pi / 2) ∧
      (∀ i, Real.arctan (x (i + 2) 1 / x (i + 2) 0) <
        Real.arctan (x (i + 1) 1 / x (i + 1) 0)) ∧
      Filter.Tendsto (fun i ↦ Real.arctan (x (i + 1) 1 / x (i + 1) 0))
        Filter.atTop (𝓝 0) ∧
      (∀ i, ‖x i‖ < ‖x (i + 1)‖) ∧
      Filter.Tendsto (fun i ↦ ‖x i‖) Filter.atTop Filter.atTop ∧
      (∀ k, (x (2 * k + 2) 1 - x (2 * k + 1) 1) / (x (2 * k + 2) 0 - x (2 * k + 1) 0) ≤ -1 / 4) ∧
      ¬ Filter.Tendsto
        (fun i ↦ Real.arctan ((x (i + 1) 1 - x i 1) / (x (i + 1) 0 - x i 0)))
        Filter.atTop (𝓝 0) := by
  have hratio_pos (i : ℕ) : 0 < cornerSeq (i + 1) 1 / cornerSeq (i + 1) 0 := by
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · rw [cornerSeq_ratio_odd]
      have hn : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      positivity
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, cornerSeq_ratio_even]
      have hn : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hsq := (one_le_pow_bounds hn).1
      rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  refine ⟨cornerSeq, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cornerSeq_chord_slope_le, ?_⟩
  · intro i
    have hx0 : 0 < cornerSeq (i + 1) 0 := by
      have := cornerSeq_x0_ge_nat (i + 1)
      have hi : (1 : ℝ) ≤ (i + 1 : ℕ) := by exact_mod_cast Nat.succ_pos i
      linarith
    have hx1 : 0 < cornerSeq (i + 1) 1 := by
      have h := mul_pos (hratio_pos i) hx0
      rwa [div_mul_cancel₀ _ hx0.ne'] at h
    exact ⟨hx0, hx1⟩
  · intro i
    rcases i with _ | i
    · rw [show (0 + 1 : ℕ) = 2 * 0 + 1 from rfl, cornerSeq_odd_0,
        show cornerSeq 0 0 = 0 from rfl]; norm_num
    · rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, cornerSeq_even_0, cornerSeq_odd_0]; norm_num
      · rw [show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by omega,
          show 2 * k + 1 + 1 = 2 * k + 2 by omega, cornerSeq_odd_0, cornerSeq_even_0]
        have hn : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have h3 := (one_le_pow_bounds hn).2.1
        push_cast; nlinarith
  · exact Filter.tendsto_atTop_mono cornerSeq_x0_ge_nat tendsto_natCast_atTop_atTop
  · exact fun i ↦ ⟨Real.arctan_pos.mpr (hratio_pos i), Real.arctan_lt_pi_div_two _⟩
  · intro i
    rw [Real.arctan_lt_arctan_iff]
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · rw [show 2 * k + 2 = 2 * k + 1 + 1 by rfl, cornerSeq_ratio_even, cornerSeq_ratio_odd]
      have hn : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith [show 0 < 1 / (8 * ((k : ℝ) + 1) ^ 3) by positivity]
    · rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
        show 2 * k + 1 + 1 = 2 * k + 2 by omega, cornerSeq_ratio_odd, cornerSeq_ratio_even]
      have hn : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 := (one_le_pow_bounds hn).1
      push_cast
      have h1 : 1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 1 + 1)) =
          1 / (2 * ((k : ℝ) + 1) * ((k : ℝ) + 1 + 1)) := by field_simp; ring
      have hlt : 1 / (8 * ((k : ℝ) + 1) ^ 3) <
          1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 1 + 1)) := by
        rw [h1, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
  · have hbound (i : ℕ) : 0 ≤ cornerSeq (i + 1) 1 / cornerSeq (i + 1) 0 ∧
        cornerSeq (i + 1) 1 / cornerSeq (i + 1) 0 ≤ 1 / ((i / 2 : ℕ) + 1 : ℝ) := by
      refine ⟨(hratio_pos i).le, ?_⟩
      rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · have hdiv : (2 * k) / 2 = k := by omega
        rw [cornerSeq_ratio_odd, hdiv]
        have hn : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith
      · have hdiv : (2 * k + 1) / 2 = k := by omega
        rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, cornerSeq_ratio_even, hdiv]
        have hn : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hle : 1 / (2 * ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have hpos3 : 0 ≤ 1 / (8 * ((k : ℝ) + 1) ^ 3) := by positivity
        push_cast; linarith
    have hupper : Filter.Tendsto (fun i : ℕ ↦ 1 / ((i / 2 : ℕ) + 1 : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩)
    have hslope_lim :
        Filter.Tendsto (fun i ↦ cornerSeq (i + 1) 1 / cornerSeq (i + 1) 0) Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun i ↦ (hbound i).1) (fun i ↦ (hbound i).2)
    simpa only [Real.arctan_zero, Function.comp_def] using
      (Real.continuous_arctan.tendsto 0).comp hslope_lim
  · intro i
    have hsq_lt : ‖cornerSeq i‖ ^ 2 < ‖cornerSeq (i + 1)‖ ^ 2 := by
      have hnorm_sq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
      rw [hnorm_sq, hnorm_sq]
      rcases i with _ | i
      · rw [show (0 + 1 : ℕ) = 2 * 0 + 1 from rfl, cornerSeq_odd_0, cornerSeq_odd_1,
          show cornerSeq 0 0 = 0 from rfl, show cornerSeq 0 1 = 0 from rfl]; norm_num
      · rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
        · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, cornerSeq_even_0, cornerSeq_even_1,
            cornerSeq_odd_0, cornerSeq_odd_1]
          set n : ℝ := (k : ℝ) + 1
          have hn : 1 ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have h2 := (one_le_pow_bounds hn).1
          have h4 := (one_le_pow_bounds hn).2.2
          have hrem : 0 ≤ 1 / n - 1 / (4 * n ^ 3) := by
            rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          have h1_eq : (10 * n ^ 4 + 2) * (1 / (2 * n) - 1 / (8 * n ^ 3)) =
              5 * n ^ 3 - 5 / 4 * n + (1 / n - 1 / (4 * n ^ 3)) := by field_simp; ring
          rw [h1_eq]
          have hsq_low : (5 * n ^ 3 - 5 / 4 * n) ^ 2 ≤
              (5 * n ^ 3 - 5 / 4 * n + (1 / n - 1 / (4 * n ^ 3))) ^ 2 :=
            pow_le_pow_left₀ (by nlinarith [sq_nonneg n]) (le_add_of_nonneg_right hrem) 2
          nlinarith [sq_nonneg n, sq_nonneg (n ^ 2), sq_nonneg (n ^ 4)]
        · rw [show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by omega,
            show 2 * k + 1 + 1 = 2 * k + 2 by omega, cornerSeq_odd_0, cornerSeq_odd_1,
            cornerSeq_even_0, cornerSeq_even_1]
          push_cast
          set n : ℝ := (k : ℝ) + 1
          have hn : 1 ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) k]
          have h2 := (one_le_pow_bounds hn).1
          have hx0_lt : 10 * n ^ 4 + 2 < 10 * (n + 1) ^ 4 := by nlinarith [sq_nonneg n]
          have hx1_lt :
              (10 * n ^ 4 + 2) * (1 / (2 * n) - 1 / (8 * n ^ 3)) < 5 * (n + 1) ^ 3 := by
            have h1 : (10 * n ^ 4 + 2) * (1 / (2 * n) - 1 / (8 * n ^ 3)) ≤
                (10 * n ^ 4 + 2) * (1 / (2 * n)) :=
              mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) ≤ 1 / (8 * n ^ 3) by positivity])
                (by positivity)
            have h2' : (10 * n ^ 4 + 2) * (1 / (2 * n)) = 5 * n ^ 3 + 1 / n := by field_simp; ring
            have h3 : 1 / n ≤ 1 := (div_le_one (by positivity)).mpr hn
            have h4 : 5 * n ^ 3 + 1 < 5 * (n + 1) ^ 3 := by nlinarith [sq_nonneg n]
            linarith
          have hx1_nn : 0 ≤ (10 * n ^ 4 + 2) * (1 / (2 * n) - 1 / (8 * n ^ 3)) := by
            refine mul_nonneg (by positivity) ?_
            rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          have hsq0 : (10 * n ^ 4 + 2) ^ 2 < (10 * (n + 1) ^ 4) ^ 2 :=
            pow_lt_pow_left₀ hx0_lt (by positivity) two_ne_zero
          have hsq1 : ((10 * n ^ 4 + 2) * (1 / (2 * n) - 1 / (8 * n ^ 3))) ^ 2 <
              (5 * (n + 1) ^ 3) ^ 2 :=
            pow_lt_pow_left₀ hx1_lt hx1_nn two_ne_zero
          linarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt
  · exact Filter.tendsto_atTop_mono
      (fun i ↦ (le_abs_self _).trans (PiLp.norm_apply_le (cornerSeq i) 0))
      (Filter.tendsto_atTop_mono cornerSeq_x0_ge_nat tendsto_natCast_atTop_atTop)
  · intro hlim
    have hlt : Real.arctan (-1 / 4) < 0 := Real.arctan_lt_zero.mpr (by norm_num)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (lt_mem_nhds hlt))
    have hle : Real.arctan ((cornerSeq (2 * N + 2) 1 - cornerSeq (2 * N + 1) 1) /
        (cornerSeq (2 * N + 2) 0 - cornerSeq (2 * N + 1) 0)) ≤ Real.arctan (-1 / 4) :=
      Real.arctan_le_arctan_iff.mpr (cornerSeq_chord_slope_le N)
    have hgt := hN (2 * N + 1) (by omega)
    rw [show 2 * N + 1 + 1 = 2 * N + 2 by omega] at hgt
    linarith

end Witnesses

end Papers.arxiv_2512_06327
