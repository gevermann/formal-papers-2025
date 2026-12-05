module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Te Li, Le Zhang, "Enhanced dissipation and
   Taylor dispersion by a parallel shear flow in an infinite cylinder with unbounded cross
   section", arXiv:2510.13097 (v1), https://arxiv.org/abs/2510.13097. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13097.CompactLevelSet

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Uniform Thickened Level-Set Estimates on Unbounded Cross-Sections and Shear Witnesses

This module formalizes the unbounded one-dimensional thickened level-set theory and concrete shear
flow witnesses of `arXiv:2510.13097v1` under standard Lean axioms:

1. Uniform-in-`λ` `O(δ)` Lebesgue measure bounds for `thickenedLevelSet (Ω : Set ℝ) v m lam δ` on
   all three unbounded 1D cross-sections `ℝ`, `(-∞, L₁)`, and `(L₂, ∞)` under
   `HasNonvanishingDerivUpTo` and `IsNondegenerateAtInfinity`.
2. The unified admissible 1D product-factor bound `exists_measure_thickenedLevelSet_factor_le`.
3. The exterior Taylor–Couette flow `taylorCouetteProfile` (`v(y) = 1 / y²` on `Ω = (1, ∞)`),
   satisfying `HasNonvanishingDerivUpTo` for all `m ≥ 1`, failing `IsNondegenerateAtInfinity`, and
   having infinite thickened level-set measure at `λ = 0` for all `m ≥ 1` and `δ > 0`.
4. The cubic shear flow `cubicShearProfile` (`v(y) = y³` on `ℝ`), witnessing exact critical order
   `m = 3` at `0` together with an unbounded derivative whose `EReal` `liminf` at infinity is `⊤`.

## Main declarations

* `Papers.arxiv_2510_13097.exists_measure_thickenedLevelSet_unbounded_le`
* `Papers.arxiv_2510_13097.exists_measure_thickenedLevelSet_factor_le`
* `Papers.arxiv_2510_13097.taylorCouetteProfile`, `taylorCouetteDomain`
* `Papers.arxiv_2510_13097.hasNonvanishingDerivUpTo_taylorCouetteProfile`
* `Papers.arxiv_2510_13097.not_isNondegenerateAtInfinity_taylorCouetteProfile`
* `Papers.arxiv_2510_13097.volume_thickenedLevelSet_taylorCouetteProfile_zero_eq_top`
* `Papers.arxiv_2510_13097.cubicShearProfile`
* `Papers.arxiv_2510_13097.hasNonvanishingDerivUpTo_cubicShearProfile`
* `Papers.arxiv_2510_13097.not_hasNonvanishingDerivUpTo_two_cubicShearProfile`
* `Papers.arxiv_2510_13097.isNondegenerateAtInfinity_cubicShearProfile`
* `Papers.arxiv_2510_13097.liminf_abs_derivWithin_cubicShearProfile_eq_top`
* `Papers.arxiv_2510_13097.not_bddAbove_range_abs_deriv_cubicShearProfile`
* `Papers.arxiv_2510_13097.exists_measure_thickenedLevelSet_cubicShearProfile_le`

## Source correspondence

* `arXiv:2510.13097v1`, Section 3, Proposition 3.1: `exists_measure_thickenedLevelSet_unbounded_le`.
* `arXiv:2510.13097v1`, Section 4 (`\label{thm:higher-d}` factor preparation):
  `exists_measure_thickenedLevelSet_factor_le`.
* `arXiv:2510.13097v1`, Section 1 (`lines 331`, `610–615`, eq. `(1.19)` at line `612`):
  `taylorCouetteProfile`, `taylorCouetteDomain`, `hasNonvanishingDerivUpTo_taylorCouetteProfile`,
  `not_isNondegenerateAtInfinity_taylorCouetteProfile`,
  `volume_thickenedLevelSet_taylorCouetteProfile_zero_eq_top`, and `cubicShearProfile` witnesses.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_13097

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Exterior ray increment and thickening measure helpers -/

private lemma exterior_ray_increment_le {Ω : Opens ℝ} {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v (closure (Ω : Set ℝ))) {s : Set ℝ}
    (hs_ord : ∀ x₁ ∈ s, ∀ x₂ ∈ s, Set.Icc x₁ x₂ ⊆ s) (hs_cl : s ⊆ closure (Ω : Set ℝ))
    (hs_int : ∀ x₁ ∈ s, ∀ x₂ ∈ s, x₁ < x₂ → Set.Ioo x₁ x₂ ⊆ (Ω : Set ℝ))
    {c : ℝ} (hderiv : ∀ y ∈ s, c ≤ |derivWithin v (closure (Ω : Set ℝ)) y|) :
    ∀ x₁ ∈ s, ∀ x₂ ∈ s, x₁ ≤ x₂ → c * (x₂ - x₁) ≤ |v x₂ - v x₁| := by
  have hdiff_cl : DifferentiableOn ℝ v (closure (Ω : Set ℝ)) := hv.differentiableOn one_ne_zero
  intro x₁ hx₁ x₂ hx₂ hx
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp
  · have hIcc_s : Set.Icc x₁ x₂ ⊆ s := hs_ord x₁ hx₁ x₂ hx₂
    have hcont : ContinuousOn v (Set.Icc x₁ x₂) := hv.continuousOn.mono (hIcc_s.trans hs_cl)
    have hnhds : ∀ z ∈ Set.Ioo x₁ x₂, closure (Ω : Set ℝ) ∈ 𝓝 z := fun z hz ↦
      Filter.mem_of_superset (Ω.isOpen.mem_nhds (hs_int x₁ hx₁ x₂ hx₂ hlt hz)) subset_closure
    have hdiff_Ioo : DifferentiableOn ℝ v (Set.Ioo x₁ x₂) := fun z hz ↦
      ((hdiff_cl z (hs_cl (hIcc_s ⟨hz.1.le, hz.2.le⟩))).differentiableAt
        (hnhds z hz)).differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope v hlt hcont hdiff_Ioo
    have hpos : 0 < x₂ - x₁ := sub_pos.mpr hlt
    have hv_diff : v x₂ - v x₁ = deriv v ξ * (x₂ - x₁) := by
      rw [hslope, div_mul_cancel₀ _ hpos.ne']
    have hc_le : c ≤ |deriv v ξ| := by
      rw [← derivWithin_of_mem_nhds (hnhds ξ hξ)]; exact hderiv ξ (hIcc_s ⟨hξ.1.le, hξ.2.le⟩)
    calc c * (x₂ - x₁)
        ≤ |deriv v ξ| * (x₂ - x₁) := mul_le_mul_of_nonneg_right hc_le hpos.le
      _ = |v x₂ - v x₁| := by rw [hv_diff, abs_mul, abs_of_pos hpos]

private lemma volume_thickening_of_increment_le {m : ℕ} (hm : 1 ≤ m) {v : ℝ → ℝ}
    {c lam δ : ℝ} (hc : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {F : Set ℝ}
    (hsub : ∀ x ∈ F, |v x - lam| < δ ^ m)
    (hinc : ∀ x₁ ∈ F, ∀ x₂ ∈ F, x₁ ≤ x₂ → c * (x₂ - x₁) ≤ |v x₂ - v x₁|) :
    volume (Metric.thickening δ F) ≤ ENNReal.ofReal ((2 + 2 / c) * δ) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hδm : δ ^ m ≤ δ := pow_le_of_le_one hδ0.le hδ1 (by omega)
    have hdiff : ∀ x ∈ F, ∀ y ∈ F, x - y ≤ (2 / c) * δ := fun x hx y hy ↦ by
      rcases le_or_gt y x with hyx | hxy
      · have hvx := abs_lt.mp (hsub x hx); have hvy := abs_lt.mp (hsub y hy)
        have h1 : c * (x - y) ≤ 2 * δ :=
          (hinc y hy x hx hyx).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
        exact ((le_div_iff₀ hc).mpr (by linarith) : x - y ≤ (2 * δ) / c).trans_eq (by ring)
      · exact (sub_neg.mpr hxy).le.trans (by positivity)
    have ⟨a₀, ha₀⟩ := hne
    have hbddA : BddAbove F := ⟨a₀ + (2 / c) * δ, fun x hx ↦ by linarith [hdiff x hx a₀ ha₀]⟩
    have hbddB : BddBelow F := ⟨a₀ - (2 / c) * δ, fun y hy ↦ by linarith [hdiff a₀ ha₀ y hy]⟩
    have hle_inf : ∀ x ∈ F, x - (2 / c) * δ ≤ sInf F := fun x hx ↦
      le_csInf hne fun y hy ↦ by linarith [hdiff x hx y hy]
    have hsup_le : sSup F ≤ sInf F + (2 / c) * δ :=
      csSup_le hne fun x hx ↦ by linarith [hle_inf x hx]
    have hthick_sub : Metric.thickening δ F ⊆ Set.Ioo (sInf F - δ) (sSup F + δ) := fun z hz ↦ by
      obtain ⟨w, hw, hzw⟩ := Metric.mem_thickening_iff.mp hz; rw [Real.dist_eq, abs_lt] at hzw
      exact ⟨by linarith [csInf_le hbddB hw], by linarith [le_csSup hbddA hw]⟩
    calc volume (Metric.thickening δ F)
        ≤ volume (Set.Ioo (sInf F - δ) (sSup F + δ)) := measure_mono hthick_sub
      _ = ENNReal.ofReal ((sSup F - sInf F) + 2 * δ) := by
          rw [Real.volume_Ioo, show sSup F + δ - (sInf F - δ) = (sSup F - sInf F) + 2 * δ by ring]
      _ ≤ ENNReal.ofReal ((2 + 2 / c) * δ) := ENNReal.ofReal_le_ofReal (by linarith)

private lemma volume_thickening_upper_ray_le {m : ℕ} (hm : 1 ≤ m) {Ω : Opens ℝ} {v : ℝ → ℝ}
    (hv1 : ContDiffOn ℝ 1 v (closure (Ω : Set ℝ))) {c R Δ lam δ : ℝ} (hc : 0 < c)
    (hR : ∀ y ∈ closure (Ω : Set ℝ), R ≤ |y| → c ≤ |derivWithin v (closure (Ω : Set ℝ)) y|)
    (hRΔ : R ≤ Δ) (hIoi : Set.Ioi Δ ⊆ (Ω : Set ℝ)) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {F : Set ℝ} (hF_ray : F ⊆ Set.Ici Δ) (hF_sub : ∀ x ∈ F, |v x - lam| < δ ^ m) :
    volume (Metric.thickening δ F) ≤ ENNReal.ofReal ((2 + 2 / c) * δ) := by
  have hs_cl : Set.Ici Δ ⊆ closure (Ω : Set ℝ) := closure_Ioi (a := Δ) ▸ closure_mono hIoi
  have hinc := exterior_ray_increment_le (s := Set.Ici Δ) hv1
    (fun _ hx₁ _ _ _ hz ↦ hx₁.trans hz.1) hs_cl
    (fun _ hx₁ _ _ _ _ hz ↦ hIoi (lt_of_le_of_lt hx₁ hz.1))
    (fun y hy ↦ hR y (hs_cl hy) (hRΔ.trans (hy.trans (le_abs_self y))))
  exact volume_thickening_of_increment_le hm hc hδ0 hδ1 hF_sub
    fun x₁ hx₁ x₂ hx₂ hle ↦ hinc x₁ (hF_ray hx₁) x₂ (hF_ray hx₂) hle

private lemma volume_thickening_lower_ray_le {m : ℕ} (hm : 1 ≤ m) {Ω : Opens ℝ} {v : ℝ → ℝ}
    (hv1 : ContDiffOn ℝ 1 v (closure (Ω : Set ℝ))) {c R Δ lam δ : ℝ} (hc : 0 < c)
    (hR : ∀ y ∈ closure (Ω : Set ℝ), R ≤ |y| → c ≤ |derivWithin v (closure (Ω : Set ℝ)) y|)
    (hRΔ : R ≤ Δ) (hΔ0 : 0 < Δ) (hIio : Set.Iio (-Δ) ⊆ (Ω : Set ℝ)) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {F : Set ℝ} (hF_ray : F ⊆ Set.Iic (-Δ)) (hF_sub : ∀ x ∈ F, |v x - lam| < δ ^ m) :
    volume (Metric.thickening δ F) ≤ ENNReal.ofReal ((2 + 2 / c) * δ) := by
  have hs_cl : Set.Iic (-Δ) ⊆ closure (Ω : Set ℝ) := closure_Iio (a := -Δ) ▸ closure_mono hIio
  have hinc := exterior_ray_increment_le (s := Set.Iic (-Δ)) hv1
    (fun _ _ _ hx₂ _ hz ↦ hz.2.trans hx₂) hs_cl
    (fun _ _ _ hx₂ _ _ hz ↦ hIio (lt_of_lt_of_le hz.2 hx₂))
    (fun y hy ↦ hR y (hs_cl hy) (by
      have hy' : y ≤ -Δ := hy
      rw [abs_of_neg (by linarith)]
      linarith))
  exact volume_thickening_of_increment_le hm hc hδ0 hδ1 hF_sub
    fun x₁ hx₁ x₂ hx₂ hle ↦ hinc x₁ (hF_ray hx₁) x₂ (hF_ray hx₂) hle

private lemma inter_thickening_subset_thickenedLevelSet {X K F : Set ℝ} {v : ℝ → ℝ}
    {m : ℕ} {lam δ : ℝ} (hFK : F ⊆ K) (hF_sub : ∀ w ∈ F, |v w - lam| < δ ^ m)
    (hXK : X ∩ Metric.thickening δ F ⊆ K) :
    X ∩ Metric.thickening δ F ⊆ thickenedLevelSet K v m lam δ := by
  rw [thickenedLevelSet_eq_inter_thickening]
  refine fun y hy ↦ ⟨hXK hy, ?_⟩
  obtain ⟨w, hw, hyw⟩ := Metric.mem_thickening_iff.mp hy.2
  exact Metric.mem_thickening_iff.mpr ⟨w, mem_sublevelSet_iff.mpr ⟨hFK hw, hF_sub w hw⟩, hyw⟩

/-! ### Uniform thickened level-set measure bounds on unbounded and admissible 1D domains -/

/-- Uniform-in-`λ` `O(δ)` Lebesgue measure estimate for
`thickenedLevelSet (Ω : Set ℝ) v m lam δ` on any unbounded one-dimensional cross-section `Ω`
(`ℝ`, `(-∞, L₁)`, or `(L₂, ∞)`) when `v` satisfies `HasNonvanishingDerivUpTo` on `closure Ω`
and `IsNondegenerateAtInfinity` on `Ω`. -/
theorem exists_measure_thickenedLevelSet_unbounded_le {m : ℕ} {Ω : Opens ℝ}
    (hΩ : IsUnboundedCrossSection1D Ω) {v : ℝ → ℝ}
    (hv : HasNonvanishingDerivUpTo m v (closure (Ω : Set ℝ)))
    (hinf : IsNondegenerateAtInfinity v Ω) :
    ∃ C δ₀ : ℝ, 0 < C ∧ δ₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ δ ∈ Set.Ioc 0 δ₀, ∀ lam : ℝ,
        volume (thickenedLevelSet (Ω : Set ℝ) v m lam δ) ≤ ENNReal.ofReal (C * δ) := by
  obtain ⟨c, hc, R, hR_pos, hR⟩ := (isNondegenerateAtInfinity_iff_eventually_ge hΩ).mp hinf
  have hm1 : 1 ≤ m := (hasNonvanishingDerivUpTo_iff _ _ _ |>.mp hv).1
  have hv1 : ContDiffOn ℝ 1 v (closure (Ω : Set ℝ)) :=
    (hasNonvanishingDerivUpTo_iff _ _ _ |>.mp hv).2.1.of_le (by exact_mod_cast hm1)
  have huniq_cl : UniqueDiffOn ℝ (closure (Ω : Set ℝ)) := hΩ.uniqueDiffOn_closure
  rcases (isUnboundedCrossSection1D_iff Ω).mp hΩ with rfl | ⟨L₁, rfl⟩ | ⟨L₂, rfl⟩
  · -- Case 1: Ω = ⊤ (`ℝ`)
    let Δ : ℝ := max R 1; have hΔ_pos : 0 < Δ := lt_of_lt_of_le hR_pos (le_max_left _ _)
    have hL3 : -3 * Δ < 3 * Δ := by linarith
    have hv_K : HasNonvanishingDerivUpTo m v (Set.Icc (-3 * Δ) (3 * Δ)) :=
      hv.mono (by simp) (uniqueDiffOn_Icc hL3) huniq_cl
    obtain ⟨C₀', δ₁, hC₀', hδ₁, hK_bound⟩ := exists_measure_thickenedLevelSet_Icc_le hL3 hv_K
    refine ⟨C₀' + 2 * (2 + 2 / c), min δ₁ Δ, by positivity,
      ⟨lt_min hδ₁.1 hΔ_pos, (min_le_left _ _).trans_lt hδ₁.2⟩, fun δ hδ lam ↦ ?_⟩
    have hδ_le₁ : δ ≤ δ₁ := hδ.2.trans (min_le_left _ _)
    have hδ_le_Δ : δ ≤ Δ := hδ.2.trans (min_le_right _ _)
    have hδ1 : δ ≤ 1 := hδ_le₁.trans hδ₁.2.le
    let E := sublevelSet ((⊤ : Opens ℝ) : Set ℝ) v m lam δ
    let F₁ := E ∩ Set.Iic (-2 * Δ); let F₂ := E ∩ Set.Icc (-2 * Δ) (2 * Δ)
    let F₃ := E ∩ Set.Ici (2 * Δ)
    have hcov : thickenedLevelSet ((⊤ : Opens ℝ) : Set ℝ) v m lam δ ⊆
        Metric.thickening δ F₁ ∪
          ((Set.univ ∩ Metric.thickening δ F₂) ∪ Metric.thickening δ F₃) := by
      rw [thickenedLevelSet_eq_inter_thickening]; intro y ⟨_, hyE⟩
      obtain ⟨w, hwE, hyw⟩ := Metric.mem_thickening_iff.mp hyE
      rcases le_or_gt w (-2 * Δ) with hw1 | hw2
      · exact Or.inl (Metric.mem_thickening_iff.mpr ⟨w, ⟨hwE, hw1⟩, hyw⟩)
      · rcases le_or_gt w (2 * Δ) with hw3 | hw4
        · exact Or.inr (Or.inl ⟨trivial,
            Metric.mem_thickening_iff.mpr ⟨w, ⟨hwE, hw2.le, hw3⟩, hyw⟩⟩)
        · exact Or.inr (Or.inr (Metric.mem_thickening_iff.mpr ⟨w, ⟨hwE, hw4.le⟩, hyw⟩))
    have hG₁ : volume (Metric.thickening δ F₁) ≤ ENNReal.ofReal ((2 + 2 / c) * δ) :=
      volume_thickening_lower_ray_le hm1 hv1 hc hR (le_max_left _ _) hΔ_pos (by simp) hδ.1 hδ1
        (fun w hw ↦ hw.2.trans (by linarith)) (fun w hw ↦ (mem_sublevelSet_iff.mp hw.1).2)
    have hG₃ : volume (Metric.thickening δ F₃) ≤ ENNReal.ofReal ((2 + 2 / c) * δ) :=
      volume_thickening_upper_ray_le hm1 hv1 hc hR (le_max_left _ _) (by simp) hδ.1 hδ1
        (fun w hw ↦ (by linarith : Δ ≤ 2 * Δ).trans hw.2)
        (fun w hw ↦ (mem_sublevelSet_iff.mp hw.1).2)
    have hG₂_sub : Set.univ ∩ Metric.thickening δ F₂ ⊆
        thickenedLevelSet (Set.Icc (-3 * Δ) (3 * Δ)) v m lam δ :=
      inter_thickening_subset_thickenedLevelSet
        (fun w hw ↦ ⟨(by linarith : -3 * Δ ≤ -2 * Δ).trans hw.2.1, hw.2.2.trans (by linarith)⟩)
        (fun w hw ↦ (mem_sublevelSet_iff.mp hw.1).2) fun y ⟨_, hy⟩ ↦ by
          obtain ⟨w, hw, hyw⟩ := Metric.mem_thickening_iff.mp hy; rw [Real.dist_eq, abs_lt] at hyw
          exact ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
    have hG₂ : volume (Set.univ ∩ Metric.thickening δ F₂) ≤ ENNReal.ofReal (C₀' * δ) :=
      (measure_mono hG₂_sub).trans (hK_bound δ ⟨hδ.1, hδ_le₁⟩ lam)
    have hray_nn : 0 ≤ (2 + 2 / c) * δ := mul_nonneg (by positivity) hδ.1.le
    have hmid_nn : 0 ≤ C₀' * δ := mul_nonneg hC₀'.le hδ.1.le
    calc volume (thickenedLevelSet ((⊤ : Opens ℝ) : Set ℝ) v m lam δ)
        ≤ volume (Metric.thickening δ F₁) +
            (volume (Set.univ ∩ Metric.thickening δ F₂) + volume (Metric.thickening δ F₃)) :=
          (measure_mono hcov).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_union_le _ _)))
      _ ≤ ENNReal.ofReal ((2 + 2 / c) * δ) +
            (ENNReal.ofReal (C₀' * δ) + ENNReal.ofReal ((2 + 2 / c) * δ)) :=
          add_le_add hG₁ (add_le_add hG₂ hG₃)
      _ = ENNReal.ofReal ((C₀' + 2 * (2 + 2 / c)) * δ) := by
          rw [← ENNReal.ofReal_add hmid_nn hray_nn,
            ← ENNReal.ofReal_add hray_nn (add_nonneg hmid_nn hray_nn)]; ring_nf
  · -- Case 2: Ω = (-∞, L₁)
    let Δ : ℝ := max R (|L₁| + 1); have hΔ_pos : 0 < Δ := lt_of_lt_of_le hR_pos (le_max_left _ _)
    have hΔ_L₁ : -Δ < L₁ := by linarith [le_max_right R (|L₁| + 1), neg_abs_le L₁]
    have hL3 : -3 * Δ < L₁ := by linarith
    have hsub_K : Set.Icc (-3 * Δ) L₁ ⊆ closure (Set.Iio L₁) := by
      rw [closure_Iio]; exact fun _ hz ↦ hz.2
    obtain ⟨C₀', δ₁, hC₀', hδ₁, hK_bound⟩ := exists_measure_thickenedLevelSet_Icc_le hL3
      (hv.mono hsub_K (uniqueDiffOn_Icc hL3) huniq_cl)
    refine ⟨C₀' + (2 + 2 / c), min δ₁ Δ, by positivity,
      ⟨lt_min hδ₁.1 hΔ_pos, (min_le_left _ _).trans_lt hδ₁.2⟩, fun δ hδ lam ↦ ?_⟩
    have hδ_le₁ : δ ≤ δ₁ := hδ.2.trans (min_le_left _ _)
    have hδ_le_Δ : δ ≤ Δ := hδ.2.trans (min_le_right _ _)
    have hδ1 : δ ≤ 1 := hδ_le₁.trans hδ₁.2.le
    let E := sublevelSet (Set.Iio L₁) v m lam δ
    let F₁ := E ∩ Set.Iic (-2 * Δ); let F₂ := E ∩ Set.Icc (-2 * Δ) L₁
    have hcov : thickenedLevelSet (Set.Iio L₁) v m lam δ ⊆
        Metric.thickening δ F₁ ∪ (Set.Iio L₁ ∩ Metric.thickening δ F₂) := by
      rw [thickenedLevelSet_eq_inter_thickening]; intro y ⟨hyL, hyE⟩
      obtain ⟨w, hwE, hyw⟩ := Metric.mem_thickening_iff.mp hyE
      rcases le_total w (-2 * Δ) with hw1 | hw2
      · exact Or.inl (Metric.mem_thickening_iff.mpr ⟨w, ⟨hwE, hw1⟩, hyw⟩)
      · exact Or.inr ⟨hyL, Metric.mem_thickening_iff.mpr
          ⟨w, ⟨hwE, hw2, (mem_sublevelSet_iff.mp hwE).1.le⟩, hyw⟩⟩
    have hG₁ : volume (Metric.thickening δ F₁) ≤ ENNReal.ofReal ((2 + 2 / c) * δ) :=
      volume_thickening_lower_ray_le hm1 hv1 hc hR (le_max_left _ _) hΔ_pos
        (fun z hz ↦ lt_trans hz hΔ_L₁) hδ.1 hδ1
        (fun w hw ↦ hw.2.trans (by linarith)) (fun w hw ↦ (mem_sublevelSet_iff.mp hw.1).2)
    have hG₂_sub : Set.Iio L₁ ∩ Metric.thickening δ F₂ ⊆
        thickenedLevelSet (Set.Icc (-3 * Δ) L₁) v m lam δ :=
      inter_thickening_subset_thickenedLevelSet
        (fun w hw ↦ ⟨(by linarith : -3 * Δ ≤ -2 * Δ).trans hw.2.1, hw.2.2⟩)
        (fun w hw ↦ (mem_sublevelSet_iff.mp hw.1).2) fun y ⟨hyL, hy⟩ ↦ by
          obtain ⟨w, hw, hyw⟩ := Metric.mem_thickening_iff.mp hy; rw [Real.dist_eq, abs_lt] at hyw
          exact ⟨by linarith [hw.2.1], hyL.le⟩
    have hG₂ : volume (Set.Iio L₁ ∩ Metric.thickening δ F₂) ≤ ENNReal.ofReal (C₀' * δ) :=
      (measure_mono hG₂_sub).trans (hK_bound δ ⟨hδ.1, hδ_le₁⟩ lam)
    calc volume (thickenedLevelSet (Set.Iio L₁) v m lam δ)
        ≤ volume (Metric.thickening δ F₁) + volume (Set.Iio L₁ ∩ Metric.thickening δ F₂) :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal ((2 + 2 / c) * δ) + ENNReal.ofReal (C₀' * δ) := add_le_add hG₁ hG₂
      _ = ENNReal.ofReal ((C₀' + (2 + 2 / c)) * δ) := by
          rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hδ.1.le)
            (mul_nonneg hC₀'.le hδ.1.le)]; ring_nf
  · -- Case 3: Ω = (L₂, ∞)
    let Δ : ℝ := max R (|L₂| + 1); have hΔ_pos : 0 < Δ := lt_of_lt_of_le hR_pos (le_max_left _ _)
    have hL₂_Δ : L₂ < Δ := by linarith [le_max_right R (|L₂| + 1), le_abs_self L₂]
    have hL3 : L₂ < 3 * Δ := by linarith
    have hsub_K : Set.Icc L₂ (3 * Δ) ⊆ closure (Set.Ioi L₂) := by
      rw [closure_Ioi]; exact fun _ hz ↦ hz.1
    obtain ⟨C₀', δ₁, hC₀', hδ₁, hK_bound⟩ := exists_measure_thickenedLevelSet_Icc_le hL3
      (hv.mono hsub_K (uniqueDiffOn_Icc hL3) huniq_cl)
    refine ⟨C₀' + (2 + 2 / c), min δ₁ Δ, by positivity,
      ⟨lt_min hδ₁.1 hΔ_pos, (min_le_left _ _).trans_lt hδ₁.2⟩, fun δ hδ lam ↦ ?_⟩
    have hδ_le₁ : δ ≤ δ₁ := hδ.2.trans (min_le_left _ _)
    have hδ_le_Δ : δ ≤ Δ := hδ.2.trans (min_le_right _ _)
    have hδ1 : δ ≤ 1 := hδ_le₁.trans hδ₁.2.le
    let E := sublevelSet (Set.Ioi L₂) v m lam δ
    let F₁ := E ∩ Set.Icc L₂ (2 * Δ); let F₂ := E ∩ Set.Ici (2 * Δ)
    have hcov : thickenedLevelSet (Set.Ioi L₂) v m lam δ ⊆
        (Set.Ioi L₂ ∩ Metric.thickening δ F₁) ∪ Metric.thickening δ F₂ := by
      rw [thickenedLevelSet_eq_inter_thickening]; intro y ⟨hyL, hyE⟩
      obtain ⟨w, hwE, hyw⟩ := Metric.mem_thickening_iff.mp hyE
      rcases le_total w (2 * Δ) with hw1 | hw2
      · exact Or.inl ⟨hyL, Metric.mem_thickening_iff.mpr
          ⟨w, ⟨hwE, (mem_sublevelSet_iff.mp hwE).1.le, hw1⟩, hyw⟩⟩
      · exact Or.inr (Metric.mem_thickening_iff.mpr ⟨w, ⟨hwE, hw2⟩, hyw⟩)
    have hG₁_sub : Set.Ioi L₂ ∩ Metric.thickening δ F₁ ⊆
        thickenedLevelSet (Set.Icc L₂ (3 * Δ)) v m lam δ :=
      inter_thickening_subset_thickenedLevelSet
        (fun w hw ↦ ⟨hw.2.1, hw.2.2.trans (by linarith)⟩)
        (fun w hw ↦ (mem_sublevelSet_iff.mp hw.1).2) fun y ⟨hyL, hy⟩ ↦ by
          obtain ⟨w, hw, hyw⟩ := Metric.mem_thickening_iff.mp hy; rw [Real.dist_eq, abs_lt] at hyw
          exact ⟨hyL.le, by linarith [hw.2.2]⟩
    have hG₁ : volume (Set.Ioi L₂ ∩ Metric.thickening δ F₁) ≤ ENNReal.ofReal (C₀' * δ) :=
      (measure_mono hG₁_sub).trans (hK_bound δ ⟨hδ.1, hδ_le₁⟩ lam)
    have hG₂ : volume (Metric.thickening δ F₂) ≤ ENNReal.ofReal ((2 + 2 / c) * δ) :=
      volume_thickening_upper_ray_le hm1 hv1 hc hR (le_max_left _ _)
        (fun z hz ↦ lt_trans hL₂_Δ hz) hδ.1 hδ1
        (fun w hw ↦ (by linarith : Δ ≤ 2 * Δ).trans hw.2)
        (fun w hw ↦ (mem_sublevelSet_iff.mp hw.1).2)
    calc volume (thickenedLevelSet (Set.Ioi L₂) v m lam δ)
        ≤ volume (Set.Ioi L₂ ∩ Metric.thickening δ F₁) + volume (Metric.thickening δ F₂) :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (C₀' * δ) + ENNReal.ofReal ((2 + 2 / c) * δ) := add_le_add hG₁ hG₂
      _ = ENNReal.ofReal ((C₀' + (2 + 2 / c)) * δ) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hC₀'.le hδ.1.le)
            (mul_nonneg (by positivity) hδ.1.le)]; ring_nf

/-- Unified uniform-in-`λ` `O(δ)` Lebesgue measure estimate for
`thickenedLevelSet (Ω : Set ℝ) v m lam δ` on any admissible one-dimensional product factor
`IsCrossSectionFactor1D Ω` (`ℝ`, `(-∞, L₁)`, `(L₂, ∞)`, or `(L₃, L₄)` with `L₃ < L₄`). -/
theorem exists_measure_thickenedLevelSet_factor_le {m : ℕ} {Ω : Opens ℝ}
    (hΩ : IsCrossSectionFactor1D Ω) {v : ℝ → ℝ}
    (hv : HasNonvanishingDerivUpTo m v (closure (Ω : Set ℝ)))
    (hinf : IsUnboundedCrossSection1D Ω → IsNondegenerateAtInfinity v Ω) :
    ∃ C δ₀ : ℝ, 0 < C ∧ δ₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ δ ∈ Set.Ioc 0 δ₀, ∀ lam : ℝ,
        volume (thickenedLevelSet (Ω : Set ℝ) v m lam δ) ≤ ENNReal.ofReal (C * δ) := by
  rcases (isCrossSectionFactor1D_iff Ω).mp hΩ with hunb | ⟨L₃, L₄, hL, rfl⟩
  · exact exists_measure_thickenedLevelSet_unbounded_le hunb hv (hinf hunb)
  · exact exists_measure_thickenedLevelSet_Ioo_le hL hv

/-! ### Exterior Taylor–Couette flow sharpness witness (`v(y) = 1 / y²` on `(1, ∞)`) -/

/-- Exterior Taylor–Couette velocity profile `v(y) = 1 / y²`. -/
def taylorCouetteProfile (y : ℝ) : ℝ := 1 / y ^ 2

/-- Unapplied definitional unfolding of `taylorCouetteProfile`. -/
theorem taylorCouetteProfile_def : taylorCouetteProfile = fun y : ℝ ↦ 1 / y ^ 2 := by rfl

@[simp] theorem taylorCouetteProfile_apply (y : ℝ) : taylorCouetteProfile y = 1 / y ^ 2 := by rfl

/-- Exterior open half-line domain `(1, ∞)` for the Taylor–Couette flow. -/
def taylorCouetteDomain : Opens ℝ := ⟨Set.Ioi 1, isOpen_Ioi⟩

/-- Definitional unfolding of `taylorCouetteDomain`. -/
theorem taylorCouetteDomain_def : taylorCouetteDomain = ⟨Set.Ioi 1, isOpen_Ioi⟩ := by rfl

@[simp] theorem mem_taylorCouetteDomain_iff {y : ℝ} : y ∈ taylorCouetteDomain ↔ 1 < y := by rfl

/-- Set coercion of `taylorCouetteDomain` to `Set.Ioi 1`. -/
theorem coe_taylorCouetteDomain : (taylorCouetteDomain : Set ℝ) = Set.Ioi 1 := by rfl

/-- The exterior Taylor–Couette domain `(1, ∞)` is an unbounded one-dimensional cross-section. -/
theorem isUnboundedCrossSection1D_taylorCouetteDomain :
    IsUnboundedCrossSection1D taylorCouetteDomain := by
  rw [taylorCouetteDomain_def]; exact IsUnboundedCrossSection1D.ioi 1

private lemma derivWithin_taylorCouetteProfile_Ici {y : ℝ} (hy : y ∈ Set.Ici (1 : ℝ)) :
    derivWithin taylorCouetteProfile (Set.Ici (1 : ℝ)) y = -2 / y ^ 3 := by
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hda : HasDerivAt taylorCouetteProfile (-2 / y ^ 3) y := by
    rw [taylorCouetteProfile_def]
    convert ((hasDerivAt_id' y).pow 2).inv (pow_ne_zero 2 hy_pos.ne') using 1
    · ext x; simp [one_div]
    · dsimp; field_simp [hy_pos.ne']
  exact hda.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 y hy)

/-- On the closed exterior half-line `[1, ∞)`, `taylorCouetteProfile` belongs to `C^m` and its
derivatives up to order `m` never vanish simultaneously for every `m ≥ 1`. -/
theorem hasNonvanishingDerivUpTo_taylorCouetteProfile {m : ℕ} (hm : 1 ≤ m) :
    HasNonvanishingDerivUpTo m taylorCouetteProfile (closure (taylorCouetteDomain : Set ℝ)) := by
  rw [coe_taylorCouetteDomain, closure_Ioi, hasNonvanishingDerivUpTo_iff]
  refine ⟨hm, ?_, fun y hy ↦ ?_⟩
  · rw [taylorCouetteProfile_def]
    exact contDiffOn_const.div (contDiffOn_id.pow 2) fun z hz ↦
      pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one hz).ne'
  · have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy
    have hd1 : 0 < |iteratedDerivWithin 1 taylorCouetteProfile (Set.Ici 1) y| := by
      rw [iteratedDerivWithin_one, derivWithin_taylorCouetteProfile_Ici hy,
        show -2 / y ^ 3 = -(2 / y ^ 3) by ring, abs_neg, abs_of_pos (by positivity)]
      positivity
    exact lt_of_lt_of_le hd1 (Finset.single_le_sum
      (f := fun j ↦ |iteratedDerivWithin j taylorCouetteProfile (Set.Ici 1) y|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩))

/-- The exterior Taylor–Couette profile `v(y) = 1 / y²` fails the non-degeneracy condition at
infinity on `(1, ∞)` since `v'(y) = -2 / y³ → 0` as `y → ∞`. -/
theorem not_isNondegenerateAtInfinity_taylorCouetteProfile :
    ¬ IsNondegenerateAtInfinity taylorCouetteProfile taylorCouetteDomain := by
  intro hinf
  obtain ⟨c, hc, R, _, hR⟩ := (isNondegenerateAtInfinity_iff_eventually_ge
    isUnboundedCrossSection1D_taylorCouetteDomain).mp hinf
  let y : ℝ := max (max R 1) (2 / c + 1)
  have hy1 : 1 ≤ y := (le_max_right R 1).trans (le_max_left _ _)
  have hyR : R ≤ |y| := ((le_max_left R 1).trans (le_max_left _ _)).trans (le_abs_self y)
  have hy_cl : y ∈ closure (taylorCouetteDomain : Set ℝ) := by
    rw [coe_taylorCouetteDomain, closure_Ioi]; exact hy1
  have hge := hR y hy_cl hyR
  rw [coe_taylorCouetteDomain, closure_Ioi, derivWithin_taylorCouetteProfile_Ici hy1,
    show -2 / y ^ 3 = -(2 / y ^ 3) by ring, abs_neg,
    abs_of_pos (by positivity : 0 < 2 / y ^ 3)] at hge
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hle_div : 2 / y ^ 3 ≤ 2 / y :=
    div_le_div_of_nonneg_left zero_le_two hy_pos (le_self_pow₀ hy1 (by decide))
  have hy_le : y ≤ 2 / c := (le_div_iff₀' hc).mpr
    ((le_div_iff₀ hy_pos).mp (hge.trans hle_div))
  linarith [le_max_right (max R 1) (2 / c + 1)]

/-- For the exterior Taylor–Couette flow `v(y) = 1 / y²` on `(1, ∞)`, the `δ`-thickened level set
at `λ = 0` has infinite Lebesgue measure for every order `m ≥ 1` and every width `δ > 0`. -/
theorem volume_thickenedLevelSet_taylorCouetteProfile_zero_eq_top {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hδ : 0 < δ) :
    volume (thickenedLevelSet (taylorCouetteDomain : Set ℝ) taylorCouetteProfile m 0 δ) = ⊤ := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  let Y : ℝ := (1 / δ + 1) ^ m
  have h1Y : 1 < Y := one_lt_pow₀ (lt_add_of_pos_left 1 (one_div_pos.mpr hδ)) hm0
  have hpowY : 1 / δ ^ m < Y :=
    one_div_pow δ m ▸ pow_lt_pow_left₀ (lt_add_one (1 / δ)) (by positivity) hm0
  have hsub : Set.Ioi Y ⊆
      thickenedLevelSet (taylorCouetteDomain : Set ℝ) taylorCouetteProfile m 0 δ := by
    refine fun y hy ↦ sublevelSet_subset_thickenedLevelSet hδ ?_
    have hy1 : 1 < y := h1Y.trans hy; have hy_sq : y < y ^ 2 := by nlinarith
    have hlt_prod : 1 < y ^ 2 * δ ^ m :=
      (div_lt_iff₀ (pow_pos hδ m)).mp (hpowY.trans (hy.trans hy_sq))
    have hval : 1 / y ^ 2 < δ ^ m := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    refine mem_sublevelSet_iff.mpr ⟨by rw [coe_taylorCouetteDomain]; exact hy1, ?_⟩
    rw [taylorCouetteProfile_apply, sub_zero, abs_of_pos (by positivity)]
    exact hval
  exact eq_top_iff.mpr (by rw [← Real.volume_Ioi (a := Y)]; exact measure_mono hsub)

/-! ### Cubic shear flow witness (`v(y) = y³` on `ℝ`, critical order `m = 3`) -/

/-- Cubic shear velocity profile `v(y) = y³` on `ℝ`, exhibiting a degenerate critical point of
exact order `m = 3` at the origin together with an unbounded derivative as `|y| → ∞`. -/
def cubicShearProfile (y : ℝ) : ℝ := y ^ 3

/-- Unapplied definitional unfolding of `cubicShearProfile`. -/
theorem cubicShearProfile_def : cubicShearProfile = fun y : ℝ ↦ y ^ 3 := by rfl

@[simp] theorem cubicShearProfile_apply (y : ℝ) : cubicShearProfile y = y ^ 3 := by rfl

private lemma deriv_cubicShearProfile : deriv cubicShearProfile = fun y : ℝ ↦ 3 * y ^ 2 := by
  ext y; rw [cubicShearProfile_def]
  exact ((hasDerivAt_id' y).pow 3).deriv.trans (by ring)

private lemma iteratedDeriv_two_cubicShearProfile :
    iteratedDeriv 2 cubicShearProfile = fun y : ℝ ↦ 6 * y := by
  ext y
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, deriv_cubicShearProfile]
  exact (((hasDerivAt_id' y).pow 2).const_mul 3).deriv.trans (by ring)

private lemma iteratedDeriv_three_cubicShearProfile :
    iteratedDeriv 3 cubicShearProfile = fun _ : ℝ ↦ 6 := by
  ext y; rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_two_cubicShearProfile]
  exact ((hasDerivAt_id' y).const_mul 6).deriv.trans (by ring)

/-- The cubic shear profile `v(y) = y³` satisfies `HasNonvanishingDerivUpTo` of order `m = 3` on
`closure ℝ = ℝ`. -/
theorem hasNonvanishingDerivUpTo_cubicShearProfile :
    HasNonvanishingDerivUpTo 3 cubicShearProfile (closure ((⊤ : Opens ℝ) : Set ℝ)) := by
  rw [Opens.coe_top, closure_univ, hasNonvanishingDerivUpTo_iff]
  refine ⟨by decide, ?_, fun y _ ↦ ?_⟩
  · rw [cubicShearProfile_def]; exact (contDiff_id.pow 3).contDiffOn
  · have hd3 : (0 : ℝ) < |iteratedDerivWithin 3 cubicShearProfile Set.univ y| := by
      rw [iteratedDerivWithin_univ, iteratedDeriv_three_cubicShearProfile]; norm_num
    exact lt_of_lt_of_le hd3 (Finset.single_le_sum
      (f := fun j ↦ |iteratedDerivWithin j cubicShearProfile Set.univ y|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩))

/-- Sharpness of order `m = 3` for `cubicShearProfile`: both `v'(0) = 0` and `v''(0) = 0`, so
`HasNonvanishingDerivUpTo 2` fails on `closure ℝ`. -/
theorem not_hasNonvanishingDerivUpTo_two_cubicShearProfile :
    ¬ HasNonvanishingDerivUpTo 2 cubicShearProfile (closure ((⊤ : Opens ℝ) : Set ℝ)) := by
  rw [Opens.coe_top, closure_univ, hasNonvanishingDerivUpTo_iff]
  rintro ⟨_, _, hpos⟩; have h0 := hpos 0 trivial
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide), iteratedDerivWithin_univ, iteratedDerivWithin_univ,
    iteratedDeriv_one, deriv_cubicShearProfile, iteratedDeriv_two_cubicShearProfile] at h0
  norm_num at h0

/-- The `EReal` `liminf` at infinity of `|v'(y)|` for `cubicShearProfile` equals `⊤`. -/
theorem liminf_abs_derivWithin_cubicShearProfile_eq_top :
    Filter.liminf
      (fun y : ℝ ↦ ((|derivWithin cubicShearProfile (closure ((⊤ : Opens ℝ) : Set ℝ)) y| : ℝ) :
        EReal))
      (Filter.cocompact ℝ ⊓ Filter.principal (closure ((⊤ : Opens ℝ) : Set ℝ))) = ⊤ := by
  have hl : (Filter.cocompact ℝ ⊓ Filter.principal (closure ((⊤ : Opens ℝ) : Set ℝ))).NeBot :=
    IsUnboundedCrossSection1D.top.cocompact_inf_principal_closure_neBot
  rw [EReal.eq_top_iff_forall_lt]; intro B; let R : ℝ := max (|B| + 1) 1
  have hev : ∀ᶠ y in Filter.cocompact ℝ ⊓ Filter.principal (closure ((⊤ : Opens ℝ) : Set ℝ)),
      ((B + 1 : ℝ) : EReal) ≤
        ((|derivWithin cubicShearProfile (closure ((⊤ : Opens ℝ) : Set ℝ)) y| : ℝ) : EReal) := by
    refine Filter.eventually_inf_principal.mpr
      (Filter.mem_cocompact.mpr ⟨Set.Icc (-R) R, isCompact_Icc, fun y hyK _ ↦ ?_⟩)
    have hRy : R ≤ |y| := by
      by_contra hlt; push Not at hlt; exact hyK (abs_lt.mp hlt |>.imp le_of_lt le_of_lt)
    rw [Opens.coe_top, closure_univ, derivWithin_univ, deriv_cubicShearProfile,
      abs_of_nonneg (by positivity), EReal.coe_le_coe_iff]
    have h1 : 1 ≤ |y| := (le_max_right _ _).trans hRy
    have hB : |B| + 1 ≤ |y| := (le_max_left _ _).trans hRy
    have hsq : |y| ≤ y ^ 2 := by rw [← sq_abs]; nlinarith
    linarith [le_abs_self B]
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_add_one B)) (le_liminf_of_le (h := hev))

/-- The cubic shear profile `v(y) = y³` satisfies `IsNondegenerateAtInfinity` on `ℝ`. -/
theorem isNondegenerateAtInfinity_cubicShearProfile :
    IsNondegenerateAtInfinity cubicShearProfile ⊤ := by
  rw [isNondegenerateAtInfinity_iff]
  exact ⟨1, zero_lt_one, by rw [liminf_abs_derivWithin_cubicShearProfile_eq_top]; exact le_top⟩

/-- The first derivative `|v'(y)| = 3 y²` of `cubicShearProfile` is unbounded above on `ℝ`,
illustrating why `IsNondegenerateAtInfinity` is formulated in `EReal`. -/
theorem not_bddAbove_range_abs_deriv_cubicShearProfile :
    ¬ BddAbove (Set.range fun y : ℝ ↦ |deriv cubicShearProfile y|) := by
  rintro ⟨M, hM⟩; let y : ℝ := max 1 (|M| + 1)
  have hy1 : 1 ≤ y := le_max_left _ _; have hyM : |M| + 1 ≤ y := le_max_right _ _
  have hle : |deriv cubicShearProfile y| ≤ M := hM ⟨y, rfl⟩
  rw [deriv_cubicShearProfile, abs_of_nonneg (by positivity)] at hle
  have hsq : y ≤ y ^ 2 := by nlinarith
  linarith [le_abs_self M]

/-- Concrete instantiation of the unbounded thickened level-set estimate for the cubic shear
profile `v(y) = y³` on `ℝ` (`m = 3`). -/
theorem exists_measure_thickenedLevelSet_cubicShearProfile_le :
    ∃ C δ₀ : ℝ, 0 < C ∧ δ₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ δ ∈ Set.Ioc 0 δ₀, ∀ lam : ℝ,
        volume (thickenedLevelSet (Set.univ : Set ℝ) cubicShearProfile 3 lam δ) ≤
          ENNReal.ofReal (C * δ) :=
  exists_measure_thickenedLevelSet_unbounded_le IsUnboundedCrossSection1D.top
    hasNonvanishingDerivUpTo_cubicShearProfile isNondegenerateAtInfinity_cubicShearProfile

end Papers.arxiv_2510_13097
