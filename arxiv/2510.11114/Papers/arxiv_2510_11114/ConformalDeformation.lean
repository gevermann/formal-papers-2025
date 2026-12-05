module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Alan P Jose, "Rough
   isometry between Gromov hyperbolic spaces and unbounded uniformization", arXiv:2510.11114,
   https://arxiv.org/abs/2510.11114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2510_11114.BusemannAndStarlike
public import Papers.arxiv_2510_11114.CurvesAndUniform

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Busemann Conformal Deformations, Path Integrals, and Path Discretization

This module formalizes Busemann conformal densities, path density integrals, conformal path
metric spaces, and path/ray discretization estimates following Vasudevarao Allu and Alan P Jose,
*Rough isometry between Gromov hyperbolic spaces and unbounded uniformization*:

- **Busemann conformal density (`busemannDensity`, `IsHarnackDensity`)**:
  $\rho_\epsilon(x) = \exp(-\epsilon b_{\xi, o}(x))$ and its global and unit-step Harnack
  inequalities (`busemannDensity_ratio_bounds`, `isHarnackDensity_busemannDensity`).
- **Path density integral (`arclengthParamOf`, `pathIntegral`)**:
  $\int_\gamma \rho \, ds$ via canonical arclength reparametrization, interval-integral formula on
  arclength curves (`pathIntegral_eq_integral_of_isArclengthParam`), and concatenation additivity
  (`pathIntegral_add`).
- **Conformal metric space (`ConformalDeformation`, `conformalDist`)**: conformal path metric
  $d_\epsilon(x, y) = \inf_\gamma \int_\gamma \rho \, ds$, `MetricSpace`, homeomorphism with $X$
  (`ConformalDeformation.homeomorphOfIsLengthSpace`, `homeomorphOfIsGeodesicSpace`), local
  compactness (`ConformalDeformation.locallyCompactSpace`), inner length identity
  (`ConformalDeformation.curveLength_eq_pathIntegral`), and `TauCeti.IsLengthSpace` structure.
- **Discretization estimates**: `pathIntegral_harnack_discretize`, `pathIntegral_harnack_short`,
  `rayIntegral_harnack_discretize`, and `rayIntegral_tsum_harnack_discretize`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_11114

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### Busemann Conformal Density and Harnack Inequalities -/

section BusemannDensity
/-- The conformal density $\rho_\epsilon(x) = \exp(-\epsilon b_{\xi, o}(x))$ associated with a
Busemann function $b_{\xi, o}$ and parameter $\epsilon \in \mathbb{R}$. -/
noncomputable def busemannDensity {X : Type*} [PseudoMetricSpace X] [Metric.IsGromovHyperbolic X]
    (o : X) (ξ : Metric.GromovBoundary o) (ε : ℝ) (x : X) : ℝ := Real.exp (-ε * busemannFn o ξ x)
lemma busemannDensity_def {X : Type*} [PseudoMetricSpace X] [Metric.IsGromovHyperbolic X]
    (o : X) (ξ : Metric.GromovBoundary o) (ε : ℝ) (x : X) :
    busemannDensity o ξ ε x = Real.exp (-ε * busemannFn o ξ x) := rfl
@[simp, grind =] lemma busemannDensity_apply {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] (o : X) (ξ : Metric.GromovBoundary o) (ε : ℝ) (x : X) :
    busemannDensity o ξ ε x = Real.exp (-ε * busemannFn o ξ x) := rfl
lemma busemannDensity_pos {X : Type*} [PseudoMetricSpace X] [Metric.IsGromovHyperbolic X]
    (o : X) (ξ : Metric.GromovBoundary o) (ε : ℝ) (x : X) : 0 < busemannDensity o ξ ε x :=
  Real.exp_pos _
/-- The Busemann conformal density is continuous. -/
theorem busemannDensity_continuous {X : Type*} [PseudoMetricSpace X] [Metric.IsGromovHyperbolic X]
    (o : X) (ξ : Metric.GromovBoundary o) (ε : ℝ) : Continuous (busemannDensity o ξ ε) :=
  Real.continuous_exp.comp (continuous_const.mul (LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_busemannFn_sub_le_dist o ξ x y).continuous)
/-- A positive density $\rho : X \to \mathbb{R}$ satisfies the **unit-step Harnack inequality**
with constant $C \ge 1$ if $0 < \rho(x)$ for all $x$ and
$C^{-1} \rho(y) \le \rho(x) \le C \rho(y)$ whenever $d_X(x, y) \le 1$. -/
def IsHarnackDensity {X : Type*} [PseudoMetricSpace X] (ρ : X → ℝ) (C : ℝ) : Prop :=
  1 ≤ C ∧ (∀ x : X, 0 < ρ x) ∧ ∀ x y : X, dist x y ≤ 1 → C⁻¹ * ρ y ≤ ρ x ∧ ρ x ≤ C * ρ y
lemma isHarnackDensity_def {X : Type*} [PseudoMetricSpace X] (ρ : X → ℝ) (C : ℝ) :
    IsHarnackDensity ρ C = (1 ≤ C ∧ (∀ x : X, 0 < ρ x) ∧
      ∀ x y : X, dist x y ≤ 1 → C⁻¹ * ρ y ≤ ρ x ∧ ρ x ≤ C * ρ y) := rfl
@[simp, grind =] lemma isHarnackDensity_iff {X : Type*} [PseudoMetricSpace X] {ρ : X → ℝ} {C : ℝ} :
    IsHarnackDensity ρ C ↔ 1 ≤ C ∧ (∀ x : X, 0 < ρ x) ∧
      ∀ x y : X, dist x y ≤ 1 → C⁻¹ * ρ y ≤ ρ x ∧ ρ x ≤ C * ρ y := Iff.rfl
/-- Sharp distance-exponential ratio bound for `busemannDensity` derived from exact
$1$-Lipschitzness of $b_{\xi, o}$. -/
theorem busemannDensity_ratio_le_exp_dist {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] (o : X) (ξ : Metric.GromovBoundary o) {ε : ℝ} (hε : 0 ≤ ε)
    (x y : X) :
    Real.exp (-ε * dist x y) * busemannDensity o ξ ε y ≤ busemannDensity o ξ ε x ∧
      busemannDensity o ξ ε x ≤ Real.exp (ε * dist x y) * busemannDensity o ξ ε y := by
  have hb := abs_le.mp (abs_busemannFn_sub_le_dist o ξ x y)
  exact ⟨((Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.mpr (by nlinarith [hb.1, hb.2]))),
    (Real.exp_le_exp.mpr (by nlinarith [hb.1, hb.2])).trans_eq (Real.exp_add _ _)⟩
/-- Global Harnack-type inequality for `busemannDensity` in a $\delta$-hyperbolic space. -/
theorem busemannDensity_ratio_bounds {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] {δ : ℝ} (hδ : Metric.IsDeltaHyperbolic X δ)
    (o : X) (ξ : Metric.GromovBoundary o) {ε : ℝ} (hε : 0 ≤ ε) (x y : X) :
    Real.exp (-10 * ε * δ - ε * dist x y) * busemannDensity o ξ ε y ≤ busemannDensity o ξ ε x ∧
      busemannDensity o ξ ε x ≤ Real.exp (10 * ε * δ + ε * dist x y) * busemannDensity o ξ ε y := by
  obtain ⟨hlo, hhi⟩ := busemannDensity_ratio_le_exp_dist o ξ hε x y
  have hδ_nn : 0 ≤ 10 * ε * δ := by nlinarith [hδ.nonneg]
  have hpos := (busemannDensity_pos o ξ ε y).le
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hpos).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hpos)⟩
/-- Unit-step Harnack inequality for `busemannDensity` with constant
$C = \exp(10 \epsilon \delta + \epsilon)$. -/
theorem isHarnackDensity_busemannDensity {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] {δ : ℝ} (hδ : Metric.IsDeltaHyperbolic X δ)
    (o : X) (ξ : Metric.GromovBoundary o) {ε : ℝ} (hε : 0 ≤ ε) :
    IsHarnackDensity (busemannDensity o ξ ε) (Real.exp (10 * ε * δ + ε)) := by
  have hδ_nn : 0 ≤ 10 * ε * δ := by nlinarith [hδ.nonneg]
  refine ⟨Real.one_le_exp (by linarith), busemannDensity_pos o ξ ε, fun x y hxy ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := busemannDensity_ratio_bounds hδ o ξ hε x y
  rw [← Real.exp_neg]; have hpos := (busemannDensity_pos o ξ ε y).le
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hpos).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hpos)⟩
/-- Sharp unit-step Harnack inequality for `busemannDensity` with constant $C = \exp(\epsilon)$. -/
theorem isHarnackDensity_busemannDensity_exp {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] (o : X) (ξ : Metric.GromovBoundary o) {ε : ℝ} (hε : 0 ≤ ε) :
    IsHarnackDensity (busemannDensity o ξ ε) (Real.exp ε) := by
  refine ⟨Real.one_le_exp hε, busemannDensity_pos o ξ ε, fun x y hxy ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := busemannDensity_ratio_le_exp_dist o ξ hε x y
  rw [← Real.exp_neg]; have hpos := (busemannDensity_pos o ξ ε y).le
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hpos).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hpos)⟩
end BusemannDensity

/-! ### Canonical Arclength Reparametrization and Path Density Integral -/

section PathIntegral

private lemma continuousOn_affine (c d : ℝ) : ContinuousOn (fun t : ℝ ↦ c * t + d) univ :=
  ((continuous_const.mul continuous_id).add continuous_const).continuousOn

private lemma image_affine_Icc {c d a b : ℝ} (hc : 0 ≤ c) (hab : a ≤ b) :
    (fun t : ℝ ↦ c * t + d) '' Icc a b = Icc (c * a + d) (c * b + d) :=
  (image_subset_iff.mpr fun _ ht ↦ mem_Icc.mpr ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).antisymm
    (intermediate_value_Icc hab ((continuousOn_affine c d).mono (subset_univ _)))

private lemma integral_sum_adjacent {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (m : ℕ) (w : ℕ → ℝ) (hw_mono : Monotone w)
    (hw_mem : ∀ j ≤ m, w j ∈ Icc a b) :
    (∑ j ∈ Finset.range m, ∫ t in (w j)..(w (j + 1)), f t) = ∫ t in (w 0)..(w m), f t := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (fun j hj ↦ hw_mem j (Nat.le_succ_of_le hj))]
    have h0k := hw_mono (Nat.zero_le k); have hkk1 := hw_mono (Nat.le_succ k)
    have hab := (hw_mem 0 (Nat.zero_le _)).1.trans (h0k.trans (hw_mem k (Nat.le_succ k)).2)
    refine intervalIntegral.integral_add_adjacent_intervals (hf.mono_set ?_) (hf.mono_set ?_)
    · rw [uIcc_of_le h0k, uIcc_of_le hab]
      exact Icc_subset_Icc (hw_mem 0 (Nat.zero_le _)).1 (hw_mem k (Nat.le_succ k)).2
    · rw [uIcc_of_le hkk1, uIcc_of_le hab]
      exact Icc_subset_Icc (hw_mem k (Nat.le_succ k)).1 (hw_mem (k + 1) le_rfl).2

private noncomputable abbrev arclengthInv {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X)
    (a b u : ℝ) : ℝ := sInf {t ∈ Icc a b | u ≤ curveLength γ a t}

private lemma continuousOn_curveLength_from {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {a b : ℝ} (hcont : ContinuousOn γ (Icc a b)) (hrect : IsRectifiableOn γ a b) :
    ContinuousOn (fun t : ℝ ↦ curveLength γ a t) (Icc a b) := by
  have hbv : BoundedVariationOn γ (Icc a b) := isRectifiableOn_iff.mp hrect
  intro x hx; have hleft : Tendsto (fun y : ℝ ↦ curveLength γ a y) (𝓝[Icc a b ∩ Iio x] x)
      (𝓝 (curveLength γ a x)) := by
    have ht := hbv.tendsto_eVariationOn_Icc_left ((hcont x hx).mono inter_subset_left) hx
    rw [edist_self] at ht; have hdiff := (tendsto_const_nhds (x := curveLength γ a x)).sub
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ht.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [inter_eq_right.mpr (Icc_subset_Icc hy.1.1 hx.2)])))
    simp only [Function.comp_apply, ENNReal.toReal_zero, sub_zero] at hdiff; refine hdiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hadd := curveLength_add hy.1.1 hy.2.le (hrect.mono le_rfl hx.2)
    rw [curveLength_def γ y x] at hadd; linarith
  have hright : Tendsto (fun y : ℝ ↦ curveLength γ a y) (𝓝[Icc a b ∩ Ioi x] x)
      (𝓝 (curveLength γ a x)) := by
    have ht := hbv.tendsto_eVariationOn_Icc_right ((hcont x hx).mono inter_subset_left) hx
    rw [edist_self] at ht; have hsum := (tendsto_const_nhds (x := curveLength γ a x)).add
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ht.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [inter_eq_right.mpr (Icc_subset_Icc hx.1 hy.1.2)])))
    simp only [Function.comp_apply, ENNReal.toReal_zero, add_zero] at hsum; refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact curveLength_add hx.1 hy.2.le (hrect.mono le_rfl hy.1.2)
  have hunion : Icc a b = (Icc a b ∩ Iio x) ∪ ({x} ∪ (Icc a b ∩ Ioi x)) := by
    ext y; simp only [mem_Icc, mem_union, mem_inter_iff, mem_Iio, mem_singleton_iff, mem_Ioi]
    exact ⟨fun ⟨hya, hyb⟩ ↦ by
      rcases lt_trichotomy y x with h | rfl | h
      exacts [Or.inl ⟨⟨hya, hyb⟩, h⟩, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨⟨hya, hyb⟩, h⟩)],
      fun h ↦ by rcases h with ⟨hy, _⟩ | rfl | ⟨hy, _⟩; exacts [hy, hx, hy]⟩
  rw [ContinuousWithinAt, hunion, nhdsWithin_union, nhdsWithin_union, tendsto_sup, tendsto_sup]
  exact ⟨hleft, by rw [nhdsWithin_singleton]; exact tendsto_pure_nhds _ x, hright⟩

private lemma eq_of_curveLength_from_eq {X : Type*} [MetricSpace X] {γ : ℝ → X} {a b : ℝ}
    (hrect : IsRectifiableOn γ a b) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b)
    (hs : curveLength γ a t₁ = curveLength γ a t₂) : γ t₁ = γ t₂ := by
  wlog h₁₂ : t₁ ≤ t₂ generalizing t₁ t₂
  · exact (this ht₂ ht₁ hs.symm (le_of_not_ge h₁₂)).symm
  have hadd := curveLength_add ht₁.1 h₁₂ (hrect.mono le_rfl ht₂.2)
  rw [curveLength_def γ t₁ t₂] at hadd; have hvar0 : eVariationOn γ (Icc t₁ t₂) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp (by linarith)).resolve_right
      (isRectifiableOn_iff.mp (hrect.mono ht₁.1 ht₂.2))
  exact eq_of_edist_eq_zero (le_antisymm
    (hvar0 ▸ eVariationOn.edist_le γ (left_mem_Icc.mpr h₁₂) (right_mem_Icc.mpr h₁₂)) zero_le)

private lemma arclengthInv_spec {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b)) (hrect : IsRectifiableOn γ a b) :
    (∀ u ∈ Icc (0 : ℝ) (curveLength γ a b),
      arclengthInv γ a b u ∈ Icc a b ∧ curveLength γ a (arclengthInv γ a b u) = u) ∧
    MonotoneOn (arclengthInv γ a b) (Icc (0 : ℝ) (curveLength γ a b)) := by
  let L := curveLength γ a b; let s : ℝ → ℝ := fun t ↦ curveLength γ a t
  have hs_cont : ContinuousOn s (Icc a b) := continuousOn_curveLength_from hcont hrect
  let S : ℝ → Set ℝ := fun u ↦ {t ∈ Icc a b | u ≤ s t}
  have hS_closed : ∀ u : ℝ, IsClosed (S u) := fun u ↦ by
    rw [show S u = Icc a b ∩ s ⁻¹' Ici u by ext t; simp [S]]
    exact hs_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : ∀ u : ℝ, BddBelow (S u) := fun _ ↦ ⟨a, fun _ ht ↦ ht.1.1⟩
  have hS_ne : ∀ u ∈ Icc (0 : ℝ) L, (S u).Nonempty := fun u hu ↦ ⟨b, right_mem_Icc.mpr hab, hu.2⟩
  have hmem_S : ∀ u ∈ Icc (0 : ℝ) L, arclengthInv γ a b u ∈ S u := fun u hu ↦
    (hS_closed u).csInf_mem (hS_ne u hu) (hS_bdd u)
  refine ⟨fun u hu ↦ ⟨(hmem_S u hu).1, le_antisymm ?_ (hmem_S u hu).2⟩,
    fun u₁ hu₁ u₂ hu₂ hu₁₂ ↦
      csInf_le_csInf (hS_bdd u₁) (hS_ne u₂ hu₂) fun _ ht ↦ ⟨ht.1, hu₁₂.trans ht.2⟩⟩
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · rw [show arclengthInv γ a b 0 = a from le_antisymm
      (csInf_le (hS_bdd 0) ⟨left_mem_Icc.mpr hab, by simp⟩) (hmem_S 0 hu).1.1]
    exact (curveLength_self γ a).le
  · have hφ_gt : a < arclengthInv γ a b u := lt_of_le_of_ne (hmem_S u hu).1.1 fun ha ↦ by
      have hle := (hmem_S u hu).2; rw [← ha] at hle; dsimp [s] at hle
      rw [curveLength_self] at hle; linarith
    have hne_bot : (𝓝[<] (arclengthInv γ a b u)).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, hφ_gt⟩
    refine le_of_tendsto (((hs_cont _ (hmem_S u hu).1).tendsto).mono_left
      ((nhdsWithin_le_of_mem (Ioo_mem_nhdsLT hφ_gt)).trans
        (nhdsWithin_mono _ fun t ht ↦ ⟨ht.1.le, ht.2.le.trans (hmem_S u hu).1.2⟩))) ?_
    filter_upwards [Ioo_mem_nhdsLT hφ_gt] with t ht; by_contra! hgt
    exact not_lt_of_ge
      (csInf_le (hS_bdd u) ⟨⟨ht.1.le, ht.2.le.trans (hmem_S u hu).1.2⟩, hgt.le⟩) ht.2

/-- Canonical arclength reparametrization $\gamma_{\mathrm{arc}} : \mathbb{R} \to X$ on
$[0, l(\gamma|_{[a, b]})]$ defined via the right-continuous generalized inverse of cumulative
arclength $t \mapsto l(\gamma|_{[a, t]})$. -/
noncomputable def arclengthParamOf {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) (a b u : ℝ) : X :=
  γ (sInf {t ∈ Icc a b | u ≤ curveLength γ a t})

lemma arclengthParamOf_def {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) (a b u : ℝ) :
    arclengthParamOf γ a b u = γ (sInf {t ∈ Icc a b | u ≤ curveLength γ a t}) := rfl
/-- On $[0, l(\gamma|_{[a, b]})]$, `arclengthParamOf γ a b` is an arclength-parametrized curve
with the same endpoints and image as $\gamma|_{[a, b]}$. -/
theorem isArclengthParam_arclengthParamOf {X : Type*} [MetricSpace X] {γ : ℝ → X} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b)) (hrect : IsRectifiableOn γ a b) :
    IsArclengthParam (arclengthParamOf γ a b) (curveLength γ a b) ∧
      arclengthParamOf γ a b 0 = γ a ∧
      arclengthParamOf γ a b (curveLength γ a b) = γ b ∧
      MapsTo (arclengthParamOf γ a b) (Icc 0 (curveLength γ a b)) (γ '' Icc a b) := by
  let L := curveLength γ a b; have hL := curveLength_nonneg γ a b
  obtain ⟨hinv, hinv_mono⟩ := arclengthInv_spec hab hcont hrect
  have hreparam : ∀ t ∈ Icc a b, arclengthParamOf γ a b (curveLength γ a t) = γ t := fun t ht ↦
    eq_of_curveLength_from_eq hrect
      (hinv _ ⟨curveLength_nonneg γ a t, curveLength_mono hrect le_rfl ht.2⟩).1 ht
      (hinv _ ⟨curveLength_nonneg γ a t, curveLength_mono hrect le_rfl ht.2⟩).2
  have hvar : ∀ u₁ ∈ Icc (0 : ℝ) L, ∀ u₂ ∈ Icc (0 : ℝ) L, u₁ ≤ u₂ →
      eVariationOn (arclengthParamOf γ a b) (Icc u₁ u₂) = ENNReal.ofReal (u₂ - u₁) := by
    intro u₁ hu₁ u₂ hu₂ hu₁₂; have hsub := Icc_subset_Icc hu₁.1 hu₂.2
    have hadd := curveLength_add (hinv u₁ hu₁).1.1 (hinv_mono hu₁ hu₂ hu₁₂)
      (hrect.mono le_rfl (hinv u₂ hu₂).1.2)
    have hlen_eq : curveLength γ (arclengthInv γ a b u₁) (arclengthInv γ a b u₂) = u₂ - u₁ := by
      have h1 := (hinv u₁ hu₁).2; have h2 := (hinv u₂ hu₂).2; linarith
    have hvar_γ : eVariationOn γ (Icc (arclengthInv γ a b u₁) (arclengthInv γ a b u₂)) =
        ENNReal.ofReal (u₂ - u₁) := by
      rw [← hlen_eq]; exact (hrect.mono (hinv u₁ hu₁).1.1 (hinv u₂ hu₂).1.2).ofReal_curveLength.symm
    refine le_antisymm ?_ ?_
    · have him : arclengthInv γ a b '' Icc u₁ u₂ ⊆
          Icc (arclengthInv γ a b u₁) (arclengthInv γ a b u₂) := by
        rintro _ ⟨u, hu, rfl⟩; exact ⟨hinv_mono hu₁ (hsub hu) hu.1, hinv_mono (hsub hu) hu₂ hu.2⟩
      change eVariationOn (γ ∘ arclengthInv γ a b) (Icc u₁ u₂) ≤ ENNReal.ofReal (u₂ - u₁)
      rw [eVariationOn.comp_eq_of_monotoneOn γ (arclengthInv γ a b) (hinv_mono.mono hsub)]
      exact (eVariationOn.mono γ him).trans_eq hvar_γ
    · rw [← hvar_γ, eVariationOn.eVariationOn_eq_strictMonoOn]
      refine iSup_le fun ⟨n, v, hv_mono, hv_mem⟩ ↦ ?_
      let w : ℕ → ℝ := fun i ↦ curveLength γ a (v i)
      have hv_Icc : ∀ i ∈ Iic n, v i ∈ Icc a b := fun i hi ↦
        Icc_subset_Icc (hinv u₁ hu₁).1.1 (hinv u₂ hu₂).1.2 (hv_mem i hi)
      have hw_mono : MonotoneOn w (Iic n) := fun i hi j hj hij ↦
        curveLength_mono (b := a) (hrect.mono le_rfl (hv_Icc j hj).2) le_rfl
          (hv_mono.monotoneOn hi hj hij)
      have hw_mem : ∀ i ≤ n, w i ∈ Icc u₁ u₂ := fun i hi ↦
        ⟨(hinv u₁ hu₁).2 ▸ curveLength_mono (b := a)
            (hrect.mono le_rfl (hv_Icc i hi).2) le_rfl (hv_mem i hi).1,
         (hinv u₂ hu₂).2 ▸ curveLength_mono (b := a)
            (hrect.mono le_rfl (hinv u₂ hu₂).1.2) le_rfl (hv_mem i hi).2⟩
      have hsum_eq : (∑ i ∈ Finset.range n, edist (γ (v (i + 1))) (γ (v i))) =
          ∑ i ∈ Finset.range n,
            edist (arclengthParamOf γ a b (w (i + 1))) (arclengthParamOf γ a b (w i)) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hi1 : i + 1 ∈ Iic n := Finset.mem_range.mp hi
          dsimp [w]; rw [hreparam (v (i + 1)) (hv_Icc (i + 1) hi1),
            hreparam (v i) (hv_Icc i (Nat.le_of_lt hi1))]
      exact hsum_eq.trans_le (eVariationOn.sum_le_of_monotoneOn_Iic hw_mono hw_mem)
  have harc_cont : ContinuousOn (arclengthParamOf γ a b) (Icc 0 L) := by
    rw [Metric.continuousOn_iff]; intro u hu ε hε; refine ⟨ε, hε, fun v hv huv ↦ ?_⟩
    wlog huv_le : u ≤ v generalizing u v
    · rw [dist_comm]; exact this v hv u hu (by rwa [dist_comm]) (le_of_not_ge huv_le)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv_le)] at huv
    have hed : ENNReal.ofReal (dist (arclengthParamOf γ a b u) (arclengthParamOf γ a b v)) ≤
        ENNReal.ofReal (v - u) := by
      rw [← edist_dist, ← hvar u hu v hv huv_le]
      exact eVariationOn.edist_le _ (left_mem_Icc.mpr huv_le) (right_mem_Icc.mpr huv_le)
    have hdist_le := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr huv_le)).mp hed
    rw [dist_comm] at hdist_le; linarith
  refine ⟨⟨hL, harc_cont, hvar⟩, ?_, hreparam b (right_mem_Icc.mpr hab),
    fun u hu ↦ mem_image_of_mem γ (hinv u hu).1⟩
  have h0 := hreparam a (left_mem_Icc.mpr hab); rwa [curveLength_self] at h0

/-- For an arclength-parametrized curve on $[0, L]$, `arclengthParamOf γ a b u = γ (a + u)` on
$[0, b - a]$. -/
theorem arclengthParamOf_eq_of_isArclengthParam {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {L a b u : ℝ} (hγ : IsArclengthParam γ L) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L)
    (hu : u ∈ Icc (0 : ℝ) (b - a)) : arclengthParamOf γ a b u = γ (a + u) := by
  have hsub := Icc_subset_Icc ha hb
  have hau : a + u ∈ Icc a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hinv_eq : arclengthInv γ a b u = a + u := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨a, fun _ ht ↦ ht.1.1⟩ ⟨hau, ?_⟩
      rw [hγ.curveLength_eq (hsub (left_mem_Icc.mpr hab)) (hsub hau) hau.1]; linarith
    · refine le_csInf ⟨b, right_mem_Icc.mpr hab, ?_⟩ fun t ht ↦ ?_
      · rw [hγ.curveLength_eq (hsub (left_mem_Icc.mpr hab))
          (hsub (right_mem_Icc.mpr hab)) hab]; exact hu.2
      · rcases ht with ⟨ht_mem, ht_le⟩
        rw [hγ.curveLength_eq (hsub (left_mem_Icc.mpr hab)) (hsub ht_mem) ht_mem.1] at ht_le
        linarith
  change γ (arclengthInv γ a b u) = γ (a + u); rw [hinv_eq]

/-- The **path density integral** $\int_{\gamma|_{[a, b]}} \rho \, ds$ of a density
$\rho : X \to \mathbb{R}$ along a curve $\gamma : \mathbb{R} \to X$ on $[a, b]$, defined as
$\int_0^{l(\gamma|_{[a, b]})} \rho(\gamma_{\mathrm{arc}}(u)) \, du$. -/
noncomputable def pathIntegral {X : Type*} [PseudoMetricSpace X] (ρ : X → ℝ) (γ : ℝ → X)
    (a b : ℝ) : ℝ := ∫ u in (0 : ℝ)..(curveLength γ a b), ρ (arclengthParamOf γ a b u)

lemma pathIntegral_def {X : Type*} [PseudoMetricSpace X] (ρ : X → ℝ) (γ : ℝ → X) (a b : ℝ) :
    pathIntegral ρ γ a b = ∫ u in (0 : ℝ)..(curveLength γ a b), ρ (arclengthParamOf γ a b u) := rfl
@[simp, grind =] lemma pathIntegral_self {X : Type*} [PseudoMetricSpace X] (ρ : X → ℝ) (γ : ℝ → X)
    (a : ℝ) : pathIntegral ρ γ a a = 0 := by simp [pathIntegral_def]

/-- For an arclength-parametrized curve on $[0, L]$, $\int_{\gamma|_{[a, b]}} \rho \, ds$ equals
the standard interval integral $\int_a^b \rho(\gamma(t)) \, dt$. -/
theorem pathIntegral_eq_integral_of_isArclengthParam {X : Type*} [PseudoMetricSpace X]
    (ρ : X → ℝ) {γ : ℝ → X} {L a b : ℝ} (hγ : IsArclengthParam γ L) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ L) : pathIntegral ρ γ a b = ∫ t in a..b, ρ (γ t) := by
  rw [pathIntegral_def, hγ.curveLength_eq (Icc_subset_Icc ha hb (left_mem_Icc.mpr hab))
    (Icc_subset_Icc ha hb (right_mem_Icc.mpr hab)) hab]
  have hcongr : EqOn (fun u : ℝ ↦ ρ (arclengthParamOf γ a b u)) (fun u : ℝ ↦ ρ (γ (a + u)))
      (uIcc 0 (b - a)) := by
    rw [uIcc_of_le (sub_nonneg.mpr hab)]; intro u hu; dsimp only
    rw [arclengthParamOf_eq_of_isArclengthParam hγ ha hab hb hu]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_comp_add_left (fun t ↦ ρ (γ t)) a, add_zero, add_sub_cancel]

/-- Nonnegativity of `pathIntegral` for nonnegative densities on rectifiable curves. -/
theorem pathIntegral_nonneg {X : Type*} [MetricSpace X] {ρ : X → ℝ} {γ : ℝ → X} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b)) (hrect : IsRectifiableOn γ a b)
    (hρ : ∀ x ∈ γ '' Icc a b, 0 ≤ ρ x) : 0 ≤ pathIntegral ρ γ a b := by
  obtain ⟨_, _, _, hmaps⟩ := isArclengthParam_arclengthParamOf hab hcont hrect
  rw [pathIntegral_def]
  exact intervalIntegral.integral_nonneg (curveLength_nonneg γ a b) fun u hu ↦ hρ _ (hmaps hu)

/-- Pointwise monotonicity of `pathIntegral`. -/
theorem pathIntegral_mono_on {X : Type*} [MetricSpace X] {ρ₁ ρ₂ : X → ℝ} {γ : ℝ → X} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b)) (hrect : IsRectifiableOn γ a b)
    (hρ₁ : ContinuousOn ρ₁ (γ '' Icc a b)) (hρ₂ : ContinuousOn ρ₂ (γ '' Icc a b))
    (hle : ∀ x ∈ γ '' Icc a b, ρ₁ x ≤ ρ₂ x) : pathIntegral ρ₁ γ a b ≤ pathIntegral ρ₂ γ a b := by
  obtain ⟨harc, _, _, hmaps⟩ := isArclengthParam_arclengthParamOf hab hcont hrect
  rw [pathIntegral_def, pathIntegral_def]
  refine intervalIntegral.integral_mono_on (curveLength_nonneg γ a b)
    ((hρ₁.comp harc.continuousOn hmaps).intervalIntegrable_of_Icc (curveLength_nonneg γ a b))
    ((hρ₂.comp harc.continuousOn hmaps).intervalIntegrable_of_Icc (curveLength_nonneg γ a b))
    fun u hu ↦ hle _ (hmaps hu)

/-- Upper constant bound for `pathIntegral`. -/
theorem pathIntegral_le_const_mul {X : Type*} [MetricSpace X] {ρ : X → ℝ} {γ : ℝ → X} {a b M : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b)) (hrect : IsRectifiableOn γ a b)
    (hρ : ContinuousOn ρ (γ '' Icc a b)) (hM : ∀ x ∈ γ '' Icc a b, ρ x ≤ M) :
    pathIntegral ρ γ a b ≤ M * curveLength γ a b := by
  simpa only [pathIntegral_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_comm (curveLength γ a b) M] using
      pathIntegral_mono_on hab hcont hrect hρ continuousOn_const hM

/-- Lower constant bound for `pathIntegral`. -/
theorem const_mul_le_pathIntegral {X : Type*} [MetricSpace X] {ρ : X → ℝ} {γ : ℝ → X} {a b m : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b)) (hrect : IsRectifiableOn γ a b)
    (hρ : ContinuousOn ρ (γ '' Icc a b)) (hm : ∀ x ∈ γ '' Icc a b, m ≤ ρ x) :
    m * curveLength γ a b ≤ pathIntegral ρ γ a b := by
  simpa only [pathIntegral_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_comm (curveLength γ a b) m] using
      pathIntegral_mono_on hab hcont hrect continuousOn_const hρ hm

/-- Additivity of `pathIntegral` under splitting a rectifiable curve at $b \in [a, c]$. -/
theorem pathIntegral_add {X : Type*} [MetricSpace X] (ρ : X → ℝ) {γ : ℝ → X} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcont : ContinuousOn γ (Icc a c)) (hrect : IsRectifiableOn γ a c)
    (hρ : ContinuousOn ρ (γ '' Icc a c)) :
    pathIntegral ρ γ a b + pathIntegral ρ γ b c = pathIntegral ρ γ a c := by
  let L₁ := curveLength γ a b; let L₂ := curveLength γ b c; let L := curveLength γ a c
  have hL_sum : L₁ + L₂ = L := curveLength_add hab hbc hrect
  have hL₁_nn : 0 ≤ L₁ := curveLength_nonneg γ a b; have hL₂_nn : 0 ≤ L₂ := curveLength_nonneg γ b c
  obtain ⟨harc_ac, _, _, hmaps_ac⟩ := isArclengthParam_arclengthParamOf (hab.trans hbc) hcont hrect
  obtain ⟨hinv_ab, _⟩ :=
    arclengthInv_spec hab (hcont.mono (Icc_subset_Icc le_rfl hbc)) (hrect.mono le_rfl hbc)
  obtain ⟨hinv_bc, _⟩ :=
    arclengthInv_spec hbc (hcont.mono (Icc_subset_Icc hab le_rfl)) (hrect.mono hab le_rfl)
  obtain ⟨hinv_ac, _⟩ := arclengthInv_spec (hab.trans hbc) hcont hrect
  have hint_ac : IntervalIntegrable (fun u : ℝ ↦ ρ (arclengthParamOf γ a c u)) volume 0 L :=
    (hρ.comp harc_ac.continuousOn hmaps_ac).intervalIntegrable_of_Icc (curveLength_nonneg γ a c)
  have h1 : pathIntegral ρ γ a b = ∫ u in (0 : ℝ)..L₁, ρ (arclengthParamOf γ a c u) := by
    rw [pathIntegral_def]; refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hL₁_nn]; intro u hu; dsimp only
    exact congrArg ρ (eq_of_curveLength_from_eq hrect
      (Icc_subset_Icc le_rfl hbc (hinv_ab u hu).1) (hinv_ac u ⟨hu.1, hu.2.trans (by linarith)⟩).1
      ((hinv_ab u hu).2.trans (hinv_ac u ⟨hu.1, hu.2.trans (by linarith)⟩).2.symm))
  have h2 : pathIntegral ρ γ b c = ∫ u in L₁..L, ρ (arclengthParamOf γ a c u) := by
    rw [pathIntegral_def]; have hcongr : EqOn (fun u : ℝ ↦ ρ (arclengthParamOf γ a c u))
        (fun u : ℝ ↦ ρ (arclengthParamOf γ b c (u - L₁))) (uIcc L₁ L) := by
      rw [uIcc_of_le (by linarith)]; intro u hu; dsimp only
      have hu_bc : u - L₁ ∈ Icc 0 L₂ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have ht_mem := (hinv_bc (u - L₁) hu_bc).1
      have hadd_t := curveLength_add hab ht_mem.1 (hrect.mono le_rfl ht_mem.2)
      exact congrArg ρ (eq_of_curveLength_from_eq hrect (hinv_ac u ⟨hL₁_nn.trans hu.1, hu.2⟩).1
        (Icc_subset_Icc hab le_rfl ht_mem)
        (by linarith [(hinv_ac u ⟨hL₁_nn.trans hu.1, hu.2⟩).2, (hinv_bc (u - L₁) hu_bc).2]))
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_sub_right (fun u ↦ ρ (arclengthParamOf γ b c u)) L₁,
      sub_self, ← hL_sum, add_sub_cancel_left]
  rw [h1, h2, pathIntegral_def]
  refine intervalIntegral.integral_add_adjacent_intervals
    (hint_ac.mono_set ?_) (hint_ac.mono_set ?_)
  · rw [uIcc_of_le hL₁_nn, uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith)
  · rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc hL₁_nn le_rfl

private lemma pathIntegral_subinterval_le {X : Type*} [MetricSpace X] {ρ : X → ℝ}
    (hρ_cont : Continuous ρ) (hρ_nn : ∀ z : X, 0 ≤ ρ z) {γ : ℝ → X} {a u v b : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hcont : ContinuousOn γ (Icc a b)) (hrect : IsRectifiableOn γ a b) :
    pathIntegral ρ γ u v ≤ pathIntegral ρ γ a b := by
  have h1 := pathIntegral_add ρ hau huv (hcont.mono (Icc_subset_Icc le_rfl hvb))
    (hrect.mono le_rfl hvb) hρ_cont.continuousOn
  have h2 := pathIntegral_add ρ (hau.trans huv) hvb hcont hrect hρ_cont.continuousOn
  have hp1 := pathIntegral_nonneg hau (hcont.mono (Icc_subset_Icc le_rfl (huv.trans hvb)))
    (hrect.mono le_rfl (huv.trans hvb)) fun z _ ↦ hρ_nn z
  have hp2 := pathIntegral_nonneg hvb (hcont.mono (Icc_subset_Icc (hau.trans huv) le_rfl))
    (hrect.mono (hau.trans huv) le_rfl) fun z _ ↦ hρ_nn z; linarith

lemma pathIntegral_congr_eqOn {X : Type*} [MetricSpace X] (ρ : X → ℝ) {γ₁ γ₂ : ℝ → X}
    {a b : ℝ} (hab : a ≤ b) (heq : EqOn γ₁ γ₂ (Icc a b)) (hcont₁ : ContinuousOn γ₁ (Icc a b))
    (hrect₁ : IsRectifiableOn γ₁ a b) : pathIntegral ρ γ₁ a b = pathIntegral ρ γ₂ a b := by
  have hlen : curveLength γ₁ a b = curveLength γ₂ a b := by
    rw [curveLength_def, curveLength_def, eVariationOn.congr heq]
  obtain ⟨hinv₁, _⟩ := arclengthInv_spec hab hcont₁ hrect₁
  obtain ⟨hinv₂, _⟩ := arclengthInv_spec hab (hcont₁.congr heq.symm)
    (by rwa [isRectifiableOn_iff, ← eVariationOn.congr heq, ← isRectifiableOn_iff])
  have hcl : ∀ t ∈ Icc a b, curveLength γ₁ a t = curveLength γ₂ a t := fun t ht ↦ by
    rw [curveLength_def, curveLength_def]; exact congrArg ENNReal.toReal
      (eVariationOn.congr (f := γ₁) (g := γ₂) fun s hs ↦ heq ⟨hs.1, hs.2.trans ht.2⟩)
  rw [pathIntegral_def, pathIntegral_def, hlen]; refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le (curveLength_nonneg γ₂ a b)]; intro u hu; dsimp only
  have heq_pt := eq_of_curveLength_from_eq hrect₁ (hinv₁ u (hlen ▸ hu)).1 (hinv₂ u hu).1
    ((hinv₁ u (hlen ▸ hu)).2.trans ((hinv₂ u hu).2.symm.trans (hcl _ (hinv₂ u hu).1).symm))
  rw [arclengthParamOf, arclengthParamOf, heq_pt, heq (hinv₂ u hu).1]

/-- Invariance of `pathIntegral` under monotone continuous reparametrization sending $[a, b]$
onto $[c, d]$. -/
theorem pathIntegral_comp_monotoneOn {X : Type*} [MetricSpace X] (ρ : X → ℝ) (γ : ℝ → X)
    {φ : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hφ_mono : MonotoneOn φ (Icc a b))
    (hφ_cont : ContinuousOn φ (Icc a b)) (him : φ '' Icc a b = Icc c d)
    (hcont : ContinuousOn γ (Icc c d)) (hrect : IsRectifiableOn γ c d) :
    pathIntegral ρ (γ ∘ φ) a b = pathIntegral ρ γ c d := by
  have hcd : c ≤ d :=
    have ha : φ a ∈ Icc c d := him ▸ mem_image_of_mem φ (left_mem_Icc.mpr hab); ha.1.trans ha.2
  have hlen_eq : curveLength (γ ∘ φ) a b = curveLength γ c d :=
    curveLength_comp_monotoneOn γ hφ_mono him
  have hrect' : IsRectifiableOn (γ ∘ φ) a b := by
    rw [isRectifiableOn_iff, eVariationOn.comp_eq_of_monotoneOn γ φ hφ_mono, him]
    exact isRectifiableOn_iff.mp hrect
  obtain ⟨hinv', _⟩ := arclengthInv_spec hab
    (hcont.comp hφ_cont (mapsTo_iff_image_subset.mpr him.subset)) hrect'
  obtain ⟨hinv, _⟩ := arclengthInv_spec hcd hcont hrect
  rw [pathIntegral_def, pathIntegral_def, hlen_eq]; refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le (curveLength_nonneg γ c d)]; intro u hu; dsimp only
  obtain ⟨s₀, hs₀, hφs₀⟩ := him.symm.subset (hinv u (hlen_eq ▸ hu)).1
  have hφa_eq : φ a = c := le_antisymm
    (by obtain ⟨x, hx, hφx⟩ := him.symm.subset (left_mem_Icc.mpr hcd)
        exact hφx ▸ hφ_mono (left_mem_Icc.mpr hab) hx hx.1)
    (him.subset (mem_image_of_mem φ (left_mem_Icc.mpr hab))).1
  have him_sub : φ '' Icc a s₀ = Icc c (φ s₀) := by
    have hiv := intermediate_value_Icc hs₀.1 (hφ_cont.mono (Icc_subset_Icc le_rfl hs₀.2))
    rw [hφa_eq] at hiv; refine le_antisymm ?_ hiv; rintro _ ⟨x, hx, rfl⟩
    exact ⟨hφa_eq ▸ hφ_mono (left_mem_Icc.mpr hab) (Icc_subset_Icc le_rfl hs₀.2 hx) hx.1,
      hφ_mono (Icc_subset_Icc le_rfl hs₀.2 hx) hs₀ hx.2⟩
  have hlen_s₀ : curveLength (γ ∘ φ) a s₀ = u := by
    rw [curveLength_comp_monotoneOn γ (hφ_mono.mono (Icc_subset_Icc le_rfl hs₀.2)) him_sub,
      hφs₀, (hinv u (hlen_eq ▸ hu)).2]
  have hpt := eq_of_curveLength_from_eq hrect' (hinv' u (hlen_eq ▸ hu)).1 hs₀
    ((hinv' u (hlen_eq ▸ hu)).2.trans hlen_s₀.symm)
  simpa only [arclengthParamOf, Function.comp_apply, hφs₀] using congrArg ρ hpt

end PathIntegral

/-! ### Conformal Deformation Metric Space $X_\epsilon = (X, d_\epsilon)$ -/

section ConformalMetric

/-- Admissibility condition for a conformal weight $\rho : X \to \mathbb{R}$: $\rho$ is
continuous, strictly positive, and locally bounded below away from zero on closed balls. -/
def IsConformalWeight {X : Type*} [PseudoMetricSpace X] (ρ : X → ℝ) : Prop :=
  Continuous ρ ∧ (∀ x : X, 0 < ρ x) ∧
    ∀ x : X, ∃ r > 0, ∃ c > 0, ∀ z ∈ Metric.closedBall x r, c ≤ ρ z

lemma isConformalWeight_def {X : Type*} [PseudoMetricSpace X] (ρ : X → ℝ) :
    IsConformalWeight ρ = (Continuous ρ ∧ (∀ x : X, 0 < ρ x) ∧
      ∀ x : X, ∃ r > 0, ∃ c > 0, ∀ z ∈ Metric.closedBall x r, c ≤ ρ z) := rfl
@[simp, grind =] lemma isConformalWeight_iff {X : Type*} [PseudoMetricSpace X] {ρ : X → ℝ} :
    IsConformalWeight ρ ↔ Continuous ρ ∧ (∀ x : X, 0 < ρ x) ∧
      ∀ x : X, ∃ r > 0, ∃ c > 0, ∀ z ∈ Metric.closedBall x r, c ≤ ρ z := Iff.rfl
/-- Every continuous `IsHarnackDensity` is an `IsConformalWeight`. -/
theorem IsHarnackDensity.isConformalWeight {X : Type*} [PseudoMetricSpace X]
    {ρ : X → ℝ} {C : ℝ} (hρ : IsHarnackDensity ρ C) (hcont : Continuous ρ) :
    IsConformalWeight ρ := ⟨hcont, hρ.2.1, fun x ↦ ⟨1, zero_lt_one, C⁻¹ * ρ x,
    mul_pos (inv_pos.mpr (zero_lt_one.trans_le hρ.1)) (hρ.2.1 x),
    fun z hz ↦ (hρ.2.2 z x (Metric.mem_closedBall.mp hz)).1⟩⟩

/-- In a proper metric space, every continuous strictly positive function is an
`IsConformalWeight`. -/
theorem isConformalWeight_of_properSpace {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {ρ : X → ℝ} (hcont : Continuous ρ) (hpos : ∀ x : X, 0 < ρ x) : IsConformalWeight ρ := by
  refine ⟨hcont, hpos, fun x ↦ ?_⟩
  obtain ⟨z₀, _, hmin⟩ := (isCompact_closedBall x 1).exists_isMinOn
    (Metric.nonempty_closedBall.mpr zero_le_one) hcont.continuousOn
  exact ⟨1, zero_lt_one, ρ z₀, hpos z₀, fun z hz ↦ hmin hz⟩

/-- Every Busemann conformal density `busemannDensity o ξ ε` is an `IsConformalWeight`. -/
theorem isConformalWeight_busemannDensity {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] (o : X) (ξ : Metric.GromovBoundary o) (ε : ℝ) :
    IsConformalWeight (busemannDensity o ξ ε) := by
  refine ⟨busemannDensity_continuous o ξ ε, busemannDensity_pos o ξ ε, fun x ↦
    ⟨1, zero_lt_one, Real.exp (-|ε|) * busemannDensity o ξ ε x,
      mul_pos (Real.exp_pos _) (busemannDensity_pos o ξ ε x), fun z hz ↦ ?_⟩⟩
  have h1 : |ε * (busemannFn o ξ z - busemannFn o ξ x)| ≤ |ε| := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left
      ((abs_busemannFn_sub_le_dist o ξ z x).trans (Metric.mem_closedBall.mp hz))
      (abs_nonneg ε)).trans_eq (mul_one _)
  have h2 := (le_abs_self _).trans h1
  rw [mul_sub] at h2
  have h3 : -|ε| + -ε * busemannFn o ξ x ≤ -ε * busemannFn o ξ z :=
    (by ring : -|ε| + -ε * busemannFn o ξ x = -(ε * busemannFn o ξ x + |ε|)).trans_le
      ((neg_le_neg (sub_le_iff_le_add'.mp h2)).trans_eq (by ring))
  exact ((Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.mpr h3))

/-- The **conformal deformation** $X_\rho = (X, d_\rho)$ of a metric space $(X, d_X)$ with respect
to a weight $\rho : X \to \mathbb{R}$, realized as a type synonym of $X$ carrying the conformal
path metric. -/
def ConformalDeformation {X : Type*} (_ρ : X → ℝ) : Type _ := X

namespace ConformalDeformation
/-- Canonical identification $X \simeq X_\rho$. -/
def ofX {X : Type*} {ρ : X → ℝ} : X ≃ ConformalDeformation ρ := Equiv.refl _
/-- Canonical identification $X_\rho \simeq X$. -/
def toX {X : Type*} {ρ : X → ℝ} : ConformalDeformation ρ ≃ X := Equiv.refl _
lemma ofX_def {X : Type*} {ρ : X → ℝ} :
    (ofX : X ≃ ConformalDeformation ρ) = Equiv.refl _ := rfl
lemma toX_def {X : Type*} {ρ : X → ℝ} :
    (toX : ConformalDeformation ρ ≃ X) = Equiv.refl _ := rfl
@[simp, grind =] lemma toX_ofX {X : Type*} {ρ : X → ℝ} (x : X) :
    toX (ofX (ρ := ρ) x) = x := rfl
@[simp, grind =] lemma ofX_toX {X : Type*} {ρ : X → ℝ}
    (x : ConformalDeformation ρ) : ofX (toX x) = x := rfl
@[simp] lemma toX_symm {X : Type*} {ρ : X → ℝ} :
    (toX (ρ := ρ)).symm = ofX := rfl
@[simp] lemma ofX_symm {X : Type*} {ρ : X → ℝ} :
    (ofX (ρ := ρ)).symm = toX := rfl
end ConformalDeformation

/-- Extended conformal path distance $d_\rho^*(x, y) \in [0, \infty]$ defined as the infimum of
$\int_\gamma \rho \, ds$ over all rectifiable curves $\gamma$ joining $x$ to $y$. -/
noncomputable def conformalEDist {X : Type*} [PseudoMetricSpace X] (ρ : X → ℝ) (x y : X) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → X) (_ : TauCeti.IsCurveJoining γ x y) (_ : IsRectifiableOn γ 0 1),
    ENNReal.ofReal (pathIntegral ρ γ 0 1)
lemma conformalEDist_def {X : Type*} [PseudoMetricSpace X] (ρ : X → ℝ) (x y : X) :
    conformalEDist ρ x y = ⨅ (γ : ℝ → X) (_ : TauCeti.IsCurveJoining γ x y)
      (_ : IsRectifiableOn γ 0 1), ENNReal.ofReal (pathIntegral ρ γ 0 1) := rfl
/-- Real-valued conformal path distance $d_\rho(x, y) = \inf_\gamma \int_\gamma \rho \, ds$. -/
noncomputable def conformalDist {X : Type*} [PseudoMetricSpace X] (ρ : X → ℝ) (x y : X) : ℝ :=
  (conformalEDist ρ x y).toReal
lemma conformalDist_def {X : Type*} [PseudoMetricSpace X] (ρ : X → ℝ) (x y : X) :
    conformalDist ρ x y = (conformalEDist ρ x y).toReal := rfl
lemma conformalDist_nonneg {X : Type*} [PseudoMetricSpace X] (ρ : X → ℝ) (x y : X) :
    0 ≤ conformalDist ρ x y := ENNReal.toReal_nonneg
lemma conformalEDist_le_ofReal_pathIntegral {X : Type*} [PseudoMetricSpace X] (ρ : X → ℝ)
    {γ : ℝ → X} {x y : X} (hγ : TauCeti.IsCurveJoining γ x y) (hrect : IsRectifiableOn γ 0 1) :
    conformalEDist ρ x y ≤ ENNReal.ofReal (pathIntegral ρ γ 0 1) :=
  iInf_le_of_le γ <| iInf_le_of_le hγ <| iInf_le_of_le hrect le_rfl
/-- In a length space, `conformalEDist ρ x y < ⊤` for every $x, y \in X$. -/
theorem conformalEDist_lt_top {X : Type*} [MetricSpace X] [TauCeti.IsLengthSpace X]
    (ρ : X → ℝ) (x y : X) : conformalEDist ρ x y < ⊤ := by
  obtain ⟨γ, hγ, hvar⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal
    (x := x) (y := y) (r := dist x y + 1) (by linarith [dist_nonneg (x := x) (y := y)])
  exact lt_of_le_of_lt (conformalEDist_le_ofReal_pathIntegral ρ hγ
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvar.le)) ENNReal.ofReal_lt_top
/-- Upper bound `conformalDist ρ x y ≤ pathIntegral ρ γ 0 1` for every rectifiable curve joining
$x$ to $y$ along which $\rho \ge 0$. -/
theorem conformalDist_le_pathIntegral {X : Type*} [MetricSpace X] {ρ : X → ℝ}
    {γ : ℝ → X} {x y : X} (hγ : TauCeti.IsCurveJoining γ x y) (hrect : IsRectifiableOn γ 0 1)
    (hρ : ∀ z ∈ γ '' Icc 0 1, 0 ≤ ρ z) : conformalDist ρ x y ≤ pathIntegral ρ γ 0 1 := by
  have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (conformalEDist_le_ofReal_pathIntegral ρ hγ hrect)
  rwa [ENNReal.toReal_ofReal (pathIntegral_nonneg zero_le_one hγ.continuousOn hrect hρ)] at htoR

lemma eVariationOn_rev_Icc {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) (a b : ℝ) :
    eVariationOn (fun t ↦ γ (1 - t)) (Icc a b) = eVariationOn γ (Icc (1 - b) (1 - a)) := by
  suffices h : ∀ (η : ℝ → X) (u v : ℝ),
      eVariationOn (fun t ↦ η (1 - t)) (Icc u v) ≤ eVariationOn η (Icc (1 - v) (1 - u)) from
    le_antisymm (h γ a b)
      (by simpa only [sub_sub_cancel] using h (fun t ↦ γ (1 - t)) (1 - b) (1 - a))
  intro η u v; dsimp only [eVariationOn]; refine iSup_le fun ⟨n, w, hw, hwmem⟩ ↦ ?_
  refine le_iSup_of_le ⟨n, ⟨fun i ↦ 1 - w (n - i),
    fun i j hij ↦ by linarith [hw (Nat.sub_le_sub_left hij n)],
    fun i ↦ ⟨by linarith [(hwmem (n - i)).2], by linarith [(hwmem (n - i)).1]⟩⟩⟩ ?_
  rw [← Finset.sum_range_reflect]; refine (Finset.sum_congr rfl fun i hi ↦ ?_).le
  have hi_lt := Finset.mem_range.mp hi
  rw [show n - 1 - i + 1 = n - i by omega, show n - 1 - i = n - (i + 1) by omega, edist_comm]

lemma conformalEDist_self {X : Type*} [MetricSpace X] (ρ : X → ℝ) (x : X) :
    conformalEDist ρ x x = 0 := by
  have hvar0 : eVariationOn (fun _ : ℝ ↦ x) (Icc 0 1) = 0 :=
    le_antisymm (iSup_le fun _ ↦ by simp) zero_le
  refine le_antisymm ((conformalEDist_le_ofReal_pathIntegral ρ ⟨continuousOn_const, rfl, rfl⟩
    (by rw [isRectifiableOn_iff, hvar0]; exact ENNReal.zero_ne_top)).trans_eq
    (by simp [pathIntegral_def, curveLength_def, hvar0])) zero_le
lemma conformalEDist_comm {X : Type*} [MetricSpace X] (ρ : X → ℝ) (x y : X) :
    conformalEDist ρ x y = conformalEDist ρ y x := by
  suffices h : ∀ a b : X, conformalEDist ρ a b ≤ conformalEDist ρ b a from
    le_antisymm (h x y) (h y x)
  intro a b; refine le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun hrect ↦ ?_
  let γ' : ℝ → X := fun t ↦ γ (1 - t); have hγ' : TauCeti.IsCurveJoining γ' a b :=
    ⟨hγ.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      by simp [γ', hγ.target], by simp [γ', hγ.source]⟩
  have hvar_eq : eVariationOn γ' (Icc 0 1) = eVariationOn γ (Icc 0 1) := by
    simpa using eVariationOn_rev_Icc γ 0 1
  have hrect' : IsRectifiableOn γ' 0 1 := by rwa [isRectifiableOn_iff, hvar_eq]
  have hlen_eq : curveLength γ' 0 1 = curveLength γ 0 1 := by
    rw [curveLength_def, curveLength_def, hvar_eq]
  refine (conformalEDist_le_ofReal_pathIntegral ρ hγ' hrect').trans_eq (congrArg ENNReal.ofReal ?_)
  rw [pathIntegral_def, pathIntegral_def, hlen_eq]
  set L := curveLength γ 0 1; have hL := curveLength_nonneg γ 0 1
  obtain ⟨hinv', _⟩ := arclengthInv_spec zero_le_one hγ'.continuousOn hrect'
  obtain ⟨hinv, _⟩ := arclengthInv_spec zero_le_one hγ.continuousOn hrect
  have hcomp := (intervalIntegral.integral_comp_sub_left
    (fun u ↦ ρ (arclengthParamOf γ 0 1 u)) L (a := 0) (b := L)).symm
  simp only [sub_self, sub_zero] at hcomp; rw [hcomp]; refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le hL]; intro u hu; dsimp only
  have hLu : L - u ∈ Icc 0 L := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have ht'_mem := (hinv' u (hlen_eq ▸ hu)).1
  have h1t'_mem : 1 - arclengthInv γ' 0 1 u ∈ Icc 0 1 :=
    ⟨by linarith [ht'_mem.2], by linarith [ht'_mem.1]⟩
  have hvar_split : eVariationOn γ (Icc (1 - arclengthInv γ' 0 1 u) 1) =
      eVariationOn γ' (Icc 0 (arclengthInv γ' 0 1 u)) := by
    simpa [γ'] using (eVariationOn_rev_Icc γ 0 (arclengthInv γ' 0 1 u)).symm
  have hlen_tail : curveLength γ (1 - arclengthInv γ' 0 1 u) 1 = u := by
    rw [curveLength_def, hvar_split, ← curveLength_def, (hinv' u (hlen_eq ▸ hu)).2]
  have hadd_γ := curveLength_add h1t'_mem.1 h1t'_mem.2 hrect
  exact congrArg ρ (eq_of_curveLength_from_eq hrect h1t'_mem (hinv (L - u) hLu).1
    ((by dsimp [L]; linarith : curveLength γ 0 (1 - arclengthInv γ' 0 1 u) = L - u).trans
      (hinv (L - u) hLu).2.symm))

lemma conformalEDist_triangle {X : Type*} [MetricSpace X] {ρ : X → ℝ}
    (hρ_cont : Continuous ρ) (hρ_nonneg : ∀ x : X, 0 ≤ ρ x) (x y z : X) :
    conformalEDist ρ x z ≤ conformalEDist ρ x y + conformalEDist ρ y z := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' (by norm_num)
  obtain ⟨γ₁, h₁⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right
    (lt_of_le_of_lt le_self_add (lt_of_lt_of_le (by exact_mod_cast hfin) le_top)).ne hε2.ne')
  obtain ⟨hγ₁, h₂⟩ := iInf_lt_iff.mp h₁; obtain ⟨hrect₁, hlt₁⟩ := iInf_lt_iff.mp h₂
  obtain ⟨γ₂, h₁'⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right
    (lt_of_le_of_lt le_add_self (lt_of_lt_of_le (by exact_mod_cast hfin) le_top)).ne hε2.ne')
  obtain ⟨hγ₂, h₂'⟩ := iInf_lt_iff.mp h₁'; obtain ⟨hrect₂, hlt₂⟩ := iInf_lt_iff.mp h₂'
  let γ : ℝ → X := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  have hγ_left : EqOn γ (γ₁ ∘ fun t : ℝ ↦ 2 * t + 0) (Icc 0 (1 / 2)) := fun t ht ↦ by
    dsimp [γ, Function.comp]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht.2 h), add_zero]
  have hγ_right : EqOn γ (γ₂ ∘ fun t : ℝ ↦ 2 * t + (-1)) (Icc (1 / 2) 1) := fun t ht ↦ by
    dsimp [γ, Function.comp]; rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]; norm_num [hγ₁.target, hγ₂.source]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)), sub_eq_add_neg]
  have hpiece : ∀ (η : ℝ → X) (a b d : ℝ), a ≤ b → ContinuousOn η (Icc 0 1) →
      IsRectifiableOn η 0 1 → EqOn γ (η ∘ fun t : ℝ ↦ 2 * t + d) (Icc a b) →
      (fun t : ℝ ↦ 2 * t + d) '' Icc a b = Icc 0 1 →
      ContinuousOn γ (Icc a b) ∧ IsRectifiableOn γ a b ∧
        pathIntegral ρ γ a b = pathIntegral ρ η 0 1 := by
    intro η a b d hab hη_cont hη_rect heq him; have hcont_ab : ContinuousOn γ (Icc a b) :=
      (hη_cont.comp ((continuousOn_affine 2 d).mono (subset_univ _))
        (mapsTo_iff_image_subset.mpr him.subset)).congr heq
    have hrect_ab : IsRectifiableOn γ a b := by
      rw [isRectifiableOn_iff, eVariationOn.congr heq,
        eVariationOn.comp_eq_of_monotoneOn η _ (fun _ _ _ _ h ↦ by linarith), him]
      exact isRectifiableOn_iff.mp hη_rect
    refine ⟨hcont_ab, hrect_ab, ?_⟩; rw [pathIntegral_congr_eqOn ρ hab heq hcont_ab hrect_ab]
    exact pathIntegral_comp_monotoneOn ρ η hab (fun _ _ _ _ h ↦ by linarith)
      ((continuousOn_affine 2 d).mono (subset_univ _)) him hη_cont hη_rect
  obtain ⟨hcont_left, hrect_left, hint_left⟩ := hpiece γ₁ 0 (1 / 2) 0 (by norm_num)
    hγ₁.continuousOn hrect₁ hγ_left (by rw [image_affine_Icc (by norm_num) (by norm_num)]; norm_num)
  obtain ⟨hcont_right, hrect_right, hint_right⟩ := hpiece γ₂ (1 / 2) 1 (-1) (by norm_num)
    hγ₂.continuousOn hrect₂ hγ_right
    (by rw [image_affine_Icc (by norm_num) (by norm_num)]; norm_num)
  have hγ_join : TauCeti.IsCurveJoining γ x z :=
    ⟨by rw [← Icc_union_Icc_eq_Icc (a := (0 : ℝ)) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num)]
        exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc,
     by dsimp [γ]; rw [ite_eq_left_iff.mpr (by norm_num)]; norm_num [hγ₁.source],
     by dsimp [γ]; rw [ite_eq_right_iff.mpr (by norm_num)]; norm_num [hγ₂.target]⟩
  have hrect : IsRectifiableOn γ 0 1 := by
    rw [isRectifiableOn_iff]; have hsum := eVariationOn.Icc_add_Icc γ (s := univ)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (mem_univ _)
    simp only [univ_inter] at hsum; rw [← hsum]
    exact ENNReal.add_ne_top.mpr ⟨hrect_left, hrect_right⟩
  have hint_sum := pathIntegral_add ρ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hγ_join.continuousOn hrect hρ_cont.continuousOn
  calc conformalEDist ρ x z ≤ ENNReal.ofReal (pathIntegral ρ γ 0 1) :=
        conformalEDist_le_ofReal_pathIntegral ρ hγ_join hrect
    _ = ENNReal.ofReal (pathIntegral ρ γ₁ 0 1) + ENNReal.ofReal (pathIntegral ρ γ₂ 0 1) := by
        rw [← hint_sum, hint_left, hint_right, ENNReal.ofReal_add
          (pathIntegral_nonneg zero_le_one hγ₁.continuousOn hrect₁ fun z _ ↦ hρ_nonneg z)
          (pathIntegral_nonneg zero_le_one hγ₂.continuousOn hrect₂ fun z _ ↦ hρ_nonneg z)]
    _ ≤ (conformalEDist ρ x y + (ε : ℝ≥0∞) / 2) + (conformalEDist ρ y z + (ε : ℝ≥0∞) / 2) :=
        add_le_add hlt₁.le hlt₂.le
    _ = conformalEDist ρ x y + conformalEDist ρ y z + (ε : ℝ≥0∞) := by
        rw [add_assoc, add_left_comm ((ε : ℝ≥0∞) / 2), ← add_assoc, ENNReal.add_halves]

lemma conformalEDist_ge_of_not_mem_closedBall {X : Type*} [MetricSpace X] {ρ : X → ℝ}
    (hρ : IsConformalWeight ρ) {x y : X} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hball : ∀ z ∈ Metric.closedBall x r, c ≤ ρ z) (hy : r ≤ dist x y) :
    ENNReal.ofReal (c * r) ≤ conformalEDist ρ x y := by
  refine le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun hrect ↦ ENNReal.ofReal_le_ofReal ?_
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | r ≤ dist x (γ t)}
  have hdist_cont : ContinuousOn (fun t ↦ dist x (γ t)) (Icc 0 1) :=
    (continuous_const.dist continuous_id).continuousOn.comp hγ.continuousOn (mapsTo_image γ _)
  have hS_closed : IsClosed S := by
    rw [show S = Icc (0 : ℝ) 1 ∩ (fun t ↦ dist x (γ t)) ⁻¹' Ici r by ext t; simp [S]]
    exact hdist_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddBelow S := ⟨0, fun _ hw ↦ hw.1.1⟩; let t₀ := sInf S
  have ht₀_mem := hS_closed.csInf_mem ⟨1, right_mem_Icc.mpr zero_le_one, hγ.target ▸ hy⟩ hS_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ by
    have hge : r ≤ dist x (γ t₀) := ht₀_mem.2; rw [← h0, hγ.source, dist_self] at hge; linarith
  have hsub_ball : ∀ z ∈ γ '' Icc 0 t₀, z ∈ Metric.closedBall x r := by
    rintro _ ⟨t, ht, rfl⟩; rw [Metric.mem_closedBall, dist_comm]
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have _ : (𝓝[<] t₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht₀_pos⟩
      refine le_of_tendsto (((hdist_cont t₀ ht₀_mem.1).tendsto).mono_left
        (le_trans (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT ht₀_pos))
          (nhdsWithin_mono _ fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht₀_mem.1.2⟩))) ?_
      filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs; by_contra! hgt
      exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1.le, hs.2.le.trans ht₀_mem.1.2⟩, hgt.le⟩) hs.2
    · by_contra! hgt
      exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨ht.1, hlt.le.trans ht₀_mem.1.2⟩, hgt.le⟩) hlt
  have hlen_ge : r ≤ curveLength γ 0 t₀ := ht₀_mem.2.trans_eq (by rw [hγ.source]) |>.trans
    (dist_le_curveLength ht₀_mem.1.1 (hrect.mono le_rfl ht₀_mem.1.2))
  have hadd := pathIntegral_add ρ ht₀_mem.1.1 ht₀_mem.1.2 hγ.continuousOn hrect hρ.1.continuousOn
  have htail_nn := pathIntegral_nonneg ht₀_mem.1.2
    (hγ.continuousOn.mono (Icc_subset_Icc ht₀_mem.1.1 le_rfl))
    (hrect.mono ht₀_mem.1.1 le_rfl) fun z _ ↦ (hρ.2.1 z).le
  have hhead_ge := (mul_le_mul_of_nonneg_left hlen_ge hc.le).trans
    (const_mul_le_pathIntegral ht₀_mem.1.1
      (hγ.continuousOn.mono (Icc_subset_Icc le_rfl ht₀_mem.1.2))
      (hrect.mono le_rfl ht₀_mem.1.2) hρ.1.continuousOn fun z hz ↦ hball z (hsub_ball z hz))
  linarith

lemma conformalDist_pos_of_ne {X : Type*} [MetricSpace X] [TauCeti.IsLengthSpace X]
    {ρ : X → ℝ} (hρ : IsConformalWeight ρ) {x y : X} (hxy : x ≠ y) :
    0 < conformalDist ρ x y := by
  obtain ⟨r₀, hr₀, c, hc, hball⟩ := hρ.2.2 x
  let r := min r₀ (dist x y / 2); have hr_pos : 0 < r := lt_min hr₀ (half_pos (dist_pos.mpr hxy))
  have htoR := ENNReal.toReal_mono (conformalEDist_lt_top ρ x y).ne
    (conformalEDist_ge_of_not_mem_closedBall hρ hr_pos hc
      (fun z hz ↦ hball z (Metric.closedBall_subset_closedBall (min_le_left _ _) hz))
      ((min_le_right _ _).trans (half_le_self dist_nonneg)))
  rw [ENNReal.toReal_ofReal (mul_nonneg hc.le hr_pos.le), ← conformalDist_def] at htoR
  exact lt_of_lt_of_le (mul_pos hc hr_pos) htoR

/-- Conformal deformation `MetricSpace` instance on `ConformalDeformation ρ` for any
`IsConformalWeight ρ` on a length metric space $X$. -/
@[instance_reducible] noncomputable def ConformalDeformation.metricSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] {ρ : X → ℝ} (hρ : IsConformalWeight ρ) :
    MetricSpace (ConformalDeformation ρ) where
  dist x y := conformalDist ρ (toX x) (toX y)
  dist_self x := by simp [conformalDist_def, conformalEDist_self]
  dist_comm x y := by simp [conformalDist_def, conformalEDist_comm]
  dist_triangle x y z := by
    have hfin1 := (conformalEDist_lt_top ρ (toX x) (toX y)).ne
    have hfin2 := (conformalEDist_lt_top ρ (toX y) (toX z)).ne
    have htoR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
      (conformalEDist_triangle hρ.1 (fun w ↦ (hρ.2.1 w).le) (toX x) (toX y) (toX z))
    rwa [ENNReal.toReal_add hfin1 hfin2] at htoR
  edist x y := conformalEDist ρ (toX x) (toX y); edist_dist x y := by
    simp only [conformalDist_def,
      ENNReal.ofReal_toReal (conformalEDist_lt_top ρ (toX x) (toX y)).ne]
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    have hpos := conformalDist_pos_of_ne hρ (fun hxy ↦ hne (toX.injective hxy)); linarith

/-- Canonical `MetricSpace` instance on `ConformalDeformation (busemannDensity o ξ ε)` for any
Gromov hyperbolic length space. -/
noncomputable instance ConformalDeformation.instMetricSpaceBusemann {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X]
    (o : X) (ξ : Metric.GromovBoundary o) (ε : ℝ) :
    MetricSpace (ConformalDeformation (busemannDensity o ξ ε)) :=
  ConformalDeformation.metricSpace (isConformalWeight_busemannDensity o ξ ε)

@[simp, grind =] lemma ConformalDeformation.dist_eq {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] {ρ : X → ℝ} (hρ : IsConformalWeight ρ)
    (x y : ConformalDeformation ρ) :
    @dist (ConformalDeformation ρ) (ConformalDeformation.metricSpace hρ).toDist x y =
      conformalDist ρ (toX x) (toX y) := rfl

@[simp, grind =] lemma ConformalDeformation.dist_busemann_eq {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X]
    (o : X) (ξ : Metric.GromovBoundary o) (ε : ℝ)
    (x y : ConformalDeformation (busemannDensity o ξ ε)) :
    dist x y = conformalDist (busemannDensity o ξ ε) (toX x) (toX y) := rfl

/-- The identity map `ConformalDeformation.ofX : X ≃ₜ ConformalDeformation ρ` is a homeomorphism
whenever $X$ is a length space and $\rho$ is an `IsConformalWeight`. -/
noncomputable def ConformalDeformation.homeomorphOfIsLengthSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] {ρ : X → ℝ} (hρ : IsConformalWeight ρ) :
    let _ := ConformalDeformation.metricSpace hρ
    X ≃ₜ ConformalDeformation ρ := by
  let _ := ConformalDeformation.metricSpace hρ
  refine { toEquiv := ofX, continuous_toFun := ?_, continuous_invFun := ?_ }
  · rw [Metric.continuous_iff]; intro x ε hε; obtain ⟨δ₀, hδ₀, hball_hi⟩ :=
      Metric.continuousAt_iff.mp (hρ.1.continuousAt (x := x)) 1 zero_lt_one
    have hM_pos : 0 < ρ x + 1 := by linarith [hρ.2.1 x]
    let r := min (δ₀ / 2) (ε / (ρ x + 1))
    refine ⟨r, lt_min (half_pos hδ₀) (div_pos hε hM_pos), fun y hy ↦ ?_⟩; rw [dist_comm] at hy
    obtain ⟨γ, hγ, hvar⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal hy
    have hrect : IsRectifiableOn γ 0 1 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvar.le
    have hlen_lt : curveLength γ 0 1 < r := ENNReal.toReal_lt_of_lt_ofReal hvar
    have hρ_bound : ∀ z ∈ γ '' Icc 0 1, ρ z ≤ ρ x + 1 := by
      rintro _ ⟨t, ht, rfl⟩
      have hdist_t : dist (γ t) x < δ₀ := by
        have h1 : dist (γ t) x ≤ curveLength γ 0 t := by
          rw [dist_comm, ← hγ.source]; exact dist_le_curveLength ht.1 (hrect.mono le_rfl ht.2)
        have h2 : curveLength γ 0 t ≤ curveLength γ 0 1 := curveLength_mono hrect le_rfl ht.2
        have h3 : r ≤ δ₀ / 2 := min_le_left _ _
        linarith [half_lt_self hδ₀]
      have hsub : |ρ (γ t) - ρ x| ≤ 1 := by simpa only [Real.dist_eq] using (hball_hi hdist_t).le
      linarith [(abs_le.mp hsub).2]
    change conformalDist ρ (toX (ofX y)) (toX (ofX x)) < ε
    rw [toX_ofX, toX_ofX, conformalDist_def, conformalEDist_comm, ← conformalDist_def]
    exact (conformalDist_le_pathIntegral hγ hrect fun z _ ↦ (hρ.2.1 z).le).trans_lt
      ((pathIntegral_le_const_mul zero_le_one hγ.continuousOn hrect
        hρ.1.continuousOn hρ_bound).trans_lt ((mul_lt_mul_of_pos_left hlen_lt hM_pos).trans_le
          ((mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le).trans_eq
            (mul_div_cancel₀ ε hM_pos.ne'))))
  · rw [Metric.continuous_iff]; intro x ε hε; obtain ⟨r₀, hr₀, c, hc, hball⟩ := hρ.2.2 (toX x)
    let r := min r₀ (ε / 2); have hr_pos : 0 < r := lt_min hr₀ (half_pos hε)
    refine ⟨c * r, mul_pos hc hr_pos, fun y hy ↦ ?_⟩
    change conformalDist ρ (toX y) (toX x) < c * r at hy
    rw [conformalDist_def, conformalEDist_comm] at hy; by_contra! hge
    change ε ≤ dist (toX y) (toX x) at hge
    have htoR := ENNReal.toReal_mono (conformalEDist_lt_top ρ _ _).ne
      (conformalEDist_ge_of_not_mem_closedBall (y := toX y) hρ hr_pos hc
        (fun z hz ↦ hball z (Metric.closedBall_subset_closedBall (min_le_left _ _) hz))
        (by rw [dist_comm]; exact (min_le_right r₀ (ε / 2)).trans (by linarith)))
    rw [ENNReal.toReal_ofReal (mul_nonneg hc.le hr_pos.le)] at htoR; linarith

/-- The identity map `ConformalDeformation.ofX : X ≃ₜ ConformalDeformation ρ` is a homeomorphism
whenever $X$ is a geodesic space and $\rho$ is an `IsConformalWeight`. -/
noncomputable def ConformalDeformation.homeomorphOfIsGeodesicSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] {ρ : X → ℝ} (hρ : IsConformalWeight ρ) :
    let _ := ConformalDeformation.metricSpace hρ
    X ≃ₜ ConformalDeformation ρ := ConformalDeformation.homeomorphOfIsLengthSpace hρ

/-- Whenever $(X, d_X)$ is a proper length space and $\rho$ is an `IsConformalWeight`, the
conformal deformation `ConformalDeformation ρ` is locally compact. -/
theorem ConformalDeformation.locallyCompactSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] [ProperSpace X] {ρ : X → ℝ} (hρ : IsConformalWeight ρ) :
    let _ := ConformalDeformation.metricSpace hρ
    LocallyCompactSpace (ConformalDeformation ρ) := by
  let _ := ConformalDeformation.metricSpace hρ
  exact (ConformalDeformation.homeomorphOfIsLengthSpace hρ).symm.isOpenEmbedding.locallyCompactSpace

/-- Canonical `LocallyCompactSpace` instance on `ConformalDeformation (busemannDensity o ξ ε)`
when $X$ is a proper Gromov hyperbolic length space. -/
instance ConformalDeformation.instLocallyCompactSpaceBusemann {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] [ProperSpace X] [Metric.IsGromovHyperbolic X]
    (o : X) (ξ : Metric.GromovBoundary o) (ε : ℝ) :
    LocallyCompactSpace (ConformalDeformation (busemannDensity o ξ ε)) :=
  ConformalDeformation.locallyCompactSpace (isConformalWeight_busemannDensity o ξ ε)
lemma exists_mesh_refinement {X : Type*} [PseudoMetricSpace X] (η : ℝ → X)
    {a b δ : ℝ} (hδ : 0 < δ) (n₀ : ℕ) (v₀ : ℕ → ℝ) (hv₀_mono : Monotone v₀)
    (hv₀_mem : ∀ i ≤ n₀, v₀ i ∈ Icc a b) :
    ∃ (m : ℕ) (w : ℕ → ℝ), Monotone w ∧ w 0 = v₀ 0 ∧ w m = v₀ n₀ ∧
      (∀ j ≤ m, w j ∈ Icc a b) ∧ (∀ j < m, w (j + 1) - w j < δ) ∧
      (∑ i ∈ Finset.range n₀, dist (η (v₀ (i + 1))) (η (v₀ i))) ≤
        ∑ j ∈ Finset.range m, dist (η (w (j + 1))) (η (w j)) := by
  induction n₀ with
  | zero => exact ⟨0, fun _ ↦ v₀ 0, fun _ _ _ ↦ le_rfl, rfl, rfl,
      fun _ _ ↦ hv₀_mem 0 le_rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _), by simp⟩
  | succ k ih =>
    obtain ⟨m₁, w₁, hw₁_mono, hw₁_0, hw₁_end, hw₁_mem, hw₁_mesh, hw₁_sum⟩ :=
      ih (fun i hi ↦ hv₀_mem i (Nat.le_succ_of_le hi))
    let p := v₀ k; let q := v₀ (k + 1); have hpq : p ≤ q := hv₀_mono (Nat.le_succ k)
    let K : ℕ := ⌈(q - p) / δ⌉₊; have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    have hstep_lt : (q - p) / ((K + 1 : ℕ) : ℝ) < δ := by
      rw [div_lt_iff₀ hK1_pos]
      have h1 : q - p ≤ (K : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _); push_cast; nlinarith
    let bridge : ℕ → ℝ := fun r ↦ p + (r : ℝ) / ((K + 1 : ℕ) : ℝ) * (q - p)
    have hbridge_mono : Monotone bridge := fun r₁ r₂ hr ↦ by dsimp [bridge]; gcongr
    have hbridge_0 : bridge 0 = p := by simp [bridge]
    have hbridge_end : bridge (K + 1) = q := by
      dsimp [bridge]; rw [div_self hK1_pos.ne', one_mul, add_sub_cancel]
    let w : ℕ → ℝ := fun j ↦ if j ≤ m₁ then w₁ j else bridge (j - m₁)
    have hw_eq_left : ∀ j ≤ m₁, w j = w₁ j := fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h
    have hw_eq_right : ∀ r : ℕ, w (m₁ + r) = bridge r := fun r ↦ by
      rcases eq_or_ne r 0 with rfl | hr
      · rw [Nat.add_zero, hw_eq_left m₁ le_rfl, hw₁_end, hbridge_0]
      · dsimp [w]; rw [ite_eq_right_iff.mpr (by omega)]; congr 1; omega
    refine ⟨m₁ + (K + 1), w, ?_, by rw [hw_eq_left 0 (Nat.zero_le m₁), hw₁_0],
      by rw [hw_eq_right (K + 1), hbridge_end], ?_, ?_, ?_⟩
    · intro i j hij; by_cases hi : i ≤ m₁ <;> by_cases hj : j ≤ m₁
      · rw [hw_eq_left i hi, hw_eq_left j hj]; exact hw₁_mono hij
      · obtain ⟨r, rfl⟩ : ∃ r, j = m₁ + r := ⟨j - m₁, (Nat.add_sub_of_le (by omega)).symm⟩
        rw [hw_eq_left i hi, hw_eq_right]; exact (hw₁_mono hi).trans
          ((hw₁_end.trans hbridge_0.symm).le.trans (hbridge_mono (Nat.zero_le r)))
      · omega
      · obtain ⟨r₁, rfl⟩ : ∃ r, i = m₁ + r := ⟨i - m₁, (Nat.add_sub_of_le (by omega)).symm⟩
        obtain ⟨r₂, rfl⟩ : ∃ r, j = m₁ + r := ⟨j - m₁, (Nat.add_sub_of_le (by omega)).symm⟩
        rw [hw_eq_right, hw_eq_right]; exact hbridge_mono (by omega)
    · intro j hj; by_cases hjm : j ≤ m₁
      · rw [hw_eq_left j hjm]; exact hw₁_mem j hjm
      · obtain ⟨r, rfl⟩ : ∃ r, j = m₁ + r := ⟨j - m₁, (Nat.add_sub_of_le (by omega)).symm⟩
        rw [hw_eq_right]; exact ⟨(hv₀_mem k (Nat.le_succ k)).1.trans
            (hbridge_0.symm.trans_le (hbridge_mono (Nat.zero_le r))),
          (hbridge_mono (by omega)).trans (hbridge_end.le.trans (hv₀_mem (k + 1) le_rfl).2)⟩
    · intro j hj; by_cases hjm : j < m₁
      · rw [hw_eq_left j hjm.le, hw_eq_left (j + 1) hjm]; exact hw₁_mesh j hjm
      · obtain ⟨r, rfl⟩ : ∃ r, j = m₁ + r := ⟨j - m₁, (Nat.add_sub_of_le (by omega)).symm⟩
        rw [show m₁ + r + 1 = m₁ + (r + 1) by ring, hw_eq_right r, hw_eq_right (r + 1)]
        dsimp [bridge]; rwa [show p + ((r + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) * (q - p) -
          (p + (r : ℝ) / ((K + 1 : ℕ) : ℝ) * (q - p)) = (q - p) / ((K + 1 : ℕ) : ℝ) by
            push_cast; ring]
    · have hsum_split : (∑ j ∈ Finset.range (m₁ + (K + 1)), dist (η (w (j + 1))) (η (w j))) =
          (∑ j ∈ Finset.range m₁, dist (η (w₁ (j + 1))) (η (w₁ j))) +
            ∑ r ∈ Finset.range (K + 1), dist (η (bridge (r + 1))) (η (bridge r)) := by
        rw [Finset.sum_range_add]; congr 1
        · exact Finset.sum_congr rfl fun j hj ↦ by
            have hj_lt := Finset.mem_range.mp hj
            rw [hw_eq_left (j + 1) hj_lt, hw_eq_left j hj_lt.le]
        · exact Finset.sum_congr rfl fun r _ ↦ by
            rw [show m₁ + r + 1 = m₁ + (r + 1) by ring, hw_eq_right (r + 1), hw_eq_right r]
      have htail : dist (η (v₀ (k + 1))) (η (v₀ k)) ≤
          ∑ r ∈ Finset.range (K + 1), dist (η (bridge (r + 1))) (η (bridge r)) := by
        dsimp [p, q] at hbridge_0 hbridge_end; rw [dist_comm, ← hbridge_0, ← hbridge_end,
          Finset.sum_congr rfl fun r _ ↦ dist_comm (η (bridge (r + 1))) (η (bridge r))]
        exact dist_le_range_sum_dist (fun r ↦ η (bridge r)) (K + 1)
      rw [Finset.sum_range_succ (n := k), hsum_split]; linarith

open ConformalDeformation in
lemma curveLength_conformal_ge_of_isArclengthParam {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] {ρ : X → ℝ} (hρ : IsConformalWeight ρ)
    {η : ℝ → X} {L : ℝ} (hη : IsArclengthParam η L) (hrect' :
      @IsRectifiableOn (ConformalDeformation ρ)
        (ConformalDeformation.metricSpace hρ).toPseudoMetricSpace
        (@ofX X ρ ∘ η) 0 L) :
    pathIntegral ρ η 0 L ≤
      @curveLength (ConformalDeformation ρ)
        (ConformalDeformation.metricSpace hρ).toPseudoMetricSpace
        (@ofX X ρ ∘ η) 0 L := by
  let _ := ConformalDeformation.metricSpace hρ; rcases eq_or_lt_of_le hη.1 with rfl | hL_pos
  · simp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let K : Set X := η '' Icc 0 L
  have hK_comp : IsCompact K := isCompact_Icc.image_of_continuousOn hη.continuousOn
  have hK_ne : K.Nonempty := ⟨η 0, mem_image_of_mem η (left_mem_Icc.mpr hL_pos.le)⟩
  obtain ⟨x_max, _, hM_max⟩ := hK_comp.exists_isMaxOn hK_ne hρ.1.continuousOn
  obtain ⟨x_min, hx_min, hc_min⟩ := hK_comp.exists_isMinOn hK_ne hρ.1.continuousOn
  let M_max := ρ x_max; let c_min := ρ x_min; have hc_pos : 0 < c_min := hρ.2.1 x_min
  have hM_pos : 0 < M_max := lt_of_lt_of_le hc_pos (hM_max hx_min)
  let ε₁ := min (c_min / 2) (ε / (6 * L))
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hc_pos) (div_pos hε (by linarith))
  have hball_cover : ∀ x : K, ∃ r > 0, ∀ z ∈ Metric.ball (x : X) r, |ρ z - ρ x| < ε₁ / 2 :=
    fun x ↦ by
      obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp (hρ.1.continuousAt (x := (x : X)))
        (ε₁ / 2) (half_pos hε₁_pos)
      exact ⟨r, hr, fun z hz ↦ by simpa only [Real.dist_eq] using hball hz⟩
  choose r_pt hr_pos hr_bound using hball_cover
  obtain ⟨F, hF_cov⟩ := hK_comp.elim_finite_subcover
    (fun x : K ↦ Metric.ball (x : X) (r_pt x / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨y, hy⟩))⟩)
  have hF_ne : F.Nonempty := by
    obtain ⟨y, hy⟩ := hK_ne; obtain ⟨x, hxF, _⟩ := mem_iUnion₂.mp (hF_cov hy); exact ⟨x, hxF⟩
  let δ₀ := F.inf' hF_ne (fun x ↦ r_pt x / 2)
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hF_ne).mpr fun x _ ↦ half_pos (hr_pos x)
  have hball_lo : ∀ y ∈ K, ∀ z : X, dist z y ≤ δ₀ → ρ y - ε₁ ≤ ρ z := by
    intro y hy z hzy; obtain ⟨x, hxF, hyx⟩ := mem_iUnion₂.mp (hF_cov hy)
    have hδ₀_le : δ₀ ≤ r_pt x / 2 := Finset.inf'_le (fun w : K ↦ r_pt w / 2) hxF
    have h1 := abs_le.mp
      (hr_bound x y (Metric.ball_subset_ball (half_lt_self (hr_pos x)).le hyx)).le
    have h2 := abs_le.mp (hr_bound x z
      ((dist_triangle z y x).trans_lt (by rw [Metric.mem_ball] at hyx; linarith))).le; linarith
  obtain ⟨δ₁, hδ₁_pos, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hρ.1.continuousOn.comp hη.continuousOn (mapsTo_image η _))) ε₁ hε₁_pos
  let δ := min δ₀ δ₁; have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
  let η_err := ε / (3 * M_max); have hη_err_pos : 0 < η_err := div_pos hε (by linarith)
  obtain ⟨n₀, v₀, hv₀_mono, hv₀_mem, hv₀_sum⟩ : ∃ (n₀ : ℕ) (v₀ : ℕ → ℝ),
      Monotone v₀ ∧ (∀ i ≤ n₀, v₀ i ∈ Icc 0 L) ∧
      L - η_err ≤ ∑ i ∈ Finset.range n₀, dist (η (v₀ (i + 1))) (η (v₀ i)) := by
    by_cases hL_le : L ≤ η_err
    · exact ⟨0, fun _ ↦ 0, fun _ _ _ ↦ le_rfl, fun _ _ ↦ left_mem_Icc.mpr hL_pos.le,
        by simp; linarith⟩
    · push Not at hL_le; have hlt : ENNReal.ofReal (L - η_err) < eVariationOn η (Icc 0 L) := by
        rw [hη.2.2 0 (left_mem_Icc.mpr hL_pos.le) L (right_mem_Icc.mpr hL_pos.le) hL_pos.le,
          sub_zero]; exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (by linarith)
      rw [eVariationOn] at hlt; obtain ⟨⟨n₀, v₀, hv₀_mono, hv₀_mem⟩, hsum_lt⟩ := lt_iSup_iff.mp hlt
      refine ⟨n₀, v₀, hv₀_mono, fun i _ ↦ hv₀_mem i, ?_⟩
      have htoR := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun _ _ ↦ edist_ne_top _ _) hsum_lt.le
      rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_sum fun _ _ ↦ edist_ne_top _ _]
        at htoR; simpa only [dist_edist] using htoR
  obtain ⟨m, w, hw_mono, _, _, hw_mem, hw_mesh, hw_sum⟩ :=
    exists_mesh_refinement η hδ_pos n₀ v₀ hv₀_mono hv₀_mem
  have hstep : ∀ j ∈ Finset.range m,
      (∫ t in (w j)..(w (j + 1)), ρ (η t)) -
        dist (ofX (ρ := ρ) (η (w (j + 1)))) (ofX (ρ := ρ) (η (w j))) ≤
      M_max * ((w (j + 1) - w j) - dist (η (w j)) (η (w (j + 1)))) +
        2 * ε₁ * (w (j + 1) - w j) := by
    intro j hj; have hj_lt := Finset.mem_range.mp hj
    have hwj := hw_mem j hj_lt.le; have hwj1 := hw_mem (j + 1) hj_lt
    have hw_le : w j ≤ w (j + 1) := hw_mono (Nat.le_succ j)
    let r_j := dist (η (w j)) (η (w (j + 1))); have hr_j_le : r_j ≤ w (j + 1) - w j := by
      have hlip := hη.dist_le hwj hwj1; rwa [abs_of_nonpos (sub_nonpos.mpr hw_le), neg_sub] at hlip
    have hdρ_ge : (ρ (η (w j)) - ε₁) * r_j ≤
        dist (ofX (ρ := ρ) (η (w (j + 1)))) (ofX (ρ := ρ) (η (w j))) := by
      rw [dist_comm]; change (ρ (η (w j)) - ε₁) * r_j ≤ conformalDist ρ (η (w j)) (η (w (j + 1)))
      rcases eq_or_lt_of_le (dist_nonneg (x := η (w j)) (y := η (w (j + 1)))) with hr0 | hr_pos
      · dsimp [r_j]; rw [← hr0, mul_zero]; exact conformalDist_nonneg _ _ _
      · have hε₁_c : ε₁ ≤ c_min / 2 := min_le_left _ _
        have hmin_j : c_min ≤ ρ (η (w j)) := hc_min (mem_image_of_mem η hwj)
        have hc_j : 0 < ρ (η (w j)) - ε₁ := by linarith
        have htoR := ENNReal.toReal_mono (conformalEDist_lt_top ρ _ _).ne
          (conformalEDist_ge_of_not_mem_closedBall hρ hr_pos hc_j
            (fun z hz ↦ hball_lo _ (mem_image_of_mem η hwj) z ((Metric.mem_closedBall.mp hz).trans
              (hr_j_le.trans ((hw_mesh j hj_lt).le.trans (min_le_left _ _))))) le_rfl)
        rwa [ENNReal.toReal_ofReal (mul_nonneg hc_j.le hr_pos.le)] at htoR
    have hint_j : ∫ t in (w j)..(w (j + 1)), ρ (η t) ≤ (ρ (η (w j)) + ε₁) * (w (j + 1) - w j) := by
      have hmono := intervalIntegral.integral_mono_on hw_le
        ((hρ.1.continuousOn.comp (hη.continuousOn.mono (Icc_subset_Icc hwj.1 hwj1.2))
          (mapsTo_image η _)).intervalIntegrable_of_Icc hw_le)
        (intervalIntegrable_const (μ := volume) (c := ρ (η (w j)) + ε₁)) fun t ht ↦ by
          have hdist_t : dist t (w j) < δ₁ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            linarith [ht.2, hw_mesh j hj_lt, min_le_right δ₀ δ₁]
          have hsub : |ρ (η t) - ρ (η (w j))| ≤ ε₁ := by
            simpa only [Function.comp_apply, Real.dist_eq] using
              (hunif t ⟨hwj.1.trans ht.1, ht.2.trans hwj1.2⟩ (w j) hwj hdist_t).le
          dsimp only [Function.comp_apply]; linarith [(abs_le.mp hsub).2]
      rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
    have hρ_max : ρ (η (w j)) ≤ M_max := hM_max (mem_image_of_mem η hwj)
    have hgap_nn : 0 ≤ (w (j + 1) - w j) - r_j := sub_nonneg.mpr hr_j_le; nlinarith
  have hsum_r : L - η_err ≤ ∑ j ∈ Finset.range m, dist (η (w j)) (η (w (j + 1))) := by
    rw [Finset.sum_congr rfl fun _ _ ↦ dist_comm _ _]; linarith [hv₀_sum, hw_sum]
  have hw_sub := Finset.sum_range_sub (fun j ↦ w j) m
  have hsum_w : (∑ j ∈ Finset.range m, (w (j + 1) - w j)) ≤ L := by
    linarith [(hw_mem 0 (Nat.zero_le m)).1, (hw_mem m le_rfl).2]
  have htails : w 0 + (L - w m) ≤ η_err := by
    have hr_le_w : ∑ j ∈ Finset.range m, dist (η (w j)) (η (w (j + 1))) ≤
        ∑ j ∈ Finset.range m, (w (j + 1) - w j) := Finset.sum_le_sum fun j hj ↦ by
      have hj_lt := Finset.mem_range.mp hj
      have hlip := hη.dist_le (hw_mem j hj_lt.le) (hw_mem (j + 1) hj_lt)
      rwa [abs_of_nonpos (sub_nonpos.mpr (hw_mono (Nat.le_succ j))), neg_sub] at hlip
    linarith
  have hpath_le : pathIntegral ρ η 0 L ≤
      (∑ j ∈ Finset.range m, ∫ t in (w j)..(w (j + 1)), ρ (η t)) + M_max * η_err := by
    have h0m : w 0 ≤ w m := hw_mono (Nat.zero_le m)
    have hw0 := hw_mem 0 (Nat.zero_le m); have hwm := hw_mem m le_rfl
    have hadd1 := pathIntegral_add ρ hw0.1 h0m (hη.continuousOn.mono (Icc_subset_Icc le_rfl hwm.2))
      (hη.isRectifiableOn (left_mem_Icc.mpr hL_pos.le) hwm hwm.1) hρ.1.continuousOn
    have hadd2 := pathIntegral_add ρ (hw0.1.trans h0m) hwm.2 hη.continuousOn
      (hη.isRectifiableOn (left_mem_Icc.mpr hL_pos.le) (right_mem_Icc.mpr hL_pos.le) hL_pos.le)
      hρ.1.continuousOn; have hle1 : pathIntegral ρ η 0 (w 0) ≤ M_max * w 0 := by
      simpa only [hη.curveLength_eq (left_mem_Icc.mpr hL_pos.le) hw0 hw0.1, sub_zero] using
        pathIntegral_le_const_mul hw0.1 (hη.continuousOn.mono (Icc_subset_Icc le_rfl hw0.2))
          (hη.isRectifiableOn (left_mem_Icc.mpr hL_pos.le) hw0 hw0.1) hρ.1.continuousOn
          fun z hz ↦ hM_max ((image_mono (Icc_subset_Icc le_rfl hw0.2)) hz)
    have hle2 : pathIntegral ρ η (w m) L ≤ M_max * (L - w m) := by
      simpa only [hη.curveLength_eq hwm (right_mem_Icc.mpr hL_pos.le) hwm.2] using
        pathIntegral_le_const_mul hwm.2 (hη.continuousOn.mono (Icc_subset_Icc hwm.1 le_rfl))
          (hη.isRectifiableOn hwm (right_mem_Icc.mpr hL_pos.le) hwm.2) hρ.1.continuousOn
          fun z hz ↦ hM_max ((image_mono (Icc_subset_Icc hwm.1 le_rfl)) hz)
    have hmid : pathIntegral ρ η (w 0) (w m) =
        ∑ j ∈ Finset.range m, ∫ t in (w j)..(w (j + 1)), ρ (η t) := by
      rw [pathIntegral_eq_integral_of_isArclengthParam ρ hη hw0.1 h0m hwm.2,
        integral_sum_adjacent (f := fun t ↦ ρ (η t)) ((hρ.1.continuousOn.comp hη.continuousOn
          (mapsTo_image η _)).intervalIntegrable_of_Icc hL_pos.le) m w hw_mono hw_mem]
    have : M_max * w 0 + M_max * (L - w m) ≤ M_max * η_err :=
      (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left htails hM_pos.le); linarith
  have hsum_dρ : (∑ j ∈ Finset.range m,
      dist (ofX (ρ := ρ) (η (w (j + 1)))) (ofX (ρ := ρ) (η (w j)))) ≤
      curveLength (ofX (ρ := ρ) ∘ η) 0 L := by
    have hed_le : (∑ j ∈ Finset.range m,
        edist (ofX (ρ := ρ) (η (w (j + 1)))) (ofX (ρ := ρ) (η (w j)))) ≤
        eVariationOn (ofX (ρ := ρ) ∘ η) (Icc 0 L) := by
      have hed_eq : (∑ j ∈ Finset.range m,
          edist (ofX (ρ := ρ) (η (w (j + 1)))) (ofX (ρ := ρ) (η (w j)))) =
          ∑ j ∈ Finset.range m,
            edist ((ofX (ρ := ρ) ∘ η) (w (min (j + 1) m))) ((ofX (ρ := ρ) ∘ η) (w (min j m))) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj_lt := Finset.mem_range.mp hj
          simp only [Function.comp_apply, Nat.min_eq_left (Nat.succ_le_of_lt hj_lt),
            Nat.min_eq_left hj_lt.le]
      rw [hed_eq, eVariationOn]
      exact le_iSup_of_le ⟨m, ⟨fun i ↦ w (min i m), fun _ _ hij ↦ hw_mono (min_le_min_right m hij),
        fun i ↦ hw_mem (min i m) (Nat.min_le_right i m)⟩⟩ le_rfl
    have htoR := ENNReal.toReal_mono (isRectifiableOn_iff.mp hrect') hed_le
    rw [ENNReal.toReal_sum fun _ _ ↦ edist_ne_top _ _, ← curveLength_def] at htoR
    simpa only [@dist_edist (ConformalDeformation ρ)
      (ConformalDeformation.metricSpace hρ).toPseudoMetricSpace] using htoR
  have hsum_all := Finset.sum_le_sum hstep
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib] at hsum_all; have hε₁_le : ε₁ ≤ ε / (6 * L) := min_le_right _ _
  have hε₁_bound : 2 * ε₁ * L ≤ ε / 3 := by
    calc 2 * ε₁ * L ≤ 2 * (ε / (6 * L)) * L := by nlinarith
      _ = ε / 3 := by field_simp; norm_num
  have hgap_tot : (∑ j ∈ Finset.range m, (w (j + 1) - w j)) -
      ∑ j ∈ Finset.range m, dist (η (w j)) (η (w (j + 1))) ≤ η_err := by linarith
  have hterm1 : M_max * ((∑ j ∈ Finset.range m, (w (j + 1) - w j)) -
      ∑ j ∈ Finset.range m, dist (η (w j)) (η (w (j + 1)))) ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left hgap_tot hM_pos.le).trans_eq (by dsimp [η_err]; field_simp)
  have hterm2 : 2 * ε₁ * (∑ j ∈ Finset.range m, (w (j + 1) - w j)) ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left hsum_w (by linarith)).trans hε₁_bound
  have hterm3 : M_max * η_err = ε / 3 := by dsimp [η_err]; field_simp
  linarith

/-- Inner length identity: for any continuous rectifiable curve $\gamma$ on $[a, b]$ in a length
metric space $(X, d_X)$ and any conformal weight $\rho$, the pushforward curve in
`ConformalDeformation ρ` is rectifiable and has length equal to $\int_\gamma \rho \, ds$. -/
theorem ConformalDeformation.curveLength_eq_pathIntegral {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] {ρ : X → ℝ} (hρ : IsConformalWeight ρ)
    {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b))
    (hrect : IsRectifiableOn γ a b) :
    let _ := ConformalDeformation.metricSpace hρ
    IsRectifiableOn (ofX (ρ := ρ) ∘ γ) a b ∧
      curveLength (ofX (ρ := ρ) ∘ γ) a b = pathIntegral ρ γ a b := by
  let _ := ConformalDeformation.metricSpace hρ
  have hvar_le : eVariationOn (ofX (ρ := ρ) ∘ γ) (Icc a b) ≤
      ENNReal.ofReal (pathIntegral ρ γ a b) := by
    dsimp only [eVariationOn]; refine iSup_le fun ⟨n, u, hu, hmem⟩ ↦ ?_
    have hind : ∀ k ≤ n, (∑ i ∈ Finset.range k,
        edist ((ofX (ρ := ρ) ∘ γ) (u (i + 1))) ((ofX (ρ := ρ) ∘ γ) (u i))) ≤
        ENNReal.ofReal (pathIntegral ρ γ (u 0) (u k)) := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]; have huk := hmem k; have huk1 := hmem (k + 1)
        have hu0k := hu (Nat.zero_le k); have hukk1 := hu (Nat.le_succ k)
        let φ : ℝ → ℝ := fun t ↦ (u (k + 1) - u k) * t + u k
        have hφ_mono : MonotoneOn φ (Icc 0 1) := fun s _ t _ hst ↦ by dsimp [φ]; gcongr
        have him : φ '' Icc 0 1 = Icc (u k) (u (k + 1)) := by
          simpa [φ] using image_affine_Icc (c := u (k + 1) - u k) (d := u k) (by linarith)
            zero_le_one
        have hφ_cont : ContinuousOn φ (Icc 0 1) := (continuousOn_affine _ _).mono (subset_univ _)
        have hed_step : edist ((ofX (ρ := ρ) ∘ γ) (u (k + 1))) ((ofX (ρ := ρ) ∘ γ) (u k)) ≤
            ENNReal.ofReal (pathIntegral ρ γ (u k) (u (k + 1))) := by
          rw [edist_comm, ← pathIntegral_comp_monotoneOn ρ γ zero_le_one hφ_mono hφ_cont him
            (hcont.mono (Icc_subset_Icc huk.1 huk1.2)) (hrect.mono huk.1 huk1.2)]
          refine conformalEDist_le_ofReal_pathIntegral ρ
            ⟨(hcont.mono (Icc_subset_Icc huk.1 huk1.2)).comp hφ_cont
              (mapsTo_iff_image_subset.mpr him.subset), by simp [φ], by simp [φ]⟩ ?_
          rw [isRectifiableOn_iff, eVariationOn.comp_eq_of_monotoneOn γ φ hφ_mono, him]
          exact isRectifiableOn_iff.mp (hrect.mono huk.1 huk1.2)
        exact (add_le_add (ih (Nat.le_of_lt hk)) hed_step).trans_eq
          (by rw [← ENNReal.ofReal_add (pathIntegral_nonneg hu0k
                (hcont.mono (Icc_subset_Icc (hmem 0).1 huk.2))
                (hrect.mono (hmem 0).1 huk.2) fun z _ ↦ (hρ.2.1 z).le)
              (pathIntegral_nonneg hukk1 (hcont.mono (Icc_subset_Icc huk.1 huk1.2))
                (hrect.mono huk.1 huk1.2) fun z _ ↦ (hρ.2.1 z).le),
              pathIntegral_add ρ hu0k hukk1 (hcont.mono (Icc_subset_Icc (hmem 0).1 huk1.2))
                (hrect.mono (hmem 0).1 huk1.2) hρ.1.continuousOn])
    exact (hind n le_rfl).trans (ENNReal.ofReal_le_ofReal
      (pathIntegral_subinterval_le hρ.1 (fun z ↦ (hρ.2.1 z).le) (hmem 0).1 (hu (Nat.zero_le n))
        (hmem n).2 hcont hrect))
  have hrect' : IsRectifiableOn (ofX (ρ := ρ) ∘ γ) a b :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvar_le
  refine ⟨hrect', le_antisymm (ENNReal.toReal_le_of_le_ofReal
    (pathIntegral_nonneg hab hcont hrect fun z _ ↦ (hρ.2.1 z).le) hvar_le) ?_⟩
  let L := curveLength γ a b; let γ_arc := arclengthParamOf γ a b
  obtain ⟨harc, _, _, _⟩ := isArclengthParam_arclengthParamOf hab hcont hrect
  let s : ℝ → ℝ := fun t ↦ curveLength γ a t
  have hs_mono : MonotoneOn s (Icc a b) := fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦
    curveLength_mono (b := a) (hrect.mono le_rfl ht₂.2) le_rfl ht₁₂
  have hs_im : s '' Icc a b = Icc 0 L := by
    have hsa : s a = 0 := curveLength_self γ a; have hsb : s b = L := rfl
    have hiv := intermediate_value_Icc hab (continuousOn_curveLength_from hcont hrect)
    change Icc (s a) (s b) ⊆ s '' Icc a b at hiv; rw [hsa, hsb] at hiv
    refine le_antisymm ?_ hiv
    rintro y ⟨t, ht, rfl⟩; exact ⟨curveLength_nonneg γ a t, curveLength_mono hrect le_rfl ht.2⟩
  have hreparam : EqOn ((ofX (ρ := ρ) ∘ γ_arc) ∘ s) (ofX (ρ := ρ) ∘ γ) (Icc a b) := fun t ht ↦ by
    have hst : s t ∈ Icc 0 L := ⟨curveLength_nonneg γ a t, curveLength_mono hrect le_rfl ht.2⟩
    obtain ⟨hinv, _⟩ := arclengthInv_spec hab hcont hrect
    exact congrArg ofX (eq_of_curveLength_from_eq hrect (hinv _ hst).1 ht (hinv _ hst).2)
  have hlen_arc : curveLength (ofX (ρ := ρ) ∘ γ_arc) 0 L = curveLength (ofX (ρ := ρ) ∘ γ) a b := by
    rw [← curveLength_comp_monotoneOn (ofX (ρ := ρ) ∘ γ_arc) hs_mono hs_im,
      curveLength_def, curveLength_def, eVariationOn.congr hreparam]
  have hrect_arc : IsRectifiableOn (ofX (ρ := ρ) ∘ γ_arc) 0 L := by
    have h1 : eVariationOn ((ofX (ρ := ρ) ∘ γ_arc) ∘ s) (Icc a b) ≠ ⊤ := by
      rw [eVariationOn.congr hreparam]; exact isRectifiableOn_iff.mp hrect'
    rw [eVariationOn.comp_eq_of_monotoneOn (ofX (ρ := ρ) ∘ γ_arc) s hs_mono, hs_im] at h1
    exact isRectifiableOn_iff.mpr h1
  have hpi_arc : pathIntegral ρ γ a b = pathIntegral ρ γ_arc 0 L :=
    (pathIntegral_eq_integral_of_isArclengthParam ρ harc le_rfl harc.nonneg le_rfl).symm
  rw [← hlen_arc, hpi_arc]
  exact curveLength_conformal_ge_of_isArclengthParam hρ harc hrect_arc

/-- `ConformalDeformation ρ` is a length space (`TauCeti.IsLengthSpace`) whenever $(X, d_X)$ is
a length space and $\rho$ is an `IsConformalWeight`. -/
theorem ConformalDeformation.isLengthSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] {ρ : X → ℝ} (hρ : IsConformalWeight ρ) :
    let _ := ConformalDeformation.metricSpace hρ
    TauCeti.IsLengthSpace (ConformalDeformation ρ) := by
  let _ := ConformalDeformation.metricSpace hρ
  refine TauCeti.IsLengthSpace.of_exists_eVariationOn_lt fun x y c hc ↦ ?_
  change conformalEDist ρ (toX x) (toX y) < c at hc
  obtain ⟨γ, h₁⟩ := iInf_lt_iff.mp hc; obtain ⟨hγ, h₂⟩ := iInf_lt_iff.mp h₁
  obtain ⟨hrect, hlt⟩ := iInf_lt_iff.mp h₂; obtain ⟨hrect', hlen'⟩ :=
    ConformalDeformation.curveLength_eq_pathIntegral hρ zero_le_one hγ.continuousOn hrect
  refine ⟨ofX (ρ := ρ) ∘ γ, ⟨(ConformalDeformation.homeomorphOfIsLengthSpace hρ).continuous
    |>.comp_continuousOn hγ.continuousOn, congrArg ofX hγ.source, congrArg ofX hγ.target⟩, ?_⟩
  rw [← hrect'.ofReal_curveLength, hlen']; exact hlt

/-- Canonical `TauCeti.IsLengthSpace` instance on `ConformalDeformation (busemannDensity o ξ ε)`
when $X$ is a Gromov hyperbolic length space. -/
instance ConformalDeformation.instIsLengthSpaceBusemann {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X]
    (o : X) (ξ : Metric.GromovBoundary o) (ε : ℝ) :
    TauCeti.IsLengthSpace (ConformalDeformation (busemannDensity o ξ ε)) :=
  ConformalDeformation.isLengthSpace (isConformalWeight_busemannDensity o ξ ε)

end ConformalMetric

/-! ### Path and Ray Discretization Estimates -/

section PathDiscretization

lemma harnack_two_step {X : Type*} [PseudoMetricSpace X] {ρ : X → ℝ} {C : ℝ}
    (hρ : IsHarnackDensity ρ C) {x m y : X} (hxm : dist x m ≤ 1) (hym : dist y m ≤ 1) :
    (C ^ 2)⁻¹ * ρ y ≤ ρ x ∧ ρ x ≤ C ^ 2 * ρ y := by
  have hC : 0 < C := zero_lt_one.trans_le hρ.1; have hC2 : 0 < C ^ 2 := pow_pos hC 2
  obtain ⟨hxm_lo, hxm_hi⟩ := hρ.2.2 x m hxm; obtain ⟨hym_lo, hym_hi⟩ := hρ.2.2 y m hym
  have hm_le_Cy : ρ m ≤ C * ρ y := by
    have := mul_le_mul_of_nonneg_left hym_lo hC.le
    rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at this
  have hm_le_Cx : ρ m ≤ C * ρ x := by
    have := mul_le_mul_of_nonneg_left hxm_lo hC.le
    rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at this
  have hy_le : ρ y ≤ C ^ 2 * ρ x :=
    (hym_hi.trans (mul_le_mul_of_nonneg_left hm_le_Cx hC.le)).trans_eq (by ring)
  refine ⟨?_, (hxm_hi.trans (mul_le_mul_of_nonneg_left hm_le_Cy hC.le)).trans_eq (by ring)⟩
  have := mul_le_mul_of_nonneg_left hy_le (inv_nonneg.mpr hC2.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hC2.ne', one_mul] at this

lemma harnack_nat_step {X : Type*} [PseudoMetricSpace X] {ρ : X → ℝ} {C : ℝ}
    (hρ : IsHarnackDensity ρ C) {γ : ℝ → X} {L : ℝ} (hγ : IsArclengthParam γ L) :
    ∀ (m : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) L → t ≤ (m : ℝ) →
      (C ^ m)⁻¹ * ρ (γ 0) ≤ ρ (γ t) ∧ ρ (γ t) ≤ C ^ m * ρ (γ 0) := by
  have hC : 0 < C := zero_lt_one.trans_le hρ.1; intro m; induction m with
  | zero => intro t ht htm; obtain rfl : t = 0 := le_antisymm (by simpa using htm) ht.1; simp
  | succ k ih =>
    intro t ht htm; by_cases htk : t ≤ (k : ℝ)
    · obtain ⟨hlo, hhi⟩ := ih ht htk
      have hpow_le : C ^ k ≤ C ^ (k + 1) := pow_le_pow_right₀ hρ.1 (Nat.le_succ k)
      exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hC k) hpow_le)
          (hρ.2.1 _).le).trans hlo, hhi.trans (mul_le_mul_of_nonneg_right hpow_le (hρ.2.1 _).le)⟩
    · push Not at htk
      have hk_mem : (k : ℝ) ∈ Icc (0 : ℝ) L := ⟨Nat.cast_nonneg k, htk.le.trans ht.2⟩
      obtain ⟨hlo_k, hhi_k⟩ := ih hk_mem le_rfl
      have hdist : dist (γ t) (γ (k : ℝ)) ≤ 1 := by
        have hlip := hγ.dist_le ht hk_mem; rw [abs_of_nonneg (sub_nonneg.mpr htk.le)] at hlip
        push_cast at htm; linarith
      obtain ⟨hstep_lo, hstep_hi⟩ := hρ.2.2 (γ t) (γ (k : ℝ)) hdist
      refine ⟨((by rw [pow_succ', mul_inv, mul_assoc] :
          (C ^ (k + 1))⁻¹ * ρ (γ 0) = C⁻¹ * ((C ^ k)⁻¹ * ρ (γ 0))).trans_le
          (mul_le_mul_of_nonneg_left hlo_k (inv_nonneg.mpr hC.le))).trans hstep_lo,
        (hstep_hi.trans (mul_le_mul_of_nonneg_left hhi_k hC.le)).trans_eq
          (by rw [pow_succ', mul_assoc])⟩

/-- Discretization of path integrals along long arclength-parametrized curves: if $\rho$ satisfies
the unit-step Harnack inequality with constant $C \ge 1$ and $\gamma : [0, L] \to X$ is
parametrized by arclength with $N \le L < N + 1$ ($N \ge 1$) and $q = L / N$, then
$(2 C^2)^{-1} \sum_{i=0}^{N-1} \rho(\gamma(iq)) \le \int_\gamma \rho \, ds \le
2 C^2 \sum_{i=0}^{N-1} \rho(\gamma(iq))$. -/
theorem pathIntegral_harnack_discretize {X : Type*} [PseudoMetricSpace X] {ρ : X → ℝ} {C : ℝ}
    (hρ : IsHarnackDensity ρ C) (hcont : Continuous ρ) {γ : ℝ → X} {L : ℝ}
    (hγ : IsArclengthParam γ L) (hL1 : 1 ≤ L) {N : ℕ} (hN1 : 1 ≤ N)
    (hNL : (N : ℝ) ≤ L) (hLN : L < (N : ℝ) + 1) :
    let q : ℝ := L / (N : ℝ)
    (2 * C ^ 2)⁻¹ * ∑ i ∈ Finset.range N, ρ (γ ((i : ℝ) * q)) ≤ pathIntegral ρ γ 0 L ∧
      pathIntegral ρ γ 0 L ≤ (2 * C ^ 2) * ∑ i ∈ Finset.range N, ρ (γ ((i : ℝ) * q)) := by
  intro q; have hC : 0 < C := zero_lt_one.trans_le hρ.1; have hC2 : 0 < C ^ 2 := pow_pos hC 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN1)
  have hq_ge : 1 ≤ q := (one_le_div hN_pos).mpr hNL; have hq_le : q ≤ 2 := by
    rw [div_le_iff₀ hN_pos]; have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1; linarith
  have hpt_L : ∀ k ≤ N, (k : ℝ) * q ∈ Icc 0 L := fun k hk ↦
    ⟨mul_nonneg (Nat.cast_nonneg k) (by linarith), ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
      (by linarith)).trans_eq (mul_div_cancel₀ L hN_pos.ne'))⟩
  have hstep : ∀ i ∈ Finset.range N,
      (2 * C ^ 2)⁻¹ * ρ (γ ((i : ℝ) * q)) ≤
        ∫ t in ((i : ℝ) * q)..(((i + 1 : ℕ) : ℝ) * q), ρ (γ t) ∧
      (∫ t in ((i : ℝ) * q)..(((i + 1 : ℕ) : ℝ) * q), ρ (γ t)) ≤
        (2 * C ^ 2) * ρ (γ ((i : ℝ) * q)) := by
    intro i hi; have hi_lt := Finset.mem_range.mp hi
    let a_i := (i : ℝ) * q; let b_i := ((i + 1 : ℕ) : ℝ) * q; let m_i := (a_i + b_i) / 2
    have hab_i : a_i ≤ b_i := by dsimp [a_i, b_i]; push_cast; nlinarith
    have ha_mem := hpt_L i hi_lt.le; have hb_mem := hpt_L (i + 1) hi_lt
    have hm_mem_L : m_i ∈ Icc 0 L :=
      ⟨by dsimp [m_i]; linarith [ha_mem.1, hb_mem.1], by dsimp [m_i]; linarith [ha_mem.2, hb_mem.2]⟩
    have ha_m_dist : dist (γ a_i) (γ m_i) ≤ 1 := by
      have hlip := hγ.dist_le ha_mem hm_mem_L; rw [abs_of_nonpos (by dsimp [m_i]; linarith)] at hlip
      have : m_i - a_i = q / 2 := by dsimp [m_i, a_i, b_i]; push_cast; ring
      linarith
    have hpt_bounds : ∀ t ∈ Icc a_i b_i,
        (C ^ 2)⁻¹ * ρ (γ a_i) ≤ ρ (γ t) ∧ ρ (γ t) ≤ C ^ 2 * ρ (γ a_i) := fun t ht ↦ by
      have ht_m_dist : dist (γ t) (γ m_i) ≤ 1 := by
        have hlip := hγ.dist_le ⟨ha_mem.1.trans ht.1, ht.2.trans hb_mem.2⟩ hm_mem_L
        have habs : |t - m_i| ≤ q / 2 := abs_le.mpr
          ⟨by dsimp [m_i, a_i, b_i] at *; push_cast at *; linarith [ht.1],
           by dsimp [m_i, a_i, b_i] at *; push_cast at *; linarith [ht.2]⟩; linarith
      exact harnack_two_step hρ ht_m_dist ha_m_dist
    have hint_sub : IntervalIntegrable (fun t ↦ ρ (γ t)) volume a_i b_i :=
      (hcont.continuousOn.comp (hγ.continuousOn.mono (Icc_subset_Icc ha_mem.1 hb_mem.2))
        (mapsTo_image γ _)).intervalIntegrable_of_Icc hab_i
    have hlen_sub : b_i - a_i = q := by dsimp [a_i, b_i]; push_cast; ring
    have hlo_int : q * ((C ^ 2)⁻¹ * ρ (γ a_i)) ≤ ∫ t in a_i..b_i, ρ (γ t) := by
      simpa only [intervalIntegral.integral_const, smul_eq_mul, hlen_sub] using
        intervalIntegral.integral_mono_on hab_i intervalIntegrable_const hint_sub
          fun t ht ↦ (hpt_bounds t ht).1
    have hhi_int : (∫ t in a_i..b_i, ρ (γ t)) ≤ q * (C ^ 2 * ρ (γ a_i)) := by
      simpa only [intervalIntegral.integral_const, smul_eq_mul, hlen_sub] using
        intervalIntegral.integral_mono_on hab_i hint_sub intervalIntegrable_const
          fun t ht ↦ (hpt_bounds t ht).2
    refine ⟨((by rw [mul_inv, mul_assoc] :
        (2 * C ^ 2)⁻¹ * ρ (γ a_i) = 2⁻¹ * ((C ^ 2)⁻¹ * ρ (γ a_i))).trans_le
        (mul_le_mul_of_nonneg_right (by linarith)
          (mul_nonneg (inv_nonneg.mpr hC2.le) (hρ.2.1 _).le))).trans hlo_int,
      (hhi_int.trans (mul_le_mul_of_nonneg_right hq_le
        (mul_nonneg hC2.le (hρ.2.1 _).le))).trans_eq (by ring)⟩
  have hsum_int : (∑ i ∈ Finset.range N, ∫ t in ((i : ℝ) * q)..(((i + 1 : ℕ) : ℝ) * q), ρ (γ t)) =
      pathIntegral ρ γ 0 L := by
    rw [pathIntegral_eq_integral_of_isArclengthParam ρ hγ le_rfl (by linarith) le_rfl,
      integral_sum_adjacent (f := fun t ↦ ρ (γ t)) ((hcont.continuousOn.comp hγ.continuousOn
        (mapsTo_image γ _)).intervalIntegrable_of_Icc (by linarith)) N (fun k ↦ (k : ℝ) * q)
        (fun a b hab ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (by linarith)) hpt_L]
    simp [q, mul_div_cancel₀ L hN_pos.ne']
  have hsum_lo := Finset.sum_le_sum fun i hi ↦ (hstep i hi).1
  have hsum_hi := Finset.sum_le_sum fun i hi ↦ (hstep i hi).2
  rw [← Finset.mul_sum, hsum_int] at hsum_lo
  rw [hsum_int, ← Finset.mul_sum] at hsum_hi; exact ⟨hsum_lo, hsum_hi⟩

/-- Short-curve comparison estimate: if $\rho$ satisfies the unit-step Harnack inequality with
constant $C \ge 1$ and $\gamma : [0, L] \to X$ is parametrized by arclength with $L \le Q$ and
$1 \le Q$, then
$C^{-(Q + 1)} L \rho(\gamma(0)) \le \int_\gamma \rho \, ds \le C^{Q + 1} L \rho(\gamma(0))$. -/
theorem pathIntegral_harnack_short {X : Type*} [PseudoMetricSpace X] {ρ : X → ℝ} {C : ℝ}
    (hρ : IsHarnackDensity ρ C) (hcont : Continuous ρ) {γ : ℝ → X} {L Q : ℝ}
    (hγ : IsArclengthParam γ L) (hQ1 : 1 ≤ Q) (hLQ : L ≤ Q) :
    (C ^ (Q + 1))⁻¹ * (L * ρ (γ 0)) ≤ pathIntegral ρ γ 0 L ∧
      pathIntegral ρ γ 0 L ≤ C ^ (Q + 1) * (L * ρ (γ 0)) := by
  have hC : 0 < C := zero_lt_one.trans_le hρ.1; have _ : 0 < Q + 1 := by linarith
  rcases eq_or_lt_of_le hγ.nonneg with hL0 | hL_pos
  · rw [← hL0]; simp
  let k : ℕ := ⌈L⌉₊
  have hpow_le : C ^ k ≤ C ^ (Q + 1) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hρ.1
      (by have := Nat.ceil_lt_add_one hL_pos.le; linarith)
  have hpt : ∀ t ∈ Icc (0 : ℝ) L,
      (C ^ (Q + 1))⁻¹ * ρ (γ 0) ≤ ρ (γ t) ∧ ρ (γ t) ≤ C ^ (Q + 1) * ρ (γ 0) := fun t ht ↦ by
    obtain ⟨hlo, hhi⟩ := harnack_nat_step hρ hγ k ht (ht.2.trans (Nat.le_ceil L))
    exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hC k) hpow_le)
        (hρ.2.1 (γ 0)).le).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right hpow_le (hρ.2.1 (γ 0)).le)⟩
  rw [pathIntegral_eq_integral_of_isArclengthParam ρ hγ le_rfl hL_pos.le le_rfl]
  have hint : IntervalIntegrable (fun t ↦ ρ (γ t)) volume 0 L :=
    (hcont.continuousOn.comp hγ.continuousOn (mapsTo_image γ _)).intervalIntegrable_of_Icc hL_pos.le
  have hlo := intervalIntegral.integral_mono_on hL_pos.le intervalIntegrable_const hint
    fun t ht ↦ (hpt t ht).1
  have hhi := intervalIntegral.integral_mono_on hL_pos.le hint intervalIntegrable_const
    fun t ht ↦ (hpt t ht).2
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlo hhi
  exact ⟨(by ring : (C ^ (Q + 1))⁻¹ * (L * ρ (γ 0)) = L * ((C ^ (Q + 1))⁻¹ * ρ (γ 0))).trans_le hlo,
    hhi.trans_eq (by ring)⟩

lemma rayIntegral_step_harnack {X : Type*} [MetricSpace X] {ρ : X → ℝ} {C : ℝ}
    (hρ : IsHarnackDensity ρ C) (hcont : Continuous ρ) {γ : ℝ → X}
    (hγ : ∀ T : ℝ, 0 ≤ T → IsArclengthParam γ T) {q : ℝ} (hq : 1 ≤ q) (i : ℕ) :
    (C ^ (q + 1))⁻¹ * (q * ρ (γ ((i : ℝ) * q))) ≤
      pathIntegral ρ γ ((i : ℝ) * q) (((i + 1 : ℕ) : ℝ) * q) ∧
    pathIntegral ρ γ ((i : ℝ) * q) (((i + 1 : ℕ) : ℝ) * q) ≤
      C ^ (q + 1) * (q * ρ (γ ((i : ℝ) * q))) := by
  have hq_nn : 0 ≤ q := by linarith
  let a_i := (i : ℝ) * q; let b_i := ((i + 1 : ℕ) : ℝ) * q
  have ha_nn : 0 ≤ a_i := mul_nonneg (Nat.cast_nonneg i) hq_nn
  have hb_nn : 0 ≤ b_i := mul_nonneg (Nat.cast_nonneg (i + 1)) hq_nn
  have hab_i : a_i ≤ b_i := by dsimp [a_i, b_i]; push_cast; nlinarith
  have hγb := hγ b_i hb_nn; let σ : ℝ → X := fun t ↦ γ (1 * t + a_i)
  have haff_cont : ContinuousOn (fun u : ℝ ↦ 1 * u + a_i) (Icc 0 q) :=
    (continuousOn_affine 1 a_i).mono (subset_univ _); have hσ : IsArclengthParam σ q := by
    refine ⟨hq_nn, hγb.continuousOn.comp haff_cont
      fun t ht ↦ ⟨by linarith [ht.1], by dsimp [a_i, b_i]; push_cast; nlinarith [ht.2]⟩,
      fun s hs t ht hst ↦ ?_⟩
    change eVariationOn (γ ∘ fun u : ℝ ↦ 1 * u + a_i) (Icc s t) = _
    rw [eVariationOn.comp_eq_of_monotoneOn γ _ (fun u _ v _ huv ↦ by linarith),
      image_affine_Icc zero_le_one hst,
      hγb.2.2 (1 * s + a_i) ⟨by linarith [hs.1], by dsimp [a_i, b_i]; push_cast; nlinarith [hs.2]⟩
        (1 * t + a_i) ⟨by linarith [ht.1], by dsimp [a_i, b_i]; push_cast; nlinarith [ht.2]⟩
        (by linarith)]; ring_nf
  have him : (fun u : ℝ ↦ 1 * u + a_i) '' Icc 0 q = Icc a_i b_i := by
    rw [image_affine_Icc zero_le_one hq_nn]; dsimp [a_i, b_i]; push_cast; congr 1 <;> ring
  have hp_eq : pathIntegral ρ σ 0 q = pathIntegral ρ γ a_i b_i :=
    pathIntegral_comp_monotoneOn ρ γ hq_nn (fun u _ v _ huv ↦ by linarith) haff_cont him
      (hγb.continuousOn.mono (Icc_subset_Icc ha_nn le_rfl))
      (hγb.isRectifiableOn ⟨ha_nn, hab_i⟩ (right_mem_Icc.mpr hb_nn) hab_i)
  simpa only [hp_eq, σ, mul_zero, zero_add] using pathIntegral_harnack_short hρ hcont hσ hq le_rfl

/-- Discretization along an arclength-parametrized ray $\gamma : [0, \infty) \to X$ with step
$q \ge 1$ on finite initial segments $[0, M q]$. -/
theorem rayIntegral_harnack_discretize {X : Type*} [MetricSpace X] {ρ : X → ℝ} {C : ℝ}
    (hρ : IsHarnackDensity ρ C) (hcont : Continuous ρ) {γ : ℝ → X}
    (hγ : ∀ T : ℝ, 0 ≤ T → IsArclengthParam γ T) {q : ℝ} (hq : 1 ≤ q) (M : ℕ) :
    (C ^ (q + 1))⁻¹ * (q * ∑ i ∈ Finset.range M, ρ (γ ((i : ℝ) * q))) ≤
      pathIntegral ρ γ 0 ((M : ℝ) * q) ∧
    pathIntegral ρ γ 0 ((M : ℝ) * q) ≤
      C ^ (q + 1) * (q * ∑ i ∈ Finset.range M, ρ (γ ((i : ℝ) * q))) := by
  have hq_nn : 0 ≤ q := by linarith
  have htel : (∑ i ∈ Finset.range M, pathIntegral ρ γ ((i : ℝ) * q) (((i + 1 : ℕ) : ℝ) * q)) =
      pathIntegral ρ γ 0 ((M : ℝ) * q) := by
    induction M with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hk1_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg (k + 1)) hq_nn
      have hγk1 := hγ (((k + 1 : ℕ) : ℝ) * q) hk1_nn
      exact pathIntegral_add ρ (mul_nonneg (Nat.cast_nonneg k) hq_nn) (by push_cast; nlinarith)
        hγk1.continuousOn
        (hγk1.isRectifiableOn (left_mem_Icc.mpr hk1_nn) (right_mem_Icc.mpr hk1_nn) hk1_nn)
        hcont.continuousOn
  have hsum_lo := Finset.sum_le_sum fun i (_ : i ∈ Finset.range M) ↦
    (rayIntegral_step_harnack hρ hcont hγ hq i).1
  have hsum_hi := Finset.sum_le_sum fun i (_ : i ∈ Finset.range M) ↦
    (rayIntegral_step_harnack hρ hcont hγ hq i).2
  rw [← Finset.mul_sum, ← Finset.mul_sum, htel] at hsum_lo
  rw [htel, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_hi; exact ⟨hsum_lo, hsum_hi⟩

/-- Infinite-sum discretization along an arclength-parametrized ray $\gamma : [0, \infty) \to X$
with step $q \ge 1$ when $\sum_{i=0}^\infty \rho(\gamma(iq)) < \infty$. -/
theorem rayIntegral_tsum_harnack_discretize {X : Type*} [MetricSpace X] {ρ : X → ℝ} {C : ℝ}
    (hρ : IsHarnackDensity ρ C) (hcont : Continuous ρ) {γ : ℝ → X}
    (hγ : ∀ T : ℝ, 0 ≤ T → IsArclengthParam γ T) {q : ℝ} (hq : 1 ≤ q)
    (hsumm : Summable (fun i : ℕ ↦ ρ (γ ((i : ℝ) * q)))) :
    Summable (fun i : ℕ ↦ pathIntegral ρ γ ((i : ℝ) * q) (((i + 1 : ℕ) : ℝ) * q)) ∧
    (C ^ (q + 1))⁻¹ * (q * ∑' i : ℕ, ρ (γ ((i : ℝ) * q))) ≤
      (∑' i : ℕ, pathIntegral ρ γ ((i : ℝ) * q) (((i + 1 : ℕ) : ℝ) * q)) ∧
    (∑' i : ℕ, pathIntegral ρ γ ((i : ℝ) * q) (((i + 1 : ℕ) : ℝ) * q)) ≤
      C ^ (q + 1) * (q * ∑' i : ℕ, ρ (γ ((i : ℝ) * q))) := by
  have hC : 0 < C := zero_lt_one.trans_le hρ.1; have hq_nn : 0 ≤ q := by linarith
  have hstep := rayIntegral_step_harnack hρ hcont hγ hq
  have hsumm_int : Summable (fun i : ℕ ↦ pathIntegral ρ γ ((i : ℝ) * q) (((i + 1 : ℕ) : ℝ) * q)) :=
    Summable.of_nonneg_of_le (fun i ↦ (mul_nonneg (inv_nonneg.mpr
        (Real.rpow_pos_of_pos hC (q + 1)).le) (mul_nonneg hq_nn (hρ.2.1 _).le)).trans (hstep i).1)
      (fun i ↦ (hstep i).2.trans_eq (by ring)) (hsumm.mul_left (C ^ (q + 1) * q))
  refine ⟨hsumm_int, ?_, ?_⟩
  · have h := (hsumm.mul_left ((C ^ (q + 1))⁻¹ * q)).tsum_le_tsum
      (g := fun i : ℕ ↦ pathIntegral ρ γ ((i : ℝ) * q) (((i + 1 : ℕ) : ℝ) * q))
      (fun i ↦ (by ring : ((C ^ (q + 1))⁻¹ * q) * ρ (γ ((i : ℝ) * q)) =
        (C ^ (q + 1))⁻¹ * (q * ρ (γ ((i : ℝ) * q)))).trans_le (hstep i).1) hsumm_int
    rw [tsum_mul_left] at h; exact (by ring : (C ^ (q + 1))⁻¹ * (q * ∑' i : ℕ, _) =
      ((C ^ (q + 1))⁻¹ * q) * ∑' i : ℕ, _).trans_le h
  · have h := hsumm_int.tsum_le_tsum
      (fun i ↦ (hstep i).2.trans_eq (by ring)) (hsumm.mul_left (C ^ (q + 1) * q))
    rw [tsum_mul_left] at h; exact h.trans_eq (by ring)

end PathDiscretization

end Papers.arxiv_2510_11114
