/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. de Carvalho-Neto, Cícero L.
   Frota, Pedro G. P. Torelli, "A General Version of Carathéodory's Existence and Uniqueness
   Theorem", arXiv:2505.24516 (v1), https://arxiv.org/abs/2505.24516v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2505_24516.Defs

/-!
# Classical Carathéodory Existence and Uniqueness

Establishes simultaneous almost-everywhere growth and Lipschitz bounds for Carathéodory functions
on separable normed spaces, bridges $L^1$-Carathéodory systems to
`ODE.IsCaratheodoryLipschitzOn`, and proves classical Carathéodory existence and uniqueness for
initial value problems on `[0, T]` in `EuclideanSpace ℝ (Fin n)` under standard Lean axioms from
`arXiv:2505.24516v1`.

## Main declarations

- `Papers.arxiv_2505_24516.ae_forall_norm_le_of_isCaratheodory`,
  `Papers.arxiv_2505_24516.SatisfiesGrowthLp.exists_ae_forall`,
  `Papers.arxiv_2505_24516.satisfiesGrowthLp_iff_ae_forall`: separability upgrade from pointwise
  to simultaneous almost-everywhere $L^p$ growth bounds.
- `Papers.arxiv_2505_24516.ae_forall_lipschitz_of_isCaratheodory`,
  `Papers.arxiv_2505_24516.SatisfiesLipschitzLp.exists_ae_forall`,
  `Papers.arxiv_2505_24516.SatisfiesLipschitzLp.exists_nonneg_ae_forall`,
  `Papers.arxiv_2505_24516.satisfiesLipschitzLp_iff_ae_forall`: separability upgrade from
  pointwise to simultaneous almost-everywhere $L^q$-Lipschitz bounds.
- `Papers.arxiv_2505_24516.isCaratheodoryLipschitzOn_max_of_lipschitz`,
  `Papers.arxiv_2505_24516.exists_isCaratheodoryLipschitzOn`,
  `Papers.arxiv_2505_24516.IsLpCaratheodory.exists_isCaratheodoryLipschitzOn`: bridge from
  Carathéodory functions satisfying $(C_1)$ and $(C_2)$ to `ODE.IsCaratheodoryLipschitzOn`.
- `Papers.arxiv_2505_24516.isClassicalCaratheodorySolution_iff_Icc`,
  `Papers.arxiv_2505_24516.isClassicalCaratheodorySolution_iff_hasDerivWithinAt_Icc`,
  `Papers.arxiv_2505_24516.isClassicalCaratheodorySolution_iff_eq_add_intervalIntegral`:
  closed-interval derivative and Volterra integral characterizations of classical solutions.
- `Papers.arxiv_2505_24516.existsUnique_classicalCaratheodorySolution`,
  `Papers.arxiv_2505_24516.existsUnique_classicalCaratheodorySolution_of_isLpCaratheodory`:
  existence and `[0, T]`-uniqueness of absolutely continuous solutions to the classical
  Carathéodory Cauchy problem.

## Source correspondence

- `Fract_Carath10.tex` (`arXiv:2505.24516v1`):
  - Section 1 Conditions $(C_1)$, $(C_2)$ and Section 3 Condition $(C_p^*)$ (L137–154, L277–291):
    `ae_forall_norm_le_of_isCaratheodory`, `SatisfiesGrowthLp.exists_ae_forall`,
    `ae_forall_lipschitz_of_isCaratheodory`, `SatisfiesLipschitzLp.exists_nonneg_ae_forall`,
    `exists_isCaratheodoryLipschitzOn`.
  - Section 1 Theorem `\ref{classiccaratheodory}` (L137–158):
    `existsUnique_classicalCaratheodorySolution`,
    `existsUnique_classicalCaratheodorySolution_of_isLpCaratheodory`.

## Formalization Notes

None in the classical Carathéodory theorem of Section 1.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2505_24516

/-! ### Separability Upgrades for Growth and Lipschitz Bounds -/

section SeparabilityUpgrade

private lemma forall_le_of_dense {X : Type*} [TopologicalSpace X] {s : Set X} (hs : Dense s)
    {g h : X → ℝ} (hg : Continuous g) (hh : Continuous h) (hle : ∀ x ∈ s, g x ≤ h x) :
    ∀ x : X, g x ≤ h x := by
  have hclosed : IsClosed {x : X | g x ≤ h x} := isClosed_le hg hh
  have hsub : closure s ⊆ {x : X | g x ≤ h x} := hclosed.closure_subset_iff.mpr hle
  exact fun x ↦ hsub (hs x)

private lemma norm_max_zero_le (r : ℝ) : ‖max r 0‖ ≤ ‖r‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total 0 r with hr | hr
  · rw [max_eq_left hr]
  · rw [max_eq_right hr, abs_zero]
    exact abs_nonneg r

/-- On a separable normed group `X`, pointwise almost-everywhere affine norm growth of a
Carathéodory function upgrades to a single full-measure set of `t ∈ (0, T)` on which the bound
holds simultaneously for all `x : X`. -/
theorem ae_forall_norm_le_of_isCaratheodory {X Y : Type*} [NormedAddCommGroup X]
    [TopologicalSpace.SeparableSpace X] [NormedAddCommGroup Y] {T C : ℝ} {f : X → ℝ → Y}
    {γ : ℝ → ℝ} (hf : IsCaratheodory T f)
    (hbound : ∀ x : X, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f x t‖ ≤ C * ‖x‖ + γ t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x : X, ‖f x t‖ ≤ C * ‖x‖ + γ t := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense (α := X)
  have hs_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x ∈ s, ‖f x t‖ ≤ C * ‖x‖ + γ t :=
    (ae_ball_iff hs_count).mpr fun x _ ↦ hbound x
  filter_upwards [((isCaratheodory_iff T f).mp hf).1, hs_ae] with t hcont ht
  exact forall_le_of_dense hs_dense hcont.norm
    ((continuous_const.mul continuous_norm).add continuous_const) ht

/-- Extracting a simultaneous almost-everywhere growth witness from `SatisfiesGrowthLp` for a
Carathéodory function on a separable normed group. -/
theorem SatisfiesGrowthLp.exists_ae_forall {X Y : Type*} [NormedAddCommGroup X]
    [TopologicalSpace.SeparableSpace X] [NormedAddCommGroup Y] {p : ℝ≥0∞} {T : ℝ}
    {f : X → ℝ → Y} (hf : IsCaratheodory T f) (hC : SatisfiesGrowthLp p T f) :
    ∃ γ : ℝ → ℝ, MemLp γ p (volume.restrict (Ioo 0 T)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x : X, ‖f x t‖ ≤ C * ‖x‖ + γ t := by
  obtain ⟨γ, hγ, C, hCpos, hbound⟩ := (satisfiesGrowthLp_iff p T f).mp hC
  exact ⟨γ, hγ, C, hCpos, ae_forall_norm_le_of_isCaratheodory hf hbound⟩

/-- For a Carathéodory function on a separable normed group, pointwise and simultaneous
almost-everywhere formulations of `SatisfiesGrowthLp` coincide. -/
theorem satisfiesGrowthLp_iff_ae_forall {X Y : Type*} [NormedAddCommGroup X]
    [TopologicalSpace.SeparableSpace X] [NormedAddCommGroup Y] {p : ℝ≥0∞} {T : ℝ}
    {f : X → ℝ → Y} (hf : IsCaratheodory T f) :
    SatisfiesGrowthLp p T f ↔
      ∃ γ : ℝ → ℝ, MemLp γ p (volume.restrict (Ioo 0 T)) ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x : X, ‖f x t‖ ≤ C * ‖x‖ + γ t := by
  refine ⟨fun hC ↦ hC.exists_ae_forall hf, ?_⟩
  rintro ⟨γ, hγ, C, hCpos, hae⟩
  exact (satisfiesGrowthLp_iff p T f).mpr
    ⟨γ, hγ, C, hCpos, fun x ↦ by filter_upwards [hae] with t ht using ht x⟩

/-- On a separable normed group `X`, pointwise almost-everywhere Lipschitz bounds of a
Carathéodory function upgrade to a single full-measure set of `t ∈ (0, T)` on which the Lipschitz
estimate holds simultaneously for all `x, y : X`. -/
theorem ae_forall_lipschitz_of_isCaratheodory {X Y : Type*} [NormedAddCommGroup X]
    [TopologicalSpace.SeparableSpace X] [NormedAddCommGroup Y] {T : ℝ} {f : X → ℝ → Y}
    {l : ℝ → ℝ} (hf : IsCaratheodory T f)
    (hlip : ∀ x y : X, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f x t - f y t‖ ≤ l t * ‖x - y‖) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x y : X, ‖f x t - f y t‖ ≤ l t * ‖x - y‖ := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense (α := X)
  have hs_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ x ∈ s, ∀ y ∈ s, ‖f x t - f y t‖ ≤ l t * ‖x - y‖ :=
    (ae_ball_iff hs_count).mpr fun x _ ↦ (ae_ball_iff hs_count).mpr fun y _ ↦ hlip x y
  filter_upwards [((isCaratheodory_iff T f).mp hf).1, hs_ae] with t hcont ht
  have h1 : ∀ x ∈ s, ∀ y : X, ‖f x t - f y t‖ ≤ l t * ‖x - y‖ := fun x hx ↦
    forall_le_of_dense hs_dense (continuous_const.sub hcont).norm
      (continuous_const.mul (continuous_const.sub continuous_id).norm) (ht x hx)
  intro x y
  exact forall_le_of_dense hs_dense (hcont.sub continuous_const).norm
    (continuous_const.mul (continuous_id.sub continuous_const).norm)
    (fun z hz ↦ h1 z hz y) x

/-- Extracting a simultaneous almost-everywhere Lipschitz witness from `SatisfiesLipschitzLp` for
a Carathéodory function on a separable normed group. -/
theorem SatisfiesLipschitzLp.exists_ae_forall {X Y : Type*} [NormedAddCommGroup X]
    [TopologicalSpace.SeparableSpace X] [NormedAddCommGroup Y] {q : ℝ≥0∞} {T : ℝ}
    {f : X → ℝ → Y} (hf : IsCaratheodory T f) (hlip : SatisfiesLipschitzLp q T f) :
    ∃ l : ℝ → ℝ, MemLp l q (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x y : X, ‖f x t - f y t‖ ≤ l t * ‖x - y‖ := by
  obtain ⟨l, hl, hpt⟩ := (satisfiesLipschitzLp_iff q T f).mp hlip
  exact ⟨l, hl, ae_forall_lipschitz_of_isCaratheodory hf hpt⟩

/-- Extracting a pointwise nonnegative `L^q` Lipschitz weight `k t = max (l t) 0` holding
simultaneously for all `x, y : X` at almost every `t ∈ (0, T)`. -/
theorem SatisfiesLipschitzLp.exists_nonneg_ae_forall {X Y : Type*} [NormedAddCommGroup X]
    [TopologicalSpace.SeparableSpace X] [NormedAddCommGroup Y] {q : ℝ≥0∞} {T : ℝ}
    {f : X → ℝ → Y} (hf : IsCaratheodory T f) (hlip : SatisfiesLipschitzLp q T f) :
    ∃ k : ℝ → ℝ, MemLp k q (volume.restrict (Ioo 0 T)) ∧ (∀ t : ℝ, 0 ≤ k t) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x y : X, ‖f x t - f y t‖ ≤ k t * ‖x - y‖ := by
  obtain ⟨l, hl, hae⟩ := hlip.exists_ae_forall hf
  refine ⟨fun t ↦ max (l t) 0, ?_, fun t ↦ le_max_right (l t) 0, ?_⟩
  · exact hl.norm.mono' (hl.aestronglyMeasurable.sup aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun t ↦ norm_max_zero_le (l t))
  · filter_upwards [hae] with t ht x y
    exact (ht x y).trans (mul_le_mul_of_nonneg_right (le_max_left (l t) 0) (norm_nonneg (x - y)))

/-- For a Carathéodory function on a separable normed group, pointwise and simultaneous
almost-everywhere formulations of `SatisfiesLipschitzLp` coincide. -/
theorem satisfiesLipschitzLp_iff_ae_forall {X Y : Type*} [NormedAddCommGroup X]
    [TopologicalSpace.SeparableSpace X] [NormedAddCommGroup Y] {q : ℝ≥0∞} {T : ℝ}
    {f : X → ℝ → Y} (hf : IsCaratheodory T f) :
    SatisfiesLipschitzLp q T f ↔
      ∃ l : ℝ → ℝ, MemLp l q (volume.restrict (Ioo 0 T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x y : X, ‖f x t - f y t‖ ≤ l t * ‖x - y‖ := by
  refine ⟨fun hlip ↦ hlip.exists_ae_forall hf, ?_⟩
  rintro ⟨l, hl, hae⟩
  exact (satisfiesLipschitzLp_iff q T f).mpr
    ⟨l, hl, fun x y ↦ by filter_upwards [hae] with t ht using ht x y⟩

end SeparabilityUpgrade

/-! ### Bridge to `ODE.IsCaratheodoryLipschitzOn` -/

section ODEBridge

/-- Under `IsCaratheodory T f` and the $L^1$ growth condition `SatisfiesGrowthLp 1 T f`, the zero
section `t ↦ f 0 t` is integrable on `[0, T]`. -/
theorem integrableOn_zero_of_satisfiesGrowthLp_one {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {T : ℝ} {f : X → ℝ → Y} (hf : IsCaratheodory T f)
    (hC1 : SatisfiesGrowthLp 1 T f) :
    IntegrableOn (fun t ↦ f 0 t) (Icc 0 T) := by
  obtain ⟨γ, hγ_mem, C, _, hbound⟩ := (satisfiesGrowthLp_iff 1 T f).mp hC1
  have hγ_int : IntegrableOn γ (Icc 0 T) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact memLp_one_iff_integrable.mp hγ_mem
  have hf0_meas : AEStronglyMeasurable (fun t ↦ f 0 t) (volume.restrict (Icc 0 T)) :=
    ((isCaratheodory_iff_Icc T f).mp hf).2 0
  have h0 : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖f 0 t‖ ≤ ‖γ t‖ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hbound 0] with t ht
    rw [norm_zero, mul_zero, zero_add] at ht
    rw [Real.norm_eq_abs]
    exact ht.trans (le_abs_self (γ t))
  exact hγ_int.norm.mono' hf0_meas h0

/-- If `f` is Carathéodory on `[0, T]`, satisfies `SatisfiesGrowthLp 1 T f`, and admits an $L^1$
Lipschitz weight `l`, then `fun t x ↦ f x t` satisfies `ODE.IsCaratheodoryLipschitzOn` on `[0, T]`
with nonnegative weight `fun t ↦ max (l t) 0`. -/
theorem isCaratheodoryLipschitzOn_max_of_lipschitz {X : Type*} [NormedAddCommGroup X]
    [TopologicalSpace.SeparableSpace X] {T : ℝ} (hT : 0 ≤ T) {f : X → ℝ → X}
    (hf : IsCaratheodory T f) (hC1 : SatisfiesGrowthLp 1 T f) {l : ℝ → ℝ}
    (hl_mem : MemLp l 1 (volume.restrict (Ioo 0 T)))
    (hl_lip : ∀ x y : X, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖f x t - f y t‖ ≤ l t * ‖x - y‖) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x t) 0 T (fun t ↦ max (l t) 0) := by
  have hl_int : IntegrableOn l (Icc 0 T) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact memLp_one_iff_integrable.mp hl_mem
  have hk_int : IntegrableOn (fun t ↦ max (l t) 0) (Icc 0 T) :=
    hl_int.norm.mono' (hl_int.aestronglyMeasurable.sup aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun t ↦ norm_max_zero_le (l t))
  have hk_lip : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ x y : X, ‖f x t - f y t‖ ≤ max (l t) 0 * ‖x - y‖ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_forall_lipschitz_of_isCaratheodory hf hl_lip] with t ht x y
    exact (ht x y).trans (mul_le_mul_of_nonneg_right (le_max_left (l t) 0) (norm_nonneg (x - y)))
  exact (ODE.isCaratheodoryLipschitzOn_iff (fun t x ↦ f x t) 0 T (fun t ↦ max (l t) 0)).mpr
    ⟨hT, hk_int, Filter.Eventually.of_forall fun t ↦ le_max_right (l t) 0,
      ((isCaratheodory_iff_Icc T f).mp hf).2,
      integrableOn_zero_of_satisfiesGrowthLp_one hf hC1, hk_lip⟩

/-- A Carathéodory function satisfying `SatisfiesGrowthLp 1 T f` and `SatisfiesLipschitzLp 1 T f`
on `[0, T]` induces an `ODE.IsCaratheodoryLipschitzOn` vector field. -/
theorem exists_isCaratheodoryLipschitzOn {X : Type*} [NormedAddCommGroup X]
    [TopologicalSpace.SeparableSpace X] {T : ℝ} (hT : 0 ≤ T) {f : X → ℝ → X}
    (hf : IsCaratheodory T f) (hC1 : SatisfiesGrowthLp 1 T f)
    (hC2 : SatisfiesLipschitzLp 1 T f) :
    ∃ k : ℝ → ℝ, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x t) 0 T k := by
  obtain ⟨l, hl_mem, hl_lip⟩ := (satisfiesLipschitzLp_iff 1 T f).mp hC2
  exact ⟨fun t ↦ max (l t) 0, isCaratheodoryLipschitzOn_max_of_lipschitz hT hf hC1 hl_mem hl_lip⟩

/-- An $L^1$-Carathéodory function on `[0, T]` induces an `ODE.IsCaratheodoryLipschitzOn` vector
field. -/
theorem IsLpCaratheodory.exists_isCaratheodoryLipschitzOn {X : Type*} [NormedAddCommGroup X]
    [TopologicalSpace.SeparableSpace X] {T : ℝ} (hT : 0 ≤ T) {f : X → ℝ → X}
    (hf : IsLpCaratheodory 1 T f) :
    ∃ k : ℝ → ℝ, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x t) 0 T k := by
  obtain ⟨hcar, hC1, hC2⟩ := (isLpCaratheodory_iff 1 T f).mp hf
  exact Papers.arxiv_2505_24516.exists_isCaratheodoryLipschitzOn hT hcar hC1 hC2

end ODEBridge

/-! ### Classical Carathéodory Solutions and Well-Posedness -/

section ClassicalWellPosedness

/-- Closed-interval formulation of `SatisfiesGrowthLp` on `[0, T]`. -/
theorem satisfiesGrowthLp_iff_Icc {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (p : ℝ≥0∞) (T : ℝ) (f : X → ℝ → Y) :
    SatisfiesGrowthLp p T f ↔
      ∃ γ : ℝ → ℝ, MemLp γ p (volume.restrict (Icc 0 T)) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ x : X, ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖f x t‖ ≤ C * ‖x‖ + γ t := by
  simp only [satisfiesGrowthLp_iff, Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- Closed-interval formulation of `SatisfiesLipschitzLp` on `[0, T]`. -/
theorem satisfiesLipschitzLp_iff_Icc {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (q : ℝ≥0∞) (T : ℝ) (f : X → ℝ → Y) :
    SatisfiesLipschitzLp q T f ↔
      ∃ l : ℝ → ℝ, MemLp l q (volume.restrict (Icc 0 T)) ∧
        ∀ x y : X, ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖f x t - f y t‖ ≤ l t * ‖x - y‖ := by
  simp only [satisfiesLipschitzLp_iff, Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- Closed-interval almost-everywhere derivative formulation of `IsClassicalCaratheodorySolution`.
-/
theorem isClassicalCaratheodorySolution_iff_Icc {n : ℕ} (T : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsClassicalCaratheodorySolution T f ξ φ ↔
      AbsolutelyContinuousOnInterval φ 0 T ∧ φ 0 = ξ ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt φ (f (φ t) t) t := by
  simp only [isClassicalCaratheodorySolution_iff, Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- Closed-interval `HasDerivWithinAt` formulation of `IsClassicalCaratheodorySolution`, showing
that the differential equation depends only on the restriction of `φ` to `[0, T]`. -/
theorem isClassicalCaratheodorySolution_iff_hasDerivWithinAt_Icc {n : ℕ} (T : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsClassicalCaratheodorySolution T f ξ φ ↔
      AbsolutelyContinuousOnInterval φ 0 T ∧ φ 0 = ξ ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivWithinAt φ (f (φ t) t) (Icc 0 T) t := by
  rw [isClassicalCaratheodorySolution_iff, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine Filter.eventually_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact ⟨fun h ↦ h.hasDerivWithinAt, fun h ↦ h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

/-- Any classical Carathéodory solution on `[0, T]` (`0 ≤ T`) is continuous on `[0, T]`. -/
theorem IsClassicalCaratheodorySolution.continuousOn {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {ξ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : IsClassicalCaratheodorySolution T f ξ φ) :
    ContinuousOn φ (Icc 0 T) :=
  uIcc_of_le hT ▸ ((isClassicalCaratheodorySolution_iff T f ξ φ).mp hφ).1.continuousOn

/-- `IsClassicalCaratheodorySolution` is invariant under functions agreeing on `[0, T]`. -/
theorem IsClassicalCaratheodorySolution.congr_eqOn {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    {ξ : EuclideanSpace ℝ (Fin n)} {φ ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : IsClassicalCaratheodorySolution T f ξ φ) (heq : EqOn ψ φ (Icc 0 T)) :
    IsClassicalCaratheodorySolution T f ξ ψ := by
  obtain ⟨hφ_ac, hφ_0, hφ_deriv⟩ := (isClassicalCaratheodorySolution_iff T f ξ φ).mp hφ
  refine (isClassicalCaratheodorySolution_iff T f ξ ψ).mpr ⟨?_, ?_, ?_⟩
  · exact hφ_ac.congr fun t ht ↦ (heq (uIcc_of_le hT ▸ ht)).symm
  · rw [heq (left_mem_Icc.mpr hT), hφ_0]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hφ_deriv] with t ht hderiv
    rw [heq (Ioo_subset_Icc_self ht)]
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact heq (Ioo_subset_Icc_self hs)

/-- Volterra integral characterization of classical Carathéodory solutions on `[0, T]` under
Carathéodory regularity, $L^1$ growth, and $L^1$ Lipschitz continuity. -/
theorem isClassicalCaratheodorySolution_iff_eq_add_intervalIntegral {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : IsCaratheodory T f) (hC1 : SatisfiesGrowthLp 1 T f)
    (hC2 : SatisfiesLipschitzLp 1 T f) (ξ : EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsClassicalCaratheodorySolution T f ξ φ ↔
      ContinuousOn φ (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, φ t = ξ + ∫ s in 0..t, f (φ s) s := by
  obtain ⟨k, hk⟩ := exists_isCaratheodoryLipschitzOn hT hf hC1 hC2
  constructor
  · intro hφ
    have hφ_cont : ContinuousOn φ (Icc 0 T) := hφ.continuousOn hT
    obtain ⟨hφ_ac, hφ_0, hφ_deriv⟩ := (isClassicalCaratheodorySolution_iff_Icc T f ξ φ).mp hφ
    have hsol := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT (hk.integrableOn_comp hφ_cont)).mp ⟨hφ_ac, hφ_deriv⟩
    exact ⟨hφ_cont, fun t ht ↦ by rw [← hφ_0]; exact hsol t ht⟩
  · rintro ⟨hφ_cont, hsol⟩
    have hφ_0 : φ 0 = ξ := by
      simpa only [intervalIntegral.integral_same, add_zero] using hsol 0 (left_mem_Icc.mpr hT)
    obtain ⟨hφ_ac, hφ_deriv⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral (x := φ)
        hT (hk.integrableOn_comp hφ_cont)).mpr
        (fun t ht ↦ by rw [hφ_0]; exact hsol t ht)
    exact (isClassicalCaratheodorySolution_iff_Icc T f ξ φ).mpr ⟨hφ_ac, hφ_0, hφ_deriv⟩

/-- **Carathéodory's Existence and Uniqueness Theorem.**
If `f : ℝ^n → ℝ → ℝ^n` is a Carathéodory function on `[0, T]` (`0 ≤ T`) satisfying the $L^1$
affine growth condition `SatisfiesGrowthLp 1 T f` and the $L^1$ Lipschitz condition
`SatisfiesLipschitzLp 1 T f`, then for every initial state `ξ ∈ ℝ^n` there exists an absolutely
continuous solution `φ` to `φ'(t) = f(φ(t), t)` a.e. on `[0, T]` with `φ(0) = ξ`, unique on
`[0, T]`. -/
theorem existsUnique_classicalCaratheodorySolution {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : IsCaratheodory T f) (hC1 : SatisfiesGrowthLp 1 T f)
    (hC2 : SatisfiesLipschitzLp 1 T f) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin n),
      IsClassicalCaratheodorySolution T f ξ φ ∧
        ∀ ψ : ℝ → EuclideanSpace ℝ (Fin n),
          IsClassicalCaratheodorySolution T f ξ ψ → EqOn ψ φ (Icc 0 T) := by
  obtain ⟨k, hk⟩ := exists_isCaratheodoryLipschitzOn hT hf hC1 hC2
  refine ⟨hk.forwardSol ξ, ?_, ?_⟩
  · exact (isClassicalCaratheodorySolution_iff_Icc T f ξ (hk.forwardSol ξ)).mpr
      ⟨hk.absolutelyContinuousOnInterval_forwardSol ξ, hk.forwardSol_initial ξ,
        hk.ae_hasDerivAt_forwardSol ξ⟩
  · intro ψ hψ
    obtain ⟨hψ_cont, hψ_int⟩ :=
      (isClassicalCaratheodorySolution_iff_eq_add_intervalIntegral hT hf hC1 hC2 ξ ψ).mp hψ
    exact hk.eqOn_forwardSol_of_eq_add_intervalIntegral hψ_cont hψ_int

/-- Corollary of `existsUnique_classicalCaratheodorySolution` phrased directly in terms of the
bundled `IsLpCaratheodory 1 T f` hypothesis. -/
theorem existsUnique_classicalCaratheodorySolution_of_isLpCaratheodory {n : ℕ} {T : ℝ}
    (hT : 0 ≤ T) {f : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : IsLpCaratheodory 1 T f) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin n),
      IsClassicalCaratheodorySolution T f ξ φ ∧
        ∀ ψ : ℝ → EuclideanSpace ℝ (Fin n),
          IsClassicalCaratheodorySolution T f ξ ψ → EqOn ψ φ (Icc 0 T) := by
  obtain ⟨hcar, hC1, hC2⟩ := (isLpCaratheodory_iff 1 T f).mp hf
  exact existsUnique_classicalCaratheodorySolution hT hcar hC1 hC2 ξ

/-- Non-vacuity witness: the discontinuous-in-time vector field `f(x, t) = 1_{[0, 1]}(t) • x`
on `EuclideanSpace ℝ (Fin 1) × [0, 2]` satisfies `IsLpCaratheodory 1 2` (hence simultaneously
satisfies `IsCaratheodory`, `SatisfiesGrowthLp 1`, and `SatisfiesLipschitzLp 1`). -/
theorem isLpCaratheodory_indicator_smul :
    IsLpCaratheodory 1 2
      (fun (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦
        (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t • x) := by
  let χ : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hχ_meas : Measurable χ := measurable_const.indicator measurableSet_Icc
  have hχ_norm : ∀ t : ℝ, ‖χ t‖ ≤ 1 := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1 <;> simp [χ, ht]
  have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 1 (volume.restrict (Ioo 0 2)) :=
    memLp_const (1 : ℝ)
  refine (isLpCaratheodory_iff 1 2 _).mpr ⟨?_, ?_, ?_⟩
  · refine (isCaratheodory_iff 2 _).mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun t ↦ continuous_const_smul (χ t)
    · intro x
      exact (hχ_meas.aestronglyMeasurable (μ := volume.restrict (Ioo 0 2))).smul_const x
  · refine (satisfiesGrowthLp_iff 1 2 _).mpr ⟨fun _ ↦ 0, MemLp.zero, 1, zero_lt_one, fun x ↦ ?_⟩
    refine Filter.Eventually.of_forall fun t ↦ ?_
    rw [norm_smul, add_zero]
    exact mul_le_mul_of_nonneg_right (hχ_norm t) (norm_nonneg x)
  · refine (satisfiesLipschitzLp_iff 1 2 _).mpr ⟨fun _ ↦ 1, h1_mem, fun x y ↦ ?_⟩
    refine Filter.Eventually.of_forall fun t ↦ ?_
    rw [← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_right (hχ_norm t) (norm_nonneg (x - y))

end ClassicalWellPosedness

end Papers.arxiv_2505_24516
