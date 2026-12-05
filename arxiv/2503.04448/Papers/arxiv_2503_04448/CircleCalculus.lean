module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Polling on a circle with non-uniform batch arrivals", arXiv:2503.04448v1,
   https://arxiv.org/abs/2503.04448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Circular Integration and Clockwise Distance on `[0, 1]`

Wrap-around integration and clockwise arc-length calculus on the unit circle $[0, 1)$,
formalizing Section 4 of Tim Engels, Ivo Adan, Onno Boxma, and Jacques Resing,
*Polling on a circle with non-uniform batch arrivals* (`arXiv:2503.04448`).

## Main declarations

* `Papers.«arxiv-2503.04448».circleIntegral`, `Papers.«arxiv-2503.04448».circleDist`
* `Papers.«arxiv-2503.04448».circleIntegral_add_symm`,
  `Papers.«arxiv-2503.04448».circleIntegral_split_of_mem`
* `Papers.«arxiv-2503.04448».circleIntegral_fubini_triangle`,
  `Papers.«arxiv-2503.04448».circleIntegral_symm_fubini`
* `Papers.«arxiv-2503.04448».abs_circleIntegral_le_of_bound`

## Source correspondence

* Wrap-around circular integral $\int_{a}^{b*} g(x)\,\mathrm{d}x$ and clockwise distance
  $d(a, b)$ (`main.tex`, Section 4, lines 291–304).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

section CircleCalculus

/-- Wrap-around circular integral $\int_{a}^{b*} g(x)\,\mathrm{d}x$ on the circle $[0, 1]$. -/
def circleIntegral (a b : ℝ) (g : ℝ → ℝ) : ℝ :=
  if a ≤ b then ∫ x in a..b, g x else (∫ x in a..1, g x) + (∫ x in 0..b, g x)

/-- Definitional formula for `circleIntegral`. -/
theorem circleIntegral_def (a b : ℝ) (g : ℝ → ℝ) : circleIntegral a b g =
    if a ≤ b then ∫ x in a..b, g x else (∫ x in a..1, g x) + (∫ x in 0..b, g x) := (rfl)

/-- Clockwise distance $d(a, b)$ from $a$ to $b$ along the unit circle $[0, 1]$. -/
def circleDist (a b : ℝ) : ℝ := if a ≤ b then b - a else 1 - a + b

/-- Definitional formula for `circleDist`. -/
theorem circleDist_def (a b : ℝ) : circleDist a b = if a ≤ b then b - a else 1 - a + b := (rfl)

/-- For fixed `x : ℝ`, `y ↦ circleDist x y` is measurable. -/
lemma measurable_circleDist (x : ℝ) : Measurable (fun y ↦ circleDist x y) := by
  rw [show (fun y ↦ circleDist x y) = fun y ↦ if x ≤ y then y - x else 1 - x + y from
    funext fun y ↦ circleDist_def x y]
  exact (measurable_id.sub_const x).ite (measurableSet_le measurable_const measurable_id)
    (measurable_id.const_add (1 - x))

/-- Circular integral when `a ≤ b`. -/
lemma circleIntegral_of_le {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    circleIntegral a b g = ∫ x in a..b, g x := by simp [circleIntegral_def, hab]

/-- Circular integral when `b < a`. -/
lemma circleIntegral_of_lt {a b : ℝ} (hba : b < a) (g : ℝ → ℝ) :
    circleIntegral a b g = (∫ x in a..1, g x) + (∫ x in 0..b, g x) := by
  simp [circleIntegral_def, hba.not_ge]

/-- Clockwise distance when `a ≤ b`. -/
lemma circleDist_of_le {a b : ℝ} (hab : a ≤ b) : circleDist a b = b - a := by
  simp [circleDist_def, hab]

/-- Clockwise distance when `b < a`. -/
lemma circleDist_of_lt {a b : ℝ} (hba : b < a) : circleDist a b = 1 - a + b := by
  simp [circleDist_def, hba.not_ge]

/-- A circular integral from a point to itself vanishes. -/
@[simp, grind =]
theorem circleIntegral_self (a : ℝ) (g : ℝ → ℝ) : circleIntegral a a g = 0 := by
  simp [circleIntegral_def]

/-- The clockwise distance from a point to itself is zero. -/
@[simp, grind =]
theorem circleDist_self (a : ℝ) : circleDist a a = 0 := by simp [circleDist_def]

/-- Integrating the constant `1` around the circle gives the clockwise distance. -/
@[simp, grind =]
theorem circleIntegral_const_one (a b : ℝ) :
    circleIntegral a b (fun _ ↦ (1 : ℝ)) = circleDist a b := by
  rw [circleIntegral_def, circleDist_def]; split_ifs <;> simp

/-- Clockwise distance between points in `[0, 1]` is nonnegative. -/
@[simp]
theorem circleDist_nonneg {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ circleDist a b := by
  rw [circleDist_def]; split_ifs <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- Clockwise distance between points in `[0, 1]` is at most `1`. -/
@[simp]
theorem circleDist_le_one {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : circleDist a b ≤ 1 := by
  rw [circleDist_def]; split_ifs <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- Clockwise distances between two distinct points sum to `1`. -/
@[simp]
theorem circleDist_add_symm {a b : ℝ} (hab : a ≠ b) : circleDist a b + circleDist b a = 1 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [circleDist_of_le hlt.le, circleDist_of_lt hlt]; ring
  · rw [circleDist_of_lt hgt, circleDist_of_le hgt.le]; ring

private lemma intervalIntegrable_of_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) :
    IntervalIntegrable g volume a b :=
  hg.mono_set (Set.uIcc_subset_uIcc (by simpa using ha) (by simpa using hb))

private lemma integrable_Icc_of_intervalIntegrable {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) : Integrable g (volume.restrict (Set.Icc a b)) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg
  rwa [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hg

private lemma intervalIntegrable_of_integrable_Icc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : Integrable g (volume.restrict (Set.Icc a b))) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  rwa [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Circular integral of a function nonnegative on `[0, 1]` is nonnegative. -/
theorem circleIntegral_nonneg {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) {g : ℝ → ℝ} (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x) :
    0 ≤ circleIntegral a b g := by
  rw [circleIntegral_def]; split_ifs with hab
  · exact intervalIntegral.integral_nonneg hab fun x hx ↦ hg x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  · exact add_nonneg
      (intervalIntegral.integral_nonneg ha.2 fun x hx ↦ hg x ⟨ha.1.trans hx.1, hx.2⟩)
      (intervalIntegral.integral_nonneg hb.1 fun x hx ↦ hg x ⟨hx.1, hx.2.trans hb.2⟩)

/-- Circular integration distributes over addition on `[0, 1]`. -/
theorem circleIntegral_add {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) {g h : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hh : IntervalIntegrable h volume 0 1) :
    circleIntegral a b (fun x ↦ g x + h x) = circleIntegral a b g + circleIntegral a b h := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [circleIntegral_def, circleIntegral_def, circleIntegral_def]; split_ifs
  · exact intervalIntegral.integral_add
      (intervalIntegrable_of_mem_Icc ha hb hg) (intervalIntegrable_of_mem_Icc ha hb hh)
  · rw [intervalIntegral.integral_add
        (intervalIntegrable_of_mem_Icc ha h1 hg) (intervalIntegrable_of_mem_Icc ha h1 hh),
      intervalIntegral.integral_add
        (intervalIntegrable_of_mem_Icc h0 hb hg) (intervalIntegrable_of_mem_Icc h0 hb hh)]; ring

/-- Circular integration distributes over subtraction on `[0, 1]`. -/
theorem circleIntegral_sub {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) {g h : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hh : IntervalIntegrable h volume 0 1) :
    circleIntegral a b (fun x ↦ g x - h x) = circleIntegral a b g - circleIntegral a b h := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [circleIntegral_def, circleIntegral_def, circleIntegral_def]; split_ifs
  · exact intervalIntegral.integral_sub
      (intervalIntegrable_of_mem_Icc ha hb hg) (intervalIntegrable_of_mem_Icc ha hb hh)
  · rw [intervalIntegral.integral_sub
        (intervalIntegrable_of_mem_Icc ha h1 hg) (intervalIntegrable_of_mem_Icc ha h1 hh),
      intervalIntegral.integral_sub
        (intervalIntegrable_of_mem_Icc h0 hb hg) (intervalIntegrable_of_mem_Icc h0 hb hh)]; ring

/-- Circular integration commutes with scalar multiplication. -/
theorem circleIntegral_smul (a b c : ℝ) (g : ℝ → ℝ) :
    circleIntegral a b (fun x ↦ c * g x) = c * circleIntegral a b g := by
  rw [circleIntegral_def, circleIntegral_def]; split_ifs
  · exact intervalIntegral.integral_const_mul c g
  · rw [intervalIntegral.integral_const_mul c g, intervalIntegral.integral_const_mul c g, mul_add]

/-- Circular integration is monotone for integrable functions on `[0, 1]`. -/
theorem circleIntegral_mono {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) {g h : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hh : IntervalIntegrable h volume 0 1) (hgh : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x ≤ h x) :
    circleIntegral a b g ≤ circleIntegral a b h := by
  have hdiff : 0 ≤ circleIntegral a b (fun x ↦ h x - g x) :=
    circleIntegral_nonneg ha hb fun x hx ↦ sub_nonneg.mpr (hgh x hx)
  rw [circleIntegral_sub ha hb hh hg] at hdiff; linarith

/-- Circular integrals over complementary arcs between distinct points in `[0, 1]` sum to the
full integral over `[0, 1]`. -/
theorem circleIntegral_add_symm {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≠ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) :
    circleIntegral a b g + circleIntegral b a g = ∫ x in (0 : ℝ)..1, g x := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [circleIntegral_of_le hlt.le, circleIntegral_of_lt hlt]
    have h1' := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_Icc h0 ha hg) (intervalIntegrable_of_mem_Icc ha hb hg)
    have h2' := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_Icc h0 hb hg) (intervalIntegrable_of_mem_Icc hb h1 hg)
    linarith
  · rw [circleIntegral_of_lt hgt, circleIntegral_of_le hgt.le]
    have h1' := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_Icc h0 hb hg) (intervalIntegrable_of_mem_Icc hb ha hg)
    have h2' := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_Icc h0 ha hg) (intervalIntegrable_of_mem_Icc ha h1 hg)
    linarith

/-- A circular integral of a nonnegative integrable function is bounded above by the full
integral over `[0, 1]`. -/
theorem circleIntegral_le_integral_zero_one {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hg_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x) :
    circleIntegral a b g ≤ ∫ x in (0 : ℝ)..1, g x := by
  by_cases hab : a = b
  · subst hab; rw [circleIntegral_self]
    exact intervalIntegral.integral_nonneg zero_le_one hg_nonneg
  · linarith [circleIntegral_add_symm ha hb hab hg, circleIntegral_nonneg hb ha hg_nonneg]

/-- Pointwise congruence on `[0, 1]` for circular integrals. -/
lemma circleIntegral_congr_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) {g h : ℝ → ℝ}
    (hgh : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = h x) :
    circleIntegral a b g = circleIntegral a b h := by
  rw [circleIntegral_def, circleIntegral_def]; split_ifs with hab
  · exact intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hab] at hx; exact hgh x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  · congr 1
    · exact intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le ha.2] at hx; exact hgh x ⟨ha.1.trans hx.1, hx.2⟩
    · exact intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hb.1] at hx; exact hgh x ⟨hx.1, hx.2.trans hb.2⟩

/-- Almost-everywhere congruence on `[0, 1]` for circular integrals. -/
lemma circleIntegral_congr_ae_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) {g h : ℝ → ℝ}
    (hgh : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), g x = h x) :
    circleIntegral a b g = circleIntegral a b h := by
  have hae := (ae_restrict_iff' measurableSet_Icc).mp hgh
  have hmono {c d : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1)
      (hcd : c ≤ d) : ∫ x in c..d, g x = ∫ x in c..d, h x := by
    rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hcd]
    exact setIntegral_congr_ae measurableSet_Ioc
      (hae.mono fun x hx hmem ↦ hx ⟨hc.1.trans hmem.1.le, hmem.2.trans hd.2⟩)
  rw [circleIntegral_def, circleIntegral_def]; split_ifs with hab
  · exact hmono ha hb hab
  · rw [hmono ha ⟨zero_le_one, le_rfl⟩ ha.2, hmono ⟨le_rfl, zero_le_one⟩ hb hb.1]

/-- Bound on the absolute value of a circular integral from a uniform bound on `[0, 1]`. -/
lemma abs_circleIntegral_le_of_bound {a b B : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hB : 0 ≤ B) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) (hbd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |g u| ≤ B) :
    |circleIntegral a b g| ≤ B := by
  have h1 : circleIntegral a b g ≤ B :=
    (circleIntegral_mono ha hb hg intervalIntegrable_const fun u hu ↦
      le_trans (le_abs_self _) (hbd u hu)).trans <|
      (circleIntegral_le_integral_zero_one ha hb intervalIntegrable_const fun _ _ ↦ hB).trans_eq
        (by simp)
  have h2 : -B ≤ circleIntegral a b g := by
    have := circleIntegral_mono ha hb intervalIntegrable_const hg fun u hu ↦
      neg_le_of_abs_le (hbd u hu)
    have h3 : -B ≤ circleIntegral a b (fun _ ↦ -B) := by
      have heq : (fun _ : ℝ ↦ -B) = fun _ ↦ (-1 : ℝ) * B := by ext; ring
      rw [heq, circleIntegral_smul]
      nlinarith [circleIntegral_le_integral_zero_one ha hb intervalIntegrable_const fun _ _ ↦ hB,
        show ∫ _ in (0 : ℝ)..1, B = B by simp]
    exact h3.trans this
  exact abs_le.mpr ⟨h2, h1⟩

/-- Characterization of points `u` lying on the clockwise arc from `x` to `y`. -/
lemma circleDist_add_eq_iff (x u y : ℝ) :
    circleDist x u + circleDist u y = circleDist x y ↔
      (x ≤ y ∧ x ≤ u ∧ u ≤ y) ∨ (y < x ∧ (x ≤ u ∨ u ≤ y)) := by
  rcases le_or_gt x y with hxy | hxy <;> rcases le_or_gt x u with hxu | hxu <;>
    rcases le_or_gt u y with huy | huy
  · rw [circleDist_of_le hxy, circleDist_of_le hxu, circleDist_of_le huy]
    exact ⟨fun _ ↦ Or.inl ⟨hxy, hxu, huy⟩, fun _ ↦ by ring⟩
  · rw [circleDist_of_le hxy, circleDist_of_le hxu, circleDist_of_lt huy]
    exact ⟨fun h ↦ absurd h (by linarith),
      fun h ↦ by rcases h with ⟨_, _, h3⟩ | ⟨h1, _⟩ <;> linarith⟩
  · rw [circleDist_of_le hxy, circleDist_of_lt hxu, circleDist_of_le huy]
    exact ⟨fun h ↦ absurd h (by linarith),
      fun h ↦ by rcases h with ⟨_, h2, _⟩ | ⟨h1, _⟩ <;> linarith⟩
  · rw [circleDist_of_le hxy, circleDist_of_lt hxu, circleDist_of_lt huy]
    exact ⟨fun h ↦ absurd h (by linarith),
      fun h ↦ by rcases h with ⟨_, h2, _⟩ | ⟨h1, _⟩ <;> linarith⟩
  · rw [circleDist_of_lt hxy, circleDist_of_le hxu, circleDist_of_le huy]
    exact ⟨fun h ↦ absurd h (by linarith),
      fun h ↦ by rcases h with ⟨h1, _, _⟩ | ⟨_, h2 | h2⟩ <;> linarith⟩
  · rw [circleDist_of_lt hxy, circleDist_of_le hxu, circleDist_of_lt huy]
    exact ⟨fun _ ↦ Or.inr ⟨hxy, Or.inl hxu⟩, fun _ ↦ by ring⟩
  · rw [circleDist_of_lt hxy, circleDist_of_lt hxu, circleDist_of_le huy]
    exact ⟨fun _ ↦ Or.inr ⟨hxy, Or.inr huy⟩, fun _ ↦ by ring⟩
  · rw [circleDist_of_lt hxy, circleDist_of_lt hxu, circleDist_of_lt huy]
    exact ⟨fun h ↦ absurd h (by linarith),
      fun h ↦ by rcases h with ⟨h1, _, _⟩ | ⟨_, h2 | h2⟩ <;> linarith⟩

/-- Additivity of the circular integral when `u` lies on the clockwise arc from `x` to `y`. -/
theorem circleIntegral_split_of_mem {x u y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hmem : circleDist x u + circleDist u y = circleDist x y)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) :
    circleIntegral x u g + circleIntegral u y g = circleIntegral x y g := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases (circleDist_add_eq_iff x u y).mp hmem with ⟨hxy, hxu, huy⟩ | ⟨hyx, hxu | huy⟩
  · rw [circleIntegral_of_le hxu, circleIntegral_of_le huy, circleIntegral_of_le hxy]
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_Icc hx hu hg) (intervalIntegrable_of_mem_Icc hu hy hg)
  · rw [circleIntegral_of_le hxu, circleIntegral_of_lt (lt_of_lt_of_le hyx hxu),
      circleIntegral_of_lt hyx]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_Icc hx hu hg) (intervalIntegrable_of_mem_Icc hu h1 hg)]
  · rw [circleIntegral_of_lt (lt_of_le_of_lt huy hyx), circleIntegral_of_le huy,
      circleIntegral_of_lt hyx]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_Icc h0 hu hg) (intervalIntegrable_of_mem_Icc hu hy hg)]

private lemma setIntegral_Iic_eq_interval {a b u : ℝ} (hau : a ≤ u) (hub : u ≤ b) (h : ℝ → ℝ) :
    (∫ z in Set.Icc a b, if z ≤ u then h z else 0) = ∫ z in a..u, h z := by
  have hset : Set.Icc a b ∩ Set.Iic u = Set.Icc a u := by
    ext z
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hub⟩, h2⟩⟩
  have heq : (fun z ↦ if z ≤ u then h z else 0) = (Set.Iic u).indicator h := by
    ext z; by_cases hzu : z ≤ u <;> simp [hzu]
  rw [heq, setIntegral_indicator measurableSet_Iic, hset,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hau]

private lemma setIntegral_Ici_eq_interval {a b z : ℝ} (haz : a ≤ z) (hzb : z ≤ b) (g : ℝ → ℝ) :
    (∫ u in Set.Icc a b, if z ≤ u then g u else 0) = ∫ u in z..b, g u := by
  have hset : Set.Icc a b ∩ Set.Ici z = Set.Icc z b := by
    ext u
    exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨haz.trans h1, h2⟩, h1⟩⟩
  have heq : (fun u ↦ if z ≤ u then g u else 0) = (Set.Ici z).indicator g := by
    ext u; by_cases hzu : z ≤ u <;> simp [hzu]
  rw [heq, setIntegral_indicator measurableSet_Ici, hset,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hzb]

private lemma intervalIntegral_fubini_triangle_aux {a b : ℝ} (hab : a ≤ b) {g h : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hh : IntervalIntegrable h volume a b) :
    Integrable (Function.uncurry fun u z : ℝ ↦ if z ≤ u then g u * h z else 0)
      ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b))) := by
  have hprod := (integrable_Icc_of_intervalIntegrable hab hg).mul_prod
    (integrable_Icc_of_intervalIntegrable hab hh)
  refine (hprod.indicator (measurableSet_le measurable_snd measurable_fst)).congr
    (ae_of_all _ fun p ↦ ?_)
  by_cases hp : p.2 ≤ p.1 <;> simp [Function.uncurry, hp]

/-- Triangular Fubini identity for interval integrals on `[a, b]`. -/
lemma intervalIntegral_fubini_triangle {a b : ℝ} (hab : a ≤ b) {g h : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hh : IntervalIntegrable h volume a b) :
    (∫ u in a..b, g u * (∫ z in a..u, h z)) = ∫ z in a..b, h z * (∫ u in z..b, g u) := by
  have hswap := MeasureTheory.integral_integral_swap
    (intervalIntegral_fubini_triangle_aux hab hg hh)
  have hlhs : (∫ u in Set.Icc a b, ∫ z in Set.Icc a b, if z ≤ u then g u * h z else 0) =
      ∫ u in a..b, g u * (∫ z in a..u, h z) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
    have hrw : (fun z ↦ if z ≤ u then g u * h z else 0) =
        fun z ↦ g u * (if z ≤ u then h z else 0) := by ext z; split_ifs <;> ring
    rw [hrw, integral_const_mul, setIntegral_Iic_eq_interval hu.1 hu.2 h]
  have hrhs : (∫ z in Set.Icc a b, ∫ u in Set.Icc a b, if z ≤ u then g u * h z else 0) =
      ∫ z in a..b, h z * (∫ u in z..b, g u) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun z hz ↦ ?_
    have hrw : (fun u ↦ if z ≤ u then g u * h z else 0) =
        fun u ↦ h z * (if z ≤ u then g u else 0) := by ext u; split_ifs <;> ring
    rw [hrw, integral_const_mul, setIntegral_Ici_eq_interval hz.1 hz.2 g]
  linarith

/-- Interval integrability of `u ↦ g u * ∫ z in a..u, h z` on `[a, b]`. -/
lemma intervalIntegrable_mul_integral_left {a b : ℝ} (hab : a ≤ b) {g h : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hh : IntervalIntegrable h volume a b) :
    IntervalIntegrable (fun u ↦ g u * ∫ z in a..u, h z) volume a b := by
  refine intervalIntegrable_of_integrable_Icc hab
    ((intervalIntegral_fubini_triangle_aux hab hg hh).integral_prod_left.congr
      (ae_restrict_of_forall_mem measurableSet_Icc fun u hu ↦ ?_))
  have hrw : (fun z ↦ if z ≤ u then g u * h z else 0) =
      fun z ↦ g u * (if z ≤ u then h z else 0) := by ext z; split_ifs <;> ring
  dsimp only [Function.uncurry]
  rw [hrw, integral_const_mul, setIntegral_Iic_eq_interval hu.1 hu.2 h]

/-- Interval integrability of `z ↦ h z * ∫ u in z..b, g u` on `[a, b]`. -/
lemma intervalIntegrable_mul_integral_right {a b : ℝ} (hab : a ≤ b) {g h : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hh : IntervalIntegrable h volume a b) :
    IntervalIntegrable (fun z ↦ h z * ∫ u in z..b, g u) volume a b := by
  refine intervalIntegrable_of_integrable_Icc hab
    ((intervalIntegral_fubini_triangle_aux hab hg hh).integral_prod_right.congr
      (ae_restrict_of_forall_mem measurableSet_Icc fun z hz ↦ ?_))
  have hrw : (fun u ↦ if z ≤ u then g u * h z else 0) =
      fun u ↦ h z * (if z ≤ u then g u else 0) := by ext u; split_ifs <;> ring
  dsimp only [Function.uncurry]
  rw [hrw, integral_const_mul, setIntegral_Ici_eq_interval hz.1 hz.2 g]

/-- Triangular Fubini theorem on the circle: changing the order of integration in nested
circular integrals over `[x, y]`. -/
theorem circleIntegral_fubini_triangle {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) {g h : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hh : IntervalIntegrable h volume 0 1) :
    circleIntegral x y (fun u ↦ g u * circleIntegral x u h) =
      circleIntegral x y (fun z ↦ h z * circleIntegral z y g) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  by_cases hxy : x ≤ y
  · rw [circleIntegral_of_le hxy, circleIntegral_of_le hxy]
    have hl : ∫ u in x..y, g u * circleIntegral x u h =
        ∫ u in x..y, g u * ∫ z in x..u, h z :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hxy] at hu; rw [circleIntegral_of_le hu.1]
    have hr : ∫ z in x..y, h z * circleIntegral z y g =
        ∫ z in x..y, h z * ∫ u in z..y, g u :=
      intervalIntegral.integral_congr fun z hz ↦ by
        rw [Set.uIcc_of_le hxy] at hz; rw [circleIntegral_of_le hz.2]
    rw [hl, hr]
    exact intervalIntegral_fubini_triangle hxy
      (intervalIntegrable_of_mem_Icc hx hy hg) (intervalIntegrable_of_mem_Icc hx hy hh)
  · have hyx : y < x := lt_of_not_ge hxy
    rw [circleIntegral_of_lt hyx, circleIntegral_of_lt hyx]
    have hL1 : ∫ u in x..1, g u * circleIntegral x u h =
        ∫ u in x..1, g u * ∫ z in x..u, h z :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hx.2] at hu; rw [circleIntegral_of_le hu.1]
    have hL2 : ∫ u in 0..y, g u * circleIntegral x u h =
        ∫ u in 0..y, ((g u * ∫ z in x..1, h z) + (g u * ∫ z in 0..u, h z)) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hy.1] at hu
        rw [circleIntegral_of_lt (lt_of_le_of_lt hu.2 hyx), mul_add]
    have hR1 : ∫ z in x..1, h z * circleIntegral z y g =
        ∫ z in x..1, ((h z * ∫ u in z..1, g u) + (h z * ∫ u in 0..y, g u)) :=
      intervalIntegral.integral_congr fun z hz ↦ by
        rw [Set.uIcc_of_le hx.2] at hz
        rw [circleIntegral_of_lt (lt_of_lt_of_le hyx hz.1), mul_add]
    have hR2 : ∫ z in 0..y, h z * circleIntegral z y g =
        ∫ z in 0..y, h z * ∫ u in z..y, g u :=
      intervalIntegral.integral_congr fun z hz ↦ by
        rw [Set.uIcc_of_le hy.1] at hz; rw [circleIntegral_of_le hz.2]
    have hgx1 := intervalIntegrable_of_mem_Icc hx h1 hg
    have hhx1 := intervalIntegrable_of_mem_Icc hx h1 hh
    have hg0y := intervalIntegrable_of_mem_Icc h0 hy hg
    have hh0y := intervalIntegrable_of_mem_Icc h0 hy hh
    rw [hL1, hL2, hR1, hR2,
      intervalIntegral.integral_add (hg0y.mul_const _)
        (intervalIntegrable_mul_integral_left hy.1 hg0y hh0y),
      intervalIntegral.integral_add
        (intervalIntegrable_mul_integral_right hx.2 hgx1 hhx1) (hhx1.mul_const _),
      intervalIntegral_fubini_triangle hx.2 hgx1 hhx1,
      intervalIntegral_fubini_triangle hy.1 hg0y hh0y,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]; ring

/-- Interval integrability of `u ↦ g u * circleIntegral x u h` on `[0, 1]`. -/
lemma intervalIntegrable_mul_circleIntegral {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {g h : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hh : IntervalIntegrable h volume 0 1) :
    IntervalIntegrable (fun u ↦ g u * circleIntegral x u h) volume 0 1 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0x : IntervalIntegrable (fun u ↦ g u * circleIntegral x u h) volume 0 x := by
    have hg0x := intervalIntegrable_of_mem_Icc h0 hx hg
    have hh0x := intervalIntegrable_of_mem_Icc h0 hx hh
    refine IntervalIntegrable.congr_ae ((hg0x.mul_const (∫ z in x..1, h z)).add
      (intervalIntegrable_mul_integral_left hx.1 hg0x hh0x)) ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton x)) fun u hux hu ↦ by
      rw [Set.uIoc_of_le hx.1] at hu
      rw [circleIntegral_of_lt (lt_of_le_of_ne hu.2 hux), mul_add]
  have hx1 : IntervalIntegrable (fun u ↦ g u * circleIntegral x u h) volume x 1 := by
    have hgx1 := intervalIntegrable_of_mem_Icc hx h1 hg
    have hhx1 := intervalIntegrable_of_mem_Icc hx h1 hh
    refine IntervalIntegrable.congr_ae (intervalIntegrable_mul_integral_left hx.2 hgx1 hhx1) ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact ae_of_all _ fun u hu ↦ by
      rw [Set.uIoc_of_le hx.2] at hu; rw [circleIntegral_of_le hu.1.le]
  exact h0x.trans hx1

/-- Interval integrability of `u ↦ g u * circleIntegral u y h` on `[0, 1]`. -/
lemma intervalIntegrable_mul_circleIntegral_right {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    {g h : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hh : IntervalIntegrable h volume 0 1) :
    IntervalIntegrable (fun u ↦ g u * circleIntegral u y h) volume 0 1 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0y : IntervalIntegrable (fun u ↦ g u * circleIntegral u y h) volume 0 y := by
    refine IntervalIntegrable.congr_ae (intervalIntegrable_mul_integral_right hy.1
      (intervalIntegrable_of_mem_Icc h0 hy hh) (intervalIntegrable_of_mem_Icc h0 hy hg)) ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact ae_of_all _ fun u hu ↦ by
      rw [Set.uIoc_of_le hy.1] at hu; rw [circleIntegral_of_le hu.2]
  have hy1 : IntervalIntegrable (fun u ↦ g u * circleIntegral u y h) volume y 1 := by
    have hgy1 := intervalIntegrable_of_mem_Icc hy h1 hg
    have hhy1 := intervalIntegrable_of_mem_Icc hy h1 hh
    refine IntervalIntegrable.congr_ae ((intervalIntegrable_mul_integral_right hy.2 hhy1 hgy1).add
      (hgy1.mul_const (∫ z in 0..y, h z))) ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact Filter.Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton y)) fun u huy hu ↦ by
      rw [Set.uIoc_of_le hy.2] at hu
      have huy' : y ≠ u := fun h ↦ huy h.symm
      rw [circleIntegral_of_lt (lt_of_le_of_ne hu.1.le huy'), mul_add]
  exact h0y.trans hy1

/-- Symmetric Fubini identity on the circle:
$\int_x^{y*} h(u) (\int_x^{u*} h + \int_y^{u*} h)\,\mathrm{d}u = (\int_0^1 h) \int_x^{y*} h$. -/
theorem circleIntegral_symm_fubini {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 1) :
    circleIntegral x y (fun u ↦ h u * (circleIntegral x u h + circleIntegral y u h)) =
      (∫ z in (0 : ℝ)..1, h z) * circleIntegral x y h := by
  have hint_x := intervalIntegrable_mul_circleIntegral hx hh hh
  have hint_y := intervalIntegrable_mul_circleIntegral hy hh hh
  have hint_r := intervalIntegrable_mul_circleIntegral_right hy hh hh
  have heq : (fun u ↦ h u * (circleIntegral x u h + circleIntegral y u h)) =
      fun u ↦ h u * circleIntegral x u h + h u * circleIntegral y u h := by ext u; ring
  have hcomb : (circleIntegral x y fun z ↦ h z * circleIntegral z y h) +
      (circleIntegral x y fun u ↦ h u * circleIntegral y u h) =
      circleIntegral x y (fun u ↦ h u * circleIntegral u y h + h u * circleIntegral y u h) :=
    (circleIntegral_add hx hy hint_r hint_y).symm
  rw [heq, circleIntegral_add hx hy hint_x hint_y, circleIntegral_fubini_triangle hx hy hh hh,
    hcomb]
  have hae : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      h u * circleIntegral u y h + h u * circleIntegral y u h =
        (∫ z in (0 : ℝ)..1, h z) * h u := by
    have hne : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), u ≠ y :=
      ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton y))
    filter_upwards [hne, ae_restrict_mem measurableSet_Icc] with u huy hu
    rw [← mul_add, circleIntegral_add_symm hu hy huy hh, mul_comm]
  rw [circleIntegral_congr_ae_Icc hx hy hae, circleIntegral_smul]

end CircleCalculus

end Papers.arxiv_2503_04448
