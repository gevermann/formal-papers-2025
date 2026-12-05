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

public import Papers.arxiv_2503_04448.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2503_04448.CircleTransforms

/-!
# Analytical Picard Iteration and Existence-Uniqueness for the Auxiliary Integral Equation

Bounded measurable function space `BddMeasIcc2` and supremum norm `supNormIcc2` on $[0, 1]^2$,
analytical Picard operator `picardStep`, iterates `picardIter`, unique fixed point `picardLimit`,
a-posteriori convergence and stopping error bounds, sharp pointwise and $y$-averaged bounds on
`picardLimit`, and batch-excess specializations `bK`, `gKSolution`, and `fKSolution` for
Tim Engels, Ivo Adan, Onno Boxma, and Jacques Resing, *Polling on a circle with non-uniform
batch arrivals* (`arXiv:2503.04448`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.04448».BddMeasIcc2`, `supNormIcc2`: bounded measurable functions and
  supremum norm on $[0, 1]^2$.
* `Papers.«arxiv-2503.04448».PollingCircle.picardKernel`, `picardStep`, `picardIter`,
  `IsPicardSolution`, `fOfG`: analytical Picard operator, iterates, fixed-point predicate, and
  density-rescaling transformation.
* `Papers.«arxiv-2503.04448».PollingCircle.abs_picardKernel_le`,
  `abs_iterate_picardKernel_add_two_le`: contraction estimates via circular Fubini symmetry.
* `Papers.«arxiv-2503.04448».PollingCircle.picardLimit`, `bddMeasIcc2_picardLimit`,
  `tendsto_picardIter`, `isPicardSolution_picardLimit`, `eq_picardLimit_of_isPicardSolution`:
  existence, global convergence, and uniqueness of the fixed point.
* `Papers.«arxiv-2503.04448».PollingCircle.exists_picardIter_stopping`,
  `abs_picardIter_sub_picardLimit_le`, `abs_fOfG_picardIter_sub_le`: stopping termination and
  a-posteriori approximation error bounds.
* `Papers.«arxiv-2503.04448».PollingCircle.abs_picardLimit_le`, `integral_abs_picardLimit_le`,
  `bK`, `gKSolution`, `fKSolution`: pointwise and $y$-averaged fixed-point bounds and
  batch-excess specializations.

## Source correspondence

* Section 4.4 (`main.tex`, `sec:successive`, lines 710–809):
  auxiliary integral equation \eqref{eq:fpe_g_general}, batch inhomogeneous term $b(x, y)$,
  successive-substitution algorithm, Lemma `lemma:PicardAnalytical`
  (\eqref{eq:convergence1}–\eqref{eq:convergence2}), and its Corollary.
* Appendix C (`main.tex`, Lemma `lemma:gproperties`, lines 2263–2267): pointwise bound
  \eqref{eq:app_boundg} on $g^*(x, y)$.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

section BddMeasIcc2

private abbrev unitSq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

private lemma measurableSet_unitSq : MeasurableSet unitSq :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma measurable_indicator_unitSq {g : ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (heq : ∀ p ∈ unitSq, g p.1 p.2 = F p) :
    Measurable (unitSq.indicator (Function.uncurry g)) := by
  have h : unitSq.indicator (Function.uncurry g) = unitSq.indicator F := by
    ext p; by_cases hp : p ∈ unitSq
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]; exact heq p hp
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
  rw [h]; exact hF.indicator measurableSet_unitSq

private lemma intervalIntegrable_of_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1) :
    IntervalIntegrable g volume a b :=
  hg.mono_set (Set.uIcc_subset_uIcc (by simpa using ha) (by simpa using hb))

private lemma intervalIntegrable_of_integrable_Icc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : Integrable g (volume.restrict (Set.Icc a b))) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  rwa [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma setIntegral_Iic_eq_interval {a b u : ℝ} (hau : a ≤ u) (hub : u ≤ b) (h : ℝ → ℝ) :
    (∫ z in Set.Icc a b, if z ≤ u then h z else 0) = ∫ z in a..u, h z := by
  have hset : Set.Icc a b ∩ Set.Iic u = Set.Icc a u := by
    ext z; exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hub⟩, h2⟩⟩
  have heq : (fun z ↦ if z ≤ u then h z else 0) = (Set.Iic u).indicator h := by
    ext z; by_cases hzu : z ≤ u <;> simp [hzu]
  rw [heq, setIntegral_indicator measurableSet_Iic, hset,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hau]

private lemma abs_circleIntegral_le_circleIntegral_abs {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    |circleIntegral a b f| ≤ circleIntegral a b (fun u ↦ |f u|) := by
  have hstep {c d : ℝ} (hcd : c ≤ d) : |∫ x in c..d, f x| ≤ ∫ x in c..d, |f x| := by
    have h := intervalIntegral.norm_integral_le_integral_norm (f := f) (μ := volume) hcd
    simpa only [Real.norm_eq_abs] using h
  rw [circleIntegral_def, circleIntegral_def]
  split_ifs with hab
  · exact hstep hab
  · exact (abs_add_le _ _).trans (add_le_add (hstep ha.2) (hstep hb.1))

/-- Predicate that $g : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is jointly measurable and
uniformly bounded on the unit square $[0, 1]^2$. -/
def BddMeasIcc2 (g : ℝ → ℝ → ℝ) : Prop :=
  Measurable ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (Function.uncurry g)) ∧
    ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |g x y| ≤ C

/-- Unfolding equivalence for `BddMeasIcc2`. -/
theorem bddMeasIcc2_iff (g : ℝ → ℝ → ℝ) : BddMeasIcc2 g ↔
    Measurable ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).indicator (Function.uncurry g)) ∧
      ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |g x y| ≤ C :=
  Iff.rfl

/-- The identically zero function belongs to `BddMeasIcc2`. -/
theorem BddMeasIcc2.zero : BddMeasIcc2 (fun _ _ ↦ 0) :=
  ⟨measurable_indicator_unitSq (F := fun _ ↦ 0) measurable_const (fun _ _ ↦ rfl),
    0, fun _ _ _ _ ↦ by simp⟩

/-- `BddMeasIcc2` is closed under pointwise addition. -/
theorem BddMeasIcc2.add {g₁ g₂ : ℝ → ℝ → ℝ} (h₁ : BddMeasIcc2 g₁) (h₂ : BddMeasIcc2 g₂) :
    BddMeasIcc2 (fun x y ↦ g₁ x y + g₂ x y) := by
  obtain ⟨hm₁, C₁, hC₁⟩ := h₁; obtain ⟨hm₂, C₂, hC₂⟩ := h₂
  exact ⟨measurable_indicator_unitSq
      (F := fun p ↦ unitSq.indicator (Function.uncurry g₁) p +
        unitSq.indicator (Function.uncurry g₂) p)
      (hm₁.add hm₂) (fun p hp ↦ by rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]; rfl),
    C₁ + C₂, fun x hx y hy ↦ (abs_add_le _ _).trans (add_le_add (hC₁ x hx y hy) (hC₂ x hx y hy))⟩

/-- `BddMeasIcc2` is closed under scalar multiplication. -/
theorem BddMeasIcc2.const_mul (c : ℝ) {g : ℝ → ℝ → ℝ} (hg : BddMeasIcc2 g) :
    BddMeasIcc2 (fun x y ↦ c * g x y) := by
  obtain ⟨hm, C, hC⟩ := hg
  refine ⟨measurable_indicator_unitSq
      (F := fun p ↦ c * unitSq.indicator (Function.uncurry g) p)
      (measurable_const.mul hm) (fun p hp ↦ by rw [Set.indicator_of_mem hp]; rfl),
    |c| * max 0 C, fun x hx y hy ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((hC x hx y hy).trans (le_max_right 0 C)) (abs_nonneg c)

/-- `BddMeasIcc2` is closed under pointwise subtraction. -/
theorem BddMeasIcc2.sub {g₁ g₂ : ℝ → ℝ → ℝ} (h₁ : BddMeasIcc2 g₁) (h₂ : BddMeasIcc2 g₂) :
    BddMeasIcc2 (fun x y ↦ g₁ x y - g₂ x y) := by
  have heq : (fun x y ↦ g₁ x y - g₂ x y) = fun x y ↦ g₁ x y + (-1 : ℝ) * g₂ x y := by
    ext x y; ring
  rw [heq]; exact h₁.add (h₂.const_mul (-1))

/-- `BddMeasIcc2` is closed under pointwise absolute value. -/
theorem BddMeasIcc2.abs {g : ℝ → ℝ → ℝ} (hg : BddMeasIcc2 g) :
    BddMeasIcc2 (fun x y ↦ |g x y|) := by
  obtain ⟨hm, C, hC⟩ := hg
  exact ⟨measurable_indicator_unitSq
      (F := fun p ↦ |unitSq.indicator (Function.uncurry g) p|)
      (continuous_abs.measurable.comp hm) (fun p hp ↦ by rw [Set.indicator_of_mem hp]; rfl),
    C, fun x hx y hy ↦ by simpa only [abs_abs] using hC x hx y hy⟩

/-- Every horizontal slice `u ↦ g x u` (`x ∈ [0, 1]`) of `g` satisfying `BddMeasIcc2 g` is
interval-integrable on `[0, 1]`. -/
theorem BddMeasIcc2.intervalIntegrable_right {g : ℝ → ℝ → ℝ} (hg : BddMeasIcc2 g)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun u ↦ g x u) volume 0 1 := by
  obtain ⟨hm, C, hC⟩ := hg
  have hm_s : Measurable fun u : ℝ ↦ unitSq.indicator (Function.uncurry g) (x, u) :=
    hm.comp (measurable_const.prodMk measurable_id)
  refine intervalIntegrable_of_integrable_Icc zero_le_one
    ⟨hm_s.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ by
        dsimp only; rw [Set.indicator_of_mem (Set.mk_mem_prod hx hu)]; rfl),
      HasFiniteIntegral.of_bounded (C := C)
        ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ hC x hx u hu)⟩

/-- Supremum norm $\sup_{(x, y) \in [0, 1]^2} |g(x, y)|$ on the unit square $[0, 1]^2$. -/
def supNormIcc2 (g : ℝ → ℝ → ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ |g p.1 p.2|) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))

/-- Definitional formula for `supNormIcc2`. -/
theorem supNormIcc2_def (g : ℝ → ℝ → ℝ) :
    supNormIcc2 g =
      sSup ((fun p : ℝ × ℝ ↦ |g p.1 p.2|) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
  (rfl)

/-- The supremum norm on $[0, 1]^2$ is always nonnegative. -/
theorem supNormIcc2_nonneg (g : ℝ → ℝ → ℝ) : 0 ≤ supNormIcc2 g :=
  Real.sSup_nonneg (by rintro _ ⟨p, _, rfl⟩; exact abs_nonneg _)

/-- Upper bound on `supNormIcc2 g` from a pointwise bound on `[0, 1]^2`. -/
theorem supNormIcc2_le {g : ℝ → ℝ → ℝ} {C : ℝ}
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |g x y| ≤ C) :
    supNormIcc2 g ≤ C := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSq := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  exact csSup_le ⟨|g 0 0|, (0, 0), h0, rfl⟩ (by rintro _ ⟨p, hp, rfl⟩; exact h p.1 hp.1 p.2 hp.2)

/-- Pointwise bound `|g x y| ≤ supNormIcc2 g` on `[0, 1]^2` for `BddMeasIcc2 g`. -/
theorem abs_le_supNormIcc2 {g : ℝ → ℝ → ℝ} (hg : BddMeasIcc2 g)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |g x y| ≤ supNormIcc2 g := by
  obtain ⟨_, C, hC⟩ := hg
  exact le_csSup ⟨C, by rintro _ ⟨p, hp, rfl⟩; exact hC p.1 hp.1 p.2 hp.2⟩ ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- Characterization `supNormIcc2 g ≤ C` via pointwise bounds on `[0, 1]^2` under
`BddMeasIcc2 g`. -/
theorem supNormIcc2_le_iff {g : ℝ → ℝ → ℝ} (hg : BddMeasIcc2 g) {C : ℝ} :
    supNormIcc2 g ≤ C ↔ ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |g x y| ≤ C :=
  ⟨fun hle _ hx _ hy ↦ (abs_le_supNormIcc2 hg hx hy).trans hle, supNormIcc2_le⟩

/-- Symmetry of `supNormIcc2` under swapping the order of subtraction. -/
theorem supNormIcc2_sub_comm (g₁ g₂ : ℝ → ℝ → ℝ) :
    supNormIcc2 (fun x y ↦ g₁ x y - g₂ x y) = supNormIcc2 (fun x y ↦ g₂ x y - g₁ x y) := by
  simp only [supNormIcc2_def, abs_sub_comm]

@[simp]
theorem supNormIcc2_zero : supNormIcc2 (fun _ _ ↦ 0) = 0 :=
  le_antisymm (supNormIcc2_le fun _ _ _ _ ↦ by simp) (supNormIcc2_nonneg _)

end BddMeasIcc2

namespace PollingCircle

section PicardOperator

/-- Linear homogeneous circular integral operator
$g \mapsto (x, y) \mapsto \rho \pi(y) \int_x^{y*} [g(x, u) + g(y, u)]\,\mathrm{d}u$. -/
def picardKernel (pc : PollingCircle) (g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  pc.rho * pc.pi y * circleIntegral x y (fun u ↦ g x u + g y u)

/-- Definitional formula for `PollingCircle.picardKernel`. -/
theorem picardKernel_def (pc : PollingCircle) (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    pc.picardKernel g x y = pc.rho * pc.pi y * circleIntegral x y (fun u ↦ g x u + g y u) :=
  (rfl)

/-- Analytical Picard step operator
$g \mapsto (x, y) \mapsto \rho \pi(y) \int_x^{y*} [g(x, u) + g(y, u)]\,\mathrm{d}u + b(x, y)$. -/
def picardStep (pc : PollingCircle) (b g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  pc.picardKernel g x y + b x y

/-- Definitional formula for `PollingCircle.picardStep`. -/
theorem picardStep_def (pc : PollingCircle) (b g : ℝ → ℝ → ℝ) (x y : ℝ) :
    pc.picardStep b g x y = pc.picardKernel g x y + b x y := (rfl)

/-- Successive-substitution iterates $g_n$ starting from initial function $g_0$. -/
def picardIter (pc : PollingCircle) (b g₀ : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => g₀
  | n + 1 => pc.picardStep b (pc.picardIter b g₀ n)

@[simp]
theorem picardIter_zero (pc : PollingCircle) (b g₀ : ℝ → ℝ → ℝ) :
    pc.picardIter b g₀ 0 = g₀ := (rfl)

@[simp]
theorem picardIter_succ (pc : PollingCircle) (b g₀ : ℝ → ℝ → ℝ) (n : ℕ) :
    pc.picardIter b g₀ (n + 1) = pc.picardStep b (pc.picardIter b g₀ n) := (rfl)

/-- Predicate that $g$ solves the auxiliary fixed-point integral equation on $[0, 1]^2$. -/
def IsPicardSolution (pc : PollingCircle) (b g : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, g x y = pc.picardStep b g x y

/-- Unfolding equivalence for `PollingCircle.IsPicardSolution`. -/
theorem isPicardSolution_iff (pc : PollingCircle) (b g : ℝ → ℝ → ℝ) :
    pc.IsPicardSolution b g ↔
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, g x y = pc.picardStep b g x y :=
  Iff.rfl

/-- Density-rescaling transformation $f(x, y) = \pi(x) g(x, y) / [\rho \pi(y) + 1 - \rho]$ mapping
solutions of the auxiliary equation to solutions of the customer-spread equation. -/
def fOfG (pc : PollingCircle) (g : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  pc.pi x * g x y / pc.serverDensity y

/-- Definitional formula for `PollingCircle.fOfG`. -/
theorem fOfG_def (pc : PollingCircle) (g : ℝ → ℝ → ℝ) (x y : ℝ) :
    pc.fOfG g x y = pc.pi x * g x y / pc.serverDensity y := (rfl)

private lemma picardKernel_congr_Icc2 (pc : PollingCircle) {g₁ g₂ : ℝ → ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, g₁ x y = g₂ x y)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.picardKernel g₁ x y = pc.picardKernel g₂ x y := by
  rw [picardKernel_def, picardKernel_def]
  exact congrArg _ (circleIntegral_congr_Icc hx hy fun u hu ↦ by rw [h x hx u hu, h y hy u hu])

private lemma picardStep_sub (pc : PollingCircle) (b : ℝ → ℝ → ℝ) {g₁ g₂ : ℝ → ℝ → ℝ}
    (hg₁ : BddMeasIcc2 g₁) (hg₂ : BddMeasIcc2 g₂)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.picardStep b g₁ x y - pc.picardStep b g₂ x y =
      pc.picardKernel (fun x' y' ↦ g₁ x' y' - g₂ x' y') x y := by
  rw [picardStep_def, picardStep_def, add_sub_add_right_eq_sub, picardKernel_def,
    picardKernel_def, picardKernel_def, ← mul_sub,
    ← circleIntegral_sub hx hy ((hg₁.intervalIntegrable_right hx).add
      (hg₁.intervalIntegrable_right hy))
      ((hg₂.intervalIntegrable_right hx).add (hg₂.intervalIntegrable_right hy))]
  exact congrArg _ (circleIntegral_congr_Icc hx hy fun _ _ ↦ by ring)

private lemma abs_picardKernel_le_of_bound (pc : PollingCircle) {g : ℝ → ℝ → ℝ}
    (hg : BddMeasIcc2 g) {w : ℝ → ℝ} (hw : IntervalIntegrable w volume 0 1)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hbd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |g x u + g y u| ≤ w u) :
    |pc.picardKernel g x y| ≤ pc.rho * pc.pi y * circleIntegral x y w := by
  rw [picardKernel_def, abs_mul, abs_mul, abs_of_pos pc.rho_pos,
    abs_of_nonneg (pc.hpi_nonneg y hy)]
  have hint := ((hg.intervalIntegrable_right hx).add (hg.intervalIntegrable_right hy)).norm
  exact mul_le_mul_of_nonneg_left
    ((abs_circleIntegral_le_circleIntegral_abs hx hy _).trans (circleIntegral_mono hx hy hint hw
      hbd))
    (mul_nonneg pc.rho_pos.le (pc.hpi_nonneg y hy))

/-- One-step contraction bound `|picardKernel h x y| ≤ 2 ρ π(y) ‖h‖_∞` on `[0, 1]^2`. -/
theorem abs_picardKernel_le (pc : PollingCircle) {h : ℝ → ℝ → ℝ} (hh : BddMeasIcc2 h)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |pc.picardKernel h x y| ≤ 2 * pc.rho * pc.pi y * supNormIcc2 h := by
  have hci : circleIntegral x y (fun _ ↦ 2 * supNormIcc2 h) ≤ 2 * supNormIcc2 h := by
    have hnn := mul_nonneg zero_le_two (supNormIcc2_nonneg h)
    exact (circleIntegral_le_integral_zero_one hx hy intervalIntegrable_const
      fun _ _ ↦ hnn).trans_eq (by simp)
  calc |pc.picardKernel h x y|
      ≤ pc.rho * pc.pi y * circleIntegral x y (fun _ ↦ 2 * supNormIcc2 h) :=
        pc.abs_picardKernel_le_of_bound hh intervalIntegrable_const hx hy fun u hu ↦ by
          linarith [abs_add_le (h x u) (h y u), abs_le_supNormIcc2 hh hx hu,
            abs_le_supNormIcc2 hh hy hu]
    _ ≤ pc.rho * pc.pi y * (2 * supNormIcc2 h) :=
        mul_le_mul_of_nonneg_left hci (mul_nonneg pc.rho_pos.le (pc.hpi_nonneg y hy))
    _ = 2 * pc.rho * pc.pi y * supNormIcc2 h := by ring

/-- `PollingCircle.picardKernel` preserves `BddMeasIcc2`. -/
theorem bddMeasIcc2_picardKernel (pc : PollingCircle) {g : ℝ → ℝ → ℝ} (hg : BddMeasIcc2 g) :
    BddMeasIcc2 (pc.picardKernel g) := by
  classical
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have _ : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
  let g_ind := unitSq.indicator (Function.uncurry g)
  let I_u (sel hi : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
    fun q ↦ ∫ u, (if u ≤ hi q then g_ind (sel q, u) else 0) ∂μ₀
  have hm_I (sel hi : ℝ × ℝ → ℝ) (hsel : Measurable sel) (hhi : Measurable hi) :
      Measurable (I_u sel hi) :=
    ((hg.1.comp ((hsel.comp measurable_fst).prodMk measurable_snd)).ite
      (measurableSet_le measurable_snd (hhi.comp measurable_fst))
      measurable_const).stronglyMeasurable.integral_prod_right.measurable
  let C_u (sel : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun q ↦
    if q.1 ≤ q.2 then I_u sel Prod.snd q - I_u sel Prod.fst q
    else (I_u sel (fun _ ↦ 1) q - I_u sel Prod.fst q) + I_u sel Prod.snd q
  have hm_C (sel : ℝ × ℝ → ℝ) (hsel : Measurable sel) : Measurable (C_u sel) :=
    ((hm_I sel _ hsel measurable_snd).sub (hm_I sel _ hsel measurable_fst)).ite
      (measurableSet_le measurable_fst measurable_snd)
      (((hm_I sel _ hsel measurable_const).sub (hm_I sel _ hsel measurable_fst)).add
        (hm_I sel _ hsel measurable_snd))
  have hC_eq : ∀ (sel : ℝ × ℝ → ℝ) (q : ℝ × ℝ),
      q ∈ unitSq → sel q ∈ Set.Icc (0 : ℝ) 1 →
        C_u sel q = circleIntegral q.1 q.2 (fun u ↦ g (sel q) u) := by
    intro sel q hq hsel_mem
    have hi_z : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ (hi : ℝ × ℝ → ℝ), hi q = z →
        I_u sel hi q = ∫ u in (0 : ℝ)..z, g (sel q) u := fun z hz hi hq_eq ↦ by
      dsimp only [I_u]; rw [hq_eq, setIntegral_Iic_eq_interval hz.1 hz.2]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hz.1] at hu
      have hu_mem : (sel q, u) ∈ unitSq := Set.mk_mem_prod hsel_mem ⟨hu.1, hu.2.trans hz.2⟩
      dsimp only [g_ind]; rw [Set.indicator_of_mem hu_mem]; rfl
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hint_s := hg.intervalIntegrable_right hsel_mem
    dsimp only [C_u]
    rw [hi_z q.2 hq.2 Prod.snd rfl, hi_z q.1 hq.1 Prod.fst rfl, hi_z 1 h1 (fun _ ↦ 1) rfl,
      circleIntegral_def]
    split_ifs
    · linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_mem_Icc h0 hq.1 hint_s)
        (intervalIntegrable_of_mem_Icc hq.1 hq.2 hint_s)]
    · linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_mem_Icc h0 hq.1 hint_s)
        (intervalIntegrable_of_mem_Icc hq.1 h1 hint_s)]
  obtain ⟨M, _, hM⟩ := pc.abs_pi_bdd
  refine ⟨measurable_indicator_unitSq
      (F := fun q ↦ pc.rho * pc.pi q.2 * (C_u Prod.fst q + C_u Prod.snd q))
      ((measurable_const.mul (pc.hpi_meas.comp measurable_snd)).mul
        ((hm_C _ measurable_fst).add (hm_C _ measurable_snd)))
      (fun q hq ↦ by
        rw [hC_eq Prod.fst q hq hq.1, hC_eq Prod.snd q hq hq.2, picardKernel_def,
          circleIntegral_add hq.1 hq.2 (hg.intervalIntegrable_right hq.1)
            (hg.intervalIntegrable_right hq.2)]),
    2 * pc.rho * M * supNormIcc2 g, fun x hx y hy ↦ (pc.abs_picardKernel_le hg hx hy).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM y hy))
      (mul_nonneg zero_le_two pc.rho_pos.le))
    (supNormIcc2_nonneg g)

/-- `PollingCircle.picardStep` preserves `BddMeasIcc2`. -/
theorem bddMeasIcc2_picardStep (pc : PollingCircle) {b g : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) (hg : BddMeasIcc2 g) :
    BddMeasIcc2 (pc.picardStep b g) :=
  (pc.bddMeasIcc2_picardKernel hg).add hb

/-- Every Picard iterate `picardIter b g₀ n` belongs to `BddMeasIcc2`. -/
theorem bddMeasIcc2_picardIter (pc : PollingCircle) {b g₀ : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) (hg₀ : BddMeasIcc2 g₀) :
    ∀ n : ℕ, BddMeasIcc2 (pc.picardIter b g₀ n)
  | 0 => hg₀
  | n + 1 => pc.bddMeasIcc2_picardStep hb (pc.bddMeasIcc2_picardIter hb hg₀ n)

/-- Iterates of `PollingCircle.picardKernel` preserve `BddMeasIcc2`. -/
theorem bddMeasIcc2_iterate_picardKernel (pc : PollingCircle) {h : ℝ → ℝ → ℝ}
    (hh : BddMeasIcc2 h) :
    ∀ k : ℕ, BddMeasIcc2 ((pc.picardKernel^[k]) h)
  | 0 => hh
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact pc.bddMeasIcc2_picardKernel (pc.bddMeasIcc2_iterate_picardKernel hh k)

end PicardOperator

section ContractionAndLimit

/-- Higher-iterate contraction bound via circular Fubini symmetry: for every $k \in \mathbb{N}$
and $x, y \in [0, 1]$,
$|(\mathrm{picardKernel}^{k+2} h)(x, y)| \le 4 \rho^{k+2} \pi(y) \|h\|_\infty
\int_x^{y*} \pi(u)\,\mathrm{d}u$. -/
theorem abs_iterate_picardKernel_add_two_le (pc : PollingCircle) {h : ℝ → ℝ → ℝ}
    (hh : BddMeasIcc2 h) :
    ∀ (k : ℕ) {x y : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      |((pc.picardKernel^[k + 2]) h) x y| ≤
        4 * pc.rho ^ (k + 2) * pc.pi y * supNormIcc2 h * circleIntegral x y pc.pi
  | 0, x, y, hx, hy => by
    change |pc.picardKernel (pc.picardKernel h) x y| ≤ _
    calc |pc.picardKernel (pc.picardKernel h) x y|
        ≤ pc.rho * pc.pi y *
            circleIntegral x y (fun u ↦ (4 * pc.rho * supNormIcc2 h) * pc.pi u) :=
          pc.abs_picardKernel_le_of_bound (pc.bddMeasIcc2_picardKernel hh)
            (pc.pi_intervalIntegrable.const_mul _) hx hy fun u hu ↦ by
              linarith [abs_add_le (pc.picardKernel h x u) (pc.picardKernel h y u),
                pc.abs_picardKernel_le hh hx hu, pc.abs_picardKernel_le hh hy hu]
      _ = 4 * pc.rho ^ 2 * pc.pi y * supNormIcc2 h * circleIntegral x y pc.pi := by
          rw [circleIntegral_smul]; ring
  | k + 1, x, y, hx, hy => by
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Function.iterate_succ_apply']
    have hhk := pc.bddMeasIcc2_iterate_picardKernel hh (k + 2)
    have hint_inner : IntervalIntegrable
        (fun u ↦ pc.pi u * (circleIntegral x u pc.pi + circleIntegral y u pc.pi)) volume 0 1 := by
      have heq : (fun u ↦ pc.pi u * (circleIntegral x u pc.pi + circleIntegral y u pc.pi)) =
          fun u ↦ pc.pi u * circleIntegral x u pc.pi + pc.pi u * circleIntegral y u pc.pi := by
        ext u; ring
      rw [heq]
      exact (intervalIntegrable_mul_circleIntegral hx pc.pi_intervalIntegrable
        pc.pi_intervalIntegrable).add (intervalIntegrable_mul_circleIntegral hy
        pc.pi_intervalIntegrable pc.pi_intervalIntegrable)
    calc |pc.picardKernel ((pc.picardKernel^[k + 2]) h) x y|
        ≤ pc.rho * pc.pi y * circleIntegral x y (fun u ↦ (4 * pc.rho ^ (k + 2) * supNormIcc2 h) *
            (pc.pi u * (circleIntegral x u pc.pi + circleIntegral y u pc.pi))) :=
          pc.abs_picardKernel_le_of_bound hhk (hint_inner.const_mul _) hx hy fun u hu ↦ by
            have h1 := pc.abs_iterate_picardKernel_add_two_le hh k hx hu
            have h2 := pc.abs_iterate_picardKernel_add_two_le hh k hy hu
            have h3 := abs_add_le (((pc.picardKernel^[k + 2]) h) x u)
              (((pc.picardKernel^[k + 2]) h) y u)
            linarith [show 4 * pc.rho ^ (k + 2) * pc.pi u * supNormIcc2 h *
                circleIntegral x u pc.pi +
              4 * pc.rho ^ (k + 2) * pc.pi u * supNormIcc2 h * circleIntegral y u pc.pi =
              (4 * pc.rho ^ (k + 2) * supNormIcc2 h) *
                (pc.pi u * (circleIntegral x u pc.pi + circleIntegral y u pc.pi)) by ring]
      _ = 4 * pc.rho ^ ((k + 2) + 1) * pc.pi y * supNormIcc2 h * circleIntegral x y pc.pi := by
          rw [circleIntegral_smul, circleIntegral_symm_fubini hx hy pc.pi_intervalIntegrable,
            pc.hpi_int, one_mul]; ring

/-- Unified contraction bound for all positive iterates `picardKernel^[k + 1]` on `[0, 1]^2`. -/
theorem abs_iterate_picardKernel_succ_le (pc : PollingCircle) {h : ℝ → ℝ → ℝ}
    (hh : BddMeasIcc2 h) (k : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |((pc.picardKernel^[k + 1]) h) x y| ≤ 4 * pc.rho ^ (k + 1) * pc.pi y * supNormIcc2 h := by
  rcases k with _ | k
  · have hnn := mul_nonneg (mul_nonneg pc.rho_pos.le (pc.hpi_nonneg y hy)) (supNormIcc2_nonneg h)
    simpa only [zero_add, Function.iterate_one, pow_one] using
      (pc.abs_picardKernel_le hh hx hy).trans (by linarith)
  · have hci : circleIntegral x y pc.pi ≤ 1 :=
      (circleIntegral_le_integral_zero_one hx hy pc.pi_intervalIntegrable pc.hpi_nonneg).trans_eq
        pc.hpi_int
    calc |((pc.picardKernel^[k + 2]) h) x y|
        ≤ 4 * pc.rho ^ (k + 2) * pc.pi y * supNormIcc2 h * circleIntegral x y pc.pi :=
          pc.abs_iterate_picardKernel_add_two_le hh k hx hy
      _ ≤ 4 * pc.rho ^ (k + 2) * pc.pi y * supNormIcc2 h * 1 :=
          mul_le_mul_of_nonneg_left hci (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
            (pow_nonneg pc.rho_pos.le _)) (pc.hpi_nonneg y hy)) (supNormIcc2_nonneg h))
      _ = 4 * pc.rho ^ (k + 2) * pc.pi y * supNormIcc2 h := mul_one _

private lemma picardIter_add (pc : PollingCircle) (b g₀ : ℝ → ℝ → ℝ) (m : ℕ) :
    ∀ k : ℕ, pc.picardIter b g₀ (m + k) = pc.picardIter b (pc.picardIter b g₀ m) k
  | 0 => rfl
  | k + 1 => by rw [Nat.add_succ, picardIter_succ, pc.picardIter_add b g₀ m k, picardIter_succ]

private lemma picardIter_sub_picardIter_eq_iterate (pc : PollingCircle) {b g₁ g₂ : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) (hg₁ : BddMeasIcc2 g₁) (hg₂ : BddMeasIcc2 g₂) :
    ∀ (k : ℕ) {x y : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      pc.picardIter b g₁ k x y - pc.picardIter b g₂ k x y =
        ((pc.picardKernel^[k]) (fun x' y' ↦ g₁ x' y' - g₂ x' y')) x y
  | 0, _, _, _, _ => rfl
  | k + 1, x, y, hx, hy => by
    rw [picardIter_succ, picardIter_succ,
      pc.picardStep_sub b (pc.bddMeasIcc2_picardIter hb hg₁ k)
        (pc.bddMeasIcc2_picardIter hb hg₂ k) hx hy,
      Function.iterate_succ_apply']
    exact pc.picardKernel_congr_Icc2 (fun _ hx' _ hy' ↦
      pc.picardIter_sub_picardIter_eq_iterate hb hg₁ hg₂ k hx' hy') hx hy

private lemma picardIter_add_sub_eq_iterate (pc : PollingCircle) {b g₀ : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) (hg₀ : BddMeasIcc2 g₀) {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.picardIter b g₀ (n + k) x y - pc.picardIter b g₀ (n + k - 1) x y =
      ((pc.picardKernel^[k])
        (fun x' y' ↦ pc.picardIter b g₀ n x' y' - pc.picardIter b g₀ (n - 1) x' y')) x y := by
  rw [show n + k - 1 = (n - 1) + k by omega, pc.picardIter_add b g₀ n k,
    pc.picardIter_add b g₀ (n - 1) k]
  exact pc.picardIter_sub_picardIter_eq_iterate hb (pc.bddMeasIcc2_picardIter hb hg₀ n)
    (pc.bddMeasIcc2_picardIter hb hg₀ (n - 1)) k hx hy

/-- Sharp circular-integral bound on successive Picard iterate differences for `m ≥ n + 2`. -/
theorem abs_picardIter_sub_pred_le_mul_circleIntegral (pc : PollingCircle) {b g₀ : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) (hg₀ : BddMeasIcc2 g₀) {n m : ℕ} (hn : 1 ≤ n) (hm : n + 2 ≤ m)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |pc.picardIter b g₀ m x y - pc.picardIter b g₀ (m - 1) x y| ≤
      4 * pc.rho ^ (m - n) * pc.pi y *
        supNormIcc2 (fun x' y' ↦ pc.picardIter b g₀ n x' y' - pc.picardIter b g₀ (n - 1) x' y') *
          circleIntegral x y pc.pi := by
  have h := pc.picardIter_add_sub_eq_iterate hb hg₀ hn ((m - n - 2) + 2) hx hy
  rw [show n + ((m - n - 2) + 2) = m by omega] at h
  rw [h, show m - n = (m - n - 2) + 2 by omega]
  exact pc.abs_iterate_picardKernel_add_two_le
    ((pc.bddMeasIcc2_picardIter hb hg₀ n).sub (pc.bddMeasIcc2_picardIter hb hg₀ (n - 1)))
    (m - n - 2) hx hy

/-- Geometric decay bound on successive Picard iterate differences for all `m ≥ n + 1`. -/
theorem abs_picardIter_sub_pred_le (pc : PollingCircle) {b g₀ : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) (hg₀ : BddMeasIcc2 g₀) {n m : ℕ} (hn : 1 ≤ n) (hm : n + 1 ≤ m)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |pc.picardIter b g₀ m x y - pc.picardIter b g₀ (m - 1) x y| ≤
      4 * pc.rho ^ (m - n) * pc.pi y * supNormIcc2
        (fun x' y' ↦ pc.picardIter b g₀ n x' y' - pc.picardIter b g₀ (n - 1) x' y') := by
  have h := pc.picardIter_add_sub_eq_iterate hb hg₀ hn ((m - n - 1) + 1) hx hy
  rw [show n + ((m - n - 1) + 1) = m by omega] at h
  rw [h, show m - n = (m - n - 1) + 1 by omega]
  exact pc.abs_iterate_picardKernel_succ_le
    ((pc.bddMeasIcc2_picardIter hb hg₀ n).sub (pc.bddMeasIcc2_picardIter hb hg₀ (n - 1)))
    (m - n - 1) hx hy

/-- Canonical fixed point $g^*(x, y)$ of `PollingCircle.picardStep`, defined as the telescoping
series of Picard iterates starting from $g_0 \equiv 0$. -/
def picardLimit (pc : PollingCircle) (b : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∑' k : ℕ, (pc.picardIter b (fun _ _ ↦ 0) (k + 1) x y - pc.picardIter b (fun _ _ ↦ 0) k x y)

/-- Definitional formula for `PollingCircle.picardLimit`. -/
theorem picardLimit_def (pc : PollingCircle) (b : ℝ → ℝ → ℝ) (x y : ℝ) :
    pc.picardLimit b x y =
      ∑' k : ℕ,
        (pc.picardIter b (fun _ _ ↦ 0) (k + 1) x y - pc.picardIter b (fun _ _ ↦ 0) k x y) :=
  (rfl)

private lemma picardIter_zero_one (pc : PollingCircle) (b : ℝ → ℝ → ℝ) :
    pc.picardIter b (fun _ _ ↦ 0) 1 = b := by
  ext x y; rw [picardIter_succ, picardIter_zero, picardStep_def, picardKernel_def,
    circleIntegral_def]; split_ifs <;> simp

private lemma picardIter_zero_one_sub (pc : PollingCircle) (b : ℝ → ℝ → ℝ) :
    (fun x' y' ↦
      pc.picardIter b (fun _ _ ↦ 0) 1 x' y' - pc.picardIter b (fun _ _ ↦ 0) 0 x' y') = b := by
  rw [pc.picardIter_zero_one b, picardIter_zero]; ext; simp

private lemma summable_picardIter_zero_sub (pc : PollingCircle) {b : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦
      pc.picardIter b (fun _ _ ↦ 0) (k + 1) x y - pc.picardIter b (fun _ _ ↦ 0) k x y) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one pc.rho_pos.le pc.rho_lt_one).mul_left
      (4 * pc.rho * pc.pi y * supNormIcc2 b)) fun k ↦ ?_
  rw [Real.norm_eq_abs]
  have h1 := pc.abs_picardIter_sub_pred_le hb BddMeasIcc2.zero (n := 1) (m := k + 2)
    le_rfl (by omega) hx hy
  rw [pc.picardIter_zero_one_sub b] at h1
  calc |pc.picardIter b (fun _ _ ↦ 0) (k + 1 + 1) x y -
          pc.picardIter b (fun _ _ ↦ 0) (k + 1) x y|
      ≤ 4 * pc.rho ^ (k + 1) * pc.pi y * supNormIcc2 b := by
        simpa [show k + 1 + 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega] using h1
    _ = (4 * pc.rho * pc.pi y * supNormIcc2 b) * pc.rho ^ k := by rw [pow_succ]; ring

private lemma tendsto_picardIter_zero (pc : PollingCircle) {b : ℝ → ℝ → ℝ} (hb : BddMeasIcc2 b)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n ↦ pc.picardIter b (fun _ _ ↦ 0) n x y) atTop (𝓝 (pc.picardLimit b x y)) := by
  have hsum := (pc.summable_picardIter_zero_sub hb hx hy).hasSum.tendsto_sum_nat
  rw [← pc.picardLimit_def b x y] at hsum
  exact hsum.congr fun n ↦ by
    rw [Finset.sum_range_sub (fun k ↦ pc.picardIter b (fun _ _ ↦ 0) k x y) n, picardIter_zero,
      sub_zero]

/-- Sharp pointwise bound on `|picardLimit b x y|` retaining the circular integral of `pi`. -/
theorem abs_picardLimit_le_add_circleIntegral (pc : PollingCircle) {b : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |pc.picardLimit b x y| ≤ supNormIcc2 b + 2 * pc.rho * pc.pi y * supNormIcc2 b +
      4 * pc.rho ^ 2 * pc.pi y * circleIntegral x y pc.pi / (1 - pc.rho) * supNormIcc2 b := by
  let d : ℕ → ℝ := fun k ↦
    pc.picardIter b (fun _ _ ↦ 0) (k + 1) x y - pc.picardIter b (fun _ _ ↦ 0) k x y
  have hd_sum : Summable d := pc.summable_picardIter_zero_sub hb hx hy
  have hd_sum2 : Summable (fun k ↦ d (k + 2)) := (summable_nat_add_iff 2).mpr hd_sum
  have htsum_eq : pc.picardLimit b x y = d 0 + d 1 + ∑' k : ℕ, d (k + 2) := by
    rw [picardLimit_def, hd_sum.tsum_eq_zero_add,
      ((summable_nat_add_iff 1).mpr hd_sum).tsum_eq_zero_add, add_assoc]
  have hd0 : |d 0| ≤ supNormIcc2 b := by
    dsimp only [d]; rw [zero_add, pc.picardIter_zero_one b, picardIter_zero, sub_zero]
    exact abs_le_supNormIcc2 hb hx hy
  have hd1 : |d 1| ≤ 2 * pc.rho * pc.pi y * supNormIcc2 b := by
    dsimp only [d]
    rw [show (1 : ℕ) + 1 = 2 by rfl, picardIter_succ, pc.picardIter_zero_one b, picardStep_def,
      add_sub_cancel_right]
    exact pc.abs_picardKernel_le hb hx hy
  let C₂ : ℝ := 4 * pc.rho ^ 2 * pc.pi y * supNormIcc2 b * circleIntegral x y pc.pi
  have hdk : ∀ k : ℕ, |d (k + 2)| ≤ C₂ * pc.rho ^ k := fun k ↦ by
    have hstep := pc.abs_picardIter_sub_pred_le_mul_circleIntegral hb BddMeasIcc2.zero
      (n := 1) (m := k + 3) le_rfl (by omega) hx hy
    rw [pc.picardIter_zero_one_sub b] at hstep
    calc |d (k + 2)|
        ≤ 4 * pc.rho ^ (k + 2) * pc.pi y * supNormIcc2 b * circleIntegral x y pc.pi := by
          simpa [d, show k + 2 + 1 = k + 3 by omega, show k + 3 - 1 = k + 2 by omega] using hstep
      _ = C₂ * pc.rho ^ k := by dsimp only [C₂]; rw [pow_add]; ring
  have htail : |∑' k : ℕ, d (k + 2)| ≤
      4 * pc.rho ^ 2 * pc.pi y * circleIntegral x y pc.pi / (1 - pc.rho) * supNormIcc2 b := by
    calc |∑' k : ℕ, d (k + 2)| = ‖∑' k : ℕ, d (k + 2)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖d (k + 2)‖ := norm_tsum_le_tsum_norm hd_sum2.norm
      _ ≤ ∑' k : ℕ, C₂ * pc.rho ^ k :=
          Summable.tsum_le_tsum (fun k ↦ by simpa only [Real.norm_eq_abs] using hdk k)
            hd_sum2.norm ((summable_geometric_of_lt_one pc.rho_pos.le pc.rho_lt_one).mul_left C₂)
      _ = C₂ * (1 - pc.rho)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one pc.rho_pos.le pc.rho_lt_one]
      _ = 4 * pc.rho ^ 2 * pc.pi y * circleIntegral x y pc.pi / (1 - pc.rho) * supNormIcc2 b := by
          dsimp only [C₂]; ring
  rw [htsum_eq]
  linarith [abs_add_le (d 0 + d 1) (∑' k : ℕ, d (k + 2)), abs_add_le (d 0) (d 1)]

/-- Pointwise bound on the fixed point $g^*(x, y)$:
$|g^*(x, y)| \le \|b\|_\infty + \frac{2 \rho (1 + \rho) \pi(y)}{1 - \rho} \|b\|_\infty$. -/
theorem abs_picardLimit_le (pc : PollingCircle) {b : ℝ → ℝ → ℝ} (hb : BddMeasIcc2 b)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |pc.picardLimit b x y| ≤
      supNormIcc2 b + 2 * pc.rho * (1 + pc.rho) * pc.pi y / (1 - pc.rho) * supNormIcc2 b := by
  have hci : circleIntegral x y pc.pi ≤ 1 :=
    (circleIntegral_le_integral_zero_one hx hy pc.pi_intervalIntegrable pc.hpi_nonneg).trans_eq
      pc.hpi_int
  have hstep : 4 * pc.rho ^ 2 * pc.pi y * circleIntegral x y pc.pi / (1 - pc.rho) * supNormIcc2 b ≤
      4 * pc.rho ^ 2 * pc.pi y * 1 / (1 - pc.rho) * supNormIcc2 b := by
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ pc.one_sub_rho_pos.le)
      (supNormIcc2_nonneg b)
    exact mul_le_mul_of_nonneg_left hci (mul_nonneg (mul_nonneg (by norm_num)
      (sq_nonneg pc.rho)) (pc.hpi_nonneg y hy))
  have hbase := pc.abs_picardLimit_le_add_circleIntegral hb hx hy
  have hcomb : supNormIcc2 b + 2 * pc.rho * pc.pi y * supNormIcc2 b +
      4 * pc.rho ^ 2 * pc.pi y * 1 / (1 - pc.rho) * supNormIcc2 b =
      supNormIcc2 b + 2 * pc.rho * (1 + pc.rho) * pc.pi y / (1 - pc.rho) * supNormIcc2 b := by
    have hne := pc.one_sub_rho_pos.ne'; field_simp [hne]; ring
  linarith

/-- The fixed point `picardLimit b` belongs to `BddMeasIcc2` whenever `BddMeasIcc2 b`. -/
theorem bddMeasIcc2_picardLimit (pc : PollingCircle) {b : ℝ → ℝ → ℝ} (hb : BddMeasIcc2 b) :
    BddMeasIcc2 (pc.picardLimit b) := by
  refine ⟨measurable_of_tendsto_metrizable
    (fun n ↦ (pc.bddMeasIcc2_picardIter hb BddMeasIcc2.zero n).1) (tendsto_pi_nhds.mpr fun p ↦ ?_),
    ?_⟩
  · by_cases hp : p ∈ unitSq
    · simp only [Set.indicator_of_mem hp, Function.uncurry]
      exact pc.tendsto_picardIter_zero hb hp.1 hp.2
    · simp only [Set.indicator_of_notMem hp, tendsto_const_nhds]
  · obtain ⟨M, _, hM⟩ := pc.abs_pi_bdd
    refine ⟨supNormIcc2 b + 2 * pc.rho * (1 + pc.rho) * M / (1 - pc.rho) * supNormIcc2 b,
      fun x hx y hy ↦ (pc.abs_picardLimit_le hb hx hy).trans ?_⟩
    have hmul : 2 * pc.rho * (1 + pc.rho) * pc.pi y / (1 - pc.rho) * supNormIcc2 b ≤
        2 * pc.rho * (1 + pc.rho) * M / (1 - pc.rho) * supNormIcc2 b :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM y hy)) (by positivity [pc.rho_pos]))
        pc.one_sub_rho_pos.le) (supNormIcc2_nonneg b)
    linarith

/-- Uniform convergence on `[0, 1]^2` of Picard iterates from any bounded measurable initial
function `g₀` to `picardLimit b`. -/
theorem tendsto_supNormIcc2_picardIter_sub (pc : PollingCircle) {b g₀ : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) (hg₀ : BddMeasIcc2 g₀) :
    Tendsto (fun n ↦ supNormIcc2 (fun x y ↦ pc.picardIter b g₀ n x y - pc.picardLimit b x y))
      atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := pc.abs_pi_bdd
  let C : ℝ := 4 * M * supNormIcc2 g₀ + 4 * M * supNormIcc2 b / (1 - pc.rho)
  have hupper : Tendsto (fun n : ℕ ↦ C * pc.rho ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one pc.rho_pos.le pc.rho_lt_one).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ supNormIcc2_nonneg _)
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ supNormIcc2_le fun x hx y hy ↦ ?_⟩)
  have hpi_le : pc.pi y ≤ M := (le_abs_self _).trans (hM y hy)
  have hg₀_diff : |pc.picardIter b g₀ n x y - pc.picardIter b (fun _ _ ↦ 0) n x y| ≤
      4 * M * supNormIcc2 g₀ * pc.rho ^ n := by
    have heq := pc.picardIter_sub_picardIter_eq_iterate hb hg₀ BddMeasIcc2.zero n hx hy
    rw [heq, show (fun x' y' ↦ g₀ x' y' - (0 : ℝ)) = g₀ by ext; simp,
      show n = (n - 1) + 1 by omega]
    calc |((pc.picardKernel^[(n - 1) + 1]) g₀) x y|
        ≤ 4 * pc.rho ^ ((n - 1) + 1) * pc.pi y * supNormIcc2 g₀ :=
          pc.abs_iterate_picardKernel_succ_le hg₀ (n - 1) hx hy
      _ ≤ 4 * pc.rho ^ ((n - 1) + 1) * M * supNormIcc2 g₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_le
            (mul_nonneg (by norm_num) (pow_nonneg pc.rho_pos.le _))) (supNormIcc2_nonneg g₀)
      _ = 4 * M * supNormIcc2 g₀ * pc.rho ^ ((n - 1) + 1) := by ring
  have hzero_tail : |pc.picardIter b (fun _ _ ↦ 0) n x y - pc.picardLimit b x y| ≤
      4 * M * supNormIcc2 b / (1 - pc.rho) * pc.rho ^ n := by
    let d : ℕ → ℝ := fun k ↦
      pc.picardIter b (fun _ _ ↦ 0) (k + 1) x y - pc.picardIter b (fun _ _ ↦ 0) k x y
    have hd_sum : Summable d := pc.summable_picardIter_zero_sub hb hx hy
    have hd_sumn : Summable (fun k ↦ d (k + n)) := (summable_nat_add_iff n).mpr hd_sum
    have hrem : pc.picardIter b (fun _ _ ↦ 0) n x y - pc.picardLimit b x y =
        -(∑' k : ℕ, d (k + n)) := by
      rw [picardLimit_def, ← hd_sum.sum_add_tsum_nat_add n,
        Finset.sum_range_sub (fun k ↦ pc.picardIter b (fun _ _ ↦ 0) k x y) n,
        picardIter_zero, sub_zero]; ring
    let B : ℝ := 4 * M * supNormIcc2 b * pc.rho ^ n
    have hdk : ∀ k : ℕ, |d (k + n)| ≤ B * pc.rho ^ k := fun k ↦ by
      have h1 := pc.abs_picardIter_sub_pred_le hb BddMeasIcc2.zero (n := 1) (m := k + n + 1)
        le_rfl (by omega) hx hy
      rw [pc.picardIter_zero_one_sub b] at h1
      calc |d (k + n)|
          ≤ 4 * pc.rho ^ (k + n) * pc.pi y * supNormIcc2 b := by
            simpa [d, show k + n + 1 - 1 = k + n by omega] using h1
        _ ≤ 4 * pc.rho ^ (k + n) * M * supNormIcc2 b :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_le
              (mul_nonneg (by norm_num) (pow_nonneg pc.rho_pos.le _))) (supNormIcc2_nonneg b)
        _ = B * pc.rho ^ k := by dsimp only [B]; rw [pow_add]; ring
    rw [hrem, abs_neg]
    calc |∑' k : ℕ, d (k + n)| = ‖∑' k : ℕ, d (k + n)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖d (k + n)‖ := norm_tsum_le_tsum_norm hd_sumn.norm
      _ ≤ ∑' k : ℕ, B * pc.rho ^ k :=
          Summable.tsum_le_tsum (fun k ↦ by simpa only [Real.norm_eq_abs] using hdk k)
            hd_sumn.norm ((summable_geometric_of_lt_one pc.rho_pos.le pc.rho_lt_one).mul_left B)
      _ = B * (1 - pc.rho)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one pc.rho_pos.le pc.rho_lt_one]
      _ = 4 * M * supNormIcc2 b / (1 - pc.rho) * pc.rho ^ n := by dsimp only [B]; ring
  calc |pc.picardIter b g₀ n x y - pc.picardLimit b x y|
      ≤ |pc.picardIter b g₀ n x y - pc.picardIter b (fun _ _ ↦ 0) n x y| +
          |pc.picardIter b (fun _ _ ↦ 0) n x y - pc.picardLimit b x y| := abs_sub_le _ _ _
    _ ≤ C * pc.rho ^ n := by dsimp only [C]; linarith

/-- Pointwise convergence on `[0, 1]^2` of Picard iterates from any bounded measurable initial
function `g₀` to `picardLimit b`. -/
theorem tendsto_picardIter (pc : PollingCircle) {b g₀ : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) (hg₀ : BddMeasIcc2 g₀)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n ↦ pc.picardIter b g₀ n x y) atTop (𝓝 (pc.picardLimit b x y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (pc.tendsto_supNormIcc2_picardIter_sub hb hg₀)
  rw [Real.norm_eq_abs]
  exact abs_le_supNormIcc2
    ((pc.bddMeasIcc2_picardIter hb hg₀ n).sub (pc.bddMeasIcc2_picardLimit hb)) hx hy

/-- `PollingCircle.picardLimit b` solves the auxiliary fixed-point integral equation on
`[0, 1]^2`. -/
theorem isPicardSolution_picardLimit (pc : PollingCircle) {b : ℝ → ℝ → ℝ} (hb : BddMeasIcc2 b) :
    pc.IsPicardSolution b (pc.picardLimit b) := by
  intro x hx y hy
  have hlim := pc.bddMeasIcc2_picardLimit hb
  have hlhs : Tendsto (fun n ↦ pc.picardIter b (fun _ _ ↦ 0) (n + 1) x y) atTop
      (𝓝 (pc.picardLimit b x y)) :=
    (pc.tendsto_picardIter hb BddMeasIcc2.zero hx hy).comp (tendsto_add_atTop_nat 1)
  have hrhs : Tendsto (fun n ↦ pc.picardStep b (pc.picardIter b (fun _ _ ↦ 0) n) x y) atTop
      (𝓝 (pc.picardStep b (pc.picardLimit b) x y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hupper : Tendsto (fun n ↦ 2 * pc.rho * pc.pi y *
        supNormIcc2 (fun x' y' ↦ pc.picardIter b (fun _ _ ↦ 0) n x' y' - pc.picardLimit b x' y'))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (pc.tendsto_supNormIcc2_picardIter_sub hb BddMeasIcc2.zero).const_mul
          (2 * pc.rho * pc.pi y)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hupper
    have hn := pc.bddMeasIcc2_picardIter hb BddMeasIcc2.zero n
    rw [Real.norm_eq_abs, pc.picardStep_sub b hn hlim hx hy]
    exact pc.abs_picardKernel_le (hn.sub hlim) hx hy
  exact tendsto_nhds_unique hlhs hrhs

/-- Uniqueness of bounded measurable solutions to the auxiliary integral equation on `[0, 1]^2`. -/
theorem eq_picardLimit_of_isPicardSolution (pc : PollingCircle) {b g : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) (hg : BddMeasIcc2 g) (hsol : pc.IsPicardSolution b g)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    g x y = pc.picardLimit b x y := by
  have hiter_eq : ∀ (n : ℕ) (x' : ℝ), x' ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (y' : ℝ), y' ∈ Set.Icc (0 : ℝ) 1 → pc.picardIter b g n x' y' = g x' y' := by
    intro n; induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ih =>
      intro x' hx' y' hy'
      rw [picardIter_succ, picardStep_def, pc.picardKernel_congr_Icc2
        (fun u hu v hv ↦ ih u hu v hv) hx' hy', ← picardStep_def, ← hsol x' hx' y' hy']
  exact tendsto_nhds_unique tendsto_const_nhds
    ((pc.tendsto_picardIter hb hg hx hy).congr fun n ↦ hiter_eq n x hx y hy)

/-- Nonnegativity of `picardLimit b` on `[0, 1]^2` when `b` is nonnegative on `[0, 1]^2`. -/
theorem picardLimit_nonneg (pc : PollingCircle) {b : ℝ → ℝ → ℝ} (hb : BddMeasIcc2 b)
    (hb_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ b x y)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ pc.picardLimit b x y := by
  have hiter_nn : ∀ (n : ℕ) (x' : ℝ), x' ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (y' : ℝ), y' ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ pc.picardIter b (fun _ _ ↦ 0) n x' y' := by
    intro n; induction n with
    | zero => intro _ _ _ _; exact le_rfl
    | succ n ih =>
      intro x' hx' y' hy'
      rw [picardIter_succ, picardStep_def, picardKernel_def]
      exact add_nonneg (mul_nonneg (mul_nonneg pc.rho_pos.le (pc.hpi_nonneg y' hy'))
        (circleIntegral_nonneg hx' hy' fun u hu ↦ add_nonneg (ih x' hx' u hu) (ih y' hy' u hu)))
        (hb_nn x' hx' y' hy')
  exact ge_of_tendsto' (pc.tendsto_picardIter hb BddMeasIcc2.zero hx hy)
    fun n ↦ hiter_nn n x hx y hy

/-- Termination of the successive-substitution stopping criterion: for every $\delta > 0$, there
exists $n \ge 1$ with $\|g_n - g_{n-1}\|_\infty \le \delta$. -/
theorem exists_picardIter_stopping (pc : PollingCircle) {b g₀ : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) (hg₀ : BddMeasIcc2 g₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n ≥ 1,
      supNormIcc2 (fun x y ↦ pc.picardIter b g₀ n x y - pc.picardIter b g₀ (n - 1) x y) ≤ δ := by
  obtain ⟨M, _, hM⟩ := pc.abs_pi_bdd
  let S₁ := supNormIcc2 (fun x y ↦ pc.picardIter b g₀ 1 x y - pc.picardIter b g₀ 0 x y)
  have htend : Tendsto (fun k : ℕ ↦ (4 * M * S₁ * pc.rho) * pc.rho ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one pc.rho_pos.le pc.rho_lt_one).const_mul
        (4 * M * S₁ * pc.rho)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hδ))
  refine ⟨k + 2, by omega, (supNormIcc2_le fun x hx y hy ↦ ?_).trans (hk k le_rfl).le⟩
  calc |pc.picardIter b g₀ (k + 2) x y - pc.picardIter b g₀ (k + 2 - 1) x y|
      ≤ 4 * pc.rho ^ (k + 2 - 1) * pc.pi y * S₁ :=
        pc.abs_picardIter_sub_pred_le hb hg₀ le_rfl (by omega) hx hy
    _ ≤ 4 * pc.rho ^ (k + 2 - 1) * M * S₁ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM y hy))
          (mul_nonneg (by norm_num) (pow_nonneg pc.rho_pos.le _))) (supNormIcc2_nonneg _)
    _ = (4 * M * S₁ * pc.rho) * pc.rho ^ k := by
        rw [show k + 2 - 1 = k + 1 by omega, pow_succ]; ring

/-- Sharpened a-posteriori Picard stopping error bound:
$|g_n(x, y) - g^*(x, y)| \le \frac{2 \rho (1 + \rho) \delta \pi(y)}{1 - \rho}$. -/
theorem abs_picardIter_sub_picardLimit_le_sharp (pc : PollingCircle) {b g₀ : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) (hg₀ : BddMeasIcc2 g₀) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hstop : supNormIcc2 (fun x y ↦ pc.picardIter b g₀ n x y - pc.picardIter b g₀ (n - 1) x y) ≤
      δ)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |pc.picardIter b g₀ n x y - pc.picardLimit b x y| ≤
      2 * pc.rho * (1 + pc.rho) * δ * pc.pi y / (1 - pc.rho) := by
  have hδ : 0 ≤ δ := (supNormIcc2_nonneg _).trans hstop
  have hshift : Tendsto (fun k : ℕ ↦ pc.picardIter b g₀ (n + (k + 1)) x y) atTop
      (𝓝 (pc.picardLimit b x y)) :=
    ((pc.tendsto_picardIter hb hg₀ hx hy).comp (tendsto_add_atTop_nat (n + 1))).congr fun k ↦ by
      dsimp only [Function.comp_apply]
      rw [show k + (n + 1) = n + (k + 1) by omega]
  have htend : Tendsto
      (fun k : ℕ ↦ |pc.picardIter b g₀ n x y - pc.picardIter b g₀ (n + (k + 1)) x y|)
      atTop (𝓝 |pc.picardIter b g₀ n x y - pc.picardLimit b x y|) :=
    (tendsto_const_nhds.sub hshift).abs
  refine le_of_tendsto' htend fun k ↦ ?_
  rw [abs_sub_comm]
  have htele : pc.picardIter b g₀ (n + (k + 1)) x y - pc.picardIter b g₀ n x y =
      (pc.picardIter b g₀ (n + 1) x y - pc.picardIter b g₀ n x y) +
        ∑ j ∈ Finset.range k,
          (pc.picardIter b g₀ (n + 1 + (j + 1)) x y - pc.picardIter b g₀ (n + 1 + j) x y) := by
    rw [Finset.sum_range_sub (fun j ↦ pc.picardIter b g₀ (n + 1 + j) x y) k,
      Nat.add_zero, show n + 1 + k = n + (k + 1) by omega]; ring
  have hstep1 : |pc.picardIter b g₀ (n + 1) x y - pc.picardIter b g₀ n x y| ≤
      2 * pc.rho * pc.pi y * δ := by
    have heq := pc.picardIter_add_sub_eq_iterate hb hg₀ hn 1 hx hy
    rw [Function.iterate_one, Nat.add_sub_cancel] at heq
    rw [heq]
    exact (pc.abs_picardKernel_le
      ((pc.bddMeasIcc2_picardIter hb hg₀ n).sub (pc.bddMeasIcc2_picardIter hb hg₀ (n - 1)))
      hx hy).trans (mul_le_mul_of_nonneg_left hstop
        (mul_nonneg (mul_nonneg zero_le_two pc.rho_pos.le) (pc.hpi_nonneg y hy)))
  have hsum_le : |∑ j ∈ Finset.range k,
      (pc.picardIter b g₀ (n + 1 + (j + 1)) x y - pc.picardIter b g₀ (n + 1 + j) x y)| ≤
      4 * pc.rho ^ 2 * pc.pi y * δ / (1 - pc.rho) := by
    calc |∑ j ∈ Finset.range k,
            (pc.picardIter b g₀ (n + 1 + (j + 1)) x y - pc.picardIter b g₀ (n + 1 + j) x y)|
        ≤ ∑ j ∈ Finset.range k,
            |pc.picardIter b g₀ (n + 1 + (j + 1)) x y - pc.picardIter b g₀ (n + 1 + j) x y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range k, (4 * pc.rho ^ 2 * pc.pi y * δ) * pc.rho ^ j :=
          Finset.sum_le_sum fun j _ ↦ by
            have hj := pc.abs_picardIter_sub_pred_le hb hg₀ hn
              (m := n + 1 + (j + 1)) (by omega) hx hy
            have hj' : |pc.picardIter b g₀ (n + 1 + (j + 1)) x y -
                pc.picardIter b g₀ (n + 1 + j) x y| ≤ 4 * pc.rho ^ (j + 2) * pc.pi y *
                  supNormIcc2 (fun x' y' ↦ pc.picardIter b g₀ n x' y' -
                    pc.picardIter b g₀ (n - 1) x' y') := by
              simpa [show n + 1 + (j + 1) - 1 = n + 1 + j by omega,
                show n + 1 + (j + 1) - n = j + 2 by omega] using hj
            calc |pc.picardIter b g₀ (n + 1 + (j + 1)) x y -
                    pc.picardIter b g₀ (n + 1 + j) x y|
                ≤ 4 * pc.rho ^ (j + 2) * pc.pi y * δ :=
                  hj'.trans (mul_le_mul_of_nonneg_left hstop (mul_nonneg (mul_nonneg (by norm_num)
                    (pow_nonneg pc.rho_pos.le _)) (pc.hpi_nonneg y hy)))
              _ = (4 * pc.rho ^ 2 * pc.pi y * δ) * pc.rho ^ j := by rw [pow_add]; ring
      _ = (4 * pc.rho ^ 2 * pc.pi y * δ) * ∑ j ∈ Finset.range k, pc.rho ^ j := by
          rw [← Finset.mul_sum]
      _ ≤ (4 * pc.rho ^ 2 * pc.pi y * δ) * (∑' j : ℕ, pc.rho ^ j) :=
          mul_le_mul_of_nonneg_left
            (Summable.sum_le_tsum (Finset.range k) (fun j _ ↦ pow_nonneg pc.rho_pos.le j)
              (summable_geometric_of_lt_one pc.rho_pos.le pc.rho_lt_one))
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg pc.rho))
              (pc.hpi_nonneg y hy)) hδ)
      _ = 4 * pc.rho ^ 2 * pc.pi y * δ / (1 - pc.rho) := by
          rw [tsum_geometric_of_lt_one pc.rho_pos.le pc.rho_lt_one]; ring
  have hcomb : 2 * pc.rho * pc.pi y * δ + 4 * pc.rho ^ 2 * pc.pi y * δ / (1 - pc.rho) =
      2 * pc.rho * (1 + pc.rho) * δ * pc.pi y / (1 - pc.rho) := by
    have hne := pc.one_sub_rho_pos.ne'; field_simp [hne]; ring
  rw [htele]
  linarith [abs_add_le (pc.picardIter b g₀ (n + 1) x y - pc.picardIter b g₀ n x y)
    (∑ j ∈ Finset.range k,
      (pc.picardIter b g₀ (n + 1 + (j + 1)) x y - pc.picardIter b g₀ (n + 1 + j) x y))]

/-- A-posteriori Picard stopping error bound: if $\|g_n - g_{n-1}\|_\infty \le \delta$ for
$n \ge 1$, then $|g_n(x, y) - g^*(x, y)| \le \frac{4 \rho \delta \pi(y)}{1 - \rho}$ on
$[0, 1]^2$. -/
theorem abs_picardIter_sub_picardLimit_le (pc : PollingCircle) {b g₀ : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) (hg₀ : BddMeasIcc2 g₀) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hstop : supNormIcc2 (fun x y ↦ pc.picardIter b g₀ n x y - pc.picardIter b g₀ (n - 1) x y) ≤
      δ)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |pc.picardIter b g₀ n x y - pc.picardLimit b x y| ≤
      4 * pc.rho * δ * pc.pi y / (1 - pc.rho) := by
  have hδ : 0 ≤ δ := (supNormIcc2_nonneg _).trans hstop
  have hnn : 0 ≤ 2 * pc.rho * δ * pc.pi y :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two pc.rho_pos.le) hδ) (pc.hpi_nonneg y hy)
  refine (pc.abs_picardIter_sub_picardLimit_le_sharp hb hg₀ hn hstop hx hy).trans ?_
  refine div_le_div_of_nonneg_right ?_ pc.one_sub_rho_pos.le
  nlinarith [pc.rho_lt_one]

/-- Combined termination and a-posteriori error guarantee for the analytical Picard iteration. -/
theorem exists_picardIter_stopping_error (pc : PollingCircle) {b g₀ : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) (hg₀ : BddMeasIcc2 g₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n ≥ 1,
      supNormIcc2 (fun x y ↦ pc.picardIter b g₀ n x y - pc.picardIter b g₀ (n - 1) x y) ≤ δ ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |pc.picardIter b g₀ n x y - pc.picardLimit b x y| ≤
          4 * pc.rho * δ * pc.pi y / (1 - pc.rho) := by
  obtain ⟨n, hn, hstop⟩ := pc.exists_picardIter_stopping hb hg₀ hδ
  exact ⟨n, hn, hstop, fun _ hx _ hy ↦ pc.abs_picardIter_sub_picardLimit_le hb hg₀ hn hstop hx hy⟩

/-- Lipschitz bound on `PollingCircle.fOfG` on `[0, 1]^2`:
`|fOfG g₁ x y - fOfG g₂ x y| ≤ π(x) |g₁ x y - g₂ x y| / (1 - ρ)`. -/
theorem abs_fOfG_sub_fOfG_le (pc : PollingCircle) (g₁ g₂ : ℝ → ℝ → ℝ)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |pc.fOfG g₁ x y - pc.fOfG g₂ x y| ≤
      pc.pi x * |g₁ x y - g₂ x y| / (1 - pc.rho) := by
  have hs_ge : 1 - pc.rho ≤ pc.serverDensity y := by
    rw [serverDensity_def]; linarith [mul_nonneg pc.rho_pos.le (pc.hpi_nonneg y hy)]
  rw [show pc.fOfG g₁ x y - pc.fOfG g₂ x y =
      pc.pi x * (g₁ x y - g₂ x y) / pc.serverDensity y by rw [fOfG_def, fOfG_def]; ring,
    abs_div, abs_mul, abs_of_nonneg (pc.hpi_nonneg x hx), abs_of_pos (pc.serverDensity_pos hy)]
  exact div_le_div_of_nonneg_left (mul_nonneg (pc.hpi_nonneg x hx) (abs_nonneg _))
    pc.one_sub_rho_pos hs_ge

/-- A-posteriori approximation error bound for $f_n = \mathrm{fOfG}(g_n)$ relative to
$f^* = \mathrm{fOfG}(g^*)$:
$|f_n(x, y) - f^*(x, y)| \le \frac{\pi(x) \pi(y) 4 \rho \delta}{(1 - \rho)^2}$. -/
theorem abs_fOfG_picardIter_sub_le (pc : PollingCircle) {b g₀ : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) (hg₀ : BddMeasIcc2 g₀) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hstop : supNormIcc2 (fun x y ↦ pc.picardIter b g₀ n x y - pc.picardIter b g₀ (n - 1) x y) ≤
      δ)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |pc.fOfG (pc.picardIter b g₀ n) x y - pc.fOfG (pc.picardLimit b) x y| ≤
      pc.pi x * pc.pi y * 4 * pc.rho * δ / (1 - pc.rho) ^ 2 := by
  have h1 := pc.one_sub_rho_pos
  calc |pc.fOfG (pc.picardIter b g₀ n) x y - pc.fOfG (pc.picardLimit b) x y|
      ≤ pc.pi x * |pc.picardIter b g₀ n x y - pc.picardLimit b x y| / (1 - pc.rho) :=
        pc.abs_fOfG_sub_fOfG_le _ _ hx hy
    _ ≤ pc.pi x * (4 * pc.rho * δ * pc.pi y / (1 - pc.rho)) / (1 - pc.rho) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pc.abs_picardIter_sub_picardLimit_le hb hg₀ hn hstop hx hy)
            (pc.hpi_nonneg x hx)) h1.le
    _ = pc.pi x * pc.pi y * 4 * pc.rho * δ / (1 - pc.rho) ^ 2 := by
        have hne := h1.ne'; field_simp [hne]

end ContractionAndLimit

section IntegralBoundsAndSpecializations

/-- Sharp $y$-averaged integral bound on `picardLimit b`: for every $x \in [0, 1]$,
$\int_0^1 |g^*(x, y)|\,\mathrm{d}y \le \frac{1 + \rho}{1 - \rho} \|b\|_\infty$. -/
theorem integral_abs_picardLimit_le (pc : PollingCircle) {b : ℝ → ℝ → ℝ}
    (hb : BddMeasIcc2 b) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..1, |pc.picardLimit b x y| ≤
      (1 + pc.rho) / (1 - pc.rho) * supNormIcc2 b := by
  have hintL : IntervalIntegrable (fun y ↦ |pc.picardLimit b x y|) volume 0 1 :=
    (pc.bddMeasIcc2_picardLimit hb).abs.intervalIntegrable_right hx
  let c₁ : ℝ := 2 * pc.rho * supNormIcc2 b
  let c₂ : ℝ := 4 * pc.rho ^ 2 * supNormIcc2 b / (1 - pc.rho)
  have hint_pi := pc.pi_intervalIntegrable
  have hint_ci := intervalIntegrable_mul_circleIntegral hx hint_pi hint_pi
  have hintR : IntervalIntegrable
      (fun y ↦ (supNormIcc2 b + c₁ * pc.pi y) + c₂ * (pc.pi y * circleIntegral x y pc.pi))
      volume 0 1 :=
    (intervalIntegrable_const.add (hint_pi.const_mul c₁)).add (hint_ci.const_mul c₂)
  have hmono : ∫ y in (0 : ℝ)..1, |pc.picardLimit b x y| ≤
      ∫ y in (0 : ℝ)..1,
        ((supNormIcc2 b + c₁ * pc.pi y) + c₂ * (pc.pi y * circleIntegral x y pc.pi)) :=
    intervalIntegral.integral_mono_on zero_le_one hintL hintR fun y hy ↦ by
      refine (pc.abs_picardLimit_le_add_circleIntegral hb hx hy).trans_eq ?_
      dsimp only [c₁, c₂]; ring
  have hhalf : ∫ y in (0 : ℝ)..1, pc.pi y * circleIntegral x y pc.pi = 1 / 2 := by
    rw [integral_pi_mul_comp_circleIntegral_eq (F := fun w ↦ w) hx hint_pi pc.hpi_nonneg pc.hpi_int
      continuousOn_id, integral_id]; norm_num
  have hrhs : (∫ y in (0 : ℝ)..1,
      ((supNormIcc2 b + c₁ * pc.pi y) + c₂ * (pc.pi y * circleIntegral x y pc.pi))) =
      (1 + pc.rho) / (1 - pc.rho) * supNormIcc2 b := by
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add (hint_pi.const_mul c₁))
        (hint_ci.const_mul c₂),
      intervalIntegral.integral_add intervalIntegrable_const (hint_pi.const_mul c₁),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, pc.hpi_int,
      intervalIntegral.integral_const_mul, hhalf]
    dsimp only [c₁, c₂]; simp only [sub_zero, one_smul, mul_one]
    have hne := pc.one_sub_rho_pos.ne'; field_simp [hne]; ring
  exact hmono.trans_eq hrhs

/-- Batch-excess inhomogeneous term
$b_K(x, y) = \frac{\rho \mathbb{E}[K(K - 1)] \pi(y)}{\mathbb{E}[K]}
\int_x^{y*} [\rho \pi(u) + 1 - \rho]\,\mathrm{d}u$. -/
def bK (pc : PollingCircle) (x y : ℝ) : ℝ :=
  (pc.rho * pc.secondFactBatch * pc.pi y / pc.meanBatch) * circleIntegral x y pc.serverDensity

/-- Definitional formula for `PollingCircle.bK`. -/
theorem bK_def (pc : PollingCircle) (x y : ℝ) :
    pc.bK x y = (pc.rho * pc.secondFactBatch * pc.pi y / pc.meanBatch) *
      circleIntegral x y pc.serverDensity :=
  (rfl)

/-- `PollingCircle.bK` is nonnegative on `[0, 1]^2`. -/
theorem bK_nonneg (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ pc.bK x y := by
  rw [bK_def]
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg pc.rho_pos.le pc.secondFactBatch_nonneg)
    (pc.hpi_nonneg y hy)) pc.meanBatch_pos.le)
    (circleIntegral_nonneg hx hy fun _ hu ↦ pc.serverDensity_nonneg hu)

/-- `PollingCircle.bK` belongs to `BddMeasIcc2`. -/
theorem bddMeasIcc2_bK (pc : PollingCircle) : BddMeasIcc2 pc.bK := by
  have hm_ci := measurable_indicator_circleIntegral pc.serverDensity_intervalIntegrable
  obtain ⟨M, _, hM⟩ := pc.abs_pi_bdd
  refine ⟨measurable_indicator_unitSq
    (F := fun p ↦ (pc.rho * pc.secondFactBatch * pc.pi p.2 / pc.meanBatch) *
      unitSq.indicator (fun q : ℝ × ℝ ↦ circleIntegral q.1 q.2 pc.serverDensity) p)
    (((measurable_const.mul (pc.hpi_meas.comp measurable_snd)).div measurable_const).mul hm_ci)
    (fun p hp ↦ by rw [bK_def, Set.indicator_of_mem hp]),
    pc.rho * pc.secondFactBatch * M / pc.meanBatch, fun x hx y hy ↦ ?_⟩
  rw [abs_of_nonneg (pc.bK_nonneg hx hy), bK_def]
  have hci : circleIntegral x y pc.serverDensity ≤ 1 :=
    (circleIntegral_le_integral_zero_one hx hy pc.serverDensity_intervalIntegrable
      fun _ hu ↦ pc.serverDensity_nonneg hu).trans_eq pc.integral_serverDensity
  calc (pc.rho * pc.secondFactBatch * pc.pi y / pc.meanBatch) *
        circleIntegral x y pc.serverDensity
      ≤ (pc.rho * pc.secondFactBatch * pc.pi y / pc.meanBatch) * 1 :=
        mul_le_mul_of_nonneg_left hci (div_nonneg (mul_nonneg
          (mul_nonneg pc.rho_pos.le pc.secondFactBatch_nonneg) (pc.hpi_nonneg y hy))
          pc.meanBatch_pos.le)
    _ ≤ pc.rho * pc.secondFactBatch * M / pc.meanBatch := by
        rw [mul_one]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (hM y hy))
          (mul_nonneg pc.rho_pos.le pc.secondFactBatch_nonneg)) pc.meanBatch_pos.le

/-- Canonical fixed-point solution $g_K^* = \mathrm{picardLimit}(b_K)$ for the batch-excess
auxiliary integral equation. -/
def gKSolution (pc : PollingCircle) : ℝ → ℝ → ℝ := pc.picardLimit pc.bK

/-- Definitional formula for `PollingCircle.gKSolution`. -/
theorem gKSolution_def (pc : PollingCircle) : pc.gKSolution = pc.picardLimit pc.bK := (rfl)

/-- Canonical batch-excess customer-spread component $f_K = \mathrm{fOfG}(g_K^*)$. -/
def fKSolution (pc : PollingCircle) : ℝ → ℝ → ℝ := pc.fOfG pc.gKSolution

/-- Definitional formula for `PollingCircle.fKSolution`. -/
theorem fKSolution_def (pc : PollingCircle) : pc.fKSolution = pc.fOfG pc.gKSolution := (rfl)

/-- `PollingCircle.gKSolution` belongs to `BddMeasIcc2`. -/
theorem bddMeasIcc2_gKSolution (pc : PollingCircle) : BddMeasIcc2 pc.gKSolution :=
  pc.bddMeasIcc2_picardLimit pc.bddMeasIcc2_bK

/-- `PollingCircle.gKSolution` solves `IsPicardSolution pc pc.bK`. -/
theorem isPicardSolution_gKSolution (pc : PollingCircle) :
    pc.IsPicardSolution pc.bK pc.gKSolution :=
  pc.isPicardSolution_picardLimit pc.bddMeasIcc2_bK

/-- `PollingCircle.gKSolution` is nonnegative on `[0, 1]^2`. -/
theorem gKSolution_nonneg (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ pc.gKSolution x y :=
  pc.picardLimit_nonneg pc.bddMeasIcc2_bK (fun _ hx' _ hy' ↦ pc.bK_nonneg hx' hy') hx hy

/-- Multiplying `fOfG g` by `serverDensity y` recovers `pi x * g x y` for `y ∈ [0, 1]`. -/
theorem serverDensity_mul_fOfG (pc : PollingCircle) (g : ℝ → ℝ → ℝ) (x : ℝ)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.serverDensity y * pc.fOfG g x y = pc.pi x * g x y :=
  mul_div_cancel₀ _ (pc.serverDensity_pos hy).ne'

/-- Intertwining identity between `fpeKernel` and `picardKernel` under `fOfG` on `[0, 1]^2`. -/
theorem fpeKernel_fOfG (pc : PollingCircle) (g : ℝ → ℝ → ℝ)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.fpeKernel (pc.fOfG g) x y = pc.pi x * pc.picardKernel g x y := by
  rw [fpeKernel_def, picardKernel_def]
  have hcongr : circleIntegral x y
      (fun u ↦ pc.serverDensity u * (pc.pi y * pc.fOfG g x u + pc.pi x * pc.fOfG g y u)) =
      circleIntegral x y (fun u ↦ (pc.pi x * pc.pi y) * (g x u + g y u)) :=
    circleIntegral_congr_Icc hx hy fun u hu ↦ by
      have h1 := pc.serverDensity_mul_fOfG g x hu
      have h2 := pc.serverDensity_mul_fOfG g y hu
      calc pc.serverDensity u * (pc.pi y * pc.fOfG g x u + pc.pi x * pc.fOfG g y u)
          = pc.pi y * (pc.serverDensity u * pc.fOfG g x u) +
              pc.pi x * (pc.serverDensity u * pc.fOfG g y u) := by ring
        _ = (pc.pi x * pc.pi y) * (g x u + g y u) := by rw [h1, h2]; ring
  rw [hcongr, circleIntegral_smul]; ring

/-- `fOfG g` belongs to `InCPi pc` whenever `g` is nonnegative on `[0, 1]^2` and satisfies
`BddMeasIcc2 g`. -/
theorem inCPi_fOfG (pc : PollingCircle) {g : ℝ → ℝ → ℝ} (hg : BddMeasIcc2 g)
    (hg_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x y) :
    InCPi pc (pc.fOfG g) := by
  rw [inCPi_iff]
  refine ⟨measurable_indicator_unitSq
      (F := fun p ↦ pc.pi p.1 * unitSq.indicator (Function.uncurry g) p / pc.serverDensity p.2)
      (((pc.hpi_meas.comp measurable_fst).mul hg.1).div
        (pc.measurable_serverDensity.comp measurable_snd))
      (fun p hp ↦ by rw [fOfG_def, Set.indicator_of_mem hp]; rfl),
    fun x hx y hy ↦ div_nonneg (mul_nonneg (pc.hpi_nonneg x hx) (hg_nn x hx y hy))
      (pc.serverDensity_nonneg hy),
    supNormIcc2 g / (1 - pc.rho),
    div_nonneg (supNormIcc2_nonneg g) pc.one_sub_rho_pos.le, fun x hx y hy ↦ ?_⟩
  have hs_ge : 1 - pc.rho ≤ pc.serverDensity y := by
    rw [serverDensity_def]; linarith [mul_nonneg pc.rho_pos.le (pc.hpi_nonneg y hy)]
  rw [fOfG_def]
  calc pc.pi x * g x y / pc.serverDensity y
      ≤ pc.pi x * supNormIcc2 g / (1 - pc.rho) :=
        div_le_div₀ (mul_nonneg (pc.hpi_nonneg x hx) (supNormIcc2_nonneg g))
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_le_supNormIcc2 hg hx hy))
            (pc.hpi_nonneg x hx)) pc.one_sub_rho_pos hs_ge
    _ = supNormIcc2 g / (1 - pc.rho) * pc.pi x := by ring

/-- `PollingCircle.fKSolution` belongs to `InCPi pc`. -/
theorem inCPi_fKSolution (pc : PollingCircle) : InCPi pc pc.fKSolution :=
  pc.inCPi_fOfG pc.bddMeasIcc2_gKSolution fun _ hx _ hy ↦ pc.gKSolution_nonneg hx hy

/-- `PollingCircle.fKSolution` solves the batch-excess fixed-point component equation on
`[0, 1]^2`. -/
theorem serverDensity_mul_fKSolution (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    pc.serverDensity y * pc.fKSolution x y =
      pc.fpeKernel pc.fKSolution x y + pc.pi x * pc.bK x y := by
  rw [fKSolution_def, pc.serverDensity_mul_fOfG _ x hy, pc.fpeKernel_fOfG _ hx hy,
    pc.isPicardSolution_gKSolution x hx y hy, picardStep_def, mul_add]

end IntegralBoundsAndSpecializations

end PollingCircle

end Papers.arxiv_2503_04448
