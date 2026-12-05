module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ingrid Vukusic,
"A Lebesgue variant of the additive square problem", arXiv:2506.21200 (v1),
https://arxiv.org/abs/2506.21200. Original paper copyright (c) 2025 Ingrid Vukusic, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or copyright holder is implied. See Papers/arxiv-2506.21200/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity Dichotomy for Lebesgue Additive Square Avoidance

This module formalizes the Lebesgue additive square avoidance property on $\mathbb{R}$ and the
intermediate-value continuity dichotomy for bounded Lebesgue measurable functions in Lean with
standard axioms. For a bounded null-measurable function $f : \mathbb{R} \to \mathbb{R}$, if no two
adjacent intervals $[x, x + y]$ and $[x + y, x + 2y]$ ($y > 0$) have equal Lebesgue integrals,
then either $\int_x^{x+y} f < \int_{x+y}^{x+2y} f$ holds for all $x \in \mathbb{R}$ and $y > 0$,
or $\int_x^{x+y} f > \int_{x+y}^{x+2y} f$ holds for all $x \in \mathbb{R}$ and $y > 0$. We also
establish integrability and set-integral bridges guarding interval integrals against fallback
values, invariance under null-set modifications and affine domain/codomain symmetries, and
concrete bounded witnesses (`Real.arctan` and `-Real.arctan`) inhabiting both disjuncts alongside
constant-function failure.

## Main declarations

- `Papers.«arxiv-2506.21200».AvoidsLebesgueAdditiveSquares`: property that
  $\int_x^{x+y} f \ne \int_{x+y}^{x+2y} f$ for all $x \in \mathbb{R}$ and $y > 0$, with
  `Papers.«arxiv-2506.21200».avoidsLebesgueAdditiveSquares_def` and
  `Papers.«arxiv-2506.21200».avoidsLebesgueAdditiveSquares_iff`.
- Integrability guards and set-integral bridges:
  `Papers.«arxiv-2506.21200».integrableOn_Icc_of_nullMeasurable_of_isBounded`,
  `Papers.«arxiv-2506.21200».intervalIntegrable_of_nullMeasurable_of_isBounded`,
  `Papers.«arxiv-2506.21200».intervalIntegrable_of_nullMeasurable_of_finite_range`,
  `Papers.«arxiv-2506.21200».intervalIntegral_eq_setIntegral_Icc_of_le`, and
  `Papers.«arxiv-2506.21200».intervalIntegral_eq_setIntegral_Ioo_of_le`.
- Symmetry and equivalence transfers:
  `Papers.«arxiv-2506.21200».AvoidsLebesgueAdditiveSquares.congr_ae`,
  `Papers.«arxiv-2506.21200».AvoidsLebesgueAdditiveSquares.comp_add_right`,
  `Papers.«arxiv-2506.21200».AvoidsLebesgueAdditiveSquares.comp_neg`, and
  `Papers.«arxiv-2506.21200».AvoidsLebesgueAdditiveSquares.affine`.
- Continuity dichotomy:
  `Papers.«arxiv-2506.21200».forall_intervalIntegral_lt_or_gt_of_ne` and
  `Papers.«arxiv-2506.21200».AvoidsLebesgueAdditiveSquares.forall_lt_or_forall_gt`.
- Intended-domain non-vacuity and benchmark checks:
  `Papers.«arxiv-2506.21200».arctan_avoidsLebesgueAdditiveSquares`,
  `Papers.«arxiv-2506.21200».neg_arctan_avoidsLebesgueAdditiveSquares`, and
  `Papers.«arxiv-2506.21200».not_avoidsLebesgueAdditiveSquares_const`.

## Source correspondence

References to `addSquareLeb_arxiv.tex` (`arXiv:2506.21200v1`):
- Section 1, `\label{eq:avoid_square}` (lines 113–117):
  `Papers.«arxiv-2506.21200».AvoidsLebesgueAdditiveSquares`,
  `Papers.«arxiv-2506.21200».avoidsLebesgueAdditiveSquares_def`,
  `Papers.«arxiv-2506.21200».avoidsLebesgueAdditiveSquares_iff`.
- Section 2, `\label{lem:alwaysSmallerOrLarger}` (lines 148–198):
  `Papers.«arxiv-2506.21200».forall_intervalIntegral_lt_or_gt_of_ne`,
  `Papers.«arxiv-2506.21200».AvoidsLebesgueAdditiveSquares.forall_lt_or_forall_gt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_21200

open MeasureTheory

/-! ### Lebesgue additive square avoidance and integrability guards -/

/-- A function `f : ℝ → ℝ` avoids Lebesgue additive squares if no two adjacent intervals
`[x, x + y]` and `[x + y, x + 2 * y]` of positive length `y > 0` have equal Lebesgue interval
integrals. -/
def AvoidsLebesgueAdditiveSquares (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 < y → ∫ t in x..(x + y), f t ≠ ∫ t in (x + y)..(x + 2 * y), f t

/-- Definitional unfolding of `AvoidsLebesgueAdditiveSquares`. -/
theorem avoidsLebesgueAdditiveSquares_def (f : ℝ → ℝ) :
    AvoidsLebesgueAdditiveSquares f =
      ∀ x y : ℝ, 0 < y → ∫ t in x..(x + y), f t ≠ ∫ t in (x + y)..(x + 2 * y), f t := by
  rfl

@[simp, grind =]
theorem avoidsLebesgueAdditiveSquares_iff {f : ℝ → ℝ} :
    AvoidsLebesgueAdditiveSquares f ↔
      ∀ x y : ℝ, 0 < y → ∫ t in x..(x + y), f t ≠ ∫ t in (x + y)..(x + 2 * y), f t := by
  rfl

/-- Every bounded Lebesgue measurable (`NullMeasurable`) function `f : ℝ → ℝ` is Bochner
integrable on every closed interval `[a, b]`. -/
theorem integrableOn_Icc_of_nullMeasurable_of_isBounded {f : ℝ → ℝ}
    (hf_meas : NullMeasurable f volume) (hf_bdd : Bornology.IsBounded (Set.range f))
    (a b : ℝ) : IntegrableOn f (Set.Icc a b) volume := by
  obtain ⟨M, hM⟩ := hf_bdd.exists_norm_le
  exact volume.integrableOn_of_bounded measure_Icc_lt_top.ne
    hf_meas.aemeasurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ hM (f x) ⟨x, rfl⟩)

/-- Every bounded Lebesgue measurable (`NullMeasurable`) function `f : ℝ → ℝ` is interval
integrable with respect to Lebesgue measure between any two real endpoints `a` and `b`. -/
theorem intervalIntegrable_of_nullMeasurable_of_isBounded {f : ℝ → ℝ}
    (hf_meas : NullMeasurable f volume) (hf_bdd : Bornology.IsBounded (Set.range f))
    (a b : ℝ) : IntervalIntegrable f volume a b :=
  (integrableOn_Icc_of_nullMeasurable_of_isBounded
    hf_meas hf_bdd (a ⊓ b) (a ⊔ b)).intervalIntegrable

/-- Every Lebesgue measurable (`NullMeasurable`) function `f : ℝ → ℝ` taking only finitely many
values is interval integrable with respect to Lebesgue measure between any two real endpoints `a`
and `b`. -/
theorem intervalIntegrable_of_nullMeasurable_of_finite_range {f : ℝ → ℝ}
    (hf_meas : NullMeasurable f volume) (hf_fin : (Set.range f).Finite)
    (a b : ℝ) : IntervalIntegrable f volume a b :=
  intervalIntegrable_of_nullMeasurable_of_isBounded hf_meas hf_fin.isBounded a b

/-- For `a ≤ b`, the interval integral `∫ t in a..b, f t` with respect to Lebesgue measure agrees
with the set integral over the closed interval `Set.Icc a b`. -/
theorem intervalIntegral_eq_setIntegral_Icc_of_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, f t) = ∫ t in Set.Icc a b, f t :=
  (intervalIntegral.integral_of_le hab).trans integral_Icc_eq_integral_Ioc.symm

/-- For `a ≤ b`, the interval integral `∫ t in a..b, f t` with respect to Lebesgue measure agrees
with the set integral over the open interval `Set.Ioo a b`. -/
theorem intervalIntegral_eq_setIntegral_Ioo_of_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, f t) = ∫ t in Set.Ioo a b, f t :=
  (intervalIntegral.integral_of_le hab).trans integral_Ioc_eq_integral_Ioo

/-! ### Symmetry and equivalence transfer lemmas -/

/-- `AvoidsLebesgueAdditiveSquares` is invariant under almost-everywhere equality with respect to
Lebesgue measure. -/
theorem AvoidsLebesgueAdditiveSquares.congr_ae {f g : ℝ → ℝ}
    (h : AvoidsLebesgueAdditiveSquares f) (hfg : f =ᵐ[volume] g) :
    AvoidsLebesgueAdditiveSquares g := by
  intro x y hy
  rw [intervalIntegral.integral_congr_ae (hfg.symm.mono fun _ ht _ ↦ ht),
    intervalIntegral.integral_congr_ae (hfg.symm.mono fun _ ht _ ↦ ht)]
  exact h x y hy

/-- Right translation of the argument preserves `AvoidsLebesgueAdditiveSquares`. -/
theorem AvoidsLebesgueAdditiveSquares.comp_add_right {f : ℝ → ℝ}
    (h : AvoidsLebesgueAdditiveSquares f) (c : ℝ) :
    AvoidsLebesgueAdditiveSquares (fun t ↦ f (t + c)) := by
  intro x y hy
  rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right]
  have h1 : x + y + c = (x + c) + y := by ring
  have h2 : x + 2 * y + c = (x + c) + 2 * y := by ring
  rw [h1, h2]
  exact h (x + c) y hy

/-- Reflection `t ↦ f (-t)` preserves `AvoidsLebesgueAdditiveSquares`. -/
theorem AvoidsLebesgueAdditiveSquares.comp_neg {f : ℝ → ℝ}
    (h : AvoidsLebesgueAdditiveSquares f) :
    AvoidsLebesgueAdditiveSquares (fun t ↦ f (-t)) := by
  intro x y hy
  rw [intervalIntegral.integral_comp_neg, intervalIntegral.integral_comp_neg]
  have h1 : -(x + y) = -(x + 2 * y) + y := by ring
  have h2 : -x = -(x + 2 * y) + 2 * y := by ring
  rw [h1, h2]
  exact (h (-(x + 2 * y)) y hy).symm

/-- Nonzero affine transformation `t ↦ α * f t + β` of an interval-integrable function preserves
`AvoidsLebesgueAdditiveSquares`. -/
theorem AvoidsLebesgueAdditiveSquares.affine {f : ℝ → ℝ}
    (hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    (h : AvoidsLebesgueAdditiveSquares f) {α β : ℝ} (hα : α ≠ 0) :
    AvoidsLebesgueAdditiveSquares (fun t ↦ α * f t + β) := by
  intro x y hy heq
  have h_aff : ∀ p q : ℝ,
      (∫ t in p..q, (α * f t + β)) = α * (∫ t in p..q, f t) + (q - p) * β := fun p q ↦ by
    rw [intervalIntegral.integral_add ((hf_int p q).const_mul α) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  rw [h_aff, h_aff] at heq
  have hlen1 : x + y - x = y := by ring
  have hlen2 : x + 2 * y - (x + y) = y := by ring
  rw [hlen1, hlen2] at heq
  exact h x y hy (mul_left_cancel₀ hα (add_right_cancel heq))

/-! ### Continuity dichotomy for adjacent interval integrals -/

/-- If `f : ℝ → ℝ` is Lebesgue measurable (`NullMeasurable`) and bounded, and no two adjacent
intervals `[x, x + y]` and `[x + y, x + 2 * y]` ($y > 0$) have equal Lebesgue integrals, then
either `∫ t in x..(x + y), f t < ∫ t in (x + y)..(x + 2 * y), f t` for all `x ∈ ℝ` and `y > 0`,
or `∫ t in (x + y)..(x + 2 * y), f t < ∫ t in x..(x + y), f t` for all `x ∈ ℝ` and `y > 0`. -/
theorem forall_intervalIntegral_lt_or_gt_of_ne {f : ℝ → ℝ}
    (hf_meas : NullMeasurable f volume)
    (hf_bdd : Bornology.IsBounded (Set.range f))
    (hne : ∀ x y : ℝ, 0 < y →
      ∫ t in x..(x + y), f t ≠ ∫ t in (x + y)..(x + 2 * y), f t) :
    (∀ x y : ℝ, 0 < y →
      ∫ t in x..(x + y), f t < ∫ t in (x + y)..(x + 2 * y), f t) ∨
    (∀ x y : ℝ, 0 < y →
      ∫ t in (x + y)..(x + 2 * y), f t < ∫ t in x..(x + y), f t) := by
  by_cases hex : ∃ a b : ℝ, 0 < b ∧ ∫ t in a..(a + b), f t < ∫ t in (a + b)..(a + 2 * b), f t
  · refine Or.inl fun c d hd ↦ ?_
    obtain ⟨a, b, hb, hab⟩ := hex
    rcases (hne c d hd).lt_or_gt with hcd | hcd
    · exact hcd
    · exfalso
      have hf_int : ∀ p q : ℝ, IntervalIntegrable f volume p q :=
        intervalIntegrable_of_nullMeasurable_of_isBounded hf_meas hf_bdd
      let P : ℝ → ℝ := fun z ↦ ∫ u in (0 : ℝ)..z, f u
      have hP_cont : Continuous P := intervalIntegral.continuous_primitive hf_int 0
      have hP_sub : ∀ p q : ℝ, (∫ u in p..q, f u) = P q - P p := fun p q ↦ by
        linarith [intervalIntegral.integral_add_adjacent_intervals (hf_int 0 p) (hf_int p q)]
      let xParam : ℝ → ℝ := fun t ↦ a + t * (c - a)
      let yParam : ℝ → ℝ := fun t ↦ b + t * (d - b)
      let F : ℝ → ℝ := fun t ↦
        (∫ u in xParam t..(xParam t + yParam t), f u) -
          ∫ u in (xParam t + yParam t)..(xParam t + 2 * yParam t), f u
      have hF_eq : F = fun t ↦
          (P (xParam t + yParam t) - P (xParam t)) -
            (P (xParam t + 2 * yParam t) - P (xParam t + yParam t)) := by
        ext t
        simp only [F, hP_sub]
      have hF_cont : Continuous F := by
        rw [hF_eq]
        fun_prop
      have hF0 : F 0 < 0 := by
        have hx0 : xParam 0 = a := by simp [xParam]
        have hy0 : yParam 0 = b := by simp [yParam]
        simpa only [F, hx0, hy0, sub_neg] using hab
      have hF1 : 0 < F 1 := by
        have hx1 : xParam 1 = c := by simp [xParam]
        have hy1 : yParam 1 = d := by simp [yParam]
        simpa only [F, hx1, hy1, sub_pos] using hcd
      obtain ⟨t₀, ht₀, hFt₀⟩ := intermediate_value_Icc zero_le_one hF_cont.continuousOn
        ⟨hF0.le, hF1.le⟩
      have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun h0 ↦ by linarith [h0 ▸ hF0, hFt₀]
      have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀.2 fun h1 ↦ by linarith [h1 ▸ hF1, hFt₀]
      have hy_pos : 0 < yParam t₀ := by
        have hy_conv : yParam t₀ = (1 - t₀) * b + t₀ * d := by simp only [yParam]; ring
        rw [hy_conv]
        exact add_pos (mul_pos (sub_pos.mpr ht₀_lt1) hb) (mul_pos ht₀_pos hd)
      exact hne (xParam t₀) (yParam t₀) hy_pos (sub_eq_zero.mp hFt₀)
  · refine Or.inr fun x y hy ↦ ?_
    rcases (hne x y hy).lt_or_gt with hxy | hxy
    · exact False.elim (hex ⟨x, y, hy, hxy⟩)
    · exact hxy

/-- Predicate form of `forall_intervalIntegral_lt_or_gt_of_ne` for functions satisfying
`AvoidsLebesgueAdditiveSquares`. -/
theorem AvoidsLebesgueAdditiveSquares.forall_lt_or_forall_gt {f : ℝ → ℝ}
    (h : AvoidsLebesgueAdditiveSquares f)
    (hf_meas : NullMeasurable f volume)
    (hf_bdd : Bornology.IsBounded (Set.range f)) :
    (∀ x y : ℝ, 0 < y →
      ∫ t in x..(x + y), f t < ∫ t in (x + y)..(x + 2 * y), f t) ∨
    (∀ x y : ℝ, 0 < y →
      ∫ t in (x + y)..(x + 2 * y), f t < ∫ t in x..(x + y), f t) :=
  forall_intervalIntegral_lt_or_gt_of_ne hf_meas hf_bdd h

/-! ### Intended-domain non-vacuity and benchmark checks -/

private lemma intervalIntegral_arctan_lt (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ∫ t in x..(x + y), Real.arctan t < ∫ t in (x + y)..(x + 2 * y), Real.arctan t := by
  have hshift : (∫ t in (x + y)..(x + 2 * y), Real.arctan t) =
      ∫ t in x..(x + y), Real.arctan (t + y) := by
    rw [intervalIntegral.integral_comp_add_right]
    congr 1
    ring
  rw [hshift]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by linarith) Real.continuous_arctan.continuousOn
    (by fun_prop) (fun t _ ↦ Real.arctan_mono (by linarith))
    ⟨x, Set.left_mem_Icc.mpr (by linarith), Real.arctan_strictMono (by linarith)⟩

/-- `Real.arctan` is a bounded Lebesgue measurable function avoiding Lebesgue additive squares and
witnessing the strictly increasing disjunct of `forall_intervalIntegral_lt_or_gt_of_ne`. -/
theorem arctan_avoidsLebesgueAdditiveSquares :
    NullMeasurable Real.arctan volume ∧
      Bornology.IsBounded (Set.range Real.arctan) ∧
      AvoidsLebesgueAdditiveSquares Real.arctan ∧
      ∀ x y : ℝ, 0 < y →
        ∫ t in x..(x + y), Real.arctan t < ∫ t in (x + y)..(x + 2 * y), Real.arctan t := by
  refine ⟨Real.continuous_arctan.measurable.nullMeasurable, ?_,
    fun x y hy ↦ (intervalIntegral_arctan_lt x hy).ne, fun x y hy ↦ intervalIntegral_arctan_lt x hy⟩
  rw [Real.range_arctan]
  exact Metric.isBounded_Ioo (-(Real.pi / 2)) (Real.pi / 2)

/-- `fun t ↦ -Real.arctan t` is a bounded Lebesgue measurable function avoiding Lebesgue additive
squares and witnessing the strictly decreasing disjunct of
`forall_intervalIntegral_lt_or_gt_of_ne`. -/
theorem neg_arctan_avoidsLebesgueAdditiveSquares :
    NullMeasurable (fun t ↦ -Real.arctan t) volume ∧
      Bornology.IsBounded (Set.range fun t ↦ -Real.arctan t) ∧
      AvoidsLebesgueAdditiveSquares (fun t ↦ -Real.arctan t) ∧
      ∀ x y : ℝ, 0 < y →
        ∫ t in (x + y)..(x + 2 * y), -Real.arctan t < ∫ t in x..(x + y), -Real.arctan t := by
  have hgt : ∀ x y : ℝ, 0 < y →
      ∫ t in (x + y)..(x + 2 * y), -Real.arctan t < ∫ t in x..(x + y), -Real.arctan t := by
    intro x y hy
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_neg]
    exact neg_lt_neg (intervalIntegral_arctan_lt x hy)
  refine ⟨Real.continuous_arctan.neg.measurable.nullMeasurable, ?_,
    fun x y hy ↦ (hgt x y hy).ne', hgt⟩
  refine (Metric.isBounded_Icc (-(Real.pi / 2)) (Real.pi / 2)).subset ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨neg_le_neg (Real.arctan_lt_pi_div_two t).le,
    by linarith [Real.neg_pi_div_two_lt_arctan t]⟩

/-- Every constant function `fun _ ↦ c` fails `AvoidsLebesgueAdditiveSquares`. -/
theorem not_avoidsLebesgueAdditiveSquares_const (c : ℝ) :
    ¬ AvoidsLebesgueAdditiveSquares (fun _ ↦ c) := by
  intro h
  have h01 := h 0 1 zero_lt_one
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul] at h01
  exact h01 (by ring)

end Papers.arxiv_2506_21200
