module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Benjamin Boucher, "From
   Data to Uncertainty Sets: a Machine Learning Approach", arXiv:2503.02173 (v1),
   https://arxiv.org/abs/2503.02173. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Jensen Gap and Algebraic Cauchy–Schwarz Helpers for Tailored Violation Bounds

This module establishes the convex-analytic Jensen-gap inequalities and the weighted
Cauchy–Schwarz lower bound underlying Section 3.2 (`\label{strong_guarantees}`, Theorem 3.2,
`main.tex:474, 517-520, 548-559`) of Bertsimas and Boucher (`arXiv:2503.02173v1`).

## Main declarations

* `Papers.arxiv_2503_02173.auxQ`, `auxP1`, `auxP2`, `jensenGap`: the piecewise corrective
  function $q$, exponential function $p_1(t) = \exp(-1/t)$, transformed function $p_2(t) = q(1/t)$,
  and Jensen gap $\varepsilon(\varphi(U)) = \mathbb{E}[\varphi(U)] - \varphi(\mathbb{E}[U])$.
* `Papers.arxiv_2503_02173.convexOn_auxP2`, `convexOn_auxP1_add_auxP2`: convexity of $p_2$ and
  $p_1 + p_2$ on $(0, \infty)$ (`main.tex:548`).
* `Papers.arxiv_2503_02173.integral_auxP1_condExp_le`: conditional-to-unconditional Jensen gap
  inequality $\mathbb{E}[p_1(\mathbb{E}[V \mid \mathcal{F}])] \le \mathbb{E}[p_1(V)] +
  \varepsilon(q(1/V))$ (`main.tex:550-553`).
* `Papers.arxiv_2503_02173.weighted_norm_sub_sqrt_ge`: algebraic Cauchy–Schwarz lower bound on
  $\rho \sqrt{\sum_i u_i \alpha_i^2} - \sum_i \alpha_i \sqrt{u_i c_i - 1}$ (`main.tex:517-520`).

## Source correspondence

Read against `main.tex` (`arXiv:2503.02173v1`):

* Lines 474, 548–559: `auxQ`, `auxP1`, `auxP2`, `jensenGap`, `convexOn_auxP2`,
  `convexOn_auxP1_add_auxP2`, `integral_auxP1_condExp_le`.
* Lines 516–521: `weighted_norm_sub_sqrt_ge`.

## Formalization notes

None in the helper inequalities of this module; see `Papers/arxiv_2503_02173/README.md`
(`## Formalization Notes`) and `Papers/arxiv_2503_02173/TailoredGuarantees.lean` for the
scaling note on line 558.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2503_02173

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Auxiliary functions and Jensen gap (`main.tex:474, 548-559`) -/

/-- Auxiliary piecewise function $q(t)$ measuring the Jensen gap in Theorem 3.2 (`main.tex:474`):
$q(t) = 0$ for $t \ge 2$ and $q(t) = e^{-1/2}(1/t - 1/2) + e^{-2} - e^{-t}$ for $0 < t < 2$.
For $t \le 0$ we set $q(t) = 0$, matching the extended-real convention $q(+\infty) = 0$ when
$\mathbb{E}[1/V] = +\infty$ so that Bochner's `integral_undef = 0` yields the exact extended-real
Jensen gap without any spurious negative-value offset from Lean's totalized `1 / 0 = 0`. -/
noncomputable def auxQ (t : ℝ) : ℝ :=
  if t ≤ 0 ∨ 2 ≤ t then 0
  else Real.exp (-1 / 2) * (1 / t - 1 / 2) + Real.exp (-2) - Real.exp (-t)

/-- Definitional unfolding of `auxQ`. -/
theorem auxQ_def :
    auxQ = fun t ↦ if t ≤ 0 ∨ 2 ≤ t then 0
      else Real.exp (-1 / 2) * (1 / t - 1 / 2) + Real.exp (-2) - Real.exp (-t) := by
  ext t
  rfl

/-- Pointwise evaluation of `auxQ`. -/
@[simp] theorem auxQ_apply (t : ℝ) :
    auxQ t = if t ≤ 0 ∨ 2 ≤ t then 0
      else Real.exp (-1 / 2) * (1 / t - 1 / 2) + Real.exp (-2) - Real.exp (-t) := by
  rfl

/-- `auxQ` vanishes on nonpositive inputs, matching $q(+\infty) = 0$. -/
theorem auxQ_of_nonpos {t : ℝ} (ht : t ≤ 0) : auxQ t = 0 := by
  rw [auxQ_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl ht) h)]

/-- Auxiliary function $p_1(t) = \exp(-1/t)$ (`main.tex:548`). -/
noncomputable def auxP1 (t : ℝ) : ℝ := Real.exp (-1 / t)

/-- Definitional unfolding of `auxP1`. -/
theorem auxP1_def : auxP1 = fun t ↦ Real.exp (-1 / t) := by
  ext t
  rfl

/-- Pointwise evaluation of `auxP1`. -/
@[simp] theorem auxP1_apply (t : ℝ) : auxP1 t = Real.exp (-1 / t) := by
  rfl

/-- Auxiliary function $p_2(t) = q(1/t)$ (`main.tex:548`). -/
noncomputable def auxP2 (t : ℝ) : ℝ := auxQ (1 / t)

/-- Definitional unfolding of `auxP2`. -/
theorem auxP2_def : auxP2 = fun t ↦ auxQ (1 / t) := by
  ext t
  rfl

/-- Pointwise evaluation of `auxP2`. -/
@[simp] theorem auxP2_apply (t : ℝ) : auxP2 t = auxQ (1 / t) := by
  rfl

/-- Jensen gap $\varepsilon(\varphi(U)) = \mathbb{E}[\varphi(U)] - \varphi(\mathbb{E}[U])$
(`main.tex:474`). -/
noncomputable def jensenGap {Ω : Type*} [MeasurableSpace Ω]
    (φ : ℝ → ℝ) (U : Ω → ℝ) (P : Measure Ω) : ℝ :=
  (∫ ω, φ (U ω) ∂P) - φ (∫ ω, U ω ∂P)

/-- Definitional unfolding of `jensenGap`. -/
theorem jensenGap_def {Ω : Type*} [MeasurableSpace Ω] (φ : ℝ → ℝ) (U : Ω → ℝ) (P : Measure Ω) :
    jensenGap φ U P = (∫ ω, φ (U ω) ∂P) - φ (∫ ω, U ω ∂P) := by
  rfl

private lemma exp_neg_two_mul_four_lt : 4 * Real.exp (-2) < Real.exp (-1 / 2) := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  have h4 : (4 : ℝ) < Real.exp (3 / 2) := by linarith
  have hexp : Real.exp (3 / 2) * Real.exp (-2) = Real.exp (-1 / 2) := by
    rw [← Real.exp_add]; ring_nf
  calc 4 * Real.exp (-2) < Real.exp (3 / 2) * Real.exp (-2) := by gcongr
    _ = Real.exp (-1 / 2) := hexp

/-- Simplification of $p_2(t)$ for $t > 0$. -/
theorem auxP2_eq_of_pos {t : ℝ} (ht : 0 < t) :
    auxP2 t = if t ≤ 1 / 2 then 0
      else Real.exp (-1 / 2) * (t - 1 / 2) + Real.exp (-2) - Real.exp (-1 / t) := by
  have hpos : 0 < 1 / t := one_div_pos.2 ht
  have hiff : (1 / t ≤ 0 ∨ 2 ≤ 1 / t) ↔ t ≤ 1 / 2 := by
    rw [or_iff_right (not_le.mpr hpos), le_div_iff₀ ht]
    constructor <;> intro h <;> linarith
  rw [auxP2_apply, auxQ_apply]
  by_cases hle : t ≤ 1 / 2
  · rw [ite_eq_left_iff.mpr (fun h1 ↦ absurd (hiff.mpr hle) h1),
      ite_eq_left_iff.mpr (fun h1 ↦ absurd hle h1)]
  · rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd (hiff.mp h1) hle),
      ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hle)]
    have hinv : 1 / (1 / t) = t := one_div_one_div t
    have hneg : -(1 / t) = -1 / t := (neg_div t 1).symm
    rw [hinv, hneg]

/-- Simplification of $(p_1 + p_2)(t)$ for $t > 0$. -/
theorem auxP1_add_auxP2_eq_of_pos {t : ℝ} (ht : 0 < t) :
    auxP1 t + auxP2 t = if t ≤ 1 / 2 then Real.exp (-1 / t)
      else Real.exp (-1 / 2) * (t - 1 / 2) + Real.exp (-2) := by
  rw [auxP2_eq_of_pos ht, auxP1_apply]
  split_ifs <;> ring

private lemma hasDerivAt_exp_neg_inv {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x ↦ Real.exp (-1 / x)) (Real.exp (-1 / t) / t ^ 2) t := by
  have h1 : HasDerivAt (fun x ↦ -1 / x) (1 / t ^ 2) t := by
    have hinv := (hasDerivAt_inv ht).const_mul (-1 : ℝ)
    refine hinv.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
    · dsimp; ring
    · ring
  have hc := HasDerivAt.comp (h₂ := Real.exp) (h := fun x ↦ -1 / x) t
    (Real.hasDerivAt_exp (-1 / t)) h1
  refine hc.congr_deriv ?_
  ring

private lemma hasDerivAt_exp_neg_inv_div_sq {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x ↦ Real.exp (-1 / x) / x ^ 2)
      ((1 - 2 * t) / t ^ 4 * Real.exp (-1 / t)) t := by
  have hd1 := hasDerivAt_exp_neg_inv ht
  have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t)
  refine (hd1.div hd2 (pow_ne_zero 2 ht)).congr_deriv ?_
  field_simp [ht]

private lemma continuousOn_exp_neg_inv {S : Set ℝ} (hS : ∀ x ∈ S, x ≠ 0) :
    ContinuousOn (fun t ↦ Real.exp (-1 / t)) S := by
  have hdiv : ContinuousOn (fun t : ℝ ↦ -1 / t) S :=
    continuousOn_const.div continuousOn_id hS
  exact Real.continuous_exp.comp_continuousOn hdiv

private lemma convexOn_exp_neg_inv_Ioc :
    ConvexOn ℝ (Set.Ioc 0 (1 / 2)) (fun t ↦ Real.exp (-1 / t)) := by
  refine convexOn_of_deriv2_nonneg (convex_Ioc 0 (1 / 2)) ?_ ?_ ?_ ?_
  · exact continuousOn_exp_neg_inv fun x hx ↦ (mem_Ioc.1 hx).1.ne'
  · intro x hx
    rw [interior_Ioc] at hx
    exact (hasDerivAt_exp_neg_inv (mem_Ioo.1 hx).1.ne').differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hx' := mem_Ioo.1 hx
    have heq : EqOn (deriv (fun t ↦ Real.exp (-1 / t)))
        (fun t ↦ Real.exp (-1 / t) / t ^ 2) (Set.Ioo 0 (1 / 2)) :=
      fun y hy ↦ (hasDerivAt_exp_neg_inv (mem_Ioo.1 hy).1.ne').deriv
    have hd : DifferentiableWithinAt ℝ (fun t ↦ Real.exp (-1 / t) / t ^ 2) (Set.Ioo 0 (1 / 2)) x :=
      (hasDerivAt_exp_neg_inv_div_sq hx'.1.ne').differentiableAt.differentiableWithinAt
    exact (hd.congr heq (heq hx)).mono (by rw [interior_Ioc])
  · intro x hx
    rw [interior_Ioc] at hx
    have hx' := mem_Ioo.1 hx
    have heq : EqOn (deriv (fun t ↦ Real.exp (-1 / t)))
        (fun t ↦ Real.exp (-1 / t) / t ^ 2) (Set.Ioo 0 (1 / 2)) :=
      fun y hy ↦ (hasDerivAt_exp_neg_inv (mem_Ioo.1 hy).1.ne').deriv
    have hd2 : deriv^[2] (fun t ↦ Real.exp (-1 / t)) x =
        (1 - 2 * x) / x ^ 4 * Real.exp (-1 / x) := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
        Function.comp_apply]
      rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx'.1 hx'.2) heq)]
      exact (hasDerivAt_exp_neg_inv_div_sq hx'.1.ne').deriv
    rw [hd2]
    have hnum : 0 ≤ 1 - 2 * x := by linarith [hx'.2]
    positivity

private lemma convexOn_neg_exp_neg_inv_Ici :
    ConvexOn ℝ (Set.Ici (1 / 2)) (fun t ↦ -Real.exp (-1 / t)) := by
  refine convexOn_of_deriv2_nonneg (convex_Ici (1 / 2)) ?_ ?_ ?_ ?_
  · exact (continuousOn_exp_neg_inv fun x hx ↦ by linarith [mem_Ici.1 hx]).neg
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : x ≠ 0 := by linarith [mem_Ioi.1 hx]
    exact (hasDerivAt_exp_neg_inv hx0).neg.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' := mem_Ioi.1 hx
    have hx0 : x ≠ 0 := by linarith
    have heq : EqOn (deriv (fun t ↦ -Real.exp (-1 / t)))
        (fun t ↦ -(Real.exp (-1 / t) / t ^ 2)) (Set.Ioi (1 / 2)) := fun y hy ↦ by
      have hy0 : y ≠ 0 := by linarith [mem_Ioi.1 hy]
      exact (hasDerivAt_exp_neg_inv hy0).neg.deriv
    have hd : DifferentiableWithinAt ℝ (fun t ↦ -(Real.exp (-1 / t) / t ^ 2))
        (Set.Ioi (1 / 2)) x :=
      (hasDerivAt_exp_neg_inv_div_sq hx0).neg.differentiableAt.differentiableWithinAt
    exact (hd.congr heq (heq hx)).mono (by rw [interior_Ici])
  · intro x hx
    rw [interior_Ici] at hx
    have hx' := mem_Ioi.1 hx
    have hx0 : x ≠ 0 := by linarith
    have heq : EqOn (deriv (fun t ↦ -Real.exp (-1 / t)))
        (fun t ↦ -(Real.exp (-1 / t) / t ^ 2)) (Set.Ioi (1 / 2)) := fun y hy ↦ by
      have hy0 : y ≠ 0 := by linarith [mem_Ioi.1 hy]
      exact (hasDerivAt_exp_neg_inv hy0).neg.deriv
    have hd2 : deriv^[2] (fun t ↦ -Real.exp (-1 / t)) x =
        (2 * x - 1) / x ^ 4 * Real.exp (-1 / x) := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
        Function.comp_apply]
      rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx') heq)]
      have hneg_fn : (fun t ↦ -(Real.exp (-1 / t) / t ^ 2)) =
          -(fun t ↦ Real.exp (-1 / t) / t ^ 2) := rfl
      rw [hneg_fn, deriv.neg, (hasDerivAt_exp_neg_inv_div_sq hx0).deriv]
      ring
    rw [hd2]
    have hnum : 0 ≤ 2 * x - 1 := by linarith
    positivity

private lemma convexOn_Ioi_of_split {c s : ℝ} {f : ℝ → ℝ}
    (hf1 : ConvexOn ℝ (Set.Ioc 0 c) f) (hf2 : ConvexOn ℝ (Set.Ici c) f)
    (hsupp : ∀ z ∈ Set.Ioi 0, f c + s * (z - c) ≤ f z) :
    ConvexOn ℝ (Set.Ioi 0) f := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcombine (x' y' : ℝ) (hx' : x' ∈ Set.Ioi 0) (hy' : y' ∈ Set.Ioi 0)
      (a' b' : ℝ) (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hab' : a' + b' = 1)
      (hx'c : x' ≤ c) (hcy' : c < y') :
      f (a' * x' + b' * y') ≤ a' * f x' + b' * f y' := by
    have hx'_pos : 0 < x' := mem_Ioi.1 hx'
    have hsupp_x := hsupp x' hx'
    have hsupp_y := hsupp y' hy'
    set z := a' * x' + b' * y'
    rcases le_or_gt z c with hzc | hcz
    · by_cases hxc_eq : x' = c
      · subst hxc_eq
        have hb0 : b' = 0 := by nlinarith
        subst hb0
        have ha1 : a' = 1 := by linarith
        subst ha1
        simp [z]
      · have hxc_lt : x' < c := lt_of_le_of_ne hx'c hxc_eq
        have hcx'_pos : 0 < c - x' := sub_pos.2 hxc_lt
        let α := (c - z) / (c - x')
        have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.2 hzc) (le_of_lt hcx'_pos)
        have hα1 : α ≤ 1 := by
          rw [div_le_one hcx'_pos]
          nlinarith [mul_nonneg hb' (sub_nonneg.2 (le_of_lt (lt_trans hxc_lt hcy')))]
        have hz_eq : z = α * x' + (1 - α) * c := by
          dsimp only [α]; field_simp [hcx'_pos.ne']; ring
        have hconv1 := hf1.2 ⟨hx'_pos, hx'c⟩ ⟨by linarith, le_rfl⟩
          hα0 (sub_nonneg.2 hα1) (add_sub_cancel α 1)
        simp only [smul_eq_mul] at hconv1
        rw [← hz_eq] at hconv1
        have hα_le_a : α ≤ a' := by
          rw [div_le_iff₀ hcx'_pos]
          nlinarith [mul_nonneg (sub_nonneg.2 (show a' ≤ 1 by linarith))
            (sub_nonneg.2 (le_of_lt hcy'))]
        have hbal : (a' - α) * (x' - c) + b' * (y' - c) = 0 := by
          have hαx : α * (x' - c) = z - c := by
            dsimp only [α]; field_simp [hcx'_pos.ne']; ring
          have hzc_eq : z - c = a' * (x' - c) + b' * (y' - c) := by
            have hc_eq : c = (a' + b') * c := by rw [hab', one_mul]
            dsimp only [z]; linarith
          linarith
        have hmul1 : (a' - α) * (f c + s * (x' - c)) ≤ (a' - α) * f x' :=
          mul_le_mul_of_nonneg_left hsupp_x (sub_nonneg.2 hα_le_a)
        have hmul2 : b' * (f c + s * (y' - c)) ≤ b' * f y' :=
          mul_le_mul_of_nonneg_left hsupp_y hb'
        have hsum_supp : (1 - α) * f c =
            (a' - α) * (f c + s * (x' - c)) + b' * (f c + s * (y' - c)) -
              s * ((a' - α) * (x' - c) + b' * (y' - c)) := by
          have h1 : 1 - α = (a' - α) + b' := by linarith
          rw [h1]; ring
        rw [hbal, mul_zero, sub_zero] at hsum_supp
        linarith
    · have hy'c_pos : 0 < y' - c := sub_pos.2 hcy'
      let β := (y' - z) / (y' - c)
      have hβ0 : 0 ≤ β := div_nonneg
        (by nlinarith [mul_nonneg ha' (sub_nonneg.2 (le_of_lt (lt_of_le_of_lt hx'c hcy')))])
        (le_of_lt hy'c_pos)
      have hβ1 : β ≤ 1 := by
        rw [div_le_one hy'c_pos]; linarith
      have hz_eq : z = β * c + (1 - β) * y' := by
        dsimp only [β]; field_simp [hy'c_pos.ne']; ring
      have hconv2 := hf2.2 le_rfl (le_of_lt hcy') hβ0 (sub_nonneg.2 hβ1) (add_sub_cancel β 1)
      simp only [smul_eq_mul] at hconv2
      rw [← hz_eq] at hconv2
      have h1β : 1 - β = (z - c) / (y' - c) := by
        dsimp only [β]; field_simp [hy'c_pos.ne']; ring
      have h1β_le_b : 1 - β ≤ b' := by
        rw [h1β, div_le_iff₀ hy'c_pos]
        nlinarith [mul_nonneg (sub_nonneg.2 (show b' ≤ 1 by linarith)) (sub_nonneg.2 hx'c)]
      have hbal : a' * (x' - c) + (b' - (1 - β)) * (y' - c) = 0 := by
        have h1βy : (1 - β) * (y' - c) = z - c := by
          rw [h1β]; field_simp [hy'c_pos.ne']
        have hzc_eq : z - c = a' * (x' - c) + b' * (y' - c) := by
          have hc_eq : c = (a' + b') * c := by rw [hab', one_mul]
          dsimp only [z]; linarith
        linarith
      have hmul1 : a' * (f c + s * (x' - c)) ≤ a' * f x' :=
        mul_le_mul_of_nonneg_left hsupp_x ha'
      have hmul2 : (b' - (1 - β)) * (f c + s * (y' - c)) ≤ (b' - (1 - β)) * f y' :=
        mul_le_mul_of_nonneg_left hsupp_y (sub_nonneg.2 h1β_le_b)
      have hsum_supp : β * f c =
          a' * (f c + s * (x' - c)) + (b' - (1 - β)) * (f c + s * (y' - c)) -
            s * (a' * (x' - c) + (b' - (1 - β)) * (y' - c)) := by
        have h1 : β = a' + (b' - (1 - β)) := by linarith
        conv_lhs => rw [h1]
        ring
      rw [hbal, mul_zero, sub_zero] at hsum_supp
      linarith
  rcases le_or_gt x c with hxc | hcx <;> rcases le_or_gt y c with hyc | hcy
  · exact hf1.2 ⟨mem_Ioi.1 hx, hxc⟩ ⟨mem_Ioi.1 hy, hyc⟩ ha hb hab
  · exact hcombine x y hx hy a b ha hb hab hxc hcy
  · simpa only [smul_eq_mul, add_comm] using hcombine y x hy hx b a hb ha (by linarith) hyc hcx
  · exact hf2.2 (le_of_lt hcx) (le_of_lt hcy) ha hb hab

private lemma exp_neg_inv_div_sq_antitoneOn :
    AntitoneOn (fun t ↦ Real.exp (-1 / t) / t ^ 2) (Set.Ici (1 / 2)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici (1 / 2)) ?_ ?_ ?_
  · refine (continuousOn_exp_neg_inv fun x hx ↦ by linarith [mem_Ici.1 hx]).div
      (continuous_pow 2).continuousOn fun x hx ↦ ?_
    have hx' : 1 / 2 ≤ x := mem_Ici.1 hx
    positivity
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : x ≠ 0 := by linarith [mem_Ioi.1 hx]
    exact (hasDerivAt_exp_neg_inv_div_sq hx0).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' := mem_Ioi.1 hx
    rw [(hasDerivAt_exp_neg_inv_div_sq (by linarith)).deriv]
    have hnum : 1 - 2 * x ≤ 0 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum (by positivity))
      (Real.exp_nonneg _)

private lemma exp_neg_inv_div_sq_monotoneOn :
    MonotoneOn (fun t ↦ Real.exp (-1 / t) / t ^ 2) (Set.Ioc 0 (1 / 2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 2)) ?_ ?_ ?_
  · exact (continuousOn_exp_neg_inv fun x hx ↦ (mem_Ioc.1 hx).1.ne').div
      (continuous_pow 2).continuousOn fun x hx ↦ pow_ne_zero 2 (mem_Ioc.1 hx).1.ne'
  · intro x hx
    rw [interior_Ioc] at hx
    have hx0 : x ≠ 0 := (mem_Ioo.1 hx).1.ne'
    exact (hasDerivAt_exp_neg_inv_div_sq hx0).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hx' := mem_Ioo.1 hx
    rw [(hasDerivAt_exp_neg_inv_div_sq hx'.1.ne').deriv]
    have hnum : 0 ≤ 1 - 2 * x := by linarith [hx'.2]
    positivity

/-- Convexity of $p_2(t) = q(1/t)$ on $(0, \infty)$ (`main.tex:548`). -/
theorem convexOn_auxP2 : ConvexOn ℝ (Set.Ioi 0) auxP2 := by
  have h1 : ConvexOn ℝ (Set.Ioc 0 (1 / 2)) auxP2 := by
    refine (convexOn_const 0 (convex_Ioc 0 (1 / 2))).congr fun x hx ↦ ?_
    have hx' := mem_Ioc.1 hx
    rw [auxP2_eq_of_pos hx'.1, ite_eq_left_iff.mpr (fun h ↦ absurd hx'.2 h)]
  have h2 : ConvexOn ℝ (Set.Ici (1 / 2)) auxP2 := by
    have haff : ConvexOn ℝ (Set.Ici (1 / 2))
        (fun t ↦ Real.exp (-1 / 2) * (t - 1 / 2) + Real.exp (-2)) := by
      have : (fun t ↦ Real.exp (-1 / 2) * (t - 1 / 2) + Real.exp (-2)) =
          (fun t ↦ Real.exp (-1 / 2) * t + (Real.exp (-2) - Real.exp (-1 / 2) * (1 / 2))) := by
        ext t; ring
      rw [this]
      exact ((convexOn_id (convex_Ici (1 / 2))).smul (Real.exp_nonneg _)).add
        (convexOn_const _ (convex_Ici (1 / 2)))
    refine (haff.add convexOn_neg_exp_neg_inv_Ici).congr fun x hx ↦ ?_
    have hx' := mem_Ici.1 hx
    rw [auxP2_eq_of_pos (by linarith)]
    split_ifs with hle
    · have hx_eq : x = 1 / 2 := le_antisymm hle hx'
      subst hx_eq; norm_num
    · dsimp; ring
  refine convexOn_Ioi_of_split (c := 1 / 2) (s := 0) h1 h2 fun z hz ↦ ?_
  have hz' := mem_Ioi.1 hz
  have hhalf : auxP2 (1 / 2) = 0 := by rw [auxP2_eq_of_pos (by norm_num)]; norm_num
  rw [hhalf, zero_mul, add_zero]
  rcases le_or_gt z (1 / 2) with hzc | hcz
  · rw [auxP2_eq_of_pos hz', ite_eq_left_iff.mpr (fun h ↦ absurd hzc h)]
  · let φ : ℝ → ℝ := fun t ↦ Real.exp (-1 / 2) * (t - 1 / 2) + Real.exp (-2) - Real.exp (-1 / t)
    have hφ_half : φ (1 / 2) = 0 := by dsimp [φ]; norm_num
    have hφ_z : φ z = auxP2 z := by
      rw [auxP2_eq_of_pos hz', ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 hcz))]
    have hderiv (x : ℝ) (hx : x ∈ Set.Icc (1 / 2) z) :
        HasDerivAt φ (Real.exp (-1 / 2) - Real.exp (-1 / x) / x ^ 2) x := by
      have hx0 : x ≠ 0 := by linarith [(mem_Icc.1 hx).1]
      have ha : HasDerivAt (fun t ↦ Real.exp (-1 / 2) * (t - 1 / 2) + Real.exp (-2))
          (Real.exp (-1 / 2)) x := by
        simpa using ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul
          (Real.exp (-1 / 2)) |>.add_const (Real.exp (-2))
      exact ha.sub (hasDerivAt_exp_neg_inv hx0)
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope φ hcz
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
    have hξ' := mem_Ioo.1 hξ
    rw [(hderiv ξ (Ioo_subset_Icc_self hξ)).deriv, hφ_half, sub_zero,
      eq_div_iff (sub_ne_zero.2 hcz.ne')] at hslope
    have hanti : Real.exp (-1 / ξ) / ξ ^ 2 ≤ Real.exp (-1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2 :=
      exp_neg_inv_div_sq_antitoneOn le_rfl (le_of_lt hξ'.1) (le_of_lt hξ'.1)
    have hval_half : Real.exp (-1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2 = 4 * Real.exp (-2) := by
      norm_num; ring
    rw [hval_half] at hanti
    rw [← hφ_z, ← hslope]
    exact mul_nonneg (by linarith [exp_neg_two_mul_four_lt]) (sub_nonneg.2 (le_of_lt hcz))

/-- Convexity of $p_1 + p_2$ on $(0, \infty)$ (`main.tex:548`). -/
theorem convexOn_auxP1_add_auxP2 :
    ConvexOn ℝ (Set.Ioi 0) (fun t ↦ auxP1 t + auxP2 t) := by
  have h1 : ConvexOn ℝ (Set.Ioc 0 (1 / 2)) (fun t ↦ auxP1 t + auxP2 t) := by
    refine convexOn_exp_neg_inv_Ioc.congr fun x hx ↦ ?_
    have hx' := mem_Ioc.1 hx
    rw [auxP1_add_auxP2_eq_of_pos hx'.1, ite_eq_left_iff.mpr (fun h ↦ absurd hx'.2 h)]
  have h2 : ConvexOn ℝ (Set.Ici (1 / 2)) (fun t ↦ auxP1 t + auxP2 t) := by
    have haff : ConvexOn ℝ (Set.Ici (1 / 2))
        (fun t ↦ Real.exp (-1 / 2) * (t - 1 / 2) + Real.exp (-2)) := by
      have : (fun t ↦ Real.exp (-1 / 2) * (t - 1 / 2) + Real.exp (-2)) =
          (fun t ↦ Real.exp (-1 / 2) * t + (Real.exp (-2) - Real.exp (-1 / 2) * (1 / 2))) := by
        ext t; ring
      rw [this]
      exact ((convexOn_id (convex_Ici (1 / 2))).smul (Real.exp_nonneg _)).add
        (convexOn_const _ (convex_Ici (1 / 2)))
    refine haff.congr fun x hx ↦ ?_
    have hx' := mem_Ici.1 hx
    rw [auxP1_add_auxP2_eq_of_pos (by linarith)]
    split_ifs with hle
    · have hx_eq : x = 1 / 2 := le_antisymm hle hx'
      subst hx_eq; norm_num
    · rfl
  refine convexOn_Ioi_of_split (c := 1 / 2) (s := 4 * Real.exp (-2)) h1 h2 fun z hz ↦ ?_
  have hz' := mem_Ioi.1 hz
  have hhalf : auxP1 (1 / 2) + auxP2 (1 / 2) = Real.exp (-2) := by
    rw [auxP1_add_auxP2_eq_of_pos (by norm_num)]; norm_num
  rw [hhalf]
  rcases le_or_gt (1 / 2) z with hcz | hzc
  · rw [auxP1_add_auxP2_eq_of_pos hz']
    split_ifs with hle
    · have hz_eq : z = 1 / 2 := le_antisymm hle hcz
      subst hz_eq; norm_num
    · nlinarith [exp_neg_two_mul_four_lt, sub_nonneg.2 hcz]
  · rw [auxP1_add_auxP2_eq_of_pos hz', ite_eq_left_iff.mpr (fun h ↦ absurd (le_of_lt hzc) h)]
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun t ↦ Real.exp (-1 / t)) hzc
      (fun x hx ↦ (hasDerivAt_exp_neg_inv
        (by linarith [(mem_Icc.1 hx).1, hz'])).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_exp_neg_inv
        (by linarith [(mem_Ioo.1 hx).1, hz'])).differentiableAt.differentiableWithinAt)
    have hξ' := mem_Ioo.1 hξ
    have hξ0 : ξ ≠ 0 := by linarith [hξ'.1, hz']
    rw [(hasDerivAt_exp_neg_inv hξ0).deriv, eq_div_iff (sub_ne_zero.2 hzc.ne')] at hslope
    have hmono : Real.exp (-1 / ξ) / ξ ^ 2 ≤ Real.exp (-1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2 :=
      exp_neg_inv_div_sq_monotoneOn
        ⟨by linarith [hξ'.1, hz'], le_of_lt hξ'.2⟩ ⟨by norm_num, le_rfl⟩ (le_of_lt hξ'.2)
    have hval_half : Real.exp (-1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2 = 4 * Real.exp (-2) := by
      norm_num; ring
    rw [hval_half] at hmono
    have hhalf_eq : Real.exp (-1 / (1 / 2 : ℝ)) = Real.exp (-2) := by norm_num
    rw [hhalf_eq] at hslope
    nlinarith [sub_pos.2 hzc]

/-- Nonnegativity and upper bound $p_1(t) \in [0, 1]$ on $(0, \infty)$. -/
theorem auxP1_nonneg_le_one {t : ℝ} (ht : 0 < t) : 0 ≤ auxP1 t ∧ auxP1 t ≤ 1 := by
  refine ⟨Real.exp_nonneg _, ?_⟩
  rw [auxP1_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt ht)

/-- Nonnegativity and affine upper bound on $p_2(t)$ for $t > 0$. -/
theorem auxP2_nonneg_le_linear {t : ℝ} (ht : 0 < t) :
    0 ≤ auxP2 t ∧ auxP2 t ≤ Real.exp (-1 / 2) * t + Real.exp (-2) := by
  refine ⟨?_, ?_⟩
  · rcases le_or_gt t (1 / 2) with hle | hgt
    · rw [auxP2_eq_of_pos ht, ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
    · let φ : ℝ → ℝ := fun x ↦ Real.exp (-1 / 2) * (x - 1 / 2) + Real.exp (-2) - Real.exp (-1 / x)
      have hφ_half : φ (1 / 2) = 0 := by dsimp [φ]; norm_num
      have hφ_t : φ t = auxP2 t := by
        rw [auxP2_eq_of_pos ht, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 hgt))]
      have hderiv (x : ℝ) (hx : x ∈ Set.Icc (1 / 2) t) :
          HasDerivAt φ (Real.exp (-1 / 2) - Real.exp (-1 / x) / x ^ 2) x := by
        have hx0 : x ≠ 0 := by linarith [(mem_Icc.1 hx).1]
        have ha : HasDerivAt (fun y ↦ Real.exp (-1 / 2) * (y - 1 / 2) + Real.exp (-2))
            (Real.exp (-1 / 2)) x := by
          simpa using ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul
            (Real.exp (-1 / 2)) |>.add_const (Real.exp (-2))
        exact ha.sub (hasDerivAt_exp_neg_inv hx0)
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope φ hgt
        (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hderiv x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
      have hξ' := mem_Ioo.1 hξ
      rw [(hderiv ξ (Ioo_subset_Icc_self hξ)).deriv, hφ_half, sub_zero,
        eq_div_iff (sub_ne_zero.2 hgt.ne')] at hslope
      have hanti : Real.exp (-1 / ξ) / ξ ^ 2 ≤ Real.exp (-1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2 :=
        exp_neg_inv_div_sq_antitoneOn le_rfl (le_of_lt hξ'.1) (le_of_lt hξ'.1)
      have hval_half : Real.exp (-1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2 = 4 * Real.exp (-2) := by
        norm_num; ring
      rw [hval_half] at hanti
      rw [← hφ_t, ← hslope]
      exact mul_nonneg (by linarith [exp_neg_two_mul_four_lt]) (sub_nonneg.2 (le_of_lt hgt))
  · rw [auxP2_eq_of_pos ht]
    split_ifs
    · positivity
    · have : 0 ≤ Real.exp (-1 / 2) * (1 / 2) + Real.exp (-1 / t) := by positivity
      linarith

private lemma continuousOn_auxP1_Ioi : ContinuousOn auxP1 (Set.Ioi 0) := by
  rw [auxP1_def]
  exact continuousOn_exp_neg_inv fun _ hx ↦ (mem_Ioi.1 hx).ne'

private lemma continuousOn_auxP2_Ioi : ContinuousOn auxP2 (Set.Ioi 0) := by
  intro t ht
  have ht' : 0 < t := mem_Ioi.1 ht
  rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
  · have hmem : Set.Ioo 0 (1 / 2) ∈ 𝓝[Set.Ioi 0] t :=
      nhdsWithin_le_nhds (Ioo_mem_nhds ht' hlt)
    refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_
      (by rw [auxP2_eq_of_pos ht', ite_eq_left_iff.mpr (fun h ↦ absurd (le_of_lt hlt) h)])
    filter_upwards [hmem] with x hx
    rw [auxP2_eq_of_pos hx.1, ite_eq_left_iff.mpr (fun h ↦ absurd (le_of_lt hx.2) h)]
  · let φ : ℝ → ℝ := fun x ↦ Real.exp (-1 / 2) * (x - 1 / 2) + Real.exp (-2) - Real.exp (-1 / x)
    have hφ_cont : ContinuousWithinAt φ (Set.Ioi 0) (1 / 2) := by
      have ha : ContinuousWithinAt
          (fun x ↦ Real.exp (-1 / 2) * (x - 1 / 2) + Real.exp (-2)) (Set.Ioi 0) (1 / 2) :=
        ((continuous_const.mul (continuous_id.sub continuous_const)).add
          continuous_const).continuousWithinAt
      have hb : ContinuousWithinAt (fun x ↦ Real.exp (-1 / x)) (Set.Ioi 0) (1 / 2) :=
        continuousOn_exp_neg_inv (fun _ hx ↦ (mem_Ioi.1 hx).ne') (1 / 2) ht
      exact ha.sub hb
    have hφ_half : φ (1 / 2) = 0 := by dsimp [φ]; norm_num
    rw [Metric.continuousWithinAt_iff] at hφ_cont ⊢
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hφ_cont ε hε
    refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
    have hx' : 0 < x := mem_Ioi.1 hx
    have hhalf0 : auxP2 (1 / 2) = 0 := by rw [auxP2_eq_of_pos (by norm_num)]; norm_num
    rw [hhalf0]
    rcases le_or_gt x (1 / 2) with hle | hgt
    · rw [auxP2_eq_of_pos hx', ite_eq_left_iff.mpr (fun h ↦ absurd hle h), dist_self]
      exact hε
    · have hφx : auxP2 x = φ x := by
        rw [auxP2_eq_of_pos hx', ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 hgt))]
      rw [hφx, ← hφ_half]
      exact hball hx hdist
  · have hmem : Set.Ioi (1 / 2) ∈ 𝓝[Set.Ioi 0] t :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hgt)
    let φ : ℝ → ℝ := fun x ↦ Real.exp (-1 / 2) * (x - 1 / 2) + Real.exp (-2) - Real.exp (-1 / x)
    have hφ_cont : ContinuousWithinAt φ (Set.Ioi 0) t := by
      have ha : ContinuousWithinAt
          (fun x ↦ Real.exp (-1 / 2) * (x - 1 / 2) + Real.exp (-2)) (Set.Ioi 0) t :=
        ((continuous_const.mul (continuous_id.sub continuous_const)).add
          continuous_const).continuousWithinAt
      have hb : ContinuousWithinAt (fun x ↦ Real.exp (-1 / x)) (Set.Ioi 0) t :=
        continuousOn_exp_neg_inv (fun _ hx ↦ (mem_Ioi.1 hx).ne') t ht
      exact ha.sub hb
    refine hφ_cont.congr_of_eventuallyEq ?_
      (by rw [auxP2_eq_of_pos ht', ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 hgt))])
    filter_upwards [hmem] with x hx
    have hx' : 1 / 2 < x := mem_Ioi.1 hx
    rw [auxP2_eq_of_pos (by linarith), ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.2 hx'))]

private lemma continuousOn_auxP1_add_auxP2_Ioi :
    ContinuousOn (fun t ↦ auxP1 t + auxP2 t) (Set.Ioi 0) :=
  continuousOn_auxP1_Ioi.add continuousOn_auxP2_Ioi

/-- Integrability of $\varphi(W)$ under a linear bound $|\varphi(t)| \le C_0 + C_1 t$ on
$(0, \infty)$. -/
theorem integrable_of_Ioi_linear_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : ℝ → ℝ} {C₀ C₁ : ℝ}
    (hφ_cont : ContinuousOn φ (Set.Ioi 0))
    (hφ_bound : ∀ t > 0, |φ t| ≤ C₀ + C₁ * t)
    {W : Ω → ℝ} (hW_int : Integrable W P) (hW_pos : ∀ᵐ ω ∂P, 0 < W ω) :
    Integrable (fun ω ↦ φ (W ω)) P := by
  let W' : Ω → ℝ := hW_int.aemeasurable.mk W
  have hWW' : W =ᵐ[P] W' := hW_int.aemeasurable.ae_eq_mk
  have hW'_meas : Measurable W' := hW_int.aemeasurable.measurable_mk
  have hW'_pos : ∀ᵐ ω ∂P, 0 < W' ω := by
    filter_upwards [hW_pos, hWW'] with ω hpos heq
    rwa [← heq]
  let W_pos : Ω → ℝ := fun ω ↦ if 0 < W' ω then W' ω else 1
  have hW_pos_meas : Measurable W_pos :=
    Measurable.ite (measurableSet_lt measurable_const hW'_meas) hW'_meas measurable_const
  let φ_ext : ℝ → ℝ := fun t ↦ if 0 < t then φ t else 0
  have hφ_ext_meas : Measurable φ_ext := by
    have hmeas_piece : Measurable ((Set.Ioi (0 : ℝ)).piecewise φ (fun _ ↦ 0)) :=
      hφ_cont.measurable_piecewise continuousOn_const measurableSet_Ioi
    have hfun : φ_ext = (Set.Ioi (0 : ℝ)).piecewise φ (fun _ ↦ 0) := by
      ext t
      by_cases ht : t ∈ Set.Ioi (0 : ℝ)
      · rw [Set.piecewise_eq_of_mem _ _ _ ht]
        dsimp [φ_ext]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (mem_Ioi.1 ht) h)]
      · rw [Set.piecewise_eq_of_notMem _ _ _ ht]
        dsimp [φ_ext]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (mem_Ioi.2 h) ht)]
    rwa [hfun]
  have hae_eq : (fun ω ↦ φ_ext (W_pos ω)) =ᵐ[P] (fun ω ↦ φ (W ω)) := by
    filter_upwards [hW'_pos, hWW'] with ω hpos heq
    dsimp [W_pos, φ_ext]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), heq]
  have haes : AEStronglyMeasurable (fun ω ↦ φ (W ω)) P :=
    (hφ_ext_meas.comp hW_pos_meas).aestronglyMeasurable.congr hae_eq
  refine ((integrable_const C₀).add (hW_int.const_mul C₁)).mono' haes ?_
  filter_upwards [hW_pos] with ω hω
  simpa [Real.norm_eq_abs] using hφ_bound (W ω) hω

private lemma map_integral_le_of_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : ℝ → ℝ} {C₀ C₁ : ℝ}
    (hφ_conv : ConvexOn ℝ (Set.Ioi 0) φ) (hφ_cont : ContinuousOn φ (Set.Ioi 0))
    (hφ_bound : ∀ t > 0, |φ t| ≤ C₀ + C₁ * t)
    {W : Ω → ℝ} (hW_int : Integrable W P) (hW_pos : ∀ᵐ ω ∂P, 0 < W ω) :
    φ (∫ ω, W ω ∂P) ≤ ∫ ω, φ (W ω) ∂P := by
  have hW_nonneg : ∀ᵐ ω ∂P, 0 ≤ W ω := hW_pos.mono fun _ h ↦ le_of_lt h
  have hmean_pos : 0 < ∫ ω, W ω ∂P := by
    rw [integral_pos_iff_support_of_nonneg_ae hW_nonneg hW_int]
    by_contra hle
    have h0 : P (Function.support W) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hsub : {ω | 0 < W ω} ⊆ Function.support W := fun ω hω ↦ ne_of_gt hω
    have hpos0 : P {ω | 0 < W ω} = 0 := measure_mono_null hsub h0
    have hcompl0 : P ({ω | 0 < W ω}ᶜ) = 0 := ae_iff.mp hW_pos
    have huniv : P Set.univ ≤ P {ω | 0 < W ω} + P ({ω | 0 < W ω}ᶜ) := by
      simpa only [union_compl_self] using measure_union_le {ω | 0 < W ω} ({ω | 0 < W ω}ᶜ)
    rw [measure_univ, hpos0, hcompl0, add_zero] at huniv
    exact not_lt_of_ge huniv zero_lt_one
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε_le_one (n : ℕ) : ε n ≤ 1 := by
    dsimp [ε]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hψ_cont_Ioi (n : ℕ) : ContinuousOn (fun t ↦ φ (t + ε n)) (Set.Ioi 0) :=
    hφ_cont.comp (continuous_id.add continuous_const).continuousOn
      fun x hx ↦ mem_Ioi.2 (add_pos (mem_Ioi.1 hx) (hε_pos n))
  have hψ_bound_Ioi (n : ℕ) (t : ℝ) (ht : 0 < t) :
      |φ (t + ε n)| ≤ (C₀ + C₁ * ε n) + C₁ * t := by
    have hb := hφ_bound (t + ε n) (add_pos ht (hε_pos n))
    linarith
  have hstep (n : ℕ) : φ ((∫ ω, W ω ∂P) + ε n) ≤ ∫ ω, φ (W ω + ε n) ∂P := by
    let ψ : ℝ → ℝ := fun t ↦ φ (t + ε n)
    have hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ := by
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
      dsimp [ψ]
      have hx' : x + ε n ∈ Set.Ioi 0 :=
        mem_Ioi.2 (add_pos_of_nonneg_of_pos (mem_Ici.1 hx) (hε_pos n))
      have hy' : y + ε n ∈ Set.Ioi 0 :=
        mem_Ioi.2 (add_pos_of_nonneg_of_pos (mem_Ici.1 hy) (hε_pos n))
      have heq : a * x + b * y + ε n = a * (x + ε n) + b * (y + ε n) := by
        linear_combination -ε n * hab
      change φ (a * x + b * y + ε n) ≤ a * φ (x + ε n) + b * φ (y + ε n)
      rw [heq]
      simpa only [smul_eq_mul] using hφ_conv.2 hx' hy' ha hb hab
    have hψ_cont : ContinuousOn ψ (Set.Ici 0) :=
      hφ_cont.comp (continuous_id.add continuous_const).continuousOn
        fun x hx ↦ mem_Ioi.2 (add_pos_of_nonneg_of_pos (mem_Ici.1 hx) (hε_pos n))
    have hψ_int : Integrable (fun ω ↦ ψ (W ω)) P :=
      integrable_of_Ioi_linear_bound (hψ_cont_Ioi n) (hψ_bound_Ioi n) hW_int hW_pos
    have hj := hψ_conv.map_integral_le hψ_cont isClosed_Ici hW_nonneg hW_int hψ_int
    simpa [ψ] using hj
  have hlim_lhs : Tendsto (fun n ↦ φ ((∫ ω, W ω ∂P) + ε n)) atTop (𝓝 (φ (∫ ω, W ω ∂P))) := by
    refine (hφ_cont.continuousAt (Ioi_mem_nhds hmean_pos)).tendsto.comp ?_
    have h0 : Tendsto (fun n : ℕ ↦ (∫ ω, W ω ∂P) + ε n) atTop (𝓝 ((∫ ω, W ω ∂P) + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero] using h0
  have hC₁_nonneg : 0 ≤ max C₁ 0 := le_max_right _ _
  have hlim_rhs : Tendsto (fun n ↦ ∫ ω, φ (W ω + ε n) ∂P) atTop (𝓝 (∫ ω, φ (W ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ |C₀| + max C₁ 0 * (|W ω| + 1)) ?_ ?_ ?_ ?_
    · intro n
      exact (integrable_of_Ioi_linear_bound (hψ_cont_Ioi n) (hψ_bound_Ioi n)
        hW_int hW_pos).aestronglyMeasurable
    · exact (integrable_const |C₀|).add
        ((hW_int.abs.add (integrable_const 1)).const_mul (max C₁ 0))
    · intro n
      filter_upwards [hW_pos] with ω hω
      rw [Real.norm_eq_abs]
      have hpos : 0 < W ω + ε n := add_pos hω (hε_pos n)
      have hb := hφ_bound (W ω + ε n) hpos
      have hm : C₁ * (W ω + ε n) ≤ max C₁ 0 * (W ω + ε n) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hpos)
      have hw : W ω + ε n ≤ |W ω| + 1 := add_le_add (le_abs_self _) (hε_le_one n)
      have hm2 : max C₁ 0 * (W ω + ε n) ≤ max C₁ 0 * (|W ω| + 1) :=
        mul_le_mul_of_nonneg_left hw hC₁_nonneg
      linarith [le_abs_self C₀]
    · filter_upwards [hW_pos] with ω hω
      refine (hφ_cont.continuousAt (Ioi_mem_nhds hω)).tendsto.comp ?_
      have h0 : Tendsto (fun n : ℕ ↦ W ω + ε n) atTop (𝓝 (W ω + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using h0
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hstep)

private lemma integral_map_condExp_le_of_Ioi {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    {φ : ℝ → ℝ} {C₀ C₁ : ℝ}
    (hφ_conv : ConvexOn ℝ (Set.Ioi 0) φ) (hφ_cont : ContinuousOn φ (Set.Ioi 0))
    (hφ_bound : ∀ t > 0, |φ t| ≤ C₀ + C₁ * t)
    {V : Ω → ℝ} (hV_int : Integrable V P) (hV_pos : ∀ᵐ ω ∂P, 0 < V ω)
    (hcond_pos : ∀ᵐ ω ∂P, 0 < P[V | m] ω) :
    ∫ ω, φ (P[V | m] ω) ∂P ≤ ∫ ω, φ (V ω) ∂P := by
  have hV_nonneg : ∀ᵐ ω ∂P, 0 ≤ V ω := hV_pos.mono fun _ h ↦ le_of_lt h
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε_le_one (n : ℕ) : ε n ≤ 1 := by
    dsimp [ε]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hψ_cont_Ioi (n : ℕ) : ContinuousOn (fun t ↦ φ (t + ε n)) (Set.Ioi 0) :=
    hφ_cont.comp (continuous_id.add continuous_const).continuousOn
      fun x hx ↦ mem_Ioi.2 (add_pos (mem_Ioi.1 hx) (hε_pos n))
  have hψ_bound_Ioi (n : ℕ) (t : ℝ) (ht : 0 < t) :
      |φ (t + ε n)| ≤ (C₀ + C₁ * ε n) + C₁ * t := by
    have hb := hφ_bound (t + ε n) (add_pos ht (hε_pos n))
    linarith
  have hstep (n : ℕ) : ∫ ω, φ (P[V | m] ω + ε n) ∂P ≤ ∫ ω, φ (V ω + ε n) ∂P := by
    let ψ : ℝ → ℝ := fun t ↦ φ (t + ε n)
    have hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ := by
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
      dsimp [ψ]
      have hx' : x + ε n ∈ Set.Ioi 0 :=
        mem_Ioi.2 (add_pos_of_nonneg_of_pos (mem_Ici.1 hx) (hε_pos n))
      have hy' : y + ε n ∈ Set.Ioi 0 :=
        mem_Ioi.2 (add_pos_of_nonneg_of_pos (mem_Ici.1 hy) (hε_pos n))
      have heq : a * x + b * y + ε n = a * (x + ε n) + b * (y + ε n) := by
        linear_combination -ε n * hab
      change φ (a * x + b * y + ε n) ≤ a * φ (x + ε n) + b * φ (y + ε n)
      rw [heq]
      simpa only [smul_eq_mul] using hφ_conv.2 hx' hy' ha hb hab
    have hψ_cont : ContinuousOn ψ (Set.Ici 0) :=
      hφ_cont.comp (continuous_id.add continuous_const).continuousOn
        fun x hx ↦ mem_Ioi.2 (add_pos_of_nonneg_of_pos (mem_Ici.1 hx) (hε_pos n))
    have hψV_int : Integrable (fun ω ↦ ψ (V ω)) P :=
      integrable_of_Ioi_linear_bound (hψ_cont_Ioi n) (hψ_bound_Ioi n) hV_int hV_pos
    have hψcV_int : Integrable (fun ω ↦ ψ (P[V | m] ω)) P :=
      integrable_of_Ioi_linear_bound (hψ_cont_Ioi n) (hψ_bound_Ioi n) integrable_condExp hcond_pos
    have hae := hψ_conv.map_condExp_le hm hψ_cont.lowerSemicontinuousOn hV_nonneg
      isClosed_Ici hV_int hψV_int
    calc ∫ ω, φ (P[V | m] ω + ε n) ∂P
        ≤ ∫ ω, P[fun ω' ↦ ψ (V ω') | m] ω ∂P := integral_mono_ae hψcV_int integrable_condExp hae
      _ = ∫ ω, φ (V ω + ε n) ∂P := integral_condExp hm
  have hC₁_nonneg : 0 ≤ max C₁ 0 := le_max_right _ _
  have hlim_lhs : Tendsto (fun n ↦ ∫ ω, φ (P[V | m] ω + ε n) ∂P) atTop
      (𝓝 (∫ ω, φ (P[V | m] ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ |C₀| + max C₁ 0 * (|P[V | m] ω| + 1)) ?_ ?_ ?_ ?_
    · intro n
      exact (integrable_of_Ioi_linear_bound (hψ_cont_Ioi n) (hψ_bound_Ioi n)
        integrable_condExp hcond_pos).aestronglyMeasurable
    · exact (integrable_const |C₀|).add
        ((integrable_condExp.abs.add (integrable_const 1)).const_mul (max C₁ 0))
    · intro n
      filter_upwards [hcond_pos] with ω hω
      rw [Real.norm_eq_abs]
      have hpos : 0 < P[V | m] ω + ε n := add_pos hω (hε_pos n)
      have hb := hφ_bound (P[V | m] ω + ε n) hpos
      have hm1 : C₁ * (P[V | m] ω + ε n) ≤ max C₁ 0 * (P[V | m] ω + ε n) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hpos)
      have hw : P[V | m] ω + ε n ≤ |P[V | m] ω| + 1 := add_le_add (le_abs_self _) (hε_le_one n)
      have hm2 : max C₁ 0 * (P[V | m] ω + ε n) ≤ max C₁ 0 * (|P[V | m] ω| + 1) :=
        mul_le_mul_of_nonneg_left hw hC₁_nonneg
      linarith [le_abs_self C₀]
    · filter_upwards [hcond_pos] with ω hω
      refine (hφ_cont.continuousAt (Ioi_mem_nhds hω)).tendsto.comp ?_
      have h0 : Tendsto (fun n : ℕ ↦ P[V | m] ω + ε n) atTop (𝓝 (P[V | m] ω + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using h0
  have hlim_rhs : Tendsto (fun n ↦ ∫ ω, φ (V ω + ε n) ∂P) atTop (𝓝 (∫ ω, φ (V ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ |C₀| + max C₁ 0 * (|V ω| + 1)) ?_ ?_ ?_ ?_
    · intro n
      exact (integrable_of_Ioi_linear_bound (hψ_cont_Ioi n) (hψ_bound_Ioi n)
        hV_int hV_pos).aestronglyMeasurable
    · exact (integrable_const |C₀|).add
        ((hV_int.abs.add (integrable_const 1)).const_mul (max C₁ 0))
    · intro n
      filter_upwards [hV_pos] with ω hω
      rw [Real.norm_eq_abs]
      have hpos : 0 < V ω + ε n := add_pos hω (hε_pos n)
      have hb := hφ_bound (V ω + ε n) hpos
      have hm1 : C₁ * (V ω + ε n) ≤ max C₁ 0 * (V ω + ε n) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hpos)
      have hw : V ω + ε n ≤ |V ω| + 1 := add_le_add (le_abs_self _) (hε_le_one n)
      have hm2 : max C₁ 0 * (V ω + ε n) ≤ max C₁ 0 * (|V ω| + 1) :=
        mul_le_mul_of_nonneg_left hw hC₁_nonneg
      linarith [le_abs_self C₀]
    · filter_upwards [hV_pos] with ω hω
      refine (hφ_cont.continuousAt (Ioi_mem_nhds hω)).tendsto.comp ?_
      have h0 : Tendsto (fun n : ℕ ↦ V ω + ε n) atTop (𝓝 (V ω + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [add_zero] using h0
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hstep)

private lemma monotoneOn_auxP2_Ioi : MonotoneOn auxP2 (Set.Ioi 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · rcases le_or_gt y (1 / 2) with hy_le | hy_gt
    · rw [auxP2_eq_of_pos (mem_Ioi.1 hx), ite_eq_left_iff.mpr (fun h ↦ absurd (hxy.trans hy_le) h),
        auxP2_eq_of_pos (mem_Ioi.1 hy), ite_eq_left_iff.mpr (fun h ↦ absurd hy_le h)]
    · rcases le_or_gt x (1 / 2) with hx_le | hx_gt
      · rw [auxP2_eq_of_pos (mem_Ioi.1 hx), ite_eq_left_iff.mpr (fun h ↦ absurd hx_le h)]
        exact (auxP2_nonneg_le_linear (mem_Ioi.1 hy)).1
      · let lam : ℝ := (x - 1 / 2) / (y - 1 / 2)
        have hy_sub : 0 < y - 1 / 2 := sub_pos.2 hy_gt
        have hx_sub : 0 < x - 1 / 2 := sub_pos.2 hx_gt
        have hlam0 : 0 ≤ lam := div_nonneg hx_sub.le hy_sub.le
        have hlam1 : lam ≤ 1 := (div_le_one hy_sub).2 (sub_le_sub_right hxy _)
        have hx_eq : x = (1 - lam) * (1 / 2) + lam * y := by
          have h1 : 1 - lam = (y - x) / (y - 1 / 2) := by
            dsimp [lam]
            rw [one_sub_div hy_sub.ne']
            ring
          symm
          calc (1 - lam) * (1 / 2) + lam * y
              = ((y - x) / (y - 1 / 2)) * (1 / 2) + ((x - 1 / 2) / (y - 1 / 2)) * y := by
                rw [h1]
            _ = ((y - x) * (1 / 2) + (x - 1 / 2) * y) / (y - 1 / 2) := by ring
            _ = (x * (y - 1 / 2)) / (y - 1 / 2) := by ring
            _ = x := mul_div_cancel_right₀ x hy_sub.ne'
        have hconv := convexOn_auxP2.2 (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi 0) hy
          (sub_nonneg.2 hlam1) hlam0 (sub_add_cancel 1 lam)
        simp only [smul_eq_mul] at hconv
        have hhalf : auxP2 (1 / 2) = 0 := by rw [auxP2_eq_of_pos (by norm_num)]; norm_num
        rw [← hx_eq, hhalf, mul_zero, zero_add] at hconv
        have hy0 := (auxP2_nonneg_le_linear (mem_Ioi.1 hy)).1
        exact hconv.trans (mul_le_of_le_one_left hy0 hlam1)

private lemma antitoneOn_auxQ_Ioi : AntitoneOn auxQ (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha_pos : 0 < a := mem_Ioi.1 ha
  have hb_pos : 0 < b := mem_Ioi.1 hb
  have hinv_le : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha_pos hab
  have hmono := monotoneOn_auxP2_Ioi (mem_Ioi.2 (one_div_pos.2 hb_pos))
    (mem_Ioi.2 (one_div_pos.2 ha_pos)) hinv_le
  simpa only [auxP2_apply, one_div_one_div] using hmono

private lemma one_div_integral_le_integral_one_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → ℝ}
    (hV_int : Integrable V P) (hV_pos : ∀ᵐ ω ∂P, 0 < V ω)
    (hinv_int : Integrable (fun ω ↦ 1 / V ω) P) :
    1 / (∫ ω, V ω ∂P) ≤ ∫ ω, 1 / V ω ∂P := by
  have hV_nonneg : ∀ᵐ ω ∂P, 0 ≤ V ω := hV_pos.mono fun _ h ↦ le_of_lt h
  have hmean_pos : 0 < ∫ ω, V ω ∂P := by
    rw [integral_pos_iff_support_of_nonneg_ae hV_nonneg hV_int]
    by_contra hle
    have h0 : P (Function.support V) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hsub : {ω | 0 < V ω} ⊆ Function.support V := fun ω hω ↦ ne_of_gt hω
    have hpos0 : P {ω | 0 < V ω} = 0 := measure_mono_null hsub h0
    have hcompl0 : P ({ω | 0 < V ω}ᶜ) = 0 := ae_iff.mp hV_pos
    have huniv : P Set.univ ≤ P {ω | 0 < V ω} + P ({ω | 0 < V ω}ᶜ) := by
      simpa only [union_compl_self] using measure_union_le {ω | 0 < V ω} ({ω | 0 < V ω}ᶜ)
    rw [measure_univ, hpos0, hcompl0, add_zero] at huniv
    exact not_lt_of_ge huniv zero_lt_one
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hstep (n : ℕ) : 1 / ((∫ ω, V ω ∂P) + ε n) ≤ ∫ ω, 1 / (V ω + ε n) ∂P := by
    let ψ : ℝ → ℝ := fun t ↦ 1 / (t + ε n)
    have hψ_conv : ConvexOn ℝ (Set.Ici 0) ψ := by
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
      dsimp [ψ]
      have hx' : 0 < x + ε n := add_pos_of_nonneg_of_pos (mem_Ici.1 hx) (hε_pos n)
      have hy' : 0 < y + ε n := add_pos_of_nonneg_of_pos (mem_Ici.1 hy) (hε_pos n)
      have hab' : 0 < a * (x + ε n) + b * (y + ε n) := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy'
        · exact lt_of_lt_of_le (mul_pos ha_pos hx')
            (le_add_of_nonneg_right (mul_nonneg hb hy'.le))
      have heq : a * x + b * y + ε n = a * (x + ε n) + b * (y + ε n) := by
        linear_combination -ε n * hab
      change 1 / (a * x + b * y + ε n) ≤ a * (1 / (x + ε n)) + b * (1 / (y + ε n))
      rw [heq, div_le_iff₀ hab']
      have hdiff : (a * (1 / (x + ε n)) + b * (1 / (y + ε n))) *
            (a * (x + ε n) + b * (y + ε n)) - 1 =
          a * b * ((x + ε n) - (y + ε n)) ^ 2 / ((x + ε n) * (y + ε n)) := by
        have h1 : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
        have hx_ne : x + ε n ≠ 0 := hx'.ne'
        have hy_ne : y + ε n ≠ 0 := hy'.ne'
        calc (a * (1 / (x + ε n)) + b * (1 / (y + ε n))) *
              (a * (x + ε n) + b * (y + ε n)) - 1
            = a ^ 2 + b ^ 2 + a * b * ((x + ε n) / (y + ε n) + (y + ε n) / (x + ε n)) -
                (a + b) ^ 2 := by
              rw [h1]; field_simp [hx_ne, hy_ne]; ring
          _ = a * b * ((x + ε n) - (y + ε n)) ^ 2 / ((x + ε n) * (y + ε n)) := by
              field_simp [hx_ne, hy_ne]; ring
      have hnn : 0 ≤ a * b * ((x + ε n) - (y + ε n)) ^ 2 / ((x + ε n) * (y + ε n)) := by
        positivity
      linarith
    have hψ_cont : ContinuousOn ψ (Set.Ici 0) :=
      continuousOn_const.div (continuousOn_id.add continuousOn_const) fun x hx ↦
        (add_pos_of_nonneg_of_pos (mem_Ici.1 hx) (hε_pos n)).ne'
    have hψ_cont_Ioi : ContinuousOn ψ (Set.Ioi 0) :=
      hψ_cont.mono Ioi_subset_Ici_self
    have hψ_bound (t : ℝ) (ht : 0 < t) : |ψ t| ≤ 1 / ε n + 0 * t := by
      have hpos : 0 < t + ε n := add_pos ht (hε_pos n)
      rw [show ψ t = 1 / (t + ε n) by rfl, abs_of_pos (one_div_pos.2 hpos), zero_mul, add_zero]
      exact one_div_le_one_div_of_le (hε_pos n) (by linarith)
    have hψ_int : Integrable (fun ω ↦ ψ (V ω)) P :=
      integrable_of_Ioi_linear_bound hψ_cont_Ioi hψ_bound hV_int hV_pos
    exact hψ_conv.map_integral_le hψ_cont isClosed_Ici hV_nonneg hV_int hψ_int
  have hlim_lhs : Tendsto (fun n ↦ 1 / ((∫ ω, V ω ∂P) + ε n)) atTop
      (𝓝 (1 / (∫ ω, V ω ∂P))) := by
    have h0 : Tendsto (fun n : ℕ ↦ (∫ ω, V ω ∂P) + ε n) atTop (𝓝 ((∫ ω, V ω ∂P) + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h0
    exact tendsto_const_nhds.div h0 hmean_pos.ne'
  have hlim_rhs : Tendsto (fun n ↦ ∫ ω, 1 / (V ω + ε n) ∂P) atTop (𝓝 (∫ ω, 1 / V ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ 1 / V ω) ?_ hinv_int ?_ ?_
    · intro n
      have hψ_cont : ContinuousOn (fun t ↦ 1 / (t + ε n)) (Set.Ioi 0) :=
        continuousOn_const.div (continuousOn_id.add continuousOn_const) fun x hx ↦
          (add_pos (mem_Ioi.1 hx) (hε_pos n)).ne'
      have hψ_bound (t : ℝ) (ht : 0 < t) : |1 / (t + ε n)| ≤ 1 / ε n + 0 * t := by
        rw [abs_of_pos (one_div_pos.2 (add_pos ht (hε_pos n))), zero_mul, add_zero]
        exact one_div_le_one_div_of_le (hε_pos n) (by linarith)
      exact (integrable_of_Ioi_linear_bound hψ_cont hψ_bound hV_int hV_pos).aestronglyMeasurable
    · intro n
      filter_upwards [hV_pos] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.2 (add_pos hω (hε_pos n)))]
      exact one_div_le_one_div_of_le hω (by linarith [hε_pos n])
    · filter_upwards [hV_pos] with ω hω
      have h0 : Tendsto (fun n : ℕ ↦ V ω + ε n) atTop (𝓝 (V ω + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h0
      exact tendsto_const_nhds.div h0 hω.ne'
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hstep)

/-- Sharp conditional-to-unconditional Jensen gap inequality (`main.tex:550-553`):
$\mathbb{E}[p_1(\mathbb{E}[V \mid \mathcal{F}])] \le \mathbb{E}[p_1(V)] + \varepsilon(p_2(V))$. -/
theorem integral_auxP1_condExp_le_auxP2 {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    {V : Ω → ℝ} (hV_int : Integrable V P) (hV_pos : ∀ᵐ ω ∂P, 0 < V ω)
    (hcond_pos : ∀ᵐ ω ∂P, 0 < P[V | m] ω) :
    ∫ ω, auxP1 (P[V | m] ω) ∂P ≤
      (∫ ω, auxP1 (V ω) ∂P) + jensenGap auxP2 V P := by
  have hP2_bound (t : ℝ) (ht : 0 < t) : |auxP2 t| ≤ Real.exp (-2) + Real.exp (-1 / 2) * t := by
    obtain ⟨h0, h1⟩ := auxP2_nonneg_le_linear ht
    rw [abs_of_nonneg h0]; linarith
  have hP12_bound (t : ℝ) (ht : 0 < t) :
      |auxP1 t + auxP2 t| ≤ (1 + Real.exp (-2)) + Real.exp (-1 / 2) * t := by
    obtain ⟨h10, h11⟩ := auxP1_nonneg_le_one ht
    obtain ⟨h20, h21⟩ := auxP2_nonneg_le_linear ht
    rw [abs_of_nonneg (add_nonneg h10 h20)]; linarith
  have hP1_bound (t : ℝ) (ht : 0 < t) : |auxP1 t| ≤ 1 + 0 * t := by
    obtain ⟨h10, _⟩ := auxP1_nonneg_le_one ht
    rw [abs_of_nonneg h10]; linarith
  have hP1_cV := integrable_of_Ioi_linear_bound continuousOn_auxP1_Ioi hP1_bound
    integrable_condExp hcond_pos
  have hP2_cV := integrable_of_Ioi_linear_bound continuousOn_auxP2_Ioi hP2_bound
    integrable_condExp hcond_pos
  have hP1_V := integrable_of_Ioi_linear_bound continuousOn_auxP1_Ioi hP1_bound
    hV_int hV_pos
  have hP2_V := integrable_of_Ioi_linear_bound continuousOn_auxP2_Ioi hP2_bound
    hV_int hV_pos
  have hcond_jensen := integral_map_condExp_le_of_Ioi hm
    convexOn_auxP1_add_auxP2 continuousOn_auxP1_add_auxP2_Ioi hP12_bound hV_int hV_pos hcond_pos
  have huncond_jensen := map_integral_le_of_Ioi
    convexOn_auxP2 continuousOn_auxP2_Ioi hP2_bound integrable_condExp hcond_pos
  rw [integral_condExp hm] at huncond_jensen
  have hsplit1 : (∫ ω, (auxP1 (P[V | m] ω) + auxP2 (P[V | m] ω)) ∂P) =
      (∫ ω, auxP1 (P[V | m] ω) ∂P) + ∫ ω, auxP2 (P[V | m] ω) ∂P :=
    integral_add hP1_cV hP2_cV
  have hsplit2 : (∫ ω, (auxP1 (V ω) + auxP2 (V ω)) ∂P) =
      (∫ ω, auxP1 (V ω) ∂P) + ∫ ω, auxP2 (V ω) ∂P :=
    integral_add hP1_V hP2_V
  rw [jensenGap_def]
  linarith

/-- Conditional-to-unconditional Jensen gap inequality (`main.tex:550-553`):
$\mathbb{E}[p_1(\mathbb{E}[V \mid \mathcal{F}])] \le \mathbb{E}[p_1(V)] + \varepsilon(q(1/V))$.
When $1/V$ is not integrable ($\mathbb{E}[1/V] = +\infty$), Bochner's `integral_undef = 0`
together with `auxQ 0 = 0` matches the extended-real convention $q(+\infty) = 0$, yielding the
exact extended-real Jensen gap without any spurious negative-value offset. -/
theorem integral_auxP1_condExp_le {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) [SigmaFinite (P.trim hm)]
    {V : Ω → ℝ} (hV_int : Integrable V P) (hV_pos : ∀ᵐ ω ∂P, 0 < V ω)
    (hcond_pos : ∀ᵐ ω ∂P, 0 < P[V | m] ω) :
    ∫ ω, auxP1 (P[V | m] ω) ∂P ≤
      (∫ ω, auxP1 (V ω) ∂P) + jensenGap auxQ (fun ω ↦ 1 / V ω) P := by
  have hmain := integral_auxP1_condExp_le_auxP2 hm hV_int hV_pos hcond_pos
  have hV_nonneg : ∀ᵐ ω ∂P, 0 ≤ V ω := hV_pos.mono fun _ h ↦ le_of_lt h
  have hmean_pos : 0 < ∫ ω, V ω ∂P := by
    rw [integral_pos_iff_support_of_nonneg_ae hV_nonneg hV_int]
    by_contra hle
    have h0 : P (Function.support V) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
    have hsub : {ω | 0 < V ω} ⊆ Function.support V := fun ω hω ↦ ne_of_gt hω
    have hpos0 : P {ω | 0 < V ω} = 0 := measure_mono_null hsub h0
    have hcompl0 : P ({ω | 0 < V ω}ᶜ) = 0 := ae_iff.mp hV_pos
    have huniv : P Set.univ ≤ P {ω | 0 < V ω} + P ({ω | 0 < V ω}ᶜ) := by
      simpa only [union_compl_self] using measure_union_le {ω | 0 < V ω} ({ω | 0 < V ω}ᶜ)
    rw [measure_univ, hpos0, hcompl0, add_zero] at huniv
    exact not_lt_of_ge huniv zero_lt_one
  have hint_eq : ∫ ω, auxP2 (V ω) ∂P = ∫ ω, auxQ (1 / V ω) ∂P := by
    simp_rw [auxP2_apply]
  have hgap_le : jensenGap auxP2 V P ≤ jensenGap auxQ (fun ω ↦ 1 / V ω) P := by
    rw [jensenGap_def, jensenGap_def, hint_eq]
    refine sub_le_sub_left ?_ _
    by_cases hinv_int : Integrable (fun ω ↦ 1 / V ω) P
    · have hj := one_div_integral_le_integral_one_div hV_int hV_pos hinv_int
      have hinv_mean_pos : 0 < 1 / ∫ ω, V ω ∂P := one_div_pos.2 hmean_pos
      have hanti := antitoneOn_auxQ_Ioi (mem_Ioi.2 hinv_mean_pos)
        (mem_Ioi.2 (lt_of_lt_of_le hinv_mean_pos hj)) hj
      simpa only [auxP2_apply] using hanti
    · rw [integral_undef hinv_int, auxQ_of_nonpos le_rfl]
      exact (auxP2_nonneg_le_linear hmean_pos).1
  linarith

/-! ### Algebraic Cauchy–Schwarz lower bound (`main.tex:517-520`) -/

/-- Algebraic Cauchy–Schwarz inequality (`main.tex:517-520`): for unit-norm $\alpha$, $u > 0$,
$c > 0$, $u_i c_i \ge 1$, and $\sum_i c_i \le \rho^2$ ($\rho \ge 0$),
$$\sqrt{\frac{\rho^2 - \sum_i c_i}{\max_j c_j}} \le
\rho \sqrt{\sum_i u_i \alpha_i^2} - \sum_i \alpha_i \sqrt{u_i c_i - 1}.$$ -/
theorem weighted_norm_sub_sqrt_ge {m : ℕ} (hm : (Finset.univ : Finset (Fin m)).Nonempty)
    {α c u : Fin m → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hα : ∑ i, α i ^ 2 = 1) (hu : ∀ i, 0 < u i) (hc : ∀ i, 0 < c i)
    (huc : ∀ i, 1 ≤ u i * c i) (hcρ : ∑ i, c i ≤ ρ ^ 2) :
    Real.sqrt ((ρ ^ 2 - ∑ i, c i) / (Finset.univ.sup' hm c)) ≤
      ρ * Real.sqrt (∑ i, u i * α i ^ 2) - ∑ i, α i * Real.sqrt (u i * c i - 1) := by
  let z : Fin m → ℝ := fun i ↦ α i / Real.sqrt (c i)
  let w : Fin m → ℝ := fun i ↦ Real.sqrt (u i * c i)
  let Sz : ℝ := ∑ i, z i ^ 2
  have hSz_pos : 0 < Sz := by
    by_contra hle
    push Not at hle
    have hz0 : ∀ i, z i = 0 := fun i ↦ by
      have hsq : z i ^ 2 ≤ 0 := le_trans
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ i)) hle
      exact sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))
    have hα0 : ∀ i, α i = 0 := fun i ↦ by
      have := hz0 i
      dsimp only [z] at this
      exact (div_eq_zero_iff.1 this).resolve_right (Real.sqrt_pos.2 (hc i)).ne'
    have hsum0 : ∑ i, α i ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hα0 i]
    linarith
  let lam : ℝ := Real.sqrt ((ρ ^ 2 - ∑ i, c i) / Sz)
  have hlam_nonneg : 0 ≤ lam := Real.sqrt_nonneg _
  have hlam_sq : lam ^ 2 = (ρ ^ 2 - ∑ i, c i) / Sz :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.2 hcρ) (le_of_lt hSz_pos))
  have hsum_lam : ∑ i, (c i + lam ^ 2 * z i ^ 2) = ρ ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hlam_sq,
      div_mul_cancel₀ _ hSz_pos.ne', add_sub_cancel]
  have hsqrt_lam : Real.sqrt (∑ i, (c i + lam ^ 2 * z i ^ 2)) = ρ := by
    rw [hsum_lam, Real.sqrt_sq hρ]
  have hw_sq (i : Fin m) : w i ^ 2 = u i * c i :=
    Real.sq_sqrt (mul_nonneg (le_of_lt (hu i)) (le_of_lt (hc i)))
  have hα_eq (i : Fin m) : α i = z i * Real.sqrt (c i) := by
    dsimp only [z]; rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 (hc i)).ne']
  have huα_eq (i : Fin m) : u i * α i ^ 2 = (w i * z i) ^ 2 := by
    rw [hα_eq i]
    calc u i * (z i * Real.sqrt (c i)) ^ 2
        = u i * c i * z i ^ 2 := by rw [mul_pow, Real.sq_sqrt (le_of_lt (hc i))]; ring
      _ = w i ^ 2 * z i ^ 2 := by rw [hw_sq i]
      _ = (w i * z i) ^ 2 := by ring
  have hterm_eq (i : Fin m) : α i * Real.sqrt (u i * c i - 1) =
      z i * Real.sqrt (c i * (w i ^ 2 - 1)) := by
    rw [hα_eq i, hw_sq i, Real.sqrt_mul (le_of_lt (hc i))]
    ring
  have hpt (i : Fin m) :
      z i * Real.sqrt (c i * (w i ^ 2 - 1)) + lam * z i ^ 2 ≤
        |w i * z i| * Real.sqrt (c i + lam ^ 2 * z i ^ 2) := by
    let lhs := z i * Real.sqrt (c i * (w i ^ 2 - 1)) + lam * z i ^ 2
    let rhs := |w i * z i| * Real.sqrt (c i + lam ^ 2 * z i ^ 2)
    have hrhs_nonneg : 0 ≤ rhs := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have hw1 : 0 ≤ w i ^ 2 - 1 := by linarith [hw_sq i, huc i]
    have hsq_le : lhs ^ 2 ≤ rhs ^ 2 := by
      have hci_nonneg : 0 ≤ c i + lam ^ 2 * z i ^ 2 :=
        add_nonneg (le_of_lt (hc i)) (mul_nonneg (sq_nonneg lam) (sq_nonneg (z i)))
      have hrhs_sq : rhs ^ 2 = (w i * z i) ^ 2 * (c i + lam ^ 2 * z i ^ 2) := by
        dsimp only [rhs]
        rw [mul_pow, sq_abs, Real.sq_sqrt hci_nonneg]
      have hlhs_sq : lhs ^ 2 = z i ^ 2 * (c i * (w i ^ 2 - 1)) +
          2 * z i * Real.sqrt (c i * (w i ^ 2 - 1)) * (lam * z i ^ 2) + lam ^ 2 * z i ^ 4 := by
        dsimp only [lhs]
        have h1 : (z i * Real.sqrt (c i * (w i ^ 2 - 1))) ^ 2 =
            z i ^ 2 * (c i * (w i ^ 2 - 1)) := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt (hc i)) hw1)]
        calc (z i * Real.sqrt (c i * (w i ^ 2 - 1)) + lam * z i ^ 2) ^ 2
            = (z i * Real.sqrt (c i * (w i ^ 2 - 1))) ^ 2 +
                2 * z i * Real.sqrt (c i * (w i ^ 2 - 1)) * (lam * z i ^ 2) +
                (lam * z i ^ 2) ^ 2 := by ring
          _ = z i ^ 2 * (c i * (w i ^ 2 - 1)) +
                2 * z i * Real.sqrt (c i * (w i ^ 2 - 1)) * (lam * z i ^ 2) +
                lam ^ 2 * z i ^ 4 := by rw [h1]; ring
      have hcomp_sq :
          0 ≤ (|z i| * Real.sqrt (c i) - lam * z i ^ 2 * Real.sqrt (w i ^ 2 - 1)) ^ 2 :=
        sq_nonneg _
      have hcomp_exp :
          (|z i| * Real.sqrt (c i) - lam * z i ^ 2 * Real.sqrt (w i ^ 2 - 1)) ^ 2 =
            z i ^ 2 * c i -
              2 * |z i| * Real.sqrt (c i) * lam * z i ^ 2 * Real.sqrt (w i ^ 2 - 1) +
              lam ^ 2 * z i ^ 4 * (w i ^ 2 - 1) := by
        have h1 : (|z i| * Real.sqrt (c i)) ^ 2 = z i ^ 2 * c i := by
          rw [mul_pow, sq_abs, Real.sq_sqrt (le_of_lt (hc i))]
        have h2 : (lam * z i ^ 2 * Real.sqrt (w i ^ 2 - 1)) ^ 2 =
            lam ^ 2 * z i ^ 4 * (w i ^ 2 - 1) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hw1]; ring
        calc (|z i| * Real.sqrt (c i) - lam * z i ^ 2 * Real.sqrt (w i ^ 2 - 1)) ^ 2
            = (|z i| * Real.sqrt (c i)) ^ 2 -
                2 * |z i| * Real.sqrt (c i) * lam * z i ^ 2 * Real.sqrt (w i ^ 2 - 1) +
                (lam * z i ^ 2 * Real.sqrt (w i ^ 2 - 1)) ^ 2 := by ring
          _ = z i ^ 2 * c i -
                2 * |z i| * Real.sqrt (c i) * lam * z i ^ 2 * Real.sqrt (w i ^ 2 - 1) +
                lam ^ 2 * z i ^ 4 * (w i ^ 2 - 1) := by rw [h1, h2]
      have hsqrt_prod : Real.sqrt (c i * (w i ^ 2 - 1)) =
          Real.sqrt (c i) * Real.sqrt (w i ^ 2 - 1) :=
        Real.sqrt_mul (le_of_lt (hc i)) _
      have habs_cross :
          2 * z i * Real.sqrt (c i * (w i ^ 2 - 1)) * (lam * z i ^ 2) ≤
            2 * |z i| * Real.sqrt (c i) * lam * z i ^ 2 * Real.sqrt (w i ^ 2 - 1) := by
        rw [hsqrt_prod]
        have hnonneg : 0 ≤ 2 * Real.sqrt (c i) * lam * z i ^ 2 * Real.sqrt (w i ^ 2 - 1) := by
          positivity
        calc 2 * z i * (Real.sqrt (c i) * Real.sqrt (w i ^ 2 - 1)) * (lam * z i ^ 2)
            = z i * (2 * Real.sqrt (c i) * lam * z i ^ 2 * Real.sqrt (w i ^ 2 - 1)) := by ring
          _ ≤ |z i| * (2 * Real.sqrt (c i) * lam * z i ^ 2 * Real.sqrt (w i ^ 2 - 1)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hnonneg
          _ = 2 * |z i| * Real.sqrt (c i) * lam * z i ^ 2 * Real.sqrt (w i ^ 2 - 1) := by ring
      linarith
    have habs_le : |lhs| ≤ rhs := abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) hrhs_nonneg)
    exact (le_abs_self lhs).trans habs_le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun i ↦ |w i * z i|) (fun i ↦ Real.sqrt (c i + lam ^ 2 * z i ^ 2))
  simp only [sq_abs] at hcs
  have hsqrt_sum_eq : ∑ i, Real.sqrt (c i + lam ^ 2 * z i ^ 2) ^ 2 = ρ ^ 2 := by
    have hsq : ∀ i, Real.sqrt (c i + lam ^ 2 * z i ^ 2) ^ 2 = c i + lam ^ 2 * z i ^ 2 := fun i ↦
      Real.sq_sqrt (add_nonneg (le_of_lt (hc i)) (by positivity))
    simp_rw [hsq, hsum_lam]
  rw [hsqrt_sum_eq] at hcs
  have hcs_sqrt : ∑ i, |w i * z i| * Real.sqrt (c i + lam ^ 2 * z i ^ 2) ≤
      ρ * Real.sqrt (∑ i, u i * α i ^ 2) := by
    have h1 := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ by positivity),
      Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Real.sqrt_sq hρ] at h1
    simp_rw [← huα_eq] at h1
    linarith
  have hsum_pt : (∑ i, α i * Real.sqrt (u i * c i - 1)) + lam * Sz ≤
      ρ * Real.sqrt (∑ i, u i * α i ^ 2) := by
    calc (∑ i, α i * Real.sqrt (u i * c i - 1)) + lam * Sz
        = ∑ i, (z i * Real.sqrt (c i * (w i ^ 2 - 1)) + lam * z i ^ 2) := by
          simp_rw [hterm_eq]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ∑ i, |w i * z i| * Real.sqrt (c i + lam ^ 2 * z i ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ ≤ ρ * Real.sqrt (∑ i, u i * α i ^ 2) := hcs_sqrt
  let cmax := Finset.univ.sup' hm c
  have hcmax_pos : 0 < cmax := by
    obtain ⟨i₀, hi₀⟩ := hm
    exact lt_of_lt_of_le (hc i₀) (Finset.le_sup' c hi₀)
  have hinv_le : 1 / cmax ≤ Sz := by
    have hsum_div : 1 / cmax = ∑ i, α i ^ 2 / cmax := by
      rw [← Finset.sum_div, hα]
    rw [hsum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hci_le : c i ≤ cmax := Finset.le_sup' c (Finset.mem_univ i)
    calc α i ^ 2 / cmax ≤ α i ^ 2 / c i :=
          div_le_div_of_nonneg_left (sq_nonneg _) (hc i) hci_le
      _ = z i ^ 2 := by
          dsimp only [z]; rw [div_pow, Real.sq_sqrt (le_of_lt (hc i))]
  have hfinal : Real.sqrt ((ρ ^ 2 - ∑ i, c i) / cmax) ≤ lam * Sz := by
    have h1 : (ρ ^ 2 - ∑ i, c i) / cmax ≤ (lam * Sz) ^ 2 := by
      calc (ρ ^ 2 - ∑ i, c i) / cmax = (ρ ^ 2 - ∑ i, c i) * (1 / cmax) := by ring
        _ ≤ (ρ ^ 2 - ∑ i, c i) * Sz := mul_le_mul_of_nonneg_left hinv_le (sub_nonneg.2 hcρ)
        _ = (lam * Sz) ^ 2 := by rw [mul_pow, hlam_sq]; field_simp [hSz_pos.ne']
    calc Real.sqrt ((ρ ^ 2 - ∑ i, c i) / cmax) ≤ Real.sqrt ((lam * Sz) ^ 2) :=
          Real.sqrt_le_sqrt h1
      _ = lam * Sz := Real.sqrt_sq (mul_nonneg hlam_nonneg (le_of_lt hSz_pos))
  linarith

end Papers.arxiv_2503_02173

end
