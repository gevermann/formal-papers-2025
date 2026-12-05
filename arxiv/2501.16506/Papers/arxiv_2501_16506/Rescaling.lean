module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gareth O. Roberts, Jeffrey S. Rosenthal,
   "Quantifying the Speed-Up from Non-Reversibility in MCMC Tempering Algorithms",
   arXiv:2501.16506, https://arxiv.org/abs/2501.16506. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rescaled Space Volatility and Efficiency for Double-Birth-Death Chains

This module formalizes the spatial rescaling analysis of the double-birth-death Markov chain
(arXiv:2501.16506, `\label{sec-rescale}`). When adjacent states are spaced at distance `\ell > 0`
and transition probabilities `A \ell`, `B \ell`, `C \ell` depend on `\ell`, the rescaled diffusion
volatility is `((A \ell - B \ell) ^ 2 / C \ell) + (A \ell + B \ell)`, and the effective
efficiency objective is `\ell ^ 2 * v \ell`.

## Main declarations

* `rescaledVolatility`, `rescaledVolatility_nonneg`: rescaled diffusion volatility and its
  non-negativity when `0 ≤ A \ell`, `0 ≤ B \ell`, and `0 < C \ell`.
* `rescaledEff`, `rescaledEff_rev`, `rescaledEff_nonrev`: rescaled efficiency `\ell ^ 2 * v \ell`
  and its simplified forms in the reversible (`B \ell = A \ell`) and maximally non-reversible
  (`B \ell = 0`, `A \ell + B \ell + C \ell = 1`) regimes.
* `exists_strictLogConcave_strictAnti_nonUnique_max_rescaledEff` and
  `exists_rev_const_no_max_rescaledEff`: counterexamples showing that positive, `C^1`,
  log-concave, non-increasing `A` alone does not guarantee a unique positive maximizer of
  `rescaledEff`.
* `existsUnique_max_rescaledEff_rev`, `isStrictMaxOn_rescaledEff_rev` (and general
  `existsUnique_max_mul_logConcave`, `isStrictMaxOn_mul_logConcave`): sharp sufficient conditions
  for a unique strict global maximizer in the reversible log-concave regime, characterized by
  `-\mathrm{deriv} (\log \circ A) \ell_* = 2 / \ell_*`.
* `exists_max_rescaledEff_nonrev`: existence of a positive global maximizer of `rescaledEff` in
  the maximally non-reversible regime under continuity, sub-quadratic boundary scaling near `0`,
  and quadratic decay at `\infty`.
* `existsUnique_max_rescaledEff_rev_exp`, `exists_max_rescaledEff_nonrev_exp`: concrete
  benchmark instantiations for `A \ell = \exp (-\ell)`.

## Source correspondence

* Section `\label{sec-rescale}` (`arXiv:2501.16506`): definitions of `v(\ell)` and
  `\mathrm{eff}(\ell)`, reversible and non-reversible formulas, log-concave reversible
  maximization, and non-reversible maximization.

## Formalization notes

The unguarded log-concave maximization claim in `\label{sec-rescale}` omits the reversibility
assumption `B \ell = A \ell` and non-constancy of `A` on `(0, \infty)`:
1. In the non-reversible regime (`B \ell = 0`, `C \ell = 1 - A \ell`), `A` can be strictly
   log-concave, `C^1`, strictly decreasing, and tend to `0` at `\infty` while `rescaledEff`
   attains its global maximum along an entire interval `(0, 4]`
   (`exists_strictLogConcave_strictAnti_nonUnique_max_rescaledEff`).
2. Even in the reversible regime `B \ell = A \ell`, a constant function `A \ell = 1 / 3` is
   positive, `C^1`, log-concave, and non-increasing, yet `rescaledEff` is unbounded and has no
   maximizer (`exists_rev_const_no_max_rescaledEff`).
Adding `B \ell = A \ell` and non-constancy of `A` restores existence and uniqueness of a strict
maximizer (`existsUnique_max_rescaledEff_rev`, `isStrictMaxOn_rescaledEff_rev`).
-/

@[expose] public section

namespace Papers.arxiv_2501_16506

open Filter Set
open scoped Topology

section Definitions

/-- Rescaled diffusion volatility `((A \ell - B \ell) ^ 2 / C \ell) + (A \ell + B \ell)` for a
double-birth-death chain with step-size-dependent transition probabilities `A`, `B`, `C`. -/
noncomputable def rescaledVolatility (A B C : ℝ → ℝ) (ℓ : ℝ) : ℝ :=
  (A ℓ - B ℓ) ^ 2 / C ℓ + (A ℓ + B ℓ)

theorem rescaledVolatility_def (A B C : ℝ → ℝ) :
    rescaledVolatility A B C = fun ℓ ↦ (A ℓ - B ℓ) ^ 2 / C ℓ + (A ℓ + B ℓ) :=
  rfl

@[simp, grind =]
theorem rescaledVolatility_apply (A B C : ℝ → ℝ) (ℓ : ℝ) :
    rescaledVolatility A B C ℓ = (A ℓ - B ℓ) ^ 2 / C ℓ + (A ℓ + B ℓ) :=
  rfl

/-- Rescaled diffusion volatility is non-negative whenever `0 ≤ A \ell`, `0 ≤ B \ell`, and
`0 < C \ell`. -/
theorem rescaledVolatility_nonneg {A B C : ℝ → ℝ} {ℓ : ℝ}
    (hA : 0 ≤ A ℓ) (hB : 0 ≤ B ℓ) (hC : 0 < C ℓ) :
    0 ≤ rescaledVolatility A B C ℓ := by
  rw [rescaledVolatility_apply]
  positivity

/-- Effective rescaled efficiency `\ell ^ 2 * rescaledVolatility A B C \ell` under spatial
rescaling by `\ell`. -/
noncomputable def rescaledEff (A B C : ℝ → ℝ) (ℓ : ℝ) : ℝ :=
  ℓ ^ 2 * rescaledVolatility A B C ℓ

theorem rescaledEff_def (A B C : ℝ → ℝ) :
    rescaledEff A B C = fun ℓ ↦ ℓ ^ 2 * rescaledVolatility A B C ℓ :=
  rfl

@[simp, grind =]
theorem rescaledEff_apply (A B C : ℝ → ℝ) (ℓ : ℝ) :
    rescaledEff A B C ℓ = ℓ ^ 2 * rescaledVolatility A B C ℓ :=
  rfl

/-- In the reversible regime `B \ell = A \ell`, the rescaled efficiency simplifies to
`2 * \ell ^ 2 * A \ell`. -/
theorem rescaledEff_rev {A B C : ℝ → ℝ} {ℓ : ℝ} (hBA : B ℓ = A ℓ) :
    rescaledEff A B C ℓ = 2 * ℓ ^ 2 * A ℓ := by
  rw [rescaledEff_apply, rescaledVolatility_apply, hBA]
  ring

/-- In the maximally non-reversible regime (`B \ell = 0`, `A \ell + B \ell + C \ell = 1`, and
`C \ell ≠ 0`), the rescaled efficiency simplifies to `\ell ^ 2 * A \ell / (1 - A \ell)`. -/
theorem rescaledEff_nonrev {A B C : ℝ → ℝ} {ℓ : ℝ}
    (hB : B ℓ = 0) (hsum : A ℓ + B ℓ + C ℓ = 1) (hC : C ℓ ≠ 0) :
    rescaledEff A B C ℓ = ℓ ^ 2 * A ℓ / (1 - A ℓ) := by
  have hC_eq : C ℓ = 1 - A ℓ := by linarith
  have h1A : 1 - A ℓ ≠ 0 := hC_eq ▸ hC
  rw [rescaledEff_apply, rescaledVolatility_apply, hB, hC_eq]
  field_simp
  ring

end Definitions

section Counterexamples

private noncomputable def ceLogA (ℓ : ℝ) : ℝ :=
  if ℓ ≤ 4 then
    Real.log 100 - Real.log (100 + ℓ ^ 2)
  else
    Real.log (100 / 116) - (8 / 116) * (ℓ - 4) - (84 / 116 ^ 2) * (ℓ - 4) ^ 2

private noncomputable def ceLogA' (ℓ : ℝ) : ℝ :=
  if ℓ ≤ 4 then
    -(2 * ℓ) / (100 + ℓ ^ 2)
  else
    -(8 / 116) - (168 / 116 ^ 2) * (ℓ - 4)

private lemma hasDerivAt_ceLogA_left (ℓ : ℝ) :
    HasDerivAt (fun t ↦ Real.log 100 - Real.log (100 + t ^ 2))
      (-(2 * ℓ) / (100 + ℓ ^ 2)) ℓ := by
  have hpos : 100 + ℓ ^ 2 ≠ 0 := by positivity
  have hinner : HasDerivAt (fun t : ℝ ↦ 100 + t ^ 2) (2 * ℓ) ℓ := by
    simpa using (hasDerivAt_pow 2 ℓ).const_add 100
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (100 + t ^ 2)) ((2 * ℓ) / (100 + ℓ ^ 2)) ℓ := by
    simpa [div_eq_mul_inv] using hinner.log hpos
  convert hlog.const_sub (Real.log 100) using 1
  ring

private lemma hasDerivAt_ceLogA_right (ℓ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ Real.log (100 / 116) - (8 / 116) * (t - 4) - (84 / 116 ^ 2) * (t - 4) ^ 2)
      (-(8 / 116) - (168 / 116 ^ 2) * (ℓ - 4)) ℓ := by
  have hsub : HasDerivAt (fun t : ℝ ↦ t - 4) 1 ℓ := (hasDerivAt_id ℓ).sub_const 4
  have hlin : HasDerivAt (fun t : ℝ ↦ (8 / 116) * (t - 4)) (8 / 116) ℓ := by
    simpa using hsub.const_mul (8 / 116)
  have hsq : HasDerivAt (fun t : ℝ ↦ (84 / 116 ^ 2) * (t - 4) ^ 2)
      ((168 / 116 ^ 2) * (ℓ - 4)) ℓ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - 4) ^ 2) (2 * (ℓ - 4)) ℓ := by
      simpa [Pi.pow_def] using (hsub.pow 2)
    convert h1.const_mul (84 / 116 ^ 2) using 1
    ring
  exact (hlin.const_sub (Real.log (100 / 116))).sub hsq

private lemma ceLogA_of_le {ℓ : ℝ} (h : ℓ ≤ 4) :
    ceLogA ℓ = Real.log 100 - Real.log (100 + ℓ ^ 2) := by
  simp [ceLogA, h]

private lemma ceLogA_of_gt {ℓ : ℝ} (h : 4 < ℓ) :
    ceLogA ℓ = Real.log (100 / 116) - (8 / 116) * (ℓ - 4) - (84 / 116 ^ 2) * (ℓ - 4) ^ 2 := by
  simp [ceLogA, not_le.mpr h]

private lemma ceLogA'_of_le {ℓ : ℝ} (h : ℓ ≤ 4) :
    ceLogA' ℓ = -(2 * ℓ) / (100 + ℓ ^ 2) := by
  simp [ceLogA', h]

private lemma ceLogA'_of_gt {ℓ : ℝ} (h : 4 < ℓ) :
    ceLogA' ℓ = -(8 / 116) - (168 / 116 ^ 2) * (ℓ - 4) := by
  simp [ceLogA', not_le.mpr h]

private lemma hasDerivAt_ceLogA (ℓ : ℝ) : HasDerivAt ceLogA (ceLogA' ℓ) ℓ := by
  rcases lt_trichotomy ℓ 4 with hlt | rfl | hgt
  · have hev : ceLogA =ᶠ[𝓝 ℓ] fun t ↦ Real.log 100 - Real.log (100 + t ^ 2) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      exact ceLogA_of_le (le_of_lt ht)
    rw [ceLogA'_of_le hlt.le]
    exact (hasDerivAt_ceLogA_left ℓ).congr_of_eventuallyEq hev
  · have hleft_eq : Set.EqOn ceLogA (fun t ↦ Real.log 100 - Real.log (100 + t ^ 2)) (Iic 4) :=
      fun _ ht ↦ ceLogA_of_le ht
    have hright_eq : Set.EqOn ceLogA
        (fun t : ℝ ↦ Real.log (100 / 116) - (8 / 116) * (t - 4) - (84 / 116 ^ 2) * (t - 4) ^ 2)
        (Ici 4) := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | hlt
      · rw [ceLogA_of_le (le_refl 4), Real.log_div (by norm_num) (by norm_num)]
        norm_num
      · exact ceLogA_of_gt hlt
    have hd_left : HasDerivWithinAt ceLogA (ceLogA' 4) (Iic 4) 4 := by
      have h0 : HasDerivWithinAt (fun t ↦ Real.log 100 - Real.log (100 + t ^ 2))
          (ceLogA' 4) (Iic 4) 4 := by
        convert (hasDerivAt_ceLogA_left 4).hasDerivWithinAt using 1
        rw [ceLogA'_of_le (le_refl 4)]
      exact h0.congr hleft_eq (hleft_eq (le_refl 4))
    have hd_right : HasDerivWithinAt ceLogA (ceLogA' 4) (Ici 4) 4 := by
      have h0 : HasDerivWithinAt
          (fun t : ℝ ↦ Real.log (100 / 116) - (8 / 116) * (t - 4) - (84 / 116 ^ 2) * (t - 4) ^ 2)
          (ceLogA' 4) (Ici 4) 4 := by
        convert (hasDerivAt_ceLogA_right 4).hasDerivWithinAt using 1
        rw [ceLogA'_of_le (le_refl 4)]
        norm_num
      exact h0.congr hright_eq (hright_eq (le_refl 4))
    have hunion := hd_left.union hd_right
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · have hev : ceLogA =ᶠ[𝓝 ℓ]
        fun t : ℝ ↦ Real.log (100 / 116) - (8 / 116) * (t - 4) - (84 / 116 ^ 2) * (t - 4) ^ 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      exact ceLogA_of_gt ht
    rw [ceLogA'_of_gt hgt]
    exact (hasDerivAt_ceLogA_right ℓ).congr_of_eventuallyEq hev

private lemma continuous_ceLogA' : Continuous ceLogA' := by
  have hc1 : ContinuousOn ceLogA' (Iic 4) := by
    have hcont : Continuous (fun t : ℝ ↦ -(2 * t) / (100 + t ^ 2)) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun t ↦ by positivity)
    exact hcont.continuousOn.congr (fun _ ht ↦ ceLogA'_of_le ht)
  have hc2 : ContinuousOn ceLogA' (Ici 4) := by
    have hcont : Continuous (fun t : ℝ ↦ -(8 / 116) - (168 / 116 ^ 2) * (t - 4)) := by
      fun_prop
    refine hcont.continuousOn.congr fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rw [ceLogA'_of_le (le_refl 4)]
      norm_num
    · exact ceLogA'_of_gt hlt
  rw [← continuousOn_univ, ← Iic_union_Ici (a := (4 : ℝ))]
  exact hc1.union_of_isClosed hc2 isClosed_Iic isClosed_Ici

private lemma strictAntiOn_ceLogA'_Ioc {x y : ℝ}
    (hx0 : 0 < x) (hxy : x < y) (hy4 : y ≤ 4) :
    ceLogA' y < ceLogA' x := by
  have hx4 : x ≤ 4 := hxy.le.trans hy4
  rw [ceLogA'_of_le hy4, ceLogA'_of_le hx4, ← sub_lt_zero]
  have hden : 0 < (100 + x ^ 2) * (100 + y ^ 2) := by positivity
  have hnum : 2 * (x - y) * (100 - x * y) < 0 := by
    have h1 : x - y < 0 := sub_neg.mpr hxy
    have h2 : 0 < 100 - x * y := by nlinarith
    nlinarith
  have heq : -(2 * y) / (100 + y ^ 2) - -(2 * x) / (100 + x ^ 2) =
      (2 * (x - y) * (100 - x * y)) / ((100 + x ^ 2) * (100 + y ^ 2)) := by
    field_simp
    ring
  rw [heq]
  exact div_neg_of_neg_of_pos hnum hden

private lemma strictAntiOn_ceLogA'_Ici {x y : ℝ} (hx4 : 4 ≤ x) (hxy : x < y) :
    ceLogA' y < ceLogA' x := by
  have hy4 : 4 < y := hx4.trans_lt hxy
  rw [ceLogA'_of_gt hy4]
  rcases eq_or_lt_of_le hx4 with rfl | hx4'
  · rw [ceLogA'_of_le (le_refl 4)]
    linarith
  · rw [ceLogA'_of_gt hx4']
    linarith

private lemma strictAntiOn_ceLogA'_Ioi : StrictAntiOn ceLogA' (Set.Ioi 0) := by
  intro x hx y hy hxy
  rcases le_or_gt y 4 with hy4 | hy4
  · exact strictAntiOn_ceLogA'_Ioc hx hxy hy4
  · rcases le_or_gt 4 x with hx4 | hx4
    · exact strictAntiOn_ceLogA'_Ici hx4 hxy
    · exact (strictAntiOn_ceLogA'_Ici (le_refl 4) hy4).trans
        (strictAntiOn_ceLogA'_Ioc hx hx4 (le_refl 4))

private lemma strictConcaveOn_ceLogA : StrictConcaveOn ℝ (Set.Ioi 0) ceLogA := by
  have hcont : ContinuousOn ceLogA (Set.Ioi 0) :=
    fun x _ ↦ (hasDerivAt_ceLogA x).continuousAt.continuousWithinAt
  have hderiv_eq : deriv ceLogA = ceLogA' := by
    ext x
    exact (hasDerivAt_ceLogA x).deriv
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0) hcont
  rw [interior_Ioi, hderiv_eq]
  exact strictAntiOn_ceLogA'_Ioi

private lemma ceLogA_neg {ℓ : ℝ} (hℓ : 0 < ℓ) : ceLogA ℓ < 0 := by
  rcases le_or_gt ℓ 4 with hle | hgt
  · rw [ceLogA_of_le hle, sub_neg]
    exact Real.log_lt_log (by norm_num) (by nlinarith)
  · rw [ceLogA_of_gt hgt]
    have hlog : Real.log (100 / 116) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    have h1 : 0 < (8 / 116) * (ℓ - 4) := by positivity
    have h2 : 0 < (84 / 116 ^ 2) * (ℓ - 4) ^ 2 := by positivity
    linarith

private lemma ceLogA_lt_tail {ℓ : ℝ} (hℓ : 4 < ℓ) :
    ceLogA ℓ < Real.log 100 - Real.log (100 + ℓ ^ 2) := by
  let h : ℝ → ℝ := fun t ↦
    (Real.log 100 - Real.log (100 + t ^ 2)) -
      (Real.log (100 / 116) - (8 / 116) * (t - 4) - (84 / 116 ^ 2) * (t - 4) ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt h
      (8 * (t - 4) ^ 2 * (21 * t + 200) / ((100 + t ^ 2) * 116 ^ 2)) t := by
    intro t
    have hd := (hasDerivAt_ceLogA_left t).sub (hasDerivAt_ceLogA_right t)
    convert hd using 1
    have hne : (100 + t ^ 2) * 116 ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hmono : StrictMonoOn h (Set.Ici 4) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 4)
    · exact fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hderiv t).deriv]
      have ht4 : 0 < t - 4 := sub_pos.mpr ht
      have ht21 : 0 < 21 * t + 200 := by linarith
      positivity
  have h4 : h 4 = 0 := by
    simp only [h, sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero]
    rw [Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hlt : h 4 < h ℓ := hmono (le_refl 4) hℓ.le hℓ
  rw [h4] at hlt
  rw [ceLogA_of_gt hℓ]
  dsimp only [h] at hlt
  linarith

private lemma ceLogA_tendsto_atBot : Tendsto ceLogA atTop atBot := by
  rw [tendsto_atBot]
  intro b
  rw [eventually_atTop]
  refine ⟨max 5 (4 - (116 / 8) * b), fun ℓ hℓ ↦ ?_⟩
  have h5 : 5 ≤ ℓ := (le_max_left _ _).trans hℓ
  have h4 : 4 < ℓ := by linarith
  have hb : 4 - (116 / 8) * b ≤ ℓ := (le_max_right _ _).trans hℓ
  rw [ceLogA_of_gt h4]
  have hlog : Real.log (100 / 116) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hsq : 0 ≤ (84 / 116 ^ 2) * (ℓ - 4) ^ 2 := by positivity
  linarith

private lemma ceEff_eq_100 {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ4 : ℓ ≤ 4) :
    rescaledEff (fun t ↦ Real.exp (ceLogA t)) (fun _ ↦ 0)
      (fun t ↦ 1 - Real.exp (ceLogA t)) ℓ = 100 := by
  have hA_eq : Real.exp (ceLogA ℓ) = 100 / (100 + ℓ ^ 2) := by
    rw [ceLogA_of_le hℓ4, ← Real.log_div (by norm_num) (by positivity),
      Real.exp_log (by positivity)]
  have hC_ne : 1 - Real.exp (ceLogA ℓ) ≠ 0 := by
    rw [hA_eq]
    have hden : 100 + ℓ ^ 2 ≠ 0 := by positivity
    field_simp
    ring_nf
    positivity
  have heff := rescaledEff_nonrev (A := fun t ↦ Real.exp (ceLogA t)) (B := fun _ ↦ 0)
    (C := fun t ↦ 1 - Real.exp (ceLogA t)) rfl (by ring) hC_ne
  rw [heff, hA_eq]
  have hℓ_ne : ℓ ≠ 0 := hℓ0.ne'
  have hden : 100 + ℓ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma ceEff_lt_100 {ℓ : ℝ} (hℓ4 : 4 < ℓ) :
    rescaledEff (fun t ↦ Real.exp (ceLogA t)) (fun _ ↦ 0)
      (fun t ↦ 1 - Real.exp (ceLogA t)) ℓ < 100 := by
  have hℓ0 : 0 < ℓ := lt_trans (by norm_num) hℓ4
  have hA_lt : Real.exp (ceLogA ℓ) < 100 / (100 + ℓ ^ 2) := by
    have hexp := Real.exp_lt_exp.mpr (ceLogA_lt_tail hℓ4)
    rwa [← Real.log_div (by norm_num) (by positivity), Real.exp_log (by positivity)] at hexp
  have h1A_pos : 0 < 1 - Real.exp (ceLogA ℓ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (ceLogA_neg hℓ0))
  have heff := rescaledEff_nonrev (A := fun t ↦ Real.exp (ceLogA t)) (B := fun _ ↦ 0)
    (C := fun t ↦ 1 - Real.exp (ceLogA t)) rfl (by ring) h1A_pos.ne'
  rw [heff]
  have hbound : Real.exp (ceLogA ℓ) / (1 - Real.exp (ceLogA ℓ)) <
      (100 / (100 + ℓ ^ 2)) / (1 - 100 / (100 + ℓ ^ 2)) := by
    have h1 : 0 < 1 - 100 / (100 + ℓ ^ 2) := by
      have hden : 100 + ℓ ^ 2 ≠ 0 := by positivity
      field_simp
      ring_nf
      positivity
    rw [div_lt_div_iff₀ h1A_pos h1]
    nlinarith
  have hcalc : ℓ ^ 2 * ((100 / (100 + ℓ ^ 2)) / (1 - 100 / (100 + ℓ ^ 2))) = 100 := by
    have hden : 100 + ℓ ^ 2 ≠ 0 := by positivity
    have hℓ_ne : ℓ ≠ 0 := hℓ0.ne'
    field_simp
    ring
  calc
    ℓ ^ 2 * Real.exp (ceLogA ℓ) / (1 - Real.exp (ceLogA ℓ))
      = ℓ ^ 2 * (Real.exp (ceLogA ℓ) / (1 - Real.exp (ceLogA ℓ))) := by ring
    _ < ℓ ^ 2 * ((100 / (100 + ℓ ^ 2)) / (1 - 100 / (100 + ℓ ^ 2))) :=
      mul_lt_mul_of_pos_left hbound (sq_pos_of_pos hℓ0)
    _ = 100 := hcalc

private lemma ceEff_isMaxOn {x : ℝ} (hx0 : 0 < x) (hx4 : x ≤ 4) :
    IsMaxOn (rescaledEff (fun t ↦ Real.exp (ceLogA t)) (fun _ ↦ 0)
      (fun t ↦ 1 - Real.exp (ceLogA t))) (Set.Ioi (0 : ℝ)) x := by
  intro y hy
  change rescaledEff (fun t ↦ Real.exp (ceLogA t)) (fun _ ↦ 0)
    (fun t ↦ 1 - Real.exp (ceLogA t)) y ≤
    rescaledEff (fun t ↦ Real.exp (ceLogA t)) (fun _ ↦ 0)
      (fun t ↦ 1 - Real.exp (ceLogA t)) x
  rw [ceEff_eq_100 hx0 hx4]
  rcases le_or_gt y 4 with hy4 | hy4
  · exact (ceEff_eq_100 hy hy4).le
  · exact (ceEff_lt_100 hy4).le

/-- Counterexample showing that if `A` is positive, `C^1`, strictly log-concave, strictly
decreasing, and tends to `0` at `\infty`, the rescaled efficiency `rescaledEff` in the maximally
non-reversible regime (`B \ell = 0`, `C \ell = 1 - A \ell`) need not have a unique positive
maximizer: here every `\ell \in (0, 4]` achieves the global maximum `100`. -/
theorem exists_strictLogConcave_strictAnti_nonUnique_max_rescaledEff :
    ∃ A B C : ℝ → ℝ,
      (∀ ℓ ∈ Set.Ioi (0 : ℝ), 0 < A ℓ ∧ 0 ≤ B ℓ ∧ 0 < C ℓ ∧ A ℓ + B ℓ + C ℓ = 1) ∧
      ContDiffOn ℝ 1 A (Set.Ioi (0 : ℝ)) ∧
      StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) (Real.log ∘ A) ∧
      StrictAntiOn A (Set.Ioi (0 : ℝ)) ∧
      Filter.Tendsto A Filter.atTop (𝓝 0) ∧
      (∀ ℓ ∈ Set.Ioc (0 : ℝ) 4, rescaledEff A B C ℓ = 100) ∧
      (∀ ℓ ∈ Set.Ioi (4 : ℝ), rescaledEff A B C ℓ < 100) ∧
      IsMaxOn (rescaledEff A B C) (Set.Ioi (0 : ℝ)) 1 ∧
      IsMaxOn (rescaledEff A B C) (Set.Ioi (0 : ℝ)) 2 ∧
      ¬ ∃! ℓ_star ∈ Set.Ioi (0 : ℝ), IsMaxOn (rescaledEff A B C) (Set.Ioi (0 : ℝ)) ℓ_star := by
  let A : ℝ → ℝ := fun ℓ ↦ Real.exp (ceLogA ℓ)
  let B : ℝ → ℝ := fun _ ↦ 0
  let C : ℝ → ℝ := fun ℓ ↦ 1 - A ℓ
  refine ⟨A, B, C, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    have hA_pos : 0 < A ℓ := Real.exp_pos (ceLogA ℓ)
    have hA_lt : A ℓ < 1 := by
      simpa [A] using Real.exp_lt_one_iff.mpr (ceLogA_neg hℓ)
    refine ⟨hA_pos, le_refl 0, sub_pos.mpr hA_lt, ?_⟩
    simp [B, C]
  · have hf_c1 : ContDiffOn ℝ 1 ceLogA (Set.Ioi (0 : ℝ)) := by
      rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
      refine ⟨fun x _ ↦ (hasDerivAt_ceLogA x).differentiableAt.differentiableWithinAt, ?_⟩
      refine continuous_ceLogA'.continuousOn.congr fun x hx ↦ ?_
      rw [derivWithin_of_isOpen isOpen_Ioi hx, (hasDerivAt_ceLogA x).deriv]
    exact (Real.contDiff_exp.contDiffOn (s := Set.univ)).comp hf_c1 (fun _ _ ↦ trivial)
  · have hcomp : Real.log ∘ A = ceLogA := by
      ext ℓ
      exact Real.log_exp (ceLogA ℓ)
    rw [hcomp]
    exact strictConcaveOn_ceLogA
  · have hf_anti : StrictAntiOn ceLogA (Set.Ioi (0 : ℝ)) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
      · exact fun x _ ↦ (hasDerivAt_ceLogA x).continuousAt.continuousWithinAt
      · rw [interior_Ioi]
        intro x hx
        rw [Set.mem_Ioi] at hx
        rw [(hasDerivAt_ceLogA x).deriv]
        rcases le_or_gt x 4 with hle | hgt
        · rw [ceLogA'_of_le hle]
          exact div_neg_of_neg_of_pos (by linarith) (by positivity)
        · rw [ceLogA'_of_gt hgt]
          linarith
    intro x hx y hy hxy
    exact Real.exp_lt_exp.mpr (hf_anti hx hy hxy)
  · exact Real.tendsto_exp_atBot.comp ceLogA_tendsto_atBot
  · intro ℓ ⟨hℓ0, hℓ4⟩
    exact ceEff_eq_100 hℓ0 hℓ4
  · intro ℓ hℓ4
    exact ceEff_lt_100 hℓ4
  · exact ceEff_isMaxOn (by norm_num) (by norm_num)
  · exact ceEff_isMaxOn (by norm_num) (by norm_num)
  · rintro ⟨ℓ_star, _, huniq⟩
    have e1 : (1 : ℝ) = ℓ_star := huniq 1 ⟨by norm_num, ceEff_isMaxOn (by norm_num) (by norm_num)⟩
    have e2 : (2 : ℝ) = ℓ_star := huniq 2 ⟨by norm_num, ceEff_isMaxOn (by norm_num) (by norm_num)⟩
    linarith

/-- Counterexample showing that even in the reversible regime `B \ell = A \ell`, a constant
function `A \ell = 1 / 3` is positive, `C^1`, log-concave, and non-increasing on `(0, \infty)`,
yet `rescaledEff` has no maximizer on `(0, \infty)`. -/
theorem exists_rev_const_no_max_rescaledEff :
    ∃ A B C : ℝ → ℝ,
      (∀ ℓ ∈ Set.Ioi (0 : ℝ), B ℓ = A ℓ ∧ 0 < A ℓ ∧ 0 < C ℓ ∧ A ℓ + B ℓ + C ℓ = 1) ∧
      ContDiffOn ℝ 1 A (Set.Ioi (0 : ℝ)) ∧
      ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (Real.log ∘ A) ∧
      AntitoneOn A (Set.Ioi (0 : ℝ)) ∧
      ∀ ℓ ∈ Set.Ioi (0 : ℝ), ¬ IsMaxOn (rescaledEff A B C) (Set.Ioi (0 : ℝ)) ℓ := by
  let A : ℝ → ℝ := fun _ ↦ 1 / 3
  let B : ℝ → ℝ := fun _ ↦ 1 / 3
  let C : ℝ → ℝ := fun _ ↦ 1 / 3
  refine ⟨A, B, C, ?_, contDiffOn_const, ?_, antitoneOn_const, ?_⟩
  · intro ℓ _
    norm_num [A, B, C]
  · rw [show Real.log ∘ A = fun _ ↦ Real.log (1 / 3) by rfl]
    exact concaveOn_const (Real.log (1 / 3)) (convex_Ioi 0)
  · intro ℓ hℓ hmax
    have hℓ1 : ℓ + 1 ∈ Set.Ioi (0 : ℝ) := by
      rw [Set.mem_Ioi] at hℓ ⊢
      linarith
    have hle : rescaledEff A B C (ℓ + 1) ≤ rescaledEff A B C ℓ := hmax hℓ1
    rw [rescaledEff_rev rfl, rescaledEff_rev rfl] at hle
    dsimp only [A] at hle
    rw [Set.mem_Ioi] at hℓ
    nlinarith

end Counterexamples

section ReversibleMaximization

private lemma exists_strictMaxOn_mul_logConcave
    {A : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hpos : ∀ ℓ ∈ Set.Ioi (0 : ℝ), 0 < A ℓ)
    (hlog : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (Real.log ∘ A))
    (hc1 : ContDiffOn ℝ 1 A (Set.Ioi (0 : ℝ)))
    (hanti : AntitoneOn A (Set.Ioi (0 : ℝ)))
    (hnonconst : ¬ ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), A x = A y) :
    ∃ ℓ_star ∈ Set.Ioi (0 : ℝ),
      (∀ ℓ ∈ Set.Ioi (0 : ℝ), ℓ ≠ ℓ_star →
        κ * ℓ ^ 2 * A ℓ < κ * ℓ_star ^ 2 * A ℓ_star) ∧
      -deriv (Real.log ∘ A) ℓ_star = 2 / ℓ_star := by
  let f : ℝ → ℝ := Real.log ∘ A
  have hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi (0 : ℝ)) := by
    have hlog_c1 : ContDiffOn ℝ 1 Real.log (Set.Ioi (0 : ℝ)) :=
      Real.contDiffOn_log.mono (fun _ hx ↦ ne_of_gt hx)
    exact hlog_c1.comp hc1 (fun x hx ↦ hpos x hx)
  have hf_diff : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ)) :=
    hf_c1.differentiableOn one_ne_zero
  have hf_diffAt : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f x :=
    fun x hx ↦ hf_diff.differentiableAt (Ioi_mem_nhds hx)
  have hf'_cont : ContinuousOn (deriv f) (Set.Ioi (0 : ℝ)) :=
    hf_c1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hf'_anti : AntitoneOn (deriv f) (Set.Ioi (0 : ℝ)) := by
    have hmono : MonotoneOn (deriv (-f)) (Set.Ioi (0 : ℝ)) :=
      hlog.neg.monotoneOn_deriv (fun x hx ↦ (hf_diffAt x hx).neg)
    intro x hx y hy hxy
    have h1 := hmono hx hy hxy
    simp only [deriv.neg, neg_le_neg_iff] at h1
    exact h1
  have hf_anti : AntitoneOn f (Set.Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    exact Real.log_le_log (hpos y hy) (hanti hx hy hxy)
  have hf'_nonpos : ∀ ℓ ∈ Set.Ioi (0 : ℝ), deriv f ℓ ≤ 0 := by
    intro ℓ hℓ
    have htend : Tendsto (slope f ℓ) (𝓝[>] ℓ) (𝓝 (deriv f ℓ)) :=
      (hf_diffAt ℓ hℓ).hasDerivAt.tendsto_slope.mono_left
        (nhdsWithin_mono ℓ (fun _ hy ↦ ne_of_gt hy))
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Set.mem_Ioi] at hy hℓ
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hf_anti hℓ (lt_trans hℓ hy) hy.le)) (sub_pos.mpr hy).le
  have hc_neg : ∃ c ∈ Set.Ioi (0 : ℝ), deriv f c < 0 := by
    push Not at hnonconst
    obtain ⟨x, hx, y, hy, hne⟩ := hnonconst
    have hlt_exists : ∃ u ∈ Set.Ioi (0 : ℝ), ∃ v ∈ Set.Ioi (0 : ℝ), u < v ∧ A v < A u := by
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact ⟨x, hx, y, hy, hxy, lt_of_le_of_ne (hanti hx hy hxy.le) hne.symm⟩
      · exact False.elim (hne rfl)
      · exact ⟨y, hy, x, hx, hyx, lt_of_le_of_ne (hanti hy hx hyx.le) hne⟩
    obtain ⟨u, hu, v, hv, huv, hAvu⟩ := hlt_exists
    have hIcc : Set.Icc u v ⊆ Set.Ioi (0 : ℝ) := fun z hz ↦ lt_of_lt_of_le hu hz.1
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f huv
      (hf_diff.continuousOn.mono hIcc) (hf_diff.mono (Set.Ioo_subset_Icc_self.trans hIcc))
    refine ⟨c, hIcc (Set.Ioo_subset_Icc_self hc), ?_⟩
    rw [hslope]
    have hfv : f v < f u := Real.log_lt_log (hpos v hv) hAvu
    exact div_neg_of_neg_of_pos (sub_neg.mpr hfv) (sub_pos.mpr huv)
  let g : ℝ → ℝ := fun ℓ ↦ 2 / ℓ + deriv f ℓ
  have hg_cont : ContinuousOn g (Set.Ioi (0 : ℝ)) := by
    have hdiv : ContinuousOn (fun ℓ : ℝ ↦ 2 / ℓ) (Set.Ioi (0 : ℝ)) :=
      ContinuousOn.div continuousOn_const continuousOn_id (fun ℓ hℓ ↦ ne_of_gt hℓ)
    exact hdiv.add hf'_cont
  have hg_strictAnti : StrictAntiOn g (Set.Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    have h1 : 2 / y < 2 / x := div_lt_div_of_pos_left (by norm_num) hx hxy
    have h2 : deriv f y ≤ deriv f x := hf'_anti hx hy hxy.le
    linarith
  let M : ℝ := -deriv f 1
  have hM_nonneg : 0 ≤ M := neg_nonneg.mpr (hf'_nonpos 1 (by norm_num))
  let ℓ₁ : ℝ := min (1 / 2) (1 / (M + 1))
  have hℓ₁_pos : 0 < ℓ₁ := lt_min (by norm_num) (by positivity)
  have hℓ₁_le_one : ℓ₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hg_ℓ₁ : 0 < g ℓ₁ := by
    have h1 : -deriv f ℓ₁ ≤ M := neg_le_neg (hf'_anti hℓ₁_pos (by norm_num) hℓ₁_le_one)
    have h2 : ℓ₁ ≤ 1 / (M + 1) := min_le_right _ _
    have h3 : M * ℓ₁ ≤ M * (1 / (M + 1)) := mul_le_mul_of_nonneg_left h2 hM_nonneg
    have h4 : M * (1 / (M + 1)) < 2 := by
      rw [mul_one_div, div_lt_iff₀ (by linarith)]
      linarith
    have h5 : M < 2 / ℓ₁ := (lt_div_iff₀ hℓ₁_pos).mpr (h3.trans_lt h4)
    dsimp only [g]
    linarith
  obtain ⟨c, hc, hfc⟩ := hc_neg
  let α : ℝ := -deriv f c
  have hα_pos : 0 < α := neg_pos.mpr hfc
  let ℓ₂ : ℝ := max (max c (ℓ₁ + 1)) (3 / α)
  have hc_le : c ≤ ℓ₂ := (le_max_left _ _).trans (le_max_left _ _)
  have hℓ₁₂ : ℓ₁ < ℓ₂ :=
    lt_of_lt_of_le (lt_add_one ℓ₁) ((le_max_right _ _).trans (le_max_left _ _))
  have hℓ₂_pos : 0 < ℓ₂ := lt_trans hℓ₁_pos hℓ₁₂
  have hg_ℓ₂ : g ℓ₂ < 0 := by
    have h1 : deriv f ℓ₂ ≤ deriv f c := hf'_anti hc hℓ₂_pos hc_le
    have h2 : 3 / α ≤ ℓ₂ := le_max_right _ _
    have h3 : 2 / ℓ₂ ≤ 2 / (3 / α) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
    have h4 : 2 / (3 / α) = (2 / 3) * α := by
      field_simp
    dsimp only [g, α] at h3 h4 ⊢
    linarith
  have hIcc_sub : Set.Icc ℓ₁ ℓ₂ ⊆ Set.Ioi (0 : ℝ) := fun z hz ↦ lt_of_lt_of_le hℓ₁_pos hz.1
  obtain ⟨ℓ_star, hℓ_star_Icc, hg_zero⟩ :=
    intermediate_value_Icc' hℓ₁₂.le (hg_cont.mono hIcc_sub) ⟨hg_ℓ₂.le, hg_ℓ₁.le⟩
  have hℓ_star_pos : ℓ_star ∈ Set.Ioi (0 : ℝ) := hIcc_sub hℓ_star_Icc
  refine ⟨ℓ_star, hℓ_star_pos, ?_, ?_⟩
  · intro ℓ hℓ hne
    let φ : ℝ → ℝ := fun t ↦ Real.log κ + 2 * Real.log t + f t
    have hφ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt φ (g t) t := by
      intro t ht
      have hlogt : HasDerivAt (fun s : ℝ ↦ 2 * Real.log s) (2 / t) t := by
        simpa [div_eq_mul_inv] using (Real.hasDerivAt_log (ne_of_gt ht)).const_mul 2
      convert (hlogt.const_add (Real.log κ)).add (hf_diffAt t ht).hasDerivAt using 1
    have hφ_lt : φ ℓ < φ ℓ_star := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : Set.Icc ℓ ℓ_star ⊆ Set.Ioi (0 : ℝ) := fun z hz ↦ lt_of_lt_of_le hℓ hz.1
        have hmono : StrictMonoOn φ (Set.Icc ℓ ℓ_star) := by
          apply strictMonoOn_of_deriv_pos (convex_Icc ℓ ℓ_star)
          · exact fun t ht ↦ (hφ_deriv t (hsub ht)).continuousAt.continuousWithinAt
          · rw [interior_Icc]
            intro t ht
            rw [(hφ_deriv t (hsub (Set.Ioo_subset_Icc_self ht))).deriv, ← hg_zero]
            exact hg_strictAnti (hsub (Set.Ioo_subset_Icc_self ht)) hℓ_star_pos ht.2
        exact hmono ⟨le_refl ℓ, hlt.le⟩ ⟨hlt.le, le_refl ℓ_star⟩ hlt
      · have hsub : Set.Icc ℓ_star ℓ ⊆ Set.Ioi (0 : ℝ) :=
          fun z hz ↦ lt_of_lt_of_le hℓ_star_pos hz.1
        have hanti_φ : StrictAntiOn φ (Set.Icc ℓ_star ℓ) := by
          apply strictAntiOn_of_deriv_neg (convex_Icc ℓ_star ℓ)
          · exact fun t ht ↦ (hφ_deriv t (hsub ht)).continuousAt.continuousWithinAt
          · rw [interior_Icc]
            intro t ht
            rw [(hφ_deriv t (hsub (Set.Ioo_subset_Icc_self ht))).deriv, ← hg_zero]
            exact hg_strictAnti hℓ_star_pos (hsub (Set.Ioo_subset_Icc_self ht)) ht.1
        exact hanti_φ ⟨le_refl ℓ_star, hgt.le⟩ ⟨hgt.le, le_refl ℓ⟩ hgt
    have hexp_eq : ∀ t ∈ Set.Ioi (0 : ℝ), Real.exp (φ t) = κ * t ^ 2 * A t := by
      intro t ht
      simp only [φ, f, Function.comp_apply]
      rw [Real.exp_add, Real.exp_add, Real.exp_log hκ,
        show (2 : ℝ) * Real.log t = Real.log (t ^ 2) by simp [Real.log_pow],
        Real.exp_log (sq_pos_of_pos ht), Real.exp_log (hpos t ht)]
    rw [← hexp_eq ℓ hℓ, ← hexp_eq ℓ_star hℓ_star_pos]
    exact Real.exp_lt_exp.mpr hφ_lt
  · dsimp only [g] at hg_zero
    linarith

/-- Sharp repaired reversible maximization theorem for general positive scaling `κ > 0`:
if `A` is positive, `C^1`, log-concave, antitone, and non-constant on `(0, \infty)`, then
`\ell \mapsto \kappa * \ell ^ 2 * A \ell` has a unique positive maximizer on `(0, \infty)`. -/
theorem existsUnique_max_mul_logConcave
    {A : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hpos : ∀ ℓ ∈ Set.Ioi (0 : ℝ), 0 < A ℓ)
    (hlog : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (Real.log ∘ A))
    (hc1 : ContDiffOn ℝ 1 A (Set.Ioi (0 : ℝ)))
    (hanti : AntitoneOn A (Set.Ioi (0 : ℝ)))
    (hnonconst : ¬ ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), A x = A y) :
    ∃! ℓ_star ∈ Set.Ioi (0 : ℝ),
      IsMaxOn (fun ℓ ↦ κ * ℓ ^ 2 * A ℓ) (Set.Ioi (0 : ℝ)) ℓ_star := by
  obtain ⟨ℓ_star, hmem, hstrict, _⟩ :=
    exists_strictMaxOn_mul_logConcave hκ hpos hlog hc1 hanti hnonconst
  refine ⟨ℓ_star, ⟨hmem, fun ℓ hℓ ↦ ?_⟩, fun ℓ' ⟨hmem', hmax'⟩ ↦ ?_⟩
  · rcases eq_or_ne ℓ ℓ_star with rfl | hne
    · exact le_rfl
    · exact (hstrict ℓ hℓ hne).le
  · by_contra hne
    exact absurd (hmax' hmem) (not_le.mpr (hstrict ℓ' hmem' hne))

/-- Any positive maximizer `\ell_*` of `\ell \mapsto \kappa * \ell ^ 2 * A \ell` under the
reversible log-concave hypotheses is a strict global maximizer on `(0, \infty)` and satisfies
`-\mathrm{deriv} (\log \circ A) \ell_* = 2 / \ell_*`. -/
theorem isStrictMaxOn_mul_logConcave
    {A : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hpos : ∀ ℓ ∈ Set.Ioi (0 : ℝ), 0 < A ℓ)
    (hlog : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (Real.log ∘ A))
    (hc1 : ContDiffOn ℝ 1 A (Set.Ioi (0 : ℝ)))
    (hanti : AntitoneOn A (Set.Ioi (0 : ℝ)))
    (hnonconst : ¬ ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), A x = A y)
    {ℓ_star : ℝ} (hmem : ℓ_star ∈ Set.Ioi (0 : ℝ))
    (hmax : IsMaxOn (fun ℓ ↦ κ * ℓ ^ 2 * A ℓ) (Set.Ioi (0 : ℝ)) ℓ_star) :
    (∀ ℓ ∈ Set.Ioi (0 : ℝ), ℓ ≠ ℓ_star →
      κ * ℓ ^ 2 * A ℓ < κ * ℓ_star ^ 2 * A ℓ_star) ∧
      -deriv (Real.log ∘ A) ℓ_star = 2 / ℓ_star := by
  obtain ⟨ℓ₀, hmem₀, hstrict₀, heq₀⟩ :=
    exists_strictMaxOn_mul_logConcave hκ hpos hlog hc1 hanti hnonconst
  have huniq : ℓ_star = ℓ₀ := by
    by_contra hne
    exact absurd (hmax hmem₀) (not_le.mpr (hstrict₀ ℓ_star hmem hne))
  subst huniq
  exact ⟨hstrict₀, heq₀⟩

/-- Sharp repaired reversible maximization theorem for `rescaledEff`: in the reversible regime
`B \ell = A \ell` on `(0, \infty)`, if `A` is positive, `C^1`, log-concave, non-increasing, and
non-constant on `(0, \infty)`, then there exists a unique `\ell_* > 0` maximizing `rescaledEff`. -/
theorem existsUnique_max_rescaledEff_rev
    {A B C : ℝ → ℝ}
    (hrev : ∀ ℓ ∈ Set.Ioi (0 : ℝ), B ℓ = A ℓ)
    (hpos : ∀ ℓ ∈ Set.Ioi (0 : ℝ), 0 < A ℓ)
    (hlog : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (Real.log ∘ A))
    (hc1 : ContDiffOn ℝ 1 A (Set.Ioi (0 : ℝ)))
    (hanti : AntitoneOn A (Set.Ioi (0 : ℝ)))
    (hnonconst : ¬ ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), A x = A y) :
    ∃! ℓ_star ∈ Set.Ioi (0 : ℝ), IsMaxOn (rescaledEff A B C) (Set.Ioi (0 : ℝ)) ℓ_star := by
  obtain ⟨ℓ_star, ⟨hmem, hmax⟩, huniq⟩ :=
    existsUnique_max_mul_logConcave (by norm_num : (0 : ℝ) < 2) hpos hlog hc1 hanti hnonconst
  refine ⟨ℓ_star, ⟨hmem, fun ℓ hℓ ↦ ?_⟩, fun ℓ' ⟨hmem', hmax'⟩ ↦ ?_⟩
  · change rescaledEff A B C ℓ ≤ rescaledEff A B C ℓ_star
    rw [rescaledEff_rev (hrev ℓ hℓ), rescaledEff_rev (hrev ℓ_star hmem)]
    exact hmax hℓ
  · refine huniq ℓ' ⟨hmem', fun ℓ hℓ ↦ ?_⟩
    have hle : rescaledEff A B C ℓ ≤ rescaledEff A B C ℓ' := hmax' hℓ
    rwa [rescaledEff_rev (hrev ℓ hℓ), rescaledEff_rev (hrev ℓ' hmem')] at hle

/-- In the reversible log-concave regime, any positive maximizer `\ell_*` of `rescaledEff` is a
strict global maximizer on `(0, \infty)` and satisfies
`-\mathrm{deriv} (\log \circ A) \ell_* = 2 / \ell_*`. -/
theorem isStrictMaxOn_rescaledEff_rev
    {A B C : ℝ → ℝ}
    (hrev : ∀ ℓ ∈ Set.Ioi (0 : ℝ), B ℓ = A ℓ)
    (hpos : ∀ ℓ ∈ Set.Ioi (0 : ℝ), 0 < A ℓ)
    (hlog : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (Real.log ∘ A))
    (hc1 : ContDiffOn ℝ 1 A (Set.Ioi (0 : ℝ)))
    (hanti : AntitoneOn A (Set.Ioi (0 : ℝ)))
    (hnonconst : ¬ ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), A x = A y)
    {ℓ_star : ℝ} (hmem : ℓ_star ∈ Set.Ioi (0 : ℝ))
    (hmax : IsMaxOn (rescaledEff A B C) (Set.Ioi (0 : ℝ)) ℓ_star) :
    (∀ ℓ ∈ Set.Ioi (0 : ℝ), ℓ ≠ ℓ_star →
      rescaledEff A B C ℓ < rescaledEff A B C ℓ_star) ∧
      -deriv (Real.log ∘ A) ℓ_star = 2 / ℓ_star := by
  have hmax' : IsMaxOn (fun ℓ ↦ 2 * ℓ ^ 2 * A ℓ) (Set.Ioi (0 : ℝ)) ℓ_star := by
    intro ℓ hℓ
    have h1 : rescaledEff A B C ℓ ≤ rescaledEff A B C ℓ_star := hmax hℓ
    rwa [rescaledEff_rev (hrev ℓ hℓ), rescaledEff_rev (hrev ℓ_star hmem)] at h1
  obtain ⟨hstrict, heq⟩ := isStrictMaxOn_mul_logConcave (by norm_num : (0 : ℝ) < 2)
    hpos hlog hc1 hanti hnonconst hmem hmax'
  refine ⟨fun ℓ hℓ hne ↦ ?_, heq⟩
  rw [rescaledEff_rev (hrev ℓ hℓ), rescaledEff_rev (hrev ℓ_star hmem)]
  exact hstrict ℓ hℓ hne

end ReversibleMaximization

section NonReversibleMaximization

private lemma exists_isMaxOn_Ioi_of_tendsto_zero
    {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi (0 : ℝ)))
    (hf_nonneg : ∀ ℓ ∈ Set.Ioi (0 : ℝ), 0 ≤ f ℓ)
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hf_top : Tendsto f atTop (𝓝 0)) :
    ∃ ℓ_star ∈ Set.Ioi (0 : ℝ), IsMaxOn f (Set.Ioi (0 : ℝ)) ℓ_star := by
  by_cases hall : ∀ ℓ ∈ Set.Ioi (0 : ℝ), f ℓ = 0
  · refine ⟨1, by norm_num, fun ℓ hℓ ↦ ?_⟩
    change f ℓ ≤ f 1
    have h1 : f 1 = 0 := hall 1 (by norm_num)
    rw [hall ℓ hℓ, h1]
  · push Not at hall
    obtain ⟨ℓ₀, hℓ₀, hne⟩ := hall
    have hm : 0 < f ℓ₀ := lt_of_le_of_ne (hf_nonneg ℓ₀ hℓ₀) hne.symm
    have hev_zero : ∀ᶠ ℓ in 𝓝[>] 0, f ℓ < f ℓ₀ := hf_zero (Iio_mem_nhds hm)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_zero
    obtain ⟨δ, hδ, hδ_lt⟩ := hev_zero
    have hev_top : ∀ᶠ ℓ in atTop, f ℓ < f ℓ₀ := hf_top (Iio_mem_nhds hm)
    rw [eventually_atTop] at hev_top
    obtain ⟨R, hR_lt⟩ := hev_top
    let a : ℝ := min (ℓ₀ / 2) (δ / 2)
    let b : ℝ := max (ℓ₀ + 1) R
    have ha_pos : 0 < a := lt_min (half_pos hℓ₀) (half_pos hδ)
    have ha_lt : a < ℓ₀ := (min_le_left _ _).trans_lt (half_lt_self hℓ₀)
    have hℓ₀_lt : ℓ₀ < b := (lt_add_one ℓ₀).trans_le (le_max_left _ _)
    have hIcc_sub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun z hz ↦ lt_of_lt_of_le ha_pos hz.1
    obtain ⟨ℓ_star, hℓ_star_mem, hmax_Icc⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨ℓ₀, ha_lt.le, hℓ₀_lt.le⟩ (hf_cont.mono hIcc_sub)
    have hm_le : f ℓ₀ ≤ f ℓ_star := hmax_Icc ⟨ha_lt.le, hℓ₀_lt.le⟩
    refine ⟨ℓ_star, hIcc_sub hℓ_star_mem, fun ℓ hℓ ↦ ?_⟩
    rcases le_or_gt ℓ a with hle_a | hgt_a
    · have hdist : dist ℓ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hℓ]
        exact hle_a.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
      exact (hδ_lt hdist hℓ).le.trans hm_le
    · rcases le_or_gt ℓ b with hle_b | hgt_b
      · exact hmax_Icc ⟨hgt_a.le, hle_b⟩
      · have hR_le : R ≤ ℓ := (le_max_right _ _).trans hgt_b.le
        exact (hR_lt ℓ hR_le).le.trans hm_le

/-- Existence of a positive global maximizer of `rescaledEff` in the maximally non-reversible
regime (`B \ell = 0`, `A \ell + B \ell + C \ell = 1`) when `A` is continuous on `(0, \infty)`,
`\lim_{\ell \searrow 0} \log (1 - A \ell) / \log \ell < 2`, and
`\lim_{\ell \to \infty} \ell ^ 2 * A \ell = 0`. -/
theorem exists_max_rescaledEff_nonrev
    {A B C : ℝ → ℝ}
    (hnonrev : ∀ ℓ ∈ Set.Ioi (0 : ℝ),
      B ℓ = 0 ∧ 0 ≤ A ℓ ∧ 0 < C ℓ ∧ A ℓ + B ℓ + C ℓ = 1)
    (hcont : ContinuousOn A (Set.Ioi (0 : ℝ)))
    (hzero : ∃ L < (2 : ℝ),
      Filter.Tendsto (fun ℓ ↦ Real.log (1 - A ℓ) / Real.log ℓ) (𝓝[>] 0) (𝓝 L))
    (hatTop : Filter.Tendsto (fun ℓ ↦ ℓ ^ 2 * A ℓ) Filter.atTop (𝓝 0)) :
    ∃ ℓ_star ∈ Set.Ioi (0 : ℝ), IsMaxOn (rescaledEff A B C) (Set.Ioi (0 : ℝ)) ℓ_star := by
  have heff_eq :
      Set.EqOn (rescaledEff A B C) (fun ℓ ↦ ℓ ^ 2 * A ℓ / (1 - A ℓ)) (Set.Ioi (0 : ℝ)) := by
    intro ℓ hℓ
    obtain ⟨hB, _, hC, hsum⟩ := hnonrev ℓ hℓ
    exact rescaledEff_nonrev hB hsum hC.ne'
  have h1A_pos : ∀ ℓ ∈ Set.Ioi (0 : ℝ), 0 < 1 - A ℓ := by
    intro ℓ hℓ
    obtain ⟨hB, _, hC, hsum⟩ := hnonrev ℓ hℓ
    linarith
  have heff_cont : ContinuousOn (rescaledEff A B C) (Set.Ioi (0 : ℝ)) := by
    have hnum : ContinuousOn (fun ℓ : ℝ ↦ ℓ ^ 2 * A ℓ) (Set.Ioi (0 : ℝ)) :=
      (continuousOn_pow 2).mul hcont
    have hden : ContinuousOn (fun ℓ : ℝ ↦ 1 - A ℓ) (Set.Ioi (0 : ℝ)) :=
      continuousOn_const.sub hcont
    exact (hnum.div hden (fun ℓ hℓ ↦ (h1A_pos ℓ hℓ).ne')).congr heff_eq
  have heff_nonneg : ∀ ℓ ∈ Set.Ioi (0 : ℝ), 0 ≤ rescaledEff A B C ℓ := by
    intro ℓ hℓ
    obtain ⟨hB, hA, hC, _⟩ := hnonrev ℓ hℓ
    rw [rescaledEff_apply]
    exact mul_nonneg (sq_nonneg ℓ) (rescaledVolatility_nonneg hA (by rw [hB]) hC)
  have heff_zero : Tendsto (rescaledEff A B C) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨L, hL, hlim⟩ := hzero
    let η : ℝ := (L + 2) / 2
    have hLη : L < η := by dsimp only [η]; linarith
    have hη2 : η < 2 := by dsimp only [η]; linarith
    have hev_ratio : ∀ᶠ ℓ in 𝓝[>] 0, Real.log (1 - A ℓ) / Real.log ℓ < η :=
      hlim (Iio_mem_nhds hLη)
    have hev_Ioo : ∀ᶠ ℓ in 𝓝[>] 0, ℓ ∈ Set.Ioo (0 : ℝ) 1 :=
      inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (Iio_mem_nhds zero_lt_one)
    have hev_nonneg : ∀ᶠ ℓ in 𝓝[>] 0, 0 ≤ rescaledEff A B C ℓ := by
      filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
      exact heff_nonneg ℓ hℓ
    have hev_le : ∀ᶠ ℓ in 𝓝[>] 0, rescaledEff A B C ℓ ≤ ℓ ^ (2 - η) := by
      filter_upwards [hev_ratio, hev_Ioo] with ℓ hratio ⟨hℓ0, hℓ1⟩
      obtain ⟨hB, _, hC, hsum⟩ := hnonrev ℓ hℓ0
      have h1A : 0 < 1 - A ℓ := by linarith
      have hA1 : A ℓ ≤ 1 := by linarith
      have hlog_neg : Real.log ℓ < 0 := Real.log_neg hℓ0 hℓ1
      have hlog_lt : Real.log (ℓ ^ η) < Real.log (1 - A ℓ) := by
        rw [Real.log_rpow hℓ0]
        exact (div_lt_iff_of_neg hlog_neg).mp hratio
      have hrpow_lt : ℓ ^ η < 1 - A ℓ :=
        (Real.log_lt_log_iff (Real.rpow_pos_of_pos hℓ0 η) h1A).mp hlog_lt
      rw [rescaledEff_nonrev hB hsum hC.ne']
      have hnum_le : ℓ ^ 2 * A ℓ ≤ ℓ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hA1 (sq_nonneg ℓ)
      have hdiv_le : ℓ ^ 2 * A ℓ / (1 - A ℓ) ≤ ℓ ^ 2 * 1 / ℓ ^ η :=
        div_le_div₀ (mul_nonneg (sq_nonneg ℓ) zero_le_one) hnum_le
          (Real.rpow_pos_of_pos hℓ0 η) hrpow_lt.le
      refine hdiv_le.trans_eq ?_
      rw [mul_one, ← Real.rpow_two ℓ, ← Real.rpow_sub hℓ0]
    have hrpow_tendsto : Tendsto (fun ℓ : ℝ ↦ ℓ ^ (2 - η)) (𝓝[>] 0) (𝓝 0) := by
      have h2η_pos : 0 < 2 - η := sub_pos.mpr hη2
      have hc : ContinuousWithinAt (fun x : ℝ ↦ x ^ (2 - η)) (Set.Ioi 0) 0 :=
        (Real.continuousAt_rpow_const 0 (2 - η) (Or.inr h2η_pos.le)).continuousWithinAt
      simpa [Real.zero_rpow h2η_pos.ne'] using hc.tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hrpow_tendsto hev_nonneg hev_le
  have heff_top : Tendsto (rescaledEff A B C) atTop (𝓝 0) := by
    have hA_top : Tendsto A atTop (𝓝 0) := by
      have hev_nonneg : ∀ᶠ ℓ in atTop, 0 ≤ A ℓ := by
        filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
        exact (hnonrev ℓ hℓ).2.1
      have hev_le : ∀ᶠ ℓ in atTop, A ℓ ≤ ℓ ^ 2 * A ℓ := by
        filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
        have hA0 : 0 ≤ A ℓ := (hnonrev ℓ (lt_of_lt_of_le zero_lt_one hℓ)).2.1
        have hsq : 1 ≤ ℓ ^ 2 := by nlinarith
        nlinarith
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hatTop hev_nonneg hev_le
    have hratio_top : Tendsto (fun ℓ : ℝ ↦ ℓ ^ 2 * A ℓ / (1 - A ℓ)) atTop (𝓝 (0 / (1 - 0))) :=
      hatTop.div (tendsto_const_nhds.sub hA_top) (by norm_num)
    rw [sub_zero, zero_div] at hratio_top
    refine hratio_top.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
    exact (heff_eq hℓ).symm
  exact exists_isMaxOn_Ioi_of_tendsto_zero heff_cont heff_nonneg heff_zero heff_top

end NonReversibleMaximization

section BenchmarkWitnesses

/-- Benchmark instantiation of the reversible log-concave maximization theorem for
`A \ell = \exp (-\ell)`: `rescaledEff` has a unique positive maximizer on `(0, \infty)`. -/
theorem existsUnique_max_rescaledEff_rev_exp :
    ∃! ℓ_star ∈ Set.Ioi (0 : ℝ),
      IsMaxOn (rescaledEff (fun ℓ ↦ Real.exp (-ℓ)) (fun ℓ ↦ Real.exp (-ℓ))
        (fun ℓ ↦ 1 - 2 * Real.exp (-ℓ))) (Set.Ioi (0 : ℝ)) ℓ_star := by
  let A : ℝ → ℝ := fun ℓ ↦ Real.exp (-ℓ)
  refine existsUnique_max_rescaledEff_rev
    (fun _ _ ↦ rfl)
    (fun ℓ _ ↦ Real.exp_pos (-ℓ))
    ?_ ?_ ?_ ?_
  · have hcomp : Real.log ∘ A = fun ℓ ↦ -ℓ := by
      ext ℓ
      exact Real.log_exp (-ℓ)
    rw [hcomp]
    exact (convexOn_id (convex_Ioi 0)).neg
  · exact (Real.contDiff_exp.comp contDiff_neg).contDiffOn
  · intro x _ y _ hxy
    exact Real.exp_le_exp.mpr (neg_le_neg hxy)
  · intro hall
    have h12 := hall 1 (by norm_num) 2 (by norm_num)
    have hneg : (-1 : ℝ) = -2 := Real.exp_injective h12
    linarith

/-- For `A \ell = \exp (-\ell)` in the reversible regime, the unique positive global maximizer of
`rescaledEff` is `\ell_* = 2`. -/
theorem isMaxOn_rescaledEff_rev_exp_two :
    IsMaxOn (rescaledEff (fun ℓ ↦ Real.exp (-ℓ)) (fun ℓ ↦ Real.exp (-ℓ))
      (fun ℓ ↦ 1 - 2 * Real.exp (-ℓ))) (Set.Ioi (0 : ℝ)) 2 := by
  let A : ℝ → ℝ := fun ℓ ↦ Real.exp (-ℓ)
  have hcomp : Real.log ∘ A = fun ℓ ↦ -ℓ := by
    ext ℓ
    exact Real.log_exp (-ℓ)
  obtain ⟨ℓ_star, ⟨hmem, hmax⟩, _⟩ := existsUnique_max_rescaledEff_rev_exp
  have hderiv_eq : -deriv (Real.log ∘ A) ℓ_star = 2 / ℓ_star := by
    refine (isStrictMaxOn_rescaledEff_rev
      (fun _ _ ↦ rfl)
      (fun ℓ _ ↦ Real.exp_pos (-ℓ))
      (by rw [hcomp]; exact (convexOn_id (convex_Ioi 0)).neg)
      (Real.contDiff_exp.comp contDiff_neg).contDiffOn
      (fun x _ y _ hxy ↦ Real.exp_le_exp.mpr (neg_le_neg hxy))
      (fun hall ↦ by
        have h12 := hall 1 (by norm_num) 2 (by norm_num)
        have hneg : (-1 : ℝ) = -2 := Real.exp_injective h12
        linarith)
      hmem hmax).2
  have hd : deriv (Real.log ∘ A) ℓ_star = -1 := by
    rw [hcomp]
    simp
  rw [hd] at hderiv_eq
  have hℓ_ne : ℓ_star ≠ 0 := hmem.ne'
  have h2 : ℓ_star = 2 := by
    field_simp at hderiv_eq
    linarith
  subst h2
  exact hmax

/-- Benchmark instantiation of the non-reversible maximization theorem for `A \ell = \exp (-\ell)`:
`rescaledEff` attains a positive global maximum on `(0, \infty)`. -/
theorem exists_max_rescaledEff_nonrev_exp :
    ∃ ℓ_star ∈ Set.Ioi (0 : ℝ),
      IsMaxOn (rescaledEff (fun ℓ ↦ Real.exp (-ℓ)) (fun _ ↦ 0)
        (fun ℓ ↦ 1 - Real.exp (-ℓ))) (Set.Ioi (0 : ℝ)) ℓ_star := by
  let A : ℝ → ℝ := fun ℓ ↦ Real.exp (-ℓ)
  refine exists_max_rescaledEff_nonrev ?_ ?_ ?_ ?_
  · intro ℓ hℓ
    rw [Set.mem_Ioi] at hℓ
    have hexp_pos : 0 < Real.exp (-ℓ) := Real.exp_pos (-ℓ)
    have hexp_lt : Real.exp (-ℓ) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hℓ)
    refine ⟨rfl, hexp_pos.le, sub_pos.mpr hexp_lt, ?_⟩
    simp
  · exact (Real.continuous_exp.comp continuous_neg).continuousOn
  · refine ⟨1, by norm_num, ?_⟩
    have hev_Ioo : ∀ᶠ ℓ in 𝓝[>] 0, ℓ ∈ Set.Ioo (0 : ℝ) 1 :=
      inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (Iio_mem_nhds zero_lt_one)
    have hev_lower : ∀ᶠ ℓ in 𝓝[>] 0, (1 : ℝ) ≤ Real.log (1 - Real.exp (-ℓ)) / Real.log ℓ := by
      filter_upwards [hev_Ioo] with ℓ ⟨hℓ0, hℓ1⟩
      have h1 : 1 - Real.exp (-ℓ) ≤ ℓ := by
        linarith [Real.add_one_le_exp (-ℓ)]
      have hpos : 0 < 1 - Real.exp (-ℓ) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hℓ0))
      have hlog_le : Real.log (1 - Real.exp (-ℓ)) ≤ Real.log ℓ :=
        Real.log_le_log hpos h1
      have hlog_neg : Real.log ℓ < 0 := Real.log_neg hℓ0 hℓ1
      exact (le_div_iff_of_neg hlog_neg).mpr (by simpa using hlog_le)
    have hev_upper : ∀ᶠ ℓ in 𝓝[>] 0,
        Real.log (1 - Real.exp (-ℓ)) / Real.log ℓ ≤ 1 - Real.log (1 + ℓ) / Real.log ℓ := by
      filter_upwards [hev_Ioo] with ℓ ⟨hℓ0, hℓ1⟩
      have h1ℓ : 0 < 1 + ℓ := by linarith
      have hexp_ge : 1 + ℓ ≤ Real.exp ℓ := by linarith [Real.add_one_le_exp ℓ]
      have hinv_le : Real.exp (-ℓ) ≤ 1 / (1 + ℓ) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ h1ℓ hexp_ge
      have hsub_ge : ℓ / (1 + ℓ) ≤ 1 - Real.exp (-ℓ) := by
        have hcalc : 1 - 1 / (1 + ℓ) = ℓ / (1 + ℓ) := by
          field_simp
          ring
        linarith
      have hlog_ge : Real.log ℓ - Real.log (1 + ℓ) ≤ Real.log (1 - Real.exp (-ℓ)) := by
        rw [← Real.log_div hℓ0.ne' h1ℓ.ne']
        exact Real.log_le_log (div_pos hℓ0 h1ℓ) hsub_ge
      have hlog_neg : Real.log ℓ < 0 := Real.log_neg hℓ0 hℓ1
      rw [div_le_iff_of_neg hlog_neg]
      have hmul :
          (1 - Real.log (1 + ℓ) / Real.log ℓ) * Real.log ℓ = Real.log ℓ - Real.log (1 + ℓ) := by
        field_simp [hlog_neg.ne]
      linarith
    have hupper_tendsto :
        Tendsto (fun ℓ : ℝ ↦ 1 - Real.log (1 + ℓ) / Real.log ℓ) (𝓝[>] 0) (𝓝 1) := by
      have hnum : Tendsto (fun ℓ : ℝ ↦ Real.log (1 + ℓ)) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun ℓ : ℝ ↦ Real.log (1 + ℓ)) 0 :=
          ((continuousAt_const.add continuousAt_id).log (by norm_num))
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hdiv : Tendsto (fun ℓ : ℝ ↦ Real.log (1 + ℓ) / Real.log ℓ) (𝓝[>] 0) (𝓝 0) :=
        hnum.div_atBot Real.tendsto_log_nhdsGT_zero
      simpa using tendsto_const_nhds.sub hdiv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hupper_tendsto hev_lower hev_upper
  · simpa [A, mul_comm] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2

end BenchmarkWitnesses

end Papers.arxiv_2501_16506

end
