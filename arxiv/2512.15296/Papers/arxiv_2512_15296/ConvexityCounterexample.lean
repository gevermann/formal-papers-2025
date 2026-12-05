module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Ceci, Luca Semerari, "Explicit
   Solution to a government debt reduction problem: a stochastic control approach",
   arXiv:2512.15296 (v1), https://arxiv.org/abs/2512.15296. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15296.ValueFunction

import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Non-Convexity Counterexample for Proposition 2.6(iv)

This module formalizes an explicit Wiener-space counterexample showing that Proposition 2.6(iv)
(`\label{p31}`, lines 388–391) of Ceci and Semerari (`arXiv:2512.15296v1`) does not hold in
general without additional assumptions:

* While `x ↦ J(x, u)` is convex for each fixed admissible policy `u ∈ 𝒰`
  (`costFunctional_separable_convexOn`, Eq. `\eqref{ineq:Jconv}`), the infimum
  `v(x) = inf_{u ∈ 𝒰} J(x, u)` can be strictly non-convex even when `h(x) = x` is linear and
  convex.
* On canonical Wiener space `Ω = ℕ → C([0, 1], ℝ)` with parameters `r = 1 / 2`, `σ = 1`,
  `U₁ = U₂ = 1`, `g ≡ 0`, `k = 1`, `λ = 3`, and `h(x) = x`, all hypotheses of Proposition 2.6
  hold, yet `v(1019 / 200) ≥ 3257 / 2400 > 2503 / 2100 ≥ (1 / 20) v(100) + (19 / 20) v(1 / 10)`.

## Main declarations

* `Papers.arxiv_2512_15296.not_valueFunction_convexOn_of_brownian`
* `Papers.arxiv_2512_15296.not_valueFunction_convexOn_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2512.15296v1`):
  * Proposition 2.6(iv) (`\label{p31}`, lines 388–391 and lines 451–490): counterexample to
    convexity of `v(x) = inf_{u ∈ 𝒰} J(x, u)`.

## Formalization notes

* In `arXiv:2512.15296v1`, Proposition 2.6(iv) (lines 388–391) concludes convexity of `v(x)` on
  `(0, ∞)` from convexity of `x ↦ J(x, u)` (`\eqref{ineq:Jconv}`) via the reversed infimum
  inequality `inf_u (θ J(x, u) + (1 - θ) J(x', u)) ≤ θ inf_u J(x, u) + (1 - θ) inf_u J(x', u)`
  (lines 476–482). `not_valueFunction_convexOn_of_brownian` and
  `not_valueFunction_convexOn_counterexample` construct an explicit counterexample across all
  filtered Brownian spaces satisfying all standing hypotheses of Proposition 2.6 where `v` is not
  convex.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2512_15296

/-- **Universal-filtration counterexample for Proposition 2.6(iv)** (`\label{p31}`, lines 388–391):
On any filtered probability space `(Ω, ℱ, P)` carrying a predictable pre-Brownian motion `W`
(including complete and right-continuous filtrations), with `r = 1 / 2, σ = 1, U₁ = U₂ = 1, g ≡ 0,
k = 1, λ = 3`, and convex linear disutility `h(x) = x`, the value function satisfies
`v(1019 / 200) ≥ 3257 / 2400 > 2503 / 2100 ≥ (1 / 20) v(100) + (19 / 20) v(1 / 10)`,
so `v` is not convex on `(0, ∞)`. -/
theorem not_valueFunction_convexOn_of_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_pred : IsStronglyPredictable ℱ W) :
    ¬ ConvexOn ℝ (Ioi (0 : ℝ))
      (valueFunction ℱ W P (1 / 2) 1 1 1 (fun _ ↦ 0) (fun y v ↦ y + 1 * v) 3) := by
  intro hconv_v
  have hg : IsBoundedGrowthRate 1 1 (fun _ ↦ (0 : ℝ)) (-1) 1 :=
    ⟨measurable_const, by norm_num, by norm_num, fun u _ ↦ ⟨by norm_num, by norm_num⟩⟩
  let f : ℝ → ℝ → ℝ := fun y v ↦ y + 1 * v
  have hf : HasPolynomialCostBound 1 1 2 1 f := by
    refine ⟨measurable_fst.add (measurable_const.mul measurable_snd), fun x hx u hu ↦ ?_⟩
    rw [Real.rpow_one]
    have habs : |x + 1 * u| ≤ x + 1 := by
      rw [abs_le]
      constructor <;> linarith [hu.1, hu.2]
    linarith
  have hlam : growthRateUpperBound (1 / 2) 1 1 (-1) 1 < 3 := by
    rw [growthRateUpperBound_def]
    norm_num
  have hconst_eval (x c : ℝ) (hx : 0 < x) (hc : c ∈ Icc (-1 : ℝ) 1) (hmu : 1 / 2 - c < 3) :
      costFunctional W P (1 / 2) 1 (fun _ ↦ 0) f 3 x (fun _ _ ↦ c) =
        x / (3 - (1 / 2 - c)) + c / 3 := by
    have hu_adm : IsAdmissiblePolicy ℱ 1 1 (fun _ _ ↦ c) := isAdmissiblePolicy_const ℱ hc
    have hint := integrable_discounted_cost hW hW_pred (by norm_num) hg
      (by norm_num : (0 : ℝ) < 2) (le_rfl : (1 : ℝ) ≤ 1) hf (by norm_num) hlam hx hu_adm
    rw [costFunctional_def, ← integral_prod_symm (fun p : ℝ × Ω ↦
      Real.exp (-3 * p.1) *
        f (debtRatio W (1 / 2) 1 (fun _ ↦ 0) x (fun _ _ ↦ c) p.1.toNNReal p.2) c) hint,
      integral_prod _ hint]
    have hinner (t : ℝ) (ht : 0 < t) :
        (∫ ω, Real.exp (-3 * t) *
          f (debtRatio W (1 / 2) 1 (fun _ ↦ 0) x (fun _ _ ↦ c) t.toNNReal ω) c ∂P) =
          Real.exp (-3 * t) * (x * Real.exp ((1 / 2 - c) * t) + c) := by
      have ht_nn : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
      simp_rw [debtRatio_const_control_eq_gbm, f, sub_zero, one_mul]
      rw [integral_const_mul,
        integral_add (hW.integrable_geometricBrownianMotion x (1 / 2 - c) 1 t.toNNReal)
          (integrable_const c),
        hW.integral_geometricBrownianMotion, integral_const, probReal_univ, one_smul, ht_nn]
    have houter_eq : (∫ t in Ioi (0 : ℝ), ∫ ω, Real.exp (-3 * t) *
          f (debtRatio W (1 / 2) 1 (fun _ ↦ 0) x (fun _ _ ↦ c) t.toNNReal ω) c ∂P) =
        ∫ t in Ioi (0 : ℝ), (x * Real.exp (-(3 - (1 / 2 - c)) * t) + c * Real.exp (-3 * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [hinner t ht]
      have hexp_mul : Real.exp (-3 * t) * (x * Real.exp ((1 / 2 - c) * t) + c) =
          x * (Real.exp (-3 * t) * Real.exp ((1 / 2 - c) * t)) + c * Real.exp (-3 * t) := by ring
      rw [hexp_mul, ← Real.exp_add]
      congr 2
      ring_nf
    rw [houter_eq]
    have hi1 : IntegrableOn (fun t : ℝ ↦ x * Real.exp (-(3 - (1 / 2 - c)) * t)) (Ioi (0 : ℝ)) :=
      (exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hmu)).const_mul x
    have hi2 : IntegrableOn (fun t : ℝ ↦ c * Real.exp (-3 * t)) (Ioi (0 : ℝ)) :=
      (exp_neg_integrableOn_Ioi 0 (by norm_num)).const_mul c
    have hint_mu : (∫ a in Ioi (0 : ℝ), Real.exp (-(3 - (1 / 2 - c)) * a)) =
        1 / (3 - (1 / 2 - c)) := by
      have h0 := integral_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 1) (sub_pos.mpr hmu)
      simp only [Real.rpow_one, div_one, Real.rpow_neg_one, one_div] at h0 ⊢
      simp_rw [neg_mul] at h0 ⊢
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, mul_one] at h0
      exact h0
    have hint_3 : (∫ a in Ioi (0 : ℝ), Real.exp (-3 * a)) = 1 / 3 := by
      have h0 := integral_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3)
      simp only [Real.rpow_one, div_one, Real.rpow_neg_one, one_div] at h0 ⊢
      simp_rw [neg_mul] at h0 ⊢
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, mul_one] at h0
      exact h0
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, hint_mu, hint_3]
    ring
  have hv100 : valueFunction ℱ W P (1 / 2) 1 1 1 (fun _ ↦ 0) f 3 100 ≤ 607 / 21 := by
    have hle : valueFunction ℱ W P (1 / 2) 1 1 1 (fun _ ↦ 0) f 3 100 ≤
        costFunctional W P (1 / 2) 1 (fun _ ↦ 0) f 3 100 (fun _ _ ↦ 1) :=
      csInf_le (bddBelow_costFunctional_image (m := 1) hW hW_pred (by norm_num) hg
        (by norm_num : (0 : ℝ) < 2) (le_rfl : (1 : ℝ) ≤ 1) hf (by norm_num) hlam
        (by norm_num : (0 : ℝ) < 100))
        ⟨fun _ _ ↦ (1 : ℝ), isAdmissiblePolicy_const ℱ (by norm_num), rfl⟩
    have hev := hconst_eval 100 1 (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hv_small : valueFunction ℱ W P (1 / 2) 1 1 1 (fun _ ↦ 0) f 3 (1 / 10) ≤ -(4 / 15) := by
    have hle : valueFunction ℱ W P (1 / 2) 1 1 1 (fun _ ↦ 0) f 3 (1 / 10) ≤
        costFunctional W P (1 / 2) 1 (fun _ ↦ 0) f 3 (1 / 10) (fun _ _ ↦ -1) :=
      csInf_le (bddBelow_costFunctional_image (m := 1) hW hW_pred (by norm_num) hg
        (by norm_num : (0 : ℝ) < 2) (le_rfl : (1 : ℝ) ≤ 1) hf (by norm_num) hlam
        (by norm_num : (0 : ℝ) < 1 / 10))
        ⟨fun _ _ ↦ (-1 : ℝ), isAdmissiblePolicy_const ℱ (by norm_num), rfl⟩
    have hev := hconst_eval (1 / 10) (-1) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hv_mid : (3257 : ℝ) / 2400 ≤
      valueFunction ℱ W P (1 / 2) 1 1 1 (fun _ ↦ 0) f 3 (1019 / 200) := by
    rw [valueFunction_def]
    refine le_csInf ⟨_, ⟨0, isAdmissiblePolicy_zero ℱ zero_lt_one zero_lt_one, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    let x₀ : ℝ := 1019 / 200
    have hx₀ : 0 < x₀ := by norm_num
    have hint := integrable_discounted_cost hW hW_pred (by norm_num) hg
      (by norm_num : (0 : ℝ) < 2) (le_rfl : (1 : ℝ) ≤ 1) hf (by norm_num) hlam hx₀ hu
    rw [costFunctional_def, ← integral_prod_symm (fun p : ℝ × Ω ↦
      Real.exp (-3 * p.1) *
        f (debtRatio W (1 / 2) 1 (fun _ ↦ 0) x₀ u p.1.toNNReal p.2) (u p.1.toNNReal p.2)) hint,
      integral_prod _ hint]
    have hu_meas (s : ℝ≥0) : Measurable (fun ω ↦ u s ω) :=
      (hu.1.mono ℱ.predictable_le_prod).measurable.comp (measurable_const.prodMk measurable_id)
    have hu_int (s : ℝ≥0) : Integrable (fun ω ↦ u s ω) P :=
      Integrable.of_bound (hu_meas s).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hu.2 s ω).1, (hu.2 s ω).2])
    have hu_prod_int (t : ℝ) (ht : 0 < t) :
        Integrable (Function.uncurry fun (s : ℝ) (ω : Ω) ↦ u s.toNNReal ω)
          ((volume.restrict (Ioc (0 : ℝ) t)).prod P) := by
      have hm_prod : Measurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) :=
        (hu.1.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_real_toNNReal.comp measurable_fst |>.prodMk measurable_snd)
      have hfin : IsFiniteMeasure ((volume.restrict (Ioc (0 : ℝ) t)).prod P) := by
        have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) :=
          ⟨by simp [Real.volume_Ioc]⟩
        infer_instance
      exact Integrable.of_bound hm_prod.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ by
          change ‖u p.1.toNNReal p.2‖ ≤ 1
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [(hu.2 p.1.toNNReal p.2).1, (hu.2 p.1.toNNReal p.2).2])
    have hinner_ge (t : ℝ) (ht : 0 < t) :
        x₀ * ((1 + t) * Real.exp (-4 * t) -
          Real.exp (-4 * t) * ∫ s in Ioc (0 : ℝ) t, ∫ ω, u s.toNNReal ω ∂P) +
          Real.exp (-3 * t) * ∫ ω, u t.toNNReal ω ∂P ≤
        ∫ ω, Real.exp (-3 * t) *
          f (debtRatio W (1 / 2) 1 (fun _ ↦ 0) x₀ u t.toNNReal ω) (u t.toNNReal ω) ∂P := by
      have ht_nn : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
      have hW_int : Integrable (fun ω ↦ W t.toNNReal ω) P := hW.integrable_eval t.toNNReal
      have hW_mean : ∫ ω, W t.toNNReal ω ∂P = 0 := hW.integral_eval t.toNNReal
      have hI_int : Integrable (fun ω ↦ ∫ s in Ioc (0 : ℝ) t, u s.toNNReal ω) P :=
        (hu_prod_int t ht).integral_prod_right
      have hpoint (ω : Ω) :
          x₀ * (((1 + t - ∫ s in Ioc (0 : ℝ) t, u s.toNNReal ω) + W t.toNNReal ω) *
            Real.exp (-4 * t)) + Real.exp (-3 * t) * u t.toNNReal ω ≤
          Real.exp (-3 * t) *
            f (debtRatio W (1 / 2) 1 (fun _ ↦ 0) x₀ u t.toNNReal ω) (u t.toNNReal ω) := by
        rw [debtRatio_apply, ht_nn]
        dsimp [f]
        have htan := Real.add_one_le_exp
          ((t - ∫ s in Ioc (0 : ℝ) t, u s.toNNReal ω) + W t.toNNReal ω)
        have hexp_eq : Real.exp (-3 * t) *
            (x₀ * Real.exp ((∫ s in Ioc (0 : ℝ) t, (1 / 2 - 0 - u s.toNNReal ω)) -
              1 / 2 * 1 ^ 2 * t + 1 * W t.toNNReal ω)) =
            x₀ * (Real.exp ((t - ∫ s in Ioc (0 : ℝ) t, u s.toNNReal ω) + W t.toNNReal ω) *
              Real.exp (-4 * t)) := by
          have hint_split : (∫ s in Ioc (0 : ℝ) t, (1 / 2 - 0 - u s.toNNReal ω)) =
              (1 / 2) * t - ∫ s in Ioc (0 : ℝ) t, u s.toNNReal ω := by
            have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ)) (Ioc (0 : ℝ) t) :=
              integrableOn_const (by simp)
            have hu_slice : IntegrableOn (fun s : ℝ ↦ u s.toNNReal ω) (Ioc (0 : ℝ) t) := by
              refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (by simp)) ?_ ?_
              · exact ((hu.1.mono ℱ.predictable_le_prod).measurable.comp
                  (measurable_real_toNNReal.prodMk measurable_const)).aestronglyMeasurable
              · exact Filter.Eventually.of_forall fun s ↦ by
                  rw [Real.norm_eq_abs, abs_le]
                  constructor <;> linarith [(hu.2 s.toNNReal ω).1, (hu.2 s.toNNReal ω).2]
            have hsub_fn : (fun s : ℝ ↦ 1 / 2 - 0 - u s.toNNReal ω) =
                fun s : ℝ ↦ (1 / 2 : ℝ) - u s.toNNReal ω := by ext s; ring
            rw [hsub_fn, integral_sub hconst_int hu_slice, setIntegral_const, smul_eq_mul,
              Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht.le]
            ring
          rw [hint_split, mul_left_comm, ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
        have hlin : ((1 + t - ∫ s in Ioc (0 : ℝ) t, u s.toNNReal ω) + W t.toNNReal ω) *
            Real.exp (-4 * t) ≤
            Real.exp ((t - ∫ s in Ioc (0 : ℝ) t, u s.toNNReal ω) + W t.toNNReal ω) *
              Real.exp (-4 * t) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          linarith
        have hmul1 : Real.exp (-3 * t) *
            (x₀ * Real.exp ((∫ s in Ioc (0 : ℝ) t, (1 / 2 - 0 - u s.toNNReal ω)) -
              1 / 2 * 1 ^ 2 * t + 1 * W t.toNNReal ω) + 1 * u t.toNNReal ω) =
            Real.exp (-3 * t) *
              (x₀ * Real.exp ((∫ s in Ioc (0 : ℝ) t, (1 / 2 - 0 - u s.toNNReal ω)) -
                1 / 2 * 1 ^ 2 * t + 1 * W t.toNNReal ω)) +
              Real.exp (-3 * t) * u t.toNNReal ω := by ring
        rw [hmul1, hexp_eq]
        nlinarith
      have hsub_int : Integrable (fun ω ↦ 1 + t - ∫ s in Ioc (0 : ℝ) t, u s.toNNReal ω) P :=
        (integrable_const (1 + t)).sub hI_int
      have hlin_int : Integrable
          (fun ω ↦ (1 + t - ∫ s in Ioc (0 : ℝ) t, u s.toNNReal ω) + W t.toNNReal ω) P :=
        hsub_int.add hW_int
      have hdom_lhs₁ : Integrable (fun ω ↦
          x₀ * (((1 + t - ∫ s in Ioc (0 : ℝ) t, u s.toNNReal ω) + W t.toNNReal ω) *
            Real.exp (-4 * t))) P :=
        (hlin_int.mul_const (Real.exp (-4 * t))).const_mul x₀
      have hdom_lhs₂ : Integrable (fun ω ↦ Real.exp (-3 * t) * u t.toNNReal ω) P :=
        (hu_int t.toNNReal).const_mul (Real.exp (-3 * t))
      have hdom_lhs : Integrable (fun ω ↦
          x₀ * (((1 + t - ∫ s in Ioc (0 : ℝ) t, u s.toNNReal ω) + W t.toNNReal ω) *
            Real.exp (-4 * t)) + Real.exp (-3 * t) * u t.toNNReal ω) P :=
        hdom_lhs₁.add hdom_lhs₂
      have hdom_rhs : Integrable (fun ω ↦ Real.exp (-3 * t) *
          f (debtRatio W (1 / 2) 1 (fun _ ↦ 0) x₀ u t.toNNReal ω) (u t.toNNReal ω)) P := by
        have hdom_w : Integrable (fun ω ↦ Real.exp (-3 * t) *
            (2 * (1 + (debtRatio W (1 / 2) 1 (fun _ ↦ 0) x₀ u t.toNNReal ω) ^ (1 : ℝ)))) P :=
          ((integrable_const 1).add
            (integrable_debtRatio_rpow hW (by norm_num) hg hx₀ hu zero_lt_one t.toNNReal)).const_mul
            2 |>.const_mul (Real.exp (-3 * t))
        refine hdom_w.mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
        · exact ((measurable_discounted_cost hW_pred (1 / 2) 1 measurable_const hf.1 3 x₀ hu.1).comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left
            (hf.2 _ (debtRatio_pos W (1 / 2) 1 (fun _ ↦ 0) hx₀ u t.toNNReal ω) _
              (hu.2 t.toNNReal ω))
            (Real.exp_nonneg _)
      have hfub_u : (∫ ω, (∫ s in Ioc (0 : ℝ) t, u s.toNNReal ω) ∂P) =
          ∫ s in Ioc (0 : ℝ) t, ∫ ω, u s.toNNReal ω ∂P :=
        (integral_integral_swap (hu_prod_int t ht)).symm
      calc x₀ * ((1 + t) * Real.exp (-4 * t) -
            Real.exp (-4 * t) * ∫ s in Ioc (0 : ℝ) t, ∫ ω, u s.toNNReal ω ∂P) +
            Real.exp (-3 * t) * ∫ ω, u t.toNNReal ω ∂P
          = ∫ ω, (x₀ * (((1 + t - ∫ s in Ioc (0 : ℝ) t, u s.toNNReal ω) + W t.toNNReal ω) *
              Real.exp (-4 * t)) + Real.exp (-3 * t) * u t.toNNReal ω) ∂P := by
            rw [integral_add hdom_lhs₁ hdom_lhs₂,
              integral_const_mul, integral_mul_const,
              integral_add hsub_int hW_int,
              integral_sub (integrable_const (1 + t)) hI_int,
              integral_const, probReal_univ, one_smul, hW_mean, add_zero,
              integral_const_mul, hfub_u]
            ring
        _ ≤ ∫ ω, Real.exp (-3 * t) *
              f (debtRatio W (1 / 2) 1 (fun _ ↦ 0) x₀ u t.toNNReal ω) (u t.toNNReal ω) ∂P :=
            integral_mono hdom_lhs hdom_rhs hpoint
    -- Integrate over `t ∈ Ioi 0` and apply Fubini to `∫_0^∞ e^{-4t} (∫_0^t E[u_s] ds) dt`
    let mU : ℝ → ℝ := fun s ↦ ∫ ω, u s.toNNReal ω ∂P
    have hmU_meas : Measurable mU := by
      have hm_prod : Measurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) :=
        (hu.1.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_real_toNNReal.comp measurable_fst |>.prodMk measurable_snd)
      exact (StronglyMeasurable.integral_prod_right hm_prod.stronglyMeasurable).measurable
    have hmU_bounds (s : ℝ) : -1 ≤ mU s ∧ mU s ≤ 1 := by
      dsimp [mU]
      constructor
      · calc (-1 : ℝ) = ∫ _ : Ω, (-1 : ℝ) ∂P := by rw [integral_const, probReal_univ, one_smul]
          _ ≤ ∫ ω, u s.toNNReal ω ∂P :=
              integral_mono (integrable_const _) (hu_int s.toNNReal) fun ω ↦ (hu.2 s.toNNReal ω).1
      · calc ∫ ω, u s.toNNReal ω ∂P ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
              integral_mono (hu_int s.toNNReal) (integrable_const _) fun ω ↦ (hu.2 s.toNNReal ω).2
          _ = 1 := by rw [integral_const, probReal_univ, one_smul]
    have h_fubini_u :
        (∫ t in Ioi (0 : ℝ), Real.exp (-4 * t) * ∫ s in Ioc (0 : ℝ) t, mU s) =
          ∫ s in Ioi (0 : ℝ), (1 / 4) * Real.exp (-4 * s) * mU s := by
      let μ := volume.restrict (Ioi (0 : ℝ))
      let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | (0 : ℝ) < p.2 ∧ p.2 ≤ p.1}
      have hS : MeasurableSet S :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst)
      let gInd : ℝ × ℝ → ℝ := S.indicator (fun p : ℝ × ℝ ↦ Real.exp (-4 * p.1) * mU p.2)
      have hmeas_ind : Measurable gInd :=
        Measurable.indicator
          ((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
            (hmU_meas.comp measurable_snd)) hS
      have hgInd_slice (t : ℝ) :
          (fun s : ℝ ↦ gInd (t, s)) =
            (Ioc (0 : ℝ) t).indicator (fun s : ℝ ↦ Real.exp (-4 * t) * mU s) := by
        ext s
        simp [gInd, S, Set.indicator_apply, mem_Ioc]
      have hint_pair : Integrable gInd (μ.prod μ) := by
        rw [integrable_prod_iff hmeas_ind.aestronglyMeasurable]
        refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_, ?_⟩
        · rw [hgInd_slice t, integrable_indicator_iff measurableSet_Ioc]
          have hfin : IsFiniteMeasure (μ.restrict (Ioc (0 : ℝ) t)) :=
            ⟨by simp [μ, Real.volume_Ioc]⟩
          refine Integrable.of_bound
            ((measurable_const.mul hmU_meas).aestronglyMeasurable) (Real.exp (-4 * t))
            (Filter.Eventually.of_forall fun s ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have habs_m : |mU s| ≤ 1 := abs_le.mpr ⟨(hmU_bounds s).1, (hmU_bounds s).2⟩
          nlinarith [Real.exp_pos (-4 * t)]
        · have hdom_t : Integrable (fun t : ℝ ↦ t * Real.exp (-4 * t)) μ := by
            refine (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 3)).mono'
              ((measurable_id.mul (Real.measurable_exp.comp
                (measurable_const.mul measurable_id))).aestronglyMeasurable) ?_
            refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.le (Real.exp_nonneg _))]
            have ht_exp : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
            calc t * Real.exp (-4 * t)
                ≤ Real.exp t * Real.exp (-4 * t) :=
                  mul_le_mul_of_nonneg_right ht_exp (Real.exp_nonneg _)
              _ = Real.exp (-3 * t) := by rw [← Real.exp_add]; congr 1; ring
          refine hdom_t.mono' hmeas_ind.aestronglyMeasurable.norm.integral_prod_right' ?_
          refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
            show (fun y : ℝ ↦ ‖gInd (t, y)‖) =
              (Ioc (0 : ℝ) t).indicator (fun s : ℝ ↦ ‖Real.exp (-4 * t) * mU s‖) by
              ext y; rw [congr_fun (hgInd_slice t) y]
              by_cases hy : y ∈ Ioc (0 : ℝ) t <;> simp [hy],
            integral_indicator measurableSet_Ioc]
          have hconst_ioc : IntegrableOn (fun _ : ℝ ↦ Real.exp (-4 * t)) (Ioc (0 : ℝ) t) μ :=
            integrableOn_const (by simp [μ, Measure.restrict_apply measurableSet_Ioc])
          calc ∫ s in Ioc (0 : ℝ) t, ‖Real.exp (-4 * t) * mU s‖ ∂μ
              ≤ ∫ _ in Ioc (0 : ℝ) t, Real.exp (-4 * t) ∂μ := by
                refine setIntegral_mono_on ?_ hconst_ioc measurableSet_Ioc fun s _ ↦ ?_
                · have hfin : IsFiniteMeasure (μ.restrict (Ioc (0 : ℝ) t)) :=
                    ⟨by simp [μ, Real.volume_Ioc]⟩
                  refine Integrable.of_bound
                    ((measurable_const.mul hmU_meas).norm.aestronglyMeasurable)
                    (Real.exp (-4 * t)) (Filter.Eventually.of_forall fun s ↦ ?_)
                  rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_mul,
                    abs_of_pos (Real.exp_pos _)]
                  have habs_m : |mU s| ≤ 1 := abs_le.mpr ⟨(hmU_bounds s).1, (hmU_bounds s).2⟩
                  nlinarith [Real.exp_pos (-4 * t)]
                · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
                  have habs_m : |mU s| ≤ 1 := abs_le.mpr ⟨(hmU_bounds s).1, (hmU_bounds s).2⟩
                  nlinarith [Real.exp_pos (-4 * t)]
            _ = t * Real.exp (-4 * t) := by
                have hsub : Ioc (0 : ℝ) t ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
                rw [setIntegral_const, smul_eq_mul, Measure.real_def,
                  Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
                  Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht.le]
      have h1 : (∫ t in Ioi (0 : ℝ), Real.exp (-4 * t) * ∫ s in Ioc (0 : ℝ) t, mU s) =
          ∫ p, gInd p ∂(μ.prod μ) := by
        rw [integral_prod _ hint_pair]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [hgInd_slice t, integral_indicator measurableSet_Ioc,
          Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr (Ioc_subset_Ioi_self : Ioc (0 : ℝ) t ⊆ Ioi (0 : ℝ)),
          integral_const_mul]
      have h2 : (∫ p, gInd p ∂(μ.prod μ)) =
          ∫ s in Ioi (0 : ℝ), (1 / 4) * Real.exp (-4 * s) * mU s := by
        rw [integral_prod_symm _ hint_pair]
        refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
        have hind_swap : (fun t : ℝ ↦ gInd (t, s)) =
            Set.indicator (Ici s) (fun t ↦ Real.exp (-4 * t) * mU s) := by
          ext t
          simp only [gInd, S, Set.indicator_apply, mem_ofPred_eq, mem_Ici]
          by_cases hst : s ≤ t <;> simp [hs, hst]
        have heq_int_s : (∫ t in Ioi s, Real.exp (-4 * t)) = (1 / 4) * Real.exp (-4 * s) := by
          have h0 := integral_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 1)
            (by norm_num : (0 : ℝ) < 4)
          simp only [Real.rpow_one, div_one] at h0
          simp_rw [neg_mul] at h0 ⊢
          rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one] at h0
          norm_num at h0
          have hshift := integral_add_right_eq_self (μ := volume)
            (fun u : ℝ ↦ Set.indicator (Ioi (0 : ℝ)) (fun r ↦ Real.exp (-(4 * r))) u) (-s)
          have hlhs : (∫ u : ℝ, Set.indicator (Ioi (0 : ℝ))
              (fun r ↦ Real.exp (-(4 * r))) (u + -s)) =
              Real.exp (4 * s) * ∫ t in Ioi s, Real.exp (-(4 * t)) := by
            have hfn : (fun u : ℝ ↦ Set.indicator (Ioi (0 : ℝ))
                (fun r ↦ Real.exp (-(4 * r))) (u + -s)) =
                Set.indicator (Ioi s) (fun t ↦ Real.exp (4 * s) * Real.exp (-(4 * t))) := by
              ext t
              simp only [Set.indicator_apply, mem_Ioi]
              by_cases hst : s < t
              · have hpos : 0 < t + -s := by linarith
                rw [ite_eq_left hpos, ite_eq_left hst, ← Real.exp_add]
                congr 1; ring
              · have hle : ¬ (0 < t + -s) := by linarith
                simp [hle, hst]
            rw [hfn, integral_indicator measurableSet_Ioi, integral_const_mul]
          rw [hlhs, integral_indicator measurableSet_Ioi, h0] at hshift
          have hexp_inv : Real.exp (4 * s) * ((1 / 4) * Real.exp (-(4 * s))) = 1 / 4 := by
            calc Real.exp (4 * s) * ((1 / 4) * Real.exp (-(4 * s)))
                = (1 / 4) * (Real.exp (4 * s) * Real.exp (-(4 * s))) := by ring
              _ = (1 / 4) * Real.exp (4 * s + -(4 * s)) := by rw [← Real.exp_add]
              _ = 1 / 4 := by simp
          exact mul_left_cancel₀ (Real.exp_pos (4 * s)).ne' (hshift.trans hexp_inv.symm)
        rw [hind_swap, integral_indicator measurableSet_Ici,
          Measure.restrict_restrict measurableSet_Ici,
          Set.inter_eq_left.mpr (Ici_subset_Ioi.mpr hs),
          integral_mul_const, integral_Ici_eq_integral_Ioi, heq_int_s]
      exact h1.trans h2
    -- Combine the `t`-integrals
    have hi_one : IntegrableOn (fun t : ℝ ↦ Real.exp (-4 * t)) (Ioi (0 : ℝ)) :=
      exp_neg_integrableOn_Ioi 0 (by norm_num)
    have hi_one3 : IntegrableOn (fun t : ℝ ↦ Real.exp (-3 * t)) (Ioi (0 : ℝ)) :=
      exp_neg_integrableOn_Ioi 0 (by norm_num)
    have hi_t : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-4 * t)) (Ioi (0 : ℝ)) := by
      refine hi_one3.mono'
        ((measurable_id.mul (Real.measurable_exp.comp
          (measurable_const.mul measurable_id))).aestronglyMeasurable) ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.le (Real.exp_nonneg _))]
      have ht_exp : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      calc t * Real.exp (-4 * t)
          ≤ Real.exp t * Real.exp (-4 * t) :=
            mul_le_mul_of_nonneg_right ht_exp (Real.exp_nonneg _)
        _ = Real.exp (-3 * t) := by rw [← Real.exp_add]; congr 1; ring
    have hi_fub : IntegrableOn (fun t : ℝ ↦ Real.exp (-4 * t) * ∫ s in Ioc (0 : ℝ) t, mU s)
        (Ioi (0 : ℝ)) := by
      refine hi_t.mono' ?_ ?_
      · let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | (0 : ℝ) < p.2 ∧ p.2 ≤ p.1}
        have hS : MeasurableSet S :=
          (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd measurable_fst)
        have hm_prod : Measurable (S.indicator (fun p : ℝ × ℝ ↦ Real.exp (-4 * p.1) * mU p.2)) :=
          Measurable.indicator
            ((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
              (hmU_meas.comp measurable_snd)) hS
        have hsec : Measurable (fun t : ℝ ↦ ∫ s : ℝ,
            S.indicator (fun p : ℝ × ℝ ↦ Real.exp (-4 * p.1) * mU p.2) (t, s) ∂volume) :=
          (StronglyMeasurable.integral_prod_left (μ := volume)
            (f := fun (s : ℝ) (t : ℝ) ↦
              S.indicator (fun p : ℝ × ℝ ↦ Real.exp (-4 * p.1) * mU p.2) (t, s))
            (hm_prod.comp measurable_swap).stronglyMeasurable).measurable
        refine hsec.aestronglyMeasurable.congr ?_
        refine (ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ ?_
        have hsec_eq : (fun s : ℝ ↦
            S.indicator (fun p : ℝ × ℝ ↦ Real.exp (-4 * p.1) * mU p.2) (t, s)) =
            (Ioc (0 : ℝ) t).indicator (fun s : ℝ ↦ Real.exp (-4 * t) * mU s) := by
          ext s
          simp [S, Set.indicator_apply, mem_Ioc]
        dsimp only
        rw [hsec_eq, integral_indicator measurableSet_Ioc, integral_const_mul]
      · refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have habs_int : |∫ s in Ioc (0 : ℝ) t, mU s| ≤ t := by
          rw [← Real.norm_eq_abs]
          have hmU_norm_int : IntegrableOn (fun s ↦ ‖mU s‖) (Ioc (0 : ℝ) t) volume :=
            Integrable.of_bound hmU_meas.norm.aestronglyMeasurable 1
              (Filter.Eventually.of_forall fun s ↦ by
                rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs, abs_le]
                exact hmU_bounds s)
          calc ‖∫ s in Ioc (0 : ℝ) t, mU s‖
              ≤ ∫ s in Ioc (0 : ℝ) t, ‖mU s‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ _ in Ioc (0 : ℝ) t, (1 : ℝ) := by
                refine setIntegral_mono_on hmU_norm_int (integrableOn_const (by simp))
                  measurableSet_Ioc fun s _ ↦ ?_
                rw [Real.norm_eq_abs, abs_le]
                exact hmU_bounds s
            _ = t := by
                rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
                  ENNReal.toReal_ofReal ht.le, mul_one]
        nlinarith [Real.exp_pos (-4 * t)]
    have hi_u3 : IntegrableOn (fun t : ℝ ↦ Real.exp (-3 * t) * mU t) (Ioi (0 : ℝ)) := by
      refine hi_one3.mono'
        ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
          hmU_meas).aestronglyMeasurable ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have habs_m : |mU t| ≤ 1 := abs_le.mpr ⟨(hmU_bounds t).1, (hmU_bounds t).2⟩
      nlinarith [Real.exp_pos (-3 * t)]
    have hi_u4 : IntegrableOn (fun s : ℝ ↦ (1 / 4) * Real.exp (-4 * s) * mU s) (Ioi (0 : ℝ)) := by
      refine (hi_one.const_mul (1 / 4)).mono'
        ((measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
          hmU_meas).aestronglyMeasurable ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun s _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        abs_of_pos (Real.exp_pos _)]
      have habs_m : |mU s| ≤ 1 := abs_le.mpr ⟨(hmU_bounds s).1, (hmU_bounds s).2⟩
      nlinarith [Real.exp_pos (-4 * s)]
    have h_outer_lb : (3257 : ℝ) / 2400 ≤
        ∫ t in Ioi (0 : ℝ), (x₀ * ((1 + t) * Real.exp (-4 * t) -
          Real.exp (-4 * t) * ∫ s in Ioc (0 : ℝ) t, mU s) +
          Real.exp (-3 * t) * mU t) := by
      have hsplit1 : (∫ t in Ioi (0 : ℝ), (x₀ * ((1 + t) * Real.exp (-4 * t) -
            Real.exp (-4 * t) * ∫ s in Ioc (0 : ℝ) t, mU s) +
            Real.exp (-3 * t) * mU t)) =
          x₀ * (∫ t in Ioi (0 : ℝ), Real.exp (-4 * t)) +
          x₀ * (∫ t in Ioi (0 : ℝ), t * Real.exp (-4 * t)) +
          ((∫ t in Ioi (0 : ℝ), Real.exp (-3 * t) * mU t) -
            x₀ * (∫ t in Ioi (0 : ℝ), Real.exp (-4 * t) * ∫ s in Ioc (0 : ℝ) t, mU s)) := by
        have ha : IntegrableOn (fun t : ℝ ↦ (1 + t) * Real.exp (-4 * t)) (Ioi (0 : ℝ)) := by
          have heq : (fun t : ℝ ↦ (1 + t) * Real.exp (-4 * t)) =
              fun t : ℝ ↦ Real.exp (-4 * t) + t * Real.exp (-4 * t) := by ext t; ring
          rw [heq]; exact hi_one.add hi_t
        have hsub_int : IntegrableOn (fun t : ℝ ↦
            x₀ * ((1 + t) * Real.exp (-4 * t) -
              Real.exp (-4 * t) * ∫ s in Ioc (0 : ℝ) t, mU s)) (Ioi (0 : ℝ)) :=
          (ha.sub hi_fub).const_mul x₀
        rw [integral_add hsub_int hi_u3, integral_const_mul, integral_sub ha hi_fub]
        have heq : (fun t : ℝ ↦ (1 + t) * Real.exp (-4 * t)) =
            fun t : ℝ ↦ Real.exp (-4 * t) + t * Real.exp (-4 * t) := by ext t; ring
        rw [heq, integral_add hi_one hi_t]
        ring
      rw [hsplit1, h_fubini_u]
      have hint_exp4 : (∫ t in Ioi (0 : ℝ), Real.exp (-4 * t)) = 1 / 4 := by
        have h0 := integral_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 4)
        simp only [Real.rpow_one, div_one] at h0
        simp_rw [neg_mul] at h0 ⊢
        rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one] at h0
        norm_num at h0
        exact h0
      have hint_texp4 : (∫ t in Ioi (0 : ℝ), t * Real.exp (-4 * t)) = 1 / 16 := by
        have hint_g := integral_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (q := (1 : ℝ))
          (b := (4 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
        simp only [Real.rpow_one, div_one] at hint_g
        simp_rw [neg_mul] at hint_g ⊢
        rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one] at hint_g
        norm_num at hint_g
        exact hint_g
      have hint_exp3 : (∫ t in Ioi (0 : ℝ), Real.exp (-3 * t)) = 1 / 3 := by
        have h0 := integral_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 3)
        simp only [Real.rpow_one, div_one] at h0
        simp_rw [neg_mul] at h0 ⊢
        rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one] at h0
        norm_num at h0
        exact h0
      have hcomb_lb : 1 / 3 - x₀ / 16 - (x₀ / 24) * (4 / x₀) ^ (4 : ℕ) ≤
          (∫ t in Ioi (0 : ℝ), Real.exp (-3 * t) * mU t) -
            x₀ * (∫ s in Ioi (0 : ℝ), (1 / 4) * Real.exp (-4 * s) * mU s) := by
        have hcomb_eq : (∫ t in Ioi (0 : ℝ), Real.exp (-3 * t) * mU t) -
            x₀ * (∫ s in Ioi (0 : ℝ), (1 / 4) * Real.exp (-4 * s) * mU s) =
            ∫ t in Ioi (0 : ℝ), (Real.exp (-3 * t) - (x₀ / 4) * Real.exp (-4 * t)) * mU t := by
          rw [← integral_const_mul, ← integral_sub hi_u3 (hi_u4.const_mul x₀)]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          ring
        rw [hcomb_eq]
        let tStar : ℝ := Real.log (x₀ / 4)
        have htStar_pos : 0 < tStar := Real.log_pos (by dsimp [x₀]; norm_num)
        have hexp_tStar : Real.exp tStar = x₀ / 4 := Real.exp_log (by dsimp [x₀]; positivity)
        let domFn : ℝ → ℝ := fun t ↦
          if t ≤ tStar then (x₀ / 4) * Real.exp (-4 * t) - Real.exp (-3 * t)
          else Real.exp (-3 * t) - (x₀ / 4) * Real.exp (-4 * t)
        have hdom_eq_abs :
            ∀ t : ℝ, domFn t = |Real.exp (-3 * t) - (x₀ / 4) * Real.exp (-4 * t)| := by
          intro t
          dsimp [domFn]
          split_ifs with hle
          · have hexp_le : Real.exp t ≤ x₀ / 4 := hexp_tStar ▸ Real.exp_le_exp.mpr hle
            have h1 : Real.exp (-3 * t) ≤ (x₀ / 4) * Real.exp (-4 * t) := by
              have hm := mul_le_mul_of_nonneg_right hexp_le (Real.exp_nonneg (-4 * t))
              have hl : Real.exp t * Real.exp (-4 * t) = Real.exp (-3 * t) := by
                rw [← Real.exp_add]; congr 1; ring
              linarith
            rw [abs_of_nonpos (sub_nonpos.mpr h1)]
            ring
          · have hlt := lt_of_not_ge hle
            have hexp_ge : x₀ / 4 ≤ Real.exp t := hexp_tStar ▸ Real.exp_le_exp.mpr hlt.le
            have h1 : (x₀ / 4) * Real.exp (-4 * t) ≤ Real.exp (-3 * t) := by
              have hm := mul_le_mul_of_nonneg_right hexp_ge (Real.exp_nonneg (-4 * t))
              have hl : Real.exp t * Real.exp (-4 * t) = Real.exp (-3 * t) := by
                rw [← Real.exp_add]; congr 1; ring
              linarith
            exact (abs_of_nonneg (sub_nonneg.mpr h1)).symm
        have hdom_int : IntegrableOn (fun t : ℝ ↦ -domFn t) (Ioi (0 : ℝ)) := by
          have habs_int : IntegrableOn
              (fun t : ℝ ↦ |Real.exp (-3 * t) - (x₀ / 4) * Real.exp (-4 * t)|) (Ioi (0 : ℝ)) :=
            (hi_one3.sub (hi_one.const_mul (x₀ / 4))).norm
          exact habs_int.congr_fun (fun t _ ↦ (hdom_eq_abs t).symm) measurableSet_Ioi |>.neg
        have hker_int : IntegrableOn
            (fun t : ℝ ↦ (Real.exp (-3 * t) - (x₀ / 4) * Real.exp (-4 * t)) * mU t)
            (Ioi (0 : ℝ)) := by
          have heq : (fun t : ℝ ↦ (Real.exp (-3 * t) - (x₀ / 4) * Real.exp (-4 * t)) * mU t) =
              fun t : ℝ ↦ Real.exp (-3 * t) * mU t -
                x₀ * ((1 / 4) * Real.exp (-4 * t) * mU t) := by ext t; ring
          rw [heq]
          exact hi_u3.sub (hi_u4.const_mul x₀)
        have hdom_eval : (∫ t in Ioi (0 : ℝ), -domFn t) =
            1 / 3 - x₀ / 16 - (x₀ / 24) * (4 / x₀) ^ (4 : ℕ) := by
          rw [integral_neg]
          have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) tStar ∪ Ioi tStar :=
            (Ioc_union_Ioi_eq_Ioi htStar_pos.le).symm
          have hdisj : Disjoint (Ioc (0 : ℝ) tStar) (Ioi tStar) := Ioc_disjoint_Ioi_same
          have hint_abs : IntegrableOn domFn (Ioi (0 : ℝ)) := by
            simpa using hdom_int.neg
          rw [hunion, setIntegral_union hdisj measurableSet_Ioi
            (hint_abs.mono_set (hunion ▸ subset_union_left))
            (hint_abs.mono_set (hunion ▸ subset_union_right))]
          have hpart1 : (∫ t in Ioc (0 : ℝ) tStar, domFn t) =
              (x₀ / 16) * (1 - Real.exp (-4 * tStar)) -
                (1 / 3) * (1 - Real.exp (-3 * tStar)) := by
            have hcongr1 : (∫ t in Ioc (0 : ℝ) tStar, domFn t) =
                ∫ t in Ioc (0 : ℝ) tStar,
                  ((x₀ / 4) * Real.exp (-4 * t) - Real.exp (-3 * t)) :=
              setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [domFn, ht.2]
            rw [hcongr1, ← intervalIntegral.integral_of_le htStar_pos.le]
            have hderiv : ∀ t ∈ uIcc (0 : ℝ) tStar,
                HasDerivAt
                  (fun r : ℝ ↦ -(x₀ / 16) * Real.exp (-4 * r) + (1 / 3) * Real.exp (-3 * r))
                  ((x₀ / 4) * Real.exp (-4 * t) - Real.exp (-3 * t)) t := by
              intro t _
              have hd4 : HasDerivAt (fun r : ℝ ↦ -4 * r) (-4) t := by
                simpa using (hasDerivAt_id t).const_mul (-4 : ℝ)
              have hd3 : HasDerivAt (fun r : ℝ ↦ -3 * r) (-3) t := by
                simpa using (hasDerivAt_id t).const_mul (-3 : ℝ)
              have hsum := ((hd4.exp).const_mul (-(x₀ / 16))).add
                ((hd3.exp).const_mul (1 / 3 : ℝ))
              convert hsum using 1
              ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
              ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).sub
                (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable
                _ _)]
            simp only [mul_zero, Real.exp_zero]
            ring
          have hpart2 : (∫ t in Ioi tStar, domFn t) =
              (1 / 3) * Real.exp (-3 * tStar) - (x₀ / 16) * Real.exp (-4 * tStar) := by
            have hcongr2 : (∫ t in Ioi tStar, domFn t) =
                ∫ t in Ioi tStar, (Real.exp (-3 * t) - (x₀ / 4) * Real.exp (-4 * t)) :=
              setIntegral_congr_fun measurableSet_Ioi fun t (ht : tStar < t) ↦ by
                simp [domFn, not_le.mpr ht]
            have hshift_exp (c : ℝ)
                (h0 : (∫ u in Ioi (0 : ℝ), Real.exp (-c * u)) = 1 / c) :
                (∫ t in Ioi tStar, Real.exp (-c * t)) = (1 / c) * Real.exp (-c * tStar) := by
              have hsh := integral_add_right_eq_self (μ := volume)
                (fun u : ℝ ↦ Set.indicator (Ioi (0 : ℝ)) (fun r ↦ Real.exp (-c * r)) u) (-tStar)
              have hl : (∫ u : ℝ, Set.indicator (Ioi (0 : ℝ))
                  (fun r ↦ Real.exp (-c * r)) (u + -tStar)) =
                  Real.exp (c * tStar) * ∫ t in Ioi tStar, Real.exp (-c * t) := by
                have hfn : (fun u : ℝ ↦ Set.indicator (Ioi (0 : ℝ))
                    (fun r ↦ Real.exp (-c * r)) (u + -tStar)) =
                    Set.indicator (Ioi tStar)
                      (fun t ↦ Real.exp (c * tStar) * Real.exp (-c * t)) := by
                  ext t
                  simp only [Set.indicator_apply, mem_Ioi]
                  by_cases hst : tStar < t
                  · have hp : 0 < t + -tStar := by linarith
                    rw [ite_eq_left hp, ite_eq_left hst, ← Real.exp_add]
                    congr 1; ring
                  · have hn : ¬ (0 < t + -tStar) := by linarith
                    simp [hn, hst]
                rw [hfn, integral_indicator measurableSet_Ioi, integral_const_mul]
              rw [hl, integral_indicator measurableSet_Ioi, h0] at hsh
              have hinv : Real.exp (c * tStar) * ((1 / c) * Real.exp (-c * tStar)) = 1 / c := by
                calc Real.exp (c * tStar) * ((1 / c) * Real.exp (-c * tStar))
                    = (1 / c) * (Real.exp (c * tStar) * Real.exp (-c * tStar)) := by ring
                  _ = (1 / c) * Real.exp (c * tStar + -c * tStar) := by rw [← Real.exp_add]
                  _ = 1 / c := by simp
              exact mul_left_cancel₀ (Real.exp_pos (c * tStar)).ne' (hsh.trans hinv.symm)
            rw [hcongr2, integral_sub (hi_one3.mono_set (Ioi_subset_Ioi htStar_pos.le))
                ((hi_one.mono_set (Ioi_subset_Ioi htStar_pos.le)).const_mul (x₀ / 4)),
              integral_const_mul, hshift_exp 3 hint_exp3, hshift_exp 4 hint_exp4]
            ring
          have hexp4 : Real.exp (-4 * tStar) = (4 / x₀) ^ (4 : ℕ) := by
            have h1 : -4 * tStar = -((4 : ℕ) * tStar) := by push_cast; ring
            rw [h1, Real.exp_neg, Real.exp_nat_mul, hexp_tStar, ← inv_pow, inv_div]
          have hexp3 : Real.exp (-3 * tStar) = (x₀ / 4) * (4 / x₀) ^ (4 : ℕ) := by
            have h1 : -3 * tStar = tStar + (-4 * tStar) := by ring
            rw [h1, Real.exp_add, hexp_tStar, hexp4]
          rw [hpart1, hpart2, hexp3, hexp4]
          ring
        calc (1 / 3 : ℝ) - x₀ / 16 - (x₀ / 24) * (4 / x₀) ^ (4 : ℕ)
            = ∫ t in Ioi (0 : ℝ), -domFn t := hdom_eval.symm
          _ ≤ ∫ t in Ioi (0 : ℝ),
                (Real.exp (-3 * t) - (x₀ / 4) * Real.exp (-4 * t)) * mU t := by
              refine setIntegral_mono_on hdom_int hker_int measurableSet_Ioi fun t _ ↦ ?_
              rw [hdom_eq_abs t]
              have habs_m : |mU t| ≤ 1 := abs_le.mpr ⟨(hmU_bounds t).1, (hmU_bounds t).2⟩
              have hprod : |(Real.exp (-3 * t) - (x₀ / 4) * Real.exp (-4 * t)) * mU t| ≤
                  |Real.exp (-3 * t) - (x₀ / 4) * Real.exp (-4 * t)| := by
                rw [abs_mul]
                exact mul_le_of_le_one_right (abs_nonneg _) habs_m
              exact (neg_le_neg hprod).trans (neg_abs_le _)
      have hnum : (3257 : ℝ) / 2400 ≤
          x₀ * (1 / 4) + x₀ * (1 / 16) +
            (1 / 3 - x₀ / 16 - (x₀ / 24) * (4 / x₀) ^ (4 : ℕ)) := by
        dsimp [x₀]; norm_num
      rw [hint_exp4, hint_texp4]
      linarith
    refine h_outer_lb.trans
      (setIntegral_mono_on ?_ hint.integral_prod_left measurableSet_Ioi hinner_ge)
    have ha : IntegrableOn (fun t : ℝ ↦ (1 + t) * Real.exp (-4 * t)) (Ioi (0 : ℝ)) := by
      have heq : (fun t : ℝ ↦ (1 + t) * Real.exp (-4 * t)) =
          fun t : ℝ ↦ Real.exp (-4 * t) + t * Real.exp (-4 * t) := by ext t; ring
      rw [heq]; exact hi_one.add hi_t
    exact ((ha.sub hi_fub).const_mul x₀).add hi_u3
  have hconc := hconv_v.2 (by norm_num : (100 : ℝ) ∈ Ioi 0) (by norm_num : (1 / 10 : ℝ) ∈ Ioi 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 20) (by norm_num : (0 : ℝ) ≤ 19 / 20) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hx_eq : (1 / 20 : ℝ) * 100 + (19 / 20 : ℝ) * (1 / 10) = 1019 / 200 := by norm_num
  rw [hx_eq] at hconc
  linarith

/-- **Erratum counterexample for Proposition 2.6(iv)** (`\label{p31}`, lines 388–391):
On standard Wiener space with `r = 1 / 2, σ = 1, U₁ = U₂ = 1, g ≡ 0, k = 1, λ = 3`, and
positive monotone convex disutility `h(x) = x`, all standing assumptions of Proposition 2.6 hold
(including `IsBoundedGrowthRate`, `HasPolynomialCostBound`, and `λ > λ_m`), yet `v` is not
convex on `(0, ∞)`. -/
theorem not_valueFunction_convexOn_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      IsFilteredPreBrownianReal ℱ W P ∧ IsStronglyPredictable ℱ W ∧
      IsBoundedGrowthRate 1 1 (fun _ ↦ 0) (-1) 1 ∧
      HasPolynomialCostBound 1 1 2 1 (fun y v ↦ y + 1 * v) ∧
      growthRateUpperBound (1 / 2) 1 1 (-1) 1 < 3 ∧
      (∀ x : ℝ, 0 < x → 0 < (fun x : ℝ ↦ x) x) ∧
      MonotoneOn (fun x : ℝ ↦ x) (Ioi (0 : ℝ)) ∧
      ConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ ↦ x) ∧
      ¬ ConvexOn ℝ (Ioi (0 : ℝ))
        (valueFunction ℱ W P (1 / 2) 1 1 1 (fun _ ↦ 0) (fun y v ↦ y + 1 * v) 3) := by
  let Ω := ℕ → C(unitInterval, ℝ)
  let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  let W := gluedWienerProcess
  let P := stdWienerInfinitePi
  have hW : IsFilteredPreBrownianReal ℱ W P :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hW_pred : IsStronglyPredictable ℱ W :=
    (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous
      continuous_gluedWienerProcess
  have hg : IsBoundedGrowthRate 1 1 (fun _ ↦ (0 : ℝ)) (-1) 1 :=
    ⟨measurable_const, by norm_num, by norm_num, fun u _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hf : HasPolynomialCostBound 1 1 2 1 (fun y v ↦ y + 1 * v) := by
    refine ⟨measurable_fst.add (measurable_const.mul measurable_snd), fun x hx u hu ↦ ?_⟩
    rw [Real.rpow_one]
    have habs : |x + 1 * u| ≤ x + 1 := by
      rw [abs_le]
      constructor <;> linarith [hu.1, hu.2]
    linarith
  have hlam : growthRateUpperBound (1 / 2) 1 1 (-1) 1 < 3 := by
    rw [growthRateUpperBound_def]
    norm_num
  exact ⟨Ω, inferInstance, P, inferInstance, ℱ, W, hW, hW_pred, hg, hf, hlam,
    fun _ hx ↦ hx, fun _ _ _ _ h ↦ h, convexOn_id (convex_Ioi 0),
    not_valueFunction_convexOn_of_brownian hW hW_pred⟩

end Papers.arxiv_2512_15296
