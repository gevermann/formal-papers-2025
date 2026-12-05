module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natsuki Akaishi, Koki Yamada, Kohei Yatabe,
   "Sparse Regularization by Smooth Non-separable Non-convex Penalty Function Based on
   Ultra-discretization Formula", arXiv:2509.19886, https://arxiv.org/abs/2509.19886v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Natsuki Akaishi, Koki Yamada, and Kohei Yatabe,
"Sparse Regularization by Smooth Non-separable Non-convex Penalty Function
Based on Ultra-discretization Formula",
arXiv:2509.19886 (v1), https://arxiv.org/abs/2509.19886v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2509_19886/README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Smooth Approximations via the Ultra-Discretization Formula

This module formalizes the smooth approximations of the maximum, absolute value, minimum, and
Euclidean $\ell_2$ norm constructed from the ultra-discretization formula in `arXiv:2509.19886v1`:

1. **Ultra-discretization maximum approximation (`ultraDiscretizationMax`)**: scaled log-sum-exp
   representation, uniform sandwich bounds against `Finset.sup'`, exact multiplicity limit of the
   max-shifted exponential sum, and small-parameter convergence to the finite maximum as
   $\lambda \to 0^+$.
2. **Smoothly approximated absolute value (`smoothAbs`)**: even symmetry, max-shifted log-exp
   decomposition, exponential power identity, strict sandwich bounds `|t| < smoothAbs lam t` and
   `smoothAbs lam t ≤ |t| + lam * log 2`, exact range `[lam * log 2, ∞)`, strict monotonicity in
   `|t|`, positive homogeneity, $C^\infty$ regularity, `Real.tanh` derivative formula, and
   small-parameter convergence of `smoothAbs` to `|t|` and its derivative to `Real.sign`.
3. **Smoothly approximated minimum (`smoothMin`)**: sign-reversed `ultraDiscretizationMax` and
   inverse-temperature `Finset.softmin` representations, uniform sandwich bounds against
   `Finset.inf'`, $C^\infty$ regularity, explicit `Finset.softmax` gradient formula on
   `EuclideanSpace ℝ ι`, and small-parameter convergence to `Finset.inf'` as $\mu \to 0^+$.
4. **Smoothly approximated $\ell_2$ norm (`smoothL2`)**: root-sum-of-squares representation in
   terms of `smoothAbs`, lower bound and exact range `[√(card ι) * (lam * log 2), ∞)`, $C^\infty$
   regularity, explicit gradient formula, and small-parameter convergence to the Euclidean norm
   `‖x‖` as $\lambda \to 0^+$.

## Main declarations

- `Papers.arxiv_2509_19886.ultraDiscretizationMax`,
`Papers.arxiv_2509_19886.ultraDiscretizationMax_def`,
  `Papers.arxiv_2509_19886.ultraDiscretizationMax_eq_mul_logSumExp`,
  `Papers.arxiv_2509_19886.ultraDiscretizationMax_eq_sup'_add`,
  `Papers.arxiv_2509_19886.sup'_le_ultraDiscretizationMax`,
  `Papers.arxiv_2509_19886.ultraDiscretizationMax_le_sup'_add`,
  `Papers.arxiv_2509_19886.tendsto_sum_exp_sub_sup'_div`,
  `Papers.arxiv_2509_19886.tendsto_ultraDiscretizationMax`.
- `Papers.arxiv_2509_19886.smoothAbs`, `Papers.arxiv_2509_19886.smoothAbs_def`,
  `Papers.arxiv_2509_19886.smoothAbs_neg`, `Papers.arxiv_2509_19886.smoothAbs_abs`,
  `Papers.arxiv_2509_19886.smoothAbs_zero`, `Papers.arxiv_2509_19886.smoothAbs_eq_abs_add_log`,
  `Papers.arxiv_2509_19886.exp_neg_div_smoothAbs`, `Papers.arxiv_2509_19886.abs_lt_smoothAbs`,
  `Papers.arxiv_2509_19886.smoothAbs_le_abs_add`,
  `Papers.arxiv_2509_19886.mul_log_two_le_smoothAbs`,
  `Papers.arxiv_2509_19886.smoothAbs_pos`, `Papers.arxiv_2509_19886.range_smoothAbs`,
  `Papers.arxiv_2509_19886.smoothAbs_le_smoothAbs_iff`,
  `Papers.arxiv_2509_19886.smoothAbs_lt_smoothAbs_iff`,
  `Papers.arxiv_2509_19886.smoothAbs_mul_pos`,
  `Papers.arxiv_2509_19886.tendsto_smoothAbs`, `Papers.arxiv_2509_19886.contDiff_smoothAbs`,
  `Papers.arxiv_2509_19886.hasDerivAt_smoothAbs`,
  `Papers.arxiv_2509_19886.deriv_smoothAbs_eq_exp`,
  `Papers.arxiv_2509_19886.deriv_smoothAbs`, `Papers.arxiv_2509_19886.tendsto_tanh_div_sign`,
  `Papers.arxiv_2509_19886.tendsto_deriv_smoothAbs_sign`.
- `Papers.arxiv_2509_19886.smoothMin`, `Papers.arxiv_2509_19886.smoothMin_def`,
  `Papers.arxiv_2509_19886.smoothMin_eq_neg_ultraDiscretizationMax_neg`,
  `Papers.arxiv_2509_19886.smoothMin_eq_softmin`,
  `Papers.arxiv_2509_19886.inf'_sub_le_smoothMin`,
  `Papers.arxiv_2509_19886.smoothMin_le_inf'`, `Papers.arxiv_2509_19886.tendsto_smoothMin`,
  `Papers.arxiv_2509_19886.contDiff_smoothMin`,
  `Papers.arxiv_2509_19886.hasGradientAt_smoothMin`,
  `Papers.arxiv_2509_19886.gradient_smoothMin_apply`,
  `Papers.arxiv_2509_19886.gradient_smoothMin_eq_softmax`.
- `Papers.arxiv_2509_19886.smoothL2`, `Papers.arxiv_2509_19886.smoothL2_def`,
  `Papers.arxiv_2509_19886.smoothL2_eq_sqrt_sum_smoothAbs_sq`,
  `Papers.arxiv_2509_19886.sqrt_card_mul_log_two_le_smoothL2`,
  `Papers.arxiv_2509_19886.smoothL2_pos`,
  `Papers.arxiv_2509_19886.range_smoothL2`, `Papers.arxiv_2509_19886.tendsto_smoothL2`,
  `Papers.arxiv_2509_19886.contDiff_smoothL2`, `Papers.arxiv_2509_19886.hasGradientAt_smoothL2`,
  `Papers.arxiv_2509_19886.gradient_smoothL2_apply`.

## Source correspondence

- `arXiv:2509.19886v1`, Section III-A:
  `Papers.arxiv_2509_19886.ultraDiscretizationMax`,
  `Papers.arxiv_2509_19886.ultraDiscretizationMax_eq_mul_logSumExp`,
  `Papers.arxiv_2509_19886.ultraDiscretizationMax_eq_sup'_add`,
  `Papers.arxiv_2509_19886.sup'_le_ultraDiscretizationMax`,
  `Papers.arxiv_2509_19886.ultraDiscretizationMax_le_sup'_add`,
  `Papers.arxiv_2509_19886.tendsto_sum_exp_sub_sup'_div`,
  `Papers.arxiv_2509_19886.tendsto_ultraDiscretizationMax`.
- `arXiv:2509.19886v1`, Section III-B:
  `Papers.arxiv_2509_19886.smoothAbs`, `Papers.arxiv_2509_19886.range_smoothAbs`,
  `Papers.arxiv_2509_19886.tendsto_smoothAbs`, `Papers.arxiv_2509_19886.contDiff_smoothAbs`,
  `Papers.arxiv_2509_19886.hasDerivAt_smoothAbs`,
  `Papers.arxiv_2509_19886.deriv_smoothAbs_eq_exp`,
  `Papers.arxiv_2509_19886.deriv_smoothAbs`, `Papers.arxiv_2509_19886.tendsto_tanh_div_sign`,
  `Papers.arxiv_2509_19886.tendsto_deriv_smoothAbs_sign`.
- `arXiv:2509.19886v1`, Section III-C:
  `Papers.arxiv_2509_19886.smoothMin`,
  `Papers.arxiv_2509_19886.smoothMin_eq_neg_ultraDiscretizationMax_neg`,
  `Papers.arxiv_2509_19886.smoothMin_eq_softmin`, `Papers.arxiv_2509_19886.tendsto_smoothMin`,
  `Papers.arxiv_2509_19886.contDiff_smoothMin`,
  `Papers.arxiv_2509_19886.hasGradientAt_smoothMin`,
  `Papers.arxiv_2509_19886.gradient_smoothMin_apply`,
  `Papers.arxiv_2509_19886.gradient_smoothMin_eq_softmax`.
- `arXiv:2509.19886v1`, Section III-F:
  `Papers.arxiv_2509_19886.smoothL2`,
  `Papers.arxiv_2509_19886.smoothL2_eq_sqrt_sum_smoothAbs_sq`,
  `Papers.arxiv_2509_19886.sqrt_card_mul_log_two_le_smoothL2`,
  `Papers.arxiv_2509_19886.smoothL2_pos`,
  `Papers.arxiv_2509_19886.range_smoothL2`, `Papers.arxiv_2509_19886.tendsto_smoothL2`,
  `Papers.arxiv_2509_19886.contDiff_smoothL2`, `Papers.arxiv_2509_19886.hasGradientAt_smoothL2`,
  `Papers.arxiv_2509_19886.gradient_smoothL2_apply`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_19886

open Filter
open scoped Gradient Topology

private lemma tendsto_sum_finset {κ α : Type*} {l : Filter α} (s : Finset κ) (g : κ → α → ℝ)
    (b : κ → ℝ) (hg : ∀ n ∈ s, Tendsto (g n) l (𝓝 (b n))) :
    Tendsto (fun a ↦ ∑ n ∈ s, g n a) l (𝓝 (∑ n ∈ s, b n)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert i u hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i u)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma tendsto_div_nhdsGT_zero_atBot {c : ℝ} (hc : c < 0) :
    Tendsto (fun lam : ℝ ↦ c / lam) (𝓝[>] 0) atBot := by
  have hpos : 0 < -c := neg_pos.mpr hc
  have htop : Tendsto (fun lam : ℝ ↦ (-c) * lam⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hpos tendsto_inv_nhdsGT_zero
  have hbot : Tendsto (fun lam : ℝ ↦ -((-c) * lam⁻¹)) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp htop
  exact hbot.congr fun lam ↦ by ring

private lemma tendsto_div_nhdsGT_zero_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun lam : ℝ ↦ c / lam) (𝓝[>] 0) atTop := by
  have htop : Tendsto (fun lam : ℝ ↦ c * lam⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero
  exact htop.congr fun lam ↦ (div_eq_mul_inv c lam).symm

/-! ### Ultra-discretization maximum approximation -/

section UltraDiscretizationMax

variable {ι : Type*} [Fintype ι]

/-- The ultra-discretization smooth maximum functional
$\lambda \ln \left(\sum_{n} \exp(x_n / \lambda)\right)$ on `EuclideanSpace ℝ ι`. -/
noncomputable def ultraDiscretizationMax (lam : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  lam * Real.log (∑ n : ι, Real.exp (x n / lam))

/-- Definitional expansion of `ultraDiscretizationMax`. -/
lemma ultraDiscretizationMax_def (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    ultraDiscretizationMax lam x = lam * Real.log (∑ n : ι, Real.exp (x n / lam)) :=
  rfl

/-- `ultraDiscretizationMax lam x` equals `lam` times `Finset.univ.logSumExp` of `n ↦ x n / lam`. -/
theorem ultraDiscretizationMax_eq_mul_logSumExp (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    ultraDiscretizationMax lam x = lam * Finset.univ.logSumExp fun n ↦ x n / lam := by
  rw [ultraDiscretizationMax_def, Finset.logSumExp_def]

/-- Max-shifted decomposition of `ultraDiscretizationMax`: for `0 < lam` on a nonempty index type,
factoring out the maximum coordinate `xmax` yields
`xmax + lam * Real.log (∑ n, Real.exp ((x n - xmax) / lam))`. -/
theorem ultraDiscretizationMax_eq_sup'_add [Nonempty ι] {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ ι) :
    let xmax := Finset.univ.sup' Finset.univ_nonempty fun n ↦ x n
    ultraDiscretizationMax lam x =
      xmax + lam * Real.log (∑ n : ι, Real.exp ((x n - xmax) / lam)) := by
  intro xmax
  have hshift :
      Finset.univ.logSumExp (fun n ↦ x n / lam) =
        Finset.univ.logSumExp (fun n ↦ (x n - xmax) / lam) + xmax / lam := by
    have hfun : (fun n : ι ↦ x n / lam) = fun n ↦ (x n - xmax) / lam + xmax / lam := by
      ext n
      ring
    rw [hfun, Finset.logSumExp_add_const Finset.univ_nonempty]
  rw [ultraDiscretizationMax_eq_mul_logSumExp, hshift, Finset.logSumExp_def, mul_add,
    mul_div_cancel₀ xmax hlam.ne', add_comm]

/-- Lower sandwich bound: for `0 < lam` on a nonempty index type, the finite maximum of the
coordinates of `x` does not exceed `ultraDiscretizationMax lam x`. -/
theorem sup'_le_ultraDiscretizationMax [Nonempty ι] {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ ι) :
    (Finset.univ.sup' Finset.univ_nonempty fun n ↦ x n) ≤ ultraDiscretizationMax lam x := by
  refine Finset.univ.sup'_le Finset.univ_nonempty (fun n ↦ x n) fun n hn ↦ ?_
  rw [ultraDiscretizationMax_eq_mul_logSumExp]
  have hle := Finset.le_logSumExp (fun k ↦ x k / lam) hn
  calc
    x n = lam * (x n / lam) := (mul_div_cancel₀ (x n) hlam.ne').symm
    _ ≤ lam * Finset.univ.logSumExp (fun k ↦ x k / lam) :=
        mul_le_mul_of_nonneg_left hle hlam.le

/-- Upper sandwich bound: for `0 < lam` on a nonempty index type, `ultraDiscretizationMax lam x`
exceeds the finite maximum of `x` by at most `lam * Real.log (Fintype.card ι)`. -/
theorem ultraDiscretizationMax_le_sup'_add [Nonempty ι] {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ ι) :
    ultraDiscretizationMax lam x ≤
      (Finset.univ.sup' Finset.univ_nonempty fun n ↦ x n) +
        lam * Real.log (Fintype.card ι) := by
  set xmax := Finset.univ.sup' Finset.univ_nonempty fun n ↦ x n
  have hsup :
      (Finset.univ.sup' Finset.univ_nonempty fun n ↦ x n / lam) ≤ xmax / lam :=
    Finset.univ.sup'_le Finset.univ_nonempty _ fun n hn ↦
      div_le_div_of_nonneg_right (Finset.le_sup' (fun k ↦ x k) hn) hlam.le
  have hbound :
      Finset.univ.logSumExp (fun n ↦ x n / lam) ≤ xmax / lam + Real.log (Fintype.card ι) := by
    have h1 := Finset.logSumExp_le_sup'_add_log_card Finset.univ_nonempty (fun n ↦ x n / lam)
    rw [Finset.card_univ] at h1
    linarith
  rw [ultraDiscretizationMax_eq_mul_logSumExp]
  calc
    lam * Finset.univ.logSumExp (fun n ↦ x n / lam)
      ≤ lam * (xmax / lam + Real.log (Fintype.card ι)) :=
        mul_le_mul_of_nonneg_left hbound hlam.le
    _ = xmax + lam * Real.log (Fintype.card ι) := by
        rw [mul_add, mul_div_cancel₀ xmax hlam.ne']

/-- Multiplicity limit for the max-shifted exponential sum: as `lam → 0` through positive reals,
`∑ n, Real.exp ((x n - xmax) / lam)` converges to the cardinality of the set of coordinates
attaining the maximum `xmax`. -/
theorem tendsto_sum_exp_sub_sup'_div [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    let xmax := Finset.univ.sup' Finset.univ_nonempty fun n ↦ x n
    Tendsto (fun lam ↦ ∑ n : ι, Real.exp ((x n - xmax) / lam)) (𝓝[>] 0)
      (𝓝 (({n : ι | x n = xmax}.ncard : ℕ) : ℝ)) := by
  intro xmax
  classical
  let s₀ := Finset.univ.filter fun n : ι ↦ x n = xmax
  let s₁ := Finset.univ.filter fun n : ι ↦ ¬ x n = xmax
  have hset : (s₀ : Set ι) = {n : ι | x n = xmax} := by
    ext n
    simp [s₀]
  have hncard : {n : ι | x n = xmax}.ncard = s₀.card := by
    rw [← hset, Set.ncard_coe_finset]
  have hpart (lam : ℝ) :
      ∑ n : ι, Real.exp ((x n - xmax) / lam) =
        (({n : ι | x n = xmax}.ncard : ℕ) : ℝ) +
          ∑ n ∈ s₁, Real.exp ((x n - xmax) / lam) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : ι ↦ x n = xmax)]
    congr 1
    calc
      ∑ n ∈ s₀, Real.exp ((x n - xmax) / lam)
        = ∑ _n ∈ s₀, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [(Finset.mem_filter.mp hn).2, sub_self, zero_div, Real.exp_zero]
      _ = s₀.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (({n : ι | x n = xmax}.ncard : ℕ) : ℝ) := by rw [hncard]
  simp_rw [hpart]
  have hs₁ :
      Tendsto (fun lam : ℝ ↦ ∑ n ∈ s₁, Real.exp ((x n - xmax) / lam)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_sum_finset s₁ (fun n lam ↦ Real.exp ((x n - xmax) / lam)) (fun _ ↦ 0)
      fun n hn ↦ by
        have hne : x n ≠ xmax := (Finset.mem_filter.mp hn).2
        have hle : x n ≤ xmax := Finset.le_sup' (fun k ↦ x k) (Finset.mem_univ n)
        have hlt : x n - xmax < 0 := sub_neg.mpr (lt_of_le_of_ne hle hne)
        exact Real.tendsto_exp_atBot.comp (tendsto_div_nhdsGT_zero_atBot hlt)
  simpa only [add_zero] using tendsto_const_nhds.add hs₁

/-- Ultra-discretization convergence: as `lam → 0` through positive reals,
`ultraDiscretizationMax lam x` converges to the finite maximum coordinate of `x`. -/
theorem tendsto_ultraDiscretizationMax [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    Tendsto (fun lam ↦ ultraDiscretizationMax lam x) (𝓝[>] 0)
      (𝓝 (Finset.univ.sup' Finset.univ_nonempty fun n ↦ x n)) := by
  set xmax := Finset.univ.sup' Finset.univ_nonempty fun n ↦ x n
  have hup :
      Tendsto (fun lam : ℝ ↦ xmax + lam * Real.log (Fintype.card ι)) (𝓝[>] 0) (𝓝 xmax) := by
    have hcont : Continuous fun lam : ℝ ↦ xmax + lam * Real.log (Fintype.card ι) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact sup'_le_ultraDiscretizationMax hlam x
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact ultraDiscretizationMax_le_sup'_add hlam x

end UltraDiscretizationMax

/-! ### Smoothly approximated absolute value function -/

section SmoothAbs

/-- The smoothly approximated absolute value function
$h^{\lambda}_{\mathrm{abs}}(t) = \lambda \ln\left(\exp(t / \lambda) + \exp(-t / \lambda)\right)$. -/
noncomputable def smoothAbs (lam t : ℝ) : ℝ :=
  lam * Real.log (Real.exp (t / lam) + Real.exp (-t / lam))

/-- Definitional expansion of `smoothAbs`. -/
lemma smoothAbs_def (lam t : ℝ) :
    smoothAbs lam t = lam * Real.log (Real.exp (t / lam) + Real.exp (-t / lam)) :=
  rfl

/-- `smoothAbs` is an even function in `t`. -/
@[simp, grind =]
theorem smoothAbs_neg (lam t : ℝ) : smoothAbs lam (-t) = smoothAbs lam t := by
  simp only [smoothAbs_def, neg_neg, add_comm]

/-- `smoothAbs lam |t|` agrees with `smoothAbs lam t`. -/
@[simp, grind =]
theorem smoothAbs_abs (lam t : ℝ) : smoothAbs lam |t| = smoothAbs lam t := by
  rcases abs_choice t with h | h <;> simp [h]

/-- Max-shifted log-exp decomposition of `smoothAbs`: for `0 < lam`,
`smoothAbs lam t = |t| + lam * Real.log (1 + Real.exp (-2 * |t| / lam))`. -/
theorem smoothAbs_eq_abs_add_log {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    smoothAbs lam t = |t| + lam * Real.log (1 + Real.exp (-2 * |t| / lam)) := by
  have hnonneg {u : ℝ} :
      smoothAbs lam u = u + lam * Real.log (1 + Real.exp (-2 * u / lam)) := by
    have hfactor :
        Real.exp (u / lam) + Real.exp (-u / lam) =
          Real.exp (u / lam) * (1 + Real.exp (-2 * u / lam)) := by
      have hexp : Real.exp (u / lam) * Real.exp (-2 * u / lam) = Real.exp (-u / lam) := by
        rw [← Real.exp_add]
        congr 1
        ring
      linarith
    have hpos : 0 < 1 + Real.exp (-2 * u / lam) := by positivity
    rw [smoothAbs_def, hfactor, Real.log_mul (Real.exp_ne_zero _) hpos.ne', Real.log_exp,
      mul_add, mul_div_cancel₀ u hlam.ne']
  rw [← smoothAbs_abs lam t]
  exact hnonneg

/-- At `t = 0`, `smoothAbs lam 0` evaluates to `lam * Real.log 2` for `0 < lam`. -/
theorem smoothAbs_zero {lam : ℝ} (hlam : 0 < lam) : smoothAbs lam 0 = lam * Real.log 2 := by
  simpa [one_add_one_eq_two] using smoothAbs_eq_abs_add_log hlam 0

/-- Exponential power identity relating `smoothAbs lam t` to
`(Real.exp (t / lam) + Real.exp (-t / lam)) ^ (-lam / mu)` for `0 < lam`. -/
theorem exp_neg_div_smoothAbs {lam mu : ℝ} (hlam : 0 < lam) (t : ℝ) :
    Real.exp (-smoothAbs lam t / mu) =
      (Real.exp (t / lam) + Real.exp (-t / lam)) ^ (-lam / mu) := by
  have hpos : 0 < Real.exp (t / lam) + Real.exp (-t / lam) := by positivity
  have hlog :
      Real.log (Real.exp (t / lam) + Real.exp (-t / lam)) = smoothAbs lam t / lam := by
    rw [smoothAbs_def, mul_div_cancel_left₀ _ hlam.ne']
  have hcancel : smoothAbs lam t / lam * lam = smoothAbs lam t :=
    div_mul_cancel₀ _ hlam.ne'
  rw [Real.rpow_def_of_pos hpos, hlog]
  congr 1
  calc
    -smoothAbs lam t / mu = -(smoothAbs lam t / lam * lam) / mu := by rw [hcancel]
    _ = smoothAbs lam t / lam * (-lam / mu) := by ring

/-- For `0 < lam`, `smoothAbs lam t` strictly majorizes `|t|`. -/
theorem abs_lt_smoothAbs {lam : ℝ} (hlam : 0 < lam) (t : ℝ) : |t| < smoothAbs lam t := by
  rw [smoothAbs_eq_abs_add_log hlam t]
  have h1 : 1 < 1 + Real.exp (-2 * |t| / lam) := by linarith [Real.exp_pos (-2 * |t| / lam)]
  linarith [mul_pos hlam (Real.log_pos h1)]

/-- For `0 < lam`, `smoothAbs lam t` exceeds `|t|` by at most `lam * Real.log 2`. -/
theorem smoothAbs_le_abs_add {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    smoothAbs lam t ≤ |t| + lam * Real.log 2 := by
  rw [smoothAbs_eq_abs_add_log hlam t]
  have hexp : Real.exp (-2 * |t| / lam) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [abs_nonneg t]) hlam.le
  have hlog : Real.log (1 + Real.exp (-2 * |t| / lam)) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) (by linarith)
  linarith [mul_le_mul_of_nonneg_left hlog hlam.le]

/-- For `0 < lam`, `smoothAbs lam t` is bounded below by its minimum value `lam * Real.log 2`. -/
theorem mul_log_two_le_smoothAbs {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    lam * Real.log 2 ≤ smoothAbs lam t := by
  rw [smoothAbs_def]
  have h2 : 2 ≤ Real.exp (t / lam) + Real.exp (-t / lam) := by
    have hc := Real.one_le_cosh (t / lam)
    rw [Real.cosh_eq] at hc
    rw [neg_div]
    linarith
  exact mul_le_mul_of_nonneg_left (Real.log_le_log two_pos h2) hlam.le

/-- For `0 < lam`, `smoothAbs lam t` is strictly positive at every real `t`. -/
theorem smoothAbs_pos {lam : ℝ} (hlam : 0 < lam) (t : ℝ) : 0 < smoothAbs lam t :=
  (mul_pos hlam (Real.log_pos one_lt_two)).trans_le (mul_log_two_le_smoothAbs hlam t)

/-- For `0 < lam`, the range of `smoothAbs lam` on `ℝ` is `Set.Ici (lam * Real.log 2)`. -/
theorem range_smoothAbs {lam : ℝ} (hlam : 0 < lam) :
    Set.range (smoothAbs lam) = Set.Ici (lam * Real.log 2) := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact mul_log_two_le_smoothAbs hlam t
  · intro hy
    rw [Set.mem_Ici] at hy
    have hlog2 : Real.log 2 ≤ y / lam := by
      rwa [le_div_iff₀ hlam, mul_comm]
    set r := Real.exp (y / lam)
    have hr : 2 ≤ r := by
      have h := Real.exp_le_exp.mpr hlog2
      rwa [Real.exp_log two_pos] at h
    have hr_sq : 0 ≤ r ^ 2 - 4 := by nlinarith
    set s := Real.sqrt (r ^ 2 - 4)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = r ^ 2 - 4 := Real.sq_sqrt hr_sq
    set u := (r + s) / 2
    have hu_pos : 0 < u := by positivity
    have huv : u * ((r - s) / 2) = 1 := by
      calc
        (r + s) / 2 * ((r - s) / 2) = (r ^ 2 - s ^ 2) / 4 := by ring
        _ = 1 := by rw [hs_sq]; ring
    have hu_inv : u⁻¹ = (r - s) / 2 := inv_eq_of_mul_eq_one_right huv
    refine ⟨lam * Real.log u, ?_⟩
    rw [smoothAbs_def, mul_div_cancel_left₀ _ hlam.ne', Real.exp_log hu_pos,
      show -(lam * Real.log u) / lam = -Real.log u by
        rw [neg_div, mul_div_cancel_left₀ _ hlam.ne'],
      Real.exp_neg, Real.exp_log hu_pos, hu_inv]
    have hsum : u + (r - s) / 2 = r := by simp [u]; ring
    rw [hsum, Real.log_exp (y / lam), mul_div_cancel₀ y hlam.ne']

private lemma strictMonoOn_smoothAbs_Ici {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (smoothAbs lam) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  have huv : a / lam < b / lam := div_lt_div_of_pos_right hab hlam
  have hau : 0 ≤ a / lam := div_nonneg ha hlam.le
  have hsum_neg : -(a / lam) - b / lam < 0 := by linarith
  have hexp_diff :
      0 < (Real.exp (b / lam) + Real.exp (-b / lam)) -
        (Real.exp (a / lam) + Real.exp (-a / lam)) := by
    have hfac :
        (Real.exp (b / lam) + Real.exp (-b / lam)) -
            (Real.exp (a / lam) + Real.exp (-a / lam)) =
          (Real.exp (b / lam) - Real.exp (a / lam)) *
            (1 - Real.exp (-(a / lam) - b / lam)) := by
      have h1 :
          Real.exp (b / lam) * Real.exp (-(a / lam) - b / lam) = Real.exp (-a / lam) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h2 :
          Real.exp (a / lam) * Real.exp (-(a / lam) - b / lam) = Real.exp (-b / lam) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        (Real.exp (b / lam) + Real.exp (-b / lam)) -
            (Real.exp (a / lam) + Real.exp (-a / lam))
          = Real.exp (b / lam) - Real.exp (a / lam) -
              Real.exp (b / lam) * Real.exp (-(a / lam) - b / lam) +
              Real.exp (a / lam) * Real.exp (-(a / lam) - b / lam) := by rw [h1, h2]; ring
        _ = (Real.exp (b / lam) - Real.exp (a / lam)) *
              (1 - Real.exp (-(a / lam) - b / lam)) := by ring
    rw [hfac]
    exact mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr huv))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr hsum_neg))
  rw [smoothAbs_def, smoothAbs_def]
  exact mul_lt_mul_of_pos_left
    (Real.log_lt_log (by positivity) (sub_pos.mp hexp_diff)) hlam

/-- For `0 < lam`, `smoothAbs lam` compares two real arguments in the same order as their
absolute values (`<`). -/
theorem smoothAbs_lt_smoothAbs_iff {lam : ℝ} (hlam : 0 < lam) {s t : ℝ} :
    smoothAbs lam s < smoothAbs lam t ↔ |s| < |t| := by
  rw [← smoothAbs_abs lam s, ← smoothAbs_abs lam t]
  exact (strictMonoOn_smoothAbs_Ici hlam).lt_iff_lt (abs_nonneg s) (abs_nonneg t)

/-- For `0 < lam`, `smoothAbs lam` compares two real arguments in the same order as their
absolute values (`≤`). -/
theorem smoothAbs_le_smoothAbs_iff {lam : ℝ} (hlam : 0 < lam) {s t : ℝ} :
    smoothAbs lam s ≤ smoothAbs lam t ↔ |s| ≤ |t| := by
  rw [← smoothAbs_abs lam s, ← smoothAbs_abs lam t]
  exact (strictMonoOn_smoothAbs_Ici hlam).le_iff_le (abs_nonneg s) (abs_nonneg t)

/-- Positive joint homogeneity of `smoothAbs`: scaling both `lam` and `t` by `c > 0` scales
`smoothAbs` by `c`. -/
theorem smoothAbs_mul_pos {c : ℝ} (hc : 0 < c) (lam t : ℝ) :
    smoothAbs (c * lam) (c * t) = c * smoothAbs lam t := by
  rw [smoothAbs_def, smoothAbs_def, mul_div_mul_left t lam hc.ne',
    show -(c * t) / (c * lam) = -t / lam by
      rw [← mul_neg, mul_div_mul_left (-t) lam hc.ne'],
    mul_assoc]

/-- As `lam → 0` through positive reals, `smoothAbs lam t` converges to `|t|`. -/
theorem tendsto_smoothAbs (t : ℝ) :
    Tendsto (fun lam ↦ smoothAbs lam t) (𝓝[>] 0) (𝓝 |t|) := by
  have hup : Tendsto (fun lam : ℝ ↦ |t| + lam * Real.log 2) (𝓝[>] 0) (𝓝 |t|) := by
    have hcont : Continuous fun lam : ℝ ↦ |t| + lam * Real.log 2 := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact (abs_lt_smoothAbs hlam t).le
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact smoothAbs_le_abs_add hlam t

/-- For `0 < lam`, `smoothAbs lam` has derivative `Real.tanh (t / lam)` at every `t : ℝ`. -/
theorem hasDerivAt_smoothAbs {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    HasDerivAt (smoothAbs lam) (Real.tanh (t / lam)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (s / lam))
      (Real.exp (t / lam) * (1 / lam)) t :=
    (((hasDerivAt_id t).div_const lam).exp).congr_deriv (by simp only [id_eq])
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s / lam))
      (Real.exp (-t / lam) * (-1 / lam)) t :=
    ((((hasDerivAt_id t).neg).div_const lam).exp).congr_deriv
      (by simp only [Pi.neg_apply, id_eq])
  have hpos : Real.exp (t / lam) + Real.exp (-t / lam) ≠ 0 := by positivity
  have hlog := ((h1.fun_add h2).log hpos).const_mul lam
  refine hlog.congr_deriv ?_
  rw [Real.tanh_eq, ← neg_div]
  have hnum :
      lam * (Real.exp (t / lam) * (1 / lam) + Real.exp (-t / lam) * (-1 / lam)) =
        Real.exp (t / lam) - Real.exp (-t / lam) := by
    calc
      lam * (Real.exp (t / lam) * (1 / lam) + Real.exp (-t / lam) * (-1 / lam))
        = (Real.exp (t / lam) - Real.exp (-t / lam)) * (lam * (1 / lam)) := by ring
      _ = Real.exp (t / lam) - Real.exp (-t / lam) := by
          rw [mul_one_div_cancel hlam.ne', mul_one]
  rw [← mul_div_assoc, hnum]

/-- For `0 < lam`, the derivative of `smoothAbs lam` at `t` equals `Real.tanh (t / lam)`. -/
theorem deriv_smoothAbs {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    deriv (smoothAbs lam) t = Real.tanh (t / lam) :=
  (hasDerivAt_smoothAbs hlam t).deriv

/-- Exponential quotient formula for the derivative of `smoothAbs lam` when `0 < lam`. -/
theorem deriv_smoothAbs_eq_exp {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    deriv (smoothAbs lam) t =
      (Real.exp (t / lam) - Real.exp (-t / lam)) /
        (Real.exp (t / lam) + Real.exp (-t / lam)) := by
  rw [deriv_smoothAbs hlam t, Real.tanh_eq, neg_div]

/-- For `0 < lam`, `smoothAbs lam` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_smoothAbs {lam : ℝ} (hlam : 0 < lam) : ContDiff ℝ ⊤ (smoothAbs lam) := by
  have heq : smoothAbs lam = fun t ↦ lam * smoothAbs 1 (t / lam) := by
    ext t
    have h := smoothAbs_mul_pos hlam 1 (t / lam)
    rw [mul_one, mul_div_cancel₀ t hlam.ne'] at h
    exact h
  have h1 : ContDiff ℝ ⊤ (smoothAbs 1) := by
    change ContDiff ℝ ⊤ (fun u : ℝ ↦ 1 * Real.log (Real.exp (u / 1) + Real.exp (-u / 1)))
    have hexp : ContDiff ℝ ⊤ (fun u : ℝ ↦ Real.exp (u / 1) + Real.exp (-u / 1)) :=
      (Real.contDiff_exp.comp (contDiff_id.div_const 1)).add
        (Real.contDiff_exp.comp (contDiff_id.neg.div_const 1))
    exact contDiff_const.mul (hexp.log fun u ↦ by positivity)
  rw [heq]
  exact contDiff_const.mul (h1.comp (contDiff_id.div_const lam))

/-- As `lam → 0` through positive reals, `Real.tanh (t / lam)` converges pointwise to
`Real.sign t`. -/
theorem tendsto_tanh_div_sign (t : ℝ) :
    Tendsto (fun lam ↦ Real.tanh (t / lam)) (𝓝[>] 0) (𝓝 (Real.sign t)) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht]
    exact Real.tendsto_tanh_atBot.comp (tendsto_div_nhdsGT_zero_atBot ht)
  · simp only [Real.sign_zero, zero_div, Real.tanh_zero]
    exact tendsto_const_nhds
  · rw [Real.sign_of_pos ht]
    exact Real.tendsto_tanh_atTop.comp (tendsto_div_nhdsGT_zero_atTop ht)

/-- As `lam → 0` through positive reals, `deriv (smoothAbs lam) t` converges pointwise to
`Real.sign t`. -/
theorem tendsto_deriv_smoothAbs_sign (t : ℝ) :
    Tendsto (fun lam ↦ deriv (smoothAbs lam) t) (𝓝[>] 0) (𝓝 (Real.sign t)) := by
  refine (tendsto_tanh_div_sign t).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact (deriv_smoothAbs hlam t).symm

end SmoothAbs

/-! ### Smoothly approximated minimum value function -/

section SmoothMin

variable {ι : Type*} [Fintype ι]

/-- The smoothly approximated minimum value function
$h^{\mu}_{\min}(\mathbf{x}) = -\mu \ln \left(\sum_{n} \exp(-x_n / \mu)\right)$ on
`EuclideanSpace ℝ ι`. -/
noncomputable def smoothMin (mu : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  -mu * Real.log (∑ n : ι, Real.exp (-x n / mu))

/-- Definitional expansion of `smoothMin`. -/
lemma smoothMin_def (mu : ℝ) (x : EuclideanSpace ℝ ι) :
    smoothMin mu x = -mu * Real.log (∑ n : ι, Real.exp (-x n / mu)) :=
  rfl

/-- `smoothMin mu x` is the negation of `ultraDiscretizationMax mu (-x)`. -/
theorem smoothMin_eq_neg_ultraDiscretizationMax_neg (mu : ℝ) (x : EuclideanSpace ℝ ι) :
    smoothMin mu x = -ultraDiscretizationMax mu (-x) := by
  simp only [smoothMin_def, ultraDiscretizationMax_def, PiLp.neg_apply, neg_mul]

/-- For `0 < mu`, `smoothMin mu x` agrees with the inverse-temperature `1 / mu` softmin
`Finset.univ.softmin (1 / mu) fun n ↦ x n`. -/
theorem smoothMin_eq_softmin {mu : ℝ} (hmu : 0 < mu) (x : EuclideanSpace ℝ ι) :
    smoothMin mu x = Finset.univ.softmin (1 / mu) fun n ↦ x n := by
  have hne : (1 / mu : ℝ) ≠ 0 := one_div_ne_zero hmu.ne'
  rw [Finset.softmin_def, Finset.logSumExp_def, eq_div_iff hne]
  have hsum : (∑ i : ι, Real.exp (-(1 / mu * x i))) = ∑ n : ι, Real.exp (-x n / mu) :=
    Finset.sum_congr rfl fun n _ ↦ by ring_nf
  rw [hsum]
  calc
    smoothMin mu x * (1 / mu)
      = -(Real.log (∑ n : ι, Real.exp (-x n / mu)) * (mu * (1 / mu))) := by
        rw [smoothMin_def]; ring
    _ = -Real.log (∑ n : ι, Real.exp (-x n / mu)) := by
        rw [mul_one_div_cancel hmu.ne', mul_one]

/-- Lower sandwich bound: for `0 < mu` on a nonempty index type, `smoothMin mu x` is at least the
minimum coordinate of `x` minus `mu * Real.log (Fintype.card ι)`. -/
theorem inf'_sub_le_smoothMin [Nonempty ι] {mu : ℝ} (hmu : 0 < mu)
    (x : EuclideanSpace ℝ ι) :
    (Finset.univ.inf' Finset.univ_nonempty fun n ↦ x n) -
        mu * Real.log (Fintype.card ι) ≤
      smoothMin mu x := by
  rw [smoothMin_eq_softmin hmu x]
  have h :=
    Finset.inf'_sub_log_card_div_le_softmin Finset.univ_nonempty (one_div_pos.mpr hmu)
      (fun n ↦ x n)
  have hdiv :
      Real.log (Finset.univ : Finset ι).card / (1 / mu) =
        mu * Real.log (Fintype.card ι) := by
    rw [Finset.card_univ, one_div, div_inv_eq_mul, mul_comm]
  linarith

/-- Upper sandwich bound: for `0 < mu` on a nonempty index type, `smoothMin mu x` does not exceed
the minimum coordinate of `x`. -/
theorem smoothMin_le_inf' [Nonempty ι] {mu : ℝ} (hmu : 0 < mu) (x : EuclideanSpace ℝ ι) :
    smoothMin mu x ≤ Finset.univ.inf' Finset.univ_nonempty fun n ↦ x n := by
  rw [smoothMin_eq_softmin hmu x]
  exact Finset.softmin_le_inf' Finset.univ_nonempty (one_div_pos.mpr hmu) fun n ↦ x n

/-- As `mu → 0` through positive reals on a nonempty index type, `smoothMin mu x` converges to
the finite minimum coordinate of `x`. -/
theorem tendsto_smoothMin [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    Tendsto (fun mu ↦ smoothMin mu x) (𝓝[>] 0)
      (𝓝 (Finset.univ.inf' Finset.univ_nonempty fun n ↦ x n)) := by
  set xmin := Finset.univ.inf' Finset.univ_nonempty fun n ↦ x n
  have hlow :
      Tendsto (fun mu : ℝ ↦ xmin - mu * Real.log (Fintype.card ι)) (𝓝[>] 0) (𝓝 xmin) := by
    have hcont : Continuous fun mu : ℝ ↦ xmin - mu * Real.log (Fintype.card ι) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with mu hmu
    exact inf'_sub_le_smoothMin hmu x
  · filter_upwards [self_mem_nhdsWithin] with mu hmu
    exact smoothMin_le_inf' hmu x

/-- For `0 < mu`, `smoothMin mu` is infinitely differentiable (`C^∞`) on `EuclideanSpace ℝ ι`. -/
theorem contDiff_smoothMin {mu : ℝ} (hmu : 0 < mu) :
    ContDiff ℝ ⊤ (smoothMin mu : EuclideanSpace ℝ ι → ℝ) := by
  rw [funext (smoothMin_eq_softmin hmu)]
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hzero :
        (fun x : EuclideanSpace ℝ ι ↦ Finset.univ.softmin (1 / mu) fun n ↦ x n) =
          fun _ ↦ 0 := by
      ext x
      rw [Finset.softmin_def, Finset.logSumExp_def, Finset.univ_eq_empty_iff.mpr hEmpty,
        Finset.sum_empty, Real.log_zero, neg_zero, zero_div]
    rw [hzero]
    exact contDiff_const
  · simp_rw [Finset.softmin_def, Finset.logSumExp_def]
    have hsum :
        ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, Real.exp (-(1 / mu * x i))) :=
      ContDiff.sum fun i _ ↦
        Real.contDiff_exp.comp
          ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).neg)
    have hpos : ∀ x : EuclideanSpace ℝ ι, (∑ i : ι, Real.exp (-(1 / mu * x i))) ≠ 0 :=
      fun x ↦ (Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
    exact ((hsum.log hpos).neg).div_const (1 / mu)

/-- Explicit `HasGradientAt` formula for `smoothMin mu` (`0 < mu`): the gradient at `x` has
`n`-th coordinate `Real.exp (-x n / mu) / ∑ k, Real.exp (-x k / mu)`. -/
theorem hasGradientAt_smoothMin {mu : ℝ} (hmu : 0 < mu) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (smoothMin mu)
      ((WithLp.equiv 2 (ι → ℝ)).symm fun n ↦
        Real.exp (-x n / mu) / ∑ k : ι, Real.exp (-x k / mu))
      x := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hzero : (smoothMin mu : EuclideanSpace ℝ ι → ℝ) = fun _ ↦ 0 := by
      ext y
      rw [smoothMin_def, Finset.univ_eq_empty_iff.mpr hEmpty, Finset.sum_empty,
        Real.log_zero, mul_zero]
    have hg :
        ((WithLp.equiv 2 (ι → ℝ)).symm fun n ↦
          Real.exp (-x n / mu) / ∑ k : ι, Real.exp (-x k / mu)) = 0 :=
      PiLp.ext fun i ↦ hEmpty.elim i
    rw [hzero, hg]
    exact hasGradientAt_const x 0
  · set S : EuclideanSpace ℝ ι → ℝ := fun y ↦ ∑ k : ι, Real.exp (-y k / mu)
    have hterm (k : ι) :
        HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ Real.exp (-y k / mu))
          ((Real.exp (-x k / mu) * (-1 / mu)) • EuclideanSpace.proj (𝕜 := ℝ) k) x := by
      have hd :
          HasDerivAt (fun t : ℝ ↦ Real.exp (-t / mu))
            (Real.exp (-x k / mu) * (-1 / mu)) (x k) :=
        ((((hasDerivAt_id (x k)).neg).div_const mu).exp).congr_deriv
          (by simp only [Pi.neg_apply, id_eq])
      refine (hd.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt).congr_fderiv ?_
      ext v
      simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    have hS :
        HasFDerivAt S
          (∑ k : ι, (Real.exp (-x k / mu) * (-1 / mu)) • EuclideanSpace.proj (𝕜 := ℝ) k) x :=
      HasFDerivAt.fun_sum fun k _ ↦ hterm k
    have hS_pos : 0 < S x :=
      Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hF := (hS.log hS_pos.ne').const_mul (-mu)
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hF.congr_fderiv ?_
    ext y
    simp only [smul_apply, sum_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      WithLp.equiv_symm_apply]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      -mu * ((S x)⁻¹ * (Real.exp (-x k / mu) * (-1 / mu) * y k))
        = y k * (Real.exp (-x k / mu) / S x) * (mu * (1 / mu)) := by
            rw [div_eq_mul_inv]; ring
      _ = y k * (Real.exp (-x k / mu) / S x) := by
            rw [mul_one_div_cancel hmu.ne', mul_one]

/-- Coordinate formula for the gradient `∇ (smoothMin mu) x` at `n : ι` when `0 < mu`. -/
theorem gradient_smoothMin_apply {mu : ℝ} (hmu : 0 < mu) (x : EuclideanSpace ℝ ι)
    (n : ι) :
    (∇ (smoothMin mu) x) n =
      Real.exp (-x n / mu) / ∑ k : ι, Real.exp (-x k / mu) := by
  rw [(hasGradientAt_smoothMin hmu x).gradient]
  rfl

/-- For `0 < mu`, the `n`-th coordinate of `∇ (smoothMin mu) x` equals the softmax weight
`Finset.univ.softmax (fun k ↦ -x k / mu) n`. -/
theorem gradient_smoothMin_eq_softmax {mu : ℝ} (hmu : 0 < mu) (x : EuclideanSpace ℝ ι)
    (n : ι) :
    (∇ (smoothMin mu) x) n = Finset.univ.softmax (fun k ↦ -x k / mu) n := by
  rw [gradient_smoothMin_apply hmu x n, Finset.softmax_apply]

end SmoothMin

/-! ### Smoothly approximated Euclidean $\ell_2$ norm -/

section SmoothL2

variable {ι : Type*} [Fintype ι]

/-- The smoothly approximated $\ell_2$ norm
$h^{\lambda}_{\ell_2}(\mathbf{x}) =
\left(\sum_n \left(\lambda \ln(\exp(x_n / \lambda) + \exp(-x_n / \lambda))\right)^2\right)^{1/2}$
on `EuclideanSpace ℝ ι`. -/
noncomputable def smoothL2 (lam : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (∑ n : ι, (lam * Real.log (Real.exp (x n / lam) + Real.exp (-x n / lam))) ^ 2)

/-- Definitional expansion of `smoothL2`. -/
lemma smoothL2_def (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    smoothL2 lam x =
      Real.sqrt
        (∑ n : ι, (lam * Real.log (Real.exp (x n / lam) + Real.exp (-x n / lam))) ^ 2) :=
  rfl

/-- `smoothL2 lam x` is the square root of the sum of squared `smoothAbs lam` coordinates. -/
theorem smoothL2_eq_sqrt_sum_smoothAbs_sq (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    smoothL2 lam x = Real.sqrt (∑ n : ι, (smoothAbs lam (x n)) ^ 2) :=
  rfl

/-- For `0 < lam`, `smoothL2 lam x` is bounded below by
`Real.sqrt (Fintype.card ι) * (lam * Real.log 2)`. -/
theorem sqrt_card_mul_log_two_le_smoothL2 {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ ι) :
    Real.sqrt (Fintype.card ι) * (lam * Real.log 2) ≤ smoothL2 lam x := by
  set c := lam * Real.log 2
  have hc : 0 < c := mul_pos hlam (Real.log_pos one_lt_two)
  have hsum : (Fintype.card ι : ℝ) * c ^ 2 ≤ ∑ n : ι, (smoothAbs lam (x n)) ^ 2 := by
    calc
      (Fintype.card ι : ℝ) * c ^ 2
        = ∑ _n : ι, c ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ n : ι, (smoothAbs lam (x n)) ^ 2 :=
          Finset.sum_le_sum fun n _ ↦
            pow_le_pow_left₀ hc.le (mul_log_two_le_smoothAbs hlam (x n)) 2
  rw [smoothL2_eq_sqrt_sum_smoothAbs_sq, ← Real.sqrt_sq hc.le,
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt hsum

/-- On a nonempty index type with `0 < lam`, `smoothL2 lam x` is strictly positive for all `x`. -/
theorem smoothL2_pos [Nonempty ι] {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ ι) :
    0 < smoothL2 lam x := by
  have hcard : 0 < Real.sqrt (Fintype.card ι) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact (mul_pos hcard (mul_pos hlam (Real.log_pos one_lt_two))).trans_le
    (sqrt_card_mul_log_two_le_smoothL2 hlam x)

/-- On a nonempty index type with `0 < lam`, the range of `smoothL2 lam` is
`Set.Ici (Real.sqrt (Fintype.card ι) * (lam * Real.log 2))`. -/
theorem range_smoothL2 [Nonempty ι] {lam : ℝ} (hlam : 0 < lam) :
    Set.range (smoothL2 lam : EuclideanSpace ℝ ι → ℝ) =
      Set.Ici (Real.sqrt (Fintype.card ι) * (lam * Real.log 2)) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact sqrt_card_mul_log_two_le_smoothL2 hlam x
  · intro hy
    rw [Set.mem_Ici] at hy
    have hsqrt : 0 < Real.sqrt (Fintype.card ι) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    set z := y / Real.sqrt (Fintype.card ι)
    have hz_mem : z ∈ Set.Ici (lam * Real.log 2) := by
      rw [Set.mem_Ici, le_div_iff₀ hsqrt, mul_comm]
      exact hy
    rw [← range_smoothAbs hlam] at hz_mem
    obtain ⟨t, ht⟩ := hz_mem
    have hz_nonneg : 0 ≤ z :=
      (mul_pos hlam (Real.log_pos one_lt_two)).le.trans (ht ▸ mul_log_two_le_smoothAbs hlam t)
    refine ⟨(WithLp.equiv 2 (ι → ℝ)).symm fun _ ↦ t, ?_⟩
    rw [smoothL2_eq_sqrt_sum_smoothAbs_sq]
    simp only [WithLp.equiv_symm_apply, ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hz_nonneg,
      mul_div_cancel₀ y hsqrt.ne']

/-- As `lam → 0` through positive reals, `smoothL2 lam x` converges to `‖x‖`. -/
theorem tendsto_smoothL2 (x : EuclideanSpace ℝ ι) :
    Tendsto (fun lam ↦ smoothL2 lam x) (𝓝[>] 0) (𝓝 ‖x‖) := by
  simp_rw [smoothL2_eq_sqrt_sum_smoothAbs_sq]
  have hsum :
      Tendsto (fun lam : ℝ ↦ ∑ n : ι, (smoothAbs lam (x n)) ^ 2) (𝓝[>] 0)
        (𝓝 (∑ n : ι, |x n| ^ 2)) :=
    tendsto_sum_finset Finset.univ (fun n lam ↦ (smoothAbs lam (x n)) ^ 2) (fun n ↦ |x n| ^ 2)
      fun n _ ↦ (tendsto_smoothAbs (x n)).pow 2
  have hnorm : Real.sqrt (∑ n : ι, |x n| ^ 2) = ‖x‖ := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs]
  rw [← hnorm]
  exact Real.continuous_sqrt.continuousAt.tendsto.comp hsum

/-- For `0 < lam`, `smoothL2 lam` is infinitely differentiable (`C^∞`) on `EuclideanSpace ℝ ι`. -/
theorem contDiff_smoothL2 {lam : ℝ} (hlam : 0 < lam) :
    ContDiff ℝ ⊤ (smoothL2 lam : EuclideanSpace ℝ ι → ℝ) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hzero : (smoothL2 lam : EuclideanSpace ℝ ι → ℝ) = fun _ ↦ 0 := by
      ext x
      rw [smoothL2_def, Finset.univ_eq_empty_iff.mpr hEmpty, Finset.sum_empty, Real.sqrt_zero]
    rw [hzero]
    exact contDiff_const
  · have hsum :
        ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ ι ↦ ∑ n : ι, (smoothAbs lam (x n)) ^ 2) :=
      ContDiff.sum fun n _ ↦
        ((contDiff_smoothAbs hlam).comp (EuclideanSpace.proj (𝕜 := ℝ) n).contDiff).pow 2
    have hne : ∀ x : EuclideanSpace ℝ ι, (∑ n : ι, (smoothAbs lam (x n)) ^ 2) ≠ 0 :=
      fun x ↦
        (Finset.sum_pos (fun n _ ↦ pow_pos (smoothAbs_pos hlam (x n)) 2)
          Finset.univ_nonempty).ne'
    exact hsum.sqrt hne

/-- Explicit `HasGradientAt` formula for `smoothL2 lam` (`0 < lam`) on `EuclideanSpace ℝ ι`. -/
theorem hasGradientAt_smoothL2 {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (smoothL2 lam)
      ((WithLp.equiv 2 (ι → ℝ)).symm fun n ↦
        Real.tanh (x n / lam) * (smoothAbs lam (x n) / smoothL2 lam x))
      x := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hzero : (smoothL2 lam : EuclideanSpace ℝ ι → ℝ) = fun _ ↦ 0 := by
      ext y
      rw [smoothL2_def, Finset.univ_eq_empty_iff.mpr hEmpty, Finset.sum_empty, Real.sqrt_zero]
    have hg :
        ((WithLp.equiv 2 (ι → ℝ)).symm fun n ↦
          Real.tanh (x n / lam) * (smoothAbs lam (x n) / smoothL2 lam x)) = 0 :=
      PiLp.ext fun i ↦ hEmpty.elim i
    rw [hg, hzero]
    exact hasGradientAt_const x 0
  · set S : EuclideanSpace ℝ ι → ℝ := fun y ↦ ∑ k : ι, (smoothAbs lam (y k)) ^ 2
    have hterm (k : ι) :
        HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ (smoothAbs lam (y k)) ^ 2)
          ((2 * smoothAbs lam (x k) * Real.tanh (x k / lam)) •
            EuclideanSpace.proj (𝕜 := ℝ) k) x := by
      have hd :
          HasDerivAt (fun t : ℝ ↦ (smoothAbs lam t) ^ 2)
            (2 * smoothAbs lam (x k) * Real.tanh (x k / lam)) (x k) :=
        ((hasDerivAt_smoothAbs hlam (x k)).pow 2).congr_deriv (by ring)
      refine (hd.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt).congr_fderiv ?_
      ext v
      simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    have hS :
        HasFDerivAt S
          (∑ k : ι,
            (2 * smoothAbs lam (x k) * Real.tanh (x k / lam)) •
              EuclideanSpace.proj (𝕜 := ℝ) k) x :=
      HasFDerivAt.fun_sum fun k _ ↦ hterm k
    have hS_pos : 0 < S x :=
      Finset.sum_pos (fun k _ ↦ pow_pos (smoothAbs_pos hlam (x k)) 2) Finset.univ_nonempty
    have hF : HasFDerivAt (smoothL2 lam) ((1 / (2 * smoothL2 lam x)) • _) x :=
      hS.sqrt hS_pos.ne'
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hF.congr_fderiv ?_
    ext y
    simp only [smul_apply, sum_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      WithLp.equiv_symm_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Coordinate formula for the gradient `∇ (smoothL2 lam) x` at `n : ι` when `0 < lam`. -/
theorem gradient_smoothL2_apply {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ ι)
    (n : ι) :
    (∇ (smoothL2 lam) x) n =
      Real.tanh (x n / lam) * (smoothAbs lam (x n) / smoothL2 lam x) := by
  rw [(hasGradientAt_smoothL2 hlam x).gradient]
  rfl

end SmoothL2

end Papers.arxiv_2509_19886
