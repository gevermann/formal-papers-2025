module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Christophe Vignat, "Further
   Classes of Series Involving Central Binomial Coefficients", arXiv:2511.00109,
   https://arxiv.org/abs/2511.00109v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.RingTheory.Binomial
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Residue Limits, Boyadzhiev Binomial Transform, Log-Power Integrals, and Beta Series

This module formalizes four standalone analytic and combinatorial results from Karl Dilcher and
Christophe Vignat, *Further Classes of Series Involving Central Binomial Coefficients*
(`arXiv:2511.00109v1`, Sections 4, 6, and 7). All proofs hold under standard Lean axioms:

1. **Digamma–trigamma residue and Gamma-quotient limits (Section 4)**: the residue
   $\mathrm{Res}(\psi(z)^2 - \psi'(z), 1 - m) = 2(\gamma - H_{m-1})$ for $m \ge 1$, together
   with the limiting evaluations of $\psi(z) / \Gamma(z)$ and
   $(\psi(z)^2 - \psi'(z)) / \Gamma(z)$ at nonpositive integer poles of $\Gamma$.
2. **Boyadzhiev's binomial-transform identity (Section 6)**: for bounded complex sequences
   $(a_k)$ and $z \in \mathbb{C}$ satisfying $z + 1 \ne 0$ and $\|2 z / (z + 1)\| < 1$,
   $$\sum_{n=0}^\infty \binom{2n}{n} a_n \frac{z^n}{4^n}
     = \frac{1}{(1 + z)^{1/2}} \sum_{n=0}^\infty \left(\frac{z}{z+1}\right)^n
       \frac{\binom{2n}{n}}{4^n} \sum_{k=0}^n \binom{n}{k} a_k.$$
3. **Log-power binomial integrals (Section 6)**: the basic evaluation
   $\int_0^1 x^{s - 1} (\log x)^p\,\mathrm{d}x = (-1)^p p! / s^{p+1}$ for $\mathrm{Re}(s) > 0$,
   yielding the reciprocal-power integral and finite binomial-sum representations.
4. **Euler Beta binomial series (Section 7)**: for $\mathrm{Re}(x) > 0$ and $y \notin -\mathbb{N}$,
   $$\sum_{k=0}^\infty \binom{k - x}{k} \frac{1}{y + k}
     = \frac{\Gamma(x)\,\Gamma(y)}{\Gamma(x + y)},$$
   proved via termwise integration of the binomial power series on $(0, 1)$ for
   $\mathrm{Re}(y) > 0$ followed by analytic continuation along
   $\mathbb{C} \setminus (-\mathbb{N})$.

## Main declarations

- `isPathConnected_compl_neg_natCast`, `isPreconnected_compl_neg_natCast`: path-connectedness
  and preconnectedness of $\mathbb{C} \setminus (-\mathbb{N})$.
- `tendsto_digamma_div_Gamma_neg_nat`, `tendsto_digamma_div_Gamma_one_sub`,
  `residue_digamma_sq_sub_polygamma`, `residue_digamma_sq_sub_polygamma_one_sub`,
  `residue_digamma_sq_sub_polygamma_zero`, `tendsto_digamma_sq_sub_polygamma_div_Gamma`,
  `tendsto_digamma_sq_sub_polygamma_one_sub_div_Gamma`: Section 4 residue and limit lemmas.
- `norm_lt_one_of_two_mul_div_add_one_lt_one`, `re_add_one_pos_of_two_mul_div_add_one_lt_one`,
  `two_mul_div_add_one_norm_lt_one_of_norm_lt_one_third`,
  `two_mul_div_add_one_norm_lt_one_of_real_mem_Ioo`, `centralBinomHalf_mul_choose_eq`,
  `hasSum_boyadzhiev`, `summable_boyadzhiev_lhs`, `summable_boyadzhiev_rhs`,
  `hasSum_boyadzhiev_rhs`, `tsum_boyadzhiev`: Boyadzhiev's identity and convergence region.
- `intervalIntegrable_cpow_mul_log_pow`, `integral_rpow_mul_log_pow`,
  `hasIntegral_inv_pow_eq_integral`, `sum_choose_div_pow_eq_integral`,
  `sum_choose_div_two_mul_add_one_pow_eq_integral`,
  `real_sum_choose_div_two_mul_add_one_pow_eq_integral`: log-power binomial integrals.
- `ringChoose_natCast_sub_eq_neg_one_pow_mul`, `ringChoose_natCast_sub_one_half`,
  `norm_ringChoose_natCast_sub_le`, `summable_norm_ringChoose_div`, `summable_ringChoose_div`,
  `beta_eq_tsum_choose_div`, `tsum_choose_div_eq_Gamma_div`: Euler Beta binomial series.

## Source correspondence

- `further6.tex` (`arXiv:2511.00109v1`):
  - Section 4, eq. `(4.13)`: `tendsto_digamma_div_Gamma_neg_nat`,
    `tendsto_digamma_div_Gamma_one_sub`.
  - Section 4, `lem:4.6` / eqs. `(4.19)`–`(4.21)`: `residue_digamma_sq_sub_polygamma`,
    `residue_digamma_sq_sub_polygamma_one_sub` (with `1 ≤ m` matching the source's
    positive-integer convention $\mathbb{N} = \{1, 2, 3, \dots\}$; regularity at $z = 1$ is
    recorded in `residue_digamma_sq_sub_polygamma_zero`).
  - Section 4, eq. `(4.24)`: `tendsto_digamma_sq_sub_polygamma_div_Gamma`,
    `tendsto_digamma_sq_sub_polygamma_one_sub_div_Gamma`.
  - Section 6, eq. `(6.1)`: `hasSum_boyadzhiev` and companions under $\|2z/(z+1)\| < 1$ and
    bounded $(a_k)$.
  - Section 6, eqs. `(6.3)` and `(6.8)`: `integral_rpow_mul_log_pow`,
    `hasIntegral_inv_pow_eq_integral`, `sum_choose_div_pow_eq_integral`,
    `sum_choose_div_two_mul_add_one_pow_eq_integral`.
  - Section 7, eqs. `(6.11)` and `(6.14)`: `beta_eq_tsum_choose_div`,
    `tsum_choose_div_eq_Gamma_div`, `ringChoose_natCast_sub_one_half`.

## Formalization Notes

- In Section 6 (`arXiv:2511.00109v1`), eq. `(6.1)` is stated for $|z| < 1$ and bounded $(a_k)$,
  whereas the right-hand series converges absolutely under $\|2z/(z+1)\| < 1$
  (`hasSum_boyadzhiev`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Nat Real Topology

namespace Papers.arxiv_2511_00109

/-! ### Connectedness of `ℂ \ (-ℕ)` -/

/-- The complement `{z : ℂ | ∀ k : ℕ, z + k ≠ 0}` of the nonpositive integers is path-connected
in `ℂ`. -/
theorem isPathConnected_compl_neg_natCast :
    IsPathConnected {z : ℂ | ∀ k : ℕ, z + k ≠ 0} := by
  let U : Set ℂ := {z : ℂ | ∀ k : ℕ, z + k ≠ 0}
  have hre_sub : {z : ℂ | 0 < z.re} ⊆ U := fun z hz k hk ↦ by
    have hz' : 0 < z.re := hz
    have hr := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have him_pos_sub : {z : ℂ | 0 < z.im} ⊆ U := fun z hz k hk ↦ by
    have hz' : 0 < z.im := hz
    have hi := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.natCast_im, add_zero, Complex.zero_im] at hi
    linarith
  have him_neg_sub : {z : ℂ | z.im < 0} ⊆ U := fun z hz k hk ↦ by
    have hz' : z.im < 0 := hz
    have hi := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.natCast_im, add_zero, Complex.zero_im] at hi
    linarith
  have hpc_re : IsPathConnected {z : ℂ | 0 < z.re} :=
    (convex_halfSpace_re_gt 0).isPathConnected ⟨1, by norm_num⟩
  have hpc_im_pos : IsPathConnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_im_gt 0).isPathConnected ⟨Complex.I, by norm_num⟩
  have hpc_im_neg : IsPathConnected {z : ℂ | z.im < 0} :=
    (convex_halfSpace_im_lt 0).isPathConnected ⟨-Complex.I, by norm_num⟩
  have h1_mem : (1 : ℂ) ∈ U := hre_sub (by norm_num)
  have h1I_joined : JoinedIn U (1 : ℂ) (1 + Complex.I) :=
    (hpc_re.joinedIn 1 (by norm_num) (1 + Complex.I) (by norm_num)).mono hre_sub
  have h1negI_joined : JoinedIn U (1 : ℂ) (1 - Complex.I) :=
    (hpc_re.joinedIn 1 (by norm_num) (1 - Complex.I) (by norm_num)).mono hre_sub
  refine ⟨1, h1_mem, fun y hy ↦ ?_⟩
  rcases lt_trichotomy y.im 0 with hym | hym | hym
  · exact h1negI_joined.trans
      ((hpc_im_neg.joinedIn (1 - Complex.I) (by norm_num) y hym).mono him_neg_sub)
  · have hyU : y ∈ U := hy
    have hseg : JoinedIn U (y + Complex.I) y := by
      refine JoinedIn.symm ?_
      refine ⟨⟨⟨fun t ↦ y + (t : ℂ) * Complex.I, by fun_prop⟩, by simp, by simp⟩, fun t ↦ ?_⟩
      rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
      · have ht0' : (t : ℝ) = 0 := ht0.symm
        simpa [ht0'] using hyU
      · apply him_pos_sub
        simpa [hym] using ht_pos
    have h1_yI : JoinedIn U (1 : ℂ) (y + Complex.I) :=
      h1I_joined.trans ((hpc_im_pos.joinedIn (1 + Complex.I) (by norm_num)
        (y + Complex.I) (by simp [hym])).mono him_pos_sub)
    exact h1_yI.trans hseg
  · exact h1I_joined.trans
      ((hpc_im_pos.joinedIn (1 + Complex.I) (by norm_num) y hym).mono him_pos_sub)

/-- The complement `{z : ℂ | ∀ k : ℕ, z + k ≠ 0}` of the nonpositive integers is preconnected
in `ℂ`. -/
theorem isPreconnected_compl_neg_natCast :
    IsPreconnected {z : ℂ | ∀ k : ℕ, z + k ≠ 0} :=
  isPathConnected_compl_neg_natCast.isConnected.isPreconnected

/-! ### Section 4: Digamma–Trigamma Residue and Gamma-Quotient Limits -/

private lemma ne_neg_nat_of_mem_ball_punctured (n : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (-(n : ℂ)) 1 \ {-(n : ℂ)}) : ∀ k : ℕ, z ≠ -(k : ℂ) := by
  intro k hk
  rcases eq_or_ne k n with rfl | hkn
  · exact hz.2 hk
  · have hdist : ‖-(k : ℂ) - -(n : ℂ)‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm, hk] using hz.1
    have hnorm : ‖-(k : ℂ) - -(n : ℂ)‖ = |(n : ℝ) - (k : ℝ)| := by
      have hcast : -(k : ℂ) - -(n : ℂ) = (((n : ℝ) - (k : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hge : (1 : ℝ) ≤ |(n : ℝ) - (k : ℝ)| := by
      have : (1 : ℤ) ≤ |(n : ℤ) - (k : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hkn.symm))
      exact_mod_cast this
    linarith

private lemma digamma_div_Gamma_eq_neg_deriv_inv_Gamma {z : ℂ} (hz : ∀ k : ℕ, z ≠ -(k : ℂ)) :
    Complex.digamma z / Complex.Gamma z = -deriv (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) z := by
  have hΓ_ne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hz
  have hΓ_diff : DifferentiableAt ℂ Complex.Gamma z := Complex.differentiableAt_Gamma z hz
  have hinv : HasDerivAt (fun w : ℂ ↦ (Complex.Gamma w)⁻¹)
      (-deriv Complex.Gamma z / Complex.Gamma z ^ 2) z :=
    hΓ_diff.hasDerivAt.inv hΓ_ne
  rw [hinv.deriv, Complex.digamma_def, _root_.logDeriv_apply]
  field_simp [hΓ_ne]

/-- Limit of `digamma z / Gamma z` at a nonpositive integer `-n`:
$\lim_{z \to -n} \psi(z) / \Gamma(z) = (-1)^{n + 1} n!$. -/
theorem tendsto_digamma_div_Gamma_neg_nat (n : ℕ) :
    Tendsto (fun z : ℂ ↦ Complex.digamma z / Complex.Gamma z) (𝓝[≠] (-(n : ℂ)))
      (𝓝 ((-1 : ℂ) ^ (n + 1) * (n.factorial : ℂ))) := by
  let q : ℂ → ℂ := fun w ↦ (Complex.Gamma w)⁻¹
  have hq_an : AnalyticOnNhd ℂ (deriv q) Set.univ :=
    (Complex.differentiable_one_div_Gamma.differentiableOn.analyticOnNhd isOpen_univ).deriv
  have hq_cont : ContinuousAt (deriv q) (-(n : ℂ)) :=
    (hq_an (-(n : ℂ)) (Set.mem_univ _)).continuousAt
  have hq_deriv : deriv q (-(n : ℂ)) = (-1 : ℂ) ^ n * (n.factorial : ℂ) :=
    (Complex.hasDerivAt_inv_Gamma_neg_nat n).deriv
  have htend : Tendsto (fun z : ℂ ↦ -deriv q z) (𝓝[≠] (-(n : ℂ)))
      (𝓝 ((-1 : ℂ) ^ (n + 1) * (n.factorial : ℂ))) := by
    have hlim : Tendsto (fun z : ℂ ↦ -deriv q z) (𝓝[≠] (-(n : ℂ)))
        (𝓝 (-deriv q (-(n : ℂ)))) :=
      (hq_cont.tendsto.mono_left nhdsWithin_le_nhds).neg
    have hval : -deriv q (-(n : ℂ)) = (-1 : ℂ) ^ (n + 1) * (n.factorial : ℂ) := by
      rw [hq_deriv, pow_succ]; ring
    rwa [hval] at hlim
  have hev : (fun z : ℂ ↦ -deriv q z) =ᶠ[𝓝[≠] (-(n : ℂ))]
      fun z : ℂ ↦ Complex.digamma z / Complex.Gamma z := by
    have hmem : Metric.ball (-(n : ℂ)) 1 \ {-(n : ℂ)} ∈ 𝓝[≠] (-(n : ℂ)) :=
      sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds _ one_pos) _
    filter_upwards [hmem] with z hz
    exact (digamma_div_Gamma_eq_neg_deriv_inv_Gamma
      (ne_neg_nat_of_mem_ball_punctured n hz)).symm
  exact htend.congr' hev

/-- Limit of `digamma z / Gamma z` at `1 - m` for `1 ≤ m`:
$\lim_{z \to 1 - m} \psi(z) / \Gamma(z) = (-1)^m (m - 1)!$. -/
theorem tendsto_digamma_div_Gamma_one_sub {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun z : ℂ ↦ Complex.digamma z / Complex.Gamma z) (𝓝[≠] (1 - (m : ℂ)))
      (𝓝 ((-1 : ℂ) ^ m * ((m - 1).factorial : ℂ))) := by
  have h := tendsto_digamma_div_Gamma_neg_nat (m - 1)
  have hm_eq : -((m - 1 : ℕ) : ℂ) = 1 - (m : ℂ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]; ring
  have hexp : m - 1 + 1 = m := Nat.sub_add_cancel hm
  simpa only [hm_eq, hexp] using h

private def digammaShiftTail (m : ℕ) (z : ℂ) : ℂ :=
  Complex.digamma (z + m) - ∑ j ∈ Finset.range (m - 1), 1 / (z + j)

private lemma analyticAt_digammaShiftTail {m : ℕ} (hm : 1 ≤ m) :
    AnalyticAt ℂ (digammaShiftTail m) (1 - (m : ℂ)) := by
  have hz_add : ∀ k : ℕ, (1 - (m : ℂ) + m) + k ≠ 0 := fun k ↦ by
    have hcast : (1 - (m : ℂ) + m) + k = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    intro h
    rw [hcast] at h
    have hr := Complex.ofReal_eq_zero.mp h
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdig : AnalyticAt ℂ (fun z : ℂ ↦ Complex.digamma (z + m)) (1 - (m : ℂ)) := by
    have hadd : AnalyticAt ℂ (fun z : ℂ ↦ z + m) (1 - (m : ℂ)) :=
      (analyticAt_id (𝕜 := ℂ)).add analyticAt_const
    have ha := (Complex.analyticAt_polygamma 0 hz_add).comp_of_eq hadd rfl
    simpa [Function.comp_def, Complex.polygamma_zero] using ha
  have hsum : AnalyticAt ℂ (fun z : ℂ ↦ ∑ j ∈ Finset.range (m - 1), 1 / (z + j))
      (1 - (m : ℂ)) := by
    refine Finset.analyticAt_fun_sum _ fun j hj ↦ ?_
    have hj_lt : j < m - 1 := Finset.mem_range.mp hj
    have hden : (1 - (m : ℂ)) + j ≠ 0 := by
      have hcast : (1 - (m : ℂ)) + j = (((1 + (j : ℝ) - (m : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      intro h
      rw [hcast] at h
      have hr := Complex.ofReal_eq_zero.mp h
      have hj_le : (j : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : j + 2 ≤ m)
      linarith
    exact analyticAt_const.div ((analyticAt_id (𝕜 := ℂ)).add analyticAt_const) hden
  exact hdig.sub hsum

private lemma digammaShiftTail_eval {m : ℕ} (hm : 1 ≤ m) :
    digammaShiftTail m (1 - (m : ℂ)) =
      -(Real.eulerMascheroniConstant : ℂ) + (harmonic (m - 1) : ℂ) := by
  dsimp [digammaShiftTail]
  have hz1 : 1 - (m : ℂ) + m = 1 := by ring
  rw [hz1, Complex.digamma_one]
  have hsum : ∑ j ∈ Finset.range (m - 1), (1 : ℂ) / (1 - (m : ℂ) + j) =
      -((harmonic (m - 1) : ℚ) : ℂ) := by
    have hrefl := Finset.sum_range_reflect (fun i : ℕ ↦ -((1 : ℂ) / ((i : ℂ) + 1))) (m - 1)
    have hcongr : ∑ j ∈ Finset.range (m - 1), (1 : ℂ) / (1 - (m : ℂ) + j) =
        ∑ j ∈ Finset.range (m - 1), -((1 : ℂ) / (((m - 1 - 1 - j : ℕ) : ℂ) + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m - 1 := Finset.mem_range.mp hj
      have hden : ((m - 1 - 1 - j : ℕ) : ℂ) + 1 = -(1 - (m : ℂ) + j) := by
        have hnat : m - 1 - 1 - j + 1 + 1 + j = m := by omega
        have hcast : ((m - 1 - 1 - j + 1 + 1 + j : ℕ) : ℂ) = m := by exact_mod_cast hnat
        push_cast at hcast
        linear_combination hcast
      rw [hden, div_neg, neg_neg]
    rw [hcongr, hrefl, Finset.sum_neg_distrib]
    push_cast [harmonic]
    refine neg_inj.mpr ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [one_div]
  rw [hsum]
  ring

private lemma digamma_eq_neg_inv_add_tail_near {m : ℕ} (hm : 1 ≤ m) :
    (fun z : ℂ ↦ Complex.digamma z) =ᶠ[𝓝[≠] (1 - (m : ℂ))]
      fun z : ℂ ↦ -(z - (1 - (m : ℂ)))⁻¹ + digammaShiftTail m z := by
  have hz₀ : -((m - 1 : ℕ) : ℂ) = 1 - (m : ℂ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]; ring
  have hmem : Metric.ball (1 - (m : ℂ)) 1 \ {1 - (m : ℂ)} ∈ 𝓝[≠] (1 - (m : ℂ)) :=
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds _ one_pos) _
  filter_upwards [hmem] with z hz
  have hzne : ∀ k : ℕ, z ≠ -(k : ℂ) :=
    ne_neg_nat_of_mem_ball_punctured (m - 1) (by simpa only [hz₀] using hz)
  have hrec := Complex.digamma_apply_add_nat hzne m
  have hm_pred : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  have hsplit : ∑ j ∈ Finset.range m, (z + j)⁻¹ =
      (∑ j ∈ Finset.range (m - 1), 1 / (z + j)) + (z - (1 - (m : ℂ)))⁻¹ := by
    conv_lhs => rw [hm_pred, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ by rw [one_div]
    · rw [Nat.cast_sub hm, Nat.cast_one]
      congr 1; ring
  dsimp [digammaShiftTail]
  rw [hrec, hsplit]
  ring

private lemma digamma_sq_sub_polygamma_presentation {m : ℕ} (hm : 1 ≤ m) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h (1 - (m : ℂ)) ∧
      h (1 - (m : ℂ)) = 2 * ((Real.eulerMascheroniConstant : ℂ) - (harmonic (m - 1) : ℂ)) ∧
      (fun z : ℂ ↦ Complex.digamma z ^ 2 - Complex.polygamma 1 z) =ᶠ[𝓝[≠] (1 - (m : ℂ))]
        fun z : ℂ ↦ (z - (1 - (m : ℂ))) ^ (-1 : ℤ) • h z := by
  let z₀ : ℂ := 1 - (m : ℂ)
  let g := digammaShiftTail m
  have hg_an : AnalyticAt ℂ g z₀ := analyticAt_digammaShiftTail hm
  have htail : (fun z : ℂ ↦ Complex.digamma z) =ᶠ[𝓝[≠] z₀]
      fun z : ℂ ↦ -(z - z₀)⁻¹ + g z := digamma_eq_neg_inv_add_tail_near hm
  have hg_diff_nhds : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ g z :=
    hg_an.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
  have heq_open : ∃ s ∈ 𝓝[≠] z₀, IsOpen (s \ {z₀}) ∧
      ∀ z ∈ s \ {z₀}, Complex.digamma z = -(z - z₀)⁻¹ + g z ∧ DifferentiableAt ℂ g z := by
    obtain ⟨U, hU_eq, hU_open, hz₀U⟩ := eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp htail)
    obtain ⟨V, hV_diff, hV_open, hz₀V⟩ := eventually_nhds_iff.mp hg_diff_nhds
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (hU_open.mem_nhds hz₀U) (hV_open.mem_nhds hz₀V))
    refine ⟨Metric.ball z₀ δ,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z₀ hδ),
      Metric.isOpen_ball.sdiff isClosed_singleton, fun z hz ↦ ?_⟩
    have hzb := hball hz.1
    exact ⟨hU_eq z hzb.1 hz.2, hV_diff z hzb.2⟩
  obtain ⟨S, hS_mem, hS_open, hS_prop⟩ := heq_open
  let h : ℂ → ℂ := fun z ↦ -2 * g z + (z - z₀) * (g z ^ 2 - deriv g z)
  have hh_an : AnalyticAt ℂ h z₀ := by
    have hdg : AnalyticAt ℂ (deriv g) z₀ := hg_an.deriv
    exact (analyticAt_const.mul hg_an).add
      (((analyticAt_id (𝕜 := ℂ)).sub analyticAt_const).mul ((hg_an.pow 2).sub hdg))
  have hh_val : h z₀ = 2 * ((Real.eulerMascheroniConstant : ℂ) - (harmonic (m - 1) : ℂ)) := by
    dsimp [h, g]
    rw [sub_self, zero_mul, add_zero, digammaShiftTail_eval hm]
    ring
  refine ⟨h, hh_an, hh_val, ?_⟩
  filter_upwards [hS_mem, self_mem_nhdsWithin] with z hz hz_ne
  have hzm : z ∈ S \ {z₀} := ⟨hz, hz_ne⟩
  have hzw := hS_prop z hzm
  have hev_z : (fun w : ℂ ↦ Complex.digamma w) =ᶠ[𝓝 z] fun w : ℂ ↦ -(w - z₀)⁻¹ + g w := by
    filter_upwards [hS_open.mem_nhds hzm] with w hw
    exact (hS_prop w hw).1
  have hsub_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz_ne
  have hderiv_inv : HasDerivAt (fun w : ℂ ↦ -(w - z₀)⁻¹) ((z - z₀)⁻¹ ^ 2) z := by
    have hd := ((hasDerivAt_id z).sub_const z₀).inv hsub_ne
    refine hd.neg.congr_deriv ?_
    simp only [id_eq, neg_div, neg_neg, one_div, inv_pow]
  have hderiv_sum : HasDerivAt (fun w : ℂ ↦ -(w - z₀)⁻¹ + g w)
      ((z - z₀)⁻¹ ^ 2 + deriv g z) z :=
    hderiv_inv.add hzw.2.hasDerivAt
  have hpoly : Complex.polygamma 1 z = (z - z₀)⁻¹ ^ 2 + deriv g z := by
    rw [Complex.polygamma_one, hev_z.deriv_eq, hderiv_sum.deriv]
  rw [hzw.1, hpoly]
  change (-(z - z₀)⁻¹ + g z) ^ 2 - ((z - z₀)⁻¹ ^ 2 + deriv g z) =
    (z - z₀) ^ (-1 : ℤ) • (-2 * g z + (z - z₀) * (g z ^ 2 - deriv g z))
  rw [zpow_neg_one, smul_eq_mul]
  field_simp [hsub_ne]
  ring

/-- **Digamma–trigamma residue at nonpositive integers**: for every integer `m ≥ 1`,
$\mathrm{Res}(\psi(z)^2 - \psi'(z), -m + 1) = 2(\gamma - H_{m - 1})$. -/
theorem residue_digamma_sq_sub_polygamma {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.Contour.residue (fun z : ℂ ↦ Complex.digamma z ^ 2 - Complex.polygamma 1 z)
      (-(m : ℂ) + 1) =
      2 * ((Real.eulerMascheroniConstant : ℂ) - (harmonic (m - 1) : ℂ)) := by
  obtain ⟨h, hh_an, hh_val, hfg⟩ := digamma_sq_sub_polygamma_presentation hm
  have hpt : -(m : ℂ) + 1 = 1 - (m : ℂ) := by ring
  rw [hpt]
  have hres := TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) (le_refl _) hh_an hfg
  simpa [hh_val] using hres

/-- Companion form of `residue_digamma_sq_sub_polygamma` centered at `1 - m`. -/
theorem residue_digamma_sq_sub_polygamma_one_sub {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.Contour.residue (fun z : ℂ ↦ Complex.digamma z ^ 2 - Complex.polygamma 1 z)
      (1 - (m : ℂ)) =
      2 * ((Real.eulerMascheroniConstant : ℂ) - (harmonic (m - 1) : ℂ)) := by
  simpa only [sub_eq_neg_add] using residue_digamma_sq_sub_polygamma hm

/-- At `m = 0`, the point `-0 + 1 = 1` is a regular point of `ψ(z)^2 - ψ'(z)`, so its residue
there vanishes. -/
theorem residue_digamma_sq_sub_polygamma_zero :
    TauCeti.Contour.residue (fun z : ℂ ↦ Complex.digamma z ^ 2 - Complex.polygamma 1 z)
      (-((0 : ℕ) : ℂ) + 1) = 0 := by
  have hpt : -((0 : ℕ) : ℂ) + 1 = (1 : ℂ) := by norm_num
  rw [hpt]
  have hreg : ∀ k : ℕ, (1 : ℂ) + k ≠ 0 := fun k hk ↦ by
    have hr := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdig_eq : Complex.digamma = Complex.polygamma 0 :=
    funext fun z ↦ (Complex.polygamma_zero z).symm
  have han0 : AnalyticAt ℂ Complex.digamma (1 : ℂ) := by
    rw [hdig_eq]
    exact Complex.analyticAt_polygamma 0 hreg
  have han1 : AnalyticAt ℂ (Complex.polygamma 1) (1 : ℂ) := Complex.analyticAt_polygamma 1 hreg
  exact TauCeti.Contour.residue_eq_zero_of_analyticAt ((han0.pow 2).sub han1)

/-- Limit of `(ψ(z)^2 - ψ'(z)) / Γ(z)` at `z = 1 - m` for `m ≥ 1`:
$\lim_{z \to 1 - m} \frac{\psi(z)^2 - \psi'(z)}{\Gamma(z)}
  = (-1)^{m - 1} \cdot 2 (m - 1)! \, (\gamma - H_{m - 1})$. -/
theorem tendsto_digamma_sq_sub_polygamma_div_Gamma {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun z : ℂ ↦ (Complex.digamma z ^ 2 - Complex.polygamma 1 z) / Complex.Gamma z)
      (𝓝[≠] (1 - (m : ℂ)))
      (𝓝 ((-1 : ℂ) ^ (m - 1) * 2 * ((m - 1).factorial : ℂ) *
        (Real.eulerMascheroniConstant - harmonic (m - 1)))) := by
  let z₀ : ℂ := 1 - (m : ℂ)
  obtain ⟨h, hh_an, hh_val, hfg⟩ := digamma_sq_sub_polygamma_presentation hm
  have hz₀ : z₀ = -((m - 1 : ℕ) : ℂ) := by
    dsimp [z₀]; rw [Nat.cast_sub hm, Nat.cast_one]; ring
  have hslope : Tendsto (fun z : ℂ ↦ (z - z₀)⁻¹ * (Complex.Gamma z)⁻¹) (𝓝[≠] z₀)
      (𝓝 ((-1 : ℂ) ^ (m - 1) * ((m - 1).factorial : ℂ))) := by
    have hd := (Complex.hasDerivAt_inv_Gamma_neg_nat (m - 1)).tendsto_slope
    rw [← hz₀] at hd
    refine hd.congr' (Eventually.of_forall fun z ↦ ?_)
    have hΓ0 : (Complex.Gamma z₀)⁻¹ = 0 := by
      rw [hz₀, Complex.Gamma_neg_nat_eq_zero, inv_zero]
    rw [slope_def_field, hΓ0, sub_zero, div_eq_inv_mul]
  have hprod : Tendsto (fun z : ℂ ↦ h z * ((z - z₀)⁻¹ * (Complex.Gamma z)⁻¹)) (𝓝[≠] z₀)
      (𝓝 (2 * ((Real.eulerMascheroniConstant : ℂ) - (harmonic (m - 1) : ℂ)) *
        ((-1 : ℂ) ^ (m - 1) * ((m - 1).factorial : ℂ)))) := by
    have hh_tend : Tendsto h (𝓝[≠] z₀)
        (𝓝 (2 * ((Real.eulerMascheroniConstant : ℂ) - (harmonic (m - 1) : ℂ)))) := by
      simpa only [hh_val] using hh_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hh_tend.mul hslope
  have hcongr : (fun z : ℂ ↦ h z * ((z - z₀)⁻¹ * (Complex.Gamma z)⁻¹)) =ᶠ[𝓝[≠] z₀]
      fun z : ℂ ↦ (Complex.digamma z ^ 2 - Complex.polygamma 1 z) / Complex.Gamma z := by
    filter_upwards [hfg] with z hz
    rw [hz]
    simp only [zpow_neg_one, smul_eq_mul, div_eq_mul_inv]
    ring
  have hlim_eq : 2 * ((Real.eulerMascheroniConstant : ℂ) - (harmonic (m - 1) : ℂ)) *
      ((-1 : ℂ) ^ (m - 1) * ((m - 1).factorial : ℂ)) =
      (-1 : ℂ) ^ (m - 1) * 2 * ((m - 1).factorial : ℂ) *
        (Real.eulerMascheroniConstant - harmonic (m - 1)) := by ring
  rw [hlim_eq] at hprod
  exact hprod.congr' hcongr

/-- Shifted-variable form of `tendsto_digamma_sq_sub_polygamma_div_Gamma` as `μ → m`. -/
theorem tendsto_digamma_sq_sub_polygamma_one_sub_div_Gamma {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun μ : ℂ ↦
        (Complex.digamma (1 - μ) ^ 2 - Complex.polygamma 1 (1 - μ)) / Complex.Gamma (1 - μ))
      (𝓝[≠] (m : ℂ))
      (𝓝 ((-1 : ℂ) ^ (m - 1) * 2 * ((m - 1).factorial : ℂ) *
        (Real.eulerMascheroniConstant - harmonic (m - 1)))) := by
  have hcomp : Tendsto (fun μ : ℂ ↦ 1 - μ) (𝓝[≠] (m : ℂ)) (𝓝[≠] (1 - (m : ℂ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with μ (hμ : μ ≠ (m : ℂ)) hEq
      have hmem : (1 - μ : ℂ) = 1 - (m : ℂ) := hEq
      exact hμ (by linear_combination -hmem)
  exact (tendsto_digamma_sq_sub_polygamma_div_Gamma hm).comp hcomp

/-! ### Section 6: Boyadzhiev's Binomial-Transform Identity -/

/-- Whenever `z + 1 ≠ 0` and `‖2 * z / (z + 1)‖ < 1`, we necessarily have `‖z‖ < 1`. -/
theorem norm_lt_one_of_two_mul_div_add_one_lt_one {z : ℂ} (hz1 : z + 1 ≠ 0)
    (hz : ‖2 * z / (z + 1)‖ < 1) : ‖z‖ < 1 := by
  let u : ℂ := z / (z + 1)
  have hu_norm : ‖u‖ < 1 / 2 := by
    have h2 : ‖2 * z / (z + 1)‖ = 2 * ‖u‖ := by
      dsimp [u]
      rw [mul_div_assoc, norm_mul, Complex.norm_ofNat]
    linarith
  have h1u : 1 - u = 1 / (z + 1) := by
    dsimp [u]
    field_simp [hz1]
    ring
  have h1u_ne : 1 - u ≠ 0 := by rw [h1u]; exact one_div_ne_zero hz1
  have hz_eq : z = u / (1 - u) := by
    dsimp [u]
    rw [h1u]
    field_simp [hz1]
  have h1u_norm : 1 / 2 < ‖1 - u‖ := by
    have htri : (1 : ℝ) ≤ ‖1 - u‖ + ‖u‖ := by
      simpa using norm_add_le (1 - u) u
    linarith
  rw [hz_eq, norm_div]
  exact (div_lt_one (by positivity)).2 (hu_norm.trans h1u_norm)

/-- Under `z + 1 ≠ 0` and `‖2 * z / (z + 1)‖ < 1`, `0 < (1 + z).re` (so
`1 + z ∈ Complex.slitPlane`). -/
theorem re_add_one_pos_of_two_mul_div_add_one_lt_one {z : ℂ} (hz1 : z + 1 ≠ 0)
    (hz : ‖2 * z / (z + 1)‖ < 1) : 0 < (1 + z).re := by
  have hz_lt : ‖z‖ < 1 := norm_lt_one_of_two_mul_div_add_one_lt_one hz1 hz
  have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  rw [Complex.add_re, Complex.one_re]
  linarith [neg_abs_le z.re]

/-- Any `z : ℂ` with `‖z‖ < 1 / 3` satisfies `z + 1 ≠ 0` and `‖2 * z / (z + 1)‖ < 1`. -/
theorem two_mul_div_add_one_norm_lt_one_of_norm_lt_one_third {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    z + 1 ≠ 0 ∧ ‖2 * z / (z + 1)‖ < 1 := by
  have htri : 2 / 3 < ‖z + 1‖ := by
    have h1 : (1 : ℝ) - ‖z‖ ≤ ‖z + 1‖ := by
      simpa only [norm_one, add_comm] using norm_sub_le_norm_add (1 : ℂ) z
    linarith
  have hz1 : z + 1 ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨hz1, ?_⟩
  rw [norm_div, norm_mul, Complex.norm_ofNat]
  exact (div_lt_one (by linarith)).2 (by linarith)

/-- Any real `x ∈ (-1 / 3, 1)` satisfies `(x : ℂ) + 1 ≠ 0` and
`‖2 * (x : ℂ) / ((x : ℂ) + 1)‖ < 1`. -/
theorem two_mul_div_add_one_norm_lt_one_of_real_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 / 3 : ℝ) 1) :
    (x : ℂ) + 1 ≠ 0 ∧ ‖2 * (x : ℂ) / ((x : ℂ) + 1)‖ < 1 := by
  have hx1_pos : 0 < x + 1 := by linarith [hx.1]
  have hx1_ne : (x : ℂ) + 1 ≠ 0 := by exact_mod_cast hx1_pos.ne'
  refine ⟨hx1_ne, ?_⟩
  have hcast : 2 * (x : ℂ) / ((x : ℂ) + 1) = (((2 * x / (x + 1) : ℝ)) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor
  · rw [lt_div_iff₀ hx1_pos]; linarith [hx.1]
  · rw [div_lt_iff₀ hx1_pos]; linarith [hx.2]

/-- Binomial-absorption identity for normalized central binomial coefficients:
$c_{k + m} \binom{k + m}{k} = c_k \binom{k + m - 1/2}{m}$. -/
theorem centralBinomHalf_mul_choose_eq (k m : ℕ) :
    (Real.centralBinomHalf (k + m) : ℂ) * ((k + m).choose k : ℂ) =
      (Real.centralBinomHalf k : ℂ) * Ring.choose (((k : ℂ) + 1 / 2) + m - 1) m := by
  have hreal : ((k + m).choose k : ℝ) * Real.centralBinomHalf (k + m) =
      Real.centralBinomHalf k * Ring.choose (((k : ℝ) + 1 / 2) + m - 1) m := by
    have hsmul := Ring.choose_smul_choose (-1 / 2 : ℝ) (Nat.le_add_right k m)
    rw [Nat.add_sub_cancel_left] at hsmul
    have hmul := congrArg (fun t : ℝ ↦ (-1 : ℝ) ^ (k + m) * t) hsmul
    rw [nsmul_eq_mul] at hmul
    have hlhs : (-1 : ℝ) ^ (k + m) * (((k + m).choose k : ℝ) * Ring.choose (-1 / 2 : ℝ) (k + m)) =
        ((k + m).choose k : ℝ) * Real.centralBinomHalf (k + m) := by
      rw [Real.centralBinomHalf_eq_neg_one_pow_mul_choose]
      ring
    have hrhs1 : (-1 : ℝ) ^ k * Ring.choose (-1 / 2 : ℝ) k = Real.centralBinomHalf k :=
      (Real.centralBinomHalf_eq_neg_one_pow_mul_choose k).symm
    have hrhs2 : (-1 : ℝ) ^ m * Ring.choose (-1 / 2 - (k : ℝ)) m =
        Ring.choose (((k : ℝ) + 1 / 2) + m - 1) m := by
      have hneg := Ring.choose_neg ((k : ℝ) + 1 / 2) m
      rw [show -((k : ℝ) + 1 / 2) = -1 / 2 - (k : ℝ) by ring, Units.smul_def, zsmul_eq_mul,
        Int.cast_negOnePow_natCast] at hneg
      have h1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
        rw [← mul_pow]; norm_num
      rw [hneg, ← mul_assoc, h1, one_mul]
    rw [hlhs] at hmul
    rw [hmul, pow_add]
    calc
      (-1 : ℝ) ^ k * (-1 : ℝ) ^ m *
          (Ring.choose (-1 / 2 : ℝ) k * Ring.choose (-1 / 2 - (k : ℝ)) m)
        = ((-1 : ℝ) ^ k * Ring.choose (-1 / 2 : ℝ) k) *
            ((-1 : ℝ) ^ m * Ring.choose (-1 / 2 - (k : ℝ)) m) := by ring
      _ = Real.centralBinomHalf k * Ring.choose (((k : ℝ) + 1 / 2) + m - 1) m := by
          rw [hrhs1, hrhs2]
  have hC := congrArg Complex.ofReal hreal
  push_cast at hC
  linear_combination hC

private lemma boyadzhiev_summable_prod {a : ℕ → ℂ} (ha : ∃ M : ℝ, ∀ k, ‖a k‖ ≤ M) {z : ℂ}
    (hz : ‖2 * z / (z + 1)‖ < 1) :
    Summable (Function.uncurry fun n k : ℕ ↦
      (z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) * (n.choose k : ℂ) * a k) := by
  obtain ⟨M, hM⟩ := ha
  let M' : ℝ := max M 0
  have hM' : ∀ k, ‖a k‖ ≤ M' := fun k ↦ (hM k).trans (le_max_left M 0)
  let u : ℂ := z / (z + 1)
  let g : ℕ → ℕ → ℂ := fun n k ↦ u ^ n * (Real.centralBinomHalf n : ℂ) * (n.choose k : ℂ) * a k
  have hu2 : ‖2 * u‖ < 1 := by
    simpa only [u, mul_div_assoc] using hz
  have h2u_norm : 2 * ‖u‖ < 1 := by
    simpa only [norm_mul, Complex.norm_ofNat] using hu2
  have hgeom : Summable fun n : ℕ ↦ M' * (2 * ‖u‖) ^ n :=
    (summable_geometric_of_lt_one (by positivity) h2u_norm).mul_left M'
  refine Summable.of_norm ?_
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun n ↦ summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ ?_, ?_⟩
  · have hnk : n < k := by simpa [Finset.mem_range, not_lt, Nat.lt_succ_iff] using hk
    simp [Nat.choose_eq_zero_of_lt hnk]
  · refine hgeom.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have htsum : ∑' k : ℕ, ‖Function.uncurry g (n, k)‖ =
        ∑ k ∈ Finset.range (n + 1), ‖g n k‖ := by
      simp only [Function.uncurry_apply_pair]
      refine tsum_eq_sum fun k hk ↦ ?_
      have hnk : n < k := by simpa [Finset.mem_range, not_lt, Nat.lt_succ_iff] using hk
      simp [g, Nat.choose_eq_zero_of_lt hnk]
    rw [htsum]
    calc
      ∑ k ∈ Finset.range (n + 1), ‖g n k‖
        = ∑ k ∈ Finset.range (n + 1),
            ‖u‖ ^ n * Real.centralBinomHalf n * (n.choose k : ℝ) * ‖a k‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [g]
          rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg
            (Real.centralBinomHalf_pos n).le, Complex.norm_natCast]
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            ‖u‖ ^ n * 1 * (n.choose k : ℝ) * M' := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hc1 : Real.centralBinomHalf n ≤ 1 := Real.centralBinomHalf_le_one n
          gcongr
          exact hM' k
      _ = M' * ‖u‖ ^ n * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = M' * (2 * ‖u‖) ^ n := by
          have hbin : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = (2 : ℝ) ^ n := by
            exact_mod_cast Nat.sum_range_choose n
          rw [hbin, mul_pow]
          ring

private lemma boyadzhiev_col_hasSum {a : ℕ → ℂ} {z : ℂ} (hz1 : z + 1 ≠ 0)
    (hz : ‖2 * z / (z + 1)‖ < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦ (z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) *
        (n.choose k : ℂ) * a k)
      ((1 + z) ^ (1 / 2 : ℂ) * ((Real.centralBinomHalf k : ℂ) * a k * z ^ k)) := by
  let u : ℂ := z / (z + 1)
  have hu_norm : ‖u‖ < 1 / 2 := by
    have h2 : 2 * ‖u‖ < 1 := by
      simpa only [u, mul_div_assoc, norm_mul, Complex.norm_ofNat] using hz
    linarith
  have hu_ball : u ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, Complex.dist_eq, sub_zero]
    exact ENNReal.ofReal_lt_one.mpr (by linarith)
  have h1u : 1 - u = (1 + z)⁻¹ := by
    dsimp [u]
    rw [add_comm 1 z]
    field_simp [hz1]
    ring
  have h1z_re : 0 < (1 + z).re := re_add_one_pos_of_two_mul_div_add_one_lt_one hz1 hz
  have h1z_arg : (1 + z).arg ≠ Real.pi := (Complex.arg_lt_pi_iff.mpr (Or.inl h1z_re.le)).ne
  have h1u_cpow : (1 / (1 - u) ^ ((k : ℂ) + 1 / 2)) =
      (1 + z) ^ ((k : ℂ) + 1 / 2) := by
    rw [h1u, Complex.inv_cpow (1 + z) ((k : ℂ) + 1 / 2) h1z_arg, one_div, inv_inv]
  have hfps := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero
    ((k : ℂ) + 1 / 2)).hasSum hu_ball
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hfps
  have hscaled := hfps.mul_left ((Real.centralBinomHalf k : ℂ) * a k * u ^ k)
  have hval : (Real.centralBinomHalf k : ℂ) * a k * u ^ k *
      (1 / (1 - u) ^ ((k : ℂ) + 1 / 2)) =
      (1 + z) ^ (1 / 2 : ℂ) * ((Real.centralBinomHalf k : ℂ) * a k * z ^ k) := by
    have h1z_ne : (1 + z) ≠ 0 := by intro h; simp [h] at h1z_re
    rw [h1u_cpow, add_comm (k : ℂ) (1 / 2 : ℂ), Complex.cpow_add _ _ h1z_ne,
      Complex.cpow_natCast]
    have huz : u * (1 + z) = z := by
      dsimp [u]; rw [add_comm 1 z]; field_simp [hz1]
    calc
      (Real.centralBinomHalf k : ℂ) * a k * u ^ k *
          ((1 + z) ^ (1 / 2 : ℂ) * (1 + z) ^ k)
        = (1 + z) ^ (1 / 2 : ℂ) * ((Real.centralBinomHalf k : ℂ) * a k * (u * (1 + z)) ^ k) := by
          rw [mul_pow]; ring
      _ = (1 + z) ^ (1 / 2 : ℂ) * ((Real.centralBinomHalf k : ℂ) * a k * z ^ k) := by
          rw [huz]
  rw [hval] at hscaled
  refine (hasSum_nat_add_iff' k).mp ?_
  have hzero : ∑ n ∈ Finset.range k, u ^ n * (Real.centralBinomHalf n : ℂ) *
      (n.choose k : ℂ) * a k = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hn)]
  rw [hzero, sub_zero]
  refine hscaled.congr_fun fun m ↦ ?_
  rw [add_comm m k]
  have hbin := centralBinomHalf_mul_choose_eq k m
  exact (calc
    (Real.centralBinomHalf k : ℂ) * a k * u ^ k *
        (Ring.choose ((k : ℂ) + 1 / 2 + m - 1) m * u ^ m)
      = u ^ (k + m) * a k *
          ((Real.centralBinomHalf k : ℂ) * Ring.choose ((k : ℂ) + 1 / 2 + m - 1) m) := by
        rw [pow_add]; ring
    _ = u ^ (k + m) * a k *
          ((Real.centralBinomHalf (k + m) : ℂ) * ((k + m).choose k : ℂ)) := by
        rw [hbin]
    _ = u ^ (k + m) * (Real.centralBinomHalf (k + m) : ℂ) * ((k + m).choose k : ℂ) * a k := by
        ring).symm

/-- **Boyadzhiev's binomial-transform identity**: for any bounded sequence `a : ℕ → ℂ` and any
`z : ℂ` with `z + 1 ≠ 0` and `‖2 * z / (z + 1)‖ < 1`,
$$\sum_{n=0}^\infty \binom{2n}{n} a_n \frac{z^n}{4^n}
  = \frac{1}{(1 + z)^{1/2}} \sum_{n=0}^\infty \left(\frac{z}{z+1}\right)^n
    \frac{\binom{2n}{n}}{4^n} \sum_{k=0}^n \binom{n}{k} a_k.$$ -/
theorem hasSum_boyadzhiev {a : ℕ → ℂ} (ha : ∃ M : ℝ, ∀ k, ‖a k‖ ≤ M) {z : ℂ}
    (hz1 : z + 1 ≠ 0) (hz : ‖2 * z / (z + 1)‖ < 1) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℂ) * a n * (z / 4) ^ n)
      ((1 / (1 + z) ^ (1 / 2 : ℂ)) *
        ∑' n : ℕ, (z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) *
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a k) := by
  let g : ℕ → ℕ → ℂ := fun n k ↦
    (z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) * (n.choose k : ℂ) * a k
  have hprod : Summable (Function.uncurry g) := boyadzhiev_summable_prod ha hz
  have hrow (n : ℕ) : Summable (g n) :=
    summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ by
      simp [g, Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range, not_lt,
        Nat.lt_succ_iff] using hk)]
  have hcol (k : ℕ) : Summable (fun n ↦ g n k) := (boyadzhiev_col_hasSum (a := a) hz1 hz k).summable
  have hcomm : ∑' k : ℕ, ∑' n : ℕ, g n k = ∑' n : ℕ, ∑' k : ℕ, g n k :=
    hprod.tsum_comm' hrow hcol
  have hlhs_hasSum : HasSum (fun k : ℕ ↦
      (1 + z) ^ (1 / 2 : ℂ) * ((Real.centralBinomHalf k : ℂ) * a k * z ^ k))
      (∑' p : ℕ × ℕ, Function.uncurry g p.swap) := by
    refine (hprod.prod_symm.hasSum.prod_fiberwise fun k ↦ (hcol k).hasSum).congr_fun fun k ↦ ?_
    exact ((boyadzhiev_col_hasSum (a := a) hz1 hz k).tsum_eq).symm
  have hlhs_summ : Summable fun k : ℕ ↦
      (1 + z) ^ (1 / 2 : ℂ) * ((Real.centralBinomHalf k : ℂ) * a k * z ^ k) :=
    hlhs_hasSum.summable
  have hlhs_eq : ∑' k : ℕ, (1 + z) ^ (1 / 2 : ℂ) * ((Real.centralBinomHalf k : ℂ) * a k * z ^ k) =
      ∑' n : ℕ, (z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a k := by
    calc
      ∑' k : ℕ, (1 + z) ^ (1 / 2 : ℂ) * ((Real.centralBinomHalf k : ℂ) * a k * z ^ k)
        = ∑' k : ℕ, ∑' n : ℕ, g n k := tsum_congr fun k ↦
          ((boyadzhiev_col_hasSum (a := a) hz1 hz k).tsum_eq).symm
      _ = ∑' n : ℕ, ∑' k : ℕ, g n k := hcomm
      _ = ∑' n : ℕ, (z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) *
            ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a k := by
          refine tsum_congr fun n ↦ ?_
          rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
            simp [g, Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range, not_lt,
              Nat.lt_succ_iff] using hk)], Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by dsimp [g]; ring
  have h1z_re : 0 < (1 + z).re := re_add_one_pos_of_two_mul_div_add_one_lt_one hz1 hz
  have h1z_ne : (1 + z) ≠ 0 := by intro h; simp [h] at h1z_re
  have hpow_ne : (1 + z) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h1z_ne)
  have hsum_scaled := hlhs_summ.hasSum.mul_left (1 / (1 + z) ^ (1 / 2 : ℂ))
  rw [hlhs_eq] at hsum_scaled
  refine hsum_scaled.congr_fun fun n ↦ ?_
  rw [Real.centralBinomHalf_def, div_pow, Complex.ofReal_div, Complex.ofReal_pow,
    show ((4 : ℝ) : ℂ) = 4 by norm_num]
  field_simp [hpow_ne]
  push_cast
  ring

/-- Summability of the left-hand series in Boyadzhiev's identity. -/
theorem summable_boyadzhiev_lhs {a : ℕ → ℂ} (ha : ∃ M : ℝ, ∀ k, ‖a k‖ ≤ M) {z : ℂ}
    (hz1 : z + 1 ≠ 0) (hz : ‖2 * z / (z + 1)‖ < 1) :
    Summable fun n : ℕ ↦ (Nat.centralBinom n : ℂ) * a n * (z / 4) ^ n :=
  (hasSum_boyadzhiev ha hz1 hz).summable

/-- `HasSum` for the right-hand binomial-transform series in Boyadzhiev's identity. -/
theorem hasSum_boyadzhiev_rhs {a : ℕ → ℂ} (ha : ∃ M : ℝ, ∀ k, ‖a k‖ ≤ M) {z : ℂ}
    (hz1 : z + 1 ≠ 0) (hz : ‖2 * z / (z + 1)‖ < 1) :
    HasSum (fun n : ℕ ↦ (z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a k)
      ((1 + z) ^ (1 / 2 : ℂ) *
        ∑' n : ℕ, (Nat.centralBinom n : ℂ) * a n * (z / 4) ^ n) := by
  let g : ℕ → ℕ → ℂ := fun n k ↦
    (z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) * (n.choose k : ℂ) * a k
  have hprod : Summable (Function.uncurry g) := boyadzhiev_summable_prod ha hz
  have hrow (n : ℕ) : HasSum (g n)
      ((z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a k) := by
    have hfin : HasSum (g n) (∑ k ∈ Finset.range (n + 1), g n k) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        simp [g, Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range, not_lt,
          Nat.lt_succ_iff] using hk)]
    have heq : ∑ k ∈ Finset.range (n + 1), g n k =
        (z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) *
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [g]; ring
    rw [heq] at hfin
    exact hfin
  have hsumm : Summable fun n : ℕ ↦ (z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) *
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a k :=
    (hprod.hasSum.prod_fiberwise hrow).summable
  have h1z_re : 0 < (1 + z).re := re_add_one_pos_of_two_mul_div_add_one_lt_one hz1 hz
  have h1z_ne : (1 + z) ≠ 0 := by intro h; simp [h] at h1z_re
  have hpow_ne : (1 + z) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h1z_ne)
  have hts := (hasSum_boyadzhiev ha hz1 hz).tsum_eq
  have hmul : (1 + z) ^ (1 / 2 : ℂ) *
      ∑' n : ℕ, (Nat.centralBinom n : ℂ) * a n * (z / 4) ^ n =
      ∑' n : ℕ, (z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a k := by
    rw [hts, ← mul_assoc, mul_one_div_cancel hpow_ne, one_mul]
  rw [hmul]
  exact hsumm.hasSum

/-- Summability of the right-hand binomial-transform series in Boyadzhiev's identity. -/
theorem summable_boyadzhiev_rhs {a : ℕ → ℂ} (ha : ∃ M : ℝ, ∀ k, ‖a k‖ ≤ M) {z : ℂ}
    (hz1 : z + 1 ≠ 0) (hz : ‖2 * z / (z + 1)‖ < 1) :
    Summable fun n : ℕ ↦ (z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) *
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a k :=
  (hasSum_boyadzhiev_rhs ha hz1 hz).summable

/-- `tsum` form of Boyadzhiev's binomial-transform identity. -/
theorem tsum_boyadzhiev {a : ℕ → ℂ} (ha : ∃ M : ℝ, ∀ k, ‖a k‖ ≤ M) {z : ℂ}
    (hz1 : z + 1 ≠ 0) (hz : ‖2 * z / (z + 1)‖ < 1) :
    ∑' n : ℕ, (Nat.centralBinom n : ℂ) * a n * (z / 4) ^ n =
      (1 / (1 + z) ^ (1 / 2 : ℂ)) *
        ∑' n : ℕ, (z / (z + 1)) ^ n * (Real.centralBinomHalf n : ℂ) *
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * a k :=
  (hasSum_boyadzhiev ha hz1 hz).tsum_eq

/-! ### Section 6: Log-Power Binomial Integrals -/

private lemma tendsto_rpow_mul_abs_log_pow_nhdsGT_zero {a : ℝ} (ha : 0 < a) (p : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ a * |Real.log x| ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hlo := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (p : ℝ) (by linarith : -a < 0))
    |>.tendsto_div_nhds_zero
  refine hlo.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Real.rpow_natCast, Real.rpow_neg hx.le, div_inv_eq_mul, mul_comm]

/-- Interval integrability of `(x : ℂ) ^ (s - 1) * (Real.log x : ℂ) ^ p` on `[0, 1]` for
`p : ℕ` and `0 < s.re`. -/
theorem intervalIntegrable_cpow_mul_log_pow (p : ℕ) {s : ℂ} (hs : 0 < s.re) :
    IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (Real.log x : ℂ) ^ p) volume 0 1 := by
  let r : ℝ := s.re / 2
  have hr : 0 < r := half_pos hs
  have hlim : Tendsto (fun x : ℝ ↦ x ^ r * |Real.log x| ^ p) (𝓝[>] 0) (𝓝 0) :=
    tendsto_rpow_mul_abs_log_pow_nhdsGT_zero hr p
  have hlt1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ^ r * |Real.log x| ^ p ≤ 1 :=
    (hlim.eventually (Iic_mem_nhds zero_lt_one)).mono fun _ hx ↦ hx
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp
    (Filter.inter_mem hlt1 (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)))
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by norm_num)
  have hδ'_lt1 : δ' < 1 := (min_le_right δ (1 / 2)).trans_lt (by norm_num)
  have hI0 : IntervalIntegrable
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (Real.log x : ℂ) ^ p) volume 0 δ' := by
    have hdom : IntervalIntegrable (fun x : ℝ ↦ x ^ (r - 1)) volume 0 δ' :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < r - 1)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hδ'_pos.le] at hdom ⊢
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_mem : x ∈ Ioo 0 δ := ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
    have hx_bd := (hδ_lt hx_mem).1
    have hx_pos : 0 < x := hx.1
    rw [norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.sub_re,
      Complex.one_re, Complex.norm_real, Real.norm_eq_abs]
    have hsplit : x ^ (s.re - 1) = x ^ (r - 1) * x ^ r := by
      rw [← Real.rpow_add hx_pos]
      congr 1; dsimp [r]; ring
    rw [hsplit, mul_assoc]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hx_pos.le _) hx_bd
  have hI1 : IntervalIntegrable
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (Real.log x : ℂ) ^ p) volume δ' 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hδ'_lt1.le]
    refine ContinuousOn.mul ?_ ?_
    · refine continuousOn_of_forall_continuousAt fun x hx ↦ ?_
      exact Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (hδ'_pos.trans_le hx.1).ne')
    · refine (ContinuousOn.comp Complex.continuous_ofReal.continuousOn ?_
        (Set.mapsTo_univ _ _)).pow p
      exact Real.continuousOn_log.mono fun x hx ↦ (hδ'_pos.trans_le hx.1).ne'
  exact hI0.trans hI1

/-- **Log-power integral identity**: for `p : ℕ` and `s : ℂ` with `0 < s.re`,
$$\int_0^1 x^{s - 1} (\log x)^p\,\mathrm{d}x = \frac{(-1)^p p!}{s^{p + 1}}.$$ -/
theorem integral_rpow_mul_log_pow (p : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (s - 1) * (Real.log x : ℂ) ^ p =
      (-1 : ℂ) ^ p * (p.factorial : ℂ) / s ^ (p + 1) := by
  have hs_ne : s ≠ 0 := by intro h; simp [h] at hs
  induction p with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    have hs1 : -1 < (s - 1).re := by simp [hs]
    rw [integral_cpow (Or.inl hs1)]
    have h0 : ((0 : ℝ) : ℂ) ^ (s - 1 + 1) = 0 := by
      rw [Complex.ofReal_zero, sub_add_cancel, Complex.zero_cpow hs_ne]
    rw [Complex.ofReal_one, Complex.one_cpow, h0, sub_zero, sub_add_cancel, one_div]
  | succ p ih =>
    let F : ℝ → ℂ := fun x ↦ ((x : ℂ) ^ s / s) * (Real.log x : ℂ) ^ (p + 1)
    let F' : ℝ → ℂ := fun x ↦
      (x : ℂ) ^ (s - 1) * (Real.log x : ℂ) ^ (p + 1) +
        (((p + 1 : ℕ) : ℂ) / s) * ((x : ℂ) ^ (s - 1) * (Real.log x : ℂ) ^ p)
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' x) x := fun x hx ↦ by
      have hx0 : x ≠ 0 := hx.1.ne'
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
      have hp1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ s / s) ((x : ℂ) ^ (s - 1)) x := by
        have hcp := (hasDerivAt_ofReal_cpow_const hx0 hs_ne).div_const s
        refine hcp.congr_deriv ?_
        rw [mul_div_cancel_left₀ _ hs_ne]
      have hlog : HasDerivAt (fun t : ℝ ↦ (Real.log t : ℂ)) (x : ℂ)⁻¹ x := by
        simpa only [Complex.ofReal_inv] using (Real.hasDerivAt_log hx0).ofReal_comp
      have hlogp : HasDerivAt (fun t : ℝ ↦ (Real.log t : ℂ) ^ (p + 1))
          (((p + 1 : ℕ) : ℂ) * (Real.log x : ℂ) ^ p * (x : ℂ)⁻¹) x := by
        simpa [Pi.pow_def] using hlog.pow (p + 1)
      refine (hp1.mul hlogp).congr_deriv ?_
      have hxs : (x : ℂ) ^ s * (x : ℂ)⁻¹ = (x : ℂ) ^ (s - 1) := by
        rw [Complex.cpow_sub _ _ hxC, Complex.cpow_one, div_eq_mul_inv]
      dsimp [F']
      calc
        (x : ℂ) ^ (s - 1) * (Real.log x : ℂ) ^ (p + 1) +
            (x : ℂ) ^ s / s * (((p + 1 : ℕ) : ℂ) * (Real.log x : ℂ) ^ p * (x : ℂ)⁻¹)
          = (x : ℂ) ^ (s - 1) * (Real.log x : ℂ) ^ (p + 1) +
              (((p + 1 : ℕ) : ℂ) / s) * (((x : ℂ) ^ s * (x : ℂ)⁻¹) * (Real.log x : ℂ) ^ p) := by
            ring
        _ = (x : ℂ) ^ (s - 1) * (Real.log x : ℂ) ^ (p + 1) +
              (((p + 1 : ℕ) : ℂ) / s) * ((x : ℂ) ^ (s - 1) * (Real.log x : ℂ) ^ p) := by
            rw [hxs]
    have htend0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim := ((tendsto_rpow_mul_abs_log_pow_nhdsGT_zero hs (p + 1)).const_mul ‖s‖⁻¹)
      rw [mul_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      dsimp [F]
      rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_pow,
        Complex.norm_real, Real.norm_eq_abs]
      ring
    have htend1 : Tendsto F (𝓝[<] 1) (𝓝 0) := by
      have hcont : ContinuousAt F 1 := by
        refine (ContinuousAt.div_const ?_ s).mul ?_
        · exact Complex.continuousAt_ofReal_cpow_const 1 s (Or.inr one_ne_zero)
        · exact (Complex.continuous_ofReal.continuousAt.comp
            (Real.continuousAt_log one_ne_zero)).pow (p + 1)
      have hF1 : F 1 = 0 := by simp [F]
      simpa [hF1] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hintF' : IntervalIntegrable F' volume 0 1 :=
      (intervalIntegrable_cpow_mul_log_pow (p + 1) hs).add
        ((intervalIntegrable_cpow_mul_log_pow p hs).const_mul _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
      hintF' htend0 htend1
    rw [sub_zero] at hftc
    have hsplit : ∫ x in (0 : ℝ)..1, F' x =
        (∫ x in (0 : ℝ)..1, (x : ℂ) ^ (s - 1) * (Real.log x : ℂ) ^ (p + 1)) +
          (((p + 1 : ℕ) : ℂ) / s) *
            ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (s - 1) * (Real.log x : ℂ) ^ p := by
      dsimp [F']
      rw [intervalIntegral.integral_add (intervalIntegrable_cpow_mul_log_pow (p + 1) hs)
          ((intervalIntegrable_cpow_mul_log_pow p hs).const_mul _),
        intervalIntegral.integral_const_mul]
    rw [hftc, ih] at hsplit
    have hsol : ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (s - 1) * (Real.log x : ℂ) ^ (p + 1) =
        -((((p + 1 : ℕ) : ℂ) / s) * ((-1 : ℂ) ^ p * (p.factorial : ℂ) / s ^ (p + 1))) := by
      linear_combination -hsplit
    rw [hsol, pow_succ (-1 : ℂ), pow_succ s, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hs_ne]
    ring

/-- **Reciprocal-power log-integral identity**: for `k p : ℕ` and `w : ℂ` with `0 < w.re`,
$$\frac{1}{(2k + w)^{p + 1}}
  = \frac{(-1)^p}{p!} \int_0^1 x^{2k + w - 1} (\log x)^p\,\mathrm{d}x.$$ -/
theorem hasIntegral_inv_pow_eq_integral (k p : ℕ) {w : ℂ} (hw : 0 < w.re) :
    1 / (2 * (k : ℂ) + w) ^ (p + 1) =
      ((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
        ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (2 * (k : ℂ) + w - 1) * (Real.log x : ℂ) ^ p := by
  have hre : 0 < (2 * (k : ℂ) + w).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [integral_rpow_mul_log_pow p hre]
  have hfac : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hpow : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    1 / (2 * (k : ℂ) + w) ^ (p + 1)
      = ((-1 : ℂ) ^ p * (-1 : ℂ) ^ p) * ((p.factorial : ℂ) / (p.factorial : ℂ)) /
          (2 * (k : ℂ) + w) ^ (p + 1) := by rw [hpow, div_self hfac, one_mul]
    _ = ((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
          ((-1 : ℂ) ^ p * (p.factorial : ℂ) / (2 * (k : ℂ) + w) ^ (p + 1)) := by ring

/-- **Finite binomial-sum log-power integral**: for `n p : ℕ` and `w : ℂ` with `0 < w.re`,
$$\sum_{k=0}^n \frac{\binom{n}{k}}{(2k + w)^{p + 1}}
  = \frac{(-1)^p}{p!} \int_0^1 x^{w - 1} (1 + x^2)^n (\log x)^p\,\mathrm{d}x.$$ -/
theorem sum_choose_div_pow_eq_integral (n p : ℕ) {w : ℂ} (hw : 0 < w.re) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) / (2 * (k : ℂ) + w) ^ (p + 1) =
      ((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
        ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (w - 1) * (1 + (x : ℂ) ^ 2) ^ n * (Real.log x : ℂ) ^ p := by
  have hint (k : ℕ) (_ : k ∈ Finset.range (n + 1)) :
      IntervalIntegrable
        (fun x : ℝ ↦ (n.choose k : ℂ) * ((x : ℂ) ^ (2 * (k : ℂ) + w - 1) * (Real.log x : ℂ) ^ p))
        volume 0 1 := by
    have hre : 0 < (2 * (k : ℂ) + w).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (intervalIntegrable_cpow_mul_log_pow p hre).const_mul _
  have hcongr : ∫ x in (0 : ℝ)..1,
        (x : ℂ) ^ (w - 1) * (1 + (x : ℂ) ^ 2) ^ n * (Real.log x : ℂ) ^ p =
      ∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * ((x : ℂ) ^ (2 * (k : ℂ) + w - 1) * (Real.log x : ℂ) ^ p) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hx
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    rw [add_comm (1 : ℂ) ((x : ℂ) ^ 2), add_pow]
    simp only [one_pow, mul_one, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcp : (x : ℂ) ^ (w - 1) * ((x : ℂ) ^ 2) ^ k = (x : ℂ) ^ (2 * (k : ℂ) + w - 1) := by
      rw [← pow_mul, ← Complex.cpow_natCast (x : ℂ) (2 * k), ← Complex.cpow_add _ _ hx_ne]
      congr 1; push_cast; ring
    calc
      (x : ℂ) ^ (w - 1) * (((x : ℂ) ^ 2) ^ k * (n.choose k : ℂ)) * (Real.log x : ℂ) ^ p
        = (n.choose k : ℂ) * (((x : ℂ) ^ (w - 1) * ((x : ℂ) ^ 2) ^ k) * (Real.log x : ℂ) ^ p) := by
          ring
      _ = (n.choose k : ℂ) * ((x : ℂ) ^ (2 * (k : ℂ) + w - 1) * (Real.log x : ℂ) ^ p) := by
          rw [hcp]
  rw [hcongr, intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  have h1 := hasIntegral_inv_pow_eq_integral k p hw
  calc
    (n.choose k : ℂ) / (2 * (k : ℂ) + w) ^ (p + 1)
      = (n.choose k : ℂ) * (1 / (2 * (k : ℂ) + w) ^ (p + 1)) := by ring
    _ = (n.choose k : ℂ) * (((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
          ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (2 * (k : ℂ) + w - 1) * (Real.log x : ℂ) ^ p) := by
        rw [h1]
    _ = ((-1 : ℂ) ^ p / (p.factorial : ℂ)) * ((n.choose k : ℂ) *
          ∫ x in (0 : ℝ)..1, (x : ℂ) ^ (2 * (k : ℂ) + w - 1) * (Real.log x : ℂ) ^ p) := by
        ring

/-- **Binomial log-power integral at `w = 1`**: for `n p : ℕ`,
$$\sum_{k=0}^n \frac{\binom{n}{k}}{(2k + 1)^{p + 1}}
  = \frac{(-1)^p}{p!} \int_0^1 (1 + x^2)^n (\log x)^p\,\mathrm{d}x.$$ -/
theorem sum_choose_div_two_mul_add_one_pow_eq_integral (n p : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) / (2 * (k : ℂ) + 1) ^ (p + 1) =
      ((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
        ∫ x in (0 : ℝ)..1, (1 + (x : ℂ) ^ 2) ^ n * (Real.log x : ℂ) ^ p := by
  have h := sum_choose_div_pow_eq_integral n p (w := 1) (by norm_num)
  simpa only [sub_self, Complex.cpow_zero, one_mul] using h

/-- Real-valued form of `sum_choose_div_two_mul_add_one_pow_eq_integral`. -/
theorem real_sum_choose_div_two_mul_add_one_pow_eq_integral (n p : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) / (2 * (k : ℝ) + 1) ^ (p + 1) =
      ((-1 : ℝ) ^ p / (p.factorial : ℝ)) *
        ∫ x in (0 : ℝ)..1, (1 + x ^ 2) ^ n * (Real.log x) ^ p := by
  have hc := sum_choose_div_two_mul_add_one_pow_eq_integral n p
  have hre := congrArg Complex.re hc
  have hcoe_int : (∫ x in (0 : ℝ)..1, (1 + (x : ℂ) ^ 2) ^ n * (Real.log x : ℂ) ^ p) =
      ((∫ x in (0 : ℝ)..1, (1 + x ^ 2) ^ n * (Real.log x) ^ p : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x _ ↦ ?_)
    push_cast; rfl
  have hlhs_cast : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) / (2 * (k : ℂ) + 1) ^ (p + 1) =
      ((∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) / (2 * (k : ℝ) + 1) ^ (p + 1) : ℝ) : ℂ) := by
    push_cast; rfl
  have hrhs_cast : ((-1 : ℂ) ^ p / (p.factorial : ℂ)) *
      ((∫ x in (0 : ℝ)..1, (1 + x ^ 2) ^ n * (Real.log x) ^ p : ℝ) : ℂ) =
      ((((-1 : ℝ) ^ p / (p.factorial : ℝ)) *
        ∫ x in (0 : ℝ)..1, (1 + x ^ 2) ^ n * (Real.log x) ^ p : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcoe_int, hlhs_cast, hrhs_cast, Complex.ofReal_re, Complex.ofReal_re] at hre
  exact hre

/-! ### Section 7: Euler Beta Binomial Series -/

/-- Upper-index negation bridge: `Ring.choose (k - x) k = (-1) ^ k * Ring.choose (x - 1) k`. -/
theorem ringChoose_natCast_sub_eq_neg_one_pow_mul (x : ℂ) (k : ℕ) :
    Ring.choose ((k : ℂ) - x) k = (-1 : ℂ) ^ k * Ring.choose (x - 1) k := by
  have hneg := Ring.choose_neg (1 - x) k
  rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast,
    show -(1 - x) = x - 1 by ring, show (1 - x) + k - 1 = (k : ℂ) - x by ring] at hneg
  have hmul := congrArg (fun t : ℂ ↦ (-1 : ℂ) ^ k * t) hneg
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hmul
  exact hmul.symm

/-- Half-integer identity: `Ring.choose (k - 1 / 2) k = Real.centralBinomHalf k`. -/
theorem ringChoose_natCast_sub_one_half (k : ℕ) :
    Ring.choose ((k : ℂ) - 1 / 2) k = (Real.centralBinomHalf k : ℂ) := by
  have h := congrArg Complex.ofReal (Real.centralBinomHalf_eq_choose_sub_one_half k)
  rw [Complex.ofReal_choose] at h
  push_cast at h
  exact h.symm

private lemma ringChoose_natCast_sub_succ (x : ℂ) (k : ℕ) :
    Ring.choose ((k + 1 : ℕ) - x) (k + 1) =
      (1 - x / ((k : ℂ) + 1)) * Ring.choose ((k : ℂ) - x) k := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.descPochhammer_smeval_eq_ascPochhammer, ascPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_add, Polynomial.smeval_X, Polynomial.smeval_natCast,
    pow_zero, pow_one, nsmul_one, Nat.factorial_succ]
  have harg : (((k + 1 : ℕ) : ℂ) - x) - ((k + 1 : ℕ) : ℂ) + 1 = 1 - x := by push_cast; ring
  have harg0 : ((k : ℂ) - x) - (k : ℂ) + 1 = 1 - x := by ring
  rw [harg, harg0]
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  push_cast
  simp only [smul_eq_mul]
  field_simp [hk1]
  ring

private lemma log_add_one_le_harmonic (k : ℕ) : Real.log ((k : ℝ) + 1) ≤ (harmonic k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
    rw [Real.log_div hk2.ne' hk1.ne'] at hlog
    have hstep : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
      field_simp [hk1.ne']; ring
    rw [hstep] at hlog
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
    have h1 : (1 : ℝ) / ((k : ℝ) + 1) = (((k : ℝ) + 1)⁻¹) := one_div _
    have hcast : ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 := by ring
    rw [hcast]
    linarith

private lemma sum_inv_sq_range_le_two (k : ℕ) :
    ∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  have hstep (n : ℕ) :
      ∑ j ∈ Finset.range (n + 1), 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hdiff : 1 / ((n : ℝ) + 2) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
        rw [div_sub_div _ _ hn1.ne' hn2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hcast : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [hcast]
      linarith
  cases k with
  | zero => norm_num
  | succ n =>
    have hn1 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith [hstep n]

/-- Uniform upper bound on `‖Ring.choose (k - x) k‖` for `0 ≤ a ≤ x.re` and `‖x‖ ≤ R`:
`‖Ring.choose (k - x) k‖ ≤ Real.exp (R ^ 2) * (k + 1) ^ (-a)`. -/
theorem norm_ringChoose_natCast_sub_le {a R : ℝ} (ha : 0 ≤ a) {x : ℂ} (hax : a ≤ x.re)
    (hxR : ‖x‖ ≤ R) (k : ℕ) :
    ‖Ring.choose ((k : ℂ) - x) k‖ ≤ Real.exp (R ^ 2) * ((k : ℝ) + 1) ^ (-a) := by
  have hprod : ‖Ring.choose ((k : ℂ) - x) k‖ ≤
      ∏ j ∈ Finset.range k, Real.exp (-a / ((j : ℝ) + 1) + (R ^ 2 / 2) / ((j : ℝ) + 1) ^ 2) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ringChoose_natCast_sub_succ, norm_mul, Finset.prod_range_succ]
      have hfactor : ‖1 - x / ((k : ℂ) + 1)‖ ≤
          Real.exp (-a / ((k : ℝ) + 1) + (R ^ 2 / 2) / ((k : ℝ) + 1) ^ 2) := by
        let m : ℝ := (k : ℝ) + 1
        have hm : 0 < m := by positivity
        have hcast : 1 - x / ((k : ℂ) + 1) =
            ((1 - x.re / m : ℝ) : ℂ) + ((-x.im / m : ℝ) : ℂ) * Complex.I := by
          have hmC : ((k : ℂ) + 1) = (m : ℂ) := by push_cast [m]; rfl
          rw [hmC, Complex.ext_iff]
          constructor <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply]
          field_simp [hm.ne']
        have hsq : ‖1 - x / ((k : ℂ) + 1)‖ ^ 2 =
            1 - 2 * x.re / m + ‖x‖ ^ 2 / m ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, hcast, Complex.normSq_add_mul_I]
          have hnorm : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          rw [hnorm]
          field_simp [hm.ne']
          ring
        have hle_exp : ‖1 - x / ((k : ℂ) + 1)‖ ^ 2 ≤
            (Real.exp (-a / m + (R ^ 2 / 2) / m ^ 2)) ^ 2 := by
          rw [hsq, ← Real.exp_nat_mul]
          have hxR_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
          have hre_div : 2 * a / m ≤ 2 * x.re / m :=
            div_le_div_of_nonneg_right (by linarith) hm.le
          have hre_neg : -2 * x.re / m ≤ -2 * a / m := by
            rw [neg_mul, neg_div, neg_mul, neg_div, neg_le_neg_iff]
            exact hre_div
          have hnorm_div : ‖x‖ ^ 2 / m ^ 2 ≤ R ^ 2 / m ^ 2 := by gcongr
          have h1 : 1 - 2 * x.re / m + ‖x‖ ^ 2 / m ^ 2 ≤
              (-2 * a / m + R ^ 2 / m ^ 2) + 1 := by
            rw [sub_eq_add_neg, add_assoc]
            have hneg2 : -(2 * x.re / m) = -2 * x.re / m := by ring
            linarith
          have h2 : (-2 * a / m + R ^ 2 / m ^ 2) + 1 ≤
              Real.exp (2 * (-a / m + (R ^ 2 / 2) / m ^ 2)) := by
            have hlin : (2 : ℝ) * (-a / m + (R ^ 2 / 2) / m ^ 2) =
                -2 * a / m + R ^ 2 / m ^ 2 := by ring
            rw [hlin]
            exact Real.add_one_le_exp (-2 * a / m + R ^ 2 / m ^ 2)
          exact h1.trans h2
        exact (abs_le_of_sq_le_sq' hle_exp (Real.exp_pos _).le).2
      rw [mul_comm _ (Real.exp _)]
      exact mul_le_mul hfactor ih (norm_nonneg _) (Real.exp_pos _).le
  have hprod_eq :
      ∏ j ∈ Finset.range k, Real.exp (-a / ((j : ℝ) + 1) + (R ^ 2 / 2) / ((j : ℝ) + 1) ^ 2) =
      Real.exp (-a * (harmonic k : ℝ) +
        (R ^ 2 / 2) * ∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1) ^ 2) := by
    rw [← Real.exp_sum]
    congr 1
    simp_rw [Finset.sum_add_distrib, ← mul_one_div (-a), ← Finset.mul_sum,
      ← mul_one_div (R ^ 2 / 2), ← Finset.mul_sum]
    push_cast [harmonic]
    simp only [one_div]
  have hexp_le :
      -a * (harmonic k : ℝ) + (R ^ 2 / 2) * ∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1) ^ 2 ≤
      R ^ 2 - a * Real.log ((k : ℝ) + 1) := by
    have h1 := mul_le_mul_of_nonneg_left (log_add_one_le_harmonic k) ha
    have h2 : (R ^ 2 / 2) * ∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1) ^ 2 ≤ (R ^ 2 / 2) * 2 :=
      mul_le_mul_of_nonneg_left (sum_inv_sq_range_le_two k) (by positivity)
    linarith
  calc
    ‖Ring.choose ((k : ℂ) - x) k‖
      ≤ Real.exp (-a * (harmonic k : ℝ) +
          (R ^ 2 / 2) * ∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1) ^ 2) := hprod.trans_eq hprod_eq
    _ ≤ Real.exp (R ^ 2 - a * Real.log ((k : ℝ) + 1)) := Real.exp_le_exp.mpr hexp_le
    _ = Real.exp (R ^ 2) * ((k : ℝ) + 1) ^ (-a) := by
        rw [sub_eq_add_neg, Real.exp_add, ← neg_mul, Real.rpow_def_of_pos (by positivity),
          mul_comm (-a)]

/-- Absolute summability of `Ring.choose (k - x) k / (y + k)` for `0 < x.re` and
`∀ k : ℕ, y + k ≠ 0`. -/
theorem summable_norm_ringChoose_div {x y : ℂ} (hx : 0 < x.re) (hy : ∀ k : ℕ, y + k ≠ 0) :
    Summable fun k : ℕ ↦ ‖Ring.choose ((k : ℂ) - x) k / (y + k)‖ := by
  obtain ⟨δ, hδ, c, hc, hbound⟩ := Complex.exists_ball_linear_lower_bound hy
  have hwy : ∀ k : ℕ, c * ((k : ℝ) + 1) ≤ ‖y + k‖ := hbound y (Metric.mem_ball_self hδ)
  have hp : Summable fun k : ℕ ↦
      (Real.exp (‖x‖ ^ 2) / c) * ((k : ℝ) + 1) ^ (-(1 + x.re)) := by
    have hs := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + x.re))
    refine (hs.mul_left (Real.exp (‖x‖ ^ 2) / c)).congr fun k ↦ ?_
    push_cast
    rw [Real.rpow_neg (by positivity), one_div]
  refine hp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hnum : ‖Ring.choose ((k : ℂ) - x) k‖ ≤ Real.exp (‖x‖ ^ 2) * ((k : ℝ) + 1) ^ (-x.re) :=
    norm_ringChoose_natCast_sub_le hx.le le_rfl le_rfl k
  have hden : c * ((k : ℝ) + 1) ≤ ‖y + k‖ := hwy k
  have hpos_den : 0 < c * ((k : ℝ) + 1) := by positivity
  rw [norm_div]
  calc
    ‖Ring.choose ((k : ℂ) - x) k‖ / ‖y + k‖
      ≤ (Real.exp (‖x‖ ^ 2) * ((k : ℝ) + 1) ^ (-x.re)) / (c * ((k : ℝ) + 1)) :=
        div_le_div₀ (by positivity) hnum hpos_den hden
    _ = (Real.exp (‖x‖ ^ 2) / c) * ((k : ℝ) + 1) ^ (-(1 + x.re)) := by
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [show -(1 + x.re) = -x.re - 1 by ring, Real.rpow_sub hk1, Real.rpow_one]
        field_simp [hc.ne', hk1.ne']

/-- Summability of `Ring.choose (k - x) k / (y + k)` for `0 < x.re` and `∀ k : ℕ, y + k ≠ 0`. -/
theorem summable_ringChoose_div {x y : ℂ} (hx : 0 < x.re) (hy : ∀ k : ℕ, y + k ≠ 0) :
    Summable fun k : ℕ ↦ Ring.choose ((k : ℂ) - x) k / (y + k) :=
  (summable_norm_ringChoose_div hx hy).of_norm

private lemma beta_eq_tsum_choose_div_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    HasSum (fun k : ℕ ↦ Ring.choose ((k : ℂ) - x) k / (y + k))
      (Complex.Gamma x * Complex.Gamma y / Complex.Gamma (x + y)) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let f : ℕ → ℝ → ℂ := fun k t ↦ Ring.choose ((k : ℂ) - x) k * (t : ℂ) ^ (y + (k : ℂ) - 1)
  have hf_meas (k : ℕ) : AEStronglyMeasurable (f k) μ := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioo
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.mul
      (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht.1.ne'))
  have hf_int_norm (k : ℕ) : Integrable (fun t : ℝ ↦ ‖f k t‖) μ := by
    have hpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (y.re + (k : ℝ) - 1)) volume 0 1 := by
      refine intervalIntegral.intervalIntegrable_rpow' ?_
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hpow
    refine (hpow.const_mul ‖Ring.choose ((k : ℂ) - x) k‖).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp [f]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.add_re,
      Complex.natCast_re, Complex.one_re]
  have hf_int (k : ℕ) : Integrable (f k) μ :=
    (hf_int_norm k).mono' (hf_meas k) (ae_of_all _ fun _ ↦ le_rfl)
  have hnorm_eval (k : ℕ) : ∫ t, ‖f k t‖ ∂μ =
      ‖Ring.choose ((k : ℂ) - x) k‖ / (y.re + (k : ℝ)) := by
    have hcongr : ∫ t, ‖f k t‖ ∂μ =
        ‖Ring.choose ((k : ℂ) - x) k‖ * ∫ t in Ioo (0 : ℝ) 1, t ^ (y.re + (k : ℝ) - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp [f]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.add_re,
        Complex.natCast_re, Complex.one_re]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) k]))]
    have hyk : (0 : ℝ) < y.re + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h0 : (0 : ℝ) ^ (y.re + (k : ℝ) - 1 + 1) = 0 := by
      rw [sub_add_cancel, Real.zero_rpow hyk.ne']
    rw [Real.one_rpow, h0, sub_zero, sub_add_cancel, mul_div_assoc', mul_one]
  have hf_sum_norm : Summable fun k : ℕ ↦ ∫ t, ‖f k t‖ ∂μ := by
    simp_rw [hnorm_eval]
    have hm_pos : 0 < min y.re 1 := lt_min hy zero_lt_one
    have hp : Summable fun k : ℕ ↦
        (Real.exp (‖x‖ ^ 2) / min y.re 1) * ((k : ℝ) + 1) ^ (-(1 + x.re)) := by
      have hs := (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + x.re))
      refine (hs.mul_left (Real.exp (‖x‖ ^ 2) / min y.re 1)).congr fun k ↦ ?_
      push_cast
      rw [Real.rpow_neg (by positivity), one_div]
    refine hp.of_nonneg_of_le (fun k ↦ by
      have : 0 < y.re + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      positivity) fun k ↦ ?_
    have hnum := norm_ringChoose_natCast_sub_le hx.le le_rfl le_rfl k
    have hden : min y.re 1 * ((k : ℝ) + 1) ≤ y.re + (k : ℝ) := by
      have hmin1 : min y.re 1 ≤ y.re := min_le_left _ _
      have hmin2 : min y.re 1 ≤ 1 := min_le_right _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hpos_den : 0 < min y.re 1 * ((k : ℝ) + 1) := by positivity
    calc
      ‖Ring.choose ((k : ℂ) - x) k‖ / (y.re + (k : ℝ))
        ≤ (Real.exp (‖x‖ ^ 2) * ((k : ℝ) + 1) ^ (-x.re)) / (min y.re 1 * ((k : ℝ) + 1)) :=
          div_le_div₀ (by positivity) hnum hpos_den hden
      _ = (Real.exp (‖x‖ ^ 2) / min y.re 1) * ((k : ℝ) + 1) ^ (-(1 + x.re)) := by
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          rw [show -(1 + x.re) = -x.re - 1 by ring, Real.rpow_sub hk1, Real.rpow_one]
          field_simp [hm_pos.ne', hk1.ne']
  have htsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hf_int hf_sum_norm
  have hval_k (k : ℕ) : Ring.choose ((k : ℂ) - x) k / (y + k) = ∫ t, f k t ∂μ := by
    have hcongr : ∫ t, f k t ∂μ =
        Ring.choose ((k : ℂ) - x) k * ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (y + (k : ℂ) - 1) := by
      rw [← integral_const_mul]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hyk_ne : y + (k : ℂ) ≠ 0 := fun h ↦ by
      have hr := congrArg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hr
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hyk_re : -1 < (y + (k : ℂ) - 1).re := by
      simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [integral_cpow (Or.inl hyk_re)]
    have h0 : ((0 : ℝ) : ℂ) ^ (y + (k : ℂ) - 1 + 1) = 0 := by
      rw [Complex.ofReal_zero, sub_add_cancel, Complex.zero_cpow hyk_ne]
    rw [Complex.ofReal_one, Complex.one_cpow, h0, sub_zero, sub_add_cancel, mul_one_div]
  have hpoint : ∫ t, ∑' k : ℕ, f k t ∂μ = Complex.betaIntegral y x := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht_ball : (-t : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_dist, Complex.dist_eq, sub_zero, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le]
      exact ENNReal.ofReal_lt_one.mpr ht.2
    have hfps := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := x - 1)).hasSum ht_ball
    simp only [zero_add, binomialSeries_apply, List.ofFn_const, List.prod_replicate,
      smul_eq_mul] at hfps
    have hscaled := hfps.mul_left ((t : ℂ) ^ (y - 1))
    rw [← sub_eq_add_neg] at hscaled
    refine (hscaled.tsum_eq.symm.trans (tsum_congr fun k ↦ ?_)).symm
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hcp : (t : ℂ) ^ (y - 1) * (t : ℂ) ^ k = (t : ℂ) ^ (y + (k : ℂ) - 1) := by
      rw [← Complex.cpow_natCast (t : ℂ) k, ← Complex.cpow_add _ _ htC]
      congr 1; ring
    dsimp [f]
    calc
      (t : ℂ) ^ (y - 1) * (Ring.choose (x - 1) k * (-t : ℂ) ^ k)
        = (-1 : ℂ) ^ k * Ring.choose (x - 1) k * ((t : ℂ) ^ (y - 1) * (t : ℂ) ^ k) := by
          rw [neg_eq_neg_one_mul (t : ℂ), mul_pow]; ring
      _ = Ring.choose ((k : ℂ) - x) k * (t : ℂ) ^ (y + (k : ℂ) - 1) := by
          rw [ringChoose_natCast_sub_eq_neg_one_pow_mul, hcp]
  have hbeta : Complex.betaIntegral y x =
      Complex.Gamma x * Complex.Gamma y / Complex.Gamma (x + y) := by
    have hΓ := Complex.Gamma_mul_Gamma_eq_betaIntegral hy hx
    have hxy_ne : Complex.Gamma (x + y) ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦ by
      have hr := congrArg Complex.re hk
      simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re] at hr
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [add_comm y x] at hΓ
    rw [eq_div_iff hxy_ne]
    linear_combination hΓ.symm
  rw [hpoint, hbeta] at htsum_int
  exact htsum_int.congr_fun hval_k

/-- **Euler Beta binomial series**: for all `x y : ℂ` with `0 < x.re` and `∀ k : ℕ, y + k ≠ 0`,
$$\sum_{k=0}^\infty \binom{k - x}{k} \frac{1}{y + k}
  = \frac{\Gamma(x)\,\Gamma(y)}{\Gamma(x + y)}.$$ -/
theorem beta_eq_tsum_choose_div {x y : ℂ} (hx : 0 < x.re) (hy : ∀ k : ℕ, y + k ≠ 0) :
    HasSum (fun k : ℕ ↦ (Ring.choose ((k : ℂ) - x) k : ℂ) / (y + k))
      (Complex.Gamma x * Complex.Gamma y / Complex.Gamma (x + y)) := by
  let U : Set ℂ := {w : ℂ | ∀ k : ℕ, w + k ≠ 0}
  let F : ℂ → ℂ := fun w ↦ ∑' k : ℕ, Ring.choose ((k : ℂ) - x) k / (w + k)
  let G : ℂ → ℂ := fun w ↦ Complex.Gamma x * Complex.Gamma w / Complex.Gamma (x + w)
  have hF_an : AnalyticOnNhd ℂ F U := by
    refine DifferentiableOn.analyticOnNhd (fun y₀ hy₀ ↦ ?_)
      Complex.isOpen_forall_add_natCast_ne_zero
    obtain ⟨δ, hδ, c, hc, hbound⟩ := Complex.exists_ball_linear_lower_bound hy₀
    have hu : Summable fun k : ℕ ↦ (Real.exp (‖x‖ ^ 2) / c) * ((k : ℝ) + 1) ^ (-(1 + x.re)) := by
      have hs := (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + x.re))
      refine (hs.mul_left (Real.exp (‖x‖ ^ 2) / c)).congr fun k ↦ ?_
      push_cast
      rw [Real.rpow_neg (by positivity), one_div]
    have hsum_unif : SummableLocallyUniformlyOn
        (fun k : ℕ ↦ fun w : ℂ ↦ Ring.choose ((k : ℂ) - x) k / (w + k))
        (Metric.ball y₀ δ) := by
      refine (HasSumUniformlyOn.of_norm_le_summable hu (s := Metric.ball y₀ δ)
        (f := fun (k : ℕ) (w : ℂ) ↦ Ring.choose ((k : ℂ) - x) k / (w + k)) fun k z hz ↦ ?_)
        |>.hasSumLocallyUniformlyOn.summableLocallyUniformlyOn
      have hnum := norm_ringChoose_natCast_sub_le hx.le le_rfl le_rfl k
      have hden := hbound z hz k
      have hpos_den : 0 < c * ((k : ℝ) + 1) := by positivity
      rw [norm_div]
      calc
        ‖Ring.choose ((k : ℂ) - x) k‖ / ‖z + k‖
          ≤ (Real.exp (‖x‖ ^ 2) * ((k : ℝ) + 1) ^ (-x.re)) / (c * ((k : ℝ) + 1)) :=
            div_le_div₀ (by positivity) hnum hpos_den hden
        _ = (Real.exp (‖x‖ ^ 2) / c) * ((k : ℝ) + 1) ^ (-(1 + x.re)) := by
            have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            rw [show -(1 + x.re) = -x.re - 1 by ring, Real.rpow_sub hk1, Real.rpow_one]
            field_simp [hc.ne', hk1.ne']
    have hdiff_ball : DifferentiableOn ℂ F (Metric.ball y₀ δ) := by
      refine hsum_unif.differentiableOn Metric.isOpen_ball fun k w hw ↦ ?_
      have hpos : 0 < c * ((k : ℝ) + 1) := by positivity
      have hne : w + k ≠ 0 := norm_pos_iff.mp (hpos.trans_le (hbound w hw k))
      exact (differentiableAt_const _).div (differentiableAt_id.add_const _) hne
    exact (hdiff_ball.differentiableAt (Metric.ball_mem_nhds y₀ hδ)).differentiableWithinAt
  have hG_an : AnalyticOnNhd ℂ G U := by
    intro w hw
    have hw_ne : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n h ↦ hw n (by linear_combination h)
    have hΓw : AnalyticAt ℂ Complex.Gamma w := Complex.analyticAt_Gamma hw_ne
    have hinv : AnalyticAt ℂ (fun z : ℂ ↦ (Complex.Gamma (x + z))⁻¹) w :=
      (Complex.differentiable_one_div_Gamma.differentiableOn.analyticOnNhd isOpen_univ
        (x + w) (Set.mem_univ _)).comp (analyticAt_const.add analyticAt_id)
    have hEq : G = fun z : ℂ ↦ Complex.Gamma x * Complex.Gamma z * (Complex.Gamma (x + z))⁻¹ := by
      ext z; dsimp [G]; rw [div_eq_mul_inv]
    rw [hEq]
    exact (analyticAt_const.mul hΓw).mul hinv
  have h1_mem : (1 : ℂ) ∈ U := fun k h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
    have hre_pos_nhds : {w : ℂ | 0 < w.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    have hev : ∀ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
      filter_upwards [nhdsWithin_le_nhds hre_pos_nhds] with w hw
      exact (beta_eq_tsum_choose_div_of_re_pos hx hw).tsum_eq
    exact hev.frequently
  have heq : F y = G y :=
    hF_an.eqOn_of_preconnected_of_frequently_eq hG_an isPreconnected_compl_neg_natCast
      h1_mem hfreq hy
  change HasSum _ (G y)
  rw [← heq]
  exact (summable_ringChoose_div hx hy).hasSum

/-- `tsum` form of `beta_eq_tsum_choose_div`. -/
theorem tsum_choose_div_eq_Gamma_div {x y : ℂ} (hx : 0 < x.re) (hy : ∀ k : ℕ, y + k ≠ 0) :
    ∑' k : ℕ, Ring.choose ((k : ℂ) - x) k / (y + k) =
      Complex.Gamma x * Complex.Gamma y / Complex.Gamma (x + y) :=
  (beta_eq_tsum_choose_div hx hy).tsum_eq

end Papers.arxiv_2511_00109

end
