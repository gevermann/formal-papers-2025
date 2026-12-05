module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Arslan, Nazmiye Alemdar, Mariam
   Zaarour, Hüseyin Altındiş, "On Bell numbers of type $D$", arXiv:2504.16522 (v1),
   https://arxiv.org/abs/2504.16522v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16522.Defs
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import PaperLib.Combinatorics.Analytic.ImplicitTreeSeries
public import PaperLib.Combinatorics.TypeBStirling.SignedBell
public import PaperLib.Combinatorics.TypeBStirling.SignedEnumeration

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Section 1: Classical, Type B, and Type D Preliminaries (`arXiv:2504.16522v1`)

Formalization of Section 1 of Arslan--Alemdar--Zaarour--Altındiş (`arXiv:2504.16522v1`) under
standard Lean axioms, reusing canonical `Mathlib` and `PaperLib` carriers and results
(`Nat.bellB_eq_sum_stirlingSecondB`, `Nat.bellB_succ`, `PowerSeries.egf_bellB`,
`Complex.hasSum_bellB_div_factorial`, `Real.hasSum_bellB_div_factorial`,
`Real.bellB_eq_exp_neg_half_tsum`).

## Main declarations

- Classical Stirling/Bell: `stirlingSecond_rec_succ`, `card_finpartition_Icc_card_eq`,
  `card_finpartition_Icc_eq_bell`, `bell_eq_sum_stirlingSecond`, `bell_succ_eq_sum_range`,
  `egf_bell`, `complex_hasSum_bell_div_factorial`, `real_hasSum_bell_div_factorial`,
  `real_hasSum_bell_dobinski`, `real_bell_eq_exp_neg_one_tsum`, `table1_bell_values`,
  `table1_stirlingSecond_values`.
- Type B/D preliminaries & Example 1.1: `stirlingSecondB_zero_right`,
  `stirlingSecondB_zero_succ`, `stirlingSecondB_rec_zero`, `stirlingSecondB_rec_succ`,
  `table2_bellB_values`, `table2_stirlingSecondB_values`, `exampleRho`, `exampleRho_parts`,
  `exampleRho_isTypeD`, `exampleTau`, `exampleTau_parts`, `exampleTau_isTypeD`, `exampleGamma`,
  `exampleGamma_parts`, `exampleGamma_isSigned_not_isTypeD`, `stirlingSecondB_eq_sum_Icc`,
  `cast_stirlingSecondD_int`, `card_signed_singleton_posZeroBlock`,
  `complex_hasSum_stirlingSecondD_div_factorial`, `real_hasSum_stirlingSecondD_div_factorial`,
  `table3_stirlingSecondD_values`.
- Proposition 1.3: `sum_two_mul_add_one_mul_stirlingSecondB`, `prop_rel_ex_two`,
  `prop_rel_ex_three`.

## Source correspondence & errata

`main.tex` (`arXiv:2504.16522v1`, lines 88--254).
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2504_16522

open Finset
open scoped PowerSeries

/-! ### Classical Stirling numbers of the second kind and Bell numbers -/

/-- Recurrence relation for ordinary Stirling numbers of the second kind ($n \ge 1, k \ge 1$):
$S(n, k) = S(n - 1, k - 1) + k S(n - 1, k)$. -/
theorem stirlingSecond_rec_succ {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    n.stirlingSecond k = (n - 1).stirlingSecond (k - 1) + k * (n - 1).stirlingSecond k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.stirlingSecond_succ_succ, add_comm]

/-- Number of set partitions of $[n] = \{1, \dots, n\}$ into $k$ nonempty blocks equals
$S(n, k)$. -/
theorem card_finpartition_Icc_card_eq (n k : ℕ) :
    #{P : Finpartition (Finset.Icc 1 n) | #P.parts = k} = n.stirlingSecond k := by
  rw [Finpartition.card_filter_card_parts_eq, Nat.card_Icc, Nat.add_sub_cancel]

/-- Total number of set partitions of $[n] = \{1, \dots, n\}$ equals the classical Bell number
$A(n)$. -/
theorem card_finpartition_Icc_eq_bell (n : ℕ) :
    Fintype.card (Finpartition (Finset.Icc 1 n)) = Nat.bell n := by
  rw [Finpartition.card_finpartition, Nat.card_Icc, Nat.add_sub_cancel]

/-- Row-sum identity $A(n) = \sum_{k=0}^{n} S(n, k)$ for classical Bell numbers. -/
theorem bell_eq_sum_stirlingSecond (n : ℕ) :
    Nat.bell n = ∑ k ∈ Finset.range (n + 1), n.stirlingSecond k :=
  Nat.bell_eq_sum_stirlingSecond n

/-- Classical Bell recurrence $A(n + 1) = \sum_{k=0}^{n} \binom{n}{k} A(k)$ for all $n \ge 0$. -/
theorem bell_succ_eq_sum_range (n : ℕ) :
    Nat.bell (n + 1) = ∑ k ∈ Finset.range (n + 1), n.choose k * Nat.bell k := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic,
    ← Finset.sum_range_reflect (fun k ↦ n.choose k * Nat.bell k) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Nat.add_sub_cancel, Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Formal exponential generating series $\sum_{n \ge 0} A(n) \frac{X^n}{n!} = \exp(e^X - 1)$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem egf_bell (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.egf (fun n ↦ (Nat.bell n : R)) =
      (PowerSeries.exp R).subst (PowerSeries.exp R - 1) := by
  have hQ : PowerSeries.egf (fun n ↦ (Nat.bell n : ℚ)) =
      (PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1) := by
    have ha : (PowerSeries.egf fun k ↦ if k = 0 then (0 : ℚ) else 1) = PowerSeries.exp ℚ - 1 := by
      ext k; cases k <;> simp
    ext n
    have hfac := PowerSeries.factorial_smul_coeff_exp_subst_egf_bell n
    rw [ha, nsmul_eq_mul] at hfac
    have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [PowerSeries.coeff_egf, eq_ratCast, Rat.cast_id, ← hfac]; field_simp [hnf]
  have hmap : PowerSeries.map (algebraMap ℚ R) (PowerSeries.egf fun n ↦ (Nat.bell n : ℚ)) =
      PowerSeries.egf fun n ↦ (Nat.bell n : R) := by ext n; simp [PowerSeries.coeff_egf]
  have hexp : PowerSeries.map (algebraMap ℚ R) (PowerSeries.exp ℚ) = PowerSeries.exp R := by
    ext n; simp [PowerSeries.coeff_exp]
  rw [← hmap, hQ]
  change MvPowerSeries.map (algebraMap ℚ R)
    ((PowerSeries.exp ℚ).subst (PowerSeries.exp ℚ - 1)) = _
  rw [PowerSeries.map_subst PowerSeries.HasSubst.exp_sub_one, map_sub, map_one]
  change (PowerSeries.map (algebraMap ℚ R) (PowerSeries.exp ℚ)).subst
    (PowerSeries.map (algebraMap ℚ R) (PowerSeries.exp ℚ) - 1) = _
  rw [hexp]

private lemma taylorSeries_complex_exp_zero :
    TauCeti.taylorSeries Complex.exp 0 = PowerSeries.exp ℂ := by
  ext n
  have hexp : HasFPowerSeriesAt Complex.exp (NormedSpace.expSeries ℂ ℂ) 0 := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.exp_hasFPowerSeriesAt_zero
  rw [hexp.coeff_taylorSeries, PowerSeries.coeff_exp, eq_ratCast]
  change (NormedSpace.expSeries ℂ ℂ n) (fun _ ↦ 1) = _
  rw [NormedSpace.expSeries_apply_eq]; simp

private lemma iteratedDeriv_cexp_two_mul (n : ℕ) :
    iteratedDeriv n (fun w : ℂ ↦ Complex.exp (2 * w)) =
      fun w ↦ (2 : ℂ) ^ n * Complex.exp (2 * w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]; ext w
    have he : HasDerivAt (fun t : ℂ ↦ Complex.exp (2 * t)) (Complex.exp (2 * w) * 2) w := by
      simpa [mul_comm] using ((hasDerivAt_id w).const_mul (2 : ℂ)).cexp
    rw [(he.const_mul ((2 : ℂ) ^ n)).deriv]; ring

private lemma taylorSeries_cexp_two_mul_zero :
    TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp (2 * w)) 0 =
      PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ) := by
  ext n
  have ha : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (2 * w)) 0 := by fun_prop
  rw [ha.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    iteratedDeriv_cexp_two_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_eq_inv_mul, mul_comm]

private lemma derivative_taylorSeries (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    PowerSeries.derivative (TauCeti.taylorSeries f 0) = TauCeti.taylorSeries (deriv f) 0 := by
  ext n
  rw [PowerSeries.coeff_derivative, hf.hasFPowerSeriesAt.coeff_taylorSeries,
    hf.deriv.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    FormalMultilinearSeries.coeff_ofScalars, iteratedDeriv_succ', Nat.factorial_succ]
  have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast; field_simp [hn1, hnf]

private lemma hasSum_of_taylorSeries_eq {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    {F : PowerSeries ℂ} (hF : TauCeti.taylorSeries f 0 = F) {c : ℕ → ℂ}
    (hc : ∀ n, PowerSeries.coeff n F = c n / (n.factorial : ℂ)) (z : ℂ) :
    HasSum (fun n : ℕ ↦ c n * z ^ n / (n.factorial : ℂ)) (f z) := by
  have hf_an := hf_diff.analyticAt 0
  refine (Complex.hasSum_taylorSeries_of_entire hf_diff 0 z).congr_fun fun n ↦ ?_
  have hd : (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 =
      PowerSeries.coeff n (TauCeti.taylorSeries f 0) := by
    rw [hf_an.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      div_eq_inv_mul]
  rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hd, hF, hc n]; ring

/-- Convergent complex exponential generating series for classical Bell numbers:
$\sum_{n=0}^{\infty} A(n) \frac{z^n}{n!} = e^{e^z - 1}$ for all $z \in \mathbb{C}$. -/
theorem complex_hasSum_bell_div_factorial (z : ℂ) :
    HasSum (fun n : ℕ ↦ (Nat.bell n : ℂ) * z ^ n / (n.factorial : ℂ))
      (Complex.exp (Complex.exp z - 1)) := by
  let g : ℂ → ℂ := fun w ↦ Complex.exp (Complex.exp w - 1)
  have hg_diff : Differentiable ℂ g :=
    (Complex.differentiable_exp.sub (differentiable_const 1)).cexp
  have hg_an := hg_diff.analyticAt 0
  have hderiv : deriv g = fun w ↦ Complex.exp w * g w := by
    ext w; simp [g, mul_comm, ((Complex.hasDerivAt_exp w).sub_const 1).cexp.deriv]
  have hts_ode : (1 : ℂ⟦X⟧) * PowerSeries.derivative (TauCeti.taylorSeries g 0) =
      PowerSeries.exp ℂ * TauCeti.taylorSeries g 0 + 0 := by
    rw [one_mul, add_zero, derivative_taylorSeries g hg_an, hderiv,
      show (fun w : ℂ ↦ Complex.exp w * g w) = Complex.exp * g from rfl,
      TauCeti.taylorSeries_mul analyticAt_cexp hg_an, taylorSeries_complex_exp_zero]
  have hts_eq : TauCeti.taylorSeries g 0 = PowerSeries.egf (fun n ↦ (Nat.bell n : ℂ)) := by
    have hbell_ode :
        (1 : ℂ⟦X⟧) * PowerSeries.derivative (PowerSeries.egf (fun n ↦ (Nat.bell n : ℂ))) =
          PowerSeries.exp ℂ * PowerSeries.egf (fun n ↦ (Nat.bell n : ℂ)) + 0 := by
      rw [egf_bell ℂ, one_mul, add_zero,
        PowerSeries.derivative_subst PowerSeries.HasSubst.exp_sub_one, PowerSeries.derivative_exp,
        map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one, sub_zero]; ring
    refine PowerSeries.eq_of_mul_derivative_eq_linear
      (U := (1 : ℂ⟦X⟧)) (P := PowerSeries.exp ℂ) (R := 0) isUnit_one ?_ hts_ode hbell_ode
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hg_an.hasFPowerSeriesAt.coeff_taylorSeries,
      FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_egf]; simp [g]
  exact hasSum_of_taylorSeries_eq hg_diff hts_eq
    (fun n ↦ by rw [PowerSeries.coeff_egf, eq_ratCast]; push_cast; ring) z

/-- Convergent real exponential generating series for classical Bell numbers:
$\sum_{n=0}^{\infty} A(n) \frac{x^n}{n!} = e^{e^x - 1}$ for all $x \in \mathbb{R}$. -/
theorem real_hasSum_bell_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ (Nat.bell n : ℝ) * x ^ n / (n.factorial : ℝ))
      (Real.exp (Real.exp x - 1)) := by
  simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.ofReal_re] using Complex.hasSum_re (complex_hasSum_bell_div_factorial (x : ℂ))

private lemma hasSum_descFactorial_div_factorial (k : ℕ) :
    HasSum (fun r : ℕ ↦ (r.descFactorial k : ℝ) / (r.factorial : ℝ)) (Real.exp 1) := by
  have hexp : HasSum (fun m : ℕ ↦ (1 : ℝ) ^ m / (m.factorial : ℝ)) (Real.exp 1) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  have hshift :
      HasSum ((fun r : ℕ ↦ (r.descFactorial k : ℝ) / (r.factorial : ℝ)) ∘ fun m : ℕ ↦ m + k)
        (Real.exp 1) := by
    refine hexp.congr_fun fun m ↦ ?_
    have hdesc : ((m + k).descFactorial k : ℝ) * (m.factorial : ℝ) = ((m + k).factorial : ℝ) := by
      exact_mod_cast (show (m + k).descFactorial k * m.factorial = (m + k).factorial by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm,
          ← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k m)]; simp; ring)
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmkf : ((m + k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k))
    dsimp; rw [← hdesc, one_pow]; field_simp [hmf, hmkf]
  rw [← (add_left_injective k).hasSum_iff]
  · exact hshift
  · intro r hr
    have hlt : r < k := not_le.mp fun hge ↦ hr ⟨r - k, Nat.sub_add_cancel hge⟩
    simp [Nat.descFactorial_of_lt hlt]

/-- Dobiński's series identity $\sum_{r=0}^{\infty} \frac{r^n}{r!} = e \cdot A(n)$ for every
$n \in \mathbb{N}$. -/
theorem real_hasSum_bell_dobinski (n : ℕ) :
    HasSum (fun r : ℕ ↦ (r : ℝ) ^ n / (r.factorial : ℝ)) (Real.exp 1 * (Nat.bell n : ℝ)) := by
  have hsum :
      HasSum (fun r : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
          (n.stirlingSecond k : ℝ) * ((r.descFactorial k : ℝ) / (r.factorial : ℝ)))
        (∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : ℝ) * Real.exp 1) :=
    hasSum_sum fun k _ ↦ (hasSum_descFactorial_div_factorial k).mul_left _
  refine (hsum.congr_fun fun r ↦ ?_).trans_eq ?_
  · have hr : (r : ℝ) ^ n =
        ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : ℝ) * (r.descFactorial k : ℝ) := by
      exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial r n
    rw [hr, Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [← Finset.sum_mul, mul_comm, ← Nat.cast_sum, ← Nat.bell_eq_sum_stirlingSecond]

/-- Classical Dobiński formula $A(n) = e^{-1} \sum_{r \ge 0} \frac{r^n}{r!}$ for all
$n \in \mathbb{N}$. -/
theorem real_bell_eq_exp_neg_one_tsum (n : ℕ) :
    (Nat.bell n : ℝ) = Real.exp (-1) * ∑' r : ℕ, (r : ℝ) ^ n / (r.factorial : ℝ) := by
  rw [(real_hasSum_bell_dobinski n).tsum_eq, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]

private lemma bell_eval_from_stirling {n v : ℕ}
    (h : ∑ k ∈ Finset.range (n + 1), n.stirlingSecond k = v) : Nat.bell n = v := by
  rw [Nat.bell_eq_sum_stirlingSecond, h]

/-- Classical Bell numbers $A(n)$ for $0 \le n \le 7$. -/
theorem table1_bell_values :
    Nat.bell 0 = 1 ∧ Nat.bell 1 = 1 ∧ Nat.bell 2 = 2 ∧ Nat.bell 3 = 5 ∧
      Nat.bell 4 = 15 ∧ Nat.bell 5 = 52 ∧ Nat.bell 6 = 203 ∧ Nat.bell 7 = 877 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact bell_eval_from_stirling (by decide)

/-- Ordinary Stirling numbers of the second kind $S(n, k)$ for $0 \le k \le n \le 7$. -/
theorem table1_stirlingSecond_values :
    (Nat.stirlingSecond 0 0 = 1) ∧ (Nat.stirlingSecond 1 0 = 0 ∧ Nat.stirlingSecond 1 1 = 1) ∧
    (Nat.stirlingSecond 2 0 = 0 ∧ Nat.stirlingSecond 2 1 = 1 ∧ Nat.stirlingSecond 2 2 = 1) ∧
    (Nat.stirlingSecond 3 0 = 0 ∧ Nat.stirlingSecond 3 1 = 1 ∧ Nat.stirlingSecond 3 2 = 3 ∧
      Nat.stirlingSecond 3 3 = 1) ∧
    (Nat.stirlingSecond 4 0 = 0 ∧ Nat.stirlingSecond 4 1 = 1 ∧ Nat.stirlingSecond 4 2 = 7 ∧
      Nat.stirlingSecond 4 3 = 6 ∧ Nat.stirlingSecond 4 4 = 1) ∧
    (Nat.stirlingSecond 5 0 = 0 ∧ Nat.stirlingSecond 5 1 = 1 ∧ Nat.stirlingSecond 5 2 = 15 ∧
      Nat.stirlingSecond 5 3 = 25 ∧ Nat.stirlingSecond 5 4 = 10 ∧ Nat.stirlingSecond 5 5 = 1) ∧
    (Nat.stirlingSecond 6 0 = 0 ∧ Nat.stirlingSecond 6 1 = 1 ∧ Nat.stirlingSecond 6 2 = 31 ∧
      Nat.stirlingSecond 6 3 = 90 ∧ Nat.stirlingSecond 6 4 = 65 ∧ Nat.stirlingSecond 6 5 = 15 ∧
      Nat.stirlingSecond 6 6 = 1) ∧
    (Nat.stirlingSecond 7 0 = 0 ∧ Nat.stirlingSecond 7 1 = 1 ∧ Nat.stirlingSecond 7 2 = 63 ∧
      Nat.stirlingSecond 7 3 = 301 ∧ Nat.stirlingSecond 7 4 = 350 ∧ Nat.stirlingSecond 7 5 = 140 ∧
      Nat.stirlingSecond 7 6 = 21 ∧ Nat.stirlingSecond 7 7 = 1) := by
  decide

/-! ### Type B and Type D preliminaries, tables, and Example 1.1 -/

/-- Column-zero initial value $S_B(n, 0) = 1$ for all $n \in \mathbb{N}$. -/
theorem stirlingSecondB_zero_right (n : ℕ) : Nat.stirlingSecondB n 0 = 1 :=
  Nat.stirlingSecondB_zero_right n

/-- Row-zero boundary vanishing $S_B(0, k + 1) = 0$. -/
theorem stirlingSecondB_zero_succ (k : ℕ) : Nat.stirlingSecondB 0 (k + 1) = 0 :=
  Nat.stirlingSecondB_zero_succ k

/-- Column-zero case ($k = 0$, $n \ge 1$) of the type $B$ Stirling recurrence:
$S_B(n, 0) = (2 \cdot 0 + 1) S_B(n - 1, 0)$. -/
theorem stirlingSecondB_rec_zero {n : ℕ} (hn : 1 ≤ n) :
    Nat.stirlingSecondB n 0 = (2 * 0 + 1) * Nat.stirlingSecondB (n - 1) 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [Nat.stirlingSecondB_zero_right]

/-- Recurrence relation for type $B$ Stirling numbers ($n \ge 1$, $k + 1$):
$S_B(n, k + 1) = S_B(n - 1, k) + (2(k + 1) + 1) S_B(n - 1, k + 1)$. -/
theorem stirlingSecondB_rec_succ {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Nat.stirlingSecondB n (k + 1) = Nat.stirlingSecondB (n - 1) k +
      (2 * (k + 1) + 1) * Nat.stirlingSecondB (n - 1) (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, Nat.stirlingSecondB_succ_succ]

private lemma bellB_eval_from_stirling {n v : ℕ}
    (h : ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecondB n k = v) : Nat.bellB n = v := by
  rw [Nat.bellB_eq_sum_stirlingSecondB, h]

/-- Type $B$ Bell numbers $B(n)$ for $0 \le n \le 7$. -/
theorem table2_bellB_values :
    Nat.bellB 0 = 1 ∧ Nat.bellB 1 = 2 ∧ Nat.bellB 2 = 6 ∧ Nat.bellB 3 = 24 ∧
      Nat.bellB 4 = 116 ∧ Nat.bellB 5 = 648 ∧ Nat.bellB 6 = 4088 ∧ Nat.bellB 7 = 28640 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact bellB_eval_from_stirling (by decide)

/-- Type $B$ Stirling numbers of the second kind $S_B(n, k)$ for $0 \le k \le n \le 7$. -/
theorem table2_stirlingSecondB_values :
    (Nat.stirlingSecondB 0 0 = 1) ∧ (Nat.stirlingSecondB 1 0 = 1 ∧ Nat.stirlingSecondB 1 1 = 1) ∧
    (Nat.stirlingSecondB 2 0 = 1 ∧ Nat.stirlingSecondB 2 1 = 4 ∧ Nat.stirlingSecondB 2 2 = 1) ∧
    (Nat.stirlingSecondB 3 0 = 1 ∧ Nat.stirlingSecondB 3 1 = 13 ∧ Nat.stirlingSecondB 3 2 = 9 ∧
      Nat.stirlingSecondB 3 3 = 1) ∧
    (Nat.stirlingSecondB 4 0 = 1 ∧ Nat.stirlingSecondB 4 1 = 40 ∧ Nat.stirlingSecondB 4 2 = 58 ∧
      Nat.stirlingSecondB 4 3 = 16 ∧ Nat.stirlingSecondB 4 4 = 1) ∧
    (Nat.stirlingSecondB 5 0 = 1 ∧ Nat.stirlingSecondB 5 1 = 121 ∧
      Nat.stirlingSecondB 5 2 = 330 ∧ Nat.stirlingSecondB 5 3 = 170 ∧
      Nat.stirlingSecondB 5 4 = 25 ∧ Nat.stirlingSecondB 5 5 = 1) ∧
    (Nat.stirlingSecondB 6 0 = 1 ∧ Nat.stirlingSecondB 6 1 = 364 ∧
      Nat.stirlingSecondB 6 2 = 1771 ∧ Nat.stirlingSecondB 6 3 = 1520 ∧
      Nat.stirlingSecondB 6 4 = 395 ∧ Nat.stirlingSecondB 6 5 = 36 ∧
      Nat.stirlingSecondB 6 6 = 1) ∧
    (Nat.stirlingSecondB 7 0 = 1 ∧ Nat.stirlingSecondB 7 1 = 1093 ∧
      Nat.stirlingSecondB 7 2 = 9219 ∧ Nat.stirlingSecondB 7 3 = 12411 ∧
      Nat.stirlingSecondB 7 4 = 5075 ∧ Nat.stirlingSecondB 7 5 = 791 ∧
      Nat.stirlingSecondB 7 6 = 49 ∧ Nat.stirlingSecondB 7 7 = 1) := by decide

private def mkSignedIcc5Partition (P : Finset (Finset ℤ))
    (hdisj : (P : Set (Finset ℤ)).PairwiseDisjoint id)
    (hsup : P.sup id = Finset.signedIcc 5) (hbot : ∅ ∉ P) :
    Finpartition (Finset.signedIcc 5) where
  parts := P
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr hdisj
  sup_parts := hsup
  bot_notMem := hbot

private lemma negMap_ne_self_of_disjoint {B : Finset ℤ} (hne : B.Nonempty)
    (hdisj : Disjoint B B.negMap) : B.negMap = B → (0 : ℤ) ∈ B := fun h ↦
  let ⟨_, hx⟩ := hne
  absurd (h.symm ▸ hx) (Finset.disjoint_left.mp hdisj hx)

private lemma empty_ne_insert (a : ℤ) (s : Finset ℤ) : (∅ : Finset ℤ) ≠ insert a s :=
  (Finset.insert_ne_empty a s).symm

private lemma isSigned_of_parts (P : Finpartition (Finset.signedIcc 5))
    (h : ∀ B ∈ P.parts, B.negMap ∈ P.parts ∧ (B.negMap = B → (0 : ℤ) ∈ B)) : P.IsSigned :=
  (Finpartition.isSigned_iff P).mpr ⟨Finset.zero_mem_signedIcc 5, fun B hB ↦ (h B hB).1,
    fun B hB ↦ (h B hB).2⟩

/-- Witness partition $\rho = 0, \pm 2, \pm 3, \pm 5 \mid 1 / {-1} \mid 4 / {-4}$ on
$\langle 5 \rangle$. -/
def exampleRho : Finpartition (Finset.signedIcc 5) :=
  mkSignedIcc5Partition
    ({{-5, -3, -2, 0, 2, 3, 5}, {1}, {-1}, {4}, {-4}} : Finset (Finset ℤ))
    (fun A hA B hB hne ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd rfl hne | (simp only [id_eq, Finset.disjoint_left]; simp))
    (by ext x; simp [Finset.mem_signedIcc]; omega) (by simp [empty_ne_insert])

/-- Parts of `exampleRho`. -/
@[simp] theorem exampleRho_parts :
    exampleRho.parts = {{-5, -3, -2, 0, 2, 3, 5}, {1}, {-1}, {4}, {-4}} := by
  simp [exampleRho, mkSignedIcc5Partition]

/-- Witness partition $\tau = 0 \mid {-1}, 2 / 1, {-2} \mid 3, 5 / {-3}, {-5} \mid 4 / {-4}$ on
$\langle 5 \rangle$. -/
def exampleTau : Finpartition (Finset.signedIcc 5) :=
  mkSignedIcc5Partition
    ({{0}, {-1, 2}, {1, -2}, {3, 5}, {-3, -5}, {4}, {-4}} : Finset (Finset ℤ))
    (fun A hA B hB hne ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd rfl hne | (simp only [id_eq, Finset.disjoint_left]; simp))
    (by ext x; simp [Finset.mem_signedIcc]; omega) (by simp [empty_ne_insert])

/-- Parts of `exampleTau`. -/
@[simp] theorem exampleTau_parts :
    exampleTau.parts = {{0}, {-1, 2}, {1, -2}, {3, 5}, {-3, -5}, {4}, {-4}} := by
  simp [exampleTau, mkSignedIcc5Partition]

/-- Witness partition $\gamma = 0, \pm 5 \mid 1, 3, {-4} / {-1}, {-3}, 4 \mid 2 / {-2}$ on
$\langle 5 \rangle$. -/
def exampleGamma : Finpartition (Finset.signedIcc 5) :=
  mkSignedIcc5Partition
    ({{-5, 0, 5}, {1, 3, -4}, {-1, -3, 4}, {2}, {-2}} : Finset (Finset ℤ))
    (fun A hA B hB hne ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd rfl hne | (simp only [id_eq, Finset.disjoint_left]; simp))
    (by ext x; simp [Finset.mem_signedIcc]; omega) (by simp [empty_ne_insert])

/-- Parts of `exampleGamma`. -/
@[simp] theorem exampleGamma_parts :
    exampleGamma.parts = {{-5, 0, 5}, {1, 3, -4}, {-1, -3, 4}, {2}, {-2}} := by
  simp [exampleGamma, mkSignedIcc5Partition]

/-- Verification that `exampleRho` is a $D_5$-type partition. -/
theorem exampleRho_isTypeD : exampleRho.IsTypeD := by
  have hpart0 : exampleRho.part 0 = {-5, -3, -2, 0, 2, 3, 5} :=
    exampleRho.part_eq_of_mem (by simp) (by simp)
  have hpos : exampleRho.posZeroBlock = {2, 3, 5} := by
    ext x; simp [Finpartition.posZeroBlock_def, hpart0]; omega
  have hneg0 : ({-5, -3, -2, 0, 2, 3, 5} : Finset ℤ).negMap = {-5, -3, -2, 0, 2, 3, 5} := by
    ext x; simp; omega
  refine (Finpartition.isTypeD_iff _).mpr ⟨isSigned_of_parts _ fun B hB ↦ ?_, by simp [hpos]⟩
  simp only [exampleRho_parts, Finset.mem_insert, Finset.mem_singleton] at hB ⊢
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by simp [hneg0], fun _ ↦ by simp⟩
  all_goals exact ⟨by simp,
    negMap_ne_self_of_disjoint (by simp) (by rw [Finset.disjoint_left]; simp)⟩

/-- Verification that `exampleTau` is a $D_5$-type partition. -/
theorem exampleTau_isTypeD : exampleTau.IsTypeD := by
  have hpart0 : exampleTau.part 0 = {0} := exampleTau.part_eq_of_mem (by simp) (by simp)
  have hpos : exampleTau.posZeroBlock = ∅ := by
    ext x; simp [Finpartition.posZeroBlock_def, hpart0]; omega
  refine (Finpartition.isTypeD_iff _).mpr ⟨isSigned_of_parts _ fun B hB ↦ ?_, by simp [hpos]⟩
  simp only [exampleTau_parts, Finset.mem_insert, Finset.mem_singleton] at hB ⊢
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by simp, fun _ ↦ by simp⟩
  all_goals exact ⟨by simp [Finset.negMap_insert],
    negMap_ne_self_of_disjoint (by simp) (by rw [Finset.disjoint_left]; simp)⟩

/-- Verification that `exampleGamma` is a signed partition of $\langle 5 \rangle$ that is not of
type $D$. -/
theorem exampleGamma_isSigned_not_isTypeD : exampleGamma.IsSigned ∧ ¬ exampleGamma.IsTypeD := by
  have hpart0 : exampleGamma.part 0 = {-5, 0, 5} :=
    exampleGamma.part_eq_of_mem (by simp) (by simp)
  have hpos : exampleGamma.posZeroBlock = {5} := by
    ext x; simp [Finpartition.posZeroBlock_def, hpart0]; omega
  have hsig : exampleGamma.IsSigned := by
    have hneg0 : ({-5, 0, 5} : Finset ℤ).negMap = {-5, 0, 5} := by ext x; simp; omega
    refine isSigned_of_parts _ fun B hB ↦ ?_
    simp only [exampleGamma_parts, Finset.mem_insert, Finset.mem_singleton] at hB ⊢
    rcases hB with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp [hneg0], fun _ ↦ by simp⟩
    all_goals exact ⟨by simp [Finset.negMap_insert],
      negMap_ne_self_of_disjoint (by simp) (by rw [Finset.disjoint_left]; simp)⟩
  refine ⟨hsig, fun hD ↦ ?_⟩
  rw [Finpartition.isTypeD_iff, hpos] at hD
  exact absurd hD.2 (by simp)

/-- Zaslavsky's identity: $S_B(n, k) = \sum_{i=k}^{n} 2^{i - k} \binom{n}{i} S(i, k)$. -/
theorem stirlingSecondB_eq_sum_Icc (n k : ℕ) :
    Nat.stirlingSecondB n k =
      ∑ i ∈ Finset.Icc k n, 2 ^ (i - k) * n.choose i * i.stirlingSecond k :=
  Nat.stirlingSecondB_eq_sum_Icc_choose_stirlingSecond n k

/-- Suter's identity: $S_D(n, k) = S_B(n, k) - n \cdot 2^{n - 1 - k} S(n - 1, k)$ in
$\mathbb{Z}$. -/
theorem cast_stirlingSecondD_int (n k : ℕ) :
    (Nat.stirlingSecondD n k : ℤ) = (Nat.stirlingSecondB n k : ℤ) -
      (n : ℤ) * 2 ^ (n - 1 - k) * ((n - 1).stirlingSecond k : ℤ) :=
  Nat.cast_stirlingSecondD_int n k

/-- Number of signed partitions of $\langle n \rangle$ whose zero-block contains exactly one
positive element equals $n \sum_{k=0}^{n - 1} 2^{n - 1 - k} S(n - 1, k)$. -/
theorem card_signed_singleton_posZeroBlock (n : ℕ) :
    #{P : Finpartition (Finset.signedIcc n) | P.IsSigned ∧ #P.posZeroBlock = 1} =
      n * ∑ k ∈ Finset.range n, 2 ^ (n - 1 - k) * (n - 1).stirlingSecond k :=
  Finpartition.card_isSigned_posZeroBlock_card_one_total n

/-- Convergent complex exponential generating series for type $D$ Stirling numbers of the second
kind: $\sum_{n \ge 0} S_D(n, k) \frac{z^n}{n!} = \frac{1}{2^k k!} (e^z - z)(e^{2z} - 1)^k$. -/
theorem complex_hasSum_stirlingSecondD_div_factorial (k : ℕ) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (Nat.stirlingSecondD n k : ℂ) * z ^ n / (n.factorial : ℂ))
      ((Complex.exp z - z) * (Complex.exp (2 * z) - 1) ^ k / (2 ^ k * (k.factorial : ℂ))) := by
  let f : ℂ → ℂ := fun w ↦
    (Complex.exp w - w) * (Complex.exp (2 * w) - 1) ^ k / (2 ^ k * (k.factorial : ℂ))
  have hf_diff : Differentiable ℂ f :=
    ((Complex.differentiable_exp.sub differentiable_id).mul
      (((Complex.differentiable_exp.comp ((differentiable_const 2).mul differentiable_id)).sub
        (differentiable_const 1)).pow k)).div_const _
  have hts_f : TauCeti.taylorSeries f 0 = PowerSeries.stirlingSecondDPow ℂ k := by
    have hmul : f = (fun _ : ℂ ↦ (2 ^ k * (k.factorial : ℂ))⁻¹) *
        ((Complex.exp + (fun _ ↦ (-1 : ℂ)) * fun w ↦ w) *
          ((fun w ↦ Complex.exp (2 * w)) + fun _ ↦ (-1 : ℂ)) ^ k) := by
      ext w; dsimp [f]; simp [sub_eq_add_neg]; ring
    have hid : TauCeti.taylorSeries (fun w : ℂ ↦ w) 0 = PowerSeries.X := by
      simpa using TauCeti.taylorSeries_sub_const (𝕜 := ℂ) (a := (0 : ℂ))
    rw [hmul, TauCeti.taylorSeries_mul analyticAt_const (by fun_prop),
      TauCeti.taylorSeries_mul (by fun_prop) (by fun_prop),
      TauCeti.taylorSeries_add analyticAt_cexp (by fun_prop),
      TauCeti.taylorSeries_mul analyticAt_const (by fun_prop), TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_const, taylorSeries_complex_exp_zero, hid,
      TauCeti.taylorSeries_pow (by fun_prop) k,
      TauCeti.taylorSeries_add (by fun_prop) analyticAt_const, taylorSeries_cexp_two_mul_zero,
      TauCeti.taylorSeries_const, PowerSeries.stirlingSecondDPow_eq_inv_factorial_smul ℂ k,
      PowerSeries.smul_eq_C_mul]
    simp only [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, eq_ratCast]
    congr 2; push_cast; ring
  exact hasSum_of_taylorSeries_eq hf_diff hts_f
    (fun n ↦ by rw [PowerSeries.coeff_stirlingSecondDPow, eq_ratCast]; push_cast; ring) z

/-- Convergent real exponential generating series for type $D$ Stirling numbers of the second kind:
$\sum_{n \ge 0} S_D(n, k) \frac{x^n}{n!} = \frac{1}{2^k k!} (e^x - x)(e^{2x} - 1)^k$. -/
theorem real_hasSum_stirlingSecondD_div_factorial (k : ℕ) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (Nat.stirlingSecondD n k : ℝ) * x ^ n / (n.factorial : ℝ))
      ((Real.exp x - x) * (Real.exp (2 * x) - 1) ^ k / (2 ^ k * (k.factorial : ℝ))) := by
  simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_ofNat, Complex.ofReal_re] using
      Complex.hasSum_re (complex_hasSum_stirlingSecondD_div_factorial k (x : ℂ))

private lemma stirlingSecondD_eq_of_decide {n k d : ℕ}
    (h : Nat.stirlingSecondB n k = d + n * 2 ^ (n - 1 - k) * (n - 1).stirlingSecond k) :
    Nat.stirlingSecondD n k = d := by
  have hs := Nat.stirlingSecondD_add_eq_stirlingSecondB n k; omega

/-- Type $D$ Stirling numbers of the second kind $S_D(n, k)$ for $0 \le k \le n \le 7$. -/
theorem table3_stirlingSecondD_values :
    (Nat.stirlingSecondD 0 0 = 1) ∧ (Nat.stirlingSecondD 1 0 = 0 ∧ Nat.stirlingSecondD 1 1 = 1) ∧
    (Nat.stirlingSecondD 2 0 = 1 ∧ Nat.stirlingSecondD 2 1 = 2 ∧ Nat.stirlingSecondD 2 2 = 1) ∧
    (Nat.stirlingSecondD 3 0 = 1 ∧ Nat.stirlingSecondD 3 1 = 7 ∧ Nat.stirlingSecondD 3 2 = 6 ∧
      Nat.stirlingSecondD 3 3 = 1) ∧
    (Nat.stirlingSecondD 4 0 = 1 ∧ Nat.stirlingSecondD 4 1 = 24 ∧ Nat.stirlingSecondD 4 2 = 34 ∧
      Nat.stirlingSecondD 4 3 = 12 ∧ Nat.stirlingSecondD 4 4 = 1) ∧
    (Nat.stirlingSecondD 5 0 = 1 ∧ Nat.stirlingSecondD 5 1 = 81 ∧ Nat.stirlingSecondD 5 2 = 190 ∧
      Nat.stirlingSecondD 5 3 = 110 ∧ Nat.stirlingSecondD 5 4 = 20 ∧
      Nat.stirlingSecondD 5 5 = 1) ∧
    (Nat.stirlingSecondD 6 0 = 1 ∧ Nat.stirlingSecondD 6 1 = 268 ∧
      Nat.stirlingSecondD 6 2 = 1051 ∧ Nat.stirlingSecondD 6 3 = 920 ∧
      Nat.stirlingSecondD 6 4 = 275 ∧ Nat.stirlingSecondD 6 5 = 30 ∧
      Nat.stirlingSecondD 6 6 = 1) ∧
    (Nat.stirlingSecondD 7 0 = 1 ∧ Nat.stirlingSecondD 7 1 = 869 ∧
      Nat.stirlingSecondD 7 2 = 5747 ∧ Nat.stirlingSecondD 7 3 = 7371 ∧
      Nat.stirlingSecondD 7 4 = 3255 ∧ Nat.stirlingSecondD 7 5 = 581 ∧
      Nat.stirlingSecondD 7 6 = 42 ∧ Nat.stirlingSecondD 7 7 = 1) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals exact stirlingSecondD_eq_of_decide (by decide)

/-! ### Proposition 1.3 and explicit examples -/

/-- Weighted row-sum identity relating type $B$ Stirling and Bell numbers for all $n \ge 0$:
$\sum_{k=0}^{n} (2k + 1) S_B(n, k) = \sum_{k=0}^{n} \binom{n}{k} 2^k B(n - k)$. -/
theorem sum_two_mul_add_one_mul_stirlingSecondB (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (2 * k + 1) * Nat.stirlingSecondB n k =
      ∑ k ∈ Finset.range (n + 1), n.choose k * 2 ^ k * Nat.bellB (n - k) := by
  have h1 :
      Nat.bellB (n + 1) =
        Nat.bellB n + ∑ k ∈ Finset.range (n + 1), (2 * k + 1) * Nat.stirlingSecondB n k := by
    rw [Nat.bellB_eq_sum_stirlingSecondB (n + 1), Finset.sum_range_succ',
      Nat.stirlingSecondB_succ_zero]
    simp_rw [Nat.stirlingSecondB_succ_succ, Finset.sum_add_distrib]
    have hB : ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecondB n k = Nat.bellB n :=
      (Nat.bellB_eq_sum_stirlingSecondB n).symm
    have htop : (∑ k ∈ Finset.range (n + 2), (2 * k + 1) * Nat.stirlingSecondB n k) =
        ∑ k ∈ Finset.range (n + 1), (2 * k + 1) * Nat.stirlingSecondB n k := by
      rw [Finset.sum_range_succ, Nat.stirlingSecondB_eq_zero_of_lt n.lt_succ_self, mul_zero,
        add_zero]
    have hbot : (∑ k ∈ Finset.range (n + 2), (2 * k + 1) * Nat.stirlingSecondB n k) =
        (∑ k ∈ Finset.range (n + 1), (2 * (k + 1) + 1) * Nat.stirlingSecondB n (k + 1)) +
          1 := by
      rw [Finset.sum_range_succ', Nat.stirlingSecondB_zero_right]
    omega
  have h2 := Nat.bellB_succ n
  rw [h1] at h2
  refine (Nat.add_left_cancel h2).trans (Finset.sum_congr rfl fun k _ ↦ by ring)

/-- Weighted row-sum evaluation at $n = 2$:
$S_B(2, 0) + 3 S_B(2, 1) + 5 S_B(2, 2) = 18 = B(2) + 4 B(1) + 4 B(0)$. -/
theorem prop_rel_ex_two :
    ∑ k ∈ Finset.range 3, (2 * k + 1) * Nat.stirlingSecondB 2 k = 18 ∧
      ∑ k ∈ Finset.range 3, (2 : ℕ).choose k * 2 ^ k * Nat.bellB (2 - k) = 18 := by
  have hlhs : ∑ k ∈ Finset.range 3, (2 * k + 1) * Nat.stirlingSecondB 2 k = 18 := by decide
  refine ⟨hlhs, ?_⟩; rw [← sum_two_mul_add_one_mul_stirlingSecondB 2, hlhs]

/-- Weighted row-sum evaluation at $n = 3$:
$S_B(3, 0) + 3 S_B(3, 1) + 5 S_B(3, 2) + 7 S_B(3, 3) = 92 = B(3) + 6 B(2) + 12 B(1) + 8 B(0)$. -/
theorem prop_rel_ex_three :
    ∑ k ∈ Finset.range 4, (2 * k + 1) * Nat.stirlingSecondB 3 k = 92 ∧
      ∑ k ∈ Finset.range 4, (3 : ℕ).choose k * 2 ^ k * Nat.bellB (3 - k) = 92 := by
  have hlhs : ∑ k ∈ Finset.range 4, (2 * k + 1) * Nat.stirlingSecondB 3 k = 92 := by decide
  refine ⟨hlhs, ?_⟩; rw [← sum_two_mul_add_one_mul_stirlingSecondB 3, hlhs]

end Papers.arxiv_2504_16522
