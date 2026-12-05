module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. L. Glasser, "Meromorphic Reduction in
   Integration", arXiv:2512.11910 (v1), https://arxiv.org/abs/2512.11910. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2512.11910/README.md.
-/

public import Papers.arxiv_2512_11910.AlgebraicIdentities
public import Papers.arxiv_2512_11910.BranchCalculus
public import Papers.arxiv_2512_11910.Defs
public import Papers.arxiv_2512_11910.Examples

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Basic.Real.Basic

/-!
# Worked Examples: Example 3 (Polynomial Weight Reduction and Counterexample)

Formalizes Section 3, Example 3 (Equations (21)–(24)) of `arXiv:2512.11910v1`:

- `example3_rational_identity` & `example3_rational_identity_of_sq`: partial-fraction identity
  `x * (x^2 - a^2) / (x^2 - 9) = x - π / (x - 3) - π / (x + 3)` for `a^2 = 2 π + 9`.
- `example3_powerSum_and_weightPoly`: exact computation of `τ_2, τ_3, τ_5` and `q_4, q_2, q_0`.
- `example3_integral_I3` & `example3_integral_I3_of_sq`: exact evaluation
  `I_3 = ∫_{0}^{∞} (x^4 + 4 x^2 + 1) exp(-2 x^2 ((x^2 - a^2) / (x^2 - 9))^2) dx`
  `= √(π / 8) (35/16 + 4 π^2 + 55 π / 2)` for `a^2 = 2 π + 9`.
- `example3_integral_I3_printed_counterexample`: disproof of the printed expression in
  Equation (24).

## Main declarations

- `Papers.«arxiv-2512.11910».example3A`: residues `(π, π)` for Example 3.
- `Papers.«arxiv-2512.11910».example3B`: poles `(-3, 3)` for Example 3.
- `Papers.«arxiv-2512.11910».example3_rational_identity`: partial-fraction identity
  (Equations (21)–(22)).
- `Papers.«arxiv-2512.11910».example3_powerSum_and_weightPoly`: exact `τ_k` and `q_m`
  (Equations (22)–(23)).
- `Papers.«arxiv-2512.11910».example3_integral_I3`: evaluation of `I_3` (Equations (21)–(24)).
- `Papers.«arxiv-2512.11910».example3_rational_identity_of_sq`: parameterized identity for
  `a^2 = 2π + 9`.
- `Papers.«arxiv-2512.11910».example3_integral_I3_of_sq`: parameterized `I_3` evaluation.
- `Papers.«arxiv-2512.11910».example3_integral_I3_printed_counterexample`: counterexample to
  Equation (24).

## Source correspondence

- `EIMT.tex` (`arXiv:2512.11910v1`), Section 3, Example 3
  (`EIMT.tex:96–102`, Equations (21)–(24)). Note that Equation (22) prints
  `τ_5 = u[u^4 + 10π(u^2 + 9 + 20π^2]` with a missing `)` after `9`; restoring `)` yields the
  exact identity `u (u^4 + 10 π (u^2 + 9) + 20 π^2)`.

## Source discrepancies

- In Equation (24), the linear-in-`π` term is printed `11/4` instead of `55 π / 2`
  (`√(π / 8) (35/16 + 4 π^2 + 55 π / 2)`).
-/

namespace Papers.arxiv_2512_11910

open Polynomial MeasureTheory Set Filter Topology Real

public section

private lemma integrable_pow_two_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) := by
  simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)

private lemma integrable_pow_four_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ 4 * Real.exp (-b * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := 4) (by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp

private lemma continuous_deriv_glasserBranch {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : Fin (n + 1)) :
    Continuous (deriv (glasserBranch a b ha hb j)) := by
  have heq : deriv (glasserBranch a b ha hb j) =
      fun u : ℝ =>
        (1 + ∑ k : Fin n, a k / (glasserBranch a b ha hb j u - b k) ^ 2)⁻¹ := by
    ext u
    exact (hasDerivAt_glasserBranch ha hb j u).deriv
  rw [heq]
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun u : ℝ => ∑ k ∈ s, a k / (glasserBranch a b ha hb j u - b k) ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert k t hk ih =>
      have hterm : Continuous (fun u : ℝ => a k / (glasserBranch a b ha hb j u - b k) ^ 2) :=
        continuous_const.div (((continuous_glasserBranch ha hb j).sub continuous_const).pow 2)
          fun u => pow_ne_zero 2 (sub_ne_zero.mpr (notMem_range_of_mem_glasserInterval hb
            (glasserBranch_mem_interval ha hb j u) k))
      have heq_s : (fun u : ℝ => ∑ i ∈ insert k t, a i / (glasserBranch a b ha hb j u - b i) ^ 2) =
          fun u : ℝ => a k / (glasserBranch a b ha hb j u - b k) ^ 2 +
            ∑ i ∈ t, a i / (glasserBranch a b ha hb j u - b i) ^ 2 := by
        ext u; exact Finset.sum_insert hk
      rw [heq_s]
      exact hterm.add ih
  refine Continuous.inv₀ (continuous_const.add (hsum Finset.univ)) fun u => ?_
  have hpos : 0 < 1 + ∑ k : Fin n, a k / (glasserBranch a b ha hb j u - b k) ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun k _ =>
      div_nonneg (le_of_lt (ha k)) (sq_nonneg _))
  exact ne_of_gt hpos

/-- Residues `(π, π)` for Example 3 (`EIMT.tex`, Equation (22)). -/
noncomputable def example3A : Fin 2 → ℝ := fun _ => Real.pi

/-- Poles `(-3, 3)` for Example 3 (`EIMT.tex`, Equation (22)). -/
noncomputable def example3B : Fin 2 → ℝ := ![-3, 3]

private lemma example3A_pos : ∀ k : Fin 2, 0 < example3A k := fun _ => Real.pi_pos

private lemma example3B_strictMono : StrictMono example3B := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [example3B]

private lemma example3B_esymm_two :
    ((Finset.univ : Finset (Fin 2)).val.map example3B).esymm 2 = -9 := by
  have hlist : ((Finset.univ : Finset (Fin 2)).val.map example3B) =
      (-3 : ℝ) ::ₘ {(3 : ℝ)} := by
    rw [Fin.univ_def]
    simp only [List.finRange, Multiset.map_coe, example3B]
    rfl
  rw [hlist, Multiset.esymm_pair_two]
  norm_num

/-- Algebraic identity in Example 3 (Equations (21)–(22) of `EIMT.tex`):
`x * (x^2 - (2 π + 9)) / (x^2 - 9) = x - π / (x - 3) - π / (x + 3)`. -/
theorem example3_rational_identity {x : ℝ} (hx1 : x ≠ 3) (hx2 : x ≠ -3) :
    x * ((x ^ 2 - (2 * Real.pi + 9)) / (x ^ 2 - 9)) =
      glasserMap 2 example3A example3B x := by
  rw [glasserMap_apply, Fin.sum_univ_two]
  dsimp [example3A, example3B]
  have h1 : x - 3 ≠ 0 := sub_ne_zero.mpr hx1
  have h2 : x - (-3 : ℝ) ≠ 0 := sub_ne_zero.mpr hx2
  have hden : x ^ 2 - 9 ≠ 0 := by
    have hfac : x ^ 2 - 9 = (x - 3) * (x - (-3 : ℝ)) := by ring
    rw [hfac]; exact mul_ne_zero h1 h2
  field_simp
  ring

/-- Exact power-sum polynomials `T_2, T_3, T_5` and weight polynomials `q_4, q_2, q_0` in
Example 3 (Equations (22)–(23) of `EIMT.tex`). -/
theorem example3_powerSum_and_weightPoly (u : ℝ) :
    (glasserPowerSumPoly 2 example3A example3B 2).eval u = u ^ 2 + 4 * Real.pi + 18 ∧
    (glasserPowerSumPoly 2 example3A example3B 3).eval u = u ^ 3 + 6 * Real.pi * u ∧
    (glasserPowerSumPoly 2 example3A example3B 5).eval u =
      u * (u ^ 4 + 10 * Real.pi * (u ^ 2 + 9) + 20 * Real.pi ^ 2) ∧
    (glasserWeightPoly 2 example3A example3B 4).eval u =
      u ^ 4 + 6 * Real.pi * u ^ 2 + 4 * Real.pi ^ 2 + 18 * Real.pi ∧
    (glasserWeightPoly 2 example3A example3B 2).eval u = u ^ 2 + 2 * Real.pi ∧
    (glasserWeightPoly 2 example3A example3B 0).eval u = 1 := by
  have hq0 : (glasserWeightPoly 2 example3A example3B 0).eval u = 1 := by
    rw [glasserWeightPoly_zero_eq]; simp
  have hq2 : (glasserWeightPoly 2 example3A example3B 2).eval u = u ^ 2 + 2 * Real.pi := by
    rw [glasserWeightPoly_two_eq, glasserCoeffAlpha_one]
    simp only [eval_add, eval_pow, eval_X, eval_C, Fin.sum_univ_two, example3A]
    ring
  have hS1 : ∀ v : ℝ, (glasserRootEsymmPoly 2 example3A example3B 1).eval v = v := by
    intro v; rw [glasserRootEsymmPoly_one_eval, glasserCoeffBeta_one]
    simp [Fin.sum_univ_two, example3B]
  have hS2 : ∀ v : ℝ, (glasserRootEsymmPoly 2 example3A example3B 2).eval v = -9 - 2 * Real.pi := by
    intro v; rw [glasserRootEsymmPoly_two_eval, glasserCoeffAlpha_one, glasserCoeffBeta_one,
      glasserCoeffBeta_def, example3B_esymm_two]
    simp [Fin.sum_univ_two, example3A, example3B]
  have hS3 : ∀ v : ℝ, (glasserRootEsymmPoly 2 example3A example3B 3).eval v = -9 * v := by
    intro v
    have hb3 : glasserCoeffBeta 2 example3B 3 = 0 := by
      rw [glasserCoeffBeta_def]; exact Multiset.esymm_of_card_lt (by simp)
    rw [glasserRootEsymmPoly_three_eval, glasserCoeffAlpha_one, glasserCoeffBeta_one,
      hb3, glasserCoeffBeta_def, example3B_esymm_two]
    simp [Fin.sum_univ_two, example3A, example3B]
    ring
  have hS_gt : ∀ r : ℕ, 4 ≤ r →
      glasserRootEsymmPoly 2 example3A example3B r = 0 := fun r hr =>
    glasserRootEsymmPoly_of_gt 2 example3A example3B (by omega)
  have hT1 : ∀ v : ℝ, (glasserPowerSumPoly 2 example3A example3B 1).eval v = v := by
    intro v; rw [glasserPowerSumPoly_succ]; simp [hS1 v]
  have hT2 : ∀ v : ℝ, (glasserPowerSumPoly 2 example3A example3B 2).eval v =
      v ^ 2 + 4 * Real.pi + 18 := by
    intro v
    rw [glasserPowerSumPoly_succ]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul, pow_one,
      neg_one_mul, eval_add, eval_mul, eval_C, hT1 v, hS1 v, hS2 v]
    ring
  have hT3 : ∀ v : ℝ, (glasserPowerSumPoly 2 example3A example3B 3).eval v =
      v ^ 3 + 6 * Real.pi * v := by
    intro v
    rw [glasserPowerSumPoly_succ]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc]
    simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul, eval_add, eval_mul, eval_C,
      hT1 v, hT2 v, hS1 v, hS2 v, hS3 v]
    norm_num
    ring
  have hT4 : ∀ v : ℝ, (glasserPowerSumPoly 2 example3A example3B 4).eval v =
      v ^ 4 + 8 * Real.pi * v ^ 2 + 8 * Real.pi ^ 2 + 72 * Real.pi + 162 := by
    intro v
    rw [glasserPowerSumPoly_succ]
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    rw [hIcc]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.sub_self,
      pow_zero, one_mul, eval_add, eval_mul, eval_C, hT1 v, hT2 v, hT3 v,
      hS1 v, hS2 v, hS3 v, hS_gt 4 le_rfl, eval_zero]
    norm_num
    ring
  have hT5_poly : glasserPowerSumPoly 2 example3A example3B 5 =
      X ^ 5 + C (10 * Real.pi) * X ^ 3 + C (90 * Real.pi + 20 * Real.pi ^ 2) * X := by
    apply Polynomial.funext
    intro v
    rw [glasserPowerSumPoly_succ]
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hIcc]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.sub_self,
      pow_zero, one_mul, eval_add, eval_mul, eval_pow, eval_C, eval_X,
      hT1 v, hT2 v, hT3 v, hT4 v, hS1 v, hS2 v, hS3 v,
      hS_gt 4 le_rfl, hS_gt 5 (by omega), eval_zero]
    norm_num
    ring
  have hT5 : (glasserPowerSumPoly 2 example3A example3B 5).eval u =
      u * (u ^ 4 + 10 * Real.pi * (u ^ 2 + 9) + 20 * Real.pi ^ 2) := by
    rw [hT5_poly]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
    ring
  have hq4 : (glasserWeightPoly 2 example3A example3B 4).eval u =
      u ^ 4 + 6 * Real.pi * u ^ 2 + 4 * Real.pi ^ 2 + 18 * Real.pi := by
    rw [glasserWeightPoly_eval, hT5_poly]
    simp only [derivative_add, derivative_pow, Nat.cast_ofNat, Nat.reduceSub, derivative_C_mul,
      derivative_X, mul_one, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    ring
  exact ⟨hT2 u, hT3 u, hT5, hq4, hq2, hq0⟩

private lemma example3_integrable :
    Integrable (fun x : ℝ =>
      (x ^ 4 + 4 * x ^ 2 + 1) * Real.exp (-2 * glasserMap 2 example3A example3B x ^ 2)) := by
  have ha := example3A_pos
  have hb := example3B_strictMono
  rw [integrable_iff_integrableOn_glasserInterval hb]
  intro j
  rw [integrableOn_glasserInterval_iff ha hb j]
  simp_rw [glasserMap_glasserBranch]
  let Q : ℝ → ℝ := fun u =>
    (u ^ 4 + 6 * Real.pi * u ^ 2 + 4 * Real.pi ^ 2 + 18 * Real.pi) +
      4 * (u ^ 2 + 2 * Real.pi) + 1
  have hdom_int : Integrable (fun u : ℝ => Q u * Real.exp (-2 * u ^ 2)) := by
    have heq : (fun u : ℝ => Q u * Real.exp (-2 * u ^ 2)) =
        fun u : ℝ => u ^ 4 * Real.exp (-2 * u ^ 2) +
          (6 * Real.pi + 4) * (u ^ 2 * Real.exp (-2 * u ^ 2)) +
          (4 * Real.pi ^ 2 + 26 * Real.pi + 1) * Real.exp (-2 * u ^ 2) := by
      ext u; dsimp [Q]; ring
    rw [heq]
    exact ((integrable_pow_four_mul_exp_neg_mul_sq (by norm_num)).add
      ((integrable_pow_two_mul_exp_neg_mul_sq (by norm_num)).const_mul _)).add
      ((integrable_exp_neg_mul_sq (by norm_num)).const_mul _)
  refine Integrable.mono' hdom_int ?_ ?_
  · refine (continuous_deriv_glasserBranch ha hb j).aestronglyMeasurable.mul ?_
    have hbr := continuous_glasserBranch ha hb j
    have hcont : Continuous (fun u : ℝ =>
        (glasserBranch example3A example3B ha hb j u ^ 4 +
          4 * glasserBranch example3A example3B ha hb j u ^ 2 + 1) *
          Real.exp (-2 * u ^ 2)) := by fun_prop
    exact hcont.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u => ?_
    have hpos_even : ∀ (k : ℕ) (i : Fin 3),
        0 ≤ glasserBranch example3A example3B ha hb i u ^ (2 * k) *
          deriv (glasserBranch example3A example3B ha hb i) u := fun k i =>
      mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k)
        (le_of_lt (deriv_glasserBranch_pos ha hb i u))
    have h4 : glasserBranch example3A example3B ha hb j u ^ 4 *
        deriv (glasserBranch example3A example3B ha hb j) u ≤
        (glasserWeightPoly 2 example3A example3B 4).eval u := by
      rw [← sum_branch_pow_mul_deriv_eq_weightPoly ha hb 4 u]
      exact Finset.single_le_sum (fun i _ => hpos_even 2 i) (Finset.mem_univ j)
    have h2 : glasserBranch example3A example3B ha hb j u ^ 2 *
        deriv (glasserBranch example3A example3B ha hb j) u ≤
        (glasserWeightPoly 2 example3A example3B 2).eval u := by
      rw [← sum_branch_pow_mul_deriv_eq_weightPoly ha hb 2 u]
      exact Finset.single_le_sum (fun i _ => hpos_even 1 i) (Finset.mem_univ j)
    have h0 : deriv (glasserBranch example3A example3B ha hb j) u ≤
        (glasserWeightPoly 2 example3A example3B 0).eval u := by
      rw [← sum_branch_pow_mul_deriv_eq_weightPoly ha hb 0 u]
      simpa using Finset.single_le_sum (fun i _ => hpos_even 0 i) (Finset.mem_univ j)
    obtain ⟨_, _, _, hq4, hq2, hq0⟩ := example3_powerSum_and_weightPoly u
    rw [hq4] at h4; rw [hq2] at h2; rw [hq0] at h0
    have hnonneg : 0 ≤ deriv (glasserBranch example3A example3B ha hb j) u *
        ((glasserBranch example3A example3B ha hb j u ^ 4 +
          4 * glasserBranch example3A example3B ha hb j u ^ 2 + 1) *
          Real.exp (-2 * u ^ 2)) := by
      refine mul_nonneg (le_of_lt (deriv_glasserBranch_pos ha hb j u))
        (mul_nonneg ?_ (Real.exp_pos _).le)
      nlinarith [sq_nonneg (glasserBranch example3A example3B ha hb j u),
        sq_nonneg (glasserBranch example3A example3B ha hb j u ^ 2)]
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    dsimp [Q, Pi.add_apply]
    nlinarith [Real.exp_pos (-2 * u ^ 2)]

/-- **Example 3 of `EIMT.tex` (Equations (21)–(24), with corrected `55 π / 2` coefficient)**:
`∫_{x ∈ (0, ∞)} (x^4 + 4 x^2 + 1) exp(-2 x^2 ((x^2 - (2 π + 9)) / (x^2 - 9))^2)`
`= √(π / 8) * (35/16 + 4 π^2 + 55 π / 2)`. -/
theorem example3_integral_I3 :
    (∫ x : ℝ in Ioi 0,
      (x ^ 4 + 4 * x ^ 2 + 1) *
        Real.exp (-2 * x ^ 2 * ((x ^ 2 - (2 * Real.pi + 9)) / (x ^ 2 - 9)) ^ 2)) =
      Real.sqrt (Real.pi / 8) * (35 / 16 + 4 * Real.pi ^ 2 + 55 * Real.pi / 2) := by
  have ha := example3A_pos
  have hint_full := example3_integrable
  let p : Polynomial ℝ := X ^ 4 + C 4 * X ^ 2 + 1
  have hp_eval : ∀ x : ℝ, p.eval x = x ^ 4 + 4 * x ^ 2 + 1 := by
    intro x; simp [p]
  have hp_coeff_high : ∀ m : ℕ, 5 ≤ m → p.coeff m = 0 := by
    intro m hm
    simp only [p, coeff_add, coeff_X_pow, coeff_C_mul, coeff_one]
    split_ifs <;> simp <;> omega
  have hp_deg_lt : p.natDegree < 5 := by
    rw [Polynomial.natDegree_lt_iff_degree_lt (by
      intro h0
      have hval := congrArg (fun q : Polynomial ℝ => q.eval 0) h0
      simp [p] at hval)]
    rw [Polynomial.degree_lt_iff_coeff_zero]
    exact hp_coeff_high
  have hred := glasser_polynomial_reduction (fun k => le_of_lt (ha k)) p
    (F := fun y : ℝ => Real.exp (-2 * y ^ 2)) (by simpa only [hp_eval] using hint_full)
  have hq_eval : ∀ u : ℝ, (glasserPolyTransform 2 example3A example3B p).eval u =
      (u ^ 4 + 6 * Real.pi * u ^ 2 + 4 * Real.pi ^ 2 + 18 * Real.pi) +
        4 * (u ^ 2 + 2 * Real.pi) + 1 := by
    intro u
    rw [glasserPolyTransform_eval,
      Polynomial.sum_over_range' (p := p)
        (f := fun m c => c * (glasserWeightPoly 2 example3A example3B m).eval u)
        (fun _ => zero_mul _) (n := 5) hp_deg_lt]
    obtain ⟨_, _, _, hq4, hq2, hq0⟩ := example3_powerSum_and_weightPoly u
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, p,
      coeff_add, coeff_X_pow, coeff_C_mul, coeff_one]
    norm_num [hq4, hq2, hq0]
    ring
  have hfull_eq : ∫ x : ℝ,
      (x ^ 4 + 4 * x ^ 2 + 1) * Real.exp (-2 * glasserMap 2 example3A example3B x ^ 2) =
      2 * (Real.sqrt (Real.pi / 8) * (35 / 16 + 4 * Real.pi ^ 2 + 55 * Real.pi / 2)) := by
    have hlhs : (fun x : ℝ =>
        (x ^ 4 + 4 * x ^ 2 + 1) * Real.exp (-2 * glasserMap 2 example3A example3B x ^ 2)) =
        fun x : ℝ => p.eval x * Real.exp (-2 * glasserMap 2 example3A example3B x ^ 2) := by
      ext x; rw [hp_eval]
    rw [hlhs, hred]
    have hrhs : (fun u : ℝ =>
        (glasserPolyTransform 2 example3A example3B p).eval u * Real.exp (-2 * u ^ 2)) =
        fun u : ℝ => u ^ 4 * Real.exp (-2 * u ^ 2) +
          (6 * Real.pi + 4) * (u ^ 2 * Real.exp (-2 * u ^ 2)) +
          (4 * Real.pi ^ 2 + 26 * Real.pi + 1) * Real.exp (-2 * u ^ 2) := by
      ext u; rw [hq_eval]; ring
    have hint_a : Integrable (fun u : ℝ => u ^ 4 * Real.exp (-2 * u ^ 2)) :=
      integrable_pow_four_mul_exp_neg_mul_sq (b := 2) (by norm_num)
    have hint_b : Integrable (fun u : ℝ => (6 * Real.pi + 4) * (u ^ 2 * Real.exp (-2 * u ^ 2))) :=
      (integrable_pow_two_mul_exp_neg_mul_sq (b := 2) (by norm_num)).const_mul _
    have hint_c :
        Integrable (fun u : ℝ => (4 * Real.pi ^ 2 + 26 * Real.pi + 1) * Real.exp (-2 * u ^ 2)) :=
      (integrable_exp_neg_mul_sq (b := 2) (by norm_num)).const_mul _
    have hint_ab : Integrable (fun u : ℝ =>
        u ^ 4 * Real.exp (-2 * u ^ 2) + (6 * Real.pi + 4) * (u ^ 2 * Real.exp (-2 * u ^ 2))) :=
      hint_a.add hint_b
    rw [hrhs, integral_add hint_ab hint_c, integral_add hint_a hint_b,
      integral_const_mul, integral_const_mul,
      integral_pow_four_mul_exp_neg_mul_sq (b := 2) (by norm_num),
      integral_sq_mul_exp_neg_mul_sq (b := 2) (by norm_num),
      integral_gaussian 2]
    have hsqrt : Real.sqrt (Real.pi / 2) = 2 * Real.sqrt (Real.pi / 8) := by
      calc
        Real.sqrt (Real.pi / 2) = Real.sqrt (4 * (Real.pi / 8)) := by ring_nf
        _ = Real.sqrt 4 * Real.sqrt (Real.pi / 8) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt (Real.pi / 8) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    ring
  have hhalf_x : 2 * ∫ x : ℝ in Ioi 0,
      (x ^ 4 + 4 * x ^ 2 + 1) * Real.exp (-2 * glasserMap 2 example3A example3B x ^ 2) =
      ∫ x : ℝ,
        (x ^ 4 + 4 * x ^ 2 + 1) * Real.exp (-2 * glasserMap 2 example3A example3B x ^ 2) := by
    have hfull_split := (integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint_full).symm
    rw [compl_Iic] at hfull_split
    have heven_u : ∀ x : ℝ,
        glasserMap 2 example3A example3B (-x) = -glasserMap 2 example3A example3B x := by
      intro x
      simp only [glasserMap_apply, Fin.sum_univ_two, example3A, example3B,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hdiv1 : Real.pi / (-x - -3) = -(Real.pi / (x - 3)) := by
        rw [← div_neg]; congr 1; ring
      have hdiv2 : Real.pi / (-x - 3) = -(Real.pi / (x - -3)) := by
        rw [← div_neg]; congr 1; ring
      rw [hdiv1, hdiv2]
      ring
    have hic_eq : (∫ x : ℝ in Iic 0,
        (x ^ 4 + 4 * x ^ 2 + 1) * Real.exp (-2 * glasserMap 2 example3A example3B x ^ 2)) =
        ∫ x : ℝ in Ioi 0,
          (x ^ 4 + 4 * x ^ 2 + 1) * Real.exp (-2 * glasserMap 2 example3A example3B x ^ 2) := by
      rw [← neg_zero, ← integral_comp_neg_Ioi]
      congr 1
      · simp
      · ext x; rw [heven_u]; ring_nf
    linarith
  have hae_eq : (∫ x : ℝ in Ioi 0,
      (x ^ 4 + 4 * x ^ 2 + 1) *
        Real.exp (-2 * x ^ 2 * ((x ^ 2 - (2 * Real.pi + 9)) / (x ^ 2 - 9)) ^ 2)) =
      ∫ x : ℝ in Ioi 0,
        (x ^ 4 + 4 * x ^ 2 + 1) * Real.exp (-2 * glasserMap 2 example3A example3B x ^ 2) := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    have hne3 : ({3} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton _)
    filter_upwards [hne3] with x hx3 hx_pos
    have hx_ne3 : x ≠ 3 := by simpa using hx3
    have hx_gt : 0 < x := hx_pos
    have hx_nem3 : x ≠ -3 := by linarith
    have hrat := example3_rational_identity hx_ne3 hx_nem3
    have hexp : -2 * x ^ 2 * ((x ^ 2 - (2 * Real.pi + 9)) / (x ^ 2 - 9)) ^ 2 =
        -2 * glasserMap 2 example3A example3B x ^ 2 := by
      calc
        -2 * x ^ 2 * ((x ^ 2 - (2 * Real.pi + 9)) / (x ^ 2 - 9)) ^ 2 =
            -2 * (x * ((x ^ 2 - (2 * Real.pi + 9)) / (x ^ 2 - 9))) ^ 2 := by ring
        _ = -2 * glasserMap 2 example3A example3B x ^ 2 := by rw [hrat]
    rw [hexp]
  rw [hae_eq]
  linarith

/-- Algebraic identity in Example 3 (`EIMT.tex:96–98`) parameterized by `a^2 = 2π + 9`:
`x * (x^2 - a^2) / (x^2 - 9) = x - π / (x - 3) - π / (x + 3)`. -/
theorem example3_rational_identity_of_sq {a x : ℝ} (ha : a ^ 2 = 2 * Real.pi + 9)
    (hx1 : x ≠ 3) (hx2 : x ≠ -3) :
    x * ((x ^ 2 - a ^ 2) / (x ^ 2 - 9)) = glasserMap 2 example3A example3B x := by
  rw [ha]
  exact example3_rational_identity hx1 hx2

/-- **Example 3 evaluation (`EIMT.tex:96–102`) parameterized by `a^2 = 2π + 9`**:
`∫_{x ∈ (0, ∞)} (x^4 + 4 x^2 + 1) exp(-2 x^2 ((x^2 - a^2) / (x^2 - 9))^2)`
`= √(π / 8) * (35/16 + 4 π^2 + 55 π / 2)`. -/
theorem example3_integral_I3_of_sq {a : ℝ} (ha : a ^ 2 = 2 * Real.pi + 9) :
    (∫ x : ℝ in Ioi 0,
      (x ^ 4 + 4 * x ^ 2 + 1) *
        Real.exp (-2 * x ^ 2 * ((x ^ 2 - a ^ 2) / (x ^ 2 - 9)) ^ 2)) =
      Real.sqrt (Real.pi / 8) * (35 / 16 + 4 * Real.pi ^ 2 + 55 * Real.pi / 2) := by
  rw [ha]
  exact example3_integral_I3

/-- **Counterexample to printed Equation (24) (`EIMT.tex:102`)**:
For `a^2 = 2π + 9`, the integral `I_3` differs from the printed value
`√(π / 8) * (35/16 + 4 π^2 + 11/4)`. -/
theorem example3_integral_I3_printed_counterexample {a : ℝ} (ha : a ^ 2 = 2 * Real.pi + 9) :
    (∫ x : ℝ in Ioi 0,
      (x ^ 4 + 4 * x ^ 2 + 1) *
        Real.exp (-2 * x ^ 2 * ((x ^ 2 - a ^ 2) / (x ^ 2 - 9)) ^ 2)) ≠
      Real.sqrt (Real.pi / 8) * (35 / 16 + 4 * Real.pi ^ 2 + 11 / 4) := by
  rw [example3_integral_I3_of_sq ha]
  have hsqrt : 0 < Real.sqrt (Real.pi / 8) := Real.sqrt_pos.mpr (by positivity)
  intro heq
  nlinarith [Real.pi_gt_three]

/-- Non-vacuity witness showing the parameter equation `a^2 = 2π + 9` in Example 3 admits a real
solution. -/
theorem nonvacuity_example3_param : ∃ a : ℝ, a ^ 2 = 2 * Real.pi + 9 :=
  ⟨Real.sqrt (2 * Real.pi + 9), Real.sq_sqrt (by positivity)⟩

end

end Papers.arxiv_2512_11910
