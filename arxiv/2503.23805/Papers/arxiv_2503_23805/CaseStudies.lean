module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Tebaldi, Roberto Zanasi, "On the
   Analysis of Qualitative Nyquist Plots", arXiv:2503.23805 (v1),
   https://arxiv.org/abs/2503.23805, DOI: https://doi.org/10.1016/j.sysconle.2025.106164.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23805.HighFrequency

import PaperLib.Analysis.ODE.QuarticRouthHurwitz
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Order.IntermediateValue

/-!
# Case Studies: Qualitative Nyquist Plot Validation (Section 5)

Formalizes Section 5 of Tebaldi and Zanasi (2025), *On the Analysis
of Qualitative Nyquist Plots* (`arXiv:2503.23805v1`), validating Theorems 1–4 and Lemmas 1–4 on
the paper's two concrete Hurwitz-stable transfer functions:

- **First case study** (`\label{Gs_es_1}`, Figure 5 `\label{Plot_Nyquist_Fig_1}`):
  $\bar{G}_1(s) = \frac{2s^3 + 6s^2 + 2s + 1}{4s^3 + 5s^2 + 2s + 1}$, verifying $M_0 = 1$,
  $M_\infty = 1/2$, $\bar{\varphi}_0 = \bar{\varphi}_\infty = 0$, $\Delta_{\tau_1} = 0$,
  $\Delta_{\tau_2} = -1$, $\Delta_{\tau_3} = 4$, $\tilde{\Delta}_{\tau_1} = 7/4$,
  $\tilde{\Delta}_{\tau_2} = 27/16$, Hurwitz stability of $B_1$ via
  `PaperLib.Analysis.ODE.RouthHurwitz`, curve-1 parallel exit at $P_0$ (phase lead, decreasing
  modulus), unique positive real-axis crossing at $\omega = \sqrt{2/7}$ with value $5/3$, and
  curve-4 perpendicular entry at $P_\infty$.
- **Second case study** (`\label{Gs_es_2}`, Figures 6–7 `\label{Plot_Nyquist_Fig_2}`):
  $\bar{G}_2(s) = \frac{s^2 + 12s + 35}{s(s^4 + 12s^3 + 30s^2 + 28s + 9)}$, verifying $r = 3$,
  $G_0 = 35/9$, $G_\infty = 1$, $\Delta_{\tau_1} = -872/315 \in (-2.77, -2.76)$,
  $\tilde{\Delta}_{\tau_1} = 0$, $\tilde{\Delta}_{\tau_2} = -5$, $\tilde{\Delta}_{\tau_3} = 88$,
  Hurwitz stability of $B_2$ via `PaperLib.Analysis.ODE.QuarticRouthHurwitz`, exact rational
  real/imaginary formulas, vertical asymptote $\sigma_a = -872/81$, unique positive real-axis
  crossing $\omega_* \in (0.64, 0.65)$, phase lag at both $0^+$ and $\infty$, and eventual
  first-quadrant entry for $\omega > \sqrt{109/11}$ (explaining why the partial numerical plot in
  Figure 7 omits the eventual crossing into the first quadrant beyond $\omega = \sqrt{109/11}$).
-/

@[expose] public section

open Complex Filter Polynomial
open scoped Topology

namespace Papers.arxiv_2503_23805

/-! ### Polynomial coefficient and Taylor recursion helpers -/

private lemma reverse_eq_of_forall_le {P Q : ℝ[X]} {d : ℕ} (hP : P.natDegree = d)
    (hQ : ∀ k : ℕ, d < k → Q.coeff k = 0)
    (hmatch : ∀ k ≤ d, P.coeff (d - k) = Q.coeff k) : P.reverse = Q := by
  ext k
  by_cases hk : k ≤ d
  · rw [Polynomial.coeff_reverse, hP, Polynomial.revAt_le hk]
    exact hmatch k hk
  · have hlt : P.reverse.natDegree < k :=
      lt_of_le_of_lt P.reverse_natDegree_le (by rw [hP]; omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, hQ k (by omega)]

private lemma quad_coeff (c2 c1 c0 : ℝ) (k : ℕ) :
    (C c2 * X ^ 2 + C c1 * X + C c0).coeff k =
      match k with | 0 => c0 | 1 => c1 | 2 => c2 | _ + 3 => 0 := by
  rcases k with _ | _ | _ | k <;> simp

private lemma quad_natDegree {c2 c1 c0 : ℝ} (hc2 : c2 ≠ 0) :
    (C c2 * X ^ 2 + C c1 * X + C c0).natDegree = 2 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
    (by rw [quad_coeff]; exact hc2)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [quad_coeff]

private lemma quad_reverse {c2 c1 c0 : ℝ} (hc2 : c2 ≠ 0) :
    (C c2 * X ^ 2 + C c1 * X + C c0).reverse = C c0 * X ^ 2 + C c1 * X + C c2 :=
  reverse_eq_of_forall_le (quad_natDegree hc2)
    (fun k hk ↦ by obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩; rw [quad_coeff])
    (fun k hk ↦ by rcases k with _ | _ | _ | k <;> simp; omega)

private lemma cubic_coeff (c3 c2 c1 c0 : ℝ) (k : ℕ) :
    (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).coeff k =
      match k with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | _ + 4 => 0 := by
  rcases k with _ | _ | _ | _ | k <;> simp

private lemma cubic_natDegree {c3 c2 c1 c0 : ℝ} (hc3 : c3 ≠ 0) :
    (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).natDegree = 3 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
    (by rw [cubic_coeff]; exact hc3)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [cubic_coeff]

private lemma cubic_reverse {c3 c2 c1 c0 : ℝ} (hc3 : c3 ≠ 0) :
    (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).reverse =
      C c0 * X ^ 3 + C c1 * X ^ 2 + C c2 * X + C c3 :=
  reverse_eq_of_forall_le (cubic_natDegree hc3)
    (fun k hk ↦ by obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩; rw [cubic_coeff])
    (fun k hk ↦ by rcases k with _ | _ | _ | _ | k <;> simp; omega)

private lemma quartic_coeff (c4 c3 c2 c1 c0 : ℝ) (k : ℕ) :
    (C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).coeff k =
      match k with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | _ + 5 => 0 := by
  rcases k with _ | _ | _ | _ | _ | k <;> simp

private lemma quartic_natDegree {c4 c3 c2 c1 c0 : ℝ} (hc4 : c4 ≠ 0) :
    (C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).natDegree = 4 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
    (by rw [quartic_coeff]; exact hc4)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [quartic_coeff]

private lemma quartic_reverse {c4 c3 c2 c1 c0 : ℝ} (hc4 : c4 ≠ 0) :
    (C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).reverse =
      C c0 * X ^ 4 + C c1 * X ^ 3 + C c2 * X ^ 2 + C c3 * X + C c4 :=
  reverse_eq_of_forall_le (quartic_natDegree hc4)
    (fun k hk ↦ by obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩; rw [quartic_coeff])
    (fun k hk ↦ by rcases k with _ | _ | _ | _ | _ | k <;> simp; omega)

private lemma taylorCoeff_one_eq (A : ℝ[X]) {B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    taylorCoeff A B 1 * B.coeff 0 + taylorCoeff A B 0 * B.coeff 1 = A.coeff 1 := by
  simpa [Finset.sum_range_succ] using sum_taylorCoeff_mul_coeff (A := A) hB 1

private lemma taylorCoeff_two_eq (A : ℝ[X]) {B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    taylorCoeff A B 2 * B.coeff 0 + taylorCoeff A B 1 * B.coeff 1 +
      taylorCoeff A B 0 * B.coeff 2 = A.coeff 2 := by
  simpa [Finset.sum_range_succ, add_assoc] using sum_taylorCoeff_mul_coeff (A := A) hB 2

private lemma taylorCoeff_three_eq (A : ℝ[X]) {B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    taylorCoeff A B 3 * B.coeff 0 + taylorCoeff A B 2 * B.coeff 1 +
      taylorCoeff A B 1 * B.coeff 2 + taylorCoeff A B 0 * B.coeff 3 = A.coeff 3 := by
  simpa [Finset.sum_range_succ, add_assoc] using sum_taylorCoeff_mul_coeff (A := A) hB 3

private lemma I_mul_ofReal_sq (ω : ℝ) : (I * (ω : ℂ)) ^ 2 = ((-ω ^ 2 : ℝ) : ℂ) := by
  rw [mul_pow, Complex.I_sq]
  push_cast
  ring

private lemma I_mul_ofReal_cube (ω : ℝ) : (I * (ω : ℂ)) ^ 3 = ((-ω ^ 3 : ℝ) : ℂ) * I := by
  rw [pow_succ, I_mul_ofReal_sq]
  push_cast
  ring

private lemma I_mul_ofReal_pow_four (ω : ℝ) : (I * (ω : ℂ)) ^ 4 = ((ω ^ 4 : ℝ) : ℂ) := by
  rw [pow_succ, I_mul_ofReal_cube]
  have hsq : I * I = (-1 : ℂ) := Complex.I_mul_I
  calc ((-ω ^ 3 : ℝ) : ℂ) * I * (I * (ω : ℂ))
      = ((-ω ^ 3 : ℝ) : ℂ) * (ω : ℂ) * (I * I) := by ring
    _ = ((ω ^ 4 : ℝ) : ℂ) := by rw [hsq]; push_cast; ring

/-! ### Case Study 1 (`\label{Gs_es_1}`, Figure 5 `\label{Plot_Nyquist_Fig_1}`) -/

/-- Numerator $A_1(s) = 2s^3 + 6s^2 + 2s + 1$ of Case Study 1. -/
noncomputable def case1Numer : ℝ[X] :=
  C 2 * X ^ 3 + C 6 * X ^ 2 + C 2 * X + C 1

theorem case1Numer_def : case1Numer = C 2 * X ^ 3 + C 6 * X ^ 2 + C 2 * X + C 1 := rfl

/-- Denominator $B_1(s) = 4s^3 + 5s^2 + 2s + 1$ of Case Study 1. -/
noncomputable def case1Denom : ℝ[X] :=
  C 4 * X ^ 3 + C 5 * X ^ 2 + C 2 * X + C 1

theorem case1Denom_def : case1Denom = C 4 * X ^ 3 + C 5 * X ^ 2 + C 2 * X + C 1 := rfl

lemma case1Numer_coeff_zero : case1Numer.coeff 0 = 1 := by
  rw [case1Numer_def, cubic_coeff]

lemma case1Denom_coeff_zero : case1Denom.coeff 0 = 1 := by
  rw [case1Denom_def, cubic_coeff]

lemma case1Numer_natDegree : case1Numer.natDegree = 3 := by
  rw [case1Numer_def]
  exact cubic_natDegree (by norm_num)

lemma case1Denom_natDegree : case1Denom.natDegree = 3 := by
  rw [case1Denom_def]
  exact cubic_natDegree (by norm_num)

lemma case1Numer_ne_zero : case1Numer ≠ 0 :=
  coeff_zero_ne_zero_imp_ne_zero (by rw [case1Numer_coeff_zero]; norm_num)

lemma case1Denom_ne_zero : case1Denom ≠ 0 :=
  coeff_zero_ne_zero_imp_ne_zero (by rw [case1Denom_coeff_zero]; norm_num)

lemma case1Numer_leadingCoeff : case1Numer.leadingCoeff = 2 := by
  rw [Polynomial.leadingCoeff, case1Numer_natDegree, case1Numer_def, cubic_coeff]

lemma case1Denom_leadingCoeff : case1Denom.leadingCoeff = 4 := by
  rw [Polynomial.leadingCoeff, case1Denom_natDegree, case1Denom_def, cubic_coeff]

/-- Denominator $B_1(s) = 4s^3 + 5s^2 + 2s + 1$ is Hurwitz stable (by cubic Routh–Hurwitz). -/
theorem case1Denom_hurwitz :
    ∀ z : ℂ, (case1Denom.map (algebraMap ℝ ℂ)).eval z = 0 → z.re < 0 := by
  intro z hz
  have hfac : (case1Denom.map (algebraMap ℝ ℂ)).eval z =
      (4 : ℂ) * (z ^ 3 + ((5 / 4 : ℝ) : ℂ) * z ^ 2 + ((1 / 2 : ℝ) : ℂ) * z +
        ((1 / 4 : ℝ) : ℂ)) := by
    rw [case1Denom_def]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    push_cast
    ring
  rw [hfac, mul_eq_zero] at hz
  have hmonic := hz.resolve_left (by norm_num)
  exact (Polynomial.forall_re_neg_of_cubic_iff (5 / 4) (1 / 2) (1 / 4)).mpr (by norm_num) z hmonic

/-- Nonvanishing of the Case Study 1 denominator $B_1(j\omega)$ for all $\omega \in \mathbb{R}$. -/
theorem case1Denom_eval_I_mul_ne_zero (ω : ℝ) :
    (case1Denom.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ)) ≠ 0 := by
  intro hz
  have hre := case1Denom_hurwitz (I * (ω : ℂ)) hz
  simp at hre

/-- Initial and final points and relative degree of Case Study 1:
$G_0 = M_0 = 1$, $G_\infty = M_\infty = 1/2$, $\bar{\varphi}_0 = \bar{\varphi}_\infty = 0$,
$r = 0$. -/
theorem case1_gains_and_phases :
    staticGain case1Numer case1Denom = 1 ∧
    highFreqGain case1Numer case1Denom = 1 / 2 ∧
    relDegree 0 case1Numer case1Denom = 0 ∧
    initPhase 1 0 case1Numer case1Denom = 0 ∧
    finalPhase 1 0 case1Numer case1Denom = 0 := by
  have hs : staticGain case1Numer case1Denom = 1 := by
    rw [staticGain_def, case1Numer_coeff_zero, case1Denom_coeff_zero, div_one]
  have hf : highFreqGain case1Numer case1Denom = 1 / 2 := by
    rw [highFreqGain_def, case1Numer_leadingCoeff, case1Denom_leadingCoeff]
    norm_num
  have hr : relDegree 0 case1Numer case1Denom = 0 := by
    rw [relDegree_def, case1Numer_natDegree, case1Denom_natDegree]
    ring
  have hi : initPhase 1 0 case1Numer case1Denom = 0 := by
    rw [initPhase_of_pos one_pos (by rw [hs]; norm_num)]
    simp
  have hfin : finalPhase 1 0 case1Numer case1Denom = 0 := by
    rw [finalPhase_of_pos one_pos (by rw [hf]; norm_num), hr]
    simp
  exact ⟨hs, hf, hr, hi, hfin⟩

/-- Exact low- and high-frequency parameters of Case Study 1:
$\Delta_{\tau_1} = 0$, $\Delta_{\tau_2} = -1$, $\Delta_{\tau_3} = 4$,
$\tilde{\Delta}_{\tau_1} = 7/4$, $\tilde{\Delta}_{\tau_2} = 27/16$. -/
theorem case1_deltaTau_values :
    deltaTau case1Numer case1Denom 1 = 0 ∧
    deltaTau case1Numer case1Denom 2 = -1 ∧
    deltaTau case1Numer case1Denom 3 = 4 ∧
    dualDeltaTau case1Numer case1Denom 1 = 7 / 4 ∧
    dualDeltaTau case1Numer case1Denom 2 = 27 / 16 := by
  have hA1 : case1Numer.coeff 1 = 2 := by rw [case1Numer_def, cubic_coeff]
  have hA2 : case1Numer.coeff 2 = 6 := by rw [case1Numer_def, cubic_coeff]
  have hA3 : case1Numer.coeff 3 = 2 := by rw [case1Numer_def, cubic_coeff]
  have hB0_val : case1Denom.coeff 0 = 1 := case1Denom_coeff_zero
  have hB1 : case1Denom.coeff 1 = 2 := by rw [case1Denom_def, cubic_coeff]
  have hB2 : case1Denom.coeff 2 = 5 := by rw [case1Denom_def, cubic_coeff]
  have hB3 : case1Denom.coeff 3 = 4 := by rw [case1Denom_def, cubic_coeff]
  have hB0 : case1Denom.coeff 0 ≠ 0 := by rw [hB0_val]; norm_num
  have hs0 : staticGain case1Numer case1Denom = 1 := case1_gains_and_phases.1
  have hg0 : taylorCoeff case1Numer case1Denom 0 = 1 := by rw [taylorCoeff_zero, hs0]
  have hg1 : taylorCoeff case1Numer case1Denom 1 = 0 := by
    have h := taylorCoeff_one_eq case1Numer hB0
    rw [hg0, hB0_val, hB1, hA1] at h
    linarith
  have hg2 : taylorCoeff case1Numer case1Denom 2 = 1 := by
    have h := taylorCoeff_two_eq case1Numer hB0
    rw [hg0, hg1, hB0_val, hB1, hB2, hA2] at h
    linarith
  have hg3 : taylorCoeff case1Numer case1Denom 3 = -4 := by
    have h := taylorCoeff_three_eq case1Numer hB0
    rw [hg0, hg1, hg2, hB0_val, hB1, hB2, hB3, hA3] at h
    linarith
  have hdA : dualNumer case1Numer = C 1 * X ^ 3 + C 2 * X ^ 2 + C 6 * X + C 2 := by
    rw [dualNumer_def, case1Numer_def]
    exact cubic_reverse (by norm_num)
  have hdB : dualDenom case1Denom = C 1 * X ^ 3 + C 2 * X ^ 2 + C 5 * X + C 4 := by
    rw [dualDenom_def, case1Denom_def]
    exact cubic_reverse (by norm_num)
  have hdA1 : (dualNumer case1Numer).coeff 1 = 6 := by rw [hdA, cubic_coeff]
  have hdA2 : (dualNumer case1Numer).coeff 2 = 2 := by rw [hdA, cubic_coeff]
  have hdB0_val : (dualDenom case1Denom).coeff 0 = 4 := by rw [hdB, cubic_coeff]
  have hdB1 : (dualDenom case1Denom).coeff 1 = 5 := by rw [hdB, cubic_coeff]
  have hdB2 : (dualDenom case1Denom).coeff 2 = 2 := by rw [hdB, cubic_coeff]
  have hdB0 : (dualDenom case1Denom).coeff 0 ≠ 0 := by rw [hdB0_val]; norm_num
  have hdg0 : dualTaylorCoeff case1Numer case1Denom 0 = 1 / 2 := by
    rw [dualTaylorCoeff_zero, case1_gains_and_phases.2.1]
  have hdg1 : dualTaylorCoeff case1Numer case1Denom 1 = 7 / 8 := by
    have h := taylorCoeff_one_eq (dualNumer case1Numer) hdB0
    rw [← dualTaylorCoeff_def, ← dualTaylorCoeff_def, hdg0, hdB0_val, hdB1, hdA1] at h
    linarith
  have hdg2 : dualTaylorCoeff case1Numer case1Denom 2 = -27 / 32 := by
    have h := taylorCoeff_two_eq (dualNumer case1Numer) hdB0
    rw [← dualTaylorCoeff_def, ← dualTaylorCoeff_def, ← dualTaylorCoeff_def,
      hdg0, hdg1, hdB0_val, hdB1, hdB2, hdA2] at h
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [deltaTau_def, hg1, zero_div, mul_zero]
  · rw [deltaTau_def, hg2, hs0]; norm_num
  · rw [deltaTau_def, hg3, hs0]; norm_num
  · rw [dualDeltaTau_def, deltaTau_def, ← dualTaylorCoeff_def, staticGain_dual, hdg1,
      case1_gains_and_phases.2.1]
    norm_num
  · rw [dualDeltaTau_def, deltaTau_def, ← dualTaylorCoeff_def, staticGain_dual, hdg2,
      case1_gains_and_phases.2.1]
    norm_num

private lemma case1_eval_num (ω : ℝ) :
    (case1Numer.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ)) =
      (((1 - 6 * ω ^ 2 : ℝ) : ℂ)) + (((2 * ω - 2 * ω ^ 3 : ℝ) : ℂ)) * I := by
  rw [case1Numer_def]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [I_mul_ofReal_sq, I_mul_ofReal_cube]
  push_cast
  ring

private lemma case1_eval_den (ω : ℝ) :
    (case1Denom.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ)) =
      (((1 - 5 * ω ^ 2 : ℝ) : ℂ)) + (((2 * ω - 4 * ω ^ 3 : ℝ) : ℂ)) * I := by
  rw [case1Denom_def]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [I_mul_ofReal_sq, I_mul_ofReal_cube]
  push_cast
  ring

/-- Exact real and imaginary parts of $G_1(j\omega)$ for Case Study 1. -/
theorem case1_freqResp_re_im (ω : ℝ) :
    (freqResp case1Numer case1Denom ω).re =
        (1 - 7 * ω ^ 2 + 18 * ω ^ 4 + 8 * ω ^ 6) /
          ‖(case1Denom.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))‖ ^ 2 ∧
      (freqResp case1Numer case1Denom ω).im =
        (2 * ω ^ 3 * (2 - 7 * ω ^ 2)) /
          ‖(case1Denom.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))‖ ^ 2 := by
  rw [freqResp_def, evalComplex_def, ← Complex.normSq_eq_norm_sq, Complex.div_re, Complex.div_im,
    case1_eval_num, case1_eval_den]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  constructor <;> · simp only [zero_mul, sub_zero, add_zero, mul_one, ← add_div, ← sub_div]; ring_nf

/-- Unique positive real-axis crossing of Case Study 1: for
$\omega > 0$, $\mathrm{Im}(G_1(j\omega)) = 0$ if and only if $\omega = \sqrt{2/7}$, where
$G_1(j\sqrt{2/7}) = 5/3$. -/
theorem case1_realAxis_crossing :
    (∃! ω : ℝ, 0 < ω ∧ (freqResp case1Numer case1Denom ω).im = 0) ∧
      freqResp case1Numer case1Denom (Real.sqrt (2 / 7)) = (5 / 3 : ℂ) := by
  have hsq : Real.sqrt (2 / 7) ^ 2 = 2 / 7 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt (2 / 7) := Real.sqrt_pos.mpr (by norm_num)
  have hden0 : ∀ ω : ℝ, 0 < ‖(case1Denom.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))‖ ^ 2 :=
    fun ω ↦ sq_pos_of_pos (norm_pos_iff.mpr (case1Denom_eval_I_mul_ne_zero ω))
  have him_iff : ∀ ω : ℝ, 0 < ω →
      ((freqResp case1Numer case1Denom ω).im = 0 ↔ ω = Real.sqrt (2 / 7)) := by
    intro ω hω
    rw [(case1_freqResp_re_im ω).2, div_eq_zero_iff]
    have hden_ne := (hden0 ω).ne'
    simp only [hden_ne, or_false]
    constructor
    · intro hnum
      have hfac : 2 - 7 * ω ^ 2 = 0 := by
        rcases mul_eq_zero.mp hnum with h0 | h2
        · exfalso
          have : 0 < 2 * ω ^ 3 := by positivity
          linarith
        · exact h2
      have hω2 : ω ^ 2 = 2 / 7 := by linarith
      rw [← Real.sqrt_sq hω.le, hω2]
    · intro heq
      rw [heq, hsq]
      norm_num
  refine ⟨⟨Real.sqrt (2 / 7), ⟨hpos, (him_iff _ hpos).mpr rfl⟩,
    fun ω ⟨hω, him⟩ ↦ (him_iff ω hω).mp him⟩, ?_⟩
  have h4 : Real.sqrt (2 / 7) ^ 4 = (2 / 7) ^ 2 := by
    rw [show Real.sqrt (2 / 7) ^ 4 = (Real.sqrt (2 / 7) ^ 2) ^ 2 by ring, hsq]
  have h6 : Real.sqrt (2 / 7) ^ 6 = (2 / 7) ^ 3 := by
    rw [show Real.sqrt (2 / 7) ^ 6 = (Real.sqrt (2 / 7) ^ 2) ^ 3 by ring, hsq]
  apply Complex.ext
  · have hre := (case1_freqResp_re_im (Real.sqrt (2 / 7))).1
    have hden_val : ‖(case1Denom.map (algebraMap ℝ ℂ)).eval (I * (Real.sqrt (2 / 7) : ℂ))‖ ^ 2 =
        135 / 343 := by
      rw [← Complex.normSq_eq_norm_sq, case1_eval_den, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, mul_one, zero_add]
      rw [show (1 - 5 * Real.sqrt (2 / 7) ^ 2) * (1 - 5 * Real.sqrt (2 / 7) ^ 2) +
            (2 * Real.sqrt (2 / 7) - 4 * Real.sqrt (2 / 7) ^ 3) *
              (2 * Real.sqrt (2 / 7) - 4 * Real.sqrt (2 / 7) ^ 3) =
            1 - 6 * Real.sqrt (2 / 7) ^ 2 + 9 * Real.sqrt (2 / 7) ^ 4 +
              16 * Real.sqrt (2 / 7) ^ 6 by ring, hsq, h4, h6]
      norm_num
    rw [hre, hden_val]
    have hnum_val : 1 - 7 * Real.sqrt (2 / 7) ^ 2 + 18 * Real.sqrt (2 / 7) ^ 4 +
        8 * Real.sqrt (2 / 7) ^ 6 = 225 / 343 := by
      rw [hsq, h4, h6]
      norm_num
    rw [hnum_val]
    norm_num
  · rw [(him_iff _ hpos).mpr rfl]
    norm_num

/-- Qualitative behavior of Case Study 1:
at $\omega \to 0^+$, phase leads ($> 0$), modulus strictly decreases, and the curve exits $P_0 = 1$
parallel to the real axis in the upper-left direction (Curve 1 of Fig. 3(b));
at $\omega \to +\infty$, phase lags ($< 0$), modulus strictly decreases toward $P_\infty = 1/2$, and
the curve enters $P_\infty$ perpendicularly from below (Curve 4 of Fig. 4(a)). -/
theorem case1_qualitative_nyquist :
    (∀ᶠ ω : ℝ in 𝓝[>] 0,
      Real.sign (Complex.arg (freqResp case1Numer case1Denom ω)) = 1 ∧
      Real.sign ((freqResp case1Numer case1Denom ω).re - 1) = -1 ∧
      Real.sign ((freqResp case1Numer case1Denom ω).im) = 1) ∧
    (∃ δ : ℝ, 0 < δ ∧
      StrictAntiOn (fun ω ↦ ‖freqResp case1Numer case1Denom ω‖) (Set.Icc 0 δ)) ∧
    Tendsto (fun ω : ℝ ↦
        (freqResp case1Numer case1Denom ω - 1) /
          (‖freqResp case1Numer case1Denom ω - 1‖ : ℂ))
      (𝓝[>] 0) (𝓝 (-1 : ℂ)) ∧
    (∀ᶠ ω : ℝ in atTop,
      Real.sign (relPhaseInf case1Numer case1Denom ω) = -1 ∧
      Real.sign ((freqResp case1Numer case1Denom ω / (1 / 2 : ℂ)).re - 1) = 1 ∧
      Real.sign ((freqResp case1Numer case1Denom ω / (1 / 2 : ℂ)).im) = -1) ∧
    (∃ M : ℝ, 0 < M ∧
      StrictAntiOn (fun ω ↦ ‖freqResp case1Numer case1Denom ω‖) (Set.Ici M)) ∧
    Tendsto (fun ω : ℝ ↦
        (freqResp case1Numer case1Denom ω / (1 / 2 : ℂ) - 1) /
          (‖freqResp case1Numer case1Denom ω / (1 / 2 : ℂ) - 1‖ : ℂ))
      atTop (𝓝 (-I)) := by
  have hA0 : case1Numer.coeff 0 ≠ 0 := by rw [case1Numer_coeff_zero]; norm_num
  have hB0 : case1Denom.coeff 0 ≠ 0 := by rw [case1Denom_coeff_zero]; norm_num
  have hG0 : staticGain case1Numer case1Denom = 1 := case1_gains_and_phases.1
  have hGinf : highFreqGain case1Numer case1Denom = 1 / 2 := case1_gains_and_phases.2.1
  have hdeg : case1Numer.natDegree = case1Denom.natDegree := by
    rw [case1Numer_natDegree, case1Denom_natDegree]
  obtain ⟨hd1, hd2, hd3, hdd1, hdd2⟩ := case1_deltaTau_values
  have hvan_e0 : ∀ j : ℕ, Even j → 2 ≤ j → j < 2 → deltaTau case1Numer case1Denom j = 0 :=
    fun j _ hj2 hjlt ↦ by omega
  have hvan_o0 : ∀ j : ℕ, Odd j → j < 3 → deltaTau case1Numer case1Denom j = 0 := by
    intro j hj hlt
    rcases hj with ⟨m, rfl⟩
    have hm : m = 0 := by omega
    subst hm
    simpa using hd1
  have hvan_ei : ∀ j : ℕ, Even j → 2 ≤ j → j < 2 → dualDeltaTau case1Numer case1Denom j = 0 :=
    fun j _ hj2 hjlt ↦ by omega
  have hvan_oi : ∀ j : ℕ, Odd j → j < 1 → dualDeltaTau case1Numer case1Denom j = 0 :=
    fun j ⟨m, hm⟩ hlt ↦ by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hph := sign_relPhase0_eventually_nhdsGT_zero hA0 hB0 (k := 3) (by decide) hvan_o0
      (by rw [hd3]; norm_num)
    have hq := lowFreq_quadrant_signs hA0 hB0 (h := 2) (by decide) le_rfl (k := 3) (by decide)
      hvan_e0 hvan_o0 (by rw [hd2]; norm_num) (by rw [hd3]; norm_num)
    filter_upwards [hph, hq] with ω hs ⟨hq1, hq2⟩
    have hs1 : Real.sign (Complex.arg (freqResp case1Numer case1Denom ω)) = 1 := by
      rw [arg_freqResp_eq_relPhase0_of_pos (by rw [hG0]; norm_num), hs, hd3,
        Real.sign_of_pos (by norm_num)]
    rw [hG0] at hq1 hq2
    simp only [Complex.ofReal_one, div_one] at hq1 hq2
    rw [hd2, show Real.sign (-1 : ℝ) = -1 from Real.sign_of_neg (by norm_num)] at hq1
    rw [hd3, show Real.sign (4 : ℝ) = 1 from Real.sign_of_pos (by norm_num)] at hq2
    exact ⟨hs1, hq1, hq2⟩
  · exact strictAntiOn_norm_freqResp_of_lt_two_mul hA0 hB0 (h := 2) (by decide) le_rfl
      (k := 3) (by decide) (by norm_num) hvan_e0 hvan_o0 (by rw [hd2]; norm_num)
  · have hsec := tendsto_unit_secant_parallel_nhdsGT_zero hA0 hB0 (h := 2) (by decide) le_rfl
      (k := 3) (by decide) (by norm_num) hvan_e0 hvan_o0 (by rw [hd2]; norm_num)
    have hs_eq : (Real.sign (deltaTau case1Numer case1Denom 2) : ℂ) = (-1 : ℂ) := by
      rw [hd2, show Real.sign (-1 : ℝ) = -1 from Real.sign_of_neg (by norm_num)]
      norm_num
    rw [hs_eq] at hsec
    simpa [hG0] using hsec
  · have hph := sign_relPhaseInf_eventually_atTop case1Numer_ne_zero case1Denom_ne_zero
      (k := 1) (by decide) hvan_oi (by rw [hdd1]; norm_num)
    have hq := highFreq_quadrant_signs case1Numer_ne_zero case1Denom_ne_zero (h := 2) (by decide)
      le_rfl (k := 1) (by decide) hvan_ei hvan_oi (by rw [hdd2]; norm_num) (by rw [hdd1]; norm_num)
    filter_upwards [hph, hq, eventually_gt_atTop (0 : ℝ)] with ω hs ⟨hq1, hq2⟩ (hω : 0 < ω)
    rw [hdd1, show Real.sign (-(7 / 4 : ℝ)) = -1 from Real.sign_of_neg (by norm_num)] at hs hq2
    rw [hdd2, show Real.sign (27 / 16 : ℝ) = 1 from Real.sign_of_pos (by norm_num)] at hq1
    rw [← freqResp_eq_dualFreqResp_of_natDegree_eq hdeg hω.ne', hGinf] at hq1 hq2
    push_cast at hq1 hq2
    exact ⟨hs, hq1, hq2⟩
  · exact strictAntiOn_norm_freqResp_atTop_of_eq_two_mul case1Numer_ne_zero case1Denom_ne_zero
      hdeg (h := 2) (by decide) le_rfl (k := 1) (by decide) rfl hvan_ei hvan_oi
      (by rw [hdd1, hdd2]; norm_num)
  · have hsec := tendsto_unit_secant_perpendicular_atTop case1Numer_ne_zero case1Denom_ne_zero
      (h := 2) (by decide) le_rfl (k := 1) (by decide) (by norm_num) hvan_ei hvan_oi
      (by rw [hdd1]; norm_num)
    have hs_eq : -(Real.sign (dualDeltaTau case1Numer case1Denom 1) : ℂ) * I = -I := by
      rw [hdd1, show Real.sign (7 / 4 : ℝ) = 1 from Real.sign_of_pos (by norm_num)]
      norm_num
    rw [hs_eq] at hsec
    refine hsec.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun ω (hω : 0 < ω) ↦ ?_)
    dsimp only
    rw [freqResp_eq_dualFreqResp_of_natDegree_eq hdeg hω.ne', hGinf]
    push_cast
    rfl

/-! ### Case Study 2 (`\label{Gs_es_2}`, Figs. 6–7 `\label{Plot_Nyquist_Fig_2}`) -/

/-- Numerator $A_2(s) = s^2 + 12s + 35$ of Case Study 2. -/
noncomputable def case2Numer : ℝ[X] :=
  C 1 * X ^ 2 + C 12 * X + C 35

theorem case2Numer_def : case2Numer = C 1 * X ^ 2 + C 12 * X + C 35 := rfl

/-- Monic quartic factor $B_2(s) = s^4 + 12s^3 + 30s^2 + 28s + 9$ of the denominator of
Case Study 2 (`\label{Gs_es_2}`, with $K = 1, h = 1$). -/
noncomputable def case2Denom : ℝ[X] :=
  C 1 * X ^ 4 + C 12 * X ^ 3 + C 30 * X ^ 2 + C 28 * X + C 9

theorem case2Denom_def :
    case2Denom = C 1 * X ^ 4 + C 12 * X ^ 3 + C 30 * X ^ 2 + C 28 * X + C 9 := rfl

lemma case2Numer_coeff_zero : case2Numer.coeff 0 = 35 := by
  rw [case2Numer_def, quad_coeff]

lemma case2Denom_coeff_zero : case2Denom.coeff 0 = 9 := by
  rw [case2Denom_def, quartic_coeff]

lemma case2Numer_natDegree : case2Numer.natDegree = 2 := by
  rw [case2Numer_def]
  exact quad_natDegree one_ne_zero

lemma case2Denom_natDegree : case2Denom.natDegree = 4 := by
  rw [case2Denom_def]
  exact quartic_natDegree one_ne_zero

lemma case2Numer_ne_zero : case2Numer ≠ 0 :=
  coeff_zero_ne_zero_imp_ne_zero (by rw [case2Numer_coeff_zero]; norm_num)

lemma case2Denom_ne_zero : case2Denom ≠ 0 :=
  coeff_zero_ne_zero_imp_ne_zero (by rw [case2Denom_coeff_zero]; norm_num)

lemma case2Numer_leadingCoeff : case2Numer.leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, case2Numer_natDegree, case2Numer_def, quad_coeff]

lemma case2Denom_leadingCoeff : case2Denom.leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, case2Denom_natDegree, case2Denom_def, quartic_coeff]

/-- Quartic denominator factor $B_2(s) = s^4 + 12s^3 + 30s^2 + 28s + 9$ is Hurwitz stable (by
quartic Routh–Hurwitz). -/
theorem case2Denom_hurwitz :
    ∀ z : ℂ, (case2Denom.map (algebraMap ℝ ℂ)).eval z = 0 → z.re < 0 := by
  intro z hz
  have hfac : (case2Denom.map (algebraMap ℝ ℂ)).eval z =
      z ^ 4 + (12 : ℂ) * z ^ 3 + (30 : ℂ) * z ^ 2 + (28 : ℂ) * z + (9 : ℂ) := by
    rw [case2Denom_def]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    push_cast
    ring
  rw [hfac] at hz
  exact (Polynomial.forall_re_neg_of_quartic_iff 12 30 28 9).mpr (by norm_num) z hz

/-- Nonvanishing of the Case Study 2 quartic denominator factor $B_2(j\omega)$ for all
$\omega \in \mathbb{R}$. -/
theorem case2Denom_eval_I_mul_ne_zero (ω : ℝ) :
    (case2Denom.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ)) ≠ 0 := by
  intro hz
  have hre := case2Denom_hurwitz (I * (ω : ℂ)) hz
  simp at hre

/-- Gains, relative degree $r = 3$, and exact $\Delta_{\tau_1}, \tilde{\Delta}_{\tau_1}$,
$\tilde{\Delta}_{\tau_2}, \tilde{\Delta}_{\tau_3}$ parameters for Case Study 2. -/
theorem case2_parameters :
    staticGain case2Numer case2Denom = 35 / 9 ∧
    highFreqGain case2Numer case2Denom = 1 ∧
    relDegree 1 case2Numer case2Denom = 3 ∧
    deltaTau case2Numer case2Denom 1 = -872 / 315 ∧
    (-2.77 : ℝ) < deltaTau case2Numer case2Denom 1 ∧
    deltaTau case2Numer case2Denom 1 < -2.76 ∧
    dualDeltaTau case2Numer case2Denom 1 = 0 ∧
    dualDeltaTau case2Numer case2Denom 2 = -5 ∧
    dualDeltaTau case2Numer case2Denom 3 = 88 := by
  have hA1 : case2Numer.coeff 1 = 12 := by rw [case2Numer_def, quad_coeff]
  have hB0_val : case2Denom.coeff 0 = 9 := case2Denom_coeff_zero
  have hB1 : case2Denom.coeff 1 = 28 := by rw [case2Denom_def, quartic_coeff]
  have hs0 : staticGain case2Numer case2Denom = 35 / 9 := by
    rw [staticGain_def, case2Numer_coeff_zero, case2Denom_coeff_zero]
  have hf : highFreqGain case2Numer case2Denom = 1 := by
    rw [highFreqGain_def, case2Numer_leadingCoeff, case2Denom_leadingCoeff, div_one]
  have hr : relDegree 1 case2Numer case2Denom = 3 := by
    rw [relDegree_def, case2Numer_natDegree, case2Denom_natDegree]
    norm_num
  have hB0 : case2Denom.coeff 0 ≠ 0 := by rw [hB0_val]; norm_num
  have hg0 : taylorCoeff case2Numer case2Denom 0 = 35 / 9 := by rw [taylorCoeff_zero, hs0]
  have hg1 : taylorCoeff case2Numer case2Denom 1 = -872 / 81 := by
    have h := taylorCoeff_one_eq case2Numer hB0
    rw [hg0, hB0_val, hB1, hA1] at h
    linarith
  have hdA : dualNumer case2Numer = C 35 * X ^ 2 + C 12 * X + C 1 := by
    rw [dualNumer_def, case2Numer_def]
    exact quad_reverse one_ne_zero
  have hdB : dualDenom case2Denom =
      C 9 * X ^ 4 + C 28 * X ^ 3 + C 30 * X ^ 2 + C 12 * X + C 1 := by
    rw [dualDenom_def, case2Denom_def]
    exact quartic_reverse one_ne_zero
  have hdA1 : (dualNumer case2Numer).coeff 1 = 12 := by rw [hdA, quad_coeff]
  have hdA2 : (dualNumer case2Numer).coeff 2 = 35 := by rw [hdA, quad_coeff]
  have hdB0_val : (dualDenom case2Denom).coeff 0 = 1 := by rw [hdB, quartic_coeff]
  have hdB1 : (dualDenom case2Denom).coeff 1 = 12 := by rw [hdB, quartic_coeff]
  have hdB2 : (dualDenom case2Denom).coeff 2 = 30 := by rw [hdB, quartic_coeff]
  have hdB3 : (dualDenom case2Denom).coeff 3 = 28 := by rw [hdB, quartic_coeff]
  have hdB0 : (dualDenom case2Denom).coeff 0 ≠ 0 := by rw [hdB0_val]; norm_num
  have hdg0 : dualTaylorCoeff case2Numer case2Denom 0 = 1 := by
    rw [dualTaylorCoeff_zero, hf]
  have hdg1 : dualTaylorCoeff case2Numer case2Denom 1 = 0 := by
    have h := taylorCoeff_one_eq (dualNumer case2Numer) hdB0
    rw [← dualTaylorCoeff_def, ← dualTaylorCoeff_def, hdg0, hdB0_val, hdB1, hdA1] at h
    linarith
  have hdg2 : dualTaylorCoeff case2Numer case2Denom 2 = 5 := by
    have h := taylorCoeff_two_eq (dualNumer case2Numer) hdB0
    rw [← dualTaylorCoeff_def, ← dualTaylorCoeff_def, ← dualTaylorCoeff_def,
      hdg0, hdg1, hdB0_val, hdB1, hdB2, hdA2] at h
    linarith
  have hdg3 : dualTaylorCoeff case2Numer case2Denom 3 = -88 := by
    have h := taylorCoeff_three_eq (dualNumer case2Numer) hdB0
    have hdA3 : (dualNumer case2Numer).coeff 3 = 0 := by rw [hdA, quad_coeff]
    rw [← dualTaylorCoeff_def, ← dualTaylorCoeff_def, ← dualTaylorCoeff_def,
      ← dualTaylorCoeff_def, hdg0, hdg1, hdg2, hdB0_val, hdB1, hdB2, hdB3, hdA3] at h
    linarith
  have hdt1 : deltaTau case2Numer case2Denom 1 = -872 / 315 := by
    rw [deltaTau_def, hg1, hs0]
    norm_num
  refine ⟨hs0, hf, hr, hdt1, by rw [hdt1]; norm_num, by rw [hdt1]; norm_num, ?_, ?_, ?_⟩
  · rw [dualDeltaTau_def, deltaTau_def, ← dualTaylorCoeff_def, staticGain_dual, hdg1, zero_div,
      mul_zero]
  · rw [dualDeltaTau_def, deltaTau_def, ← dualTaylorCoeff_def, staticGain_dual, hdg2, hf]
    norm_num
  · rw [dualDeltaTau_def, deltaTau_def, ← dualTaylorCoeff_def, staticGain_dual, hdg3, hf]
    norm_num

private lemma case2_eval_num (ω : ℝ) :
    (case2Numer.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ)) =
      (((35 - ω ^ 2 : ℝ) : ℂ)) + (((12 * ω : ℝ) : ℂ)) * I := by
  rw [case2Numer_def]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [I_mul_ofReal_sq]
  push_cast
  ring

private lemma case2_eval_den (ω : ℝ) :
    (case2Denom.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ)) =
      (((ω ^ 4 - 30 * ω ^ 2 + 9 : ℝ) : ℂ)) + (((28 * ω - 12 * ω ^ 3 : ℝ) : ℂ)) * I := by
  rw [case2Denom_def]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [I_mul_ofReal_sq, I_mul_ofReal_cube, I_mul_ofReal_pow_four]
  push_cast
  ring

/-- Exact real and imaginary parts of $\bar{G}_2(j\omega)$ for $\omega \neq 0$. -/
theorem case2_fullFreqResp_re_im {ω : ℝ} (hω : ω ≠ 0) :
    (fullFreqResp 1 1 case2Numer case2Denom ω).re =
        (88 * ω ^ 2 - 872) /
          ‖(case2Denom.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))‖ ^ 2 ∧
      (fullFreqResp 1 1 case2Numer case2Denom ω).im =
        (ω ^ 6 + 79 * ω ^ 4 + 723 * ω ^ 2 - 315) /
          (ω * ‖(case2Denom.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))‖ ^ 2) := by
  have hrew : fullFreqResp 1 1 case2Numer case2Denom ω =
      (case2Numer.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ)) /
        (I * (ω : ℂ) * (case2Denom.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))) := by
    rw [fullFreqResp_def, fullEvalComplex_def, evalComplex_def]
    simp only [zpow_one, Complex.ofReal_one]
    ring
  have hden_norm : Complex.normSq
      (I * (ω : ℂ) * (case2Denom.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))) =
      ω ^ 2 * ‖(case2Denom.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, norm_mul, mul_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hrew, Complex.div_re, Complex.div_im, hden_norm, case2_eval_num]
  set D : ℂ := (case2Denom.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))
  have hD_eq : D = (((ω ^ 4 - 30 * ω ^ 2 + 9 : ℝ) : ℂ)) +
      (((28 * ω - 12 * ω ^ 3 : ℝ) : ℂ)) * I := case2_eval_den ω
  have hden2 : I * (ω : ℂ) * D =
      (((12 * ω ^ 4 - 28 * ω ^ 2 : ℝ) : ℂ)) +
        (((ω ^ 5 - 30 * ω ^ 3 + 9 * ω : ℝ) : ℂ)) * I := by
    rw [hD_eq]
    have hsq := Complex.I_sq
    calc I * (ω : ℂ) *
          ((((ω ^ 4 - 30 * ω ^ 2 + 9 : ℝ) : ℂ)) + (((28 * ω - 12 * ω ^ 3 : ℝ) : ℂ)) * I)
        = (ω : ℂ) * (((28 * ω - 12 * ω ^ 3 : ℝ) : ℂ)) * I ^ 2 +
            (ω : ℂ) * (((ω ^ 4 - 30 * ω ^ 2 + 9 : ℝ) : ℂ)) * I := by ring
      _ = _ := by rw [hsq]; push_cast; ring
  rw [hden2]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, Complex.ofReal_im, add_zero, Complex.add_im, Complex.mul_im, mul_one,
    zero_add, ← add_div, ← sub_div]
  constructor
  · have hnum : (35 - ω ^ 2) * (12 * ω ^ 4 - 28 * ω ^ 2) +
        12 * ω * (ω ^ 5 - 30 * ω ^ 3 + 9 * ω) = ω ^ 2 * (88 * ω ^ 2 - 872) := by ring
    rw [hnum, mul_div_mul_left _ _ (sq_pos_of_ne_zero hω).ne']
  · have hnum : 12 * ω * (12 * ω ^ 4 - 28 * ω ^ 2) -
        (35 - ω ^ 2) * (ω ^ 5 - 30 * ω ^ 3 + 9 * ω) =
        ω * (ω ^ 6 + 79 * ω ^ 4 + 723 * ω ^ 2 - 315) := by ring
    rw [hnum, show ω ^ 2 * ‖D‖ ^ 2 = ω * (ω * ‖D‖ ^ 2) by ring, mul_div_mul_left _ _ hω]

/-- Vertical asymptote $\sigma_a = -872/81$, unique positive real-axis crossing
$\omega_* \in (0.64, 0.65)$, low- and high-frequency phase lag, negative real value at $\omega = 1$
(Figure 7 `\label{Plot_Nyquist_Fig_3}`), and eventual first-quadrant entry for
$\omega > \sqrt{109/11}$ (Figure 6 `\label{Plot_Nyquist_Fig_2}`) of Case Study 2. -/
theorem case2_qualitative_nyquist :
    Tendsto (fun ω : ℝ ↦ (fullFreqResp 1 1 case2Numer case2Denom ω).re) (𝓝[>] 0)
      (𝓝 (-872 / 81)) ∧
    (∃! ω : ℝ, 0 < ω ∧ (fullFreqResp 1 1 case2Numer case2Denom ω).im = 0) ∧
    (∃ ω : ℝ, 0.64 < ω ∧ ω < 0.65 ∧ (fullFreqResp 1 1 case2Numer case2Denom ω).im = 0 ∧
      (fullFreqResp 1 1 case2Numer case2Denom ω).re < 0) ∧
    (∀ᶠ ω : ℝ in 𝓝[>] 0,
      Real.sign (Complex.arg (fullFreqResp 1 1 case2Numer case2Denom ω /
        initApprox 1 1 case2Numer case2Denom (I * (ω : ℂ)))) = -1) ∧
    (∀ᶠ ω : ℝ in atTop,
      Real.sign (Complex.arg (fullFreqResp 1 1 case2Numer case2Denom ω /
        finalApprox 1 1 case2Numer case2Denom (I * (ω : ℂ)))) = -1) ∧
    ((fullFreqResp 1 1 case2Numer case2Denom 1).re < 0 ∧
      0 < (fullFreqResp 1 1 case2Numer case2Denom 1).im) ∧
    (∀ ω : ℝ, Real.sqrt (109 / 11) < ω →
      0 < (fullFreqResp 1 1 case2Numer case2Denom ω).re ∧
      0 < (fullFreqResp 1 1 case2Numer case2Denom ω).im) := by
  have hA0 : case2Numer.coeff 0 ≠ 0 := by rw [case2Numer_coeff_zero]; norm_num
  have hB0 : case2Denom.coeff 0 ≠ 0 := by rw [case2Denom_coeff_zero]; norm_num
  have hden_pos : ∀ ω : ℝ, 0 < ‖(case2Denom.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))‖ ^ 2 :=
    fun ω ↦ sq_pos_of_pos (norm_pos_iff.mpr (case2Denom_eval_I_mul_ne_zero ω))
  obtain ⟨_, _, _, hdt1, _, _, hdd1, _, hdd3⟩ := case2_parameters
  set p : ℝ → ℝ := fun u ↦ u ^ 3 + 79 * u ^ 2 + 723 * u - 315
  have hp_cont : Continuous p := by fun_prop
  have hp_mono : StrictMonoOn p (Set.Ici 0) := fun u hu v hv huv ↦ by
    have hu0 : 0 ≤ u := Set.mem_Ici.mp hu
    have hv0 : 0 ≤ v := Set.mem_Ici.mp hv
    have h3 : u ^ 3 < v ^ 3 := pow_lt_pow_left₀ huv hu0 (by norm_num)
    have h2 : u ^ 2 < v ^ 2 := pow_lt_pow_left₀ huv hu0 (by norm_num)
    dsimp [p]
    linarith
  have hp_lo : p (0.64 ^ 2) < 0 := by dsimp [p]; norm_num
  have hp_hi : 0 < p (0.65 ^ 2) := by dsimp [p]; norm_num
  have hivt : ∃ u ∈ Set.Icc (0.64 ^ 2) (0.65 ^ 2), p u = 0 :=
    intermediate_value_Icc (by norm_num) hp_cont.continuousOn ⟨hp_lo.le, hp_hi.le⟩
  obtain ⟨u₀, hu₀, hpu₀⟩ := hivt
  set ω₀ : ℝ := Real.sqrt u₀
  have hu₀_pos : 0 < u₀ := lt_of_lt_of_le (by norm_num) hu₀.1
  have hω₀_sq : ω₀ ^ 2 = u₀ := Real.sq_sqrt hu₀_pos.le
  have hω₀_lo : 0.64 < ω₀ := by
    have hlt : 0.64 ^ 2 < ω₀ ^ 2 := by
      rw [hω₀_sq]
      exact lt_of_le_of_ne hu₀.1 fun h ↦ by rw [← h] at hpu₀; linarith
    nlinarith [Real.sqrt_nonneg u₀]
  have hω₀_hi : ω₀ < 0.65 := by
    have hlt : ω₀ ^ 2 < 0.65 ^ 2 := by
      rw [hω₀_sq]
      exact lt_of_le_of_ne hu₀.2 fun h ↦ by rw [h] at hpu₀; linarith
    nlinarith [Real.sqrt_nonneg u₀]
  have hω₀_pos : 0 < ω₀ := lt_trans (by norm_num) hω₀_lo
  have him_zero_iff : ∀ ω : ℝ, 0 < ω →
      ((fullFreqResp 1 1 case2Numer case2Denom ω).im = 0 ↔ p (ω ^ 2) = 0) := by
    intro ω hω
    rw [(case2_fullFreqResp_re_im hω.ne').2, div_eq_zero_iff]
    have hden_ne : ω * ‖(case2Denom.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))‖ ^ 2 ≠ 0 :=
      (mul_pos hω (hden_pos ω)).ne'
    simp only [hden_ne, or_false]
    dsimp [p]
    rw [show ω ^ 6 = (ω ^ 2) ^ 3 by ring, show ω ^ 4 = (ω ^ 2) ^ 2 by ring]
  have hω₀_im : (fullFreqResp 1 1 case2Numer case2Denom ω₀).im = 0 :=
    (him_zero_iff ω₀ hω₀_pos).mpr (by rw [hω₀_sq]; exact hpu₀)
  have huniq : ∃! ω : ℝ, 0 < ω ∧ (fullFreqResp 1 1 case2Numer case2Denom ω).im = 0 := by
    refine ⟨ω₀, ⟨hω₀_pos, hω₀_im⟩, ?_⟩
    intro ω ⟨hω, him⟩
    have hpu : p (ω ^ 2) = 0 := (him_zero_iff ω hω).mp him
    have hsq_eq : ω ^ 2 = u₀ := hp_mono.injOn (sq_nonneg ω) hu₀_pos.le (by rw [hpu, hpu₀])
    rw [← Real.sqrt_sq hω.le, hsq_eq]
  have hasymp : Tendsto (fun ω : ℝ ↦ (fullFreqResp 1 1 case2Numer case2Denom ω).re) (𝓝[>] 0)
      (𝓝 (-872 / 81)) := by
    have hnum : Tendsto (fun ω : ℝ ↦ (88 : ℝ) * ω ^ 2 - 872) (𝓝[>] 0) (𝓝 (-872)) := by
      have h0 : Tendsto (fun ω : ℝ ↦ (88 : ℝ) * ω ^ 2 - 872) (𝓝 (0 : ℝ))
          (𝓝 ((88 : ℝ) * (0 : ℝ) ^ 2 - 872)) := by
        have hc : Continuous (fun ω : ℝ ↦ (88 : ℝ) * ω ^ 2 - 872) := by fun_prop
        exact hc.continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun ω : ℝ ↦ ‖(case2Denom.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))‖ ^ 2)
        (𝓝[>] 0) (𝓝 81) := by
      have heq : ∀ ω : ℝ, ‖(case2Denom.map (algebraMap ℝ ℂ)).eval (I * (ω : ℂ))‖ ^ 2 =
          (ω ^ 4 - 30 * ω ^ 2 + 9) ^ 2 + (28 * ω - 12 * ω ^ 3) ^ 2 := by
        intro ω
        rw [← Complex.normSq_eq_norm_sq, case2_eval_den, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      simp_rw [heq]
      have hc : Continuous (fun ω : ℝ ↦
          (ω ^ 4 - 30 * ω ^ 2 + 9) ^ 2 + (28 * ω - 12 * ω ^ 3) ^ 2) := by fun_prop
      have h0 : Tendsto (fun ω : ℝ ↦
          (ω ^ 4 - 30 * ω ^ 2 + 9) ^ 2 + (28 * ω - 12 * ω ^ 3) ^ 2) (𝓝 (0 : ℝ))
          (𝓝 (((0 : ℝ) ^ 4 - 30 * (0 : ℝ) ^ 2 + 9) ^ 2 +
            (28 * (0 : ℝ) - 12 * (0 : ℝ) ^ 3) ^ 2)) :=
        hc.continuousAt.tendsto
      norm_num at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine (hnum.div hden (by norm_num)).congr'
      ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun ω (hω : 0 < ω) ↦ ?_)
    exact (case2_fullFreqResp_re_im hω.ne').1.symm
  have hvan_o0 : ∀ j : ℕ, Odd j → j < 1 → deltaTau case2Numer case2Denom j = 0 :=
    fun j ⟨m, hm⟩ hlt ↦ by omega
  have hvan_oi : ∀ j : ℕ, Odd j → j < 3 → dualDeltaTau case2Numer case2Denom j = 0 := by
    intro j hj hlt
    rcases hj with ⟨m, rfl⟩
    have hm : m = 0 := by omega
    subst hm
    simpa using hdd1
  have hω₀_re : (fullFreqResp 1 1 case2Numer case2Denom ω₀).re < 0 := by
    rw [(case2_fullFreqResp_re_im hω₀_pos.ne').1]
    refine div_neg_of_neg_of_pos ?_ (hden_pos ω₀)
    nlinarith [hω₀_hi]
  have h1_sign : (fullFreqResp 1 1 case2Numer case2Denom 1).re < 0 ∧
      0 < (fullFreqResp 1 1 case2Numer case2Denom 1).im := by
    rcases case2_fullFreqResp_re_im (ω := 1) one_ne_zero with ⟨hr1, hi1⟩
    rw [hr1, hi1]
    exact ⟨div_neg_of_neg_of_pos (by norm_num) (hden_pos 1),
      div_pos (by norm_num) (by simpa using hden_pos 1)⟩
  have hquad1 : ∀ ω : ℝ, Real.sqrt (109 / 11) < ω →
      0 < (fullFreqResp 1 1 case2Numer case2Denom ω).re ∧
      0 < (fullFreqResp 1 1 case2Numer case2Denom ω).im := by
    intro ω hω
    have hsqrt_nn : 0 ≤ Real.sqrt (109 / 11) := Real.sqrt_nonneg _
    have hω_pos : 0 < ω := lt_of_le_of_lt hsqrt_nn hω
    have hω_sq : 109 / 11 < ω ^ 2 := by
      have h1 : Real.sqrt (109 / 11) ^ 2 < ω ^ 2 :=
        pow_lt_pow_left₀ hω hsqrt_nn (by norm_num)
      rwa [Real.sq_sqrt (by norm_num)] at h1
    rcases case2_fullFreqResp_re_im hω_pos.ne' with ⟨hre, him⟩
    rw [hre, him]
    have hre_num : 0 < 88 * ω ^ 2 - 872 := by linarith
    have him_num : 0 < ω ^ 6 + 79 * ω ^ 4 + 723 * ω ^ 2 - 315 := by
      have h4 : (109 / 11 : ℝ) ^ 2 < ω ^ 4 := by nlinarith
      have h6 : 0 < ω ^ 6 := by positivity
      linarith
    exact ⟨div_pos hre_num (hden_pos ω), div_pos him_num (mul_pos hω_pos (hden_pos ω))⟩
  refine ⟨hasymp, huniq, ⟨ω₀, hω₀_lo, hω₀_hi, hω₀_im, hω₀_re⟩, ?_, ?_, h1_sign, hquad1⟩
  · have h := sign_arg_fullFreqResp_div_initApprox_nhdsGT_zero (h₀ := 1) one_ne_zero hA0 hB0
      (k := 1) (by decide) hvan_o0 (by rw [hdt1]; norm_num)
    filter_upwards [h] with ω hω
    rw [hω, hdt1, Real.sign_of_neg (by norm_num)]
  · have h := sign_arg_fullFreqResp_div_finalApprox_atTop (h₀ := 1) one_ne_zero case2Numer_ne_zero
      case2Denom_ne_zero (k := 3) (by decide) hvan_oi (by rw [hdd3]; norm_num)
    filter_upwards [h] with ω hω
    rw [hω, hdd3, Real.sign_neg, Real.sign_of_pos (by norm_num)]

end Papers.arxiv_2503_23805
