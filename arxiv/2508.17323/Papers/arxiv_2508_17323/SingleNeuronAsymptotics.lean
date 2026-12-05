module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijia Zhai, "Is the Frequency Principle
   always valid?", arXiv:2508.17323 (v1), https://arxiv.org/abs/2508.17323. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17323.SingleNeuron
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Sign Patterns, Strict Modal Decay, and Sharp $\Theta(\ell^{-2})$ Asymptotics of a Single Neuron

Formalizes the alternating sign pattern, exact positivity and vanishing characterizations, strict
even-mode decay, dominance of the low-degree modes $c_0$ and $c_1$, central-binomial two-sided
estimates, sharp $\Theta(\ell^{-2})$ algebraic decay, and comparison against the dyadic formula and
exponential Big-$O$ rate for the zonal ReLU harmonic coefficients $c_\ell$ from Section 3.1 (and its
summary in Section 4.1) of `arXiv:2508.17323v1` (*Is the Frequency Principle always valid?* by
Qijia Zhai). All proofs in this module rely only on standard Lean axioms.

## Main declarations

* **Alternating signs, positivity/vanishing characterizations, and strict modal decay**:
  `abs_reluHarmonicCoeff_two_mul`, `reluHarmonicCoeff_pos_of_four_mul_add_two`,
  `reluHarmonicCoeff_neg_of_four_mul`, `reluHarmonicCoeff_pos_iff`,
  `reluHarmonicCoeff_eq_zero_iff`, `abs_reluHarmonicCoeff_zero_lt_one`,
  `abs_reluHarmonicCoeff_two_lt_zero`, `abs_reluHarmonicCoeff_two_lt_one`,
  `abs_reluHarmonicCoeff_even_strictAnti`, `abs_reluHarmonicCoeff_lt_zero_of_two_le`,
  `abs_reluHarmonicCoeff_lt_one_of_two_le`.
* **Dyadic closed-form comparison**: `reluHarmonicCoeff_two_eq_claimed_formula`,
  `reluHarmonicCoeff_three_ne_claimed_formula`,
  `reluHarmonicCoeff_ne_claimed_formula_of_three_le`.
* **Quantitative bounds and sharp $\Theta(\ell^{-2})$ asymptotics**: `abs_reluHarmonicCoeff_le`,
  `exists_upper_bound_abs_reluHarmonicCoeff`, `le_abs_reluHarmonicCoeff_two_mul`,
  `exists_lower_bound_abs_reluHarmonicCoeff_two_mul`, `isBigO_reluHarmonicCoeff`,
  `isTheta_abs_reluHarmonicCoeff_even`, `tendsto_reluHarmonicCoeff_zero`,
  `not_isBigO_reluHarmonicCoeff_exp`.

## Source correspondence

* Section 3.1, `\label{Sec:SingleNeuronExpansion}` (`sphereharmoic0331.tex`, lines 449–468):
  sign structure, relative magnitudes, and large-$\ell$ decay of $c_\ell$.
* Section 4.1 (`sphereharmoic0331.tex`, lines 1149–1163): local-frame summary of $c_\ell$ and its
  asymptotic decay rate.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17323

open Asymptotics Filter
open scoped Real Topology

private lemma succ_mul_centralBinom_step (k : ℕ) :
    (k + 1) * (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have h1 : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose (k + 1) := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ',
      ← Nat.choose_symm_half k]; ring
  have h2 := Nat.add_one_mul_choose_eq (2 * k) k
  calc (k + 1) * (2 * k + 2).choose (k + 1)
      = 2 * ((2 * k + 1).choose (k + 1) * (k + 1)) := by rw [h1]; ring
    _ = 2 * ((2 * k + 1) * (2 * k).choose k) := by rw [← h2]
    _ = 2 * (2 * k + 1) * (2 * k).choose k := by ring

/-! ### 1. Alternating Signs, Strict Monotonicity, and Closed-Form Disproof -/

/-- Magnitude of the even-degree zonal ReLU harmonic coefficient $|c_{2m}|$ ($m \ge 1$). -/
theorem abs_reluHarmonicCoeff_two_mul {m : ℕ} (hm : 1 ≤ m) :
    |reluHarmonicCoeff (2 * m)| =
      Real.sqrt (π * (4 * (m : ℝ) + 1)) * ((2 * m - 2).choose (m - 1) : ℝ) /
        ((2 : ℝ) ^ (2 * m) * (m : ℝ) * ((m : ℝ) + 1)) := by
  rw [reluHarmonicCoeff_two_mul hm]
  have h1 : 0 ≤ Real.sqrt (π * (4 * (m : ℝ) + 1)) := Real.sqrt_nonneg _
  have h2 : 0 ≤ ((2 * m - 2).choose (m - 1) : ℝ) := Nat.cast_nonneg _
  have h3 : 0 ≤ (2 : ℝ) ^ (2 * m) * (m : ℝ) * ((m : ℝ) + 1) := by positivity
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg h1, abs_neg_one_pow, mul_one, abs_of_nonneg h2,
    abs_of_nonneg h3]

/-- Strict positivity $c_{4r+2} > 0$ along even degrees $\ell \equiv 2 \pmod{4}$. -/
theorem reluHarmonicCoeff_pos_of_four_mul_add_two (r : ℕ) :
    0 < reluHarmonicCoeff (4 * r + 2) := by
  rw [show 4 * r + 2 = 2 * (2 * r + 1) by omega, reluHarmonicCoeff_two_mul (by omega)]
  simp only [Nat.add_sub_cancel, pow_mul, neg_one_sq, one_pow, mul_one,
    show 2 * (2 * r + 1) - 2 = 4 * r by omega]
  have hpi : 0 < π := Real.pi_pos
  have hch : (0 : ℝ) < ((4 * r).choose (2 * r) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  positivity

/-- Strict negativity $c_{4r} < 0$ along positive multiples of four $\ell = 4r$ ($r \ge 1$). -/
theorem reluHarmonicCoeff_neg_of_four_mul {r : ℕ} (hr : 1 ≤ r) :
    reluHarmonicCoeff (4 * r) < 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 4 * (1 + k) = 2 * (2 * k + 2) by omega, reluHarmonicCoeff_two_mul (by omega)]
  have hpow : (-1 : ℝ) ^ (2 * k + 2 - 1) = -1 := by
    rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, pow_add, pow_mul]; norm_num
  rw [hpow]
  have hpi : 0 < π := Real.pi_pos
  have hsqrt : 0 < Real.sqrt (π * (4 * ((2 * k + 2 : ℕ) : ℝ) + 1)) := by positivity
  have hch : (0 : ℝ) < ((2 * (2 * k + 2) - 2).choose (2 * k + 2 - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hden : (0 : ℝ) < (2 : ℝ) ^ (2 * (2 * k + 2)) * ((2 * k + 2 : ℕ) : ℝ) *
      (((2 * k + 2 : ℕ) : ℝ) + 1) := by positivity
  have hnum : Real.sqrt (π * (4 * ((2 * k + 2 : ℕ) : ℝ) + 1)) * (-1) *
      ((2 * (2 * k + 2) - 2).choose (2 * k + 2 - 1) : ℝ) < 0 := by nlinarith
  exact div_neg_of_neg_of_pos hnum hden

/-- Exact characterization of the spherical harmonic degrees $\ell$ at which the zonal ReLU
harmonic coefficient $c_\ell$ is strictly positive: $\ell \in \{0, 1\}$ or
$\ell \equiv 2 \pmod{4}$. -/
theorem reluHarmonicCoeff_pos_iff (ℓ : ℕ) :
    0 < reluHarmonicCoeff ℓ ↔ ℓ = 0 ∨ ℓ = 1 ∨ ∃ r : ℕ, ℓ = 4 * r + 2 := by
  have hpi : 0 < π := Real.pi_pos
  rcases Nat.even_or_odd' ℓ with ⟨m, rfl | rfl⟩
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp only [mul_zero, reluHarmonicCoeff_zero, true_or, iff_true]; positivity
    · rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
      · have hneg : reluHarmonicCoeff (2 * (2 * r)) < 0 := by
          rw [show 2 * (2 * r) = 4 * r by omega]
          exact reluHarmonicCoeff_neg_of_four_mul (by omega)
        refine ⟨fun hpos ↦ absurd hpos (not_lt_of_gt hneg), ?_⟩
        rintro (h | h | ⟨s, h⟩) <;> omega
      · rw [show 2 * (2 * r + 1) = 4 * r + 2 by omega]
        exact ⟨fun _ ↦ Or.inr (Or.inr ⟨r, rfl⟩),
          fun _ ↦ reluHarmonicCoeff_pos_of_four_mul_add_two r⟩
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp only [mul_zero, zero_add, reluHarmonicCoeff_one, or_true, true_or, iff_true]; positivity
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, reluHarmonicCoeff_two_mul_add_three]
      refine ⟨fun hpos ↦ absurd hpos (lt_irrefl 0), ?_⟩
      rintro (h | h | ⟨s, h⟩) <;> omega

/-- Exact characterization of the spherical harmonic degrees $\ell$ at which the zonal ReLU
harmonic coefficient $c_\ell$ vanishes: odd degrees $\ell = 2k + 3 \ge 3$. -/
theorem reluHarmonicCoeff_eq_zero_iff (ℓ : ℕ) :
    reluHarmonicCoeff ℓ = 0 ↔ ∃ k : ℕ, ℓ = 2 * k + 3 := by
  refine ⟨fun hzero ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ reluHarmonicCoeff_two_mul_add_three k⟩
  have hpi : 0 < π := Real.pi_pos
  rcases Nat.even_or_odd' ℓ with ⟨m, rfl | rfl⟩
  · rcases eq_or_ne m 0 with rfl | hm0
    · rw [mul_zero, reluHarmonicCoeff_zero] at hzero; exact absurd hzero (by positivity)
    · have habs := abs_reluHarmonicCoeff_two_mul (show 1 ≤ m by omega)
      rw [hzero, abs_zero] at habs
      have hch : (0 : ℝ) < ((2 * m - 2).choose (m - 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      exact absurd habs.symm (ne_of_gt (by positivity))
  · rcases eq_or_ne m 0 with rfl | hm0
    · rw [mul_zero, zero_add, reluHarmonicCoeff_one] at hzero; exact absurd hzero (by positivity)
    · exact ⟨m - 1, by omega⟩

/-- Strict dominance $|c_0| < |c_1|$ between the degree-$0$ and degree-$1$ modes. -/
theorem abs_reluHarmonicCoeff_zero_lt_one :
    |reluHarmonicCoeff 0| < |reluHarmonicCoeff 1| := by
  rw [reluHarmonicCoeff_zero, reluHarmonicCoeff_one]
  have hpi : 0 < π := Real.pi_pos
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [div_pow, div_pow, Real.sq_sqrt hpi.le, Real.sq_sqrt (by positivity)]; linarith

/-- Strict dominance $|c_2| < |c_0|$ between the degree-$2$ and degree-$0$ modes. -/
theorem abs_reluHarmonicCoeff_two_lt_zero :
    |reluHarmonicCoeff 2| < |reluHarmonicCoeff 0| := by
  rw [reluHarmonicCoeff_two, reluHarmonicCoeff_zero]
  have hpi : 0 < π := Real.pi_pos
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hpi.le]; linarith

/-- Strict dominance $|c_2| < |c_1|$ between the degree-$2$ and degree-$1$ modes. -/
theorem abs_reluHarmonicCoeff_two_lt_one :
    |reluHarmonicCoeff 2| < |reluHarmonicCoeff 1| :=
  abs_reluHarmonicCoeff_two_lt_zero.trans abs_reluHarmonicCoeff_zero_lt_one

/-- Strict decrease of $|c_{2(m+1)}|$ along all nonzero even spherical harmonic degrees. -/
theorem abs_reluHarmonicCoeff_even_strictAnti :
    StrictAnti (fun m : ℕ ↦ |reluHarmonicCoeff (2 * (m + 1))|) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rw [abs_reluHarmonicCoeff_two_mul (by omega), abs_reluHarmonicCoeff_two_mul (by omega)]
  simp only [Nat.add_sub_cancel, show 2 * (k + 1 + 1) - 2 = 2 * k + 2 by omega,
    show 2 * (k + 1) - 2 = 2 * k by omega]
  have hbin : ((2 * k + 2).choose (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) / ((k : ℝ) + 1) := by
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [eq_div_iff hk1, mul_comm]; exact_mod_cast succ_mul_centralBinom_step k
  have hpi : 0 < π := Real.pi_pos
  have hch : (0 : ℝ) < ((2 * k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  let P : ℝ := Real.sqrt π * ((2 * k).choose k : ℝ) /
    ((2 : ℝ) ^ (2 * k + 3) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3))
  have hP : 0 < P := by positivity
  have hL :
      Real.sqrt (π * (4 * ((k + 1 + 1 : ℕ) : ℝ) + 1)) * ((2 * k + 2).choose (k + 1) : ℝ) /
        ((2 : ℝ) ^ (2 * (k + 1 + 1)) * ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) + 1)) =
      P * (Real.sqrt (4 * (k : ℝ) + 9) * (2 * (k : ℝ) + 1)) := by
    rw [hbin, Real.sqrt_mul hpi.le]
    have hpow : (2 : ℝ) ^ (2 * (k + 1 + 1)) = 2 * (2 : ℝ) ^ (2 * k + 3) := by
      rw [show 2 * (k + 1 + 1) = (2 * k + 3) + 1 by omega, pow_succ']
    have harg : (4 * ((k + 1 + 1 : ℕ) : ℝ) + 1) = 4 * (k : ℝ) + 9 := by push_cast; ring
    rw [hpow, harg]; simp only [P, Nat.cast_add, Nat.cast_one]; field_simp; ring
  have hR : Real.sqrt (π * (4 * ((k + 1 : ℕ) : ℝ) + 1)) * ((2 * k).choose k : ℝ) /
      ((2 : ℝ) ^ (2 * (k + 1)) * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) =
      P * (Real.sqrt (4 * (k : ℝ) + 5) * (2 * (k : ℝ) + 6)) := by
    rw [Real.sqrt_mul hpi.le]
    have hpow : (2 : ℝ) ^ (2 * k + 3) = 2 * (2 : ℝ) ^ (2 * (k + 1)) := by
      rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega, pow_succ']
    have harg : (4 * ((k + 1 : ℕ) : ℝ) + 1) = 4 * (k : ℝ) + 5 := by push_cast; ring
    rw [harg]; simp only [P, hpow, Nat.cast_add, Nat.cast_one]; field_simp; ring
  rw [hL, hR]
  refine mul_lt_mul_of_pos_left (lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_) hP
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- For every degree $\ell \ge 2$, the zonal ReLU harmonic coefficient has strictly smaller
magnitude than the degree-$0$ mode: $|c_\ell| < |c_0|$. -/
theorem abs_reluHarmonicCoeff_lt_zero_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    |reluHarmonicCoeff ℓ| < |reluHarmonicCoeff 0| := by
  rcases Nat.even_or_odd' ℓ with ⟨m, rfl | rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · exact abs_reluHarmonicCoeff_two_lt_zero
    · exact (abs_reluHarmonicCoeff_even_strictAnti hk).trans abs_reluHarmonicCoeff_two_lt_zero
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, reluHarmonicCoeff_two_mul_add_three, abs_zero,
      reluHarmonicCoeff_zero]
    have hpi : 0 < π := Real.pi_pos
    rw [abs_of_nonneg (by positivity)]; positivity

/-- For every degree $\ell \ge 2$, the zonal ReLU harmonic coefficient has strictly smaller
magnitude than the degree-$1$ mode: $|c_\ell| < |c_1|$. -/
theorem abs_reluHarmonicCoeff_lt_one_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    |reluHarmonicCoeff ℓ| < |reluHarmonicCoeff 1| :=
  (abs_reluHarmonicCoeff_lt_zero_of_two_le hℓ).trans abs_reluHarmonicCoeff_zero_lt_one

private lemma poly_lt_twelve_mul_centralBinom {m : ℕ} (hm : 7 ≤ m) :
    m * (m + 1) ^ 2 * (2 * m + 1) < 12 * (2 * m - 2).choose (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep_poly : (7 + k) * (7 + k + 1) * (7 + k + 2) ^ 2 * (2 * (7 + k) + 3) ≤
        2 * (2 * k + 13) * ((7 + k) * (7 + k + 1) ^ 2 * (2 * (7 + k) + 1)) := by
      zify
      have hdiff : 0 ≤
          (2 : ℤ) * (2 * k + 13) * ((7 + k) * (7 + k + 1) ^ 2 * (2 * (7 + k) + 1)) -
            (7 + k) * (7 + k + 1) * (7 + k + 2) ^ 2 * (2 * (7 + k) + 3) := by
        have hident :
            (2 : ℤ) * (2 * k + 13) * ((7 + k) * (7 + k + 1) ^ 2 * (2 * (7 + k) + 1)) -
              (7 + k) * (7 + k + 1) * (7 + k + 2) ^ 2 * (2 * (7 + k) + 3) =
            (7 + k) * (7 + k + 1) * (6 * (k : ℤ) ^ 3 + 123 * (k : ℤ) ^ 2 + 818 * k + 1743) := by
          ring
        rw [hident]; positivity
      linarith
    have hbin : (7 + k) * (2 * (7 + k)).choose (7 + k) =
        2 * (2 * k + 13) * (2 * (7 + k) - 2).choose (7 + k - 1) := by
      have hb := succ_mul_centralBinom_step (6 + k)
      rw [show 6 + k + 1 = 7 + k by omega, show 2 * (6 + k) + 2 = 2 * (7 + k) by omega,
        show 2 * (6 + k) + 1 = 2 * k + 13 by omega, show 2 * (6 + k) = 2 * (7 + k) - 2 by omega,
        show (6 + k : ℕ) = 7 + k - 1 by omega] at hb
      exact hb
    have hmul_ih : 2 * (2 * k + 13) * ((7 + k) * (7 + k + 1) ^ 2 * (2 * (7 + k) + 1)) <
        2 * (2 * k + 13) * (12 * (2 * (7 + k) - 2).choose (7 + k - 1)) :=
      Nat.mul_lt_mul_of_pos_left ih (by omega)
    have hlt : (7 + k) * ((7 + k + 1) * (7 + k + 2) ^ 2 * (2 * (7 + k) + 3)) <
        (7 + k) * (12 * (2 * (7 + k)).choose (7 + k)) := by
      calc (7 + k) * ((7 + k + 1) * (7 + k + 2) ^ 2 * (2 * (7 + k) + 3))
          = (7 + k) * (7 + k + 1) * (7 + k + 2) ^ 2 * (2 * (7 + k) + 3) := by ring
        _ ≤ 2 * (2 * k + 13) * ((7 + k) * (7 + k + 1) ^ 2 * (2 * (7 + k) + 1)) := hstep_poly
        _ < 2 * (2 * k + 13) * (12 * (2 * (7 + k) - 2).choose (7 + k - 1)) := hmul_ih
        _ = 12 * (2 * (2 * k + 13) * (2 * (7 + k) - 2).choose (7 + k - 1)) := by ring
        _ = 12 * ((7 + k) * (2 * (7 + k)).choose (7 + k)) := by rw [hbin]
        _ = (7 + k) * (12 * (2 * (7 + k)).choose (7 + k)) := by ring
    have hcanc := Nat.lt_of_mul_lt_mul_left hlt
    rw [show 7 + (k + 1) = 7 + k + 1 by omega, show 7 + k + 1 + 1 = 7 + k + 2 by omega,
      show 2 * (7 + k + 1) + 1 = 2 * (7 + k) + 3 by omega,
      show 2 * (7 + k + 1) - 2 = 2 * (7 + k) by omega, Nat.add_sub_cancel]
    exact hcanc

/-- Coincidence at $\ell = 2$ between the zonal ReLU harmonic coefficient $c_2 = \sqrt{5\pi} / 8$
and the dyadic expression $\frac{\sqrt{\pi}}{24} (1 / 2)^\ell \sqrt{2\ell + 1}
(\ell^2 + 3\ell + 2)$. -/
theorem reluHarmonicCoeff_two_eq_claimed_formula :
    reluHarmonicCoeff 2 =
      (Real.sqrt π / 24) * (1 / 2 : ℝ) ^ (2 : ℕ) *
        Real.sqrt (2 * (2 : ℝ) + 1) * ((2 : ℝ) ^ 2 + 3 * (2 : ℝ) + 2) := by
  rw [reluHarmonicCoeff_two]
  have h5 : (2 : ℝ) * 2 + 1 = 5 := by norm_num
  rw [h5, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 5), mul_comm (Real.sqrt 5) (Real.sqrt π)]; ring

/-- Strict inequality at $\ell = 3$ between $c_3 = 0$ and the dyadic expression
$\frac{\sqrt{\pi}}{24} (1 / 2)^3 \sqrt{2 \cdot 3 + 1} (3^2 + 3 \cdot 3 + 2) > 0$. -/
theorem reluHarmonicCoeff_three_ne_claimed_formula :
    reluHarmonicCoeff 3 ≠
      (Real.sqrt π / 24) * (1 / 2 : ℝ) ^ (3 : ℕ) *
        Real.sqrt (2 * (3 : ℝ) + 1) * ((3 : ℝ) ^ 2 + 3 * (3 : ℝ) + 2) := by
  rw [reluHarmonicCoeff_three]; have hpi : 0 < π := Real.pi_pos; exact ne_of_lt (by positivity)

/-- For every degree $\ell \ge 3$, the zonal ReLU harmonic coefficient $c_\ell$ differs from the
dyadic expression $\frac{\sqrt{\pi}}{24} (1 / 2)^\ell \sqrt{2\ell + 1} (\ell^2 + 3\ell + 2)$. -/
theorem reluHarmonicCoeff_ne_claimed_formula_of_three_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    reluHarmonicCoeff ℓ ≠
      (Real.sqrt π / 24) * (1 / 2 : ℝ) ^ ℓ *
        Real.sqrt (2 * (ℓ : ℝ) + 1) * ((ℓ : ℝ) ^ 2 + 3 * (ℓ : ℝ) + 2) := by
  have hpi : 0 < π := Real.pi_pos
  have hrhs_pos : 0 < (Real.sqrt π / 24) * (1 / 2 : ℝ) ^ ℓ *
      Real.sqrt (2 * (ℓ : ℝ) + 1) * ((ℓ : ℝ) ^ 2 + 3 * (ℓ : ℝ) + 2) := by positivity
  rcases Nat.even_or_odd' ℓ with ⟨m, rfl | rfl⟩
  · rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · have hneg : reluHarmonicCoeff (2 * (2 * r)) < 0 := by
        rw [show 2 * (2 * r) = 4 * r by omega]; exact reluHarmonicCoeff_neg_of_four_mul (by omega)
      exact ne_of_lt (hneg.trans hrhs_pos)
    · have hm : 3 ≤ 2 * r + 1 := by omega
      intro heq
      rw [reluHarmonicCoeff_two_mul (by omega)] at heq
      have hpow1 : (-1 : ℝ) ^ (2 * r + 1 - 1) = 1 := by simp [pow_mul]
      rw [hpow1, mul_one, Real.sqrt_mul hpi.le] at heq
      let n : ℕ := 2 * r + 1
      let S : ℝ := Real.sqrt π * Real.sqrt (4 * (n : ℝ) + 1)
      have hS : S ≠ 0 := by positivity
      have harg : 2 * ((2 * n : ℕ) : ℝ) + 1 = 4 * (n : ℝ) + 1 := by push_cast; ring
      change Real.sqrt π * Real.sqrt (4 * (n : ℝ) + 1) * ((2 * n - 2).choose (n - 1) : ℝ) /
          ((2 : ℝ) ^ (2 * n) * (n : ℝ) * ((n : ℝ) + 1)) =
        (Real.sqrt π / 24) * (1 / 2 : ℝ) ^ (2 * n) * Real.sqrt (2 * ((2 * n : ℕ) : ℝ) + 1) *
          (((2 * n : ℕ) : ℝ) ^ 2 + 3 * ((2 * n : ℕ) : ℝ) + 2) at heq
      rw [harg, one_div_pow] at heq
      have hrat : (((2 * n - 2).choose (n - 1) : ℝ) /
          ((2 : ℝ) ^ (2 * n) * (n : ℝ) * ((n : ℝ) + 1))) =
          (((2 * n : ℕ) : ℝ) ^ 2 + 3 * ((2 * n : ℕ) : ℝ) + 2) / (24 * (2 : ℝ) ^ (2 * n)) := by
        apply mul_left_cancel₀ hS
        calc S * _ = Real.sqrt π * Real.sqrt (4 * (n : ℝ) + 1) *
              ((2 * n - 2).choose (n - 1) : ℝ) /
              ((2 : ℝ) ^ (2 * n) * (n : ℝ) * ((n : ℝ) + 1)) := by dsimp [S]; ring
          _ = (Real.sqrt π / 24) * (1 / (2 : ℝ) ^ (2 * n)) * Real.sqrt (4 * (n : ℝ) + 1) *
              (((2 * n : ℕ) : ℝ) ^ 2 + 3 * ((2 * n : ℕ) : ℝ) + 2) := heq
          _ = S * _ := by dsimp [S]; ring
      have hpow2 : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
      have hn1 : (n : ℝ) ≠ 0 := by positivity
      have hn2 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hpoly : 12 * ((2 * n - 2).choose (n - 1) : ℝ) =
          (n : ℝ) * ((n : ℝ) + 1) ^ 2 * (2 * (n : ℝ) + 1) := by
        push_cast at hrat; field_simp at hrat; linarith
      have hnat : 12 * (2 * n - 2).choose (n - 1) = n * (n + 1) ^ 2 * (2 * n + 1) := by
        exact_mod_cast hpoly
      rcases lt_or_ge r 3 with hr3 | hr3
      · dsimp only [n] at hnat
        have hr12 : r = 1 ∨ r = 2 := by omega
        rcases hr12 with rfl | rfl <;> exact absurd hnat (by decide)
      · exact (ne_of_gt (poly_lt_twelve_mul_centralBinom (by omega : 7 ≤ n))) hnat
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
    have hzero : reluHarmonicCoeff (2 * (k + 1) + 1) = 0 := by
      simpa [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] using reluHarmonicCoeff_two_mul_add_three k
    rw [hzero]; exact ne_of_lt hrhs_pos

/-! ### 2. Central Binomial Bounds, Sharp $\Theta(\ell^{-2})$ Decay, and Exponential Disproof -/

private lemma centralBinom_lower (n : ℕ) :
    (4 : ℝ) ^ n / Real.sqrt (4 * (n : ℝ) + 1) ≤ ((2 * n).choose n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hbin : ((2 * (k + 1)).choose (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) / ((k : ℝ) + 1) := by
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      rw [eq_div_iff hk1, mul_comm, show 2 * (k + 1) = 2 * k + 2 by omega]
      exact_mod_cast succ_mul_centralBinom_step k
    rw [hbin]
    have hstep : (4 : ℝ) ^ (k + 1) / Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1) ≤
        2 * (2 * (k : ℝ) + 1) * ((4 : ℝ) ^ k / Real.sqrt (4 * (k : ℝ) + 1)) / ((k : ℝ) + 1) := by
      have hsq : (2 * ((k : ℝ) + 1)) * Real.sqrt (4 * (k : ℝ) + 1) ≤
          (2 * (k : ℝ) + 1) * Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1) := by
        refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) ?_
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        push_cast; have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith
      rw [pow_succ']
      have h1 : (0 : ℝ) < Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1) := by positivity
      have h2 : (0 : ℝ) < Real.sqrt (4 * (k : ℝ) + 1) := by positivity
      have h3 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h4 : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      rw [div_le_div_iff₀ h1 h3]
      calc (4 * (4 : ℝ) ^ k) * ((k : ℝ) + 1)
          = 2 * (4 : ℝ) ^ k * ((2 * ((k : ℝ) + 1)) * Real.sqrt (4 * (k : ℝ) + 1)) /
              Real.sqrt (4 * (k : ℝ) + 1) := by field_simp; ring
        _ ≤ 2 * (4 : ℝ) ^ k * ((2 * (k : ℝ) + 1) * Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1)) /
              Real.sqrt (4 * (k : ℝ) + 1) := by gcongr
        _ = 2 * (2 * (k : ℝ) + 1) * ((4 : ℝ) ^ k / Real.sqrt (4 * (k : ℝ) + 1)) *
              Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1) := by field_simp
    exact hstep.trans (by gcongr)

private lemma centralBinom_upper (n : ℕ) :
    ((2 * n).choose n : ℝ) ≤ (4 : ℝ) ^ n / Real.sqrt (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hbin : ((2 * (k + 1)).choose (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) / ((k : ℝ) + 1) := by
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      rw [eq_div_iff hk1, mul_comm, show 2 * (k + 1) = 2 * k + 2 by omega]
      exact_mod_cast succ_mul_centralBinom_step k
    rw [hbin]
    have h1 : 2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) / ((k : ℝ) + 1) ≤
        2 * (2 * (k : ℝ) + 1) * ((4 : ℝ) ^ k / Real.sqrt (2 * (k : ℝ) + 1)) / ((k : ℝ) + 1) := by
      gcongr
    refine h1.trans ?_
    have hsq : (2 * (k : ℝ) + 1) * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤
        (2 * ((k : ℝ) + 1)) * Real.sqrt (2 * (k : ℝ) + 1) := by
      refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      push_cast; have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith
    rw [pow_succ']
    have hs1 : (0 : ℝ) < Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1) := by positivity
    have hs2 : (0 : ℝ) < Real.sqrt (2 * (k : ℝ) + 1) := by positivity
    have hs3 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hs3 hs1]
    calc 2 * (2 * (k : ℝ) + 1) * ((4 : ℝ) ^ k / Real.sqrt (2 * (k : ℝ) + 1)) *
          Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1)
        = 2 * (4 : ℝ) ^ k * ((2 * (k : ℝ) + 1) * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1)) /
            Real.sqrt (2 * (k : ℝ) + 1) := by field_simp
      _ ≤ 2 * (4 : ℝ) ^ k * ((2 * ((k : ℝ) + 1)) * Real.sqrt (2 * (k : ℝ) + 1)) /
            Real.sqrt (2 * (k : ℝ) + 1) := by gcongr
      _ = 4 * (4 : ℝ) ^ k * ((k : ℝ) + 1) := by field_simp; ring

/-- Explicit uniform upper bound $|c_\ell| \le \sqrt{5\pi} / \ell^2$ valid for every degree
$\ell \ge 1$. -/
theorem abs_reluHarmonicCoeff_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    |reluHarmonicCoeff ℓ| ≤ Real.sqrt (5 * π) / (ℓ : ℝ) ^ 2 := by
  have hpi : 0 < π := Real.pi_pos
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · rw [reluHarmonicCoeff_one, Nat.cast_one, one_pow, div_one, abs_of_nonneg (by positivity)]
    have hle : Real.sqrt (3 * π) ≤ Real.sqrt (5 * π) := Real.sqrt_le_sqrt (by linarith)
    linarith [Real.sqrt_nonneg (3 * π)]
  · rcases Nat.even_or_odd' ℓ with ⟨m, rfl | rfl⟩
    · have hm : 1 ≤ m := by omega
      rw [abs_reluHarmonicCoeff_two_mul hm]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      simp only [show 1 + k = k + 1 by omega, Nat.add_sub_cancel,
        show 2 * (k + 1) - 2 = 2 * k by omega]
      have hbin := centralBinom_upper k
      have hsqrt_le : Real.sqrt (π * (4 * ((k + 1 : ℕ) : ℝ) + 1)) ≤
          Real.sqrt (5 * π) * Real.sqrt (2 * (k : ℝ) + 1) := by
        rw [← Real.sqrt_mul (by positivity)]; refine Real.sqrt_le_sqrt ?_
        push_cast; have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith
      have hnum : Real.sqrt (π * (4 * ((k + 1 : ℕ) : ℝ) + 1)) * ((2 * k).choose k : ℝ) ≤
          Real.sqrt (5 * π) * (4 : ℝ) ^ k := by
        calc Real.sqrt (π * (4 * ((k + 1 : ℕ) : ℝ) + 1)) * ((2 * k).choose k : ℝ)
            ≤ (Real.sqrt (5 * π) * Real.sqrt (2 * (k : ℝ) + 1)) *
                ((4 : ℝ) ^ k / Real.sqrt (2 * (k : ℝ) + 1)) :=
              mul_le_mul hsqrt_le hbin (Nat.cast_nonneg _) (by positivity)
          _ = Real.sqrt (5 * π) * (4 : ℝ) ^ k := by
              have hs : Real.sqrt (2 * (k : ℝ) + 1) ≠ 0 := by positivity
              field_simp
      have hden_le : 4 * (4 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) ^ 2 ≤
          (2 : ℝ) ^ (2 * (k + 1)) * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) := by
        have hpow' : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (4 : ℝ) ^ k := by
          rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ']
        rw [hpow']
        have hk1 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have h4k : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
        nlinarith
      calc Real.sqrt (π * (4 * ((k + 1 : ℕ) : ℝ) + 1)) * ((2 * k).choose k : ℝ) /
            ((2 : ℝ) ^ (2 * (k + 1)) * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))
          ≤ (Real.sqrt (5 * π) * (4 : ℝ) ^ k) /
              ((2 : ℝ) ^ (2 * (k + 1)) * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) := by gcongr
        _ ≤ (Real.sqrt (5 * π) * (4 : ℝ) ^ k) / (4 * (4 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) ^ 2) := by
            gcongr
        _ = Real.sqrt (5 * π) / ((2 * (k + 1) : ℕ) : ℝ) ^ 2 := by
            have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
            have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            push_cast; field_simp; ring
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, reluHarmonicCoeff_two_mul_add_three, abs_zero]
      positivity

/-- Existence of a positive constant $C > 0$ such that $|c_\ell| \le C / \ell^2$ for all
$\ell \ge 1$. -/
theorem exists_upper_bound_abs_reluHarmonicCoeff :
    ∃ C > 0, ∀ ℓ : ℕ, 1 ≤ ℓ → |reluHarmonicCoeff ℓ| ≤ C / (ℓ : ℝ) ^ 2 := by
  have hpi : 0 < π := Real.pi_pos
  exact ⟨Real.sqrt (5 * π), by positivity, fun ℓ hℓ ↦ abs_reluHarmonicCoeff_le hℓ⟩

/-- Explicit quadratic lower bound $\frac{\sqrt{\pi} / 2}{(2m)^2} \le |c_{2m}|$ along all nonzero
even spherical harmonic degrees $\ell = 2m$ ($m \ge 1$). -/
theorem le_abs_reluHarmonicCoeff_two_mul {m : ℕ} (hm : 1 ≤ m) :
    (Real.sqrt π / 2) / (2 * (m : ℝ)) ^ 2 ≤ |reluHarmonicCoeff (2 * m)| := by
  have hpi : 0 < π := Real.pi_pos
  rw [abs_reluHarmonicCoeff_two_mul hm]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [show 1 + k = k + 1 by omega, Nat.add_sub_cancel,
    show 2 * (k + 1) - 2 = 2 * k by omega]
  have hbin := centralBinom_lower k
  have hsqrt_ge : Real.sqrt π * Real.sqrt (4 * (k : ℝ) + 1) ≤
      Real.sqrt (π * (4 * ((k + 1 : ℕ) : ℝ) + 1)) := by
    rw [Real.sqrt_mul hpi.le]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    push_cast; linarith
  have hnum : Real.sqrt π * (4 : ℝ) ^ k ≤
      Real.sqrt (π * (4 * ((k + 1 : ℕ) : ℝ) + 1)) * ((2 * k).choose k : ℝ) := by
    calc Real.sqrt π * (4 : ℝ) ^ k
        = (Real.sqrt π * Real.sqrt (4 * (k : ℝ) + 1)) *
            ((4 : ℝ) ^ k / Real.sqrt (4 * (k : ℝ) + 1)) := by
          have hs : Real.sqrt (4 * (k : ℝ) + 1) ≠ 0 := by positivity
          field_simp
      _ ≤ Real.sqrt (π * (4 * ((k + 1 : ℕ) : ℝ) + 1)) * ((2 * k).choose k : ℝ) :=
          mul_le_mul hsqrt_ge hbin (by positivity) (Real.sqrt_nonneg _)
  have hden : (2 : ℝ) ^ (2 * (k + 1)) * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) ≤
      8 * (4 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) ^ 2 := by
    have hpow : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (4 : ℝ) ^ k := by
      rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ']
    rw [hpow]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h4k : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
    have hquad : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) ≤
        2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    nlinarith
  calc (Real.sqrt π / 2) / (2 * ((k + 1 : ℕ) : ℝ)) ^ 2
      = (Real.sqrt π * (4 : ℝ) ^ k) / (8 * (4 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) ^ 2) := by
        have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp; ring
    _ ≤ (Real.sqrt π * (4 : ℝ) ^ k) /
          ((2 : ℝ) ^ (2 * (k + 1)) * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) := by gcongr
    _ ≤ Real.sqrt (π * (4 * ((k + 1 : ℕ) : ℝ) + 1)) * ((2 * k).choose k : ℝ) /
          ((2 : ℝ) ^ (2 * (k + 1)) * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) := by gcongr

/-- Existence of a positive constant $c > 0$ such that $c / (2m)^2 \le |c_{2m}|$ for all
$m \ge 1$. -/
theorem exists_lower_bound_abs_reluHarmonicCoeff_two_mul :
    ∃ c > 0, ∀ m : ℕ, 1 ≤ m → c / (2 * (m : ℝ)) ^ 2 ≤ |reluHarmonicCoeff (2 * m)| := by
  have hpi : 0 < π := Real.pi_pos
  exact ⟨Real.sqrt π / 2, by positivity, fun m hm ↦ le_abs_reluHarmonicCoeff_two_mul hm⟩

/-- Big-$O$ decay $c_\ell = O(\ell^{-2})$ of the zonal ReLU harmonic coefficients as
$\ell \to \infty$. -/
theorem isBigO_reluHarmonicCoeff :
    reluHarmonicCoeff =O[Filter.atTop] (fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 2)⁻¹) := by
  refine IsBigO.of_bound (Real.sqrt (5 * π)) (eventually_atTop.mpr ⟨1, fun ℓ hℓ ↦ ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (ℓ : ℝ))), ← div_eq_mul_inv]
  exact abs_reluHarmonicCoeff_le hℓ

/-- Sharp asymptotic equivalence $|c_{2m}| = \Theta(m^{-2})$ along nonzero even spherical harmonic
degrees as $m \to \infty$. -/
theorem isTheta_abs_reluHarmonicCoeff_even :
    (fun m : ℕ ↦ |reluHarmonicCoeff (2 * m)|) =Θ[Filter.atTop]
      (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := by
  refine IsBigO.antisymm ?_ ?_
  · refine IsBigO.of_bound (Real.sqrt (5 * π) / 4) (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (m : ℝ)))]
    have h := abs_reluHarmonicCoeff_le (show 1 ≤ 2 * m by omega)
    calc |reluHarmonicCoeff (2 * m)|
        ≤ Real.sqrt (5 * π) / ((2 * m : ℕ) : ℝ) ^ 2 := h
      _ = Real.sqrt (5 * π) / 4 * ((m : ℝ) ^ 2)⁻¹ := by push_cast; ring
  · refine IsBigO.of_bound (8 / Real.sqrt π) (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (m : ℝ))),
      Real.norm_eq_abs, abs_abs]
    have h := le_abs_reluHarmonicCoeff_two_mul hm
    have hpi : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    have h1 : Real.sqrt π / 8 * ((m : ℝ) ^ 2)⁻¹ ≤ |reluHarmonicCoeff (2 * m)| := by
      calc Real.sqrt π / 8 * ((m : ℝ) ^ 2)⁻¹
          = (Real.sqrt π / 2) / (2 * (m : ℝ)) ^ 2 := by ring
        _ ≤ |reluHarmonicCoeff (2 * m)| := h
    calc ((m : ℝ) ^ 2)⁻¹
        = (8 / Real.sqrt π) * (Real.sqrt π / 8 * ((m : ℝ) ^ 2)⁻¹) := by field_simp
      _ ≤ (8 / Real.sqrt π) * |reluHarmonicCoeff (2 * m)| := by gcongr

/-- Convergence $c_\ell \to 0$ of the zonal ReLU harmonic coefficients as $\ell \to \infty$. -/
theorem tendsto_reluHarmonicCoeff_zero :
    Filter.Tendsto reluHarmonicCoeff Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (5 * π) / ε)
  refine ⟨max N 1, fun ℓ hℓ ↦ ?_⟩
  have hℓ1 : 1 ≤ ℓ := le_trans (le_max_right N 1) hℓ
  have hℓN : (N : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hℓ
  have hgt : Real.sqrt (5 * π) / ε < (ℓ : ℝ) := lt_of_lt_of_le hN hℓN
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hsq : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
    nlinarith
  rw [Real.dist_eq, sub_zero]
  calc |reluHarmonicCoeff ℓ|
      ≤ Real.sqrt (5 * π) / (ℓ : ℝ) ^ 2 := abs_reluHarmonicCoeff_le hℓ1
    _ ≤ Real.sqrt (5 * π) / (ℓ : ℝ) := by gcongr
    _ < ε := (div_lt_iff₀ hℓ_pos).mpr (by rw [div_lt_iff₀ hε] at hgt; linarith)

private lemma pow_six_div_sixteen_le_four_pow {m : ℕ} (hm : 5 ≤ m) :
    (m : ℝ) ^ 6 / 16 ≤ (4 : ℝ) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hstep : (((5 + (k + 1) : ℕ) : ℝ) ^ 6) / 16 ≤ 4 * ((((5 + k : ℕ) : ℝ) ^ 6) / 16) := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hdiff : 0 ≤ 4 * ((5 : ℝ) + k) ^ 6 - ((6 : ℝ) + k) ^ 6 := by
        have : 4 * ((5 : ℝ) + k) ^ 6 - ((6 : ℝ) + k) ^ 6 =
            3 * (k : ℝ) ^ 6 + 84 * (k : ℝ) ^ 5 + 960 * (k : ℝ) ^ 4 + 5680 * (k : ℝ) ^ 3 +
              18060 * (k : ℝ) ^ 2 + 28344 * (k : ℝ) + 15844 := by ring
        rw [this]; positivity
      push_cast; linarith
    calc (((5 + (k + 1) : ℕ) : ℝ) ^ 6) / 16
        ≤ 4 * ((((5 + k : ℕ) : ℝ) ^ 6) / 16) := hstep
      _ ≤ 4 * (4 : ℝ) ^ (5 + k) := by linarith
      _ = (4 : ℝ) ^ (5 + (k + 1)) := by rw [← add_assoc, pow_succ']

/-- Disproof of the exponential decay bound $c_\ell = O(\ell^{5 / 2} / 2^\ell)$ as
$\ell \to \infty$. -/
theorem not_isBigO_reluHarmonicCoeff_exp :
    ¬ (reluHarmonicCoeff =O[Filter.atTop] fun ℓ : ℕ ↦ (ℓ : ℝ) ^ (5 / 2 : ℝ) / (2 : ℝ) ^ ℓ) := by
  intro hO
  obtain ⟨C, hC_pos, hC⟩ := isBigO_iff'.mp hO
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  have hpi : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  obtain ⟨M, hM⟩ := exists_nat_gt (1024 * C / Real.sqrt π)
  let m : ℕ := max (max N 5) M
  have hmN : N ≤ 2 * m := le_trans (le_trans (le_max_left N 5) (le_max_left _ M)) (by omega)
  have hm5 : 5 ≤ m := le_trans (le_max_right N 5) (le_max_left _ M)
  have hm1 : 1 ≤ m := by omega
  have hmM : 1024 * C / Real.sqrt π < (m : ℝ) :=
    lt_of_lt_of_le hM (by exact_mod_cast le_max_right (max N 5) M)
  have hbd := hN (2 * m) hmN
  have hrhs_nn : 0 ≤ (((2 * m : ℕ) : ℝ) ^ (5 / 2 : ℝ) / (2 : ℝ) ^ (2 * m)) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrhs_nn] at hbd
  have hlow := le_abs_reluHarmonicCoeff_two_mul hm1
  have hrpow : (((2 * m : ℕ) : ℝ) ^ (5 / 2 : ℝ)) ≤ (((2 * m : ℕ) : ℝ) ^ (3 : ℕ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ 2 * m by omega)) (by norm_num)
  have hcomb : (Real.sqrt π / 2) / (2 * (m : ℝ)) ^ 2 ≤
      C * ((2 * (m : ℝ)) ^ 3 / (4 : ℝ) ^ m) := by
    calc (Real.sqrt π / 2) / (2 * (m : ℝ)) ^ 2
        ≤ |reluHarmonicCoeff (2 * m)| := hlow
      _ ≤ C * (((2 * m : ℕ) : ℝ) ^ (5 / 2 : ℝ) / (2 : ℝ) ^ (2 * m)) := hbd
      _ ≤ C * (((2 * m : ℕ) : ℝ) ^ (3 : ℕ) / (2 : ℝ) ^ (2 * m)) := by gcongr
      _ = C * ((2 * (m : ℝ)) ^ 3 / (4 : ℝ) ^ m) := by
          rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]; push_cast; rfl
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h4m_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have h4m_le : (4 : ℝ) ^ m ≤ (64 * C / Real.sqrt π) * (m : ℝ) ^ 5 := by
    have hmul :
        (Real.sqrt π / 2) * (4 : ℝ) ^ m ≤ C * (2 * (m : ℝ)) ^ 3 * (2 * (m : ℝ)) ^ 2 := by
      have hm2_pos : (0 : ℝ) < (2 * (m : ℝ)) ^ 2 := by positivity
      rwa [div_le_iff₀ hm2_pos, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ h4m_pos] at hcomb
    rw [div_mul_eq_mul_div, le_div_iff₀ hpi]
    have h32 : C * (2 * (m : ℝ)) ^ 3 * (2 * (m : ℝ)) ^ 2 = 32 * C * (m : ℝ) ^ 5 := by ring
    have hcomm : (Real.sqrt π / 2) * (4 : ℝ) ^ m = (4 : ℝ) ^ m * Real.sqrt π / 2 := by ring
    linarith
  have hdeg6 : (m : ℝ) ^ 6 / 16 ≤ (64 * C / Real.sqrt π) * (m : ℝ) ^ 5 :=
    (pow_six_div_sixteen_le_four_pow hm5).trans h4m_le
  have hm5_pos : (0 : ℝ) < (m : ℝ) ^ 5 := by positivity
  have hlin : (m : ℝ) ≤ 1024 * C / Real.sqrt π := by
    have h1 : (m : ℝ) / 16 * (m : ℝ) ^ 5 ≤ (64 * C / Real.sqrt π) * (m : ℝ) ^ 5 := by
      simpa [pow_succ', mul_div_right_comm] using hdeg6
    have h2 : (m : ℝ) / 16 ≤ 64 * C / Real.sqrt π := le_of_mul_le_mul_right h1 hm5_pos
    have h1024 : 16 * (64 * C / Real.sqrt π) = 1024 * C / Real.sqrt π := by ring
    linarith
  linarith

end Papers.arxiv_2508_17323
