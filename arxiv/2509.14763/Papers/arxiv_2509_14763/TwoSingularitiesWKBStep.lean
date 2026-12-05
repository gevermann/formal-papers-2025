module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14763.TwoSingularitiesWKB

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# WKB Operator Cancellation and Positive-Branch Defect Identity (`arXiv:2509.14763`, Section 5)

Proves the exact holomorphic WKB operator reduction (`tsWKBGen_eq`, `tsWKBGen_step_eq`), the
pole-free 8-term closed form (`tsK2_closed_form`) eliminating the leading `(χ_0 - z)^{-m}`
singularity via `tsAmp_succ_succ`, `tsZ_ode`, `deriv_tsP2_mul_add_tsA1Tilde`, and `tsP2A0Sub`,
the conjugate-paired decomposition `tsCompDefect_eq_add_conj_tsDPlus` and `tsDPlus_eq_wkb_add_rem`,
and the Taylor bound `exists_tsJtilde_coeff_bound`.
-/

public section

noncomputable section

open Complex Filter Finset Function Metric Set Topology
open scoped NNReal Real

namespace Papers.arxiv_2509_14763

/-! ### Factorial and `tsWHalf` lower-bound helpers -/

/-- Lower bound `(√π / 2) * √(N + 1) * N! ≤ Γ(N + 3/2)` for all `N : ℕ`. -/
theorem sqrt_mul_factorial_le_gamma_add_three_halves (N : ℕ) :
    (Real.sqrt Real.pi / 2) * Real.sqrt ((N : ℝ) + 1) * (N.factorial : ℝ) ≤
      Real.Gamma ((N : ℝ) + 3 / 2) := by
  have hsq : Real.pi * ((N : ℝ) + 1) * (N.factorial : ℝ) ^ 2 ≤
      4 * Real.Gamma ((N : ℝ) + 3 / 2) ^ 2 := by
    induction N with
    | zero =>
      simp only [Nat.cast_zero, zero_add, mul_one, Nat.factorial_zero, Nat.cast_one, one_pow]
      have hg32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
        rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
          Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
      rw [hg32]
      nlinarith [Real.sq_sqrt Real.pi_pos.le]
    | succ k ih =>
      have hk_pos : (0 : ℝ) < (k : ℝ) + 3 / 2 := by positivity
      have hsh : (((k + 1 : ℕ) : ℝ) + 3 / 2) = ((k : ℝ) + 3 / 2) + 1 := by push_cast; ring
      rw [hsh, Real.Gamma_add_one hk_pos.ne', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      have hstep : ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1) ≤ ((k : ℝ) + 3 / 2) ^ 2 := by nlinarith
      calc
        Real.pi * ((k : ℝ) + 1 + 1) * (((k : ℝ) + 1) * (k.factorial : ℝ)) ^ 2
          = (((k : ℝ) + 1 + 1) * ((k : ℝ) + 1)) *
              (Real.pi * ((k : ℝ) + 1) * (k.factorial : ℝ) ^ 2) := by ring
        _ ≤ ((k : ℝ) + 3 / 2) ^ 2 * (Real.pi * ((k : ℝ) + 1) * (k.factorial : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
        _ ≤ ((k : ℝ) + 3 / 2) ^ 2 * (4 * Real.Gamma ((k : ℝ) + 3 / 2) ^ 2) :=
            mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ = 4 * (((k : ℝ) + 3 / 2) * Real.Gamma ((k : ℝ) + 3 / 2)) ^ 2 := by ring
  have hlhs_nn : 0 ≤ (Real.sqrt Real.pi / 2) * Real.sqrt ((N : ℝ) + 1) * (N.factorial : ℝ) := by
    positivity
  have hrhs_nn : 0 ≤ Real.Gamma ((N : ℝ) + 3 / 2) :=
    (Real.Gamma_pos_of_pos (by positivity)).le
  have hlhs_sq : ((Real.sqrt Real.pi / 2) * Real.sqrt ((N : ℝ) + 1) * (N.factorial : ℝ)) ^ 2 =
      Real.pi * ((N : ℝ) + 1) * (N.factorial : ℝ) ^ 2 / 4 := by
    have h1 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have h2 : Real.sqrt ((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
    calc
      ((Real.sqrt Real.pi / 2) * Real.sqrt ((N : ℝ) + 1) * (N.factorial : ℝ)) ^ 2
        = (Real.sqrt Real.pi ^ 2) * (Real.sqrt ((N : ℝ) + 1) ^ 2) *
            (N.factorial : ℝ) ^ 2 / 4 := by ring
      _ = Real.pi * ((N : ℝ) + 1) * (N.factorial : ℝ) ^ 2 / 4 := by rw [h1, h2]
  nlinarith

/-- Comparison `√(m + j) * (m + j - 1)! / ((j + 1)! * ‖χ_0‖^{m + j + 1}) ≤ (2 / √π) * tsWHalf`
for all `m ≥ 1` and `j : ℕ`. -/
theorem sqrt_mul_factorial_sub_one_le_tsWHalf {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c)
    {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    Real.sqrt ((m + j : ℕ) : ℝ) *
        (((m + j - 1).factorial : ℝ) /
          (((j + 1).factorial : ℝ) * ‖tsSingulant₀ b c‖ ^ (m + j + 1))) ≤
      (2 / Real.sqrt Real.pi) * tsWHalf b c m j := by
  have hR₀ : 0 < ‖tsSingulant₀ b c‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb hc)
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hden_pos : 0 < ((j + 1).factorial : ℝ) * ‖tsSingulant₀ b c‖ ^ (m + j + 1) := by positivity
  have hN := sqrt_mul_factorial_le_gamma_add_three_halves (m + j - 1)
  have hm1 : ((m + j - 1 : ℕ) : ℝ) + 1 = ((m + j : ℕ) : ℝ) := by
    exact_mod_cast (show m + j - 1 + 1 = m + j by omega)
  have hm32 : ((m + j - 1 : ℕ) : ℝ) + 3 / 2 = ((m + j : ℕ) : ℝ) + 1 / 2 := by linarith
  rw [hm1, hm32] at hN
  rw [tsWHalf_def]
  have hmul : Real.sqrt ((m + j : ℕ) : ℝ) * ((m + j - 1).factorial : ℝ) ≤
      (2 / Real.sqrt Real.pi) * Real.Gamma (((m + j : ℕ) : ℝ) + 1 / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsp]
    linarith
  exact (mul_div_assoc _ _ _).symm.trans_le
    ((div_le_div_of_nonneg_right hmul hden_pos.le).trans_eq (mul_div_assoc _ _ _))

/-- Comparison `(m + j - 1)! / ((j + 1)! * ‖χ_0‖^{m + j + 1}) ≤ (2 / √π) * tsWHalf` for `m ≥ 1`. -/
theorem factorial_sub_one_le_tsWHalf {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c)
    {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (((m + j - 1).factorial : ℝ) /
        (((j + 1).factorial : ℝ) * ‖tsSingulant₀ b c‖ ^ (m + j + 1))) ≤
      (2 / Real.sqrt Real.pi) * tsWHalf b c m j := by
  have hsq1 : (1 : ℝ) ≤ Real.sqrt ((m + j : ℕ) : ℝ) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((m + j : ℕ) : ℝ) := Real.sqrt_le_sqrt (Nat.one_le_cast.mpr (by omega))
  exact (le_mul_of_one_le_left (by positivity) hsq1).trans
    (sqrt_mul_factorial_sub_one_le_tsWHalf hb hc hm j)

/-- Geometric series bound `1 / ‖χ_0‖^j ≤ (2 * ‖χ_0‖^{m + 1} / √π) * tsWHalf b c m j`
for `m ≥ 2`. -/
theorem inv_pow_le_tsWHalf {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c) {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    1 / ‖tsSingulant₀ b c‖ ^ j ≤
      (2 * ‖tsSingulant₀ b c‖ ^ (m + 1) / Real.sqrt Real.pi) * tsWHalf b c m j := by
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb hc)
  have hfac : (((j + 1).factorial : ℕ) : ℝ) ≤ ((m + j - 1).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have h1 : 1 / ‖χ₀‖ ^ (m + j + 1) ≤
      ((m + j - 1).factorial : ℝ) / ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1)) := by
    have hjf : (0 : ℝ) < (((j + 1).factorial : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ (pow_pos hR₀ _) (mul_pos hjf (pow_pos hR₀ _))]
    linarith [mul_le_mul_of_nonneg_right hfac (pow_nonneg hR₀.le (m + j + 1))]
  calc
    1 / ‖χ₀‖ ^ j = ‖χ₀‖ ^ (m + 1) * (1 / ‖χ₀‖ ^ (m + j + 1)) := by
      have hp : ‖χ₀‖ ^ (m + j + 1) = ‖χ₀‖ ^ (m + 1) * ‖χ₀‖ ^ j := by
        rw [← pow_add, show m + 1 + j = m + j + 1 by omega]
      rw [hp]; field_simp [hR₀.ne']
    _ ≤ ‖χ₀‖ ^ (m + 1) *
          (((m + j - 1).factorial : ℝ) /
            ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ ‖χ₀‖ ^ (m + 1) * ((2 / Real.sqrt Real.pi) * tsWHalf b c m j) :=
        mul_le_mul_of_nonneg_left (factorial_sub_one_le_tsWHalf hb hc (by omega) j) (by positivity)
    _ = (2 * ‖χ₀‖ ^ (m + 1) / Real.sqrt Real.pi) * tsWHalf b c m j := by ring

/-- Monotone ratio `(m + j₁)! / (j₁ + 1)! ≤ (m + j₂)! / (j₂ + 1)!` for `m ≥ 1` and `j₁ ≤ j₂`. -/
theorem factorial_add_div_succ_mono {m : ℕ} (hm : 1 ≤ m) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    ((m + j₁).factorial : ℝ) / (((j₁ + 1).factorial : ℝ)) ≤
      ((m + j₂).factorial : ℝ) / (((j₂ + 1).factorial : ℝ)) := by
  induction j₂, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine ih.trans ?_
    have hnum : (m + (k + 1)).factorial = (m + k + 1) * (m + k).factorial := by
      rw [show m + (k + 1) = (m + k) + 1 by omega, Nat.factorial_succ]
    have hden : (k + 1 + 1).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ _
    rw [hnum, hden, Nat.cast_mul, Nat.cast_mul]
    have hkf : (0 : ℝ) < (((k + 1).factorial : ℕ) : ℝ) := by positivity
    have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hkf (mul_pos hk2 hkf)]
    have hcmp : ((k + 2 : ℕ) : ℝ) ≤ ((m + k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg ((m + k).factorial))) hkf.le
    linarith

/-- Uniform `1 / m^2` comparison `(m - 1)! ≤ (2 / m^2) * ((m + j)! / (j + 1)!)` for all `m ≥ 2` and
`j ≥ 1`. -/
theorem factorial_sub_one_le_div_sq {m j : ℕ} (hm : 2 ≤ m) (hj : 1 ≤ j) :
    ((m - 1).factorial : ℝ) ≤
      (2 / (m : ℝ) ^ 2) * (((m + j).factorial : ℝ) / (((j + 1).factorial : ℝ))) := by
  have h1 := factorial_add_div_succ_mono (by omega : 1 ≤ m) hj
  have hbase : ((m - 1).factorial : ℝ) ≤
      (2 / (m : ℝ) ^ 2) * (((m + 1).factorial : ℝ) / (((1 + 1).factorial : ℝ))) := by
    have hfac : (m + 1).factorial = (m + 1) * m * (m - 1).factorial := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [Nat.factorial_succ, hm_eq, Nat.factorial_succ]
      rw [← hm_eq]; ring
    have hd2 : ((1 + 1).factorial : ℝ) = 2 := by norm_num
    rw [hfac, hd2, Nat.cast_mul, Nat.cast_mul]
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    have hm_le : (m : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul := mul_le_mul_of_nonneg_right hm_le (Nat.cast_nonneg ((m - 1).factorial))
    linarith
  exact hbase.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

/-- Uniform `1 / m^2` comparison `(m - 2)! ≤ (2 / m^2) * ((m + j)! / (j + 1)!)` for all `m ≥ 3` and
all `j : ℕ`. -/
theorem factorial_sub_two_le_div_sq {m : ℕ} (hm : 3 ≤ m) (j : ℕ) :
    ((m - 2).factorial : ℝ) ≤
      (2 / (m : ℝ) ^ 2) * (((m + j).factorial : ℝ) / (((j + 1).factorial : ℝ))) := by
  have h0 := factorial_add_div_succ_mono (by omega : 1 ≤ m) (Nat.zero_le j)
  have hbase : ((m - 2).factorial : ℝ) ≤
      (2 / (m : ℝ) ^ 2) * (((m + 0).factorial : ℝ) / (((0 + 1).factorial : ℝ))) := by
    simp only [Nat.add_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one]
    have hfac : m.factorial = m * (m - 1) * (m - 2).factorial := by
      have hm1 : m = (m - 1) + 1 := by omega
      have hm2 : m - 1 = (m - 2) + 1 := by omega
      conv_lhs => rw [hm1, Nat.factorial_succ, hm2, Nat.factorial_succ]
      rw [← hm2, ← hm1]; ring
    rw [hfac, Nat.cast_mul, Nat.cast_mul]
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
    have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hm1_eq]
    have hcmp : (m : ℝ) ^ 2 ≤ 2 * ((m : ℝ) * ((m : ℝ) - 1)) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcmp (Nat.cast_nonneg ((m - 2).factorial))
    linarith
  exact hbase.trans (mul_le_mul_of_nonneg_left h0 (by positivity))

/-! ### Auxiliary kernels `tsQ0`, `tsJtilde`, `tsWKBGen`, `tsK2`, `tsUPlusBL`, and `tsDPlus` -/

/-- Shifted zeroth-order operator kernel `Q_0(z) = P_2(z) A_0(z) + ω_1 P_2(z) Ψ(z)` vanishing at
`z = 0`. -/
def tsQ0 (b c : ℝ) (z : ℂ) : ℂ :=
  tsP2 b c z * tsA0 b c z + (tsEigenvalue b c 1 : ℂ) * (tsP2 b c z * tsPsi b c z)

/-- Pole-free subleading WKB combination `J̃(z) = Ã_1 P_2 Z - P_2 Z / (\bar{χ}_0 - z) + P_2 K_W` at
`z = χ_0`. -/
def tsJtilde (b c : ℝ) (z : ℂ) : ℂ :=
  tsA1Tilde b c z * (tsP2 b c z * tsZ b c z) -
    (tsP2 b c z * tsZ b c z) / (starRingEnd ℂ (tsSingulant₀ b c) - z) +
    tsP2 b c z * tsKW b c z

/-- Pure outer WKB generating function
`W_n(z) = P_2(z) ((Z (χ_0 - z)^{-(n-1)})' - K_W (χ_0 - z)^{-(n-1)})`. -/
def tsWKBGen (b c : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  tsP2 b c z *
    (deriv (fun w ↦ tsZ b c w * (tsSingulant₀ b c - w) ^ (-(((n - 1 : ℕ) : ℤ)))) z -
      tsKW b c z * (tsSingulant₀ b c - z) ^ (-(((n - 1 : ℕ) : ℤ))))

/-- Second-subleading WKB defect kernel `K_2(z)` multiplying `(χ_0 - z)^{-(m - 2)}`. -/
def tsK2 (b c : ℝ) (z : ℂ) : ℂ :=
  -(1 / 16 : ℂ) * (tsP2 b c z * tsZ b c z) / (tsSingulant₀ b c - z) ^ 2 +
    deriv (tsJtilde b c) z + tsA1Tilde b c z * tsJtilde b c z -
    tsQ0 b c z * tsKW b c z

/-- Pure boundary-layer Taylor summand of `tsUPlus b c n k`. -/
def tsUPlusBL (b c : ℝ) (n k : ℕ) : ℂ :=
  if k = 0 then 0
  else
    (tsAlpha2 b c / (k : ℂ)) * (((n - 1 : ℕ) : ℝ) * tsAmp n : ℂ) *
      ((Real.Gamma (n + k) / (Real.Gamma n * k.factorial) : ℝ) : ℂ) /
      tsSingulant₀ b c ^ (n + k)

/-- Positive-branch (`χ_0`) linear defect sequence `tsDPlus b c m j` (`m ≥ 3`). -/
def tsDPlus (b c : ℝ) (m j : ℕ) : ℂ :=
  tsTaylorCoeff (tsYPlusGen b c m) j -
    (((j + 2 : ℕ) : ℂ) * tsTaylorCoeff (tsYPlusGen b c (m - 1)) (j + 1) +
      (∑ r ∈ Finset.range (j + 1),
        tsA1TildeCoeff b c r * tsTaylorCoeff (tsYPlusGen b c (m - 1)) (j - r)) +
      (∑ r ∈ Finset.range (j + 1),
        tsTaylorCoeff (tsQ0 b c) r * tsUPlus b c (m - 1) (j - r + 1)) -
      tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0 * tsPCoeff b c (j + 1))

/-- Non-WKB boundary-layer and constant-subtraction remainder `tsBLRem b c m j` (`m ≥ 3`). -/
def tsBLRem (b c : ℝ) (m j : ℕ) : ℂ :=
  -((tsAmp m : ℂ) * tsAlpha2 b c * ((m - 1 : ℕ) : ℂ) / tsSingulant₀ b c ^ m) *
      tsTaylorCoeff (tsP2 b c) (j + 1) +
    ((tsAmp (m - 1) : ℂ) * tsAlpha2 b c * ((m - 2 : ℕ) : ℂ) / tsSingulant₀ b c ^ (m - 1)) *
      (tsTaylorCoeff (deriv (tsP2 b c)) (j + 1) +
        tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsP2 b c z) (j + 1)) +
    (tsAmp (m - 1) : ℂ) * (tsKW b c 0 / tsSingulant₀ b c ^ (m - 2)) *
      tsTaylorCoeff (tsQ0 b c) (j + 1) -
    (∑ r ∈ Finset.range (j + 1),
      tsTaylorCoeff (tsQ0 b c) r * tsUPlusBL b c (m - 1) (j - r + 1)) +
    tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0 * tsPCoeff b c (j + 1)

theorem tsQ0_def (b c : ℝ) (z : ℂ) :
    tsQ0 b c z =
      tsP2 b c z * tsA0 b c z + (tsEigenvalue b c 1 : ℂ) * (tsP2 b c z * tsPsi b c z) := by
  rw [tsQ0]

theorem tsJtilde_def (b c : ℝ) (z : ℂ) :
    tsJtilde b c z =
      tsA1Tilde b c z * (tsP2 b c z * tsZ b c z) -
        (tsP2 b c z * tsZ b c z) / (starRingEnd ℂ (tsSingulant₀ b c) - z) +
        tsP2 b c z * tsKW b c z := by
  rw [tsJtilde]

theorem tsWKBGen_def (b c : ℝ) (n : ℕ) (z : ℂ) :
    tsWKBGen b c n z =
      tsP2 b c z *
        (deriv (fun w ↦ tsZ b c w * (tsSingulant₀ b c - w) ^ (-(((n - 1 : ℕ) : ℤ)))) z -
          tsKW b c z * (tsSingulant₀ b c - z) ^ (-(((n - 1 : ℕ) : ℤ)))) := by
  rw [tsWKBGen]

theorem tsK2_def (b c : ℝ) (z : ℂ) :
    tsK2 b c z =
      -(1 / 16 : ℂ) * (tsP2 b c z * tsZ b c z) / (tsSingulant₀ b c - z) ^ 2 +
        deriv (tsJtilde b c) z + tsA1Tilde b c z * tsJtilde b c z -
        tsQ0 b c z * tsKW b c z := by
  rw [tsK2]

theorem tsUPlusBL_def (b c : ℝ) (n k : ℕ) :
    tsUPlusBL b c n k =
      if k = 0 then 0
      else
        (tsAlpha2 b c / (k : ℂ)) * (((n - 1 : ℕ) : ℝ) * tsAmp n : ℂ) *
          ((Real.Gamma (n + k) / (Real.Gamma n * k.factorial) : ℝ) : ℂ) /
          tsSingulant₀ b c ^ (n + k) := by
  rw [tsUPlusBL]

theorem tsDPlus_def (b c : ℝ) (m j : ℕ) :
    tsDPlus b c m j =
      tsTaylorCoeff (tsYPlusGen b c m) j -
        (((j + 2 : ℕ) : ℂ) * tsTaylorCoeff (tsYPlusGen b c (m - 1)) (j + 1) +
          (∑ r ∈ Finset.range (j + 1),
            tsA1TildeCoeff b c r * tsTaylorCoeff (tsYPlusGen b c (m - 1)) (j - r)) +
          (∑ r ∈ Finset.range (j + 1),
            tsTaylorCoeff (tsQ0 b c) r * tsUPlus b c (m - 1) (j - r + 1)) -
          tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0 * tsPCoeff b c (j + 1)) := by
  rw [tsDPlus]

theorem tsBLRem_def (b c : ℝ) (m j : ℕ) :
    tsBLRem b c m j =
      -((tsAmp m : ℂ) * tsAlpha2 b c * ((m - 1 : ℕ) : ℂ) / tsSingulant₀ b c ^ m) *
          tsTaylorCoeff (tsP2 b c) (j + 1) +
        ((tsAmp (m - 1) : ℂ) * tsAlpha2 b c * ((m - 2 : ℕ) : ℂ) / tsSingulant₀ b c ^ (m - 1)) *
          (tsTaylorCoeff (deriv (tsP2 b c)) (j + 1) +
            tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsP2 b c z) (j + 1)) +
        (tsAmp (m - 1) : ℂ) * (tsKW b c 0 / tsSingulant₀ b c ^ (m - 2)) *
          tsTaylorCoeff (tsQ0 b c) (j + 1) -
        (∑ r ∈ Finset.range (j + 1),
          tsTaylorCoeff (tsQ0 b c) r * tsUPlusBL b c (m - 1) (j - r + 1)) +
        tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0 * tsPCoeff b c (j + 1) := by
  rw [tsBLRem]

/-! ### Holomorphicity, conjugation symmetries, and polynomial convolution helpers -/

theorem differentiableOn_tsQ0 {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    DifferentiableOn ℂ (tsQ0 b c) (tsShrunkPacMan b c) := by
  rw [funext (tsQ0_def b c)]
  exact ((differentiableOn_tsP2 b c _).mul (differentiableOn_tsA0 hb hc)).add
    (((differentiableOn_tsP2 b c _).mul (differentiableOn_tsPsi hb hc)).const_mul _)

theorem tsTaylorCoeff_tsQ0 {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (r : ℕ) :
    tsTaylorCoeff (tsQ0 b c) r =
      tsA0Coeff b c r + (tsEigenvalue b c 1 : ℂ) * tsPCoeff b c r := by
  have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  have hPA0 : AnalyticAt ℂ (fun z ↦ tsP2 b c z * tsA0 b c z) 0 :=
    ((differentiableOn_tsP2 b c _).mul (differentiableOn_tsA0 hb hc)).analyticAt hpac
  have hPPsi : AnalyticAt ℂ (fun z ↦ tsP2 b c z * tsPsi b c z) 0 :=
    ((differentiableOn_tsP2 b c _).mul (differentiableOn_tsPsi hb hc)).analyticAt hpac
  have hwPPsi : AnalyticAt ℂ (fun z ↦ (tsEigenvalue b c 1 : ℂ) * (tsP2 b c z * tsPsi b c z)) 0 :=
    analyticAt_const.mul hPPsi
  rw [funext (tsQ0_def b c), tsTaylorCoeff_add hPA0 hwPPsi r,
    tsTaylorCoeff_const_mul _ hPPsi r, ← tsA0Coeff_def, ← tsPCoeff_def]

theorem tsQ0_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : tsQ0 b c 0 = 0 := by
  rw [← tsTaylorCoeff_zero_idx (tsQ0 b c), tsTaylorCoeff_tsQ0 hb hc 0,
    tsEigenvalue_one_eq_neg_tsA0Coeff hb hc, tsPCoeff_def, tsTaylorCoeff_zero_idx,
    tsP2_def, tsPsi_zero hb hc]
  simp

theorem exists_tsQ0_coeff_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_Q0 > 0, ∀ r : ℕ,
      ‖tsTaylorCoeff (tsQ0 b c) r‖ ≤ C_Q0 / ‖tsSingulant₀ b c‖ ^ r := by
  obtain ⟨C_A0, hCA0_pos, hCA0⟩ := exists_tsA0Coeff_bound hb hc
  obtain ⟨C_P, hCP_pos, hCP⟩ := exists_tsPCoeff_bound hb hc
  have hR₀ : 0 < ‖tsSingulant₀ b c‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb.ne' hc)
  refine ⟨C_A0 + ‖(tsEigenvalue b c 1 : ℂ)‖ * C_P + 1, by positivity, fun r ↦ ?_⟩
  rw [tsTaylorCoeff_tsQ0 hb hc r]
  have hp : ‖tsPCoeff b c r‖ ≤ C_P / ‖tsSingulant₀ b c‖ ^ r := by
    have hsq : 1 ≤ Real.sqrt ((r : ℝ) + 1) := by
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((r : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) r])
    exact (hCP r).trans (div_le_div_of_nonneg_left hCP_pos.le (pow_pos hR₀ r)
      (le_mul_of_one_le_left (pow_nonneg hR₀.le r) hsq))
  have hn := norm_add_le (tsA0Coeff b c r) ((tsEigenvalue b c 1 : ℂ) * tsPCoeff b c r)
  rw [norm_mul] at hn
  have hm := mul_le_mul_of_nonneg_left hp (norm_nonneg (tsEigenvalue b c 1 : ℂ))
  have ha0 := hCA0 r
  have hsum : C_A0 / ‖tsSingulant₀ b c‖ ^ r +
      ‖(tsEigenvalue b c 1 : ℂ)‖ * (C_P / ‖tsSingulant₀ b c‖ ^ r) ≤
      (C_A0 + ‖(tsEigenvalue b c 1 : ℂ)‖ * C_P + 1) / ‖tsSingulant₀ b c‖ ^ r := by
    have heq : C_A0 / ‖tsSingulant₀ b c‖ ^ r +
        ‖(tsEigenvalue b c 1 : ℂ)‖ * (C_P / ‖tsSingulant₀ b c‖ ^ r) =
        (C_A0 + ‖(tsEigenvalue b c 1 : ℂ)‖ * C_P) / ‖tsSingulant₀ b c‖ ^ r := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hR₀.le r)
  linarith

theorem tsPCoeff_im_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (r : ℕ) :
    (tsPCoeff b c r).im = 0 := by
  rw [tsPCoeff_def]
  exact tsTaylorCoeff_im_zero_of_conj (isOpen_tsShrunkPacMan hb hc) (zero_mem_tsShrunkPacMan hb hc)
    (fun _ hz ↦ conj_mem_tsShrunkPacMan hz)
    ((differentiableOn_tsP2 b c _).mul (differentiableOn_tsPsi hb hc))
    (fun z hz ↦ by simp [tsP2_conj, tsPsi_conj hb hc hz]) r

theorem tsQ0_conj {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c) (hz : z ∈ tsShrunkPacMan b c) :
    tsQ0 b c (starRingEnd ℂ z) = starRingEnd ℂ (tsQ0 b c z) := by
  have hX := tsInvSingulant_conj hb hc (tsShrunkPacMan_subset hb hc hz)
  have hS : tsS b c (starRingEnd ℂ (tsInvSingulant b c z)) =
      starRingEnd ℂ (tsS b c (tsInvSingulant b c z)) := by simp [tsS_def]
  have hD : tsD b c (starRingEnd ℂ (tsInvSingulant b c z)) =
      starRingEnd ℂ (tsD b c (tsInvSingulant b c z)) := by simp [tsD_def]
  have hA0_c : tsA0 b c (starRingEnd ℂ z) = starRingEnd ℂ (tsA0 b c z) := by
    rw [tsA0_def, tsA0_def, tsXoZ_conj hb hc hz, hX, hS, hD]
    simp [map_ofNat]
  rw [tsQ0_def, tsQ0_def, tsP2_conj, hA0_c, tsPsi_conj hb hc hz]
  simp

theorem tsQ0_taylorCoeff_im_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (r : ℕ) :
    (tsTaylorCoeff (tsQ0 b c) r).im = 0 :=
  tsTaylorCoeff_im_zero_of_conj (isOpen_tsShrunkPacMan hb hc) (zero_mem_tsShrunkPacMan hb hc)
    (fun _ hz ↦ conj_mem_tsShrunkPacMan hz) (differentiableOn_tsQ0 hb hc)
    (fun _ hz ↦ tsQ0_conj hb hc hz) r

theorem tsA1TildeCoeff_im_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (r : ℕ) :
    (tsA1TildeCoeff b c r).im = 0 := by
  rw [tsA1TildeCoeff_def]
  refine tsTaylorCoeff_im_zero_of_conj (isOpen_tsShrunkPacMan hb hc) (zero_mem_tsShrunkPacMan hb hc)
    (fun _ hz ↦ conj_mem_tsShrunkPacMan hz) (differentiableOn_tsA1Tilde hb hc)
    (fun z hz ↦ ?_) r
  have hds_c : dslope (tsPsi b c) 0 (starRingEnd ℂ z) =
      starRingEnd ℂ (dslope (tsPsi b c) 0 z) := by
    rcases eq_or_ne z 0 with rfl | hz0
    · simp only [map_zero, dslope_same]
      have h1 : deriv (tsPsi b c) 0 = tsTaylorCoeff (tsPsi b c) 1 := by
        simp [tsTaylorCoeff_def, iteratedDeriv_succ]
      rw [h1]
      exact (Complex.conj_eq_iff_im.mpr (tsTaylorCoeff_im_zero_of_conj
        (isOpen_tsShrunkPacMan hb hc) (zero_mem_tsShrunkPacMan hb hc)
        (fun _ hw ↦ conj_mem_tsShrunkPacMan hw) (differentiableOn_tsPsi hb hc)
        (fun _ hw ↦ tsPsi_conj hb hc hw) 1)).symm
    · have hcz0 : starRingEnd ℂ z ≠ 0 := star_ne_zero.mpr hz0
      rw [dslope_of_ne _ hcz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
        tsPsi_conj hb hc hz, tsPsi_zero hb hc]
      simp
  have hX := tsInvSingulant_conj hb hc (tsShrunkPacMan_subset hb hc hz)
  have hS : tsS b c (starRingEnd ℂ (tsInvSingulant b c z)) =
      starRingEnd ℂ (tsS b c (tsInvSingulant b c z)) := by simp [tsS_def]
  have hD : tsD b c (starRingEnd ℂ (tsInvSingulant b c z)) =
      starRingEnd ℂ (tsD b c (tsInvSingulant b c z)) := by simp [tsD_def]
  rw [tsA1Tilde_def, tsA1Tilde_def, tsA1_def, tsA1_def, hds_c, hX, hS, hD]
  simp only [map_add, map_sub, map_div₀, map_mul, map_pow, map_one, map_ofNat,
    Complex.conj_ofReal, Complex.conj_conj]
  ring

theorem differentiableOn_tsJtilde {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    DifferentiableOn ℂ (tsJtilde b c) (tsShrunkPacMan b c) := by
  rw [funext (tsJtilde_def b c)]
  have hPZ : DifferentiableOn ℂ (fun z ↦ tsP2 b c z * tsZ b c z) (tsShrunkPacMan b c) :=
    (differentiableOn_tsP2 b c _).mul (differentiableOn_tsZ hb hc)
  have hdiv : DifferentiableOn ℂ
      (fun z ↦ (tsP2 b c z * tsZ b c z) / (starRingEnd ℂ (tsSingulant₀ b c) - z))
      (tsShrunkPacMan b c) :=
    hPZ.div ((differentiableOn_const _).sub differentiableOn_id)
      fun z hz ↦ (tsSub_chi0_ne_zero hb hc hz).2
  exact (((differentiableOn_tsA1Tilde hb hc).mul hPZ).sub hdiv).add
    ((differentiableOn_tsP2 b c _).mul (differentiableOn_tsKW hb hc))

theorem differentiableOn_tsWKBGen {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    DifferentiableOn ℂ (tsWKBGen b c n) (tsShrunkPacMan b c) := by
  rw [funext (tsWKBGen_def b c n)]
  have hpow : DifferentiableOn ℂ
      (fun w ↦ (tsSingulant₀ b c - w) ^ (-(((n - 1 : ℕ) : ℤ)))) (tsShrunkPacMan b c) :=
    fun z hz ↦ (((differentiableAt_const _).sub differentiableAt_id).zpow
      (Or.inl (tsSub_chi0_ne_zero hb hc hz).1)).differentiableWithinAt
  have hd : DifferentiableOn ℂ
      (deriv (fun w ↦ tsZ b c w * (tsSingulant₀ b c - w) ^ (-(((n - 1 : ℕ) : ℤ)))))
      (tsShrunkPacMan b c) := fun z hz ↦
    ((((differentiableOn_tsZ hb hc).mul hpow).analyticAt
      ((isOpen_tsShrunkPacMan hb hc).mem_nhds hz)).deriv).differentiableAt.differentiableWithinAt
  exact (differentiableOn_tsP2 b c _).mul (hd.sub ((differentiableOn_tsKW hb hc).mul hpow))

theorem deriv_tsP2_mul_tsZ {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {z : ℂ} (hz : z ∈ tsShrunkPacMan b c) :
    deriv (fun w ↦ tsP2 b c w * tsZ b c w) z =
      -tsA1Tilde b c z * (tsP2 b c z * tsZ b c z) := by
  have hd_Z : DifferentiableAt ℂ (tsZ b c) z :=
    (differentiableOn_tsZ hb hc).differentiableAt ((isOpen_tsShrunkPacMan hb hc).mem_nhds hz)
  have hint := deriv_tsP2_mul_add_tsA1Tilde hb hc hz hd_Z
  rw [tsZ_ode hb hc hz, mul_zero] at hint
  linear_combination hint

/-- Drop the `1 / √(k + 1)` factor from a `tsA1TildeCoeff` bound. -/
theorem tsA1Tilde_plain_bound {b c C_A1 : ℝ} (hb : b ≠ 0) (hc : 0 < c) (hCA1_pos : 0 < C_A1)
    (hCA1 : ∀ k : ℕ,
      ‖tsA1TildeCoeff b c k‖ ≤ C_A1 / (Real.sqrt ((k : ℝ) + 1) * ‖tsSingulant₀ b c‖ ^ k))
    (k : ℕ) :
    ‖tsTaylorCoeff (tsA1Tilde b c) k‖ ≤ C_A1 / ‖tsSingulant₀ b c‖ ^ k := by
  have hR₀ : 0 < ‖tsSingulant₀ b c‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb hc)
  rw [← tsA1TildeCoeff_def]
  have hsq : 1 ≤ Real.sqrt ((k : ℝ) + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact (hCA1 k).trans (div_le_div_of_nonneg_left hCA1_pos.le (pow_pos hR₀ k)
    (le_mul_of_one_le_left (pow_nonneg hR₀.le k) hsq))

/-- Degree-1 polynomial Taylor convolution bound. -/
theorem taylorCoeff_deg1_mul_bound {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (c₀ c₁ : ℂ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hg_bd : ∀ k : ℕ, ‖tsTaylorCoeff g k‖ ≤ C / R ^ k) (r : ℕ) :
    ‖tsTaylorCoeff (fun z ↦ (c₀ + c₁ * z) * g z) r‖ ≤
      ((‖c₀‖ + ‖c₁‖ * R) * C) / R ^ r := by
  have hzg : AnalyticAt ℂ (fun z ↦ z * g z) 0 := analyticAt_id.mul hg
  have hf1 : AnalyticAt ℂ (fun z ↦ c₀ * g z) 0 := analyticAt_const.mul hg
  have hf2 : AnalyticAt ℂ (fun z ↦ c₁ * (z * g z)) 0 := analyticAt_const.mul hzg
  have heq : (fun z ↦ (c₀ + c₁ * z) * g z) = fun z ↦ c₀ * g z + c₁ * (z * g z) := by
    ext z; ring
  rw [heq, tsTaylorCoeff_add hf1 hf2 r, tsTaylorCoeff_const_mul _ hg r,
    tsTaylorCoeff_const_mul _ hzg r]
  rcases r with _ | n
  · simp only [pow_zero, div_one, tsTaylorCoeff_zero_idx, zero_mul, mul_zero, add_zero, norm_mul]
    have h0 := hg_bd 0
    rw [pow_zero, div_one, tsTaylorCoeff_zero_idx] at h0
    exact (mul_le_mul_of_nonneg_left h0 (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg (norm_nonneg c₁) hR.le]) hC)
  · rw [tsTaylorCoeff_mul_id hg n]
    have ht := norm_add_le (c₀ * tsTaylorCoeff g (n + 1)) (c₁ * tsTaylorCoeff g n)
    rw [norm_mul, norm_mul] at ht
    have h1 := mul_le_mul_of_nonneg_left (hg_bd (n + 1)) (norm_nonneg c₀)
    have h2 := mul_le_mul_of_nonneg_left (hg_bd n) (norm_nonneg c₁)
    have hcomb : ‖c₀‖ * (C / R ^ (n + 1)) + ‖c₁‖ * (C / R ^ n) =
        ((‖c₀‖ + ‖c₁‖ * R) * C) / R ^ (n + 1) := by
      rw [pow_succ]; field_simp [hR.ne']
    linarith

/-- Quadratic `tsP2` Taylor convolution bound. -/
theorem taylorCoeff_tsP2_mul_bound {b c C : ℝ} (hb : b ≠ 0) (hc : 0 < c) (hC : 0 ≤ C)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hg_bd : ∀ k : ℕ, ‖tsTaylorCoeff g k‖ ≤ C / ‖tsSingulant₀ b c‖ ^ k) (r : ℕ) :
    ‖tsTaylorCoeff (fun z ↦ tsP2 b c z * g z) r‖ ≤ (6 * C) / ‖tsSingulant₀ b c‖ ^ r := by
  obtain ⟨hP2_coeff, hP2_vanish⟩ := tsP2_taylorCoeff_bound_and_vanish hb hc
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb hc)
  have hP2_an : AnalyticAt ℂ (tsP2 b c) 0 :=
    (differentiableOn_tsP2 b c Set.univ).analyticAt Filter.univ_mem
  rw [tsTaylorCoeff_mul hP2_an hg r]
  refine (norm_sum_le _ _).trans ?_
  have ht_k : ∀ k ∈ Finset.range (r + 1),
      ‖tsTaylorCoeff (tsP2 b c) k * tsTaylorCoeff g (r - k)‖ ≤
        (if k ≤ 2 then (2 * C) / ‖χ₀‖ ^ r else 0) := by
    intro k hk
    have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk2 : k ≤ 2
    · simp only [hk2, ↓reduceIte]; rw [norm_mul]
      exact (mul_le_mul (hP2_coeff k) (hg_bd (r - k)) (norm_nonneg _)
        (by positivity)).trans_eq (by
        have hp : ‖χ₀‖ ^ k * ‖χ₀‖ ^ (r - k) = ‖χ₀‖ ^ r := by
          rw [← pow_add, Nat.add_sub_of_le hk_le]
        field_simp [hR₀.ne']; rw [← hp]; ring)
    · simp only [hk2, ↓reduceIte]; rw [hP2_vanish k (by omega), zero_mul, norm_zero]
  refine (Finset.sum_le_sum ht_k).trans ?_
  rw [← Finset.sum_filter]
  have hsub : (Finset.range (r + 1)).filter (· ≤ 2) ⊆ Finset.range 3 := by
    intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
    (by simp [Finset.sum_const]; ring)

/-! ### Exact WKB algebraic reductions (`tsWKBGen_eq`, `tsWKBGen_step_eq`, `tsK2_closed_form`) -/

/-- Exact decomposition `W_n(z) = n * (P_2 Z) * (χ_0 - z)^{-n} - J̃(z) * (χ_0 - z)^{-(n - 1)}` for
all `n ≥ 2` on `tsShrunkPacMan b c`. -/
theorem tsWKBGen_eq {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n)
    {z : ℂ} (hz : z ∈ tsShrunkPacMan b c) :
    tsWKBGen b c n z =
      (n : ℂ) * (tsP2 b c z * tsZ b c z) * (tsSingulant₀ b c - z) ^ (-((n : ℤ))) -
        tsJtilde b c z * (tsSingulant₀ b c - z) ^ (-(((n - 1 : ℕ) : ℤ))) := by
  set χ₀ := tsSingulant₀ b c
  obtain ⟨hd1, _⟩ := tsSub_chi0_ne_zero hb hc hz
  have hd_Z : DifferentiableAt ℂ (tsZ b c) z :=
    (differentiableOn_tsZ hb hc).differentiableAt ((isOpen_tsShrunkPacMan hb hc).mem_nhds hz)
  have hd_pow : HasDerivAt (fun w ↦ (χ₀ - w) ^ (-(((n - 1 : ℕ) : ℤ))))
      (((n - 1 : ℕ) : ℂ) * (χ₀ - z) ^ (-((n : ℤ)))) z := by
    have hsub : HasDerivAt (fun w : ℂ ↦ χ₀ - w) (-1) z :=
      ((hasDerivAt_const z χ₀).sub (hasDerivAt_id' z)).congr_deriv (by ring)
    have hzpow := (hasDerivAt_zpow (-(((n - 1 : ℕ) : ℤ))) (χ₀ - z) (Or.inl hd1)).comp z hsub
    refine hzpow.congr_deriv ?_
    rw [show -(((n - 1 : ℕ) : ℤ)) - 1 = -((n : ℤ)) by omega]; push_cast; ring
  have hd_prod : deriv (fun w ↦ tsZ b c w * (χ₀ - w) ^ (-(((n - 1 : ℕ) : ℤ)))) z =
      deriv (tsZ b c) z * (χ₀ - z) ^ (-(((n - 1 : ℕ) : ℤ))) +
        tsZ b c z * (((n - 1 : ℕ) : ℂ) * (χ₀ - z) ^ (-((n : ℤ)))) :=
    (hd_Z.hasDerivAt.mul hd_pow).deriv
  have hdz_eq : deriv (tsZ b c) z = -tsA1 b c z * tsZ b c z := by
    linear_combination tsZ_ode hb hc hz
  have hA1_eq : tsA1 b c z = tsA1Tilde b c z - 1 / (χ₀ - z) - 1 / (starRingEnd ℂ χ₀ - z) := by
    rw [tsA1Tilde_def]; ring
  have hpow_step : (χ₀ - z)⁻¹ * (χ₀ - z) ^ (-(((n - 1 : ℕ) : ℤ))) = (χ₀ - z) ^ (-((n : ℤ))) := by
    rw [← zpow_neg_one, ← zpow_add₀ hd1, show (-1 : ℤ) + -(((n - 1 : ℕ) : ℤ)) = -((n : ℤ)) by omega]
  have hn_cast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
    exact_mod_cast (show (n - 1) + 1 = n by omega)
  have hχ' : tsSingulant₀ b c = χ₀ := rfl
  rw [tsWKBGen_def, tsJtilde_def, hχ', hd_prod, hdz_eq, hA1_eq, one_div (χ₀ - z)]
  linear_combination
    (tsP2 b c z * tsZ b c z) * hpow_step +
      (tsP2 b c z * tsZ b c z) * (χ₀ - z) ^ (-((n : ℤ))) * hn_cast

/-- One-step transport reduction eliminating `(χ_0 - z)^{-m}` identically for all `m ≥ 3`. -/
theorem tsWKBGen_step_eq {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {m : ℕ} (hm : 3 ≤ m)
    {z : ℂ} (hz : z ∈ tsShrunkPacMan b c) :
    (tsAmp m : ℂ) * tsWKBGen b c m z -
        (tsAmp (m - 1) : ℂ) *
          (deriv (tsWKBGen b c (m - 1)) z + tsA1Tilde b c z * tsWKBGen b c (m - 1) z +
            tsQ0 b c z * (tsKW b c z * (tsSingulant₀ b c - z) ^ (-(((m - 2 : ℕ) : ℤ))))) =
      (tsAmp (m - 1) : ℂ) *
        (-(15 / (16 * (m : ℂ))) * tsJtilde b c z *
            (tsSingulant₀ b c - z) ^ (-(((m - 1 : ℕ) : ℤ))) +
          tsK2 b c z * (tsSingulant₀ b c - z) ^ (-(((m - 2 : ℕ) : ℤ)))) := by
  set χ₀ := tsSingulant₀ b c
  have hpac_z := (isOpen_tsShrunkPacMan hb hc).mem_nhds hz
  obtain ⟨hd1, _⟩ := tsSub_chi0_ne_zero hb hc hz
  have hamp : (tsAmp m : ℂ) =
      ((((m - 2 : ℕ) : ℂ) + 15 / (16 * (m : ℂ))) * (tsAmp (m - 1) : ℂ)) := by
    have h := congr_arg Complex.ofReal (tsAmp_succ_succ (m - 2))
    rw [show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega] at h
    push_cast at h
    exact h
  have hev_W : tsWKBGen b c (m - 1) =ᶠ[𝓝 z] fun w ↦
      (((m - 1 : ℕ) : ℂ) * (tsP2 b c w * tsZ b c w)) * (χ₀ - w) ^ (-(((m - 1 : ℕ) : ℤ))) -
        tsJtilde b c w * (χ₀ - w) ^ (-(((m - 2 : ℕ) : ℤ))) := by
    filter_upwards [hpac_z] with w hw
    rw [tsWKBGen_eq hb hc (by omega : 2 ≤ m - 1) hw, show m - 1 - 1 = m - 2 by omega]
  have hd_PZ : HasDerivAt (fun w ↦ tsP2 b c w * tsZ b c w)
      (-tsA1Tilde b c z * (tsP2 b c z * tsZ b c z)) z := by
    have hd := ((differentiableOn_tsP2 b c _).mul (differentiableOn_tsZ hb hc)).differentiableAt
      hpac_z
    exact (deriv_tsP2_mul_tsZ hb hc hz) ▸ hd.hasDerivAt
  have hd_Jt : DifferentiableAt ℂ (tsJtilde b c) z :=
    (differentiableOn_tsJtilde hb hc).differentiableAt hpac_z
  have hd_pm1 : HasDerivAt (fun w ↦ (χ₀ - w) ^ (-(((m - 1 : ℕ) : ℤ))))
      (((m - 1 : ℕ) : ℂ) * (χ₀ - z) ^ (-((m : ℤ)))) z := by
    have hsub : HasDerivAt (fun w : ℂ ↦ χ₀ - w) (-1) z :=
      ((hasDerivAt_const z χ₀).sub (hasDerivAt_id' z)).congr_deriv (by ring)
    have hzpow := (hasDerivAt_zpow (-(((m - 1 : ℕ) : ℤ))) (χ₀ - z) (Or.inl hd1)).comp z hsub
    refine hzpow.congr_deriv ?_
    rw [show -(((m - 1 : ℕ) : ℤ)) - 1 = -((m : ℤ)) by omega]; push_cast; ring
  have hd_pm2 : HasDerivAt (fun w ↦ (χ₀ - w) ^ (-(((m - 2 : ℕ) : ℤ))))
      (((m - 2 : ℕ) : ℂ) * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) z := by
    have hsub : HasDerivAt (fun w : ℂ ↦ χ₀ - w) (-1) z :=
      ((hasDerivAt_const z χ₀).sub (hasDerivAt_id' z)).congr_deriv (by ring)
    have hzpow := (hasDerivAt_zpow (-(((m - 2 : ℕ) : ℤ))) (χ₀ - z) (Or.inl hd1)).comp z hsub
    refine hzpow.congr_deriv ?_
    rw [show -(((m - 2 : ℕ) : ℤ)) - 1 = -(((m - 1 : ℕ) : ℤ)) by omega]; push_cast; ring
  have hd_W : deriv (tsWKBGen b c (m - 1)) z =
      (((m - 1 : ℕ) : ℂ) * (-tsA1Tilde b c z * (tsP2 b c z * tsZ b c z))) *
          (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ))) +
        (((m - 1 : ℕ) : ℂ) * (tsP2 b c z * tsZ b c z)) *
          (((m - 1 : ℕ) : ℂ) * (χ₀ - z) ^ (-((m : ℤ)))) -
        (deriv (tsJtilde b c) z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ))) +
          tsJtilde b c z * (((m - 2 : ℕ) : ℂ) * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ))))) := by
    rw [hev_W.deriv_eq]
    exact (((hd_PZ.const_mul ((m - 1 : ℕ) : ℂ)).mul hd_pm1).sub (hd_Jt.hasDerivAt.mul hd_pm2)).deriv
  have hpow2 : (χ₀ - z) ^ (-((2 : ℤ))) * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ))) =
      (χ₀ - z) ^ (-((m : ℤ))) := by
    rw [← zpow_add₀ hd1, show (-2 : ℤ) + -(((m - 2 : ℕ) : ℤ)) = -((m : ℤ)) by omega]
  have hdiv_sq : (tsP2 b c z * tsZ b c z) / (χ₀ - z) ^ 2 * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ))) =
      (tsP2 b c z * tsZ b c z) * (χ₀ - z) ^ (-((m : ℤ))) := by
    rw [div_eq_mul_inv, show ((χ₀ - z) ^ 2)⁻¹ = (χ₀ - z) ^ (-((2 : ℤ))) by simp, mul_assoc, hpow2]
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnum_id : (((m - 2 : ℕ) : ℂ) + 15 / (16 * (m : ℂ))) * (m : ℂ) - ((m - 1 : ℕ) : ℂ) ^ 2 =
      -(1 / 16 : ℂ) := by
    have hm1 : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hm2 : ((m - 2 : ℕ) : ℂ) = (m : ℂ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]
    rw [hm1, hm2]; field_simp [hm_ne]; ring
  have hχ' : tsSingulant₀ b c = χ₀ := rfl
  rw [hamp, tsWKBGen_eq hb hc (by omega : 2 ≤ m) hz, hd_W,
    tsWKBGen_eq hb hc (by omega : 2 ≤ m - 1) hz, tsK2_def, hχ']
  linear_combination
    (tsAmp (m - 1) : ℂ) * (tsP2 b c z * tsZ b c z) * (χ₀ - z) ^ (-((m : ℤ))) * hnum_id +
      (tsAmp (m - 1) : ℂ) * (1 / 16 : ℂ) * hdiv_sq

/-- Exact pole-free 8-term closed form of `tsK2 b c z` on `tsShrunkPacMan b c`. -/
theorem tsK2_closed_form {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {z : ℂ} (hz : z ∈ tsShrunkPacMan b c) :
    tsK2 b c z =
      deriv (tsA1Tilde b c) z * (tsP2 b c z * tsZ b c z) -
        (tsP2 b c z * tsZ b c z) / (starRingEnd ℂ (tsSingulant₀ b c) - z) ^ 2 +
        dslope (fun w ↦ -tsP2 b c w * tsKW b c w - tsAlpha2 b c * tsP2 b c w * tsA1 b c w) 0 z +
        (((1 - starRingEnd ℂ (tsSingulant₀ b c) / tsSingulant₀ b c) / 16) /
            (starRingEnd ℂ (tsSingulant₀ b c) - z) -
          (tsP2A0Sub b c z + (tsEigenvalue b c 1 : ℂ) * (tsP2 b c z * tsPsi b c z))) *
          tsKW b c z -
        tsAlpha2 b c * ((1 - tsSingulant₀ b c / starRingEnd ℂ (tsSingulant₀ b c)) / 16) /
          (tsSingulant₀ b c * (tsSingulant₀ b c - z)) +
        (((1 - tsSingulant₀ b c / starRingEnd ℂ (tsSingulant₀ b c)) / 16) / tsSingulant₀ b c) *
          tsKW b c z -
        tsZ b c z / (16 * tsSingulant₀ b c * starRingEnd ℂ (tsSingulant₀ b c)) := by
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hχb_ne : starRingEnd ℂ χ₀ ≠ 0 := star_ne_zero.mpr hχ_ne
  obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hz
  have hpac_z := (isOpen_tsShrunkPacMan hb hc).mem_nhds hz
  have hd_A1T : DifferentiableAt ℂ (tsA1Tilde b c) z :=
    (differentiableOn_tsA1Tilde hb hc).differentiableAt hpac_z
  have hd_PZ : HasDerivAt (fun w ↦ tsP2 b c w * tsZ b c w)
      (-tsA1Tilde b c z * (tsP2 b c z * tsZ b c z)) z := by
    have hd := ((differentiableOn_tsP2 b c _).mul (differentiableOn_tsZ hb hc)).differentiableAt
      hpac_z
    exact (deriv_tsP2_mul_tsZ hb hc hz) ▸ hd.hasDerivAt
  have hd_chib : HasDerivAt (fun w : ℂ ↦ starRingEnd ℂ χ₀ - w) (-1) z :=
    ((hasDerivAt_const z (starRingEnd ℂ χ₀)).sub (hasDerivAt_id' z)).congr_deriv (by ring)
  have hd_PKW : DifferentiableAt ℂ (fun w ↦ tsP2 b c w * tsKW b c w) z :=
    ((differentiableOn_tsP2 b c _).mul (differentiableOn_tsKW hb hc)).differentiableAt hpac_z
  have hd_J : deriv (tsJtilde b c) z =
      (deriv (tsA1Tilde b c) z * (tsP2 b c z * tsZ b c z) +
          tsA1Tilde b c z * (-tsA1Tilde b c z * (tsP2 b c z * tsZ b c z))) -
        ((-tsA1Tilde b c z * (tsP2 b c z * tsZ b c z)) * (starRingEnd ℂ χ₀ - z) -
            (tsP2 b c z * tsZ b c z) * (-1)) /
          (starRingEnd ℂ χ₀ - z) ^ 2 +
        deriv (fun w ↦ tsP2 b c w * tsKW b c w) z := by
    rw [funext (tsJtilde_def b c)]
    exact (((hd_A1T.hasDerivAt.mul hd_PZ).sub (hd_PZ.div hd_chib hd2)).add hd_PKW.hasDerivAt).deriv
  set F_ds : ℂ → ℂ := fun w ↦ -tsP2 b c w * tsKW b c w - tsAlpha2 b c * tsP2 b c w * tsA1 b c w
  have hF_zero : F_ds 0 = 0 := by
    dsimp only [F_ds]
    have hP0 : tsP2 b c 0 = 1 := by simp [tsP2_def]
    have hKW0 : tsKW b c 0 = deriv (tsZ b c) 0 := by rw [tsKW_def, dslope_same]
    have hode0 := tsZ_ode hb hc (zero_mem_tsShrunkPacMan hb hc)
    rw [tsZ_zero hb hc] at hode0
    rw [hP0, hKW0]
    linear_combination -hode0
  have hPKW_dslope : deriv (fun w ↦ tsP2 b c w * tsKW b c w) z +
      tsA1Tilde b c z * (tsP2 b c z * tsKW b c z) = dslope F_ds 0 z := by
    set U := tsShrunkPacMan b c
    have hU : IsOpen U := isOpen_tsShrunkPacMan hb hc
    have hpunc : ∀ y ∈ U, y ≠ 0 →
        deriv (fun w ↦ tsP2 b c w * tsKW b c w) y +
          tsA1Tilde b c y * (tsP2 b c y * tsKW b c y) = dslope F_ds 0 y := by
      intro y hy hy_ne
      have hd_KWy : DifferentiableAt ℂ (tsKW b c) y :=
        (differentiableOn_tsKW hb hc).differentiableAt (hU.mem_nhds hy)
      have hint := deriv_tsP2_mul_add_tsA1Tilde hb hc hy hd_KWy
      have hd_lhs : HasDerivAt (fun w ↦ w * tsKW b c w)
          (tsKW b c y + y * deriv (tsKW b c) y) y :=
        ((hasDerivAt_id' y).mul hd_KWy.hasDerivAt).congr_deriv (by ring)
      have hd_Zy : DifferentiableAt ℂ (tsZ b c) y :=
        (differentiableOn_tsZ hb hc).differentiableAt (hU.mem_nhds hy)
      have hd_rhs : HasDerivAt (fun w ↦ tsZ b c w - tsAlpha2 b c) (deriv (tsZ b c) y) y :=
        (hd_Zy.hasDerivAt.sub (hasDerivAt_const y (tsAlpha2 b c))).congr_deriv (by ring)
      rw [funext (mul_tsKW_eq hb hc)] at hd_lhs
      have heq_d := hd_lhs.unique hd_rhs
      have hode_y := tsZ_ode hb hc hy
      have hZy : tsZ b c y = y * tsKW b c y + tsAlpha2 b c := by
        linear_combination -(mul_tsKW_eq hb hc y)
      rw [hZy] at hode_y
      have hy_rel : y * (deriv (tsKW b c) y + tsA1 b c y * tsKW b c y) =
          -tsKW b c y - tsAlpha2 b c * tsA1 b c y := by
        linear_combination heq_d + hode_y
      rw [hint, dslope_of_ne _ hy_ne, slope_def_field, hF_zero]
      dsimp only [F_ds]
      have hmul_P : y * (tsP2 b c y * (deriv (tsKW b c) y + tsA1 b c y * tsKW b c y)) =
          tsP2 b c y * (-tsKW b c y - tsAlpha2 b c * tsA1 b c y) := by
        linear_combination tsP2 b c y * hy_rel
      rw [sub_zero, sub_zero, eq_div_iff hy_ne]
      linear_combination hmul_P
    rcases eq_or_ne z 0 with rfl | hz_ne
    · set G : ℂ → ℂ := fun y ↦
        (deriv (fun w ↦ tsP2 b c w * tsKW b c w) y +
          tsA1Tilde b c y * (tsP2 b c y * tsKW b c y)) - dslope F_ds 0 y
      have hd_PKW_on : DifferentiableOn ℂ (deriv (fun w ↦ tsP2 b c w * tsKW b c w)) U :=
        fun y hy ↦ ((((differentiableOn_tsP2 b c _).mul (differentiableOn_tsKW hb hc)).analyticAt
          (hU.mem_nhds hy)).deriv).differentiableAt.differentiableWithinAt
      have hF_diff : DifferentiableOn ℂ F_ds U :=
        (((differentiableOn_tsP2 b c _).neg.mul (differentiableOn_tsKW hb hc)).sub
          (((differentiableOn_tsP2 b c _).const_mul _).mul (differentiableOn_tsA1 hb hc)))
      have hds_diff : DifferentiableOn ℂ (dslope F_ds 0) U :=
        (Complex.differentiableOn_dslope
          (hU.mem_nhds (zero_mem_tsShrunkPacMan hb hc))).mpr hF_diff
      have hG_cont : ContinuousAt G 0 :=
        (((hd_PKW_on.add ((differentiableOn_tsA1Tilde hb hc).mul
          ((differentiableOn_tsP2 b c _).mul (differentiableOn_tsKW hb hc)))).sub
          hds_diff).differentiableAt (hU.mem_nhds (zero_mem_tsShrunkPacMan hb hc))).continuousAt
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 (zero_mem_tsShrunkPacMan hb hc)
      set seq : ℕ → ℂ := fun n ↦ (((r / 2) / ((n : ℝ) + 1) : ℝ) : ℂ)
      have hseq_tend : Tendsto seq atTop (𝓝 0) := by
        have hreal : Tendsto (fun n : ℕ ↦ (r / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [seq, Function.comp_def, Complex.ofReal_zero] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      have hseq_zero : ∀ n : ℕ, G (seq n) = 0 := by
        intro n
        have hp : 0 < (r / 2) / ((n : ℝ) + 1) := div_pos (half_pos hr) (by positivity)
        have hle : (r / 2) / ((n : ℝ) + 1) ≤ r / 2 :=
          div_le_self (half_pos hr).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hm : seq n ∈ U := hball (by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg hp.le]; linarith)
        exact sub_eq_zero.mpr (hpunc (seq n) hm (Complex.ofReal_ne_zero.mpr hp.ne'))
      exact sub_eq_zero.mp (tendsto_nhds_unique (hG_cont.tendsto.comp hseq_tend)
        (tendsto_const_nhds.congr fun n ↦ (hseq_zero n).symm))
    · exact hpunc z hz hz_ne
  have hQ0_split : tsQ0 b c z =
      (tsP2A0Sub b c z + (tsEigenvalue b c 1 : ℂ) * (tsP2 b c z * tsPsi b c z)) -
        ((1 - χ₀ / starRingEnd ℂ χ₀) / 16) / (χ₀ - z) -
        ((1 - starRingEnd ℂ χ₀ / χ₀) / 16) / (starRingEnd ℂ χ₀ - z) := by
    have hχ' : tsSingulant₀ b c = χ₀ := rfl
    rw [tsQ0_def, tsP2A0Sub_def, hχ']
    have hd1' : χ₀ - z ≠ 0 := hd1
    have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
    field_simp [hd1', hd2']; ring
  have hrat : -(1 / 16 : ℂ) * (tsP2 b c z * tsZ b c z) / (χ₀ - z) ^ 2 +
      (((1 - χ₀ / starRingEnd ℂ χ₀) / 16) / (χ₀ - z)) * tsKW b c z =
      -tsAlpha2 b c * ((1 - χ₀ / starRingEnd ℂ χ₀) / 16) / (χ₀ * (χ₀ - z)) +
        (((1 - χ₀ / starRingEnd ℂ χ₀) / 16) / χ₀) * tsKW b c z -
        tsZ b c z / (16 * χ₀ * starRingEnd ℂ χ₀) := by
    have hZ_rel : tsZ b c z = z * tsKW b c z + tsAlpha2 b c := by
      linear_combination -(mul_tsKW_eq hb hc z)
    have hχ' : tsSingulant₀ b c = χ₀ := rfl
    have hd1' : χ₀ - z ≠ 0 := hd1
    rw [tsP2_def, hχ', hZ_rel]
    generalize tsKW b c z = kw
    generalize tsAlpha2 b c = al
    field_simp [hχ_ne, hχb_ne, hd1']; ring
  have hJ_comb : deriv (tsJtilde b c) z + tsA1Tilde b c z * tsJtilde b c z =
      deriv (tsA1Tilde b c) z * (tsP2 b c z * tsZ b c z) -
        (tsP2 b c z * tsZ b c z) / (starRingEnd ℂ χ₀ - z) ^ 2 + dslope F_ds 0 z := by
    have hχ' : tsSingulant₀ b c = χ₀ := rfl
    have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
    rw [hd_J, tsJtilde_def, hχ']
    have hmid : ((-tsA1Tilde b c z * (tsP2 b c z * tsZ b c z)) * (starRingEnd ℂ χ₀ - z) -
          (tsP2 b c z * tsZ b c z) * (-1)) / (starRingEnd ℂ χ₀ - z) ^ 2 +
        tsA1Tilde b c z * ((tsP2 b c z * tsZ b c z) / (starRingEnd ℂ χ₀ - z)) =
        (tsP2 b c z * tsZ b c z) / (starRingEnd ℂ χ₀ - z) ^ 2 := by
      generalize tsP2 b c z * tsZ b c z = pz
      generalize tsA1Tilde b c z = a1t
      field_simp [hd2']; ring
    linear_combination hPKW_dslope - hmid
  have hχ' : tsSingulant₀ b c = χ₀ := rfl
  rw [tsK2_def, hχ']
  dsimp only [F_ds] at hJ_comb
  linear_combination hJ_comb + hrat - hQ0_split * tsKW b c z

/-! ### Decomposition of `tsCompDefect` into `tsDPlus`, `tsWKBGen_step_eq`, and `tsBLRem` -/

/-- Conjugate-pair decomposition `tsCompDefect b c m j = tsDPlus b c m j + conj (tsDPlus b c m j)`
for all `m ≥ 3`. -/
theorem tsCompDefect_eq_add_conj_tsDPlus {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {m : ℕ} (hm : 3 ≤ m) (j : ℕ) :
    tsCompDefect b c m j = tsDPlus b c m j + starRingEnd ℂ (tsDPlus b c m j) := by
  have hm2 : 2 ≤ m := by omega
  have hm1_2 : 2 ≤ m - 1 := by omega
  rw [tsCompDefect_def, tsDPlus_def,
    tsYComp_eq_add_conj_gen hb hc hm2 j,
    tsYComp_eq_add_conj_gen hb hc hm1_2 (j + 1),
    tsOmegaComp_def, tsOmegaComp_def]
  simp only [show m ≠ 0 by omega, show m ≠ 1 by omega, ↓reduceIte, one_ne_zero]
  rw [tsYComp_eq_add_conj_gen hb hc hm1_2 0]
  have hA1_sum : ∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsYComp b c (m - 1) (j - r) =
      (∑ r ∈ Finset.range (j + 1),
          tsA1TildeCoeff b c r * tsTaylorCoeff (tsYPlusGen b c (m - 1)) (j - r)) +
        starRingEnd ℂ (∑ r ∈ Finset.range (j + 1),
          tsA1TildeCoeff b c r * tsTaylorCoeff (tsYPlusGen b c (m - 1)) (j - r)) := by
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [tsYComp_eq_add_conj_gen hb hc hm1_2 (j - r), map_mul,
      Complex.conj_eq_iff_im.mpr (tsA1TildeCoeff_im_zero hb hc r)]
    ring
  have hQ0_sum : (∑ r ∈ Finset.range (j + 1), tsA0Coeff b c r * tsUComp b c (m - 1) (j - r + 1)) +
      (tsEigenvalue b c 1 : ℂ) *
        ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsUComp b c (m - 1) (j - r + 1) =
      (∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * tsUPlus b c (m - 1) (j - r + 1)) +
        starRingEnd ℂ (∑ r ∈ Finset.range (j + 1),
          tsTaylorCoeff (tsQ0 b c) r * tsUPlus b c (m - 1) (j - r + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [tsTaylorCoeff_tsQ0 hb hc r, map_mul,
      Complex.conj_eq_iff_im.mpr
        (by rw [← tsTaylorCoeff_tsQ0 hb hc r]; exact tsQ0_taylorCoeff_im_zero hb hc r),
      tsUComp_def]
    simp only [show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega, ↓reduceIte]
    ring
  have hP_c : starRingEnd ℂ (tsPCoeff b c (j + 1)) = tsPCoeff b c (j + 1) :=
    Complex.conj_eq_iff_im.mpr (tsPCoeff_im_zero hb hc (j + 1))
  rw [hA1_sum]
  have hrearr : ((j + 2 : ℕ) : ℂ) *
        (tsTaylorCoeff (tsYPlusGen b c (m - 1)) (j + 1) +
          starRingEnd ℂ (tsTaylorCoeff (tsYPlusGen b c (m - 1)) (j + 1))) +
      ((∑ r ∈ Finset.range (j + 1),
          tsA1TildeCoeff b c r * tsTaylorCoeff (tsYPlusGen b c (m - 1)) (j - r)) +
        starRingEnd ℂ (∑ r ∈ Finset.range (j + 1),
          tsA1TildeCoeff b c r * tsTaylorCoeff (tsYPlusGen b c (m - 1)) (j - r))) +
      (∑ r ∈ Finset.range (j + 1), tsA0Coeff b c r * tsUComp b c (m - 1) (j - r + 1)) +
      -(tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0 +
          starRingEnd ℂ (tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0)) * tsPCoeff b c (j + 1) +
      (tsEigenvalue b c 1 : ℂ) *
        ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsUComp b c (m - 1) (j - r + 1) =
      ((j + 2 : ℕ) : ℂ) *
        (tsTaylorCoeff (tsYPlusGen b c (m - 1)) (j + 1) +
          starRingEnd ℂ (tsTaylorCoeff (tsYPlusGen b c (m - 1)) (j + 1))) +
      ((∑ r ∈ Finset.range (j + 1),
          tsA1TildeCoeff b c r * tsTaylorCoeff (tsYPlusGen b c (m - 1)) (j - r)) +
        starRingEnd ℂ (∑ r ∈ Finset.range (j + 1),
          tsA1TildeCoeff b c r * tsTaylorCoeff (tsYPlusGen b c (m - 1)) (j - r))) +
      ((∑ r ∈ Finset.range (j + 1), tsA0Coeff b c r * tsUComp b c (m - 1) (j - r + 1)) +
        (tsEigenvalue b c 1 : ℂ) *
          ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsUComp b c (m - 1) (j - r + 1)) -
      (tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0 +
          starRingEnd ℂ (tsTaylorCoeff (tsYPlusGen b c (m - 1)) 0)) * tsPCoeff b c (j + 1) := by
    ring
  rw [hrearr, hQ0_sum]
  simp only [map_sub, map_add, map_mul, map_natCast, hP_c]
  ring

/-- Exact decomposition of `tsDPlus b c m j` (`m ≥ 3`) into `[z^{j + 1}]` of the pole-cancelled WKB
remainder plus `tsBLRem b c m j`. -/
theorem tsDPlus_eq_wkb_add_rem {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {m : ℕ} (hm : 3 ≤ m) (j : ℕ) :
    tsDPlus b c m j =
      tsTaylorCoeff
        (fun z ↦ (tsAmp (m - 1) : ℂ) *
          (-(15 / (16 * (m : ℂ))) * tsJtilde b c z *
              (tsSingulant₀ b c - z) ^ (-(((m - 1 : ℕ) : ℤ))) +
            tsK2 b c z * (tsSingulant₀ b c - z) ^ (-(((m - 2 : ℕ) : ℤ))))) (j + 1) +
        tsBLRem b c m j := by
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  set c_m : ℂ := (tsAmp m : ℂ) * tsAlpha2 b c * ((m - 1 : ℕ) : ℂ) / χ₀ ^ m
  set c_m1 : ℂ := (tsAmp (m - 1) : ℂ) * tsAlpha2 b c * ((m - 2 : ℕ) : ℂ) / χ₀ ^ (m - 1)
  have hid_an : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
  have hP2_an : AnalyticAt ℂ (tsP2 b c) 0 :=
    (differentiableOn_tsP2 b c Set.univ).analyticAt Filter.univ_mem
  have hYm_an : AnalyticAt ℂ (tsYPlusGen b c m) 0 :=
    (differentiableOn_tsYPlusGen hb hc m).analyticAt hpac
  have hYm1_an : AnalyticAt ℂ (tsYPlusGen b c (m - 1)) 0 :=
    (differentiableOn_tsYPlusGen hb hc (m - 1)).analyticAt hpac
  have hWm_an : AnalyticAt ℂ (tsWKBGen b c m) 0 :=
    (differentiableOn_tsWKBGen hb hc m).analyticAt hpac
  have hWm1_an : AnalyticAt ℂ (tsWKBGen b c (m - 1)) 0 :=
    (differentiableOn_tsWKBGen hb hc (m - 1)).analyticAt hpac
  have hA1T_an : AnalyticAt ℂ (tsA1Tilde b c) 0 :=
    (differentiableOn_tsA1Tilde hb hc).analyticAt hpac
  have hQ0_an : AnalyticAt ℂ (tsQ0 b c) 0 := (differentiableOn_tsQ0 hb hc).analyticAt hpac
  have hKW_an : AnalyticAt ℂ (tsKW b c) 0 := (differentiableOn_tsKW hb hc).analyticAt hpac
  have hpm2_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) 0 :=
    (analyticAt_const.sub hid_an).zpow (by simpa using hχ_ne)
  set F_kw : ℂ → ℂ := fun z ↦ tsKW b c z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))
  have hFkw_an : AnalyticAt ℂ F_kw 0 := hKW_an.mul hpm2_an
  have hev_zYm : (fun z ↦ z * tsYPlusGen b c m z) =ᶠ[𝓝 0]
      fun z ↦ (tsAmp m : ℂ) * tsWKBGen b c m z - c_m * tsP2 b c z := by
    filter_upwards [hpac] with z hz
    rw [mul_id_tsYPlusGen_eq hb hc (by omega : 2 ≤ m) hz, tsWKBGen_def]
    dsimp only [c_m, χ₀]; ring
  have hev_zYm1 : (fun z ↦ z * tsYPlusGen b c (m - 1) z) =ᶠ[𝓝 0]
      fun z ↦ (tsAmp (m - 1) : ℂ) * tsWKBGen b c (m - 1) z - c_m1 * tsP2 b c z := by
    filter_upwards [hpac] with z hz
    rw [mul_id_tsYPlusGen_eq hb hc (by omega : 2 ≤ m - 1) hz, tsWKBGen_def,
      show m - 1 - 1 = m - 2 by omega]
    dsimp only [c_m1, χ₀]; ring
  have hcWm_an : AnalyticAt ℂ (fun z ↦ (tsAmp m : ℂ) * tsWKBGen b c m z) 0 :=
    analyticAt_const.mul hWm_an
  have hcmP_an : AnalyticAt ℂ (fun z ↦ c_m * tsP2 b c z) 0 := analyticAt_const.mul hP2_an
  have hcWm1_an : AnalyticAt ℂ (fun z ↦ (tsAmp (m - 1) : ℂ) * tsWKBGen b c (m - 1) z) 0 :=
    analyticAt_const.mul hWm1_an
  have hcm1P_an : AnalyticAt ℂ (fun z ↦ c_m1 * tsP2 b c z) 0 := analyticAt_const.mul hP2_an
  -- 1. `tsTaylorCoeff (tsYPlusGen m) j`
  have h1 : tsTaylorCoeff (tsYPlusGen b c m) j =
      (tsAmp m : ℂ) * tsTaylorCoeff (tsWKBGen b c m) (j + 1) -
        c_m * tsTaylorCoeff (tsP2 b c) (j + 1) := by
    rw [← tsTaylorCoeff_mul_id hYm_an j, tsTaylorCoeff_congr_nhds hev_zYm,
      tsTaylorCoeff_sub hcWm_an hcmP_an (j + 1),
      tsTaylorCoeff_const_mul _ hWm_an (j + 1), tsTaylorCoeff_const_mul _ hP2_an (j + 1)]
  -- 2. `(j + 2) * tsTaylorCoeff (tsYPlusGen (m - 1)) (j + 1)`
  have h2 : ((j + 2 : ℕ) : ℂ) * tsTaylorCoeff (tsYPlusGen b c (m - 1)) (j + 1) =
      (tsAmp (m - 1) : ℂ) * tsTaylorCoeff (deriv (tsWKBGen b c (m - 1))) (j + 1) -
        c_m1 * tsTaylorCoeff (deriv (tsP2 b c)) (j + 1) := by
    rw [← tsTaylorCoeff_mul_id hYm1_an (j + 1), tsTaylorCoeff_congr_nhds hev_zYm1,
      show j + 1 + 1 = j + 2 by omega,
      tsTaylorCoeff_sub hcWm1_an hcm1P_an (j + 2),
      tsTaylorCoeff_const_mul _ hWm1_an (j + 2), tsTaylorCoeff_const_mul _ hP2_an (j + 2),
      mul_sub, ← mul_assoc, mul_comm ((j + 2 : ℕ) : ℂ) (tsAmp (m - 1) : ℂ), mul_assoc,
      ← mul_assoc ((j + 2 : ℕ) : ℂ) c_m1, mul_comm ((j + 2 : ℕ) : ℂ) c_m1, mul_assoc,
      show j + 2 = (j + 1) + 1 by omega, ← tsTaylorCoeff_deriv, ← tsTaylorCoeff_deriv]
  -- 3. `∑_{r=0}^j tsA1TildeCoeff r * [z^{j - r}] (tsYPlusGen (m - 1))`
  have h3 : (∑ r ∈ Finset.range (j + 1),
        tsA1TildeCoeff b c r * tsTaylorCoeff (tsYPlusGen b c (m - 1)) (j - r)) =
      (tsAmp (m - 1) : ℂ) *
          tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsWKBGen b c (m - 1) z) (j + 1) -
        c_m1 * tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsP2 b c z) (j + 1) := by
    have haY_an : AnalyticAt ℂ (fun z ↦ tsA1Tilde b c z * tsYPlusGen b c (m - 1) z) 0 :=
      hA1T_an.mul hYm1_an
    have hsum_eq : (∑ r ∈ Finset.range (j + 1),
          tsA1TildeCoeff b c r * tsTaylorCoeff (tsYPlusGen b c (m - 1)) (j - r)) =
        tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsYPlusGen b c (m - 1) z) j := by
      rw [tsTaylorCoeff_mul hA1T_an hYm1_an j]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [tsA1TildeCoeff_def]
    have hev_a : (fun z ↦ z * (tsA1Tilde b c z * tsYPlusGen b c (m - 1) z)) =ᶠ[𝓝 0]
        fun z ↦ (tsAmp (m - 1) : ℂ) * (tsA1Tilde b c z * tsWKBGen b c (m - 1) z) -
          c_m1 * (tsA1Tilde b c z * tsP2 b c z) := by
      filter_upwards [hev_zYm1] with z hz
      calc
        z * (tsA1Tilde b c z * tsYPlusGen b c (m - 1) z)
          = tsA1Tilde b c z * (z * tsYPlusGen b c (m - 1) z) := by ring
        _ = tsA1Tilde b c z * ((tsAmp (m - 1) : ℂ) * tsWKBGen b c (m - 1) z -
              c_m1 * tsP2 b c z) := by rw [hz]
        _ = (tsAmp (m - 1) : ℂ) * (tsA1Tilde b c z * tsWKBGen b c (m - 1) z) -
              c_m1 * (tsA1Tilde b c z * tsP2 b c z) := by ring
    have haW_an : AnalyticAt ℂ (fun z ↦ tsA1Tilde b c z * tsWKBGen b c (m - 1) z) 0 :=
      hA1T_an.mul hWm1_an
    have haP_an : AnalyticAt ℂ (fun z ↦ tsA1Tilde b c z * tsP2 b c z) 0 := hA1T_an.mul hP2_an
    have hcaW_an : AnalyticAt ℂ
        (fun z ↦ (tsAmp (m - 1) : ℂ) * (tsA1Tilde b c z * tsWKBGen b c (m - 1) z)) 0 :=
      analyticAt_const.mul haW_an
    have hcaP_an : AnalyticAt ℂ (fun z ↦ c_m1 * (tsA1Tilde b c z * tsP2 b c z)) 0 :=
      analyticAt_const.mul haP_an
    rw [hsum_eq, ← tsTaylorCoeff_mul_id haY_an j, tsTaylorCoeff_congr_nhds hev_a,
      tsTaylorCoeff_sub hcaW_an hcaP_an (j + 1),
      tsTaylorCoeff_const_mul _ haW_an (j + 1), tsTaylorCoeff_const_mul _ haP_an (j + 1)]
  -- 4. `∑_{r=0}^j [z^r] tsQ0 * tsUPlus (m - 1) (j - r + 1)`
  have h4 : (∑ r ∈ Finset.range (j + 1),
        tsTaylorCoeff (tsQ0 b c) r * tsUPlus b c (m - 1) (j - r + 1)) =
      (tsAmp (m - 1) : ℂ) * tsTaylorCoeff (fun z ↦ tsQ0 b c z * F_kw z) (j + 1) -
        (tsAmp (m - 1) : ℂ) * (tsKW b c 0 / χ₀ ^ (m - 2)) * tsTaylorCoeff (tsQ0 b c) (j + 1) +
        ∑ r ∈ Finset.range (j + 1),
          tsTaylorCoeff (tsQ0 b c) r * tsUPlusBL b c (m - 1) (j - r + 1) := by
    have hup_split : ∀ r ∈ Finset.range (j + 1),
        tsTaylorCoeff (tsQ0 b c) r * tsUPlus b c (m - 1) (j - r + 1) =
          (tsAmp (m - 1) : ℂ) * (tsTaylorCoeff (tsQ0 b c) r * tsTaylorCoeff F_kw (j + 1 - r)) +
            tsTaylorCoeff (tsQ0 b c) r * tsUPlusBL b c (m - 1) (j - r + 1) := by
      intro r hr
      have hr_lt : r < j + 1 := Finset.mem_range.mp hr
      rw [tsUPlus_def, tsUPlusBL_def]
      simp only [Nat.succ_ne_zero, ↓reduceIte, show m - 1 - 1 = m - 2 by omega,
        show j + 1 - r = j - r + 1 by omega]
      dsimp only [F_kw, χ₀]
      ring
    have hmul_Q : tsTaylorCoeff (fun z ↦ tsQ0 b c z * F_kw z) (j + 1) =
        (∑ r ∈ Finset.range (j + 1), tsTaylorCoeff (tsQ0 b c) r * tsTaylorCoeff F_kw (j + 1 - r)) +
          tsTaylorCoeff (tsQ0 b c) (j + 1) * (tsKW b c 0 / χ₀ ^ (m - 2)) := by
      rw [tsTaylorCoeff_mul hQ0_an hFkw_an (j + 1), Finset.sum_range_succ, Nat.sub_self,
        tsTaylorCoeff_zero_idx]
      dsimp only [F_kw]
      simp only [sub_zero, zpow_neg, zpow_natCast, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hup_split, Finset.sum_add_distrib, ← Finset.mul_sum, hmul_Q]
    ring
  -- 5. Combine WKB main terms via `tsWKBGen_step_eq`
  have hwkb_comb : (tsAmp m : ℂ) * tsTaylorCoeff (tsWKBGen b c m) (j + 1) -
      ((tsAmp (m - 1) : ℂ) * tsTaylorCoeff (deriv (tsWKBGen b c (m - 1))) (j + 1) +
        (tsAmp (m - 1) : ℂ) *
          tsTaylorCoeff (fun z ↦ tsA1Tilde b c z * tsWKBGen b c (m - 1) z) (j + 1) +
        (tsAmp (m - 1) : ℂ) * tsTaylorCoeff (fun z ↦ tsQ0 b c z * F_kw z) (j + 1)) =
      tsTaylorCoeff
        (fun z ↦ (tsAmp (m - 1) : ℂ) *
          (-(15 / (16 * (m : ℂ))) * tsJtilde b c z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ))) +
            tsK2 b c z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ))))) (j + 1) := by
    set S_sub : ℂ → ℂ := fun z ↦
      deriv (tsWKBGen b c (m - 1)) z + tsA1Tilde b c z * tsWKBGen b c (m - 1) z +
        tsQ0 b c z * F_kw z
    have hS1_an : AnalyticAt ℂ
        (fun z ↦ deriv (tsWKBGen b c (m - 1)) z + tsA1Tilde b c z * tsWKBGen b c (m - 1) z) 0 :=
      hWm1_an.deriv.add (hA1T_an.mul hWm1_an)
    have hQF_an : AnalyticAt ℂ (fun z ↦ tsQ0 b c z * F_kw z) 0 := hQ0_an.mul hFkw_an
    have hS_an : AnalyticAt ℂ S_sub 0 := hS1_an.add hQF_an
    have hev_step :
        (fun z ↦ (tsAmp m : ℂ) * tsWKBGen b c m z - (tsAmp (m - 1) : ℂ) * S_sub z) =ᶠ[𝓝 0]
        fun z ↦ (tsAmp (m - 1) : ℂ) *
          (-(15 / (16 * (m : ℂ))) * tsJtilde b c z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ))) +
            tsK2 b c z * (χ₀ - z) ^ (-(((m - 2 : ℕ) : ℤ)))) := by
      filter_upwards [hpac] with z hz
      simpa only [S_sub, F_kw, χ₀] using tsWKBGen_step_eq hb hc hm hz
    have hcS_an : AnalyticAt ℂ (fun z ↦ (tsAmp (m - 1) : ℂ) * S_sub z) 0 :=
      analyticAt_const.mul hS_an
    rw [← tsTaylorCoeff_congr_nhds hev_step,
      tsTaylorCoeff_sub hcWm_an hcS_an (j + 1),
      tsTaylorCoeff_const_mul _ hWm_an (j + 1), tsTaylorCoeff_const_mul _ hS_an (j + 1)]
    dsimp only [S_sub]
    have haWm1_an : AnalyticAt ℂ (fun z ↦ tsA1Tilde b c z * tsWKBGen b c (m - 1) z) 0 :=
      hA1T_an.mul hWm1_an
    rw [tsTaylorCoeff_add hS1_an hQF_an (j + 1),
      tsTaylorCoeff_add hWm1_an.deriv haWm1_an (j + 1)]
    ring
  rw [tsDPlus_def, tsBLRem_def, h1, h2, h3, h4]
  dsimp only [c_m, c_m1, χ₀] at hwkb_comb ⊢
  linear_combination hwkb_comb

/-! ### Taylor coefficient bounds on `tsJtilde` and `tsK2` -/

theorem exists_tsJtilde_coeff_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_J > 0, ∀ r : ℕ,
      ‖tsTaylorCoeff (tsJtilde b c) r‖ ≤ C_J / ‖tsSingulant₀ b c‖ ^ r := by
  obtain ⟨C_A1, hCA1_pos, hCA1⟩ := exists_tsA1TildeCoeff_bound hb hc
  obtain ⟨C_PZS, hCPZS_pos, hCPZS⟩ := exists_tsP2_mul_tsZSub_coeff_bound hb hc
  obtain ⟨C_ZW, hCZW_pos, hCZ, hCKW⟩ := exists_tsZ_and_tsKW_coeff_bound hb hc
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hχb_ne : starRingEnd ℂ χ₀ ≠ 0 := star_ne_zero.mpr hχ_ne
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  set c_pZ : ℂ := χ₀ / (4 * Real.sqrt 2 * Real.pi)
  set c_mZ : ℂ := (((c : ℂ) - Complex.I * (b : ℂ)) / ((c : ℂ) + Complex.I * (b : ℂ))) *
    starRingEnd ℂ χ₀ / (4 * Real.sqrt 2 * Real.pi)
  set p0 : ℂ := -(c_pZ / χ₀) + c_mZ / starRingEnd ℂ χ₀
  set p1 : ℂ := c_pZ / (χ₀ * starRingEnd ℂ χ₀) - c_mZ / (starRingEnd ℂ χ₀ * χ₀)
  set l0 : ℂ := 1 / starRingEnd ℂ χ₀
  set l1 : ℂ := -(1 / (χ₀ * starRingEnd ℂ χ₀))
  have hev_J : tsJtilde b c =ᶠ[𝓝 0] fun z ↦
      (p0 + p1 * z) * tsA1Tilde b c z + tsA1Tilde b c z * (tsP2 b c z * tsZSub b c z) -
        (l0 + l1 * z) * tsZ b c z + tsP2 b c z * tsKW b c z := by
    filter_upwards [hpac] with z hz
    obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hz
    have hPZ : tsP2 b c z * tsZ b c z = (p0 + p1 * z) + tsP2 b c z * tsZSub b c z := by
      dsimp only [p0, p1, c_pZ, c_mZ]
      have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hχ' : tsSingulant₀ b c = χ₀ := rfl
      rw [tsZSub_def, tsP2_def, hχ']
      have hd1' : χ₀ - z ≠ 0 := hd1
      have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
      generalize tsZ b c z = Zv
      field_simp [hχ_ne, hχb_ne, hd1', hd2', hs2_ne, hpi_ne]; ring
    have hdiv : (tsP2 b c z * tsZ b c z) / (starRingEnd ℂ χ₀ - z) = (l0 + l1 * z) * tsZ b c z := by
      dsimp only [l0, l1]
      have hχ' : tsSingulant₀ b c = χ₀ := rfl
      have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
      rw [tsP2_def, hχ']
      generalize tsZ b c z = Zv
      field_simp [hχ_ne, hχb_ne, hd2']; ring
    have hχ' : tsSingulant₀ b c = χ₀ := rfl
    rw [tsJtilde_def, hχ', hdiv, hPZ]; ring
  set C_J : ℝ := (‖p0‖ + ‖p1‖ * ‖χ₀‖) * C_A1 + 6 * C_A1 * C_PZS +
    (‖l0‖ + ‖l1‖ * ‖χ₀‖) * C_ZW + 6 * C_ZW + 1
  refine ⟨C_J, by dsimp only [C_J]; positivity, fun r ↦ ?_⟩
  have hid_an : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
  have hA1T_an : AnalyticAt ℂ (tsA1Tilde b c) 0 :=
    (differentiableOn_tsA1Tilde hb hc).analyticAt hpac
  have hP2_an : AnalyticAt ℂ (tsP2 b c) 0 :=
    (differentiableOn_tsP2 b c Set.univ).analyticAt Filter.univ_mem
  have hZS_an : AnalyticAt ℂ (tsZSub b c) 0 := (differentiableOn_tsZSub hb hc).analyticAt hpac
  have hZ_an : AnalyticAt ℂ (tsZ b c) 0 := (differentiableOn_tsZ hb hc).analyticAt hpac
  have hKW_an : AnalyticAt ℂ (tsKW b c) 0 := (differentiableOn_tsKW hb hc).analyticAt hpac
  set j1 : ℂ → ℂ := fun z ↦ (p0 + p1 * z) * tsA1Tilde b c z
  set j2 : ℂ → ℂ := fun z ↦ tsA1Tilde b c z * (tsP2 b c z * tsZSub b c z)
  set j3 : ℂ → ℂ := fun z ↦ (l0 + l1 * z) * tsZ b c z
  set j4 : ℂ → ℂ := fun z ↦ tsP2 b c z * tsKW b c z
  have hj1_an : AnalyticAt ℂ j1 0 :=
    (analyticAt_const.add (analyticAt_const.mul hid_an)).mul hA1T_an
  have hj2_an : AnalyticAt ℂ j2 0 := hA1T_an.mul (hP2_an.mul hZS_an)
  have hj3_an : AnalyticAt ℂ j3 0 := (analyticAt_const.add (analyticAt_const.mul hid_an)).mul hZ_an
  have hj4_an : AnalyticAt ℂ j4 0 := hP2_an.mul hKW_an
  have hj12_an : AnalyticAt ℂ (fun z ↦ j1 z + j2 z) 0 := hj1_an.add hj2_an
  have hj123_an : AnalyticAt ℂ (fun z ↦ j1 z + j2 z - j3 z) 0 := hj12_an.sub hj3_an
  rw [tsTaylorCoeff_congr_nhds hev_J]
  change ‖tsTaylorCoeff (fun z ↦ j1 z + j2 z - j3 z + j4 z) r‖ ≤ C_J / ‖χ₀‖ ^ r
  rw [tsTaylorCoeff_add hj123_an hj4_an r,
    tsTaylorCoeff_sub hj12_an hj3_an r, tsTaylorCoeff_add hj1_an hj2_an r]
  have hA1_plain := tsA1Tilde_plain_bound hb.ne' hc hCA1_pos hCA1
  have hb1 := taylorCoeff_deg1_mul_bound hR₀ hCA1_pos.le p0 p1 hA1T_an hA1_plain r
  have hb3 := taylorCoeff_deg1_mul_bound hR₀ hCZW_pos.le l0 l1 hZ_an hCZ r
  have hb4 := taylorCoeff_tsP2_mul_bound hb.ne' hc hCZW_pos.le hKW_an hCKW r
  have hb2 : ‖tsTaylorCoeff j2 r‖ ≤ (6 * C_A1 * C_PZS) / ‖χ₀‖ ^ r := by
    dsimp only [j2]
    have hPZS_an : AnalyticAt ℂ (fun z ↦ tsP2 b c z * tsZSub b c z) 0 := hP2_an.mul hZS_an
    rw [tsTaylorCoeff_mul hA1T_an hPZS_an r]
    refine (norm_sum_le _ _).trans ?_
    have ht_k : ∀ k ∈ Finset.range (r + 1),
        ‖tsTaylorCoeff (tsA1Tilde b c) k *
          tsTaylorCoeff (fun z ↦ tsP2 b c z * tsZSub b c z) (r - k)‖ ≤
        ((C_A1 * C_PZS) / ‖χ₀‖ ^ r) *
          ((1 : ℝ) / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt (((r - k : ℕ) : ℝ) + 1))) := by
      intro k hk
      have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [norm_mul, ← tsA1TildeCoeff_def]
      refine (mul_le_mul (hCA1 k) (hCPZS (r - k)) (norm_nonneg _) (by positivity)).trans_eq ?_
      have hp : ‖χ₀‖ ^ k * ‖χ₀‖ ^ (r - k) = ‖χ₀‖ ^ r := by
        rw [← pow_add, Nat.add_sub_of_le hk_le]
      have hs1 : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hs2 : Real.sqrt (((r - k : ℕ) : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hR₀.ne', hs1, hs2]; rw [← hp]
    calc
      ∑ k ∈ Finset.range (r + 1),
          ‖tsTaylorCoeff (tsA1Tilde b c) k *
            tsTaylorCoeff (fun z ↦ tsP2 b c z * tsZSub b c z) (r - k)‖
        ≤ ((C_A1 * C_PZS) / ‖χ₀‖ ^ r) *
            ∑ k ∈ Finset.range (r + 1),
              (1 : ℝ) / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt (((r - k : ℕ) : ℝ) + 1)) :=
          (Finset.sum_le_sum ht_k).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ ((C_A1 * C_PZS) / ‖χ₀‖ ^ r) * 6 :=
          mul_le_mul_of_nonneg_left (conv_inv_sqrt_le_six r) (by positivity)
      _ = (6 * C_A1 * C_PZS) / ‖χ₀‖ ^ r := by ring
  have ht1 := norm_add_le (tsTaylorCoeff j1 r + tsTaylorCoeff j2 r - tsTaylorCoeff j3 r)
    (tsTaylorCoeff j4 r)
  have ht2 := norm_sub_le (tsTaylorCoeff j1 r + tsTaylorCoeff j2 r) (tsTaylorCoeff j3 r)
  have ht3 := norm_add_le (tsTaylorCoeff j1 r) (tsTaylorCoeff j2 r)
  have hsum : ((‖p0‖ + ‖p1‖ * ‖χ₀‖) * C_A1) / ‖χ₀‖ ^ r + (6 * C_A1 * C_PZS) / ‖χ₀‖ ^ r +
      ((‖l0‖ + ‖l1‖ * ‖χ₀‖) * C_ZW) / ‖χ₀‖ ^ r + (6 * C_ZW) / ‖χ₀‖ ^ r ≤ C_J / ‖χ₀‖ ^ r := by
    have hrw : ((‖p0‖ + ‖p1‖ * ‖χ₀‖) * C_A1) / ‖χ₀‖ ^ r + (6 * C_A1 * C_PZS) / ‖χ₀‖ ^ r +
        ((‖l0‖ + ‖l1‖ * ‖χ₀‖) * C_ZW) / ‖χ₀‖ ^ r + (6 * C_ZW) / ‖χ₀‖ ^ r =
        ((‖p0‖ + ‖p1‖ * ‖χ₀‖) * C_A1 + 6 * C_A1 * C_PZS +
          (‖l0‖ + ‖l1‖ * ‖χ₀‖) * C_ZW + 6 * C_ZW) / ‖χ₀‖ ^ r := by ring
    rw [hrw]
    exact div_le_div_of_nonneg_right (by dsimp only [C_J]; linarith) (pow_nonneg hR₀.le r)
  dsimp only [j1, j3, j4] at ht1 ht2 ht3
  linarith

/-! ### Boundary-layer factorial and `z = 0` helpers -/

/-- Hockey-stick bound for the boundary-layer factorial sum (`m ≥ 3` and `m ≥ 4`). -/
theorem sum_bl_factorial_bound {m : ℕ} (hm : 3 ≤ m) (j : ℕ) :
    (∑ k ∈ Finset.Icc 1 j,
        ((m - 2 + k).factorial : ℝ) / ((k : ℝ) * (k.factorial : ℝ))) ≤
      (if 4 ≤ m then 2 / ((m - 2 : ℕ) : ℝ) else 2) *
        (((m + j - 1).factorial : ℝ) / (((j + 1).factorial : ℕ) : ℝ)) := by
  have hterm : ∀ k ∈ Finset.Icc 1 j,
      ((m - 2 + k).factorial : ℝ) / ((k : ℝ) * (k.factorial : ℝ)) ≤
        2 * (((m - 3 + (k + 1)).factorial : ℝ) / (((k + 1).factorial : ℕ) : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hidx : m - 2 + k = m - 3 + (k + 1) := by omega
    rw [hidx, ← mul_div_assoc]
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1f : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [div_le_div_iff₀ (mul_pos hk_pos hkf) (by positivity), hk1f]
    have hcmp : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ (k : ℝ) from Nat.one_le_cast.mpr hk1]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg ((m - 3 + (k + 1)).factorial))) hkf.le
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  by_cases hm4 : 4 ≤ m
  · simp only [hm4, ↓reduceIte]
    -- Reindex `n = k + 1` into `Finset.range (j + 2)` and apply `sum_gamma_div_factorial_eq`
    have hsub : ∑ k ∈ Finset.Icc 1 j,
          (((m - 3 + (k + 1)).factorial : ℝ) / (((k + 1).factorial : ℕ) : ℝ)) ≤
        ∑ n ∈ Finset.range (j + 2),
          Real.Gamma (((m - 2 : ℕ) : ℝ) + (n : ℝ)) / (n.factorial : ℝ) := by
      have himg : ∑ k ∈ Finset.Icc 1 j,
            (((m - 3 + (k + 1)).factorial : ℝ) / (((k + 1).factorial : ℕ) : ℝ)) =
          ∑ n ∈ (Finset.Icc 1 j).image (· + 1),
            (((m - 3 + n).factorial : ℝ) / (n.factorial : ℝ)) := by
        rw [Finset.sum_image fun a _ b _ hab ↦ by omega]
      rw [himg]
      have hgam_eq : ∀ n : ℕ, (((m - 3 + n).factorial : ℝ) / (n.factorial : ℝ)) =
          Real.Gamma (((m - 2 : ℕ) : ℝ) + (n : ℝ)) / (n.factorial : ℝ) := by
        intro n
        have hrw : ((m - 2 : ℕ) : ℝ) + (n : ℝ) = ((m - 3 + n : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show (m - 2) + n = (m - 3 + n) + 1 by omega)
        rw [hrw, Real.Gamma_nat_eq_factorial]
      have hB_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      simp_rw [hgam_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ ↦
        div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
      rw [Finset.mem_range]
      have := (Finset.mem_Icc.mp hk).2; omega
    have hB_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hhs := sum_gamma_div_factorial_eq hB_pos (j + 1)
    have htop : Real.Gamma (((m - 2 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) + 1) =
        ((m + j - 1).factorial : ℝ) := by
      have hrw : ((m - 2 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) + 1 = ((m + j - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show (m - 2) + (j + 1) + 1 = (m + j - 1) + 1 by omega)
      rw [hrw, Real.Gamma_nat_eq_factorial]
    rw [hhs, htop] at hsub
    exact (mul_le_mul_of_nonneg_left hsub zero_le_two).trans_eq (by
      field_simp [hB_pos.ne',
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + 1)) : (((j + 1).factorial : ℕ) : ℝ) ≠ 0)])
  · simp only [hm4, ↓reduceIte]
    have hm_eq : m = 3 := by omega
    subst hm_eq
    have h1 : ∀ k ∈ Finset.Icc 1 j,
        (((3 - 3 + (k + 1)).factorial : ℝ) / (((k + 1).factorial : ℕ) : ℝ)) = 1 := by
      intro k _
      have hkf : (((k + 1).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
      simpa using div_self hkf
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc,
      show j + 1 - 1 = j by omega, nsmul_eq_mul, mul_one]
    have h3 : ((3 + j - 1).factorial : ℝ) / (((j + 1).factorial : ℕ) : ℝ) = (j : ℝ) + 2 := by
      rw [show 3 + j - 1 = (j + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
      push_cast; ring
    rw [h3]; linarith

/-- Factorial bound on `[z^0] (tsYPlusGen b c n)` for `n ≥ 2`. -/
theorem norm_tsYPlusGen_zero_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_Y0 > 0, ∀ n : ℕ, 2 ≤ n →
      ‖tsTaylorCoeff (tsYPlusGen b c n) 0‖ ≤
        C_Y0 * ((n.factorial : ℝ) / ‖tsSingulant₀ b c‖ ^ (n + 1)) := by
  obtain ⟨C_amp, hCamp_pos, hCamp⟩ := exists_tsAmp_bound
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  have hKW_an : AnalyticAt ℂ (tsKW b c) 0 := (differentiableOn_tsKW hb hc).analyticAt hpac
  set K_kw : ℝ := ‖tsKW b c 0‖ * ‖χ₀‖ + ‖tsTaylorCoeff (tsKW b c) 1‖ * ‖χ₀‖ ^ 2 + 1
  refine ⟨C_amp * (K_kw + ‖tsAlpha2 b c‖) + 1, by dsimp only [K_kw]; positivity, fun n hn ↦ ?_⟩
  have heq0 : tsTaylorCoeff (tsYPlusGen b c n) 0 = tsUPlus b c n 1 := by
    rw [tsTaylorCoeff_zero_idx, tsYPlusGen_def, tsP2_def]
    simp only [zero_div, sub_zero, mul_one, one_mul]
    have h := mul_succ_tsUPlus_eq_taylorCoeff hb hc (by omega : 1 ≤ n) 0
    simpa [tsTaylorCoeff_zero_idx] using h.symm
  rw [heq0, tsUPlus_def]
  simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, div_one, Nat.factorial_one, mul_one]
  have hpm1_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-(((n - 1 : ℕ) : ℤ)))) 0 :=
    (analyticAt_const.sub analyticAt_id).zpow (by simpa using hχ_ne)
  have hχ' : tsSingulant₀ b c = χ₀ := rfl
  rw [hχ', tsTaylorCoeff_mul hKW_an hpm1_an 1, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.sub_zero, Nat.sub_self, tsTaylorCoeff_zero_idx,
    tsTaylorCoeff_inv_sub_pow hχ_ne (by omega : 1 ≤ n - 1) 1,
    tsTaylorCoeff_inv_sub_pow hχ_ne (by omega : 1 ≤ n - 1) 0]
  have hgn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg1 : Real.Gamma (((n - 1 : ℕ) : ℝ) + (1 : ℝ)) /
      (Real.Gamma ((n - 1 : ℕ) : ℝ) * (Nat.factorial 1 : ℝ)) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.factorial_one, Nat.cast_one, mul_one, Real.Gamma_add_one hgn1.ne']
    field_simp [(Real.Gamma_pos_of_pos hgn1).ne']
  have hg0 : Real.Gamma (((n - 1 : ℕ) : ℝ) + (0 : ℝ)) /
      (Real.Gamma ((n - 1 : ℕ) : ℝ) * (Nat.factorial 0 : ℝ)) = 1 := by
    rw [Nat.factorial_zero, Nat.cast_one, mul_one, add_zero,
      div_self (Real.Gamma_pos_of_pos hgn1).ne']
  have hgtop : Real.Gamma ((n : ℝ) + (1 : ℝ)) / Real.Gamma (n : ℝ) = (n : ℝ) := by
    have hgn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.Gamma_add_one hgn.ne']; field_simp [(Real.Gamma_pos_of_pos hgn).ne']
  simp only [Nat.cast_one, Nat.cast_zero]
  rw [hg1, hg0, hgtop, show n - 1 + 1 = n by omega, show n - 1 + 0 = n - 1 by omega]
  have ht1 : ‖(tsAmp n : ℂ) * (tsKW b c 0 * ((((n - 1 : ℕ) : ℝ) : ℂ) / χ₀ ^ n) +
      tsTaylorCoeff (tsKW b c) 1 * (((1 : ℝ) : ℂ) / χ₀ ^ (n - 1)))‖ ≤
      (C_amp * K_kw) * ((n.factorial : ℝ) / ‖χ₀‖ ^ (n + 1)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hin := norm_add_le (tsKW b c 0 * ((((n - 1 : ℕ) : ℝ) : ℂ) / χ₀ ^ n))
      (tsTaylorCoeff (tsKW b c) 1 * (((1 : ℝ) : ℂ) / χ₀ ^ (n - 1)))
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Complex.norm_pow, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg zero_le_one,
      Complex.norm_pow] at hin
    have hin2 : ‖tsKW b c 0‖ * (((n - 1 : ℕ) : ℝ) / ‖χ₀‖ ^ n) +
        ‖tsTaylorCoeff (tsKW b c) 1‖ * (1 / ‖χ₀‖ ^ (n - 1)) ≤
        (K_kw * ((n - 1 : ℕ) : ℝ)) / ‖χ₀‖ ^ (n + 1) := by
      have hn1_one : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hp1 : ‖χ₀‖ ^ (n + 1) = ‖χ₀‖ ^ n * ‖χ₀‖ := pow_succ _ _
      have hp2 : ‖χ₀‖ ^ (n + 1) = ‖χ₀‖ ^ (n - 1) * ‖χ₀‖ ^ 2 := by
        rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
      have hr1 : ‖tsKW b c 0‖ * (((n - 1 : ℕ) : ℝ) / ‖χ₀‖ ^ n) =
          (‖tsKW b c 0‖ * ‖χ₀‖ * ((n - 1 : ℕ) : ℝ)) / ‖χ₀‖ ^ (n + 1) := by
        rw [hp1]; field_simp [hR₀.ne']
      have hr2 : ‖tsTaylorCoeff (tsKW b c) 1‖ * (1 / ‖χ₀‖ ^ (n - 1)) ≤
          (‖tsTaylorCoeff (tsKW b c) 1‖ * ‖χ₀‖ ^ 2 * ((n - 1 : ℕ) : ℝ)) / ‖χ₀‖ ^ (n + 1) := by
        have heq : ‖tsTaylorCoeff (tsKW b c) 1‖ * (1 / ‖χ₀‖ ^ (n - 1)) =
            (‖tsTaylorCoeff (tsKW b c) 1‖ * ‖χ₀‖ ^ 2) / ‖χ₀‖ ^ (n + 1) := by
          rw [hp2]; field_simp [hR₀.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) hn1_one) (by positivity)
      have hsum_n : (‖tsKW b c 0‖ * ‖χ₀‖ * ((n - 1 : ℕ) : ℝ)) / ‖χ₀‖ ^ (n + 1) +
          (‖tsTaylorCoeff (tsKW b c) 1‖ * ‖χ₀‖ ^ 2 * ((n - 1 : ℕ) : ℝ)) / ‖χ₀‖ ^ (n + 1) ≤
          (K_kw * ((n - 1 : ℕ) : ℝ)) / ‖χ₀‖ ^ (n + 1) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right
          (by dsimp only [K_kw]; nlinarith [Nat.cast_nonneg (α := ℝ) (n - 1)]) (by positivity)
      linarith
    have hfac_le : ((n - 2).factorial : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast (by
        have hfac_n : n.factorial = n * ((n - 2).factorial * (n - 1)) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ,
            show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
          rw [show (n - 2) + 1 = n - 1 by omega, show (n - 1) + 1 = n by omega]; ring
        rw [hfac_n]
        exact Nat.le_mul_of_pos_left _ (by omega))
    calc
      |tsAmp n| * ‖tsKW b c 0 * ((((n - 1 : ℕ) : ℝ) : ℂ) / χ₀ ^ n) +
          tsTaylorCoeff (tsKW b c) 1 * (((1 : ℝ) : ℂ) / χ₀ ^ (n - 1))‖
        ≤ (C_amp * ((n - 2).factorial : ℝ)) * ((K_kw * ((n - 1 : ℕ) : ℝ)) / ‖χ₀‖ ^ (n + 1)) :=
          mul_le_mul (hCamp n hn) (hin.trans hin2) (norm_nonneg _) (by positivity)
      _ = (C_amp * K_kw) * ((((n - 2).factorial : ℝ) * ((n - 1 : ℕ) : ℝ)) / ‖χ₀‖ ^ (n + 1)) := by
          ring
      _ ≤ (C_amp * K_kw) * ((n.factorial : ℝ) / ‖χ₀‖ ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hfac_le (by positivity)) (by dsimp only [K_kw]; positivity)
  have ht2 : ‖tsAlpha2 b c * (((n - 1 : ℕ) : ℝ) * tsAmp n : ℂ) * ((n : ℝ) : ℂ) / χ₀ ^ (n + 1)‖ ≤
      (C_amp * ‖tsAlpha2 b c‖) * ((n.factorial : ℝ) / ‖χ₀‖ ^ (n + 1)) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Nat.cast_nonneg _), Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _), Complex.norm_pow]
    have hfac_n : (n.factorial : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ,
        show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
      rw [show (n - 2) + 1 = n - 1 by omega, show (n - 1) + 1 = n by omega]; push_cast; ring
    have hnum : ‖tsAlpha2 b c‖ * (((n - 1 : ℕ) : ℝ) * |tsAmp n|) * (n : ℝ) ≤
        (C_amp * ‖tsAlpha2 b c‖) * (n.factorial : ℝ) := by
      rw [hfac_n]
      have hm := mul_le_mul_of_nonneg_left (hCamp n hn)
        (show 0 ≤ ‖tsAlpha2 b c‖ * ((n - 1 : ℕ) : ℝ) * (n : ℝ) by positivity)
      linarith
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (mul_div_assoc _ _ _)
  have hsum_c : (C_amp * K_kw) * ((n.factorial : ℝ) / ‖χ₀‖ ^ (n + 1)) +
      (C_amp * ‖tsAlpha2 b c‖) * ((n.factorial : ℝ) / ‖χ₀‖ ^ (n + 1)) ≤
      (C_amp * (K_kw + ‖tsAlpha2 b c‖) + 1) * ((n.factorial : ℝ) / ‖χ₀‖ ^ (n + 1)) := by
    have hrw : (C_amp * K_kw) * ((n.factorial : ℝ) / ‖χ₀‖ ^ (n + 1)) +
        (C_amp * ‖tsAlpha2 b c‖) * ((n.factorial : ℝ) / ‖χ₀‖ ^ (n + 1)) =
        (C_amp * (K_kw + ‖tsAlpha2 b c‖)) * ((n.factorial : ℝ) / ‖χ₀‖ ^ (n + 1)) := by ring
    rw [hrw]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans hsum_c)

end Papers.arxiv_2509_14763
