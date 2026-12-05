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

public import Papers.arxiv_2509_14763.FactorialBounds
public import Papers.arxiv_2509_14763.TwoSingularitiesA0Bound
public import Papers.arxiv_2509_14763.TwoSingularitiesDarboux

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Holomorphic WKB Kernel and Factorial-Darboux Weights (`arXiv:2509.14763`, Section 5)

Defines the transport-invariant factorial weights `tsW1` and `tsWHalf`, proves the single and double
Gamma hockey-stick identities and square-root convolution inequalities, constructs the holomorphic
WKB amplitude kernel `tsZ b c` solving `deriv (tsZ b c) z + tsA1 b c z * tsZ b c z = 0` identically
on `tsShrunkPacMan b c` with `tsZ b c 0 = tsAlpha2 b c`, and establishes its simple-pole Darboux
decomposition `tsZSub` and slit-disk Taylor coefficient bounds.
-/

public section

noncomputable section

open Complex Filter Finset Function Metric Set Topology
open scoped NNReal Real

namespace Papers.arxiv_2509_14763

/-! ### Factorial-Darboux weights `tsW1`, `tsWHalf`, and Gamma hockey-stick identities -/

/-- Exact transport-invariant factorial weight
`tsW1 b c m j = (m + j)! / ((j + 1)! * ‖χ_0‖^{m + j + 1})`. -/
def tsW1 (b c : ℝ) (m j : ℕ) : ℝ :=
  ((m + j).factorial : ℝ) / (((j + 1).factorial : ℝ) * ‖tsSingulant₀ b c‖ ^ (m + j + 1))

/-- Half-integer Darboux decay weight
`tsWHalf b c m j = Γ(m + j + 1/2) / ((j + 1)! * ‖χ_0‖^{m + j + 1})`. -/
def tsWHalf (b c : ℝ) (m j : ℕ) : ℝ :=
  Real.Gamma (((m + j : ℕ) : ℝ) + 1 / 2) /
    (((j + 1).factorial : ℝ) * ‖tsSingulant₀ b c‖ ^ (m + j + 1))

theorem tsW1_def (b c : ℝ) (m j : ℕ) :
    tsW1 b c m j =
      ((m + j).factorial : ℝ) / (((j + 1).factorial : ℝ) * ‖tsSingulant₀ b c‖ ^ (m + j + 1)) := by
  rw [tsW1]

theorem tsWHalf_def (b c : ℝ) (m j : ℕ) :
    tsWHalf b c m j =
      Real.Gamma (((m + j : ℕ) : ℝ) + 1 / 2) /
        (((j + 1).factorial : ℝ) * ‖tsSingulant₀ b c‖ ^ (m + j + 1)) := by
  rw [tsWHalf]

theorem tsW1_pos {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c) (m j : ℕ) :
    0 < tsW1 b c m j := by
  rw [tsW1_def]
  have hR₀ : 0 < ‖tsSingulant₀ b c‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb hc)
  positivity

theorem tsWHalf_pos {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c) (m j : ℕ) :
    0 < tsWHalf b c m j := by
  rw [tsWHalf_def]
  have hR₀ : 0 < ‖tsSingulant₀ b c‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb hc)
  have hG : 0 < Real.Gamma (((m + j : ℕ) : ℝ) + 1 / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  positivity

theorem tsW1_zero_j (b c : ℝ) (m : ℕ) :
    tsW1 b c m 0 = Real.Gamma ((m + 1 : ℕ) : ℝ) / ‖tsSingulant₀ b c‖ ^ (m + 1) := by
  rw [tsW1_def, Nat.add_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one, one_mul,
    Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]

theorem tsW1_transport (b c : ℝ) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    ((j + 2 : ℕ) : ℝ) * tsW1 b c (m - 1) (j + 1) = tsW1 b c m j := by
  rw [tsW1_def, tsW1_def, show m - 1 + (j + 1) = m + j by omega,
    show j + 1 + 1 = (j + 1) + 1 by omega, Nat.factorial_succ (j + 1), Nat.cast_mul]
  have hj2 : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hjf : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [show ((j + 1 + 1 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) by push_cast; ring]
  field_simp [hj2, hjf]

theorem tsWHalf_transport (b c : ℝ) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    ((j + 2 : ℕ) : ℝ) * tsWHalf b c (m - 1) (j + 1) = tsWHalf b c m j := by
  rw [tsWHalf_def, tsWHalf_def, show m - 1 + (j + 1) = m + j by omega,
    show j + 1 + 1 = (j + 1) + 1 by omega, Nat.factorial_succ (j + 1), Nat.cast_mul]
  have hj2 : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hjf : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [show ((j + 1 + 1 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) by push_cast; ring]
  field_simp [hj2, hjf]

/-- Pointwise comparison `Γ(N + 1/2) ≤ (√π / √(N + 1)) * N!`. -/
theorem gamma_add_half_le_sqrt_div_factorial (N : ℕ) :
    Real.Gamma ((N : ℝ) + 1 / 2) ≤
      (Real.sqrt Real.pi / Real.sqrt ((N : ℝ) + 1)) * (N.factorial : ℝ) := by
  have hrho : rwRho N * Real.sqrt ((N : ℝ) + 1) ≤ 2 * (N.factorial : ℝ) := by
    have hsq : rwRho N ^ 2 * ((N : ℝ) + 1) ≤ 4 * (N.factorial : ℝ) ^ 2 := by
      induction N with
      | zero =>
        simp
        norm_num
      | succ k ih =>
        rw [rwRho_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hstep : ((k : ℝ) + 1 / 2) ^ 2 * ((k : ℝ) + 2) ≤ ((k : ℝ) + 1) ^ 3 := by nlinarith
        calc
          (((k : ℝ) + 1 / 2) * rwRho k) ^ 2 * ((k : ℝ) + 1 + 1)
            = (((k : ℝ) + 1 / 2) ^ 2 * ((k : ℝ) + 2)) * rwRho k ^ 2 := by ring
          _ ≤ ((k : ℝ) + 1) ^ 3 * rwRho k ^ 2 :=
              mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
          _ = ((k : ℝ) + 1) ^ 2 * (rwRho k ^ 2 * ((k : ℝ) + 1)) := by ring
          _ ≤ ((k : ℝ) + 1) ^ 2 * (4 * (k.factorial : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left ih (sq_nonneg _)
          _ = 4 * (((k : ℝ) + 1) * (k.factorial : ℝ)) ^ 2 := by ring
    have hprod_nn : 0 ≤ rwRho N * Real.sqrt ((N : ℝ) + 1) :=
      mul_nonneg (rwRho_pos N).le (Real.sqrt_nonneg _)
    have h2f_nn : 0 ≤ 2 * (N.factorial : ℝ) := by positivity
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity)]
  have hgam : Real.Gamma ((N : ℝ) + 1 / 2) = Real.sqrt Real.pi * rwRho N / 2 := by
    rw [rwRho_eq_gamma]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hs_pos : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [hgam, div_mul_eq_mul_div, le_div_iff₀ hs_pos]
  have hm := mul_le_mul_of_nonneg_left hrho (Real.sqrt_nonneg Real.pi)
  linarith

theorem tsWHalf_le_tsW1 (b c : ℝ) (m j : ℕ) :
    tsWHalf b c m j ≤
      (Real.sqrt Real.pi / Real.sqrt (((m + j : ℕ) : ℝ) + 1)) * tsW1 b c m j := by
  rw [tsWHalf_def, tsW1_def]
  have hden_nn : 0 ≤ ((j + 1).factorial : ℝ) * ‖tsSingulant₀ b c‖ ^ (m + j + 1) := by positivity
  exact (div_le_div_of_nonneg_right (gamma_add_half_le_sqrt_div_factorial (m + j))
    hden_nn).trans_eq (mul_div_assoc _ _ _)

/-- Gamma hockey-stick identity `∑_{s=0}^N Γ(B + s) / s! = Γ(B + N + 1) / (N! * B)` for `B > 0`. -/
theorem sum_gamma_div_factorial_eq {B : ℝ} (hB : 0 < B) (N : ℕ) :
    ∑ s ∈ Finset.range (N + 1), Real.Gamma (B + (s : ℝ)) / (s.factorial : ℝ) =
      Real.Gamma (B + (N : ℝ) + 1) / ((N.factorial : ℝ) * B) := by
  induction N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    rw [Real.Gamma_add_one hB.ne']
    field_simp [hB.ne']
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hBk_pos : 0 < B + (k : ℝ) + 1 := by positivity
    have hshift : B + ((k : ℝ) + 1) + 1 = (B + (k : ℝ) + 1) + 1 := by ring
    have harg : B + ((k : ℝ) + 1) = B + (k : ℝ) + 1 := by ring
    rw [hshift, harg, Real.Gamma_add_one hBk_pos.ne']
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hB.ne', hkf, hk1]
    ring

/-- Double Gamma hockey-stick identity
`∑_{s=0}^N (N + 1 - s) Γ(B + s) / s! = Γ(B + N + 2) / (N! * B * (B + 1))` for `B > 0`. -/
theorem sum_mul_gamma_div_factorial_eq {B : ℝ} (hB : 0 < B) (N : ℕ) :
    ∑ s ∈ Finset.range (N + 1),
        (((N + 1 - s : ℕ) : ℝ) * (Real.Gamma (B + (s : ℝ)) / (s.factorial : ℝ))) =
      Real.Gamma (B + (N : ℝ) + 2) / ((N.factorial : ℝ) * B * (B + 1)) := by
  induction N with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.cast_one,
      one_mul, Nat.cast_zero, add_zero, Nat.factorial_zero, div_one]
    have hB1 : 0 < B + 1 := by positivity
    rw [show B + 2 = (B + 1) + 1 by ring, Real.Gamma_add_one hB1.ne', Real.Gamma_add_one hB.ne']
    field_simp [hB.ne', hB1.ne']
  | succ k ih =>
    have hsplit : ∀ s ∈ Finset.range (k + 2),
        (((k + 2 - s : ℕ) : ℝ) * (Real.Gamma (B + (s : ℝ)) / (s.factorial : ℝ))) =
          (((k + 1 - s : ℕ) : ℝ) * (Real.Gamma (B + (s : ℝ)) / (s.factorial : ℝ))) +
            Real.Gamma (B + (s : ℝ)) / (s.factorial : ℝ) := by
      intro s hs
      have hs_le : s ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hc : ((k + 2 - s : ℕ) : ℝ) = ((k + 1 - s : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show k + 2 - s = (k + 1 - s) + 1 by omega)
      rw [hc]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, sum_gamma_div_factorial_eq hB (k + 1),
      Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, ih,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hB1 : 0 < B + 1 := by positivity
    have hBk2 : 0 < B + (k : ℝ) + 2 := by positivity
    have hsh : B + ((k : ℝ) + 1) + 2 = (B + (k : ℝ) + 2) + 1 := by ring
    have hsh1 : B + ((k : ℝ) + 1) + 1 = B + (k : ℝ) + 2 := by ring
    rw [hsh, hsh1, Real.Gamma_add_one hBk2.ne']
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hB.ne', hB1.ne', hkf, hk1]
    ring

/-! ### Holomorphic WKB amplitude kernel `tsZ`, `tsKW`, and pole-subtracted `tsZSub` -/

/-- Matched boundary-layer constant `α_2 = -i b / (√2 π (c + i b))`. -/
def tsAlpha2 (b c : ℝ) : ℂ :=
  -(Complex.I * (b : ℂ) / (Real.sqrt 2 * Real.pi * ((c : ℂ) + Complex.I * (b : ℂ))))

/-- WKB numerator constant `C_W = i b (c - i b) / (√2 π)`. -/
def tsCW (b c : ℝ) : ℂ :=
  Complex.I * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ)) / (Real.sqrt 2 * Real.pi)

/-- Exact WKB amplitude kernel `Z(z) = C_W D(X(z)) / ((X(z) / z) S(X(z))^2)`. -/
def tsZ (b c : ℝ) (z : ℂ) : ℂ :=
  tsCW b c * tsD b c (tsInvSingulant b c z) /
    (tsXoZ b c z * tsS b c (tsInvSingulant b c z) ^ 2)

/-- Divided-difference WKB kernel `K_W(z) = (Z(z) - Z(0)) / z = dslope (tsZ b c) 0 z`. -/
def tsKW (b c : ℝ) : ℂ → ℂ :=
  dslope (tsZ b c) 0

/-- Pole-subtracted WKB kernel removing the exact simple poles at `χ_0` and `\bar{χ}_0`. -/
def tsZSub (b c : ℝ) (z : ℂ) : ℂ :=
  tsZ b c z +
    tsSingulant₀ b c / (4 * Real.sqrt 2 * Real.pi * (tsSingulant₀ b c - z)) -
    (((c : ℂ) - Complex.I * (b : ℂ)) / ((c : ℂ) + Complex.I * (b : ℂ))) *
      starRingEnd ℂ (tsSingulant₀ b c) /
      (4 * Real.sqrt 2 * Real.pi * (starRingEnd ℂ (tsSingulant₀ b c) - z))

theorem tsAlpha2_def (b c : ℝ) :
    tsAlpha2 b c =
      -(Complex.I * (b : ℂ) / (Real.sqrt 2 * Real.pi * ((c : ℂ) + Complex.I * (b : ℂ)))) := by
  rw [tsAlpha2]

theorem tsCW_def (b c : ℝ) :
    tsCW b c =
      Complex.I * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ)) / (Real.sqrt 2 * Real.pi) := by
  rw [tsCW]

theorem tsZ_def (b c : ℝ) (z : ℂ) :
    tsZ b c z =
      tsCW b c * tsD b c (tsInvSingulant b c z) /
        (tsXoZ b c z * tsS b c (tsInvSingulant b c z) ^ 2) := by
  rw [tsZ]

theorem tsKW_def (b c : ℝ) : tsKW b c = dslope (tsZ b c) 0 := by
  rw [tsKW]

theorem tsZSub_def (b c : ℝ) (z : ℂ) :
    tsZSub b c z =
      tsZ b c z +
        tsSingulant₀ b c / (4 * Real.sqrt 2 * Real.pi * (tsSingulant₀ b c - z)) -
        (((c : ℂ) - Complex.I * (b : ℂ)) / ((c : ℂ) + Complex.I * (b : ℂ))) *
          starRingEnd ℂ (tsSingulant₀ b c) /
          (4 * Real.sqrt 2 * Real.pi * (starRingEnd ℂ (tsSingulant₀ b c) - z)) := by
  rw [tsZSub]

theorem tsZ_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    tsZ b c 0 = tsAlpha2 b c := by
  rw [tsZ_def, tsCW_def, tsAlpha2_def, tsInvSingulant_zero hb hc, tsXoZ_zero hb hc]
  have hD0 : tsD b c 0 = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by rw [tsD_def]; push_cast; ring
  have hS0 : tsS b c 0 = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by rw [tsS_def]; push_cast; ring
  have hbc_eq : ((b ^ 2 + c ^ 2 : ℝ) : ℂ) =
      ((c : ℂ) + Complex.I * (b : ℂ)) * ((c : ℂ) - Complex.I * (b : ℂ)) := by
    push_cast
    linear_combination (b : ℂ) ^ 2 * Complex.I_sq
  have hcp_ne : (c : ℂ) + Complex.I * (b : ℂ) ≠ 0 := by
    intro h0; have hr := congr_arg Complex.re h0; simp at hr; linarith
  have hcm_ne : (c : ℂ) - Complex.I * (b : ℂ) ≠ 0 := by
    intro h0; have hr := congr_arg Complex.re h0; simp at hr; linarith
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hD0, hS0, hbc_eq]
  field_simp [hcp_ne, hcm_ne, hs2_ne, hpi_ne]

theorem mul_tsKW_eq {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (z : ℂ) :
    z * tsKW b c z = tsZ b c z - tsAlpha2 b c := by
  have h := sub_smul_dslope (tsZ b c) 0 z
  simpa [tsKW_def, sub_zero, smul_eq_mul, tsZ_zero hb hc] using h

theorem differentiableOn_tsZ {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    DifferentiableOn ℂ (tsZ b c) (tsShrunkPacMan b c) := by
  rw [funext (tsZ_def b c)]
  have hnum := (differentiableOn_tsD_invSingulant hb hc).const_mul (tsCW b c)
  have hden := (differentiableOn_tsXoZ hb hc).mul ((differentiableOn_tsS_invSingulant hb hc).pow 2)
  exact hnum.div hden fun z hz ↦
    mul_ne_zero (tsXoZ_ne_zero hb hc hz) (pow_ne_zero 2 (tsS_invSingulant_ne_zero hb hc hz))

theorem differentiableOn_tsKW {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    DifferentiableOn ℂ (tsKW b c) (tsShrunkPacMan b c) := by
  rw [tsKW_def]
  exact (Complex.differentiableOn_dslope
    ((isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc))).mpr
    (differentiableOn_tsZ hb hc)

theorem differentiableOn_tsZSub {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    DifferentiableOn ℂ (tsZSub b c) (tsShrunkPacMan b c) := by
  rw [funext (tsZSub_def b c)]
  have hc_ne : (4 * Real.sqrt 2 * Real.pi : ℂ) ≠ 0 := by
    have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hs2) hpi
  have hp1 : DifferentiableOn ℂ
      (fun z ↦ tsSingulant₀ b c / (4 * Real.sqrt 2 * Real.pi * (tsSingulant₀ b c - z)))
      (tsShrunkPacMan b c) :=
    (differentiableOn_const _).div
      (((differentiableOn_const _).sub differentiableOn_id).const_mul _)
      fun z hz ↦ mul_ne_zero hc_ne (tsSub_chi0_ne_zero hb hc hz).1
  have hp2 : DifferentiableOn ℂ
      (fun z ↦ (((c : ℂ) - Complex.I * (b : ℂ)) / ((c : ℂ) + Complex.I * (b : ℂ))) *
        starRingEnd ℂ (tsSingulant₀ b c) /
        (4 * Real.sqrt 2 * Real.pi * (starRingEnd ℂ (tsSingulant₀ b c) - z)))
      (tsShrunkPacMan b c) :=
    (differentiableOn_const _).div
      (((differentiableOn_const _).sub differentiableOn_id).const_mul _)
      fun z hz ↦ mul_ne_zero hc_ne (tsSub_chi0_ne_zero hb hc hz).2
  exact ((differentiableOn_tsZ hb hc).add hp1).sub hp2

/-- Exact homogeneous transport ODE `deriv (tsZ b c) z + tsA1 b c z * tsZ b c z = 0` on all of
`tsShrunkPacMan b c`. -/
theorem tsZ_ode {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {z : ℂ} (hz : z ∈ tsShrunkPacMan b c) :
    deriv (tsZ b c) z + tsA1 b c z * tsZ b c z = 0 := by
  set U := tsShrunkPacMan b c
  have hU : IsOpen U := isOpen_tsShrunkPacMan hb hc
  have hpunc : ∀ w ∈ U, w ≠ 0 → deriv (tsZ b c) w + tsA1 b c w * tsZ b c w = 0 := by
    intro w hw hw_ne
    have hw_big := tsShrunkPacMan_subset hb hc hw
    set X := tsInvSingulant b c w
    have hS_ne := tsS_invSingulant_ne_zero hb hc hw
    have hXoZ_ne := tsXoZ_ne_zero hb hc hw
    have hX_eq : X = w * tsXoZ b c w := (mul_tsXoZ_eq hb hc w).symm
    have hX_ne : X ≠ 0 := hX_eq ▸ mul_ne_zero hw_ne hXoZ_ne
    have hdX := (analyticAt_and_hasDerivAt_tsInvSingulant hb hc hw_big).2
    have hev_Z : tsZ b c =ᶠ[𝓝 w] fun y ↦
        y * (tsCW b c * tsD b c (tsInvSingulant b c y)) /
          (tsInvSingulant b c y * tsS b c (tsInvSingulant b c y) ^ 2) := by
      have hop : IsOpen {y ∈ U | y ≠ 0} := hU.inter isOpen_ne
      filter_upwards [hop.mem_nhds ⟨hw, hw_ne⟩] with y hy
      have hyXoZ_ne := tsXoZ_ne_zero hb hc hy.1
      have hyS_ne := tsS_invSingulant_ne_zero hb hc hy.1
      have hyX : tsInvSingulant b c y = y * tsXoZ b c y := (mul_tsXoZ_eq hb hc y).symm
      rw [tsZ_def, hyX]
      field_simp [hy.2, hyXoZ_ne, hyS_ne]
    have hdD : HasDerivAt (fun y ↦ tsCW b c * tsD b c (tsInvSingulant b c y))
        (tsCW b c * ((c : ℂ) * (-tsD b c X / tsS b c X))) w := by
      have hf : (fun y ↦ tsCW b c * tsD b c (tsInvSingulant b c y)) =
          fun y ↦ tsCW b c * ((b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + tsInvSingulant b c y)) := by
        ext y; rw [tsD_def]
      rw [hf]
      exact (((hdX.const_add (c : ℂ)).const_mul (c : ℂ)).const_add
        ((b : ℂ) ^ 2)).const_mul (tsCW b c)
    have hdS : HasDerivAt (fun y ↦ tsS b c (tsInvSingulant b c y))
        (2 * ((c : ℂ) + X) * (-tsD b c X / tsS b c X)) w := by
      have hf : (fun y ↦ tsS b c (tsInvSingulant b c y)) =
          fun y ↦ (b : ℂ) ^ 2 + ((c : ℂ) + tsInvSingulant b c y) ^ 2 := by
        ext y; rw [tsS_def]
      rw [hf]
      exact (((hdX.const_add (c : ℂ)).pow 2).const_add ((b : ℂ) ^ 2)).congr_deriv
        (by dsimp only [X]; ring)
    have hd_num := (hasDerivAt_id w).mul hdD
    have hd_den := hdX.mul (hdS.pow 2)
    have hden_ne : X * tsS b c X ^ 2 ≠ 0 := mul_ne_zero hX_ne (pow_ne_zero 2 hS_ne)
    have hd_quot : HasDerivAt
        (fun y ↦ y * (tsCW b c * tsD b c (tsInvSingulant b c y)) /
          (tsInvSingulant b c y * tsS b c (tsInvSingulant b c y) ^ 2)) _ w :=
      hd_num.div hd_den hden_ne
    have hds_Psi : dslope (tsPsi b c) 0 w = (tsPsi b c w - 1) / w := by
      rw [dslope_of_ne _ hw_ne, slope_def_field, tsPsi_zero hb hc, sub_zero]
    have hPsi_w : tsPsi b c w = -w * tsD b c X / (X * tsS b c X) := by
      dsimp only [X] at hX_eq ⊢
      rw [tsPsi_def, hX_eq]
      field_simp [hw_ne, hXoZ_ne, hS_ne]
    have hZ_w : tsZ b c w = w * tsCW b c * tsD b c X / (X * tsS b c X ^ 2) := by
      dsimp only [X] at hX_eq ⊢
      rw [tsZ_def, hX_eq]
      field_simp [hw_ne, hXoZ_ne, hS_ne]
    rw [hev_Z.deriv_eq, hd_quot.deriv, tsA1_def, hds_Psi, hPsi_w, hZ_w]
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
    dsimp only [X] at hS_ne hX_ne ⊢
    generalize tsInvSingulant b c w = Xv at hS_ne hX_ne ⊢
    generalize tsS b c Xv = Sv at hS_ne ⊢
    generalize tsD b c Xv = Dv
    generalize tsCW b c = Cw
    field_simp [hw_ne, hX_ne, hS_ne]
    ring
  rcases eq_or_ne z 0 with rfl | hz_ne
  · set F : ℂ → ℂ := fun w ↦ deriv (tsZ b c) w + tsA1 b c w * tsZ b c w
    have hZ_d : DifferentiableOn ℂ (deriv (tsZ b c)) U := fun w hw ↦
      (((differentiableOn_tsZ hb hc).analyticAt
        (hU.mem_nhds hw)).deriv).differentiableAt.differentiableWithinAt
    have hF_cont : ContinuousAt F 0 :=
      ((hZ_d.add ((differentiableOn_tsA1 hb hc).mul
        (differentiableOn_tsZ hb hc))).differentiableAt
        (hU.mem_nhds (zero_mem_tsShrunkPacMan hb hc))).continuousAt
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 (zero_mem_tsShrunkPacMan hb hc)
    set seq : ℕ → ℂ := fun n ↦ (((r / 2) / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hseq_tend : Tendsto seq atTop (𝓝 0) := by
      have hreal : Tendsto (fun n : ℕ ↦ (r / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [seq, Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    have hseq_zero : ∀ n : ℕ, F (seq n) = 0 := by
      intro n
      have hp : 0 < (r / 2) / ((n : ℝ) + 1) := div_pos (half_pos hr) (by positivity)
      have hle : (r / 2) / ((n : ℝ) + 1) ≤ r / 2 :=
        div_le_self (half_pos hr).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hm : seq n ∈ U := hball (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg hp.le]; linarith)
      exact hpunc (seq n) hm (Complex.ofReal_ne_zero.mpr hp.ne')
    exact tendsto_nhds_unique (hF_cont.tendsto.comp hseq_tend)
      (tendsto_const_nhds.congr fun n ↦ (hseq_zero n).symm)
  · exact hpunc z hz hz_ne

/-- Operator intertwining `(P_2 g)' + Ã_1 (P_2 g) = P_2 (g' + A_1 g)` on `tsShrunkPacMan b c`. -/
theorem deriv_tsP2_mul_add_tsA1Tilde {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {g : ℂ → ℂ} {z : ℂ} (hz : z ∈ tsShrunkPacMan b c) (hg : DifferentiableAt ℂ g z) :
    deriv (fun w ↦ tsP2 b c w * g w) z + tsA1Tilde b c z * (tsP2 b c z * g z) =
      tsP2 b c z * (deriv g z + tsA1 b c z * g z) := by
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hχb_ne : starRingEnd ℂ χ₀ ≠ 0 := star_ne_zero.mpr hχ_ne
  obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hz
  have hd_P2 : HasDerivAt (tsP2 b c)
      (-(1 / χ₀) * (1 - z / starRingEnd ℂ χ₀) + (1 - z / χ₀) * -(1 / starRingEnd ℂ χ₀)) z := by
    rw [funext (tsP2_def b c)]
    have h1 : HasDerivAt (fun w ↦ 1 - w / χ₀) (-(1 / χ₀)) z :=
      ((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).div_const χ₀)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun w ↦ 1 - w / starRingEnd ℂ χ₀) (-(1 / starRingEnd ℂ χ₀)) z :=
      ((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).div_const _)).congr_deriv (by ring)
    exact h1.mul h2
  have hd_prod := hd_P2.mul hg.hasDerivAt
  have hfn : (tsP2 b c * g) = fun w ↦ tsP2 b c w * g w := rfl
  rw [← hfn, hd_prod.deriv, tsP2_def, tsA1Tilde_def]
  have hd1' : χ₀ - z ≠ 0 := hd1
  have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
  have hχ' : tsSingulant₀ b c = χ₀ := rfl
  rw [hχ']
  generalize deriv g z = dg
  generalize g z = gz
  generalize tsA1 b c z = a1
  field_simp [hχ_ne, hχb_ne, hd1', hd2']
  ring

/-! ### Darboux bounds on `tsZSub`, `tsZ`, and `tsKW` -/

private lemma zreal_branchPlus_num_factor (b c : ℝ) (X : ℂ) :
    let w : ℂ := X - tsBranchPlus b c
    4 * (b : ℂ) * tsD b c X - Complex.I * X * (X - tsBranchMinus b c) ^ 2 =
      w * (8 * Complex.I * (b : ℂ) ^ 2 -
        Complex.I * (4 * Complex.I * (b : ℂ) + tsBranchPlus b c) * w - Complex.I * w ^ 2) := by
  intro w
  have hX_rew : X = tsBranchPlus b c + w := by dsimp only [w]; ring
  rw [hX_rew, tsD_def, tsBranchPlus_def, tsBranchMinus_def]
  refine Complex.ext ?_ ?_
  · simp [pow_succ, pow_zero]
    ring
  · simp [pow_succ, pow_zero]
    ring

private lemma tsZRealSub_plus_loc_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ r_loc > 0, ∃ M_loc > 0, ∀ z ∈ tsShrunkPacMan b c,
      ‖tsInvSingulant b c z - tsBranchPlus b c‖ ≤ r_loc →
      ‖tsD b c (tsInvSingulant b c z) /
          (tsXoZ b c z * tsS b c (tsInvSingulant b c z) ^ 2) -
        Complex.I * tsSingulant₀ b c /
          (4 * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ)) * (tsSingulant₀ b c - z)) +
        Complex.I * starRingEnd ℂ (tsSingulant₀ b c) /
          (4 * (b : ℂ) * ((c : ℂ) + Complex.I * (b : ℂ)) *
            (starRingEnd ℂ (tsSingulant₀ b c) - z))‖ ≤
        M_loc * ‖tsSingulant₀ b c - z‖ ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨c₁, hc₁_pos, C₁, hC₁_pos, hbr⟩ := exists_branch_dist_equiv hb hc
  obtain ⟨rp, hrp_pos, C_q, hCq_pos, hquad⟩ := tsInvSingulant_quad_branchPlus hb hc
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb.ne' hc)
  have hbc_pos : 0 < Real.sqrt (b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set r_loc : ℝ := min (min rp b) (Real.sqrt (b ^ 2 + c ^ 2) / 2)
  have hr_loc_pos : 0 < r_loc := lt_min (lt_min hrp_pos hb) (half_pos hbc_pos)
  set R_ub : ℝ := 3 * ‖χ₀‖ + 1
  have hRub_pos : 0 < R_ub := by dsimp only [R_ub]; positivity
  set M_P : ℝ := (8 * b ^ 2 + (5 * b + c) * r_loc + r_loc ^ 2 + 1) /
    (4 * b * (Real.sqrt (b ^ 2 + c ^ 2) / 2) * b ^ 2)
  have hMP_pos : 0 < M_P := by dsimp only [M_P]; positivity
  set M_loc : ℝ := (R_ub / c₁ ^ 2) * M_P * C₁ +
    (1 / (4 * b)) * (Real.sqrt R_ub / c₁ ^ 2 + ‖χ₀‖ * C_q * C₁) +
    (‖χ₀‖ / (4 * b * Real.sqrt (b ^ 2 + c ^ 2))) * (C₁ / b) ^ 2 * Real.sqrt R_ub + 1
  refine ⟨r_loc, hr_loc_pos, M_loc, by dsimp only [M_loc]; positivity, fun z hz hw_le ↦ ?_⟩
  obtain ⟨hp1, hp2, _, hm2⟩ := hbr z hz
  obtain ⟨hd1_ne, hd2_ne⟩ := tsSub_chi0_ne_zero hb hc hz
  have hd1_pos : 0 < ‖χ₀ - z‖ := norm_pos_iff.mpr hd1_ne
  have hd2_pos : 0 < ‖starRingEnd ℂ χ₀ - z‖ := norm_pos_iff.mpr hd2_ne
  set X := tsInvSingulant b c z
  set w := X - tsBranchPlus b c
  have hw_ne : w ≠ 0 := by
    rw [← norm_pos_iff]
    exact (mul_pos hc₁_pos (Real.rpow_pos_of_pos hd1_pos _)).trans_le hp1
  have hbp_norm : ‖tsBranchPlus b c‖ = Real.sqrt (b ^ 2 + c ^ 2) := by
    have heq : tsBranchPlus b c = ((-c : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I := by
      rw [tsBranchPlus_def]; push_cast; ring
    rw [heq, Complex.norm_def, Complex.normSq_add_mul_I]; congr 1; ring
  have hX_lb : Real.sqrt (b ^ 2 + c ^ 2) / 2 ≤ ‖X‖ := by
    have htri : ‖tsBranchPlus b c‖ ≤ ‖X‖ + ‖w‖ := by
      have h := norm_sub_le X w
      have hrw : X - w = tsBranchPlus b c := by dsimp only [w]; ring
      rwa [hrw] at h
    have h1 : ‖w‖ ≤ Real.sqrt (b ^ 2 + c ^ 2) / 2 := hw_le.trans (min_le_right _ _)
    rw [hbp_norm] at htri; linarith
  have hX_ne : X ≠ 0 := by rw [← norm_pos_iff]; exact (half_pos hbc_pos).trans_le hX_lb
  have hz_ne : z ≠ 0 := by intro h0; subst h0; exact hX_ne (tsInvSingulant_zero hb hc)
  have hwm_ge_b : b ≤ ‖X - tsBranchMinus b c‖ := by
    have hdiff : tsBranchPlus b c - tsBranchMinus b c = 2 * Complex.I * (b : ℂ) := by
      rw [tsBranchPlus_def, tsBranchMinus_def]; ring
    have htri : ‖tsBranchPlus b c - tsBranchMinus b c‖ ≤ ‖X - tsBranchMinus b c‖ + ‖w‖ := by
      have := norm_sub_le (X - tsBranchMinus b c) w
      have hrw : (X - tsBranchMinus b c) - w = tsBranchPlus b c - tsBranchMinus b c := by
        dsimp only [w]; ring
      rwa [hrw] at this
    rw [hdiff, norm_mul, norm_mul, norm_ofNat, norm_I, mul_one,
      Complex.norm_of_nonneg hb.le] at htri
    have hw_b : ‖w‖ ≤ b := hw_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hm_ne : X - tsBranchMinus b c ≠ 0 := by rw [← norm_pos_iff]; exact hb.trans_le hwm_ge_b
  have hcm_norm : ‖(c : ℂ) - Complex.I * (b : ℂ)‖ = Real.sqrt (b ^ 2 + c ^ 2) := by
    have heq : (c : ℂ) - Complex.I * (b : ℂ) =
        ((c : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.norm_def, Complex.normSq_add_mul_I]; congr 1; ring
  have hcp_norm : ‖(c : ℂ) + Complex.I * (b : ℂ)‖ = Real.sqrt (b ^ 2 + c ^ 2) := by
    have heq : (c : ℂ) + Complex.I * (b : ℂ) =
        ((c : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I := by ring
    rw [heq, Complex.norm_def, Complex.normSq_add_mul_I]; congr 1; ring
  have hcm_ne : (c : ℂ) - Complex.I * (b : ℂ) ≠ 0 := by
    rw [← norm_pos_iff, hcm_norm]; exact hbc_pos
  have hb_c : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hXoZ_ne := tsXoZ_ne_zero hb hc hz
  have hz_ub : ‖z‖ ≤ R_ub := by
    rw [tsShrunkPacMan_def, pacManDomain_def] at hz
    have hlt := (mem_ball_zero_iff.mp hz.1).le
    have hδ8 := tsPacManDelta_le_eighth b c
    dsimp only [R_ub]; nlinarith
  have hd1_ub : ‖χ₀ - z‖ ≤ R_ub := by
    rw [tsShrunkPacMan_def, pacManDomain_def] at hz
    have hlt := (mem_ball_zero_iff.mp hz.1).le
    have hδ8 := tsPacManDelta_le_eighth b c
    have htri := norm_sub_le χ₀ z
    dsimp only [R_ub]; nlinarith
  have h1_le_rpow : 1 ≤ Real.sqrt R_ub * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hd1_pos.le, ← Real.sqrt_eq_rpow]
    calc
      1 = Real.sqrt R_ub * (Real.sqrt R_ub)⁻¹ :=
        (mul_inv_cancel₀ (Real.sqrt_pos.mpr hRub_pos).ne').symm
      _ ≤ Real.sqrt R_ub * (Real.sqrt ‖χ₀ - z‖)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (inv_anti₀ (Real.sqrt_pos.mpr hd1_pos) (Real.sqrt_le_sqrt hd1_ub))
          (Real.sqrt_nonneg _)
  set Q_z : ℂ := tsD b c X / (X * (X - tsBranchMinus b c) ^ 2)
  set Q_0 : ℂ := Complex.I / (4 * (b : ℂ))
  have hZR_eq : tsD b c X / (tsXoZ b c z * tsS b c X ^ 2) = (z / w ^ 2) * Q_z := by
    have hS : tsS b c X = w * (X - tsBranchMinus b c) := tsS_eq_mul_branches b c X
    have hXz : z * tsXoZ b c z = X := mul_tsXoZ_eq hb hc z
    dsimp only [Q_z]
    rw [hS, ← hXz]
    field_simp [hz_ne, hXoZ_ne, hw_ne, hm_ne]
  have hQ_diff : ‖Q_z - Q_0‖ ≤ M_P * ‖w‖ := by
    have hdiv : Q_z - Q_0 = (4 * (b : ℂ) * tsD b c X -
        Complex.I * X * (X - tsBranchMinus b c) ^ 2) /
        (4 * (b : ℂ) * X * (X - tsBranchMinus b c) ^ 2) := by
      dsimp only [Q_z, Q_0]; field_simp [hb_c, hX_ne, hm_ne]
    rw [hdiv, zreal_branchPlus_num_factor b c X, norm_div, norm_mul]
    have hinner : ‖8 * Complex.I * (b : ℂ) ^ 2 -
        Complex.I * (4 * Complex.I * (b : ℂ) + tsBranchPlus b c) * w - Complex.I * w ^ 2‖ ≤
        8 * b ^ 2 + (5 * b + c) * r_loc + r_loc ^ 2 + 1 := by
      have ht1 := norm_sub_le (8 * Complex.I * (b : ℂ) ^ 2 -
        Complex.I * (4 * Complex.I * (b : ℂ) + tsBranchPlus b c) * w) (Complex.I * w ^ 2)
      have ht2 := norm_sub_le (8 * Complex.I * (b : ℂ) ^ 2)
        (Complex.I * (4 * Complex.I * (b : ℂ) + tsBranchPlus b c) * w)
      have ha : ‖8 * Complex.I * (b : ℂ) ^ 2‖ = 8 * b ^ 2 := by
        rw [norm_mul, norm_mul, norm_ofNat, norm_I, mul_one, Complex.norm_pow,
          Complex.norm_of_nonneg hb.le]
      have hb_coef : ‖4 * Complex.I * (b : ℂ) + tsBranchPlus b c‖ ≤ 5 * b + c := by
        rw [tsBranchPlus_def]
        have hrw : 4 * Complex.I * (b : ℂ) + (-(c : ℂ) + Complex.I * (b : ℂ)) =
            5 * Complex.I * (b : ℂ) - (c : ℂ) := by ring
        rw [hrw]
        have hs := norm_sub_le (5 * Complex.I * (b : ℂ)) (c : ℂ)
        rw [norm_mul, norm_mul, norm_ofNat, norm_I, mul_one, Complex.norm_of_nonneg hb.le,
          Complex.norm_of_nonneg hc.le] at hs
        linarith
      rw [ha, norm_mul, norm_mul, norm_I, one_mul] at ht2
      rw [norm_mul, norm_I, one_mul, Complex.norm_pow] at ht1
      have hm1 := mul_le_mul hb_coef hw_le (norm_nonneg w) (by positivity)
      have hm2 := pow_le_pow_left₀ (norm_nonneg w) hw_le 2
      linarith
    have hden_lb : 4 * b * (Real.sqrt (b ^ 2 + c ^ 2) / 2) * b ^ 2 ≤
        ‖4 * (b : ℂ) * X * (X - tsBranchMinus b c) ^ 2‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_ofNat, Complex.norm_of_nonneg hb.le,
        Complex.norm_pow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hX_lb (by positivity))
        (pow_le_pow_left₀ hb.le hwm_ge_b 2) (by positivity) (by positivity)
    dsimp only [M_P]
    calc
      ‖w‖ * ‖8 * Complex.I * (b : ℂ) ^ 2 -
          Complex.I * (4 * Complex.I * (b : ℂ) + tsBranchPlus b c) * w - Complex.I * w ^ 2‖ /
          ‖4 * (b : ℂ) * X * (X - tsBranchMinus b c) ^ 2‖
        ≤ ‖w‖ * (8 * b ^ 2 + (5 * b + c) * r_loc + r_loc ^ 2 + 1) /
            (4 * b * (Real.sqrt (b ^ 2 + c ^ 2) / 2) * b ^ 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hinner (norm_nonneg w))
            (by positivity) hden_lb
      _ = (8 * b ^ 2 + (5 * b + c) * r_loc + r_loc ^ 2 + 1) /
            (4 * b * (Real.sqrt (b ^ 2 + c ^ 2) / 2) * b ^ 2) * ‖w‖ := by ring
  have hw2_lb : c₁ ^ 2 * ‖χ₀ - z‖ ≤ ‖w‖ ^ 2 := by
    rw [← Real.sqrt_eq_rpow] at hp1
    exact (pow_le_pow_left₀ (by positivity) hp1 2).trans_eq'
      (by rw [mul_pow, Real.sq_sqrt hd1_pos.le])
  have hp_qdiff : ‖(z / w ^ 2) * (Q_z - Q_0)‖ ≤
      ((R_ub / c₁ ^ 2) * M_P * C₁) * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by
    rw [norm_mul, norm_div, Complex.norm_pow]
    have hzw : ‖z‖ / ‖w‖ ^ 2 ≤ R_ub / (c₁ ^ 2 * ‖χ₀ - z‖) :=
      div_le_div₀ hRub_pos.le hz_ub (by positivity) hw2_lb
    have hqw : ‖Q_z - Q_0‖ ≤ M_P * (C₁ * ‖χ₀ - z‖ ^ (1 / 2 : ℝ)) :=
      hQ_diff.trans (mul_le_mul_of_nonneg_left hp2 hMP_pos.le)
    calc
      (‖z‖ / ‖w‖ ^ 2) * ‖Q_z - Q_0‖
        ≤ (R_ub / (c₁ ^ 2 * ‖χ₀ - z‖)) * (M_P * (C₁ * ‖χ₀ - z‖ ^ (1 / 2 : ℝ))) :=
          mul_le_mul hzw hqw (norm_nonneg _) (by positivity)
      _ = ((R_ub / c₁ ^ 2) * M_P * C₁) * (‖χ₀ - z‖ ^ (1 / 2 : ℝ) / ‖χ₀ - z‖) := by ring
      _ = ((R_ub / c₁ ^ 2) * M_P * C₁) * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by
          congr 1
          rw [div_eq_mul_inv, ← Real.rpow_neg_one ‖χ₀ - z‖, ← Real.rpow_add hd1_pos]
          norm_num
  have hp_gdiff : ‖(z / w ^ 2 - χ₀ / (((c : ℂ) - Complex.I * (b : ℂ)) * (χ₀ - z))) * Q_0‖ ≤
      ((1 / (4 * b)) * (Real.sqrt R_ub / c₁ ^ 2 + ‖χ₀‖ * C_q * C₁)) *
        ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by
    have hd1_ne' : χ₀ - z ≠ 0 := hd1_ne
    have hsplit_g : z / w ^ 2 - χ₀ / (((c : ℂ) - Complex.I * (b : ℂ)) * (χ₀ - z)) =
        -(χ₀ - z) / w ^ 2 + χ₀ * (((χ₀ - z) - w ^ 2 / ((c : ℂ) - Complex.I * (b : ℂ))) /
          ((χ₀ - z) * w ^ 2)) := by
      field_simp [hw_ne, hcm_ne, hd1_ne']; ring
    have hQ0_norm : ‖Q_0‖ = 1 / (4 * b) := by
      dsimp only [Q_0]
      rw [norm_div, norm_I, norm_mul, norm_ofNat, Complex.norm_of_nonneg hb.le]
    rw [norm_mul, hQ0_norm, hsplit_g]
    have hg1 : ‖-(χ₀ - z) / w ^ 2‖ ≤ (Real.sqrt R_ub / c₁ ^ 2) * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by
      rw [norm_div, norm_neg, Complex.norm_pow]
      have h1 : ‖χ₀ - z‖ / ‖w‖ ^ 2 ≤ 1 / c₁ ^ 2 := by
        calc
          ‖χ₀ - z‖ / ‖w‖ ^ 2 ≤ ‖χ₀ - z‖ / (c₁ ^ 2 * ‖χ₀ - z‖) :=
            div_le_div_of_nonneg_left hd1_pos.le (by positivity) hw2_lb
          _ = 1 / c₁ ^ 2 := by field_simp [hc₁_pos.ne', hd1_pos.ne']
      calc
        ‖χ₀ - z‖ / ‖w‖ ^ 2 ≤ (1 / c₁ ^ 2) * 1 := h1.trans_eq (mul_one _).symm
        _ ≤ (1 / c₁ ^ 2) * (Real.sqrt R_ub * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left h1_le_rpow (by positivity)
        _ = (Real.sqrt R_ub / c₁ ^ 2) * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by ring
    have hq := hquad z (tsShrunkPacMan_subset hb hc hz)
      (hw_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hw3_le : ‖w‖ ^ 3 ≤ ‖w‖ ^ 2 * (C₁ * ‖χ₀ - z‖ ^ (1 / 2 : ℝ)) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_left hp2 (sq_nonneg _)
    have hg2 : ‖χ₀ * (((χ₀ - z) - w ^ 2 / ((c : ℂ) - Complex.I * (b : ℂ))) /
        ((χ₀ - z) * w ^ 2))‖ ≤ (‖χ₀‖ * C_q * C₁) * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by
      rw [norm_mul, norm_div, norm_mul, Complex.norm_pow]
      have hw2_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr hw_ne).ne'
      calc
        ‖χ₀‖ * (‖(χ₀ - z) - w ^ 2 / ((c : ℂ) - Complex.I * (b : ℂ))‖ / (‖χ₀ - z‖ * ‖w‖ ^ 2))
          ≤ ‖χ₀‖ * ((C_q * (‖w‖ ^ 2 * (C₁ * ‖χ₀ - z‖ ^ (1 / 2 : ℝ)))) /
              (‖χ₀ - z‖ * ‖w‖ ^ 2)) := by
            gcongr
            exact hq.trans (mul_le_mul_of_nonneg_left hw3_le hCq_pos.le)
        _ = (‖χ₀‖ * C_q * C₁) * (‖χ₀ - z‖ ^ (1 / 2 : ℝ) / ‖χ₀ - z‖) := by
            field_simp [hw2_ne, hd1_pos.ne']
        _ = (‖χ₀‖ * C_q * C₁) * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by
            congr 1
            rw [div_eq_mul_inv, ← Real.rpow_neg_one ‖χ₀ - z‖, ← Real.rpow_add hd1_pos]
            norm_num
    have htri := norm_add_le (-(χ₀ - z) / w ^ 2)
      (χ₀ * (((χ₀ - z) - w ^ 2 / ((c : ℂ) - Complex.I * (b : ℂ))) / ((χ₀ - z) * w ^ 2)))
    calc
      ‖-(χ₀ - z) / w ^ 2 + χ₀ * (((χ₀ - z) - w ^ 2 / ((c : ℂ) - Complex.I * (b : ℂ))) /
          ((χ₀ - z) * w ^ 2))‖ * (1 / (4 * b))
        ≤ ((Real.sqrt R_ub / c₁ ^ 2 + ‖χ₀‖ * C_q * C₁) * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ))) *
            (1 / (4 * b)) :=
          mul_le_mul_of_nonneg_right (htri.trans (by linarith)) (by positivity)
      _ = ((1 / (4 * b)) * (Real.sqrt R_ub / c₁ ^ 2 + ‖χ₀‖ * C_q * C₁)) *
            ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by ring
  have hp_other : ‖Complex.I * starRingEnd ℂ χ₀ /
      (4 * (b : ℂ) * ((c : ℂ) + Complex.I * (b : ℂ)) * (starRingEnd ℂ χ₀ - z))‖ ≤
      ((‖χ₀‖ / (4 * b * Real.sqrt (b ^ 2 + c ^ 2))) * (C₁ / b) ^ 2 * Real.sqrt R_ub) *
        ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by
    have hd2_lb : (b / C₁) ^ 2 ≤ ‖starRingEnd ℂ χ₀ - z‖ := by
      have h1 : b / C₁ ≤ ‖starRingEnd ℂ χ₀ - z‖ ^ (1 / 2 : ℝ) :=
        (div_le_iff₀' hC₁_pos).mpr (hwm_ge_b.trans hm2)
      rw [← Real.sqrt_eq_rpow] at h1
      exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (Real.sq_sqrt hd2_pos.le)
    rw [norm_div, norm_mul, norm_I, one_mul, Complex.norm_conj, norm_mul, norm_mul, norm_mul,
      norm_ofNat, Complex.norm_of_nonneg hb.le, hcp_norm]
    have hinv2 : ‖χ₀‖ / (4 * b * Real.sqrt (b ^ 2 + c ^ 2) * ‖starRingEnd ℂ χ₀ - z‖) ≤
        (‖χ₀‖ / (4 * b * Real.sqrt (b ^ 2 + c ^ 2))) * (C₁ / b) ^ 2 := by
      calc
        ‖χ₀‖ / (4 * b * Real.sqrt (b ^ 2 + c ^ 2) * ‖starRingEnd ℂ χ₀ - z‖)
          ≤ ‖χ₀‖ / (4 * b * Real.sqrt (b ^ 2 + c ^ 2) * (b / C₁) ^ 2) :=
            div_le_div_of_nonneg_left hR₀.le (by positivity)
              (mul_le_mul_of_nonneg_left hd2_lb (by positivity))
        _ = (‖χ₀‖ / (4 * b * Real.sqrt (b ^ 2 + c ^ 2))) * (C₁ / b) ^ 2 := by
            field_simp [hb.ne', hbc_pos.ne', hC₁_pos.ne']
    calc
      ‖χ₀‖ / (4 * b * Real.sqrt (b ^ 2 + c ^ 2) * ‖starRingEnd ℂ χ₀ - z‖)
        ≤ ((‖χ₀‖ / (4 * b * Real.sqrt (b ^ 2 + c ^ 2))) * (C₁ / b) ^ 2) * 1 :=
          hinv2.trans_eq (mul_one _).symm
      _ ≤ ((‖χ₀‖ / (4 * b * Real.sqrt (b ^ 2 + c ^ 2))) * (C₁ / b) ^ 2) *
            (Real.sqrt R_ub * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1_le_rpow (by positivity)
      _ = ((‖χ₀‖ / (4 * b * Real.sqrt (b ^ 2 + c ^ 2))) * (C₁ / b) ^ 2 * Real.sqrt R_ub) *
            ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by ring
  have hdecomp : tsD b c X / (tsXoZ b c z * tsS b c X ^ 2) -
      Complex.I * χ₀ / (4 * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ)) * (χ₀ - z)) +
      Complex.I * starRingEnd ℂ χ₀ /
        (4 * (b : ℂ) * ((c : ℂ) + Complex.I * (b : ℂ)) * (starRingEnd ℂ χ₀ - z)) =
      (z / w ^ 2) * (Q_z - Q_0) +
        (z / w ^ 2 - χ₀ / (((c : ℂ) - Complex.I * (b : ℂ)) * (χ₀ - z))) * Q_0 +
        Complex.I * starRingEnd ℂ χ₀ /
          (4 * (b : ℂ) * ((c : ℂ) + Complex.I * (b : ℂ)) * (starRingEnd ℂ χ₀ - z)) := by
    rw [hZR_eq]
    dsimp only [Q_0]
    generalize z / w ^ 2 = zw
    generalize Complex.I * starRingEnd ℂ χ₀ /
      (4 * (b : ℂ) * ((c : ℂ) + Complex.I * (b : ℂ)) * (starRingEnd ℂ χ₀ - z)) = T3
    field_simp [hb_c, hcm_ne, hd1_ne]
    ring
  change ‖tsD b c X / (tsXoZ b c z * tsS b c X ^ 2) -
      Complex.I * χ₀ / (4 * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ)) * (χ₀ - z)) +
      Complex.I * starRingEnd ℂ χ₀ /
        (4 * (b : ℂ) * ((c : ℂ) + Complex.I * (b : ℂ)) * (starRingEnd ℂ χ₀ - z))‖ ≤
    M_loc * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ))
  rw [hdecomp]
  have htri1 := norm_add_le
    ((z / w ^ 2) * (Q_z - Q_0) +
      (z / w ^ 2 - χ₀ / (((c : ℂ) - Complex.I * (b : ℂ)) * (χ₀ - z))) * Q_0)
    (Complex.I * starRingEnd ℂ χ₀ /
      (4 * (b : ℂ) * ((c : ℂ) + Complex.I * (b : ℂ)) * (starRingEnd ℂ χ₀ - z)))
  have htri2 := norm_add_le ((z / w ^ 2) * (Q_z - Q_0))
    ((z / w ^ 2 - χ₀ / (((c : ℂ) - Complex.I * (b : ℂ)) * (χ₀ - z))) * Q_0)
  have hrpow_nn : 0 ≤ ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hd1_pos.le _
  dsimp only [M_loc]
  nlinarith

/-- Slit-disk Darboux bound `‖tsTaylorCoeff (tsZSub b c) r‖ ≤ C_ZSub / (√(r + 1) * ‖χ_0‖^r)`. -/
theorem exists_tsZSub_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_ZSub > 0, ∀ r : ℕ,
      ‖tsTaylorCoeff (tsZSub b c) r‖ ≤
        C_ZSub / (Real.sqrt (r + 1) * ‖tsSingulant₀ b c‖ ^ r) := by
  obtain ⟨r_loc, hr_loc_pos, M_loc, hMloc_pos, hplus_loc⟩ := tsZRealSub_plus_loc_bound hb hc
  obtain ⟨_, _, C₁, hC₁_pos, hbr⟩ := exists_branch_dist_equiv hb hc
  obtain ⟨c_Xz, hcXz_pos, hXoZ_lb⟩ := exists_norm_tsXoZ_ge hb hc
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb.ne' hc)
  have hbc_pos : 0 < Real.sqrt (b ^ 2 + c ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set R_ub : ℝ := 3 * ‖χ₀‖ + 1
  have hRub_pos : 0 < R_ub := by dsimp only [R_ub]; positivity
  set K₀ : ℝ := Real.sqrt R_ub
  have hK₀_pos : 0 < K₀ := Real.sqrt_pos.mpr hRub_pos
  set M_D : ℝ := b ^ 2 + c * (c + tsMaxX b c)
  have hMX_pos : 0 < tsMaxX b c := by rw [tsMaxX_def]; positivity
  have hMD_pos : 0 < M_D := by dsimp only [M_D]; positivity
  set M_far : ℝ := M_D / (c_Xz * r_loc ^ 4) +
    2 * (‖χ₀‖ / (4 * b * Real.sqrt (b ^ 2 + c ^ 2) * (r_loc / C₁) ^ 2)) + 1
  have hMfar_pos : 0 < M_far := by dsimp only [M_far]; positivity
  set M_tot : ℝ := (‖tsCW b c‖ + 1) * (M_loc + M_far * K₀)
  have hMtot_pos : 0 < M_tot := by dsimp only [M_tot]; positivity
  have hZSub_ub : ∀ z ∈ tsShrunkPacMan b c,
      ‖tsZSub b c z‖ ≤ M_tot * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) +
        ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) := by
    intro z hz
    obtain ⟨hd1_ne, hd2_ne⟩ := tsSub_chi0_ne_zero hb hc hz
    have hd1_pos : 0 < ‖χ₀ - z‖ := norm_pos_iff.mpr hd1_ne
    have hd2_pos : 0 < ‖starRingEnd ℂ χ₀ - z‖ := norm_pos_iff.mpr hd2_ne
    set ZRSub : ℂ → ℂ := fun w ↦
      tsD b c (tsInvSingulant b c w) /
          (tsXoZ b c w * tsS b c (tsInvSingulant b c w) ^ 2) -
        Complex.I * χ₀ / (4 * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ)) * (χ₀ - w)) +
        Complex.I * starRingEnd ℂ χ₀ /
          (4 * (b : ℂ) * ((c : ℂ) + Complex.I * (b : ℂ)) * (starRingEnd ℂ χ₀ - w))
    have hZSub_eq : tsZSub b c z = tsCW b c * ZRSub z := by
      dsimp only [ZRSub]
      rw [tsZSub_def, tsZ_def, tsCW_def]
      have hb_c : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
      have hcm_ne : (c : ℂ) - Complex.I * (b : ℂ) ≠ 0 := by
        intro h0; have hr := congr_arg Complex.re h0; simp at hr; linarith
      have hcp_ne : (c : ℂ) + Complex.I * (b : ℂ) ≠ 0 := by
        intro h0; have hr := congr_arg Complex.re h0; simp at hr; linarith
      have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hXoZ_ne := tsXoZ_ne_zero hb hc hz
      have hS_ne := tsS_invSingulant_ne_zero hb hc hz
      have hd1' : χ₀ - z ≠ 0 := hd1_ne
      have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2_ne
      have hχ' : tsSingulant₀ b c = χ₀ := rfl
      rw [hχ']
      have hs1 : (Complex.I * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ)) /
          (Real.sqrt 2 * Real.pi)) *
          (tsD b c (tsInvSingulant b c z) /
            (tsXoZ b c z * tsS b c (tsInvSingulant b c z) ^ 2)) =
          (Complex.I * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ)) / (Real.sqrt 2 * Real.pi)) *
            tsD b c (tsInvSingulant b c z) /
            (tsXoZ b c z * tsS b c (tsInvSingulant b c z) ^ 2) :=
        (mul_div_assoc _ _ _).symm
      have hs2 : -(Complex.I * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ)) /
          (Real.sqrt 2 * Real.pi) *
          (Complex.I * χ₀ / (4 * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ)) * (χ₀ - z)))) =
          χ₀ / (4 * Real.sqrt 2 * Real.pi * (χ₀ - z)) := by
        field_simp [hb_c, hcm_ne, hs2_ne, hpi_ne, hd1']
        simp only [Complex.I_sq]
        ring
      have hs3 : (Complex.I * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ)) /
          (Real.sqrt 2 * Real.pi)) *
          (Complex.I * starRingEnd ℂ χ₀ /
            (4 * (b : ℂ) * ((c : ℂ) + Complex.I * (b : ℂ)) * (starRingEnd ℂ χ₀ - z))) =
          -((((c : ℂ) - Complex.I * (b : ℂ)) / ((c : ℂ) + Complex.I * (b : ℂ))) *
            starRingEnd ℂ χ₀ / (4 * Real.sqrt 2 * Real.pi * (starRingEnd ℂ χ₀ - z))) := by
        field_simp [hb_c, hcp_ne, hs2_ne, hpi_ne, hd2']
        simp only [Complex.I_sq]
        ring
      rw [mul_add, mul_sub]
      linear_combination -hs1 - hs2 - hs3
    have hZR_bound : ‖ZRSub z‖ ≤ (M_loc + M_far * K₀) *
        (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) + ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) := by
      by_cases hwp : ‖tsInvSingulant b c z - tsBranchPlus b c‖ ≤ r_loc
      · have h1 := hplus_loc z hz hwp
        have hr2_nn : 0 ≤ ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_nonneg hd2_pos.le _
        have hextra : 0 ≤ M_far * K₀ *
            (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) + ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) :=
          mul_nonneg (mul_nonneg hMfar_pos.le hK₀_pos.le)
            (add_nonneg (Real.rpow_nonneg hd1_pos.le _) hr2_nn)
        nlinarith
      · by_cases hwm : ‖tsInvSingulant b c z - tsBranchMinus b c‖ ≤ r_loc
        · have hcz : starRingEnd ℂ z ∈ tsShrunkPacMan b c := conj_mem_tsShrunkPacMan hz
          have hw_cz : ‖tsInvSingulant b c (starRingEnd ℂ z) - tsBranchPlus b c‖ ≤ r_loc := by
            have hconj_X := tsInvSingulant_conj hb hc (tsShrunkPacMan_subset hb hc hz)
            have hbp_c : tsBranchPlus b c = starRingEnd ℂ (tsBranchMinus b c) := by
              rw [tsBranchPlus_def, tsBranchMinus_def]; simp
            rw [hconj_X, hbp_c, ← map_sub, Complex.norm_conj]
            exact hwm
          have h1 := hplus_loc (starRingEnd ℂ z) hcz hw_cz
          have hZR_conj : ZRSub (starRingEnd ℂ z) = starRingEnd ℂ (ZRSub z) := by
            dsimp only [ZRSub]
            have hX := tsInvSingulant_conj hb hc (tsShrunkPacMan_subset hb hc hz)
            have hS : tsS b c (starRingEnd ℂ (tsInvSingulant b c z)) =
                starRingEnd ℂ (tsS b c (tsInvSingulant b c z)) := by simp [tsS_def]
            have hD : tsD b c (starRingEnd ℂ (tsInvSingulant b c z)) =
                starRingEnd ℂ (tsD b c (tsInvSingulant b c z)) := by simp [tsD_def]
            rw [tsXoZ_conj hb hc hz, hX, hS, hD]
            simp only [map_add, map_sub, map_div₀, map_mul, map_pow, map_ofNat,
              Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]
            ring
          have hnorm_eq : ‖ZRSub (starRingEnd ℂ z)‖ = ‖ZRSub z‖ := by
            rw [hZR_conj, Complex.norm_conj]
          have hrhs_eq : ‖χ₀ - starRingEnd ℂ z‖ = ‖starRingEnd ℂ χ₀ - z‖ := by
            have hrw : χ₀ - starRingEnd ℂ z = starRingEnd ℂ (starRingEnd ℂ χ₀ - z) := by simp
            rw [hrw, Complex.norm_conj]
          change ‖ZRSub (starRingEnd ℂ z)‖ ≤ M_loc * ‖χ₀ - starRingEnd ℂ z‖ ^ (-(1 / 2 : ℝ)) at h1
          rw [hnorm_eq, hrhs_eq] at h1
          have hr1_nn : 0 ≤ ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hd1_pos.le _
          have hextra : 0 ≤ M_far * K₀ *
              (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) + ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) :=
            mul_nonneg (mul_nonneg hMfar_pos.le hK₀_pos.le)
              (add_nonneg hr1_nn (Real.rpow_nonneg hd2_pos.le _))
          nlinarith
        · have hwp_gt : r_loc < ‖tsInvSingulant b c z - tsBranchPlus b c‖ := lt_of_not_ge hwp
          have hwm_gt : r_loc < ‖tsInvSingulant b c z - tsBranchMinus b c‖ := lt_of_not_ge hwm
          obtain ⟨_, hp2, _, hm2⟩ := hbr z hz
          have hd1_lb : (r_loc / C₁) ^ 2 ≤ ‖χ₀ - z‖ := by
            have h1 : r_loc / C₁ ≤ ‖χ₀ - z‖ ^ (1 / 2 : ℝ) :=
              (div_le_iff₀' hC₁_pos).mpr (hwp_gt.le.trans hp2)
            rw [← Real.sqrt_eq_rpow] at h1
            exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (Real.sq_sqrt hd1_pos.le)
          have hd2_lb : (r_loc / C₁) ^ 2 ≤ ‖starRingEnd ℂ χ₀ - z‖ := by
            have h1 : r_loc / C₁ ≤ ‖starRingEnd ℂ χ₀ - z‖ ^ (1 / 2 : ℝ) :=
              (div_le_iff₀' hC₁_pos).mpr (hwm_gt.le.trans hm2)
            rw [← Real.sqrt_eq_rpow] at h1
            exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (Real.sq_sqrt hd2_pos.le)
          have hS2_lb : r_loc ^ 4 ≤ ‖tsS b c (tsInvSingulant b c z) ^ 2‖ := by
            rw [Complex.norm_pow, tsS_eq_mul_branches, norm_mul]
            have hm := mul_le_mul hwp_gt.le hwm_gt.le hr_loc_pos.le (norm_nonneg _)
            exact (pow_le_pow_left₀ (by positivity) hm 2).trans_eq' (by ring)
          have hD_le : ‖tsD b c (tsInvSingulant b c z)‖ ≤ M_D := by
            rw [tsD_def]
            have hX := norm_tsInvSingulant_le hb hc (tsShrunkPacMan_subset hb hc hz)
            have ht1 := norm_add_le ((b : ℂ) ^ 2) ((c : ℂ) * ((c : ℂ) + tsInvSingulant b c z))
            have ht2 := norm_add_le (c : ℂ) (tsInvSingulant b c z)
            rw [Complex.norm_pow, Complex.norm_of_nonneg hb.le, norm_mul,
              Complex.norm_of_nonneg hc.le] at ht1
            rw [Complex.norm_of_nonneg hc.le] at ht2
            dsimp only [M_D]; nlinarith
          have hcm_norm : ‖(c : ℂ) - Complex.I * (b : ℂ)‖ = Real.sqrt (b ^ 2 + c ^ 2) := by
            have heq : (c : ℂ) - Complex.I * (b : ℂ) =
                ((c : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [heq, Complex.norm_def, Complex.normSq_add_mul_I]; congr 1; ring
          have hcp_norm : ‖(c : ℂ) + Complex.I * (b : ℂ)‖ = Real.sqrt (b ^ 2 + c ^ 2) := by
            have heq : (c : ℂ) + Complex.I * (b : ℂ) =
                ((c : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I := by ring
            rw [heq, Complex.norm_def, Complex.normSq_add_mul_I]; congr 1; ring
          have ht0 : ‖tsD b c (tsInvSingulant b c z) /
              (tsXoZ b c z * tsS b c (tsInvSingulant b c z) ^ 2)‖ ≤
              M_D / (c_Xz * r_loc ^ 4) := by
            rw [norm_div, norm_mul]
            exact div_le_div₀ hMD_pos.le hD_le (by positivity)
              (mul_le_mul (hXoZ_lb z hz) hS2_lb (by positivity) (norm_nonneg _))
          have ht1 : ‖Complex.I * χ₀ /
              (4 * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ)) * (χ₀ - z))‖ ≤
              ‖χ₀‖ / (4 * b * Real.sqrt (b ^ 2 + c ^ 2) * (r_loc / C₁) ^ 2) := by
            rw [norm_div, norm_mul, norm_I, one_mul, norm_mul, norm_mul, norm_mul, norm_ofNat,
              Complex.norm_of_nonneg hb.le, hcm_norm]
            exact div_le_div_of_nonneg_left hR₀.le (by positivity)
              (mul_le_mul_of_nonneg_left hd1_lb (by positivity))
          have ht2 : ‖Complex.I * starRingEnd ℂ χ₀ /
              (4 * (b : ℂ) * ((c : ℂ) + Complex.I * (b : ℂ)) * (starRingEnd ℂ χ₀ - z))‖ ≤
              ‖χ₀‖ / (4 * b * Real.sqrt (b ^ 2 + c ^ 2) * (r_loc / C₁) ^ 2) := by
            rw [norm_div, norm_mul, norm_I, one_mul, Complex.norm_conj, norm_mul, norm_mul,
              norm_mul, norm_ofNat, Complex.norm_of_nonneg hb.le, hcp_norm]
            exact div_le_div_of_nonneg_left hR₀.le (by positivity)
              (mul_le_mul_of_nonneg_left hd2_lb (by positivity))
          have hub_far : ‖ZRSub z‖ ≤ M_far := by
            dsimp only [ZRSub, M_far]
            have htri1 := norm_add_le
              (tsD b c (tsInvSingulant b c z) /
                  (tsXoZ b c z * tsS b c (tsInvSingulant b c z) ^ 2) -
                Complex.I * χ₀ / (4 * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ)) * (χ₀ - z)))
              (Complex.I * starRingEnd ℂ χ₀ /
                (4 * (b : ℂ) * ((c : ℂ) + Complex.I * (b : ℂ)) * (starRingEnd ℂ χ₀ - z)))
            have htri2 := norm_sub_le
              (tsD b c (tsInvSingulant b c z) /
                (tsXoZ b c z * tsS b c (tsInvSingulant b c z) ^ 2))
              (Complex.I * χ₀ / (4 * (b : ℂ) * ((c : ℂ) - Complex.I * (b : ℂ)) * (χ₀ - z)))
            linarith
          have hd1_ub : ‖χ₀ - z‖ ≤ R_ub := by
            rw [tsShrunkPacMan_def, pacManDomain_def] at hz
            have hlt := (mem_ball_zero_iff.mp hz.1).le
            have hδ8 := tsPacManDelta_le_eighth b c
            have htri := norm_sub_le χ₀ z
            dsimp only [R_ub]; nlinarith
          have h1_k : 1 ≤ K₀ * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) +
              ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) := by
            have h1 : (K₀)⁻¹ ≤ ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by
              dsimp only [K₀]
              rw [Real.rpow_neg hd1_pos.le, ← Real.sqrt_eq_rpow]
              exact inv_anti₀ (Real.sqrt_pos.mpr hd1_pos) (Real.sqrt_le_sqrt hd1_ub)
            have h2 : 0 ≤ ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_nonneg hd2_pos.le _
            calc
              1 = K₀ * (K₀)⁻¹ := (mul_inv_cancel₀ hK₀_pos.ne').symm
              _ ≤ K₀ * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) +
                    ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_left (by linarith) hK₀_pos.le
          have hm_far : ‖ZRSub z‖ ≤ M_far * K₀ *
              (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) + ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) := by
            have h := mul_le_mul_of_nonneg_left h1_k hMfar_pos.le
            rw [mul_one] at h
            exact (hub_far.trans h).trans_eq (by ring)
          have hl_nn : 0 ≤ M_loc * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) +
              ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) :=
            mul_nonneg hMloc_pos.le
              (add_nonneg (Real.rpow_nonneg hd1_pos.le _) (Real.rpow_nonneg hd2_pos.le _))
          linarith
    rw [hZSub_eq, norm_mul]
    calc
      ‖tsCW b c‖ * ‖ZRSub z‖
        ≤ (‖tsCW b c‖ + 1) * ((M_loc + M_far * K₀) *
            (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) + ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul (by linarith) hZR_bound (norm_nonneg _) (by positivity)
      _ = M_tot * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) + ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) := by
          dsimp only [M_tot]; ring
  exact tsShrunkPacMan_taylorCoeff_bound hb hc hMtot_pos.le
    (differentiableOn_tsZSub hb hc) hZSub_ub

/-- Exact Taylor decomposition of `tsZ` into `tsZSub` and its two simple poles, yielding geometric
`O(‖χ_0‖^{-r})` Taylor bounds on `tsZ` and `tsKW`. -/
theorem exists_tsZ_and_tsKW_coeff_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_ZW > 0,
      (∀ r : ℕ, ‖tsTaylorCoeff (tsZ b c) r‖ ≤ C_ZW / ‖tsSingulant₀ b c‖ ^ r) ∧
      (∀ r : ℕ, ‖tsTaylorCoeff (tsKW b c) r‖ ≤ C_ZW / ‖tsSingulant₀ b c‖ ^ r) := by
  obtain ⟨C_sub, hCsub_pos, hCsub⟩ := exists_tsZSub_bound hb hc
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hχb_ne : starRingEnd ℂ χ₀ ≠ 0 := star_ne_zero.mpr hχ_ne
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  set c_p : ℂ := χ₀ / (4 * Real.sqrt 2 * Real.pi)
  set c_m : ℂ := (((c : ℂ) - Complex.I * (b : ℂ)) / ((c : ℂ) + Complex.I * (b : ℂ))) *
    starRingEnd ℂ χ₀ / (4 * Real.sqrt 2 * Real.pi)
  have hev : tsZ b c =ᶠ[𝓝 0] fun z ↦
      tsZSub b c z - c_p * (χ₀ - z) ^ (-((1 : ℕ) : ℤ)) +
        c_m * (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ)) := by
    filter_upwards [(isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)]
      with z hz
    obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hz
    have hd1' : χ₀ - z ≠ 0 := hd1
    have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
    have hχ' : tsSingulant₀ b c = χ₀ := rfl
    rw [tsZSub_def, hχ']
    dsimp only [c_p, c_m]
    simp only [Nat.cast_one, zpow_neg_one]
    have hc_ne : (4 * Real.sqrt 2 * Real.pi : ℂ) ≠ 0 := by
      have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (by norm_num) hs2) hpi
    field_simp [hd1', hd2', hc_ne]
    ring
  have hZ_bound : ∀ r : ℕ, ‖tsTaylorCoeff (tsZ b c) r‖ ≤
      (C_sub + (‖c_p‖ + ‖c_m‖) / ‖χ₀‖ + 1) / ‖χ₀‖ ^ r := by
    intro r
    have hsub_an : AnalyticAt ℂ (tsZSub b c) 0 :=
      (differentiableOn_tsZSub hb hc).analyticAt
        ((isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc))
    have hp1_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
      (analyticAt_const.sub analyticAt_id).zpow (by simpa using hχ_ne)
    have hp2_an : AnalyticAt ℂ (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
      (analyticAt_const.sub analyticAt_id).zpow (by simpa using hχb_ne)
    have hcp1_an : AnalyticAt ℂ (fun z ↦ c_p * (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
      analyticAt_const.mul hp1_an
    have hcm2_an : AnalyticAt ℂ (fun z ↦ c_m * (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
      analyticAt_const.mul hp2_an
    have hsub1_an : AnalyticAt ℂ
        (fun z ↦ tsZSub b c z - c_p * (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
      hsub_an.sub hcp1_an
    rw [tsTaylorCoeff_congr_nhds hev,
      tsTaylorCoeff_add hsub1_an hcm2_an r,
      tsTaylorCoeff_sub hsub_an hcp1_an r,
      tsTaylorCoeff_const_mul c_p hp1_an r, tsTaylorCoeff_const_mul c_m hp2_an r,
      tsTaylorCoeff_inv_sub_pow hχ_ne le_rfl r, tsTaylorCoeff_inv_sub_pow hχb_ne le_rfl r]
    have hgam_eq : Real.Gamma ((1 : ℕ) + (r : ℝ)) / (Real.Gamma (1 : ℕ) * r.factorial) = 1 := by
      have hrw : ((1 : ℕ) : ℝ) + (r : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      rw [hrw, Real.Gamma_nat_eq_factorial, Nat.cast_one, Real.Gamma_one, one_mul, div_self]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    rw [hgam_eq, Complex.ofReal_one, show 1 + r = r + 1 by omega]
    have h1 : ‖tsTaylorCoeff (tsZSub b c) r‖ ≤ C_sub / ‖χ₀‖ ^ r := by
      have hsq : 1 ≤ Real.sqrt ((r : ℝ) + 1) := by
        calc
          (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt ((r : ℝ) + 1) := Real.sqrt_le_sqrt (by norm_cast; omega)
      exact (hCsub r).trans (div_le_div_of_nonneg_left hCsub_pos.le (pow_pos hR₀ r)
        (le_mul_of_one_le_left (pow_nonneg hR₀.le r) hsq))
    have hp1_le : ‖c_p * (1 / χ₀ ^ (r + 1))‖ ≤ (‖c_p‖ / ‖χ₀‖) / ‖χ₀‖ ^ r := by
      rw [norm_mul, one_div, norm_inv, Complex.norm_pow, pow_succ]
      exact le_of_eq (by field_simp [hR₀.ne'])
    have hp2_le : ‖c_m * (1 / starRingEnd ℂ χ₀ ^ (r + 1))‖ ≤ (‖c_m‖ / ‖χ₀‖) / ‖χ₀‖ ^ r := by
      rw [norm_mul, one_div, norm_inv, Complex.norm_pow, Complex.norm_conj, pow_succ]
      exact le_of_eq (by field_simp [hR₀.ne'])
    have ht1 := norm_add_le
      (tsTaylorCoeff (tsZSub b c) r - c_p * (1 / χ₀ ^ (r + 1)))
      (c_m * (1 / starRingEnd ℂ χ₀ ^ (r + 1)))
    have ht2 := norm_sub_le (tsTaylorCoeff (tsZSub b c) r) (c_p * (1 / χ₀ ^ (r + 1)))
    have hsum : C_sub / ‖χ₀‖ ^ r + (‖c_p‖ / ‖χ₀‖) / ‖χ₀‖ ^ r + (‖c_m‖ / ‖χ₀‖) / ‖χ₀‖ ^ r ≤
        (C_sub + (‖c_p‖ + ‖c_m‖) / ‖χ₀‖ + 1) / ‖χ₀‖ ^ r := by
      have hrw : C_sub / ‖χ₀‖ ^ r + (‖c_p‖ / ‖χ₀‖) / ‖χ₀‖ ^ r + (‖c_m‖ / ‖χ₀‖) / ‖χ₀‖ ^ r =
          (C_sub + (‖c_p‖ + ‖c_m‖) / ‖χ₀‖) / ‖χ₀‖ ^ r := by ring
      rw [hrw]
      exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hR₀.le r)
    linarith
  set C_Z : ℝ := C_sub + (‖c_p‖ + ‖c_m‖) / ‖χ₀‖ + 1
  have hCZ_pos : 0 < C_Z := by dsimp only [C_Z]; positivity
  set C_ZW : ℝ := max C_Z (C_Z / ‖χ₀‖)
  refine ⟨C_ZW, lt_max_of_lt_left hCZ_pos, fun r ↦ ?_, fun r ↦ ?_⟩
  · exact (hZ_bound r).trans (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hR₀.le r))
  · have hZ_an : AnalyticAt ℂ (tsZ b c) 0 :=
      (differentiableOn_tsZ hb hc).analyticAt
        ((isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc))
    rw [tsKW_def, tsTaylorCoeff_dslope hZ_an r]
    calc
      ‖tsTaylorCoeff (tsZ b c) (r + 1)‖ ≤ C_Z / ‖χ₀‖ ^ (r + 1) := hZ_bound (r + 1)
      _ = (C_Z / ‖χ₀‖) / ‖χ₀‖ ^ r := by rw [pow_succ]; field_simp [hR₀.ne']
      _ ≤ C_ZW / ‖χ₀‖ ^ r := div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hR₀.le r)

/-! ### Reusable square-root convolution and `P_2` / `tsZSub` Taylor helpers -/

theorem sum_inv_sqrt_le_two_sqrt (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), (1 : ℝ) / Real.sqrt ((k : ℝ) + 1) ≤
      2 * Real.sqrt ((r : ℝ) + 1) := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have hs2 : 0 < Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr hn2
    have hstep : (1 : ℝ) / Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) ≤
        2 * (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) - Real.sqrt ((n : ℝ) + 1)) := by
      rw [div_le_iff₀ hs2]
      have hdiff : (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) - Real.sqrt ((n : ℝ) + 1)) *
          (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) + Real.sqrt ((n : ℝ) + 1)) = 1 := by
        have hc : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
        rw [hc]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 2 by positivity), Real.sq_sqrt hn1.le]
      have hle : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      nlinarith
    linarith

theorem conv_inv_sqrt_le_six (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1),
      (1 : ℝ) / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt (((r - k : ℕ) : ℝ) + 1)) ≤ 6 := by
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hsr_pos : 0 < Real.sqrt ((r : ℝ) + 1) := Real.sqrt_pos.mpr hr1_pos
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hterm : ∀ k ∈ Finset.range (r + 1),
      (1 : ℝ) / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt (((r - k : ℕ) : ℝ) + 1)) ≤
        (Real.sqrt 2 / Real.sqrt ((r : ℝ) + 1)) *
          ((1 : ℝ) / Real.sqrt ((k : ℝ) + 1) +
            (1 : ℝ) / Real.sqrt (((r - k : ℕ) : ℝ) + 1)) := by
    intro k hk
    have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hs_k : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hs_rk : 0 < Real.sqrt (((r - k : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    by_cases h2k : 2 * k ≤ r
    · have hrk_ge : (r : ℝ) + 1 ≤ 2 * (((r - k : ℕ) : ℝ) + 1) := by
        rw [Nat.cast_sub hk_le]
        have : (2 : ℝ) * (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast h2k
        linarith
      have hsq_ge : Real.sqrt ((r : ℝ) + 1) / Real.sqrt 2 ≤
          Real.sqrt (((r - k : ℕ) : ℝ) + 1) := by
        rw [div_le_iff₀ hs2_pos, ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by linarith)
      have h1 : (1 : ℝ) / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt (((r - k : ℕ) : ℝ) + 1)) ≤
          (Real.sqrt 2 / Real.sqrt ((r : ℝ) + 1)) * ((1 : ℝ) / Real.sqrt ((k : ℝ) + 1)) := by
        calc
          (1 : ℝ) / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt (((r - k : ℕ) : ℝ) + 1))
            ≤ 1 / (Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((r : ℝ) + 1) / Real.sqrt 2)) :=
              one_div_le_one_div_of_le (mul_pos hs_k (div_pos hsr_pos hs2_pos))
                (mul_le_mul_of_nonneg_left hsq_ge hs_k.le)
          _ = (Real.sqrt 2 / Real.sqrt ((r : ℝ) + 1)) * ((1 : ℝ) / Real.sqrt ((k : ℝ) + 1)) := by
              field_simp [hs_k.ne', hs2_pos.ne', hsr_pos.ne']
      have hextra : 0 ≤ (Real.sqrt 2 / Real.sqrt ((r : ℝ) + 1)) *
          ((1 : ℝ) / Real.sqrt (((r - k : ℕ) : ℝ) + 1)) := by positivity
      linarith
    · have hk_ge : (r : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by
        have : r + 1 ≤ 2 * k := by omega
        have hc : ((r + 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_le.mpr this
        push_cast at hc; linarith
      have hsq_ge : Real.sqrt ((r : ℝ) + 1) / Real.sqrt 2 ≤ Real.sqrt ((k : ℝ) + 1) := by
        rw [div_le_iff₀ hs2_pos, ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by linarith)
      have h1 : (1 : ℝ) / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt (((r - k : ℕ) : ℝ) + 1)) ≤
          (Real.sqrt 2 / Real.sqrt ((r : ℝ) + 1)) *
            ((1 : ℝ) / Real.sqrt (((r - k : ℕ) : ℝ) + 1)) := by
        calc
          (1 : ℝ) / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt (((r - k : ℕ) : ℝ) + 1))
            ≤ 1 / ((Real.sqrt ((r : ℝ) + 1) / Real.sqrt 2) *
                Real.sqrt (((r - k : ℕ) : ℝ) + 1)) :=
              one_div_le_one_div_of_le (mul_pos (div_pos hsr_pos hs2_pos) hs_rk)
                (mul_le_mul_of_nonneg_right hsq_ge hs_rk.le)
          _ = (Real.sqrt 2 / Real.sqrt ((r : ℝ) + 1)) *
                ((1 : ℝ) / Real.sqrt (((r - k : ℕ) : ℝ) + 1)) := by
              field_simp [hs_rk.ne', hs2_pos.ne', hsr_pos.ne']
      have hextra : 0 ≤ (Real.sqrt 2 / Real.sqrt ((r : ℝ) + 1)) *
          ((1 : ℝ) / Real.sqrt ((k : ℝ) + 1)) := by positivity
      linarith
  have hrefl : ∑ k ∈ Finset.range (r + 1), (1 : ℝ) / Real.sqrt (((r - k : ℕ) : ℝ) + 1) =
      ∑ k ∈ Finset.range (r + 1), (1 : ℝ) / Real.sqrt ((k : ℝ) + 1) :=
    Finset.sum_range_reflect (fun k ↦ (1 : ℝ) / Real.sqrt ((k : ℝ) + 1)) (r + 1)
  have hsum_le := (Finset.sum_le_sum hterm).trans_eq
    (by rw [← Finset.mul_sum, Finset.sum_add_distrib, hrefl])
  have h4 : (Real.sqrt 2 / Real.sqrt ((r : ℝ) + 1)) *
      (∑ k ∈ Finset.range (r + 1), (1 : ℝ) / Real.sqrt ((k : ℝ) + 1) +
        ∑ k ∈ Finset.range (r + 1), (1 : ℝ) / Real.sqrt ((k : ℝ) + 1)) ≤ 4 * Real.sqrt 2 := by
    calc
      (Real.sqrt 2 / Real.sqrt ((r : ℝ) + 1)) *
          (∑ k ∈ Finset.range (r + 1), (1 : ℝ) / Real.sqrt ((k : ℝ) + 1) +
            ∑ k ∈ Finset.range (r + 1), (1 : ℝ) / Real.sqrt ((k : ℝ) + 1))
        ≤ (Real.sqrt 2 / Real.sqrt ((r : ℝ) + 1)) *
            (2 * Real.sqrt ((r : ℝ) + 1) + 2 * Real.sqrt ((r : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add (sum_inv_sqrt_le_two_sqrt r)
            (sum_inv_sqrt_le_two_sqrt r)) (by positivity)
      _ = 4 * Real.sqrt 2 := by field_simp [hsr_pos.ne']; ring
  have hs2_lt : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith

theorem tsP2_taylorCoeff_bound_and_vanish {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c) :
    (∀ r : ℕ, ‖tsTaylorCoeff (tsP2 b c) r‖ ≤ 2 / ‖tsSingulant₀ b c‖ ^ r) ∧
      (∀ r : ℕ, 3 ≤ r → tsTaylorCoeff (tsP2 b c) r = 0) := by
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb hc)
  have hid_an : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
  have hP2_ex : tsP2 b c = fun z ↦
      (1 : ℂ) - (1 / χ₀ + 1 / starRingEnd ℂ χ₀) * z +
        (1 / (χ₀ * starRingEnd ℂ χ₀)) * z ^ 2 := by
    ext z; rw [tsP2_def]; ring
  set f_lin : ℂ → ℂ := fun z ↦ (1 / χ₀ + 1 / starRingEnd ℂ χ₀) * z
  set f_quad : ℂ → ℂ := fun z ↦ (1 / (χ₀ * starRingEnd ℂ χ₀)) * z ^ 2
  set f_01 : ℂ → ℂ := fun z ↦ (1 : ℂ) - f_lin z
  have hfl_an : AnalyticAt ℂ f_lin 0 := analyticAt_const.mul hid_an
  have hfq_an : AnalyticAt ℂ f_quad 0 := analyticAt_const.mul (hid_an.pow 2)
  have hf01_an : AnalyticAt ℂ f_01 0 := analyticAt_const.sub hfl_an
  have hsq_an : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2) 0 := hid_an.pow 2
  have hid_ge2 : ∀ k : ℕ, 2 ≤ k → tsTaylorCoeff (fun z : ℂ ↦ z) k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [tsTaylorCoeff_def, iteratedDeriv_succ', iteratedDeriv_succ']
    simp
  have hsq_ge3 : ∀ k : ℕ, 3 ≤ k → tsTaylorCoeff (fun z : ℂ ↦ z ^ 2) k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have hd2 : deriv (deriv (fun z : ℂ ↦ z ^ 2)) = fun _ ↦ (2 : ℂ) := by
      ext z
      have h1 : deriv (fun w : ℂ ↦ w ^ 2) = fun w ↦ 2 * w := by
        ext w
        simp
      rw [h1]
      simp
    rw [tsTaylorCoeff_def, iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', hd2]
    simp
  have hvan : ∀ r : ℕ, 3 ≤ r → tsTaylorCoeff (tsP2 b c) r = 0 := by
    intro r hr
    rw [hP2_ex, tsTaylorCoeff_add hf01_an hfq_an r,
      tsTaylorCoeff_sub analyticAt_const hfl_an r,
      tsTaylorCoeff_const _ r, tsTaylorCoeff_const_mul _ hid_an r,
      tsTaylorCoeff_const_mul _ hsq_an r,
      hid_ge2 r (by omega), hsq_ge3 r hr]
    simp [show r ≠ 0 by omega]
  refine ⟨fun r ↦ ?_, hvan⟩
  rcases r with _ | _ | _ | r
  · simp [tsP2_def]
  · rw [hP2_ex, zero_add, pow_one, tsTaylorCoeff_add hf01_an hfq_an 1,
      tsTaylorCoeff_sub analyticAt_const hfl_an 1,
      tsTaylorCoeff_const _ 1, tsTaylorCoeff_const_mul _ hid_an 1,
      tsTaylorCoeff_const_mul _ hsq_an 1,
      tsTaylorCoeff_pow_vanish hid_an rfl 2 1 (by omega)]
    have hid1 : tsTaylorCoeff (fun z : ℂ ↦ z) 1 = 1 := by
      simp [tsTaylorCoeff_def, iteratedDeriv_succ]
    simp only [one_ne_zero, ↓reduceIte, hid1, mul_one, mul_zero, add_zero, zero_sub, norm_neg]
    have ht := norm_add_le (1 / χ₀) (1 / starRingEnd ℂ χ₀)
    rw [norm_div, norm_one, norm_div, norm_one, Complex.norm_conj] at ht
    linarith [show 1 / ‖χ₀‖ + 1 / ‖χ₀‖ = 2 / ‖χ₀‖ by ring]
  · rw [hP2_ex, zero_add, tsTaylorCoeff_add hf01_an hfq_an 2,
      tsTaylorCoeff_sub analyticAt_const hfl_an 2,
      tsTaylorCoeff_const _ 2, tsTaylorCoeff_const_mul _ hid_an 2,
      tsTaylorCoeff_const_mul _ hsq_an 2]
    have hid2 : tsTaylorCoeff (fun z : ℂ ↦ z) 2 = 0 := hid_ge2 2 le_rfl
    have hsq2 : tsTaylorCoeff (fun z : ℂ ↦ z ^ 2) 2 = 1 := by
      rw [show (fun z : ℂ ↦ z ^ 2) = fun z ↦ z * z by ext z; ring,
        tsTaylorCoeff_mul_id hid_an 1]
      simp [tsTaylorCoeff_def, iteratedDeriv_succ]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hid2, hsq2, mul_zero, sub_zero, zero_add, mul_one]
    rw [norm_div, norm_one, norm_mul, Complex.norm_conj, ← sq]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · rw [hvan (r + 3) (by omega), norm_zero]; positivity

theorem exists_tsP2_mul_tsZSub_coeff_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_PZS > 0, ∀ n : ℕ,
      ‖tsTaylorCoeff (fun z ↦ tsP2 b c z * tsZSub b c z) n‖ ≤
        C_PZS / (Real.sqrt ((n : ℝ) + 1) * ‖tsSingulant₀ b c‖ ^ n) := by
  obtain ⟨C_ZSub, hCZSub_pos, hCZSub⟩ := exists_tsZSub_bound hb hc
  obtain ⟨hP2_coeff, hP2_vanish⟩ := tsP2_taylorCoeff_bound_and_vanish hb.ne' hc
  set χ₀ := tsSingulant₀ b c
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr (tsSingulant₀_ne_zero hb.ne' hc)
  have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  refine ⟨12 * C_ZSub, by positivity, fun n ↦ ?_⟩
  have hP2_an : AnalyticAt ℂ (tsP2 b c) 0 :=
    (differentiableOn_tsP2 b c Set.univ).analyticAt Filter.univ_mem
  have hZS_an : AnalyticAt ℂ (tsZSub b c) 0 := (differentiableOn_tsZSub hb hc).analyticAt hpac
  rw [tsTaylorCoeff_mul hP2_an hZS_an n]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ‖tsTaylorCoeff (tsP2 b c) k * tsTaylorCoeff (tsZSub b c) (n - k)‖ ≤
        (if k ≤ 2 then (4 * C_ZSub) / (Real.sqrt ((n : ℝ) + 1) * ‖χ₀‖ ^ n) else 0) := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk2 : k ≤ 2
    · simp only [hk2, ↓reduceIte]
      rw [norm_mul]
      have hsq_cmp : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt (((n - k : ℕ) : ℝ) + 1) := by
        have h4 : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4, ← Real.sqrt_mul (by norm_num)]
        refine Real.sqrt_le_sqrt ?_
        rw [Nat.cast_sub hk_le]
        have hk2_r : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
        have hkn_r : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk_le
        rcases n with _ | _ | n
        · have hk0 : k = 0 := by omega
          subst hk0; norm_num
        · have hk1_r : (k : ℝ) ≤ 1 := by exact_mod_cast hk_le
          norm_num
          linarith
        · have hn2_r : (2 : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 2 ≤ n + 1 + 1 by omega)
          linarith
      have h1 := mul_le_mul (hP2_coeff k) (hCZSub (n - k)) (norm_nonneg _) (by positivity)
      calc
        ‖tsTaylorCoeff (tsP2 b c) k‖ * ‖tsTaylorCoeff (tsZSub b c) (n - k)‖
          ≤ (2 / ‖χ₀‖ ^ k) * (C_ZSub / (Real.sqrt (((n - k : ℕ) : ℝ) + 1) * ‖χ₀‖ ^ (n - k))) := h1
        _ = (4 * C_ZSub) / ((2 * Real.sqrt (((n - k : ℕ) : ℝ) + 1)) * ‖χ₀‖ ^ n) := by
            have hp : ‖χ₀‖ ^ k * ‖χ₀‖ ^ (n - k) = ‖χ₀‖ ^ n := by
              rw [← pow_add, Nat.add_sub_of_le hk_le]
            field_simp [hR₀.ne',
              (Real.sqrt_pos.mpr (show (0 : ℝ) < ((n - k : ℕ) : ℝ) + 1 by positivity)).ne']
            rw [hp]; ring
        _ ≤ (4 * C_ZSub) / (Real.sqrt ((n : ℝ) + 1) * ‖χ₀‖ ^ n) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right hsq_cmp (pow_nonneg hR₀.le n))
    · simp only [hk2, ↓reduceIte]
      rw [hP2_vanish k (by omega), zero_mul, norm_zero]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_filter]
  have hsub : (Finset.range (n + 1)).filter (· ≤ 2) ⊆ Finset.range 3 := by
    intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
    (by simp [Finset.sum_const]; ring)

end Papers.arxiv_2509_14763
