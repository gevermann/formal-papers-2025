module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Golovaty, Rostyslav Hryniv, Stanislav
   Lavrynenko, "Transmission resonances in scattering by $\delta'$-like combs", arXiv:2503.23837
   (v1), https://arxiv.org/abs/2503.23837, DOI: https://doi.org/10.1088/1751-8121/ade7da.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23837.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetries of the Transfer Matrix and Transmission Probability

Formalization of Section 3 (`\label{sec:transfer-matrix}`, lines 344–396) of `arXiv:2503.23837v1`
under standard Lean axioms:
- Trigonometric polynomial representation of $1 / t_n(\theta, k)$ and $\pi$-periodicity of
  $T_n(\theta, k)$ (`Theorem1` `(i)`).
- Reflection symmetry $M_n(\theta, \pi - k) = \overline{M_n(\theta, k)}$ and
  $T_n(\theta, \pi - k) = T_n(\theta, k)$ (`Theorem1` `(ii)`).
- Parameter symmetries $M_n(-\theta, k) = (-1)^n M_n(\theta, k)$,
  $M_n(\theta^{-1}, k) = \sigma_3 M_n(\theta, k) \sigma_3$, and
  $T_n(\theta, k) = T_n(-\theta, k) = T_n(\theta^{-1}, k)$ (`Theorem1` `(iii)`).

## Main declarations

- `invTransmissionAmp_trigonometric_poly`, `transmissionProb_periodic`: trigonometric polynomial
  expansion of $1 / t_n(\theta, k)$ and $\pi$-periodicity of $T_n(\theta, k)$.
- `combTransferMatrix_pi_sub`, `transmissionProb_symm_pi_sub`: reflection symmetry around
  $k = \pi / 2$.
- `combTransferMatrix_neg_theta`, `transmissionProb_neg_theta`,
  `singleTransferMatrix_inv_theta`, `combTransferMatrix_inv_theta`, `transmissionProb_inv_theta`:
  transfer-matrix and transmission-probability symmetries under $\theta \mapsto -\theta$ and
  $\theta \mapsto \theta^{-1}$.
- `not_combTransferMatrix_inv_theta_mul_eq_one`: counterexample showing
  $M_n(\theta^{-1}, k) M_n(\theta, k) \ne I$ at $n = 2$, $\theta = 2$, $k = \pi / 4$.
- `theorem1_transmissionProb_symmetries`: bundled statement of Theorem 1.

## Source correspondence

- `main.tex`, Section 3 (`\label{sec:transfer-matrix}`,
  lines 344–396).

## Formalization notes

- In `main.tex:378`, the paper writes $M_n(\theta^{-1}, k) = M_n^{-1}(\theta, k)$ alongside
  $M(\theta^{-1}, \kappa) = M^{-1}(\theta, \kappa)$. While $M(\theta^{-1}, \kappa) =
  M^{-1}(\theta, \kappa)$ holds (`singleTransferMatrix_inv_theta`), matrix inversion reverses
  product order for $n \ge 2$, so $M_n(\theta^{-1}, k) M_n(\theta, k) \ne I$ in general
  (`not_combTransferMatrix_inv_theta_mul_eq_one` at $n = 2$, $\theta = 2$, $k = \pi / 4$). The
  exact identity for all $n \ge 0$ is $M_n(\theta^{-1}, k) = \sigma_3 M_n(\theta, k) \sigma_3$
  with $\sigma_3 = \mathrm{diag}(1, -1)$ (`combTransferMatrix_inv_theta`), which still gives
  $t_n(\theta^{-1}, k) = t_n(\theta, k)$ and $T_n(\theta^{-1}, k) = T_n(\theta, k)$
  (`transmissionProb_inv_theta`).
-/

public section

namespace Papers.arxiv_2503_23837

open Complex

/-! ### Trigonometric polynomial expansion and periodicity (Theorem 1 (i)) -/

private lemma exp_two_I_mul_add_two_pi (z : ℂ) (j : ℕ) :
    Complex.exp (z + (j : ℂ) * (2 * Real.pi * Complex.I)) = Complex.exp z := by
  rw [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma exp_two_I_mul_sub_two_pi (z : ℂ) (j : ℕ) :
    Complex.exp (z - (j : ℂ) * (2 * Real.pi * Complex.I)) = Complex.exp z := by
  rw [sub_eq_add_neg, Complex.exp_add, ← mul_neg, Complex.exp_nat_mul, Complex.exp_neg,
    Complex.exp_two_pi_mul_I, inv_one, one_pow, mul_one]

private lemma exp_neg_two_I_nat_mul_add (n : ℕ) (m : Fin n) (k : ℝ) :
    Complex.exp (-2 * Complex.I * ((n : ℕ) : ℂ) * (k : ℂ)) *
        Complex.exp (2 * Complex.I * ((m : ℕ) : ℂ) * (k : ℂ)) =
      Complex.exp (-2 * Complex.I * (((n - (m : ℕ) : ℕ) : ℂ)) * (k : ℂ)) := by
  rw [← Complex.exp_add, Nat.cast_sub (le_of_lt m.isLt)]
  congr 1
  ring

private lemma exp_pos_two_I_nat_mul_add (n : ℕ) (m : Fin n) (k : ℝ) :
    Complex.exp (2 * Complex.I * ((n : ℕ) : ℂ) * (k : ℂ)) *
        Complex.exp (-2 * Complex.I * ((m : ℕ) : ℂ) * (k : ℂ)) =
      Complex.exp (2 * Complex.I * (((n - (m : ℕ) : ℕ) : ℂ)) * (k : ℂ)) := by
  rw [← Complex.exp_add, Nat.cast_sub (le_of_lt m.isLt)]
  congr 1
  ring

private lemma combTransferMatrix_col1_trig_poly (θ : ℝ) :
    ∀ {n : ℕ}, 1 ≤ n →
      ∃ a b : Fin n → ℂ, ∀ k : ℝ,
        combTransferMatrix θ k n 0 1 =
          ∑ m : Fin n, a m * Complex.exp (-2 * Complex.I * (m : ℕ) * k) ∧
        combTransferMatrix θ k n 1 1 =
          ∑ m : Fin n, b m * Complex.exp (2 * Complex.I * (m : ℕ) * k)
  | 0, hn => by omega
  | 1, _ => by
    refine ⟨fun _ => ((1 / (2 * θ) : ℝ) : ℂ) * ((θ ^ 2 - 1 : ℝ) : ℂ),
      fun _ => ((1 / (2 * θ) : ℝ) : ℂ) * ((θ ^ 2 + 1 : ℝ) : ℂ), fun k => ?_⟩
    simp
  | n + 2, _ => by
    obtain ⟨a, b, ih⟩ := combTransferMatrix_col1_trig_poly θ (n := n + 1) (by omega)
    let c1 : ℂ := ((1 / (2 * θ) : ℝ) : ℂ) * ((θ ^ 2 + 1 : ℝ) : ℂ)
    let c2 : ℂ := ((1 / (2 * θ) : ℝ) : ℂ) * ((θ ^ 2 - 1 : ℝ) : ℂ)
    let a' : Fin (n + 2) → ℂ := fun r =>
      (if h : (r : ℕ) < n + 1 then c1 * a ⟨r, h⟩ else 0) +
        (if h : 1 ≤ (r : ℕ) then c2 * b ⟨n + 1 - r, by omega⟩ else 0)
    let b' : Fin (n + 2) → ℂ := fun r =>
      (if h : (r : ℕ) < n + 1 then c1 * b ⟨r, h⟩ else 0) +
        (if h : 1 ≤ (r : ℕ) then c2 * a ⟨n + 1 - r, by omega⟩ else 0)
    refine ⟨a', b', fun k => ?_⟩
    obtain ⟨ih01, ih11⟩ := ih k
    have hsum_cast :
        ∀ (F : Fin (n + 1) → ℂ) (e : Fin (n + 2) → ℂ),
          (∑ r : Fin (n + 2),
              (if h : (r : ℕ) < n + 1 then F ⟨r, h⟩ else 0) * e r) =
            ∑ m : Fin (n + 1), F m * e m.castSucc := by
      intro F e
      rw [Fin.sum_univ_castSucc]
      have hlast_cond : ¬ (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) < n + 1) := by simp
      rw [dite_eq_right hlast_cond, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hm_lt : ((m.castSucc : Fin (n + 2)) : ℕ) < n + 1 := m.isLt
      rw [dite_eq_left hm_lt]
      rfl
    have hsum_succ :
        ∀ (G : Fin (n + 1) → ℂ) (e : Fin (n + 2) → ℂ),
          (∑ r : Fin (n + 2),
              (if h : 1 ≤ (r : ℕ) then G ⟨n + 1 - r, by omega⟩ else 0) * e r) =
            ∑ m : Fin (n + 1), G m * e ⟨n + 1 - (m : ℕ), by omega⟩ := by
      intro G e
      rw [Fin.sum_univ_succ]
      have hzero_cond : ¬ (1 ≤ ((0 : Fin (n + 2)) : ℕ)) := by simp
      rw [dite_eq_right hzero_cond, zero_mul, zero_add]
      have hstep :
          (∑ m : Fin (n + 1),
              (if h : 1 ≤ ((m.succ : Fin (n + 2)) : ℕ) then
                  G ⟨n + 1 - m.succ, by omega⟩ else 0) * e m.succ) =
            ∑ m : Fin (n + 1), G m.rev * e m.succ := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have h1 : 1 ≤ ((m.succ : Fin (n + 2)) : ℕ) := by simp
        rw [dite_eq_left h1]
        congr 2
      rw [hstep]
      refine Fintype.sum_equiv Fin.revPerm
        (fun m : Fin (n + 1) => G m.rev * e m.succ)
        (fun m : Fin (n + 1) => G m * e ⟨n + 1 - (m : ℕ), by omega⟩) fun m => ?_
      simp only [Fin.revPerm_apply, Fin.val_rev]
      congr 2
      ext
      simp only [Fin.val_succ]
      omega
    have hexp01 :
        (∑ m : Fin (n + 1),
            b m * Complex.exp (-2 * Complex.I * (((n + 1 - (m : ℕ) : ℕ) : ℂ)) * k)) =
          Complex.exp (-2 * Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ) * k) *
            ∑ m : Fin (n + 1), b m * Complex.exp (2 * Complex.I * (m : ℕ) * k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      calc
        b m * Complex.exp (-2 * Complex.I * (((n + 1 - (m : ℕ) : ℕ) : ℂ)) * k)
            = b m * (Complex.exp (-2 * Complex.I * ((n + 1 : ℕ) : ℂ) * k) *
                Complex.exp (2 * Complex.I * (m : ℕ) * k)) := by
              rw [exp_neg_two_I_nat_mul_add (n + 1) m k]
        _ = Complex.exp (-2 * Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ) * k) *
              (b m * Complex.exp (2 * Complex.I * (m : ℕ) * k)) := by
              simp only [Complex.ofReal_natCast]
              ring
    have hexp11 :
        (∑ m : Fin (n + 1),
            a m * Complex.exp (2 * Complex.I * (((n + 1 - (m : ℕ) : ℕ) : ℂ)) * k)) =
          Complex.exp (2 * Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ) * k) *
            ∑ m : Fin (n + 1), a m * Complex.exp (-2 * Complex.I * (m : ℕ) * k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      calc
        a m * Complex.exp (2 * Complex.I * (((n + 1 - (m : ℕ) : ℕ) : ℂ)) * k)
            = a m * (Complex.exp (2 * Complex.I * ((n + 1 : ℕ) : ℂ) * k) *
                Complex.exp (-2 * Complex.I * (m : ℕ) * k)) := by
              rw [exp_pos_two_I_nat_mul_add (n + 1) m k]
        _ = Complex.exp (2 * Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ) * k) *
              (a m * Complex.exp (-2 * Complex.I * (m : ℕ) * k)) := by
              simp only [Complex.ofReal_natCast]
              ring
    refine ⟨?_, ?_⟩
    · simp only [a', add_mul, Finset.sum_add_distrib]
      rw [hsum_cast (fun m => c1 * a m), hsum_succ (fun m => c2 * b m)]
      simp only [Fin.val_castSucc, mul_assoc, ← Finset.mul_sum]
      have h01' :
          (∑ i : Fin (n + 1), b i * Complex.exp (-2 * (Complex.I * (↑(n + 1 - ↑i) * ↑k)))) =
            Complex.exp (-2 * Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ) * k) *
              ∑ i : Fin (n + 1), b i * Complex.exp (2 * (Complex.I * (↑↑i * ↑k))) := by
        simpa only [mul_assoc] using hexp01
      rw [h01']
      simp only [← mul_assoc] at ih01 ih11 ⊢
      rw [← ih01, ← ih11, combTransferMatrix_succ]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, singleTransferMatrix_apply_00,
        singleTransferMatrix_apply_01, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_natCast, Nat.cast_add, Nat.cast_one, c1, c2]
      ring
    · simp only [b', add_mul, Finset.sum_add_distrib]
      rw [hsum_cast (fun m => c1 * b m), hsum_succ (fun m => c2 * a m)]
      simp only [Fin.val_castSucc, mul_assoc, ← Finset.mul_sum]
      have h11' :
          (∑ i : Fin (n + 1), a i * Complex.exp (2 * (Complex.I * (↑(n + 1 - ↑i) * ↑k)))) =
            Complex.exp (2 * Complex.I * (((n + 1 : ℕ) : ℝ) : ℂ) * k) *
              ∑ i : Fin (n + 1), a i * Complex.exp (-2 * (Complex.I * (↑↑i * ↑k))) := by
        simpa only [mul_assoc] using hexp11
      rw [h11']
      simp only [← mul_assoc] at ih01 ih11 ⊢
      rw [← ih01, ← ih11, combTransferMatrix_succ]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, singleTransferMatrix_apply_10,
        singleTransferMatrix_apply_11, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_natCast, Nat.cast_add, Nat.cast_one, c1, c2]
      ring

/-- Trigonometric polynomial expansion of $1 / t_n(\theta, k)$ (`main.tex:361-363`):
for every $n \ge 1$, there exist coefficients $c_0, \dots, c_{n-1} \in \mathbb{C}$ independent of
$k$ such that $1 / t_n(\theta, k) = \sum_{m=0}^{n-1} c_m e^{2imk}$ for all $k \in \mathbb{R}$. -/
theorem invTransmissionAmp_trigonometric_poly (θ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : Fin n → ℂ, ∀ k : ℝ,
      invTransmissionAmp θ k n =
        ∑ m : Fin n, c m * Complex.exp (2 * Complex.I * (m : ℕ) * k) := by
  obtain ⟨_, b, hb⟩ := combTransferMatrix_col1_trig_poly θ hn
  exact ⟨b, fun k => (hb k).2⟩

private lemma singleTransferMatrix_add_pi (θ : ℝ) (j : ℕ) (k : ℝ) :
    singleTransferMatrix θ ((j : ℝ) * (k + Real.pi)) =
      singleTransferMatrix θ ((j : ℝ) * k) := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, singleTransferMatrix_apply_00,
      singleTransferMatrix_apply_01, singleTransferMatrix_apply_10,
      singleTransferMatrix_apply_11, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_add]
  · have harg :
        -2 * Complex.I * ((j : ℂ) * ((k : ℂ) + Real.pi)) =
          -2 * Complex.I * ((j : ℂ) * (k : ℂ)) - (j : ℂ) * (2 * Real.pi * Complex.I) := by
      ring
    rw [harg, exp_two_I_mul_sub_two_pi]
  · have harg :
        2 * Complex.I * ((j : ℂ) * ((k : ℂ) + Real.pi)) =
          2 * Complex.I * ((j : ℂ) * (k : ℂ)) + (j : ℂ) * (2 * Real.pi * Complex.I) := by
      ring
    rw [harg, exp_two_I_mul_add_two_pi]

/-- $\pi$-periodicity of the transmission probability in $k$ (`Theorem1` `(i)`,
`main.tex:348`). -/
theorem transmissionProb_periodic (θ : ℝ) (n : ℕ) (k : ℝ) :
    transmissionProb θ (k + Real.pi) n = transmissionProb θ k n := by
  have hM : combTransferMatrix θ (k + Real.pi) n = combTransferMatrix θ k n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [combTransferMatrix_succ, combTransferMatrix_succ, singleTransferMatrix_add_pi, ih]
  rw [transmissionProb_eq_inv_normSq, transmissionProb_eq_inv_normSq, invTransmissionAmp_def,
    invTransmissionAmp_def, hM]

/-! ### Reflection and parameter symmetries (Theorem 1 (ii)–(iii)) -/

private lemma singleTransferMatrix_pi_sub (θ : ℝ) (j : ℕ) (k : ℝ) :
    singleTransferMatrix θ ((j : ℝ) * (Real.pi - k)) =
      (singleTransferMatrix θ ((j : ℝ) * k)).map star := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.map_apply, singleTransferMatrix_apply_00,
      singleTransferMatrix_apply_01, singleTransferMatrix_apply_10,
      singleTransferMatrix_apply_11, Complex.star_def, map_mul, map_sub, map_ofNat,
      Complex.conj_ofReal, Complex.conj_natCast, ← Complex.exp_conj, map_neg, Complex.conj_I,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sub]
  · have harg :
        -2 * Complex.I * ((j : ℂ) * (Real.pi - (k : ℂ))) =
          -(-2 * Complex.I) * ((j : ℂ) * (k : ℂ)) - (j : ℂ) * (2 * Real.pi * Complex.I) := by
      ring
    rw [harg, exp_two_I_mul_sub_two_pi]
    congr 2
    ring
  · have harg :
        2 * Complex.I * ((j : ℂ) * (Real.pi - (k : ℂ))) =
          -(2 * Complex.I) * ((j : ℂ) * (k : ℂ)) + (j : ℂ) * (2 * Real.pi * Complex.I) := by
      ring
    rw [harg, exp_two_I_mul_add_two_pi]
    congr 2
    ring

private lemma matrix_mul_map_star (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Complex-conjugation symmetry $M_n(\theta, \pi - k) = \overline{M_n(\theta, k)}$
(`main.tex:366`). -/
theorem combTransferMatrix_pi_sub (θ k : ℝ) (n : ℕ) :
    combTransferMatrix θ (Real.pi - k) n = (combTransferMatrix θ k n).map star := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [combTransferMatrix_succ, combTransferMatrix_succ, singleTransferMatrix_pi_sub, ih,
      matrix_mul_map_star]

/-- Reflection symmetry $T_n(\theta, \pi - k) = T_n(\theta, k)$ (`Theorem1` `(ii)`,
`main.tex:349`). -/
theorem transmissionProb_symm_pi_sub (θ k : ℝ) (n : ℕ) :
    transmissionProb θ (Real.pi - k) n = transmissionProb θ k n := by
  rw [transmissionProb_eq_inv_normSq, transmissionProb_eq_inv_normSq, invTransmissionAmp_def,
    invTransmissionAmp_def, combTransferMatrix_pi_sub, Matrix.map_apply, Complex.star_def,
    Complex.normSq_conj]

private lemma singleTransferMatrix_neg_theta (θ z : ℝ) :
    singleTransferMatrix (-θ) z = (-1 : ℂ) • singleTransferMatrix θ z := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [singleTransferMatrix_apply_00, singleTransferMatrix_apply_01,
      singleTransferMatrix_apply_10, singleTransferMatrix_apply_11]

/-- Sign-reversal relation $M_n(-\theta, k) = (-1)^n M_n(\theta, k)$ (`main.tex:368`). -/
theorem combTransferMatrix_neg_theta (θ k : ℝ) (n : ℕ) :
    combTransferMatrix (-θ) k n = ((-1 : ℂ) ^ n) • combTransferMatrix θ k n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [combTransferMatrix_succ, combTransferMatrix_succ, singleTransferMatrix_neg_theta, ih,
      smul_mul_smul_comm, pow_succ']

/-- Invariance of the transmission probability under $\theta \mapsto -\theta$
(`Theorem1` `(iii)`, `main.tex:350-354`). -/
theorem transmissionProb_neg_theta (θ k : ℝ) (n : ℕ) :
    transmissionProb (-θ) k n = transmissionProb θ k n := by
  have hsign : Complex.normSq ((-1 : ℂ) ^ n) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_pow, norm_neg, norm_one, one_pow, one_pow]
  rw [transmissionProb_eq_inv_normSq, transmissionProb_eq_inv_normSq, invTransmissionAmp_def,
    invTransmissionAmp_def, combTransferMatrix_neg_theta, Matrix.smul_apply, smul_eq_mul,
    Complex.normSq_mul, hsign, one_mul]

/-- Single-site reciprocal identity $M(\theta^{-1}, z) M(\theta, z) = I$ (`main.tex:378`). -/
theorem singleTransferMatrix_inv_theta {θ : ℝ} (hθ : θ ≠ 0) (z : ℝ) :
    singleTransferMatrix θ⁻¹ z * singleTransferMatrix θ z = 1 := by
  have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  have hexp :
      Complex.exp (-2 * Complex.I * (z : ℂ)) * Complex.exp (2 * Complex.I * (z : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have h0 : -2 * Complex.I * (z : ℂ) + 2 * Complex.I * (z : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      singleTransferMatrix_apply_00, singleTransferMatrix_apply_01,
      singleTransferMatrix_apply_10, singleTransferMatrix_apply_11, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_inv]
  · calc
      1 / (2 * (θ : ℂ)⁻¹) * (((θ : ℂ)⁻¹) ^ 2 + 1) * (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1)) +
          1 / (2 * (θ : ℂ)⁻¹) * (((θ : ℂ)⁻¹) ^ 2 - 1) * Complex.exp (-2 * Complex.I * (z : ℂ)) *
            (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * Complex.exp (2 * Complex.I * (z : ℂ)))
        = 1 / (2 * (θ : ℂ)⁻¹) * (((θ : ℂ)⁻¹) ^ 2 + 1) * (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1)) +
            1 / (2 * (θ : ℂ)⁻¹) * (((θ : ℂ)⁻¹) ^ 2 - 1) * (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1)) *
              (Complex.exp (-2 * Complex.I * (z : ℂ)) * Complex.exp (2 * Complex.I * (z : ℂ))) := by
            ring
      _ = 1 := by
            rw [hexp, mul_one]
            field_simp [hθC]
            ring
  · simp only [zero_ne_one, ↓reduceIte]
    field_simp [hθC]
    ring
  · simp only [one_ne_zero, ↓reduceIte]
    field_simp [hθC]
    ring
  · calc
      1 / (2 * (θ : ℂ)⁻¹) * (((θ : ℂ)⁻¹) ^ 2 - 1) * Complex.exp (2 * Complex.I * (z : ℂ)) *
            (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * Complex.exp (-2 * Complex.I * (z : ℂ))) +
          1 / (2 * (θ : ℂ)⁻¹) * (((θ : ℂ)⁻¹) ^ 2 + 1) * (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1))
        = 1 / (2 * (θ : ℂ)⁻¹) * (((θ : ℂ)⁻¹) ^ 2 - 1) * (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1)) *
              (Complex.exp (-2 * Complex.I * (z : ℂ)) * Complex.exp (2 * Complex.I * (z : ℂ))) +
            1 / (2 * (θ : ℂ)⁻¹) * (((θ : ℂ)⁻¹) ^ 2 + 1) *
              (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1)) := by
            ring
      _ = 1 := by
            rw [hexp, mul_one]
            field_simp [hθC]
            ring

private def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, -1]

private lemma pauliZ_mul_pauliZ : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliZ_conj_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliZ * M * pauliZ = !![M 0 0, -M 0 1; -M 1 0, M 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma singleTransferMatrix_inv_theta_eq_conj {θ : ℝ} (hθ : θ ≠ 0) (z : ℝ) :
    singleTransferMatrix θ⁻¹ z = pauliZ * singleTransferMatrix θ z * pauliZ := by
  have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  rw [pauliZ_conj_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [singleTransferMatrix_apply_00, singleTransferMatrix_apply_01,
      singleTransferMatrix_apply_10, singleTransferMatrix_apply_11] <;>
    field_simp [hθC] <;>
    ring

/-- Reciprocal-parameter relation $M_n(\theta^{-1}, k) = \sigma_3 M_n(\theta, k) \sigma_3$
with $\sigma_3 = \mathrm{diag}(1, -1)$ (repaired form of `main.tex:378` for general $n \ge 0$). -/
theorem combTransferMatrix_inv_theta {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) (n : ℕ) :
    combTransferMatrix θ⁻¹ k n =
      Matrix.diagonal ![1, -1] * combTransferMatrix θ k n * Matrix.diagonal ![1, -1] := by
  change combTransferMatrix θ⁻¹ k n = pauliZ * combTransferMatrix θ k n * pauliZ
  induction n with
  | zero =>
    simp [pauliZ_mul_pauliZ]
  | succ n ih =>
    rw [combTransferMatrix_succ, combTransferMatrix_succ,
      singleTransferMatrix_inv_theta_eq_conj hθ, ih]
    calc
      pauliZ * singleTransferMatrix θ ((n : ℝ) * k) * pauliZ *
          (pauliZ * combTransferMatrix θ k n * pauliZ)
        = pauliZ * singleTransferMatrix θ ((n : ℝ) * k) * (pauliZ * pauliZ) *
            combTransferMatrix θ k n * pauliZ := by
          simp only [Matrix.mul_assoc]
      _ = pauliZ * (singleTransferMatrix θ ((n : ℝ) * k) * combTransferMatrix θ k n) *
            pauliZ := by
          rw [pauliZ_mul_pauliZ, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

/-- Counterexample showing $M_n(\theta^{-1}, k) M_n(\theta, k) \ne I$ for $n = 2$,
$\theta = 2$, $k = \pi / 4$ (`main.tex:378`). -/
theorem not_combTransferMatrix_inv_theta_mul_eq_one :
    combTransferMatrix (2 : ℝ)⁻¹ (Real.pi / 4) 2 * combTransferMatrix 2 (Real.pi / 4) 2 ≠ 1 := by
  intro h
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  have hexp_pos : Complex.exp (2 * Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = Complex.I := by
    have : 2 * Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_pi_div_two_mul_I]
  have hexp_neg : Complex.exp (-2 * Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = -Complex.I := by
    have : -2 * Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = -((Real.pi / 2 : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  simp only [combTransferMatrix_succ, combTransferMatrix_zero, Matrix.mul_one,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, singleTransferMatrix_apply_00,
    singleTransferMatrix_apply_01, singleTransferMatrix_apply_10, singleTransferMatrix_apply_11,
    Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero] at h00
  rw [hexp_pos, hexp_neg] at h00
  have him := congr_arg Complex.im h00
  norm_num at him

/-- Invariance of the transmission probability under $\theta \mapsto \theta^{-1}$
(`Theorem1` `(iii)`, `main.tex:350-354`). -/
theorem transmissionProb_inv_theta {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) (n : ℕ) :
    transmissionProb θ⁻¹ k n = transmissionProb θ k n := by
  have h11 : invTransmissionAmp θ⁻¹ k n = invTransmissionAmp θ k n := by
    rw [invTransmissionAmp_def, invTransmissionAmp_def, combTransferMatrix_inv_theta hθ]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [transmissionProb_eq_inv_normSq, transmissionProb_eq_inv_normSq, h11]

/-- Theorem 1 (`\label{Theorem1}`, `main.tex:344-356`): for $\theta \neq 0$ (and in particular
$\theta \notin \{0, 1\}$), the transmission probability $T_n(\theta, k)$ is $\pi$-periodic in $k$,
symmetric about $k = \pi / 2$ on $(0, \pi)$, and invariant under $\theta \mapsto -\theta$ and
$\theta \mapsto \theta^{-1}$. -/
theorem theorem1_transmissionProb_symmetries {θ : ℝ} (hθ : θ ≠ 0) (n : ℕ) :
    (∀ k : ℝ, transmissionProb θ (k + Real.pi) n = transmissionProb θ k n) ∧
    (∀ k ∈ Set.Ioo 0 Real.pi,
      transmissionProb θ (Real.pi - k) n = transmissionProb θ k n) ∧
    (∀ k : ℝ,
      transmissionProb (-θ) k n = transmissionProb θ k n ∧
      transmissionProb θ⁻¹ k n = transmissionProb θ k n) :=
  ⟨fun k => transmissionProb_periodic θ n k,
   fun k _ => transmissionProb_symm_pi_sub θ k n,
   fun k => ⟨transmissionProb_neg_theta θ k n, transmissionProb_inv_theta hθ k n⟩⟩

end Papers.arxiv_2503_23837
