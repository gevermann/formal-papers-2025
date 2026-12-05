module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sicheng He, Hang Li, Kivanc Ekici, "Torus
   Time-Spectral Method for Quasi-Periodic Problems", arXiv:2512.13631 (v1),
   https://arxiv.org/abs/2512.13631. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13631.Defs
public import Papers.arxiv_2512_13631.SpectralDiff
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 2D Trigonometric Interpolation, Consistency, and Benchmark Exactness

This module formalizes the 2D discrete Fourier interpolation and consistency theory for
the Torus Time-Spectral Method under standard Lean axioms:

* Discrete Fourier orthogonality and unique 2D trigonometric interpolation in
  `torusTrigPolySubspace` (Section 5, Eq. (428)).
* Lemma 5.1 Part 1 (`lemma_5_1_consistency_odd`): exact consistency of `ω₁ 𝓓₁ + ω₂ 𝓓₂` with
  `ω₁ ∂_{θ₁} + ω₂ ∂_{θ₂}` on `(𝕋_{n₁, n₂})^n` for odd grid sizes, plus the `k`-torus extension.
* Section 4.3 constant-shift invariance for state-independent forcing, Section 6.1 exactness and
  anchored uniqueness for the forced linear oscillator, and rational independence of the benchmark
  frequency pairs `(1, √2)` and `(1, 0.97 + 0.03 √2)`.
-/

namespace Papers.arxiv_2512_13631

open scoped Matrix

noncomputable section

public section

private lemma complex_exp_root_ne_one {N : ℕ} {d : ℤ} (hd0 : 0 < d) (hdN : d < (N : ℤ)) :
    Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ)) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (d : ℂ) = (n : ℂ) * (N : ℂ) := by
    apply mul_left_cancel₀ hpi
    have hmul : (2 * Real.pi * Complex.I) * (d : ℂ) / (N : ℂ) * (N : ℂ) =
        (n : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := by rw [hn]
    rw [div_mul_cancel₀ _ hNne] at hmul
    linear_combination hmul
  have hint : d = n * (N : ℤ) := by exact_mod_cast h1
  have hposN : (0 : ℤ) < (N : ℤ) := by omega
  rcases le_or_gt n 0 with hnle | hnpos
  · have : n * (N : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnle (le_of_lt hposN)
    omega
  · have : (N : ℤ) ≤ n * (N : ℤ) := by nlinarith
    omega


/-! ### Section 1: 2D trigonometric interpolation and consistency -/

/-- Discrete orthogonality of Fourier exponentials on the odd grid `N = 2K + 1`. -/
theorem discrete_fourier_orthogonality (K : ℕ) (m₁ m₂ : ℤ)
    (hm₁ : |m₁| ≤ (K : ℤ)) (hm₂ : |m₂| ≤ (K : ℤ)) :
    (∑ j : Fin (2 * K + 1),
      Complex.exp (Complex.I * (m₁ : ℂ) * (collocNode (2 * K + 1) j : ℂ)) *
        Complex.exp (-Complex.I * (m₂ : ℂ) * (collocNode (2 * K + 1) j : ℂ))) =
      if m₁ = m₂ then ((2 * K + 1 : ℕ) : ℂ) else 0 := by
  by_cases h : m₁ = m₂
  · subst h
    have h1 : ∀ j : Fin (2 * K + 1),
        Complex.exp (Complex.I * (m₁ : ℂ) * (collocNode (2 * K + 1) j : ℂ)) *
          Complex.exp (-Complex.I * (m₁ : ℂ) * (collocNode (2 * K + 1) j : ℂ)) = 1 := by
      intro j; rw [← Complex.exp_add]; simp
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j]
    simp
  · simp only [h, ite_false]
    have hNne : ((2 * K + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN2ne : (2 * (K : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * K + 1 ≠ 0)
    set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((m₁ - m₂ : ℤ) : ℂ) /
      ((2 * K + 1 : ℕ) : ℂ))
    have hpow : ∀ j : Fin (2 * K + 1),
        Complex.exp (Complex.I * (m₁ : ℂ) * (collocNode (2 * K + 1) j : ℂ)) *
          Complex.exp (-Complex.I * (m₂ : ℂ) * (collocNode (2 * K + 1) j : ℂ)) = w ^ j.val := by
      intro j
      rw [← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      simp only [collocNode_def, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_natCast, Int.cast_sub]
      push_cast
      field_simp [hN2ne]
      ring
    simp_rw [hpow]
    rw [Fin.sum_univ_eq_sum_range]
    have hw_ne : w ≠ 1 := by
      rw [abs_le] at hm₁ hm₂
      rcases lt_or_gt_of_ne h with hlt | hgt
      · intro hw1
        have hinv : w⁻¹ = 1 := by simp [hw1]
        have heq : w⁻¹ = Complex.exp (2 * Real.pi * Complex.I * ((m₂ - m₁ : ℤ) : ℂ) /
            ((2 * K + 1 : ℕ) : ℂ)) := by
          rw [← Complex.exp_neg]; congr 1; push_cast; ring
        rw [heq] at hinv
        exact complex_exp_root_ne_one (by omega) (by omega) hinv
      · exact complex_exp_root_ne_one (by omega) (by omega)
    have hwN : w ^ (2 * K + 1) = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : ((2 * K + 1 : ℕ) : ℂ) *
          (2 * Real.pi * Complex.I * ((m₁ - m₂ : ℤ) : ℂ) / ((2 * K + 1 : ℕ) : ℂ)) =
          ((m₁ - m₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hNne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (m₁ - m₂)
    rw [geom_sum_eq hw_ne, hwN, sub_self, zero_div]

/-- Dual discrete orthogonality summing over wavenumbers `k ∈ [-K, K]` at two grid nodes. -/
theorem discrete_fourier_dual_orthogonality (K : ℕ) (j₁ j₂ : Fin (2 * K + 1)) :
    (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) j₁ : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) j₂ : ℂ))) =
      if j₁ = j₂ then ((2 * K + 1 : ℕ) : ℂ) else 0 := by
  have hcard : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
    rw [Int.card_Icc]; omega
  by_cases h : j₁ = j₂
  · subst h
    have h1 : ∀ k : ℤ,
        Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) j₁ : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) j₁ : ℂ)) = 1 := by
      intro k; rw [← Complex.exp_add]; simp
    rw [Finset.sum_congr rfl fun k _ ↦ h1 k]
    simp [hcard]
  · simp only [h, ite_false]
    have hNne : ((2 * K + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN2ne : (2 * (K : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * K + 1 ≠ 0)
    set w : ℂ := Complex.exp (2 * Real.pi * Complex.I *
      (((j₁.val : ℤ) - (j₂.val : ℤ) : ℤ) : ℂ) / ((2 * K + 1 : ℕ) : ℂ))
    have hbij : ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) j₁ : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) j₂ : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (K : ℂ) *
          (((j₁.val : ℤ) - (j₂.val : ℤ) : ℤ) : ℂ) / ((2 * K + 1 : ℕ) : ℂ)) *
        ∑ r ∈ Finset.range (2 * K + 1), w ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun k ↦ (k + (K : ℤ)).toNat) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        dsimp only at hab
        omega
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_range] at hr
        refine ⟨(r : ℤ) - (K : ℤ), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Icc]; omega
        · dsimp only; omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        rw [← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        have hnat : (((k + (K : ℤ)).toNat : ℕ) : ℂ) = (k : ℂ) + (K : ℂ) := by
          have : ((k + (K : ℤ)).toNat : ℤ) = k + (K : ℤ) := by omega
          exact_mod_cast this
        rw [hnat]
        simp only [collocNode_def, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.ofReal_natCast, Int.cast_sub, Int.cast_natCast]
        push_cast
        field_simp [hN2ne]
        ring
    rw [hbij]
    have hw_ne : w ≠ 1 := by
      have hjne : j₁.val ≠ j₂.val := fun hv ↦ h (Fin.ext hv)
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · intro hw1
        have hinv : w⁻¹ = 1 := by simp [hw1]
        have heq : w⁻¹ = Complex.exp (2 * Real.pi * Complex.I *
            (((j₂.val : ℤ) - (j₁.val : ℤ) : ℤ) : ℂ) / ((2 * K + 1 : ℕ) : ℂ)) := by
          rw [← Complex.exp_neg]; congr 1; push_cast; ring
        rw [heq] at hinv
        exact complex_exp_root_ne_one (by omega) (by have := j₂.isLt; omega) hinv
      · exact complex_exp_root_ne_one (by omega) (by have := j₁.isLt; omega)
    have hwN : w ^ (2 * K + 1) = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : ((2 * K + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I *
          (((j₁.val : ℤ) - (j₂.val : ℤ) : ℤ) : ℂ) / ((2 * K + 1 : ℕ) : ℂ)) =
          (((j₁.val : ℤ) - (j₂.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hNne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((j₁.val : ℤ) - (j₂.val : ℤ))
    rw [geom_sum_eq hw_ne, hwN, sub_self, zero_div, mul_zero]

private lemma dft_1d_inversion (K : ℕ) (f : Fin (2 * K + 1) → ℂ) (l : Fin (2 * K + 1)) :
    ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      (∑ p : Fin (2 * K + 1),
        f p * Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) p : ℂ))) *
        Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ)) =
      ((2 * K + 1 : ℕ) : ℂ) * f l := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hrew : ∀ p : Fin (2 * K + 1),
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        f p * Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) p : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ)) =
      f p * ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        Complex.exp (Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) p : ℂ)) := by
    intro p; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hrew, discrete_fourier_dual_orthogonality]
  simp [mul_comm]

private lemma dft_1d_extract (K : ℕ) (c : ℤ → ℂ) (k : ℤ) (hk : |k| ≤ (K : ℤ)) :
    ∑ l : Fin (2 * K + 1),
      (∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        c j * Complex.exp (Complex.I * (j : ℂ) * (collocNode (2 * K + 1) l : ℂ))) *
        Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ)) =
      ((2 * K + 1 : ℕ) : ℂ) * c k := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hrew : ∀ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      ∑ l : Fin (2 * K + 1),
        c j * Complex.exp (Complex.I * (j : ℂ) * (collocNode (2 * K + 1) l : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ)) =
      c j * (if j = k then ((2 * K + 1 : ℕ) : ℂ) else 0) := by
    intro j hj
    rw [← discrete_fourier_orthogonality K j k (abs_le.mpr (Finset.mem_Icc.mp hj)) hk,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [Finset.sum_congr rfl hrew]
  have hk_mem : k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := Finset.mem_Icc.mpr (abs_le.mp hk)
  rw [Finset.sum_eq_single k]
  · simp [mul_comm]
  · intro j _ hne; simp [hne]
  · intro hnot; exact absurd hk_mem hnot

private lemma dft_2d_inversion (K₁ K₂ : ℕ)
    (vals : Fin (2 * K₁ + 1) → Fin (2 * K₂ + 1) → ℂ)
    (l : Fin (2 * K₁ + 1)) (m : Fin (2 * K₂ + 1)) :
    (((2 * K₁ + 1 : ℕ) : ℂ) * ((2 * K₂ + 1 : ℕ) : ℂ))⁻¹ *
      ∑ k₁ ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ),
        ∑ k₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
          (∑ l' : Fin (2 * K₁ + 1), ∑ m' : Fin (2 * K₂ + 1),
            vals l' m' *
              Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l' : ℂ)) *
              Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m' : ℂ))) *
            (Complex.exp (Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
              Complex.exp (Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ))) =
      vals l m := by
  have hN₁ : ((2 * K₁ + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN₂ : ((2 * K₂ + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinner : ∀ k₁ : ℤ,
      ∑ k₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
        (∑ l' : Fin (2 * K₁ + 1), ∑ m' : Fin (2 * K₂ + 1),
          vals l' m' *
            Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l' : ℂ)) *
            Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m' : ℂ))) *
          (Complex.exp (Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
            Complex.exp (Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ))) =
      ((2 * K₂ + 1 : ℕ) : ℂ) *
        (∑ l' : Fin (2 * K₁ + 1),
          vals l' m * Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l' : ℂ))) *
        Complex.exp (Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) := by
    intro k₁
    have hf := dft_1d_inversion K₂
      (fun m' ↦ ∑ l' : Fin (2 * K₁ + 1),
        vals l' m' * Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l' : ℂ))) m
    have hpull : ∑ k₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
        (∑ l' : Fin (2 * K₁ + 1), ∑ m' : Fin (2 * K₂ + 1),
          vals l' m' *
            Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l' : ℂ)) *
            Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m' : ℂ))) *
          (Complex.exp (Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
            Complex.exp (Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ))) =
        (∑ k₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
          (∑ m' : Fin (2 * K₂ + 1),
            (∑ l' : Fin (2 * K₁ + 1),
              vals l' m' * Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l' : ℂ))) *
              Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m' : ℂ))) *
            Complex.exp (Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ))) *
          Complex.exp (Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      have hsw : ∑ l' : Fin (2 * K₁ + 1), ∑ m' : Fin (2 * K₂ + 1),
            vals l' m' *
              Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l' : ℂ)) *
              Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m' : ℂ)) =
          ∑ m' : Fin (2 * K₂ + 1),
            (∑ l' : Fin (2 * K₁ + 1),
              vals l' m' * Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l' : ℂ))) *
              Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m' : ℂ)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m' _ ↦ (Finset.sum_mul _ _ _).symm
      rw [hsw]; ring
    rw [hpull, hf]
  have hpull_outer : ∑ k₁ ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ),
      (∑ k₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
        (∑ l' : Fin (2 * K₁ + 1), ∑ m' : Fin (2 * K₂ + 1),
          vals l' m' * Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l' : ℂ)) *
            Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m' : ℂ))) *
        (Complex.exp (Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
          Complex.exp (Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ)))) =
      ((2 * K₂ + 1 : ℕ) : ℂ) * ∑ k₁ ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ),
        (∑ l' : Fin (2 * K₁ + 1),
          vals l' m * Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l' : ℂ))) *
        Complex.exp (Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [hinner k₁]; ring
  rw [hpull_outer, dft_1d_inversion K₁ (fun l' ↦ vals l' m) l]
  field_simp [hN₁, hN₂]

private lemma fourier_two_pi_coe (k : ℤ) (θ : ℝ) :
    fourier (T := 2 * Real.pi) k (θ : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  push_cast
  field_simp [hpi]

private lemma mem_torusTrigPolySubspace_iff_exists_coeffs (K₁ K₂ : ℕ)
    (v : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ) :
    v ∈ torusTrigPolySubspace (2 * K₁ + 1) (2 * K₂ + 1) ↔
      ∃ c : ℤ → ℤ → ℂ,
        v = ∑ k₁ ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ),
            ∑ k₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
              c k₁ k₂ • fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
                fourier (T := 2 * Real.pi) k₁ p.1 * fourier (T := 2 * Real.pi) k₂ p.2 := by
  rw [torusTrigPolySubspace_def]
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro g ⟨k₁, k₂, hk₁, hk₂, rfl⟩
      rw [cutoffMode_two_mul_add_one] at hk₁ hk₂
      refine ⟨fun m₁ m₂ ↦ if m₁ = k₁ ∧ m₂ = k₂ then 1 else 0, ?_⟩
      ext p
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hk₁' : k₁ ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ) := Finset.mem_Icc.mpr (abs_le.mp hk₁)
      have hk₂' : k₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ) := Finset.mem_Icc.mpr (abs_le.mp hk₂)
      rw [Finset.sum_eq_single k₁]
      · rw [Finset.sum_eq_single k₂]
        · simp
        · intro m₂ _ hm₂; simp [hm₂]
        · intro hnot; exact absurd hk₂' hnot
      · intro m₁ _ hm₁
        exact Finset.sum_eq_zero fun m₂ _ ↦ by simp [hm₁]
      · intro hnot; exact absurd hk₁' hnot
    · exact ⟨fun _ _ ↦ 0, by ext p; simp⟩
    · rintro x y _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
      exact ⟨fun m₁ m₂ ↦ cx m₁ m₂ + cy m₁ m₂, by
        ext p; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib]⟩
    · rintro a x _ ⟨cx, rfl⟩
      exact ⟨fun m₁ m₂ ↦ a * cx m₁ m₂, by
        ext p; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum,
          mul_assoc]⟩
  · rintro ⟨c, rfl⟩
    refine Submodule.sum_mem _ fun k₁ hk₁ ↦ Submodule.sum_mem _ fun k₂ hk₂ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨k₁, k₂, ?_, ?_, rfl⟩
    · rw [cutoffMode_two_mul_add_one, abs_le]; exact Finset.mem_Icc.mp hk₁
    · rw [cutoffMode_two_mul_add_one, abs_le]; exact Finset.mem_Icc.mp hk₂

/-- Existence and uniqueness of the trigonometric polynomial interpolant on the odd-grid 2-torus. -/
theorem existsUnique_torusTrigInterpolant (K₁ K₂ : ℕ)
    (vals : Fin (2 * K₁ + 1) → Fin (2 * K₂ + 1) → ℂ) :
    ∃! v : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ,
      v ∈ torusTrigPolySubspace (2 * K₁ + 1) (2 * K₂ + 1) ∧
      ∀ (l : Fin (2 * K₁ + 1)) (m : Fin (2 * K₂ + 1)),
        v ((collocNode (2 * K₁ + 1) l : AddCircle (2 * Real.pi)),
           (collocNode (2 * K₂ + 1) m : AddCircle (2 * Real.pi))) = vals l m := by
  have hN₁ : ((2 * K₁ + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN₂ : ((2 * K₂ + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c : ℤ → ℤ → ℂ := fun k₁ k₂ ↦
    (((2 * K₁ + 1 : ℕ) : ℂ) * ((2 * K₂ + 1 : ℕ) : ℂ))⁻¹ *
      ∑ l' : Fin (2 * K₁ + 1), ∑ m' : Fin (2 * K₂ + 1),
        vals l' m' *
          Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l' : ℂ)) *
          Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m' : ℂ))
  let v : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ :=
    ∑ k₁ ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ),
      ∑ k₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
        c k₁ k₂ • fun p ↦ fourier (T := 2 * Real.pi) k₁ p.1 * fourier (T := 2 * Real.pi) k₂ p.2
  have hv_mem : v ∈ torusTrigPolySubspace (2 * K₁ + 1) (2 * K₂ + 1) :=
    (mem_torusTrigPolySubspace_iff_exists_coeffs K₁ K₂ v).mpr ⟨c, rfl⟩
  have hv_eval : ∀ (l : Fin (2 * K₁ + 1)) (m : Fin (2 * K₂ + 1)),
      v ((collocNode (2 * K₁ + 1) l : AddCircle (2 * Real.pi)),
         (collocNode (2 * K₂ + 1) m : AddCircle (2 * Real.pi))) = vals l m := by
    intro l m
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fourier_two_pi_coe, c,
      mul_assoc, ← Finset.mul_sum]
    simpa only [mul_assoc] using dft_2d_inversion K₁ K₂ vals l m
  refine ⟨v, ⟨hv_mem, hv_eval⟩, ?_⟩
  rintro w ⟨hw_mem, hw_eq⟩
  obtain ⟨d, hd⟩ := (mem_torusTrigPolySubspace_iff_exists_coeffs K₁ K₂ (w - v)).mp
    (Submodule.sub_mem _ hw_mem hv_mem)
  have hd_zero : ∀ k₁ ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ),
      ∀ k₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ), d k₁ k₂ = 0 := by
    intro k₁ hk₁ k₂ hk₂
    have hk₁_abs : |k₁| ≤ (K₁ : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk₁)
    have hk₂_abs : |k₂| ≤ (K₂ : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk₂)
    have hsum0 : ∑ l : Fin (2 * K₁ + 1), ∑ m : Fin (2 * K₂ + 1),
        (w - v) ((collocNode (2 * K₁ + 1) l : AddCircle (2 * Real.pi)),
                 (collocNode (2 * K₂ + 1) m : AddCircle (2 * Real.pi))) *
          Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
          Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ)) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun m _ ↦ by
        simp [Pi.sub_apply, hw_eq l m, hv_eval l m]
    have heval_sum : ∑ l : Fin (2 * K₁ + 1), ∑ m : Fin (2 * K₂ + 1),
        (w - v) ((collocNode (2 * K₁ + 1) l : AddCircle (2 * Real.pi)),
                 (collocNode (2 * K₂ + 1) m : AddCircle (2 * Real.pi))) *
          Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
          Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ)) =
        ((2 * K₁ + 1 : ℕ) : ℂ) * (((2 * K₂ + 1 : ℕ) : ℂ) * d k₁ k₂) := by
      have hinner : ∀ l : Fin (2 * K₁ + 1),
          ∑ m : Fin (2 * K₂ + 1),
            (w - v) ((collocNode (2 * K₁ + 1) l : AddCircle (2 * Real.pi)),
                     (collocNode (2 * K₂ + 1) m : AddCircle (2 * Real.pi))) *
              Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
              Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ)) =
          ((2 * K₂ + 1 : ℕ) : ℂ) *
            ((∑ j₁ ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ),
              d j₁ k₂ * Complex.exp (Complex.I * (j₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ))) *
              Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ))) := by
        intro l
        have hd_lm : ∀ m : Fin (2 * K₂ + 1),
            (w - v) ((collocNode (2 * K₁ + 1) l : AddCircle (2 * Real.pi)),
                     (collocNode (2 * K₂ + 1) m : AddCircle (2 * Real.pi))) =
              ∑ j₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
                (∑ j₁ ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ),
                  d j₁ j₂ *
                    Complex.exp (Complex.I * (j₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ))) *
                  Complex.exp (Complex.I * (j₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ)) := by
          intro m
          rw [hd]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fourier_two_pi_coe]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j₁ _ ↦ by ring
        have hpull : ∑ m : Fin (2 * K₂ + 1),
            (w - v) ((collocNode (2 * K₁ + 1) l : AddCircle (2 * Real.pi)),
                     (collocNode (2 * K₂ + 1) m : AddCircle (2 * Real.pi))) *
              Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
              Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ)) =
            (∑ m : Fin (2 * K₂ + 1),
              (∑ j₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
                (∑ j₁ ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ),
                  d j₁ j₂ *
                    Complex.exp (Complex.I * (j₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ))) *
                  Complex.exp (Complex.I * (j₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ))) *
                Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ))) *
              Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ by rw [hd_lm m]; ring
        rw [hpull, dft_1d_extract K₂ _ k₂ hk₂_abs]; ring
      simp_rw [hinner, ← Finset.mul_sum]
      rw [dft_1d_extract K₁ (fun j₁ ↦ d j₁ k₂) k₁ hk₁_abs]; ring
    rw [heval_sum] at hsum0
    have h1 := (mul_eq_zero.mp hsum0).resolve_left hN₁
    exact (mul_eq_zero.mp h1).resolve_left hN₂
  have hdiff0 : w - v = 0 := by
    rw [hd]
    ext p
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun k₁ hk₁ ↦ Finset.sum_eq_zero fun k₂ hk₂ ↦ by
      simp [hd_zero k₁ hk₁ k₂ hk₂]
  exact sub_eq_zero.mp hdiff0

private lemma hasDerivAt_exp_I_mul_int (k : ℤ) (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)))
      (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) θ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (k : ℂ) * (s : ℂ)) (Complex.I * (k : ℂ)) θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (k : ℂ))
  simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp _).comp θ h1

private lemma hasDerivAt_torusTrigPoly_fst_coeffs (K₁ K₂ : ℕ) (c : ℤ → ℤ → ℂ) (θ₁ θ₂ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        (∑ k₁ ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ),
          ∑ k₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
            c k₁ k₂ • fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
              fourier (T := 2 * Real.pi) k₁ p.1 * fourier (T := 2 * Real.pi) k₂ p.2)
          ((s : AddCircle (2 * Real.pi)), (θ₂ : AddCircle (2 * Real.pi))))
      (∑ k₁ ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ),
        ∑ k₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
          c k₁ k₂ * (Complex.I * (k₁ : ℂ) * Complex.exp (Complex.I * (k₁ : ℂ) * (θ₁ : ℂ)) *
            Complex.exp (Complex.I * (k₂ : ℂ) * (θ₂ : ℂ)))) θ₁ := by
  have hfun : (fun s : ℝ ↦
      (∑ k₁ ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ),
        ∑ k₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
          c k₁ k₂ • fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
            fourier (T := 2 * Real.pi) k₁ p.1 * fourier (T := 2 * Real.pi) k₂ p.2)
        ((s : AddCircle (2 * Real.pi)), (θ₂ : AddCircle (2 * Real.pi)))) =
      fun s : ℝ ↦ ∑ k₁ ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ),
        ∑ k₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
          c k₁ k₂ * (Complex.exp (Complex.I * (k₁ : ℂ) * (s : ℂ)) *
            Complex.exp (Complex.I * (k₂ : ℂ) * (θ₂ : ℂ))) := by
    ext s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fourier_two_pi_coe]
  rw [hfun]
  refine HasDerivAt.fun_sum fun k₁ _ ↦ HasDerivAt.fun_sum fun k₂ _ ↦ ?_
  exact ((hasDerivAt_exp_I_mul_int k₁ θ₁).mul_const _).const_mul (c k₁ k₂)

private lemma hasDerivAt_torusTrigPoly_snd_coeffs (K₁ K₂ : ℕ) (c : ℤ → ℤ → ℂ) (θ₁ θ₂ : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        (∑ k₁ ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ),
          ∑ k₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
            c k₁ k₂ • fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
              fourier (T := 2 * Real.pi) k₁ p.1 * fourier (T := 2 * Real.pi) k₂ p.2)
          ((θ₁ : AddCircle (2 * Real.pi)), (s : AddCircle (2 * Real.pi))))
      (∑ k₁ ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ),
        ∑ k₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
          c k₁ k₂ * (Complex.exp (Complex.I * (k₁ : ℂ) * (θ₁ : ℂ)) *
            (Complex.I * (k₂ : ℂ) * Complex.exp (Complex.I * (k₂ : ℂ) * (θ₂ : ℂ))))) θ₂ := by
  have hfun : (fun s : ℝ ↦
      (∑ k₁ ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ),
        ∑ k₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
          c k₁ k₂ • fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
            fourier (T := 2 * Real.pi) k₁ p.1 * fourier (T := 2 * Real.pi) k₂ p.2)
        ((θ₁ : AddCircle (2 * Real.pi)), (s : AddCircle (2 * Real.pi)))) =
      fun s : ℝ ↦ ∑ k₁ ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ),
        ∑ k₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ),
          c k₁ k₂ * (Complex.exp (Complex.I * (k₁ : ℂ) * (θ₁ : ℂ)) *
            Complex.exp (Complex.I * (k₂ : ℂ) * (s : ℂ))) := by
    ext s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fourier_two_pi_coe]
  rw [hfun]
  refine HasDerivAt.fun_sum fun k₁ _ ↦ HasDerivAt.fun_sum fun k₂ _ ↦ ?_
  exact ((hasDerivAt_exp_I_mul_int k₂ θ₂).const_mul _).const_mul (c k₁ k₂)

/-- Exactness of odd-grid spectral partial differentiation for complex trigonometric polynomials
in `torusTrigPolySubspace`. -/
theorem torusTrigPoly_diff_exact_odd (K₁ K₂ : ℕ)
    (v : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ)
    (hv : v ∈ torusTrigPolySubspace (2 * K₁ + 1) (2 * K₂ + 1)) :
    (∀ (l : Fin (2 * K₁ + 1)) (m : Fin (2 * K₂ + 1)),
      (∑ p : Fin (2 * K₁ + 1),
        (spectralDiffMatrix (2 * K₁ + 1) l p : ℂ) *
          v ((collocNode (2 * K₁ + 1) p : AddCircle (2 * Real.pi)),
             (collocNode (2 * K₂ + 1) m : AddCircle (2 * Real.pi)))) =
        deriv (fun s : ℝ ↦
          v ((s : AddCircle (2 * Real.pi)),
             (collocNode (2 * K₂ + 1) m : AddCircle (2 * Real.pi))))
          (collocNode (2 * K₁ + 1) l)) ∧
    (∀ (l : Fin (2 * K₁ + 1)) (m : Fin (2 * K₂ + 1)),
      (∑ r : Fin (2 * K₂ + 1),
        (spectralDiffMatrix (2 * K₂ + 1) m r : ℂ) *
          v ((collocNode (2 * K₁ + 1) l : AddCircle (2 * Real.pi)),
             (collocNode (2 * K₂ + 1) r : AddCircle (2 * Real.pi)))) =
        deriv (fun s : ℝ ↦
          v ((collocNode (2 * K₁ + 1) l : AddCircle (2 * Real.pi)),
             (s : AddCircle (2 * Real.pi))))
          (collocNode (2 * K₂ + 1) m)) := by
  obtain ⟨c, rfl⟩ := (mem_torusTrigPolySubspace_iff_exists_coeffs K₁ K₂ v).mp hv
  constructor
  · intro l m
    rw [(hasDerivAt_torusTrigPoly_fst_coeffs K₁ K₂ c
      (collocNode (2 * K₁ + 1) l) (collocNode (2 * K₂ + 1) m)).deriv]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fourier_two_pi_coe, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    have hmode := spectralDiffMatrix_mulVec_exp_mode K₁ k₁ (abs_le.mpr (Finset.mem_Icc.mp hk₁)) l
    calc ∑ p : Fin (2 * K₁ + 1),
          (spectralDiffMatrix (2 * K₁ + 1) l p : ℂ) *
            (c k₁ k₂ * (Complex.exp (Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) p : ℂ)) *
              Complex.exp (Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ))))
        = c k₁ k₂ * ((∑ p : Fin (2 * K₁ + 1),
            (spectralDiffMatrix (2 * K₁ + 1) l p : ℂ) *
              Complex.exp (Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) p : ℂ))) *
            Complex.exp (Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ))) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ = _ := by rw [hmode]
  · intro l m
    rw [(hasDerivAt_torusTrigPoly_snd_coeffs K₁ K₂ c
      (collocNode (2 * K₁ + 1) l) (collocNode (2 * K₂ + 1) m)).deriv]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fourier_two_pi_coe, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
    have hmode := spectralDiffMatrix_mulVec_exp_mode K₂ k₂ (abs_le.mpr (Finset.mem_Icc.mp hk₂)) m
    calc ∑ r : Fin (2 * K₂ + 1),
          (spectralDiffMatrix (2 * K₂ + 1) m r : ℂ) *
            (c k₁ k₂ * (Complex.exp (Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
              Complex.exp (Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) r : ℂ))))
        = c k₁ k₂ * (Complex.exp (Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
            (∑ r : Fin (2 * K₂ + 1),
              (spectralDiffMatrix (2 * K₂ + 1) m r : ℂ) *
                Complex.exp (Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) r : ℂ)))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = _ := by rw [hmode]

/-- Consistency of the 2D stacked TTSM differentiation operator on real vector-valued
trigonometric polynomials on odd grids. -/
theorem lemma_5_1_consistency_odd (K₁ K₂ n : ℕ) (ω₁ ω₂ : ℝ)
    (v : ℝ → ℝ → (Fin n → ℝ))
    (hv : ∀ a : Fin n, ∃ g ∈ torusTrigPolySubspace (2 * K₁ + 1) (2 * K₂ + 1),
      ∀ θ₁ θ₂ : ℝ, (v θ₁ θ₂ a : ℂ) =
        g ((θ₁ : AddCircle (2 * Real.pi)), (θ₂ : AddCircle (2 * Real.pi)))) :
    (ω₁ • stackedDiff₁ (2 * K₁ + 1) (2 * K₂ + 1) n +
      ω₂ • stackedDiff₂ (2 * K₁ + 1) (2 * K₂ + 1) n).mulVec
        (sampleTorus (2 * K₁ + 1) (2 * K₂ + 1) v) =
      sampleTorus (2 * K₁ + 1) (2 * K₂ + 1)
        (fun θ₁ θ₂ ↦
          ω₁ • deriv (fun s ↦ v s θ₂) θ₁ + ω₂ • deriv (fun s ↦ v θ₁ s) θ₂) := by
  ext ⟨⟨m, l⟩, a⟩
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    stackedDiff₁_mulVec, stackedDiff₂_mulVec, sampleTorus_apply]
  choose g hg_mem hg_eq using hv
  have hdiff1 : ∀ b : Fin n, ∃ z : ℝ,
      HasDerivAt (fun s : ℝ ↦ v s (collocNode (2 * K₂ + 1) m) b) z (collocNode (2 * K₁ + 1) l) ∧
      z = (deriv (fun s : ℝ ↦
        g b ((s : AddCircle (2 * Real.pi)),
             (collocNode (2 * K₂ + 1) m : AddCircle (2 * Real.pi))))
        (collocNode (2 * K₁ + 1) l)).re := by
    intro b
    obtain ⟨cb, hcb⟩ := (mem_torusTrigPolySubspace_iff_exists_coeffs K₁ K₂ (g b)).mp (hg_mem b)
    have hz := hasDerivAt_torusTrigPoly_fst_coeffs K₁ K₂ cb
      (collocNode (2 * K₁ + 1) l) (collocNode (2 * K₂ + 1) m)
    rw [← hcb] at hz
    refine ⟨_, ?_, by rw [hz.deriv]⟩
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (collocNode (2 * K₁ + 1) l) hz
    have hfun : (fun s : ℝ ↦ v s (collocNode (2 * K₂ + 1) m) b) =
        Complex.reCLM ∘ fun s : ℝ ↦
          g b ((s : AddCircle (2 * Real.pi)),
               (collocNode (2 * K₂ + 1) m : AddCircle (2 * Real.pi))) := by
      ext s; simp [← hg_eq b s (collocNode (2 * K₂ + 1) m)]
    rw [hfun]; exact hre
  have hdiff2 : ∀ b : Fin n, ∃ z : ℝ,
      HasDerivAt (fun s : ℝ ↦ v (collocNode (2 * K₁ + 1) l) s b) z (collocNode (2 * K₂ + 1) m) ∧
      z = (deriv (fun s : ℝ ↦
        g b ((collocNode (2 * K₁ + 1) l : AddCircle (2 * Real.pi)),
             (s : AddCircle (2 * Real.pi))))
        (collocNode (2 * K₂ + 1) m)).re := by
    intro b
    obtain ⟨cb, hcb⟩ := (mem_torusTrigPolySubspace_iff_exists_coeffs K₁ K₂ (g b)).mp (hg_mem b)
    have hz := hasDerivAt_torusTrigPoly_snd_coeffs K₁ K₂ cb
      (collocNode (2 * K₁ + 1) l) (collocNode (2 * K₂ + 1) m)
    rw [← hcb] at hz
    refine ⟨_, ?_, by rw [hz.deriv]⟩
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (collocNode (2 * K₂ + 1) m) hz
    have hfun : (fun s : ℝ ↦ v (collocNode (2 * K₁ + 1) l) s b) =
        Complex.reCLM ∘ fun s : ℝ ↦
          g b ((collocNode (2 * K₁ + 1) l : AddCircle (2 * Real.pi)),
               (s : AddCircle (2 * Real.pi))) := by
      ext s; simp [← hg_eq b (collocNode (2 * K₁ + 1) l) s]
    rw [hfun]; exact hre
  choose z1 hz1_deriv hz1_eq using hdiff1
  choose z2 hz2_deriv hz2_eq using hdiff2
  have hpi1 : HasDerivAt (fun s ↦ v s (collocNode (2 * K₂ + 1) m)) z1
      (collocNode (2 * K₁ + 1) l) := hasDerivAt_pi.mpr hz1_deriv
  have hpi2 : HasDerivAt (fun s ↦ v (collocNode (2 * K₁ + 1) l) s) z2
      (collocNode (2 * K₂ + 1) m) := hasDerivAt_pi.mpr hz2_deriv
  rw [hpi1.deriv, hpi2.deriv, hz1_eq a, hz2_eq a]
  obtain ⟨hex1, hex2⟩ := torusTrigPoly_diff_exact_odd K₁ K₂ (g a) (hg_mem a)
  have h1 : ∑ p : Fin (2 * K₁ + 1),
      spectralDiffMatrix (2 * K₁ + 1) l p *
        v (collocNode (2 * K₁ + 1) p) (collocNode (2 * K₂ + 1) m) a =
      (deriv (fun s : ℝ ↦
        g a ((s : AddCircle (2 * Real.pi)),
             (collocNode (2 * K₂ + 1) m : AddCircle (2 * Real.pi))))
        (collocNode (2 * K₁ + 1) l)).re := by
    rw [← hex1 l m, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← hg_eq a (collocNode (2 * K₁ + 1) p) (collocNode (2 * K₂ + 1) m)]
    simp [Complex.mul_re]
  have h2 : ∑ r : Fin (2 * K₂ + 1),
      spectralDiffMatrix (2 * K₂ + 1) m r *
        v (collocNode (2 * K₁ + 1) l) (collocNode (2 * K₂ + 1) r) a =
      (deriv (fun s : ℝ ↦
        g a ((collocNode (2 * K₁ + 1) l : AddCircle (2 * Real.pi)),
             (s : AddCircle (2 * Real.pi))))
        (collocNode (2 * K₂ + 1) m)).re := by
    rw [← hex2 l m, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← hg_eq a (collocNode (2 * K₁ + 1) l) (collocNode (2 * K₂ + 1) r)]
    simp [Complex.mul_re]
  rw [h1, h2]

/-- Exact spectral differentiation of a `k`-variate Fourier mode on an odd `k`-torus grid. -/
theorem kTorus_exp_mode_diff_odd {k : ℕ} (K : Fin k → ℕ) (m : Fin k → ℤ)
    (hm : ∀ i : Fin k, |m i| ≤ (K i : ℤ)) (j : Fin k)
    (idx : (i : Fin k) → Fin (2 * K i + 1)) :
    (∑ p : Fin (2 * K j + 1),
      (spectralDiffMatrix (2 * K j + 1) (idx j) p : ℂ) *
        ∏ i : Fin k,
          Complex.exp (Complex.I * (m i : ℂ) *
            (collocNode (2 * K i + 1) (Function.update idx j p i) : ℂ))) =
      Complex.I * (m j : ℂ) *
        ∏ i : Fin k,
          Complex.exp (Complex.I * (m i : ℂ) * (collocNode (2 * K i + 1) (idx i) : ℂ)) := by
  let rest : ℂ := ∏ i ∈ Finset.univ.erase j,
    Complex.exp (Complex.I * (m i : ℂ) * (collocNode (2 * K i + 1) (idx i) : ℂ))
  have hprod_upd : ∀ p : Fin (2 * K j + 1),
      (∏ i : Fin k, Complex.exp (Complex.I * (m i : ℂ) *
          (collocNode (2 * K i + 1) (Function.update idx j p i) : ℂ))) =
        Complex.exp (Complex.I * (m j : ℂ) * (collocNode (2 * K j + 1) p : ℂ)) * rest := by
    intro p
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hprod_idx :
      (∏ i : Fin k, Complex.exp (Complex.I * (m i : ℂ) *
          (collocNode (2 * K i + 1) (idx i) : ℂ))) =
        Complex.exp (Complex.I * (m j : ℂ) * (collocNode (2 * K j + 1) (idx j) : ℂ)) * rest :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
  simp_rw [hprod_upd, ← mul_assoc, ← Finset.sum_mul]
  rw [spectralDiffMatrix_mulVec_exp_mode (K j) (m j) (hm j) (idx j), hprod_idx]
  ring

/-- Consistency of the `k`-torus spectral differentiation operator `kTorusDiffOp` on real parts
of `k`-variate Fourier modes with arbitrary complex amplitude `c`. -/
theorem kTorusDiffOp_consistent_odd {k n : ℕ} (K : Fin k → ℕ) (m : Fin k → ℤ)
    (hm : ∀ i : Fin k, |m i| ≤ (K i : ℤ)) (c : Fin n → ℂ) (j : Fin k)
    (idx : (i : Fin k) → Fin (2 * K i + 1)) (a : Fin n) :
    let q : (Fin k → ℝ) → Fin n → ℝ := fun θ b ↦
      (c b * ∏ i : Fin k, Complex.exp (Complex.I * (m i : ℂ) * (θ i : ℂ))).re
    kTorusDiffOp (fun i ↦ 2 * K i + 1) j
      (fun g ↦ q (fun i ↦ collocNode (2 * K i + 1) (g i))) idx a =
      deriv (fun s : ℝ ↦
        q (Function.update (fun i ↦ collocNode (2 * K i + 1) (idx i)) j s) a)
        (collocNode (2 * K j + 1) (idx j)) := by
  intro q
  rw [kTorusDiffOp_apply]
  let rest : ℂ := ∏ i ∈ Finset.univ.erase j,
    Complex.exp (Complex.I * (m i : ℂ) * (collocNode (2 * K i + 1) (idx i) : ℂ))
  have hderiv_c : HasDerivAt
      (fun s : ℝ ↦ c a * ∏ i : Fin k,
        Complex.exp (Complex.I * (m i : ℂ) *
          (Function.update (fun i ↦ collocNode (2 * K i + 1) (idx i)) j s i : ℂ)))
      (c a * (Complex.I * (m j : ℂ) *
        ∏ i : Fin k, Complex.exp (Complex.I * (m i : ℂ) *
          (collocNode (2 * K i + 1) (idx i) : ℂ))))
      (collocNode (2 * K j + 1) (idx j)) := by
    have hfun : (fun s : ℝ ↦ c a * ∏ i : Fin k,
        Complex.exp (Complex.I * (m i : ℂ) *
          (Function.update (fun i ↦ collocNode (2 * K i + 1) (idx i)) j s i : ℂ))) =
        fun s : ℝ ↦ (c a * rest) * Complex.exp (Complex.I * (m j : ℂ) * (s : ℂ)) := by
      ext s
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
      have hrest : (∏ i ∈ Finset.univ.erase j,
          Complex.exp (Complex.I * (m i : ℂ) *
            (Function.update (fun i ↦ collocNode (2 * K i + 1) (idx i)) j s i : ℂ))) = rest :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest]; ring
    rw [hfun]
    have hd := (hasDerivAt_exp_I_mul_int (m j) (collocNode (2 * K j + 1) (idx j))).const_mul
      (c a * rest)
    have hprod_idx :
        (∏ i : Fin k, Complex.exp (Complex.I * (m i : ℂ) *
            (collocNode (2 * K i + 1) (idx i) : ℂ))) =
          Complex.exp (Complex.I * (m j : ℂ) * (collocNode (2 * K j + 1) (idx j) : ℂ)) * rest :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
    convert hd using 1
    rw [hprod_idx]; ring
  have hderiv_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt
    (collocNode (2 * K j + 1) (idx j)) hderiv_c
  rw [show (fun s : ℝ ↦ q (Function.update (fun i ↦ collocNode (2 * K i + 1) (idx i)) j s) a) =
      Complex.reCLM ∘ fun s : ℝ ↦ c a * ∏ i : Fin k,
        Complex.exp (Complex.I * (m i : ℂ) *
          (Function.update (fun i ↦ collocNode (2 * K i + 1) (idx i)) j s i : ℂ)) from rfl]
  rw [hderiv_re.deriv]
  change _ = (c a * (Complex.I * (m j : ℂ) *
    ∏ i : Fin k, Complex.exp (Complex.I * (m i : ℂ) *
      (collocNode (2 * K i + 1) (idx i) : ℂ)))).re
  rw [← kTorus_exp_mode_diff_odd K m hm j idx, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcomm : c a * ((spectralDiffMatrix (2 * K j + 1) (idx j) p : ℂ) *
      ∏ i : Fin k, Complex.exp (Complex.I * (m i : ℂ) *
        (collocNode (2 * K i + 1) (Function.update idx j p i) : ℂ))) =
      (spectralDiffMatrix (2 * K j + 1) (idx j) p : ℂ) *
        (c a * ∏ i : Fin k, Complex.exp (Complex.I * (m i : ℂ) *
          (collocNode (2 * K i + 1) (Function.update idx j p i) : ℂ))) := by ring
  rw [hcomm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-! ### Section 2: Rank deficiency and forced linear oscillator exactness -/

/-- Constant-shift invariance of `ttsmResidual` when the forcing `f` is independent of the state
and both collocation grid sizes are odd. -/
theorem ttsmResidual_shift_invariant_of_indep {n₁ n₂ n : ℕ} (h₁ : Odd n₁) (h₂ : Odd n₂)
    (ω₁ ω₂ : ℝ) (f : (Fin n → ℝ) → ℝ → ℝ → (Fin n → ℝ))
    (hf : ∀ y₁ y₂ θ₁ θ₂, f y₁ θ₁ θ₂ = f y₂ θ₁ θ₂)
    (q : StackedVec n₁ n₂ n) (c : Fin n → ℝ) :
    ttsmResidual ω₁ ω₂ f (fun idx ↦ q idx + c idx.2) = ttsmResidual ω₁ ω₂ f q := by
  ext ⟨⟨m, l⟩, a⟩
  rw [ttsmResidual_eq_ttsmNodalResidual, ttsmResidual_eq_ttsmNodalResidual,
    ttsmNodalResidual_apply, ttsmNodalResidual_apply]
  have hs1 : ∑ p : Fin n₁, spectralDiffMatrix n₁ l p * (q ((m, p), a) + c a) =
      ∑ p : Fin n₁, spectralDiffMatrix n₁ l p * q ((m, p), a) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      spectralDiffMatrix_row_sum_zero_odd h₁ l, zero_mul, add_zero]
  have hs2 : ∑ r : Fin n₂, spectralDiffMatrix n₂ m r * (q ((r, l), a) + c a) =
      ∑ r : Fin n₂, spectralDiffMatrix n₂ m r * q ((r, l), a) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      spectralDiffMatrix_row_sum_zero_odd h₂ m, zero_mul, add_zero]
  rw [hs1, hs2, hf (fun b ↦ q ((m, l), b) + c b) (fun b ↦ q ((m, l), b))]

/-- Exactness of TTSM on the forced linear oscillator benchmark for every odd grid with
`K₁, K₂ ≥ 1` and nonzero frequencies `ω₁, ω₂`. -/
theorem forcedOscillator_ttsm_exact_sol (K₁ K₂ : ℕ) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    {ω₁ ω₂ : ℝ} (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0) :
    ttsmResidual ω₁ ω₂ forcedOscillatorForcing
      (sampleTorus (2 * K₁ + 1) (2 * K₂ + 1) (forcedOscillatorTorusSol ω₁ ω₂)) = 0 := by
  ext ⟨⟨m, l⟩, a⟩
  rw [ttsmResidual_eq_ttsmNodalResidual, ttsmNodalResidual_apply]
  simp only [sampleTorus_apply, forcedOscillatorTorusSol_apply, forcedOscillatorForcing_apply,
    Pi.zero_apply]
  have h1 : ∑ p : Fin (2 * K₁ + 1),
      spectralDiffMatrix (2 * K₁ + 1) l p *
        (1 / ω₁ - 1 / ω₁ * Real.cos (collocNode (2 * K₁ + 1) p) +
          1 / ω₂ * Real.sin (collocNode (2 * K₂ + 1) m)) =
      (1 / ω₁) * Real.sin (collocNode (2 * K₁ + 1) l) := by
    have hconst : ∑ p : Fin (2 * K₁ + 1), spectralDiffMatrix (2 * K₁ + 1) l p *
        (1 / ω₁ + 1 / ω₂ * Real.sin (collocNode (2 * K₂ + 1) m)) = 0 := by
      rw [← Finset.sum_mul, spectralDiffMatrix_row_sum_zero_odd ⟨K₁, rfl⟩ l, zero_mul]
    have hcos := spectralDiffMatrix_mulVec_cos_mode K₁ 1 hK₁ l
    simp only [Nat.cast_one, one_mul] at hcos
    have hrew : ∑ p : Fin (2 * K₁ + 1),
        spectralDiffMatrix (2 * K₁ + 1) l p *
          (1 / ω₁ - 1 / ω₁ * Real.cos (collocNode (2 * K₁ + 1) p) +
            1 / ω₂ * Real.sin (collocNode (2 * K₂ + 1) m)) =
        (∑ p : Fin (2 * K₁ + 1), spectralDiffMatrix (2 * K₁ + 1) l p *
          (1 / ω₁ + 1 / ω₂ * Real.sin (collocNode (2 * K₂ + 1) m))) -
        (1 / ω₁) * (∑ p : Fin (2 * K₁ + 1),
          spectralDiffMatrix (2 * K₁ + 1) l p * Real.cos (collocNode (2 * K₁ + 1) p)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hrew, hconst, hcos]; ring
  have h2 : ∑ r : Fin (2 * K₂ + 1),
      spectralDiffMatrix (2 * K₂ + 1) m r *
        (1 / ω₁ - 1 / ω₁ * Real.cos (collocNode (2 * K₁ + 1) l) +
          1 / ω₂ * Real.sin (collocNode (2 * K₂ + 1) r)) =
      (1 / ω₂) * Real.cos (collocNode (2 * K₂ + 1) m) := by
    have hconst : ∑ r : Fin (2 * K₂ + 1), spectralDiffMatrix (2 * K₂ + 1) m r *
        (1 / ω₁ - 1 / ω₁ * Real.cos (collocNode (2 * K₁ + 1) l)) = 0 := by
      rw [← Finset.sum_mul, spectralDiffMatrix_row_sum_zero_odd ⟨K₂, rfl⟩ m, zero_mul]
    have hsin := spectralDiffMatrix_mulVec_sin_mode K₂ 1 hK₂ m
    simp only [Nat.cast_one, one_mul] at hsin
    have hrew : ∑ r : Fin (2 * K₂ + 1),
        spectralDiffMatrix (2 * K₂ + 1) m r *
          (1 / ω₁ - 1 / ω₁ * Real.cos (collocNode (2 * K₁ + 1) l) +
            1 / ω₂ * Real.sin (collocNode (2 * K₂ + 1) r)) =
        (∑ r : Fin (2 * K₂ + 1), spectralDiffMatrix (2 * K₂ + 1) m r *
          (1 / ω₁ - 1 / ω₁ * Real.cos (collocNode (2 * K₁ + 1) l))) +
        (1 / ω₂) * (∑ r : Fin (2 * K₂ + 1),
          spectralDiffMatrix (2 * K₂ + 1) m r * Real.sin (collocNode (2 * K₂ + 1) r)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hrew, hconst, hsin]; ring
  rw [h1, h2]
  field_simp [hω₁, hω₂]; ring

private lemma dft_1d_diff (K : ℕ) (f : Fin (2 * K + 1) → ℂ) (k : ℤ) (hk : |k| ≤ (K : ℤ)) :
    ∑ l : Fin (2 * K + 1),
      (∑ p : Fin (2 * K + 1), (spectralDiffMatrix (2 * K + 1) l p : ℂ) * f p) *
        Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ)) =
      Complex.I * (k : ℂ) *
        ∑ p : Fin (2 * K + 1),
          f p * Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) p : ℂ)) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hskew : ∀ l : Fin (2 * K + 1),
      spectralDiffMatrix (2 * K + 1) l p = -spectralDiffMatrix (2 * K + 1) p l := by
    intro l
    have ht := congr_fun (congr_fun (spectralDiffMatrix_transpose (2 * K + 1)) p) l
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using ht
  have hmode := spectralDiffMatrix_mulVec_exp_mode K (-k) (by rwa [abs_neg]) p
  have hpull : ∑ l : Fin (2 * K + 1),
      (spectralDiffMatrix (2 * K + 1) l p : ℂ) * f p *
        Complex.exp (-Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ)) =
      -(f p * ∑ l : Fin (2 * K + 1),
        (spectralDiffMatrix (2 * K + 1) p l : ℂ) *
          Complex.exp (Complex.I * ((-k : ℤ) : ℂ) * (collocNode (2 * K + 1) l : ℂ))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hskew l, Complex.ofReal_neg, Int.cast_neg]
    have harg : Complex.I * -(k : ℂ) * (collocNode (2 * K + 1) l : ℂ) =
        -Complex.I * (k : ℂ) * (collocNode (2 * K + 1) l : ℂ) := by ring
    rw [harg]; ring
  rw [hpull, hmode, Int.cast_neg]
  have harg : Complex.I * -(k : ℂ) * (collocNode (2 * K + 1) p : ℂ) =
      -Complex.I * (k : ℂ) * (collocNode (2 * K + 1) p : ℂ) := by ring
  rw [harg]; ring

/-- Uniqueness of the anchored TTSM solution for the forced linear oscillator under rationally
independent frequencies `ω₁, ω₂` and odd grids with `K₁, K₂ ≥ 1`. -/
theorem forcedOscillator_ttsm_unique_with_anchor (K₁ K₂ : ℕ) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    {ω₁ ω₂ : ℝ} (hind : RationallyIndependent ![ω₁, ω₂])
    (qHat : StackedVec (2 * K₁ + 1) (2 * K₂ + 1) 1)
    (hres : ttsmResidual ω₁ ω₂ forcedOscillatorForcing qHat = 0)
    (hanchor : qHat ((⟨0, by omega⟩, ⟨0, by omega⟩), 0) = 0) :
    qHat = sampleTorus (2 * K₁ + 1) (2 * K₂ + 1) (forcedOscillatorTorusSol ω₁ ω₂) := by
  have hind' := rationallyIndependent_iff.mp hind
  have hω₁ : ω₁ ≠ 0 := by
    intro h0
    have hk := hind' ![1, 0] (by simp [Fin.sum_univ_two, h0])
    have := congr_fun hk 0; simp at this
  have hω₂ : ω₂ ≠ 0 := by
    intro h0
    have hk := hind' ![0, 1] (by simp [Fin.sum_univ_two, h0])
    have := congr_fun hk 1; simp at this
  have hexact := forcedOscillator_ttsm_exact_sol K₁ K₂ hK₁ hK₂ hω₁ hω₂
  let d : Fin (2 * K₁ + 1) → Fin (2 * K₂ + 1) → ℝ := fun l m ↦
    qHat ((m, l), 0) - forcedOscillatorTorusSol ω₁ ω₂
      (collocNode (2 * K₁ + 1) l) (collocNode (2 * K₂ + 1) m) 0
  have hd_eq : ∀ (l : Fin (2 * K₁ + 1)) (m : Fin (2 * K₂ + 1)),
      ω₁ * (∑ p : Fin (2 * K₁ + 1), spectralDiffMatrix (2 * K₁ + 1) l p * d p m) +
      ω₂ * (∑ r : Fin (2 * K₂ + 1), spectralDiffMatrix (2 * K₂ + 1) m r * d l r) = 0 := by
    intro l m
    have hq := congr_fun hres ((m, l), 0)
    have he := congr_fun hexact ((m, l), 0)
    rw [ttsmResidual_eq_ttsmNodalResidual, ttsmNodalResidual_apply, Pi.zero_apply,
      forcedOscillatorForcing_apply] at hq he
    simp only [sampleTorus_apply] at he
    simp only [d, mul_sub, Finset.sum_sub_distrib]
    linarith
  let dHat : ℤ → ℤ → ℂ := fun k₁ k₂ ↦
    ∑ l : Fin (2 * K₁ + 1), ∑ m : Fin (2 * K₂ + 1),
      (d l m : ℂ) *
        Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
        Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ))
  have hdHat_zero : ∀ k₁ ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ),
      ∀ k₂ ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ), (k₁ ≠ 0 ∨ k₂ ≠ 0) → dHat k₁ k₂ = 0 := by
    intro k₁ hk₁ k₂ hk₂ hne
    have hk₁_abs : |k₁| ≤ (K₁ : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk₁)
    have hk₂_abs : |k₂| ≤ (K₂ : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk₂)
    have hsum0 : ∑ l : Fin (2 * K₁ + 1), ∑ m : Fin (2 * K₂ + 1),
        ((ω₁ : ℂ) * (∑ p : Fin (2 * K₁ + 1),
            (spectralDiffMatrix (2 * K₁ + 1) l p : ℂ) * (d p m : ℂ)) +
         (ω₂ : ℂ) * (∑ r : Fin (2 * K₂ + 1),
            (spectralDiffMatrix (2 * K₂ + 1) m r : ℂ) * (d l r : ℂ))) *
        Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
        Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
      have h0 : ((ω₁ * (∑ p : Fin (2 * K₁ + 1), spectralDiffMatrix (2 * K₁ + 1) l p * d p m) +
          ω₂ * (∑ r : Fin (2 * K₂ + 1), spectralDiffMatrix (2 * K₂ + 1) m r * d l r) : ℝ) : ℂ) =
          0 := by rw [hd_eq l m, Complex.ofReal_zero]
      push_cast at h0
      rw [h0, zero_mul, zero_mul]
    have ht1 : ∑ l : Fin (2 * K₁ + 1), ∑ m : Fin (2 * K₂ + 1),
        (ω₁ : ℂ) * (∑ p : Fin (2 * K₁ + 1),
            (spectralDiffMatrix (2 * K₁ + 1) l p : ℂ) * (d p m : ℂ)) *
          Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
          Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ)) =
        Complex.I * (ω₁ : ℂ) * (k₁ : ℂ) * dHat k₁ k₂ := by
      rw [Finset.sum_comm]
      have hper_m : ∀ m : Fin (2 * K₂ + 1),
          ∑ l : Fin (2 * K₁ + 1),
            (ω₁ : ℂ) * (∑ p : Fin (2 * K₁ + 1),
                (spectralDiffMatrix (2 * K₁ + 1) l p : ℂ) * (d p m : ℂ)) *
              Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
              Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ)) =
          Complex.I * (ω₁ : ℂ) * (k₁ : ℂ) *
            ∑ p : Fin (2 * K₁ + 1), (d p m : ℂ) *
              Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) p : ℂ)) *
              Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ)) := by
        intro m
        have hpull : ∑ l : Fin (2 * K₁ + 1),
            (ω₁ : ℂ) * (∑ p : Fin (2 * K₁ + 1),
                (spectralDiffMatrix (2 * K₁ + 1) l p : ℂ) * (d p m : ℂ)) *
              Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
              Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ)) =
            (ω₁ : ℂ) * Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ)) *
              ∑ l : Fin (2 * K₁ + 1),
                (∑ p : Fin (2 * K₁ + 1),
                  (spectralDiffMatrix (2 * K₁ + 1) l p : ℂ) * (d p m : ℂ)) *
                Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
        rw [hpull, dft_1d_diff K₁ (fun p ↦ (d p m : ℂ)) k₁ hk₁_abs, ← Finset.sum_mul]; ring
      simp_rw [hper_m, ← Finset.mul_sum]
      congr 1; exact Finset.sum_comm
    have ht2 : ∑ l : Fin (2 * K₁ + 1), ∑ m : Fin (2 * K₂ + 1),
        (ω₂ : ℂ) * (∑ r : Fin (2 * K₂ + 1),
            (spectralDiffMatrix (2 * K₂ + 1) m r : ℂ) * (d l r : ℂ)) *
          Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
          Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ)) =
        Complex.I * (ω₂ : ℂ) * (k₂ : ℂ) * dHat k₁ k₂ := by
      have hper_l : ∀ l : Fin (2 * K₁ + 1),
          ∑ m : Fin (2 * K₂ + 1),
            (ω₂ : ℂ) * (∑ r : Fin (2 * K₂ + 1),
                (spectralDiffMatrix (2 * K₂ + 1) m r : ℂ) * (d l r : ℂ)) *
              Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
              Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ)) =
          Complex.I * (ω₂ : ℂ) * (k₂ : ℂ) *
            ∑ r : Fin (2 * K₂ + 1), (d l r : ℂ) *
              Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
              Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) r : ℂ)) := by
        intro l
        have hpull : ∑ m : Fin (2 * K₂ + 1),
            (ω₂ : ℂ) * (∑ r : Fin (2 * K₂ + 1),
                (spectralDiffMatrix (2 * K₂ + 1) m r : ℂ) * (d l r : ℂ)) *
              Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
              Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ)) =
            (ω₂ : ℂ) * Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
              ∑ m : Fin (2 * K₂ + 1),
                (∑ r : Fin (2 * K₂ + 1),
                  (spectralDiffMatrix (2 * K₂ + 1) m r : ℂ) * (d l r : ℂ)) *
                Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hpull, dft_1d_diff K₂ (fun r ↦ (d l r : ℂ)) k₂ hk₂_abs]
        have hmul : ∑ r : Fin (2 * K₂ + 1), (d l r : ℂ) *
            Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
            Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) r : ℂ)) =
            Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
              ∑ r : Fin (2 * K₂ + 1), (d l r : ℂ) *
                Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) r : ℂ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hmul]; ring
      simp_rw [hper_l, ← Finset.mul_sum]
      rfl
    have hsplit : Complex.I * (((k₁ : ℝ) * ω₁ + (k₂ : ℝ) * ω₂ : ℝ) : ℂ) * dHat k₁ k₂ = 0 := by
      have hadd : ∑ l : Fin (2 * K₁ + 1), ∑ m : Fin (2 * K₂ + 1),
          ((ω₁ : ℂ) * (∑ p : Fin (2 * K₁ + 1),
              (spectralDiffMatrix (2 * K₁ + 1) l p : ℂ) * (d p m : ℂ)) +
           (ω₂ : ℂ) * (∑ r : Fin (2 * K₂ + 1),
              (spectralDiffMatrix (2 * K₂ + 1) m r : ℂ) * (d l r : ℂ))) *
          Complex.exp (-Complex.I * (k₁ : ℂ) * (collocNode (2 * K₁ + 1) l : ℂ)) *
          Complex.exp (-Complex.I * (k₂ : ℂ) * (collocNode (2 * K₂ + 1) m : ℂ)) =
          Complex.I * (ω₁ : ℂ) * (k₁ : ℂ) * dHat k₁ k₂ +
          Complex.I * (ω₂ : ℂ) * (k₂ : ℂ) * dHat k₁ k₂ := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        rw [ht1, ht2]
      rw [hadd] at hsum0
      push_cast
      linear_combination hsum0
    have hcomb_ne : (k₁ : ℝ) * ω₁ + (k₂ : ℝ) * ω₂ ≠ 0 := by
      intro h0
      have hk := hind' ![k₁, k₂] (by simpa [Fin.sum_univ_two] using h0)
      rcases hne with h1 | h2
      · exact h1 (by simpa using congr_fun hk 0)
      · exact h2 (by simpa using congr_fun hk 1)
    exact (mul_eq_zero.mp hsplit).resolve_left
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hcomb_ne))
  have hd_const : ∀ (l : Fin (2 * K₁ + 1)) (m : Fin (2 * K₂ + 1)),
      (d l m : ℂ) = (((2 * K₁ + 1 : ℕ) : ℂ) * ((2 * K₂ + 1 : ℕ) : ℂ))⁻¹ * dHat 0 0 := by
    intro l m
    have hinv := dft_2d_inversion K₁ K₂ (fun l' m' ↦ (d l' m' : ℂ)) l m
    rw [← hinv]
    congr 1
    rw [Finset.sum_eq_single (0 : ℤ)]
    · rw [Finset.sum_eq_single (0 : ℤ)]
      · simp [dHat]
      · intro k₂ hk₂ hk₂0
        have h0 := hdHat_zero 0 (by simp) k₂ hk₂ (Or.inr hk₂0)
        simp only [dHat] at h0; rw [h0, zero_mul]
      · intro hnot; exact absurd (by simp : (0 : ℤ) ∈ Finset.Icc (-(K₂ : ℤ)) (K₂ : ℤ)) hnot
    · intro k₁ hk₁ hk₁0
      refine Finset.sum_eq_zero fun k₂ hk₂ ↦ ?_
      have h0 := hdHat_zero k₁ hk₁ k₂ hk₂ (Or.inl hk₁0)
      simp only [dHat] at h0; rw [h0, zero_mul]
    · intro hnot; exact absurd (by simp : (0 : ℤ) ∈ Finset.Icc (-(K₁ : ℤ)) (K₁ : ℤ)) hnot
  have hd00 : d ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
    simp only [d, hanchor, collocNode_def, Nat.cast_zero, mul_zero, zero_div,
      forcedOscillatorTorusSol_apply, Real.cos_zero, Real.sin_zero]
    ring
  ext ⟨⟨m, l⟩, a⟩
  fin_cases a
  simp only [sampleTorus_apply]
  have hdlm : d l m = 0 := by
    have hdlm_c : (d l m : ℂ) = (d ⟨0, by omega⟩ ⟨0, by omega⟩ : ℂ) := by
      rw [hd_const l m, hd_const ⟨0, by omega⟩ ⟨0, by omega⟩]
    rw [Complex.ofReal_injective hdlm_c, hd00]
  have hd_def : d l m = qHat ((m, l), 0) - forcedOscillatorTorusSol ω₁ ω₂
      (collocNode (2 * K₁ + 1) l) (collocNode (2 * K₂ + 1) m) 0 := rfl
  change qHat ((m, l), 0) = forcedOscillatorTorusSol ω₁ ω₂
    (collocNode (2 * K₁ + 1) l) (collocNode (2 * K₂ + 1) m) 0
  linarith

/-- Rational independence of the benchmark frequency pair `(1, √2)`. -/
theorem rationallyIndependent_one_sqrt_two : RationallyIndependent ![1, Real.sqrt 2] := by
  rw [rationallyIndependent_iff]
  intro k hk
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hk
  have hk1 : k 1 = 0 := by
    by_contra h1
    have h1r : (k 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h1
    have hsqrt : Real.sqrt 2 = (((-(k 0 : ℚ)) / (k 1 : ℚ) : ℚ) : ℝ) := by
      push_cast
      field_simp [h1r]
      linarith
    exact irrational_sqrt_two.ne_rat (-(k 0 : ℚ) / (k 1 : ℚ)) hsqrt
  have hk0 : k 0 = 0 := by
    rw [hk1, Int.cast_zero, zero_mul, add_zero] at hk
    exact Int.cast_eq_zero.mp hk
  ext i
  fin_cases i <;> simp [hk0, hk1]

/-- Rational independence of the beating-frequency pair `(1, 0.97 + 0.03 √2)`. -/
theorem rationallyIndependent_beat :
    RationallyIndependent ![1, (97 / 100 : ℝ) + (3 / 100 : ℝ) * Real.sqrt 2] := by
  rw [rationallyIndependent_iff]
  intro k hk
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hk
  have hrel :
      (∑ j : Fin 2, (![100 * k 0 + 97 * k 1, 3 * k 1] j : ℝ) * ![1, Real.sqrt 2] j) = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    push_cast
    linarith
  have h0 := (rationallyIndependent_iff.mp rationallyIndependent_one_sqrt_two)
    ![100 * k 0 + 97 * k 1, 3 * k 1] hrel
  have hc1 : 3 * k 1 = 0 := by simpa using congr_fun h0 1
  have hc0 : 100 * k 0 + 97 * k 1 = 0 := by simpa using congr_fun h0 0
  have hk1 : k 1 = 0 := by omega
  have hk0 : k 0 = 0 := by omega
  ext i
  fin_cases i <;> simp [hk0, hk1]

end

end

end Papers.arxiv_2512_13631
