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
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-Grid Spectral Differentiation, Aliasing, and Operator Norm Bounds

This module establishes the 1D odd-grid Fourier spectral differentiation identities for the
Torus Time-Spectral Method under standard Lean axioms:

* Row-sum zero identity (`spectralDiffMatrix_row_sum_zero_odd`) on odd grids.
* Exact differentiation of complex Fourier and real trigonometric modes on odd grids
  `N = 2K + 1` (`spectralDiffMatrix_mulVec_exp_mode`, `spectralDiffMatrix_mulVec_cos_mode`,
  `spectralDiffMatrix_mulVec_sin_mode`), together with the aliasing identity via centered modular
  reduction `centeredMod` (`spectralDiffMatrix_mulVec_exp_alias`).
* Operator `ℓ∞` row-sum bound `‖D‖_∞ ≤ (N / 2) * (1 + log N)` for odd `N ≥ 3`
  (`spectralDiffMatrix_row_abs_sum_le`).
-/

namespace Papers.arxiv_2512_13631

open scoped Matrix

noncomputable section

public section

/-! ### Section 1: Odd-grid spectral differentiation on Fourier modes -/

private def oddDiffKernel (N : ℕ) (r : ℕ) : ℝ :=
  if r = 0 then 0 else ((-1 : ℝ) ^ r) / (2 * Real.sin ((r : ℝ) * Real.pi / (N : ℝ)))

private lemma oddDiffKernel_symm {N : ℕ} (hN : Odd N) {r : ℕ} (hr0 : 1 ≤ r) (hrN : r < N) :
    oddDiffKernel N (N - r) = -oddDiffKernel N r := by
  have hnr0 : N - r ≠ 0 := by omega
  have hr_ne : r ≠ 0 := by omega
  simp only [oddDiffKernel, hnr0, hr_ne, ite_false]
  have hpow : (-1 : ℝ) ^ (N - r) = -((-1 : ℝ) ^ r) := by
    have h1 : (-1 : ℝ) ^ (N - r) * (-1 : ℝ) ^ r = -1 := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hrN)]
      exact hN.neg_one_pow
    have h2 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℝ) ^ (N - r)
        = (-1 : ℝ) ^ (N - r) * ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) := by rw [h2, mul_one]
      _ = ((-1 : ℝ) ^ (N - r) * (-1 : ℝ) ^ r) * (-1 : ℝ) ^ r := by ring
      _ = -((-1 : ℝ) ^ r) := by rw [h1]; ring
  have hsin : Real.sin (((N - r : ℕ) : ℝ) * Real.pi / (N : ℝ)) =
      Real.sin ((r : ℝ) * Real.pi / (N : ℝ)) := by
    have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : ((N - r : ℕ) : ℝ) * Real.pi / (N : ℝ) =
        Real.pi - (r : ℝ) * Real.pi / (N : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hrN)]
      field_simp [hNpos]
    rw [harg, Real.sin_pi_sub]
  rw [hpow, hsin, neg_div]

private lemma fin_sub_val_int {N : ℕ} (j k : Fin N) :
    ((j - k : Fin N).val : ℤ) =
      if k.val ≤ j.val then (j.val : ℤ) - (k.val : ℤ)
      else (j.val : ℤ) - (k.val : ℤ) + (N : ℤ) := by
  have hval : (j - k : Fin N).val = (N - k.val + j.val) % N := by
    simp [Fin.sub_def]
  rw [hval]
  split_ifs with h
  · have hmod : (N - k.val + j.val) % N = j.val - k.val := by
      have : N - k.val + j.val = (j.val - k.val) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega
  · have hmod : (N - k.val + j.val) % N = j.val + N - k.val := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hmod]; omega

private lemma spectralDiffMatrix_eq_oddDiffKernel {N : ℕ} (hN : Odd N) (j k : Fin N) :
    spectralDiffMatrix N j k = oddDiffKernel N (j - k).val := by
  have : NeZero N := ⟨by obtain ⟨K, rfl⟩ := hN; omega⟩
  rw [spectralDiffMatrix_apply]
  by_cases hjk : j = k
  · subst hjk; simp [oddDiffKernel]
  · have hsub_ne : (j - k).val ≠ 0 := by
      intro h0
      exact hjk (sub_eq_zero.mp (Fin.ext h0))
    simp only [hjk, oddDiffKernel, hsub_ne, ite_false]
    have hsub := fin_sub_val_int j k
    split_ifs at hsub with hle
    · have hcast : (j.val : ℤ) - (k.val : ℤ) = ((j - k).val : ℤ) := hsub.symm
      have hcastR : (((j.val : ℤ) - (k.val : ℤ)) : ℝ) = ((j - k).val : ℝ) := by
        exact_mod_cast hcast
      rw [hcast, zpow_natCast, hcastR]
    · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := j.isLt; omega)
      have hcast : (j.val : ℤ) - (k.val : ℤ) = ((j - k).val : ℤ) - (N : ℤ) := by omega
      have hcastR : (((j.val : ℤ) - (k.val : ℤ)) : ℝ) = ((j - k).val : ℝ) - (N : ℝ) := by
        exact_mod_cast hcast
      have hpow : (-1 : ℝ) ^ ((j.val : ℤ) - (k.val : ℤ)) = -((-1 : ℝ) ^ (j - k).val) := by
        rw [hcast, zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast, zpow_natCast,
          hN.neg_one_pow]
        ring
      have hsin : Real.sin ((((j.val : ℤ) - (k.val : ℤ)) : ℝ) * Real.pi / (N : ℝ)) =
          -Real.sin (((j - k).val : ℝ) * Real.pi / (N : ℝ)) := by
        rw [hcastR]
        have harg : (((j - k).val : ℝ) - (N : ℝ)) * Real.pi / (N : ℝ) =
            (((j - k).val : ℝ) * Real.pi / (N : ℝ)) - Real.pi := by
          field_simp [hNne]
        rw [harg, Real.sin_sub_pi]
      rw [hpow, hsin]
      ring

private lemma sum_oddDiffKernel_eq_zero {N : ℕ} (hN : Odd N) :
    ∑ r ∈ Finset.Ico 1 N, oddDiffKernel N r = 0 := by
  have hneg : ∑ r ∈ Finset.Ico 1 N, oddDiffKernel N r =
      -(∑ r ∈ Finset.Ico 1 N, oddDiffKernel N r) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun r ↦ N - r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Ico] at hr ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at hab
      omega
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_Ico] at hr
      refine ⟨N - r, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Ico]; omega
      · dsimp only; omega
    · intro r hr
      simp only [Finset.mem_Ico] at hr
      rw [oddDiffKernel_symm hN hr.1 hr.2, neg_neg]
  linarith

private lemma sum_fin_oddDiffKernel {N : ℕ} (hN : Odd N) (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    ∑ r : Fin N, f r.val = ∑ r ∈ Finset.Ico 1 N, f r := by
  have hpos : 0 < N := by obtain ⟨K, rfl⟩ := hN; omega
  rw [Fin.sum_univ_eq_sum_range f N]
  have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp), hf0, zero_add]

/-- Every row of the odd-grid spectral differentiation matrix sums to zero. -/
theorem spectralDiffMatrix_row_sum_zero_odd {N : ℕ} (hN : Odd N) (j : Fin N) :
    ∑ k : Fin N, spectralDiffMatrix N j k = 0 := by
  have : NeZero N := ⟨by obtain ⟨K, rfl⟩ := hN; omega⟩
  simp_rw [spectralDiffMatrix_eq_oddDiffKernel hN]
  have hbij : ∑ k : Fin N, oddDiffKernel N (j - k).val = ∑ r : Fin N, oddDiffKernel N r.val :=
    Fintype.sum_equiv (Equiv.subLeft j) (fun k ↦ oddDiffKernel N (j - k).val)
      (fun r ↦ oddDiffKernel N r.val) (fun _ ↦ rfl)
  rw [hbij, sum_fin_oddDiffKernel hN (oddDiffKernel N) (by simp [oddDiffKernel])]
  exact sum_oddDiffKernel_eq_zero hN

private def oddDiffSymbol (K : ℕ) (m : ℤ) : ℂ :=
  ∑ r ∈ Finset.Ico 1 (2 * K + 1),
    (oddDiffKernel (2 * K + 1) r : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (r : ℂ) / ((2 * K + 1 : ℕ) : ℂ))

private lemma oddDiffSymbol_zero (K : ℕ) : oddDiffSymbol K 0 = 0 := by
  simp only [oddDiffSymbol, Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero,
    mul_one, ← Complex.ofReal_sum]
  rw [sum_oddDiffKernel_eq_zero ⟨K, rfl⟩, Complex.ofReal_zero]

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

private lemma oddDiffSymbol_step (K : ℕ) (m : ℤ) (hm1 : -(K : ℤ) ≤ m) (hm2 : m < (K : ℤ)) :
    oddDiffSymbol K (m + 1) - oddDiffSymbol K m = Complex.I := by
  have hNne : ((2 * K + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2ne : (2 * (K : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * K + 1 ≠ 0)
  have hNpos : (0 : ℝ) < ((2 * K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((K : ℤ) - m : ℤ) : ℂ) /
    ((2 * K + 1 : ℕ) : ℂ))
  have hterm : ∀ r ∈ Finset.Ico 1 (2 * K + 1),
      (oddDiffKernel (2 * K + 1) r : ℂ) *
        (Complex.exp (-2 * Real.pi * Complex.I * ((m + 1 : ℤ) : ℂ) * (r : ℂ) /
            ((2 * K + 1 : ℕ) : ℂ)) -
         Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (r : ℂ) /
            ((2 * K + 1 : ℕ) : ℂ))) =
      -Complex.I * w ^ r := by
    intro r hr
    simp only [Finset.mem_Ico] at hr
    have hr0 : r ≠ 0 := by omega
    have hsin_pos : 0 < Real.sin ((r : ℝ) * Real.pi / ((2 * K + 1 : ℕ) : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · rw [div_lt_iff₀ hNpos]
        have hrlt : (r : ℝ) < ((2 * K + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hr.2
        nlinarith [Real.pi_pos]
    have hsin_ne : (Real.sin ((r : ℝ) * Real.pi / ((2 * K + 1 : ℕ) : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt hsin_pos)
    set α : ℂ := ((r : ℝ) * Real.pi / ((2 * K + 1 : ℕ) : ℝ) : ℂ)
    have hdiff : Complex.exp (-2 * Real.pi * Complex.I * ((m + 1 : ℤ) : ℂ) * (r : ℂ) /
          ((2 * K + 1 : ℕ) : ℂ)) -
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (r : ℂ) / ((2 * K + 1 : ℕ) : ℂ)) =
        -2 * Complex.I * Complex.sin α *
          Complex.exp (-Complex.I * (2 * (m : ℂ) + 1) * α) := by
      have h1 : -2 * Real.pi * Complex.I * ((m + 1 : ℤ) : ℂ) * (r : ℂ) /
            ((2 * K + 1 : ℕ) : ℂ) =
          -Complex.I * (2 * (m : ℂ) + 1) * α + -(α * Complex.I) := by
        simp only [α, Int.cast_add, Int.cast_one]; push_cast; field_simp [hN2ne]; ring
      have h2 : -2 * Real.pi * Complex.I * (m : ℂ) * (r : ℂ) / ((2 * K + 1 : ℕ) : ℂ) =
          -Complex.I * (2 * (m : ℂ) + 1) * α + (α * Complex.I) := by
        simp only [α]; push_cast; field_simp [hN2ne]; ring
      rw [h1, h2, Complex.exp_add, Complex.exp_add, Complex.sin]
      have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      field_simp [hI]
      rw [Complex.I_sq]
      ring
    have hsin_cast : Complex.sin α =
        (Real.sin ((r : ℝ) * Real.pi / ((2 * K + 1 : ℕ) : ℝ)) : ℂ) := by
      simp [α, Complex.ofReal_sin]
    have hneg1 : ((-1 : ℂ) ^ r) * Complex.exp (-Complex.I * (2 * (m : ℂ) + 1) * α) = w ^ r := by
      have hpow : (-1 : ℂ) ^ r = Complex.exp (Complex.I * (r : ℂ) * Real.pi) := by
        rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]; congr 1; ring
      rw [hpow, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      simp only [α]
      push_cast
      field_simp [hN2ne]
      ring
    simp only [oddDiffKernel, hr0, ite_false, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [hdiff, hsin_cast]
    calc ((-1 : ℂ) ^ r / (2 * (Real.sin ((r : ℝ) * Real.pi / ((2 * K + 1 : ℕ) : ℝ)) : ℂ))) *
          (-2 * Complex.I * (Real.sin ((r : ℝ) * Real.pi / ((2 * K + 1 : ℕ) : ℝ)) : ℂ) *
            Complex.exp (-Complex.I * (2 * (m : ℂ) + 1) * α))
        = -Complex.I * ((-1 : ℂ) ^ r * Complex.exp (-Complex.I * (2 * (m : ℂ) + 1) * α)) := by
            field_simp [hsin_ne]
      _ = -Complex.I * w ^ r := by rw [hneg1]
  have hsub : oddDiffSymbol K (m + 1) - oddDiffSymbol K m =
      ∑ r ∈ Finset.Ico 1 (2 * K + 1), (-Complex.I * w ^ r) := by
    simp only [oddDiffSymbol, ← Finset.sum_sub_distrib, ← mul_sub]
    exact Finset.sum_congr rfl hterm
  rw [hsub, ← Finset.mul_sum]
  have hw_ne : w ≠ 1 := complex_exp_root_ne_one (by omega) (by omega)
  have hwN : w ^ (2 * K + 1) = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : ((2 * K + 1 : ℕ) : ℂ) *
        (2 * Real.pi * Complex.I * (((K : ℤ) - m : ℤ) : ℂ) / ((2 * K + 1 : ℕ) : ℂ)) =
        (((K : ℤ) - m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hNne]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I ((K : ℤ) - m)
  have hgeom : ∑ r ∈ Finset.range (2 * K + 1), w ^ r = 0 := by
    rw [geom_sum_eq hw_ne, hwN, sub_self, zero_div]
  have hsplit : Finset.range (2 * K + 1) = insert 0 (Finset.Ico 1 (2 * K + 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp), pow_zero] at hgeom
  have hsum : ∑ r ∈ Finset.Ico 1 (2 * K + 1), w ^ r = -1 := by linear_combination hgeom
  rw [hsum]; ring

private lemma oddDiffSymbol_eq_mul_I (K : ℕ) (m : ℤ) (hm : |m| ≤ (K : ℤ)) :
    oddDiffSymbol K m = Complex.I * (m : ℂ) := by
  have hnonneg : ∀ n : ℕ, n ≤ K → oddDiffSymbol K (n : ℤ) = Complex.I * ((n : ℤ) : ℂ) := by
    intro n
    induction n with
    | zero => intro _; simp [oddDiffSymbol_zero]
    | succ n ih =>
      intro hn
      have hstep := oddDiffSymbol_step K (n : ℤ) (by omega) (by omega)
      have hprev := ih (by omega)
      have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      rw [hcast]
      push_cast at hprev ⊢
      linear_combination hstep + hprev
  have hnonpos : ∀ n : ℕ, n ≤ K →
      oddDiffSymbol K (-(n : ℤ)) = Complex.I * ((-(n : ℤ) : ℤ) : ℂ) := by
    intro n
    induction n with
    | zero => intro _; simp [oddDiffSymbol_zero]
    | succ n ih =>
      intro hn
      have hstep := oddDiffSymbol_step K (-((n + 1 : ℕ) : ℤ)) (by omega) (by omega)
      have hprev := ih (by omega)
      have hadd : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
      rw [hadd] at hstep
      have hc : ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℂ) = ((-(n : ℤ) : ℤ) : ℂ) - 1 := by
        push_cast; ring
      rw [hc]
      linear_combination hprev - hstep
  rcases le_or_gt 0 m with hm0 | hm0
  · lift m to ℕ using hm0
    exact hnonneg m (by rw [abs_of_nonneg (Int.natCast_nonneg m)] at hm; omega)
  · set n : ℕ := (-m).toNat
    have hmn : m = -(n : ℤ) := by omega
    rw [hmn]
    exact hnonpos n (by rw [abs_of_neg hm0] at hm; omega)

private lemma exp_collocNode_sub (N : ℕ) (hN : 0 < N) (m : ℤ) (j k : Fin N) :
    Complex.exp (Complex.I * (m : ℂ) * (collocNode N k : ℂ)) =
      Complex.exp (Complex.I * (m : ℂ) * (collocNode N j : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * ((j - k : Fin N).val : ℂ) / (N : ℂ)) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Complex.exp_add]
  have hsub := fin_sub_val_int j k
  split_ifs at hsub with hle
  · congr 1
    simp only [collocNode_def, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast]
    have hval : ((j - k : Fin N).val : ℂ) = (j.val : ℂ) - (k.val : ℂ) := by exact_mod_cast hsub
    rw [hval]; field_simp [hNne]; ring
  · have hval : ((j - k : Fin N).val : ℂ) = (j.val : ℂ) - (k.val : ℂ) + (N : ℂ) := by
      exact_mod_cast hsub
    have harg : Complex.I * (m : ℂ) * (collocNode N j : ℂ) +
        -2 * Real.pi * Complex.I * (m : ℂ) * ((j - k : Fin N).val : ℂ) / (N : ℂ) =
        Complex.I * (m : ℂ) * (collocNode N k : ℂ) + (-m : ℤ) * (2 * Real.pi * Complex.I) := by
      simp only [collocNode_def, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_natCast, Int.cast_neg]
      rw [hval]; field_simp [hNne]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact spectral differentiation of Fourier modes `exp (i m θ)` with `|m| ≤ K` on the odd
collocation grid `N = 2K + 1`. -/
theorem spectralDiffMatrix_mulVec_exp_mode (K : ℕ) (m : ℤ) (hm : |m| ≤ (K : ℤ))
    (j : Fin (2 * K + 1)) :
    (∑ k : Fin (2 * K + 1),
      (spectralDiffMatrix (2 * K + 1) j k : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (collocNode (2 * K + 1) k : ℂ))) =
      Complex.I * (m : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (collocNode (2 * K + 1) j : ℂ)) := by
  have hodd : Odd (2 * K + 1) := ⟨K, rfl⟩
  have hpos : 0 < 2 * K + 1 := by omega
  have hrew : ∀ k : Fin (2 * K + 1),
      (spectralDiffMatrix (2 * K + 1) j k : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (collocNode (2 * K + 1) k : ℂ)) =
      Complex.exp (Complex.I * (m : ℂ) * (collocNode (2 * K + 1) j : ℂ)) *
        ((oddDiffKernel (2 * K + 1) (j - k).val : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) *
            ((j - k : Fin (2 * K + 1)).val : ℂ) / ((2 * K + 1 : ℕ) : ℂ))) := by
    intro k
    rw [spectralDiffMatrix_eq_oddDiffKernel hodd, exp_collocNode_sub (2 * K + 1) hpos m j k]
    ring
  simp_rw [hrew, ← Finset.mul_sum]
  have hbij :
      ∑ k : Fin (2 * K + 1), (oddDiffKernel (2 * K + 1) (j - k).val : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) *
          ((j - k : Fin (2 * K + 1)).val : ℂ) / ((2 * K + 1 : ℕ) : ℂ)) =
      ∑ r : Fin (2 * K + 1), (oddDiffKernel (2 * K + 1) r.val : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (r.val : ℂ) /
          ((2 * K + 1 : ℕ) : ℂ)) :=
    Fintype.sum_equiv (Equiv.subLeft j) _ _ (fun _ ↦ rfl)
  rw [hbij, Fin.sum_univ_eq_sum_range (fun r ↦ (oddDiffKernel (2 * K + 1) r : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (r : ℂ) / ((2 * K + 1 : ℕ) : ℂ)))]
  have hsplit : Finset.range (2 * K + 1) = insert 0 (Finset.Ico 1 (2 * K + 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [oddDiffKernel, ite_true, Complex.ofReal_zero, zero_mul, zero_add]
  change Complex.exp (Complex.I * (m : ℂ) * (collocNode (2 * K + 1) j : ℂ)) *
    oddDiffSymbol K m = _
  rw [oddDiffSymbol_eq_mul_I K m hm]; ring

private lemma re_exp_I_mul_nat (m : ℕ) (θ : ℝ) :
    (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))).re = Real.cos ((m : ℝ) * θ) := by
  have h : Complex.I * (m : ℂ) * (θ : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  ring

private lemma im_exp_I_mul_nat (m : ℕ) (θ : ℝ) :
    (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))).im = Real.sin ((m : ℝ) * θ) := by
  have h : Complex.I * (m : ℂ) * (θ : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  ring

/-- Exact odd-grid spectral differentiation of cosine modes `cos (m θ)` for `m ≤ K`. -/
theorem spectralDiffMatrix_mulVec_cos_mode (K : ℕ) (m : ℕ) (hm : m ≤ K)
    (j : Fin (2 * K + 1)) :
    ∑ k : Fin (2 * K + 1),
      spectralDiffMatrix (2 * K + 1) j k * Real.cos ((m : ℝ) * collocNode (2 * K + 1) k) =
      -(m : ℝ) * Real.sin ((m : ℝ) * collocNode (2 * K + 1) j) := by
  have hexp := congr_arg Complex.re
    (spectralDiffMatrix_mulVec_exp_mode K (m : ℤ) (by rw [abs_of_nonneg (by omega)]; omega) j)
  simp only [Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.I_re, Complex.I_im, Int.cast_natCast,
    Complex.natCast_re, Complex.natCast_im, one_mul, re_exp_I_mul_nat, im_exp_I_mul_nat] at hexp
  linarith

/-- Exact odd-grid spectral differentiation of sine modes `sin (m θ)` for `m ≤ K`. -/
theorem spectralDiffMatrix_mulVec_sin_mode (K : ℕ) (m : ℕ) (hm : m ≤ K)
    (j : Fin (2 * K + 1)) :
    ∑ k : Fin (2 * K + 1),
      spectralDiffMatrix (2 * K + 1) j k * Real.sin ((m : ℝ) * collocNode (2 * K + 1) k) =
      (m : ℝ) * Real.cos ((m : ℝ) * collocNode (2 * K + 1) j) := by
  have hexp := congr_arg Complex.im
    (spectralDiffMatrix_mulVec_exp_mode K (m : ℤ) (by rw [abs_of_nonneg (by omega)]; omega) j)
  simp only [Complex.im_sum, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero, Complex.I_re, Complex.I_im, Int.cast_natCast,
    Complex.natCast_re, Complex.natCast_im, one_mul, re_exp_I_mul_nat, im_exp_I_mul_nat] at hexp
  linarith

/-! ### Section 2: Aliasing identity on odd grids -/

/-- Centered modular representative of `m : ℤ` modulo `2K + 1` in `[-K, K]`. -/
def centeredMod (K : ℕ) (m : ℤ) : ℤ :=
  (m + (K : ℤ)) % ((2 * K + 1 : ℕ) : ℤ) - (K : ℤ)

theorem centeredMod_def (K : ℕ) (m : ℤ) :
    centeredMod K m = (m + (K : ℤ)) % ((2 * K + 1 : ℕ) : ℤ) - (K : ℤ) := by
  rfl

/-- The centered modular representative lies in `[-K, K]`. -/
theorem abs_centeredMod_le (K : ℕ) (m : ℤ) : |centeredMod K m| ≤ (K : ℤ) := by
  rw [centeredMod_def, abs_le]
  have hpos : (0 : ℤ) < ((2 * K + 1 : ℕ) : ℤ) := by omega
  have h0 : 0 ≤ (m + (K : ℤ)) % ((2 * K + 1 : ℕ) : ℤ) := Int.emod_nonneg _ (ne_of_gt hpos)
  have h1 : (m + (K : ℤ)) % ((2 * K + 1 : ℕ) : ℤ) < ((2 * K + 1 : ℕ) : ℤ) :=
    Int.emod_lt_of_pos _ hpos
  omega

/-- The centered modular representative fixes integers already in `[-K, K]`. -/
theorem centeredMod_eq_self (K : ℕ) (m : ℤ) (hm : |m| ≤ (K : ℤ)) : centeredMod K m = m := by
  rw [centeredMod_def]
  rw [abs_le] at hm
  have hmod : (m + (K : ℤ)) % ((2 * K + 1 : ℕ) : ℤ) = m + (K : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  omega

/-- `2K + 1` divides `m - centeredMod K m`. -/
theorem dvd_sub_centeredMod (K : ℕ) (m : ℤ) :
    ((2 * K + 1 : ℕ) : ℤ) ∣ (m - centeredMod K m) := by
  rw [centeredMod_def]
  refine ⟨(m + (K : ℤ)) / ((2 * K + 1 : ℕ) : ℤ), ?_⟩
  have h := Int.mul_ediv_add_emod (m + (K : ℤ)) ((2 * K + 1 : ℕ) : ℤ)
  omega

/-- Aliasing identity: applying the odd-grid spectral differentiation matrix to an arbitrary
Fourier mode `exp (i m θ)` multiplies it by `i * centeredMod K m`. -/
theorem spectralDiffMatrix_mulVec_exp_alias (K : ℕ) (m : ℤ) (j : Fin (2 * K + 1)) :
    (∑ k : Fin (2 * K + 1),
      (spectralDiffMatrix (2 * K + 1) j k : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (collocNode (2 * K + 1) k : ℂ))) =
      Complex.I * (centeredMod K m : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (collocNode (2 * K + 1) j : ℂ)) := by
  obtain ⟨q, hq⟩ := dvd_sub_centeredMod K m
  have hN2ne : (2 * (K : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * K + 1 ≠ 0)
  have halias : ∀ k : Fin (2 * K + 1),
      Complex.exp (Complex.I * (m : ℂ) * (collocNode (2 * K + 1) k : ℂ)) =
        Complex.exp (Complex.I * (centeredMod K m : ℂ) * (collocNode (2 * K + 1) k : ℂ)) := by
    intro k
    have hm_eq : (m : ℂ) = (centeredMod K m : ℂ) + ((2 * K + 1 : ℕ) : ℂ) * (q : ℂ) := by
      have : m = centeredMod K m + ((2 * K + 1 : ℕ) : ℤ) * q := by omega
      exact_mod_cast this
    have harg : Complex.I * (m : ℂ) * (collocNode (2 * K + 1) k : ℂ) =
        Complex.I * (centeredMod K m : ℂ) * (collocNode (2 * K + 1) k : ℂ) +
          ((q * (k.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hm_eq, collocNode_def]
      push_cast
      field_simp [hN2ne]
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [halias]
  exact spectralDiffMatrix_mulVec_exp_mode K (centeredMod K m) (abs_centeredMod_le K m) j

/-! ### Section 3: Operator `ℓ∞` row-sum bound on odd grids -/

/-- The `1 × 1` spectral differentiation matrix is identically zero. -/
theorem spectralDiffMatrix_one : spectralDiffMatrix 1 = 0 := by
  ext j k
  fin_cases j
  fin_cases k
  simp [spectralDiffMatrix_diag]

private lemma harmonic_sum_le_one_add_log (K : ℕ) (hK : 1 ≤ K) :
    ∑ r ∈ Finset.Ico 1 (K + 1), (1 / (r : ℝ)) ≤ 1 + Real.log (K : ℝ) := by
  induction K with
  | zero => omega
  | succ K ih =>
    rcases eq_or_ne K 0 with rfl | hK0
    · simp
    · have hprev := ih (by omega)
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ K + 1)]
      have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      have hK1pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep : 1 / ((K + 1 : ℕ) : ℝ) ≤ Real.log ((K + 1 : ℕ) : ℝ) - Real.log (K : ℝ) := by
        have hexp := Real.add_one_le_exp (-1 / ((K + 1 : ℕ) : ℝ))
        have hfrac : -1 / ((K + 1 : ℕ) : ℝ) + 1 = (K : ℝ) / ((K + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [ne_of_gt hK1pos]; ring
        rw [hfrac] at hexp
        have hlog := Real.log_le_log (div_pos hKpos hK1pos) hexp
        rw [Real.log_div (ne_of_gt hKpos) (ne_of_gt hK1pos), Real.log_exp, neg_div] at hlog
        linarith
      linarith

/-- Operator `ℓ∞` row-sum bound for the odd-grid spectral differentiation matrix when `N ≥ 3`. -/
theorem spectralDiffMatrix_row_abs_sum_le {N : ℕ} (hN : Odd N) (h3 : 3 ≤ N) (j : Fin N) :
    ∑ k : Fin N, |spectralDiffMatrix N j k| ≤ ((N : ℝ) / 2) * (1 + Real.log (N : ℝ)) := by
  obtain ⟨K, rfl⟩ := hN
  have hK1 : 1 ≤ K := by omega
  have hodd : Odd (2 * K + 1) := ⟨K, rfl⟩
  have hNpos : (0 : ℝ) < ((2 * K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  simp_rw [spectralDiffMatrix_eq_oddDiffKernel hodd]
  have hbij : ∑ k : Fin (2 * K + 1), |oddDiffKernel (2 * K + 1) (j - k).val| =
      ∑ r : Fin (2 * K + 1), |oddDiffKernel (2 * K + 1) r.val| :=
    Fintype.sum_equiv (Equiv.subLeft j) _ _ (fun _ ↦ rfl)
  rw [hbij, sum_fin_oddDiffKernel hodd (fun r ↦ |oddDiffKernel (2 * K + 1) r|)
    (by simp [oddDiffKernel])]
  have hsplit : ∑ r ∈ Finset.Ico 1 (2 * K + 1), |oddDiffKernel (2 * K + 1) r| =
      (∑ r ∈ Finset.Ico 1 (K + 1), |oddDiffKernel (2 * K + 1) r|) +
      (∑ r ∈ Finset.Ico (K + 1) (2 * K + 1), |oddDiffKernel (2 * K + 1) r|) :=
    (Finset.sum_Ico_consecutive _ (by omega : 1 ≤ K + 1) (by omega : K + 1 ≤ 2 * K + 1)).symm
  rw [hsplit]
  have hsymm : ∑ r ∈ Finset.Ico (K + 1) (2 * K + 1), |oddDiffKernel (2 * K + 1) r| =
      ∑ r ∈ Finset.Ico 1 (K + 1), |oddDiffKernel (2 * K + 1) r| := by
    refine Finset.sum_nbij (fun r ↦ 2 * K + 1 - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Ico] at hr ⊢; omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at hab
      omega
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_Ico] at hr
      refine ⟨2 * K + 1 - r, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Ico]; omega
      · dsimp only; omega
    · intro r hr
      simp only [Finset.mem_Ico] at hr
      rw [oddDiffKernel_symm hodd (by omega) hr.2, abs_neg]
  rw [hsymm, ← two_mul, Finset.mul_sum]
  have hterm : ∀ r ∈ Finset.Ico 1 (K + 1),
      2 * |oddDiffKernel (2 * K + 1) r| ≤ (((2 * K + 1 : ℕ) : ℝ) / 2) * (1 / (r : ℝ)) := by
    intro r hr
    simp only [Finset.mem_Ico] at hr
    have hr0 : r ≠ 0 := by omega
    have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have harg0 : 0 ≤ (r : ℝ) * Real.pi / ((2 * K + 1 : ℕ) : ℝ) := by positivity
    have harg_le : (r : ℝ) * Real.pi / ((2 * K + 1 : ℕ) : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
      have h2r : (2 : ℝ) * (r : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * r ≤ 2 * K + 1)
      nlinarith [Real.pi_pos]
    have hjordan : 2 * (r : ℝ) / ((2 * K + 1 : ℕ) : ℝ) ≤
        Real.sin ((r : ℝ) * Real.pi / ((2 * K + 1 : ℕ) : ℝ)) := by
      have h := Real.mul_le_sin harg0 harg_le
      have hsimp : 2 / Real.pi * ((r : ℝ) * Real.pi / ((2 * K + 1 : ℕ) : ℝ)) =
          2 * (r : ℝ) / ((2 * K + 1 : ℕ) : ℝ) := by
        field_simp [Real.pi_ne_zero, ne_of_gt hNpos]
      linarith
    have hsin_pos : 0 < Real.sin ((r : ℝ) * Real.pi / ((2 * K + 1 : ℕ) : ℝ)) :=
      lt_of_lt_of_le (by positivity) hjordan
    simp only [oddDiffKernel, hr0, ite_false, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hsin_pos]
    have hcancel : 2 * (1 / (2 * Real.sin ((r : ℝ) * Real.pi / ((2 * K + 1 : ℕ) : ℝ)))) =
        1 / Real.sin ((r : ℝ) * Real.pi / ((2 * K + 1 : ℕ) : ℝ)) := by
      field_simp [ne_of_gt hsin_pos]
    rw [hcancel]
    calc 1 / Real.sin ((r : ℝ) * Real.pi / ((2 * K + 1 : ℕ) : ℝ))
        ≤ 1 / (2 * (r : ℝ) / ((2 * K + 1 : ℕ) : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) hjordan
      _ = (((2 * K + 1 : ℕ) : ℝ) / 2) * (1 / (r : ℝ)) := by
            field_simp [ne_of_gt hNpos, ne_of_gt hrpos]
  calc ∑ r ∈ Finset.Ico 1 (K + 1), 2 * |oddDiffKernel (2 * K + 1) r|
      ≤ ∑ r ∈ Finset.Ico 1 (K + 1), (((2 * K + 1 : ℕ) : ℝ) / 2) * (1 / (r : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (((2 * K + 1 : ℕ) : ℝ) / 2) * ∑ r ∈ Finset.Ico 1 (K + 1), (1 / (r : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (((2 * K + 1 : ℕ) : ℝ) / 2) * (1 + Real.log (K : ℝ)) := by
        gcongr; exact harmonic_sum_le_one_add_log K hK1
    _ ≤ (((2 * K + 1 : ℕ) : ℝ) / 2) * (1 + Real.log ((2 * K + 1 : ℕ) : ℝ)) := by
        gcongr
        omega


end

end

end Papers.arxiv_2512_13631
