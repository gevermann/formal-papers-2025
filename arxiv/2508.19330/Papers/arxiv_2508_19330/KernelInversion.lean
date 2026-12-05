module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Kattel, Abay Zhakenov, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of a one-dimensional
   superconductor", arXiv:2508.19330 (v1), https://arxiv.org/abs/2508.19330. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19330.Kernels

import TauCeti.Analysis.Fourier.ExpNegAbs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Takahashi Operator Identities, Yang–Yang Dual Kernels, and Inversion

This module proves the Takahashi integral operator properties (`takahashiOp`), the tridiagonal
Yang–Yang dual kernel relations (`yangYangKernel_tridiag`), the string-phase derivative identity
(`deriv_stringPhaseShift`), and the exact Takahashi matrix inversion identities
(`takahashiOp_takahashiOpA`, `takahashiOpA_takahashi_inversion`).

## Main results

- `takahashiOp_cauchyKernel_pair_real`, `takahashiOp_cauchyKernel_pair`,
  `takahashiOp_cauchyKernel_one`.
- `hasDerivAt_phaseShift`, `hasDerivAt_stringPhaseShift`, `deriv_stringPhaseShift`.
- `yangYangKernel_tridiag`, `takahashiOp_takahashiOpAKernel`, `takahashiOp_takahashiOpA`,
  `takahashiOp_takahashiOpA_one`, and `takahashiOpA_takahashi_inversion`.

## Source correspondence

- `main.tex`, Section S.2 (`main.tex:603--726`).
-/

public section

noncomputable section

open Complex Real MeasureTheory Filter Set
open scoped BigOperators Topology FourierTransform

namespace Papers.arxiv_2508_19330

theorem integrable_takahashiKernel_mul {f : ℝ → ℝ} (hf : Integrable f) (lam : ℝ) :
    Integrable (fun μ : ℝ ↦ takahashiKernel (lam - μ) * f μ) :=
  integrable_kernel_conv_mul continuous_takahashiKernel takahashiKernel_le_half hf lam

theorem integrable_takahashiOp {f : ℝ → ℝ} (hf : Integrable f) : Integrable (takahashiOp f) := by
  rw [show takahashiOp f = fun lam : ℝ ↦ ∫ μ : ℝ, takahashiKernel (lam - μ) * f μ from
    funext (takahashiOp_def f)]
  exact integrable_kernel_conv integrable_takahashiKernel hf

theorem continuous_takahashiOp {f : ℝ → ℝ} (hf : Integrable f) : Continuous (takahashiOp f) := by
  rw [show takahashiOp f = fun lam : ℝ ↦ ∫ μ : ℝ, takahashiKernel (lam - μ) * f μ from
    funext (takahashiOp_def f)]
  exact continuous_kernel_conv continuous_takahashiKernel takahashiKernel_le_half hf

theorem fourier_takahashiOp_real {f : ℝ → ℝ} (hf : Integrable f) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (takahashiOp f x : ℂ)) ξ =
      𝓕 (fun x : ℝ ↦ (takahashiKernel x : ℂ)) ξ * 𝓕 (fun x : ℝ ↦ (f x : ℂ)) ξ := by
  rw [show (fun x : ℝ ↦ (takahashiOp f x : ℂ)) =
      fun lam : ℝ ↦ ((∫ μ : ℝ, takahashiKernel (lam - μ) * f μ : ℝ) : ℂ) by
    ext lam; rw [takahashiOp_def]]
  exact fourier_kernel_conv_real continuous_takahashiKernel integrable_takahashiKernel
    takahashiKernel_le_half hf ξ

theorem takahashiOp_add {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (lam : ℝ) :
    takahashiOp (fun μ ↦ f μ + g μ) lam = takahashiOp f lam + takahashiOp g lam := by
  simp only [takahashiOp_def, mul_add]
  exact integral_add (integrable_takahashiKernel_mul hf lam)
    (integrable_takahashiKernel_mul hg lam)

theorem takahashiOp_const_mul (c : ℝ) (f : ℝ → ℝ) (lam : ℝ) :
    takahashiOp (fun μ ↦ c * f μ) lam = c * takahashiOp f lam := by
  simp only [takahashiOp_def, mul_left_comm (takahashiKernel (lam - _)), integral_const_mul]

theorem takahashiOp_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) (lam : ℝ) :
    takahashiOp (fun μ ↦ ∑ i ∈ s, f i μ) lam = ∑ i ∈ s, takahashiOp (f i) lam := by
  simp only [takahashiOp_def, Finset.mul_sum]
  exact integral_finsetSum s fun i hi ↦ integrable_takahashiKernel_mul (hf i hi) lam

private lemma cosh_pi_real_eq (ξ : ℝ) :
    Complex.cosh ((Real.pi * ξ : ℝ) : ℂ) =
      ((Real.exp (Real.pi * |ξ|) + Real.exp (-(Real.pi * |ξ|))) / 2 : ℝ) := by
  rw [← Complex.ofReal_cosh, ← Real.cosh_abs (Real.pi * ξ), abs_mul, abs_of_pos Real.pi_pos,
    Real.cosh_eq]

theorem takahashiOp_cauchyKernel_pair_real {α : ℝ} (hα : 1 < α) (μ : ℝ) :
    takahashiOp (cauchyKernel (α - 1)) μ + takahashiOp (cauchyKernel (α + 1)) μ =
      cauchyKernel α μ := by
  have hα0 : 0 < α := by linarith
  have hαm : 0 < α - 1 := by linarith
  have hαp : 0 < α + 1 := by linarith
  refine eq_of_fourier_eq
    (continuous_add_fun (continuous_takahashiOp (integrable_cauchyKernel _))
      (continuous_takahashiOp (integrable_cauchyKernel _)))
    (integrable_add_fun (integrable_takahashiOp (integrable_cauchyKernel _))
      (integrable_takahashiOp (integrable_cauchyKernel _)))
    (continuous_cauchyKernel α) (integrable_cauchyKernel α) ?_ ?_ μ
  · rw [show 𝓕 (fun x : ℝ ↦ (cauchyKernel α x : ℂ)) =
        fun ξ : ℝ ↦ (Real.exp (-(Real.pi * α * |ξ|)) : ℂ) from
      funext (fourier_cauchyKernel_real hα0)]
    exact (TauCeti.integrable_exp_neg_mul_abs (mul_pos Real.pi_pos hα0)).ofReal
  · ext ξ
    rw [fourier_ofReal_add (integrable_takahashiOp (integrable_cauchyKernel _))
        (integrable_takahashiOp (integrable_cauchyKernel _)) ξ,
      fourier_takahashiOp_real (integrable_cauchyKernel _) ξ,
      fourier_takahashiOp_real (integrable_cauchyKernel _) ξ, fourier_takahashiKernel_real ξ,
      fourier_cauchyKernel_real hαm ξ, fourier_cauchyKernel_real hαp ξ,
      fourier_cauchyKernel_real hα0 ξ, cosh_pi_real_eq ξ]
    have hc0 : Real.exp (Real.pi * |ξ|) + Real.exp (-(Real.pi * |ξ|)) ≠ 0 := by positivity
    rw [show (2 : ℂ) * (((Real.exp (Real.pi * |ξ|) + Real.exp (-(Real.pi * |ξ|))) / 2 : ℝ) : ℂ) =
        ((Real.exp (Real.pi * |ξ|) + Real.exp (-(Real.pi * |ξ|)) : ℝ) : ℂ) by push_cast; ring]
    simp only [one_div, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    rw [Complex.ofReal_inj, ← mul_add, inv_mul_eq_iff_eq_mul₀ hc0, add_mul,
      ← Real.exp_add, ← Real.exp_add]
    congr 1 <;> congr 1 <;> ring

theorem takahashiOp_cauchyKernel_pair {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) :
    takahashiOp (cauchyKernel ((n - 1 : ℕ) : ℝ)) μ +
      takahashiOp (cauchyKernel ((n + 1 : ℕ) : ℝ)) μ = cauchyKernel (n : ℝ) μ := by
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_add, Nat.cast_one]
  exact takahashiOp_cauchyKernel_pair_real (by exact_mod_cast (by omega : 1 < n)) μ

theorem takahashiOp_cauchyKernel_one (μ : ℝ) :
    takahashiKernel μ + takahashiOp (cauchyKernel 2) μ = cauchyKernel 1 μ := by
  refine eq_of_fourier_eq
    (continuous_add_fun continuous_takahashiKernel
      (continuous_takahashiOp (integrable_cauchyKernel 2)))
    (integrable_add_fun integrable_takahashiKernel
      (integrable_takahashiOp (integrable_cauchyKernel 2)))
    (continuous_cauchyKernel 1) (integrable_cauchyKernel 1) ?_ ?_ μ
  · rw [show 𝓕 (fun x : ℝ ↦ (cauchyKernel 1 x : ℂ)) =
        fun ξ : ℝ ↦ (Real.exp (-(Real.pi * 1 * |ξ|)) : ℂ) from
      funext (fourier_cauchyKernel_real one_pos)]
    exact (TauCeti.integrable_exp_neg_mul_abs (mul_pos Real.pi_pos one_pos)).ofReal
  · ext ξ
    rw [fourier_ofReal_add integrable_takahashiKernel
        (integrable_takahashiOp (integrable_cauchyKernel 2)) ξ,
      fourier_takahashiOp_real (integrable_cauchyKernel 2) ξ, fourier_takahashiKernel_real ξ,
      fourier_cauchyKernel_real two_pos ξ, fourier_cauchyKernel_real one_pos ξ, cosh_pi_real_eq ξ]
    have hc0 : Real.exp (Real.pi * |ξ|) + Real.exp (-(Real.pi * |ξ|)) ≠ 0 := by positivity
    rw [show (2 : ℂ) * (((Real.exp (Real.pi * |ξ|) + Real.exp (-(Real.pi * |ξ|))) / 2 : ℝ) : ℂ) =
        ((Real.exp (Real.pi * |ξ|) + Real.exp (-(Real.pi * |ξ|)) : ℝ) : ℂ) by push_cast; ring]
    simp only [one_div, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    rw [Complex.ofReal_inj, show (Real.exp (Real.pi * |ξ|) + Real.exp (-(Real.pi * |ξ|)))⁻¹ +
        (Real.exp (Real.pi * |ξ|) + Real.exp (-(Real.pi * |ξ|)))⁻¹ *
          Real.exp (-(Real.pi * 2 * |ξ|)) =
        (Real.exp (Real.pi * |ξ|) + Real.exp (-(Real.pi * |ξ|)))⁻¹ *
          (1 + Real.exp (-(Real.pi * 2 * |ξ|))) by ring,
      inv_mul_eq_iff_eq_mul₀ hc0, add_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    · rw [show Real.pi * |ξ| + -(Real.pi * 1 * |ξ|) = 0 by ring, Real.exp_zero]
    · congr 1; ring

theorem hasDerivAt_phaseShift {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    HasDerivAt (phaseShift α) (-(2 * Real.pi) * cauchyKernel α x) x := by
  rw [show phaseShift α = fun t ↦ -2 * Real.arctan (2 * t / α) from
    funext (phaseShift_apply_ne hα)]
  have harg : HasDerivAt (fun t : ℝ ↦ 2 * t / α) (2 / α) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).div_const α
  convert (harg.arctan).const_mul (-2) using 1
  rw [cauchyKernel_def]; field_simp [Real.pi_ne_zero, hα]

theorem hasDerivAt_stringPhaseShift {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (stringPhaseShift n m) ((2 * Real.pi) * stringStringKernel n m x) x := by
  rw [stringStringKernel_def, takahashiOpAKernel_def]
  simp only [Nat.ne_of_gt hn, Nat.ne_of_gt hm, or_self, ↓reduceIte]
  by_cases hnm : n = m
  · subst hnm
    rw [show stringPhaseShift n n = fun t ↦
        (2 * ∑ j ∈ Finset.Ico 1 n, phaseShift ((2 * j : ℕ) : ℝ) t) +
          phaseShift ((2 * n : ℕ) : ℝ) t by
        ext t; rw [stringPhaseShift_def, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; simp]
    simp only [↓reduceIte]
    have hs := HasDerivAt.fun_sum fun j (hj : j ∈ Finset.Ico 1 n) ↦
      hasDerivAt_phaseShift (by have := (Finset.mem_Ico.mp hj).1; positivity :
        ((2 * j : ℕ) : ℝ) ≠ 0) x
    have hn0 : ((2 * n : ℕ) : ℝ) ≠ 0 := by positivity
    convert (hs.const_mul 2).add (hasDerivAt_phaseShift hn0 x) using 1
    rw [← Finset.mul_sum]; ring
  · rw [show stringPhaseShift n m = fun t ↦
        phaseShift ((Int.natAbs ((n : ℤ) - (m : ℤ)) : ℕ) : ℝ) t +
          (2 * ∑ j ∈ Finset.Ico 1 (min n m),
            phaseShift ((Int.natAbs ((n : ℤ) - (m : ℤ)) + 2 * j : ℕ) : ℝ) t) +
          phaseShift ((n + m : ℕ) : ℝ) t by
        ext t; rw [stringPhaseShift_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnm]]
    simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hnm]
    have ha_pos : 0 < Int.natAbs ((n : ℤ) - (m : ℤ)) :=
      Int.natAbs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hnm))
    have ha0 : (Int.natAbs ((n : ℤ) - (m : ℤ)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
    have hs := HasDerivAt.fun_sum fun j (hj : j ∈ Finset.Ico 1 (min n m)) ↦
      hasDerivAt_phaseShift (by positivity :
        ((Int.natAbs ((n : ℤ) - (m : ℤ)) + 2 * j : ℕ) : ℝ) ≠ 0) x
    have hnm0 : ((n + m : ℕ) : ℝ) ≠ 0 := by positivity
    convert ((hasDerivAt_phaseShift ha0 x).add (hs.const_mul 2)).add
      (hasDerivAt_phaseShift hnm0 x) using 1
    rw [← Finset.mul_sum]; ring

theorem deriv_stringPhaseShift {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (x : ℝ) :
    (1 / (2 * Real.pi)) * deriv (stringPhaseShift n m) x = stringStringKernel n m x := by
  rw [(hasDerivAt_stringPhaseShift hn hm x).deriv]; field_simp [Real.pi_ne_zero]

@[simp]
theorem yangYangKernel_zero_left (m : ℕ) (μ : ℝ) : yangYangKernel 0 m μ = 0 := by
  simp [yangYangKernel_def]

@[simp]
theorem yangYangKernel_zero_right (n : ℕ) (μ : ℝ) : yangYangKernel n 0 μ = 0 := by
  simp [yangYangKernel_def]

theorem yangYangKernel_one {m : ℕ} (hm : 1 ≤ m) (μ : ℝ) :
    yangYangKernel 1 m μ = cauchyKernel (m : ℝ) μ := by
  rw [yangYangKernel_def, min_eq_left hm, Finset.Icc_self, Finset.sum_singleton]
  congr 2; omega

theorem yangYangKernel_symm (n m : ℕ) (μ : ℝ) :
    yangYangKernel n m μ = yangYangKernel m n μ := by
  simp only [yangYangKernel_def, min_comm n m, add_comm n m]

theorem yangYangKernel_neg (n m : ℕ) (μ : ℝ) :
    yangYangKernel n m (-μ) = yangYangKernel n m μ := by
  simp only [yangYangKernel_def, cauchyKernel_neg]

theorem continuous_yangYangKernel (n m : ℕ) : Continuous (yangYangKernel n m) := by
  rw [show yangYangKernel n m = fun μ ↦
      ∑ l ∈ Finset.Icc 1 (min n m), cauchyKernel ((n + m + 1 - 2 * l : ℕ) : ℝ) μ from
    funext (yangYangKernel_def n m)]
  exact continuous_finsetSum _ fun _ _ ↦ continuous_cauchyKernel _

theorem integrable_yangYangKernel (n m : ℕ) : Integrable (yangYangKernel n m) := by
  rw [show yangYangKernel n m = fun μ ↦
      ∑ l ∈ Finset.Icc 1 (min n m), cauchyKernel ((n + m + 1 - 2 * l : ℕ) : ℝ) μ from
    funext (yangYangKernel_def n m)]
  exact integrable_finsetSum _ fun _ _ ↦ integrable_cauchyKernel _

private lemma cauchyKernel_nat_abs_le {k : ℕ} (hk : 1 ≤ k) (μ : ℝ) :
    |cauchyKernel (k : ℝ) μ| ≤ 2 / Real.pi := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (cauchyKernel_abs_le hk0 μ).trans ?_
  rw [abs_of_pos (by positivity : (0 : ℝ) < k)]
  exact div_le_div_of_nonneg_left zero_le_two Real.pi_pos
    (by simpa using mul_le_mul_of_nonneg_left (by exact_mod_cast hk : (1 : ℝ) ≤ k) Real.pi_pos.le)

private lemma yangYangKernel_abs_le (n m : ℕ) (μ : ℝ) :
    |yangYangKernel n m μ| ≤ (min n m : ℝ) * (2 / Real.pi) := by
  rw [yangYangKernel_def]
  calc |∑ l ∈ Finset.Icc 1 (min n m), cauchyKernel ((n + m + 1 - 2 * l : ℕ) : ℝ) μ|
      ≤ ∑ l ∈ Finset.Icc 1 (min n m), |cauchyKernel ((n + m + 1 - 2 * l : ℕ) : ℝ) μ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.Icc 1 (min n m), (2 / Real.pi) := Finset.sum_le_sum fun l hl ↦
        cauchyKernel_nat_abs_le (by have := (Finset.mem_Icc.mp hl).2; omega) μ
    _ = _ := by simp [Nat.card_Icc]

theorem integrable_yangYangKernel_mul (n m : ℕ) {f : ℝ → ℝ} (hf : Integrable f) (μ : ℝ) :
    Integrable (fun lam : ℝ ↦ yangYangKernel n m (μ - lam) * f lam) :=
  integrable_kernel_conv_mul (continuous_yangYangKernel n m) (yangYangKernel_abs_le n m) hf μ

theorem takahashiOpAKernel_neg (n m : ℕ) (μ : ℝ) :
    takahashiOpAKernel n m (-μ) = takahashiOpAKernel n m μ := by
  simp only [takahashiOpAKernel_def, cauchyKernel_neg]

theorem takahashiOpAKernel_symm (n m : ℕ) (μ : ℝ) :
    takahashiOpAKernel n m μ = takahashiOpAKernel m n μ := by
  by_cases hn0 : n = 0 ∨ m = 0
  · simp [takahashiOpAKernel_def, hn0, hn0.symm]
  · have hm0 : ¬(m = 0 ∨ n = 0) := fun h ↦ hn0 h.symm
    rw [takahashiOpAKernel_def, takahashiOpAKernel_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hn0), ite_eq_right_iff.mpr (fun h ↦ absurd h hm0)]
    by_cases hnm : n = m
    · subst hnm; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hnm)]
      dsimp only
      rw [show Int.natAbs ((m : ℤ) - (n : ℤ)) = Int.natAbs ((n : ℤ) - (m : ℤ)) by
        rw [← Int.natAbs_neg, neg_sub], min_comm, add_comm n m]

private lemma takahashiOpAKernel_eq_fun (n m : ℕ) :
    takahashiOpAKernel n m = fun μ ↦
      if n = 0 ∨ m = 0 then 0
      else if n = m then
        (2 * ∑ j ∈ Finset.Ico 1 n, cauchyKernel ((2 * j : ℕ) : ℝ) μ) +
          cauchyKernel ((2 * n : ℕ) : ℝ) μ
      else
        let a := Int.natAbs ((n : ℤ) - (m : ℤ))
        cauchyKernel (a : ℝ) μ +
          (2 * ∑ j ∈ Finset.Ico 1 (min n m), cauchyKernel ((a + 2 * j : ℕ) : ℝ) μ) +
          cauchyKernel ((n + m : ℕ) : ℝ) μ := funext (takahashiOpAKernel_def n m)

theorem continuous_takahashiOpAKernel (n m : ℕ) : Continuous (takahashiOpAKernel n m) := by
  rw [takahashiOpAKernel_eq_fun]
  split_ifs
  · exact continuous_const
  · exact (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
      continuous_cauchyKernel _)).add (continuous_cauchyKernel _)
  · exact ((continuous_cauchyKernel _).add (continuous_const.mul
      (continuous_finsetSum _ fun _ _ ↦ continuous_cauchyKernel _))).add
        (continuous_cauchyKernel _)

theorem integrable_takahashiOpAKernel (n m : ℕ) : Integrable (takahashiOpAKernel n m) := by
  rw [takahashiOpAKernel_eq_fun]
  split_ifs
  · exact integrable_zero ℝ ℝ volume
  · exact ((integrable_finsetSum _ fun _ _ ↦ integrable_cauchyKernel _).const_mul 2).add
      (integrable_cauchyKernel _)
  · exact ((integrable_cauchyKernel _).add
      ((integrable_finsetSum _ fun _ _ ↦ integrable_cauchyKernel _).const_mul 2)).add
      (integrable_cauchyKernel _)

private lemma takahashiOpAKernel_abs_le (n m : ℕ) (μ : ℝ) :
    |takahashiOpAKernel n m μ| ≤ (2 * (min n m : ℝ) + 2) * (2 / Real.pi) := by
  have hC : 0 ≤ 2 / Real.pi := by positivity
  have hico : ∀ (f : ℕ → ℝ) (s : ℕ), 1 ≤ s → (∀ j ∈ Finset.Ico 1 s, |f j| ≤ 2 / Real.pi) →
      |∑ j ∈ Finset.Ico 1 s, f j| ≤ ((s : ℝ) - 1) * (2 / Real.pi) := fun f s hs hf ↦
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hf).trans_eq
      (by simp [Nat.card_Ico, Nat.cast_sub hs]))
  rw [takahashiOpAKernel_def]
  split_ifs with hn0 hnm
  · simp only [abs_zero]; positivity
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (not_or.mp hn0).1
    have h1 := hico (fun j ↦ cauchyKernel ((2 * j : ℕ) : ℝ) μ) n hn1 fun j hj ↦
      cauchyKernel_nat_abs_le (by have := (Finset.mem_Ico.mp hj).1; omega) μ
    have h2 := cauchyKernel_nat_abs_le (by omega : 1 ≤ 2 * n) μ
    have hab : |2 * ∑ j ∈ Finset.Ico 1 n, cauchyKernel ((2 * j : ℕ) : ℝ) μ +
        cauchyKernel ((2 * n : ℕ) : ℝ) μ| ≤
        2 * |∑ j ∈ Finset.Ico 1 n, cauchyKernel ((2 * j : ℕ) : ℝ) μ| +
          |cauchyKernel ((2 * n : ℕ) : ℝ) μ| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_two])
    subst hnm; simp only [min_self]; nlinarith
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (not_or.mp hn0).1
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (not_or.mp hn0).2
    have ha1 : 1 ≤ Int.natAbs ((n : ℤ) - (m : ℤ)) :=
      Int.natAbs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hnm))
    have h1 := hico (fun j ↦ cauchyKernel ((Int.natAbs ((n : ℤ) - (m : ℤ)) + 2 * j : ℕ) : ℝ) μ)
      (min n m) (le_min hn1 hm1) fun j hj ↦
        cauchyKernel_nat_abs_le (by have := (Finset.mem_Ico.mp hj).1; omega) μ
    rw [Nat.cast_min] at h1
    have h0 := cauchyKernel_nat_abs_le ha1 μ
    have h2 := cauchyKernel_nat_abs_le (by omega : 1 ≤ n + m) μ
    have hab : |cauchyKernel (Int.natAbs ((n : ℤ) - (m : ℤ)) : ℝ) μ +
          2 * ∑ j ∈ Finset.Ico 1 (min n m),
            cauchyKernel ((Int.natAbs ((n : ℤ) - (m : ℤ)) + 2 * j : ℕ) : ℝ) μ +
          cauchyKernel ((n + m : ℕ) : ℝ) μ| ≤
        |cauchyKernel (Int.natAbs ((n : ℤ) - (m : ℤ)) : ℝ) μ| +
          2 * |∑ j ∈ Finset.Ico 1 (min n m),
            cauchyKernel ((Int.natAbs ((n : ℤ) - (m : ℤ)) + 2 * j : ℕ) : ℝ) μ| +
          |cauchyKernel ((n + m : ℕ) : ℝ) μ| :=
      (abs_add_le _ _).trans (by gcongr; exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_two]))
    dsimp only at hab ⊢; nlinarith

private lemma yangYangKernel_eq_sum_range (n m : ℕ) (μ : ℝ) :
    yangYangKernel n m μ =
      ∑ k ∈ Finset.range (min n m), cauchyKernel ((n + m - 1 - 2 * k : ℕ) : ℝ) μ := by
  rw [yangYangKernel_def, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Order.succ_eq_add_one, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun k _ ↦ by congr 2; omega

private lemma sum_Ico_reflect_cauchy (a r : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.Ico 1 r, cauchyKernel ((a + 2 * j : ℕ) : ℝ) μ =
      ∑ k ∈ Finset.range (r - 1), cauchyKernel ((a + 2 * (r - 1 - k) : ℕ) : ℝ) μ := by
  rw [Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect]
  exact Finset.sum_congr rfl fun k hk ↦ by
    have hk' := Finset.mem_range.mp hk; congr 2; omega

private lemma sum_range_pair_eq (f : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k, (f j + f (j + 1)) = f 0 + 2 * (∑ j ∈ Finset.Ico 1 k, f j) + f k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top hk]; ring

theorem yangYangKernel_tridiag {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (μ : ℝ) :
    yangYangKernel (n - 1) m μ + yangYangKernel (n + 1) m μ = takahashiOpAKernel n m μ := by
  rw [yangYangKernel_eq_sum_range, yangYangKernel_eq_sum_range, takahashiOpAKernel_def,
    ite_eq_right_iff.mpr (by omega)]
  by_cases hnm : n = m
  · subst hnm
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), show min (n - 1) n = n - 1 by omega,
      show min (n + 1) n = (n - 1) + 1 by omega, Finset.sum_range_succ']
    have hs1 : ∑ k ∈ Finset.range (n - 1), cauchyKernel ((n + 1 + n - 1 - 2 * (k + 1) : ℕ) : ℝ) μ =
        ∑ k ∈ Finset.range (n - 1), cauchyKernel ((n - 1 + n - 1 - 2 * k : ℕ) : ℝ) μ :=
      Finset.sum_congr rfl fun k _ ↦ by congr 2; omega
    have hs2 : ∑ j ∈ Finset.Ico 1 n, cauchyKernel ((2 * j : ℕ) : ℝ) μ =
        ∑ k ∈ Finset.range (n - 1), cauchyKernel ((n - 1 + n - 1 - 2 * k : ℕ) : ℝ) μ := by
      have h0 := sum_Ico_reflect_cauchy 0 n μ
      simp only [Nat.zero_add] at h0
      exact h0.trans (Finset.sum_congr rfl fun k hk ↦ by
        have hk' := Finset.mem_range.mp hk; congr 2; omega)
    rw [hs1, hs2, show n + 1 + n - 1 - 2 * 0 = 2 * n by omega]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnm)]; dsimp only
    by_cases hlt : n < m
    · have ha : Int.natAbs ((n : ℤ) - (m : ℤ)) = m - n := by omega
      rw [ha, show min (n - 1) m = n - 1 by omega, show min (n + 1) m = n + 1 by omega,
        show min n m = n by omega, Finset.sum_range_succ',
        show ∑ k ∈ Finset.range n, cauchyKernel ((n + 1 + m - 1 - 2 * (k + 1) : ℕ) : ℝ) μ =
          (∑ k ∈ Finset.range (n - 1),
            cauchyKernel ((n - 1 + m - 1 - 2 * k : ℕ) : ℝ) μ) + cauchyKernel ((m - n : ℕ) : ℝ) μ by
          have hn_succ : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
          rw [hn_succ, Finset.sum_range_succ]
          congr 1
          · exact Finset.sum_congr rfl fun k _ ↦ by congr 2; omega
          · rw [show n + 1 + m - 1 - 2 * (n - 1 + 1) = m - n by omega],
        sum_Ico_reflect_cauchy]
      have hs2 : ∑ k ∈ Finset.range (n - 1),
            cauchyKernel ((m - n + 2 * (n - 1 - k) : ℕ) : ℝ) μ =
          ∑ k ∈ Finset.range (n - 1), cauchyKernel ((n - 1 + m - 1 - 2 * k : ℕ) : ℝ) μ :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk' := Finset.mem_range.mp hk; congr 2; omega
      rw [hs2, show n + 1 + m - 1 - 2 * 0 = n + m by omega]; ring
    · have hmn : m ≤ n := le_of_not_gt hlt
      have ha : Int.natAbs ((n : ℤ) - (m : ℤ)) = n - m := by omega
      have hm_succ : Finset.range m = Finset.range ((m - 1) + 1) := by rw [Nat.sub_add_cancel hm]
      rw [ha, show min (n - 1) m = m by omega, show min (n + 1) m = m by omega,
        show min n m = m by omega,
        show ∑ k ∈ Finset.range m, cauchyKernel ((n - 1 + m - 1 - 2 * k : ℕ) : ℝ) μ =
          (∑ k ∈ Finset.range (m - 1), cauchyKernel ((n - 1 + m - 1 - 2 * k : ℕ) : ℝ) μ) +
            cauchyKernel ((n - m : ℕ) : ℝ) μ by
          rw [hm_succ, Finset.sum_range_succ, show n - 1 + m - 1 - 2 * (m - 1) = n - m by omega],
        show ∑ k ∈ Finset.range m, cauchyKernel ((n + 1 + m - 1 - 2 * k : ℕ) : ℝ) μ =
          (∑ k ∈ Finset.range (m - 1), cauchyKernel ((n - 1 + m - 1 - 2 * k : ℕ) : ℝ) μ) +
            cauchyKernel ((n + m : ℕ) : ℝ) μ by
          rw [hm_succ, Finset.sum_range_succ']
          congr 1
          · exact Finset.sum_congr rfl fun k _ ↦ by congr 2; omega
          · rw [show n + 1 + m - 1 - 2 * 0 = n + m by omega],
        sum_Ico_reflect_cauchy]
      have hs2 : ∑ k ∈ Finset.range (m - 1),
            cauchyKernel ((n - m + 2 * (m - 1 - k) : ℕ) : ℝ) μ =
          ∑ k ∈ Finset.range (m - 1), cauchyKernel ((n - 1 + m - 1 - 2 * k : ℕ) : ℝ) μ :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk' := Finset.mem_range.mp hk; congr 2; omega
      rw [hs2]; ring

theorem takahashiOp_takahashiOpAKernel {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (μ : ℝ) :
    (if n = m then takahashiKernel μ else 0) + takahashiOp (takahashiOpAKernel n m) μ =
      yangYangKernel n m μ := by
  rw [takahashiOpAKernel_eq_fun]
  simp only [show ¬(n = 0 ∨ m = 0) by omega, ↓reduceIte]
  by_cases hnm : n = m
  · subst hnm
    simp only [↓reduceIte]
    rw [takahashiOp_add ((integrable_finsetSum _ fun _ _ ↦ integrable_cauchyKernel _).const_mul 2)
        (integrable_cauchyKernel _),
      takahashiOp_const_mul, takahashiOp_finsetSum _ fun _ _ ↦ integrable_cauchyKernel _]
    by_cases hn1 : n = 1
    · subst hn1; simp [takahashiOp_cauchyKernel_one, yangYangKernel_one]
    · have hn2 : 2 ≤ n := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hn2]
      have hpair := sum_range_pair_eq
        (fun r : ℕ ↦ takahashiOp (cauchyKernel ((2 * (r + 1) : ℕ) : ℝ)) μ) (by omega : 1 ≤ n - 1)
      rw [Finset.sum_Ico_eq_sum_range] at hpair
      have hico_eq : (∑ j ∈ Finset.Ico 2 n, takahashiOp (cauchyKernel ((2 * j : ℕ) : ℝ)) μ) =
          ∑ k ∈ Finset.range (n - 1 - 1),
            takahashiOp (cauchyKernel ((2 * (1 + k + 1) : ℕ) : ℝ)) μ := by
        rw [Finset.sum_Ico_eq_sum_range, show n - 2 = n - 1 - 1 by omega]
        exact Finset.sum_congr rfl fun k _ ↦ by congr 3; omega
      rw [← hico_eq, show 2 * ((n - 1) + 1) = 2 * n by omega] at hpair
      have hstep : (∑ r ∈ Finset.range (n - 1),
            (takahashiOp (cauchyKernel ((2 * (r + 1) : ℕ) : ℝ)) μ +
              takahashiOp (cauchyKernel ((2 * (r + 1 + 1) : ℕ) : ℝ)) μ)) =
          ∑ r ∈ Finset.range (n - 1), cauchyKernel ((2 * r + 3 : ℕ) : ℝ) μ :=
        Finset.sum_congr rfl fun r _ ↦ by
          simpa [show (2 * r + 3 : ℕ) - 1 = 2 * (r + 1) by omega,
            show (2 * r + 3 : ℕ) + 1 = 2 * (r + 1 + 1) by omega] using
            takahashiOp_cauchyKernel_pair (by omega : 2 ≤ 2 * r + 3) μ
      have hYY : yangYangKernel n n μ = cauchyKernel 1 μ +
          ∑ r ∈ Finset.range (n - 1), cauchyKernel ((2 * r + 3 : ℕ) : ℝ) μ := by
        have hn_succ : Finset.range n = Finset.range ((n - 1) + 1) := by
          rw [Nat.sub_add_cancel hn]
        rw [yangYangKernel_eq_sum_range, min_self, ← Finset.sum_range_reflect,
          hn_succ, Finset.sum_range_succ', add_comm (∑ _ ∈ _, _)]
        congr 1
        · rw [show n + n - 1 - 2 * (n - 1 - 0) = 1 by omega, Nat.cast_one]
        · exact Finset.sum_congr rfl fun r hr ↦ by
            have hr' := Finset.mem_range.mp hr; congr 2; omega
      rw [hYY, ← takahashiOp_cauchyKernel_one μ, ← hstep, hpair]
      simp only [zero_add, mul_one, Nat.cast_ofNat]; ring
  · simp only [hnm, ↓reduceIte, zero_add]
    rw [takahashiOp_add (integrable_add_fun (integrable_cauchyKernel _)
          ((integrable_finsetSum _ fun _ _ ↦ integrable_cauchyKernel _).const_mul 2))
        (integrable_cauchyKernel _),
      takahashiOp_add (integrable_cauchyKernel _)
        ((integrable_finsetSum _ fun _ _ ↦ integrable_cauchyKernel _).const_mul 2),
      takahashiOp_const_mul, takahashiOp_finsetSum _ fun _ _ ↦ integrable_cauchyKernel _]
    set a : ℕ := Int.natAbs ((n : ℤ) - (m : ℤ))
    set r : ℕ := min n m
    have hr : 1 ≤ r := le_min hn hm
    have hsum_nm : a + 2 * r = n + m := by dsimp [a, r]; omega
    have ha0 : 1 ≤ a := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hnm))
    have hpair := sum_range_pair_eq (fun j ↦ takahashiOp (cauchyKernel ((a + 2 * j : ℕ) : ℝ)) μ)
      hr
    simp only [mul_zero, add_zero] at hpair
    rw [← hsum_nm, ← hpair, yangYangKernel_eq_sum_range,
      ← Finset.sum_range_reflect (fun k ↦ cauchyKernel ((n + m - 1 - 2 * k : ℕ) : ℝ) μ) r]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    have hp := takahashiOp_cauchyKernel_pair (by omega : 2 ≤ a + 2 * j + 1) μ
    simpa [show a + 2 * j + 1 - 1 = a + 2 * j by omega,
      show a + 2 * j + 1 + 1 = a + 2 * (j + 1) by omega,
      show n + m - 1 - 2 * (r - 1 - j) = a + 2 * j + 1 by omega] using hp

@[simp]
theorem bracketOp_zero (f : ℝ → ℝ) (μ : ℝ) : bracketOp 0 f μ = 0 := by
  simp [bracketOp_def]

theorem bracketOp_neg_param (α : ℝ) (f : ℝ → ℝ) (μ : ℝ) :
    bracketOp (-α) f μ = -bracketOp α f μ := by
  simp only [bracketOp_def, cauchyKernel_neg_param, neg_mul, integral_neg]

@[simp]
theorem takahashiOpA_zero_left (m : ℕ) (f : ℝ → ℝ) (μ : ℝ) : takahashiOpA 0 m f μ = 0 := by
  simp [takahashiOpA_def]

@[simp]
theorem takahashiOpA_zero_right (n : ℕ) (f : ℝ → ℝ) (μ : ℝ) : takahashiOpA n 0 f μ = 0 := by
  simp [takahashiOpA_def]

theorem takahashiOpA_eq_add_integral (n m : ℕ) {f : ℝ → ℝ} (hf : Integrable f) (μ : ℝ) :
    takahashiOpA n m f μ =
      (if 1 ≤ n ∧ n = m then f μ else 0) +
        ∫ lam : ℝ, takahashiOpAKernel n m (μ - lam) * f lam := by
  by_cases h0 : n = 0 ∨ m = 0
  · rw [takahashiOpA_def, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
      show (fun lam ↦ takahashiOpAKernel n m (μ - lam) * f lam) = fun _ ↦ 0 from
        funext fun lam ↦ by rw [takahashiOpAKernel_def, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
          zero_mul],
      integral_zero, ite_eq_right_iff.mpr fun ⟨hn1, hnm⟩ ↦ by rcases h0 with rfl | rfl <;> omega,
      add_zero]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (not_or.mp h0).1
    have hker : (fun lam : ℝ ↦ takahashiOpAKernel n m (μ - lam) * f lam) = fun lam ↦
        if n = m then
          2 * ∑ j ∈ Finset.Ico 1 n, (cauchyKernel ((2 * j : ℕ) : ℝ) (μ - lam) * f lam) +
            cauchyKernel ((2 * n : ℕ) : ℝ) (μ - lam) * f lam
        else
          cauchyKernel (Int.natAbs ((n : ℤ) - (m : ℤ)) : ℝ) (μ - lam) * f lam +
            2 * ∑ j ∈ Finset.Ico 1 (min n m),
              (cauchyKernel ((Int.natAbs ((n : ℤ) - (m : ℤ)) + 2 * j : ℕ) : ℝ) (μ - lam) *
                f lam) +
            cauchyKernel ((n + m : ℕ) : ℝ) (μ - lam) * f lam := funext fun lam ↦ by
      rw [takahashiOpAKernel_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
      split_ifs <;> simp only [add_mul, mul_assoc, Finset.sum_mul]
    rw [takahashiOpA_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h0), hker]
    by_cases hnm : n = m
    · subst hnm
      simp only [hn, and_self, ↓reduceIte]
      have h1 : Integrable (fun lam : ℝ ↦
          2 * ∑ j ∈ Finset.Ico 1 n, cauchyKernel ((2 * j : ℕ) : ℝ) (μ - lam) * f lam) :=
        (integrable_finsetSum _ fun _ _ ↦ integrable_cauchyKernel_mul hf _ μ).const_mul 2
      rw [integral_add h1 (integrable_cauchyKernel_mul hf _ μ), integral_const_mul,
        integral_finsetSum _ fun _ _ ↦ integrable_cauchyKernel_mul hf _ μ]
      simp only [bracketOp_def]; ring
    · simp only [hnm, and_false, ↓reduceIte]
      have h1 : Integrable (fun lam : ℝ ↦
          2 * ∑ j ∈ Finset.Ico 1 (min n m),
            cauchyKernel ((Int.natAbs ((n : ℤ) - (m : ℤ)) + 2 * j : ℕ) : ℝ) (μ - lam) * f lam) :=
        (integrable_finsetSum _ fun _ _ ↦ integrable_cauchyKernel_mul hf _ μ).const_mul 2
      rw [integral_add (integrable_add_fun (integrable_cauchyKernel_mul hf _ μ) h1)
          (integrable_cauchyKernel_mul hf _ μ),
        integral_add (integrable_cauchyKernel_mul hf _ μ) h1,
        integral_const_mul, integral_finsetSum _ fun _ _ ↦ integrable_cauchyKernel_mul hf _ μ]
      simp only [bracketOp_def, zero_add]

theorem integrable_takahashiOpA (n m : ℕ) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (takahashiOpA n m f) := by
  rw [show takahashiOpA n m f = fun μ ↦ (if 1 ≤ n ∧ n = m then f μ else 0) +
      ∫ lam : ℝ, takahashiOpAKernel n m (μ - lam) * f lam from
    funext (takahashiOpA_eq_add_integral n m hf)]
  refine Integrable.add ?_ (integrable_kernel_conv (integrable_takahashiOpAKernel n m) hf)
  split_ifs
  · exact hf
  · exact integrable_zero ℝ ℝ volume

theorem takahashiOp_takahashiOpA (n m : ℕ) {f : ℝ → ℝ} (hf : Integrable f) (μ : ℝ) :
    takahashiOp (takahashiOpA n m f) μ = ∫ lam : ℝ, yangYangKernel n m (μ - lam) * f lam := by
  by_cases h0 : n = 0 ∨ m = 0
  · rcases h0 with rfl | rfl <;>
      simp [takahashiOp_def, takahashiOpA_zero_left, takahashiOpA_zero_right]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (not_or.mp h0).1
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (not_or.mp h0).2
    rw [show takahashiOpA n m f = fun x ↦ (if 1 ≤ n ∧ n = m then f x else 0) +
        ∫ lam : ℝ, takahashiOpAKernel n m (x - lam) * f lam from
      funext (takahashiOpA_eq_add_integral n m hf), takahashiOp_add]
    · have hassoc := kernel_conv_assoc (continuous_takahashiOpAKernel n m)
        (integrable_takahashiOpAKernel n m) (takahashiOpAKernel_abs_le n m)
        continuous_takahashiKernel takahashiKernel_le_half hf μ
      have hconv : takahashiOp (fun x ↦ ∫ lam : ℝ, takahashiOpAKernel n m (x - lam) * f lam) μ =
          ∫ lam : ℝ, takahashiOp (takahashiOpAKernel n m) (μ - lam) * f lam := by
        simpa only [takahashiOp_def] using hassoc
      have h_id : ∀ z : ℝ, takahashiOp (takahashiOpAKernel n m) z =
          yangYangKernel n m z - (if n = m then takahashiKernel z else 0) := fun z ↦
        eq_sub_of_add_eq' (takahashiOp_takahashiOpAKernel hn hm z)
      have hfirst : takahashiOp (fun x ↦ if 1 ≤ n ∧ n = m then f x else 0) μ =
          ∫ lam : ℝ, (if n = m then takahashiKernel (μ - lam) else 0) * f lam := by
        by_cases hnm : n = m
        · subst hnm; simp [hn, takahashiOp_def]
        · simp [hnm, takahashiOp_def]
      have hi1 : Integrable (fun lam : ℝ ↦
          (if n = m then takahashiKernel (μ - lam) else 0) * f lam) := by
        by_cases hnm : n = m
        · simp [hnm, integrable_takahashiKernel_mul hf μ]
        · simp [hnm]
      have hi2 : Integrable (fun lam : ℝ ↦
          takahashiOp (takahashiOpAKernel n m) (μ - lam) * f lam) := by
        simp_rw [h_id, sub_mul]
        exact (integrable_yangYangKernel_mul n m hf μ).sub hi1
      rw [hfirst, hconv, ← integral_add hi1 hi2]
      refine integral_congr_ae (.of_forall fun lam ↦ ?_)
      dsimp only; rw [h_id]; ring
    · split_ifs
      · exact hf
      · exact integrable_zero ℝ ℝ volume
    · exact integrable_kernel_conv (integrable_takahashiOpAKernel n m) hf

theorem takahashiOp_takahashiOpA_eq_sum (n m : ℕ) {f : ℝ → ℝ} (hf : Integrable f) (μ : ℝ) :
    takahashiOp (takahashiOpA n m f) μ =
      ∑ l ∈ Finset.Icc 1 (min n m), bracketOp ((n + m + 1 - 2 * l : ℕ) : ℝ) f μ := by
  rw [takahashiOp_takahashiOpA n m hf μ]
  simp only [yangYangKernel_def, Finset.sum_mul, bracketOp_def]
  exact integral_finsetSum _ fun _ _ ↦ integrable_cauchyKernel_mul hf _ μ

theorem takahashiOp_takahashiOpA_one {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ} (hf : Integrable f)
    (μ : ℝ) : takahashiOp (takahashiOpA 1 m f) μ = bracketOp (m : ℝ) f μ := by
  rw [takahashiOp_takahashiOpA 1 m hf μ, bracketOp_def]
  exact integral_congr_ae (.of_forall fun lam ↦ by dsimp only; rw [yangYangKernel_one hm])

theorem takahashiOpA_takahashi_inversion {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {f : ℝ → ℝ} (hf : Integrable f) (μ : ℝ) :
    takahashiOpA n m f μ -
      (takahashiOp (takahashiOpA (n - 1) m f) μ + takahashiOp (takahashiOpA (n + 1) m f) μ) =
      if n = m then f μ else 0 := by
  rw [takahashiOp_takahashiOpA (n - 1) m hf μ, takahashiOp_takahashiOpA (n + 1) m hf μ,
    ← integral_add (integrable_yangYangKernel_mul (n - 1) m hf μ)
      (integrable_yangYangKernel_mul (n + 1) m hf μ),
    takahashiOpA_eq_add_integral n m hf μ]
  have hsum : (∫ lam : ℝ, yangYangKernel (n - 1) m (μ - lam) * f lam +
        yangYangKernel (n + 1) m (μ - lam) * f lam) =
      ∫ lam : ℝ, takahashiOpAKernel n m (μ - lam) * f lam :=
    integral_congr_ae (.of_forall fun lam ↦ by
      dsimp only; rw [← add_mul, yangYangKernel_tridiag hn hm])
  rw [hsum]
  by_cases hnm : n = m
  · subst hnm; simp [hn]
  · simp [hnm]

/-! ### Bounded-Measurable (`L^∞`) Kernel Convolution and Takahashi Inversion -/

private lemma quasiMeasurePreserving_sub_prod :
    MeasureTheory.QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 - p.2)
      (volume.prod volume) volume := by
  refine ⟨measurable_sub.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_⟩
  rw [Measure.map_apply measurable_sub hs, Measure.prod_apply (hs.preimage measurable_sub)]
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' s)) = 0 := fun x ↦ by
    have hmeas : Measurable (fun y : ℝ ↦ x - y) := measurable_const.sub measurable_id
    change volume ((fun y : ℝ ↦ x - y) ⁻¹' s) = 0
    rw [← Measure.map_apply hmeas hs, Measure.map_sub_left_eq_self volume x, hvol]
  simp only [hsec, lintegral_zero]

private lemma integrable_kernel_mul_bdd {K f : ℝ → ℝ} {C : ℝ} (hK : Integrable K)
    (hf_m : AEStronglyMeasurable f volume) (hf_b : ∀ x : ℝ, ‖f x‖ ≤ C) (μ : ℝ) :
    Integrable (fun lam : ℝ ↦ K (μ - lam) * f lam) := by
  simpa only [mul_comm] using (hK.comp_sub_left μ).bdd_mul hf_m (.of_forall hf_b)

theorem integrable_cauchyKernel_mul_bdd {f : ℝ → ℝ} {C : ℝ}
    (hf_m : AEStronglyMeasurable f volume) (hf_b : ∀ x : ℝ, ‖f x‖ ≤ C) (α μ : ℝ) :
    Integrable (fun lam : ℝ ↦ cauchyKernel α (μ - lam) * f lam) :=
  integrable_kernel_mul_bdd (integrable_cauchyKernel α) hf_m hf_b μ

theorem integrable_takahashiKernel_mul_bdd {f : ℝ → ℝ} {C : ℝ}
    (hf_m : AEStronglyMeasurable f volume) (hf_b : ∀ x : ℝ, ‖f x‖ ≤ C) (μ : ℝ) :
    Integrable (fun lam : ℝ ↦ takahashiKernel (μ - lam) * f lam) :=
  integrable_kernel_mul_bdd integrable_takahashiKernel hf_m hf_b μ

theorem integrable_yangYangKernel_mul_bdd (n m : ℕ) {f : ℝ → ℝ} {C : ℝ}
    (hf_m : AEStronglyMeasurable f volume) (hf_b : ∀ x : ℝ, ‖f x‖ ≤ C) (μ : ℝ) :
    Integrable (fun lam : ℝ ↦ yangYangKernel n m (μ - lam) * f lam) :=
  integrable_kernel_mul_bdd (integrable_yangYangKernel n m) hf_m hf_b μ

theorem aestronglyMeasurable_kernel_conv {K f : ℝ → ℝ}
    (hK_m : AEStronglyMeasurable K volume) (hf_m : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun μ : ℝ ↦ ∫ x : ℝ, K (μ - x) * f x) volume :=
  ((hK_m.comp_quasiMeasurePreserving quasiMeasurePreserving_sub_prod).mul
    hf_m.comp_snd).integral_prod_right'

theorem aestronglyMeasurable_takahashiOpA (n m : ℕ) {f : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (takahashiOpA n m f) volume := by
  have hbr : ∀ α : ℝ, AEStronglyMeasurable (bracketOp α f) volume := fun α ↦ by
    rw [show bracketOp α f = fun μ ↦ ∫ lam : ℝ, cauchyKernel α (μ - lam) * f lam from
      funext (bracketOp_def α f)]
    exact aestronglyMeasurable_kernel_conv (continuous_cauchyKernel α).aestronglyMeasurable hf_m
  rw [show takahashiOpA n m f = fun μ ↦
      if n = 0 ∨ m = 0 then 0
      else if n = m then
        f μ + (2 * ∑ j ∈ Finset.Ico 1 n, bracketOp ((2 * j : ℕ) : ℝ) f μ) +
          bracketOp ((2 * n : ℕ) : ℝ) f μ
      else
        let a := Int.natAbs ((n : ℤ) - (m : ℤ))
        bracketOp (a : ℝ) f μ +
          (2 * ∑ j ∈ Finset.Ico 1 (min n m), bracketOp ((a + 2 * j : ℕ) : ℝ) f μ) +
          bracketOp ((n + m : ℕ) : ℝ) f μ from funext (takahashiOpA_def n m f)]
  split_ifs
  · exact aestronglyMeasurable_const
  · exact (hf_m.add ((Finset.aestronglyMeasurable_fun_sum _ fun _ _ ↦ hbr _).const_mul 2)).add
      (hbr _)
  · exact ((hbr _).add ((Finset.aestronglyMeasurable_fun_sum _ fun _ _ ↦ hbr _).const_mul 2)).add
      (hbr _)

theorem kernel_conv_assoc_bdd {K₁ K₂ f : ℝ → ℝ} {C : ℝ}
    (hK₁ : Integrable K₁) (hK₂ : Integrable K₂)
    (hf_m : AEStronglyMeasurable f volume) (hf_b : ∀ x : ℝ, ‖f x‖ ≤ C) (μ : ℝ) :
    (∫ x : ℝ, K₁ (μ - x) * ∫ y : ℝ, K₂ (x - y) * f y) =
      ∫ y : ℝ, (∫ x : ℝ, K₁ ((μ - y) - x) * K₂ x) * f y := by
  let F : ℝ → ℝ → ℝ := fun x y ↦ K₁ (μ - x) * K₂ (x - y) * f y
  have hF_m : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
    (((hK₁.comp_sub_left μ).aestronglyMeasurable.comp_fst).mul
      (hK₂.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_sub_prod)).mul
        hf_m.comp_snd
  have hslice : ∀ x : ℝ, Integrable (fun y : ℝ ↦ F x y) volume := fun x ↦ by
    simpa only [F, mul_assoc] using
      (integrable_kernel_mul_bdd hK₂ hf_m hf_b x).const_mul (K₁ (μ - x))
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff hF_m]
    refine ⟨.of_forall hslice, ?_⟩
    refine (((hK₁.comp_sub_left μ).norm).const_mul (|C| * ∫ y : ℝ, ‖K₂ y‖)).mono'
      hF_m.norm.integral_prod_right' (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hdom : Integrable (fun y : ℝ ↦ ‖K₁ (μ - x)‖ * ‖K₂ (x - y)‖ * |C|) volume :=
      (((hK₂.comp_sub_left x).norm).const_mul ‖K₁ (μ - x)‖).mul_const |C|
    calc ∫ y : ℝ, ‖F x y‖
        ≤ ∫ y : ℝ, ‖K₁ (μ - x)‖ * ‖K₂ (x - y)‖ * |C| :=
          integral_mono (hslice x).norm hdom fun y ↦ by
            simp only [F, norm_mul]
            exact mul_le_mul_of_nonneg_left ((hf_b y).trans (le_abs_self C))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖K₁ (μ - x)‖ * (∫ y : ℝ, ‖K₂ (x - y)‖) * |C| := by
          rw [integral_mul_const, integral_const_mul]
      _ = |C| * (∫ y : ℝ, ‖K₂ y‖) * ‖K₁ (μ - x)‖ := by
          rw [integral_sub_left_eq_self (fun y : ℝ ↦ ‖K₂ y‖) volume x]; ring
  have hL : (∫ x : ℝ, K₁ (μ - x) * ∫ y : ℝ, K₂ (x - y) * f y) =
      ∫ x : ℝ, ∫ y : ℝ, F x y := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by simp only [F, mul_assoc])
  rw [hL, MeasureTheory.integral_integral_swap hF_int]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [F]; rw [integral_mul_const]
  congr 1
  rw [← integral_add_right_eq_self (fun x : ℝ ↦ K₁ (μ - x) * K₂ (x - y)) y]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only; rw [show μ - (z + y) = (μ - y) - z by ring, add_sub_cancel_right]

theorem bracketOp_norm_le_bdd {α C : ℝ} (hC : 0 ≤ C) {f : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f volume) (hf_b : ∀ x : ℝ, ‖f x‖ ≤ C) (μ : ℝ) :
    ‖bracketOp α f μ‖ ≤ C := by
  have hpos : ∀ {β : ℝ}, 0 < β → ‖bracketOp β f μ‖ ≤ C := fun {β} hβ ↦ by
    rw [bracketOp_def]
    calc ‖∫ lam : ℝ, cauchyKernel β (μ - lam) * f lam‖
        ≤ ∫ lam : ℝ, ‖cauchyKernel β (μ - lam) * f lam‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ lam : ℝ, cauchyKernel β (μ - lam) * C :=
          integral_mono (integrable_cauchyKernel_mul_bdd hf_m hf_b β μ).norm
            (((integrable_cauchyKernel β).comp_sub_left μ).mul_const C) fun lam ↦ by
            rw [norm_mul, Real.norm_of_nonneg (cauchyKernel_pos hβ _).le]
            exact mul_le_mul_of_nonneg_left (hf_b lam) (cauchyKernel_pos hβ _).le
      _ = C := by
          rw [integral_mul_const, integral_sub_left_eq_self (cauchyKernel β) volume μ,
            integral_cauchyKernel hβ, one_mul]
  rcases lt_trichotomy α 0 with hlt | rfl | hgt
  · rw [show bracketOp α f μ = -bracketOp (-α) f μ by
        rw [bracketOp_neg_param, neg_neg], norm_neg]
    exact hpos (neg_pos.mpr hlt)
  · simp [hC]
  · exact hpos hgt

theorem takahashiOpA_eq_add_integral_bdd (n m : ℕ) {C : ℝ} {f : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f volume) (hf_b : ∀ x : ℝ, ‖f x‖ ≤ C) (μ : ℝ) :
    takahashiOpA n m f μ =
      (if 1 ≤ n ∧ n = m then f μ else 0) +
        ∫ lam : ℝ, takahashiOpAKernel n m (μ - lam) * f lam := by
  by_cases h0 : n = 0 ∨ m = 0
  · rw [takahashiOpA_def, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
      show (fun lam ↦ takahashiOpAKernel n m (μ - lam) * f lam) = fun _ ↦ 0 from
        funext fun lam ↦ by rw [takahashiOpAKernel_def, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
          zero_mul],
      integral_zero, ite_eq_right_iff.mpr fun ⟨hn1, hnm⟩ ↦ by rcases h0 with rfl | rfl <;> omega,
      add_zero]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (not_or.mp h0).1
    have hker : (fun lam : ℝ ↦ takahashiOpAKernel n m (μ - lam) * f lam) = fun lam ↦
        if n = m then
          2 * ∑ j ∈ Finset.Ico 1 n, (cauchyKernel ((2 * j : ℕ) : ℝ) (μ - lam) * f lam) +
            cauchyKernel ((2 * n : ℕ) : ℝ) (μ - lam) * f lam
        else
          cauchyKernel (Int.natAbs ((n : ℤ) - (m : ℤ)) : ℝ) (μ - lam) * f lam +
            2 * ∑ j ∈ Finset.Ico 1 (min n m),
              (cauchyKernel ((Int.natAbs ((n : ℤ) - (m : ℤ)) + 2 * j : ℕ) : ℝ) (μ - lam) *
                f lam) +
            cauchyKernel ((n + m : ℕ) : ℝ) (μ - lam) * f lam := funext fun lam ↦ by
      rw [takahashiOpAKernel_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
      split_ifs <;> simp only [add_mul, mul_assoc, Finset.sum_mul]
    rw [takahashiOpA_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h0), hker]
    by_cases hnm : n = m
    · subst hnm
      simp only [hn, and_self, ↓reduceIte]
      have h1 : Integrable (fun lam : ℝ ↦
          2 * ∑ j ∈ Finset.Ico 1 n, cauchyKernel ((2 * j : ℕ) : ℝ) (μ - lam) * f lam) :=
        (integrable_finsetSum _ fun _ _ ↦ integrable_cauchyKernel_mul_bdd hf_m hf_b _ μ).const_mul 2
      rw [integral_add h1 (integrable_cauchyKernel_mul_bdd hf_m hf_b _ μ), integral_const_mul,
        integral_finsetSum _ fun _ _ ↦ integrable_cauchyKernel_mul_bdd hf_m hf_b _ μ]
      simp only [bracketOp_def]; ring
    · simp only [hnm, and_false, ↓reduceIte]
      have h1 : Integrable (fun lam : ℝ ↦
          2 * ∑ j ∈ Finset.Ico 1 (min n m),
            cauchyKernel ((Int.natAbs ((n : ℤ) - (m : ℤ)) + 2 * j : ℕ) : ℝ) (μ - lam) * f lam) :=
        (integrable_finsetSum _ fun _ _ ↦ integrable_cauchyKernel_mul_bdd hf_m hf_b _ μ).const_mul 2
      rw [integral_add (integrable_add_fun (integrable_cauchyKernel_mul_bdd hf_m hf_b _ μ) h1)
          (integrable_cauchyKernel_mul_bdd hf_m hf_b _ μ),
        integral_add (integrable_cauchyKernel_mul_bdd hf_m hf_b _ μ) h1,
        integral_const_mul,
        integral_finsetSum _ fun _ _ ↦ integrable_cauchyKernel_mul_bdd hf_m hf_b _ μ]
      simp only [bracketOp_def, zero_add]

theorem takahashiOpA_norm_le_bdd (n m : ℕ) {C : ℝ} (hC : 0 ≤ C) {f : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f volume) (hf_b : ∀ x : ℝ, ‖f x‖ ≤ C) (μ : ℝ) :
    ‖takahashiOpA n m f μ‖ ≤ 2 * (min n m : ℝ) * C := by
  have hico : ∀ (g : ℕ → ℝ) (s : ℕ), 1 ≤ s → (∀ j ∈ Finset.Ico 1 s, ‖g j‖ ≤ C) →
      ‖∑ j ∈ Finset.Ico 1 s, g j‖ ≤ ((s : ℝ) - 1) * C := fun g s hs hg ↦
    (norm_sum_le _ _).trans ((Finset.sum_le_sum hg).trans_eq
      (by simp [Nat.card_Ico, Nat.cast_sub hs]))
  rw [takahashiOpA_def]
  split_ifs with hn0 hnm
  · simp only [norm_zero]; positivity
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (not_or.mp hn0).1
    have h1 := hico (fun j ↦ bracketOp ((2 * j : ℕ) : ℝ) f μ) n hn1 fun _ _ ↦
      bracketOp_norm_le_bdd hC hf_m hf_b μ
    have h2 := bracketOp_norm_le_bdd (α := ((2 * n : ℕ) : ℝ)) hC hf_m hf_b μ
    have htri : ‖f μ + 2 * ∑ j ∈ Finset.Ico 1 n, bracketOp ((2 * j : ℕ) : ℝ) f μ +
          bracketOp ((2 * n : ℕ) : ℝ) f μ‖ ≤
        ‖f μ‖ + 2 * ‖∑ j ∈ Finset.Ico 1 n, bracketOp ((2 * j : ℕ) : ℝ) f μ‖ +
          ‖bracketOp ((2 * n : ℕ) : ℝ) f μ‖ :=
      (norm_add_le _ _).trans (by
        gcongr; exact (norm_add_le _ _).trans_eq (by rw [norm_mul,
          Real.norm_of_nonneg zero_le_two]))
    subst hnm; simp only [min_self]; linarith [hf_b μ]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (not_or.mp hn0).1
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (not_or.mp hn0).2
    have h1 := hico (fun j ↦ bracketOp ((Int.natAbs ((n : ℤ) - (m : ℤ)) + 2 * j : ℕ) : ℝ) f μ)
      (min n m) (le_min hn1 hm1) fun _ _ ↦ bracketOp_norm_le_bdd hC hf_m hf_b μ
    rw [Nat.cast_min] at h1
    have h0 := bracketOp_norm_le_bdd (α := (Int.natAbs ((n : ℤ) - (m : ℤ)) : ℝ)) hC hf_m hf_b μ
    have h2 := bracketOp_norm_le_bdd (α := ((n + m : ℕ) : ℝ)) hC hf_m hf_b μ
    have htri : ‖bracketOp (Int.natAbs ((n : ℤ) - (m : ℤ)) : ℝ) f μ +
          2 * ∑ j ∈ Finset.Ico 1 (min n m),
            bracketOp ((Int.natAbs ((n : ℤ) - (m : ℤ)) + 2 * j : ℕ) : ℝ) f μ +
          bracketOp ((n + m : ℕ) : ℝ) f μ‖ ≤
        ‖bracketOp (Int.natAbs ((n : ℤ) - (m : ℤ)) : ℝ) f μ‖ +
          2 * ‖∑ j ∈ Finset.Ico 1 (min n m),
            bracketOp ((Int.natAbs ((n : ℤ) - (m : ℤ)) + 2 * j : ℕ) : ℝ) f μ‖ +
          ‖bracketOp ((n + m : ℕ) : ℝ) f μ‖ :=
      (norm_add_le _ _).trans (by
        gcongr; exact (norm_add_le _ _).trans_eq (by rw [norm_mul,
          Real.norm_of_nonneg zero_le_two]))
    dsimp only at htri ⊢; linarith

theorem continuous_kernel_conv_of_continuous_bdd {K f : ℝ → ℝ} {C : ℝ}
    (hK_i : Integrable K) (hf_c : Continuous f) (hf_b : ∀ x : ℝ, ‖f x‖ ≤ C) :
    Continuous (fun μ : ℝ ↦ ∫ x : ℝ, K (μ - x) * f x) := by
  have heq : (fun μ : ℝ ↦ ∫ x : ℝ, K (μ - x) * f x) =
      fun μ : ℝ ↦ ∫ y : ℝ, K y * f (μ - y) := by
    ext μ
    rw [← integral_sub_left_eq_self (fun y : ℝ ↦ K y * f (μ - y)) volume μ]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [sub_sub_cancel])
  rw [heq]
  refine MeasureTheory.continuous_of_dominated
    (bound := fun y : ℝ ↦ ‖K y‖ * |C|)
    (fun μ ↦ hK_i.aestronglyMeasurable.mul
      (hf_c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun μ ↦ .of_forall fun y ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hf_b _).trans (le_abs_self C)) (norm_nonneg _))
    (hK_i.norm.mul_const |C|)
    (.of_forall fun y ↦ continuous_const.mul (hf_c.comp (continuous_id.sub continuous_const)))

theorem continuous_takahashiOpA_bdd (n m : ℕ) {C : ℝ} {f : ℝ → ℝ}
    (hf_c : Continuous f) (hf_b : ∀ x : ℝ, ‖f x‖ ≤ C) :
    Continuous (takahashiOpA n m f) := by
  rw [show takahashiOpA n m f = fun μ ↦ (if 1 ≤ n ∧ n = m then f μ else 0) +
      ∫ lam : ℝ, takahashiOpAKernel n m (μ - lam) * f lam from
    funext (takahashiOpA_eq_add_integral_bdd n m hf_c.aestronglyMeasurable hf_b)]
  refine Continuous.add ?_
    (continuous_kernel_conv_of_continuous_bdd (integrable_takahashiOpAKernel n m) hf_c hf_b)
  split_ifs
  · exact hf_c
  · exact continuous_const

theorem takahashiOp_takahashiOpA_bdd (n m : ℕ) {C : ℝ} {f : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f volume) (hf_b : ∀ x : ℝ, ‖f x‖ ≤ C) (μ : ℝ) :
    takahashiOp (takahashiOpA n m f) μ = ∫ lam : ℝ, yangYangKernel n m (μ - lam) * f lam := by
  by_cases h0 : n = 0 ∨ m = 0
  · rcases h0 with rfl | rfl <;>
      simp [takahashiOp_def, takahashiOpA_zero_left, takahashiOpA_zero_right]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (not_or.mp h0).1
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (not_or.mp h0).2
    have hsplit_int1 : Integrable (fun x : ℝ ↦
        takahashiKernel (μ - x) * (if 1 ≤ n ∧ n = m then f x else 0)) := by
      split_ifs
      · exact integrable_takahashiKernel_mul_bdd hf_m hf_b μ
      · simp
    have hsplit_int2 : Integrable (fun x : ℝ ↦
        takahashiKernel (μ - x) * ∫ lam : ℝ, takahashiOpAKernel n m (x - lam) * f lam) := by
      refine integrable_kernel_mul_bdd integrable_takahashiKernel
        (aestronglyMeasurable_kernel_conv
          (continuous_takahashiOpAKernel n m).aestronglyMeasurable hf_m)
        (C := (∫ y : ℝ, ‖takahashiOpAKernel n m y‖) * |C|) (fun x ↦ ?_) μ
      calc ‖∫ lam : ℝ, takahashiOpAKernel n m (x - lam) * f lam‖
          ≤ ∫ lam : ℝ, ‖takahashiOpAKernel n m (x - lam) * f lam‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ lam : ℝ, ‖takahashiOpAKernel n m (x - lam)‖ * |C| :=
            integral_mono (integrable_kernel_mul_bdd (integrable_takahashiOpAKernel n m)
              hf_m hf_b x).norm
              (((integrable_takahashiOpAKernel n m).comp_sub_left x).norm.mul_const |C|)
              fun lam ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left ((hf_b lam).trans (le_abs_self C)) (norm_nonneg _)
        _ = (∫ y : ℝ, ‖takahashiOpAKernel n m y‖) * |C| := by
            rw [integral_mul_const,
              integral_sub_left_eq_self (fun y : ℝ ↦ ‖takahashiOpAKernel n m y‖) volume x]
    rw [show takahashiOpA n m f = fun x ↦ (if 1 ≤ n ∧ n = m then f x else 0) +
        ∫ lam : ℝ, takahashiOpAKernel n m (x - lam) * f lam from
      funext (takahashiOpA_eq_add_integral_bdd n m hf_m hf_b), takahashiOp_def]
    simp_rw [mul_add]
    rw [integral_add hsplit_int1 hsplit_int2]
    have hconv : (∫ x : ℝ, takahashiKernel (μ - x) *
          ∫ lam : ℝ, takahashiOpAKernel n m (x - lam) * f lam) =
        ∫ lam : ℝ, takahashiOp (takahashiOpAKernel n m) (μ - lam) * f lam := by
      simpa only [takahashiOp_def] using kernel_conv_assoc_bdd integrable_takahashiKernel
        (integrable_takahashiOpAKernel n m) hf_m hf_b μ
    have h_id : ∀ z : ℝ, takahashiOp (takahashiOpAKernel n m) z =
        yangYangKernel n m z - (if n = m then takahashiKernel z else 0) := fun z ↦
      eq_sub_of_add_eq' (takahashiOp_takahashiOpAKernel hn hm z)
    have hfirst : (∫ x : ℝ, takahashiKernel (μ - x) * (if 1 ≤ n ∧ n = m then f x else 0)) =
        ∫ lam : ℝ, (if n = m then takahashiKernel (μ - lam) else 0) * f lam := by
      by_cases hnm : n = m
      · subst hnm; simp [hn]
      · simp [hnm]
    have hi1 : Integrable (fun lam : ℝ ↦
        (if n = m then takahashiKernel (μ - lam) else 0) * f lam) := by
      by_cases hnm : n = m
      · simp [hnm, integrable_takahashiKernel_mul_bdd hf_m hf_b μ]
      · simp [hnm]
    have hi2 : Integrable (fun lam : ℝ ↦
        takahashiOp (takahashiOpAKernel n m) (μ - lam) * f lam) := by
      simp_rw [h_id, sub_mul]
      exact (integrable_yangYangKernel_mul_bdd n m hf_m hf_b μ).sub hi1
    rw [hfirst, hconv, ← integral_add hi1 hi2]
    refine integral_congr_ae (.of_forall fun lam ↦ ?_)
    dsimp only; rw [h_id]; ring

theorem takahashiOpA_takahashi_inversion_bdd {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {C : ℝ}
    {f : ℝ → ℝ} (hf_m : AEStronglyMeasurable f volume) (hf_b : ∀ x : ℝ, ‖f x‖ ≤ C) (μ : ℝ) :
    takahashiOpA n m f μ -
      (takahashiOp (takahashiOpA (n - 1) m f) μ + takahashiOp (takahashiOpA (n + 1) m f) μ) =
      if n = m then f μ else 0 := by
  rw [takahashiOp_takahashiOpA_bdd (n - 1) m hf_m hf_b μ,
    takahashiOp_takahashiOpA_bdd (n + 1) m hf_m hf_b μ,
    ← integral_add (integrable_yangYangKernel_mul_bdd (n - 1) m hf_m hf_b μ)
      (integrable_yangYangKernel_mul_bdd (n + 1) m hf_m hf_b μ),
    takahashiOpA_eq_add_integral_bdd n m hf_m hf_b μ]
  have hsum : (∫ lam : ℝ, yangYangKernel (n - 1) m (μ - lam) * f lam +
        yangYangKernel (n + 1) m (μ - lam) * f lam) =
      ∫ lam : ℝ, takahashiOpAKernel n m (μ - lam) * f lam :=
    integral_congr_ae (.of_forall fun lam ↦ by
      dsimp only; rw [← add_mul, yangYangKernel_tridiag hn hm])
  rw [hsum]
  by_cases hnm : n = m
  · subst hnm; simp [hn]
  · simp [hnm]

end Papers.arxiv_2508_19330

end

end

