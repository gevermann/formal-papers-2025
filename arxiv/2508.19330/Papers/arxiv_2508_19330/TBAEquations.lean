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

public import Papers.arxiv_2508_19330.KernelInversion
public import Papers.arxiv_2508_19330.ShiftedSech

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Yang–Yang Variational Principle and TBA Equations

This module derives the Thermodynamic Bethe Ansatz (TBA) equations from the Yang–Yang free-energy
functional and establishes the pre-TBA to TBA tridiagonal equivalence, the double-scaling limit,
and dual TBA relations in the physical `L^∞_x ℓ^1_k` class. Unconditional existence of positive
TBA solutions and physical finite-cutoff witnesses are proved in `TBAExistence.lean`; general-`k`
kernel collapses and tower
free-energy collapses, asymptotic constant TBA solutions, the regularized charge free energy, and
the Fredholm fluctuation operators are proved in `TowerCollapse.lean`.

## Main results

- **Yang–Yang variational stationarity (`main.tex:673--694`)**: `yangYangEntropyTerm_eq_log_ratio`,
  `yangYangEntropyTerm_hasFDerivAt`, `yangYangFreeEnergyTerm_hasDerivAt`, `integral_mul_bracketOp`,
  `integral_mul_takahashiOpA`, and `satisfiesPreTBA_of_yangYang_stationarity`.
- **Pre-TBA to TBA equivalence (`main.tex:167--176, 653, 683, 693--725`)**: `takahashiOp_const`,
  `takahashiOp_zeeman_cancel`, `takahashiOp_phaseShift_rec`, `takahashiOp_phaseShift_two`,
  `drivingTerm`, `drivingTerm_tridiag_cancel`, `drivingTerm_one_sub_takahashiOp_two`,
  `tendsto_neg_drivingTerm_one_sub_takahashiOp_two`, `tridiagTBA_of_satisfiesPreTBA`,
  `satisfiesTBA_of_satisfiesPreTBA`, `satisfiesTBA_of_satisfiesPreTBA_drivingTerm`,
  `dualTBA_of_satisfiesPreTBA`, and `dualTBA_one_of_satisfiesPreTBA`.

## Source correspondence

- `main.tex`, Eqs. (5)--(6) and Eqs. (S.32)--(S.40).
-/

public section

noncomputable section

open Complex Real MeasureTheory Filter Set
open scoped BigOperators Topology FourierTransform Convolution

namespace Papers.arxiv_2508_19330

/-! ### 1. Yang–Yang Functional, Operator Symmetry, and Euler–Lagrange Stationarity -/

/-- Logarithmic ratio identity for the Yang–Yang entropy density, Eq. (S.34) (`main.tex:685`). -/
theorem yangYangEntropyTerm_eq_log_ratio {σ σh : ℝ} (hσ : 0 < σ) (hσh : 0 < σh) :
    yangYangEntropyTerm σ σh =
      σ * Real.log (1 + σh / σ) + σh * Real.log (1 + σ / σh) := by
  have hsum : 0 < σ + σh := add_pos hσ hσh
  have hr1 : 1 + σh / σ = (σ + σh) / σ := by rw [one_add_div hσ.ne', add_comm]
  have hr2 : 1 + σ / σh = (σ + σh) / σh := by rw [one_add_div hσh.ne', add_comm]
  rw [yangYangEntropyTerm_def, hr1, hr2, Real.log_div hsum.ne' hσ.ne',
    Real.log_div hsum.ne' hσh.ne']
  ring

/-- Fréchet derivative of `yangYangEntropyTerm` on the positive quadrant `(0, ∞) × (0, ∞)`. -/
theorem yangYangEntropyTerm_hasFDerivAt {σ σh : ℝ} (hσ : 0 < σ) (hσh : 0 < σh) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ yangYangEntropyTerm p.1 p.2)
      (Real.log (1 + σh / σ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Real.log (1 + σ / σh) • ContinuousLinearMap.snd ℝ ℝ ℝ) (σ, σh) := by
  have hsum : 0 < σ + σh := add_pos hσ hσh
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (σ, σh) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (σ, σh) :=
    hasFDerivAt_snd
  have hs := hfst.fun_add hsnd
  rw [show (fun p : ℝ × ℝ ↦ yangYangEntropyTerm p.1 p.2) = fun p : ℝ × ℝ ↦
      (p.1 + p.2) * Real.log (p.1 + p.2) - p.1 * Real.log p.1 - p.2 * Real.log p.2 from
    funext fun p ↦ yangYangEntropyTerm_def p.1 p.2]
  refine (((hs.mul (hs.log hsum.ne')).sub (hfst.mul (hfst.log hσ.ne'))).sub
    (hsnd.mul (hsnd.log hσh.ne'))).congr_fderiv ?_
  have hr1 : 1 + σh / σ = (σ + σh) / σ := by rw [one_add_div hσ.ne', add_comm]
  have hr2 : 1 + σ / σh = (σ + σh) / σh := by rw [one_add_div hσh.ne', add_comm]
  ext <;> simp [hr1, hr2, Real.log_div hsum.ne' hσ.ne', Real.log_div hsum.ne' hσh.ne'] <;>
    field_simp [hσ.ne', hσh.ne', hsum.ne'] <;> ring

/-- Pointwise first variation of the Yang–Yang free-energy integrand at `t = 0`. -/
theorem yangYangFreeEnergyTerm_hasDerivAt {g T σ σh δσ δσh : ℝ} (hσ : 0 < σ) (hσh : 0 < σh) :
    HasDerivAt
      (fun t : ℝ ↦ g * (σ + t * δσ) - T * yangYangEntropyTerm (σ + t * δσ) (σh + t * δσh))
      ((g - T * Real.log (1 + σh / σ)) * δσ - T * Real.log (1 + σ / σh) * δσh) 0 := by
  have hp1 : HasDerivAt (fun t : ℝ ↦ σ + t * δσ) δσ 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const δσ).const_add σ).congr_deriv (by simp)
  have hp2 : HasDerivAt (fun t : ℝ ↦ σh + t * δσh) δσh 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const δσh).const_add σh).congr_deriv (by simp)
  have hS : HasDerivAt (fun t : ℝ ↦ yangYangEntropyTerm (σ + t * δσ) (σh + t * δσh))
      (Real.log (1 + σh / σ) * δσ + Real.log (1 + σ / σh) * δσh) 0 := by
    have hp := HasDerivAt.prodMk hp1 hp2
    have hF : HasFDerivAt (fun p : ℝ × ℝ ↦ yangYangEntropyTerm p.1 p.2)
        (Real.log (1 + σh / σ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Real.log (1 + σ / σh) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (σ + (0 : ℝ) * δσ, σh + (0 : ℝ) * δσh) := by
      simpa using yangYangEntropyTerm_hasFDerivAt hσ hσh
    have hcomp := hF.comp_hasDerivAt (0 : ℝ) hp
    simpa only [Function.comp_def, smul_eq_mul, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] using hcomp
  exact ((hp1.const_mul g).sub (hS.const_mul T)).congr_deriv (by ring)

private lemma integrable_kernel_conv_mul_norm_le {k f : ℝ → ℝ} {C : ℝ} (hk_c : Continuous k)
    (hk_b : ∀ x : ℝ, |k x| ≤ C) (hf : Integrable f) (μ : ℝ) :
    ‖∫ lam : ℝ, k (μ - lam) * f lam‖ ≤ C * ∫ lam : ℝ, ‖f lam‖ := by
  calc ‖∫ lam : ℝ, k (μ - lam) * f lam‖
      ≤ ∫ lam : ℝ, ‖k (μ - lam) * f lam‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ lam : ℝ, C * ‖f lam‖ := integral_mono
        (integrable_kernel_conv_mul hk_c hk_b hf μ).norm (hf.norm.const_mul C) fun lam ↦ by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hk_b _) (norm_nonneg _)
    _ = C * ∫ lam : ℝ, ‖f lam‖ := integral_const_mul C _

private lemma integral_mul_kernel_conv_swap {k₁ k₂ f g : ℝ → ℝ} {C : ℝ}
    (hk₁_c : Continuous k₁) (hk₁_b : ∀ x, |k₁ x| ≤ C) (hk_symm : ∀ x, k₂ (-x) = k₁ x)
    (hf : Integrable f) (hg : Integrable g) :
    ∫ μ : ℝ, f μ * (∫ lam : ℝ, k₁ (μ - lam) * g lam) =
      ∫ μ : ℝ, (∫ lam : ℝ, k₂ (μ - lam) * f lam) * g μ := by
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ f p.1 * k₁ (p.1 - p.2) * g p.2)
      (volume.prod volume) := by
    refine ((hf.norm.mul_prod hg.norm).const_mul C).mono'
      (((hf.aestronglyMeasurable.comp_fst).mul
        ((hk₁_c.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)).mul
        hg.aestronglyMeasurable.comp_snd) (.of_forall fun p ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    calc |f p.1| * |k₁ (p.1 - p.2)| * |g p.2| ≤ |f p.1| * C * |g p.2| := by gcongr; exact hk₁_b _
      _ = C * (|f p.1| * |g p.2|) := by ring
  have hL : (∫ μ : ℝ, f μ * ∫ lam : ℝ, k₁ (μ - lam) * g lam) =
      ∫ μ : ℝ, ∫ lam : ℝ, f μ * k₁ (μ - lam) * g lam :=
    integral_congr_ae (.of_forall fun μ ↦ by
      dsimp only; rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun lam ↦ by ring))
  have hR : (∫ lam : ℝ, (∫ μ : ℝ, k₂ (lam - μ) * f μ) * g lam) =
      ∫ lam : ℝ, ∫ μ : ℝ, f μ * k₁ (μ - lam) * g lam :=
    integral_congr_ae (.of_forall fun lam ↦ by
      dsimp only; rw [← integral_mul_const]
      exact integral_congr_ae (.of_forall fun μ ↦ by
        dsimp only; rw [← neg_sub μ lam, hk_symm]; ring))
  rw [hL, hR, integral_integral_swap hint_prod]

/-- Symmetry of the Cauchy convolution operator `[α]` on integrable functions. -/
theorem integral_mul_bracketOp (α : ℝ) {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    ∫ μ : ℝ, f μ * bracketOp α g μ = ∫ μ : ℝ, bracketOp α f μ * g μ := by
  by_cases hα : α = 0
  · subst hα; simp [bracketOp_zero]
  · simp only [bracketOp_def]
    exact integral_mul_kernel_conv_swap (continuous_cauchyKernel α) (cauchyKernel_abs_le hα)
      (cauchyKernel_neg α) hf hg

private lemma takahashiOpAKernel_abs_le_min (n m : ℕ) (μ : ℝ) :
    |takahashiOpAKernel n m μ| ≤ (2 * (min n m : ℝ) + 2) * (2 / Real.pi) := by
  have hC : 0 ≤ 2 / Real.pi := by positivity
  have hkn : ∀ k : ℕ, 1 ≤ k → |cauchyKernel (k : ℝ) μ| ≤ 2 / Real.pi := fun k hk ↦ by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine (cauchyKernel_abs_le hk0 μ).trans ?_
    rw [abs_of_pos (by positivity : (0 : ℝ) < k)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    exact div_le_div_of_nonneg_left zero_le_two Real.pi_pos
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hk1 Real.pi_pos.le)
  have hico : ∀ (f : ℕ → ℝ) (s : ℕ), 1 ≤ s → (∀ j ∈ Finset.Ico 1 s, |f j| ≤ 2 / Real.pi) →
      |∑ j ∈ Finset.Ico 1 s, f j| ≤ ((s : ℝ) - 1) * (2 / Real.pi) := fun f s hs hf ↦
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hf).trans_eq
      (by simp [Nat.card_Ico, Nat.cast_sub hs]))
  rw [takahashiOpAKernel_def]
  split_ifs with hn0 hnm
  · simp only [abs_zero]; positivity
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (not_or.mp hn0).1
    have h1 := hico (fun j ↦ cauchyKernel ((2 * j : ℕ) : ℝ) μ) n hn1 fun j hj ↦
      hkn (2 * j) (by have := (Finset.mem_Ico.mp hj).1; omega)
    have h2 := hkn (2 * n) (by omega)
    have hab : |2 * ∑ j ∈ Finset.Ico 1 n, cauchyKernel ((2 * j : ℕ) : ℝ) μ +
          cauchyKernel ((2 * n : ℕ) : ℝ) μ| ≤
        2 * |∑ j ∈ Finset.Ico 1 n, cauchyKernel ((2 * j : ℕ) : ℝ) μ| +
          |cauchyKernel ((2 * n : ℕ) : ℝ) μ| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_two])
    subst hnm; simp only [min_self]; nlinarith
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (not_or.mp hn0).1
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (not_or.mp hn0).2
    have h1 := hico (fun j ↦ cauchyKernel ((Int.natAbs ((n : ℤ) - (m : ℤ)) + 2 * j : ℕ) : ℝ) μ)
      (min n m) (le_min hn1 hm1) fun j hj ↦
        hkn _ (by have := (Finset.mem_Ico.mp hj).1; omega)
    rw [Nat.cast_min] at h1
    have h0 := hkn _ (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hnm)))
    have h2 := hkn (n + m) (by omega)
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

/-- Symmetry of the Takahashi string-string operator `A_{nm}` on integrable functions. -/
theorem integral_mul_takahashiOpA (n m : ℕ) {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) :
    ∫ μ : ℝ, f μ * takahashiOpA n m g μ = ∫ μ : ℝ, takahashiOpA m n f μ * g μ := by
  let D : ℝ → ℝ := fun μ ↦ if 1 ≤ n ∧ n = m then f μ * g μ else 0
  let KL : ℝ → ℝ := fun μ ↦ f μ * ∫ lam : ℝ, takahashiOpAKernel n m (μ - lam) * g lam
  let KR : ℝ → ℝ := fun μ ↦ (∫ lam : ℝ, takahashiOpAKernel m n (μ - lam) * f lam) * g μ
  let C : ℝ := (2 * (min n m : ℝ) + 2) * (2 / Real.pi)
  have hKL_int : Integrable KL :=
    (hf.bdd_mul (c := C * ∫ lam : ℝ, ‖g lam‖)
      (continuous_kernel_conv (continuous_takahashiOpAKernel n m)
        (takahashiOpAKernel_abs_le_min n m) hg).aestronglyMeasurable
      (.of_forall fun μ ↦ integrable_kernel_conv_mul_norm_le (continuous_takahashiOpAKernel n m)
        (takahashiOpAKernel_abs_le_min n m) hg μ)).congr (.of_forall fun μ ↦ mul_comm _ _)
  have hKR_int : Integrable KR := hg.bdd_mul
    (c := (2 * (min m n : ℝ) + 2) * (2 / Real.pi) * ∫ lam : ℝ, ‖f lam‖)
    (continuous_kernel_conv (continuous_takahashiOpAKernel m n)
      (takahashiOpAKernel_abs_le_min m n) hf).aestronglyMeasurable
    (.of_forall fun μ ↦ integrable_kernel_conv_mul_norm_le (continuous_takahashiOpAKernel m n)
      (takahashiOpAKernel_abs_le_min m n) hf μ)
  have hKL_eq : (fun μ ↦ f μ * takahashiOpA n m g μ) = fun μ ↦ D μ + KL μ := funext fun μ ↦ by
    rw [takahashiOpA_eq_add_integral n m hg μ, mul_add]; dsimp [D]; split_ifs <;> ring
  have hKR_eq : (fun μ ↦ takahashiOpA m n f μ * g μ) = fun μ ↦ D μ + KR μ := funext fun μ ↦ by
    rw [takahashiOpA_eq_add_integral m n hf μ, add_mul]; dsimp [D, KR]
    by_cases h1 : 1 ≤ m ∧ m = n
    · have h2 : 1 ≤ n ∧ n = m := ⟨h1.1.trans_eq h1.2, h1.2.symm⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
    · have h2 : ¬(1 ≤ n ∧ n = m) := fun h ↦ h1 ⟨h.1.trans_eq h.2, h.2.symm⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        zero_mul, zero_add]
  have hK_swap : ∫ μ : ℝ, KL μ = ∫ μ : ℝ, KR μ :=
    integral_mul_kernel_conv_swap (continuous_takahashiOpAKernel n m)
      (takahashiOpAKernel_abs_le_min n m)
      (fun x ↦ by rw [takahashiOpAKernel_symm m n, takahashiOpAKernel_neg]) hf hg
  rw [hKL_eq, hKR_eq]
  by_cases hD : Integrable D
  · rw [integral_add hD hKL_int, integral_add hD hKR_int, hK_swap]
  · have h1 : ¬Integrable (fun μ ↦ D μ + KL μ) := fun h ↦
      hD ((h.sub hKL_int).congr (.of_forall fun μ ↦ by simp))
    have h2 : ¬Integrable (fun μ ↦ D μ + KR μ) := fun h ↦
      hD ((h.sub hKR_int).congr (.of_forall fun μ ↦ by simp))
    rw [integral_undef h1, integral_undef h2]

private lemma eq_zero_of_continuous_integral_mul_eq_zero {R : ℝ → ℝ} (hR : Continuous R)
    (hInt : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∫ x : ℝ, R x * φ x = 0) (x₀ : ℝ) : R x₀ = 0 := by
  by_contra hx0
  have hne : 0 < |R x₀| := abs_pos.mpr hx0
  obtain ⟨δ, hδ, hmem⟩ := Metric.continuous_iff.mp hR x₀ (|R x₀| / 2) (half_pos hne)
  let ε : ℝ := min δ (|R x₀| / 2)
  let s : ℝ := if 0 < R x₀ then 1 else -1
  have hε : 0 < ε := lt_min hδ (half_pos hne)
  have hR_lb : ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), ε < s * R x := fun x hx ↦ by
    have hRx := abs_lt.mp (by simpa [Real.dist_eq] using hmem x (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1, min_le_left δ (|R x₀| / 2)],
        by linarith [hx.2, min_le_left δ (|R x₀| / 2)]⟩))
    have hm2 : ε ≤ |R x₀| / 2 := min_le_right δ (|R x₀| / 2)
    dsimp [s]; split_ifs with hp
    · rw [abs_of_pos hp] at hm2 hRx; linarith [hRx.1]
    · have hn : R x₀ < 0 := lt_of_le_of_ne (le_of_not_gt hp) hx0
      rw [abs_of_neg hn] at hm2 hRx; linarith [hRx.2]
  let φ : ℝ → ℝ := fun x ↦ max 0 (1 - |x - x₀| / ε)
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  have hφ_nn : ∀ x, 0 ≤ φ x := fun _ ↦ le_max_left 0 _
  have hφ_zero : ∀ x, ε ≤ |x - x₀| → φ x = 0 := fun x hge ↦
    max_eq_left (by have : 1 ≤ |x - x₀| / ε := (one_le_div hε).mpr hge; linarith)
  have hφ_supp : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := x₀ - ε) (b := x₀ + ε)) fun x hx ↦ by
      by_contra hnot; rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      exact hx (hφ_zero x (by rcases hnot with h | h <;> [rw [abs_of_neg (by linarith)];
        rw [abs_of_pos (by linarith)]] <;> linarith))
  have h_pos : 0 < ∫ x : ℝ, s * R x * φ x := by
    have hcont_prod : Continuous (fun x ↦ s * R x * φ x) := (hR.const_mul s).mul hφ_cont
    have h0_val : 0 < s * R x₀ * φ x₀ := by
      have h0 := hR_lb x₀ ⟨by linarith, by linarith⟩
      have hφ0 : φ x₀ = 1 := by simp [φ]
      rw [hφ0, mul_one]; exact hε.trans h0
    refine hcont_prod.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hφ_supp.mul_left (fun x ↦ ?_) h0_val.ne'
    change (0 : ℝ) ≤ s * R x * φ x
    by_cases hx : x ∈ Ioo (x₀ - ε) (x₀ + ε)
    · exact mul_nonneg (hε.le.trans (hR_lb x hx).le) (hφ_nn x)
    · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
      rw [hφ_zero x (by rcases hx with h | h <;> [rw [abs_of_nonpos (by linarith)];
        rw [abs_of_nonneg (by linarith)]] <;> linarith), mul_zero]
  have hzero : ∫ x : ℝ, s * R x * φ x = 0 := by
    rw [show (fun x ↦ s * R x * φ x) = fun x ↦ s * (R x * φ x) from funext fun x ↦ by ring,
      integral_const_mul, hInt φ hφ_cont hφ_supp hφ_nn, mul_zero]
  linarith

private lemma integral_mul_takahashiOpA_bdd (n m : ℕ) {C : ℝ} {f g : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable f volume) (hf_b : ∀ x : ℝ, ‖f x‖ ≤ C) (hg : Integrable g) :
    ∫ μ : ℝ, f μ * takahashiOpA m n g μ = ∫ μ : ℝ, takahashiOpA n m f μ * g μ := by
  let K := takahashiOpAKernel m n
  let F : ℝ → ℝ → ℝ := fun lam μ ↦ g lam * K (μ - lam) * f μ
  have hF_m : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
    (hg.aestronglyMeasurable.comp_fst.mul ((continuous_takahashiOpAKernel m n).comp
      (continuous_snd.sub continuous_fst)).aestronglyMeasurable).mul hf_m.comp_snd
  have hslice lam : Integrable (fun μ : ℝ ↦ F lam μ) volume :=
    (((((integrable_takahashiOpAKernel m n).comp_sub_right lam).bdd_mul hf_m
      (.of_forall hf_b)).congr (.of_forall fun _ ↦ mul_comm _ _)).const_mul (g lam)).congr
      (.of_forall fun _ ↦ by dsimp [F]; ring)
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff hF_m]
    refine ⟨.of_forall hslice, (hg.norm.const_mul (|C| * ∫ y : ℝ, ‖K y‖)).mono'
      hF_m.norm.integral_prod_right' (.of_forall fun lam ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (integral_mono (hslice lam).norm ((((integrable_takahashiOpAKernel m n).comp_sub_right
      lam).norm.const_mul ‖g lam‖).mul_const |C|) fun μ ↦ by
        simp only [F, norm_mul]
        exact mul_le_mul_of_nonneg_left ((hf_b μ).trans (le_abs_self C)) (by positivity)).trans_eq
      (by rw [integral_mul_const, integral_const_mul,
        integral_sub_right_eq_self (fun y : ℝ ↦ ‖K y‖) lam]; ring)
  let D : ℝ → ℝ := fun μ ↦ if 1 ≤ m ∧ m = n then f μ * g μ else 0
  have hD_int : Integrable D := by
    by_cases h1 : 1 ≤ m ∧ m = n
    · rcases h1 with ⟨hm1, rfl⟩
      exact (hg.bdd_mul hf_m (.of_forall hf_b)).congr (.of_forall fun _ ↦ by simp [D, hm1])
    · exact (integrable_zero ℝ ℝ volume).congr (.of_forall fun _ ↦ by simp [D, h1])
  have hKL_eq : (fun μ ↦ f μ * takahashiOpA m n g μ) = fun μ ↦ D μ + ∫ lam : ℝ, F lam μ :=
    funext fun μ ↦ by
      rw [takahashiOpA_eq_add_integral m n hg μ, mul_add]
      congr 1; · dsimp [D]; split_ifs <;> ring
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp [F, K]; ring)
  have hKR_eq : (fun lam ↦ takahashiOpA n m f lam * g lam) = fun lam ↦ D lam + ∫ μ : ℝ, F lam μ :=
    funext fun lam ↦ by
      rw [takahashiOpA_eq_add_integral_bdd n m hf_m hf_b lam, add_mul]
      congr 1
      · dsimp [D]; by_cases h1 : 1 ≤ m ∧ m = n
        · rcases h1 with ⟨hm1, rfl⟩; simp [hm1]
        · have h2 : ¬(1 ≤ n ∧ n = m) := fun h ↦ h1 ⟨h.1.trans_eq h.2, h.2.symm⟩
          simp only [h1, h2, ↓reduceIte, zero_mul]
      · rw [← integral_mul_const]; refine integral_congr_ae (.of_forall fun μ ↦ ?_); dsimp [F, K]
        rw [takahashiOpAKernel_symm n m, ← neg_sub μ lam, takahashiOpAKernel_neg]; ring
  have h1 : Integrable (fun μ : ℝ ↦ ∫ lam : ℝ, F lam μ) := hF_int.integral_prod_right
  have h2 : Integrable (fun lam : ℝ ↦ ∫ μ : ℝ, F lam μ) := hF_int.integral_prod_left
  rw [hKL_eq, hKR_eq, integral_add hD_int h1, integral_add hD_int h2,
    (MeasureTheory.integral_integral_swap hF_int).symm]

/-- Euler–Lagrange stationarity for the Yang–Yang free energy implies `SatisfiesPreTBA`. -/
theorem satisfiesPreTBA_of_yangYang_stationarity {T : ℝ} (hT : T ≠ 0) {g σ σh : ℕ → ℝ → ℝ}
    (hg_cont : ∀ n, 1 ≤ n → Continuous (g n))
    (hσ_pos : ∀ n, 1 ≤ n → ∀ lam, 0 < σ n lam) (hσh_pos : ∀ n, 1 ≤ n → ∀ lam, 0 < σh n lam)
    (hσ_cont : ∀ n, 1 ≤ n → Continuous (σ n)) (hσh_cont : ∀ n, 1 ≤ n → Continuous (σh n))
    {C : ℕ → ℝ} (hC_sum : Summable (fun m : ℕ ↦ if m = 0 then 0 else C m))
    (hL_bdd : ∀ m, 1 ≤ m → ∀ x : ℝ, ‖Real.log (1 + σ m x / σh m x)‖ ≤ C m)
    (hstat : ∀ (n₀ : ℕ), 1 ≤ n₀ → ∀ (δσ₀ : ℝ → ℝ),
      Continuous δσ₀ → HasCompactSupport δσ₀ → (∀ x, 0 ≤ δσ₀ x) →
      (∫ lam : ℝ, (g n₀ lam - T * Real.log (1 + σh n₀ lam / σ n₀ lam)) * δσ₀ lam) +
        ∑' m : ℕ, (if m = 0 then 0 else
          ∫ lam : ℝ, T * Real.log (1 + σ m lam / σh m lam) *
            takahashiOpA m n₀ δσ₀ lam) = 0) :
    SatisfiesPreTBA T g (fun n lam ↦ σh n lam / σ n lam) := by
  rw [satisfiesPreTBA_iff]; intro n₀ hn₀ lam₀
  let L : ℕ → ℝ → ℝ := fun m x ↦ Real.log (1 + σ m x / σh m x)
  have hL_cont m (hm : 1 ≤ m) : Continuous (L m) := Continuous.log
    (continuous_const.add ((hσ_cont m hm).div (hσh_cont m hm) fun x ↦ (hσh_pos m hm x).ne'))
    fun x ↦ (add_pos one_pos (div_pos (hσ_pos m hm x) (hσh_pos m hm x))).ne'
  have hterm_bd m x : ‖if m = 0 then 0 else takahashiOpA n₀ m (L m) x‖ ≤
      (2 * (n₀ : ℝ)) * (if m = 0 then 0 else C m) := by
    by_cases hm : m = 0; · simp [hm]
    have hCm : 0 ≤ C m := (norm_nonneg (L m 0)).trans (hL_bdd m (by omega) 0)
    have hmin : (min n₀ m : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast Nat.min_le_left n₀ m
    simp only [hm, ↓reduceIte]
    nlinarith [takahashiOpA_norm_le_bdd n₀ m hCm (hL_cont m (by omega)).aestronglyMeasurable
      (hL_bdd m (by omega)) x]
  have hs_all x := (hC_sum.mul_left (2 * (n₀ : ℝ))).of_norm_bounded (hterm_bd · x)
  have hseries_cont : Continuous (fun x : ℝ ↦
      ∑' m : ℕ, if m = 0 then 0 else takahashiOpA n₀ m (L m) x) :=
    continuous_tsum (fun m ↦ by
      by_cases hm : m = 0; · simp only [hm, ↓reduceIte]; exact continuous_const
      simp only [hm, ↓reduceIte]
      exact continuous_takahashiOpA_bdd n₀ m (hL_cont m (by omega)) (hL_bdd m (by omega)))
      (hC_sum.mul_left (2 * (n₀ : ℝ))) hterm_bd
  have h1_cont : Continuous (fun x : ℝ ↦ g n₀ x - T * Real.log (1 + σh n₀ x / σ n₀ x)) :=
    (hg_cont n₀ hn₀).sub (continuous_const.mul (Continuous.log
      (continuous_const.add ((hσh_cont n₀ hn₀).div (hσ_cont n₀ hn₀) fun x ↦ (hσ_pos n₀ hn₀ x).ne'))
      fun x ↦ (add_pos one_pos (div_pos (hσh_pos n₀ hn₀ x) (hσ_pos n₀ hn₀ x))).ne'))
  let R : ℝ → ℝ := fun x ↦ (g n₀ x - T * Real.log (1 + σh n₀ x / σ n₀ x)) +
    T * ∑' m : ℕ, if m = 0 then 0 else takahashiOpA n₀ m (L m) x
  have hR_zero := eq_zero_of_continuous_integral_mul_eq_zero
    (h1_cont.add (continuous_const.mul hseries_cont) : Continuous R)
    (fun φ hφ_cont hφ_supp hφ_nn ↦ by
    have hφ_int : Integrable φ := hφ_cont.integrable_of_hasCompactSupport hφ_supp
    have hF_int m : Integrable (fun lam : ℝ ↦
        if m = 0 then 0 else T * takahashiOpA n₀ m (L m) lam * φ lam) := by
      by_cases hm : m = 0; · simp [hm]
      simp only [hm, ↓reduceIte]
      exact ((continuous_const.mul (continuous_takahashiOpA_bdd n₀ m (hL_cont m (by omega))
        (hL_bdd m (by omega)))).mul hφ_cont).integrable_of_hasCompactSupport hφ_supp.mul_left
    have hF_norm_sum : Summable (fun m : ℕ ↦ ∫ lam : ℝ,
        ‖if m = 0 then 0 else T * takahashiOpA n₀ m (L m) lam * φ lam‖) :=
      (hC_sum.mul_left (|T| * (2 * (n₀ : ℝ)) * ∫ lam, ‖φ lam‖)).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ by
        by_cases hm : m = 0; · simp [hm]
        simp only [hm, ↓reduceIte]
        exact (integral_mono (by simpa [hm] using (hF_int m).norm)
          (hφ_int.norm.const_mul (|T| * (2 * (n₀ : ℝ) * C m))) fun lam ↦ by
            rw [norm_mul, norm_mul, Real.norm_eq_abs T]
            have hk : ‖takahashiOpA n₀ m (L m) lam‖ ≤ 2 * (n₀ : ℝ) * C m := by
              simpa [hm] using hterm_bd m lam
            exact (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hk (abs_nonneg T)) (norm_nonneg (φ lam))).trans_eq
              (by ring)).trans_eq
          (by rw [integral_const_mul]; ring)
    have htsum_eq : (∑' m : ℕ, if m = 0 then 0 else
          ∫ lam : ℝ, T * L m lam * takahashiOpA m n₀ φ lam) =
        ∫ lam : ℝ, T * (∑' m : ℕ, if m = 0 then 0 else takahashiOpA n₀ m (L m) lam) * φ lam := by
      rw [tsum_congr fun m ↦ (by
          by_cases hm : m = 0; · simp [hm]
          simp only [hm, ↓reduceIte]
          rw [show (fun lam ↦ T * L m lam * takahashiOpA m n₀ φ lam) =
              fun lam ↦ T * (L m lam * takahashiOpA m n₀ φ lam) from funext fun _ ↦ by ring,
            integral_const_mul, integral_mul_takahashiOpA_bdd n₀ m
              (hL_cont m (by omega)).aestronglyMeasurable (hL_bdd m (by omega)) hφ_int,
            ← integral_const_mul]
          exact integral_congr_ae (.of_forall fun _ ↦ by ring) :
          (if m = 0 then 0 else ∫ lam, T * L m lam * takahashiOpA m n₀ φ lam) =
            ∫ lam, if m = 0 then 0 else T * takahashiOpA n₀ m (L m) lam * φ lam),
        MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
      refine integral_congr_ae (.of_forall fun lam ↦ ?_); dsimp only
      rw [show (fun m : ℕ ↦ if m = 0 then 0 else T * takahashiOpA n₀ m (L m) lam * φ lam) =
          fun m ↦ (T * φ lam) * (if m = 0 then 0 else takahashiOpA n₀ m (L m) lam) from
          funext fun m ↦ by split_ifs <;> ring, (hs_all lam).tsum_mul_left]; ring
    have hi1 : Integrable (fun lam ↦ (g n₀ lam - T * Real.log (1 + σh n₀ lam / σ n₀ lam)) *
        φ lam) := (h1_cont.mul hφ_cont).integrable_of_hasCompactSupport hφ_supp.mul_left
    have hi2 : Integrable (fun lam ↦ (T * ∑' m, if m = 0 then 0 else takahashiOpA n₀ m (L m) lam) *
        φ lam) := ((continuous_const.mul hseries_cont).mul hφ_cont).integrable_of_hasCompactSupport
          hφ_supp.mul_left
    change ∫ lam : ℝ, R lam * φ lam = 0
    rw [show ∫ lam : ℝ, R lam * φ lam =
        (∫ lam : ℝ, (g n₀ lam - T * Real.log (1 + σh n₀ lam / σ n₀ lam)) * φ lam) +
          ∫ lam : ℝ, (T * ∑' m : ℕ, if m = 0 then 0 else takahashiOpA n₀ m (L m) lam) * φ lam from
      by
        rw [← integral_add hi1 hi2]
        exact integral_congr_ae (.of_forall fun _ ↦ by dsimp [R]; ring),
      ← htsum_eq, hstat n₀ hn₀ φ hφ_cont hφ_supp hφ_nn]) lam₀
  have hdiv := congrArg (· / T) (by dsimp [R] at hR_zero; linarith :
    T * Real.log (1 + σh n₀ lam₀ / σ n₀ lam₀) =
      g n₀ lam₀ + T * ∑' m : ℕ, if m = 0 then 0 else takahashiOpA n₀ m (L m) lam₀)
  rw [mul_div_cancel_left₀ _ hT, add_div, mul_div_cancel_left₀ _ hT] at hdiv
  refine hdiv.trans (congrArg (g n₀ lam₀ / T + ·) (tsum_congr fun m ↦ ?_))
  by_cases hm : m = 0; · simp [hm]
  simp only [hm, ↓reduceIte]; congr 1; ext x; simp [L, inv_div]

/-! ### 2. Pre-TBA to TBA Equivalence, Driving Term Reduction, and Dual TBA -/

/-- The Takahashi kernel operator maps constants to half their value: `G(c) = c / 2`. -/
theorem takahashiOp_const (c lam : ℝ) : takahashiOp (fun _ ↦ c) lam = c / 2 := by
  rw [takahashiOp_def, integral_mul_const, integral_sub_left_eq_self takahashiKernel volume lam,
    integral_takahashiKernel]
  ring

/-- Cancellation of the Zeeman magnetic-field term under `1 - G(·_{n-1} + ·_{n+1})`. -/
theorem takahashiOp_zeeman_cancel {n : ℕ} (hn : 1 ≤ n) (H lam : ℝ) :
    2 * (n : ℝ) * H -
      (takahashiOp (fun _ ↦ 2 * ((n - 1 : ℕ) : ℝ) * H) lam +
        takahashiOp (fun _ ↦ 2 * ((n + 1 : ℕ) : ℝ) * H) lam) = 0 := by
  rw [takahashiOp_const, takahashiOp_const, Nat.cast_sub hn, Nat.cast_one, Nat.cast_add,
    Nat.cast_one]
  ring

private lemma hasDerivAt_takahashiOp {f f' : ℝ → ℝ} {M M' : ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hf_bdd : ∀ x : ℝ, |f x| ≤ M)
    (hf'_cont : Continuous f') (hf'_bdd : ∀ x : ℝ, |f' x| ≤ M') (x : ℝ) :
    HasDerivAt (takahashiOp f) (takahashiOp f' x) x := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt
  let F : ℝ → ℝ → ℝ := fun s u ↦ takahashiKernel u * f (s - u)
  have hF_eq : takahashiOp f = fun s ↦ ∫ u : ℝ, F s u := funext fun s ↦ by
    rw [takahashiOp_def]
    simpa [F] using integral_sub_left_eq_self (fun u ↦ takahashiKernel u * f (s - u)) volume s
  have hF'_eq : takahashiOp f' x = ∫ u : ℝ, takahashiKernel u * f' (x - u) := by
    rw [takahashiOp_def]
    simpa using integral_sub_left_eq_self (fun u ↦ takahashiKernel u * f' (x - u)) volume x
  have hF_int : Integrable (fun u : ℝ ↦ F x u) :=
    (integrable_takahashiKernel.bdd_mul (c := M)
      (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (.of_forall fun u ↦ by simpa [Real.norm_eq_abs] using hf_bdd (x - u))).congr
      (.of_forall fun u ↦ by dsimp only; exact mul_comm _ _)
  have hF'_meas : AEStronglyMeasurable (fun u : ℝ ↦ takahashiKernel u * f' (x - u)) volume :=
    (continuous_takahashiKernel.mul
      (hf'_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hbound : ∀ᵐ u : ℝ ∂volume, ∀ s ∈ (Set.univ : Set ℝ),
      ‖takahashiKernel u * f' (s - u)‖ ≤ M' * takahashiKernel u :=
    .of_forall fun u s _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (takahashiKernel_pos u), mul_comm M']
      exact mul_le_mul_of_nonneg_left (hf'_bdd (s - u)) (takahashiKernel_pos u).le
  have hF_meas : ∀ᶠ s : ℝ in 𝓝 x, AEStronglyMeasurable (fun u : ℝ ↦ F s u) volume :=
    .of_forall fun s ↦ (continuous_takahashiKernel.mul
      (hf_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hdiff : ∀ᵐ u : ℝ ∂volume, ∀ s ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun t : ℝ ↦ F t u) (takahashiKernel u * f' (s - u)) s :=
    .of_forall fun u s _ ↦ (((hf (s - u)).comp s ((hasDerivAt_id s).sub_const u)).const_mul
      (takahashiKernel u)).congr_deriv (by simp)
  obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_univ.mem_nhds (Set.mem_univ x)) hF_meas hF_int hF'_meas hbound
    (integrable_takahashiKernel.const_mul M') hdiff
  rw [hF_eq, hF'_eq]; exact hd

theorem phaseShift_abs_le (α x : ℝ) : |phaseShift α x| ≤ Real.pi := by
  by_cases hα : α = 0
  · subst hα; simp [phaseShift_def, Real.pi_pos.le]
  · rw [phaseShift_apply_ne hα, abs_mul, abs_neg, abs_two]
    linarith [(abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,
      (Real.arctan_lt_pi_div_two _).le⟩ : |Real.arctan (2 * x / α)| ≤ Real.pi / 2)]

private lemma phaseShift_odd (α x : ℝ) : phaseShift α (-x) = -phaseShift α x := by
  by_cases hα : α = 0
  · subst hα; simp [phaseShift_def]
  · simp [phaseShift_apply_ne hα, mul_neg, neg_div, Real.arctan_neg]

private lemma takahashiOp_phaseShift_zero (α : ℝ) : takahashiOp (phaseShift α) 0 = 0 := by
  let h : ℝ → ℝ := fun μ ↦ takahashiKernel (0 - μ) * phaseShift α μ
  have hint : ∫ μ : ℝ, h μ = ∫ μ : ℝ, h (-μ) := (integral_neg_eq_self h volume).symm
  rw [show ∫ μ : ℝ, h (-μ) = -∫ μ : ℝ, h μ by
    simp_rw [show ∀ μ, h (-μ) = -h μ from fun μ ↦ by
      dsimp [h]; rw [zero_sub, zero_sub, neg_neg, takahashiKernel_neg, phaseShift_odd]; ring,
      integral_neg]] at hint
  rw [takahashiOp_def]; change ∫ μ : ℝ, h μ = 0; linarith

private lemma hasDerivAt_takahashiOp_phaseShift {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    HasDerivAt (takahashiOp (phaseShift α))
      (-(2 * Real.pi) * takahashiOp (cauchyKernel α) x) x := by
  simpa only [takahashiOp_const_mul] using hasDerivAt_takahashiOp (M' := 4 / |α|)
    (hasDerivAt_phaseShift hα) (phaseShift_abs_le α)
    (continuous_const.mul (continuous_cauchyKernel α))
    (fun y ↦ by
      rw [abs_mul, abs_neg, abs_of_pos (mul_pos two_pos Real.pi_pos)]
      exact (mul_le_mul_of_nonneg_left (cauchyKernel_abs_le hα y) (by positivity)).trans_eq
        (by field_simp [Real.pi_ne_zero]; ring)) x

/-- Takahashi tridiagonal recursion for `phaseShift` (`2 ≤ n`):
`G Θ_{n-1} + G Θ_{n+1} = Θ_n`. -/
theorem takahashiOp_phaseShift_rec {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    takahashiOp (phaseShift (n - 1 : ℕ)) x + takahashiOp (phaseShift (n + 1 : ℕ)) x =
      phaseShift n x := by
  let F : ℝ → ℝ := fun t ↦
    takahashiOp (phaseShift (n - 1 : ℕ)) t + takahashiOp (phaseShift (n + 1 : ℕ)) t -
      phaseShift n t
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ t : ℝ, HasDerivAt F 0 t := fun t ↦ by
    refine (((hasDerivAt_takahashiOp_phaseShift (Nat.cast_ne_zero.mpr (by omega)) t).add
      (hasDerivAt_takahashiOp_phaseShift (by positivity) t)).sub
      (hasDerivAt_phaseShift hn0 t)).congr_deriv ?_
    linear_combination -(2 * Real.pi) * takahashiOp_cauchyKernel_pair hn t
  have hconst := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ (hderiv t).deriv) (Set.mem_univ x) (Set.mem_univ 0)
  have hF0 : F 0 = 0 := by
    dsimp [F]; rw [takahashiOp_phaseShift_zero, takahashiOp_phaseShift_zero,
      phaseShift_apply_ne hn0]; simp
  dsimp [F] at hconst; linarith

private lemma pi_div_two_sub_two_arctan_exp (x : ℝ) :
    Real.pi / 2 - 2 * Real.arctan (Real.exp (Real.pi * x)) =
      2 * Real.arctan (Real.exp (-(Real.pi * x))) - Real.pi / 2 := by
  have h := Real.arctan_inv_of_pos (Real.exp_pos (Real.pi * x))
  rw [← Real.exp_neg] at h; linarith

/-- Exact action of `G` on `phaseShift 2`:
`Θ_1(x) - (G Θ_2)(x) = π / 2 - 2 arctan (exp (π x))`. -/
theorem takahashiOp_phaseShift_two (x : ℝ) :
    phaseShift 1 x - takahashiOp (phaseShift 2) x =
      Real.pi / 2 - 2 * Real.arctan (Real.exp (Real.pi * x)) := by
  let F : ℝ → ℝ := fun t ↦
    phaseShift 1 t - takahashiOp (phaseShift 2) t -
      (Real.pi / 2 - 2 * Real.arctan (Real.exp (Real.pi * t)))
  have hderiv : ∀ t : ℝ, HasDerivAt F 0 t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (Real.pi * s))
        (Real.exp (Real.pi * t) * Real.pi) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul Real.pi).exp
    have hrhs : HasDerivAt (fun s : ℝ ↦ Real.pi / 2 - 2 * Real.arctan (Real.exp (Real.pi * s)))
        (-(2 * Real.pi) * takahashiKernel t) t := by
      convert (hasDerivAt_const t (Real.pi / 2)).sub ((hexp.arctan).const_mul 2) using 1
      rw [takahashiKernel_def, Real.cosh_eq, Real.exp_neg]
      field_simp [Real.pi_ne_zero, (Real.exp_pos (Real.pi * t)).ne']; ring
    refine (((hasDerivAt_phaseShift one_ne_zero t).sub
      (hasDerivAt_takahashiOp_phaseShift two_ne_zero t)).sub hrhs).congr_deriv ?_
    linear_combination (2 * Real.pi) * takahashiOp_cauchyKernel_one t
  have hconst := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ (hderiv t).deriv) (Set.mem_univ x) (Set.mem_univ 0)
  have hF0 : F 0 = 0 := by
    dsimp [F]; rw [phaseShift_apply_ne one_ne_zero, takahashiOp_phaseShift_zero]
    simp [Real.arctan_one]; ring
  dsimp [F] at hconst hF0; linarith

/-- Equivalent `exp (-π x)` form of `takahashiOp_phaseShift_two`. -/
theorem takahashiOp_phaseShift_two_neg (x : ℝ) :
    phaseShift 1 x - takahashiOp (phaseShift 2) x =
      2 * Real.arctan (Real.exp (-Real.pi * x)) - Real.pi / 2 := by
  rw [takahashiOp_phaseShift_two, neg_mul, pi_div_two_sub_two_arctan_exp]

/-- Pre-TBA cutoff driving term
`D * (Θ_n(b - λ) + Θ_n(λ + b) + c)` (generalizing Eq. (S.34) with constant offset `c`). -/
def drivingTerm (n : ℕ) (D b c lam : ℝ) : ℝ :=
  D * (phaseShift n (b - lam) + phaseShift n (lam + b) + c)

theorem drivingTerm_def (n : ℕ) (D b c lam : ℝ) :
    drivingTerm n D b c lam = D * (phaseShift n (b - lam) + phaseShift n (lam + b) + c) := by
  rfl

private lemma takahashiOp_comp_sub_left (α b lam : ℝ) :
    takahashiOp (fun y : ℝ ↦ phaseShift α (b - y)) lam = -takahashiOp (phaseShift α) (lam - b) := by
  rw [takahashiOp_def, ← integral_add_right_eq_self
    (fun μ : ℝ ↦ takahashiKernel (lam - μ) * phaseShift α (b - μ)) b]
  simp only [show ∀ μ : ℝ, lam - (μ + b) = (lam - b) - μ from fun μ ↦ by ring,
    show ∀ μ : ℝ, b - (μ + b) = -μ from fun μ ↦ by ring, phaseShift_odd, mul_neg, integral_neg,
    takahashiOp_def]

private lemma takahashiOp_comp_add_right (f : ℝ → ℝ) (b lam : ℝ) :
    takahashiOp (fun y : ℝ ↦ f (y + b)) lam = takahashiOp f (lam + b) := by
  rw [takahashiOp_def, ← integral_sub_right_eq_self
    (fun μ : ℝ ↦ takahashiKernel (lam - μ) * f (μ + b)) b]
  simp only [show ∀ μ : ℝ, lam - (μ - b) = (lam + b) - μ from fun μ ↦ by ring,
    sub_add_cancel, takahashiOp_def]

private lemma continuous_phaseShift (α : ℝ) : Continuous (phaseShift α) := by
  by_cases hα : α = 0
  · subst hα; rw [show phaseShift 0 = fun _ ↦ 0 from funext fun x ↦ by simp [phaseShift_def]]
    exact continuous_const
  · rw [show phaseShift α = fun x ↦ -2 * Real.arctan (2 * x / α) from
      funext (phaseShift_apply_ne hα)]
    fun_prop

private lemma takahashiOp_drivingTerm (k : ℕ) (D b c lam : ℝ) :
    takahashiOp (drivingTerm k D b c) lam =
      D * (-takahashiOp (phaseShift k) (lam - b) +
        takahashiOp (phaseShift k) (lam + b) + c / 2) := by
  have h1 : Integrable (fun y : ℝ ↦ takahashiKernel (lam - y) * phaseShift k (b - y)) :=
    integrable_takahashiKernel_mul_bdd
      ((continuous_phaseShift k).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (fun x ↦ by simpa [Real.norm_eq_abs] using phaseShift_abs_le k (b - x)) lam
  have h2 : Integrable (fun y : ℝ ↦ takahashiKernel (lam - y) * phaseShift k (y + b)) :=
    integrable_takahashiKernel_mul_bdd
      ((continuous_phaseShift k).comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (fun x ↦ by simpa [Real.norm_eq_abs] using phaseShift_abs_le k (x + b)) lam
  have h3 : Integrable (fun y : ℝ ↦ takahashiKernel (lam - y) * c) :=
    (integrable_takahashiKernel.comp_sub_left lam).mul_const c
  have h12 : Integrable (fun y : ℝ ↦
      takahashiKernel (lam - y) * (phaseShift k (b - y) + phaseShift k (y + b))) :=
    (h1.add h2).congr (.of_forall fun y ↦ by simp only [Pi.add_apply, ← mul_add])
  rw [show drivingTerm k D b c = fun y ↦
      D * ((phaseShift k (b - y) + phaseShift k (y + b)) + c) from funext fun y ↦ by
    rw [drivingTerm_def], takahashiOp_const_mul,
    show takahashiOp (fun y ↦ (phaseShift k (b - y) + phaseShift k (y + b)) + c) lam =
      ∫ y : ℝ, takahashiKernel (lam - y) * (phaseShift k (b - y) + phaseShift k (y + b)) +
        takahashiKernel (lam - y) * c from by
      rw [takahashiOp_def]; exact integral_congr_ae (.of_forall fun y ↦ by ring),
    integral_add h12 h3,
    show (∫ y : ℝ, takahashiKernel (lam - y) * (phaseShift k (b - y) + phaseShift k (y + b))) =
      takahashiOp (fun y ↦ phaseShift k (b - y)) lam +
        takahashiOp (fun y ↦ phaseShift k (y + b)) lam from by
      simp_rw [mul_add, takahashiOp_def]; exact integral_add h1 h2,
    show (∫ y : ℝ, takahashiKernel (lam - y) * c) = c / 2 from by
      simpa [takahashiOp_def] using takahashiOp_const c lam,
    takahashiOp_comp_sub_left, takahashiOp_comp_add_right]

/-- Exact tridiagonal cancellation of the driving term for `2 ≤ n` (`main.tex:701--705`). -/
theorem drivingTerm_tridiag_cancel {n : ℕ} (hn : 2 ≤ n) (D b c lam : ℝ) :
    drivingTerm n D b c lam -
      (takahashiOp (drivingTerm (n - 1) D b c) lam +
        takahashiOp (drivingTerm (n + 1) D b c) lam) = 0 := by
  rw [drivingTerm_def, takahashiOp_drivingTerm, takahashiOp_drivingTerm]
  have hb : phaseShift n (b - lam) = -phaseShift n (lam - b) := by
    rw [← neg_sub lam b, phaseShift_odd]
  rw [hb, ← takahashiOp_phaseShift_rec hn (lam - b),
    ← takahashiOp_phaseShift_rec hn (lam + b)]
  ring

/-- Exact `n = 1` TBA driving remainder for general constant offset `c`.
At `c = 2 * Real.pi`, the constant `(c / 2 - Real.pi)` vanishes identically. -/
theorem drivingTerm_one_sub_takahashiOp_two (D b c lam : ℝ) :
    drivingTerm 1 D b c lam - takahashiOp (drivingTerm 2 D b c) lam =
      D * ((c / 2 - Real.pi) +
        2 * (Real.arctan (Real.exp (Real.pi * (lam - b))) +
          Real.arctan (Real.exp (-Real.pi * (lam + b))))) := by
  rw [drivingTerm_def, takahashiOp_drivingTerm]
  have hb : phaseShift 1 (b - lam) = -phaseShift 1 (lam - b) := by
    rw [← neg_sub lam b, phaseShift_odd]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  rw [hb]
  linear_combination -D * takahashiOp_phaseShift_two (lam - b) +
    D * takahashiOp_phaseShift_two_neg (lam + b)

/-- Specialization of `drivingTerm_one_sub_takahashiOp_two` at `c = 2 * Real.pi`. -/
theorem drivingTerm_one_sub_takahashiOp_two_at_two_pi (D b lam : ℝ) :
    drivingTerm 1 D b (2 * Real.pi) lam - takahashiOp (drivingTerm 2 D b (2 * Real.pi)) lam =
      2 * D * (Real.arctan (Real.exp (Real.pi * (lam - b))) +
        Real.arctan (Real.exp (-Real.pi * (lam + b)))) := by
  rw [drivingTerm_one_sub_takahashiOp_two]; ring

/-- Double-scaling limit of the `n = 1` TBA driving term: as `b → ∞` with
`4 * D b * exp (-π * b) → m`, the effective driving term converges to `-m * cosh (π * lam)`. -/
theorem tendsto_neg_drivingTerm_one_sub_takahashiOp_two {m : ℝ} {D : ℝ → ℝ}
    (hD : Tendsto (fun b : ℝ ↦ 4 * D b * Real.exp (-(Real.pi * b))) atTop (𝓝 m)) (lam : ℝ) :
    Tendsto
      (fun b : ℝ ↦ -(drivingTerm 1 (D b) b (2 * Real.pi) lam -
        takahashiOp (drivingTerm 2 (D b) b (2 * Real.pi)) lam))
      atTop (𝓝 (-m * Real.cosh (Real.pi * lam))) := by
  have hatan : Tendsto (fun u : ℝ ↦ Real.arctan u / u) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using (Real.hasDerivAt_arctan 0).tendsto_slope_zero
  have hexp0 : Tendsto (fun b : ℝ ↦ Real.exp (-(Real.pi * b))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop Real.pi_pos))
  have hp1 : ∀ b : ℝ, Real.exp (Real.pi * (lam - b)) =
      Real.exp (Real.pi * lam) * Real.exp (-(Real.pi * b)) := fun b ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have hp2 : ∀ b : ℝ, Real.exp (-Real.pi * (lam + b)) =
      Real.exp (-(Real.pi * lam)) * Real.exp (-(Real.pi * b)) := fun b ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have h1lim : Tendsto (fun b : ℝ ↦ Real.exp (Real.pi * (lam - b))) atTop (𝓝 0) := by
    simpa [mul_zero] using (hexp0.const_mul (Real.exp (Real.pi * lam))).congr
      fun b ↦ (hp1 b).symm
  have h2lim : Tendsto (fun b : ℝ ↦ Real.exp (-Real.pi * (lam + b))) atTop (𝓝 0) := by
    simpa [mul_zero] using (hexp0.const_mul (Real.exp (-(Real.pi * lam)))).congr
      fun b ↦ (hp2 b).symm
  have hr1 := hatan.comp (tendsto_nhdsWithin_iff.mpr
    ⟨h1lim, .of_forall fun b ↦ (Real.exp_pos _).ne'⟩)
  have hr2 := hatan.comp (tendsto_nhdsWithin_iff.mpr
    ⟨h2lim, .of_forall fun b ↦ (Real.exp_pos _).ne'⟩)
  have hlim : Tendsto (fun b : ℝ ↦
      -((4 * D b * Real.exp (-(Real.pi * b))) / 2 *
        (Real.exp (Real.pi * lam) *
          (Real.arctan (Real.exp (Real.pi * (lam - b))) / Real.exp (Real.pi * (lam - b))) +
         Real.exp (-(Real.pi * lam)) *
          (Real.arctan (Real.exp (-Real.pi * (lam + b))) / Real.exp (-Real.pi * (lam + b))))))
      atTop (𝓝 (-(m / 2 * (Real.exp (Real.pi * lam) * 1 + Real.exp (-(Real.pi * lam)) * 1)))) :=
    (((hD.div_const 2).mul ((hr1.const_mul _).add (hr2.const_mul _))).neg)
  rw [show -(m / 2 * (Real.exp (Real.pi * lam) * 1 + Real.exp (-(Real.pi * lam)) * 1)) =
      -m * Real.cosh (Real.pi * lam) by rw [Real.cosh_eq]; ring] at hlim
  refine hlim.congr fun b ↦ ?_
  rw [drivingTerm_one_sub_takahashiOp_two_at_two_pi]
  field_simp [(Real.exp_pos _).ne', (Real.exp_pos _).ne']
  rw [hp1 b, show -(Real.pi * (lam + b)) = -Real.pi * (lam + b) by ring, hp2 b]; ring

theorem takahashiOp_norm_le_half {f : ℝ → ℝ} {M : ℝ} (hf_m : AEStronglyMeasurable f volume)
    (hf_b : ∀ x : ℝ, ‖f x‖ ≤ M) (lam : ℝ) : ‖takahashiOp f lam‖ ≤ M / 2 := by
  rw [takahashiOp_def]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono
    (integrable_takahashiKernel_mul_bdd hf_m hf_b lam).norm
    ((integrable_takahashiKernel.comp_sub_left lam).const_mul M) fun x ↦ by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (takahashiKernel_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hf_b x) (takahashiKernel_pos _).le).trans_eq (by
    rw [integral_const_mul, integral_sub_left_eq_self takahashiKernel volume lam,
      integral_takahashiKernel]; ring))

theorem takahashiOpA_term_norm_le_bdd (k : ℕ) {R : ℕ → ℝ → ℝ} {C : ℕ → ℝ}
    (hR_meas : ∀ m, 1 ≤ m → AEStronglyMeasurable (R m) volume)
    (hR_bdd : ∀ m, 1 ≤ m → ∀ x : ℝ, ‖R m x‖ ≤ C m) (m : ℕ) (x : ℝ) :
    ‖if m = 0 then 0 else takahashiOpA k m (R m) x‖ ≤
      2 * (min k m : ℝ) * (if m = 0 then 0 else C m) := by
  by_cases hm : m = 0; · simp [hm]
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm; simp only [hm, ↓reduceIte]
  exact takahashiOpA_norm_le_bdd k m ((norm_nonneg (R m 0)).trans (hR_bdd m hm1 0))
    (hR_meas m hm1) (hR_bdd m hm1) x

theorem takahashiOpA_tsum_bdd_props {R : ℕ → ℝ → ℝ} {C : ℕ → ℝ}
    (hR_meas : ∀ m, 1 ≤ m → AEStronglyMeasurable (R m) volume)
    (hC_sum : Summable (fun m : ℕ ↦ if m = 0 then 0 else C m))
    (hR_bdd : ∀ m, 1 ≤ m → ∀ x : ℝ, ‖R m x‖ ≤ C m) :
    (∀ k x, Summable (fun m : ℕ ↦ if m = 0 then 0 else takahashiOpA k m (R m) x)) ∧
    (∀ k, AEStronglyMeasurable
      (fun x : ℝ ↦ ∑' m : ℕ, if m = 0 then 0 else takahashiOpA k m (R m) x) volume) ∧
    (∀ k lam, Integrable (fun x : ℝ ↦ takahashiKernel (lam - x) *
      ∑' m : ℕ, if m = 0 then 0 else takahashiOpA k m (R m) x)) ∧
    (∀ k lam, takahashiOp
      (fun x : ℝ ↦ ∑' m : ℕ, if m = 0 then 0 else takahashiOpA k m (R m) x) lam =
        ∑' m : ℕ, if m = 0 then 0 else takahashiOp (takahashiOpA k m (R m)) lam) ∧
    (∀ n, 1 ≤ n → ∀ lam, (∑' r : ℕ, if r = 0 then 0 else takahashiOpA n r (R r) lam) -
      ((∑' r : ℕ, if r = 0 then 0 else takahashiOp (takahashiOpA (n - 1) r (R r)) lam) +
        ∑' r : ℕ, if r = 0 then 0 else takahashiOp (takahashiOpA (n + 1) r (R r)) lam) =
      R n lam) := by
  have hbd (k m : ℕ) (x : ℝ) : ‖if m = 0 then 0 else takahashiOpA k m (R m) x‖ ≤
      (2 * (k : ℝ)) * (if m = 0 then 0 else C m) :=
    (takahashiOpA_term_norm_le_bdd k hR_meas hR_bdd m x).trans <| by
      by_cases hm : m = 0; · simp [hm]
      have hCm : 0 ≤ C m := (norm_nonneg (R m 0)).trans (hR_bdd m (by omega) 0)
      have hmin : (min k m : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.min_le_left k m
      simp only [hm, ↓reduceIte]; nlinarith
  have hsumm (k : ℕ) (x : ℝ) := (hC_sum.mul_left (2 * (k : ℝ))).of_norm_bounded (hbd k · x)
  have hmeas_t (k m : ℕ) : AEStronglyMeasurable
      (fun x : ℝ ↦ if m = 0 then 0 else takahashiOpA k m (R m) x) volume := by
    by_cases hm : m = 0; · simp only [hm, ↓reduceIte]; exact aestronglyMeasurable_const
    simp only [hm, ↓reduceIte]; exact aestronglyMeasurable_takahashiOpA k m (hR_meas m (by omega))
  have hmeas (k : ℕ) : AEStronglyMeasurable
      (fun x : ℝ ↦ ∑' m : ℕ, if m = 0 then 0 else takahashiOpA k m (R m) x) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N x ↦ ∑ m ∈ Finset.range N, if m = 0 then 0 else takahashiOpA k m (R m) x)
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun m _ ↦ hmeas_t k m)
      (.of_forall fun x ↦ (hsumm k x).hasSum.tendsto_sum_nat)
  refine ⟨hsumm, hmeas, fun k lam ↦ integrable_takahashiKernel_mul_bdd (hmeas k)
      (C := (2 * (k : ℝ)) * ∑' m : ℕ, if m = 0 then 0 else C m) (fun x ↦
        (norm_tsum_le_tsum_norm (hsumm k x).norm).trans
          (((hsumm k x).norm.tsum_le_tsum (hbd k · x) (hC_sum.mul_left _)).trans_eq tsum_mul_left))
      lam, fun k lam ↦ ?_, fun n hn lam ↦ ?_⟩
  · let S : ℕ → ℝ → ℝ := fun m x ↦ if m = 0 then 0 else takahashiOpA k m (R m) x
    have hF_int m := integrable_takahashiKernel_mul_bdd (hmeas_t k m) (hbd k m) lam
    have hF_sum : Summable (fun m : ℕ ↦ ∫ x : ℝ, ‖takahashiKernel (lam - x) * S m x‖) :=
      (hC_sum.mul_left (k : ℝ)).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        fun m ↦ (integral_mono (hF_int m).norm
          ((integrable_takahashiKernel.comp_sub_left lam).const_mul
            ((2 * (k : ℝ)) * (if m = 0 then 0 else C m))) fun x ↦ by
            rw [norm_mul, Real.norm_eq_abs, abs_of_pos (takahashiKernel_pos _), mul_comm]
            exact mul_le_mul_of_nonneg_right (hbd k m x) (takahashiKernel_pos _).le).trans_eq (by
          rw [integral_const_mul, integral_sub_left_eq_self takahashiKernel volume lam,
            integral_takahashiKernel]; ring)
    rw [takahashiOp_def, show (fun x : ℝ ↦ takahashiKernel (lam - x) * ∑' m : ℕ, S m x) =
        fun x ↦ ∑' m : ℕ, takahashiKernel (lam - x) * S m x from funext fun x ↦ by
        rw [← (hsumm k x).tsum_mul_left],
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
    exact tsum_congr fun m ↦ by by_cases hm : m = 0 <;> simp [hm, takahashiOp_def]
  · have hsumm_op (k : ℕ) :
        Summable (fun r : ℕ ↦ if r = 0 then 0 else takahashiOp (takahashiOpA k r (R r)) lam) :=
      (hC_sum.mul_left (k : ℝ)).of_norm_bounded fun r ↦ by
        by_cases hr0 : r = 0; · simp [hr0]
        simp only [hr0, ↓reduceIte]
        exact (takahashiOp_norm_le_half (aestronglyMeasurable_takahashiOpA k r
          (hR_meas r (by omega))) (fun x ↦ by simpa [hr0] using hbd k r x) lam).trans_eq (by ring)
    rw [← ((hsumm_op (n - 1)).tsum_add (hsumm_op (n + 1))),
      ← (hsumm n lam).tsum_sub ((hsumm_op (n - 1)).add (hsumm_op (n + 1))),
      show (fun r : ℕ ↦ (if r = 0 then 0 else takahashiOpA n r (R r) lam) -
          ((if r = 0 then 0 else takahashiOp (takahashiOpA (n - 1) r (R r)) lam) +
            if r = 0 then 0 else takahashiOp (takahashiOpA (n + 1) r (R r)) lam)) =
          fun r ↦ if r = n then R n lam else 0 from funext fun r ↦ by
        by_cases hr0 : r = 0; · subst hr0; simp [show (0 : ℕ) ≠ n by omega]
        have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0; simp only [hr0, ↓reduceIte]
        rw [takahashiOpA_takahashi_inversion_bdd hn hr1 (hR_meas r hr1) (hR_bdd r hr1) lam]
        by_cases hnr : n = r <;> simp [hnr, Ne.symm], tsum_ite_eq]

theorem continuous_drivingTerm (k : ℕ) (D b c : ℝ) : Continuous (drivingTerm k D b c) :=
  (funext (drivingTerm_def k D b c) : drivingTerm k D b c = _) ▸
    continuous_const.mul ((((continuous_phaseShift k).comp (continuous_const.sub continuous_id)).add
      ((continuous_phaseShift k).comp (continuous_id.add continuous_const))).add continuous_const)

theorem integrable_takahashiKernel_mul_drivingTerm (k : ℕ) (D b c lam : ℝ) :
    Integrable (fun x : ℝ ↦ takahashiKernel (lam - x) * drivingTerm k D b c x) :=
  integrable_takahashiKernel_mul_bdd (C := |D| * (2 * Real.pi + |c|))
    (continuous_drivingTerm k D b c).aestronglyMeasurable (fun x ↦ by
      rw [Real.norm_eq_abs, drivingTerm_def, abs_mul]
      exact mul_le_mul_of_nonneg_left (by
        linarith [abs_add_le (phaseShift k (b - x) + phaseShift k (x + b)) c,
          abs_add_le (phaseShift k (b - x)) (phaseShift k (x + b)),
          phaseShift_abs_le k (b - x), phaseShift_abs_le k (x + b)]) (abs_nonneg _)) lam

theorem drivingTerm_family_props {m : ℝ} {D : ℝ → ℝ} (H : ℝ)
    (hD : Tendsto (fun b : ℝ ↦ 4 * D b * Real.exp (-(Real.pi * b))) atTop (𝓝 m)) :
    (∀ (b : ℝ) (k : ℕ) (lam : ℝ), 1 ≤ k → Integrable (fun x : ℝ ↦
      takahashiKernel (lam - x) * (2 * (k : ℝ) * H - drivingTerm k (D b) b (2 * Real.pi) x))) ∧
    (∀ lam : ℝ, Tendsto (fun b : ℝ ↦ (2 * (1 : ℕ) * H - drivingTerm 1 (D b) b (2 * Real.pi) lam) -
      takahashiOp (fun x ↦ 2 * (2 : ℕ) * H - drivingTerm 2 (D b) b (2 * Real.pi) x) lam)
      atTop (𝓝 (-m * Real.cosh (Real.pi * lam)))) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ lam : ℝ, Tendsto (fun b : ℝ ↦
      (2 * (n : ℝ) * H - drivingTerm n (D b) b (2 * Real.pi) lam) -
        (takahashiOp (fun x ↦ 2 * ((n - 1 : ℕ) : ℝ) * H -
          drivingTerm (n - 1) (D b) b (2 * Real.pi) x) lam +
         takahashiOp (fun x ↦ 2 * ((n + 1 : ℕ) : ℝ) * H -
          drivingTerm (n + 1) (D b) b (2 * Real.pi) x) lam)) atTop (𝓝 0)) := by
  have hop_sub (b : ℝ) (k : ℕ) (lam : ℝ) :
      takahashiOp (fun x ↦ 2 * (k : ℝ) * H - drivingTerm k (D b) b (2 * Real.pi) x) lam =
        takahashiOp (fun _ ↦ 2 * (k : ℝ) * H) lam -
          takahashiOp (drivingTerm k (D b) b (2 * Real.pi)) lam := by
    simp_rw [takahashiOp_def, mul_sub]
    exact integral_sub ((integrable_takahashiKernel.comp_sub_left lam).mul_const _)
      (integrable_takahashiKernel_mul_drivingTerm k (D b) b (2 * Real.pi) lam)
  exact ⟨fun b k lam _ ↦ (((integrable_takahashiKernel.comp_sub_left lam).mul_const
      (2 * (k : ℝ) * H)).sub
      (integrable_takahashiKernel_mul_drivingTerm k (D b) b (2 * Real.pi) lam)).congr
      (.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring),
    fun lam ↦ (tendsto_neg_drivingTerm_one_sub_takahashiOp_two hD lam).congr
      fun b ↦ by rw [hop_sub b 2 lam, takahashiOp_const]; norm_num; ring,
    fun n hn lam ↦ tendsto_const_nhds.congr fun b ↦ by
      rw [hop_sub b (n - 1) lam, hop_sub b (n + 1) lam]
      linear_combination -(takahashiOp_zeeman_cancel (n := n) (by omega) H lam) +
        drivingTerm_tridiag_cancel hn (D b) b (2 * Real.pi) lam⟩

/-- Finite-cutoff tridiagonal TBA reduction from the pre-TBA equations (`main.tex:693--705`). -/
theorem tridiagTBA_of_satisfiesPreTBA {T : ℝ} {g η : ℕ → ℝ → ℝ}
    (hη0 : ∀ lam : ℝ, η 0 lam = 0) (hη_pos : ∀ n, 1 ≤ n → ∀ lam : ℝ, 0 < η n lam)
    (hPre : SatisfiesPreTBA T g η)
    (hg_int : ∀ k lam, 1 ≤ k → Integrable (fun x : ℝ ↦ takahashiKernel (lam - x) * g k x))
    (hR_meas : ∀ k, 1 ≤ k → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η k x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun k : ℕ ↦ if k = 0 then 0 else C k))
    (hR_bdd : ∀ k, 1 ≤ k → ∀ x : ℝ, ‖Real.log (1 + (η k x)⁻¹)‖ ≤ C k) {n : ℕ} (hn : 1 ≤ n)
    (lam : ℝ) :
    Real.log (η n lam) = (g n lam - (if n = 1 then 0 else takahashiOp (g (n - 1)) lam) -
        takahashiOp (g (n + 1)) lam) / T +
      takahashiOp (fun x ↦ Real.log (1 + η (n - 1) x)) lam +
      takahashiOp (fun x ↦ Real.log (1 + η (n + 1) x)) lam := by
  let R : ℕ → ℝ → ℝ := fun k x ↦ Real.log (1 + (η k x)⁻¹)
  obtain ⟨_, _, hInt, hOp, hSub⟩ := takahashiOpA_tsum_bdd_props hR_meas hC_sum hR_bdd
  have hL_eq := (satisfiesPreTBA_iff T g η).mp hPre
  have hG_step k (hk : 1 ≤ k) : takahashiOp (fun x ↦ Real.log (1 + η k x)) lam =
      takahashiOp (g k) lam / T +
        ∑' r : ℕ, if r = 0 then 0 else takahashiOp (takahashiOpA k r (R r)) lam := by
    rw [takahashiOp_def, show (fun x : ℝ ↦ takahashiKernel (lam - x) * Real.log (1 + η k x)) =
        fun x ↦ takahashiKernel (lam - x) * g k x / T + takahashiKernel (lam - x) *
          ∑' r : ℕ, if r = 0 then 0 else takahashiOpA k r (R r) x from funext fun x ↦ by
        rw [hL_eq k hk x]; ring,
      integral_add ((hg_int k lam hk).div_const T) (hInt k lam), integral_div, ← takahashiOp_def,
      ← takahashiOp_def, hOp k lam]
  have hlog_eq : Real.log (η n lam) = Real.log (1 + η n lam) - R n lam := by
    have hη := hη_pos n hn lam
    rw [show 1 + η n lam = η n lam * (1 + (η n lam)⁻¹) by field_simp [hη.ne']; ring,
      Real.log_mul hη.ne' (by positivity)]; dsimp [R]; ring
  have hsub_tsum := hSub n hn lam
  have hn_eq := hL_eq n hn lam
  have hp1 := hG_step (n + 1) (by omega)
  by_cases hn1 : n = 1
  · subst hn1
    have hts0 : (∑' r : ℕ, if r = 0 then 0 else takahashiOp (takahashiOpA 0 r (R r)) lam) = 0 := by
      simp [takahashiOpA_zero_left, takahashiOp_def]
    simp only [↓reduceIte, sub_zero, Nat.sub_self, Nat.reduceAdd,
      show takahashiOp (fun x : ℝ ↦ Real.log (1 + η 0 x)) lam = 0 by
        simp [takahashiOp_def, hη0]] at hsub_tsum hn_eq hp1 ⊢
    rw [hlog_eq, sub_div]; linarith
  · have hm1 := hG_step (n - 1) (by omega)
    rw [hlog_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hn1, sub_div, sub_div]; linarith

/-- Pre-TBA to Takahashi TBA double-scaling limit (`main.tex:693--705`):
applying `tridiagTBA_of_satisfiesPreTBA` along a cutoff family `b → ∞` and taking limits yields
`SatisfiesTBA m T ηLim`. -/
theorem satisfiesTBA_of_satisfiesPreTBA {m T : ℝ} {g η : ℝ → ℕ → ℝ → ℝ} {ηLim : ℕ → ℝ → ℝ}
    (hηLim0 : ∀ lam : ℝ, ηLim 0 lam = 0) (hηLim_pos : ∀ n, 1 ≤ n → ∀ lam : ℝ, 0 < ηLim n lam)
    (hη0 : ∀ᶠ b : ℝ in atTop, ∀ lam : ℝ, η b 0 lam = 0)
    (hη_pos : ∀ᶠ b : ℝ in atTop, ∀ n, 1 ≤ n → ∀ lam : ℝ, 0 < η b n lam)
    (hPre : ∀ᶠ b : ℝ in atTop, SatisfiesPreTBA T (g b) (η b))
    (hg_int : ∀ᶠ b : ℝ in atTop, ∀ k lam, 1 ≤ k →
      Integrable (fun x : ℝ ↦ takahashiKernel (lam - x) * g b k x))
    {C : ℝ → ℕ → ℝ}
    (hR_meas : ∀ᶠ b : ℝ in atTop, ∀ k, 1 ≤ k →
      AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η b k x)⁻¹)) volume)
    (hC_sum : ∀ᶠ b : ℝ in atTop, Summable (fun k : ℕ ↦ if k = 0 then 0 else C b k))
    (hR_bdd : ∀ᶠ b : ℝ in atTop, ∀ k, 1 ≤ k → ∀ x : ℝ, ‖Real.log (1 + (η b k x)⁻¹)‖ ≤ C b k)
    (hg_1 : ∀ lam : ℝ, Tendsto (fun b : ℝ ↦ g b 1 lam - takahashiOp (g b 2) lam) atTop
      (𝓝 (-m * Real.cosh (Real.pi * lam))))
    (hg_ge2 : ∀ n, 2 ≤ n → ∀ lam : ℝ, Tendsto (fun b : ℝ ↦
      g b n lam - (takahashiOp (g b (n - 1)) lam + takahashiOp (g b (n + 1)) lam)) atTop (𝓝 0))
    (hη_lim : ∀ n, 1 ≤ n → ∀ lam : ℝ, Tendsto (fun b : ℝ ↦ η b n lam) atTop (𝓝 (ηLim n lam)))
    (hG_lim : ∀ n, 1 ≤ n → ∀ lam : ℝ,
      Tendsto (fun b : ℝ ↦ takahashiOp (fun x ↦ Real.log (1 + η b n x)) lam) atTop
        (𝓝 (takahashiOp (fun x ↦ Real.log (1 + ηLim n x)) lam))) :
    SatisfiesTBA m T ηLim := by
  rw [satisfiesTBA_iff]; refine ⟨hηLim0, fun n hn lam ↦ ?_⟩
  have hLHS := (Real.continuousAt_log (hηLim_pos n hn lam).ne').tendsto.comp (hη_lim n hn lam)
  have hEv := (hη0.and (hη_pos.and (hPre.and (hg_int.and
    (hR_meas.and (hC_sum.and hR_bdd)))))).mono fun b ⟨hb0, hbp, hbPre, hbg, hbM, hbS, hbB⟩ ↦
      tridiagTBA_of_satisfiesPreTBA hb0 hbp hbPre hbg hbM hbS hbB hn lam
  by_cases hn1 : n = 1
  · subst hn1
    have hG0 : Tendsto (fun b : ℝ ↦ takahashiOp (fun x ↦ Real.log (1 + η b 0 x)) lam) atTop
        (𝓝 (takahashiOp (fun x ↦ Real.log (1 + ηLim 0 x)) lam)) :=
      tendsto_const_nhds.congr' (hη0.mono fun b hb0 ↦ by simp [takahashiOp_def, hb0, hηLim0])
    have heq := tendsto_nhds_unique (hLHS.congr' (hEv.mono fun b hb ↦ by simpa using hb))
      ((((hg_1 lam).div_const T).add hG0).add (hG_lim 2 (by norm_num) lam))
    simp only [↓reduceIte, Nat.sub_self, Nat.reduceAdd]; rw [heq]; ring
  · have hD2 : Tendsto (fun b : ℝ ↦ (g b n lam - takahashiOp (g b (n - 1)) lam -
        takahashiOp (g b (n + 1)) lam) / T) atTop (𝓝 0) := by
      simpa [zero_div] using ((hg_ge2 n (by omega) lam).div_const T).congr fun b ↦ by ring
    simpa [hn1] using tendsto_nhds_unique
      (hLHS.congr' (hEv.mono fun b hb ↦ by simpa [hn1] using hb))
      ((hD2.add (hG_lim (n - 1) (by omega) lam)).add (hG_lim (n + 1) (by omega) lam))

/-- Specialization of `satisfiesTBA_of_satisfiesPreTBA` to the physical finite-cutoff driving term
`g b n lam = 2 * n * H - drivingTerm n (D b) b (2 * π) lam` under the double-scaling limit
`4 * D b * exp (-π * b) → m` (`main.tex:693--705`). -/
theorem satisfiesTBA_of_satisfiesPreTBA_drivingTerm {m T H : ℝ} {D : ℝ → ℝ}
    {η : ℝ → ℕ → ℝ → ℝ} {ηLim : ℕ → ℝ → ℝ}
    (hD : Tendsto (fun b : ℝ ↦ 4 * D b * Real.exp (-(Real.pi * b))) atTop (𝓝 m))
    (hηLim0 : ∀ lam : ℝ, ηLim 0 lam = 0) (hηLim_pos : ∀ n, 1 ≤ n → ∀ lam : ℝ, 0 < ηLim n lam)
    (hη0 : ∀ᶠ b : ℝ in atTop, ∀ lam : ℝ, η b 0 lam = 0)
    (hη_pos : ∀ᶠ b : ℝ in atTop, ∀ n, 1 ≤ n → ∀ lam : ℝ, 0 < η b n lam)
    (hPre : ∀ᶠ b : ℝ in atTop, SatisfiesPreTBA T
      (fun n lam ↦ 2 * (n : ℝ) * H - drivingTerm n (D b) b (2 * Real.pi) lam) (η b))
    {C : ℝ → ℕ → ℝ}
    (hR_meas : ∀ᶠ b : ℝ in atTop, ∀ k, 1 ≤ k →
      AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η b k x)⁻¹)) volume)
    (hC_sum : ∀ᶠ b : ℝ in atTop, Summable (fun k : ℕ ↦ if k = 0 then 0 else C b k))
    (hR_bdd : ∀ᶠ b : ℝ in atTop, ∀ k, 1 ≤ k → ∀ x : ℝ, ‖Real.log (1 + (η b k x)⁻¹)‖ ≤ C b k)
    (hη_lim : ∀ n, 1 ≤ n → ∀ lam : ℝ, Tendsto (fun b : ℝ ↦ η b n lam) atTop (𝓝 (ηLim n lam)))
    (hG_lim : ∀ n, 1 ≤ n → ∀ lam : ℝ,
      Tendsto (fun b : ℝ ↦ takahashiOp (fun x ↦ Real.log (1 + η b n x)) lam) atTop
        (𝓝 (takahashiOp (fun x ↦ Real.log (1 + ηLim n x)) lam))) :
    SatisfiesTBA m T ηLim := by
  obtain ⟨hg_int, hg_1, hg_ge2⟩ := drivingTerm_family_props H hD
  exact satisfiesTBA_of_satisfiesPreTBA hηLim0 hηLim_pos hη0 hη_pos hPre (.of_forall hg_int)
    hR_meas hC_sum hR_bdd hg_1 hg_ge2 hη_lim hG_lim

/-- Dual TBA relation (`main.tex:716`, repaired `η_m⁻¹`):
`G [ln(1 + η_n) - g_n / T] = ∑_m Y_{n,m} * ln(1 + η_m⁻¹)`. -/
theorem dualTBA_of_satisfiesPreTBA {T : ℝ} {g η : ℕ → ℝ → ℝ} (hPre : SatisfiesPreTBA T g η)
    {n : ℕ} (hn : 1 ≤ n)
    (hR_meas : ∀ m, 1 ≤ m → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η m x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun m : ℕ ↦ if m = 0 then 0 else C m))
    (hR_bdd : ∀ m, 1 ≤ m → ∀ x : ℝ, ‖Real.log (1 + (η m x)⁻¹)‖ ≤ C m) (lam : ℝ) :
    takahashiOp (fun x : ℝ ↦ Real.log (1 + η n x) - g n x / T) lam =
      ∑' m : ℕ, ∫ μ : ℝ, yangYangKernel n m (lam - μ) * Real.log (1 + (η m μ)⁻¹) := by
  rw [show (fun x : ℝ ↦ Real.log (1 + η n x) - g n x / T) = fun x : ℝ ↦ ∑' m : ℕ, if m = 0 then 0
      else takahashiOpA n m (fun y ↦ Real.log (1 + (η m y)⁻¹)) x from funext fun x ↦ by
      rw [(satisfiesPreTBA_iff T g η).mp hPre n hn x, add_sub_cancel_left],
    (takahashiOpA_tsum_bdd_props hR_meas hC_sum hR_bdd).2.2.2.1 n lam]
  refine tsum_congr fun m ↦ ?_; by_cases hm : m = 0
  · subst hm; simp [yangYangKernel_zero_right]
  · simp only [hm, ↓reduceIte]
    exact takahashiOp_takahashiOpA_bdd n m (hR_meas m (by omega)) (hR_bdd m (by omega)) lam

/-- `n = 1` specialization of `dualTBA_of_satisfiesPreTBA` using `Y_{1,m} = K_m`
(`main.tex:724`). -/
theorem dualTBA_one_of_satisfiesPreTBA {T : ℝ} {g η : ℕ → ℝ → ℝ} (hPre : SatisfiesPreTBA T g η)
    (hR_meas : ∀ m, 1 ≤ m → AEStronglyMeasurable (fun x : ℝ ↦ Real.log (1 + (η m x)⁻¹)) volume)
    {C : ℕ → ℝ} (hC_sum : Summable (fun m : ℕ ↦ if m = 0 then 0 else C m))
    (hR_bdd : ∀ m, 1 ≤ m → ∀ x : ℝ, ‖Real.log (1 + (η m x)⁻¹)‖ ≤ C m) (lam : ℝ) :
    takahashiOp (fun x : ℝ ↦ Real.log (1 + η 1 x) - g 1 x / T) lam =
      ∑' m : ℕ, ∫ μ : ℝ, cauchyKernel (m : ℝ) (lam - μ) * Real.log (1 + (η m μ)⁻¹) := by
  rw [dualTBA_of_satisfiesPreTBA hPre (le_refl 1) hR_meas hC_sum hR_bdd lam]
  refine tsum_congr fun m ↦ ?_; by_cases hm : m = 0
  · subst hm; simp [yangYangKernel_zero_right, cauchyKernel_zero]
  · exact integral_congr_ae (.of_forall fun μ ↦ by dsimp only; rw [yangYangKernel_one (by omega)])

end Papers.arxiv_2508_19330

end

end
