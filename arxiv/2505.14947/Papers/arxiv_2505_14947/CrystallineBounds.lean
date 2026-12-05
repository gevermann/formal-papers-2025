module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhong Zhao, "A finite dimensional trace
   formula", arXiv:2505.14947 (v1), https://arxiv.org/abs/2505.14947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2505_14947.CrystallineExpansion
public import Papers.arxiv_2505_14947.Defs
public import Papers.arxiv_2505_14947.UnweightedTraceFormula

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2505_14947.EigenvalueSpeed
import Papers.arxiv_2505_14947.NewtonIdentities
import Papers.arxiv_2505_14947.WeightedTraceFormula
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Analytic Summability and Zero-Counting Bounds for Crystalline Unitary Families

This module proves the two unconditional analytic ingredients behind Example 2.1 of Tianhong Zhao,
*A finite dimensional trace formula* (`arXiv:2505.14947v1`), when `U(k) = diag(e^{i k ℓ_r}) S`
with `S ∈ U(n)` and strictly positive frequencies `ℓ_r > 0`:

* `norm_crystallineCoeff_le`: uniform bound `‖crystallineCoeff S A m ν‖ ≤ Fintype.card n` proved
  via Fourier orthogonality at auxiliary base-`(2 |m| + 1)` integer frequencies;
* `summable_crystalline_weightedTraceDist`: unconditional `O(|m|⁻²)` summability of the Fourier
  trace series `weightedTraceDist (crystallineUnitary ℓ S) (fun _ ↦ A) m g` for every Schwartz
  test function `g : 𝓢(ℝ, ℂ)` and unitary `A`;
* `card_zeros_Icc_crystallineUnitary_le`: uniform Jensen zero-counting bound on unit intervals
  `[m - 1/2, m + 1/2]` via `AnalyticOnNhd.sum_divisor_le` applied to the entire analytic
  extension `z ↦ det(diag(e^{i z ℓ_r}) S - I)`;
* `crystalline_polyGrowth_Icc`: degree-`0` uniform bound on the spectral point-mass weights over
  every unit interval `[m - 1/2, m + 1/2]`.

## Main declarations

* `Papers.«arxiv-2505.14947».norm_crystallineCoeff_le`
* `Papers.«arxiv-2505.14947».summable_crystalline_weightedTraceDist`
* `Papers.«arxiv-2505.14947».card_zeros_Icc_crystallineUnitary_le`
* `Papers.«arxiv-2505.14947».crystalline_polyGrowth_Icc`

## Source correspondence

* `document.tex` (`arXiv:2505.14947v1`):
  Section 2, Example 2.1 (lines 209–222).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real SchwartzMap Set
open scoped FourierTransform InnerProductSpace Matrix

namespace Papers.arxiv_2505_14947

/-! ### Fourier Coefficient Bounds and Unconditional Schwartz Summability -/

section CrystallineSummability

private lemma base_digit_sum_eq_zero {B : ℕ} (hB : 0 < B) :
    ∀ {k : ℕ} (d : Fin k → ℤ),
      (∀ j : Fin k, |d j| < (B : ℤ)) →
      (∑ j : Fin k, d j * (B : ℤ) ^ (j : ℕ) = 0) →
      ∀ j : Fin k, d j = 0 := by
  intro k
  induction k with
  | zero => intro _ _ _ j; exact Fin.elim0 j
  | succ k ih =>
    intro d hd hsum j
    rw [Fin.sum_univ_succ] at hsum
    have hpull :
        ∑ i : Fin k, d i.succ * (B : ℤ) ^ ((i.succ : ℕ)) =
          (B : ℤ) * ∑ i : Fin k, d i.succ * (B : ℤ) ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, pow_succ']
      ring
    set Q : ℤ := ∑ i : Fin k, d i.succ * (B : ℤ) ^ (i : ℕ)
    have hsplit : d 0 + (B : ℤ) * Q = 0 := by
      simpa only [Fin.val_zero, pow_zero, mul_one, hpull] using hsum
    have hd0_eq : d 0 = -((B : ℤ) * Q) := eq_neg_of_add_eq_zero_left hsplit
    have hlt : (B : ℤ) * |Q| < (B : ℤ) := by
      have habs : |d 0| = (B : ℤ) * |Q| := by
        rw [hd0_eq, abs_neg, abs_mul, abs_of_nonneg (Int.natCast_nonneg B)]
      linarith [hd 0]
    have hQ0 : Q = 0 := by
      have hQ_nn : 0 ≤ |Q| := abs_nonneg Q
      have hB_pos : (0 : ℤ) < (B : ℤ) := Int.natCast_pos.mpr hB
      have hQ_lt : |Q| < 1 := by nlinarith
      exact abs_eq_zero.mp (by omega)
    have hd0 : d 0 = 0 := by rw [hd0_eq, hQ0, mul_zero, neg_zero]
    have htail := ih (fun i ↦ d i.succ) (fun i ↦ hd i.succ) hQ0
    exact Fin.cases hd0 htail j

private lemma norm_trace_le_card_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M ∈ Matrix.unitaryGroup n ℂ) :
    ‖M.trace‖ ≤ (Fintype.card n : ℝ) := by
  have h1 := trace_zpow_norm_le_card (M := M) hM 1
  simpa only [zpow_one] using h1

private lemma fourierInv_schwartz_div_two_pi_eq (g : 𝓢(ℝ, ℂ)) (w : ℝ) :
    (𝓕⁻ g) (w / (2 * Real.pi)) =
      ∫ k : ℝ, Complex.exp (Complex.I * (w : ℂ) * (k : ℂ)) * g k := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma integrable_cexp_mul_schwartz (w : ℝ) (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun k : ℝ ↦ Complex.exp (Complex.I * (w : ℂ) * (k : ℂ)) * g k) volume := by
  refine (g.integrable (μ := volume)).mono ?_ (.of_forall fun k ↦ ?_)
  · exact ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul g.continuous).aestronglyMeasurable
  · rw [norm_mul, show Complex.I * (w : ℂ) * (k : ℂ) = ((w * k : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Uniform bound `‖crystallineCoeff S A m ν‖ ≤ Fintype.card n` on every multi-index
`ν ∈ crystallineIndexSet n m` when `S` and `A` are unitary. -/
theorem norm_crystallineCoeff_le {n : Type*} [Fintype n] [DecidableEq n]
    {S A : Matrix n n ℂ} (hS : S ∈ Matrix.unitaryGroup n ℂ) (hA : A ∈ Matrix.unitaryGroup n ℂ)
    (m : ℤ) {ν : n → ℤ} (hν : ν ∈ crystallineIndexSet n m) :
    ‖crystallineCoeff S A m ν‖ ≤ (Fintype.card n : ℝ) := by
  by_cases hn : IsEmpty n
  · have hzero : crystallineCoeff S A m ν = 0 := by
      rw [crystallineCoeff_def]
      split_ifs with hm
      · refine Finset.sum_eq_zero fun σ _ ↦ ?_
        exact False.elim (hn.false (σ 0))
      · refine Finset.sum_eq_zero fun σ _ ↦ ?_
        exact False.elim (hn.false (σ 0))
    rw [hzero, norm_zero]
    positivity
  rw [not_isEmpty_iff] at hn
  let B : ℕ := 2 * m.natAbs + 1
  have hB : 0 < B := Nat.succ_pos _
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let ℓ' : n → ℝ := fun r ↦ ((B : ℝ) ^ (e r : ℕ))
  let ω : (n → ℤ) → ℤ := fun μ ↦ ∑ r : n, μ r * (B : ℤ) ^ (e r : ℕ)
  have hω_inj : ∀ μ₁ ∈ crystallineIndexSet n m, ∀ μ₂ ∈ crystallineIndexSet n m,
      ω μ₁ = ω μ₂ → μ₁ = μ₂ := by
    intro μ₁ hμ₁ μ₂ hμ₂ hω_eq
    have hbd : ∀ μ ∈ crystallineIndexSet n m, ∀ r : n, |μ r| ≤ (m.natAbs : ℤ) := by
      intro μ hμ r
      rw [crystallineIndexSet_def, Finset.mem_filter, Fintype.mem_piFinset] at hμ
      exact abs_le.mpr (Finset.mem_Icc.mp (hμ.1 r))
    let d : Fin (Fintype.card n) → ℤ := fun j ↦ μ₁ (e.symm j) - μ₂ (e.symm j)
    have hd_bd : ∀ j : Fin (Fintype.card n), |d j| < (B : ℤ) := fun j ↦ by
      have h1 := hbd μ₁ hμ₁ (e.symm j)
      have h2 := hbd μ₂ hμ₂ (e.symm j)
      have hB_eq : (B : ℤ) = 2 * (m.natAbs : ℤ) + 1 := by push_cast [B]; rfl
      dsimp only [d]
      have htri : |μ₁ (e.symm j) - μ₂ (e.symm j)| ≤ |μ₁ (e.symm j)| + |μ₂ (e.symm j)| :=
        abs_sub _ _
      linarith
    have hd_sum : ∑ j : Fin (Fintype.card n), d j * (B : ℤ) ^ (j : ℕ) = 0 := by
      have hre : ∑ j : Fin (Fintype.card n), d j * (B : ℤ) ^ (j : ℕ) = ω μ₁ - ω μ₂ := by
        dsimp only [ω]
        rw [Fintype.sum_equiv e.symm (fun j ↦ d j * (B : ℤ) ^ (j : ℕ))
          (fun r ↦ (μ₁ r - μ₂ r) * (B : ℤ) ^ (e r : ℕ)) fun j ↦ by
            simp only [d, Equiv.apply_symm_apply]]
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [hre, hω_eq, sub_self]
    have hd0 := base_digit_sum_eq_zero hB d hd_bd hd_sum
    funext r
    have hj := hd0 (e r)
    simp only [d, Equiv.symm_apply_apply, sub_eq_zero] at hj
    exact hj
  have hfreq_eq : ∀ (μ : n → ℤ) (k : ℝ),
      Complex.I * (k : ℂ) * ((∑ a : n, (μ a : ℝ) * ℓ' a : ℝ) : ℂ) =
        ((ω μ : ℤ) : ℂ) * (k : ℂ) * Complex.I := fun μ k ↦ by
    dsimp only [ω, ℓ']
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hRHS_int :
      ∫ k in (-Real.pi)..Real.pi,
        ((crystallineUnitary ℓ' S k ^ m * A).trace *
          Complex.exp (((-(ω ν) : ℤ) : ℂ) * (k : ℂ) * Complex.I)) =
        crystallineCoeff S A m ν * (2 * (Real.pi : ℂ)) := by
    have hfun : (fun k : ℝ ↦ (crystallineUnitary ℓ' S k ^ m * A).trace *
          Complex.exp (((-(ω ν) : ℤ) : ℂ) * (k : ℂ) * Complex.I)) =
        fun k : ℝ ↦ ∑ μ ∈ crystallineIndexSet n m, crystallineCoeff S A m μ *
          Complex.exp (((ω μ - ω ν : ℤ) : ℂ) * (k : ℂ) * Complex.I) := funext fun k ↦ by
      rw [trace_crystallineUnitary_zpow_mul ℓ' hS A m k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [hfreq_eq μ k, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hfun, intervalIntegral.integral_finsetSum fun μ _ ↦ by
      refine Continuous.intervalIntegrable ?_ (-Real.pi) Real.pi
      exact continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))]
    have hterm : ∀ μ ∈ crystallineIndexSet n m,
        (∫ k in (-Real.pi)..Real.pi, crystallineCoeff S A m μ *
          Complex.exp (((ω μ - ω ν : ℤ) : ℂ) * (k : ℂ) * Complex.I)) =
          if μ = ν then crystallineCoeff S A m ν * (2 * (Real.pi : ℂ)) else 0 := fun μ hμ ↦ by
      rw [intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I]
      by_cases hμν : μ = ν
      · subst hμν; simp
      · have hne : ω μ - ω ν ≠ 0 := fun h0 ↦ hμν (hω_inj μ hμ ν hν (sub_eq_zero.mp h0))
        simp [hμν, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hν]
  have hnorm_bd : ∀ k ∈ Set.uIoc (-Real.pi) Real.pi,
      ‖(crystallineUnitary ℓ' S k ^ m * A).trace *
        Complex.exp (((-(ω ν) : ℤ) : ℂ) * (k : ℂ) * Complex.I)‖ ≤ (Fintype.card n : ℝ) := by
    intro k _
    have hmem : crystallineUnitary ℓ' S k ^ m * A ∈ Matrix.unitaryGroup n ℂ :=
      Submonoid.mul_mem _
        (zpow_mem_unitaryGroup (crystallineUnitary_mem_unitaryGroup ℓ' hS k) m) hA
    have hexp : ‖Complex.exp (((-(ω ν) : ℤ) : ℂ) * (k : ℂ) * Complex.I)‖ = 1 := by
      rw [show (((-(ω ν) : ℤ) : ℂ) * (k : ℂ) * Complex.I) =
        (((-(ω ν : ℝ) * k : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp, mul_one]
    exact norm_trace_le_card_of_mem_unitaryGroup hmem
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_bd
  rw [hRHS_int, norm_mul, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show |Real.pi - -Real.pi| = 2 * Real.pi by rw [sub_neg_eq_add, ← two_mul,
      abs_of_pos (by positivity)]] at hint_le
  exact le_of_mul_le_mul_right hint_le (by positivity : (0 : ℝ) < 2 * Real.pi)

/-- Unconditional Schwartz Fourier-trace summability for the crystalline unitary family
`crystallineUnitary ℓ S` when every fundamental frequency `ℓ r` is strictly positive and `A` is
unitary (`Example 2.1` of `arXiv:2505.14947v1`). -/
theorem summable_crystalline_weightedTraceDist {n : Type*} [Fintype n] [DecidableEq n]
    {ℓ : n → ℝ} (hℓ : ∀ r : n, 0 < ℓ r)
    {S A : Matrix n n ℂ} (hS : S ∈ Matrix.unitaryGroup n ℂ) (hA : A ∈ Matrix.unitaryGroup n ℂ)
    (g : 𝓢(ℝ, ℂ)) :
    Summable fun m : ℤ ↦ weightedTraceDist (crystallineUnitary ℓ S) (fun _ ↦ A) m g := by
  have hUc : Continuous (crystallineUnitary ℓ S) := by
    open scoped Matrix.Norms.Elementwise in exact (contDiff_crystallineUnitary ℓ S).continuous
  have hU := crystallineUnitary_mem_unitaryGroup ℓ hS
  have hAb : IsUniformlyBoundedMatrix (fun _ : ℝ ↦ A) :=
    isUniformlyBoundedMatrix_of_mem_unitaryGroup fun _ ↦ hA
  by_cases hn : IsEmpty n
  · have hzero : (fun m : ℤ ↦ weightedTraceDist (crystallineUnitary ℓ S) (fun _ ↦ A) m g) = 0 := by
      funext m
      rw [weightedTraceDist_apply hUc hU continuous_const hAb m g]
      simp [Matrix.trace]
    rw [hzero]
    exact summable_zero
  rw [not_isEmpty_iff] at hn
  let ℓ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ℓ
  have hℓ_min_pos : 0 < ℓ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ hℓ r
  have hℓ_min_le : ∀ r : n, ℓ_min ≤ ℓ r := fun r ↦ Finset.inf'_le ℓ (Finset.mem_univ r)
  let d : ℕ := Fintype.card n
  let F : 𝓢(ℝ, ℂ) := 𝓕⁻ g
  obtain ⟨C, hC_pos, hC₀⟩ := F.decay (d + 2) 0
  have hC_nn : 0 ≤ C := hC_pos.le
  have hF_dec : ∀ x : ℝ, ‖x‖ ^ (d + 2) * ‖F x‖ ≤ C := fun x ↦ by
    have h := hC₀ x
    simp only [norm_iteratedFDeriv_zero] at h
    exact h
  let K : ℝ := (3 : ℝ) ^ d * (d : ℝ) * C * (2 * Real.pi / ℓ_min) ^ (d + 2)
  have hK_nn : 0 ≤ K := by positivity
  let maj : ℤ → ℝ := fun m ↦
    K * (1 / (m : ℝ) ^ 2) + if m = 0 then ‖weightedTraceDist (crystallineUnitary ℓ S)
      (fun _ ↦ A) 0 g‖ else 0
  have hmaj_sum : Summable maj := by
    refine (((Real.summable_one_div_int_pow (p := 2)).mpr one_lt_two).mul_left K).add ?_
    refine summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun m hm ↦ ?_
    simp only [Finset.mem_singleton] at hm
    simp [hm]
  refine Summable.of_norm_bounded hmaj_sum fun m ↦ ?_
  by_cases hm0 : m = 0
  · subst hm0
    have hk0 : 0 ≤ K * (1 / ((0 : ℤ) : ℝ) ^ 2) := by positivity
    simp only [maj, ↓reduceIte]
    linarith
  · have hm_pos : (0 : ℝ) < (m.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hm0)
    have hm_ge1 : (1 : ℝ) ≤ (m.natAbs : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Int.natAbs_pos.mpr hm0)
    have hrewrite :
        weightedTraceDist (crystallineUnitary ℓ S) (fun _ ↦ A) m g =
          ∑ ν ∈ crystallineIndexSet n m, crystallineCoeff S A m ν *
            F ((∑ a : n, (ν a : ℝ) * ℓ a) / (2 * Real.pi)) := by
      have hfun_eq : (fun k : ℝ ↦ (crystallineUnitary ℓ S k ^ m * A).trace * g k) =
          fun k : ℝ ↦ ∑ ν ∈ crystallineIndexSet n m, crystallineCoeff S A m ν *
            (Complex.exp (Complex.I * ((∑ a : n, (ν a : ℝ) * ℓ a : ℝ) : ℂ) * (k : ℂ)) *
              g k) := funext fun k ↦ by
        rw [trace_crystallineUnitary_zpow_mul ℓ hS A m k, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [mul_assoc, mul_right_comm Complex.I (k : ℂ)]
      rw [weightedTraceDist_apply hUc hU continuous_const hAb m g, hfun_eq]
      rw [MeasureTheory.integral_finsetSum _ fun ν _ ↦
        (integrable_cexp_mul_schwartz (∑ a : n, (ν a : ℝ) * ℓ a) g).const_mul _]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [MeasureTheory.integral_const_mul, ← fourierInv_schwartz_div_two_pi_eq g]
    have hfreq_lb : ∀ ν ∈ crystallineIndexSet n m,
        ℓ_min * (m.natAbs : ℝ) ≤ |∑ a : n, (ν a : ℝ) * ℓ a| := fun ν hν ↦ by
      rw [mem_crystallineIndexSet_iff] at hν
      by_cases hm : 0 ≤ m
      · have hsign : ∀ a : n, 0 ≤ ν a := by simpa [hm] using hν.2
        have hm_eq : (m : ℝ) = (m.natAbs : ℝ) := by
          have h1 := congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hm).symm
          simpa only [Int.cast_natCast] using h1
        have hsum_ge : ℓ_min * (m.natAbs : ℝ) ≤ ∑ a : n, (ν a : ℝ) * ℓ a := by
          calc ℓ_min * (m.natAbs : ℝ)
              = ℓ_min * (∑ a : n, (ν a : ℝ)) := by rw [← hm_eq, ← hν.1]; push_cast; rfl
            _ = ∑ a : n, (ν a : ℝ) * ℓ_min := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
            _ ≤ ∑ a : n, (ν a : ℝ) * ℓ a := Finset.sum_le_sum fun a _ ↦
                mul_le_mul_of_nonneg_left (hℓ_min_le a) (Int.cast_nonneg (hsign a))
        exact hsum_ge.trans (le_abs_self _)
      · have hlt : m < 0 := lt_of_not_ge hm
        have hsign : ∀ a : n, ν a ≤ 0 := by simpa [hm] using hν.2
        have hm_eq : -(m : ℝ) = (m.natAbs : ℝ) := by
          have h1 : (-m : ℤ) = (m.natAbs : ℤ) := by omega
          have h2 := congrArg (Int.cast : ℤ → ℝ) h1
          simpa only [Int.cast_neg, Int.cast_natCast] using h2
        have hsum_ge : ℓ_min * (m.natAbs : ℝ) ≤ -(∑ a : n, (ν a : ℝ) * ℓ a) := by
          rw [← Finset.sum_neg_distrib]
          calc ℓ_min * (m.natAbs : ℝ)
              = ℓ_min * (∑ a : n, (-(ν a : ℝ))) := by
                  rw [← hm_eq, ← hν.1, Finset.sum_neg_distrib]; push_cast; rfl
            _ = ∑ a : n, (-(ν a : ℝ)) * ℓ_min := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
            _ ≤ ∑ a : n, -((ν a : ℝ) * ℓ a) := Finset.sum_le_sum fun a _ ↦ by
                simpa [neg_mul] using mul_le_mul_of_nonneg_left (hℓ_min_le a)
                  (neg_nonneg.mpr (Int.cast_nonpos.mpr (hsign a)))
        exact hsum_ge.trans (neg_le_abs _)
    have hterm_bd : ∀ ν ∈ crystallineIndexSet n m,
        ‖crystallineCoeff S A m ν * F ((∑ a : n, (ν a : ℝ) * ℓ a) / (2 * Real.pi))‖ ≤
          (d : ℝ) * (C * (2 * Real.pi / ℓ_min) ^ (d + 2) / (m.natAbs : ℝ) ^ (d + 2)) := by
      intro ν hν
      have hc := norm_crystallineCoeff_le hS hA m hν
      have harg_lb : (ℓ_min / (2 * Real.pi)) * (m.natAbs : ℝ) ≤
          ‖(∑ a : n, (ν a : ℝ) * ℓ a) / (2 * Real.pi)‖ := by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        calc (ℓ_min / (2 * Real.pi)) * (m.natAbs : ℝ)
            = (ℓ_min * (m.natAbs : ℝ)) / (2 * Real.pi) := by ring
          _ ≤ |∑ a : n, (ν a : ℝ) * ℓ a| / (2 * Real.pi) :=
              div_le_div_of_nonneg_right (hfreq_lb ν hν) (by positivity)
      have harg_pow : ((ℓ_min / (2 * Real.pi)) * (m.natAbs : ℝ)) ^ (d + 2) ≤
          ‖(∑ a : n, (ν a : ℝ) * ℓ a) / (2 * Real.pi)‖ ^ (d + 2) :=
        pow_le_pow_left₀ (by positivity) harg_lb (d + 2)
      have hF_bd : ‖F ((∑ a : n, (ν a : ℝ) * ℓ a) / (2 * Real.pi))‖ ≤
          C * (2 * Real.pi / ℓ_min) ^ (d + 2) / (m.natAbs : ℝ) ^ (d + 2) := by
        have hpos_den : 0 < ((ℓ_min / (2 * Real.pi)) * (m.natAbs : ℝ)) ^ (d + 2) := by positivity
        have h1 := (mul_le_mul_of_nonneg_right harg_pow (norm_nonneg _)).trans
          (hF_dec ((∑ a : n, (ν a : ℝ) * ℓ a) / (2 * Real.pi)))
        rw [← le_div_iff₀' hpos_den] at h1
        refine h1.trans_eq ?_
        have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        rw [mul_pow, div_pow, div_pow]
        field_simp [hℓ_min_pos.ne', hpi_ne, hm_pos.ne']
      rw [norm_mul]
      exact mul_le_mul hc hF_bd (norm_nonneg _) (by positivity)
    have hcard_le : ((crystallineIndexSet n m).card : ℝ) ≤ (3 : ℝ) ^ d * (m.natAbs : ℝ) ^ d := by
      have hsub : (crystallineIndexSet n m).card ≤
          (Fintype.piFinset fun _ : n ↦ Finset.Icc (-(m.natAbs : ℤ)) (m.natAbs : ℤ)).card := by
        rw [crystallineIndexSet_def]
        exact Finset.card_filter_le _ _
      have hpi : (Fintype.piFinset fun _ : n ↦ Finset.Icc (-(m.natAbs : ℤ)) (m.natAbs : ℤ)).card =
          (2 * m.natAbs + 1) ^ d := by
        rw [Fintype.card_piFinset]
        simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ]
        congr 1
        omega
      have hcast : ((crystallineIndexSet n m).card : ℝ) ≤ ((2 * m.natAbs + 1 : ℕ) : ℝ) ^ d := by
        exact_mod_cast hsub.trans_eq hpi
      refine hcast.trans ?_
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ d
      push_cast
      linarith
    have hm_sq : (m.natAbs : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
      simpa only [Int.cast_pow, Int.cast_natCast] using
        congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_sq m)
    rw [hrewrite]
    have hnorm_sum := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_bd)
    rw [Finset.sum_const, nsmul_eq_mul] at hnorm_sum
    have hcalc : ((crystallineIndexSet n m).card : ℝ) *
        ((d : ℝ) * (C * (2 * Real.pi / ℓ_min) ^ (d + 2) / (m.natAbs : ℝ) ^ (d + 2))) ≤
        K * (1 / (m : ℝ) ^ 2) := by
      calc ((crystallineIndexSet n m).card : ℝ) *
            ((d : ℝ) * (C * (2 * Real.pi / ℓ_min) ^ (d + 2) / (m.natAbs : ℝ) ^ (d + 2)))
          ≤ ((3 : ℝ) ^ d * (m.natAbs : ℝ) ^ d) *
              ((d : ℝ) * (C * (2 * Real.pi / ℓ_min) ^ (d + 2) / (m.natAbs : ℝ) ^ (d + 2))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = K * (1 / (m : ℝ) ^ 2) := by
            rw [← hm_sq, pow_add (m.natAbs : ℝ) d 2]
            dsimp only [K]
            field_simp [hm_pos.ne']
    have hfin : maj m = K * (1 / (m : ℝ) ^ 2) := by simp [maj, hm0]
    exact (hnorm_sum.trans hcalc).trans_eq hfin.symm

end CrystallineSummability

/-! ### Uniform Jensen Zero-Counting and Polynomial-Growth Bounds -/

section CrystallinePolyGrowth

private lemma isUniformlyBoundedMatrix_unitary_const {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A ∈ Matrix.unitaryGroup n ℂ) :
    IsUniformlyBoundedMatrix (fun _ : ℝ ↦ A) :=
  isUniformlyBoundedMatrix_of_mem_unitaryGroup fun _ ↦ hA

private lemma norm_fixedRayleigh_le_one_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : ℝ → Matrix n n ℂ} {A : Matrix n n ℂ} {k₀ : ℝ}
    (hU : U k₀ ∈ Matrix.unitaryGroup n ℂ) (hA : A ∈ Matrix.unitaryGroup n ℂ)
    (hUdiff : open scoped Matrix.Norms.Elementwise in DifferentiableAt ℝ U k₀)
    (hdet0 : spectralDet U k₀ = 0) (hderiv0 : deriv (spectralDet U) k₀ ≠ 0) :
    ‖fixedRayleigh (U k₀) A‖ ≤ 1 := by
  obtain ⟨v, hv, hvn⟩ := exists_unit_fixedVector_of_simple hU hUdiff hdet0 hderiv0
  have hdim : Module.finrank ℂ (fixedSubspace (U k₀)) = 1 :=
    finrank_fixedSubspace_eq_one_of_simple (isStarNormal_of_mem_unitary hU) hUdiff hdet0 hderiv0
  rw [fixedRayleigh_eq_inner_of_finrank_eq_one hdim hv hvn]
  have hAv_norm : ‖A.toEuclideanLin v‖ = ‖v‖ := by
    have hisom := (Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM (M := A)).mp hA v v
    rw [Matrix.toEuclideanCLM_apply, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K] at hisom
    have hsqR : ‖A.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast hisom
    nlinarith [norm_nonneg (A.toEuclideanLin v), norm_nonneg v]
  calc ‖⟪v, A.toEuclideanLin v⟫_ℂ‖
      ≤ ‖v‖ * ‖A.toEuclideanLin v‖ := norm_inner_le_norm _ _
    _ = 1 := by rw [hAv_norm, hvn, mul_one]

private lemma min_ell_le_norm_eigenvalueSpeed_crystalline {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {ℓ : n → ℝ} (hℓ : ∀ r : n, 0 < ℓ r)
    {S : Matrix n n ℂ} (hS : S ∈ Matrix.unitaryGroup n ℂ)
    {k₀ : ℝ} (hk₀ : spectralDet (crystallineUnitary ℓ S) k₀ = 0)
    (hderiv0 : deriv (spectralDet (crystallineUnitary ℓ S)) k₀ ≠ 0) :
    Finset.univ.inf' Finset.univ_nonempty ℓ ≤
      ‖eigenvalueSpeed (crystallineUnitary ℓ S) k₀‖ := by
  let U := crystallineUnitary ℓ S
  have hU_mem : ∀ k, U k ∈ Matrix.unitaryGroup n ℂ := crystallineUnitary_mem_unitaryGroup ℓ hS
  have hUdiff : open scoped Matrix.Norms.Elementwise in DifferentiableAt ℝ U k₀ := by
    open scoped Matrix.Norms.Elementwise in
    exact (contDiff_crystallineUnitary ℓ S).differentiable (by simp) k₀
  obtain ⟨v, hv, hvn⟩ := exists_unit_fixedVector_of_simple (hU_mem k₀) hUdiff hk₀ hderiv0
  have hdim : Module.finrank ℂ (fixedSubspace (U k₀)) = 1 :=
    finrank_fixedSubspace_eq_one_of_simple (isStarNormal_of_mem_unitary (hU_mem k₀)) hUdiff
      hk₀ hderiv0
  have hsp : eigenvalueSpeed U k₀ =
      Complex.I * ⟪v, (Matrix.diagonal (fun r ↦ (ℓ r : ℂ))).toEuclideanLin v⟫_ℂ := by
    rw [eigenvalueSpeed_eq_inner_of_finrank_eq_one hdim hv hvn,
      inner_deriv_eq_I_mul_inner_unitaryGenerator (hU_mem k₀) hv,
      unitaryGenerator_crystallineUnitary ℓ hS k₀]
  have hdiag : ⟪v, (Matrix.diagonal (fun r ↦ (ℓ r : ℂ))).toEuclideanLin v⟫_ℂ =
      ((∑ r : n, ℓ r * ‖v.ofLp r‖ ^ 2 : ℝ) : ℂ) := by
    have happly : ∀ i : n,
        ((Matrix.diagonal (fun r ↦ (ℓ r : ℂ))).toEuclideanLin v).ofLp i =
          (ℓ i : ℂ) * v.ofLp i := fun i ↦ by
      rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
      simp [Matrix.diagonal_apply]
    simp only [PiLp.inner_apply, RCLike.inner_apply, happly, Complex.ofReal_sum,
      Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hconj : star (v.ofLp r) * v.ofLp r = ((‖v.ofLp r‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    calc ((ℓ r : ℂ) * v.ofLp r) * starRingEnd ℂ (v.ofLp r)
        = (ℓ r : ℂ) * (star (v.ofLp r) * v.ofLp r) := by rw [← Complex.star_def]; ring
      _ = (ℓ r : ℂ) * ((‖v.ofLp r‖ ^ 2 : ℝ) : ℂ) := by rw [hconj]
  have hsum_nn : 0 ≤ ∑ r : n, ℓ r * ‖v.ofLp r‖ ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hℓ r).le (sq_nonneg _)
  have hsum_v : ∑ r : n, ‖v.ofLp r‖ ^ 2 = 1 := by
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hvn
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa only [one_pow] using hsq
  have hsum_ge : Finset.univ.inf' Finset.univ_nonempty ℓ ≤ ∑ r : n, ℓ r * ‖v.ofLp r‖ ^ 2 := by
    calc Finset.univ.inf' Finset.univ_nonempty ℓ
        = Finset.univ.inf' Finset.univ_nonempty ℓ * ∑ r : n, ‖v.ofLp r‖ ^ 2 := by
            rw [hsum_v, mul_one]
      _ = ∑ r : n, Finset.univ.inf' Finset.univ_nonempty ℓ * ‖v.ofLp r‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ r : n, ℓ r * ‖v.ofLp r‖ ^ 2 := Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le ℓ (Finset.mem_univ r)) (sq_nonneg _)
  rw [hsp, hdiag, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hsum_nn]
  exact hsum_ge

private lemma norm_matrix_charpoly_eval_one_ge {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} (hS : S ∈ Matrix.unitaryGroup n ℂ)
    {d : n → ℂ} (hd : ∀ r : n, ‖d r‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) ^ Fintype.card n ≤ ‖((Matrix.diagonal d * S) - 1).det‖ := by
  let M : Matrix n n ℂ := Matrix.diagonal d * S
  have hM_det : ((1 : Matrix n n ℂ) - M).det = M.charpoly.eval 1 := by
    rw [Matrix.eval_charpoly]; simp
  have hroot_bd : ∀ μ : ℂ, M.charpoly.IsRoot μ → ‖μ‖ ≤ 1 / 2 := by
    intro μ hμ
    rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hμ
    have hdiag : Matrix.diagonal (fun _ : n ↦ μ) = μ • (1 : Matrix n n ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hdet0 : (μ • (1 : Matrix n n ℂ) - M).det = 0 := by
      simpa only [Matrix.scalar_apply, hdiag] using hμ
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hMv : M *ᵥ v = μ • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_ker
      exact hv_ker.symm
    let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
    have hSx_norm : ‖S.toEuclideanLin x‖ = ‖x‖ := by
      have hisom := (Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM (M := S)).mp hS x x
      rw [Matrix.toEuclideanCLM_apply, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K] at hisom
      have hsqR : ‖S.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast hisom
      nlinarith [norm_nonneg (S.toEuclideanLin x), norm_nonneg x]
    have hS_sq : ∑ r : n, ‖(S *ᵥ v) r‖ ^ 2 = ∑ r : n, ‖v r‖ ^ 2 := by
      have hsq := congrArg (fun y : ℝ ↦ y ^ 2) hSx_norm
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
      have hcoord : ∀ r : n, (S.toEuclideanLin x).ofLp r = (S *ᵥ v) r := fun r ↦ by
        rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]; rfl
      simpa only [hcoord, x] using hsq
    have hM_sq : ∑ r : n, ‖(M *ᵥ v) r‖ ^ 2 ≤ (1 / 4 : ℝ) * ∑ r : n, ‖v r‖ ^ 2 := by
      calc ∑ r : n, ‖(M *ᵥ v) r‖ ^ 2
          = ∑ r : n, ‖d r * (S *ᵥ v) r‖ ^ 2 := Finset.sum_congr rfl fun r _ ↦ by
            simp only [M, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
        _ = ∑ r : n, ‖d r‖ ^ 2 * ‖(S *ᵥ v) r‖ ^ 2 := Finset.sum_congr rfl fun r _ ↦ by
            rw [norm_mul, mul_pow]
        _ ≤ ∑ r : n, (1 / 4 : ℝ) * ‖(S *ᵥ v) r‖ ^ 2 := Finset.sum_le_sum fun r _ ↦ by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hd2 : ‖d r‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hd r) 2
            linarith
        _ = (1 / 4 : ℝ) * ∑ r : n, ‖(S *ᵥ v) r‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = (1 / 4 : ℝ) * ∑ r : n, ‖v r‖ ^ 2 := by rw [hS_sq]
    have hμ_sq : ∑ r : n, ‖(M *ᵥ v) r‖ ^ 2 = ‖μ‖ ^ 2 * ∑ r : n, ‖v r‖ ^ 2 := by
      rw [hMv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    have hv_pos : 0 < ∑ r : n, ‖v r‖ ^ 2 := by
      have hx_ne : x ≠ 0 := fun h0 ↦ hv_ne (funext fun r ↦ congrArg (fun y : EuclideanSpace ℂ n ↦
        y.ofLp r) h0)
      have hx_pos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx_ne) 2
      rwa [EuclideanSpace.norm_sq_eq] at hx_pos
    rw [hμ_sq] at hM_sq
    have hsq_le : ‖μ‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have h1 : ‖μ‖ ^ 2 ≤ 1 / 4 := (mul_le_mul_iff_left₀ hv_pos).mp hM_sq
      linarith
    nlinarith [norm_nonneg μ]
  have hsplits : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
  have heq_prod := hsplits.eq_prod_roots_of_monic M.charpoly_monic
  have heval1 : M.charpoly.eval 1 = (M.charpoly.roots.map fun μ : ℂ ↦ 1 - μ).prod := by
    conv_lhs => rw [heq_prod]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  have hcard_roots : M.charpoly.roots.card = Fintype.card n := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits, Matrix.charpoly_natDegree_eq_dim]
  have hnorm_prod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map fun x : ℂ ↦ ‖x‖).prod := fun s ↦
    Multiset.induction_on s (by simp) fun a s ih ↦ by simp [ih]
  have hdet_eq : ‖(M - 1).det‖ = (M.charpoly.roots.map fun μ : ℂ ↦ ‖1 - μ‖).prod := by
    have hneg : M - 1 = -((1 : Matrix n n ℂ) - M) := by abel
    rw [hneg, Matrix.det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      hM_det, heval1, hnorm_prod, Multiset.map_map]
    rfl
  rw [hdet_eq]
  have hfactor : ∀ μ ∈ M.charpoly.roots, (1 / 2 : ℝ) ≤ ‖1 - μ‖ := fun μ hμ ↦ by
    have hroot : M.charpoly.IsRoot μ := Polynomial.isRoot_of_mem_roots hμ
    have hμ_le := hroot_bd μ hroot
    have htri : ‖(1 : ℂ)‖ - ‖μ‖ ≤ ‖1 - μ‖ := norm_sub_norm_le 1 μ
    rw [norm_one] at htri
    linarith
  have hprod_ge : ((M.charpoly.roots.map fun _ : ℂ ↦ (1 / 2 : ℝ)).prod) ≤
      (M.charpoly.roots.map fun μ : ℂ ↦ ‖1 - μ‖).prod := by
    have hin : ∀ x ∈ M.charpoly.roots, 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ ‖1 - x‖ := fun x hx ↦
      ⟨by norm_num, hfactor x hx⟩
    clear hsplits heq_prod heval1 hdet_eq hM_det hroot_bd hcard_roots hfactor
    generalize M.charpoly.roots = s at hin ⊢
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have ha := hin a (Multiset.mem_cons_self a s)
      have hs' := ih fun x hx ↦ hin x (Multiset.mem_cons_of_mem hx)
      exact mul_le_mul ha.2 hs' (Multiset.prod_nonneg fun y hy ↦ by
        obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hy; norm_num) (norm_nonneg _)
  have hpow : (M.charpoly.roots.map fun _ : ℂ ↦ (1 / 2 : ℝ)).prod =
      (1 / 2 : ℝ) ^ Fintype.card n := by
    rw [Multiset.map_const', Multiset.prod_replicate, hcard_roots]
  exact hpow ▸ hprod_ge

private lemma entry_norm_le_one_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℂ} (hS : S ∈ Matrix.unitaryGroup n ℂ) (i j : n) : ‖S i j‖ ≤ 1 := by
  have hmul : (star S * S) j j = 1 := by
    rw [Matrix.mem_unitaryGroup_iff'.mp hS, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hmul
  have hre := congrArg Complex.re hmul
  rw [Complex.re_sum, Complex.one_re] at hre
  have hterm : ∀ r : n, (star S j r * S r j).re = ‖S r j‖ ^ 2 := fun r ↦ by
    rw [Matrix.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  simp_rw [hterm] at hre
  have hsq : ‖S i j‖ ^ 2 ≤ 1 := by
    rw [← hre]
    exact Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖S r j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (S i j)]

/-- Uniform Jensen bound on the number of real zeros of `spectralDet (crystallineUnitary ℓ S)` in
every unit interval `[m - 1/2, m + 1/2]` when all `ℓ r > 0` and `S` is unitary. -/
theorem card_zeros_Icc_crystallineUnitary_le {n : Type*} [Fintype n] [DecidableEq n]
    {ℓ : n → ℝ} (hℓ : ∀ r : n, 0 < ℓ r)
    {S : Matrix n n ℂ} (hS : S ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros (crystallineUnitary ℓ S)) :
    ∃ N₀ : ℝ, 0 ≤ N₀ ∧ ∀ m : ℤ,
      ((finite_zeros_Icc_of_hasSimpleUnitZeros (contDiff_crystallineUnitary ℓ S)
        (crystallineUnitary_mem_unitaryGroup ℓ hS) hsimple
        ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset.card : ℝ) ≤ N₀ := by
  by_cases hn : IsEmpty n
  · refine ⟨0, le_rfl, fun m ↦ ?_⟩
    have hempty : (finite_zeros_Icc_of_hasSimpleUnitZeros (contDiff_crystallineUnitary ℓ S)
        (crystallineUnitary_mem_unitaryGroup ℓ hS) hsimple
        ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rw [Set.Finite.mem_toFinset] at hk
      have hdet1 : spectralDet (crystallineUnitary ℓ S) k = 1 := by
        rw [spectralDet_def]
        exact Matrix.det_eq_one_of_card_eq_zero Fintype.card_eq_zero
      rw [hk.2] at hdet1
      exact zero_ne_one hdet1
    rw [hempty]
    simp
  rw [not_isEmpty_iff] at hn
  let ℓ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ℓ
  let ℓ_max : ℝ := Finset.univ.sup' Finset.univ_nonempty ℓ
  have hℓ_min_pos : 0 < ℓ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ hℓ r
  have hℓ_min_le : ∀ r : n, ℓ_min ≤ ℓ r := fun r ↦ Finset.inf'_le ℓ (Finset.mem_univ r)
  have hℓ_le_max : ∀ r : n, ℓ r ≤ ℓ_max := fun r ↦ Finset.le_sup' ℓ (Finset.mem_univ r)
  let F : ℂ → ℂ := fun z ↦
    (Matrix.diagonal (fun r ↦ Complex.exp (Complex.I * z * (ℓ r : ℂ))) * S - 1).det
  have hF_real : ∀ k : ℝ, F (k : ℂ) = spectralDet (crystallineUnitary ℓ S) k := fun k ↦ by
    simp only [F, spectralDet_def, crystallineUnitary_def, crystallineDiag_def]
  have hF_analytic : AnalyticOnNhd ℂ F Set.univ := by
    have hsum_an : AnalyticOnNhd ℂ
        (∑ σ : Equiv.Perm n, fun z : ℂ ↦ (Equiv.Perm.sign σ : ℂ) * ∏ i : n,
          (Complex.exp (Complex.I * z * (ℓ (σ i) : ℂ)) * S (σ i) i -
            (if σ i = i then (1 : ℂ) else 0))) Set.univ := by
      refine Finset.analyticOnNhd_sum Finset.univ fun σ _ ↦ analyticOnNhd_const.mul ?_
      refine Finset.analyticOnNhd_fun_prod Finset.univ fun i _ ↦ ?_
      have hexp : AnalyticOnNhd ℂ
          (fun z : ℂ ↦ Complex.exp (Complex.I * z * (ℓ (σ i) : ℂ))) univ :=
        AnalyticOnNhd.cexp ((analyticOnNhd_const.mul analyticOnNhd_id).mul analyticOnNhd_const)
      exact (hexp.mul analyticOnNhd_const).sub analyticOnNhd_const
    have hF_eq : F = ∑ σ : Equiv.Perm n, fun z : ℂ ↦ (Equiv.Perm.sign σ : ℂ) * ∏ i : n,
        (Complex.exp (Complex.I * z * (ℓ (σ i) : ℂ)) * S (σ i) i -
          (if σ i = i then (1 : ℂ) else 0)) := funext fun z ↦ by
      dsimp only [F]
      rw [Matrix.det_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.one_apply]
    rw [hF_eq]
    exact hsum_an
  let Y : ℝ := Real.log 2 / ℓ_min
  have hY_pos : 0 < Y := div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hℓ_min_pos
  let r : ℝ := Y + 1 / 2
  let R : ℝ := Y + 1
  have hr_pos : 0 < r := by positivity
  have hr_lt_R : r < R := by dsimp [r, R]; linarith
  have hr_abs : |r| = r := abs_of_pos hr_pos
  have hR_abs : |R| = R := abs_of_pos (hr_pos.trans hr_lt_R)
  let M_bound : ℝ :=
    max 1 ((Fintype.card n).factorial *
      (Real.exp ((2 * Y + 1) * ℓ_max) + 1) ^ Fintype.card n)
  have hM_ge1 : 1 ≤ M_bound := le_max_left _ _
  let N₀ : ℝ := Real.log (M_bound / (1 / 2 : ℝ) ^ Fintype.card n) / Real.log (R / r)
  have hN₀_nn : 0 ≤ N₀ := by
    have hden_pos : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr_pos).mpr hr_lt_R)
    have hpow_le1 : (1 / 2 : ℝ) ^ Fintype.card n ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hnum_ge1 : 1 ≤ M_bound / (1 / 2 : ℝ) ^ Fintype.card n := by
      rw [one_le_div (by positivity)]
      exact hpow_le1.trans hM_ge1
    exact div_nonneg (Real.log_nonneg hnum_ge1) hden_pos.le
  refine ⟨N₀, hN₀_nn, fun m ↦ ?_⟩
  let c : ℂ := (m : ℂ) + Complex.I * (Y : ℂ)
  have hFc_ge : (1 / 2 : ℝ) ^ Fintype.card n ≤ ‖F c‖ := by
    refine norm_matrix_charpoly_eval_one_ge hS fun j ↦ ?_
    have hexp_n : ‖Complex.exp (Complex.I * c * (ℓ j : ℂ))‖ = Real.exp (-Y * ℓ j) := by
      have harg : Complex.I * c * (ℓ j : ℂ) =
          ((-Y * ℓ j : ℝ) : ℂ) + (((m : ℝ) * ℓ j : ℝ) : ℂ) * Complex.I := by
        dsimp only [c]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [harg, Complex.norm_exp]
      simp
    rw [hexp_n]
    have hle_log : -Y * ℓ j ≤ -Real.log 2 := by
      have h1 : Real.log 2 = Y * ℓ_min := by dsimp [Y]; field_simp [hℓ_min_pos.ne']
      have h2 : Y * ℓ_min ≤ Y * ℓ j := mul_le_mul_of_nonneg_left (hℓ_min_le j) hY_pos.le
      linarith
    calc Real.exp (-Y * ℓ j) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr hle_log
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have hFc_ne : F c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hFc_ge)
  have hF_sphere_bd : ∀ z ∈ Metric.sphere c |R|, ‖F z‖ ≤ M_bound := by
    intro z hz
    rw [Metric.mem_sphere, Complex.dist_eq, hR_abs] at hz
    have hzim : |z.im| ≤ 2 * Y + 1 := by
      have hzc_im : |z.im - c.im| ≤ R := (Complex.abs_im_le_norm (z - c)).trans hz.le
      have hcim : c.im = Y := by simp [c]
      rw [hcim] at hzc_im
      have htri := abs_sub_abs_le_abs_sub z.im Y
      rw [abs_of_pos hY_pos] at htri
      dsimp [R] at hzc_im
      linarith
    have hmat_entry : ∀ i j : n,
        ‖(Matrix.diagonal (fun r ↦ Complex.exp (Complex.I * z * (ℓ r : ℂ))) * S - 1) i j‖ ≤
          Real.exp ((2 * Y + 1) * ℓ_max) + 1 := fun i j ↦ by
      simp only [Matrix.sub_apply, Matrix.diagonal_mul]
      have h1 : ‖Complex.exp (Complex.I * z * (ℓ i : ℂ)) * S i j‖ ≤
          Real.exp ((2 * Y + 1) * ℓ_max) := by
        rw [norm_mul, Complex.norm_exp]
        have hre_eq : (Complex.I * z * (ℓ i : ℂ)).re = -z.im * ℓ i := by
          simp [Complex.mul_re]
        have hre_le : -z.im * ℓ i ≤ (2 * Y + 1) * ℓ_max := by
          have h1 : -z.im ≤ |z.im| := neg_le_abs z.im
          calc -z.im * ℓ i ≤ |z.im| * ℓ i := mul_le_mul_of_nonneg_right h1 (hℓ i).le
            _ ≤ (2 * Y + 1) * ℓ i := mul_le_mul_of_nonneg_right hzim (hℓ i).le
            _ ≤ (2 * Y + 1) * ℓ_max :=
              mul_le_mul_of_nonneg_left (hℓ_le_max i) (by linarith [hY_pos])
        calc Real.exp (Complex.I * z * (ℓ i : ℂ)).re * ‖S i j‖
            ≤ Real.exp ((2 * Y + 1) * ℓ_max) * 1 := mul_le_mul
              (Real.exp_le_exp.mpr (hre_eq ▸ hre_le)) (entry_norm_le_one_of_unitary hS i j)
              (norm_nonneg _) (Real.exp_pos _).le
          _ = Real.exp ((2 * Y + 1) * ℓ_max) := mul_one _
      have hone : ‖(1 : Matrix n n ℂ) i j‖ ≤ 1 := by
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.one_apply_ne hij]
      exact (norm_sub_le _ _).trans (add_le_add h1 hone)
    dsimp only [F]
    rw [Matrix.det_apply]
    refine ((norm_sum_le _ _).trans ?_).trans (le_max_right 1 _)
    have hperm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm n)),
        ‖Equiv.Perm.sign σ • ∏ i : n,
          (Matrix.diagonal (fun r ↦ Complex.exp (Complex.I * z * (ℓ r : ℂ))) * S - 1) (σ i) i‖ ≤
          (Real.exp ((2 * Y + 1) * ℓ_max) + 1) ^ Fintype.card n := fun σ _ ↦ by
      have hsign_norm : ‖(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [Units.smul_def, zsmul_eq_mul, norm_mul, hsign_norm, one_mul, norm_prod]
      calc ∏ i : n, ‖(Matrix.diagonal (fun r ↦ Complex.exp (Complex.I * z * (ℓ r : ℂ))) *
              S - 1) (σ i) i‖
          ≤ ∏ _i : n, (Real.exp ((2 * Y + 1) * ℓ_max) + 1) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hmat_entry (σ i) i
        _ = (Real.exp ((2 * Y + 1) * ℓ_max) + 1) ^ Fintype.card n := by
            rw [Finset.prod_const, Finset.card_univ]
    refine (Finset.sum_le_sum hperm).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
  have hjensen :=
    (hF_analytic.mono (Set.subset_univ _)).sum_divisor_le
      (by rw [hr_abs]; exact hr_pos)
      (by rw [hr_abs, hR_abs]; exact hr_lt_R)
      hM_ge1 hFc_ne hF_sphere_bd
  have hjensen_N₀ :
      ((∑ᶠ u, MeromorphicOn.divisor F (Metric.closedBall c |r|) u : ℤ) : ℝ) ≤ N₀ := by
    refine hjensen.trans (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_)
      (Real.log_pos ((one_lt_div hr_pos).mpr hr_lt_R)).le)
    exact div_le_div_of_nonneg_left (by linarith [hM_ge1]) (by positivity) hFc_ge
  let Z := (finite_zeros_Icc_of_hasSimpleUnitZeros (contDiff_crystallineUnitary ℓ S)
    (crystallineUnitary_mem_unitaryGroup ℓ hS) hsimple ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset
  have hord_ne_top : ∀ u : ℂ, analyticOrderAt F u ≠ ⊤ := fun u ↦ by
    have hne_c : analyticOrderAt F c ≠ ⊤ := by
      rw [(hF_analytic c (Set.mem_univ c)).analyticOrderAt_eq_zero.mpr hFc_ne]
      exact WithTop.zero_ne_top
    exact (hF_analytic.exists_analyticOrderAt_ne_top_iff_forall isConnected_univ).mp
      ⟨⟨c, Set.mem_univ c⟩, hne_c⟩ ⟨u, Set.mem_univ u⟩
  have hZ_mem_ball : ∀ k₀ ∈ Z, (k₀ : ℂ) ∈ Metric.closedBall c |r| := fun k₀ hk₀ ↦ by
    rw [Set.Finite.mem_toFinset] at hk₀
    rw [Metric.mem_closedBall, Complex.dist_eq, hr_abs]
    have hdiff : |(k₀ : ℝ) - (m : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hk₀.1.1],
      by linarith [hk₀.1.2]⟩
    have hsq_le : ‖(k₀ : ℂ) - c‖ ^ 2 ≤ r ^ 2 := by
      have heq : (k₀ : ℂ) - c = (((k₀ - m : ℝ) : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I) := by
        dsimp only [c]; push_cast; ring
      rw [heq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
      have hd2 : (k₀ - m) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs (k₀ - m)]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      dsimp only [r]
      nlinarith [hY_pos]
    nlinarith [norm_nonneg ((k₀ : ℂ) - c), hr_pos]
  have hdiv_ge1 : ∀ k₀ ∈ Z, (1 : ℤ) ≤ MeromorphicOn.divisor F (Metric.closedBall c |r|) (k₀ : ℂ) :=
    fun k₀ hk₀ ↦ by
      have hk₀_det : spectralDet (crystallineUnitary ℓ S) k₀ = 0 :=
        (Set.Finite.mem_toFinset _ |>.mp hk₀).2
      have hFu : F (k₀ : ℂ) = 0 := by rw [hF_real k₀, hk₀_det]
      have hF_an : AnalyticOnNhd ℂ F (Metric.closedBall c |r|) :=
        hF_analytic.mono (Set.subset_univ _)
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hF_an (hZ_mem_ball k₀ hk₀)]
      have hord_ne0 : analyticOrderAt F (k₀ : ℂ) ≠ 0 :=
        (hF_analytic (k₀ : ℂ) (Set.mem_univ _)).analyticOrderAt_ne_zero.mpr hFu
      have hne_top := hord_ne_top (k₀ : ℂ)
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hord_ne0 (by rw [← hk, hk0]; rfl)
      rw [← hk]
      simp only [ENat.map_natCast, WithTop.untop₀_coe]
      exact_mod_cast hk_pos
  have hD_fin : (MeromorphicOn.divisor F (Metric.closedBall c |r|)).support.Finite :=
    (MeromorphicOn.divisor F (Metric.closedBall c |r|)).finiteSupport (isCompact_closedBall c |r|)
  have hD_nn : ∀ u : ℂ, 0 ≤ MeromorphicOn.divisor F (Metric.closedBall c |r|) u :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hF_analytic.mono (Set.subset_univ _))
  have hcard_int : (Z.card : ℤ) ≤ ∑ᶠ u, MeromorphicOn.divisor F (Metric.closedBall c |r|) u := by
    have hsub : Z.image (Complex.ofReal : ℝ → ℂ) ⊆ hD_fin.toFinset := by
      intro u hu
      rw [Finset.mem_image] at hu
      obtain ⟨k₀, hk₀, rfl⟩ := hu
      rw [Set.Finite.mem_toFinset, Function.mem_support]
      have := hdiv_ge1 k₀ hk₀
      omega
    have hcard_img : (Z.image (Complex.ofReal : ℝ → ℂ)).card = Z.card :=
      Finset.card_image_of_injective Z Complex.ofReal_injective
    calc (Z.card : ℤ) = ∑ _u ∈ Z.image (Complex.ofReal : ℝ → ℂ), (1 : ℤ) := by
          simp [hcard_img]
      _ ≤ ∑ u ∈ Z.image (Complex.ofReal : ℝ → ℂ),
            MeromorphicOn.divisor F (Metric.closedBall c |r|) u := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp hu
          exact hdiv_ge1 k₀ hk₀
      _ ≤ ∑ u ∈ hD_fin.toFinset, MeromorphicOn.divisor F (Metric.closedBall c |r|) u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ hD_nn u
      _ = ∑ᶠ u, MeromorphicOn.divisor F (Metric.closedBall c |r|) u := by
          rw [finsum_eq_sum_of_support_subset _ fun u hu ↦ hD_fin.mem_toFinset.mpr hu]
  exact le_trans (by exact_mod_cast hcard_int) hjensen_N₀

/-- Uniform degree-`0` `Icc` polynomial-growth bound on the spectral point-mass weights of
`crystallineUnitary ℓ S` against any unitary matrix `A` when all `ℓ r > 0`. -/
theorem crystalline_polyGrowth_Icc {n : Type*} [Fintype n] [DecidableEq n]
    {ℓ : n → ℝ} (hℓ : ∀ r : n, 0 < ℓ r)
    {S A : Matrix n n ℂ} (hS : S ∈ Matrix.unitaryGroup n ℂ) (hA : A ∈ Matrix.unitaryGroup n ℂ)
    (hsimple : HasSimpleUnitZeros (crystallineUnitary ℓ S)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℤ,
      ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros (contDiff_crystallineUnitary ℓ S)
        (crystallineUnitary_mem_unitaryGroup ℓ hS) hsimple
        ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset,
        ‖fixedRayleigh (crystallineUnitary ℓ S k₀) A /
          (‖eigenvalueSpeed (crystallineUnitary ℓ S) k₀‖ : ℂ)‖ ≤
          C * (1 + |(m : ℝ)|) ^ (0 : ℕ) := by
  by_cases hn : IsEmpty n
  · refine ⟨0, le_rfl, fun m ↦ ?_⟩
    have hempty : (finite_zeros_Icc_of_hasSimpleUnitZeros (contDiff_crystallineUnitary ℓ S)
        (crystallineUnitary_mem_unitaryGroup ℓ hS) hsimple
        ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      rw [Set.Finite.mem_toFinset] at hk
      have hdet1 : spectralDet (crystallineUnitary ℓ S) k = 1 := by
        rw [spectralDet_def]
        exact Matrix.det_eq_one_of_card_eq_zero Fintype.card_eq_zero
      rw [hk.2] at hdet1
      exact zero_ne_one hdet1
    rw [hempty]
    simp
  rw [not_isEmpty_iff] at hn
  let ℓ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ℓ
  have hℓ_min_pos : 0 < ℓ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ hℓ r
  obtain ⟨N₀, hN₀_nn, hcard⟩ := card_zeros_Icc_crystallineUnitary_le hℓ hS hsimple
  refine ⟨N₀ / ℓ_min, div_nonneg hN₀_nn hℓ_min_pos.le, fun m ↦ ?_⟩
  have hterm : ∀ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros (contDiff_crystallineUnitary ℓ S)
      (crystallineUnitary_mem_unitaryGroup ℓ hS) hsimple
      ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset,
      ‖fixedRayleigh (crystallineUnitary ℓ S k₀) A /
        (‖eigenvalueSpeed (crystallineUnitary ℓ S) k₀‖ : ℂ)‖ ≤ 1 / ℓ_min := fun k₀ hk₀ ↦ by
    have hk₀_det : spectralDet (crystallineUnitary ℓ S) k₀ = 0 :=
      (Set.Finite.mem_toFinset _ |>.mp hk₀).2
    have hUdiff : open scoped Matrix.Norms.Elementwise in
        DifferentiableAt ℝ (crystallineUnitary ℓ S) k₀ := by
      open scoped Matrix.Norms.Elementwise in
      exact (contDiff_crystallineUnitary ℓ S).differentiable (by simp) k₀
    have hderiv0 := (hasSimpleUnitZeros_iff _).mp hsimple k₀ hk₀_det
    have hnum := norm_fixedRayleigh_le_one_of_unitary
      (crystallineUnitary_mem_unitaryGroup ℓ hS k₀) hA hUdiff hk₀_det hderiv0
    have hden := min_ell_le_norm_eigenvalueSpeed_crystalline hℓ hS hk₀_det hderiv0
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_le_div₀ zero_le_one hnum (by positivity) hden
  calc ∑ k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros (contDiff_crystallineUnitary ℓ S)
          (crystallineUnitary_mem_unitaryGroup ℓ hS) hsimple
          ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset,
        ‖fixedRayleigh (crystallineUnitary ℓ S k₀) A /
          (‖eigenvalueSpeed (crystallineUnitary ℓ S) k₀‖ : ℂ)‖
      ≤ ∑ _k₀ ∈ (finite_zeros_Icc_of_hasSimpleUnitZeros (contDiff_crystallineUnitary ℓ S)
            (crystallineUnitary_mem_unitaryGroup ℓ hS) hsimple
            ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset, (1 / ℓ_min) :=
          Finset.sum_le_sum hterm
    _ = ((finite_zeros_Icc_of_hasSimpleUnitZeros (contDiff_crystallineUnitary ℓ S)
          (crystallineUnitary_mem_unitaryGroup ℓ hS) hsimple
          ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)).toFinset.card : ℝ) * (1 / ℓ_min) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N₀ * (1 / ℓ_min) := mul_le_mul_of_nonneg_right (hcard m) (by positivity)
    _ = (N₀ / ℓ_min) * (1 + |(m : ℝ)|) ^ (0 : ℕ) := by simp [div_eq_mul_inv]

end CrystallinePolyGrowth

end Papers.arxiv_2505_14947

end

end
