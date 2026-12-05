module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Adrian Pacheco-Pozo,
   Agnieszka Wyłomańska, Krzysztof Burnecki, Diego Krapf, "Two-dimensional fractional Brownian
   motion: Analysis in time and frequency domains", arXiv:2509.07537,
   https://arxiv.org/abs/2509.07537, DOI: https://doi.org/10.1088/1751-8121/ae59d1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07537.Increments

import Papers.arxiv_2509_07537.FourierIntegrals
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Moments.Covariance

/-!
# Increment Process Power Spectral Density Matrix (Theorem 3) and Spectral Erratum Witness

Formalizes Section 4.1 (`thm:spectral_vfbm_inc`, Eqs. 20–21, Remark 5, Appendix D Fourier moment
derivation, zero-frequency `f → 0⁺` and `f → 0⁻` asymptotics) for causal and well-balanced 2D
fractional Brownian motion, together with the `cWBPaper` off-diagonal spectral moment discrepancy
witness, all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_07537

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

private lemma mem_Ioo_if {H₁ H₂ : ℝ} (h₁ : H₁ ∈ Ioo (0 : ℝ) 1) (h₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (i : Fin 2) : (if i = 0 then H₁ else H₂) ∈ Ioo (0 : ℝ) 1 := by fin_cases i <;> simpa

private lemma star_ofReal' (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

/-! ### 1. Increment Spectral Density Definitions and Matrix Equivalence (Eqs. 20–21) -/

/-- Guarded Fourier-alias summand at index `n : ℤ` in the increment spectral density (Eq. 21). -/
noncomputable def spectralIncTerm (C : Fin 2 → Fin 2 → ℂ) (H₁ H₂ : ℝ)
    (j k : Fin 2) (f : ℝ) (n : ℤ) : ℂ :=
  let Hj := if j = 0 then H₁ else H₂; let Hk := if k = 0 then H₁ else H₂
  let u : ℝ := f + 2 * Real.pi * (n : ℝ)
  if u = 0 then 0 else if 0 < u then ((u ^ (1 - Hj - Hk) / u ^ 2 : ℝ) : ℂ) * C j k
  else (((-u) ^ (1 - Hj - Hk) / u ^ 2 : ℝ) : ℂ) * star (C j k)

theorem spectralIncTerm_def (C : Fin 2 → Fin 2 → ℂ) (H₁ H₂ : ℝ) (j k : Fin 2) (f : ℝ) :
    spectralIncTerm C H₁ H₂ j k f = fun n : ℤ ↦
      let Hj := if j = 0 then H₁ else H₂; let Hk := if k = 0 then H₁ else H₂
      let u : ℝ := f + 2 * Real.pi * (n : ℝ)
      if u = 0 then 0 else if 0 < u then ((u ^ (1 - Hj - Hk) / u ^ 2 : ℝ) : ℂ) * C j k
      else (((-u) ^ (1 - Hj - Hk) / u ^ 2 : ℝ) : ℂ) * star (C j k) := by rfl

@[simp] theorem spectralIncTerm_apply (C : Fin 2 → Fin 2 → ℂ) (H₁ H₂ : ℝ)
    (j k : Fin 2) (f : ℝ) (n : ℤ) :
    spectralIncTerm C H₁ H₂ j k f n =
      let Hj := if j = 0 then H₁ else H₂; let Hk := if k = 0 then H₁ else H₂
      let u : ℝ := f + 2 * Real.pi * (n : ℝ)
      if u = 0 then 0 else if 0 < u then ((u ^ (1 - Hj - Hk) / u ^ 2 : ℝ) : ℂ) * C j k
      else (((-u) ^ (1 - Hj - Hk) / u ^ 2 : ℝ) : ℂ) * star (C j k) := by rfl

/-- Scalar increment power spectral density `⟨S^Δ_{jk}(f)⟩` (Eq. 21). -/
noncomputable def spectralInc (C : Fin 2 → Fin 2 → ℂ) (H₁ H₂ : ℝ)
    (j k : Fin 2) (f : ℝ) : ℂ :=
  (((‖1 - Complex.exp (-Complex.I * (f : ℂ))‖ ^ 2 : ℝ) : ℂ)) *
    ∑' n : ℤ, spectralIncTerm C H₁ H₂ j k f n

theorem spectralInc_def (C : Fin 2 → Fin 2 → ℂ) (H₁ H₂ : ℝ) (j k : Fin 2) :
    spectralInc C H₁ H₂ j k = fun f : ℝ ↦
      (((‖1 - Complex.exp (-Complex.I * (f : ℂ))‖ ^ 2 : ℝ) : ℂ)) *
        ∑' n : ℤ, spectralIncTerm C H₁ H₂ j k f n := by rfl

@[simp] theorem spectralInc_apply (C : Fin 2 → Fin 2 → ℂ) (H₁ H₂ : ℝ) (j k : Fin 2) (f : ℝ) :
    spectralInc C H₁ H₂ j k f =
      (((‖1 - Complex.exp (-Complex.I * (f : ℂ))‖ ^ 2 : ℝ) : ℂ)) *
        ∑' n : ℤ, spectralIncTerm C H₁ H₂ j k f n := by rfl

private noncomputable def spectralIncMatrixTerm (C : Matrix (Fin 2) (Fin 2) ℂ) (H₁ H₂ f : ℝ)
    (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(H₁ - 1 / 2 : ℝ), (H₂ - 1 / 2 : ℝ)]
  let u : ℝ := f + 2 * Real.pi * (n : ℝ)
  let posMat := Matrix.diagonal fun i ↦ if 0 < u then ((u ^ (-D i i) : ℝ) : ℂ) else 0
  let negMat := Matrix.diagonal fun i ↦ if u < 0 then (((-u) ^ (-D i i) : ℝ) : ℂ) else 0
  if u = 0 then 0 else ((u ^ 2 : ℝ) : ℂ)⁻¹ •
    (posMat * C * posMat + negMat * (Matrix.of fun j k ↦ star (C j k)) * negMat)

/-- Matrix increment power spectral density `⟨S^Δ(f)⟩` (Eq. 20). -/
noncomputable def spectralIncMatrix (C : Matrix (Fin 2) (Fin 2) ℂ) (H₁ H₂ f : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (((‖1 - Complex.exp (-Complex.I * (f : ℂ))‖ ^ 2 : ℝ) : ℂ)) •
    ∑' n : ℤ, spectralIncMatrixTerm C H₁ H₂ f n

theorem spectralIncMatrix_def (C : Matrix (Fin 2) (Fin 2) ℂ) (H₁ H₂ : ℝ) :
    spectralIncMatrix C H₁ H₂ = fun f : ℝ ↦
      let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(H₁ - 1 / 2 : ℝ), (H₂ - 1 / 2 : ℝ)]
      (((‖1 - Complex.exp (-Complex.I * (f : ℂ))‖ ^ 2 : ℝ) : ℂ)) • ∑' n : ℤ,
        let u : ℝ := f + 2 * Real.pi * (n : ℝ)
        let posMat := Matrix.diagonal fun i ↦ if 0 < u then ((u ^ (-D i i) : ℝ) : ℂ) else 0
        let negMat := Matrix.diagonal fun i ↦ if u < 0 then (((-u) ^ (-D i i) : ℝ) : ℂ) else 0
        if u = 0 then 0 else ((u ^ 2 : ℝ) : ℂ)⁻¹ •
          (posMat * C * posMat + negMat * (Matrix.of fun j k ↦ star (C j k)) * negMat) := by rfl

@[simp] theorem spectralIncMatrix_apply (C : Matrix (Fin 2) (Fin 2) ℂ) (H₁ H₂ f : ℝ) :
    spectralIncMatrix C H₁ H₂ f =
      let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(H₁ - 1 / 2 : ℝ), (H₂ - 1 / 2 : ℝ)]
      (((‖1 - Complex.exp (-Complex.I * (f : ℂ))‖ ^ 2 : ℝ) : ℂ)) • ∑' n : ℤ,
        let u : ℝ := f + 2 * Real.pi * (n : ℝ)
        let posMat := Matrix.diagonal fun i ↦ if 0 < u then ((u ^ (-D i i) : ℝ) : ℂ) else 0
        let negMat := Matrix.diagonal fun i ↦ if u < 0 then (((-u) ^ (-D i i) : ℝ) : ℂ) else 0
        if u = 0 then 0 else ((u ^ 2 : ℝ) : ℂ)⁻¹ •
          (posMat * C * posMat + negMat * (Matrix.of fun j k ↦ star (C j k)) * negMat) := by rfl

private lemma spectralIncMatrixTerm_entry (C : Matrix (Fin 2) (Fin 2) ℂ) (H₁ H₂ f : ℝ)
    (n : ℤ) (j k : Fin 2) :
    spectralIncMatrixTerm C H₁ H₂ f n j k = spectralIncTerm (fun a b ↦ C a b) H₁ H₂ j k f n := by
  dsimp only [spectralIncMatrixTerm]; rw [spectralIncTerm_apply]; dsimp only
  set u : ℝ := f + 2 * Real.pi * (n : ℝ)
  set D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(H₁ - 1 / 2 : ℝ), (H₂ - 1 / 2 : ℝ)]
  have hD (i : Fin 2) : -D i i = -(if i = 0 then H₁ else H₂) + 1 / 2 := by
    fin_cases i <;> simp [D] <;> ring
  have hmul {x : ℝ} (hx : 0 < x) (z : ℂ) :
      ((u ^ 2 : ℝ) : ℂ)⁻¹ * (((x ^ (-D j j) : ℝ) : ℂ) * z * ((x ^ (-D k k) : ℝ) : ℂ)) =
        ((x ^ (1 - (if j = 0 then H₁ else H₂) - (if k = 0 then H₁ else H₂)) / u ^ 2 : ℝ) : ℂ) *
          z := by
    rw [show x ^ (-D j j) * x ^ (-D k k) =
        x ^ (1 - (if j = 0 then H₁ else H₂) - (if k = 0 then H₁ else H₂)) by
      rw [← Real.rpow_add hx, hD j, hD k]; congr 1; ring |>.symm]
    push_cast [Complex.ofReal_inv, Complex.ofReal_div]; ring
  by_cases hu0 : u = 0
  · simp [hu0]
  · simp only [hu0, ↓reduceIte, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.of_apply, smul_eq_mul]
    rcases lt_or_gt_of_ne hu0 with h | h <;>
      simp only [h, not_lt.mpr h.le, ↓reduceIte, zero_mul, mul_zero, zero_add, add_zero]
    · exact hmul (neg_pos.mpr h) (star (C j k))
    · exact hmul h (C j k)

private lemma norm_spectralIncTerm_le_pi (C : Fin 2 → Fin 2 → ℂ) {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (j k : Fin 2)
    {f : ℝ} {n : ℤ} (hn : n ≠ 0) (hf : |f| ≤ Real.pi * |(n : ℝ)|) :
    let Hj := if j = 0 then H₁ else H₂; let Hk := if k = 0 then H₁ else H₂
    ‖spectralIncTerm C H₁ H₂ j k f n‖ ≤
      (‖C j k‖ * Real.pi ^ (-(Hj + Hk + 1))) * (|(n : ℝ)| ^ (Hj + Hk + 1))⁻¹ := by
  dsimp only; set Hj := if j = 0 then H₁ else H₂; set Hk := if k = 0 then H₁ else H₂
  have hHj := (mem_Ioo_if hH₁ hH₂ j).1; have hHk := (mem_Ioo_if hH₁ hH₂ k).1
  have hn_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hpi_le : Real.pi * |(n : ℝ)| ≤ |f + 2 * Real.pi * (n : ℝ)| := by
    have htri := abs_sub_abs_le_abs_sub (2 * Real.pi * (n : ℝ)) (-f)
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos, abs_neg,
      sub_neg_eq_add, add_comm] at htri; linarith
  set u : ℝ := f + 2 * Real.pi * (n : ℝ)
  have hu_ne : u ≠ 0 := fun h ↦ by rw [h, abs_zero] at hpi_le; linarith [mul_pos Real.pi_pos hn_pos]
  have hpow {x : ℝ} (hx : 0 < x) : |x ^ (1 - Hj - Hk) / x ^ 2| = x ^ (-(Hj + Hk + 1)) := by
    rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg hx.le _) (sq_nonneg x)),
      show x ^ 2 = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hx]; congr 1; ring
  have hnorm_le : ‖spectralIncTerm C H₁ H₂ j k f n‖ ≤ ‖C j k‖ * |u| ^ (-(Hj + Hk + 1)) := by
    rw [spectralIncTerm_apply]; dsimp only
    change ‖if u = 0 then (0 : ℂ) else if 0 < u then ((u ^ (1 - Hj - Hk) / u ^ 2 : ℝ) : ℂ) * C j k
      else (((-u) ^ (1 - Hj - Hk) / u ^ 2 : ℝ) : ℂ) * star (C j k)‖ ≤ _
    rcases lt_or_gt_of_ne hu_ne with h | h
    · simp only [hu_ne, not_lt.mpr h.le, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_star]
      rw [show u ^ 2 = (-u) ^ 2 by ring, hpow (neg_pos.mpr h), abs_of_neg h, mul_comm]
    · simp only [hu_ne, h, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [hpow h, abs_of_pos h, mul_comm]
  have hr := Real.rpow_le_rpow_of_nonpos (mul_pos Real.pi_pos hn_pos) hpi_le
    (by linarith : -(Hj + Hk + 1) ≤ 0)
  rw [Real.mul_rpow Real.pi_pos.le hn_pos.le, Real.rpow_neg hn_pos.le] at hr
  exact hnorm_le.trans ((mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans_eq (by ring))

theorem summable_norm_spectralIncTerm (C : Fin 2 → Fin 2 → ℂ) {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (j k : Fin 2) (f : ℝ) :
    Summable fun n : ℤ ↦ ‖spectralIncTerm C H₁ H₂ j k f n‖ := by
  set Hj := if j = 0 then H₁ else H₂; set Hk := if k = 0 then H₁ else H₂
  have hHj := (mem_Ioo_if hH₁ hH₂ j).1; have hHk := (mem_Ioo_if hH₁ hH₂ k).1
  let N : ℕ := Nat.ceil (|f| / Real.pi) + 1
  have hpiN : |f| ≤ Real.pi * (N : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ Real.pi_pos).mp ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  have hhalf (sgn : ℤ) (hs : sgn = 1 ∨ sgn = -1) :
      Summable fun n : ℕ ↦ ‖spectralIncTerm C H₁ H₂ j k f ((n : ℤ) * sgn)‖ := by
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (((summable_nat_add_iff N).mpr
        ((Real.summable_nat_rpow_inv (p := Hj + Hk + 1)).mpr (by linarith))).mul_left
        (‖C j k‖ * Real.pi ^ (-(Hj + Hk + 1))))
    have hmn_nz : ((m + N : ℕ) : ℤ) * sgn ≠ 0 := by rcases hs with rfl | rfl <;> omega
    have hmn_abs : |((((m + N : ℕ) : ℤ) * sgn : ℤ) : ℝ)| = ((m + N : ℕ) : ℝ) := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      rcases hs with rfl | rfl <;> simp
    have hf_le : |f| ≤ Real.pi * |((((m + N : ℕ) : ℤ) * sgn : ℤ) : ℝ)| := by
      rw [hmn_abs]; exact hpiN.trans (mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.le_add_left N m) Real.pi_pos.le)
    have h := norm_spectralIncTerm_le_pi C hH₁ hH₂ j k hmn_nz hf_le
    dsimp only at h
    rw [hmn_abs] at h
    exact h
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨by simpa using hhalf 1 (Or.inl rfl), by simpa using hhalf (-1) (Or.inr rfl)⟩

theorem summable_spectralIncTerm (C : Fin 2 → Fin 2 → ℂ) {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (j k : Fin 2) (f : ℝ) :
    Summable (spectralIncTerm C H₁ H₂ j k f) :=
  (summable_norm_spectralIncTerm C hH₁ hH₂ j k f).of_norm

theorem spectralIncMatrix_entry_eq_spectralInc (C : Matrix (Fin 2) (Fin 2) ℂ) {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (j k : Fin 2) (f : ℝ) :
    spectralIncMatrix C H₁ H₂ f j k = spectralInc (fun a b ↦ C a b) H₁ H₂ j k f := by
  change ((((‖1 - Complex.exp (-Complex.I * (f : ℂ))‖ ^ 2 : ℝ) : ℂ)) •
    ∑' n : ℤ, spectralIncMatrixTerm C H₁ H₂ f n) j k = _
  rw [spectralInc_apply, Matrix.smul_apply, smul_eq_mul]; congr 1
  have hM : Summable (spectralIncMatrixTerm C H₁ H₂ f) := Pi.summable.mpr fun a ↦
    Pi.summable.mpr fun b ↦ by
      simpa only [spectralIncMatrixTerm_entry] using
        summable_spectralIncTerm (fun x y ↦ C x y) hH₁ hH₂ a b f
  let eval : Matrix (Fin 2) (Fin 2) ℂ →+ ℂ :=
    { toFun := fun A ↦ A j k, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change eval (∑' n : ℤ, spectralIncMatrixTerm C H₁ H₂ f n) = _
  rw [← (hM.hasSum.map eval (continuous_id.matrix_elem j k)).tsum_eq]
  exact tsum_congr fun n ↦ spectralIncMatrixTerm_entry C H₁ H₂ f n j k

/-! ### 2. Periodicity, Zeroes, Hermitian Symmetry, and Remark 5 -/

theorem spectralInc_zero_of_two_pi_int (C : Fin 2 → Fin 2 → ℂ) (H₁ H₂ : ℝ)
    (j k : Fin 2) (n : ℤ) :
    spectralInc C H₁ H₂ j k (2 * Real.pi * (n : ℝ)) = 0 := by
  rw [spectralInc_apply, show -Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) =
      ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I (-n), sub_self, norm_zero]
  simp

theorem spectralInc_zero (C : Fin 2 → Fin 2 → ℂ) (H₁ H₂ : ℝ) (j k : Fin 2) :
    spectralInc C H₁ H₂ j k 0 = 0 := by
  simpa only [Int.cast_zero, mul_zero] using spectralInc_zero_of_two_pi_int C H₁ H₂ j k 0

theorem spectralInc_periodic (C : Fin 2 → Fin 2 → ℂ) (H₁ H₂ : ℝ) (j k : Fin 2) (f : ℝ) :
    spectralInc C H₁ H₂ j k (f + 2 * Real.pi) = spectralInc C H₁ H₂ j k f := by
  rw [spectralInc_apply, spectralInc_apply, show -Complex.I * ((f + 2 * Real.pi : ℝ) : ℂ) =
      -Complex.I * (f : ℂ) + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-1), mul_one]
  congr 1; rw [← (Equiv.subRight (1 : ℤ)).tsum_eq]; refine tsum_congr fun n ↦ ?_
  simp only [Equiv.subRight_apply, spectralIncTerm_apply]
  rw [show f + 2 * Real.pi + 2 * Real.pi * ((n - 1 : ℤ) : ℝ) = f + 2 * Real.pi * (n : ℝ) by
    push_cast; ring]

theorem spectralInc_hermitian {C : Fin 2 → Fin 2 → ℂ} (hC : ∀ a b, star (C a b) = C b a)
    (H₁ H₂ : ℝ) (j k : Fin 2) (f : ℝ) :
    star (spectralInc C H₁ H₂ j k f) = spectralInc C H₁ H₂ k j f := by
  rw [spectralInc_apply, spectralInc_apply, star_mul', star_ofReal', tsum_star]
  refine congr_arg _ (tsum_congr fun n ↦ ?_)
  rw [spectralIncTerm_apply, spectralIncTerm_apply]; dsimp only
  have hexp : 1 - (if j = 0 then H₁ else H₂) - (if k = 0 then H₁ else H₂) =
      1 - (if k = 0 then H₁ else H₂) - (if j = 0 then H₁ else H₂) := by ring
  by_cases hu0 : f + 2 * Real.pi * (n : ℝ) = 0
  · simp [hu0]
  · rcases lt_or_gt_of_ne hu0 with h | h <;>
      simp [hu0, h, not_lt.mpr h.le, star_ofReal', hC j k, hC k j, hexp]

theorem spectralInc_cCausal_hermitian (H₁ H₂ σ₁ σ₂ ρ : ℝ) (j k : Fin 2) (f : ℝ) :
    star (spectralInc (cCausal H₁ H₂ σ₁ σ₂ ρ) H₁ H₂ j k f) =
      spectralInc (cCausal H₁ H₂ σ₁ σ₂ ρ) H₁ H₂ k j f :=
  spectralInc_hermitian (cCausal_hermitian H₁ H₂ σ₁ σ₂ ρ) H₁ H₂ j k f

theorem spectralInc_cWB_hermitian (H₁ H₂ σ₁ σ₂ ρ : ℝ) (j k : Fin 2) (f : ℝ) :
    star (spectralInc (cWB H₁ H₂ σ₁ σ₂ ρ) H₁ H₂ j k f) =
      spectralInc (cWB H₁ H₂ σ₁ σ₂ ρ) H₁ H₂ k j f :=
  spectralInc_hermitian (cWB_hermitian H₁ H₂ σ₁ σ₂ ρ) H₁ H₂ j k f

/-- **Remark 5 (General diagonal reality and nonnegativity)**: whenever `C a a` is real and
nonnegative, the diagonal increment spectral density `⟨S^Δ_{jj}(f)⟩` is real and nonnegative. -/
theorem spectralInc_diag_real_nonneg {C : Fin 2 → Fin 2 → ℂ}
    (hC : ∀ a, (C a a).im = 0 ∧ 0 ≤ (C a a).re) (H₁ H₂ : ℝ) (j : Fin 2) (f : ℝ) :
    (spectralInc C H₁ H₂ j j f).im = 0 ∧ 0 ≤ (spectralInc C H₁ H₂ j j f).re := by
  let Hj := if j = 0 then H₁ else H₂
  let r : ℤ → ℝ := fun n ↦ let u : ℝ := f + 2 * Real.pi * (n : ℝ)
    if u = 0 then 0 else (|u| ^ (1 - Hj - Hj) / u ^ 2) * (C j j).re
  have hCjj : C j j = ((C j j).re : ℂ) := by apply Complex.ext <;> simp [(hC j).1]
  have hr_eq (n : ℤ) : spectralIncTerm C H₁ H₂ j j f n = (r n : ℂ) := by
    rw [spectralIncTerm_apply]; dsimp only [r, Hj]
    by_cases hu0 : f + 2 * Real.pi * (n : ℝ) = 0
    · simp [hu0]
    · rcases lt_or_gt_of_ne hu0 with h | h
      · simp only [hu0, not_lt.mpr h.le, ↓reduceIte, abs_of_neg h]
        conv_lhs => rw [hCjj, star_ofReal', ← Complex.ofReal_mul]
      · simp only [hu0, h, ↓reduceIte, abs_of_pos h]
        conv_lhs => rw [hCjj, ← Complex.ofReal_mul]
  have hS : spectralInc C H₁ H₂ j j f =
      (((‖1 - Complex.exp (-Complex.I * (f : ℂ))‖ ^ 2 * ∑' n : ℤ, r n : ℝ) : ℂ)) := by
    rw [spectralInc_apply, funext hr_eq, ← Complex.ofReal_tsum r]; push_cast; rfl
  rw [hS, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, mul_nonneg (sq_nonneg _) (tsum_nonneg fun n ↦ ?_)⟩
  dsimp only [r]; split_ifs
  · exact le_rfl
  · exact mul_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)) (hC j).2

/-- **Remark 5 (Causal diagonal reality and nonnegativity)**. -/
theorem spectralInc_cCausal_diag_real_nonneg {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (σ₁ σ₂ ρ : ℝ) (j : Fin 2) (f : ℝ) :
    (spectralInc (cCausal H₁ H₂ σ₁ σ₂ ρ) H₁ H₂ j j f).im = 0 ∧
      0 ≤ (spectralInc (cCausal H₁ H₂ σ₁ σ₂ ρ) H₁ H₂ j j f).re :=
  spectralInc_diag_real_nonneg (fun a ↦ ⟨by simp [cCausal_diag], by
    have := causalConstSq_pos hH₁; have := causalConstSq_pos hH₂
    rw [cCausal_diag, Complex.ofReal_re]; split_ifs <;> positivity⟩) H₁ H₂ j f

/-- **Remark 5 (Well-balanced diagonal reality and nonnegativity)**. -/
theorem spectralInc_cWB_diag_real_nonneg {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (σ₁ σ₂ ρ : ℝ) (j : Fin 2) (f : ℝ) :
    (spectralInc (cWB H₁ H₂ σ₁ σ₂ ρ) H₁ H₂ j j f).im = 0 ∧
      0 ≤ (spectralInc (cWB H₁ H₂ σ₁ σ₂ ρ) H₁ H₂ j j f).re :=
  spectralInc_diag_real_nonneg (fun a ↦ ⟨by simp [cWB_diag], by
    have := wbConstSq_pos hH₁; have := wbConstSq_pos hH₂
    rw [cWB_diag, Complex.ofReal_re]; split_ifs <;> positivity⟩) H₁ H₂ j f

/-! ### 3. Global Fourier Integrability and Appendix D Moment Identity (`thm:spectral_vfbm_inc`) -/

/-- Full-line Fourier integrand whose `2π`-periodization equals `e^{imf} ⟨S^Δ_{jk}(f)⟩`. -/
noncomputable def spectralIncFullIntegrand (C : Fin 2 → Fin 2 → ℂ) (H₁ H₂ : ℝ)
    (m : ℤ) (j k : Fin 2) (ξ : ℝ) : ℂ :=
  let Hj := if j = 0 then H₁ else H₂; let Hk := if k = 0 then H₁ else H₂
  Complex.exp (Complex.I * (m : ℂ) * (ξ : ℂ)) *
    (((‖1 - Complex.exp (-Complex.I * (ξ : ℂ))‖ ^ 2 : ℝ) : ℂ)) *
    (if ξ = 0 then 0 else if 0 < ξ then ((ξ ^ (1 - Hj - Hk) / ξ ^ 2 : ℝ) : ℂ) * C j k
     else (((-ξ) ^ (1 - Hj - Hk) / ξ ^ 2 : ℝ) : ℂ) * star (C j k))

theorem spectralIncFullIntegrand_def (C : Fin 2 → Fin 2 → ℂ) (H₁ H₂ : ℝ)
    (m : ℤ) (j k : Fin 2) :
    spectralIncFullIntegrand C H₁ H₂ m j k = fun ξ : ℝ ↦
      let Hj := if j = 0 then H₁ else H₂; let Hk := if k = 0 then H₁ else H₂
      Complex.exp (Complex.I * (m : ℂ) * (ξ : ℂ)) *
        (((‖1 - Complex.exp (-Complex.I * (ξ : ℂ))‖ ^ 2 : ℝ) : ℂ)) *
        (if ξ = 0 then 0 else if 0 < ξ then ((ξ ^ (1 - Hj - Hk) / ξ ^ 2 : ℝ) : ℂ) * C j k
         else (((-ξ) ^ (1 - Hj - Hk) / ξ ^ 2 : ℝ) : ℂ) * star (C j k)) := by rfl

@[simp] theorem spectralIncFullIntegrand_apply (C : Fin 2 → Fin 2 → ℂ) (H₁ H₂ : ℝ)
    (m : ℤ) (j k : Fin 2) (ξ : ℝ) :
    spectralIncFullIntegrand C H₁ H₂ m j k ξ =
      let Hj := if j = 0 then H₁ else H₂; let Hk := if k = 0 then H₁ else H₂
      Complex.exp (Complex.I * (m : ℂ) * (ξ : ℂ)) *
        (((‖1 - Complex.exp (-Complex.I * (ξ : ℂ))‖ ^ 2 : ℝ) : ℂ)) *
        (if ξ = 0 then 0 else if 0 < ξ then ((ξ ^ (1 - Hj - Hk) / ξ ^ 2 : ℝ) : ℂ) * C j k
         else (((-ξ) ^ (1 - Hj - Hk) / ξ ^ 2 : ℝ) : ℂ) * star (C j k)) := by rfl

private lemma measurable_spectralIncFullIntegrand (C : Fin 2 → Fin 2 → ℂ) (H₁ H₂ : ℝ)
    (m : ℤ) (j k : Fin 2) : Measurable (spectralIncFullIntegrand C H₁ H₂ m j k) := by
  rw [spectralIncFullIntegrand_def]
  refine (by fun_prop : Measurable fun ξ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (ξ : ℂ)) *
      (((‖1 - Complex.exp (-Complex.I * (ξ : ℂ))‖ ^ 2 : ℝ) : ℂ))).mul
    (.ite (measurableSet_singleton 0) measurable_const (.ite measurableSet_Ioi
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_id.pow_const _).div (measurable_id.pow_const 2))).mul_const _)
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_neg.pow_const _).div (measurable_id.pow_const 2))).mul_const _)))

private lemma norm_exp_neg_I_mul_sub_one_sq_le (ξ : ℝ) (hξ : |ξ| ≤ 1) :
    ‖1 - Complex.exp (-Complex.I * (ξ : ℂ))‖ ^ 2 ≤ 4 * ξ ^ 2 := by
  have h1 := Complex.norm_exp_sub_one_le (by simpa [Complex.norm_real, Real.norm_eq_abs] using hξ :
    ‖-Complex.I * (ξ : ℂ)‖ ≤ 1)
  rw [norm_sub_rev, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs] at h1
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by rw [mul_pow, sq_abs]; ring)

theorem integrable_spectralIncFullIntegrand (C : Fin 2 → Fin 2 → ℂ) {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (m : ℤ) (j k : Fin 2) :
    Integrable (spectralIncFullIntegrand C H₁ H₂ m j k) volume := by
  set Hj := if j = 0 then H₁ else H₂; set Hk := if k = 0 then H₁ else H₂
  have hHj := mem_Ioo_if hH₁ hH₂ j; have hHk := mem_Ioo_if hH₁ hH₂ k
  let B : ℝ → ℝ := fun r ↦
    4 * ‖C j k‖ * if r ≤ 1 then r ^ (1 - Hj - Hk) else r ^ (-(Hj + Hk + 1))
  have hB01 : IntegrableOn B (Ioc 0 1) volume :=
    IntegrableOn.congr_fun (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := 1 - Hj - Hk)
        (by linarith [hHj.2, hHk.2]))).const_mul _)
      (fun r hr ↦ by dsimp only [B]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr.2 h])
      measurableSet_Ioc
  have hB1inf : IntegrableOn B (Ioi 1) volume :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (a := -(Hj + Hk + 1))
      (by linarith [hHj.1, hHk.1]) one_pos).const_mul _)
      (fun r (hr : 1 < r) ↦ by dsimp only [B]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr.not_ge])
      measurableSet_Ioi
  have hBIoi : IntegrableOn (fun ξ : ℝ ↦ B |ξ|) (Ioi 0) volume :=
    ((Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)) ▸ (hB01.union hB1inf)).congr_fun
      (fun ξ (hξ : 0 < ξ) ↦ by rw [abs_of_pos hξ]) measurableSet_Ioi
  have hB0 : IntegrableOn (fun ξ : ℝ ↦ B |ξ|) {0} volume := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr Real.volume_singleton]
    exact integrable_zero_measure
  have hBIio : IntegrableOn (fun ξ : ℝ ↦ B |ξ|) (Iio 0) volume := by
    have h := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2 hBIoi
    refine (h.mono_set fun x hx ↦ ?_).congr_fun
      (fun ξ _ ↦ by simp [abs_neg]) measurableSet_Iio
    simpa using hx
  have hB_int : Integrable (fun ξ : ℝ ↦ B |ξ|) volume := integrableOn_univ.mp
    ((hB0.union (hBIio.union hBIoi)).mono_set
      fun ξ _ ↦ by rcases lt_trichotomy ξ 0 with h | rfl | h <;> tauto)
  refine hB_int.mono' (measurable_spectralIncFullIntegrand C H₁ H₂ m j k).aestronglyMeasurable
    (.of_forall fun ξ ↦ ?_)
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [spectralIncFullIntegrand_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ↓reduceIte,
      abs_zero, B, zero_le_one]
    positivity
  · have hnorm_eq : ‖spectralIncFullIntegrand C H₁ H₂ m j k ξ‖ =
        ‖1 - Complex.exp (-Complex.I * (ξ : ℂ))‖ ^ 2 * (|ξ| ^ (1 - Hj - Hk) / ξ ^ 2) * ‖C j k‖ := by
      rw [spectralIncFullIntegrand_apply]; dsimp only
      rw [norm_mul, norm_mul, Complex.norm_exp, show (Complex.I * (m : ℂ) * (ξ : ℂ)).re = 0 by simp,
        Real.exp_zero, one_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        ite_eq_right_iff.mpr fun h ↦ absurd h hξ]
      rcases lt_or_gt_of_ne hξ with hn | hp
      · simp only [not_lt.mpr hn.le, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_star, abs_of_neg hn]
        rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg (neg_pos.mpr hn).le _) (sq_nonneg _)),
          mul_assoc]
      · simp only [hp, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
        rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg hp.le _) (sq_nonneg _)), mul_assoc]
    rw [hnorm_eq]; dsimp only [B]
    by_cases hle : |ξ| ≤ 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (norm_exp_neg_I_mul_sub_one_sq_le ξ hle) (by positivity)) (norm_nonneg _)).trans_eq
        (by field_simp [pow_ne_zero 2 hξ])
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
      have hsq : ‖1 - Complex.exp (-Complex.I * (ξ : ℂ))‖ ^ 2 ≤ 4 := by
        have h1 : ‖1 - Complex.exp (-Complex.I * (ξ : ℂ))‖ ≤ 2 :=
          (norm_sub_le _ _).trans_eq (by simp [Complex.norm_exp]; norm_num)
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by norm_num)
      rw [show |ξ| ^ (1 - Hj - Hk) / ξ ^ 2 = |ξ| ^ (-(Hj + Hk + 1)) by
        rw [← sq_abs ξ, show |ξ| ^ 2 = |ξ| ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_sub (abs_pos.mpr hξ)]; congr 1; ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq
        (Real.rpow_nonneg (abs_nonneg _) _)) (norm_nonneg _)).trans_eq (by ring)

private lemma spectralIncFullIntegrand_shift (C : Fin 2 → Fin 2 → ℂ) (H₁ H₂ : ℝ)
    (m : ℤ) (j k : Fin 2) (f : ℝ) (n : ℤ) :
    spectralIncFullIntegrand C H₁ H₂ m j k (f + 2 * Real.pi * (n : ℝ)) =
      Complex.exp (Complex.I * (m : ℂ) * (f : ℂ)) *
        (((‖1 - Complex.exp (-Complex.I * (f : ℂ))‖ ^ 2 : ℝ) : ℂ)) *
        spectralIncTerm C H₁ H₂ j k f n := by
  rw [spectralIncFullIntegrand_apply, spectralIncTerm_apply,
    show Complex.I * (m : ℂ) * ((f + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) =
      Complex.I * (m : ℂ) * (f : ℂ) + ((m * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (m * n), mul_one,
    show -Complex.I * ((f + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) =
      -Complex.I * (f : ℂ) + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-n), mul_one]

private noncomputable def periodTile (n : ℤ) : Set ℝ :=
  Ioc ((2 * (n : ℝ) - 1) * Real.pi) ((2 * (n : ℝ) + 1) * Real.pi)

private lemma periodTile_pairwise_disjoint :
    Pairwise fun m n ↦ Disjoint (periodTile m) (periodTile n) := by
  intro m n hmn
  wlog hlt : m < n generalizing m n
  · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
  have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
  exact Set.disjoint_left.mpr fun x hxm hxn ↦ by
    have := hxm.2; have := hxn.1; nlinarith [Real.pi_pos]

private lemma iUnion_periodTile_eq_univ : (⋃ n : ℤ, periodTile n) = univ := by
  ext x; simp only [mem_iUnion, mem_univ, iff_true]
  set n : ℤ := Int.ceil (x / (2 * Real.pi) - 1 / 2)
  have := Int.ceil_lt_add_one (x / (2 * Real.pi) - 1 / 2)
  have := Int.le_ceil (x / (2 * Real.pi) - 1 / 2)
  exact ⟨n, by constructor <;> nlinarith [Real.pi_pos,
    div_mul_cancel₀ x (by positivity : 2 * Real.pi ≠ 0)]⟩

private lemma setIntegral_shift_eq_periodTile {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (n : ℤ) :
    ∫ f in Ioc (-Real.pi) Real.pi, g (f + 2 * Real.pi * (n : ℝ)) =
      ∫ ξ in periodTile n, g ξ := by
  have hm : MeasurableSet (periodTile n) := measurableSet_Ioc
  have hiff (f : ℝ) : f + 2 * Real.pi * (n : ℝ) ∈ periodTile n ↔ f ∈ Ioc (-Real.pi) Real.pi := by
    simp only [periodTile, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [← integral_indicator measurableSet_Ioc]; conv_rhs => rw [← integral_indicator hm]
  rw [show (fun f ↦ (Ioc (-Real.pi) Real.pi).indicator
      (fun x ↦ g (x + 2 * Real.pi * (n : ℝ))) f) =
      fun f ↦ (periodTile n).indicator g (f + 2 * Real.pi * (n : ℝ)) from funext fun f ↦ by
    by_cases hf : f ∈ Ioc (-Real.pi) Real.pi <;> simp [hf, (hiff f).mpr, mt (hiff f).mp]]
  exact integral_add_right_eq_self ((periodTile n).indicator g) (2 * Real.pi * (n : ℝ))

theorem measurable_spectralInc (C : Fin 2 → Fin 2 → ℂ) {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (j k : Fin 2) :
    Measurable (spectralInc C H₁ H₂ j k) := by
  have hm_term (n : ℤ) : Measurable fun f : ℝ ↦ spectralIncTerm C H₁ H₂ j k f n := by
    simp_rw [spectralIncTerm_apply]
    have hu : Measurable fun f : ℝ ↦ f + 2 * Real.pi * (n : ℝ) := measurable_id.add_const _
    exact .ite (hu (measurableSet_singleton 0)) measurable_const (.ite (hu measurableSet_Ioi)
      ((Complex.continuous_ofReal.measurable.comp
        ((hu.pow_const _).div (hu.pow_const 2))).mul_const _)
      ((Complex.continuous_ofReal.measurable.comp
        ((hu.neg.pow_const _).div (hu.pow_const 2))).mul_const _))
  have hm_sum : Measurable fun f : ℝ ↦ ∑' n : ℤ, spectralIncTerm C H₁ H₂ j k f n := by
    let e := (Denumerable.eqv ℤ).symm
    rw [show (fun f : ℝ ↦ ∑' n : ℤ, spectralIncTerm C H₁ H₂ j k f n) =
        fun f ↦ ∑' i : ℕ, spectralIncTerm C H₁ H₂ j k f (e i) from
      funext fun f ↦ (e.tsum_eq (spectralIncTerm C H₁ H₂ j k f)).symm]
    exact measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum _ fun i _ ↦ hm_term _)
      (tendsto_pi_nhds.mpr fun f ↦ ((summable_spectralIncTerm C hH₁ hH₂ j k f).comp_injective
        e.injective).hasSum.tendsto_sum_nat)
  rw [spectralInc_def]
  exact (by fun_prop : Measurable fun f : ℝ ↦
    (((‖1 - Complex.exp (-Complex.I * (f : ℂ))‖ ^ 2 : ℝ) : ℂ))).mul hm_sum

private lemma summable_norm_periodTile_shift (C : Fin 2 → Fin 2 → ℂ) {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (m : ℤ) (j k : Fin 2) :
    Summable fun n : ℤ ↦ ∫ f in Ioc (-Real.pi) Real.pi,
      ‖spectralIncFullIntegrand C H₁ H₂ m j k (f + 2 * Real.pi * (n : ℝ))‖ := by
  simp_rw [setIntegral_shift_eq_periodTile (fun ξ ↦ ‖spectralIncFullIntegrand C H₁ H₂ m j k ξ‖)]
  exact (hasSum_integral_iUnion (fun _ ↦ (measurableSet_Ioc : MeasurableSet (periodTile _)))
    periodTile_pairwise_disjoint (iUnion_periodTile_eq_univ.symm ▸
      (integrable_spectralIncFullIntegrand C hH₁ hH₂ m j k).norm.integrableOn)).summable

theorem integrableOn_spectralInc_Ioc (C : Fin 2 → Fin 2 → ℂ) {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (j k : Fin 2) :
    IntegrableOn (spectralInc C H₁ H₂ j k) (Ioc (-Real.pi) Real.pi) volume := by
  have hG := integrable_spectralIncFullIntegrand C hH₁ hH₂ 0 j k
  let F : ℤ → ℝ → ℂ := fun n f ↦ spectralIncFullIntegrand C H₁ H₂ 0 j k (f + 2 * Real.pi * (n : ℝ))
  have hl_eq (n : ℤ) : ∫⁻ f in Ioc (-Real.pi) Real.pi, ‖F n f‖ₑ =
      ENNReal.ofReal (∫ f in Ioc (-Real.pi) Real.pi, ‖F n f‖) :=
    (ofReal_integral_norm_eq_lintegral_eNorm
      ((hG.comp_add_right (2 * Real.pi * (n : ℝ))).integrableOn)).symm
  refine ⟨(measurable_spectralInc C hH₁ hH₂ j k).aestronglyMeasurable, ?_⟩
  have hle : (∫⁻ f in Ioc (-Real.pi) Real.pi, ‖spectralInc C H₁ H₂ j k f‖ₑ) ≤
      ∑' n : ℤ, ∫⁻ f in Ioc (-Real.pi) Real.pi, ‖F n f‖ₑ := calc
    _ = ∫⁻ f in Ioc (-Real.pi) Real.pi, ‖∑' n : ℤ, F n f‖ₑ := lintegral_congr fun f ↦ by
          simp_rw [F, spectralIncFullIntegrand_shift, tsum_mul_left]; simp [spectralInc_apply]
    _ ≤ ∫⁻ f in Ioc (-Real.pi) Real.pi, ∑' n : ℤ, ‖F n f‖ₑ :=
        lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
    _ = ∑' n : ℤ, ∫⁻ f in Ioc (-Real.pi) Real.pi, ‖F n f‖ₑ :=
        lintegral_tsum fun n ↦ ((measurable_spectralIncFullIntegrand C H₁ H₂ 0 j k).comp
          (measurable_id.add_const _)).eNorm.aemeasurable
  rw [funext hl_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (summable_norm_periodTile_shift C hH₁ hH₂ 0 j k)] at hle
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

theorem integrableOn_spectralInc (C : Fin 2 → Fin 2 → ℂ) {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (j k : Fin 2) :
    IntegrableOn (spectralInc C H₁ H₂ j k) (Ioo (-Real.pi) Real.pi) volume :=
  (integrableOn_spectralInc_Ioc C hH₁ hH₂ j k).mono_set Ioo_subset_Ioc_self

theorem integral_exp_mul_spectralInc_eq_fullIntegral (C : Fin 2 → Fin 2 → ℂ) {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (m : ℤ) (j k : Fin 2) :
    ∫ f in Ioo (-Real.pi) Real.pi,
        Complex.exp (Complex.I * (m : ℂ) * (f : ℂ)) * spectralInc C H₁ H₂ j k f =
      ∫ ξ : ℝ, spectralIncFullIntegrand C H₁ H₂ m j k ξ := by
  have hG := integrable_spectralIncFullIntegrand C hH₁ hH₂ m j k
  let F : ℤ → ℝ → ℂ := fun n f ↦ spectralIncFullIntegrand C H₁ H₂ m j k (f + 2 * Real.pi * (n : ℝ))
  have hswap := integral_tsum_of_summable_integral_norm
    (fun n : ℤ ↦ (hG.comp_add_right (2 * Real.pi * (n : ℝ))).integrableOn)
    (summable_norm_periodTile_shift C hH₁ hH₂ m j k)
  have hlhs : (∫ f in Ioo (-Real.pi) Real.pi,
        Complex.exp (Complex.I * (m : ℂ) * (f : ℂ)) * spectralInc C H₁ H₂ j k f) =
      ∫ f in Ioc (-Real.pi) Real.pi, ∑' n : ℤ, F n f := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun f _ ↦ by
      simp_rw [F, spectralIncFullIntegrand_shift, tsum_mul_left]; rw [spectralInc_apply]; ring
  rw [hlhs, ← hswap]
  simp_rw [setIntegral_shift_eq_periodTile (spectralIncFullIntegrand C H₁ H₂ m j k)]
  rw [← integral_iUnion (s := periodTile) (fun _ ↦ measurableSet_Ioc)
    periodTile_pairwise_disjoint (iUnion_periodTile_eq_univ.symm ▸ hG.integrableOn),
    iUnion_periodTile_eq_univ, setIntegral_univ]

private lemma star_incKernelCore_mul {m : ℤ} {Hj Hk ξ : ℝ} (hξ : ξ ≠ 0) (z₁ z₂ : ℂ) :
    star ((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (Hj + 1 / 2) : ℝ) : ℂ) *
        ((Complex.exp (-Complex.I * (ξ : ℂ) * (((m : ℝ) + 1 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * (ξ : ℂ) * ((m : ℝ) : ℂ))) / (-Complex.I * (ξ : ℂ))) *
        ((|ξ| ^ (-(Hj - 1 / 2)) : ℝ) : ℂ) * z₁) *
      ((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (Hk + 1 / 2) : ℝ) : ℂ) *
        ((Complex.exp (-Complex.I * (ξ : ℂ) * ((1 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * (ξ : ℂ) * ((0 : ℝ) : ℂ))) / (-Complex.I * (ξ : ℂ))) *
        ((|ξ| ^ (-(Hk - 1 / 2)) : ℝ) : ℂ) * z₂) =
      Complex.exp (Complex.I * (m : ℂ) * (ξ : ℂ)) *
        (((‖1 - Complex.exp (-Complex.I * (ξ : ℂ))‖ ^ 2 : ℝ) : ℂ)) *
        (((|ξ| ^ (1 - Hj - Hk) / ξ ^ 2 : ℝ) : ℂ)) *
        (((1 / (2 * Real.pi) * Real.Gamma (Hj + 1 / 2) * Real.Gamma (Hk + 1 / 2) : ℝ) : ℂ)) *
        (star z₁ * z₂) := by
  have h2pi : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) =
      1 / (2 * Real.pi) := by
    rw [← Real.rpow_add (by positivity), show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have hexp_m : Complex.exp (-Complex.I * (ξ : ℂ) * (((m : ℝ) + 1 : ℝ) : ℂ)) -
      Complex.exp (-Complex.I * (ξ : ℂ) * ((m : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (ξ : ℂ) * (m : ℂ)) * (Complex.exp (-Complex.I * (ξ : ℂ)) - 1) := by
    rw [show -Complex.I * (ξ : ℂ) * (((m : ℝ) + 1 : ℝ) : ℂ) =
        -Complex.I * (ξ : ℂ) * (m : ℂ) + (-Complex.I * (ξ : ℂ)) by push_cast; ring,
      Complex.exp_add]; push_cast; ring
  have hexp_conj : star (Complex.exp (-Complex.I * (ξ : ℂ) * (m : ℂ))) =
      Complex.exp (Complex.I * (m : ℂ) * (ξ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, map_intCast]; congr 1; ring
  have hdiv : star ((Complex.exp (-Complex.I * (ξ : ℂ)) - 1) / (-Complex.I * (ξ : ℂ))) *
      ((Complex.exp (-Complex.I * (ξ : ℂ)) - 1) / (-Complex.I * (ξ : ℂ))) =
      (((‖1 - Complex.exp (-Complex.I * (ξ : ℂ))‖ ^ 2 / ξ ^ 2 : ℝ) : ℂ)) := by
    have hn : star (Complex.exp (-Complex.I * (ξ : ℂ)) - 1) *
        (Complex.exp (-Complex.I * (ξ : ℂ)) - 1) =
        ((‖1 - Complex.exp (-Complex.I * (ξ : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
      rw [show Complex.exp (-Complex.I * (ξ : ℂ)) - 1 = -(1 - Complex.exp (-Complex.I * (ξ : ℂ))) by
          ring, star_neg, neg_mul_neg, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hd : star (-Complex.I * (ξ : ℂ)) * (-Complex.I * (ξ : ℂ)) = ((ξ ^ 2 : ℝ) : ℂ) := by
      rw [star_mul', Complex.star_def, map_neg, Complex.conj_I, Complex.conj_ofReal]
      push_cast; linear_combination -(ξ : ℂ) ^ 2 * Complex.I_sq
    rw [star_div₀, div_mul_div_comm, hn, hd, Complex.ofReal_div]
  have hpow : |ξ| ^ (-(Hj - 1 / 2)) * |ξ| ^ (-(Hk - 1 / 2)) = |ξ| ^ (1 - Hj - Hk) := by
    rw [← Real.rpow_add (abs_pos.mpr hξ)]; congr 1; ring
  rw [hexp_m, mul_div_assoc, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
    Complex.exp_zero, star_mul', star_mul', star_mul', star_mul', hexp_conj, star_ofReal',
    star_ofReal']
  calc _ = Complex.exp (Complex.I * (m : ℂ) * (ξ : ℂ)) *
        (star ((Complex.exp (-Complex.I * (ξ : ℂ)) - 1) / (-Complex.I * (ξ : ℂ))) *
          ((Complex.exp (-Complex.I * (ξ : ℂ)) - 1) / (-Complex.I * (ξ : ℂ)))) *
        (((|ξ| ^ (-(Hj - 1 / 2)) * |ξ| ^ (-(Hk - 1 / 2)) : ℝ) : ℂ) *
          ((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
            Real.Gamma (Hj + 1 / 2) * Real.Gamma (Hk + 1 / 2) : ℝ) : ℂ)) *
          (star z₁ * z₂)) := by push_cast; ring
    _ = _ := by rw [hdiv, hpow, h2pi]; push_cast; ring

private lemma causal_const_phase_eq {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1)
    (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (σ₁ σ₂ ρ : ℝ) (j k : Fin 2) :
    let Hj := if j = 0 then H₁ else H₂; let Hk := if k = 0 then H₁ else H₂
    let σj := if j = 0 then σ₁ else σ₂; let σk := if k = 0 then σ₁ else σ₂
    (((σj * causalConst Hj * (σk * causalConst Hk) * (if j = k then 1 else ρ) *
        (1 / (2 * Real.pi) * Real.Gamma (Hj + 1 / 2) * Real.Gamma (Hk + 1 / 2)) : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((Real.pi / 2 * (Hj - Hk) : ℝ) : ℂ)) =
      cCausal H₁ H₂ σ₁ σ₂ ρ j k := by
  fin_cases j <;> fin_cases k <;>
    simp [cCausal_diag, cCausal_zero_one, cCausal_one_zero] <;>
    ring_nf <;> simp only [← Complex.ofReal_pow]
  all_goals try rw [causalConst_sq hH₁]
  all_goals try rw [causalConst_sq hH₂]
  all_goals ring_nf

private lemma star_fPlusFourier_inc_mul {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1)
    (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (σ₁ σ₂ ρ : ℝ) (m : ℤ) (j k : Fin 2) (ξ : ℝ) :
    (((if j = 0 then σ₁ * causalConst H₁ else σ₂ * causalConst H₂) *
          (if k = 0 then σ₁ * causalConst H₁ else σ₂ * causalConst H₂) *
          (if j = k then 1 else ρ) : ℝ) : ℂ) *
        (star (fPlusFourier ((m : ℝ) + 1) ((if j = 0 then H₁ else H₂) - 1 / 2) ξ -
            fPlusFourier (m : ℝ) ((if j = 0 then H₁ else H₂) - 1 / 2) ξ) *
          (fPlusFourier 1 ((if k = 0 then H₁ else H₂) - 1 / 2) ξ -
            fPlusFourier 0 ((if k = 0 then H₁ else H₂) - 1 / 2) ξ)) =
      spectralIncFullIntegrand (cCausal H₁ H₂ σ₁ σ₂ ρ) H₁ H₂ m j k ξ := by
  rw [spectralIncFullIntegrand_apply]
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [fPlusFourier_sub, fPlusFourier_sub]; simp only [hξ, ↓reduceIte]
    set Hj := if j = 0 then H₁ else H₂; set Hk := if k = 0 then H₁ else H₂
    rw [show Hj - 1 / 2 + 1 = Hj + 1 / 2 by ring, show Hk - 1 / 2 + 1 = Hk + 1 / 2 by ring,
      star_incKernelCore_mul hξ]
    have hphase :
        star (Complex.exp (Complex.I * ((Real.sign ξ * (Hj - 1 / 2) * Real.pi / 2 : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((Real.sign ξ * (Hk - 1 / 2) * Real.pi / 2 : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((Real.sign ξ * (Real.pi / 2 * (Hj - Hk)) : ℝ) : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]; congr 1; push_cast; ring
    have hc := causal_const_phase_eq hH₁ hH₂ σ₁ σ₂ ρ j k
    have hcs := congrArg star hc; rw [star_mul', star_ofReal'] at hcs
    have hpre :
        ((if j = 0 then σ₁ * causalConst H₁ else σ₂ * causalConst H₂) *
          (if k = 0 then σ₁ * causalConst H₁ else σ₂ * causalConst H₂)) =
        (if j = 0 then σ₁ else σ₂) * causalConst Hj *
          ((if k = 0 then σ₁ else σ₂) * causalConst Hk) := by
      fin_cases j <;> fin_cases k <;> simp [Hj, Hk]
    rw [hphase, hpre]
    rcases lt_or_gt_of_ne hξ with hn | hp
    · simp only [not_lt.mpr hn.le, ↓reduceIte, abs_of_neg hn, Real.sign_of_neg hn]
      have hexp : Complex.exp (-Complex.I * ((-1 * (Real.pi / 2 * (Hj - Hk)) : ℝ) : ℂ)) =
          star (Complex.exp (-Complex.I * ((Real.pi / 2 * (Hj - Hk) : ℝ) : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
          Complex.conj_ofReal]; congr 1; push_cast; ring
      rw [hexp, show (-ξ) ^ (1 - Hj - Hk) / ξ ^ 2 = (-ξ) ^ (1 - Hj - Hk) / (-ξ) ^ 2 by ring,
        ← hcs]
      push_cast; ring
    · simp only [hp, ↓reduceIte, abs_of_pos hp, Real.sign_of_pos hp, one_mul]
      rw [← hc]; push_cast; ring

private lemma wb_const_eq {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ ρ : ℝ) (j k : Fin 2) :
    let Hj := if j = 0 then H₁ else H₂; let Hk := if k = 0 then H₁ else H₂
    let σj := if j = 0 then σ₁ else σ₂; let σk := if k = 0 then σ₁ else σ₂
    (((σj * wbConst Hj * (σk * wbConst Hk) * (if j = k then 1 else ρ) *
        (1 / (2 * Real.pi) * Real.Gamma (Hj + 1 / 2) * Real.Gamma (Hk + 1 / 2)) *
        (2 * Real.cos (Real.pi * (Hj - 1 / 2) / 2)) *
        (2 * Real.cos (Real.pi * (Hk - 1 / 2) / 2)) : ℝ) : ℂ)) =
      cWB H₁ H₂ σ₁ σ₂ ρ j k := by
  fin_cases j <;> fin_cases k <;> simp [cWB_diag, cWB_zero_one, cWB_one_zero] <;>
    ring_nf <;> simp only [← Complex.ofReal_pow]
  all_goals try rw [wbConst_sq hH₁]
  all_goals try rw [wbConst_sq hH₂]
  all_goals ring_nf

private lemma star_wbDiffFourier_inc_mul {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1)
    (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (σ₁ σ₂ ρ : ℝ) (m : ℤ) (j k : Fin 2) (ξ : ℝ) :
    (((if j = 0 then σ₁ * wbConst H₁ else σ₂ * wbConst H₂) *
          (if k = 0 then σ₁ * wbConst H₁ else σ₂ * wbConst H₂) *
          (if j = k then 1 else ρ) : ℝ) : ℂ) *
        (star (wbDiffFourier ((m : ℝ) + 1) ((if j = 0 then H₁ else H₂) - 1 / 2) ξ -
            wbDiffFourier (m : ℝ) ((if j = 0 then H₁ else H₂) - 1 / 2) ξ) *
          (wbDiffFourier 1 ((if k = 0 then H₁ else H₂) - 1 / 2) ξ -
            wbDiffFourier 0 ((if k = 0 then H₁ else H₂) - 1 / 2) ξ)) =
      spectralIncFullIntegrand (cWB H₁ H₂ σ₁ σ₂ ρ) H₁ H₂ m j k ξ := by
  rw [spectralIncFullIntegrand_apply]
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [wbDiffFourier_sub, wbDiffFourier_sub]; simp only [hξ, ↓reduceIte]
    set Hj := if j = 0 then H₁ else H₂; set Hk := if k = 0 then H₁ else H₂
    rw [show Hj - 1 / 2 + 1 = Hj + 1 / 2 by ring, show Hk - 1 / 2 + 1 = Hk + 1 / 2 by ring,
      star_incKernelCore_mul hξ, star_ofReal']
    have hpre :
        ((if j = 0 then σ₁ * wbConst H₁ else σ₂ * wbConst H₂) *
          (if k = 0 then σ₁ * wbConst H₁ else σ₂ * wbConst H₂)) =
        (if j = 0 then σ₁ else σ₂) * wbConst Hj *
          ((if k = 0 then σ₁ else σ₂) * wbConst Hk) := by
      fin_cases j <;> fin_cases k <;> simp [Hj, Hk]
    have hc := wb_const_eq hH₁ hH₂ σ₁ σ₂ ρ j k
    have hcstar : star (cWB H₁ H₂ σ₁ σ₂ ρ j k) = cWB H₁ H₂ σ₁ σ₂ ρ j k := by
      rw [← hc, star_ofReal']
    rw [hpre]
    rcases lt_or_gt_of_ne hξ with hn | hp
    · simp only [not_lt.mpr hn.le, ↓reduceIte, abs_of_neg hn, hcstar]
      rw [show (-ξ) ^ (1 - Hj - Hk) / ξ ^ 2 = (-ξ) ^ (1 - Hj - Hk) / (-ξ) ^ 2 by ring, ← hc]
      push_cast; ring
    · simp only [hp, ↓reduceIte, abs_of_pos hp]; rw [← hc]; push_cast; ring

private lemma spectral_moment_scaledCorr2DL2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B₁ B₂ : ℝ → Ω → ℝ} (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (c : Fin 2 → ℝ) (ker : Fin 2 → ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (kHat : Fin 2 → ℝ → ℝ → ℂ) (C : Fin 2 → Fin 2 → ℂ)
    {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {Z : Fin 2 → ℝ → Ω → ℝ}
    (hmod : ∀ a t, Z a t =ᵐ[P] (c a • corrWienerL2 hB₁ hB₂ ρ a (ker a t) : Lp ℝ 2 P))
    (hplanch : ∀ a t, (Lp.bochnerPlancherelEquivReal ℂ (toComplexLp (ker a t)) : ℝ → ℂ) =ᵐ[volume]
      kHat a t)
    (hinteg : ∀ (m : ℤ) (j k : Fin 2) (ξ : ℝ),
      ((c j * c k * (if j = k then 1 else ρ) : ℝ) : ℂ) *
          (star (kHat j ((m : ℝ) + 1) ξ - kHat j m ξ) * (kHat k 1 ξ - kHat k 0 ξ)) =
        spectralIncFullIntegrand C H₁ H₂ m j k ξ)
    (m : ℤ) (j k : Fin 2) :
    ∫ f in Ioo (-Real.pi) Real.pi,
        Complex.exp (Complex.I * (m : ℂ) * (f : ℂ)) * spectralInc C H₁ H₂ j k f =
      (cov[inc2DFbm Z 1 j (m : ℝ), inc2DFbm Z 1 k 0; P] : ℂ) := by
  have := hB₁.isProbabilityMeasure
  have hinc_ae (a : Fin 2) (t : ℝ) : inc2DFbm Z 1 a t =ᵐ[P]
      fun ω ↦ c a * (corrWienerL2 hB₁ hB₂ ρ a (ker a (t + 1) - ker a t) : Ω → ℝ) ω := by
    have hsub : c a • corrWienerL2 hB₁ hB₂ ρ a (ker a (t + 1)) -
        c a • corrWienerL2 hB₁ hB₂ ρ a (ker a t) =
        c a • corrWienerL2 hB₁ hB₂ ρ a (ker a (t + 1) - ker a t) := by
      rw [← smul_sub, ← corrWienerL2_sub]
    filter_upwards [hmod a (t + 1), hmod a t,
      Lp.coeFn_sub (c a • corrWienerL2 hB₁ hB₂ ρ a (ker a (t + 1)))
        (c a • corrWienerL2 hB₁ hB₂ ρ a (ker a t)),
      Lp.coeFn_smul (c a) (corrWienerL2 hB₁ hB₂ ρ a (ker a (t + 1) - ker a t))] with ω h1 h2 hs hsm
    rw [inc2DFbm_apply, h1, h2, ← Pi.sub_apply, ← hs, hsub, hsm, Pi.smul_apply, smul_eq_mul]
  have hcov : cov[inc2DFbm Z 1 j (m : ℝ), inc2DFbm Z 1 k 0; P] =
      c j * c k * (if j = k then 1 else ρ) *
        ⟪ker j ((m : ℝ) + 1) - ker j (m : ℝ), ker k 1 - ker k 0⟫_ℝ := by
    rw [TauCeti.covariance_congr_ae (hinc_ae j m) (hinc_ae k 0), zero_add,
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_corrWienerL2 hB₁ hB₂ hind hρ]; ring
  have hfourier (a : Fin 2) (t s : ℝ) :
      (Lp.bochnerPlancherelEquivReal ℂ (toComplexLp (ker a t - ker a s)) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ kHat a t ξ - kHat a s ξ := by
    rw [toComplexLp.map_sub, (Lp.bochnerPlancherelEquivReal ℂ).map_sub]
    filter_upwards [Lp.coeFn_sub (Lp.bochnerPlancherelEquivReal ℂ (toComplexLp (ker a t)))
      (Lp.bochnerPlancherelEquivReal ℂ (toComplexLp (ker a s))),
      hplanch a t, hplanch a s] with ξ hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  rw [hcov, Complex.ofReal_mul, inner_real_eq_integral_fourier
      (hfourier j ((m : ℝ) + 1) m) (hfourier k 1 0), ← integral_const_mul,
    integral_exp_mul_spectralInc_eq_fullIntegral C hH₁ hH₂]
  exact integral_congr_ae (.of_forall fun ξ ↦ (hinteg m j k ξ).symm)

/-- **Appendix D / Theorem 3 (`thm:spectral_vfbm_inc`, causal case)**: Fourier moments of
`spectralInc (cCausal ...)` on `(-π, π)` equal the increment lag covariances of continuous
causal 2D fBm. -/
theorem spectral_moment_causal2DFbmCont {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B₁ B₂ : ℝ → Ω → ℝ} (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {Zc : Fin 2 → ℝ → Ω → ℝ}
    (hmod : ∀ j t, Zc j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t)
    (m : ℤ) (j k : Fin 2) :
    ∫ f in Ioo (-Real.pi) Real.pi,
        Complex.exp (Complex.I * (m : ℂ) * (f : ℂ)) *
          spectralInc (cCausal H₁ H₂ σ₁ σ₂ ρ) H₁ H₂ j k f =
      (cov[inc2DFbm Zc 1 j (m : ℝ), inc2DFbm Zc 1 k 0; P] : ℂ) :=
  spectral_moment_scaledCorr2DL2 hB₁ hB₂ hind hH₁ hH₂
    (fun a ↦ if a = 0 then σ₁ * causalConst H₁ else σ₂ * causalConst H₂)
    (fun a t ↦ if a = 0 then fPlusLp (H₁ - 1 / 2) (abs_sub_half_lt_half hH₁) t
      else fPlusLp (H₂ - 1 / 2) (abs_sub_half_lt_half hH₂) t)
    (fun a t ξ ↦ fPlusFourier t ((if a = 0 then H₁ else H₂) - 1 / 2) ξ)
    (cCausal H₁ H₂ σ₁ σ₂ ρ) hρ
    (fun a t ↦ by fin_cases a <;>
      [simpa [causal2DFbmL2_zero] using hmod 0 t; simpa [causal2DFbmL2_one] using hmod 1 t])
    (fun a t ↦ by fin_cases a <;> simp [bochnerPlancherel_fPlusLp])
    (fun m j k ξ ↦ star_fPlusFourier_inc_mul hH₁ hH₂ σ₁ σ₂ ρ m j k ξ) m j k

/-- **Appendix D / Theorem 3 (`thm:spectral_vfbm_inc`, well-balanced case)**: Fourier moments of
`spectralInc (cWB ...)` on `(-π, π)` equal the increment lag covariances of continuous
well-balanced 2D fBm. -/
theorem spectral_moment_wb2DFbmCont {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B₁ B₂ : ℝ → Ω → ℝ} (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
    (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
    {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
    (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {Zwb : Fin 2 → ℝ → Ω → ℝ}
    (hmod : ∀ j t, Zwb j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t)
    (m : ℤ) (j k : Fin 2) :
    ∫ f in Ioo (-Real.pi) Real.pi,
        Complex.exp (Complex.I * (m : ℂ) * (f : ℂ)) *
          spectralInc (cWB H₁ H₂ σ₁ σ₂ ρ) H₁ H₂ j k f =
      (cov[inc2DFbm Zwb 1 j (m : ℝ), inc2DFbm Zwb 1 k 0; P] : ℂ) :=
  spectral_moment_scaledCorr2DL2 hB₁ hB₂ hind hH₁ hH₂
    (fun a ↦ if a = 0 then σ₁ * wbConst H₁ else σ₂ * wbConst H₂)
    (fun a t ↦ if a = 0 then wbDiffKernelLp (H₁ - 1 / 2) (abs_sub_half_lt_half hH₁) t
      else wbDiffKernelLp (H₂ - 1 / 2) (abs_sub_half_lt_half hH₂) t)
    (fun a t ξ ↦ wbDiffFourier t ((if a = 0 then H₁ else H₂) - 1 / 2) ξ)
    (cWB H₁ H₂ σ₁ σ₂ ρ) hρ
    (fun a t ↦ by fin_cases a <;>
      [simpa [wb2DFbmL2_zero] using hmod 0 t; simpa [wb2DFbmL2_one] using hmod 1 t])
    (fun a t ↦ by fin_cases a <;> simp [bochnerPlancherel_wbDiffKernelLp])
    (fun m j k ξ ↦ star_wbDiffFourier_inc_mul hH₁ hH₂ σ₁ σ₂ ρ m j k ξ) m j k

/-! ### 4. Zero-Frequency Asymptotics (`f → 0⁺`, `f → 0⁻`) and Erratum 7 Witness -/

private lemma tendsto_norm_one_sub_cexp_sq_div_sq :
    Tendsto (fun f : ℝ ↦ ‖1 - Complex.exp (-Complex.I * (f : ℂ))‖ ^ 2 / f ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hnorm_sq (f : ℝ) : ‖1 - Complex.exp (-Complex.I * (f : ℂ))‖ ^ 2 =
      4 * (Real.sin (f / 2)) ^ 2 := by
    rw [show -Complex.I * (f : ℂ) = ((-f : ℝ) : ℂ) * Complex.I by push_cast; ring,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg, ← sq, ← sq]
    conv_lhs => rw [show f = 2 * (f / 2) by ring, Real.cos_two_mul, Real.sin_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (f / 2)]
  have ht : Tendsto (fun f : ℝ ↦ f / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds,
       eventually_nhdsWithin_of_forall fun _ (hf : _ ∈ ({0}ᶜ : Set ℝ)) ↦ div_ne_zero hf two_ne_zero⟩
  have hsq : Tendsto (fun f : ℝ ↦ (Real.sin (f / 2) / (f / 2)) ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h := (Real.tendsto_sin_div_nhdsNE_zero.comp ht).pow 2; rwa [one_pow] at h
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with f (hf : f ≠ 0)
  rw [hnorm_sq f]; field_simp [hf]; ring

private lemma tendsto_spectralInc_tail_zero (C : Fin 2 → Fin 2 → ℂ) {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (j k : Fin 2) :
    let Hj := if j = 0 then H₁ else H₂; let Hk := if k = 0 then H₁ else H₂
    Tendsto (fun f : ℝ ↦
      (((‖1 - Complex.exp (-Complex.I * (f : ℂ))‖ ^ 2 : ℝ) : ℂ)) *
        (∑' n : ℤ, if n = 0 then (0 : ℂ) else spectralIncTerm C H₁ H₂ j k f n) /
        (((|f| ^ (1 - Hj - Hk) : ℝ) : ℂ))) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  dsimp only; set Hj := if j = 0 then H₁ else H₂; set Hk := if k = 0 then H₁ else H₂
  have hHj := (mem_Ioo_if hH₁ hH₂ j).1; have hHk := (mem_Ioo_if hH₁ hH₂ k).1
  let b : ℤ → ℝ := fun n ↦
    if n = 0 then 0 else (‖C j k‖ * Real.pi ^ (-(Hj + Hk + 1))) * (|(n : ℝ)| ^ (Hj + Hk + 1))⁻¹
  have hb_nn (n : ℤ) : 0 ≤ b n := by dsimp only [b]; split_ifs <;> positivity
  have hb_sum : Summable b := by
    have hnat : Summable fun n : ℕ ↦ b n :=
      (((Real.summable_nat_rpow_inv (p := Hj + Hk + 1)).mpr (by linarith)).mul_left
        (‖C j k‖ * Real.pi ^ (-(Hj + Hk + 1)))).of_nonneg_of_le (fun n ↦ hb_nn n) fun n ↦ by
        dsimp only [b]; split_ifs with hn <;> [positivity; simp]
    exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, by convert hnat using 1; ext n; simp [b]⟩
  have htail (f : ℝ) (hf : |f| ≤ Real.pi) :
      ‖∑' n : ℤ, if n = 0 then (0 : ℂ) else spectralIncTerm C H₁ H₂ j k f n‖ ≤ ∑' n : ℤ, b n := by
    have hterm (n : ℤ) : ‖if n = 0 then (0 : ℂ) else spectralIncTerm C H₁ H₂ j k f n‖ ≤ b n := by
      by_cases hn : n = 0
      · simp [hn, b]
      · simp only [hn, ↓reduceIte, b]
        exact norm_spectralIncTerm_le_pi C hH₁ hH₂ j k hn (hf.trans
          (le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast Int.one_le_abs hn)))
    have hs := hb_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hterm hb_sum)
  set M := ∑' n : ℤ, b n; rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun f : ℝ ↦ (4 * M) * |f| ^ (1 + Hj + Hk)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous fun f : ℝ ↦ (4 * M) * |f| ^ (1 + Hj + Hk) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
    simpa [Real.zero_rpow (by linarith : 1 + Hj + Hk ≠ 0)] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [mem_nhdsWithin.mpr ⟨Ioo (-1) 1, isOpen_Ioo, ⟨by norm_num, by norm_num⟩,
    fun _ h ↦ h⟩] with f hf
  have hfab : |f| ≤ 1 := (abs_lt.mpr hf.1).le; have hfp : 0 < |f| := abs_pos.mpr hf.2
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hfp.le _)]
  have hrpow : f ^ 2 / |f| ^ (1 - Hj - Hk) = |f| ^ (1 + Hj + Hk) := by
    rw [← sq_abs f, show |f| ^ 2 = |f| ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hfp]; congr 1; ring
  calc _ ≤ (4 * f ^ 2) * M / |f| ^ (1 - Hj - Hk) := by
        gcongr
        · exact norm_exp_neg_I_mul_sub_one_sq_le f hfab
        · exact htail f (hfab.trans (by linarith [Real.two_le_pi]))
    _ = (4 * M) * |f| ^ (1 + Hj + Hk) := by rw [← hrpow]; ring

private lemma tendsto_spectralInc_div_rpow_zero_aux (C : Fin 2 → Fin 2 → ℂ) {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (j k : Fin 2)
    (s : Set ℝ) (hs : s ⊆ {0}ᶜ) (sgn : ℝ) (limC : ℂ) (habs : ∀ f ∈ s, |f| = sgn * f)
    (hpos : ∀ f ∈ s, 0 < sgn * f)
    (h0 : ∀ f ∈ s, spectralIncTerm C H₁ H₂ j k f 0 =
      ((((sgn * f) ^ (1 - (if j = 0 then H₁ else H₂) - (if k = 0 then H₁ else H₂)) /
        f ^ 2 : ℝ) : ℂ)) * limC) :
    let Hj := if j = 0 then H₁ else H₂; let Hk := if k = 0 then H₁ else H₂
    Tendsto (fun f : ℝ ↦ spectralInc C H₁ H₂ j k f / (((sgn * f) ^ (1 - Hj - Hk) : ℝ) : ℂ))
      (𝓝[s] (0 : ℝ)) (𝓝 limC) := by
  dsimp only; set Hj := if j = 0 then H₁ else H₂; set Hk := if k = 0 then H₁ else H₂
  have hmain : Tendsto (fun f : ℝ ↦
      (((‖1 - Complex.exp (-Complex.I * (f : ℂ))‖ ^ 2 / f ^ 2 : ℝ) : ℂ)) * limC)
      (𝓝[s] (0 : ℝ)) (𝓝 (((1 : ℝ) : ℂ) * limC)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_norm_one_sub_cexp_sq_div_sq.mono_left (nhdsWithin_mono 0 hs))).mul_const _
  have htail := (tendsto_spectralInc_tail_zero C hH₁ hH₂ j k).mono_left (nhdsWithin_mono 0 hs)
  have hsum : Tendsto (fun f : ℝ ↦
      (((‖1 - Complex.exp (-Complex.I * (f : ℂ))‖ ^ 2 / f ^ 2 : ℝ) : ℂ)) * limC +
      (((‖1 - Complex.exp (-Complex.I * (f : ℂ))‖ ^ 2 : ℝ) : ℂ)) *
        (∑' n : ℤ, if n = 0 then (0 : ℂ) else spectralIncTerm C H₁ H₂ j k f n) /
        (((|f| ^ (1 - Hj - Hk) : ℝ) : ℂ))) (𝓝[s] (0 : ℝ)) (𝓝 limC) := by
    simpa only [Complex.ofReal_one, one_mul, add_zero] using hmain.add htail
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with f hf
  rw [spectralInc_apply, (summable_spectralIncTerm C hH₁ hH₂ j k f).tsum_eq_add_tsum_ite 0,
    mul_add, add_div, habs f hf, h0 f hf]
  congr 1
  have hr : ((sgn * f) ^ (1 - Hj - Hk) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (hpos f hf) _).ne'
  dsimp only [Hj, Hk] at hr ⊢; push_cast [Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr hr, Complex.ofReal_ne_zero.mpr (hs hf)]

/-- **Theorem 3 (`thm:spectral_vfbm_inc`, zero-frequency asymptotic `f → 0⁺`)**:
`⟨S^Δ_{jk}(f)⟩ / f^{1 - H_j - H_k} → c_{jk}` as `f → 0⁺`. -/
theorem tendsto_spectralInc_div_rpow_zero_right (C : Fin 2 → Fin 2 → ℂ) {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (j k : Fin 2) :
    let Hj := if j = 0 then H₁ else H₂; let Hk := if k = 0 then H₁ else H₂
    Tendsto (fun f : ℝ ↦ spectralInc C H₁ H₂ j k f / ((f ^ (1 - Hj - Hk) : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (C j k)) := by
  refine (tendsto_spectralInc_div_rpow_zero_aux C hH₁ hH₂ j k (Ioi 0) (fun _ h ↦ ne_of_gt h)
    1 (C j k) (fun f (hf : 0 < f) ↦ by rw [abs_of_pos hf, one_mul])
    (fun f (hf : 0 < f) ↦ by simpa using hf) (fun f (hf : 0 < f) ↦ by
      rw [spectralIncTerm_apply]; simp [hf.ne', hf])).congr fun f ↦ by simp [one_mul]

/-- **Theorem 3 (`thm:spectral_vfbm_inc`, zero-frequency asymptotic `f → 0⁻`)**:
`⟨S^Δ_{jk}(f)⟩ / (-f)^{1 - H_j - H_k} → conj(c_{jk})` as `f → 0⁻`. -/
theorem tendsto_spectralInc_div_rpow_zero_left (C : Fin 2 → Fin 2 → ℂ) {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (j k : Fin 2) :
    let Hj := if j = 0 then H₁ else H₂; let Hk := if k = 0 then H₁ else H₂
    Tendsto (fun f : ℝ ↦ spectralInc C H₁ H₂ j k f / (((-f) ^ (1 - Hj - Hk) : ℝ) : ℂ))
      (𝓝[<] (0 : ℝ)) (𝓝 (star (C j k))) := by
  refine (tendsto_spectralInc_div_rpow_zero_aux C hH₁ hH₂ j k (Iio 0) (fun _ h ↦ ne_of_lt h)
    (-1) (star (C j k)) (fun f (hf : f < 0) ↦ by rw [abs_of_neg hf, neg_one_mul])
    (fun f (hf : f < 0) ↦ by simpa using neg_pos.mpr hf) (fun f (hf : f < 0) ↦ by
      rw [spectralIncTerm_apply]; simp [hf.ne, not_lt.mpr hf.le])).congr
    fun f ↦ by simp

/-- **Theorem 3 (Entrywise matrix zero-frequency asymptotic `(f^D ⟨S^Δ(f)⟩ f^D)_{jk} → C_{jk}`)**:
entrywise convergence as `f → 0⁺`. -/
theorem tendsto_spectralIncMatrix_entry_zero_right (C : Matrix (Fin 2) (Fin 2) ℂ) {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (j k : Fin 2) :
    let fD : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun f ↦
      Matrix.diagonal ![((f ^ (H₁ - 1 / 2) : ℝ) : ℂ), ((f ^ (H₂ - 1 / 2) : ℝ) : ℂ)]
    Tendsto (fun f : ℝ ↦ (fD f * spectralIncMatrix C H₁ H₂ f * fD f) j k)
      (𝓝[>] (0 : ℝ)) (𝓝 (C j k)) := by
  dsimp only
  refine (tendsto_spectralInc_div_rpow_zero_right (fun a b ↦ C a b) hH₁ hH₂ j k).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with f (hf : 0 < f)
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul,
    spectralIncMatrix_entry_eq_spectralInc C hH₁ hH₂ j k f]
  have hpow : f ^ ((if j = 0 then H₁ else H₂) - 1 / 2) *
      f ^ ((if k = 0 then H₁ else H₂) - 1 / 2) =
      (f ^ (1 - (if j = 0 then H₁ else H₂) - (if k = 0 then H₁ else H₂)))⁻¹ := by
    rw [← Real.rpow_add hf, ← Real.rpow_neg hf.le]; congr 1; ring
  have hd (i : Fin 2) : (![((f ^ (H₁ - 1 / 2) : ℝ) : ℂ), ((f ^ (H₂ - 1 / 2) : ℝ) : ℂ)] i) =
      ((f ^ ((if i = 0 then H₁ else H₂) - 1 / 2) : ℝ) : ℂ) := by fin_cases i <;> rfl
  rw [hd j, hd k, div_eq_mul_inv, ← Complex.ofReal_inv, ← hpow, Complex.ofReal_mul]; ring

/-- **Theorem 3 (Matrix zero-frequency asymptotic `f^D ⟨S^Δ(f)⟩ f^D → C` as `f → 0⁺`)**:
full `Matrix (Fin 2) (Fin 2) ℂ` limit. -/
theorem tendsto_spectralIncMatrix_scale_zero_right (C : Matrix (Fin 2) (Fin 2) ℂ) {H₁ H₂ : ℝ}
    (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) :
    let fD : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun f ↦
      Matrix.diagonal ![((f ^ (H₁ - 1 / 2) : ℝ) : ℂ), ((f ^ (H₂ - 1 / 2) : ℝ) : ℂ)]
    Tendsto (fun f : ℝ ↦ fD f * spectralIncMatrix C H₁ H₂ f * fD f) (𝓝[>] (0 : ℝ)) (𝓝 C) :=
  ((continuous_matrixOf.mpr continuous_id).tendsto _).comp
    (tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun k ↦
      tendsto_spectralIncMatrix_entry_zero_right C hH₁ hH₂ j k)

/-- **Erratum 7 (`thm:spectral_vfbm_inc`, Eq. 20 / L536 off-diagonal `c_wb`)**:
evaluating `spectralInc` with the printed `cWBPaper` off-diagonal prefactor `1 / (2π)` yields
`1 / 4` of the true increment cross-covariance on a genuine continuous well-balanced 2D fBm at
`H₁ = 1 / 4`, `H₂ = 3 / 4`, `σ₁ = σ₂ = 1`, `ρ = 1`. -/
theorem erratum_cWBPaper_spectral_moment :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Zwb : Fin 2 → ℝ → Ω → ℝ),
      let hH₁ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      let hH₂ : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      (∃ (B₁ B₂ : ℝ → Ω → ℝ) (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P)
          (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P),
          IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P ∧
          (∀ j ω, Continuous (Zwb j · ω)) ∧
          ∀ j t, Zwb j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ 1 1 1 j t) ∧
      (∫ f in Ioo (-Real.pi) Real.pi,
          spectralInc (cWBPaper (1 / 4) (3 / 4) 1 1 1) (1 / 4) (3 / 4) 0 1 f =
        (1 / 4 : ℂ) * (cov[inc2DFbm Zwb 1 0 0, inc2DFbm Zwb 1 1 0; P] : ℂ)) ∧
      (∫ f in Ioo (-Real.pi) Real.pi,
          spectralInc (cWBPaper (1 / 4) (3 / 4) 1 1 1) (1 / 4) (3 / 4) 0 1 f ≠
        (cov[inc2DFbm Zwb 1 0 0, inc2DFbm Zwb 1 1 0; P] : ℂ)) := by
  obtain ⟨Ω, mΩ, P, hP, B₁, B₂, hB₁, hB₂, hind⟩ := exists_indep_twoSidedFBM_half
  have hH₁ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hH₂ : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hρ1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨Zwb, hcont, hmod, _, _, _⟩ := exists_continuous_wb2DFbm hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ1
  have hmoment := spectral_moment_wb2DFbmCont hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ1 hmod 0 0 1
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at hmoment
  have hscale (f : ℝ) : spectralInc (cWBPaper (1 / 4) (3 / 4) 1 1 1) (1 / 4) (3 / 4) 0 1 f =
      (1 / 4 : ℂ) * spectralInc (cWB (1 / 4) (3 / 4) 1 1 1) (1 / 4) (3 / 4) 0 1 f := by
    have hoff := cWB_paper_offdiag (1 / 4) (3 / 4) 1 1 1 (by decide : (0 : Fin 2) ≠ 1)
    have hstar : star (cWBPaper (1 / 4) (3 / 4) 1 1 1 0 1) =
        (1 / 4 : ℂ) * star (cWB (1 / 4) (3 / 4) 1 1 1 0 1) := by
      rw [hoff, star_mul', show star (1 / 4 : ℂ) = (1 / 4 : ℂ) by norm_num, mul_comm]
    have hterm (n : ℤ) : spectralIncTerm (cWBPaper (1 / 4) (3 / 4) 1 1 1) (1 / 4) (3 / 4) 0 1 f n =
        (1 / 4 : ℂ) * spectralIncTerm (cWB (1 / 4) (3 / 4) 1 1 1) (1 / 4) (3 / 4) 0 1 f n := by
      rw [spectralIncTerm_apply, spectralIncTerm_apply]; dsimp only
      by_cases hu0 : f + 2 * Real.pi * (n : ℝ) = 0
      · simp [hu0]
      · rcases lt_or_gt_of_ne hu0 with hn | hp <;>
          [simp only [hu0, not_lt.mpr hn.le, ↓reduceIte, hstar];
           simp only [hu0, hp, ↓reduceIte, hoff]] <;> ring
    rw [spectralInc_apply, spectralInc_apply]; simp_rw [hterm, tsum_mul_left]; ring
  have hint_eq : ∫ f in Ioo (-Real.pi) Real.pi,
      spectralInc (cWBPaper (1 / 4) (3 / 4) 1 1 1) (1 / 4) (3 / 4) 0 1 f =
      (1 / 4 : ℂ) * (cov[inc2DFbm Zwb 1 0 0, inc2DFbm Zwb 1 1 0; P] : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun f _ ↦ hscale f, integral_const_mul, hmoment]
  have hcov_pos : 0 < cov[inc2DFbm Zwb 1 0 0, inc2DFbm Zwb 1 1 0; P] := by
    rw [covariance_inc_wb2DFbmCont hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ1 hmod 1 0 1 0 0]
    simp only [↓reduceIte, one_ne_zero, mul_one, rhoWBMat_offdiag _ _ _ zero_ne_one, sub_self,
      zero_add, zero_sub, abs_one, abs_neg, abs_zero, show (1 / 4 + 3 / 4 : ℝ) = 1 by norm_num,
      Real.one_rpow, Real.zero_rpow one_ne_zero, mul_zero, sub_zero, show (1 + 1 : ℝ) = 2 by ring,
      div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), rho12WB_def]
    have hG1 : 0 < Real.Gamma (2 * (1 / 4 : ℝ) + 1) := Real.Gamma_pos_of_pos (by norm_num)
    have hG2 : 0 < Real.Gamma (2 * (3 / 4 : ℝ) + 1) := Real.Gamma_pos_of_pos (by norm_num)
    have hG3 : 0 < Real.Gamma (2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    have hS1 : 0 < Real.sin ((1 / 4 : ℝ) * Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hS2 : 0 < Real.sin ((3 / 4 : ℝ) * Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hS3 : 0 < Real.sin ((1 / 2 : ℝ) * Real.pi) := by
      rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two]; exact zero_lt_one
    positivity
  refine ⟨Ω, mΩ, P, hP, Zwb, ⟨B₁, B₂, hB₁, hB₂, hind, hcont, hmod⟩, hint_eq, fun heq ↦ ?_⟩
  rw [hint_eq] at heq
  have h0 : (3 / 4 : ℂ) * (cov[inc2DFbm Zwb 1 0 0, inc2DFbm Zwb 1 1 0; P] : ℂ) = 0 := by
    linear_combination -heq
  rcases mul_eq_zero.mp h0 with h | h
  · norm_num at h
  · exact hcov_pos.ne' (Complex.ofReal_eq_zero.mp h)

end Papers.arxiv_2509_07537
