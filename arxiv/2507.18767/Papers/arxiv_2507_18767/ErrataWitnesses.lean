module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mia Gabriella Escobar, Valentin Garcia,
   Anastasiia Minenkova, "Early State Exclusion in 7-Qubit Spin Chains", arXiv:2507.18767 (v1),
   https://arxiv.org/abs/2507.18767. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.NoncommProd
public import Papers.arxiv_2507_18767.NoESE
public import Papers.arxiv_2507_18767.WithESE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# Concrete Lean 4 Witnesses for Source Discrepancies in `arXiv:2507.18767v1`

Verified counterexamples and sharpness witnesses on canonical `Mathlib`, `PaperLib`, and paper
carriers (`Matrix.persymmetricJacobiWitnessFin2`, `Matrix.symTridiag`, `jacobi7`, `noESEF`,
`noESEG`, `amp7`, and `withESETestPoint`) under standard Lean axioms, corresponding to the
discrepancies documented in `README.md#formalization-notes`:

1. **Section 1**: even-order (`2 × 2`) counterexample to `T = π` earliest PST under coprime
   positive spectrum (`erratum_even_order_coprime_earliest_pst`), and `3 × 3` persymmetric PST
   counterexample showing `1 ≤ j ≤ N - 1` omits endpoint symmetry
   (`erratum_symmetric_spectrum_endpoints`).
2. **Section 2.2**: Sylvester numerator typo `J - λ_j I` failing idempotence, projector identity,
   and exponential reconstruction (`erratum_sylvester_numerator_typo`), missing `-1 / (x^2 y^2 z^2)`
   denominator in the `λ = 0` inner product (`erratum_sylvester_inner_zero_denom`), and missing
   denominator plus missing imaginary unit `i` in the `±x` block
   (`erratum_sylvester_inner_x_denom_and_i`).
3. **Section 3.1 / Theorem 3.2**: `noESEG` global maximum and `noESEF` lower-bound discrepancies
   (`erratum_noESE_g_max_and_f_lower`), dropped `-1` in `noESEG` at the right endpoint
   (`erratum_noESE_g_endpoint_formula`), misprinted reparameterized upper endpoint
   (`erratum_noESE_reparam_endpoint`), unrestricted Chebyshev sine lemma counterexample
   (`erratum_sinelemma_unrestricted`), Region 2 direction/sign reversals
   (`erratum_noESE_region2_bounds`), and Taylor lower-bound and `A(0)` vs `R(0)` discrepancies
   (`erratum_taylor_lower_bound_and_A0`).
4. **Section 3.2 / Theorem 3.4**: truncated test-point index range `0 ≤ k ≤ 2m - 1` missing the
   final sign change (`erratum_withESE_testpoint_range`).
5. **Section 4**: absence of ESE for `{0, ±1, ±4, ±7}` (`erratum_figure6_no_ese`, referencing
   `not_hasESE_spectrum_1_4_7`).
-/

@[expose] public section

namespace Papers.arxiv_2507_18767

open Matrix Polynomial
open scoped BigOperators Nat

/-! ### 1. Section 1: Earliest PST Time and Symmetric-Spectrum Endpoints -/

section SectionOneErrata

/-- Even-order counterexample: `persymmetricJacobiWitnessFin2` is a `2 × 2` persymmetric Jacobi
matrix with symmetric spectrum `{-1, 1}` and coprime positive eigenvalue `1`, yet it realizes PST
at `π / 2 < π` and does not realize PST at `π`. -/
theorem erratum_even_order_coprime_earliest_pst :
    let hJ := Matrix.isPersymmetricJacobiMatrix_persymmetricJacobiWitnessFin2
    IsSymmetricSpectrum hJ.isJacobiMatrix.orderedEigenvalues ∧
      hJ.isJacobiMatrix.orderedEigenvalues 1 = 1 ∧
      RealizesPST Matrix.persymmetricJacobiWitnessFin2 (Real.pi / 2) ∧
      Real.pi / 2 < Real.pi ∧
      ¬ RealizesPST Matrix.persymmetricJacobiWitnessFin2 Real.pi ∧
      ¬ IsEarliestPSTTime Matrix.persymmetricJacobiWitnessFin2 Real.pi := by
  dsimp only
  set hJ := Matrix.isPersymmetricJacobiMatrix_persymmetricJacobiWitnessFin2
  obtain ⟨hlam0, hlam1, -, hPST_half⟩ := Matrix.persymmetricJacobiWitnessFin2_properties
  have hsym : IsSymmetricSpectrum hJ.isJacobiMatrix.orderedEigenvalues := by
    rw [isSymmetricSpectrum_iff]
    intro k
    fin_cases k <;> simp [hlam0, hlam1]
  have hnot_pi : ¬ RealizesPST Matrix.persymmetricJacobiWitnessFin2 Real.pi := by
    intro hpi
    obtain ⟨-, hgaps⟩ := (realizesPST_iff_kay hJ.isJacobiMatrix Real.pi_pos).mp hpi
    obtain ⟨m, hm⟩ := hgaps 0
    rw [show (0 : Fin 1).succ = 1 from rfl, show (0 : Fin 1).castSucc = 0 from rfl, hlam1, hlam0,
      mul_div_cancel_right₀ _ Real.pi_ne_zero] at hm
    have hm_nat : 2 = 2 * m + 1 := Nat.cast_injective (R := ℝ) (by push_cast; linarith)
    omega
  refine ⟨hsym, hlam1, (realizesPST_iff _ _).mpr hPST_half, by linarith [Real.pi_pos], hnot_pi,
    fun he ↦ hnot_pi ((isEarliestPSTTime_iff _ _).mp he).2.1⟩

/-- Symmetric-spectrum endpoint counterexample: the `3 × 3` persymmetric Jacobi matrix with
diagonal `![0, 2, 0]` and off-diagonals `![√(3 / 2), √(3 / 2)]` has ordered eigenvalues
`![-1, 0, 3]` and realizes PST at `π`, satisfying `λ_j = -λ_{2 - j}` for `1 ≤ j ≤ 1` while
failing `λ_0 = -λ_2`. -/
theorem erratum_symmetric_spectrum_endpoints :
    let J : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.symTridiag 3 ![0, 2, 0] ![Real.sqrt (3 / 2), Real.sqrt (3 / 2)]
    ∃ hJ : J.IsPersymmetricJacobiMatrix,
      hJ.isJacobiMatrix.orderedEigenvalues = ![-1, 0, 3] ∧
      RealizesPST J Real.pi ∧
      (∀ j : Fin 3, 1 ≤ j.1 → j.1 ≤ 1 →
        hJ.isJacobiMatrix.orderedEigenvalues j = -hJ.isJacobiMatrix.orderedEigenvalues j.rev) ∧
      hJ.isJacobiMatrix.orderedEigenvalues 0 ≠ -hJ.isJacobiMatrix.orderedEigenvalues 2 := by
  let a : Fin 3 → ℝ := ![0, 2, 0]
  let b : Fin 2 → ℝ := ![Real.sqrt (3 / 2), Real.sqrt (3 / 2)]
  let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.symTridiag 3 a b
  have hb_pos : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hPJ : J.IsPersymmetricJacobiMatrix := by
    rw [isPersymmetricJacobiMatrix_symTridiag_iff]
    refine ⟨fun i ↦ by fin_cases i <;> exact hb_pos, fun i ↦ by fin_cases i <;> rfl,
      fun i ↦ by fin_cases i <;> rfl⟩
  have hb_ne : ∀ i : Fin 2, b i ≠ 0 := fun i ↦ by fin_cases i <;> exact hb_pos.ne'
  have hbsq : (Real.sqrt (3 / 2)) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have ha1 : a 1 = 2 := rfl
  have ha2 : a 2 = 0 := rfl
  have hb0 : b 0 ^ 2 = 3 / 2 := hbsq
  have hb1 : b 1 ^ 2 = 3 / 2 := hbsq
  have hp0 : jacobiRecPoly a b 0 = 1 := jacobiRecPoly_zero a b
  have hp1 : jacobiRecPoly a b 1 = X := by
    rw [jacobiRecPoly_one]; simp [a]
  have hp2 : jacobiRecPoly a b 2 = X ^ 2 - C 2 * X - C (3 / 2) := by
    rw [jacobiRecPoly_add_two, hp1, hp0]
    change (X - C (a 1)) * X - C (b 0 ^ 2) * 1 = _
    rw [ha1, hb0, mul_one]
    ring
  have hp3 : jacobiRecPoly a b 3 = (X - C (-1)) * (X - C 0) * (X - C 3) := by
    rw [jacobiRecPoly_add_two, hp2, hp1]
    change (X - C (a 2)) * (X ^ 2 - C 2 * X - C (3 / 2)) - C (b 1 ^ 2) * X = _
    have hC1 : C (3 / 2 : ℝ) + C (3 / 2 : ℝ) = C 3 := by rw [← map_add]; norm_num
    have hC2 : C (2 : ℝ) = C 3 + C (-1) := by rw [← map_add]; norm_num
    have hC3 : C (-1 : ℝ) * C 3 = -C 3 := by rw [map_neg, map_one, neg_one_mul]
    have hC_rhs : (X - C (-1 : ℝ)) * X * (X - C 3) =
        X ^ 3 - (C 3 + C (-1)) * X ^ 2 + C (-1) * C 3 * X := by ring
    rw [ha2, hb1, map_zero, sub_zero, hC_rhs, hC3, ← hC2, ← hC1]
    ring
  have hchar : J.charpoly = (X - C (-1)) * (X - C 0) * (X - C 3) := by
    rw [← jacobiRecPoly_last_eq_charpoly a b hb_ne, hp3]
  set lam := hPJ.isJacobiMatrix.orderedEigenvalues
  have hprod : (X - C (lam 0)) * (X - C (lam 1)) * (X - C (lam 2)) =
      (X - C (-1)) * (X - C 0) * (X - C 3) := by
    rw [← hchar, hPJ.isJacobiMatrix.charpoly_eq_prod_orderedEigenvalues, Fin.prod_univ_three]
  have hroot (r : ℝ) (hr : r = -1 ∨ r = 0 ∨ r = 3) :
      lam 0 = r ∨ lam 1 = r ∨ lam 2 = r := by
    have hev := congrArg (Polynomial.eval r) hprod
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hev
    have hrhs : (r - -1) * (r - 0) * (r - 3) = 0 := by
      rcases hr with rfl | rfl | rfl <;> norm_num
    rw [hrhs, mul_eq_zero, mul_eq_zero] at hev
    rcases hev with (h0 | h1) | h2
    · exact Or.inl (sub_eq_zero.mp h0).symm
    · exact Or.inr (Or.inl (sub_eq_zero.mp h1).symm)
    · exact Or.inr (Or.inr (sub_eq_zero.mp h2).symm)
  have hm1 := hroot (-1) (Or.inl rfl)
  have h0 := hroot 0 (Or.inr (Or.inl rfl))
  have h3 := hroot 3 (Or.inr (Or.inr rfl))
  have h01 : lam 0 < lam 1 := hPJ.isJacobiMatrix.orderedEigenvalues_strictMono (by decide)
  have h12 : lam 1 < lam 2 := hPJ.isJacobiMatrix.orderedEigenvalues_strictMono (by decide)
  have hlam0 : lam 0 = -1 := by
    rcases hm1 with h | h | h <;> rcases h0 with h' | h' | h' <;>
      rcases h3 with h'' | h'' | h'' <;> linarith
  have hlam1 : lam 1 = 0 := by
    rcases hm1 with h | h | h <;> rcases h0 with h' | h' | h' <;>
      rcases h3 with h'' | h'' | h'' <;> linarith
  have hlam2 : lam 2 = 3 := by
    rcases hm1 with h | h | h <;> rcases h0 with h' | h' | h' <;>
      rcases h3 with h'' | h'' | h'' <;> linarith
  have heig : lam = ![-1, 0, 3] := by
    ext k; fin_cases k <;> simp [hlam0, hlam1, hlam2]
  have hpst : RealizesPST J Real.pi := by
    rw [realizesPST_iff_kay hPJ.isJacobiMatrix Real.pi_pos]
    refine ⟨hPJ.isCentrosymmetric, fun k ↦ ?_⟩
    fin_cases k
    · refine ⟨0, ?_⟩
      change lam 1 - lam 0 = _
      rw [hlam1, hlam0]; field_simp [Real.pi_ne_zero]; norm_num
    · refine ⟨1, ?_⟩
      change lam 2 - lam 1 = _
      rw [hlam2, hlam1]; field_simp [Real.pi_ne_zero]; norm_num
  refine ⟨hPJ, heig, hpst, fun j hj1 hj2 ↦ ?_, ?_⟩
  · fin_cases j
    · simp at hj1
    · change lam 1 = -lam 1; rw [hlam1, neg_zero]
    · simp at hj2
  · change lam 0 ≠ -lam 2; rw [hlam0, hlam2]; norm_num

end SectionOneErrata

/-! ### 2. Section 2.2: Sylvester Covariant and Inner-Product Errata -/

section SectionTwoErrata

private lemma prod_univ_seven_eq {M : Type*} [CommMonoid M] (f : Fin 7 → M) :
    ∏ i : Fin 7, f i = f 0 * (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * f 6))))) := by
  rw [show (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} by decide]
  (iterate 6 rw [Finset.prod_insert (by decide)]); rw [Finset.prod_singleton]

private lemma sum_univ_seven_eq {M : Type*} [AddCommMonoid M] (f : Fin 7 → M) :
    ∑ i : Fin 7, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) := by
  rw [show (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} by decide]
  (iterate 6 rw [Finset.sum_insert (by decide)]); rw [Finset.sum_singleton]

private lemma prod_erase_eq_mul_ite {m : ℕ} (k : Fin m) (g : Fin m → ℝ) :
    ∏ i ∈ Finset.univ.erase k, g i = ∏ i : Fin m, if i = k then (1 : ℝ) else g i := by
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ if i = k then (1 : ℝ) else g i)
      (Finset.mem_univ k), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
  exact Finset.prod_congr rfl fun i hi ↦
    (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).1).symm

private lemma prod_erase_sub_123 (k : Fin 7) :
    let v : Fin 7 → ℝ := symmetricSevenSpectrum 1 2 3
    ∏ i ∈ Finset.univ.erase k, (v k - v i) = ![720, -120, 48, -36, 48, -120, 720] k := by
  dsimp only
  set v : Fin 7 → ℝ := symmetricSevenSpectrum 1 2 3
  have hid : ∏ i ∈ Finset.univ.erase k, (v k - v i) =
      ∏ i : Fin 7, if i = k then (1 : ℝ) else v k - v i :=
    prod_erase_eq_mul_ite k (fun i ↦ v k - v i)
  rw [hid, prod_univ_seven_eq]
  fin_cases k <;> simp [v, symmetricSevenSpectrum_apply] <;> norm_num

private lemma jacobiWeight_123 (k : Fin 7) :
    jacobiWeight (symmetricSevenSpectrum 1 2 3) k =
      ![1 / 720, 1 / 120, 1 / 48, 1 / 36, 1 / 48, 1 / 120, 1 / 720] k := by
  set v : Fin 7 → ℝ := symmetricSevenSpectrum 1 2 3
  have hid : ∏ i ∈ Finset.univ.erase k, |v k - v i| =
      ∏ i : Fin 7, if i = k then (1 : ℝ) else |v k - v i| :=
    prod_erase_eq_mul_ite k (fun i ↦ |v k - v i|)
  rw [jacobiWeight_def, hid, prod_univ_seven_eq]
  fin_cases k <;> simp [v, symmetricSevenSpectrum_apply] <;> norm_num

private lemma aeval_j123_mulVec_single_zero (f : ℝ[X]) :
    (Polynomial.aeval (jacobi7 1 2 3) f *ᵥ Pi.single 0 1) 0 =
      (f.eval (-3) + f.eval 3) / 64 + 3 * (f.eval (-2) + f.eval 2) / 32 +
        15 * (f.eval (-1) + f.eval 1) / 64 + 5 * f.eval 0 / 16 := by
  have hPJ := isPersymmetricJacobiMatrix_jacobi7 (x := 1) (y := 2) (z := 3)
    one_pos (by norm_num) (by norm_num)
  have heig := orderedEigenvalues_jacobi7 (x := 1) (y := 2) (z := 3)
    one_pos (by norm_num) (by norm_num)
  have hdot := hPJ.isJacobiMatrix.dotProduct_aeval_single_zero f 1
  rw [map_one, one_mulVec, dotProduct_single, mul_one, jacobiPolyInner_def,
    sum_univ_seven_eq] at hdot
  have hsum_w : ∑ j : Fin 7, jacobiWeight (symmetricSevenSpectrum 1 2 3) j = 4 / 45 := by
    rw [sum_univ_seven_eq]
    simp only [jacobiWeight_123, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hsq (k : Fin 7) : (hPJ.isJacobiMatrix.orderedEigenvector k 0) ^ 2 =
      ![1 / 64, 3 / 32, 15 / 64, 5 / 16, 15 / 64, 3 / 32, 1 / 64] k := by
    rw [hPJ.orderedEigenvector_sq_zero_eq_div k, heig, hsum_w, jacobiWeight_123 k]
    fin_cases k <;> simp <;> norm_num
  rw [hdot]
  simp only [eval_one, mul_one, heig, symmetricSevenSpectrum_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hsq 0, hsq 1, hsq 2, hsq 3, hsq 4, hsq 5, hsq 6]
  ring

private lemma j123_charpoly_and_nodal :
    let J := jacobi7 1 2 3
    let v : Fin 7 → ℝ := symmetricSevenSpectrum 1 2 3
    Function.Injective v ∧
      J.charpoly = ∏ k : Fin 7, (X - C (v k)) ∧
      Polynomial.aeval J (Lagrange.nodal Finset.univ v) = 0 := by
  have hPJ := isPersymmetricJacobiMatrix_jacobi7 (x := 1) (y := 2) (z := 3)
    one_pos (by norm_num) (by norm_num)
  have heig := orderedEigenvalues_jacobi7 (x := 1) (y := 2) (z := 3)
    one_pos (by norm_num) (by norm_num)
  have hchar :
      (jacobi7 1 2 3).charpoly = ∏ k : Fin 7, (X - C (symmetricSevenSpectrum 1 2 3 k)) := by
    rw [hPJ.isJacobiMatrix.charpoly_eq_prod_orderedEigenvalues, heig]
  exact ⟨(symmetricSevenSpectrum_strictMono one_pos (by norm_num) (by norm_num)).injective,
    hchar, aeval_nodal_univ_eq_zero_of_charpoly_eq_prod hchar⟩

private lemma j123C_charpoly_and_nodal :
    let JC := (jacobi7 1 2 3).map Complex.ofReal
    let vC : Fin 7 → ℂ := fun k ↦ (symmetricSevenSpectrum 1 2 3 k : ℂ)
    Function.Injective vC ∧
      JC.charpoly = ∏ k : Fin 7, (X - C (vC k)) ∧
      Polynomial.aeval JC (Lagrange.nodal Finset.univ vC) = 0 := by
  obtain ⟨hv, hcharR, -⟩ := j123_charpoly_and_nodal
  have hcharC : ((jacobi7 1 2 3).map Complex.ofReal).charpoly =
      ∏ k : Fin 7, (X - C ((symmetricSevenSpectrum 1 2 3 k : ℂ))) := by
    rw [show (jacobi7 1 2 3).map Complex.ofReal =
        (jacobi7 1 2 3).map (Complex.ofRealHom : ℝ →+* ℂ) from rfl,
      Matrix.charpoly_map, hcharR, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ by simp [Complex.ofRealHom_eq_coe]
  exact ⟨Complex.ofReal_injective.comp hv, hcharC,
    aeval_nodal_univ_eq_zero_of_charpoly_eq_prod hcharC⟩

private lemma sylvesterProjector_j123_ne_zero (k : Fin 7) :
    Matrix.sylvesterProjector Finset.univ (symmetricSevenSpectrum 1 2 3) (jacobi7 1 2 3) k ≠ 0 := by
  obtain ⟨hv, hchar, -⟩ := j123_charpoly_and_nodal
  refine sylvesterProjector_ne_zero hv.injOn (Finset.mem_univ k) ?_
  rw [IsRoot.def, hchar, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

private lemma sylvesterProjector_j123C_ne_zero (k : Fin 7) :
    Matrix.sylvesterProjector Finset.univ (fun i ↦ (symmetricSevenSpectrum 1 2 3 i : ℂ))
      ((jacobi7 1 2 3).map Complex.ofReal) k ≠ 0 := by
  obtain ⟨hv, hchar, -⟩ := j123C_charpoly_and_nodal
  refine sylvesterProjector_ne_zero hv.injOn (Finset.mem_univ k) ?_
  rw [IsRoot.def, hchar, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

/-- Witness for the Frobenius covariant numerator typo `J - λ_j I`: on `jacobi7 1 2 3`, the
literal expression fails projector idempotence, differs from the true `0`-eigenvalue Sylvester
projector on site `0`, and fails the Sylvester matrix exponential sum at `t = π`. -/
theorem erratum_sylvester_numerator_typo :
    let J := jacobi7 1 2 3
    let JC := J.map Complex.ofReal
    let v : Fin 7 → ℝ := symmetricSevenSpectrum 1 2 3
    let vC : Fin 7 → ℂ := fun k ↦ (v k : ℂ)
    let wrongJ : Fin 7 → Matrix (Fin 7) (Fin 7) ℝ := fun j ↦
      (∏ i ∈ Finset.univ.erase j, (v j - v i))⁻¹ •
        (Finset.univ.erase j).noncommProd
          (fun _ ↦ J - v j • (1 : Matrix (Fin 7) (Fin 7) ℝ)) (fun _ _ _ _ _ ↦ Commute.refl _)
    wrongJ 3 ^ 2 ≠ wrongJ 3 ∧
      wrongJ 3 ≠ Matrix.sylvesterProjector Finset.univ v J 3 ∧
      (wrongJ 3 *ᵥ Pi.single 0 1) 0 = -47 / 48 ∧
      (Matrix.sylvesterProjector Finset.univ v J 3 *ᵥ Pi.single 0 1) 0 = 5 / 16 ∧
      (∑ j : Fin 7, Complex.exp (-Complex.I * (Real.pi : ℂ) * vC j) •
        (wrongJ j).map Complex.ofReal) ≠
        NormedSpace.exp ((-Complex.I * (Real.pi : ℂ)) • JC) := by
  dsimp only
  set J := jacobi7 1 2 3
  set JC := J.map Complex.ofReal
  set v : Fin 7 → ℝ := symmetricSevenSpectrum 1 2 3
  set vC : Fin 7 → ℂ := fun k ↦ (v k : ℂ)
  set w : Fin 7 → ℝ := fun j ↦ (∏ i ∈ Finset.univ.erase j, (v j - v i))⁻¹
  set wrongJ : Fin 7 → Matrix (Fin 7) (Fin 7) ℝ := fun j ↦
    w j • (Finset.univ.erase j).noncommProd
      (fun _ ↦ J - v j • (1 : Matrix (Fin 7) (Fin 7) ℝ)) (fun _ _ _ _ _ ↦ Commute.refl _)
  obtain ⟨hv, -, hannR⟩ := j123_charpoly_and_nodal
  obtain ⟨hvC, hcharC, hannC⟩ := j123C_charpoly_and_nodal
  have hwrong_poly (j : Fin 7) :
      wrongJ j = Polynomial.aeval J (C (w j) * (X - C (v j)) ^ 6) := by
    have hcard : (Finset.univ.erase j).card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hnp : (Finset.univ.erase j).noncommProd
        (fun _ ↦ J - v j • (1 : Matrix (Fin 7) (Fin 7) ℝ))
        (fun _ _ _ _ _ ↦ Commute.refl _) =
        (J - v j • (1 : Matrix (Fin 7) (Fin 7) ℝ)) ^ (Finset.univ.erase j).card :=
      Finset.noncommProd_eq_pow_card _ _ _ _ (fun _ _ ↦ rfl)
    refine (congrArg (w j • ·) hnp).trans ?_
    simp only [hcard, map_mul, map_pow, map_sub, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_one_mul]
  set P := Matrix.sylvesterProjector Finset.univ v J
  have hwrong_sum (j : Fin 7) :
      wrongJ j = ∑ k : Fin 7, (w j * (v k - v j) ^ 6) • P k := by
    rw [hwrong_poly j, Matrix.aeval_eq_sum_sylvesterProjector hv.injOn hannR]
    dsimp only [v, J, P]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
  have hmul_P (k j : Fin 7) :
      P k * wrongJ j = (w j * (v k - v j) ^ 6) • P k := by
    rw [hwrong_sum j, Finset.mul_sum, Finset.sum_eq_single k]
    · rw [Matrix.mul_smul, sylvesterProjector_mul_self hv.injOn hannR (Finset.mem_univ k)]
    · intro i _ hik
      rw [Matrix.mul_smul, sylvesterProjector_mul_of_ne hannR (Finset.mem_univ k)
        (Finset.mem_univ i) hik.symm, smul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hw3 : w 3 = -1 / 36 := by
    dsimp only [w]; rw [prod_erase_sub_123 3]; norm_num
  have hv0 : v 0 = -3 := by simp [v, symmetricSevenSpectrum_apply]
  have hv1 : v 1 = -2 := by simp [v, symmetricSevenSpectrum_apply]
  have hv2 : v 2 = -1 := by simp [v, symmetricSevenSpectrum_apply]
  have hv3 : v 3 = 0 := by simp [v, symmetricSevenSpectrum_apply]
  have hv4 : v 4 = 1 := by simp [v, symmetricSevenSpectrum_apply]
  have hv5 : v 5 = 2 := by simp [v, symmetricSevenSpectrum_apply]
  have hv6 : v 6 = 3 := by simp [v, symmetricSevenSpectrum_apply]
  have hP6_ne : P 6 ≠ 0 := sylvesterProjector_j123_ne_zero 6
  have hnot_idem : wrongJ 3 ^ 2 ≠ wrongJ 3 := by
    intro hidem
    have h6 := congrArg (P 6 * ·) hidem
    rw [sq, ← Matrix.mul_assoc, hmul_P 6 3, _root_.smul_mul_assoc, hmul_P 6 3, smul_smul] at h6
    rw [hw3, hv3, hv6] at h6
    norm_num at h6
    have hsub : (6561 / 16 + 81 / 4 : ℝ) • P 6 = 0 := by
      rw [add_smul, h6, neg_add_cancel]
    exact hP6_ne ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
  have hne_proj : wrongJ 3 ≠ P 3 := by
    intro hpeq
    have h3 := congrArg (P 3 * ·) hpeq
    rw [hmul_P 3 3, sylvesterProjector_mul_self hv.injOn hannR (Finset.mem_univ 3),
      sub_self, zero_pow (by decide), mul_zero, zero_smul] at h3
    exact sylvesterProjector_j123_ne_zero 3 h3.symm
  have hwrong_e0 : (wrongJ 3 *ᵥ Pi.single 0 1) 0 = -47 / 48 := by
    rw [hwrong_poly 3, aeval_j123_mulVec_single_zero, hw3, hv3]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    norm_num
  have hproj_e0 : (P 3 *ᵥ Pi.single 0 1) 0 = 5 / 16 := by
    dsimp only [P]
    rw [sylvesterProjector_def, aeval_j123_mulVec_single_zero]
    have hself : (Lagrange.basis Finset.univ v 3).eval (v 3) = 1 :=
      Lagrange.eval_basis_self hv.injOn (Finset.mem_univ 3)
    have hne (k : Fin 7) (hk : k ≠ 3) : (Lagrange.basis Finset.univ v 3).eval (v k) = 0 :=
      Lagrange.eval_basis_of_ne hk.symm (Finset.mem_univ k)
    rw [← hv0, ← hv1, ← hv2, ← hv3, ← hv4, ← hv5, ← hv6, hself, hne 0 (by decide),
      hne 1 (by decide), hne 2 (by decide), hne 4 (by decide), hne 5 (by decide), hne 6 (by decide)]
    norm_num
  have hnot_exp :
      (∑ j : Fin 7, Complex.exp (-Complex.I * (Real.pi : ℂ) * vC j) •
        (wrongJ j).map Complex.ofReal) ≠
        NormedSpace.exp ((-Complex.I * (Real.pi : ℂ)) • JC) := by
    intro hexp
    set PC := Matrix.sylvesterProjector Finset.univ vC JC
    have hC_map (j : Fin 7) :
        (wrongJ j).map Complex.ofReal =
          Polynomial.aeval JC ((C (w j) * (X - C (v j)) ^ 6).map Complex.ofRealHom) := by
      rw [hwrong_poly j, show JC = J.map (Complex.ofRealHom : ℝ →+* ℂ) from rfl, Matrix.aeval_map]
      rfl
    have hPC3_wrong (j : Fin 7) :
        PC 3 * (wrongJ j).map Complex.ofReal =
          ((w j * (0 - v j) ^ 6 : ℝ) : ℂ) • PC 3 := by
      rw [hC_map j, Matrix.aeval_eq_sum_sylvesterProjector hvC.injOn hannC, Finset.mul_sum,
        Finset.sum_eq_single 3]
      · rw [Matrix.mul_smul, sylvesterProjector_mul_self hvC.injOn hannC (Finset.mem_univ 3)]
        change (((C (w j) * (X - C (v j)) ^ 6).map Complex.ofRealHom).eval (vC 3)) • PC 3 = _
        have hvC3 : vC 3 = Complex.ofRealHom 0 := by
          simp only [vC, hv3, map_zero, Complex.ofReal_zero]
        rw [hvC3, Polynomial.eval_map_apply, Complex.ofRealHom_eq_coe]
        simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
      · intro i _ hi3
        rw [Matrix.mul_smul, sylvesterProjector_mul_of_ne hannC (Finset.mem_univ 3)
          (Finset.mem_univ i) hi3.symm, smul_zero]
      · intro h3; exact absurd (Finset.mem_univ 3) h3
    have hL : PC 3 * (∑ j : Fin 7, Complex.exp (-Complex.I * (Real.pi : ℂ) * vC j) •
        (wrongJ j).map Complex.ofReal) = (-47 / 15 : ℂ) • PC 3 := by
      rw [Finset.mul_sum]
      simp_rw [Matrix.mul_smul, hPC3_wrong, smul_smul, ← Finset.sum_smul]
      congr 1
      have hw_vals : ∀ j : Fin 7, w j = ![1 / 720, -1 / 120, 1 / 48, -1 / 36, 1 / 48, -1 / 120,
          1 / 720] j := fun j ↦ by
        dsimp only [w]; rw [prod_erase_sub_123 j]; fin_cases j <;> simp <;> norm_num
      have hexp_odd (n : ℤ) (hn : Odd n) :
          Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ)) = -1 := by
        obtain ⟨k, rfl⟩ := hn
        have harg : -Complex.I * (Real.pi : ℂ) * ((2 * k + 1 : ℤ) : ℂ) =
            -(Real.pi * Complex.I) + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow,
          mul_one, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      have hexp_even (n : ℤ) (hn : Even n) :
          Complex.exp (-Complex.I * (Real.pi : ℂ) * (n : ℂ)) = 1 := by
        obtain ⟨k, rfl⟩ := hn
        have harg : -Complex.I * (Real.pi : ℂ) * ((k + k : ℤ) : ℂ) =
            (-k : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]
      rw [sum_univ_seven_eq]
      have h0 : vC 0 = ((-3 : ℤ) : ℂ) := by simp only [vC, hv0]; norm_num
      have h1 : vC 1 = ((-2 : ℤ) : ℂ) := by simp only [vC, hv1]; norm_num
      have h2 : vC 2 = ((-1 : ℤ) : ℂ) := by simp only [vC, hv2]; norm_num
      have h3 : vC 3 = ((0 : ℤ) : ℂ) := by simp only [vC, hv3]; norm_num
      have h4 : vC 4 = ((1 : ℤ) : ℂ) := by simp only [vC, hv4]; norm_num
      have h5 : vC 5 = ((2 : ℤ) : ℂ) := by simp only [vC, hv5]; norm_num
      have h6 : vC 6 = ((3 : ℤ) : ℂ) := by simp only [vC, hv6]; norm_num
      rw [h0, h1, h2, h3, h4, h5, h6, hexp_odd (-3) ⟨-2, by omega⟩, hexp_even (-2) ⟨-1, by omega⟩,
        hexp_odd (-1) ⟨-1, by omega⟩, hexp_even 0 ⟨0, rfl⟩, hexp_odd 1 ⟨0, rfl⟩,
        hexp_even 2 ⟨1, rfl⟩, hexp_odd 3 ⟨1, rfl⟩, hw_vals 0, hw_vals 1, hw_vals 2, hw_vals 3,
        hw_vals 4, hw_vals 5, hw_vals 6, hv0, hv1, hv2, hv3, hv4, hv5, hv6]
      norm_num
    have hR : PC 3 * NormedSpace.exp ((-Complex.I * (Real.pi : ℂ)) • JC) = (1 : ℂ) • PC 3 := by
      rw [exp_smul_eq_sum_of_charpoly_eq_prod hvC hcharC (-Complex.I * (Real.pi : ℂ)),
        Finset.mul_sum, Finset.sum_eq_single 3]
      · rw [Matrix.mul_smul, sylvesterProjector_mul_self hvC.injOn hannC (Finset.mem_univ 3)]
        have hvC3 : vC 3 = 0 := by simp only [vC, hv3, Complex.ofReal_zero]
        change NormedSpace.exp ((-Complex.I * (Real.pi : ℂ)) * vC 3) • PC 3 = (1 : ℂ) • PC 3
        rw [hvC3, mul_zero, NormedSpace.exp_zero]
      · intro i _ hi3
        rw [Matrix.mul_smul, sylvesterProjector_mul_of_ne hannC (Finset.mem_univ 3)
          (Finset.mem_univ i) hi3.symm, smul_zero]
      · intro h3; exact absurd (Finset.mem_univ 3) h3
    have hPC3 := congrArg (PC 3 * ·) hexp
    rw [hL, hR] at hPC3
    have hdiff : ((-47 / 15 : ℂ) - 1) • PC 3 = 0 := by rw [sub_smul, hPC3, sub_self]
    exact sylvesterProjector_j123C_ne_zero 3 ((smul_eq_zero.mp hdiff).resolve_left (by norm_num))
  exact ⟨hnot_idem, hne_proj, hwrong_e0, hproj_e0, hnot_exp⟩

/-- Witness for the missing `-1 / (x^2 y^2 z^2)` denominator factor in the `λ = 0` Sylvester
inner product on `jacobi7 1 2 3`. -/
theorem erratum_sylvester_inner_zero_denom :
    let JC := (jacobi7 1 2 3).map Complex.ofReal
    let lhs := (((JC ^ 2 - (1 : ℂ) ^ 2 • 1) * (JC ^ 2 - (2 : ℂ) ^ 2 • 1) *
      (JC ^ 2 - (3 : ℂ) ^ 2 • 1)) *ᵥ Pi.single 0 1) 0
    let rhs : ℂ := (((2 : ℝ) ^ 2 - 1 ^ 2) * (3 ^ 2 - 2 ^ 2) /
      (2 * 2 ^ 2 * (1 ^ 2 - 2 ^ 2 + 3 ^ 2)) : ℝ)
    lhs = ((-45 / 4 : ℝ) : ℂ) ∧ rhs = ((5 / 16 : ℝ) : ℂ) ∧ lhs ≠ rhs := by
  dsimp only
  have hsyl := sylvester_inner_zero (x := 1) (y := 2) (z := 3) one_pos (by norm_num) (by norm_num)
  dsimp only at hsyl
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul] at hsyl
  push_cast at hsyl
  have hcoeff : -(1 / ((1 : ℂ) ^ 2 * (2 : ℂ) ^ 2 * (3 : ℂ) ^ 2)) = (-1 / 36 : ℂ) := by norm_num
  have hrhs : ((((2 : ℝ) ^ 2 - 1 ^ 2) * (3 ^ 2 - 2 ^ 2) /
      (2 * 2 ^ 2 * (1 ^ 2 - 2 ^ 2 + 3 ^ 2)) : ℝ) : ℂ) = ((5 / 16 : ℝ) : ℂ) := by
    norm_num
  rw [hcoeff] at hsyl
  have hlhs : ((((jacobi7 1 2 3).map Complex.ofReal ^ 2 - (1 : ℂ) ^ 2 • 1) *
      ((jacobi7 1 2 3).map Complex.ofReal ^ 2 - (2 : ℂ) ^ 2 • 1) *
      ((jacobi7 1 2 3).map Complex.ofReal ^ 2 - (3 : ℂ) ^ 2 • 1)) *ᵥ Pi.single 0 1) 0 =
      ((-45 / 4 : ℝ) : ℂ) := by
    push_cast at hsyl ⊢
    linear_combination -36 * hsyl
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Witness for the missing `1 / (x^2 (y^2 - x^2) (z^2 - x^2))` denominator at `t = 0` and the
missing imaginary unit `i` on `x J sin(xt)` at `t = π / 2` in the `±x` Sylvester term on
`jacobi7 1 2 3`. -/
theorem erratum_sylvester_inner_x_denom_and_i :
    let JC := (jacobi7 1 2 3).map Complex.ofReal
    let vC : Fin 7 → ℂ := fun k ↦ (symmetricSevenSpectrum 1 2 3 k : ℂ)
    let unscaledZero := (JC ^ 2 - (2 : ℂ) ^ 2 • 1) * (JC ^ 2 - (3 : ℂ) ^ 2 • 1) *
      ((Real.cos (1 * 0) : ℂ) • JC ^ 2 - ((1 : ℂ) * (Real.sin (1 * 0) : ℂ)) • JC)
    let noIBlock :=
      (1 / ((1 : ℂ) ^ 2 * ((2 : ℂ) ^ 2 - (1 : ℂ) ^ 2) * ((3 : ℂ) ^ 2 - (1 : ℂ) ^ 2))) •
        ((JC ^ 2 - (2 : ℂ) ^ 2 • 1) * (JC ^ 2 - (3 : ℂ) ^ 2 • 1) *
          ((Real.cos (1 * (Real.pi / 2)) : ℂ) • JC ^ 2 -
            ((1 : ℂ) * (Real.sin (1 * (Real.pi / 2)) : ℂ)) • JC))
    let pairBlock :=
      Complex.exp (Complex.I * ((1 * (Real.pi / 2) : ℝ) : ℂ)) •
        Matrix.sylvesterProjector Finset.univ vC JC 2 +
      Complex.exp (-Complex.I * ((1 * (Real.pi / 2) : ℝ) : ℂ)) •
        Matrix.sylvesterProjector Finset.univ vC JC 4
    (unscaledZero *ᵥ Pi.single 0 1) 0 = ((45 / 4 : ℝ) : ℂ) ∧
      (unscaledZero *ᵥ Pi.single 0 1) 0 ≠
        (((3 : ℝ) ^ 2 * (3 ^ 2 - 2 ^ 2) * Real.cos (1 * 0) /
          (2 * (3 ^ 2 - 1 ^ 2) * (1 ^ 2 - 2 ^ 2 + 3 ^ 2)) : ℝ) : ℂ) ∧
      noIBlock ^ 2 ≠ noIBlock ∧
      noIBlock ≠ pairBlock ∧
      noIBlock *ᵥ Pi.single 0 1 ≠ pairBlock *ᵥ Pi.single 0 1 := by
  dsimp only
  set J := jacobi7 1 2 3
  set JC := J.map Complex.ofReal
  set v : Fin 7 → ℝ := symmetricSevenSpectrum 1 2 3
  set vC : Fin 7 → ℂ := fun k ↦ (v k : ℂ)
  have hsylx := sylvester_inner_x (x := 1) (y := 2) (z := 3) one_pos (by norm_num) (by norm_num) 0
  dsimp only at hsylx
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul] at hsylx
  push_cast at hsylx
  have hcos0 : (Real.cos (1 * 0) : ℂ) = 1 := by simp
  have hsin0 : (Real.sin (1 * 0) : ℂ) = 0 := by simp
  have hcoeff : 1 / ((1 : ℂ) ^ 2 * ((2 : ℂ) ^ 2 - (1 : ℂ) ^ 2) * ((3 : ℂ) ^ 2 - (1 : ℂ) ^ 2)) =
      (1 / 24 : ℂ) := by norm_num
  rw [hcoeff] at hsylx
  simp only [mul_zero, Complex.cos_zero, Complex.sin_zero, zero_smul, sub_zero, one_smul] at hsylx
  have hlhs0 : (((JC ^ 2 - (2 : ℂ) ^ 2 • 1) * (JC ^ 2 - (3 : ℂ) ^ 2 • 1) *
      ((Real.cos (1 * 0) : ℂ) • JC ^ 2 - ((1 : ℂ) * (Real.sin (1 * 0) : ℂ)) • JC)) *ᵥ
      Pi.single 0 1) 0 = ((45 / 4 : ℝ) : ℂ) := by
    rw [hcos0, hsin0]
    simp only [mul_zero, zero_smul, sub_zero, one_smul]
    push_cast at hsylx ⊢
    linear_combination 24 * hsylx
  have hne0 : (((JC ^ 2 - (2 : ℂ) ^ 2 • 1) * (JC ^ 2 - (3 : ℂ) ^ 2 • 1) *
      ((Real.cos (1 * 0) : ℂ) • JC ^ 2 - ((1 : ℂ) * (Real.sin (1 * 0) : ℂ)) • JC)) *ᵥ
      Pi.single 0 1) 0 ≠
      (((3 : ℝ) ^ 2 * (3 ^ 2 - 2 ^ 2) * Real.cos (1 * 0) /
        (2 * (3 ^ 2 - 1 ^ 2) * (1 ^ 2 - 2 ^ 2 + 3 ^ 2)) : ℝ) : ℂ) := by
    rw [hlhs0, one_mul, Real.cos_zero]
    norm_num
  obtain ⟨hv, -, -⟩ := j123_charpoly_and_nodal
  obtain ⟨hvC, -, hannC⟩ := j123C_charpoly_and_nodal
  set PC := Matrix.sylvesterProjector Finset.univ vC JC
  let pNoI : ℂ[X] := C (1 / 24 : ℂ) * ((X ^ 2 - C 4) * (X ^ 2 - C 9) * (-X))
  have hv_vals : v 0 = -3 ∧ v 1 = -2 ∧ v 2 = -1 ∧ v 3 = 0 ∧ v 4 = 1 ∧ v 5 = 2 ∧
      v 6 = 3 := by
    simp [v, symmetricSevenSpectrum_apply]
  rcases hv_vals with ⟨hv0, hv1, hv2, hv3, hv4, hv5, hv6⟩
  have hnoI_eq :
      (1 / ((1 : ℂ) ^ 2 * ((2 : ℂ) ^ 2 - (1 : ℂ) ^ 2) * ((3 : ℂ) ^ 2 - (1 : ℂ) ^ 2))) •
        ((JC ^ 2 - (2 : ℂ) ^ 2 • 1) * (JC ^ 2 - (3 : ℂ) ^ 2 • 1) *
          ((Real.cos (1 * (Real.pi / 2)) : ℂ) • JC ^ 2 -
            ((1 : ℂ) * (Real.sin (1 * (Real.pi / 2)) : ℂ)) • JC)) = PC 2 - PC 4 := by
    have hc : (Real.cos (1 * (Real.pi / 2)) : ℂ) = 0 := by simp [Real.cos_pi_div_two]
    have hs : (Real.sin (1 * (Real.pi / 2)) : ℂ) = 1 := by simp [Real.sin_pi_div_two]
    rw [hcoeff, hc, hs]
    have haev : (1 / 24 : ℂ) • ((JC ^ 2 - (2 : ℂ) ^ 2 • 1) * (JC ^ 2 - (3 : ℂ) ^ 2 • 1) *
        ((0 : ℂ) • JC ^ 2 - ((1 : ℂ) * 1) • JC)) = Polynomial.aeval JC pNoI := by
      simp only [pNoI, zero_smul, one_mul, zero_sub, one_smul, map_mul, map_neg, map_sub,
        map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc]
      norm_num
    rw [haev, Matrix.aeval_eq_sum_sylvesterProjector hvC.injOn hannC, sum_univ_seven_eq]
    simp only [symmetricSevenSpectrum_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, pNoI, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_neg]
    push_cast
    norm_num
    simp only [← sub_eq_add_neg]
    rfl
  have hpair_eq :
      Complex.exp (Complex.I * ((1 * (Real.pi / 2) : ℝ) : ℂ)) • PC 2 +
        Complex.exp (-Complex.I * ((1 * (Real.pi / 2) : ℝ) : ℂ)) • PC 4 =
        Complex.I • (PC 2 - PC 4) := by
    have hexp_pos : Complex.exp (Complex.I * ((1 * (Real.pi / 2) : ℝ) : ℂ)) = Complex.I := by
      rw [one_mul, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hexp_neg : Complex.exp (-Complex.I * ((1 * (Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
      have harg : -Complex.I * ((1 * (Real.pi / 2) : ℝ) : ℂ) =
          -(Complex.I * ((1 * (Real.pi / 2) : ℝ) : ℂ)) := by ring
      rw [harg, Complex.exp_neg, hexp_pos, Complex.inv_I]
    rw [hexp_pos, hexp_neg, neg_smul, ← sub_eq_add_neg, ← smul_sub]
  have hnoI_sq : (PC 2 - PC 4) ^ 2 ≠ PC 2 - PC 4 := by
    intro hidem
    have hmul : PC 4 * (PC 2 - PC 4) ^ 2 = PC 4 * (PC 2 - PC 4) := congrArg (PC 4 * ·) hidem
    have h42 : PC 4 * PC 2 = 0 :=
      sylvesterProjector_mul_of_ne hannC (Finset.mem_univ 4) (Finset.mem_univ 2) (by decide)
    have h24 : PC 2 * PC 4 = 0 :=
      sylvesterProjector_mul_of_ne hannC (Finset.mem_univ 2) (Finset.mem_univ 4) (by decide)
    have h22 : PC 2 * PC 2 = PC 2 :=
      sylvesterProjector_mul_self hvC.injOn hannC (Finset.mem_univ 2)
    have h44 : PC 4 * PC 4 = PC 4 :=
      sylvesterProjector_mul_self hvC.injOn hannC (Finset.mem_univ 4)
    have hsq_simp : (PC 2 - PC 4) ^ 2 = PC 2 + PC 4 := by
      rw [sq, mul_sub, sub_mul, sub_mul, h22, h24, h42, h44, sub_zero, zero_sub, sub_neg_eq_add]
    rw [hsq_simp, mul_add, mul_sub, h42, h44, zero_add, zero_sub] at hmul
    have htwo : (2 : ℂ) • PC 4 = 0 := by
      rw [two_smul, ← neg_add_cancel (PC 4)]
      exact congrArg (· + PC 4) hmul
    exact sylvesterProjector_j123C_ne_zero 4 ((smul_eq_zero.mp htwo).resolve_left (by norm_num))
  have hPC2_mulVec : (PC 2 *ᵥ Pi.single 0 1) 0 = ((15 / 64 : ℝ) : ℂ) := by
    let p2R : ℝ[X] := Lagrange.basis Finset.univ v 2
    have hp2_map : Lagrange.basis Finset.univ vC 2 = p2R.map Complex.ofRealHom := by
      refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hvC ?_ ?_
      · intro i
        change (Lagrange.basis Finset.univ vC 2).eval (vC i) =
          (p2R.map Complex.ofRealHom).eval (Complex.ofRealHom (v i))
        rw [Polynomial.eval_map_apply, Complex.ofRealHom_eq_coe]
        by_cases hi2 : i = 2
        · subst hi2
          rw [Lagrange.eval_basis_self hvC.injOn (Finset.mem_univ 2),
            Lagrange.eval_basis_self hv.injOn (Finset.mem_univ 2), Complex.ofReal_one]
        · rw [Lagrange.eval_basis_of_ne (Ne.symm hi2) (Finset.mem_univ i),
            Lagrange.eval_basis_of_ne (Ne.symm hi2) (Finset.mem_univ i), Complex.ofReal_zero]
      · rw [Fintype.card_fin]
        have hd1 := Lagrange.natDegree_basis hvC.injOn (Finset.mem_univ 2)
        have hd2 := Lagrange.natDegree_basis hv.injOn (Finset.mem_univ 2)
        rw [Finset.card_univ, Fintype.card_fin] at hd1 hd2
        exact max_lt (hd1.trans_lt (by omega))
          (Polynomial.natDegree_map_le.trans_lt (hd2.trans_lt (by omega)))
    have hP2_eq : PC 2 = (Polynomial.aeval J p2R).map Complex.ofReal := by
      dsimp only [PC]
      rw [sylvesterProjector_def, hp2_map,
        show JC = J.map (Complex.ofRealHom : ℝ →+* ℂ) from rfl, Matrix.aeval_map]
      rfl
    have hP2R_e0 : (Polynomial.aeval J p2R *ᵥ Pi.single 0 1) 0 = 15 / 64 := by
      rw [aeval_j123_mulVec_single_zero]
      have hself : p2R.eval (v 2) = 1 := Lagrange.eval_basis_self hv.injOn (Finset.mem_univ 2)
      have hne (k : Fin 7) (hk : k ≠ 2) : p2R.eval (v k) = 0 :=
        Lagrange.eval_basis_of_ne hk.symm (Finset.mem_univ k)
      rw [← hv0, ← hv1, ← hv2, ← hv3, ← hv4, ← hv5, ← hv6, hself, hne 0 (by decide),
        hne 1 (by decide), hne 3 (by decide), hne 4 (by decide), hne 5 (by decide),
        hne 6 (by decide)]
      norm_num
    rw [hP2_eq]
    simpa [mulVec, dotProduct, Pi.single_apply] using congrArg Complex.ofReal hP2R_e0
  have hu_ne : (PC 2 - PC 4) *ᵥ Pi.single 0 1 ≠ 0 := by
    intro hu0
    have hmul := congrArg (PC 2 *ᵥ ·) hu0
    rw [mulVec_zero, mulVec_mulVec, mul_sub,
      sylvesterProjector_mul_self hvC.injOn hannC (Finset.mem_univ 2),
      sylvesterProjector_mul_of_ne hannC (Finset.mem_univ 2) (Finset.mem_univ 4) (by decide),
      sub_zero] at hmul
    have h0 := congrFun hmul 0
    rw [hPC2_mulVec, Pi.zero_apply] at h0
    norm_num at h0
  have hmulVec_ne : (PC 2 - PC 4) *ᵥ Pi.single 0 1 ≠
      (Complex.I • (PC 2 - PC 4)) *ᵥ Pi.single 0 1 := by
    intro heq
    rw [smul_mulVec] at heq
    have hsub : (1 - Complex.I) • ((PC 2 - PC 4) *ᵥ Pi.single 0 1) = 0 := by
      rw [sub_smul, one_smul, ← heq, sub_self]
    exact hu_ne ((smul_eq_zero.mp hsub).resolve_left (by norm_num [Complex.ext_iff]))
  have hmat_ne : PC 2 - PC 4 ≠ Complex.I • (PC 2 - PC 4) := fun h ↦
    hmulVec_ne (congrArg (· *ᵥ Pi.single 0 1) h)
  rw [hnoI_eq, hpair_eq]
  exact ⟨hlhs0, hne0, hnoI_sq, hmat_ne, hmulVec_ne⟩

end SectionTwoErrata

/-! ### 3. Section 3.1 / Theorem 3.2 Proof Errata -/

section Theorem32Errata

private lemma cos_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := fun t ↦ by
    have h1 := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
    exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by norm_num; ring)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (Continuous.continuousOn (by fun_prop))
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      exact sub_nonneg.mpr (Real.sin_ge_sub_cube ht.le)
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp only [f] at hle
  linarith [Real.cos_zero]

private lemma sin_le_quintic {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hderiv : ∀ t : ℝ, HasDerivAt f (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := fun t ↦ by
    have h1 := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
    exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by norm_num; ring)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (Continuous.continuousOn (by fun_prop))
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      exact sub_nonneg.mpr (cos_le_quartic ht.le)
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp only [f] at hle
  linarith [Real.sin_zero]

/-- At `m = 5`, `noESEG 5 t ≤ 132 < 660` globally and `noESEF 5 t₀ < 450 < 660` at the Region 1
endpoint `t₀ = 9π / 10 - 1 / √5`. -/
theorem erratum_noESE_g_max_and_f_lower :
    (∀ t : ℝ, noESEG 5 t ≤ 132) ∧
    (132 : ℝ) < (1 + (5 : ℝ)) * (1 + 2 * 5) * (2 * 5) ∧
    noESEF 5 (9 * Real.pi / 10 - 1 / Real.sqrt 5) < 450 ∧
    (450 : ℝ) < (1 + (5 : ℝ)) * (1 + 2 * 5) * (2 * 5) := by
  have hg : ∀ t : ℝ, noESEG 5 t ≤ 132 := fun t ↦ by
    have hle := noESEG_le 5 t
    norm_num at hle
    exact hle
  refine ⟨hg, by norm_num, ?_, by norm_num⟩
  set t₀ : ℝ := 9 * Real.pi / 10 - 1 / Real.sqrt 5
  set u : ℝ := Real.pi / 10 + 1 / Real.sqrt 5
  have ht₀_eq : t₀ = Real.pi - u := by dsimp only [t₀, u]; ring
  have hcos_eq : Real.cos t₀ + 1 = 2 * Real.sin (u / 2) ^ 2 := by
    have h1 : Real.cos t₀ = -Real.cos u := by rw [ht₀_eq, Real.cos_pi_sub]
    have h2 : Real.sin (u / 2) ^ 2 = 1 / 2 - Real.cos u / 2 := by
      rw [Real.sin_sq_eq_half_sub (u / 2), show 2 * (u / 2) = u by ring]
    linarith
  have hsqrt_gt : (2.2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hu_lt : u < 0.77 := by
    have h1 : Real.pi / 10 < 3.15 / 10 := by linarith [Real.pi_lt_d2]
    have h2 : 1 / Real.sqrt 5 < 1 / 2.2 := one_div_lt_one_div_of_lt (by norm_num) hsqrt_gt
    dsimp only [u]; linarith
  have hsin_nonneg : 0 ≤ Real.sin (u / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by positivity, by linarith [Real.pi_gt_three]⟩
  have hsin_le : Real.sin (u / 2) ≤ u / 2 := Real.sin_le (by positivity)
  have hsin_sq : Real.sin (u / 2) ^ 2 < (0.77 / 2 : ℝ) ^ 2 := by nlinarith
  have hcos11 : Real.cos (11 * t₀) + 1 ≤ 2 := by linarith [Real.cos_le_one (11 * t₀)]
  rw [noESEF_def]
  norm_num [hcos_eq]
  nlinarith

/-- Endpoint value of `noESEG` at `m = 1`: `noESEG 1 (π - 2π / 3) = 9 ≠ 3`. -/
theorem erratum_noESE_g_endpoint_formula :
    noESEG 1 (Real.pi - 2 * Real.pi / 3) = 9 ∧
    -(1 + (1 : ℝ)) * (1 + 2 * 1) * Real.cos (4 * (1 : ℝ) * Real.pi / (2 * 1 + 1)) = 3 ∧
    noESEG 1 (Real.pi - 2 * Real.pi / 3) ≠
      -(1 + (1 : ℝ)) * (1 + 2 * 1) * Real.cos (4 * (1 : ℝ) * Real.pi / (2 * 1 + 1)) := by
  have hc1 : Real.cos (2 * (1 : ℝ) * (Real.pi - 2 * Real.pi / 3)) = -1 / 2 := by
    rw [show 2 * (1 : ℝ) * (Real.pi - 2 * Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hc2 : Real.cos (4 * (1 : ℝ) * Real.pi / (2 * 1 + 1)) = -1 / 2 := by
    rw [show 4 * (1 : ℝ) * Real.pi / (2 * 1 + 1) = Real.pi / 3 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_three]
    ring
  rw [noESEG_def]
  push_cast
  rw [hc1, hc2]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Reparameterization `s = π - t` at `m = 2`: the upper endpoint maps to `π / 4 + 1 / √2` rather
than `3π / 4 + 1 / √2`. -/
theorem erratum_noESE_reparam_endpoint :
    Real.pi - ((2 * (2 : ℝ) - 1) * Real.pi / (2 * 2) - 1 / Real.sqrt 2) =
      Real.pi / 4 + 1 / Real.sqrt 2 ∧
    Real.pi / 4 + 1 / Real.sqrt 2 ≠ 3 * Real.pi / 4 + 1 / Real.sqrt 2 := by
  refine ⟨by ring, fun h ↦ by linarith [Real.pi_pos]⟩

/-- Without `0 ≤ sin(s / 2)`, the Chebyshev sine inequality fails at `m = 1, s = 3π`. -/
theorem erratum_sinelemma_unrestricted :
    2 * Real.sin (3 * Real.pi / 2) = -2 ∧
    -2 * Real.sin (3 * Real.pi / 2) = 2 ∧
    2 * Real.sin (3 * Real.pi / 2) < -2 * Real.sin (3 * Real.pi / 2) ∧
    ¬ (-2 * Real.sin (3 * Real.pi / 2) ≤
        Real.sin (2 * (1 : ℝ) * (3 * Real.pi)) - Real.sin ((2 * (1 : ℝ) + 1) * (3 * Real.pi)) ∧
      Real.sin (2 * (1 : ℝ) * (3 * Real.pi)) - Real.sin ((2 * (1 : ℝ) + 1) * (3 * Real.pi)) ≤
        2 * Real.sin (3 * Real.pi / 2)) := by
  have hsin32 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have hsin6 : Real.sin (2 * (1 : ℝ) * (3 * Real.pi)) = 0 := by
    rw [show 2 * (1 : ℝ) * (3 * Real.pi) = ((6 : ℤ) : ℝ) * Real.pi by norm_num; ring,
      Real.sin_int_mul_pi]
  have hsin9 : Real.sin ((2 * (1 : ℝ) + 1) * (3 * Real.pi)) = 0 := by
    rw [show (2 * (1 : ℝ) + 1) * (3 * Real.pi) = ((9 : ℤ) : ℝ) * Real.pi by norm_num; ring,
      Real.sin_int_mul_pi]
  rw [hsin32, hsin6, hsin9]
  refine ⟨by norm_num, by norm_num, by norm_num, fun h ↦ by linarith [h.1]⟩

/-- Region 2 bound reversals at `m = 4, s = 2π / 9`: `sin(s / 2) < s / 2` reverses the upper-bound
replacement step, and the sign-flipped lower bound is strictly negative while the asserted RHS is
strictly positive. -/
theorem erratum_noESE_region2_bounds :
    let m : ℝ := 4
    let s : ℝ := 2 * Real.pi / 9
    let line536 := -m * (1 + 2 * m) * ((4 * m + 4) * Real.sin (s / 2) *
      (-1 + 2 * (1 + 4 * m) / (4 * m + 4) * Real.cos (s / 2)) - 3)
    let line537 := -m * (1 + 2 * m) * ((4 * m + 4) * (s / 2) *
      (-1 + 2 * (1 + 4 * m) / (4 * m + 4) * (1 - s ^ 2 / 8)) - 3)
    Real.sin (s / 2) < s / 2 ∧
      line537 < line536 ∧
      (4 * m + 4) * (s / 2) * (-1 + 2 * (1 + 4 * m) / (4 * m + 4) * (-1 + s ^ 2 / 8)) < 0 ∧
      0 < (4 * m + 4) * (Real.pi / (4 * m) + 1 / (2 * Real.sqrt m)) * (1 / 2) := by
  dsimp only
  set s : ℝ := 2 * Real.pi / 9
  set u : ℝ := s / 2
  have hu_eq : u = Real.pi / 9 := by dsimp only [u, s]; ring
  have hu_pos : 0 < u := by rw [hu_eq]; positivity
  have hsin_lt : Real.sin u < u := Real.sin_lt hu_pos
  have hu_lo : 0.349 < u := by rw [hu_eq]; linarith [Real.pi_gt_d4]
  have hu_hi : u < 0.3491 := by rw [hu_eq]; linarith [Real.pi_lt_d4]
  have hcos_ub : Real.cos u < 0.9398 := by
    have hq := cos_le_quartic hu_pos.le
    have hsq : 0.349 ^ 2 < u ^ 2 := pow_lt_pow_left₀ hu_lo (by norm_num) (by decide)
    have h4 : u ^ 4 < 0.3491 ^ 4 := pow_lt_pow_left₀ hu_hi hu_pos.le (by decide)
    linarith
  have hsin_ub : Real.sin u < 0.3421 := by
    have hq := sin_le_quintic hu_pos.le
    have h3 : 0.349 ^ 3 < u ^ 3 := pow_lt_pow_left₀ hu_lo (by norm_num) (by decide)
    have h5 : u ^ 5 < 0.3491 ^ 5 := pow_lt_pow_left₀ hu_hi hu_pos.le (by decide)
    linarith
  have hsin_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_gt_three])
  have hcos_pos : 0 < -1 + 1.7 * Real.cos u := by
    have hlb : 1 - u ^ 2 / 2 ≤ Real.cos u := Real.one_sub_sq_div_two_le_cos
    have hsq : u ^ 2 < 0.3491 ^ 2 := pow_lt_pow_left₀ hu_hi hu_pos.le (by decide)
    linarith
  have hL : 20 * Real.sin u * (-1 + 1.7 * Real.cos u) < 20 * 0.3421 * (-1 + 1.7 * 0.9398) := by
    have h1 : 20 * Real.sin u * (-1 + 1.7 * Real.cos u) < 20 * 0.3421 * (-1 + 1.7 * Real.cos u) :=
      mul_lt_mul_of_pos_right (by linarith) hcos_pos
    have h2 : 20 * 0.3421 * (-1 + 1.7 * Real.cos u) < 20 * 0.3421 * (-1 + 1.7 * 0.9398) := by
      gcongr
    linarith
  have hR : 20 * 0.349 * (-1 + 1.7 * (1 - 0.3491 ^ 2 / 2)) <
      20 * u * (-1 + 1.7 * (1 - u ^ 2 / 2)) := by
    have hsq : u ^ 2 < 0.3491 ^ 2 := pow_lt_pow_left₀ hu_hi hu_pos.le (by decide)
    have hp : (0 : ℝ) < -1 + 1.7 * (1 - 0.3491 ^ 2 / 2) := by norm_num
    nlinarith
  have hline : -4 * (1 + 2 * (4 : ℝ)) * ((4 * 4 + 4) * (s / 2) *
      (-1 + 2 * (1 + 4 * 4) / (4 * 4 + 4) * (1 - s ^ 2 / 8)) - 3) <
      -4 * (1 + 2 * (4 : ℝ)) * ((4 * 4 + 4) * Real.sin (s / 2) *
      (-1 + 2 * (1 + 4 * 4) / (4 * 4 + 4) * Real.cos (s / 2)) - 3) := by
    have hs_sq : s ^ 2 / 8 = u ^ 2 / 2 := by dsimp only [u]; ring
    rw [hs_sq]
    have hsub : 20 * Real.sin u * (-1 + 1.7 * Real.cos u) <
        20 * u * (-1 + 1.7 * (1 - u ^ 2 / 2)) := by linarith
    norm_num [← show s / 2 = u from rfl] at hsub ⊢
    linarith
  have hneg552 : (4 * (4 : ℝ) + 4) * (s / 2) *
      (-1 + 2 * (1 + 4 * 4) / (4 * 4 + 4) * (-1 + s ^ 2 / 8)) < 0 := by
    have hs_pos : 0 < s := by dsimp only [s]; positivity
    have hs_lt : s < 0.7 := by dsimp only [s]; linarith [Real.pi_lt_d4]
    have hsq : s ^ 2 < 0.49 := by nlinarith [hs_pos, hs_lt]
    have hbr : -1 + 2 * (1 + 4 * (4 : ℝ)) / (4 * 4 + 4) * (-1 + s ^ 2 / 8) < 0 := by linarith
    exact mul_neg_of_pos_of_neg (by positivity) hbr
  refine ⟨hsin_lt, hline, hneg552, ?_⟩
  have hsqrt4 : (0 : ℝ) < Real.sqrt 4 := Real.sqrt_pos.mpr (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma iteratedDeriv_pow_sub_at (n k : ℕ) (c : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (t - c) ^ n) c = if k = n then (n ! : ℝ) else 0 := by
  have hsub := congrFun (iteratedDeriv_comp_sub_const (f := fun x : ℝ ↦ x ^ n) (n := k) (s := c)) c
  change iteratedDeriv k (fun t : ℝ ↦ (t - c) ^ n) c =
      iteratedDeriv k (fun x : ℝ ↦ x ^ n) (c - c) at hsub
  rw [hsub, sub_self, iteratedDeriv_pow]
  by_cases hkn : k = n
  · subst hkn; simp [Nat.descFactorial_self]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn]
    rcases Nat.lt_or_gt_of_ne hkn with hlt | hgt
    · rw [zero_pow (by omega), mul_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero, zero_mul]

/-- Smooth counterexample showing `f^{(12)}(π) < 0` alone does not force `T₁₂(t) ≤ f(t)` on
`[0, π]`, together with `amp7 1 2 3 0 = 1 ≠ 1 / 64 = A^{(6)}(π) / 6!`. -/
theorem erratum_taylor_lower_bound_and_A0 :
    let psi : ℝ → ℝ := fun t ↦ -(t - Real.pi) ^ 12 - (t - Real.pi) ^ 14
    let T12 : ℝ → ℝ := fun t ↦ -(t - Real.pi) ^ 12
    ContDiff ℝ ⊤ psi ∧
      iteratedDeriv 12 psi Real.pi < 0 ∧
      (∑ k ∈ Finset.range 13, (iteratedDeriv k psi Real.pi / (k ! : ℝ)) * (0 - Real.pi) ^ k =
        T12 0) ∧
      (0 : ℝ) ∈ Set.Icc 0 Real.pi ∧
      psi 0 < T12 0 ∧
      amp7 1 2 3 0 = 1 ∧
      iteratedDeriv 6 (amp7 1 2 3) Real.pi / ((6 : ℕ)! : ℝ) = 1 / 64 ∧
      amp7 1 2 3 0 ≠ iteratedDeriv 6 (amp7 1 2 3) Real.pi / ((6 : ℕ)! : ℝ) := by
  dsimp only
  let f12 : ℝ → ℝ := fun t ↦ (t - Real.pi) ^ 12
  let f14 : ℝ → ℝ := fun t ↦ (t - Real.pi) ^ 14
  let psi : ℝ → ℝ := fun t ↦ -(t - Real.pi) ^ 12 - (t - Real.pi) ^ 14
  have hc12 : ContDiff ℝ ⊤ f12 := (contDiff_id.sub contDiff_const).pow 12
  have hc14 : ContDiff ℝ ⊤ f14 := (contDiff_id.sub contDiff_const).pow 14
  have hcpsi : ContDiff ℝ ⊤ psi := hc12.neg.sub hc14
  have hc12n : ContDiff ℝ ⊤ (fun t : ℝ ↦ -f12 t) := hc12.neg
  have hderiv_k (k : ℕ) :
      iteratedDeriv k psi Real.pi =
        -(if k = 12 then ((12 : ℕ)! : ℝ) else 0) -
          (if k = 14 then ((14 : ℕ)! : ℝ) else 0) := by
    rw [show psi = fun t ↦ (-f12 t) - f14 t from rfl,
      iteratedDeriv_fun_sub (hc12n.of_le le_top).contDiffAt (hc14.of_le le_top).contDiffAt,
      iteratedDeriv_fun_neg, iteratedDeriv_pow_sub_at 12 k Real.pi,
      iteratedDeriv_pow_sub_at 14 k Real.pi]
  have hderiv12 : iteratedDeriv 12 psi Real.pi < 0 := by
    rw [hderiv_k 12]
    norm_num [Nat.factorial]
  have htaylor :
      ∑ k ∈ Finset.range 13, (iteratedDeriv k psi Real.pi / (k ! : ℝ)) * (0 - Real.pi) ^ k =
        -(0 - Real.pi) ^ 12 := by
    rw [Finset.sum_eq_single 12]
    · rw [hderiv_k 12]
      simp only [↓reduceIte, Nat.reduceEqDiff, sub_zero]
      have hfac : ((12 : ℕ)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 12)
      field_simp [hfac]
    · intro k hk hne
      have hk14 : k ≠ 14 := by have := Finset.mem_range.mp hk; omega
      rw [hderiv_k k, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk14)]
      simp
    · intro h12; exact absurd (Finset.mem_range.mpr (by omega)) h12
  have hlt0 : -(0 - Real.pi) ^ 12 - (0 - Real.pi) ^ 14 < -(0 - Real.pi) ^ 12 := by
    have hpow14 : 0 < (0 - Real.pi) ^ 14 :=
      Even.pow_pos (by decide : Even 14) (sub_ne_zero.mpr Real.pi_pos.ne)
    linarith
  have hA0 : amp7 1 2 3 0 = 1 := amp7_zero one_pos (by norm_num) (by norm_num)
  have hR0 : iteratedDeriv 6 (amp7 1 2 3) Real.pi / ((6 : ℕ)! : ℝ) = 1 / 64 := by
    have hev := amp7_iteratedDeriv_even_at_pi (x := 1) (y := 2) (z := 3)
      one_pos (by norm_num) (by norm_num) ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩ (n := 3) (by omega)
    push_cast at hev
    rw [hev, coeff7_one_eq one_pos (by norm_num) (by norm_num),
      coeff7_two_eq one_pos (by norm_num) (by norm_num),
      coeff7_three_eq one_pos (by norm_num) (by norm_num)]
    norm_num [Nat.factorial]
  refine ⟨hcpsi, hderiv12, htaylor, ⟨le_rfl, Real.pi_pos.le⟩, hlt0, hA0, hR0, ?_⟩
  rw [hA0, hR0]
  norm_num

end Theorem32Errata

/-! ### 4. Section 3.2 / Theorem 3.4 Test-Point Index Range Erratum -/

section Theorem34Errata

/-- For `m = 1` (`jacobi7 3 4 5`), the restricted test-point range `k < 2 * 1` (`k = 0, 1`) gives
only `[0, π / 4]`, containing at most one of the two ESE times, whereas `k = 2` (`π / 2`) is
needed to locate the second ESE time in `(π / 4, π / 2)`. -/
theorem erratum_withESE_testpoint_range :
    withESETestPoint 1 0 = 0 ∧
    withESETestPoint 1 1 = Real.pi / 4 ∧
    withESETestPoint 1 2 = Real.pi / 2 ∧
    (∃ τ₁ ∈ Set.Ioo (withESETestPoint 1 0) (withESETestPoint 1 1),
      HasESEAt (jacobi7 3 4 5) τ₁) ∧
    (∃ τ₂ ∈ Set.Ioo (Real.pi / 4) (Real.pi / 2), HasESEAt (jacobi7 3 4 5) τ₂) ∧
    {τ : ℝ | HasESEAt (jacobi7 3 4 5) τ}.ncard = 2 ∧
    (Set.Ioo (withESETestPoint 1 0) (withESETestPoint 1 1) ∩
      {τ : ℝ | HasESEAt (jacobi7 3 4 5) τ}).ncard ≤ 1 := by
  have ht0 : withESETestPoint 1 0 = 0 := by rw [withESETestPoint_def]; norm_num
  have ht1 : withESETestPoint 1 1 = Real.pi / 4 := by
    rw [withESETestPoint_def]; push_cast; ring
  have ht2 : withESETestPoint 1 2 = Real.pi / 2 := by
    rw [withESETestPoint_def]; push_cast; ring
  have hfun : amp7 (3 : ℝ) 4 5 = fun t ↦
      ((4 ^ 2 - 3 ^ 2) * (5 ^ 2 - 3 ^ 2) * (5 ^ 2 - 4 ^ 2) +
        4 ^ 2 * 5 ^ 2 * (5 ^ 2 - 4 ^ 2) * Real.cos (3 * t) +
        3 ^ 2 * 5 ^ 2 * (5 ^ 2 - 3 ^ 2) * Real.cos (4 * t) +
        3 ^ 2 * 4 ^ 2 * (4 ^ 2 - 3 ^ 2) * Real.cos (5 * t)) /
        (2 * 4 ^ 2 * (5 ^ 2 - 3 ^ 2) * (3 ^ 2 - 4 ^ 2 + 5 ^ 2)) := funext fun t ↦ amp7_def _ _ _ t
  have hcont : Continuous (amp7 (3 : ℝ) 4 5) := by rw [hfun]; fun_prop
  have hp0 : 0 < amp7 (3 : ℝ) 4 5 0 := by
    have h := (amp7_withESETestPoint_even_pos (m := 1) (l := 0) le_rfl (by omega)).2
    norm_num [ht0] at h
    exact h
  have hn1 : amp7 (3 : ℝ) 4 5 (Real.pi / 4) < 0 := by
    have h := amp7_withESETestPoint_odd_neg (m := 1) (l := 0) le_rfl (by omega)
    norm_num [ht1] at h
    exact h
  have hp2 : 0 < amp7 (3 : ℝ) 4 5 (Real.pi / 2) := by
    have h := (amp7_withESETestPoint_even_pos (m := 1) (l := 1) le_rfl (by omega)).2
    norm_num [ht2] at h
    exact h
  have h01 : (0 : ℝ) ≤ Real.pi / 4 := by positivity
  have h12 : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨τ₁, hτ₁_mem, hτ₁_root⟩ := intermediate_value_Ioo' h01 hcont.continuousOn ⟨hn1, hp0⟩
  obtain ⟨τ₂, hτ₂_mem, hτ₂_root⟩ := intermediate_value_Ioo h12 hcont.continuousOn ⟨hn1, hp2⟩
  have hese_iff (τ : ℝ) : HasESEAt (jacobi7 3 4 5) τ ↔ 0 < τ ∧ τ < Real.pi ∧ amp7 3 4 5 τ = 0 :=
    hasESEAt_jacobi7_iff (x := 3) (y := 4) (z := 5) (by omega) (by omega) (by omega) (by decide)
      ⟨1, rfl⟩ ⟨2, rfl⟩ ⟨2, rfl⟩ τ
  have hτ₁_ese : HasESEAt (jacobi7 3 4 5) τ₁ :=
    (hese_iff τ₁).mpr ⟨hτ₁_mem.1, hτ₁_mem.2.trans (by linarith [Real.pi_pos]), hτ₁_root⟩
  have hτ₂_ese : HasESEAt (jacobi7 3 4 5) τ₂ :=
    (hese_iff τ₂).mpr ⟨lt_trans (by positivity) hτ₂_mem.1,
      hτ₂_mem.2.trans (by linarith [Real.pi_pos]), hτ₂_root⟩
  obtain ⟨-, -, hfin, hcard⟩ := hasESE_spectrum_3_4_5
  have hsub : Set.Ioo (withESETestPoint 1 0) (withESETestPoint 1 1) ∩
      {τ : ℝ | HasESEAt (jacobi7 3 4 5) τ} ⊆
      {τ : ℝ | HasESEAt (jacobi7 3 4 5) τ} \ {τ₂} := by
    rintro τ ⟨hI, hS⟩
    refine ⟨hS, fun hτ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hτ
    subst hτ
    rw [ht1, Set.mem_Ioo] at hI
    linarith [hτ₂_mem.1, hI.2]
  have hdiff_card : ({τ : ℝ | HasESEAt (jacobi7 3 4 5) τ} \ {τ₂}).ncard = 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem hτ₂_ese, hcard]
  refine ⟨ht0, ht1, ht2, ⟨τ₁, ?_, hτ₁_ese⟩, ⟨τ₂, hτ₂_mem, hτ₂_ese⟩, hcard, ?_⟩
  · rwa [ht0, ht1]
  · exact (Set.ncard_le_ncard hsub (hfin.sdiff (t := {τ₂}))).trans_eq hdiff_card

end Theorem34Errata

/-! ### 5. Section 4: Spectrum `{0, ±1, ±4, ±7}` Without ESE -/

section FigureSixErratum

/-- Witness for the spectrum `{0, ±1, ±4, ±7}`: `jacobi7 1 4 7` realizes PST at `π` and
exhibits no ESE, referencing `not_hasESE_spectrum_1_4_7`. -/
theorem erratum_figure6_no_ese :
    RealizesPST (jacobi7 1 4 7) Real.pi ∧ ¬ HasESE (jacobi7 1 4 7) :=
  not_hasESE_spectrum_1_4_7

end FigureSixErratum

end Papers.arxiv_2507_18767
