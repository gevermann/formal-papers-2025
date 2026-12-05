module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Godrèche, Jean-Marc Luck, "The first
   positive position of a lattice random walk", arXiv:2510.17329 (v1),
   https://arxiv.org/abs/2510.17329, DOI: https://doi.org/10.1088/1742-5468/ae2ed2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17329.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Root Factorization of Finite-Range Lattice Random Walks

Formalizes Section 2.1 of `paper.tex` (`arXiv:2510.17329v1`):
palindromic symmetry, unit-circle bounds, and Taylor expansion of `ϕ(z) = 1 - ẑρ(z)`,
existence and conjugate symmetry of `RootFactorization`, existence of a real positive root for
even range `K`, and product formulas for `ϕ(z)` and the diffusion coefficient `D`.

## Main declarations

* `Papers.«arxiv-2510.17329».stepGenFun_inv`, `Papers.«arxiv-2510.17329».charLaurent_inv`,
  `Papers.«arxiv-2510.17329».diffusionCoeff_pos`,
  `Papers.«arxiv-2510.17329».charLaurent_taylor_one`,
  `Papers.«arxiv-2510.17329».one_sub_stepFourier_ge`,
  `Papers.«arxiv-2510.17329».charLaurent_ne_zero_on_unitCircle`.
* `Papers.«arxiv-2510.17329».exists_rootFactorization`,
  `Papers.«arxiv-2510.17329».rootFactorization_conj_symm`,
  `Papers.«arxiv-2510.17329».exists_real_pos_root_of_even`,
  `Papers.«arxiv-2510.17329».charLaurent_eq_prod₁`,
  `Papers.«arxiv-2510.17329».charLaurent_eq_prod₂`,
  `Papers.«arxiv-2510.17329».diffusionCoeff_eq_prod`,
  `Papers.«arxiv-2510.17329».diffusionCoeff_eq_prod_real`.

## Source correspondence

* `paper.tex` (`arXiv:2510.17329v1`), Section `\ref{key}`,
  Subsection 2.1 (`\ref{hatrho}`--`\ref{dprod}`).
-/

namespace Papers.arxiv_2510_17329

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

public section

/-! ### Section 2.1: Generating Series, Taylor Expansion, and Unit-Circle Bounds -/

private lemma poly_eval_sum {R : Type*} [CommRing R] (x : R) {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) :
    Polynomial.eval x (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.eval x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma poly_coeff_sum {R : Type*} [Semiring R] (d : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private lemma sum_Icc_neg {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ℤ → M) :
    ∑ k ∈ Finset.Icc (-(K : ℤ)) K, f (-k) = ∑ k ∈ Finset.Icc (-(K : ℤ)) K, f k := by
  refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro _ _ _ _ hab; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨-k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, neg_neg k⟩
  · intro _ _; rfl

private lemma sum_Icc_eq_sum_range {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ℤ → M) :
    ∑ k ∈ Finset.Icc (-(K : ℤ)) K, f k =
      ∑ m ∈ Finset.range (2 * K + 1), f ((m : ℤ) - K) := by
  symm
  refine Finset.sum_bij (fun m _ ↦ (m : ℤ) - K) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
  · intro _ _ _ _ hab; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨(k + K).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

private lemma continuous_stepFourier (K : ℕ) (ρ : ℤ → ℝ) : Continuous (stepFourier K ρ) := by
  have h : stepFourier K ρ = fun α ↦ ∑ k ∈ Finset.Icc (-(K : ℤ)) K, ρ k * Real.cos ((k : ℝ) * α) :=
    funext (stepFourier_def K ρ)
  rw [h]; fun_prop

/-- Palindromic symmetry `ẑρ(z⁻¹) = ẑρ(z)` of the step generating function for nonzero `z`. -/
theorem stepGenFun_inv {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ)
    {z : ℂ} (_hz : z ≠ 0) : stepGenFun K ρ z⁻¹ = stepGenFun K ρ z := by
  rw [stepGenFun_def, stepGenFun_def, ← sum_Icc_neg K (fun k ↦ (ρ k : ℂ) * z ^ k)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hρ.symm k, zpow_neg, inv_zpow]

/-- Palindromic symmetry `ϕ(z⁻¹) = ϕ(z)` of the characteristic Laurent function for nonzero `z`. -/
theorem charLaurent_inv {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ)
    {z : ℂ} (hz : z ≠ 0) : charLaurent K ρ z⁻¹ = charLaurent K ρ z := by
  simp only [charLaurent_def, stepGenFun_inv hρ hz]

/-- Normalization `ẑρ(1) = 1` of the step generating function. -/
theorem stepGenFun_one {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    stepGenFun K ρ 1 = 1 := by
  simp only [stepGenFun_def, one_zpow, mul_one, ← Complex.ofReal_sum, hρ.sum_eq_one,
    Complex.ofReal_one]

/-- Vanishing `ϕ(1) = 0` of the characteristic Laurent function at `z = 1`. -/
theorem charLaurent_one {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    charLaurent K ρ 1 = 0 := by
  simp only [charLaurent_def, stepGenFun_one hρ, sub_self]

/-- Relation `Polynomial.aeval z (charPoly K ρ) = z ^ K * charLaurent K ρ z` for `z ≠ 0`. -/
theorem charPoly_aeval (K : ℕ) (ρ : ℤ → ℝ) {z : ℂ} (hz : z ≠ 0) :
    Polynomial.aeval z (charPoly K ρ) = z ^ K * charLaurent K ρ z := by
  rw [charPoly_def, charLaurent_def, stepGenFun_def, map_sub, map_pow, Polynomial.aeval_X,
    map_sum, mul_sub, mul_one, Finset.mul_sum, sum_Icc_eq_sum_range]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  change ((ρ ((m : ℤ) - K) : ℝ) : ℂ) * z ^ m =
    z ^ K * (((ρ ((m : ℤ) - K) : ℝ) : ℂ) * z ^ ((m : ℤ) - K))
  rw [← mul_assoc, mul_comm (z ^ K), mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hz]
  congr 2; omega

/-- Evaluation of `charPoly K ρ` at a real point `x`. -/
theorem charPoly_eval_real (K : ℕ) (ρ : ℤ → ℝ) (x : ℝ) :
    Polynomial.eval x (charPoly K ρ) =
      x ^ K - ∑ m ∈ Finset.range (2 * K + 1), ρ ((m : ℤ) - K) * x ^ m := by
  rw [charPoly_def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, poly_eval_sum]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by simp

/-- Palindromic relation `P(z) = z^(2 K) * P(z⁻¹)` for the complexified characteristic
polynomial. -/
theorem charPoly_aeval_inv {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ)
    {z : ℂ} (hz : z ≠ 0) :
    Polynomial.aeval z (charPoly K ρ) =
      z ^ (2 * K) * Polynomial.aeval z⁻¹ (charPoly K ρ) := by
  rw [charPoly_aeval K ρ hz, charPoly_aeval K ρ (inv_ne_zero hz), charLaurent_inv hρ hz,
    pow_mul, sq, inv_pow]
  field_simp [pow_ne_zero K hz]; ring

/-- Strict positivity `0 < D` of the diffusion coefficient since `ρ 1 > 0`. -/
theorem diffusionCoeff_pos {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    0 < diffusionCoeff K ρ := by
  rw [diffusionCoeff_def]
  have h1 : (1 : ℤ) ∈ Finset.Icc (-(K : ℤ)) K :=
    Finset.mem_Icc.mpr ⟨by have := hρ.one_le_range; omega, by have := hρ.one_le_range; omega⟩
  have hle := Finset.single_le_sum (f := fun k : ℤ ↦ (k : ℝ) ^ 2 * ρ k)
    (fun k _ ↦ mul_nonneg (sq_nonneg _) (hρ.nonneg k)) h1
  simp only [Int.cast_one, one_pow, one_mul] at hle; linarith [hρ.pos_one]

private lemma odd_moment_eq_zero {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    ∑ k ∈ Finset.Icc (-(K : ℤ)) K, (k : ℝ) * ρ k = 0 := by
  have hneg := sum_Icc_neg K (fun k : ℤ ↦ (k : ℝ) * ρ k)
  have hneg' : ∑ k ∈ Finset.Icc (-(K : ℤ)) K, ((-k : ℤ) : ℝ) * ρ (-k) =
      -(∑ k ∈ Finset.Icc (-(K : ℤ)) K, (k : ℝ) * ρ k) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hρ.symm k, Int.cast_neg]; ring
  linarith

private lemma charPoly_map_eq (K : ℕ) (ρ : ℤ → ℝ) :
    (charPoly K ρ).map (algebraMap ℝ ℂ) = Polynomial.X ^ K -
      ∑ m ∈ Finset.range (2 * K + 1),
        Polynomial.C (ρ ((m : ℤ) - K) : ℂ) * Polynomial.X ^ m := by
  rw [charPoly_def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by simp

private lemma charPoly_natDegree_and_leadingCoeff {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    ((charPoly K ρ).map (algebraMap ℝ ℂ)).natDegree = 2 * K ∧
      ((charPoly K ρ).map (algebraMap ℝ ℂ)).leadingCoeff = -(ρ K : ℂ) := by
  have hK : 1 ≤ K := hρ.one_le_range
  have hcoeff_top : ((charPoly K ρ).map (algebraMap ℝ ℂ)).coeff (2 * K) = -(ρ K : ℂ) := by
    rw [charPoly_map_eq, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (by omega), zero_sub, poly_coeff_sum, Finset.sum_eq_single (2 * K)]
    · simp [show (2 * (K : ℤ)) - K = K by omega]
    · intro m _ hm; simp [hm.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  have hcoeff_gt : ∀ d : ℕ, 2 * K < d →
      ((charPoly K ρ).map (algebraMap ℝ ℂ)).coeff d = 0 := fun d hd ↦ by
    rw [charPoly_map_eq, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr (by omega), zero_sub, neg_eq_zero, poly_coeff_sum]
    exact Finset.sum_eq_zero fun m hm ↦ by
      have := Finset.mem_range.mp hm; simp [show d ≠ m by omega]
  have hne0 : ((charPoly K ρ).map (algebraMap ℝ ℂ)).coeff (2 * K) ≠ 0 := by
    rw [hcoeff_top, neg_ne_zero, Complex.ofReal_ne_zero]; exact ne_of_gt hρ.pos_range
  have hdeg : ((charPoly K ρ).map (algebraMap ℝ ℂ)).natDegree = 2 * K :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt)
      (Polynomial.le_natDegree_of_ne_zero hne0)
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, hcoeff_top]⟩

private lemma charPoly_factor_one {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    ∃ R : Polynomial ℂ,
      (charPoly K ρ).map (algebraMap ℝ ℂ) = (Polynomial.X - 1) ^ 2 * R ∧
        R.eval 1 = -(diffusionCoeff K ρ : ℂ) := by
  have hK : 1 ≤ K := hρ.one_le_range
  have heval1 : ((charPoly K ρ).map (algebraMap ℝ ℂ)).eval 1 = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, charPoly_aeval K ρ one_ne_zero,
      charLaurent_one hρ, mul_zero]
  have hderiv1 : ((charPoly K ρ).map (algebraMap ℝ ℂ)).derivative.eval 1 = 0 := by
    rw [charPoly_map_eq, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_sum, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, poly_eval_sum]
    have hreal : (∑ m ∈ Finset.range (2 * K + 1), (m : ℝ) * ρ ((m : ℤ) - K)) = (K : ℝ) := by
      have hconv : (∑ m ∈ Finset.range (2 * K + 1), (m : ℝ) * ρ ((m : ℤ) - K)) =
          ∑ m ∈ Finset.range (2 * K + 1), ((((m : ℤ) - K : ℤ) : ℝ) + (K : ℝ)) * ρ ((m : ℤ) - K) :=
        Finset.sum_congr rfl fun m _ ↦ by push_cast; ring
      rw [hconv, ← sum_Icc_eq_sum_range K (fun k : ℤ ↦ ((k : ℝ) + (K : ℝ)) * ρ k)]
      calc
        ∑ k ∈ Finset.Icc (-(K : ℤ)) K, ((k : ℝ) + (K : ℝ)) * ρ k
            = (∑ k ∈ Finset.Icc (-(K : ℤ)) K, (k : ℝ) * ρ k) +
                (K : ℝ) * ∑ k ∈ Finset.Icc (-(K : ℤ)) K, ρ k := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (K : ℝ) := by rw [odd_moment_eq_zero hρ, hρ.sum_eq_one]; ring
    have hcast : (∑ m ∈ Finset.range (2 * K + 1), (m : ℂ) * (ρ ((m : ℤ) - K) : ℂ)) = (K : ℂ) := by
      exact_mod_cast hreal
    have hsum : (∑ m ∈ Finset.range (2 * K + 1),
        (Polynomial.derivative (Polynomial.C (ρ ((m : ℤ) - K) : ℂ) * Polynomial.X ^ m)).eval 1) =
        ∑ m ∈ Finset.range (2 * K + 1), (m : ℂ) * (ρ ((m : ℤ) - K) : ℂ) :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]; simp; ring
    rw [hsum, hcast, sub_self]
  rcases (by rw [← Polynomial.C_1, Polynomial.dvd_iff_isRoot]; exact heval1 :
    Polynomial.X - 1 ∣ (charPoly K ρ).map (algebraMap ℝ ℂ)) with ⟨Q, hPQ⟩
  have hQ1 : Q.eval 1 = 0 := by
    have hd := congrArg (Polynomial.eval 1 ∘ Polynomial.derivative) hPQ
    simp only [Function.comp_apply, hderiv1, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_one, sub_zero, one_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self,
      zero_mul, add_zero] at hd
    exact hd.symm
  rcases (by rw [← Polynomial.C_1, Polynomial.dvd_iff_isRoot]; exact hQ1 :
    Polynomial.X - 1 ∣ Q) with ⟨R, hQR⟩
  have hPR : (charPoly K ρ).map (algebraMap ℝ ℂ) = (Polynomial.X - 1) ^ 2 * R := by
    rw [hPQ, hQR, sq, mul_assoc]
  refine ⟨R, hPR, ?_⟩
  have hd2_1 : ((charPoly K ρ).map (algebraMap ℝ ℂ)).derivative.derivative.eval 1 =
      2 * R.eval 1 := by
    have hd1 : ((charPoly K ρ).map (algebraMap ℝ ℂ)).derivative =
        Polynomial.C 2 * (Polynomial.X - 1) * R + (Polynomial.X - 1) ^ 2 * R.derivative := by
      rw [hPR, Polynomial.derivative_mul, Polynomial.derivative_pow]; simp [mul_assoc]
    rw [hd1, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_mul,
      Polynomial.derivative_mul, Polynomial.derivative_pow]; simp [mul_assoc]
  have hreal2 : (∑ m ∈ Finset.range (2 * K + 1),
      (m : ℝ) * ((m : ℝ) - 1) * ρ ((m : ℤ) - K)) =
      (K : ℝ) * ((K : ℝ) - 1) + 2 * diffusionCoeff K ρ := by
    have hconv : (∑ m ∈ Finset.range (2 * K + 1), (m : ℝ) * ((m : ℝ) - 1) * ρ ((m : ℤ) - K)) =
        ∑ m ∈ Finset.range (2 * K + 1),
          ((((m : ℤ) - K : ℤ) : ℝ) + (K : ℝ)) * ((((m : ℤ) - K : ℤ) : ℝ) + (K : ℝ) - 1) *
            ρ ((m : ℤ) - K) := Finset.sum_congr rfl fun m _ ↦ by push_cast; ring
    rw [hconv, ← sum_Icc_eq_sum_range K
      (fun k : ℤ ↦ ((k : ℝ) + (K : ℝ)) * ((k : ℝ) + (K : ℝ) - 1) * ρ k)]
    calc
      ∑ k ∈ Finset.Icc (-(K : ℤ)) K, ((k : ℝ) + (K : ℝ)) * ((k : ℝ) + (K : ℝ) - 1) * ρ k
          = (K : ℝ) * ((K : ℝ) - 1) * (∑ k ∈ Finset.Icc (-(K : ℤ)) K, ρ k) +
              (2 * (K : ℝ) - 1) * (∑ k ∈ Finset.Icc (-(K : ℤ)) K, (k : ℝ) * ρ k) +
              ∑ k ∈ Finset.Icc (-(K : ℤ)) K, (k : ℝ) ^ 2 * ρ k := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (K : ℝ) * ((K : ℝ) - 1) + 2 * diffusionCoeff K ρ := by
            rw [hρ.sum_eq_one, odd_moment_eq_zero hρ, diffusionCoeff_def]; ring
  have hP2 : ((charPoly K ρ).map (algebraMap ℝ ℂ)).derivative.derivative.eval 1 =
      -2 * (diffusionCoeff K ρ : ℂ) := by
    rw [charPoly_map_eq, Polynomial.derivative_sub, Polynomial.derivative_sub,
      Polynomial.derivative_sum, Polynomial.derivative_sum, Polynomial.eval_sub, poly_eval_sum]
    have hderiv_pow : ∀ m : ℕ, ((Polynomial.X ^ m : Polynomial ℂ).derivative.derivative).eval 1 =
        (m : ℂ) * ((m : ℂ) - 1) := fun m ↦ by
      rw [Polynomial.derivative_X_pow, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.derivative_X_pow]
      cases m with | zero => simp | succ m => simp
    have hcast2 : (∑ m ∈ Finset.range (2 * K + 1),
        (m : ℂ) * ((m : ℂ) - 1) * (ρ ((m : ℤ) - K) : ℂ)) =
        (K : ℂ) * ((K : ℂ) - 1) + 2 * (diffusionCoeff K ρ : ℂ) := by
      exact_mod_cast hreal2
    have hsum2 : (∑ m ∈ Finset.range (2 * K + 1),
        ((Polynomial.C (ρ ((m : ℤ) - K) : ℂ) * Polynomial.X ^ m).derivative.derivative).eval 1) =
        ∑ m ∈ Finset.range (2 * K + 1), (m : ℂ) * ((m : ℂ) - 1) * (ρ ((m : ℤ) - K) : ℂ) :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, Polynomial.eval_mul,
          Polynomial.eval_C, hderiv_pow m]; ring
    rw [hderiv_pow K, hsum2, hcast2]; ring
  linear_combination (hd2_1.symm.trans hP2) / 2

/-- Second-order Taylor expansion `ϕ(z) / (z - 1)^2 → -D` as `z → 1`. -/
theorem charLaurent_taylor_one {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    Tendsto (fun z : ℂ ↦ charLaurent K ρ z / (z - 1) ^ 2)
      (nhdsWithin 1 {1}ᶜ) (nhds (-(diffusionCoeff K ρ : ℂ))) := by
  rcases charPoly_factor_one hρ with ⟨R, hPR, hR1⟩
  have hcont : ContinuousAt (fun z : ℂ ↦ R.eval z / z ^ K) 1 :=
    ContinuousAt.div R.continuous.continuousAt (continuous_pow K).continuousAt (by simp)
  have hlim : Tendsto (fun z : ℂ ↦ R.eval z / z ^ K) (nhdsWithin 1 {1}ᶜ)
      (nhds (-(diffusionCoeff K ρ : ℂ))) := by
    rw [← hR1, show R.eval 1 = R.eval 1 / (1 : ℂ) ^ K by simp]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds one_ne_zero),
    eventually_nhdsWithin_of_forall fun _ hz ↦ hz] with z hz0 hz1
  have heval : Polynomial.eval z ((charPoly K ρ).map (algebraMap ℝ ℂ)) =
      z ^ K * charLaurent K ρ z := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, charPoly_aeval K ρ hz0]
  rw [hPR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one] at heval
  rw [div_eq_div_iff (pow_ne_zero K hz0) (pow_ne_zero 2 (sub_ne_zero.mpr hz1)),
    mul_comm (R.eval z), heval, mul_comm]

/-- Unit-circle evaluation `ẑρ(e^{i α}) = ρ̃(α)` of the step generating function. -/
theorem stepGenFun_exp_I_mul {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) (α : ℝ) :
    stepGenFun K ρ (Complex.exp (Complex.I * α)) = (stepFourier K ρ α : ℂ) := by
  rw [stepGenFun_def, stepFourier_def, Complex.ofReal_sum]
  have hterm : ∀ k : ℤ, (ρ k : ℂ) * Complex.exp (Complex.I * α) ^ k =
      ((ρ k * Real.cos ((k : ℝ) * α) : ℝ) : ℂ) +
        ((ρ k * Real.sin ((k : ℝ) * α) : ℝ) : ℂ) * Complex.I := fun k ↦ by
    rw [← Complex.exp_int_mul, show (k : ℂ) * (Complex.I * (α : ℂ)) =
      (((k : ℝ) * α : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsin_zero : (∑ k ∈ Finset.Icc (-(K : ℤ)) K,
      ((ρ k * Real.sin ((k : ℝ) * α) : ℝ) : ℂ)) = 0 := by
    rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero]
    have hneg := sum_Icc_neg K (fun k : ℤ ↦ ρ k * Real.sin ((k : ℝ) * α))
    have hneg' : ∑ k ∈ Finset.Icc (-(K : ℤ)) K, ρ (-k) * Real.sin (((-k : ℤ) : ℝ) * α) =
        -(∑ k ∈ Finset.Icc (-(K : ℤ)) K, ρ k * Real.sin ((k : ℝ) * α)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [hρ.symm k, Int.cast_neg, neg_mul, Real.sin_neg]; ring
    linarith
  rw [hsin_zero, zero_mul, add_zero]

/-- Unit-circle evaluation `ϕ(e^{i α}) = 1 - ρ̃(α)` of the characteristic Laurent function. -/
theorem charLaurent_exp_I_mul {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) (α : ℝ) :
    charLaurent K ρ (Complex.exp (Complex.I * α)) = ((1 - stepFourier K ρ α : ℝ) : ℂ) := by
  rw [charLaurent_def, stepGenFun_exp_I_mul hρ α, Complex.ofReal_sub, Complex.ofReal_one]

/-- Unit-circle lower bound `2 ρ_1 (1 - cos α) ≤ 1 - ρ̃(α)` for all `α : ℝ`. -/
theorem one_sub_stepFourier_ge {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) (α : ℝ) :
    2 * ρ 1 * (1 - Real.cos α) ≤ 1 - stepFourier K ρ α := by
  have h1 : 1 - stepFourier K ρ α =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) K, ρ k * (1 - Real.cos ((k : ℝ) * α)) := by
    conv_lhs => rw [stepFourier_def, ← hρ.sum_eq_one]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1]
  have hK : 1 ≤ K := hρ.one_le_range
  have hsub : ({1, -1} : Finset ℤ) ⊆ Finset.Icc (-(K : ℤ)) K := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_Icc]; rcases hk with rfl | rfl <;> omega
  have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k : ℤ ↦ ρ k * (1 - Real.cos ((k : ℝ) * α))) hsub
    (fun k _ _ ↦ mul_nonneg (hρ.nonneg k) (sub_nonneg.mpr (Real.cos_le_one _)))
  rw [Finset.sum_pair (by omega)] at hsum_le
  simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul, Real.cos_neg, hρ.symm 1] at hsum_le
  linarith

/-- Symmetric lower bound `2 ρ_1 (1 + cos α) ≤ 1 + ρ̃(α)`. -/
theorem one_add_stepFourier_ge {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) (α : ℝ) :
    2 * ρ 1 * (1 + Real.cos α) ≤ 1 + stepFourier K ρ α := by
  have h1 : 1 + stepFourier K ρ α =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) K, ρ k * (1 + Real.cos ((k : ℝ) * α)) := by
    conv_lhs => rw [stepFourier_def, ← hρ.sum_eq_one]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1]
  have hK : 1 ≤ K := hρ.one_le_range
  have hsub : ({1, -1} : Finset ℤ) ⊆ Finset.Icc (-(K : ℤ)) K := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_Icc]; rcases hk with rfl | rfl <;> omega
  have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k : ℤ ↦ ρ k * (1 + Real.cos ((k : ℝ) * α))) hsub
    (fun k _ _ ↦ mul_nonneg (hρ.nonneg k) (by linarith [Real.neg_one_le_cos ((k : ℝ) * α)]))
  rw [Finset.sum_pair (by omega)] at hsum_le
  simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul, Real.cos_neg, hρ.symm 1] at hsum_le
  linarith

/-- Nonnegativity `0 ≤ 1 - ρ̃(α)` for all `α : ℝ`. -/
theorem one_sub_stepFourier_nonneg {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ)
    (α : ℝ) : 0 ≤ 1 - stepFourier K ρ α := by
  have hnonneg : 0 ≤ 2 * ρ 1 * (1 - Real.cos α) :=
    mul_nonneg (mul_nonneg zero_le_two (le_of_lt hρ.pos_one)) (sub_nonneg.mpr (Real.cos_le_one α))
  linarith [one_sub_stepFourier_ge hρ α]

/-- Boundedness `|ρ̃(α)| ≤ 1` of the step Fourier transform. -/
theorem abs_stepFourier_le_one {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) (α : ℝ) :
    |stepFourier K ρ α| ≤ 1 := by
  rw [stepFourier_def]
  calc
    |∑ k ∈ Finset.Icc (-(K : ℤ)) K, ρ k * Real.cos ((k : ℝ) * α)|
        ≤ ∑ k ∈ Finset.Icc (-(K : ℤ)) K, |ρ k * Real.cos ((k : ℝ) * α)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc (-(K : ℤ)) K, ρ k := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul, abs_of_nonneg (hρ.nonneg k)]
          exact mul_le_of_le_one_right (hρ.nonneg k) (Real.abs_cos_le_one _)
    _ = 1 := hρ.sum_eq_one

/-- Nonvanishing `ϕ(z) ≠ 0` on the punctured unit circle `‖z‖ = 1`, `z ≠ 1`. -/
theorem charLaurent_ne_zero_on_unitCircle {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ)
    {z : ℂ} (hnorm : ‖z‖ = 1) (hz : z ≠ 1) : charLaurent K ρ z ≠ 0 := by
  set α : ℝ := Complex.arg z
  have hz_exp : z = Complex.exp (Complex.I * α) := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at h; exact h.symm
  rw [hz_exp, charLaurent_exp_I_mul hρ α, ne_eq, Complex.ofReal_eq_zero]
  intro hzero
  have hle := one_sub_stepFourier_ge hρ α; rw [hzero] at hle
  have hcos_le := Real.cos_le_one α; have hρ1 := hρ.pos_one
  have hcos : Real.cos α = 1 := by nlinarith
  have hsin_sq := Real.sin_sq_add_cos_sq α
  have hsin : Real.sin α = 0 := by nlinarith
  apply hz
  rw [hz_exp, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  simp

/-! ### Section 2.1 (continued): Root Factorization and Product Formulas -/

/-- Existence of an open-unit-disk root factorization `RootFactorization K ρ`. -/
theorem exists_rootFactorization {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    Nonempty (RootFactorization K ρ) := by
  have hK : 1 ≤ K := hρ.one_le_range
  rcases charPoly_natDegree_and_leadingCoeff hρ with ⟨hdegP, hleadP⟩
  rcases charPoly_factor_one hρ with ⟨R, hPR, hR1⟩
  set P : Polynomial ℂ := (charPoly K ρ).map (algebraMap ℝ ℂ)
  have hmonic : ((Polynomial.X - 1 : Polynomial ℂ) ^ 2).Monic := (Polynomial.monic_X_sub_C 1).pow 2
  have hRne : R ≠ 0 := fun hR0 ↦ by
    rw [hR0, mul_zero] at hPR
    have hP0 : P.leadingCoeff = 0 := by rw [hPR]; simp
    rw [hleadP, neg_eq_zero, Complex.ofReal_eq_zero] at hP0; linarith [hρ.pos_range]
  have hdegR : R.natDegree = 2 * (K - 1) := by
    have h1 : P.natDegree = ((Polynomial.X - 1 : Polynomial ℂ) ^ 2).natDegree + R.natDegree := by
      rw [hPR, Polynomial.natDegree_mul hmonic.ne_zero hRne]
    rw [hdegP, Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_sub_C,
      mul_one] at h1; omega
  have hleadR : R.leadingCoeff = -(ρ K : ℂ) := by
    have h1 : P.leadingCoeff =
        ((Polynomial.X - 1 : Polynomial ℂ) ^ 2).leadingCoeff * R.leadingCoeff := by
      rw [hPR, Polynomial.leadingCoeff_mul]
    rw [hleadP, hmonic.leadingCoeff, one_mul] at h1; exact h1.symm
  have hsplits : R.Splits := IsAlgClosed.splits R
  have hR_prod : R = Polynomial.C (-(ρ K : ℂ)) *
      (R.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    rw [← hleadR]; exact hsplits.eq_prod_roots
  have hcardM : R.roots.card = 2 * (K - 1) := by
    rw [← hdegR]; exact Polynomial.splits_iff_card_roots.mp hsplits
  have hc : -(ρ K : ℂ) ≠ 0 := by
    rw [neg_ne_zero, Complex.ofReal_ne_zero]; exact ne_of_gt hρ.pos_range
  have hR0 : R.eval 0 = -(ρ K : ℂ) := by
    have hP0 : P.eval 0 = -(ρ K : ℂ) := by
      rw [show P = Polynomial.X ^ K - ∑ m ∈ Finset.range (2 * K + 1),
          Polynomial.C (ρ ((m : ℤ) - K) : ℂ) * Polynomial.X ^ m from charPoly_map_eq K ρ,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega),
        zero_sub, poly_eval_sum, Finset.sum_eq_single 0]
      · simp [hρ.symm K]
      · intro m _ hm; simp [hm]
      · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
    have h1 : P.eval 0 = R.eval 0 := by rw [hPR]; simp
    exact h1.symm.trans hP0
  have hroots_prop : ∀ r ∈ R.roots, r ≠ 0 ∧ ‖r‖ ≠ 1 := fun r hr ↦ by
    have hRr : R.eval r = 0 := (Polynomial.mem_roots hRne).mp hr
    have hr0 : r ≠ 0 := fun h0 ↦ by rw [h0, hR0] at hRr; exact hc hRr
    have hr1 : r ≠ 1 := fun h1 ↦ by
      rw [h1, hR1, neg_eq_zero, Complex.ofReal_eq_zero] at hRr; linarith [diffusionCoeff_pos hρ]
    have hPr : P.eval r = 0 := by rw [hPR, Polynomial.eval_mul, hRr, mul_zero]
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, charPoly_aeval K ρ hr0, mul_eq_zero,
      pow_eq_zero_iff (by omega)] at hPr
    exact ⟨hr0, fun hnorm ↦ charLaurent_ne_zero_on_unitCircle hρ hnorm hr1 (hPr.resolve_left hr0)⟩
  have hprod_neg : (R.roots.map fun r ↦ -r).prod = 1 := by
    have h0 := congrArg (Polynomial.eval 0) hR_prod
    rw [hR0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map] at h0
    have hmap : (R.roots.map ((Polynomial.eval 0) ∘ fun r ↦ Polynomial.X - Polynomial.C r)) =
        R.roots.map fun r ↦ -r := Multiset.map_congr rfl fun r _ ↦ by simp
    rw [hmap] at h0
    exact mul_left_cancel₀ hc (h0.symm.trans (mul_one _).symm)
  set Q : Polynomial ℂ := Polynomial.C (-(ρ K : ℂ)) *
      (R.roots.map fun r ↦ Polynomial.X - Polynomial.C r⁻¹).prod
  have hRQ : R = Q := by
    refine Polynomial.eq_of_infinite_eval_eq R Q ?_
    refine Set.Infinite.mono (s := ({0, 1} : Finset ℂ)ᶜ) ?_ (Finset.finite_toSet _).infinite_compl
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or, Set.mem_ofPred_eq] at hz ⊢
    rcases hz with ⟨hz0, hz1⟩
    have hpal : P.eval z = z ^ (2 * K) * P.eval z⁻¹ := by
      rw [Polynomial.eval_map, Polynomial.eval_map, ← Polynomial.aeval_def, ← Polynomial.aeval_def]
      exact charPoly_aeval_inv hρ hz0
    rw [hPR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one] at hpal
    have hR_inv : R.eval z = z ^ (2 * (K - 1)) * R.eval z⁻¹ := by
      have hpow2 : z ^ (2 * K) = z ^ 2 * z ^ (2 * (K - 1)) := by rw [← pow_add]; congr 1; omega
      have hsq : z ^ 2 * (z⁻¹ - 1) ^ 2 = (z - 1) ^ 2 := by field_simp [hz0]; ring
      have hpal' : (z - 1) ^ 2 * R.eval z = (z - 1) ^ 2 * (z ^ (2 * (K - 1)) * R.eval z⁻¹) := by
        calc (z - 1) ^ 2 * R.eval z = z ^ (2 * K) * ((z⁻¹ - 1) ^ 2 * R.eval z⁻¹) := hpal
          _ = (z ^ 2 * (z⁻¹ - 1) ^ 2) * (z ^ (2 * (K - 1)) * R.eval z⁻¹) := by rw [hpow2]; ring
          _ = (z - 1) ^ 2 * (z ^ (2 * (K - 1)) * R.eval z⁻¹) := by rw [hsq]
      exact mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hz1)) hpal'
    have hR_rhs : z ^ (2 * (K - 1)) * R.eval z⁻¹ =
        -(ρ K : ℂ) * (R.roots.map fun r ↦ z - r⁻¹).prod := by
      conv_lhs => rw [hR_prod]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
      have hmap1 : R.roots.map ((Polynomial.eval z⁻¹) ∘ fun r ↦ Polynomial.X - Polynomial.C r) =
          R.roots.map fun r ↦ z⁻¹ - r := Multiset.map_congr rfl fun r _ ↦ by simp
      have hpow_card : z ^ (2 * (K - 1)) = (R.roots.map fun _ ↦ z).prod := by
        rw [Multiset.map_const', Multiset.prod_replicate, hcardM]
      rw [hmap1, mul_comm (-(ρ K : ℂ)), ← mul_assoc, hpow_card, ← Multiset.prod_map_mul]
      have hfac : (R.roots.map fun r ↦ z * (z⁻¹ - r)).prod =
          (R.roots.map fun r ↦ -r).prod * (R.roots.map fun r ↦ z - r⁻¹).prod := by
        rw [← Multiset.prod_map_mul]
        refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr ↦ ?_)
        have hr0 := (hroots_prop r hr).1; field_simp [hz0, hr0]; ring
      rw [hfac, hprod_neg, one_mul, mul_comm]
    have hQ_rhs : Q.eval z = -(ρ K : ℂ) * (R.roots.map fun r ↦ z - r⁻¹).prod := by
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Multiset.map_map]
      congr 2; exact Multiset.map_congr rfl fun r _ ↦ by simp
    exact hR_inv.trans (hR_rhs.trans hQ_rhs.symm)
  have hroots_inv : R.roots.map Inv.inv = R.roots := by
    have hq := congrArg Polynomial.roots hRQ
    have hmap : (R.roots.map fun r ↦ Polynomial.X - Polynomial.C r⁻¹) =
        (R.roots.map Inv.inv).map fun a ↦ Polynomial.X - Polynomial.C a := by
      rw [Multiset.map_map]; rfl
    rw [Polynomial.roots_C_mul _ hc, hmap, Polynomial.roots_multiset_prod_X_sub_C] at hq
    exact hq.symm
  set Min : Multiset ℂ := R.roots.filter (fun r ↦ ‖r‖ < 1)
  have hM_split : R.roots = Min + Min.map Inv.inv := by
    have hpart := (Multiset.filter_add_not (fun r : ℂ ↦ ‖r‖ < 1) R.roots).symm
    have hmap_filter : Min.map Inv.inv = R.roots.filter (fun r : ℂ ↦ ¬‖r‖ < 1) := by
      ext w
      have hmap_inv_id : ∀ s : Multiset ℂ, (s.map Inv.inv).map Inv.inv = s := fun s ↦ by
        rw [Multiset.map_map, show (Inv.inv ∘ Inv.inv : ℂ → ℂ) = id from funext inv_inv,
          Multiset.map_id]
      have hc1 : Multiset.count w (Min.map Inv.inv) = Multiset.count w⁻¹ Min := by
        have := Multiset.count_map_eq_count' Inv.inv (Min.map Inv.inv) inv_injective w
        rw [hmap_inv_id] at this; exact this.symm
      have hcount_inv : Multiset.count w⁻¹ R.roots = Multiset.count w R.roots := by
        have := Multiset.count_map_eq_count' Inv.inv R.roots inv_injective w
        rwa [hroots_inv] at this
      rw [hc1, Multiset.count_filter, Multiset.count_filter]
      by_cases hw : w ∈ R.roots
      · have hprop := hroots_prop w hw
        have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hprop.1
        have hiff : ‖w⁻¹‖ < 1 ↔ ¬‖w‖ < 1 := by
          rw [norm_inv, inv_lt_one_iff₀]
          exact ⟨fun h ↦ by rcases h with h | h <;> linarith,
            fun h ↦ Or.inr (lt_of_le_of_ne (not_lt.mp h) (Ne.symm hprop.2))⟩
        by_cases h1 : ‖w‖ < 1
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hiff.mp h h1)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (h h1))]
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hiff.mpr h1))),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)), hcount_inv]
      · have hw' : w⁻¹ ∉ R.roots := fun h ↦
          hw (Multiset.count_pos.mp (hcount_inv ▸ Multiset.count_pos.mpr h))
        simp [Multiset.count_eq_zero.mpr hw, Multiset.count_eq_zero.mpr hw']
    rw [hpart, hmap_filter]
  have hcard_in : Min.card = K - 1 := by
    have hc_card := congrArg Multiset.card hM_split
    rw [hcardM, Multiset.card_add, Multiset.card_map] at hc_card; omega
  set l : List ℂ := Min.toList
  have hlen : l.length = K - 1 := by rw [Multiset.length_toList, hcard_in]
  let roots : Fin (K - 1) → ℂ := fun a ↦ -(l[a.1]'(by omega))
  have hmem_in : ∀ a : Fin (K - 1), l[a.1]'(by omega) ∈ Min := fun a ↦
    Multiset.mem_toList.mp (List.getElem_mem _)
  refine ⟨⟨roots,
    fun a ↦ by
      rw [norm_neg, norm_pos_iff]
      exact (hroots_prop _ (Multiset.mem_of_mem_filter (hmem_in a))).1,
    fun a ↦ by rw [norm_neg]; exact (Multiset.mem_filter.mp (hmem_in a)).2, ?_⟩⟩
  change P = _
  rw [hPR, hR_prod, ← mul_assoc, mul_comm ((Polynomial.X - 1) ^ 2)]
  congr 1
  have hmap_in : (Finset.univ.val.map fun a : Fin (K - 1) ↦ -roots a) = Min := by
    have h1 : (List.ofFn fun a : Fin (K - 1) ↦ -roots a) = l :=
      List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ by simp [roots]
    rw [← Multiset.coe_toList Min]
    change ((List.finRange (K - 1)).map fun a ↦ -roots a : Multiset ℂ) = (l : Multiset ℂ)
    rw [← List.ofFn_eq_map, h1]
  rw [hM_split, Multiset.map_add, Multiset.prod_add, ← hmap_in, Multiset.map_map,
    Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, Finset.prod_eq_multiset_prod]
  rw [← Multiset.prod_map_mul]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ by simp [sub_neg_eq_add, inv_neg])

/-- Complex conjugate invariance of the root parameter multiset of `RootFactorization K ρ`. -/
theorem rootFactorization_conj_symm {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ)
    (rf : RootFactorization K ρ) :
    (Finset.univ.val.map rf.roots).map star = Finset.univ.val.map rf.roots := by
  set P : Polynomial ℂ := (charPoly K ρ).map (algebraMap ℝ ℂ)
  have hP_star : P.map (starRingEnd ℂ) = P := by
    rw [Polynomial.map_map]; congr 1; ext x; simp
  have hroots_star : P.roots.map star = P.roots := by
    have h1 := congrArg Polynomial.roots hP_star
    rw [(IsAlgClosed.splits P).roots_map (starRingEnd ℂ)] at h1; exact h1
  have hP_roots : P.roots = {1, 1} + (Finset.univ.val.map fun a ↦ -rf.roots a) +
      (Finset.univ.val.map fun a ↦ -(rf.roots a)⁻¹) := by
    have hc : Polynomial.C (-ρ K : ℂ) ≠ 0 := by
      rw [ne_eq, Polynomial.C_eq_zero, neg_eq_zero, Complex.ofReal_eq_zero]
      exact ne_of_gt hρ.pos_range
    have h1ne : (Polynomial.X - 1 : Polynomial ℂ) ≠ 0 := by
      rw [← Polynomial.C_1]; exact Polynomial.X_sub_C_ne_zero 1
    have hprod_ne : (∏ a : Fin (K - 1),
        ((Polynomial.X + Polynomial.C (rf.roots a)) *
          (Polynomial.X + Polynomial.C (rf.roots a)⁻¹))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ ↦
        mul_ne_zero (by simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-rf.roots a))
          (by simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-(rf.roots a)⁻¹))
    have hq : P.roots = _ := congrArg Polynomial.roots rf.poly_eq
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hc (pow_ne_zero 2 h1ne)) hprod_ne),
      Polynomial.roots_mul (mul_ne_zero hc (pow_ne_zero 2 h1ne)), Polynomial.roots_C, zero_add,
      Polynomial.roots_pow, ← Polynomial.C_1, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
      Finset.prod_eq_multiset_prod, Polynomial.roots_multiset_prod] at hq
    · have hmap : ((Finset.univ.val.map fun a ↦
          (Polynomial.X + Polynomial.C (rf.roots a)) *
            (Polynomial.X + Polynomial.C (rf.roots a)⁻¹)).bind Polynomial.roots) =
          (Finset.univ.val.map fun a ↦ -rf.roots a) +
            (Finset.univ.val.map fun a ↦ -(rf.roots a)⁻¹) := by
        have hterm : ∀ a : Fin (K - 1),
            ((Polynomial.X + Polynomial.C (rf.roots a)) *
              (Polynomial.X + Polynomial.C (rf.roots a)⁻¹)).roots =
              {-rf.roots a, -(rf.roots a)⁻¹} := fun a ↦ by
          have h1 : Polynomial.X + Polynomial.C (rf.roots a) =
              Polynomial.X - Polynomial.C (-rf.roots a) := by simp [sub_neg_eq_add]
          have h2 : Polynomial.X + Polynomial.C (rf.roots a)⁻¹ =
              Polynomial.X - Polynomial.C (-(rf.roots a)⁻¹) := by simp [sub_neg_eq_add]
          rw [h1, h2, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
            (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
          rfl
        ext w
        rw [Multiset.count_bind, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
        simp_rw [Function.comp_def, hterm]
        simp [Multiset.count_cons, Multiset.count_singleton, Finset.sum_add_distrib, eq_comm]; omega
      rw [hq, hmap]; rfl
    · intro hp
      rcases Multiset.mem_map.mp hp with ⟨a, _, ha⟩
      exact mul_ne_zero (by simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-rf.roots a))
        (by simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-(rf.roots a)⁻¹)) ha
  have hfilter : P.roots.filter (fun w ↦ ‖w‖ < 1) = Finset.univ.val.map fun a ↦ -rf.roots a := by
    rw [hP_roots, Multiset.filter_add, Multiset.filter_add]
    have hf1 : ({1, 1} : Multiset ℂ).filter (fun w ↦ ‖w‖ < 1) = 0 := by
      rw [Multiset.filter_eq_nil]; intro w hw
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
        or_self] at hw
      subst hw; simp
    have hf2 : (Finset.univ.val.map fun a ↦ -rf.roots a).filter (fun w ↦ ‖w‖ < 1) =
        Finset.univ.val.map fun a ↦ -rf.roots a := by
      rw [Multiset.filter_eq_self]; intro w hw
      rcases Multiset.mem_map.mp hw with ⟨a, _, rfl⟩; rw [norm_neg]; exact rf.norm_lt_one a
    have hf3 : (Finset.univ.val.map fun a ↦ -(rf.roots a)⁻¹).filter (fun w ↦ ‖w‖ < 1) = 0 := by
      rw [Multiset.filter_eq_nil]; intro w hw
      rcases Multiset.mem_map.mp hw with ⟨a, _, rfl⟩
      rw [norm_neg, norm_inv]; linarith [(one_lt_inv₀ (rf.norm_pos a)).mpr (rf.norm_lt_one a)]
    rw [hf1, hf2, hf3, zero_add, add_zero]
  have hfilter_star : (Finset.univ.val.map fun a ↦ -rf.roots a).map star =
      Finset.univ.val.map fun a ↦ -rf.roots a := by
    rw [← hfilter]
    have hmap_star_id : ∀ s : Multiset ℂ, (s.map star).map star = s := fun s ↦ by
      rw [Multiset.map_map, show (star ∘ star : ℂ → ℂ) = id from funext star_star, Multiset.map_id]
    have hcomm : (P.roots.filter fun w ↦ ‖w‖ < 1).map star =
        (P.roots.map star).filter fun w ↦ ‖w‖ < 1 := by
      ext w
      have hc1 := Multiset.count_map_eq_count' star ((P.roots.filter fun w ↦ ‖w‖ < 1).map star)
        star_injective w
      have hc2 := Multiset.count_map_eq_count' star P.roots star_injective (star w)
      rw [hmap_star_id] at hc1
      rw [star_star] at hc2
      rw [← hc1, Multiset.count_filter, Multiset.count_filter, hc2, norm_star]
    rw [hcomm, hroots_star]
  have hneg : (Finset.univ.val.map fun a ↦ -rf.roots a) =
      (Finset.univ.val.map rf.roots).map Neg.neg := by
    rw [Multiset.map_map]; rfl
  rw [hneg, Multiset.map_map] at hfilter_star
  have h1 := congrArg (Multiset.map Neg.neg) hfilter_star
  rw [Multiset.map_map, Multiset.map_map] at h1
  simpa [Function.comp_def] using h1

/-- Reality of `(∏ a, rf.roots a)`, `(∏ a, (1 + rf.roots a))`, and
`∑ a, rf.roots a / (1 + rf.roots a)`. -/
theorem rootFactorization_im_eq_zero {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ)
    (rf : RootFactorization K ρ) :
    (∏ a : Fin (K - 1), rf.roots a).im = 0 ∧
      (∏ a : Fin (K - 1), (1 + rf.roots a)).im = 0 ∧
      (∑ a : Fin (K - 1), rf.roots a / (1 + rf.roots a)).im = 0 := by
  have hsym := rootFactorization_conj_symm hρ rf
  have hprod_map : ∀ g : ℂ → ℂ, (∀ z, star (g z) = g (star z)) →
      (∏ a : Fin (K - 1), g (rf.roots a)).im = 0 := fun g hg ↦ by
    rw [← Complex.conj_eq_iff_im, starRingEnd_apply, star_prod]
    simp_rw [hg, Finset.prod_eq_multiset_prod]
    have hm1 : (Finset.univ.val.map fun x ↦ g (star (rf.roots x))) =
        ((Finset.univ.val.map rf.roots).map star).map g := by
      rw [Multiset.map_map, Multiset.map_map]; rfl
    have hm2 : (Finset.univ.val.map fun a ↦ g (rf.roots a)) =
        (Finset.univ.val.map rf.roots).map g := by
      rw [Multiset.map_map]; rfl
    rw [hm1, hm2, hsym]
  refine ⟨hprod_map id (fun _ ↦ rfl), hprod_map (fun z ↦ 1 + z) (fun _ ↦ by simp), ?_⟩
  rw [← Complex.conj_eq_iff_im, starRingEnd_apply, star_sum]
  have hdiv : ∀ a : Fin (K - 1),
      star (rf.roots a / (1 + rf.roots a)) =
        star (rf.roots a) / (1 + star (rf.roots a)) := fun _ ↦ by simp
  simp_rw [hdiv, Finset.sum_eq_multiset_sum]
  have hm1 : (Finset.univ.val.map fun x ↦ star (rf.roots x) / (1 + star (rf.roots x))) =
      ((Finset.univ.val.map rf.roots).map star).map (fun z ↦ z / (1 + z)) := by
    rw [Multiset.map_map, Multiset.map_map]; rfl
  have hm2 : (Finset.univ.val.map fun a ↦ rf.roots a / (1 + rf.roots a)) =
      (Finset.univ.val.map rf.roots).map (fun z ↦ z / (1 + z)) := by
    rw [Multiset.map_map]; rfl
  rw [hm1, hm2, hsym]

/-- Existence of a real positive parameter `0 < z_a < 1` when `K` is even (`K ≥ 2`). -/
theorem exists_real_pos_root_of_even {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ)
    (rf : RootFactorization K ρ) (heven : Even K) (hK : 2 ≤ K) :
    ∃ a : Fin (K - 1), (rf.roots a).im = 0 ∧ 0 < (rf.roots a).re ∧ (rf.roots a).re < 1 := by
  have hQ0 : (charPoly K ρ).eval 0 < 0 := by
    rw [charPoly_eval_real, zero_pow (by omega), zero_sub, Finset.sum_eq_single 0]
    · simp [hρ.symm K, hρ.pos_range]
    · intro m _ hm; simp [hm]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  have hQneg1 : 0 < (charPoly K ρ).eval (-1) := by
    have hcomplex : Polynomial.aeval (-1 : ℂ) (charPoly K ρ) =
        (((charPoly K ρ).eval (-1) : ℝ) : ℂ) := by
      have h := Polynomial.aeval_algebraMap_apply ℂ (-1 : ℝ) (charPoly K ρ)
      simpa using h
    rw [charPoly_aeval K ρ (by norm_num), heven.neg_one_pow, one_mul] at hcomplex
    have hexp : (-1 : ℂ) = Complex.exp (Complex.I * Real.pi) := by
      rw [mul_comm, Complex.exp_mul_I, Complex.cos_pi, Complex.sin_pi]; simp
    rw [hexp, charLaurent_exp_I_mul hρ Real.pi, Complex.ofReal_inj] at hcomplex
    have hge := one_sub_stepFourier_ge hρ Real.pi
    rw [Real.cos_pi] at hge; linarith [hρ.pos_one]
  rcases intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0) (charPoly K ρ).continuous.continuousOn
    ⟨le_of_lt hQ0, le_of_lt hQneg1⟩ with ⟨x₀, hx₀_mem, hx₀_root⟩
  dsimp only at hx₀_root
  have hx₀_lt0 : x₀ < 0 := lt_of_le_of_ne hx₀_mem.2 fun h ↦ by rw [h] at hx₀_root; linarith
  have hx₀_gt : -1 < x₀ := lt_of_le_of_ne hx₀_mem.1 fun h ↦ by rw [← h] at hx₀_root; linarith
  have hP_root : ((charPoly K ρ).map (algebraMap ℝ ℂ)).eval (x₀ : ℂ) = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def,
      show (x₀ : ℂ) = algebraMap ℝ ℂ x₀ from rfl, Polynomial.aeval_algebraMap_apply]
    change algebraMap ℝ ℂ ((charPoly K ρ).eval x₀) = 0
    rw [hx₀_root, map_zero]
  rw [rf.poly_eq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_prod] at hP_root
  have hc : -(ρ K : ℂ) ≠ 0 := by
    rw [neg_ne_zero, Complex.ofReal_ne_zero]; exact ne_of_gt hρ.pos_range
  have hsub1 : ((x₀ : ℂ) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith)
  simp only [mul_eq_zero, hc, hsub1, false_or, Finset.prod_eq_zero_iff, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hP_root
  rcases hP_root with ⟨a, _, ha1 | ha2⟩
  · have hza : rf.roots a = -(x₀ : ℂ) := eq_neg_of_add_eq_zero_right ha1
    exact ⟨a, by rw [hza]; simp, by rw [hza]; simp; linarith, by rw [hza]; simp; linarith⟩
  · exfalso
    have hza : (rf.roots a)⁻¹ = -(x₀ : ℂ) := eq_neg_of_add_eq_zero_right ha2
    have hnorm := congrArg norm hza
    rw [norm_inv, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx₀_lt0] at hnorm
    linarith [(one_lt_inv₀ (rf.norm_pos a)).mpr (rf.norm_lt_one a)]

/-- Product factorization of `ϕ(z)` over the interior roots and their reciprocals (`z ≠ 0`). -/
theorem charLaurent_eq_prod₁ (K : ℕ) (ρ : ℤ → ℝ) (rf : RootFactorization K ρ)
    {z : ℂ} (hz : z ≠ 0) :
    charLaurent K ρ z = -(ρ K : ℂ) / z ^ K * (z - 1) ^ 2 *
      ∏ a : Fin (K - 1), ((z + rf.roots a) * (z + (rf.roots a)⁻¹)) := by
  have heval : Polynomial.eval z ((charPoly K ρ).map (algebraMap ℝ ℂ)) =
      z ^ K * charLaurent K ρ z := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, charPoly_aeval K ρ hz]
  rw [rf.poly_eq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_prod] at heval
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C] at heval
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero K hz),
    mul_comm (charLaurent K ρ z)]
  exact heval.symm

/-- Self-reciprocal product formula for `ϕ(z)` (`z ≠ 0`). -/
theorem charLaurent_eq_prod₂ {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ)
    (rf : RootFactorization K ρ) {z : ℂ} (hz : z ≠ 0) :
    charLaurent K ρ z = (ρ K : ℂ) * (1 - z) * (1 - z⁻¹) *
      ∏ a : Fin (K - 1), ((rf.roots a + z) * (rf.roots a + z⁻¹) / rf.roots a) := by
  rw [charLaurent_eq_prod₁ K ρ rf hz]
  have hK : 1 ≤ K := hρ.one_le_range
  have hpow : z ^ K = z * ∏ _a : Fin (K - 1), z := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_succ']; congr 1; omega
  have hfront : -(ρ K : ℂ) / z * (z - 1) ^ 2 = (ρ K : ℂ) * (1 - z) * (1 - z⁻¹) := by
    field_simp [hz]; ring
  have hrearr : -(ρ K : ℂ) / (z * ∏ _a : Fin (K - 1), z) * (z - 1) ^ 2 *
      ∏ a : Fin (K - 1), ((z + rf.roots a) * (z + (rf.roots a)⁻¹)) =
      (-(ρ K : ℂ) / z * (z - 1) ^ 2) *
        ((∏ a : Fin (K - 1), ((z + rf.roots a) * (z + (rf.roots a)⁻¹))) /
          ∏ _a : Fin (K - 1), z) := by ring
  rw [hpow, hrearr, hfront, ← Finset.prod_div_distrib]
  congr 1; refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hza : rf.roots a ≠ 0 := rf.ne_zero a
  field_simp [hz, hza]; ring

/-- Complex root-product formula for the diffusion coefficient `D`. -/
theorem diffusionCoeff_eq_prod {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ)
    (rf : RootFactorization K ρ) :
    (diffusionCoeff K ρ : ℂ) = (ρ K : ℂ) *
      ∏ a : Fin (K - 1), ((1 + rf.roots a) * (1 + (rf.roots a)⁻¹)) := by
  have hlim1 : Tendsto (fun z : ℂ ↦ -(charLaurent K ρ z / (z - 1) ^ 2))
      (nhdsWithin 1 {1}ᶜ) (nhds (diffusionCoeff K ρ : ℂ)) := by
    simpa using (charLaurent_taylor_one hρ).neg
  let g : ℂ → ℂ := fun z ↦ ((ρ K : ℂ) / z ^ K) *
    ∏ a : Fin (K - 1), ((z + rf.roots a) * (z + (rf.roots a)⁻¹))
  have hcont_prod : Continuous fun z : ℂ ↦
      ∏ a : Fin (K - 1), ((z + rf.roots a) * (z + (rf.roots a)⁻¹)) :=
    continuous_finsetProd Finset.univ fun _ _ ↦ by fun_prop
  have hlim2 : Tendsto g (nhdsWithin 1 {1}ᶜ) (nhds (g 1)) :=
    (ContinuousAt.mul (ContinuousAt.div continuousAt_const (continuous_pow K).continuousAt
      (by simp)) hcont_prod.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have heq_ev : (fun z : ℂ ↦ -(charLaurent K ρ z / (z - 1) ^ 2)) =ᶠ[nhdsWithin 1 {1}ᶜ] g := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds one_ne_zero),
      eventually_nhdsWithin_of_forall fun _ hz ↦ hz] with z hz0 hz1
    rw [charLaurent_eq_prod₁ K ρ rf hz0]
    have hsub : (z - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hz1)
    dsimp only [g]
    rw [mul_right_comm, mul_div_cancel_right₀ _ hsub]; ring
  simpa [g] using tendsto_nhds_unique (hlim1.congr' heq_ev) hlim2

/-- Real product formula `D = ρ_K Re(∏_a (1 + z_a)(1 + z_a⁻¹))` for `diffusionCoeff K ρ`. -/
theorem diffusionCoeff_eq_prod_real {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ)
    (rf : RootFactorization K ρ) :
    diffusionCoeff K ρ = ρ K *
      (∏ a : Fin (K - 1), ((1 + rf.roots a) * (1 + (rf.roots a)⁻¹))).re := by
  simpa using congrArg Complex.re (diffusionCoeff_eq_prod hρ rf)

end

end Papers.arxiv_2510_17329
