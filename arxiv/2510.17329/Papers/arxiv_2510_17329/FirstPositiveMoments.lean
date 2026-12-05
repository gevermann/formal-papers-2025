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
public import Papers.arxiv_2510_17329.Enhancement
import Papers.arxiv_2510_17329.Factorization
import Papers.arxiv_2510_17329.FirstPositive
import Papers.arxiv_2510_17329.PollaczekSpitzer
import Papers.arxiv_2510_17329.Survival
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Moments of the First Positive Position and Dilution Invariance

Formalizes the contour representation `\ref{fcontour}` (eq. `(2.49)`), Subsection 2.6
(`\ref{hmoments}`, eqs. `(2.57)`--`(2.63)`), and Remark 2 (lazy-dilution invariance) of
`paper.tex` (`arXiv:2510.17329v1`).

## Main declarations

* `Papers.«arxiv-2510.17329».firstPosGenFun_eq_contour`: Pollaczek--Spitzer contour formula.
* `Papers.«arxiv-2510.17329».factorialCumulant_one`, `sum_root_div_one_add_pow_im_eq_zero`,
  `firstPosGenFun_eq_exp_factorialCumulant`: factorial cumulant series (`\ref{fsolser}`).
* `Papers.«arxiv-2510.17329».firstPosMoment_one`, `firstPosMoment_two`,
  `firstPosMoment_two_eq_extrap`, `firstPosMoment_three`, `firstPosMoment_four`,
  `reducedVariance_eq`, `reducedVariance_nonneg`, `enhancementFactor_mul_sqrt_diffusionCoeff_le`:
  moments of `H`, reduced variance `V`, and `ℰ √D ≤ 2 ℓ - 1`.
* `Papers.«arxiv-2510.17329».rootFactorization_roots_unique`,
  `elemSymmZero_eq_of_rootFactorization`, `factorialCumulant_eq_of_rootFactorization`,
  `wienerHopfDenomCoeff_eq_of_rootFactorization`, `homWienerHopfSeq_eq_of_rootFactorization`:
  root-multiset uniqueness across `RootFactorization K ρ`.
* `Papers.«arxiv-2510.17329».extrapolationLength_diluteStepDist`, `elemSymmZero_diluteStepDist`,
  `factorialCumulant_diluteStepDist`, `wienerHopfDenomCoeff_diluteStepDist`,
  `homWienerHopfSeq_diluteStepDist`, `firstPosProb_diluteStepDist`,
  `firstPosGenFun_diluteStepDist`, `firstPosMoment_diluteStepDist`,
  `reducedVariance_diluteStepDist`, `survivalGreen_div_sq_diluteStepDist`: dilution invariance.

## Source correspondence

* `paper.tex` (`arXiv:2510.17329v1`), Remark 2 (lines 244--247),
  `\ref{fcontour}` (eq. `(2.49)`), and Subsection 2.6 (`\ref{hmoments}`, eqs. `(2.57)`--`(2.63)`).
-/

namespace Papers.arxiv_2510_17329

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

public section

/-! ### Private Algebraic and Multiset Helpers -/

private lemma poly_coeff_sum {R : Type*} [Semiring R] (d : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) : (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha _ => simp [Finset.sum_insert ha]

private lemma coeff_one_add_X_pow (k n : ℕ) :
    ((1 + Polynomial.X : Polynomial ℂ) ^ k).coeff n = (Nat.choose k n : ℂ) := by
  induction k generalizing n with
  | zero => cases n <;> simp [Polynomial.coeff_one]
  | succ k ih =>
    rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add, ih n]
    cases n with
    | zero => simp
    | succ n => rw [Polynomial.coeff_mul_X, ih n, Nat.choose_succ_succ, Nat.cast_add, add_comm]

private lemma newton_identities {ι : Type*} (s : Finset ι) (u : ι → ℂ) :
    let Q := ∏ a ∈ s, (1 + Polynomial.C (u a) * Polynomial.X)
    Q.coeff 0 = 1 ∧ Q.coeff 1 = ∑ a ∈ s, u a ∧
      2 * Q.coeff 2 = (∑ a ∈ s, u a) ^ 2 - ∑ a ∈ s, u a ^ 2 ∧
      6 * Q.coeff 3 = (∑ a ∈ s, u a) ^ 3 - 3 * (∑ a ∈ s, u a) * (∑ a ∈ s, u a ^ 2) +
        2 * ∑ a ∈ s, u a ^ 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    dsimp only at ih ⊢; rcases ih with ⟨h0, h1, h2, h3⟩
    have hQ : (∏ b ∈ insert a s, (1 + Polynomial.C (u b) * Polynomial.X)) =
        (∏ b ∈ s, (1 + Polynomial.C (u b) * Polynomial.X)) +
          Polynomial.C (u a) * (Polynomial.X *
            ∏ b ∈ s, (1 + Polynomial.C (u b) * Polynomial.X)) := by
      rw [Finset.prod_insert ha, add_mul, one_mul, mul_assoc]
    have hc : ∀ m : ℕ,
        (∏ b ∈ insert a s, (1 + Polynomial.C (u b) * Polynomial.X)).coeff (m + 1) =
          (∏ b ∈ s, (1 + Polynomial.C (u b) * Polynomial.X)).coeff (m + 1) +
            u a * (∏ b ∈ s, (1 + Polynomial.C (u b) * Polynomial.X)).coeff m := fun m ↦ by
      rw [hQ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hQ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
        mul_zero, add_zero, h0]
    · rw [hc 0, h1, h0, Finset.sum_insert ha]; ring
    · have h2' := congrArg (2 * ·) (hc 1)
      rw [mul_add, h2, h1] at h2'; simp only [Finset.sum_insert ha]; linear_combination h2'
    · have h3' := congrArg (6 * ·) (hc 2)
      have h6 : 6 * (u a * (∏ b ∈ s, (1 + Polynomial.C (u b) * Polynomial.X)).coeff 2) =
          3 * u a * (2 * (∏ b ∈ s, (1 + Polynomial.C (u b) * Polynomial.X)).coeff 2) := by ring
      rw [mul_add, h3, h6, h2] at h3'; simp only [Finset.sum_insert ha]; linear_combination h3'

private lemma pow_eq_choose_one_two_three_four (k : ℕ) :
    (k : ℝ) = (Nat.choose k 1 : ℝ) ∧
      (k : ℝ) ^ 2 = 2 * (Nat.choose k 2 : ℝ) + (Nat.choose k 1 : ℝ) ∧
      (k : ℝ) ^ 3 = 6 * (Nat.choose k 3 : ℝ) + 6 * (Nat.choose k 2 : ℝ) +
        (Nat.choose k 1 : ℝ) ∧
      (k : ℝ) ^ 4 = 24 * (Nat.choose k 4 : ℝ) + 36 * (Nat.choose k 3 : ℝ) +
        14 * (Nat.choose k 2 : ℝ) + (Nat.choose k 1 : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3, h4⟩
    have hc : ∀ m : ℕ, (Nat.choose (k + 1) (m + 1) : ℝ) =
        (Nat.choose k (m + 1) : ℝ) + (Nat.choose k m : ℝ) := fun m ↦ by
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    have hc0 : (Nat.choose (k + 1) 1 : ℝ) = (Nat.choose k 1 : ℝ) + 1 := by
      simp [Nat.choose_one_right]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hc0, ← h1]; push_cast; ring
    · rw [hc 1, hc0]; push_cast; linear_combination h2 + 2 * h1
    · rw [hc 2, hc 1, hc0]; push_cast; linear_combination h3 + 3 * h2 + 3 * h1
    · rw [hc 3, hc 2, hc 1, hc0]; push_cast; linear_combination h4 + 4 * h3 + 6 * h2 + 4 * h1

private lemma prod_one_add_roots_eq_real {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    (∏ a : Fin (K - 1), (1 + rf.roots a)) =
      (enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) : ℂ) := by
  rw [← Complex.ofReal_mul]
  exact Complex.ext (enhancementFactor_mul_sqrt_diffusionCoeff hρ rf).symm
    (rootFactorization_im_eq_zero hρ rf).2.1

private lemma sum_re_eq_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ∑ i ∈ s, (f i).re = (∑ i ∈ s, f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

private lemma ofReal_sum_re_eq {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (him : (∑ i ∈ s, f i).im = 0) :
    ((∑ i ∈ s, (f i).re : ℝ) : ℂ) = ∑ i ∈ s, f i :=
  Complex.ext (sum_re_eq_re_sum s f) him.symm

private lemma sum_map_roots {K : ℕ} (r : Fin (K - 1) → ℂ) (g : ℂ → ℂ) :
    ∑ a : Fin (K - 1), g (r a) = ((Finset.univ.val.map r).map g).sum := by
  rw [Finset.sum_eq_multiset_sum, Multiset.map_map]; rfl

private lemma charPoly_diluteStepDist (K : ℕ) (ρ : ℤ → ℝ) (p₀ : ℝ) :
    charPoly K (diluteStepDist p₀ ρ) = Polynomial.C (1 - p₀) * charPoly K ρ := by
  have hsum : ∀ (s : Finset ℕ) (f : ℤ → ℝ) (m : ℕ),
      (∑ j ∈ s, Polynomial.C (f ((j : ℤ) - K)) * Polynomial.X ^ j).coeff m =
        if m ∈ s then f ((m : ℤ) - K) else 0 := fun s f m ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases hma : m = a <;> simp [hma, ha]
  ext m
  rw [charPoly_def, charPoly_def, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
    Polynomial.coeff_sub, Polynomial.coeff_X_pow, hsum, hsum]
  simp only [Finset.mem_range]
  by_cases hmK : m = K
  · subst hmK; simp [show m < 2 * m + 1 by omega, diluteStepDist_zero]; ring
  · have hne : ((m : ℤ) - K) ≠ 0 := by omega
    by_cases hlt : m < 2 * K + 1 <;> simp [hmK, hlt, diluteStepDist_of_ne_zero p₀ ρ hne]

private def RootFactorization.dilute {K : ℕ} {ρ : ℤ → ℝ} (hK : 1 ≤ K)
    (rf : RootFactorization K ρ) (p₀ : ℝ) : RootFactorization K (diluteStepDist p₀ ρ) where
  roots := rf.roots
  norm_pos := rf.norm_pos
  norm_lt_one := rf.norm_lt_one
  poly_eq := by
    rw [charPoly_diluteStepDist, Polynomial.map_mul, Polynomial.map_C, rf.poly_eq,
      diluteStepDist_of_ne_zero p₀ ρ (by omega),
      ← mul_assoc (Polynomial.C ((algebraMap ℝ ℂ) (1 - p₀))),
      ← mul_assoc (Polynomial.C ((algebraMap ℝ ℂ) (1 - p₀))),
      ← Polynomial.C_mul, Complex.coe_algebraMap, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      show (1 - p₀) * -ρ K = -((1 - p₀) * ρ K) by ring, Complex.ofReal_neg]

/-! ### Contour Representation and Factorial Cumulant Series -/

/-- Pollaczek--Spitzer contour integral representation of `f̂(z)` on the open unit disk
`‖z‖ < 1`. -/
theorem firstPosGenFun_eq_contour {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {z : ℂ} (hz : ‖z‖ < 1) :
    firstPosGenFun hρ z =
      1 - Complex.exp (-z * (1 / (2 * Real.pi)) *
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((z - Real.cos α) / (1 - 2 * z * Real.cos α + z ^ 2)) *
            (Real.log (1 - stepFourier K ρ α) : ℂ)) := by
  rw [firstPosGenFun_eq_survivalGenFun hρ hz, survivalGenFun_eq_contour hρ hz]
  have hE : (enhancementFactor hρ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith [one_le_enhancementFactor hρ])))
  set J : ℂ := z * (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
    ((z - Real.cos α) / (1 - 2 * z * Real.cos α + z ^ 2)) *
      (Real.log (1 - stepFourier K ρ α) : ℂ)
  rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hE, one_mul, ← Complex.exp_neg,
    show -z * (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
      ((z - Real.cos α) / (1 - 2 * z * Real.cos α + z ^ 2)) *
        (Real.log (1 - stepFourier K ρ α) : ℂ) = -J by dsimp [J]; ring]

/-- First factorial cumulant identity `c_1 = ℓ - 1`. -/
theorem factorialCumulant_one {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ) :
    factorialCumulant rf 1 = extrapolationLength rf - 1 := by
  rw [factorialCumulant_of_pos rf one_pos, extrapolationLength_def]; simp

/-- Reality of the power sums `∑_a (z_a / (1 + z_a))^m` for all `m : ℕ`. -/
theorem sum_root_div_one_add_pow_im_eq_zero {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (m : ℕ) :
    (∑ a : Fin (K - 1), (rf.roots a / (1 + rf.roots a)) ^ m).im = 0 := by
  have hsym := rootFactorization_conj_symm hρ rf
  rw [← Complex.conj_eq_iff_im, starRingEnd_apply, star_sum]
  simp_rw [star_pow, star_div₀, star_add, star_one]
  rw [sum_map_roots (fun a ↦ star (rf.roots a)) (fun r : ℂ ↦ (r / (1 + r)) ^ m),
    sum_map_roots rf.roots (fun r : ℂ ↦ (r / (1 + r)) ^ m)]
  have hmap : Finset.univ.val.map (fun a ↦ star (rf.roots a)) =
      (Finset.univ.val.map rf.roots).map star := by rw [Multiset.map_map]; rfl
  rw [hmap, hsym]

/-- Exponential factorial cumulant expansion of `f̂(z)` around `z = 1` within the common disk
of convergence. -/
theorem firstPosGenFun_eq_exp_factorialCumulant {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) {z : ℂ}
    (hz : ∀ a : Fin (K - 1), ‖(z - 1) * (rf.roots a / (1 + rf.roots a))‖ < 1) :
    firstPosGenFun hρ z =
      1 - (1 - z) * (enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) : ℂ) *
        Complex.exp (∑' m : ℕ,
          (factorialCumulant rf (m + 1) / ((m + 1).factorial : ℝ) : ℂ) *
            (z - 1) ^ (m + 1)) := by
  let u : Fin (K - 1) → ℂ := fun a ↦ rf.roots a / (1 + rf.roots a)
  have hlog : ∀ a : Fin (K - 1),
      HasSum (fun m : ℕ ↦ ((-1 : ℂ) ^ m / ((m + 1 : ℕ) : ℂ)) * u a ^ (m + 1) * (z - 1) ^ (m + 1))
        (Complex.log (1 + (z - 1) * u a)) := fun a ↦ by
    have hneg := Complex.hasSum_taylorSeries_neg_log (z := -((z - 1) * u a))
      (by simpa [u] using hz a)
    have hshift := (hasSum_nat_add_iff' 1).mpr hneg
    simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, div_zero, sub_zero,
      sub_neg_eq_add] at hshift
    have hpos := hshift.neg; rw [neg_neg] at hpos
    refine hpos.congr_fun fun m ↦ ?_
    rw [neg_eq_neg_one_mul ((z - 1) * u a), mul_pow, mul_pow, pow_succ]; push_cast; ring
  have hsum_all := hasSum_sum (fun a (_ : a ∈ Finset.univ) ↦ hlog a)
  have htsum_eq : (∑' m : ℕ,
      (factorialCumulant rf (m + 1) / ((m + 1).factorial : ℝ) : ℂ) * (z - 1) ^ (m + 1)) =
      ∑ a : Fin (K - 1), Complex.log (1 + (z - 1) * u a) := by
    rw [← hsum_all.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    have hre := ofReal_sum_re_eq Finset.univ (fun a ↦ u a ^ (m + 1))
      (sum_root_div_one_add_pow_im_eq_zero hρ rf (m + 1))
    have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [factorialCumulant_of_pos rf (Nat.add_pos_right m one_pos), Nat.add_sub_cancel,
      Nat.factorial_succ, Complex.ofReal_mul, Complex.ofReal_mul, hre]
    push_cast
    rw [show ((-1 : ℂ) ^ m * (m.factorial : ℂ) * ∑ a : Fin (K - 1), u a ^ (m + 1)) /
          (((m : ℂ) + 1) * (m.factorial : ℂ)) * (z - 1) ^ (m + 1) =
          ∑ a : Fin (K - 1), (((-1 : ℂ) ^ m * (m.factorial : ℂ) /
            (((m : ℂ) + 1) * (m.factorial : ℂ))) * u a ^ (m + 1) * (z - 1) ^ (m + 1)) by
        simp_rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; field_simp [hm_ne]
  have hexp_prod : Complex.exp (∑' m : ℕ,
      (factorialCumulant rf (m + 1) / ((m + 1).factorial : ℝ) : ℂ) * (z - 1) ^ (m + 1)) =
      ∏ a : Fin (K - 1), (1 + (z - 1) * u a) := by
    rw [htsum_eq, Complex.exp_sum]
    refine Finset.prod_congr rfl fun a _ ↦ Complex.exp_log fun h0 ↦ ?_
    have hn := congrArg norm (eq_neg_of_add_eq_zero_right h0)
    rw [norm_neg, norm_one] at hn; linarith [hz a]
  rw [firstPosGenFun_eq_prod hρ rf z, hexp_prod, ← prod_one_add_roots_eq_real hρ rf,
    mul_assoc (1 - z), ← Finset.prod_mul_distrib]
  congr 2; refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hza := rf.one_add_ne_zero a; dsimp [u]; field_simp [hza]; ring

/-! ### Moments and Reduced Variance -/

private lemma binom_moments_eq {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    let M : ℝ := enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ)
    (∑ k ∈ Finset.Icc 1 K, (Nat.choose k 1 : ℝ) * firstPosProb hρ k) = M ∧
      (∑ k ∈ Finset.Icc 1 K, (Nat.choose k 2 : ℝ) * firstPosProb hρ k) =
        M * factorialCumulant rf 1 ∧
      2 * (∑ k ∈ Finset.Icc 1 K, (Nat.choose k 3 : ℝ) * firstPosProb hρ k) =
        M * (factorialCumulant rf 1 ^ 2 + factorialCumulant rf 2) ∧
      6 * (∑ k ∈ Finset.Icc 1 K, (Nat.choose k 4 : ℝ) * firstPosProb hρ k) =
        M * (factorialCumulant rf 1 ^ 3 +
          3 * factorialCumulant rf 1 * factorialCumulant rf 2 + factorialCumulant rf 3) := by
  let u : Fin (K - 1) → ℂ := fun a ↦ rf.roots a / (1 + rf.roots a)
  let Q : Polynomial ℂ := ∏ a : Fin (K - 1), (1 + Polynomial.C (u a) * Polynomial.X)
  let M : ℝ := enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ)
  let LHS : Polynomial ℂ :=
    ∑ k ∈ Finset.Icc 1 K, Polynomial.C (firstPosProb hρ k : ℂ) * (1 + Polynomial.X) ^ k
  let RHS : Polynomial ℂ := 1 + Polynomial.X * (Polynomial.C (M : ℂ) * Q)
  have heval_eq : ∀ w : ℂ, LHS.eval w = RHS.eval w := fun w ↦ by
    have hLHS : LHS.eval w = firstPosGenFun hρ (1 + w) := by
      dsimp [LHS]
      rw [← Polynomial.coe_evalRingHom w, map_sum, firstPosGenFun_eq_sum_Icc hρ (1 + w)]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [Polynomial.coe_evalRingHom]
    have hRHS : RHS.eval w = firstPosGenFun hρ (1 + w) := by
      rw [firstPosGenFun_eq_prod hρ rf (1 + w)]; dsimp [RHS, M, Q]
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_prod]
      rw [Complex.ofReal_mul, ← prod_one_add_roots_eq_real hρ rf,
        show (1 : ℂ) - (1 + w) = -w by ring, neg_mul, sub_neg_eq_add]
      congr 2; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      have hza := rf.one_add_ne_zero a; dsimp [u]; field_simp [hza]; ring
    exact hLHS.trans hRHS.symm
  have hpoly : LHS = RHS :=
    Polynomial.eq_of_infinite_eval_eq LHS RHS (Set.infinite_univ.mono fun w _ ↦ heval_eq w)
  have hB : ∀ m : ℕ,
      ((∑ k ∈ Finset.Icc 1 K, (Nat.choose k (m + 1) : ℝ) * firstPosProb hρ k : ℝ) : ℂ) =
        (M : ℂ) * Q.coeff m := fun m ↦ by
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (m + 1)) hpoly
    have hL : LHS.coeff (m + 1) =
        ((∑ k ∈ Finset.Icc 1 K, (Nat.choose k (m + 1) : ℝ) * firstPosProb hρ k : ℝ) : ℂ) := by
      dsimp [LHS]; rw [poly_coeff_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coeff_C_mul, coeff_one_add_X_pow, Complex.ofReal_mul]; push_cast; ring
    have hR : RHS.coeff (m + 1) = (M : ℂ) * Q.coeff m := by
      rw [show RHS = 1 + Polynomial.X * (Polynomial.C (M : ℂ) * Q) from rfl,
        Polynomial.coeff_add, Polynomial.coeff_one]
      simp [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    rw [hL, hR] at hc; exact hc
  obtain ⟨hQ0, hQ1, hQ2, hQ3⟩ := newton_identities Finset.univ u
  have hp : ∀ m : ℕ, 0 < m →
      (∑ a : Fin (K - 1), u a ^ m) =
        (((-1 : ℝ) ^ (m - 1) * factorialCumulant rf m / ((m - 1).factorial : ℝ) : ℝ) : ℂ) := by
    intro m hm
    have hre := ofReal_sum_re_eq Finset.univ (fun a ↦ u a ^ m)
      (sum_root_div_one_add_pow_im_eq_zero hρ rf m)
    rw [← hre, factorialCumulant_of_pos rf hm]
    have hm_ne : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsign : ((-1 : ℝ) ^ (m - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    congr 1; field_simp [hm_ne]; rw [hsign, one_mul]
  have hp1 : (∑ a : Fin (K - 1), u a) = (factorialCumulant rf 1 : ℂ) := by simpa using hp 1 one_pos
  have hp2 : (∑ a : Fin (K - 1), u a ^ 2) = -(factorialCumulant rf 2 : ℂ) := by
    simpa using hp 2 (by omega)
  have hp3 : (∑ a : Fin (K - 1), u a ^ 3) = (factorialCumulant rf 3 : ℂ) / 2 := by
    simpa [Nat.factorial_two] using hp 3 (by omega)
  refine ⟨Complex.ofReal_inj.mp ?_, Complex.ofReal_inj.mp ?_, Complex.ofReal_inj.mp ?_,
    Complex.ofReal_inj.mp ?_⟩
  · have h0 := hB 0; rw [hQ0, mul_one] at h0; exact h0
  · have h1 := hB 1; rw [hQ1, hp1] at h1
    exact h1.trans (Complex.ofReal_mul M (factorialCumulant rf 1)).symm
  · have h2 := congrArg (2 * ·) (hB 2)
    rw [← mul_assoc, mul_comm (2 : ℂ) (M : ℂ), mul_assoc, hQ2, hp1, hp2] at h2
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, h2]; dsimp only [M]; push_cast; ring
  · have h3 := congrArg (6 * ·) (hB 3)
    rw [← mul_assoc, mul_comm (6 : ℂ) (M : ℂ), mul_assoc, hQ3, hp1, hp2, hp3] at h3
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, h3]; dsimp only [M]; push_cast; ring

/-- First moment `⟨H⟩ = ℰ √D` of the first positive position. -/
theorem firstPosMoment_one {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    firstPosMoment hρ 1 = enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) := by
  rcases exists_rootFactorization hρ with ⟨rf⟩
  rw [firstPosMoment_def]
  simpa only [pow_one, Nat.choose_one_right] using (binom_moments_eq hρ rf).1

/-- Second moment `⟨H^2⟩ = ℰ √D (2 c_1 + 1)` of the first positive position. -/
theorem firstPosMoment_two {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    firstPosMoment hρ 2 =
      enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) * (2 * factorialCumulant rf 1 + 1) := by
  obtain ⟨hB1, hB2, _, _⟩ := binom_moments_eq hρ rf
  rw [firstPosMoment_def]
  simp_rw [(pow_eq_choose_one_two_three_four _).2.1, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hB1, hB2]; ring

/-- Second moment `⟨H^2⟩ = ℰ √D (2 ℓ - 1)` in terms of the extrapolation length `ℓ`. -/
theorem firstPosMoment_two_eq_extrap {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    firstPosMoment hρ 2 =
      enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) * (2 * extrapolationLength rf - 1) := by
  rw [firstPosMoment_two hρ rf, factorialCumulant_one]; ring

/-- Third moment `⟨H^3⟩ = ℰ √D (3 c_2 + 3 c_1 (c_1 + 2) + 1)` of `H`. -/
theorem firstPosMoment_three {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    firstPosMoment hρ 3 =
      enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) *
        (3 * factorialCumulant rf 2 + 3 * factorialCumulant rf 1 * (factorialCumulant rf 1 + 2) +
          1) := by
  obtain ⟨hB1, hB2, hB3, _⟩ := binom_moments_eq hρ rf
  rw [firstPosMoment_def]
  simp_rw [(pow_eq_choose_one_two_three_four _).2.2.1, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show (6 : ℝ) = 3 * 2 by norm_num, mul_assoc, hB1, hB2, hB3]; ring

/-- Fourth moment of the first positive position:
`⟨H^4⟩ = ℰ √D (4 c_3 + 6 (2 c_1 + 3) c_2 + 2 c_1 (2 c_1^2 + 9 c_1 + 7) + 1)`. -/
theorem firstPosMoment_four {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    firstPosMoment hρ 4 =
      enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) *
        (4 * factorialCumulant rf 3 +
          6 * (2 * factorialCumulant rf 1 + 3) * factorialCumulant rf 2 +
          2 * factorialCumulant rf 1 *
            (2 * factorialCumulant rf 1 ^ 2 + 9 * factorialCumulant rf 1 + 7) + 1) := by
  obtain ⟨hB1, hB2, hB3, hB4⟩ := binom_moments_eq hρ rf
  rw [firstPosMoment_def]
  simp_rw [(pow_eq_choose_one_two_three_four _).2.2.2, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show (24 : ℝ) = 4 * 6 by norm_num, show (36 : ℝ) = 18 * 2 by norm_num]
  simp_rw [mul_assoc]; rw [hB1, hB2, hB3, hB4]; ring

/-- Reduced variance formula `V = (2 ℓ - 1) / (ℰ √D) - 1`. -/
theorem reducedVariance_eq {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    reducedVariance hρ =
      (2 * extrapolationLength rf - 1) / (enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ)) -
        1 := by
  have hED_ne : enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) ≠ 0 :=
    ne_of_gt (mul_pos (by linarith [one_le_enhancementFactor hρ])
      (Real.sqrt_pos.mpr (diffusionCoeff_pos hρ)))
  rw [reducedVariance_def, firstPosMoment_one hρ, firstPosMoment_two_eq_extrap hρ rf]
  field_simp [hED_ne]

/-- Nonnegativity `0 ≤ V` of the reduced variance of `H`. -/
theorem reducedVariance_nonneg {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    0 ≤ reducedVariance hρ := by
  let M₁ := firstPosMoment hρ 1
  have hM₁_pos : 0 < M₁ := by
    dsimp [M₁]; rw [firstPosMoment_one hρ]
    exact mul_pos (by linarith [one_le_enhancementFactor hρ])
      (Real.sqrt_pos.mpr (diffusionCoeff_pos hρ))
  have hsq_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) - M₁) ^ 2 * firstPosProb hρ k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (firstPosProb_nonneg hρ k)
  have hexp : ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) - M₁) ^ 2 * firstPosProb hρ k =
      firstPosMoment hρ 2 - M₁ ^ 2 := by
    have hsplit : ∀ k : ℕ, ((k : ℝ) - M₁) ^ 2 * firstPosProb hρ k =
        (k : ℝ) ^ 2 * firstPosProb hρ k - 2 * M₁ * ((k : ℝ) ^ 1 * firstPosProb hρ k) +
          M₁ ^ 2 * firstPosProb hρ k := fun _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← firstPosMoment_def, sum_firstPosProb_eq_one hρ]; dsimp [M₁]; ring
  rw [hexp] at hsq_nn
  rw [reducedVariance_def, sub_nonneg, le_div_iff₀ (sq_pos_of_pos hM₁_pos), one_mul]
  change M₁ ^ 2 ≤ firstPosMoment hρ 2; linarith

/-- Extrapolation-length inequality `ℰ √D ≤ 2 ℓ - 1`. -/
theorem enhancementFactor_mul_sqrt_diffusionCoeff_le {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) ≤ 2 * extrapolationLength rf - 1 := by
  have hV := reducedVariance_nonneg hρ; rw [reducedVariance_eq hρ rf, sub_nonneg] at hV
  have hpos : 0 < enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) :=
    mul_pos (by linarith [one_le_enhancementFactor hρ]) (Real.sqrt_pos.mpr (diffusionCoeff_pos hρ))
  simpa only [one_mul] using (le_div_iff₀ hpos).mp hV

/-! ### Root-Multiset Uniqueness and Lazy Dilution Invariance -/

private lemma roots_neg_multiset_eq {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    (Finset.univ.val.map rf.roots).map Neg.neg =
      ((charPoly K ρ).map (algebraMap ℝ ℂ)).roots.filter (fun w ↦ ‖w‖ < 1) := by
  set P : Polynomial ℂ := (charPoly K ρ).map (algebraMap ℝ ℂ)
  have hc : Polynomial.C (-ρ K : ℂ) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hρ.pos_range.ne'))
  have h1ne : (Polynomial.X - 1 : Polynomial ℂ) ≠ 0 := by
    rw [← Polynomial.C_1]; exact Polynomial.X_sub_C_ne_zero 1
  have hlin : ∀ c : ℂ, Polynomial.X + Polynomial.C c ≠ 0 := fun c ↦ by
    simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-c)
  have hprod_ne : (∏ a : Fin (K - 1),
      ((Polynomial.X + Polynomial.C (rf.roots a)) *
        (Polynomial.X + Polynomial.C (rf.roots a)⁻¹))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ mul_ne_zero (hlin _) (hlin _)
  have hq : P.roots = _ := congrArg Polynomial.roots rf.poly_eq
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hc (pow_ne_zero 2 h1ne)) hprod_ne),
    Polynomial.roots_mul (mul_ne_zero hc (pow_ne_zero 2 h1ne)), Polynomial.roots_C, zero_add,
    Polynomial.roots_pow, ← Polynomial.C_1, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
    Finset.prod_eq_multiset_prod, Polynomial.roots_multiset_prod] at hq
  · have hterm : ∀ a : Fin (K - 1),
        ((Polynomial.X + Polynomial.C (rf.roots a)) *
          (Polynomial.X + Polynomial.C (rf.roots a)⁻¹)).roots =
          {-rf.roots a, -(rf.roots a)⁻¹} := fun a ↦ by
      rw [show Polynomial.X + Polynomial.C (rf.roots a) =
            Polynomial.X - Polynomial.C (-rf.roots a) by simp [sub_neg_eq_add],
        show Polynomial.X + Polynomial.C (rf.roots a)⁻¹ =
            Polynomial.X - Polynomial.C (-(rf.roots a)⁻¹) by simp [sub_neg_eq_add],
        Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
          (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      rfl
    have hmap : ((Finset.univ.val.map fun a ↦ (Polynomial.X + Polynomial.C (rf.roots a)) *
          (Polynomial.X + Polynomial.C (rf.roots a)⁻¹)).bind Polynomial.roots) =
        (Finset.univ.val.map fun a ↦ -rf.roots a) +
          (Finset.univ.val.map fun a ↦ -(rf.roots a)⁻¹) := by
      ext w; rw [Multiset.count_bind, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
      simp_rw [Function.comp_def, hterm]
      simp [Multiset.count_cons, Multiset.count_singleton, Finset.sum_add_distrib, eq_comm]; omega
    have hf1 : ({1, 1} : Multiset ℂ).filter (fun w ↦ ‖w‖ < 1) = 0 := by
      rw [Multiset.filter_eq_nil]; intro w hw
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hw
      subst hw; simp
    have hf2 : (Finset.univ.val.map fun a ↦ -rf.roots a).filter (fun w ↦ ‖w‖ < 1) =
        Finset.univ.val.map fun a ↦ -rf.roots a := by
      rw [Multiset.filter_eq_self]; rintro w hw
      rcases Multiset.mem_map.mp hw with ⟨a, _, rfl⟩; rw [norm_neg]; exact rf.norm_lt_one a
    have hf3 : (Finset.univ.val.map fun a ↦ -(rf.roots a)⁻¹).filter (fun w ↦ ‖w‖ < 1) = 0 := by
      rw [Multiset.filter_eq_nil]; rintro w hw
      rcases Multiset.mem_map.mp hw with ⟨a, _, rfl⟩
      rw [norm_neg, norm_inv]; linarith [(one_lt_inv₀ (rf.norm_pos a)).mpr (rf.norm_lt_one a)]
    have hP_roots : P.roots = {1, 1} + (Finset.univ.val.map fun a ↦ -rf.roots a) +
        (Finset.univ.val.map fun a ↦ -(rf.roots a)⁻¹) := by rw [hq, hmap]; rfl
    rw [hP_roots, Multiset.filter_add, Multiset.filter_add, hf1, hf2, hf3, zero_add, add_zero,
      Multiset.map_map]; rfl
  · intro hp; rcases Multiset.mem_map.mp hp with ⟨a, _, ha⟩
    exact mul_ne_zero (hlin _) (hlin _) ha

/-- Uniqueness of the root parameter multiset across arbitrary `RootFactorization K ρ`. -/
theorem rootFactorization_roots_unique {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf₁ rf₂ : RootFactorization K ρ) :
    Finset.univ.val.map rf₁.roots = Finset.univ.val.map rf₂.roots := by
  have hneg := (roots_neg_multiset_eq hρ rf₁).trans (roots_neg_multiset_eq hρ rf₂).symm
  simpa [Multiset.map_map, Function.comp_def] using congrArg (Multiset.map Neg.neg) hneg

private lemma extrapolationLength_eq_of_roots_multiset {K : ℕ} {ρ₁ ρ₂ : ℤ → ℝ}
    (rf₁ : RootFactorization K ρ₁) (rf₂ : RootFactorization K ρ₂)
    (hm : Finset.univ.val.map rf₁.roots = Finset.univ.val.map rf₂.roots) :
    extrapolationLength rf₁ = extrapolationLength rf₂ := by
  rw [extrapolationLength_def, extrapolationLength_def]; congr 1
  have hre : ∀ {ρ : ℤ → ℝ} (rf : RootFactorization K ρ),
      (∑ a : Fin (K - 1), (rf.roots a / (1 + rf.roots a)).re) =
        (((Finset.univ.val.map rf.roots).map fun r : ℂ ↦ r / (1 + r)).sum).re := fun rf ↦ by
    rw [sum_re_eq_re_sum, sum_map_roots rf.roots (fun r : ℂ ↦ r / (1 + r))]
  rw [hre rf₁, hre rf₂, hm]

private lemma elemSymmZero_eq_of_roots_multiset {K : ℕ} {ρ₁ ρ₂ : ℤ → ℝ}
    (hρ₁ : IsSymmFiniteRangeStepDist K ρ₁) (hρ₂ : IsSymmFiniteRangeStepDist K ρ₂)
    (rf₁ : RootFactorization K ρ₁) (rf₂ : RootFactorization K ρ₂)
    (hm : Finset.univ.val.map rf₁.roots = Finset.univ.val.map rf₂.roots) (k : ℕ) :
    elemSymmZero rf₁ k = elemSymmZero rf₂ k := by
  have hK := hρ₁.one_le_range
  by_cases hk : k < K
  · let P : ∀ {ρ : ℤ → ℝ}, RootFactorization K ρ → Polynomial ℂ := fun rf ↦
      ∑ j ∈ Finset.range K, Polynomial.C (elemSymmZero rf j : ℂ) * Polynomial.X ^ j
    have heval : ∀ z : ℂ, (P rf₁).eval z = (P rf₂).eval z := fun z ↦ by
      have hsum : ∀ {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ),
          (P rf).eval z = ∏ a : Fin (K - 1), (1 + z * rf.roots a) := fun hρ rf ↦ by
        rw [← Polynomial.coe_evalRingHom z, map_sum,
          prod_one_add_mul_root_eq_sum_elemSymmZero hρ rf]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Polynomial.coe_evalRingHom]
      rw [hsum hρ₁ rf₁, hsum hρ₂ rf₂]; simp_rw [Finset.prod_eq_multiset_prod]
      have hmap : ∀ (r : Fin (K - 1) → ℂ), (Finset.univ.val.map fun a ↦ 1 + z * r a) =
          (Finset.univ.val.map r).map fun w : ℂ ↦ 1 + z * w := fun r ↦ by
        rw [Multiset.map_map]; rfl
      rw [hmap rf₁.roots, hmap rf₂.roots, hm]
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff k)
      (Polynomial.eq_of_infinite_eval_eq (P rf₁) (P rf₂) (Set.infinite_univ.mono fun z _ ↦ heval z))
    have hcoeff : ∀ {ρ : ℤ → ℝ} (rf : RootFactorization K ρ),
        (P rf).coeff k = (elemSymmZero rf k : ℂ) := fun rf ↦ by
      rw [poly_coeff_sum, Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj.symm]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr hk))
    rw [hcoeff rf₁, hcoeff rf₂] at hc; exact Complex.ofReal_inj.mp hc
  · push Not at hk; rw [elemSymmZero_of_range_le rf₁ hK hk, elemSymmZero_of_range_le rf₂ hK hk]

private lemma factorialCumulant_eq_of_roots_multiset {K : ℕ} {ρ₁ ρ₂ : ℤ → ℝ}
    (rf₁ : RootFactorization K ρ₁) (rf₂ : RootFactorization K ρ₂)
    (hm : Finset.univ.val.map rf₁.roots = Finset.univ.val.map rf₂.roots) (m : ℕ) :
    factorialCumulant rf₁ m = factorialCumulant rf₂ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp
  · rw [factorialCumulant_of_pos rf₁ hpos, factorialCumulant_of_pos rf₂ hpos]; congr 1
    have hre : ∀ {ρ : ℤ → ℝ} (rf : RootFactorization K ρ),
        (∑ a : Fin (K - 1), ((rf.roots a / (1 + rf.roots a)) ^ m).re) =
          (((Finset.univ.val.map rf.roots).map fun r : ℂ ↦ (r / (1 + r)) ^ m).sum).re :=
      fun rf ↦ by rw [sum_re_eq_re_sum, sum_map_roots rf.roots (fun r : ℂ ↦ (r / (1 + r)) ^ m)]
    rw [hre rf₁, hre rf₂, hm]

private lemma wienerHopfDenomCoeff_eq_of_roots_multiset {K : ℕ} {ρ₁ ρ₂ : ℤ → ℝ}
    (hρ₁ : IsSymmFiniteRangeStepDist K ρ₁) (hρ₂ : IsSymmFiniteRangeStepDist K ρ₂)
    (rf₁ : RootFactorization K ρ₁) (rf₂ : RootFactorization K ρ₂)
    (hm : Finset.univ.val.map rf₁.roots = Finset.univ.val.map rf₂.roots) (m : ℕ) :
    wienerHopfDenomCoeff rf₁ m = wienerHopfDenomCoeff rf₂ m := by
  simp only [wienerHopfDenomCoeff_def, elemSymmZero_eq_of_roots_multiset hρ₁ hρ₂ rf₁ rf₂ hm]

private lemma homWienerHopfSeq_eq_of_roots_multiset {K : ℕ} {ρ₁ ρ₂ : ℤ → ℝ}
    (hρ₁ : IsSymmFiniteRangeStepDist K ρ₁) (hρ₂ : IsSymmFiniteRangeStepDist K ρ₂)
    (rf₁ : RootFactorization K ρ₁) (rf₂ : RootFactorization K ρ₂)
    (hm : Finset.univ.val.map rf₁.roots = Finset.univ.val.map rf₂.roots) (k : ℕ) :
    homWienerHopfSeq rf₁ k = homWienerHopfSeq rf₂ k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [homWienerHopfSeq_succ, homWienerHopfSeq_succ]; congr 1
      refine Finset.sum_congr rfl fun m hmem ↦ ?_
      rw [Finset.mem_range] at hmem
      rw [wienerHopfDenomCoeff_eq_of_roots_multiset hρ₁ hρ₂ rf₁ rf₂ hm (m + 1),
        ih (k - m) (by omega)]

/-- Independence of `elemSymmZero rf k` from the choice of `RootFactorization K ρ`. -/
theorem elemSymmZero_eq_of_rootFactorization {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf₁ rf₂ : RootFactorization K ρ) (k : ℕ) :
    elemSymmZero rf₁ k = elemSymmZero rf₂ k :=
  elemSymmZero_eq_of_roots_multiset hρ hρ rf₁ rf₂ (rootFactorization_roots_unique hρ rf₁ rf₂) k

/-- Independence of `factorialCumulant rf m` from the choice of `RootFactorization K ρ`. -/
theorem factorialCumulant_eq_of_rootFactorization {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf₁ rf₂ : RootFactorization K ρ) (m : ℕ) :
    factorialCumulant rf₁ m = factorialCumulant rf₂ m :=
  factorialCumulant_eq_of_roots_multiset rf₁ rf₂ (rootFactorization_roots_unique hρ rf₁ rf₂) m

/-- Independence of `wienerHopfDenomCoeff rf m` from the choice of `RootFactorization K ρ`. -/
theorem wienerHopfDenomCoeff_eq_of_rootFactorization {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf₁ rf₂ : RootFactorization K ρ) (m : ℕ) :
    wienerHopfDenomCoeff rf₁ m = wienerHopfDenomCoeff rf₂ m :=
  wienerHopfDenomCoeff_eq_of_roots_multiset hρ hρ rf₁ rf₂
    (rootFactorization_roots_unique hρ rf₁ rf₂) m

/-- Independence of `homWienerHopfSeq rf k` from the choice of `RootFactorization K ρ`. -/
theorem homWienerHopfSeq_eq_of_rootFactorization {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf₁ rf₂ : RootFactorization K ρ) (k : ℕ) :
    homWienerHopfSeq rf₁ k = homWienerHopfSeq rf₂ k :=
  homWienerHopfSeq_eq_of_roots_multiset hρ hρ rf₁ rf₂
    (rootFactorization_roots_unique hρ rf₁ rf₂) k

/-- Lazy-dilution invariance of `extrapolationLength` (`0 ≤ p₀ < 1`). -/
theorem extrapolationLength_diluteStepDist {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {p₀ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ < 1)
    (rf : RootFactorization K ρ) (rf' : RootFactorization K (diluteStepDist p₀ ρ)) :
    extrapolationLength rf' = extrapolationLength rf :=
  extrapolationLength_eq_of_roots_multiset rf' rf
    (rootFactorization_roots_unique (diluteStepDist_isSymmFiniteRangeStepDist hρ hp₀0 hp₀1)
      rf' (rf.dilute hρ.one_le_range p₀))

/-- Lazy-dilution invariance of `elemSymmZero` (`0 ≤ p₀ < 1`). -/
theorem elemSymmZero_diluteStepDist {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {p₀ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ < 1)
    (rf : RootFactorization K ρ) (rf' : RootFactorization K (diluteStepDist p₀ ρ)) (k : ℕ) :
    elemSymmZero rf' k = elemSymmZero rf k :=
  have hρ' := diluteStepDist_isSymmFiniteRangeStepDist hρ hp₀0 hp₀1
  elemSymmZero_eq_of_roots_multiset hρ' hρ rf' rf
    (rootFactorization_roots_unique hρ' rf' (rf.dilute hρ.one_le_range p₀)) k

/-- Lazy-dilution invariance of `factorialCumulant` (`0 ≤ p₀ < 1`). -/
theorem factorialCumulant_diluteStepDist {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {p₀ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ < 1)
    (rf : RootFactorization K ρ) (rf' : RootFactorization K (diluteStepDist p₀ ρ)) (m : ℕ) :
    factorialCumulant rf' m = factorialCumulant rf m :=
  factorialCumulant_eq_of_roots_multiset rf' rf
    (rootFactorization_roots_unique (diluteStepDist_isSymmFiniteRangeStepDist hρ hp₀0 hp₀1)
      rf' (rf.dilute hρ.one_le_range p₀)) m

/-- Lazy-dilution invariance of `wienerHopfDenomCoeff` (`0 ≤ p₀ < 1`). -/
theorem wienerHopfDenomCoeff_diluteStepDist {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {p₀ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ < 1)
    (rf : RootFactorization K ρ) (rf' : RootFactorization K (diluteStepDist p₀ ρ)) (m : ℕ) :
    wienerHopfDenomCoeff rf' m = wienerHopfDenomCoeff rf m :=
  have hρ' := diluteStepDist_isSymmFiniteRangeStepDist hρ hp₀0 hp₀1
  wienerHopfDenomCoeff_eq_of_roots_multiset hρ' hρ rf' rf
    (rootFactorization_roots_unique hρ' rf' (rf.dilute hρ.one_le_range p₀)) m

/-- Lazy-dilution invariance of `homWienerHopfSeq` (`0 ≤ p₀ < 1`). -/
theorem homWienerHopfSeq_diluteStepDist {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {p₀ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ < 1)
    (rf : RootFactorization K ρ) (rf' : RootFactorization K (diluteStepDist p₀ ρ)) (k : ℕ) :
    homWienerHopfSeq rf' k = homWienerHopfSeq rf k :=
  have hρ' := diluteStepDist_isSymmFiniteRangeStepDist hρ hp₀0 hp₀1
  homWienerHopfSeq_eq_of_roots_multiset hρ' hρ rf' rf
    (rootFactorization_roots_unique hρ' rf' (rf.dilute hρ.one_le_range p₀)) k

/-- Lazy-dilution invariance of `firstPosProb` (`0 ≤ p₀ < 1`). -/
theorem firstPosProb_diluteStepDist {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {p₀ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ < 1) (k : ℕ) :
    let hρ' := diluteStepDist_isSymmFiniteRangeStepDist hρ hp₀0 hp₀1
    firstPosProb hρ' k = firstPosProb hρ k := by
  dsimp only; set hρ' := diluteStepDist_isSymmFiniteRangeStepDist hρ hp₀0 hp₀1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rcases exists_rootFactorization hρ with ⟨rf⟩
    rw [firstPosProb_eq_elemSymmZero_sub hρ' (rf.dilute hρ.one_le_range p₀) hk,
      firstPosProb_eq_elemSymmZero_sub hρ rf hk,
      elemSymmZero_diluteStepDist hρ hp₀0 hp₀1 rf (rf.dilute hρ.one_le_range p₀) (k - 1),
      elemSymmZero_diluteStepDist hρ hp₀0 hp₀1 rf (rf.dilute hρ.one_le_range p₀) k]

/-- Lazy-dilution invariance of `firstPosGenFun` (`0 ≤ p₀ < 1`). -/
theorem firstPosGenFun_diluteStepDist {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {p₀ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ < 1) (z : ℂ) :
    let hρ' := diluteStepDist_isSymmFiniteRangeStepDist hρ hp₀0 hp₀1
    firstPosGenFun hρ' z = firstPosGenFun hρ z := by
  dsimp only; set hρ' := diluteStepDist_isSymmFiniteRangeStepDist hρ hp₀0 hp₀1
  rw [firstPosGenFun_eq_sum_Icc hρ' z, firstPosGenFun_eq_sum_Icc hρ z]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [firstPosProb_diluteStepDist hρ hp₀0 hp₀1 k]

/-- Lazy-dilution invariance of `firstPosMoment` (`0 ≤ p₀ < 1`). -/
theorem firstPosMoment_diluteStepDist {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {p₀ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ < 1) (m : ℕ) :
    let hρ' := diluteStepDist_isSymmFiniteRangeStepDist hρ hp₀0 hp₀1
    firstPosMoment hρ' m = firstPosMoment hρ m := by
  dsimp only; set hρ' := diluteStepDist_isSymmFiniteRangeStepDist hρ hp₀0 hp₀1
  rw [firstPosMoment_def, firstPosMoment_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [firstPosProb_diluteStepDist hρ hp₀0 hp₀1 k]

/-- Lazy-dilution invariance of `reducedVariance` (`0 ≤ p₀ < 1`). -/
theorem reducedVariance_diluteStepDist {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {p₀ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ < 1) :
    let hρ' := diluteStepDist_isSymmFiniteRangeStepDist hρ hp₀0 hp₀1
    reducedVariance hρ' = reducedVariance hρ := by
  dsimp only; set hρ' := diluteStepDist_isSymmFiniteRangeStepDist hρ hp₀0 hp₀1
  rw [reducedVariance_def, reducedVariance_def,
    firstPosMoment_diluteStepDist hρ hp₀0 hp₀1 2,
    firstPosMoment_diluteStepDist hρ hp₀0 hp₀1 1]

/-- Lazy-dilution invariance of the normalized survival Green sum `g_k / ℰ^2` (`0 ≤ p₀ < 1`). -/
theorem survivalGreen_div_sq_diluteStepDist {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {p₀ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ < 1) (k : ℕ) :
    let hρ' := diluteStepDist_isSymmFiniteRangeStepDist hρ hp₀0 hp₀1
    survivalGreen hρ' k / enhancementFactor hρ' ^ 2 =
      survivalGreen hρ k / enhancementFactor hρ ^ 2 := by
  dsimp only; set hρ' := diluteStepDist_isSymmFiniteRangeStepDist hρ hp₀0 hp₀1
  have hE_ne : enhancementFactor hρ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ne_of_gt (by linarith [one_le_enhancementFactor hρ]))
  have hE'_ne : enhancementFactor hρ' ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ne_of_gt (by linarith [one_le_enhancementFactor hρ']))
  cases k with
  | zero => rw [survivalGreen_zero hρ', survivalGreen_zero hρ, div_self hE'_ne, div_self hE_ne]
  | succ k =>
    rcases exists_rootFactorization hρ with ⟨rf⟩
    rw [survivalGreen_succ hρ' (rf.dilute hρ.one_le_range p₀) (Nat.succ_pos k),
      survivalGreen_succ hρ rf (Nat.succ_pos k),
      mul_div_cancel_left₀ _ hE'_ne, mul_div_cancel_left₀ _ hE_ne,
      homWienerHopfSeq_diluteStepDist hρ hp₀0 hp₀1 rf (rf.dilute hρ.one_le_range p₀) k.succ,
      homWienerHopfSeq_diluteStepDist hρ hp₀0 hp₀1 rf (rf.dilute hρ.one_le_range p₀) (k.succ - 1)]

end

end Papers.arxiv_2510_17329
