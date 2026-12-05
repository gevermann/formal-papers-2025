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
public import Papers.arxiv_2510_17329.ExtrapIntegral
public import Papers.arxiv_2510_17329.UniformScaling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2510_17329.Enhancement
import Papers.arxiv_2510_17329.Factorization
import Papers.arxiv_2510_17329.FirstPositive
import Papers.arxiv_2510_17329.FirstPositiveMoments
import Papers.arxiv_2510_17329.UniformMomentsAsymp

/-!
# Discrete Uniform Walk Examples and Observable Asymptotics

Formalizes Section 4.1 (`K = 1, 2, 3`, eqs. `(4.6)`--`(4.15)`) and the observable wrappers for
Section 4.2 (`\ref{momasy}`, eq. `(4.28)`) of `paper.tex`
(`arXiv:2510.17329v1`).

## Main declarations

* `Papers.«arxiv-2510.17329».uniformStepDist_one_eq`,
  `Papers.«arxiv-2510.17329».diffusionCoeff_uniformStepDist_one`,
  `Papers.«arxiv-2510.17329».enhancementFactor_uniformStepDist_one`,
  `Papers.«arxiv-2510.17329».extrapolationLength_uniformStepDist_one`,
  `Papers.«arxiv-2510.17329».uniformExtrapLength_one`,
  `Papers.«arxiv-2510.17329».firstPosProb_uniformStepDist_one`,
  `Papers.«arxiv-2510.17329».firstPosMoment_uniformStepDist_one_one`,
  `Papers.«arxiv-2510.17329».firstPosMoment_uniformStepDist_one_two`,
  `Papers.«arxiv-2510.17329».reducedVariance_uniformStepDist_one`: exact values for `K = 1`.
* `Papers.«arxiv-2510.17329».uniformStepDist_two_eq`,
  `Papers.«arxiv-2510.17329».diffusionCoeff_uniformStepDist_two`,
  `Papers.«arxiv-2510.17329».uniformRecipPoly_two`,
  `Papers.«arxiv-2510.17329».uniformRootFactorizationTwo`,
  `Papers.«arxiv-2510.17329».enhancementFactor_uniformStepDist_two`,
  `Papers.«arxiv-2510.17329».uniformExtrapLength_two`,
  `Papers.«arxiv-2510.17329».extrapolationLength_uniformStepDist_two`,
  `Papers.«arxiv-2510.17329».firstPosProb_uniformStepDist_two_one`,
  `Papers.«arxiv-2510.17329».firstPosProb_uniformStepDist_two_two`,
  `Papers.«arxiv-2510.17329».firstPosMoment_uniformStepDist_two_one`,
  `Papers.«arxiv-2510.17329».firstPosMoment_uniformStepDist_two_two`,
  `Papers.«arxiv-2510.17329».reducedVariance_uniformStepDist_two`: exact values for `K = 2`.
* `Papers.«arxiv-2510.17329».diffusionCoeff_uniformStepDist_three`,
  `Papers.«arxiv-2510.17329».uniformRecipPoly_three`,
  `Papers.«arxiv-2510.17329».uniformRootThreeRe`,
  `Papers.«arxiv-2510.17329».uniformRootThreeIm`,
  `Papers.«arxiv-2510.17329».uniformRootFactorizationThree`,
  `Papers.«arxiv-2510.17329».enhancementFactor_uniformStepDist_three`,
  `Papers.«arxiv-2510.17329».uniformExtrapLength_three`,
  `Papers.«arxiv-2510.17329».extrapolationLength_uniformStepDist_three`,
  `Papers.«arxiv-2510.17329».firstPosProb_uniformStepDist_three_one`,
  `Papers.«arxiv-2510.17329».firstPosProb_uniformStepDist_three_two`,
  `Papers.«arxiv-2510.17329».firstPosProb_uniformStepDist_three_three`,
  `Papers.«arxiv-2510.17329».firstPosMoment_uniformStepDist_three_one`,
  `Papers.«arxiv-2510.17329».firstPosMoment_uniformStepDist_three_two`,
  `Papers.«arxiv-2510.17329».reducedVariance_uniformStepDist_three`: exact values for `K = 3`.
* `Papers.«arxiv-2510.17329».uniform_firstPosMoment_one_div_asymptotic`,
  `Papers.«arxiv-2510.17329».uniform_firstPosMoment_one_linear_asymptotic`,
  `Papers.«arxiv-2510.17329».uniform_firstPosMoment_two_div_asymptotic`,
  `Papers.«arxiv-2510.17329».uniform_firstPosMoment_two_linear_asymptotic`,
  `Papers.«arxiv-2510.17329».uniform_reducedVariance_actual_asymptotic`,
  `Papers.«arxiv-2510.17329».uniform_reducedVariance_actual_linear_asymptotic`: large-`K`
  moment and reduced variance asymptotics (`\ref{momasy}`).

## Source correspondence

* `paper.tex` (`arXiv:2510.17329v1`), Section `\ref{uniform}`,
  Subsections 4.1 (`(4.6)`--`(4.15)`) and 4.2 (`\ref{momasy}`).
-/

namespace Papers.arxiv_2510_17329

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

public section

/-! ### Section 4.1: Explicit Discrete Uniform Case `K = 1` -/

/-- Identification of the range-`1` discrete uniform walk with the lazy simple walk at
`p = 1 / 3`. -/
theorem uniformStepDist_one_eq : uniformStepDist 1 = simpleStepDist (1 / 3) := by
  ext k
  rw [uniformStepDist_def, simpleStepDist_def]
  simp only [Nat.cast_one, abs_le, abs_eq zero_le_one]
  split_ifs <;> try omega
  all_goals norm_num

/-- Diffusion coefficient `D = 1 / 3` for the range-`1` discrete uniform walk. -/
theorem diffusionCoeff_uniformStepDist_one : diffusionCoeff 1 (uniformStepDist 1) = 1 / 3 := by
  rw [diffusionCoeff_uniformStepDist]
  norm_num

/-- Enhancement factor `ℰ = √3` for the range-`1` discrete uniform walk. -/
theorem enhancementFactor_uniformStepDist_one :
    enhancementFactor (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 1)) =
      Real.sqrt 3 := by
  let hρ₁ := uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 1)
  rcases exists_rootFactorization hρ₁ with ⟨rf⟩
  rw [enhancementFactor_eq_rootEnhancement hρ₁ rf, rootEnhancement_def]
  have hprod : (∏ a : Fin (1 - 1), rf.roots a).re = 1 := by simp
  have hρ1 : uniformStepDist 1 ((1 : ℕ) : ℤ) = 1 / 3 := by rw [uniformStepDist_def]; norm_num
  rw [hprod, hρ1]
  norm_num

/-- Extrapolation length `ℓ = 1` for any root factorization of the range-`1` uniform walk. -/
theorem extrapolationLength_uniformStepDist_one (rf : RootFactorization 1 (uniformStepDist 1)) :
    extrapolationLength rf = 1 := by
  rw [extrapolationLength_def]
  simp

/-- Canonical extrapolation length `ℓ = 1` for the range-`1` discrete uniform walk. -/
theorem uniformExtrapLength_one : uniformExtrapLength 1 (by omega) = 1 := by
  rw [uniformExtrapLength_def]
  exact extrapolationLength_uniformStepDist_one _

/-- First positive position probability `f_1 = 1` for the range-`1` discrete uniform walk. -/
theorem firstPosProb_uniformStepDist_one :
    firstPosProb (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 1)) 1 = 1 := by
  simpa using
    sum_firstPosProb_eq_one (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 1))

/-- First moment `⟨H⟩ = 1` for the range-`1` discrete uniform walk. -/
theorem firstPosMoment_uniformStepDist_one_one :
    firstPosMoment (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 1)) 1 = 1 := by
  rw [firstPosMoment_def]
  simp [firstPosProb_uniformStepDist_one]

/-- Second moment `⟨H^2⟩ = 1` for the range-`1` discrete uniform walk. -/
theorem firstPosMoment_uniformStepDist_one_two :
    firstPosMoment (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 1)) 2 = 1 := by
  rw [firstPosMoment_def]
  simp [firstPosProb_uniformStepDist_one]

/-- Reduced variance `V = 0` for the range-`1` discrete uniform walk. -/
theorem reducedVariance_uniformStepDist_one :
    reducedVariance (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 1)) = 0 := by
  rw [reducedVariance_def, firstPosMoment_uniformStepDist_one_one,
    firstPosMoment_uniformStepDist_one_two]
  norm_num

/-! ### Section 4.1: Explicit Discrete Uniform Case `K = 2` -/

/-- Identification of the range-`2` uniform walk with the lazy dilution by `p₀ = 1 / 5` of the
range-`2` step law at `a = 1 / 2`. -/
theorem uniformStepDist_two_eq :
    uniformStepDist 2 = diluteStepDist (1 / 5) (rangeTwoStepDist (1 / 2)) := by
  ext k
  have h0 : rangeTwoStepDist (1 / 2) 0 = 0 := by rw [rangeTwoStepDist_def]; norm_num
  rw [uniformStepDist_def, diluteStepDist_def, h0]
  simp only [Nat.cast_ofNat, abs_le, abs_eq zero_le_one, abs_eq (by norm_num : (0 : ℤ) ≤ 2),
    rangeTwoStepDist_def]
  split_ifs <;> try omega
  all_goals norm_num

/-- Diffusion coefficient `D = 1` for the range-`2` discrete uniform walk. -/
theorem diffusionCoeff_uniformStepDist_two : diffusionCoeff 2 (uniformStepDist 2) = 1 := by
  rw [diffusionCoeff_uniformStepDist]
  norm_num

/-- Self-reciprocal polynomial `P_2(X) = X^2 + 3 X + 1` for the range-`2` uniform walk. -/
theorem uniformRecipPoly_two :
    uniformRecipPoly 2 = Polynomial.X ^ 2 + 3 * Polynomial.X + 1 := by
  rw [uniformRecipPoly_def]
  simp only [Nat.cast_ofNat]
  norm_num
  simp only [Polynomial.C_ofNat]
  ring

private lemma sqrt_five_gt_two : (2 : ℝ) < Real.sqrt 5 :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

private lemma sqrt_five_lt_three : Real.sqrt 5 < 3 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

private lemma sqrt_five_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

private lemma root_two_pos : 0 < (3 - Real.sqrt 5) / 2 := by
  linarith [sqrt_five_lt_three]

private lemma root_two_lt_one : (3 - Real.sqrt 5) / 2 < 1 := by
  linarith [sqrt_five_gt_two]

/-- Explicit open-unit-disk root factorization for the range-`2` uniform walk with root
`z_1 = (3 - √5) / 2`. -/
noncomputable def uniformRootFactorizationTwo : RootFactorization 2 (uniformStepDist 2) where
  roots := fun _ ↦ (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ)
  norm_pos _ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos root_two_pos]
    exact root_two_pos
  norm_lt_one _ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos root_two_pos]
    exact root_two_lt_one
  poly_eq := by
    let z₁ : ℝ := (3 - Real.sqrt 5) / 2
    have hz_ne : (z₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr root_two_pos.ne'
    have hz_quad : z₁ ^ 2 - 3 * z₁ + 1 = 0 := by
      dsimp [z₁]
      nlinarith [sqrt_five_sq]
    have hsum : (z₁ : ℂ) + (z₁ : ℂ)⁻¹ = 3 := by
      field_simp [hz_ne]
      norm_cast
      linarith
    have hmul : (z₁ : ℂ) * (z₁ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hz_ne
    have hchar := congrArg (Polynomial.map (algebraMap ℝ ℂ))
      (charPoly_uniformStepDist (by omega : 1 ≤ 2))
    rw [hchar, uniformRecipPoly_two]
    have hρ2 : uniformStepDist 2 ((2 : ℕ) : ℤ) = 1 / 5 := by rw [uniformStepDist_def]; norm_num
    rw [hρ2, Fin.prod_univ_one]
    simp only [Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, Polynomial.map_add,
      Polynomial.map_ofNat]
    have hfac : (Polynomial.X + Polynomial.C (z₁ : ℂ)) *
        (Polynomial.X + Polynomial.C (z₁ : ℂ)⁻¹) =
        Polynomial.X ^ 2 + 3 * Polynomial.X + 1 := by
      calc
        (Polynomial.X + Polynomial.C (z₁ : ℂ)) * (Polynomial.X + Polynomial.C (z₁ : ℂ)⁻¹)
            = Polynomial.X ^ 2 + Polynomial.C ((z₁ : ℂ) + (z₁ : ℂ)⁻¹) * Polynomial.X +
                Polynomial.C ((z₁ : ℂ) * (z₁ : ℂ)⁻¹) := by
              simp only [Polynomial.C_add, Polynomial.C_mul]; ring
        _ = Polynomial.X ^ 2 + 3 * Polynomial.X + 1 := by
              rw [hsum, hmul, Polynomial.C_1, Polynomial.C_ofNat]
    rw [hfac]
    norm_num

/-- Root parameter formula for `uniformRootFactorizationTwo`. -/
@[simp]
theorem uniformRootFactorizationTwo_roots (a : Fin (2 - 1)) :
    uniformRootFactorizationTwo.roots a = (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ) := by rfl

/-- Unfolding lemma for the roots of `uniformRootFactorizationTwo`. -/
theorem uniformRootFactorizationTwo_roots_def :
    uniformRootFactorizationTwo.roots = fun _ ↦ (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ) := by rfl

/-- Enhancement factor `ℰ = (5 - √5) / 2` for the range-`2` discrete uniform walk. -/
theorem enhancementFactor_uniformStepDist_two :
    enhancementFactor (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 2)) =
      (5 - Real.sqrt 5) / 2 := by
  let hρ₂ := uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 2)
  rw [enhancementFactor_eq_rootEnhancement hρ₂ uniformRootFactorizationTwo, rootEnhancement_def]
  have hρ2 : uniformStepDist 2 ((2 : ℕ) : ℤ) = 1 / 5 := by rw [uniformStepDist_def]; norm_num
  have hprod : (∏ a : Fin (2 - 1), uniformRootFactorizationTwo.roots a).re =
      (3 - Real.sqrt 5) / 2 := by
    rw [Fin.prod_univ_one, uniformRootFactorizationTwo_roots, Complex.ofReal_re]
  rw [hρ2, hprod]
  have hsq : (1 / (1 / 5 : ℝ)) * ((3 - Real.sqrt 5) / 2) = ((5 - Real.sqrt 5) / 2) ^ 2 := by
    nlinarith [sqrt_five_sq]
  rw [hsq, Real.sqrt_sq (by linarith [sqrt_five_lt_three])]

/-- Extrapolation length `ℓ = (15 - √5) / 10` for any root factorization of the range-`2`
uniform walk. -/
theorem extrapolationLength_uniformStepDist_two (rf : RootFactorization 2 (uniformStepDist 2)) :
    extrapolationLength rf = (15 - Real.sqrt 5) / 10 := by
  let hρ₂ := uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 2)
  rw [extrapolationLength_eq_of_rootFactorization hρ₂ rf uniformRootFactorizationTwo,
    extrapolationLength_def, Fin.sum_univ_one, uniformRootFactorizationTwo_roots]
  let z₁ : ℝ := (3 - Real.sqrt 5) / 2
  have h1z : 1 + z₁ ≠ 0 := by dsimp [z₁]; linarith [root_two_pos]
  have hre : ((z₁ : ℂ) / (1 + (z₁ : ℂ))).re = z₁ / (1 + z₁) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re]
  change 1 + ((z₁ : ℂ) / (1 + (z₁ : ℂ))).re = _
  rw [hre]
  field_simp [h1z]
  dsimp [z₁]
  nlinarith [sqrt_five_sq]

/-- Canonical extrapolation length `ℓ = (15 - √5) / 10` for the range-`2` discrete uniform
walk. -/
theorem uniformExtrapLength_two : uniformExtrapLength 2 (by omega) = (15 - Real.sqrt 5) / 10 := by
  rw [uniformExtrapLength_def]
  exact extrapolationLength_uniformStepDist_two _

/-- First positive position probability `f_1 = (√5 - 1) / 2` for the range-`2` discrete uniform
walk. -/
theorem firstPosProb_uniformStepDist_two_one :
    firstPosProb (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 2)) 1 =
      (Real.sqrt 5 - 1) / 2 := by
  let hρ₂ := uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 2)
  rw [firstPosProb_one_eq hρ₂ uniformRootFactorizationTwo, Fin.sum_univ_one,
    uniformRootFactorizationTwo_roots, Complex.ofReal_re]
  ring

/-- First positive position probability `f_2 = (3 - √5) / 2` for the range-`2` discrete uniform
walk. -/
theorem firstPosProb_uniformStepDist_two_two :
    firstPosProb (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 2)) 2 =
      (3 - Real.sqrt 5) / 2 := by
  let hρ₂ := uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 2)
  rw [firstPosProb_range_eq_prod hρ₂ uniformRootFactorizationTwo, Fin.prod_univ_one,
    uniformRootFactorizationTwo_roots, Complex.ofReal_re]

/-- First moment `⟨H⟩ = (5 - √5) / 2` for the range-`2` discrete uniform walk. -/
theorem firstPosMoment_uniformStepDist_two_one :
    firstPosMoment (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 2)) 1 =
      (5 - Real.sqrt 5) / 2 := by
  let hρ₂ := uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 2)
  rw [firstPosMoment_one hρ₂, enhancementFactor_uniformStepDist_two,
    diffusionCoeff_uniformStepDist_two, Real.sqrt_one, mul_one]

/-- Second moment `⟨H^2⟩ = (11 - 3 √5) / 2` for the range-`2` discrete uniform walk. -/
theorem firstPosMoment_uniformStepDist_two_two :
    firstPosMoment (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 2)) 2 =
      (11 - 3 * Real.sqrt 5) / 2 := by
  let hρ₂ := uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 2)
  rw [firstPosMoment_two_eq_extrap hρ₂ uniformRootFactorizationTwo,
    enhancementFactor_uniformStepDist_two, diffusionCoeff_uniformStepDist_two, Real.sqrt_one,
    mul_one, extrapolationLength_uniformStepDist_two uniformRootFactorizationTwo]
  nlinarith [sqrt_five_sq]

/-- Reduced variance `V = (√5 - 1) / 10` for the range-`2` discrete uniform walk. -/
theorem reducedVariance_uniformStepDist_two :
    reducedVariance (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 2)) =
      (Real.sqrt 5 - 1) / 10 := by
  let hρ₂ := uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 2)
  rw [reducedVariance_eq hρ₂ uniformRootFactorizationTwo, enhancementFactor_uniformStepDist_two,
    diffusionCoeff_uniformStepDist_two, Real.sqrt_one, mul_one,
    extrapolationLength_uniformStepDist_two uniformRootFactorizationTwo]
  have hne : 5 - Real.sqrt 5 ≠ 0 := by linarith [sqrt_five_lt_three]
  field_simp [hne]
  nlinarith [sqrt_five_sq]

/-! ### Section 4.1: Explicit Discrete Uniform Case `K = 3` -/

/-- Diffusion coefficient `D = 2` for the range-`3` discrete uniform walk. -/
theorem diffusionCoeff_uniformStepDist_three : diffusionCoeff 3 (uniformStepDist 3) = 2 := by
  rw [diffusionCoeff_uniformStepDist]
  norm_num

/-- Self-reciprocal polynomial `P_3(X) = X^4 + 3 X^3 + 6 X^2 + 3 X + 1` for the range-`3`
uniform walk. -/
theorem uniformRecipPoly_three :
    uniformRecipPoly 3 =
      Polynomial.X ^ 4 + 3 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 + 3 * Polynomial.X + 1 := by
  rw [uniformRecipPoly_def]
  simp only [Nat.cast_ofNat, show 3 - 1 = 2 by rfl, show 2 * 3 - 2 = 4 by rfl,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num
  simp only [Polynomial.C_ofNat]
  ring

/-- Real part `a` of the complex conjugate root pair `z_1 = a + i b`, `z_2 = a - i b` for the
range-`3` uniform walk. -/
noncomputable def uniformRootThreeRe : ℝ :=
  (1 - Real.sqrt 7) * (7 : ℝ) ^ (1 / 4 : ℝ) / (4 * Real.sqrt 2) + 3 / 4

/-- Unfolding lemma for `uniformRootThreeRe`. -/
theorem uniformRootThreeRe_def :
    uniformRootThreeRe =
      (1 - Real.sqrt 7) * (7 : ℝ) ^ (1 / 4 : ℝ) / (4 * Real.sqrt 2) + 3 / 4 := by rfl

/-- Imaginary part `b` of the complex conjugate root pair `z_1 = a + i b`, `z_2 = a - i b` for
the range-`3` uniform walk. -/
noncomputable def uniformRootThreeIm : ℝ :=
  (1 + Real.sqrt 7) * (7 : ℝ) ^ (1 / 4 : ℝ) / (4 * Real.sqrt 2) - Real.sqrt 7 / 4

/-- Unfolding lemma for `uniformRootThreeIm`. -/
theorem uniformRootThreeIm_def :
    uniformRootThreeIm =
      (1 + Real.sqrt 7) * (7 : ℝ) ^ (1 / 4 : ℝ) / (4 * Real.sqrt 2) - Real.sqrt 7 / 4 := by rfl

private lemma r7_sq : ((7 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt 7 := by
  rw [sq, ← Real.rpow_add (by norm_num), show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow]

private lemma r7_three_quarters :
    (7 : ℝ) ^ (3 / 4 : ℝ) = Real.sqrt 7 * (7 : ℝ) ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]
  congr 1
  norm_num

private lemma s7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)

private lemma s2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma uniformRootThree_normSq_eq :
    uniformRootThreeRe ^ 2 + uniformRootThreeIm ^ 2 =
      1 + Real.sqrt 7 / 2 - (1 + Real.sqrt 7) * (7 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt 2) := by
  rw [uniformRootThreeRe_def, uniformRootThreeIm_def]
  set s := Real.sqrt 7
  set r := (7 : ℝ) ^ (1 / 4 : ℝ)
  set t := Real.sqrt 2
  have ht_ne : t ≠ 0 := by positivity
  have hexp :
      ((1 - s) * r / (4 * t) + 3 / 4) ^ 2 + ((1 + s) * r / (4 * t) - s / 4) ^ 2 =
        ((2 + 2 * s ^ 2) * r ^ 2 + (6 - 8 * s - 2 * s ^ 2) * r * t + (9 + s ^ 2) * t ^ 2) /
          (16 * t ^ 2) := by
    field_simp [ht_ne]
    ring
  rw [hexp, show r ^ 2 = s from r7_sq, show s ^ 2 = 7 from s7_sq, show t ^ 2 = 2 from s2_sq]
  field_simp [ht_ne]
  ring_nf
  rw [show t ^ 2 = 2 from s2_sq]
  ring

private lemma uniformRootThreeRe_pos : 0 < uniformRootThreeRe := by
  rw [uniformRootThreeRe_def]
  set s := Real.sqrt 7
  set r := (7 : ℝ) ^ (1 / 4 : ℝ)
  set t := Real.sqrt 2
  have hs1 : 1 < s := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs4 : s < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsq : ((s - 1) * r) ^ 2 < (3 * t) ^ 2 := by
    have h1 : ((s - 1) * r) ^ 2 = (s ^ 2 - 2 * s + 1) * r ^ 2 := by ring
    rw [h1, show r ^ 2 = s from r7_sq, show s ^ 2 = 7 from s7_sq, mul_pow,
      show t ^ 2 = 2 from s2_sq]
    nlinarith [s7_sq]
  have hlt : (s - 1) * r < 3 * t := by
    by_contra hge
    push Not at hge
    have : (3 * t) ^ 2 ≤ ((s - 1) * r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge 2
    linarith
  have ht_pos : 0 < 4 * t := by positivity
  have ht_ne : t ≠ 0 := by positivity
  rw [show (1 - s) * r / (4 * t) + 3 / 4 = (3 * t - (s - 1) * r) / (4 * t) by
    field_simp [ht_ne]; ring]
  exact div_pos (sub_pos.mpr hlt) ht_pos

private lemma uniformRootThree_normSq_pos :
    0 < uniformRootThreeRe ^ 2 + uniformRootThreeIm ^ 2 := by
  have hre := sq_pos_of_pos uniformRootThreeRe_pos
  have him := sq_nonneg uniformRootThreeIm
  linarith

private lemma uniformRootThree_normSq_lt_one :
    uniformRootThreeRe ^ 2 + uniformRootThreeIm ^ 2 < 1 := by
  rw [uniformRootThree_normSq_eq]
  set s := Real.sqrt 7
  set r := (7 : ℝ) ^ (1 / 4 : ℝ)
  set t := Real.sqrt 2
  have hs_pos : 0 < s := by positivity
  have hsq : (s * t) ^ 2 < ((1 + s) * r) ^ 2 := by
    have h1 : ((1 + s) * r) ^ 2 = (1 + 2 * s + s ^ 2) * r ^ 2 := by ring
    rw [h1, mul_pow, show r ^ 2 = s from r7_sq, show s ^ 2 = 7 from s7_sq,
      show t ^ 2 = 2 from s2_sq]
    nlinarith [s7_sq]
  have hlt : s * t < (1 + s) * r := by
    by_contra hge
    push Not at hge
    have : ((1 + s) * r) ^ 2 ≤ (s * t) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge 2
    linarith
  have ht_pos : 0 < 2 * t := by positivity
  have ht_ne : t ≠ 0 := by positivity
  rw [show 1 + s / 2 - (1 + s) * r / (2 * t) =
      1 - ((1 + s) * r - s * t) / (2 * t) by field_simp [ht_ne]; ring]
  linarith [div_pos (sub_pos.mpr hlt) ht_pos]

private lemma uniformRootThree_quad_one :
    let z₁ : ℂ := ⟨uniformRootThreeRe, uniformRootThreeIm⟩
    z₁ ^ 2 - ((3 - Complex.I * (Real.sqrt 7 : ℂ)) / 2) * z₁ + 1 = 0 := by
  have hc : (3 - Complex.I * (Real.sqrt 7 : ℂ)) / 2 =
      ((3 / 2 : ℝ) : ℂ) - Complex.I * ((Real.sqrt 7 / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hc]
  apply Complex.ext
  · rw [sq]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.add_re, Complex.sub_re,
      Complex.mul_re, Complex.div_ofNat_re, Complex.re_ofNat, Complex.I_re, Complex.ofReal_re,
      zero_mul, Complex.I_im, Complex.div_ofNat_im, Complex.ofReal_im, zero_div, mul_zero,
      sub_self, sub_zero, Complex.sub_im, Complex.im_ofNat, Complex.mul_im, one_mul, zero_add,
      zero_sub, neg_mul, sub_neg_eq_add, Complex.one_re, Complex.zero_re]
    rw [uniformRootThreeRe_def, uniformRootThreeIm_def]
    set s := Real.sqrt 7
    set r := (7 : ℝ) ^ (1 / 4 : ℝ)
    set t := Real.sqrt 2
    have ht_ne : t ≠ 0 := by positivity
    trans (((1 - s) ^ 2 - (1 + s) ^ 2) * r ^ 2 + (7 + s ^ 2) * t ^ 2) / (16 * t ^ 2)
    · field_simp [ht_ne]
      ring
    · rw [show r ^ 2 = s from r7_sq, show s ^ 2 = 7 from s7_sq, show t ^ 2 = 2 from s2_sq]
      have hnum : ((1 - s) ^ 2 - (1 + s) ^ 2) * s + (7 + 7) * 2 = 4 * (7 - s ^ 2) := by ring
      rw [hnum, show s ^ 2 = 7 from s7_sq]
      norm_num
  · rw [sq]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.sub_re, Complex.div_ofNat_re, Complex.re_ofNat, Complex.mul_re,
      Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im, Complex.div_ofNat_im,
      Complex.ofReal_im, zero_div, mul_zero, sub_self, sub_zero, Complex.im_ofNat, one_mul,
      zero_add, zero_sub, neg_mul, Complex.one_im, add_zero, Complex.zero_im]
    rw [uniformRootThreeRe_def, uniformRootThreeIm_def]
    set s := Real.sqrt 7
    set r := (7 : ℝ) ^ (1 / 4 : ℝ)
    set t := Real.sqrt 2
    have ht_ne : t ≠ 0 := by positivity
    trans (2 * (1 - s ^ 2) * r ^ 2 + 6 * s * t ^ 2) / (16 * t ^ 2)
    · field_simp [ht_ne]
      ring
    · rw [show r ^ 2 = s from r7_sq, show s ^ 2 = 7 from s7_sq, show t ^ 2 = 2 from s2_sq]
      ring

/-- Explicit open-unit-disk root factorization for the range-`3` uniform walk with conjugate
roots `z_1 = a + i b` and `z_2 = a - i b`. -/
noncomputable def uniformRootFactorizationThree : RootFactorization 3 (uniformStepDist 3) where
  roots := ![⟨uniformRootThreeRe, uniformRootThreeIm⟩, ⟨uniformRootThreeRe, -uniformRootThreeIm⟩]
  norm_pos a := by
    have hns : 0 < Complex.normSq (![⟨uniformRootThreeRe, uniformRootThreeIm⟩,
        ⟨uniformRootThreeRe, -uniformRootThreeIm⟩] a) := by
      fin_cases a <;>
        simpa [Complex.normSq_apply, sq] using uniformRootThree_normSq_pos
    rw [← Complex.sq_norm] at hns
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp hns))
  norm_lt_one a := by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm]
    fin_cases a <;>
      simpa [Complex.normSq_apply, sq] using uniformRootThree_normSq_lt_one
  poly_eq := by
    let z₁ : ℂ := ⟨uniformRootThreeRe, uniformRootThreeIm⟩
    let z₂ : ℂ := ⟨uniformRootThreeRe, -uniformRootThreeIm⟩
    have hz1_ne : z₁ ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [z₁, Complex.zero_re] at hre
      linarith [uniformRootThreeRe_pos]
    have hz2_conj : z₂ = star z₁ := by
      apply Complex.ext <;> simp [z₁, z₂]
    have hz2_ne : z₂ ≠ 0 := by
      rw [hz2_conj]
      exact star_ne_zero.mpr hz1_ne
    have hq1 : z₁ ^ 2 - ((3 - Complex.I * (Real.sqrt 7 : ℂ)) / 2) * z₁ + 1 = 0 :=
      uniformRootThree_quad_one
    have hq2 : z₂ ^ 2 - ((3 + Complex.I * (Real.sqrt 7 : ℂ)) / 2) * z₂ + 1 = 0 := by
      have hc := congrArg star hq1
      simp only [star_zero, star_add, star_sub, star_pow, star_mul, star_div₀, star_ofNat,
        star_one, Complex.star_def, Complex.conj_I, Complex.conj_ofReal] at hc
      rw [← Complex.star_def, ← hz2_conj] at hc
      linear_combination hc
    have hsum1 : z₁ + z₁⁻¹ = (3 - Complex.I * (Real.sqrt 7 : ℂ)) / 2 := by
      apply mul_right_cancel₀ hz1_ne
      rw [add_mul, inv_mul_cancel₀ hz1_ne]
      linear_combination hq1
    have hsum2 : z₂ + z₂⁻¹ = (3 + Complex.I * (Real.sqrt 7 : ℂ)) / 2 := by
      apply mul_right_cancel₀ hz2_ne
      rw [add_mul, inv_mul_cancel₀ hz2_ne]
      linear_combination hq2
    have hfac1 : (Polynomial.X + Polynomial.C z₁) * (Polynomial.X + Polynomial.C z₁⁻¹) =
        Polynomial.X ^ 2 + Polynomial.C ((3 - Complex.I * (Real.sqrt 7 : ℂ)) / 2) * Polynomial.X +
          1 := by
      calc
        (Polynomial.X + Polynomial.C z₁) * (Polynomial.X + Polynomial.C z₁⁻¹)
            = Polynomial.X ^ 2 + Polynomial.C (z₁ + z₁⁻¹) * Polynomial.X +
                Polynomial.C (z₁ * z₁⁻¹) := by
              simp only [Polynomial.C_add, Polynomial.C_mul]; ring
        _ = Polynomial.X ^ 2 +
              Polynomial.C ((3 - Complex.I * (Real.sqrt 7 : ℂ)) / 2) * Polynomial.X + 1 := by
              rw [hsum1, mul_inv_cancel₀ hz1_ne, Polynomial.C_1]
    have hfac2 : (Polynomial.X + Polynomial.C z₂) * (Polynomial.X + Polynomial.C z₂⁻¹) =
        Polynomial.X ^ 2 + Polynomial.C ((3 + Complex.I * (Real.sqrt 7 : ℂ)) / 2) * Polynomial.X +
          1 := by
      calc
        (Polynomial.X + Polynomial.C z₂) * (Polynomial.X + Polynomial.C z₂⁻¹)
            = Polynomial.X ^ 2 + Polynomial.C (z₂ + z₂⁻¹) * Polynomial.X +
                Polynomial.C (z₂ * z₂⁻¹) := by
              simp only [Polynomial.C_add, Polynomial.C_mul]; ring
        _ = Polynomial.X ^ 2 +
              Polynomial.C ((3 + Complex.I * (Real.sqrt 7 : ℂ)) / 2) * Polynomial.X + 1 := by
              rw [hsum2, mul_inv_cancel₀ hz2_ne, Polynomial.C_1]
    have hmul_c : ((3 - Complex.I * (Real.sqrt 7 : ℂ)) / 2) *
        ((3 + Complex.I * (Real.sqrt 7 : ℂ)) / 2) = 4 := by
      have hs7 : (Real.sqrt 7 : ℂ) ^ 2 = 7 := by exact_mod_cast s7_sq
      calc
        ((3 - Complex.I * (Real.sqrt 7 : ℂ)) / 2) * ((3 + Complex.I * (Real.sqrt 7 : ℂ)) / 2)
            = (9 - Complex.I ^ 2 * (Real.sqrt 7 : ℂ) ^ 2) / 4 := by ring
        _ = (9 - (-1) * 7) / 4 := by rw [Complex.I_sq, hs7]
        _ = 4 := by norm_num
    have hsum_c : ((3 - Complex.I * (Real.sqrt 7 : ℂ)) / 2) +
        ((3 + Complex.I * (Real.sqrt 7 : ℂ)) / 2) = 3 := by ring
    have hprod_recip :
        ∏ a : Fin (3 - 1),
          ((Polynomial.X + Polynomial.C (![z₁, z₂] a)) *
            (Polynomial.X + Polynomial.C (![z₁, z₂] a)⁻¹)) =
          (uniformRecipPoly 3).map (algebraMap ℝ ℂ) := by
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hfac1, hfac2, uniformRecipPoly_three,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one, Polynomial.map_ofNat]
      calc
        (Polynomial.X ^ 2 + Polynomial.C ((3 - Complex.I * (Real.sqrt 7 : ℂ)) / 2) *
            Polynomial.X + 1) *
            (Polynomial.X ^ 2 + Polynomial.C ((3 + Complex.I * (Real.sqrt 7 : ℂ)) / 2) *
              Polynomial.X + 1)
            = Polynomial.X ^ 4 +
                Polynomial.C (((3 - Complex.I * (Real.sqrt 7 : ℂ)) / 2) +
                  ((3 + Complex.I * (Real.sqrt 7 : ℂ)) / 2)) * Polynomial.X ^ 3 +
                Polynomial.C (2 + ((3 - Complex.I * (Real.sqrt 7 : ℂ)) / 2) *
                  ((3 + Complex.I * (Real.sqrt 7 : ℂ)) / 2)) * Polynomial.X ^ 2 +
                Polynomial.C (((3 - Complex.I * (Real.sqrt 7 : ℂ)) / 2) +
                  ((3 + Complex.I * (Real.sqrt 7 : ℂ)) / 2)) * Polynomial.X + 1 := by
              simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_ofNat]; ring
        _ = Polynomial.X ^ 4 + 3 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 +
              3 * Polynomial.X + 1 := by
              rw [hsum_c, hmul_c, Polynomial.C_ofNat, show (2 + 4 : ℂ) = 6 by norm_num,
                Polynomial.C_ofNat]
    have hchar := congrArg (Polynomial.map (algebraMap ℝ ℂ))
      (charPoly_uniformStepDist (by omega : 1 ≤ 3))
    have hρ3 : uniformStepDist 3 ((3 : ℕ) : ℤ) = 1 / 7 := by rw [uniformStepDist_def]; norm_num
    rw [hchar, hρ3]
    push_cast
    change _ = Polynomial.C (-(1 / 7 : ℂ)) * (Polynomial.X - 1) ^ 2 *
      ∏ a : Fin (3 - 1),
        ((Polynomial.X + Polynomial.C (![z₁, z₂] a)) *
          (Polynomial.X + Polynomial.C (![z₁, z₂] a)⁻¹))
    rw [hprod_recip]
    simp only [Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
    norm_num

/-- Value of `uniformRootFactorizationThree.roots 0`. -/
@[simp]
theorem uniformRootFactorizationThree_roots_zero :
    uniformRootFactorizationThree.roots 0 = ⟨uniformRootThreeRe, uniformRootThreeIm⟩ := by rfl

/-- Value of `uniformRootFactorizationThree.roots 1`. -/
@[simp]
theorem uniformRootFactorizationThree_roots_one :
    uniformRootFactorizationThree.roots 1 = ⟨uniformRootThreeRe, -uniformRootThreeIm⟩ := by rfl

/-- First positive position probability `f_1 = (√7 - 1) 7^(1/4) / (2 √2) - 1 / 2` for the
range-`3` discrete uniform walk. -/
theorem firstPosProb_uniformStepDist_three_one :
    firstPosProb (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 3)) 1 =
      (Real.sqrt 7 - 1) * (7 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt 2) - 1 / 2 := by
  let hρ₃ := uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 3)
  rw [firstPosProb_one_eq hρ₃ uniformRootFactorizationThree, Fin.sum_univ_two,
    uniformRootFactorizationThree_roots_zero, uniformRootFactorizationThree_roots_one,
    Complex.add_re, uniformRootThreeRe_def]
  ring

/-- First positive position probability `f_3 = 1 + √7 / 2 - (1 + √7) 7^(1/4) / (2 √2)` for the
range-`3` discrete uniform walk. -/
theorem firstPosProb_uniformStepDist_three_three :
    firstPosProb (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 3)) 3 =
      1 + Real.sqrt 7 / 2 - (1 + Real.sqrt 7) * (7 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt 2) := by
  let hρ₃ := uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 3)
  rw [firstPosProb_range_eq_prod hρ₃ uniformRootFactorizationThree, Fin.prod_univ_two,
    uniformRootFactorizationThree_roots_zero, uniformRootFactorizationThree_roots_one,
    Complex.mul_re]
  simpa [sq, sub_neg_eq_add] using uniformRootThree_normSq_eq

/-- First positive position probability `f_2 = (1 - √7) / 2 + 7^(1/4) / √2` for the range-`3`
discrete uniform walk. -/
theorem firstPosProb_uniformStepDist_three_two :
    firstPosProb (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 3)) 2 =
      (1 - Real.sqrt 7) / 2 + (7 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 := by
  have hsum :=
    sum_firstPosProb_eq_one (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 3))
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    firstPosProb_uniformStepDist_three_one, firstPosProb_uniformStepDist_three_three] at hsum
  have hf2 :
      firstPosProb (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 3)) 2 =
        1 - ((Real.sqrt 7 - 1) * (7 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt 2) - 1 / 2) -
          (1 + Real.sqrt 7 / 2 -
            (1 + Real.sqrt 7) * (7 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.sqrt 2)) := by
    linarith
  rw [hf2]
  ring

/-- First moment `⟨H⟩ = (7 + √7) / 2 - 7^(3/4) / √2` for the range-`3` discrete uniform walk. -/
theorem firstPosMoment_uniformStepDist_three_one :
    firstPosMoment (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 3)) 1 =
      (7 + Real.sqrt 7) / 2 - (7 : ℝ) ^ (3 / 4 : ℝ) / Real.sqrt 2 := by
  rw [firstPosMoment_def, show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    firstPosProb_uniformStepDist_three_one, firstPosProb_uniformStepDist_three_two,
    firstPosProb_uniformStepDist_three_three, r7_three_quarters]
  push_cast
  ring

/-- Second moment `⟨H^2⟩ = (21 + 5 √7) / 2 - (1 + 4 √7) 7^(1/4) / √2` for the range-`3` discrete
uniform walk. -/
theorem firstPosMoment_uniformStepDist_three_two :
    firstPosMoment (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 3)) 2 =
      (21 + 5 * Real.sqrt 7) / 2 -
        (1 + 4 * Real.sqrt 7) * (7 : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 := by
  rw [firstPosMoment_def, show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    firstPosProb_uniformStepDist_three_one, firstPosProb_uniformStepDist_three_two,
    firstPosProb_uniformStepDist_three_three]
  push_cast
  ring

/-- Enhancement factor `ℰ = (7 + √7) / (2 √2) - 7^(3/4) / 2` for the range-`3` discrete uniform
walk. -/
theorem enhancementFactor_uniformStepDist_three :
    enhancementFactor (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 3)) =
      (7 + Real.sqrt 7) / (2 * Real.sqrt 2) - (7 : ℝ) ^ (3 / 4 : ℝ) / 2 := by
  let hρ₃ := uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 3)
  have hm := firstPosMoment_one hρ₃
  rw [firstPosMoment_uniformStepDist_three_one, diffusionCoeff_uniformStepDist_three] at hm
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  apply mul_right_cancel₀ hs2
  rw [← hm, sub_mul]
  have h1 : (7 + Real.sqrt 7) / (2 * Real.sqrt 2) * Real.sqrt 2 = (7 + Real.sqrt 7) / 2 := by
    field_simp [hs2]
  have h2 : (7 : ℝ) ^ (3 / 4 : ℝ) / 2 * Real.sqrt 2 = (7 : ℝ) ^ (3 / 4 : ℝ) / Real.sqrt 2 := by
    field_simp [hs2]
    rw [s2_sq]
  rw [h1, h2]

/-- Extrapolation length `ℓ = 2 - 1 / (√2 7^(1/4))` for any root factorization of the range-`3`
uniform walk. -/
theorem extrapolationLength_uniformStepDist_three (rf : RootFactorization 3 (uniformStepDist 3)) :
    extrapolationLength rf = 2 - 1 / (Real.sqrt 2 * (7 : ℝ) ^ (1 / 4 : ℝ)) := by
  let hρ₃ := uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 3)
  have hm2 := firstPosMoment_two_eq_extrap hρ₃ rf
  rw [← firstPosMoment_one hρ₃] at hm2
  have hm1_pos : 0 < firstPosMoment hρ₃ 1 := by
    rw [firstPosMoment_one hρ₃]
    exact mul_pos (by linarith [one_le_enhancementFactor hρ₃])
      (Real.sqrt_pos.mpr (diffusionCoeff_pos hρ₃))
  have hid : firstPosMoment hρ₃ 1 * (2 * (2 - 1 / (Real.sqrt 2 * (7 : ℝ) ^ (1 / 4 : ℝ))) - 1) =
      firstPosMoment hρ₃ 2 := by
    rw [firstPosMoment_uniformStepDist_three_one, firstPosMoment_uniformStepDist_three_two,
      r7_three_quarters]
    set s := Real.sqrt 7
    set r := (7 : ℝ) ^ (1 / 4 : ℝ)
    set t := Real.sqrt 2
    have hr_ne : r ≠ 0 := by positivity
    have ht_ne : t ≠ 0 := by positivity
    apply sub_eq_zero.mp
    trans s * (2 - t ^ 2) / t ^ 2 + ((1 + s) * (r ^ 2 - s) + (s ^ 2 - 7)) / (t * r)
    · field_simp [ht_ne, hr_ne]
      ring
    · rw [show t ^ 2 = 2 from s2_sq, show r ^ 2 = s from r7_sq, show s ^ 2 = 7 from s7_sq]
      norm_num
  have hmul : firstPosMoment hρ₃ 1 * (2 * extrapolationLength rf - 1) =
      firstPosMoment hρ₃ 1 * (2 * (2 - 1 / (Real.sqrt 2 * (7 : ℝ) ^ (1 / 4 : ℝ))) - 1) := by
    rw [← hm2, hid]
  have h2 :
      2 * extrapolationLength rf - 1 =
        2 * (2 - 1 / (Real.sqrt 2 * (7 : ℝ) ^ (1 / 4 : ℝ))) - 1 :=
    mul_left_cancel₀ hm1_pos.ne' hmul
  linarith

/-- Canonical extrapolation length `ℓ = 2 - 1 / (√2 7^(1/4))` for the range-`3` discrete
uniform walk. -/
theorem uniformExtrapLength_three :
    uniformExtrapLength 3 (by omega) = 2 - 1 / (Real.sqrt 2 * (7 : ℝ) ^ (1 / 4 : ℝ)) := by
  rw [uniformExtrapLength_def]
  exact extrapolationLength_uniformStepDist_three _

/-- Reduced variance `V = (1 - √7) / (4 √7) + (2 √7 - 1) / (2 √2 7^(3/4))` for the range-`3`
discrete uniform walk. -/
theorem reducedVariance_uniformStepDist_three :
    reducedVariance (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 3)) =
      (1 - Real.sqrt 7) / (4 * Real.sqrt 7) +
        (2 * Real.sqrt 7 - 1) / (2 * Real.sqrt 2 * (7 : ℝ) ^ (3 / 4 : ℝ)) := by
  let hρ₃ := uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ 3)
  rw [reducedVariance_eq hρ₃ uniformRootFactorizationThree,
    extrapolationLength_uniformStepDist_three uniformRootFactorizationThree,
    ← firstPosMoment_one hρ₃]
  have hm1_pos : 0 < firstPosMoment hρ₃ 1 := by
    rw [firstPosMoment_one hρ₃]
    exact mul_pos (by linarith [one_le_enhancementFactor hρ₃])
      (Real.sqrt_pos.mpr (diffusionCoeff_pos hρ₃))
  rw [firstPosMoment_uniformStepDist_three_one, r7_three_quarters]
  set s := Real.sqrt 7
  set r := (7 : ℝ) ^ (1 / 4 : ℝ)
  set t := Real.sqrt 2
  have hs_ne : s ≠ 0 := by positivity
  have hr_ne : r ≠ 0 := by positivity
  have ht_ne : t ≠ 0 := by positivity
  have hm1_ne : (7 + s) / 2 - s * r / t ≠ 0 := by
    rw [← r7_three_quarters, ← firstPosMoment_uniformStepDist_three_one]
    exact hm1_pos.ne'
  rw [div_sub_one hm1_ne, div_eq_iff hm1_ne]
  have hlhs : 2 * (2 - 1 / (t * r)) - 1 - ((7 + s) / 2 - s * r / t) =
      -(1 + s) / 2 + 5 / (t * r) := by
    trans -(1 + s) / 2 + (s * r ^ 2 - 2) / (t * r)
    · field_simp [hr_ne, ht_ne]
      ring
    · rw [show r ^ 2 = s from r7_sq, ← sq, show s ^ 2 = 7 from s7_sq]
      norm_num
  have ht1 : (1 - s) / (4 * s) * ((7 + s) / 2) = -3 / 4 := by
    trans (7 - 6 * s - s ^ 2) / (8 * s)
    · field_simp [hs_ne]
      ring
    · rw [show s ^ 2 = 7 from s7_sq]
      field_simp [hs_ne]
      ring
  have ht2 : (1 - s) / (4 * s) * (s * r / t) = (1 - s) * r / (4 * t) := by
    field_simp [hs_ne, ht_ne]
  have ht3 : (2 * s - 1) / (2 * t * (s * r)) * ((7 + s) / 2) =
      (13 * s + 7) / (4 * t * (s * r)) := by
    trans (13 * s + 2 * s ^ 2 - 7) / (4 * t * (s * r))
    · field_simp [hs_ne, hr_ne, ht_ne]
      ring
    · rw [show s ^ 2 = 7 from s7_sq]
      ring
  have ht4 : (2 * s - 1) / (2 * t * (s * r)) * (s * r / t) = (2 * s - 1) / 4 := by
    trans (2 * s - 1) / (2 * t ^ 2)
    · field_simp [hs_ne, hr_ne, ht_ne]
    · rw [show t ^ 2 = 2 from s2_sq]
      norm_num
  have hcross : -((1 - s) * r / (4 * t)) + (13 * s + 7) / (4 * t * (s * r)) = 5 / (t * r) := by
    trans ((s - 1) * s * r ^ 2 + 13 * s + 7) / (4 * t * (s * r))
    · field_simp [hs_ne, hr_ne, ht_ne]
      ring
    · rw [show r ^ 2 = s from r7_sq]
      trans (20 * s) / (4 * t * (s * r))
      · have hss : (s - 1) * s * s + 13 * s + 7 = s * s ^ 2 - s ^ 2 + 13 * s + 7 := by ring
        rw [hss, show s ^ 2 = 7 from s7_sq]
        ring
      · field_simp [hs_ne, hr_ne, ht_ne]
        ring
  rw [hlhs, add_mul, mul_sub, mul_sub, ht1, ht2, ht3, ht4]
  linarith [hcross]

/-! ### Section 4.2: Observable Asymptotics (`\ref{momasy}`) -/

/-- Leading large-`K` asymptotic `⟨H⟩ / (K + 1) → 1 / √6` for discrete uniform walks. -/
theorem uniform_firstPosMoment_one_div_asymptotic :
    Tendsto
      (fun K : ℕ ↦
        firstPosMoment (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)) 1 /
          (K + 1 : ℝ))
      atTop (nhds (1 / Real.sqrt 6)) := by
  simpa only [firstPosMoment_one] using uniform_firstMoment_div_asymptotic

/-- Linear `1 / K` asymptotic `(K + 1) (⟨H⟩ / (K + 1) - 1 / √6) → (ω_c + 1) / (2 √6)` for
discrete uniform walks. -/
theorem uniform_firstPosMoment_one_linear_asymptotic :
    Tendsto
      (fun K : ℕ ↦
        (K + 1 : ℝ) *
          (firstPosMoment (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)) 1 /
            (K + 1 : ℝ) - 1 / Real.sqrt 6))
      atTop (nhds ((omegaCont + 1) / (2 * Real.sqrt 6))) := by
  simpa only [firstPosMoment_one] using uniform_firstMoment_linear_asymptotic

/-- Leading large-`K` asymptotic `⟨H^2⟩ / (K + 1)^2 → 2 ℓ_c / √6` for discrete uniform walks. -/
theorem uniform_firstPosMoment_two_div_asymptotic :
    Tendsto
      (fun K : ℕ ↦
        firstPosMoment (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)) 2 /
          (K + 1 : ℝ) ^ 2)
      atTop (nhds (2 * ellCont / Real.sqrt 6)) := by
  refine uniform_secondMoment_div_asymptotic.congr fun K ↦ ?_
  rw [uniformExtrapLength_def, ← firstPosMoment_two_eq_extrap
    (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1))]

/-- Linear `1 / K` asymptotic `(K + 1) (⟨H^2⟩ / (K + 1)^2 - 2 ℓ_c / √6) → (ω_c + 2) ℓ_c / √6`
for discrete uniform walks. -/
theorem uniform_firstPosMoment_two_linear_asymptotic :
    Tendsto
      (fun K : ℕ ↦
        (K + 1 : ℝ) *
          (firstPosMoment (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)) 2 /
            (K + 1 : ℝ) ^ 2 - 2 * ellCont / Real.sqrt 6))
      atTop (nhds ((omegaCont + 2) * ellCont / Real.sqrt 6)) := by
  refine uniform_secondMoment_linear_asymptotic.congr fun K ↦ ?_
  rw [uniformExtrapLength_def, ← firstPosMoment_two_eq_extrap
    (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1))]

/-- Leading large-`K` asymptotic `V → 2 ℓ_c √6 - 1` of the reduced variance for discrete uniform
walks. -/
theorem uniform_reducedVariance_actual_asymptotic :
    Tendsto
      (fun K : ℕ ↦
        reducedVariance (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)))
      atTop (nhds (2 * ellCont * Real.sqrt 6 - 1)) := by
  refine uniform_reducedVariance_asymptotic.congr fun K ↦ ?_
  rw [uniformExtrapLength_def,
    ← reducedVariance_eq (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1))]

/-- Linear `1 / K` asymptotic `(K + 1) (V - (2 ℓ_c √6 - 1)) → -ℓ_c √6 ω_c` of the reduced
variance for discrete uniform walks. -/
theorem uniform_reducedVariance_actual_linear_asymptotic :
    Tendsto
      (fun K : ℕ ↦
        (K + 1 : ℝ) *
          (reducedVariance (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1)) -
            (2 * ellCont * Real.sqrt 6 - 1)))
      atTop (nhds (-ellCont * Real.sqrt 6 * omegaCont)) := by
  refine uniform_reducedVariance_linear_asymptotic.congr fun K ↦ ?_
  rw [uniformExtrapLength_def,
    ← reducedVariance_eq (uniformStepDist_isSymmFiniteRangeStepDist (by omega : 1 ≤ K + 1))]

end

end Papers.arxiv_2510_17329
