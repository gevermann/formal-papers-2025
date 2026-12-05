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
import Papers.arxiv_2510_17329.Enhancement
import Papers.arxiv_2510_17329.Factorization
import Papers.arxiv_2510_17329.FirstPositive
import Papers.arxiv_2510_17329.FirstPositiveMoments

/-!
# First Examples: Lattice Random Walks of Range 1 or 2

Formalizes Section `\ref{first}` (Subsections `\ref{keq1}` and `\ref{keq2}`, equations
`(3.1)`--`(3.13)`) of `paper.tex` (`arXiv:2510.17329v1`).

## Main declarations

* `Papers.«arxiv-2510.17329».simpleStepDist_isSymmFiniteRangeStepDist`,
  `Papers.«arxiv-2510.17329».simpleRootFactorization`,
  `Papers.«arxiv-2510.17329».enhancementFactor_simpleStepDist`,
  `Papers.«arxiv-2510.17329».homWienerHopfSeq_simpleStepDist`: exact observables and Wiener--Hopf
  solution for the lazy simple walk of range `K = 1` and the Pólya walk (`p = 1 / 2`).
* `Papers.«arxiv-2510.17329».rangeTwoRootParam`,
  `Papers.«arxiv-2510.17329».strictMonoOn_rangeTwoRootParam`,
  `Papers.«arxiv-2510.17329».rangeTwoRootFactorization`,
  `Papers.«arxiv-2510.17329».enhancementFactor_rangeTwoStepDist`,
  `Papers.«arxiv-2510.17329».homWienerHopfSeq_rangeTwoStepDist`,
  `Papers.«arxiv-2510.17329».reducedVariance_rangeTwoStepDist`: explicit root parameter `z_1`,
  monotonicity, limits, extrema of `ℰ` and `V`, and exact first positive position observables for
  the symmetric range-`2` walk (`\ref{keq2}`).

## Source correspondence

* `paper.tex` (`arXiv:2510.17329v1`), Section `\ref{first}`
  (Subsections `\ref{keq1}` and `\ref{keq2}`, eqs. `(3.1)`--`(3.13)`).
-/

namespace Papers.arxiv_2510_17329

open scoped BigOperators
open Filter

public section

/-! ### Part 1: Range `K = 1` (`\ref{keq1}`, eqs. `(3.1)`--`(3.5)`) -/

private lemma sum_Icc_neg_one_one {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ k ∈ Finset.Icc (-1 : ℤ) 1, f k = f (-1) + f 0 + f 1 := by
  have hmem : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  rw [hmem, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

private lemma sum_Icc_neg_two_two {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ k ∈ Finset.Icc (-2 : ℤ) 2, f k = f (-2) + f (-1) + f 0 + f 1 + f 2 := by
  have hmem : Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} := by decide
  rw [hmem, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

private lemma sum_fin_one_sub_one_zero {M : Type*} [AddCommMonoid M] (f : Fin (1 - 1) → M) :
    ∑ a : Fin (1 - 1), f a = 0 :=
  Finset.sum_eq_zero fun a _ ↦ absurd a.isLt (by omega)

private lemma prod_fin_one_sub_one_one {M : Type*} [CommMonoid M] (f : Fin (1 - 1) → M) :
    ∏ a : Fin (1 - 1), f a = 1 :=
  Finset.prod_eq_one fun a _ ↦ absurd a.isLt (by omega)

private lemma sum_fin_two_sub_one {M : Type*} [AddCommMonoid M] (f : Fin (2 - 1) → M) :
    ∑ a : Fin (2 - 1), f a = f ⟨0, by omega⟩ :=
  Finset.sum_eq_single ⟨0, by omega⟩ (fun a _ ha ↦ absurd (Fin.ext (by omega)) ha)
    (fun h ↦ absurd (Finset.mem_univ _) h)

private lemma prod_fin_two_sub_one {M : Type*} [CommMonoid M] (f : Fin (2 - 1) → M) :
    ∏ a : Fin (2 - 1), f a = f ⟨0, by omega⟩ :=
  Finset.prod_eq_single ⟨0, by omega⟩ (fun a _ ha ↦ absurd (Fin.ext (by omega)) ha)
    (fun h ↦ absurd (Finset.mem_univ _) h)

/-- Standing finite-range assumptions for the lazy simple walk `simpleStepDist p` with
`0 < p ≤ 1 / 2`. -/
theorem simpleStepDist_isSymmFiniteRangeStepDist {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    IsSymmFiniteRangeStepDist 1 (simpleStepDist p) where
  one_le_range := le_rfl
  nonneg k := by
    rw [simpleStepDist_def]
    split_ifs <;> linarith
  support_subset k hk := by
    rw [simpleStepDist_def]
    have hk0 : k ≠ 0 := by
      intro h; subst h; simp at hk
    have hk1 : |k| ≠ 1 := by
      intro h; rw [h] at hk; norm_num at hk
    simp [hk0, hk1]
  sum_eq_one := by
    rw [Nat.cast_one, sum_Icc_neg_one_one]
    simp only [simpleStepDist_def]
    norm_num; ring
  symm k := by
    simp only [simpleStepDist_def, neg_eq_zero, abs_neg]
  pos_one := by
    simp only [simpleStepDist_def, one_ne_zero, ↓reduceIte, abs_one]
    exact hp0
  pos_range := by
    simp only [Nat.cast_one, simpleStepDist_def, one_ne_zero, ↓reduceIte, abs_one]
    exact hp0

/-- Lazy dilution representation `simpleStepDist p = diluteStepDist (1 - 2 p) ρ_P` relating the
general `K = 1` walk to the Pólya walk `ρ_P = simpleStepDist (1 / 2)`. -/
theorem simpleStepDist_eq_dilute (p : ℝ) :
    simpleStepDist p = diluteStepDist (1 - 2 * p) (simpleStepDist (1 / 2)) := by
  ext k
  by_cases hk : k = 0
  · subst hk; simp [simpleStepDist_def, diluteStepDist_zero]
  · rw [diluteStepDist_of_ne_zero _ _ hk, simpleStepDist_def, simpleStepDist_def]
    split_ifs <;> ring

/-- Characteristic Laurent function `ϕ(z) = -p (z - 1)^2 / z` for `simpleStepDist p` at
`z ≠ 0`. -/
theorem charLaurent_simpleStepDist (p : ℝ) {z : ℂ} (hz : z ≠ 0) :
    charLaurent 1 (simpleStepDist p) z = -(p : ℂ) * (z - 1) ^ 2 / z := by
  rw [charLaurent_def, stepGenFun_def, Nat.cast_one, sum_Icc_neg_one_one]
  simp only [simpleStepDist_def]
  norm_num
  field_simp [hz]
  ring

/-- Cleared characteristic polynomial `X ϕ(X) = -p (X - 1)^2` for `simpleStepDist p`. -/
theorem charPoly_simpleStepDist (p : ℝ) :
    charPoly 1 (simpleStepDist p) = -Polynomial.C p * (Polynomial.X - 1) ^ 2 := by
  rw [charPoly_def, pow_one, show 2 * 1 + 1 = 3 by norm_num, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_zero, mul_one, pow_one,
    simpleStepDist_def]
  norm_num
  rw [Polynomial.C_ofNat]
  ring

/-- Canonical `RootFactorization 1 (simpleStepDist p)` with empty interior root tuple. -/
noncomputable def simpleRootFactorization (p : ℝ) : RootFactorization 1 (simpleStepDist p) where
  roots := Fin.elim0
  norm_pos a := absurd a.isLt (by omega)
  norm_lt_one a := absurd a.isLt (by omega)
  poly_eq := by
    rw [charPoly_simpleStepDist, Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      prod_fin_one_sub_one_one, mul_one]
    simp [simpleStepDist_def]

/-- Diffusion coefficient `D = p` for the lazy simple walk `simpleStepDist p`. -/
theorem diffusionCoeff_simpleStepDist (p : ℝ) :
    diffusionCoeff 1 (simpleStepDist p) = p := by
  rw [diffusionCoeff_def, Nat.cast_one, sum_Icc_neg_one_one]
  simp only [simpleStepDist_def]
  norm_num; ring

/-- Enhancement factor `ℰ = 1 / √p` for the lazy simple walk with `0 < p ≤ 1 / 2`. -/
theorem enhancementFactor_simpleStepDist {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    enhancementFactor (simpleStepDist_isSymmFiniteRangeStepDist hp0 hp1) = 1 / Real.sqrt p := by
  have hρ := simpleStepDist_isSymmFiniteRangeStepDist hp0 hp1
  rw [enhancementFactor_eq_rootEnhancement hρ (simpleRootFactorization p), rootEnhancement_def,
    prod_fin_one_sub_one_one, Complex.one_re, mul_one]
  simp only [Nat.cast_one, simpleStepDist_def, one_ne_zero, ↓reduceIte, abs_one]
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Combined identity `ℰ √D = 1` for the lazy simple walk with `0 < p ≤ 1 / 2`. -/
theorem enhancementFactor_mul_sqrt_diffusionCoeff_simpleStepDist
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    enhancementFactor (simpleStepDist_isSymmFiniteRangeStepDist hp0 hp1) *
      Real.sqrt (diffusionCoeff 1 (simpleStepDist p)) = 1 := by
  have hρ := simpleStepDist_isSymmFiniteRangeStepDist hp0 hp1
  rw [enhancementFactor_mul_sqrt_diffusionCoeff hρ (simpleRootFactorization p),
    prod_fin_one_sub_one_one, Complex.one_re]

/-- Extrapolation length `ℓ = 1` for any `RootFactorization 1 (simpleStepDist p)` with
`0 < p ≤ 1 / 2`. -/
theorem extrapolationLength_simpleStepDist {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (rf : RootFactorization 1 (simpleStepDist p)) :
    extrapolationLength rf = 1 := by
  have hρ := simpleStepDist_isSymmFiniteRangeStepDist hp0 hp1
  have hc := factorialCumulant_eq_of_rootFactorization hρ rf (simpleRootFactorization p) 1
  have hl1 : extrapolationLength rf = 1 + factorialCumulant rf 1 := by
    linarith [factorialCumulant_one rf]
  have hl0 : extrapolationLength (simpleRootFactorization p) =
      1 + factorialCumulant (simpleRootFactorization p) 1 := by
    linarith [factorialCumulant_one (simpleRootFactorization p)]
  rw [hl1, hc, ← hl0, extrapolationLength_def, sum_fin_one_sub_one_zero, add_zero]

/-- First positive position probability `f_1 = 1` for the lazy simple walk. -/
theorem firstPosProb_simpleStepDist_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    firstPosProb (simpleStepDist_isSymmFiniteRangeStepDist hp0 hp1) 1 = 1 := by
  have hρ := simpleStepDist_isSymmFiniteRangeStepDist hp0 hp1
  rw [firstPosProb_one_eq hρ (simpleRootFactorization p), sum_fin_one_sub_one_zero,
    Complex.zero_re, sub_zero]

/-- Vanishing `f_k = 0` for `k ≠ 1` for the lazy simple walk. -/
theorem firstPosProb_simpleStepDist_of_ne_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    {k : ℕ} (hk : k ≠ 1) :
    firstPosProb (simpleStepDist_isSymmFiniteRangeStepDist hp0 hp1) k = 0 := by
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
  · rw [show k = 0 by omega, firstPosProb_zero]
  · exact absurd rfl hk
  · exact firstPosProb_eq_zero_of_range_lt (simpleStepDist_isSymmFiniteRangeStepDist hp0 hp1) hk1

private lemma wienerHopfDenomCoeff_simple (p : ℝ) (rf : RootFactorization 1 (simpleStepDist p)) :
    wienerHopfDenomCoeff rf 1 = -2 ∧ wienerHopfDenomCoeff rf 2 = 1 ∧
      ∀ m : ℕ, 3 ≤ m → wienerHopfDenomCoeff rf m = 0 := by
  have hS : ∀ k : ℕ, 1 ≤ k → elemSymmZero rf k = 0 := fun k hk ↦
    elemSymmZero_of_range_le rf le_rfl hk
  refine ⟨?_, ?_, fun m hm ↦ ?_⟩
  · rw [wienerHopfDenomCoeff_def, hS 1 le_rfl]; simp
  · rw [wienerHopfDenomCoeff_def, hS 2 (by omega), hS 1 le_rfl]; simp
  · rw [wienerHopfDenomCoeff_def, hS m (by omega), hS (m - 1) (by omega), hS (m - 2) (by omega)]
    simp [show 1 ≤ m by omega, show 2 ≤ m by omega]

/-- Explicit homogeneous Wiener--Hopf sequence `G_k = k + 1` for `simpleStepDist p`. -/
theorem homWienerHopfSeq_simpleStepDist (p : ℝ) (rf : RootFactorization 1 (simpleStepDist p))
    (k : ℕ) :
    homWienerHopfSeq rf k = (k : ℝ) + 1 := by
  obtain ⟨hq1, hq2, hq3⟩ := wienerHopfDenomCoeff_simple p rf
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [homWienerHopfSeq_zero]
    | succ k =>
      cases k with
      | zero =>
        rw [homWienerHopfSeq_succ, Finset.sum_range_one, Nat.sub_zero, zero_add, hq1,
          homWienerHopfSeq_zero]
        norm_num
      | succ k =>
        rw [homWienerHopfSeq_succ]
        have hsub : (∑ m ∈ Finset.range (k + 2),
            wienerHopfDenomCoeff rf (m + 1) * homWienerHopfSeq rf (k + 1 - m)) =
            ∑ m ∈ ({0, 1} : Finset ℕ),
              wienerHopfDenomCoeff rf (m + 1) * homWienerHopfSeq rf (k + 1 - m) := by
          symm
          refine Finset.sum_subset (fun m hm ↦ ?_) fun m _ hm ↦ ?_
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rw [Finset.mem_range]; rcases hm with rfl | rfl <;> omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
            rw [hq3 (m + 1) (by omega), zero_mul]
        rw [hsub, Finset.sum_pair (by omega), zero_add, hq1, hq2, Nat.sub_zero,
          show k + 1 - 1 = k by omega, ih (k + 1) (by omega), ih k (by omega)]
        push_cast; ring

/-- Constant first positive position moments `⟨H^m⟩ = 1` for the lazy simple walk. -/
theorem firstPosMoment_simpleStepDist {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (m : ℕ) :
    firstPosMoment (simpleStepDist_isSymmFiniteRangeStepDist hp0 hp1) m = 1 := by
  rw [firstPosMoment_def, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_pow, one_mul,
    firstPosProb_simpleStepDist_one hp0 hp1]

/-- Zero reduced variance `V = 0` for the lazy simple walk. -/
theorem reducedVariance_simpleStepDist {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    reducedVariance (simpleStepDist_isSymmFiniteRangeStepDist hp0 hp1) = 0 := by
  rw [reducedVariance_def, firstPosMoment_simpleStepDist hp0 hp1 2,
    firstPosMoment_simpleStepDist hp0 hp1 1]
  norm_num

/-- Zero-step probability `ρ_0 = 0` for the Pólya walk (`p = 1 / 2`). -/
theorem simpleStepDist_half_zero : simpleStepDist (1 / 2) 0 = 0 := by
  simp [simpleStepDist_def]

/-- Diffusion coefficient `D = 1 / 2` for the Pólya walk (`p = 1 / 2`). -/
theorem diffusionCoeff_polya : diffusionCoeff 1 (simpleStepDist (1 / 2)) = 1 / 2 :=
  diffusionCoeff_simpleStepDist (1 / 2)

/-- Enhancement factor `ℰ = √2` for the Pólya walk (`p = 1 / 2`). -/
theorem enhancementFactor_polya :
    enhancementFactor
        (simpleStepDist_isSymmFiniteRangeStepDist (by norm_num : (0 : ℝ) < 1 / 2) le_rfl) =
      Real.sqrt 2 := by
  rw [enhancementFactor_simpleStepDist (by norm_num : (0 : ℝ) < 1 / 2) le_rfl,
    Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div]

/-! ### Part 2: Range `K = 2` (`\ref{keq2}`, eqs. `(3.6)`--`(3.13)`) -/

/-- Explicit interior root parameter `z_1(a) = (1 + a - √((1 - a)(1 + 3 a))) / (2 a)` for the
symmetric range-`2` walk. -/
noncomputable def rangeTwoRootParam (a : ℝ) : ℝ :=
  (1 + a - Real.sqrt ((1 - a) * (1 + 3 * a))) / (2 * a)

theorem rangeTwoRootParam_def (a : ℝ) :
    rangeTwoRootParam a = (1 + a - Real.sqrt ((1 - a) * (1 + 3 * a))) / (2 * a) := by
  rfl

/-- Degeneration `rangeTwoStepDist 0 = simpleStepDist (1 / 2)` to the Pólya walk at `a = 0`. -/
theorem rangeTwoStepDist_zero_eq : rangeTwoStepDist 0 = simpleStepDist (1 / 2) := by
  ext k
  by_cases hk0 : k = 0
  · subst hk0; simp [rangeTwoStepDist_def, simpleStepDist_def]
  · by_cases hk1 : |k| = 1
    · simp [rangeTwoStepDist_def, simpleStepDist_def, hk0, hk1]
    · by_cases hk2 : |k| = 2 <;> simp [rangeTwoStepDist_def, simpleStepDist_def, hk0, hk1, hk2]

/-- Standing finite-range assumptions for `rangeTwoStepDist a` when `0 < a < 1`. -/
theorem rangeTwoStepDist_isSymmFiniteRangeStepDist {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IsSymmFiniteRangeStepDist 2 (rangeTwoStepDist a) where
  one_le_range := by omega
  nonneg k := by
    rw [rangeTwoStepDist_def]
    split_ifs <;> linarith
  support_subset k hk := by
    rw [rangeTwoStepDist_def]
    have hk1 : |k| ≠ 1 := by intro h; rw [h] at hk; norm_num at hk
    have hk2 : |k| ≠ 2 := by intro h; rw [h] at hk; norm_num at hk
    simp [hk1, hk2]
  sum_eq_one := by
    rw [Nat.cast_ofNat, sum_Icc_neg_two_two]
    simp only [rangeTwoStepDist_def]
    norm_num; ring
  symm k := by
    simp only [rangeTwoStepDist_def, abs_neg]
  pos_one := by
    simp only [rangeTwoStepDist_def, abs_one, ↓reduceIte]
    linarith
  pos_range := by
    simp only [Nat.cast_ofNat, rangeTwoStepDist_def]
    norm_num; linarith

/-- Characteristic Laurent function `ϕ(z)` for the symmetric range-`2` walk at `z ≠ 0`. -/
theorem charLaurent_rangeTwoStepDist (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    charLaurent 2 (rangeTwoStepDist a) z =
      -((z - 1) ^ 2 / (2 * z ^ 2)) * ((a : ℂ) * z ^ 2 + (1 + (a : ℂ)) * z + (a : ℂ)) := by
  rw [charLaurent_def, stepGenFun_def, Nat.cast_ofNat, sum_Icc_neg_two_two]
  simp only [rangeTwoStepDist_def]
  norm_num
  field_simp [hz]
  ring

private lemma rangeTwoRootParam_sqrt_bounds {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    1 - a < Real.sqrt ((1 - a) * (1 + 3 * a)) ∧
      Real.sqrt ((1 - a) * (1 + 3 * a)) < 1 + a := by
  have h1 : (1 - a) ^ 2 < (1 - a) * (1 + 3 * a) := by nlinarith
  have h2 : (1 - a) * (1 + 3 * a) < (1 + a) ^ 2 := by nlinarith
  constructor
  · calc 1 - a = Real.sqrt ((1 - a) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ < Real.sqrt ((1 - a) * (1 + 3 * a)) := Real.sqrt_lt_sqrt (sq_nonneg _) h1
  · calc Real.sqrt ((1 - a) * (1 + 3 * a)) < Real.sqrt ((1 + a) ^ 2) :=
        Real.sqrt_lt_sqrt (by nlinarith) h2
      _ = 1 + a := Real.sqrt_sq (by linarith)

/-- Strict positivity `0 < z_1(a)` on `0 < a < 1`. -/
theorem rangeTwoRootParam_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < rangeTwoRootParam a := by
  rw [rangeTwoRootParam_def]
  have hlt := (rangeTwoRootParam_sqrt_bounds ha0 ha1).2
  exact div_pos (by linarith) (by linarith)

/-- Strict upper bound `z_1(a) < 1` on `0 < a < 1`. -/
theorem rangeTwoRootParam_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    rangeTwoRootParam a < 1 := by
  rw [rangeTwoRootParam_def, div_lt_one (by linarith)]
  have hgt := (rangeTwoRootParam_sqrt_bounds ha0 ha1).1
  linarith

/-- Quadratic equation `a z_1^2 - (1 + a) z_1 + a = 0` satisfied by `z_1(a)` on `0 < a < 1`. -/
theorem rangeTwoRootParam_sq_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    a * rangeTwoRootParam a ^ 2 - (1 + a) * rangeTwoRootParam a + a = 0 := by
  rw [rangeTwoRootParam_def]
  set s := Real.sqrt ((1 - a) * (1 + 3 * a))
  have hsq : s ^ 2 = (1 - a) * (1 + 3 * a) := Real.sq_sqrt (by nlinarith)
  have hring : a * ((1 + a - s) / (2 * a)) ^ 2 - (1 + a) * ((1 + a - s) / (2 * a)) + a =
      (s ^ 2 - (1 - a) * (1 + 3 * a)) / (4 * a) := by
    field_simp [ha0.ne']
    ring
  rw [hring, hsq, sub_self, zero_div]

/-- Rationalized form `z_1(a) = 2 a / (1 + a + √((1 - a)(1 + 3 a)))` on `0 < a < 1`. -/
theorem rangeTwoRootParam_eq_div {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    rangeTwoRootParam a = 2 * a / (1 + a + Real.sqrt ((1 - a) * (1 + 3 * a))) := by
  rw [rangeTwoRootParam_def]
  have hpos1 : 0 < 2 * a := by linarith
  have hpos2 : 0 < 1 + a + Real.sqrt ((1 - a) * (1 + 3 * a)) := by
    have := Real.sqrt_nonneg ((1 - a) * (1 + 3 * a)); linarith
  set s := Real.sqrt ((1 - a) * (1 + 3 * a))
  have hsq : s ^ 2 = (1 - a) * (1 + 3 * a) := Real.sq_sqrt (by nlinarith)
  rw [div_eq_div_iff hpos1.ne' hpos2.ne']
  have hring : (1 + a - s) * (1 + a + s) - 2 * a * (2 * a) =
      (1 - a) * (1 + 3 * a) - s ^ 2 := by ring
  linarith [hring, hsq]

/-- Strict monotonicity of `a ↦ z_1(a)` on the open interval `(0, 1)`. -/
theorem strictMonoOn_rangeTwoRootParam : StrictMonoOn rangeTwoRootParam (Set.Ioo 0 1) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have hz₁_pos := rangeTwoRootParam_pos ha₁.1 ha₁.2
  have hz₁_lt := rangeTwoRootParam_lt_one ha₁.1 ha₁.2
  have hz₂_pos := rangeTwoRootParam_pos ha₂.1 ha₂.2
  have hz₂_lt := rangeTwoRootParam_lt_one ha₂.1 ha₂.2
  have hsum : ∀ {a : ℝ}, 0 < a → a < 1 →
      rangeTwoRootParam a + (rangeTwoRootParam a)⁻¹ = 1 + 1 / a := fun {a} ha0 ha1 ↦ by
    have hz_pos := rangeTwoRootParam_pos ha0 ha1
    have hsq := rangeTwoRootParam_sq_eq ha0 ha1
    field_simp [hz_pos.ne', ha0.ne']
    linarith
  have h1 : rangeTwoRootParam a₁ + (rangeTwoRootParam a₁)⁻¹ = 1 + 1 / a₁ := hsum ha₁.1 ha₁.2
  have h2 : rangeTwoRootParam a₂ + (rangeTwoRootParam a₂)⁻¹ = 1 + 1 / a₂ := hsum ha₂.1 ha₂.2
  have hdiff : (rangeTwoRootParam a₂ - rangeTwoRootParam a₁) *
      ((1 - rangeTwoRootParam a₁ * rangeTwoRootParam a₂) /
        (rangeTwoRootParam a₁ * rangeTwoRootParam a₂)) =
      (rangeTwoRootParam a₁ + (rangeTwoRootParam a₁)⁻¹) -
        (rangeTwoRootParam a₂ + (rangeTwoRootParam a₂)⁻¹) := by
    field_simp [hz₁_pos.ne', hz₂_pos.ne']; ring
  rw [h1, h2] at hdiff
  have hpos_rhs : 0 < 1 + 1 / a₁ - (1 + 1 / a₂) := by
    have := one_div_lt_one_div_of_lt ha₁.1 hlt
    linarith
  have hfac_pos : 0 < (1 - rangeTwoRootParam a₁ * rangeTwoRootParam a₂) /
      (rangeTwoRootParam a₁ * rangeTwoRootParam a₂) :=
    div_pos (by nlinarith) (mul_pos hz₁_pos hz₂_pos)
  rw [← hdiff] at hpos_rhs
  exact sub_pos.mp (pos_of_mul_pos_left hpos_rhs hfac_pos.le)

private lemma mem_nhdsWithin_Ioi_Ioo :
    Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin 0 (Set.Ioi 0) := by
  have hmem : Set.Iio (1 : ℝ) ∈ nhds (0 : ℝ) := isOpen_Iio.mem_nhds zero_lt_one
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Iio 1 = Set.Ioo (0 : ℝ) 1 := by
    ext x; simp [Set.mem_Ioo]
  rw [← hinter]
  exact inter_mem_nhdsWithin _ hmem

private lemma mem_nhdsWithin_Iio_Ioo :
    Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin 1 (Set.Iio 1) := by
  have hmem : Set.Ioi (0 : ℝ) ∈ nhds (1 : ℝ) := isOpen_Ioi.mem_nhds zero_lt_one
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Iio 1 = Set.Ioo (0 : ℝ) 1 := by
    ext x; simp [Set.mem_Ioo]
  rw [← hinter, Set.inter_comm]
  exact inter_mem_nhdsWithin _ hmem

/-- Right-hand limit `z_1(a) → 0` as `a → 0⁺`. -/
theorem tendsto_rangeTwoRootParam_zero :
    Tendsto rangeTwoRootParam (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let g : ℝ → ℝ := fun a ↦ 2 * a / (1 + a + Real.sqrt ((1 - a) * (1 + 3 * a)))
  have hcont : ContinuousAt g 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    norm_num
  have h0 : g 0 = 0 := by dsimp [g]; norm_num
  have hlim : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (h0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [mem_nhdsWithin_Ioi_Ioo] with a ha
  exact (rangeTwoRootParam_eq_div ha.1 ha.2).symm

/-- Left-hand limit `z_1(a) → 1` as `a → 1⁻`. -/
theorem tendsto_rangeTwoRootParam_one :
    Tendsto rangeTwoRootParam (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
  have hcont : ContinuousAt rangeTwoRootParam 1 := by
    have h : rangeTwoRootParam =
        fun a : ℝ ↦ (1 + a - Real.sqrt ((1 - a) * (1 + 3 * a))) / (2 * a) := rfl
    rw [h]
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h1 : rangeTwoRootParam 1 = 1 := by
    rw [rangeTwoRootParam_def]; norm_num
  exact (h1 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds

/-- Canonical `RootFactorization 2 (rangeTwoStepDist a)` with single root parameter `z_1(a)`. -/
noncomputable def rangeTwoRootFactorization {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    RootFactorization 2 (rangeTwoStepDist a) where
  roots _ := (rangeTwoRootParam a : ℂ)
  norm_pos _ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rangeTwoRootParam_pos ha0 ha1)]
    exact rangeTwoRootParam_pos ha0 ha1
  norm_lt_one _ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rangeTwoRootParam_pos ha0 ha1)]
    exact rangeTwoRootParam_lt_one ha0 ha1
  poly_eq := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      (Set.infinite_univ.mono fun z _ ↦ show _ = _ from ?_)
    have hz1_ne : (rangeTwoRootParam a : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (rangeTwoRootParam_pos ha0 ha1).ne'
    have hsq : (a : ℂ) * (rangeTwoRootParam a : ℂ) ^ 2 -
        (1 + (a : ℂ)) * (rangeTwoRootParam a : ℂ) + (a : ℂ) = 0 := by
      exact_mod_cast rangeTwoRootParam_sq_eq ha0 ha1
    rw [Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, prod_fin_two_sub_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Nat.cast_ofNat, rangeTwoStepDist_def]
    norm_num
    rw [charPoly_def, show 2 * 2 + 1 = 5 by norm_num, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Complex.coe_algebraMap, rangeTwoStepDist_def]
    norm_num
    field_simp [hz1_ne]
    linear_combination ((z - 1) ^ 2 * z) * hsq

@[simp]
theorem rangeTwoRootFactorization_roots {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (i : Fin (2 - 1)) :
    (rangeTwoRootFactorization ha0 ha1).roots i = (rangeTwoRootParam a : ℂ) := by
  rfl

/-- Product factorization `ϕ(z) = -(a (z - 1)^2 / (2 z^2)) (z + z_1)(z + z_1⁻¹)` for
`rangeTwoStepDist a` with `0 < a < 1` and `z ≠ 0`. -/
theorem charLaurent_rangeTwoStepDist_eq_prod {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {z : ℂ} (hz : z ≠ 0) :
    charLaurent 2 (rangeTwoStepDist a) z =
      -((a : ℂ) * (z - 1) ^ 2 / (2 * z ^ 2)) *
        ((z + (rangeTwoRootParam a : ℂ)) * (z + (rangeTwoRootParam a : ℂ)⁻¹)) := by
  have h1 := charLaurent_eq_prod₁ 2 (rangeTwoStepDist a) (rangeTwoRootFactorization ha0 ha1) hz
  rw [h1, prod_fin_two_sub_one, rangeTwoRootFactorization_roots]
  simp only [Nat.cast_ofNat, rangeTwoStepDist_def]
  norm_num
  ring

/-- Diffusion coefficient `D = (1 + 3 a) / 2` for `rangeTwoStepDist a`. -/
theorem diffusionCoeff_rangeTwoStepDist (a : ℝ) :
    diffusionCoeff 2 (rangeTwoStepDist a) = (1 + 3 * a) / 2 := by
  rw [diffusionCoeff_def, Nat.cast_ofNat, sum_Icc_neg_two_two]
  simp only [rangeTwoStepDist_def]
  norm_num; ring

/-- Enhancement factor `ℰ = √(2 z_1 / a)` for `rangeTwoStepDist a` when `0 < a < 1`. -/
theorem enhancementFactor_rangeTwoStepDist {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    enhancementFactor (rangeTwoStepDist_isSymmFiniteRangeStepDist ha0 ha1) =
      Real.sqrt (2 * rangeTwoRootParam a / a) := by
  have hρ := rangeTwoStepDist_isSymmFiniteRangeStepDist ha0 ha1
  rw [enhancementFactor_eq_rootEnhancement hρ (rangeTwoRootFactorization ha0 ha1),
    rootEnhancement_def, prod_fin_two_sub_one, rangeTwoRootFactorization_roots]
  simp only [Nat.cast_ofNat, rangeTwoStepDist_def]
  norm_num
  congr 1; ring

private lemma two_mul_rangeTwoRootParam_div_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    2 * rangeTwoRootParam a / a = 2 * (rangeTwoRootParam a - 1 / 2) ^ 2 + 3 / 2 := by
  have hsq := rangeTwoRootParam_sq_eq ha0 ha1
  field_simp [ha0.ne']
  linarith

/-- Lower bound `√(3 / 2) ≤ ℰ` for the symmetric range-`2` walk with `0 < a < 1`. -/
theorem enhancementFactor_rangeTwoStepDist_ge {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Real.sqrt (3 / 2) ≤
      enhancementFactor (rangeTwoStepDist_isSymmFiniteRangeStepDist ha0 ha1) := by
  rw [enhancementFactor_rangeTwoStepDist ha0 ha1, two_mul_rangeTwoRootParam_div_eq ha0 ha1]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (rangeTwoRootParam a - 1 / 2)])

/-- Strict upper bound `ℰ < √2` for `rangeTwoStepDist a` when `0 < a < 1`. -/
theorem enhancementFactor_rangeTwoStepDist_lt {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    enhancementFactor (rangeTwoStepDist_isSymmFiniteRangeStepDist ha0 ha1) < Real.sqrt 2 := by
  rw [enhancementFactor_rangeTwoStepDist ha0 ha1, two_mul_rangeTwoRootParam_div_eq ha0 ha1]
  have hz0 := rangeTwoRootParam_pos ha0 ha1
  have hz1 := rangeTwoRootParam_lt_one ha0 ha1
  have hlt : 2 * (rangeTwoRootParam a - 1 / 2) ^ 2 + 3 / 2 < 2 := by nlinarith
  exact Real.sqrt_lt_sqrt (by positivity) hlt

/-- Exact value `z_1(2 / 3) = 1 / 2`. -/
theorem rangeTwoRootParam_two_thirds : rangeTwoRootParam (2 / 3) = 1 / 2 := by
  rw [rangeTwoRootParam_def]
  have h : Real.sqrt ((1 - (2 / 3 : ℝ)) * (1 + 3 * (2 / 3))) = 1 := by norm_num
  rw [h]; norm_num

/-- Minimum enhancement factor `ℰ = √(3 / 2)` attained at `a = 2 / 3`. -/
theorem enhancementFactor_rangeTwoStepDist_two_thirds :
    enhancementFactor
        (rangeTwoStepDist_isSymmFiniteRangeStepDist
          (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num)) =
      Real.sqrt (3 / 2) := by
  rw [enhancementFactor_rangeTwoStepDist (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num),
    rangeTwoRootParam_two_thirds]
  norm_num

/-- Right-hand limit `√(2 z_1(a) / a) → √2` as `a → 0⁺`. -/
theorem tendsto_enhancementFactor_rangeTwoStepDist_zero :
    Tendsto (fun a : ℝ ↦ Real.sqrt (2 * rangeTwoRootParam a / a))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 2)) := by
  have hlim : Tendsto (fun a : ℝ ↦ Real.sqrt (2 * (rangeTwoRootParam a - 1 / 2) ^ 2 + 3 / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 2)) := by
    have harg : Tendsto (fun a : ℝ ↦ 2 * (rangeTwoRootParam a - 1 / 2) ^ 2 + 3 / 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
      have h := ((tendsto_rangeTwoRootParam_zero.sub_const (1 / 2 : ℝ)).pow 2).const_mul
        (2 : ℝ) |>.add_const (3 / 2 : ℝ)
      norm_num at h; exact h
    exact (Real.continuous_sqrt.continuousAt.tendsto).comp harg
  refine hlim.congr' ?_
  filter_upwards [mem_nhdsWithin_Ioi_Ioo] with a ha
  rw [two_mul_rangeTwoRootParam_div_eq ha.1 ha.2]

/-- Left-hand limit `√(2 z_1(a) / a) → √2` as `a → 1⁻`. -/
theorem tendsto_enhancementFactor_rangeTwoStepDist_one :
    Tendsto (fun a : ℝ ↦ Real.sqrt (2 * rangeTwoRootParam a / a))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.sqrt 2)) := by
  have hlim : Tendsto (fun a : ℝ ↦ Real.sqrt (2 * (rangeTwoRootParam a - 1 / 2) ^ 2 + 3 / 2))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.sqrt 2)) := by
    have harg : Tendsto (fun a : ℝ ↦ 2 * (rangeTwoRootParam a - 1 / 2) ^ 2 + 3 / 2)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 2) := by
      have h := ((tendsto_rangeTwoRootParam_one.sub_const (1 / 2 : ℝ)).pow 2).const_mul
        (2 : ℝ) |>.add_const (3 / 2 : ℝ)
      norm_num at h; exact h
    exact (Real.continuous_sqrt.continuousAt.tendsto).comp harg
  refine hlim.congr' ?_
  filter_upwards [mem_nhdsWithin_Iio_Ioo] with a ha
  rw [two_mul_rangeTwoRootParam_div_eq ha.1 ha.2]

/-- Combined identity `ℰ √D = 1 + z_1` for `rangeTwoStepDist a` with `0 < a < 1`. -/
theorem enhancementFactor_mul_sqrt_diffusionCoeff_rangeTwoStepDist
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    enhancementFactor (rangeTwoStepDist_isSymmFiniteRangeStepDist ha0 ha1) *
      Real.sqrt (diffusionCoeff 2 (rangeTwoStepDist a)) = 1 + rangeTwoRootParam a := by
  have hρ := rangeTwoStepDist_isSymmFiniteRangeStepDist ha0 ha1
  rw [enhancementFactor_mul_sqrt_diffusionCoeff hρ (rangeTwoRootFactorization ha0 ha1),
    prod_fin_two_sub_one, rangeTwoRootFactorization_roots]
  simp

/-- Extrapolation length `ℓ = (1 + 2 z_1) / (1 + z_1)` for any `RootFactorization 2` of
`rangeTwoStepDist a` with `0 < a < 1`. -/
theorem extrapolationLength_rangeTwoStepDist {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (rf : RootFactorization 2 (rangeTwoStepDist a)) :
    extrapolationLength rf = (1 + 2 * rangeTwoRootParam a) / (1 + rangeTwoRootParam a) := by
  have hρ := rangeTwoStepDist_isSymmFiniteRangeStepDist ha0 ha1
  let rf₀ := rangeTwoRootFactorization ha0 ha1
  have hc := factorialCumulant_eq_of_rootFactorization hρ rf rf₀ 1
  have hl1 : extrapolationLength rf = 1 + factorialCumulant rf 1 := by
    linarith [factorialCumulant_one rf]
  have hl0 : extrapolationLength rf₀ = 1 + factorialCumulant rf₀ 1 := by
    linarith [factorialCumulant_one rf₀]
  rw [hl1, hc, ← hl0, extrapolationLength_def, sum_fin_two_sub_one]
  dsimp only [rf₀]
  rw [rangeTwoRootFactorization_roots]
  have h1z : 1 + rangeTwoRootParam a ≠ 0 := by linarith [rangeTwoRootParam_pos ha0 ha1]
  have hre : ((rangeTwoRootParam a : ℂ) / (1 + (rangeTwoRootParam a : ℂ))).re =
      rangeTwoRootParam a / (1 + rangeTwoRootParam a) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre]
  field_simp [h1z]
  ring

/-- First positive position probability `f_1 = 1 - z_1` for `rangeTwoStepDist a`. -/
theorem firstPosProb_rangeTwoStepDist_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    firstPosProb (rangeTwoStepDist_isSymmFiniteRangeStepDist ha0 ha1) 1 =
      1 - rangeTwoRootParam a := by
  have hρ := rangeTwoStepDist_isSymmFiniteRangeStepDist ha0 ha1
  rw [firstPosProb_one_eq hρ (rangeTwoRootFactorization ha0 ha1), sum_fin_two_sub_one,
    rangeTwoRootFactorization_roots]
  simp

/-- First positive position probability `f_2 = z_1` for `rangeTwoStepDist a`. -/
theorem firstPosProb_rangeTwoStepDist_two {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    firstPosProb (rangeTwoStepDist_isSymmFiniteRangeStepDist ha0 ha1) 2 =
      rangeTwoRootParam a := by
  have hρ := rangeTwoStepDist_isSymmFiniteRangeStepDist ha0 ha1
  rw [firstPosProb_range_eq_prod hρ (rangeTwoRootFactorization ha0 ha1), prod_fin_two_sub_one,
    rangeTwoRootFactorization_roots]
  simp

private lemma wienerHopfDenomCoeff_rangeTwo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    let rf := rangeTwoRootFactorization ha0 ha1
    wienerHopfDenomCoeff rf 1 = rangeTwoRootParam a - 2 ∧
      wienerHopfDenomCoeff rf 2 = 1 - 2 * rangeTwoRootParam a ∧
      wienerHopfDenomCoeff rf 3 = rangeTwoRootParam a ∧
      ∀ m : ℕ, 4 ≤ m → wienerHopfDenomCoeff rf m = 0 := by
  let rf := rangeTwoRootFactorization ha0 ha1
  have hS1 : elemSymmZero rf 1 = rangeTwoRootParam a := by
    rw [elemSymmZero_def, Finset.powersetCard_one, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]
    rw [sum_fin_two_sub_one]
    dsimp only [rf]
    rw [rangeTwoRootFactorization_roots, Complex.ofReal_re]
  have hS_ge : ∀ k : ℕ, 2 ≤ k → elemSymmZero rf k = 0 := fun k hk ↦
    elemSymmZero_of_range_le rf (by omega) hk
  refine ⟨?_, ?_, ?_, fun m hm ↦ ?_⟩
  · rw [wienerHopfDenomCoeff_def, hS1]; simp
  · rw [wienerHopfDenomCoeff_def, hS_ge 2 le_rfl, hS1]; simp; ring
  · rw [wienerHopfDenomCoeff_def, hS_ge 3 (by omega), hS_ge 2 le_rfl, hS1]; simp
  · rw [wienerHopfDenomCoeff_def, hS_ge m (by omega), hS_ge (m - 1) (by omega),
      hS_ge (m - 2) (by omega)]
    simp [show 1 ≤ m by omega, show 2 ≤ m by omega]

/-- Explicit homogeneous Wiener--Hopf sequence `G_k` for `rangeTwoStepDist a` with
`0 < a < 1`. -/
theorem homWienerHopfSeq_rangeTwoStepDist {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (rf : RootFactorization 2 (rangeTwoStepDist a)) (k : ℕ) :
    homWienerHopfSeq rf k =
      ((k : ℝ) + (1 + 2 * rangeTwoRootParam a) / (1 + rangeTwoRootParam a)) /
          (1 + rangeTwoRootParam a) +
        (-1 : ℝ) ^ k * rangeTwoRootParam a ^ (k + 2) / (1 + rangeTwoRootParam a) ^ 2 := by
  have hρ := rangeTwoStepDist_isSymmFiniteRangeStepDist ha0 ha1
  let rf₀ := rangeTwoRootFactorization ha0 ha1
  rw [homWienerHopfSeq_eq_of_rootFactorization hρ rf rf₀ k]
  obtain ⟨hq1, hq2, hq3, hq4⟩ := wienerHopfDenomCoeff_rangeTwo ha0 ha1
  have h1z : 1 + rangeTwoRootParam a ≠ 0 := by linarith [rangeTwoRootParam_pos ha0 ha1]
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      rw [homWienerHopfSeq_zero]
      push_cast; field_simp [h1z]; ring
    | succ k =>
      cases k with
      | zero =>
        rw [homWienerHopfSeq_succ, Finset.sum_range_one, zero_add, Nat.sub_zero, hq1,
          homWienerHopfSeq_zero]
        push_cast; field_simp [h1z]; ring
      | succ k =>
        cases k with
        | zero =>
          rw [homWienerHopfSeq_succ, Finset.sum_range_succ, Finset.sum_range_one, zero_add,
            show (0 + 1 : ℕ) + 1 = 2 by norm_num, hq1, hq2, Nat.sub_zero, Nat.sub_self,
            homWienerHopfSeq_zero, ih 1 (by omega)]
          push_cast; field_simp [h1z]; ring
        | succ k =>
          rw [homWienerHopfSeq_succ]
          have hsub : (∑ m ∈ Finset.range (k + 3),
              wienerHopfDenomCoeff rf₀ (m + 1) * homWienerHopfSeq rf₀ (k + 2 - m)) =
              ∑ m ∈ ({0, 1, 2} : Finset ℕ),
                wienerHopfDenomCoeff rf₀ (m + 1) * homWienerHopfSeq rf₀ (k + 2 - m) := by
            symm
            refine Finset.sum_subset (fun m hm ↦ ?_) fun m _ hm ↦ ?_
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rw [Finset.mem_range]; rcases hm with rfl | rfl | rfl <;> omega
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
              rw [hq4 (m + 1) (by omega), zero_mul]
          rw [hsub, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_singleton, zero_add, show (1 + 1 : ℕ) = 2 by norm_num,
            show (2 + 1 : ℕ) = 3 by norm_num, hq1, hq2, hq3, Nat.sub_zero,
            show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
            ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
          push_cast
          have hp1 : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by ring
          have hp2 : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by ring
          have hp3 : (-1 : ℝ) ^ (k + 3) = -((-1 : ℝ) ^ k) := by ring
          rw [hp1, hp2, hp3]
          field_simp [h1z]
          ring

/-- First moment `⟨H⟩ = 1 + z_1` for `rangeTwoStepDist a` when `0 < a < 1`. -/
theorem firstPosMoment_rangeTwoStepDist_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    firstPosMoment (rangeTwoStepDist_isSymmFiniteRangeStepDist ha0 ha1) 1 =
      1 + rangeTwoRootParam a := by
  rw [firstPosMoment_one, enhancementFactor_mul_sqrt_diffusionCoeff_rangeTwoStepDist ha0 ha1]

/-- Second moment `⟨H^2⟩ = 1 + 3 z_1` for `rangeTwoStepDist a` when `0 < a < 1`. -/
theorem firstPosMoment_rangeTwoStepDist_two {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    firstPosMoment (rangeTwoStepDist_isSymmFiniteRangeStepDist ha0 ha1) 2 =
      1 + 3 * rangeTwoRootParam a := by
  have hρ := rangeTwoStepDist_isSymmFiniteRangeStepDist ha0 ha1
  rw [firstPosMoment_two_eq_extrap hρ (rangeTwoRootFactorization ha0 ha1),
    enhancementFactor_mul_sqrt_diffusionCoeff_rangeTwoStepDist ha0 ha1,
    extrapolationLength_rangeTwoStepDist ha0 ha1]
  have h1z : 1 + rangeTwoRootParam a ≠ 0 := by linarith [rangeTwoRootParam_pos ha0 ha1]
  field_simp [h1z]
  ring

/-- Reduced variance `V = z_1 (1 - z_1) / (1 + z_1)^2` for `rangeTwoStepDist a` when
`0 < a < 1`. -/
theorem reducedVariance_rangeTwoStepDist {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    reducedVariance (rangeTwoStepDist_isSymmFiniteRangeStepDist ha0 ha1) =
      rangeTwoRootParam a * (1 - rangeTwoRootParam a) / (1 + rangeTwoRootParam a) ^ 2 := by
  rw [reducedVariance_def, firstPosMoment_rangeTwoStepDist_one ha0 ha1,
    firstPosMoment_rangeTwoStepDist_two ha0 ha1]
  have h1z : 1 + rangeTwoRootParam a ≠ 0 := by linarith [rangeTwoRootParam_pos ha0 ha1]
  field_simp [h1z]
  ring

/-- Strict positivity `0 < V` of the reduced variance for `0 < a < 1`. -/
theorem reducedVariance_rangeTwoStepDist_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < reducedVariance (rangeTwoStepDist_isSymmFiniteRangeStepDist ha0 ha1) := by
  rw [reducedVariance_rangeTwoStepDist ha0 ha1]
  have hz0 := rangeTwoRootParam_pos ha0 ha1
  have hz1 := rangeTwoRootParam_lt_one ha0 ha1
  positivity

/-- Sharp upper bound `V ≤ 1 / 8` for `rangeTwoStepDist a` when `0 < a < 1`. -/
theorem reducedVariance_rangeTwoStepDist_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    reducedVariance (rangeTwoStepDist_isSymmFiniteRangeStepDist ha0 ha1) ≤ 1 / 8 := by
  have hz0 := rangeTwoRootParam_pos ha0 ha1
  rw [reducedVariance_rangeTwoStepDist ha0 ha1, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (3 * rangeTwoRootParam a - 1)]

/-- Exact value `z_1(3 / 7) = 1 / 3`. -/
theorem rangeTwoRootParam_three_sevenths : rangeTwoRootParam (3 / 7) = 1 / 3 := by
  rw [rangeTwoRootParam_def,
    show (1 - (3 / 7 : ℝ)) * (1 + 3 * (3 / 7)) = (8 / 7) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- Maximum reduced variance `V = 1 / 8` attained at `a = 3 / 7`. -/
theorem reducedVariance_rangeTwoStepDist_three_sevenths :
    reducedVariance
        (rangeTwoStepDist_isSymmFiniteRangeStepDist
          (by norm_num : (0 : ℝ) < 3 / 7) (by norm_num)) =
      1 / 8 := by
  rw [reducedVariance_rangeTwoStepDist (by norm_num : (0 : ℝ) < 3 / 7) (by norm_num),
    rangeTwoRootParam_three_sevenths]
  norm_num

/-- Right-hand limit `z_1(a) (1 - z_1(a)) / (1 + z_1(a))^2 → 0` as `a → 0⁺`. -/
theorem tendsto_reducedVariance_rangeTwoStepDist_zero :
    Tendsto
      (fun a : ℝ ↦
        rangeTwoRootParam a * (1 - rangeTwoRootParam a) / (1 + rangeTwoRootParam a) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h := (tendsto_rangeTwoRootParam_zero.mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_rangeTwoRootParam_zero)).div
    (((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_rangeTwoRootParam_zero).pow 2) (by norm_num)
  norm_num at h
  exact h

/-- Left-hand limit `z_1(a) (1 - z_1(a)) / (1 + z_1(a))^2 → 0` as `a → 1⁻`. -/
theorem tendsto_reducedVariance_rangeTwoStepDist_one :
    Tendsto
      (fun a : ℝ ↦
        rangeTwoRootParam a * (1 - rangeTwoRootParam a) / (1 + rangeTwoRootParam a) ^ 2)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have h := (tendsto_rangeTwoRootParam_one.mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_rangeTwoRootParam_one)).div
    (((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_rangeTwoRootParam_one).pow 2) (by norm_num)
  norm_num at h
  exact h

end

end Papers.arxiv_2510_17329
