module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingxing Xu, Minjia Shi, Patrick Sole, "The
   covering radius of Butson Hadamard codes for the homogeneous metric", arXiv:2508.12859,
   https://arxiv.org/abs/2508.12859. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_12859/README.md.
-/

public import Papers.arxiv_2508_12859.LowerBound
public import Papers.arxiv_2508_12859.UpperBound

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Examples, Table 1, and Non-Vacuity Witnesses

This module formalizes Examples 1–4 and Table 1 from Xu, Shi, and Sole, *"The covering radius of
Butson Hadamard codes for the homogeneous metric"* (`arXiv:2508.12859`), together with explicit
non-degenerate joint-hypothesis witnesses for the main theorems.

## Main definitions

* `Papers.arxiv_2508_12859.example1Matrix`: the dephased `BH(4, 8)` matrix of Example 1
  (`main.tex:100–108`).
* `Papers.arxiv_2508_12859.example2BentVec`: the explicit bent vector `(1, 1, 1, -1)` for
  `F_4 ∈ BH(4, 4)` witnessing sharpness of Theorem 3 in Example 2 (`main.tex:174–182`).

## Main results

* `Papers.arxiv_2508_12859.example1_isButsonHadamard` and
  `Papers.arxiv_2508_12859.example1_butsonLog`: Example 1 (`main.tex:100–108`).
* `Papers.arxiv_2508_12859.example2_coveringRadius_eq_two`: Example 2 (`main.tex:174–182`),
  establishing `r(C_{F_4}) = 2` under the `[HY]` scaling `λ = 1`, attaining Theorem 3.
* `Papers.arxiv_2508_12859.example3_butsonLog` and
  `Papers.arxiv_2508_12859.example3_strength_two`: Example 3 (`main.tex:224–254`).
* `Papers.arxiv_2508_12859.table1_row1_exact` through
  `Papers.arxiv_2508_12859.table1_row5_exact`: exact `φ(p)`-scaled homogeneous covering radii
  `(2, 3, 15, 15, 95)` and repaired Theorem 5 upper bounds `(2, 4, 15, 17, 95)` for all five rows
  of Table 1 (`\label{table:4}`, `main.tex:301–319`), with explicit witnesses distinguishing the
  exact values from the printed `(p - 1) * r_H` entries `(1, 2, 10, 12)`.
* `Papers.arxiv_2508_12859.nonvacuity_section3` and
  `Papers.arxiv_2508_12859.nonvacuity_section4`: unconditional non-degenerate joint-hypothesis
  witnesses for all headline theorems in Sections 3 and 4.
-/

open scoped Matrix Kronecker

namespace Papers.arxiv_2508_12859

public section

/-! ### 1. Example 1 (`main.tex:100–108`) -/

/-- The `4 × 4` Butson Hadamard matrix `H ∈ BH(4, 8)` of Example 1 (`main.tex:100–108`), with
entries `H_{i,j} = ζ_8^{2 i j}`. -/
noncomputable def example1Matrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ Complex.zetaRoot 8 ^ (2 * i.val * j.val)

private lemma zetaRoot_eight_pow_two_mul (k : ℕ) :
    Complex.zetaRoot 8 ^ (2 * k) = Complex.zetaRoot 4 ^ k := by
  rw [Complex.zetaRoot_def, Complex.zetaRoot_def, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Example 1 (`main.tex:100–108`): `example1Matrix` belongs to `BH(4, 8)`. -/
theorem example1_isButsonHadamard : IsButsonHadamard 8 example1Matrix := by
  have hF4 := (Matrix.isButsonHadamard_fourierButsonMatrix 4).reindex
    (ZMod.finEquiv 4).symm.toEquiv (ZMod.finEquiv 4).symm.toEquiv
  have h8 := hF4.dvd_phase (by norm_num : 0 < 8) (by decide : 4 ∣ 8)
  have heq : Matrix.reindex (ZMod.finEquiv 4).symm.toEquiv (ZMod.finEquiv 4).symm.toEquiv
      (Matrix.fourierButsonMatrix 4) = example1Matrix := by
    ext i j
    have hi : (ZMod.finEquiv 4) i = (i.val : ZMod 4) := by fin_cases i <;> decide
    have hj : (ZMod.finEquiv 4) j = (j.val : ZMod 4) := by fin_cases j <;> decide
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, example1Matrix, Matrix.of_apply,
      mul_assoc, zetaRoot_eight_pow_two_mul, Matrix.fourierButsonMatrix_apply,
      Complex.zetaRoot_pow_nat_eq_stdAddChar, Nat.cast_mul]
    change ZMod.stdAddChar ((ZMod.finEquiv 4 i) * (ZMod.finEquiv 4 j)) = _
    rw [hi, hj]
  rwa [heq] at h8

/-- Example 1 (`main.tex:110`): `example1Matrix` is dephased at index `0`. -/
theorem example1_isDephased : Matrix.IsDephasedAt (0 : Fin 4) example1Matrix := by
  rw [Matrix.isDephasedAt_iff]
  constructor <;> intro k <;> simp [example1Matrix]

/-- Example 1 (`main.tex:102–107`): the logarithmic form `L(H)` over `ZMod 8` equals
`[[0, 0, 0, 0], [0, 2, 4, 6], [0, 4, 0, 4], [0, 6, 4, 2]]`. -/
theorem example1_butsonLog :
    Matrix.butsonLog 8 example1Matrix =
      Matrix.of ![![(0 : ZMod 8), 0, 0, 0],
                  ![0, 2, 4, 6],
                  ![0, 4, 0, 4],
                  ![0, 6, 4, 2]] := by
  ext i j
  simp only [Matrix.butsonLog_apply, example1Matrix, Matrix.of_apply,
    Complex.zetaRoot_pow_nat_eq_stdAddChar, Complex.rootLog_stdAddChar]
  fin_cases i <;> fin_cases j <;> decide

/-! ### 2. Example 2 (`main.tex:174–182`) -/

/-- Exact codeword membership characterization for `C_{F_q}` over `ZMod q`. -/
theorem mem_butsonCode_fourier_iff {q : ℕ} [NeZero q] (c : ZMod q → ZMod q) :
    c ∈ butsonCode q (Matrix.fourierButsonMatrix q) ↔
      ∃ r α : ZMod q, c = fun j ↦ r * j + α := by
  rw [mem_butsonCode]
  constructor
  · rintro ⟨r, α, rfl⟩
    refine ⟨r, α, ?_⟩
    ext j
    simp [Matrix.butsonLog_apply, Matrix.fourierButsonMatrix_apply, Complex.rootLog_stdAddChar]
  · rintro ⟨r, α, rfl⟩
    refine ⟨r, α, ?_⟩
    ext j
    simp [Matrix.butsonLog_apply, Matrix.fourierButsonMatrix_apply, Complex.rootLog_stdAddChar]

/-- Exact codeword membership characterization for `C_{F_q ⊗ F_q}` over `ZMod q`. -/
theorem mem_butsonCode_fourierKronecker_iff {q : ℕ} [NeZero q]
    (c : ZMod q × ZMod q → ZMod q) :
    c ∈ butsonCode q (Matrix.fourierButsonMatrix q ⊗ₖ Matrix.fourierButsonMatrix q) ↔
      ∃ r₁ r₂ α : ZMod q, c = fun j ↦ r₁ * j.1 + r₂ * j.2 + α := by
  rw [mem_butsonCode]
  constructor
  · rintro ⟨⟨r₁, r₂⟩, α, rfl⟩
    refine ⟨r₁, r₂, α, ?_⟩
    ext ⟨j₁, j₂⟩
    simp [Matrix.butsonLog_apply, Matrix.kroneckerMap_apply, Matrix.fourierButsonMatrix_apply,
      ← AddChar.map_add_eq_mul, Complex.rootLog_stdAddChar]
  · rintro ⟨r₁, r₂, α, rfl⟩
    refine ⟨(r₁, r₂), α, ?_⟩
    ext ⟨j₁, j₂⟩
    simp [Matrix.butsonLog_apply, Matrix.kroneckerMap_apply, Matrix.fourierButsonMatrix_apply,
      ← AddChar.map_add_eq_mul, Complex.rootLog_stdAddChar]

/-- Example 2 (`main.tex:175–180`): logarithmic matrix of `F_4 ∈ BH(4, 4)` and cardinality
`|C_{F_4}| = 16`. -/
theorem example2_butsonLog_and_ncard :
    (∀ i j : ZMod 4, Matrix.butsonLog 4 (Matrix.fourierButsonMatrix 4) i j = i * j) ∧
      (butsonCode 4 (Matrix.fourierButsonMatrix 4)).ncard = 16 := by
  refine ⟨fun i j ↦ ?_, ?_⟩
  · simp [Matrix.butsonLog_apply, Matrix.fourierButsonMatrix_apply, Complex.rootLog_stdAddChar]
  · rw [ncard_butsonCode_eq (Matrix.isButsonHadamard_fourierButsonMatrix 4), ZMod.card]

/-- Explicit bent vector `v = (1, 1, 1, -1)` for `F_4 ∈ BH(4, 4)` witnessing sharpness of
Theorem 3 in Example 2 (`main.tex:174–182`). -/
def example2BentVec : ZMod 4 → ℂ := fun j ↦ if j = 3 then -1 else 1

private lemma zetaRoot_four_eq_I : Complex.zetaRoot 4 = Complex.I := by
  rw [Complex.zetaRoot_def,
    show (2 * (Real.pi : ℂ) * Complex.I / (4 : ℕ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma fourier4_apply (i j : ZMod 4) :
    Matrix.fourierButsonMatrix 4 i j = Complex.I ^ (i * j).val := by
  conv_lhs =>
    rw [Matrix.fourierButsonMatrix_apply, ← ZMod.natCast_zmod_val (i * j),
      ← Complex.zetaRoot_pow_nat_eq_stdAddChar, zetaRoot_four_eq_I]

/-- Example 2: `example2BentVec = (1, 1, 1, -1)` is an `F_4`-bent vector in `⟨ζ_4⟩^4`. -/
theorem example2BentVec_isBentVector :
    IsBentVector 4 (Matrix.fourierButsonMatrix 4) example2BentVec := by
  refine ⟨Matrix.isButsonHadamard_fourierButsonMatrix 4, fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;> norm_num [example2BentVec]
  · have hsum : Matrix.mulVec (Matrix.fourierButsonMatrix 4) example2BentVec i =
        Complex.I ^ (i * 0).val * 1 + Complex.I ^ (i * 1).val * 1 +
          Complex.I ^ (i * 2).val * 1 + Complex.I ^ (i * 3).val * (-1) := by
      simp only [Matrix.mulVec, dotProduct, fourier4_apply, example2BentVec]
      rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        (by decide : (0 : ZMod 4) ≠ 1), (by decide : (0 : ZMod 4) ≠ 2),
        (by decide : (0 : ZMod 4) ≠ 3), (by decide : (1 : ZMod 4) ≠ 2),
        (by decide : (1 : ZMod 4) ≠ 3), (by decide : (2 : ZMod 4) ≠ 3), or_self,
        not_false_eq_true, ↓reduceIte]
      ring
    rw [hsum, ZMod.card, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    fin_cases i
    · change ‖Complex.I ^ 0 * 1 + Complex.I ^ 0 * 1 + Complex.I ^ 0 * 1 +
        Complex.I ^ 0 * (-1)‖ = 2
      norm_num
    · have hpow : Complex.I ^ 2 = -1 := Complex.I_sq
      have hpow3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      change ‖Complex.I ^ 0 * 1 + Complex.I ^ 1 * 1 + Complex.I ^ 2 * 1 +
        Complex.I ^ 3 * (-1)‖ = 2
      rw [pow_zero, pow_one, hpow, hpow3]
      have : (1 : ℂ) * 1 + Complex.I * 1 + (-1) * 1 + (-Complex.I) * (-1) = 2 * Complex.I := by
        ring
      rw [this, norm_mul, Complex.norm_I, mul_one]
      norm_num
    · have hpow : Complex.I ^ 2 = -1 := Complex.I_sq
      change ‖Complex.I ^ 0 * 1 + Complex.I ^ 2 * 1 + Complex.I ^ 0 * 1 +
        Complex.I ^ 2 * (-1)‖ = 2
      rw [pow_zero, hpow]
      norm_num
    · have hpow : Complex.I ^ 2 = -1 := Complex.I_sq
      have hpow3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      change ‖Complex.I ^ 0 * 1 + Complex.I ^ 3 * 1 + Complex.I ^ 2 * 1 +
        Complex.I ^ 1 * (-1)‖ = 2
      rw [pow_zero, pow_one, hpow, hpow3]
      have : (1 : ℂ) * 1 + (-Complex.I) * 1 + (-1) * 1 + Complex.I * (-1) = -(2 * Complex.I) := by
        ring
      rw [this, norm_neg, norm_mul, Complex.norm_I, mul_one]
      norm_num

private def wt4 (x : ZMod 4) : ℕ :=
  if x = 0 then 0 else if x = 2 then 2 else 1

private lemma homogeneousWeight_four_one (x : ZMod 4) :
    homogeneousWeight 4 1 x = (wt4 x : ℝ) := by
  have hmu4 : ArithmeticFunction.moebius 4 = 0 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two
      (by norm_num)]
    simp
  have hmu2 : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have hphi2 : Nat.totient 2 = 1 := by decide
  have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by revert x; decide
  rcases hcases with rfl | rfl | rfl | rfl
  · simp [wt4]
  · rw [homogeneousWeight_eq_of_ne_zero (by norm_num)]
    have hd : 4 / Nat.gcd 4 (1 : ZMod 4).val = 4 := by decide
    rw [hd, hmu4, show wt4 1 = 1 by decide]
    norm_num
  · rw [homogeneousWeight_eq_of_ne_zero (by norm_num)]
    have hd : 4 / Nat.gcd 4 (2 : ZMod 4).val = 2 := by decide
    rw [hd, hmu2, hphi2, show wt4 2 = 2 by decide]
    norm_num
  · rw [homogeneousWeight_eq_of_ne_zero (by norm_num)]
    have hd : 4 / Nat.gcd 4 (3 : ZMod 4).val = 4 := by decide
    rw [hd, hmu4, show wt4 3 = 1 by decide]
    norm_num

private lemma exists_zmod4_affine_dist_le_two (a b c : ZMod 4) :
    ∃ r α : ZMod 4,
      wt4 (0 - α) + wt4 (a - (r + α)) + wt4 (b - (2 * r + α)) + wt4 (c - (3 * r + α)) ≤ 2 := by
  revert a b c
  decide

/-- **Example 2** (`main.tex:174–182`): under the `[HY]` homogeneous weight on `ZMod 4` (`λ = 1`),
the Butson Hadamard code `C_{F_4}` has covering radius exactly `2`, attaining the lower bound
`(2^1 - 2^0) * (4 - √4) = 2` of Theorem 3. -/
theorem example2_coveringRadius_eq_two :
    homogeneousCoveringRadius 4 1 (butsonCode 4 (Matrix.fourierButsonMatrix 4)) = 2 := by
  have hlow : (2 : ℝ) ≤
      homogeneousCoveringRadius 4 1 (butsonCode 4 (Matrix.fourierButsonMatrix 4)) := by
    have h := coveringRadius_butsonCode_primePow_ge_of_isBentVector Nat.prime_two
      (by decide : 2 ≤ 2) example2BentVec_isBentVector
    change ((2 : ℝ) ^ (2 - 1) - (2 : ℝ) ^ (2 - 2)) *
        ((Fintype.card (ZMod 4) : ℝ) - Real.sqrt (Fintype.card (ZMod 4))) ≤
      homogeneousCoveringRadius 4 ((2 : ℝ) ^ (2 - 1) - (2 : ℝ) ^ (2 - 2))
        (butsonCode 4 (Matrix.fourierButsonMatrix 4)) at h
    rw [ZMod.card] at h
    have hlam : ((2 : ℝ) ^ (2 - 1) - (2 : ℝ) ^ (2 - 2)) = 1 := by norm_num
    have hsqrt : Real.sqrt (4 : ℕ) = 2 := by
      rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hlam, hsqrt] at h
    push_cast at h
    linarith
  have hup :
      homogeneousCoveringRadius 4 1 (butsonCode 4 (Matrix.fourierButsonMatrix 4)) ≤ 2 := by
    rw [homogeneousCoveringRadius_le_iff 1 (butsonCode_nonempty 4 (Matrix.fourierButsonMatrix 4))]
    intro v
    obtain ⟨r, α, hle⟩ := exists_zmod4_affine_dist_le_two
      (v 1 - v 0) (v 2 - v 0) (v 3 - v 0)
    refine ⟨fun j ↦ r * j + (α + v 0),
      (mem_butsonCode_fourier_iff _).mpr ⟨r, α + v 0, rfl⟩, ?_⟩
    rw [homogeneousDist_eq_vecHomogeneousWeight, vecHomogeneousWeight_eq_sum]
    simp_rw [Pi.sub_apply, homogeneousWeight_four_one]
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      (by decide : (0 : ZMod 4) ≠ 1), (by decide : (0 : ZMod 4) ≠ 2),
      (by decide : (0 : ZMod 4) ≠ 3), (by decide : (1 : ZMod 4) ≠ 2),
      (by decide : (1 : ZMod 4) ≠ 3), (by decide : (2 : ZMod 4) ≠ 3), or_self,
      not_false_eq_true]
    have h0 : v 0 - (r * 0 + (α + v 0)) = 0 - α := by ring
    have h1 : v 1 - (r * 1 + (α + v 0)) = (v 1 - v 0) - (r + α) := by ring
    have h2 : v 2 - (r * 2 + (α + v 0)) = (v 2 - v 0) - (2 * r + α) := by ring
    have h3 : v 3 - (r * 3 + (α + v 0)) = (v 3 - v 0) - (3 * r + α) := by ring
    rw [h0, h1, h2, h3]
    have hle_r : ((wt4 (0 - α) + wt4 (v 1 - v 0 - (r + α)) + wt4 (v 2 - v 0 - (2 * r + α)) +
        wt4 (v 3 - v 0 - (3 * r + α)) : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hle
    push_cast at hle_r
    linarith
  exact le_antisymm hup hlow

/-! ### 3. Example 3 (`main.tex:224–254`) -/

/-- Index bijection `Fin 9 ≃ ZMod 3 × ZMod 3` in row-major order matching `main.tex:244–252`. -/
def fin9EquivZMod3Prod : Fin 9 ≃ ZMod 3 × ZMod 3 where
  toFun k := (((k.val / 3 : ℕ) : ZMod 3), ((k.val % 3 : ℕ) : ZMod 3))
  invFun p := ⟨3 * p.1.val + p.2.val, by
    have h1 := p.1.val_lt
    have h2 := p.2.val_lt
    omega⟩
  left_inv k := by fin_cases k <;> decide
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

/-- Example 3 (`main.tex:244–252`): the explicit `9 × 9` logarithmic matrix of `F_3 ⊗ F_3` over
`ZMod 3`. -/
def example3LogMatrix : Matrix (Fin 9) (Fin 9) (ZMod 3) :=
  Matrix.of
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 2, 0, 1, 2, 0, 1, 2],
      ![0, 2, 1, 0, 2, 1, 0, 2, 1],
      ![0, 0, 0, 1, 1, 1, 2, 2, 2],
      ![0, 1, 2, 1, 2, 0, 2, 0, 1],
      ![0, 2, 1, 1, 0, 2, 2, 1, 0],
      ![0, 0, 0, 2, 2, 2, 1, 1, 1],
      ![0, 1, 2, 2, 0, 1, 1, 2, 0],
      ![0, 2, 1, 2, 1, 0, 1, 0, 2]]

/-- Example 3 (`main.tex:244–253`): `L(F_3 ⊗ F_3)` matches the explicit `9 × 9` matrix entrywise
under `fin9EquivZMod3Prod`, and `C_{F_3 ⊗ F_3}` has strength `2` and cardinality `27`. -/
theorem example3_butsonLog_and_strength_two :
    (∀ i j : Fin 9,
      Matrix.butsonLog 3 (Matrix.fourierButsonMatrix 3 ⊗ₖ Matrix.fourierButsonMatrix 3)
        (fin9EquivZMod3Prod i) (fin9EquivZMod3Prod j) = example3LogMatrix i j) ∧
      IsStrengthTwoCode
        (butsonCode 3 (Matrix.fourierButsonMatrix 3 ⊗ₖ Matrix.fourierButsonMatrix 3)) ∧
      HasStrength 2
        (butsonCode 3 (Matrix.fourierButsonMatrix 3 ⊗ₖ Matrix.fourierButsonMatrix 3)) ∧
      (butsonCode 3 (Matrix.fourierButsonMatrix 3 ⊗ₖ Matrix.fourierButsonMatrix 3)).ncard =
        27 := by
  refine ⟨fun i j ↦ ?_,
    isStrengthTwoCode_butsonCode_fourierKronecker Nat.prime_three,
    hasStrength_two_butsonCode_fourierKronecker Nat.prime_three, ?_⟩
  · simp only [Matrix.butsonLog_apply, Matrix.kroneckerMap_apply, Matrix.fourierButsonMatrix_apply,
      ← AddChar.map_add_eq_mul, Complex.rootLog_stdAddChar]
    fin_cases i <;> fin_cases j <;> decide
  · rw [ncard_butsonCode_eq fourierKronecker_isButsonHadamard, Fintype.card_prod, ZMod.card]

/-! ### 4. Example 4 and Table 1 (`\label{table:4}`, `main.tex:301–319`) -/

private lemma card_agree_zmod3_quad_le (c : ZMod 3) :
    ((Finset.univ : Finset (ZMod 3 × ZMod 3)).filter fun q ↦ q.1 ^ 2 + q.2 ^ 2 = c).card ≤ 4 := by
  revert c
  decide

private lemma card_agree_zmod5_sq_le (c : ZMod 5) :
    ((Finset.univ : Finset (ZMod 5)).filter fun a ↦ a ^ 2 = c).card ≤ 2 := by
  revert c
  decide

private lemma card_agree_zmod5_quad_le (c : ZMod 5) :
    ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter
      fun q ↦ q.1 ^ 2 - 2 * q.2 ^ 2 = c).card ≤ 6 := by
  revert c
  decide

private lemma hammingDist_eq_card_sub_agree {ι α : Type*} [Fintype ι] [DecidableEq α]
    (x y : ι → α) :
    hammingDist x y + (Finset.univ.filter fun i : ι ↦ x i = y i).card = Fintype.card ι := by
  classical
  have hdisj : Disjoint (Finset.univ.filter fun i : ι ↦ x i ≠ y i)
      (Finset.univ.filter fun i : ι ↦ x i = y i) := by
    rw [Finset.disjoint_filter]
    intro i _ hne heq
    exact hne heq
  have hunion : (Finset.univ.filter fun i : ι ↦ x i ≠ y i) ∪
      (Finset.univ.filter fun i : ι ↦ x i = y i) = Finset.univ := by
    ext i
    by_cases h : x i = y i <;> simp [h]
  rw [hammingDist, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

/-- **Table 1, Row 1** (`p = 2, n = 4, H = F_2 ⊗ F_2`, `main.tex:311`): repaired Theorem 5 upper
bound is `2`, exact `φ(2)`-scaled homogeneous covering radius is `2`, and `2 ≠ 1` (the printed
Table 1 value `(p - 1) * r_H = 1`). -/
theorem table1_row1_exact :
    let H := Matrix.fourierButsonMatrix 2 ⊗ₖ Matrix.fourierButsonMatrix 2
    (Fintype.card (ZMod 2 × ZMod 2) : ℝ) * ((2 : ℝ) - 1) -
        (Nat.ceil ((Fintype.card (ZMod 2 × ZMod 2) : ℝ) *
          Real.sqrt ((2 : ℝ) / ((butsonCode 2 H).ncard : ℝ))) : ℝ) = 2 ∧
      homogeneousCoveringRadius 2 (Nat.totient 2 : ℝ) (butsonCode 2 H) = 2 ∧
      homogeneousCoveringRadius 2 (Nat.totient 2 : ℝ) (butsonCode 2 H) ≠ 1 := by
  intro H
  obtain ⟨_, _, _, _, hcard, hrad, _⟩ := theorem_five_literal_counterexample
  have hbound : (Fintype.card (ZMod 2 × ZMod 2) : ℝ) * ((2 : ℝ) - 1) -
      (Nat.ceil ((Fintype.card (ZMod 2 × ZMod 2) : ℝ) *
        Real.sqrt ((2 : ℝ) / ((butsonCode 2 H).ncard : ℝ))) : ℝ) = 2 := by
    rw [hcard, Fintype.card_prod, ZMod.card]
    push_cast
    rw [show (2 : ℝ) / (8 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hceil : Nat.ceil ((4 : ℝ) * (1 / 2 : ℝ)) = 2 := by norm_num
    rw [hceil]
    norm_num
  exact ⟨hbound, hrad, by rw [hrad]; norm_num⟩

/-- **Table 1, Row 2** (`p = 3, n = 3, H = F_3`, `main.tex:312`): repaired Theorem 5 upper bound
is `4`, exact `φ(3)`-scaled homogeneous covering radius is `3`, and `3 ≠ 2` (the printed Table 1
value `(p - 1) * r_H = 2`). -/
theorem table1_row2_exact :
    let H := Matrix.fourierButsonMatrix 3
    (Fintype.card (ZMod 3) : ℝ) * ((3 : ℝ) - 1) -
        (Nat.ceil ((Fintype.card (ZMod 3) : ℝ) *
          Real.sqrt ((3 : ℝ) / ((butsonCode 3 H).ncard : ℝ))) : ℝ) = 4 ∧
      homogeneousCoveringRadius 3 (Nat.totient 3 : ℝ) (butsonCode 3 H) = 3 ∧
      homogeneousCoveringRadius 3 (Nat.totient 3 : ℝ) (butsonCode 3 H) ≠ 2 := by
  intro H
  have hH : IsButsonHadamard 3 H := Matrix.isButsonHadamard_fourierButsonMatrix 3
  have hcard : (butsonCode 3 H).ncard = 9 := by
    rw [ncard_butsonCode_eq hH, ZMod.card]
  have hceil : Nat.ceil ((3 : ℝ) * Real.sqrt ((3 : ℝ) / (9 : ℝ))) = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    have hsq : ((3 : ℝ) * Real.sqrt ((3 : ℝ) / (9 : ℝ))) ^ 2 = 3 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hnn : 0 ≤ (3 : ℝ) * Real.sqrt ((3 : ℝ) / (9 : ℝ)) := by positivity
    constructor <;> nlinarith
  have hbound : (Fintype.card (ZMod 3) : ℝ) * ((3 : ℝ) - 1) -
      (Nat.ceil ((Fintype.card (ZMod 3) : ℝ) *
        Real.sqrt ((3 : ℝ) / ((butsonCode 3 H).ncard : ℝ))) : ℝ) = 4 := by
    rw [hcard, ZMod.card]
    push_cast
    rw [hceil]
    norm_num
  have hup : homogeneousCoveringRadius 3 (Nat.totient 3 : ℝ) (butsonCode 3 H) ≤ 3 := by
    have hthm := (coveringRadius_butsonCode_prime_le Nat.prime_three hH).2.2
    push_cast at hthm
    rw [hbound, homogeneousCoveringRadius_prime_phi_eq_mul_coveringRadius Nat.prime_three] at hthm
    have hnat : 3 * TauCeti.coveringRadius (butsonCode 3 H) ≤ 4 := by exact_mod_cast hthm
    have hrH : TauCeti.coveringRadius (butsonCode 3 H) ≤ 1 := by omega
    rw [homogeneousCoveringRadius_prime_phi_eq_mul_coveringRadius Nat.prime_three]
    have : (TauCeti.coveringRadius (butsonCode 3 H) : ℝ) ≤ 1 := by exact_mod_cast hrH
    push_cast
    linarith
  have hlow : (3 : ℝ) ≤ homogeneousCoveringRadius 3 (Nat.totient 3 : ℝ) (butsonCode 3 H) := by
    let x₀ : ZMod 3 → ZMod 3 := fun a ↦ a ^ 2
    refine le_homogeneousCoveringRadius_of_forall_le _ (butsonCode_nonempty 3 H) x₀ fun c hc ↦ ?_
    rw [homogeneousDist_prime_phi_eq_mul_hammingDist Nat.prime_three]
    have hne : x₀ ≠ c := by
      rintro rfl
      obtain ⟨r, α, hce⟩ := (mem_butsonCode_fourier_iff _).mp hc
      have hsum : x₀ 0 + x₀ 1 + x₀ 2 = (2 : ZMod 3) := by decide
      have h3 : (3 : ZMod 3) = 0 := by decide
      rw [congrFun hce 0, congrFun hce 1, congrFun hce 2] at hsum
      have hzero : (r * 0 + α) + (r * 1 + α) + (r * 2 + α) = 0 := by
        calc (r * 0 + α) + (r * 1 + α) + (r * 2 + α) = (3 : ZMod 3) * (r + α) := by ring
          _ = 0 := by rw [h3, zero_mul]
      rw [hzero] at hsum
      exact (by decide : (0 : ZMod 3) ≠ 2) hsum
    have hd : 1 ≤ hammingDist x₀ c := Nat.one_le_iff_ne_zero.mpr (hammingDist_ne_zero.mpr hne)
    have hd_r : (1 : ℝ) ≤ (hammingDist x₀ c : ℝ) := by exact_mod_cast hd
    push_cast
    linarith
  have hrad : homogeneousCoveringRadius 3 (Nat.totient 3 : ℝ) (butsonCode 3 H) = 3 :=
    le_antisymm hup hlow
  exact ⟨hbound, hrad, by rw [hrad]; norm_num⟩

/-- **Table 1, Row 3** (`p = 3, n = 9, H = F_3 ⊗ F_3`, `main.tex:313`): repaired Theorem 5 upper
bound is `15`, exact `φ(3)`-scaled homogeneous covering radius is `15` (attained by
`x(a, b) = a^2 + b^2`), `15 ≠ 10` (the printed Table 1 value `(p - 1) * r_H = 10`), and the
literal inequality of Theorem 5 fails (`15 > 9`). -/
theorem table1_row3_exact :
    let H := Matrix.fourierButsonMatrix 3 ⊗ₖ Matrix.fourierButsonMatrix 3
    (Fintype.card (ZMod 3 × ZMod 3) : ℝ) * ((3 : ℝ) - 1) -
        (Nat.ceil ((Fintype.card (ZMod 3 × ZMod 3) : ℝ) *
          Real.sqrt ((3 : ℝ) / ((butsonCode 3 H).ncard : ℝ))) : ℝ) = 15 ∧
      homogeneousCoveringRadius 3 (Nat.totient 3 : ℝ) (butsonCode 3 H) = 15 ∧
      homogeneousCoveringRadius 3 (Nat.totient 3 : ℝ) (butsonCode 3 H) ≠ 10 ∧
      ¬ (homogeneousCoveringRadius 3 (Nat.totient 3 : ℝ) (butsonCode 3 H) ≤
          (Fintype.card (ZMod 3 × ZMod 3) : ℝ) *
            ((3 : ℝ) - 1 -
              (Nat.ceil (Real.sqrt ((3 : ℝ) / ((butsonCode 3 H).ncard : ℝ))) : ℝ))) := by
  intro H
  have hH : IsButsonHadamard 3 H := fourierKronecker_isButsonHadamard
  have hcard : (butsonCode 3 H).ncard = 27 := by
    rw [ncard_butsonCode_eq hH, Fintype.card_prod, ZMod.card]
  have hsqrt : Real.sqrt ((3 : ℝ) / (27 : ℝ)) = (1 / 3 : ℝ) := by
    rw [show (3 : ℝ) / (27 : ℝ) = (1 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbound : (Fintype.card (ZMod 3 × ZMod 3) : ℝ) * ((3 : ℝ) - 1) -
      (Nat.ceil ((Fintype.card (ZMod 3 × ZMod 3) : ℝ) *
        Real.sqrt ((3 : ℝ) / ((butsonCode 3 H).ncard : ℝ))) : ℝ) = 15 := by
    rw [hcard, Fintype.card_prod, ZMod.card]
    push_cast
    rw [hsqrt]
    have hceil : Nat.ceil ((9 : ℝ) * (1 / 3 : ℝ)) = 3 := by norm_num
    rw [hceil]
    norm_num
  have hup : homogeneousCoveringRadius 3 (Nat.totient 3 : ℝ) (butsonCode 3 H) ≤ 15 := by
    have hthm := (coveringRadius_butsonCode_prime_le Nat.prime_three hH).2.2
    push_cast at hthm
    rwa [hbound] at hthm
  have hlow : (15 : ℝ) ≤ homogeneousCoveringRadius 3 (Nat.totient 3 : ℝ) (butsonCode 3 H) := by
    let x₀ : ZMod 3 × ZMod 3 → ZMod 3 := fun q ↦ q.1 ^ 2 + q.2 ^ 2
    refine le_homogeneousCoveringRadius_of_forall_le _ (butsonCode_nonempty 3 H) x₀ fun c hc ↦ ?_
    rw [homogeneousDist_prime_phi_eq_mul_hammingDist Nat.prime_three]
    obtain ⟨r₁, r₂, α, rfl⟩ := (mem_butsonCode_fourierKronecker_iff _).mp hc
    have hagree : (Finset.univ.filter fun q : ZMod 3 × ZMod 3 ↦
        x₀ q = r₁ * q.1 + r₂ * q.2 + α).card =
        (Finset.univ.filter fun q : ZMod 3 × ZMod 3 ↦
          q.1 ^ 2 + q.2 ^ 2 = α + r₁ ^ 2 + r₂ ^ 2).card := by
      have h3 : ∀ t : ZMod 3, 2 * t = -t := fun t ↦ by fin_cases t <;> decide
      refine Finset.card_bij (fun q _ ↦ (q.1 + r₁, q.2 + r₂)) (fun q hq ↦ ?_)
        (fun a _ b _ h ↦ Prod.ext (add_right_cancel (congrArg Prod.fst h))
          (add_right_cancel (congrArg Prod.snd h)))
        (fun q hq ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, x₀] at hq ⊢
        calc (q.1 + r₁) ^ 2 + (q.2 + r₂) ^ 2
            = q.1 ^ 2 + q.2 ^ 2 + 2 * (r₁ * q.1) + 2 * (r₂ * q.2) + r₁ ^ 2 + r₂ ^ 2 := by ring
          _ = q.1 ^ 2 + q.2 ^ 2 - r₁ * q.1 - r₂ * q.2 + r₁ ^ 2 + r₂ ^ 2 := by
              rw [h3 (r₁ * q.1), h3 (r₂ * q.2)]; ring
          _ = α + r₁ ^ 2 + r₂ ^ 2 := by rw [hq]; ring
      · refine ⟨(q.1 - r₁, q.2 - r₂), ?_,
          Prod.ext (sub_add_cancel q.1 r₁) (sub_add_cancel q.2 r₂)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, x₀] at hq ⊢
        calc (q.1 - r₁) ^ 2 + (q.2 - r₂) ^ 2
            = q.1 ^ 2 + q.2 ^ 2 - 2 * (r₁ * q.1) - 2 * (r₂ * q.2) + r₁ ^ 2 + r₂ ^ 2 := by ring
          _ = q.1 ^ 2 + q.2 ^ 2 + r₁ * q.1 + r₂ * q.2 + r₁ ^ 2 + r₂ ^ 2 := by
              rw [h3 (r₁ * q.1), h3 (r₂ * q.2)]; ring
          _ = r₁ * (q.1 - r₁) + r₂ * (q.2 - r₂) + α := by
              rw [hq]
              have h2r : 2 * r₁ ^ 2 + 2 * r₂ ^ 2 = -(r₁ ^ 2) - r₂ ^ 2 := by
                rw [h3 (r₁ ^ 2), h3 (r₂ ^ 2)]; ring
              linear_combination h2r
    have hle4 : (Finset.univ.filter fun q : ZMod 3 × ZMod 3 ↦
        x₀ q = r₁ * q.1 + r₂ * q.2 + α).card ≤ 4 := by
      rw [hagree]; exact card_agree_zmod3_quad_le _
    have hpart := hammingDist_eq_card_sub_agree x₀ (fun j ↦ r₁ * j.1 + r₂ * j.2 + α)
    rw [Fintype.card_prod, ZMod.card] at hpart
    have hd : 5 ≤ hammingDist x₀ (fun j ↦ r₁ * j.1 + r₂ * j.2 + α) := by omega
    have hd_r : (5 : ℝ) ≤ (hammingDist x₀ (fun j ↦ r₁ * j.1 + r₂ * j.2 + α) : ℝ) := by
      exact_mod_cast hd
    push_cast
    linarith
  have hrad : homogeneousCoveringRadius 3 (Nat.totient 3 : ℝ) (butsonCode 3 H) = 15 :=
    le_antisymm hup hlow
  refine ⟨hbound, hrad, by rw [hrad]; norm_num, ?_⟩
  rw [hrad, hcard, Fintype.card_prod, ZMod.card]
  push_cast
  rw [hsqrt]
  have hceil1 : Nat.ceil (1 / 3 : ℝ) = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  rw [hceil1]
  norm_num

/-- **Table 1, Row 4** (`p = 5, n = 5, H = F_5`, `main.tex:314`): repaired Theorem 5 upper bound
is `17`, exact `φ(5)`-scaled homogeneous covering radius is `15` (attained by `x(a) = a^2`), and
`15 ≠ 12` (the printed Table 1 value `(p - 1) * r_H = 12`). -/
theorem table1_row4_exact :
    let H := Matrix.fourierButsonMatrix 5
    (Fintype.card (ZMod 5) : ℝ) * ((5 : ℝ) - 1) -
        (Nat.ceil ((Fintype.card (ZMod 5) : ℝ) *
          Real.sqrt ((5 : ℝ) / ((butsonCode 5 H).ncard : ℝ))) : ℝ) = 17 ∧
      homogeneousCoveringRadius 5 (Nat.totient 5 : ℝ) (butsonCode 5 H) = 15 ∧
      homogeneousCoveringRadius 5 (Nat.totient 5 : ℝ) (butsonCode 5 H) ≠ 12 := by
  intro H
  have hH : IsButsonHadamard 5 H := Matrix.isButsonHadamard_fourierButsonMatrix 5
  have hcard : (butsonCode 5 H).ncard = 25 := by
    rw [ncard_butsonCode_eq hH, ZMod.card]
  have hceil : Nat.ceil ((5 : ℝ) * Real.sqrt ((5 : ℝ) / (25 : ℝ))) = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    have hsq : ((5 : ℝ) * Real.sqrt ((5 : ℝ) / (25 : ℝ))) ^ 2 = 5 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hnn : 0 ≤ (5 : ℝ) * Real.sqrt ((5 : ℝ) / (25 : ℝ)) := by positivity
    constructor <;> nlinarith
  have hbound : (Fintype.card (ZMod 5) : ℝ) * ((5 : ℝ) - 1) -
      (Nat.ceil ((Fintype.card (ZMod 5) : ℝ) *
        Real.sqrt ((5 : ℝ) / ((butsonCode 5 H).ncard : ℝ))) : ℝ) = 17 := by
    rw [hcard, ZMod.card]
    push_cast
    rw [hceil]
    norm_num
  have hup : homogeneousCoveringRadius 5 (Nat.totient 5 : ℝ) (butsonCode 5 H) ≤ 15 := by
    have hthm := (coveringRadius_butsonCode_prime_le Nat.prime_five hH).2.2
    push_cast at hthm
    rw [hbound, homogeneousCoveringRadius_prime_phi_eq_mul_coveringRadius Nat.prime_five] at hthm
    have hnat : 5 * TauCeti.coveringRadius (butsonCode 5 H) ≤ 17 := by exact_mod_cast hthm
    have hrH : TauCeti.coveringRadius (butsonCode 5 H) ≤ 3 := by omega
    rw [homogeneousCoveringRadius_prime_phi_eq_mul_coveringRadius Nat.prime_five]
    have : (TauCeti.coveringRadius (butsonCode 5 H) : ℝ) ≤ 3 := by exact_mod_cast hrH
    push_cast
    linarith
  have hlow : (15 : ℝ) ≤ homogeneousCoveringRadius 5 (Nat.totient 5 : ℝ) (butsonCode 5 H) := by
    let x₀ : ZMod 5 → ZMod 5 := fun a ↦ a ^ 2
    refine le_homogeneousCoveringRadius_of_forall_le _ (butsonCode_nonempty 5 H) x₀ fun c hc ↦ ?_
    rw [homogeneousDist_prime_phi_eq_mul_hammingDist Nat.prime_five]
    obtain ⟨r, α, rfl⟩ := (mem_butsonCode_fourier_iff _).mp hc
    have hagree : (Finset.univ.filter fun a : ZMod 5 ↦ x₀ a = r * a + α).card =
        (Finset.univ.filter fun a : ZMod 5 ↦ a ^ 2 = α + 4 * r ^ 2).card := by
      have h6 : (6 : ZMod 5) = 1 := by decide
      have h9 : (9 : ZMod 5) = 4 := by decide
      have h5 : (5 : ZMod 5) = 0 := by decide
      refine Finset.card_bij (fun a _ ↦ a - 3 * r) (fun a ha ↦ ?_)
        (fun _ _ _ _ h ↦ sub_left_inj.mp h) (fun a ha ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, x₀] at ha ⊢
        calc (a - 3 * r) ^ 2
            = a ^ 2 - (6 : ZMod 5) * (r * a) + (9 : ZMod 5) * r ^ 2 := by ring
          _ = a ^ 2 - r * a + 4 * r ^ 2 := by rw [h6, h9, one_mul]
          _ = α + 4 * r ^ 2 := by rw [ha]; ring
      · refine ⟨a + 3 * r, ?_, add_sub_cancel_right a (3 * r)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, x₀] at ha ⊢
        calc (a + 3 * r) ^ 2
            = a ^ 2 + (6 : ZMod 5) * (r * a) + (9 : ZMod 5) * r ^ 2 := by ring
          _ = (α + 4 * r ^ 2) + r * a + 4 * r ^ 2 := by rw [h6, h9, one_mul, ha]
          _ = r * (a + 3 * r) + α + (5 : ZMod 5) * r ^ 2 := by ring
          _ = r * (a + 3 * r) + α := by rw [h5]; ring
    have hle2 : (Finset.univ.filter fun a : ZMod 5 ↦ x₀ a = r * a + α).card ≤ 2 := by
      rw [hagree]; exact card_agree_zmod5_sq_le _
    have hpart := hammingDist_eq_card_sub_agree x₀ (fun j ↦ r * j + α)
    rw [ZMod.card] at hpart
    have hd : 3 ≤ hammingDist x₀ (fun j ↦ r * j + α) := by omega
    have hd_r : (3 : ℝ) ≤ (hammingDist x₀ (fun j ↦ r * j + α) : ℝ) := by exact_mod_cast hd
    push_cast
    linarith
  have hrad : homogeneousCoveringRadius 5 (Nat.totient 5 : ℝ) (butsonCode 5 H) = 15 :=
    le_antisymm hup hlow
  exact ⟨hbound, hrad, by rw [hrad]; norm_num⟩

/-- **Table 1, Row 5** (`p = 5, n = 25, H = F_5 ⊗ F_5`, `main.tex:315`): repaired Theorem 5 upper
bound is `95`, and the exact `φ(5)`-scaled homogeneous covering radius is `95` (attained by the
anisotropic quadratic form `x(a, b) = a^2 - 2 * b^2`, completing the blank cell in Table 1). -/
theorem table1_row5_exact :
    let H := Matrix.fourierButsonMatrix 5 ⊗ₖ Matrix.fourierButsonMatrix 5
    (Fintype.card (ZMod 5 × ZMod 5) : ℝ) * ((5 : ℝ) - 1) -
        (Nat.ceil ((Fintype.card (ZMod 5 × ZMod 5) : ℝ) *
          Real.sqrt ((5 : ℝ) / ((butsonCode 5 H).ncard : ℝ))) : ℝ) = 95 ∧
      homogeneousCoveringRadius 5 (Nat.totient 5 : ℝ) (butsonCode 5 H) = 95 := by
  intro H
  have hH : IsButsonHadamard 5 H := fourierKronecker_isButsonHadamard
  have hcard : (butsonCode 5 H).ncard = 125 := by
    rw [ncard_butsonCode_eq hH, Fintype.card_prod, ZMod.card]
  have hsqrt : Real.sqrt ((5 : ℝ) / (125 : ℝ)) = (1 / 5 : ℝ) := by
    rw [show (5 : ℝ) / (125 : ℝ) = (1 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbound : (Fintype.card (ZMod 5 × ZMod 5) : ℝ) * ((5 : ℝ) - 1) -
      (Nat.ceil ((Fintype.card (ZMod 5 × ZMod 5) : ℝ) *
        Real.sqrt ((5 : ℝ) / ((butsonCode 5 H).ncard : ℝ))) : ℝ) = 95 := by
    rw [hcard, Fintype.card_prod, ZMod.card]
    push_cast
    rw [hsqrt]
    have hceil : Nat.ceil ((25 : ℝ) * (1 / 5 : ℝ)) = 5 := by norm_num
    rw [hceil]
    norm_num
  have hup : homogeneousCoveringRadius 5 (Nat.totient 5 : ℝ) (butsonCode 5 H) ≤ 95 := by
    have hthm := (coveringRadius_butsonCode_prime_le Nat.prime_five hH).2.2
    push_cast at hthm
    rwa [hbound] at hthm
  have hlow : (95 : ℝ) ≤ homogeneousCoveringRadius 5 (Nat.totient 5 : ℝ) (butsonCode 5 H) := by
    let x₀ : ZMod 5 × ZMod 5 → ZMod 5 := fun q ↦ q.1 ^ 2 - 2 * q.2 ^ 2
    refine le_homogeneousCoveringRadius_of_forall_le _ (butsonCode_nonempty 5 H) x₀ fun c hc ↦ ?_
    rw [homogeneousDist_prime_phi_eq_mul_hammingDist Nat.prime_five]
    obtain ⟨r₁, r₂, α, rfl⟩ := (mem_butsonCode_fourierKronecker_iff _).mp hc
    have hagree : (Finset.univ.filter fun q : ZMod 5 × ZMod 5 ↦
        x₀ q = r₁ * q.1 + r₂ * q.2 + α).card =
        (Finset.univ.filter fun q : ZMod 5 × ZMod 5 ↦
          q.1 ^ 2 - 2 * q.2 ^ 2 = α + 4 * r₁ ^ 2 + 3 * r₂ ^ 2).card := by
      have h6 : (6 : ZMod 5) = 1 := by decide
      have h9 : (9 : ZMod 5) = 4 := by decide
      have h4 : (4 : ZMod 5) = -1 := by decide
      have h5 : (5 : ZMod 5) = 0 := by decide
      refine Finset.card_bij (fun q _ ↦ (q.1 - 3 * r₁, q.2 - r₂)) (fun q hq ↦ ?_)
        (fun _ _ _ _ h ↦ Prod.ext (sub_left_inj.mp (congrArg Prod.fst h))
          (sub_left_inj.mp (congrArg Prod.snd h)))
        (fun q hq ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, x₀] at hq ⊢
        calc (q.1 - 3 * r₁) ^ 2 - 2 * (q.2 - r₂) ^ 2
            = (q.1 ^ 2 - 2 * q.2 ^ 2) - (6 : ZMod 5) * (r₁ * q.1) +
                (4 : ZMod 5) * (r₂ * q.2) + (9 : ZMod 5) * r₁ ^ 2 - 2 * r₂ ^ 2 := by ring
          _ = (r₁ * q.1 + r₂ * q.2 + α) - r₁ * q.1 - r₂ * q.2 +
                4 * r₁ ^ 2 - 2 * r₂ ^ 2 := by rw [hq, h6, h9, h4]; ring
          _ = α + 4 * r₁ ^ 2 + 3 * r₂ ^ 2 - (5 : ZMod 5) * r₂ ^ 2 := by ring
          _ = α + 4 * r₁ ^ 2 + 3 * r₂ ^ 2 := by rw [h5]; ring
      · refine ⟨(q.1 + 3 * r₁, q.2 + r₂), ?_,
          Prod.ext (add_sub_cancel_right q.1 (3 * r₁)) (add_sub_cancel_right q.2 r₂)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, x₀] at hq ⊢
        calc (q.1 + 3 * r₁) ^ 2 - 2 * (q.2 + r₂) ^ 2
            = (q.1 ^ 2 - 2 * q.2 ^ 2) + (6 : ZMod 5) * (r₁ * q.1) -
                (4 : ZMod 5) * (r₂ * q.2) + (9 : ZMod 5) * r₁ ^ 2 - 2 * r₂ ^ 2 := by ring
          _ = (α + 4 * r₁ ^ 2 + 3 * r₂ ^ 2) + r₁ * q.1 + r₂ * q.2 +
                4 * r₁ ^ 2 - 2 * r₂ ^ 2 := by rw [hq, h6, h9, h4]; ring
          _ = r₁ * (q.1 + 3 * r₁) + r₂ * (q.2 + r₂) + α + (5 : ZMod 5) * r₁ ^ 2 := by ring
          _ = r₁ * (q.1 + 3 * r₁) + r₂ * (q.2 + r₂) + α := by rw [h5]; ring
    have hle6 : (Finset.univ.filter fun q : ZMod 5 × ZMod 5 ↦
        x₀ q = r₁ * q.1 + r₂ * q.2 + α).card ≤ 6 := by
      rw [hagree]; exact card_agree_zmod5_quad_le _
    have hpart := hammingDist_eq_card_sub_agree x₀ (fun j ↦ r₁ * j.1 + r₂ * j.2 + α)
    rw [Fintype.card_prod, ZMod.card] at hpart
    have hd : 19 ≤ hammingDist x₀ (fun j ↦ r₁ * j.1 + r₂ * j.2 + α) := by omega
    have hd_r : (19 : ℝ) ≤ (hammingDist x₀ (fun j ↦ r₁ * j.1 + r₂ * j.2 + α) : ℝ) := by
      exact_mod_cast hd
    push_cast
    linarith
  exact ⟨hbound, le_antisymm hup hlow⟩

/-! ### 5. Joint Non-Vacuity Witnesses -/

/-- Unconditional non-degenerate joint-hypothesis witness for Section 3 (Theorem 1, Lemma 2, and
Theorem 3): `F_4 ∈ BH(4, 4)` (`n = 4, q = 4, λ = 1`) admits the explicit bent vector
`example2BentVec = (1, 1, 1, -1)` and attains the lower bound `2`. -/
theorem nonvacuity_section3 :
    ∃ (H : Matrix (ZMod 4) (ZMod 4) ℂ) (v : ZMod 4 → ℂ),
      IsButsonHadamard 4 H ∧
        IsBentVector 4 H v ∧
        homogeneousCoveringRadius 4 1 (butsonCode 4 H) = 2 ∧
        2 ≤ homogeneousCoveringRadius 4 1 (butsonCode 4 H) :=
  ⟨Matrix.fourierButsonMatrix 4, example2BentVec,
    Matrix.isButsonHadamard_fourierButsonMatrix 4, example2BentVec_isBentVector,
    example2_coveringRadius_eq_two, example2_coveringRadius_eq_two.ge⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Section 4 (Lemma 3, Theorem 4,
Proposition 1, Lemma 4, and Repaired Theorem 5): `F_3 ⊗ F_3 ∈ BH(9, 3)` (`n = 9, p = 3, |C| = 27`)
is self-complementary of strength `2` and attains the repaired upper bound `15`. -/
theorem nonvacuity_section4 :
    ∃ H : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℂ,
      IsButsonHadamard 3 H ∧
        IsSelfComplementaryCode (butsonCode 3 H) ∧
        IsStrengthTwoCode (butsonCode 3 H) ∧
        HasStrength 2 (butsonCode 3 H) ∧
        (butsonCode 3 H).ncard = 27 ∧
        homogeneousCoveringRadius 3 (Nat.totient 3 : ℝ) (butsonCode 3 H) = 15 :=
  ⟨Matrix.fourierButsonMatrix 3 ⊗ₖ Matrix.fourierButsonMatrix 3,
    fourierKronecker_isButsonHadamard,
    isSelfComplementaryCode_butsonCode 3 _,
    isStrengthTwoCode_butsonCode_fourierKronecker Nat.prime_three,
    hasStrength_two_butsonCode_fourierKronecker Nat.prime_three,
    example3_butsonLog_and_strength_two.2.2.2,
    table1_row3_exact.2.1⟩

end

end Papers.arxiv_2508_12859
