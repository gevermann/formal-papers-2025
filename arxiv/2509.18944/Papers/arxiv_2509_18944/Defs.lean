module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nadya Nabahi, Vladimir Shpilrain, "Easy estimates of Lyapunov exponents for random products of
matrices", arXiv:2509.18944v5 (2026-07-28), https://arxiv.org/abs/2509.18944. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Ergodic.BernoulliShift

import Mathlib.Probability.Independence.Integration

/-!
# Core Definitions for Random Matrix Products (`arXiv:2509.18944v5`)

This module develops the foundational matrix-norm, entrywise absolute-value, and probability-space
definitions for random products of real square matrices following Nabahi and Shpilrain
(`arXiv:2509.18944v5`):

1. **Matrix max norm, scaled submultiplicative max norm, and entrywise absolute value**:
   `matrixMaxNorm` packages the entrywise maximum absolute value `max_{i,j} |M i j|` on
   `Matrix ι ι ℝ` without activating a global `Norm` instance on matrices, avoiding norm diamonds
   across callers. `scaledMaxNorm` scales `matrixMaxNorm` by `|ι|` to obtain a submultiplicative
   norm (`scaledMaxNorm_mul_le`). Equivalence with any compatible finite-dimensional norm on
   `Matrix ι ι ℝ` (`exists_norm_equiv_matrixMaxNorm`) as well as two-sided bounds against the
   `L^∞` operator norm and Frobenius norm are established. `absMatrix` defines the entrywise
   absolute-value matrix `|M| = Matrix.of fun i j ↦ |M i j|`, which preserves `matrixMaxNorm`
   (`matrixMaxNorm_absMatrix`).
2. **Random matrix products over i.i.d. path space**:
   `prodLaw ν` is the i.i.d. infinite product measure `ν^{⊗ ℕ}` on one-sided paths `ℕ → κ`
   (ergodic under the one-sided shift `TauCeti.Probability.shift κ`), `randMatProd mats n ω` is the
   right-multiplied random product `mats (ω 0) * cdots * mats (ω (n - 1))`,
   `expectationMatrix mats ν` is the entrywise expectation matrix, and
   `absExpectationMatrix mats ν` is `expectationMatrix (fun c ↦ absMatrix (mats c)) ν`. The
   entrywise dominance lemmas `abs_randMatProd_apply_le` and `matrixMaxNorm_randMatProd_le_abs`
   bound products of arbitrary real matrices by products of their entrywise absolute values, and
   `integral_randMatProd_apply_eq_pow` proves that
   `∫ ω, (randMatProd mats n ω) i j ∂(prodLaw ν) = ((expectationMatrix mats ν) ^ n) i j`.
3. **Binary Bernoulli specialization**:
   `boolMatChoice`, `binaryLaw`, `binaryExpectation`, `binaryAbsExpectation`, `binaryProdLaw`,
   and `binaryRandMatProd` specialize the general finite-alphabet framework to i.i.d. products
   choosing `A` with probability `p` and `B` with probability `1 - p`, establishing
   `integral_binaryRandMatProd_apply_eq_pow`, `absExpectationMatrix_boolMatChoice_binaryLaw`, and
   `abs_binaryRandMatProd_apply_le`.

## Main declarations

* `Papers.arxiv_2509_18944.matrixMaxNorm`
* `Papers.arxiv_2509_18944.scaledMaxNorm`
* `Papers.arxiv_2509_18944.absMatrix`
* `Papers.arxiv_2509_18944.exists_norm_equiv_matrixMaxNorm`
* `Papers.arxiv_2509_18944.prodLaw`
* `Papers.arxiv_2509_18944.randMatProd`
* `Papers.arxiv_2509_18944.expectationMatrix`
* `Papers.arxiv_2509_18944.absExpectationMatrix`
* `Papers.arxiv_2509_18944.integral_randMatProd_apply_eq_pow`
* `Papers.arxiv_2509_18944.boolMatChoice`
* `Papers.arxiv_2509_18944.binaryLaw`
* `Papers.arxiv_2509_18944.binaryExpectation`
* `Papers.arxiv_2509_18944.binaryAbsExpectation`
* `Papers.arxiv_2509_18944.binaryProdLaw`
* `Papers.arxiv_2509_18944.binaryRandMatProd`
* `Papers.arxiv_2509_18944.integral_binaryRandMatProd_apply_eq_pow`

## Source correspondence

* `Lyapunov_exp.tex` (`arXiv:2509.18944v5`, 2026-07-28):
  * `Proposition 1` (`\label{thm1}`, L80-86) and `Section 2` (`\label{growthav}`, L138-272):
    binary random product `w(A, B)`, expectation matrix `M = p A + (1 - p) B`, entrywise
    absolute-value matrix `|S|`, absolute expectation matrix `M̄ = p |A| + (1 - p) |B|`, and
    expectation recurrence identity `E[M_n] = M^n`.
  * `Theorem 1` (`\label{thm2}`, L103-108) and `Section 3` (`\label{upper}`, L283-326): entrywise
    max norm `F(n) = ‖X_1 ⋯ X_n‖`, submultiplicative `d`-scaled max norm, and norm equivalence
    with arbitrary matrix norms.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2509_18944

/-! ### Part 1: Matrix max norm and scaled submultiplicative max norm -/

section MatrixNorms

variable {ι : Type*} [Fintype ι]

/-- Entrywise maximum absolute value `max_{i,j} |M i j|` of a real `ι × ι` matrix `M`, defined via
`Matrix.seminormedAddCommGroup` without registering a global `Norm` instance on matrices. -/
noncomputable def matrixMaxNorm (M : Matrix ι ι ℝ) : ℝ :=
  @norm (Matrix ι ι ℝ) Matrix.seminormedAddCommGroup.toNorm M

/-- Explicit unfolding of `matrixMaxNorm` in terms of `Matrix.seminormedAddCommGroup`. -/
theorem matrixMaxNorm_def (M : Matrix ι ι ℝ) :
    matrixMaxNorm M = @norm (Matrix ι ι ℝ) Matrix.seminormedAddCommGroup.toNorm M := by
  rfl

section ElementwiseInternal

open scoped Matrix.Norms.Elementwise

/-- The matrix max norm is nonnegative. -/
@[simp]
theorem matrixMaxNorm_nonneg (M : Matrix ι ι ℝ) : 0 ≤ matrixMaxNorm M :=
  norm_nonneg M

/-- The matrix max norm of the zero matrix is zero. -/
@[simp, grind =]
theorem matrixMaxNorm_zero : matrixMaxNorm (0 : Matrix ι ι ℝ) = 0 :=
  norm_zero

/-- The matrix max norm vanishes if and only if the matrix is zero. -/
@[simp, grind =]
theorem matrixMaxNorm_eq_zero {M : Matrix ι ι ℝ} : matrixMaxNorm M = 0 ↔ M = 0 :=
  norm_eq_zero

/-- Scalar multiplication scales `matrixMaxNorm` by `|c|`. -/
@[simp, grind =]
theorem matrixMaxNorm_smul (c : ℝ) (M : Matrix ι ι ℝ) :
    matrixMaxNorm (c • M) = |c| * matrixMaxNorm M := by
  simpa [matrixMaxNorm_def, Real.norm_eq_abs] using norm_smul c M

/-- Triangle inequality for `matrixMaxNorm`. -/
theorem matrixMaxNorm_add_le (A B : Matrix ι ι ℝ) :
    matrixMaxNorm (A + B) ≤ matrixMaxNorm A + matrixMaxNorm B :=
  norm_add_le A B

/-- Negation preserves `matrixMaxNorm`. -/
@[simp, grind =]
theorem matrixMaxNorm_neg (M : Matrix ι ι ℝ) : matrixMaxNorm (-M) = matrixMaxNorm M :=
  norm_neg M

/-- Every entry `|M i j|` is bounded above by `matrixMaxNorm M`. -/
theorem abs_apply_le_matrixMaxNorm (M : Matrix ι ι ℝ) (i j : ι) :
    |M i j| ≤ matrixMaxNorm M := by
  simpa [matrixMaxNorm_def, Real.norm_eq_abs] using Matrix.norm_apply_le_norm M (i := i) (j := j)

/-- For `0 ≤ r`, `matrixMaxNorm M ≤ r` holds if and only if every entry satisfies `|M i j| ≤ r`. -/
theorem matrixMaxNorm_le_iff {r : ℝ} (hr : 0 ≤ r) {M : Matrix ι ι ℝ} :
    matrixMaxNorm M ≤ r ↔ ∀ i j, |M i j| ≤ r := by
  simpa [matrixMaxNorm_def, Real.norm_eq_abs] using Matrix.norm_le_iff hr (A := M)

/-- On a nonempty finite index type, `matrixMaxNorm M` is attained by some entry `|M i j|`. -/
theorem exists_eq_matrixMaxNorm [Nonempty ι] (M : Matrix ι ι ℝ) :
    ∃ i j : ι, matrixMaxNorm M = |M i j| := by
  have hsup : matrixMaxNorm M =
      ((Finset.univ.sup fun i ↦ Finset.univ.sup fun j ↦ ‖M i j‖₊ : ℝ≥0) : ℝ) :=
    Matrix.norm_eq_sup_sup_nnNorm M
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i ↦ Finset.univ.sup fun j ↦ ‖M i j‖₊)
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun j ↦ ‖M i j‖₊)
  refine ⟨i, j, ?_⟩
  rw [hsup, hi, hj, coe_nnNorm, Real.norm_eq_abs]

end ElementwiseInternal

/-- Every nonzero matrix has strictly positive `matrixMaxNorm`. -/
theorem matrixMaxNorm_pos_of_ne_zero (M : Matrix ι ι ℝ) (hM : M ≠ 0) :
    0 < matrixMaxNorm M :=
  lt_of_le_of_ne (matrixMaxNorm_nonneg M) (Ne.symm (matrixMaxNorm_eq_zero.not.mpr hM))

/-- `matrixMaxNorm M` is bounded above by the sum of absolute values of all entries of `M`. -/
theorem matrixMaxNorm_le_sum_abs (M : Matrix ι ι ℝ) :
    matrixMaxNorm M ≤ ∑ i, ∑ j, |M i j| := by
  have hsum : 0 ≤ ∑ i, ∑ j, |M i j| :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (M i j)
  refine (matrixMaxNorm_le_iff hsum).mpr fun i j ↦ ?_
  calc
    |M i j| ≤ ∑ j', |M i j'| :=
      Finset.single_le_sum (f := fun j' ↦ |M i j'|)
        (fun j' _ ↦ abs_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', |M i' j'| :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j', |M i' j'|)
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg _) (Finset.mem_univ i)

/-- The sum of absolute values of all entries of `M` is at most `|ι|^2 * matrixMaxNorm M`. -/
theorem sum_abs_le_card_sq_mul_matrixMaxNorm (M : Matrix ι ι ℝ) :
    ∑ i, ∑ j, |M i j| ≤ (Fintype.card ι : ℝ) ^ 2 * matrixMaxNorm M := by
  calc
    ∑ i, ∑ j, |M i j| ≤ ∑ _i : ι, ∑ _j : ι, matrixMaxNorm M :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ abs_apply_le_matrixMaxNorm M i j
    _ = (Fintype.card ι : ℝ) ^ 2 * matrixMaxNorm M := by
      simp [sq, mul_assoc]

/-- For an entrywise nonnegative matrix `M`, `matrixMaxNorm M` is at most the sum of its
entries. -/
theorem matrixMaxNorm_nonneg_le_sum {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    matrixMaxNorm M ≤ ∑ i, ∑ j, M i j := by
  simpa [abs_of_nonneg (hM _ _)] using matrixMaxNorm_le_sum_abs M

/-- For an entrywise nonnegative matrix `M`, the sum of its entries is at most
`|ι|^2 * matrixMaxNorm M`. -/
theorem sum_le_card_sq_mul_matrixMaxNorm_of_nonneg {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    ∑ i, ∑ j, M i j ≤ (Fintype.card ι : ℝ) ^ 2 * matrixMaxNorm M := by
  simpa [abs_of_nonneg (hM _ _)] using sum_abs_le_card_sq_mul_matrixMaxNorm M

/-- Entrywise max-norm bound for a matrix product:
`matrixMaxNorm (A * B) ≤ |ι| * matrixMaxNorm A * matrixMaxNorm B`. -/
theorem matrixMaxNorm_mul_le (A B : Matrix ι ι ℝ) :
    matrixMaxNorm (A * B) ≤ (Fintype.card ι : ℝ) * matrixMaxNorm A * matrixMaxNorm B := by
  have hA := matrixMaxNorm_nonneg A
  have hB := matrixMaxNorm_nonneg B
  refine (matrixMaxNorm_le_iff (by positivity)).mpr fun i j ↦ ?_
  calc
    |(A * B) i j| = |∑ k, A i k * B k j| := by rw [Matrix.mul_apply]
    _ ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, |A i k| * |B k j| := by simp_rw [abs_mul]
    _ ≤ ∑ _k : ι, matrixMaxNorm A * matrixMaxNorm B :=
      Finset.sum_le_sum fun k _ ↦
        mul_le_mul (abs_apply_le_matrixMaxNorm A i k) (abs_apply_le_matrixMaxNorm B k j)
          (abs_nonneg _) hA
    _ = (Fintype.card ι : ℝ) * matrixMaxNorm A * matrixMaxNorm B := by
      simp [mul_assoc]

/-- The scaled entrywise max norm `|ι| * matrixMaxNorm M`, which is submultiplicative on
`Matrix ι ι ℝ`. -/
noncomputable def scaledMaxNorm (M : Matrix ι ι ℝ) : ℝ :=
  (Fintype.card ι : ℝ) * matrixMaxNorm M

/-- Explicit unfolding of `scaledMaxNorm`. -/
theorem scaledMaxNorm_def (M : Matrix ι ι ℝ) :
    scaledMaxNorm M = (Fintype.card ι : ℝ) * matrixMaxNorm M := by
  rfl

/-- `scaledMaxNorm` is nonnegative. -/
@[simp]
theorem scaledMaxNorm_nonneg (M : Matrix ι ι ℝ) : 0 ≤ scaledMaxNorm M := by
  rw [scaledMaxNorm_def]
  exact mul_nonneg (Nat.cast_nonneg _) (matrixMaxNorm_nonneg M)

/-- `scaledMaxNorm` of the zero matrix is zero. -/
@[simp, grind =]
theorem scaledMaxNorm_zero : scaledMaxNorm (0 : Matrix ι ι ℝ) = 0 := by
  simp [scaledMaxNorm_def]

/-- Scalar multiplication scales `scaledMaxNorm` by `|c|`. -/
@[simp, grind =]
theorem scaledMaxNorm_smul (c : ℝ) (M : Matrix ι ι ℝ) :
    scaledMaxNorm (c • M) = |c| * scaledMaxNorm M := by
  rw [scaledMaxNorm_def, matrixMaxNorm_smul, scaledMaxNorm_def]
  ring

/-- Triangle inequality for `scaledMaxNorm`. -/
theorem scaledMaxNorm_add_le (A B : Matrix ι ι ℝ) :
    scaledMaxNorm (A + B) ≤ scaledMaxNorm A + scaledMaxNorm B := by
  rw [scaledMaxNorm_def, scaledMaxNorm_def, scaledMaxNorm_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (matrixMaxNorm_add_le A B) (Nat.cast_nonneg _)

/-- On a nonempty index type, `matrixMaxNorm M ≤ scaledMaxNorm M`. -/
theorem matrixMaxNorm_le_scaledMaxNorm [Nonempty ι] (M : Matrix ι ι ℝ) :
    matrixMaxNorm M ≤ scaledMaxNorm M := by
  have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  calc
    matrixMaxNorm M = 1 * matrixMaxNorm M := (one_mul _).symm
    _ ≤ (Fintype.card ι : ℝ) * matrixMaxNorm M :=
      mul_le_mul_of_nonneg_right hcard (matrixMaxNorm_nonneg M)
    _ = scaledMaxNorm M := (scaledMaxNorm_def M).symm

/-- Submultiplicativity of `scaledMaxNorm`:
`scaledMaxNorm (A * B) ≤ scaledMaxNorm A * scaledMaxNorm B`. -/
theorem scaledMaxNorm_mul_le (A B : Matrix ι ι ℝ) :
    scaledMaxNorm (A * B) ≤ scaledMaxNorm A * scaledMaxNorm B := by
  calc
    scaledMaxNorm (A * B) = (Fintype.card ι : ℝ) * matrixMaxNorm (A * B) := scaledMaxNorm_def _
    _ ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * matrixMaxNorm A * matrixMaxNorm B) :=
      mul_le_mul_of_nonneg_left (matrixMaxNorm_mul_le A B) (Nat.cast_nonneg _)
    _ = scaledMaxNorm A * scaledMaxNorm B := by
      rw [scaledMaxNorm_def, scaledMaxNorm_def]
      ring

/-- On a nonempty index type, every nonzero matrix has strictly positive `scaledMaxNorm`. -/
theorem scaledMaxNorm_pos_of_ne_zero [Nonempty ι] (M : Matrix ι ι ℝ) (hM : M ≠ 0) :
    0 < scaledMaxNorm M := by
  rw [scaledMaxNorm_def]
  exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (matrixMaxNorm_pos_of_ne_zero M hM)

/-- Any normed space `E` linearly equivalent to `Matrix ι ι ℝ` has norm equivalent to
`matrixMaxNorm` up to positive multiplicative constants. -/
theorem exists_norm_equiv_matrixMaxNorm_of_linearEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Matrix ι ι ℝ ≃ₗ[ℝ] E) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ M : Matrix ι ι ℝ, c * matrixMaxNorm M ≤ ‖e M‖ ∧ ‖e M‖ ≤ C * matrixMaxNorm M := by
  let flatEquiv : (ι × ι → ℝ) ≃ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
      invFun := fun M p ↦ M p.1 p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hflatNorm : ∀ M : Matrix ι ι ℝ, ‖flatEquiv.symm M‖ = matrixMaxNorm M := by
    intro M
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (matrixMaxNorm_nonneg M)).mpr fun p ↦ ?_
      rw [Real.norm_eq_abs]
      exact abs_apply_le_matrixMaxNorm M p.1 p.2
    · refine (matrixMaxNorm_le_iff (norm_nonneg _)).mpr fun i j ↦ ?_
      have hle := norm_le_pi_norm (flatEquiv.symm M) (i, j)
      rwa [Real.norm_eq_abs] at hle
  let φ : (ι × ι → ℝ) ≃ₗ[ℝ] E := flatEquiv.trans e
  have : FiniteDimensional ℝ E := Module.Finite.equiv φ
  let φL : (ι × ι → ℝ) →L[ℝ] E := φ.toLinearMap.toContinuousLinearMap
  let ψL : E →L[ℝ] (ι × ι → ℝ) := φ.symm.toLinearMap.toContinuousLinearMap
  let C : ℝ := max ‖φL‖ 1
  let K : ℝ := max ‖ψL‖ 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨K⁻¹, C, inv_pos.mpr hK, hC, fun M ↦ ⟨?_, ?_⟩⟩
  · have hle : matrixMaxNorm M ≤ K * ‖e M‖ := by
      have hψ : ψL (e M) = flatEquiv.symm M := by
        change φ.symm (e M) = flatEquiv.symm M
        simp [φ]
      calc
        matrixMaxNorm M = ‖flatEquiv.symm M‖ := (hflatNorm M).symm
        _ = ‖ψL (e M)‖ := by rw [hψ]
        _ ≤ ‖ψL‖ * ‖e M‖ := ψL.le_opNorm (e M)
        _ ≤ K * ‖e M‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    exact (inv_mul_le_iff₀ hK).mpr hle
  · have hφ : φL (flatEquiv.symm M) = e M := by
      change φ (flatEquiv.symm M) = e M
      simp [φ]
    calc
      ‖e M‖ = ‖φL (flatEquiv.symm M)‖ := by rw [hφ]
      _ ≤ ‖φL‖ * ‖flatEquiv.symm M‖ := φL.le_opNorm _
      _ = ‖φL‖ * matrixMaxNorm M := by rw [hflatNorm M]
      _ ≤ C * matrixMaxNorm M :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (matrixMaxNorm_nonneg M)

/-- Every finite-dimensional vector-space norm on `Matrix ι ι ℝ` (whose addition and `ℝ`-scalar
multiplication agree with standard matrix operations) is equivalent to `matrixMaxNorm`. -/
theorem exists_norm_equiv_matrixMaxNorm
    [instN : NormedAddCommGroup (Matrix ι ι ℝ)] [instS : NormedSpace ℝ (Matrix ι ι ℝ)]
    (hAdd : ∀ A B : Matrix ι ι ℝ, instN.add A B = Matrix.of fun i j ↦ A i j + B i j := by
      intros; ext; rfl)
    (hSMul : ∀ (r : ℝ) (A : Matrix ι ι ℝ), instS.smul r A = Matrix.of fun i j ↦ r * A i j := by
      intros; ext; rfl) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ M : Matrix ι ι ℝ, c * matrixMaxNorm M ≤ ‖M‖ ∧ ‖M‖ ≤ C * matrixMaxNorm M := by
  let linFwd : @LinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix ι ι ℝ) (Matrix ι ι ℝ)
      Matrix.addCommGroup.toAddCommMonoid instN.toAddCommGroup.toAddCommMonoid
      Matrix.module instS.toModule :=
    @LinearMap.mk ℝ ℝ _ _ (RingHom.id ℝ) (Matrix ι ι ℝ) (Matrix ι ι ℝ)
      Matrix.addCommGroup.toAddCommMonoid instN.toAddCommGroup.toAddCommMonoid
      Matrix.module instS.toModule
      (@AddHom.mk (Matrix ι ι ℝ) (Matrix ι ι ℝ)
        Matrix.addCommGroup.toAddZeroClass.toAdd instN.toAddZeroClass.toAdd
        id fun A B ↦ (hAdd A B).symm)
      fun r A ↦ (hSMul r A).symm
  let e : @LinearEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      (Matrix ι ι ℝ) (Matrix ι ι ℝ) Matrix.addCommGroup.toAddCommMonoid
      instN.toAddCommGroup.toAddCommMonoid Matrix.module instS.toModule :=
    @LinearEquiv.mk ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      (Matrix ι ι ℝ) (Matrix ι ι ℝ) Matrix.addCommGroup.toAddCommMonoid
      instN.toAddCommGroup.toAddCommMonoid Matrix.module instS.toModule
      linFwd id (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact @exists_norm_equiv_matrixMaxNorm_of_linearEquiv ι _ (Matrix ι ι ℝ) instN instS e

section LinftyOpNorm

open scoped Matrix.Norms.Operator

/-- `matrixMaxNorm` is bounded above by the `L^∞` operator norm `max_i ∑_j |M i j|`. -/
theorem matrixMaxNorm_le_linftyOpNorm (M : Matrix ι ι ℝ) :
    matrixMaxNorm M ≤ ‖M‖ := by
  refine (matrixMaxNorm_le_iff (norm_nonneg M)).mpr fun i j ↦ ?_
  simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm M i j

/-- The `L^∞` operator norm of `M` is at most `|ι| * matrixMaxNorm M`. -/
theorem linftyOpNorm_le_card_mul_matrixMaxNorm (M : Matrix ι ι ℝ) :
    ‖M‖ ≤ (Fintype.card ι : ℝ) * matrixMaxNorm M := by
  rw [Matrix.linfty_opNorm_def]
  let B : ℝ≥0 :=
    ⟨(Fintype.card ι : ℝ) * matrixMaxNorm M,
      mul_nonneg (Nat.cast_nonneg _) (matrixMaxNorm_nonneg M)⟩
  change (((Finset.univ : Finset ι).sup fun i : ι ↦ ∑ j : ι, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤ (B : ℝ)
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_)
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  calc
    ∑ j : ι, (‖M i j‖₊ : ℝ) = ∑ j : ι, |M i j| := by simp_rw [coe_nnNorm, Real.norm_eq_abs]
    _ ≤ ∑ _j : ι, matrixMaxNorm M :=
      Finset.sum_le_sum fun j _ ↦ abs_apply_le_matrixMaxNorm M i j
    _ = (B : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl

end LinftyOpNorm

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

/-- `matrixMaxNorm` is bounded above by the Frobenius norm `(∑_{i,j} |M i j|^2)^{1/2}`. -/
theorem matrixMaxNorm_le_frobeniusNorm (M : Matrix ι ι ℝ) :
    matrixMaxNorm M ≤ ‖M‖ := by
  refine (matrixMaxNorm_le_iff (norm_nonneg M)).mpr fun i j ↦ ?_
  simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm M i j

/-- The Frobenius norm of `M` is at most `|ι| * matrixMaxNorm M`. -/
theorem frobeniusNorm_le_card_mul_matrixMaxNorm (M : Matrix ι ι ℝ) :
    ‖M‖ ≤ (Fintype.card ι : ℝ) * matrixMaxNorm M := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_iff.mpr
    ⟨mul_nonneg (Nat.cast_nonneg _) (matrixMaxNorm_nonneg M), ?_⟩
  calc
    ∑ i : ι, ∑ j : ι, ‖M i j‖ ^ (2 : ℝ)
      = ∑ i : ι, ∑ j : ι, |M i j| ^ 2 := by simp_rw [Real.norm_eq_abs, Real.rpow_two]
    _ ≤ ∑ _i : ι, ∑ _j : ι, matrixMaxNorm M ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_matrixMaxNorm M i j) 2
    _ = ((Fintype.card ι : ℝ) * matrixMaxNorm M) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end FrobeniusNorm

end MatrixNorms

section AbsMatrix

variable {ι : Type*}

/-- Entrywise absolute-value matrix `Matrix.of fun i j ↦ |M i j|`. -/
noncomputable def absMatrix (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ |M i j|

/-- Explicit unfolding of `absMatrix`. -/
theorem absMatrix_def (M : Matrix ι ι ℝ) :
    absMatrix M = Matrix.of fun i j ↦ |M i j| := by
  rfl

/-- Entrywise evaluation of `absMatrix`. -/
@[simp, grind =]
theorem absMatrix_apply (M : Matrix ι ι ℝ) (i j : ι) :
    absMatrix M i j = |M i j| := by
  rfl

/-- Every entry of `absMatrix M` is nonnegative. -/
theorem absMatrix_nonneg (M : Matrix ι ι ℝ) (i j : ι) :
    0 ≤ absMatrix M i j :=
  abs_nonneg (M i j)

/-- For an entrywise nonnegative matrix `M`, `absMatrix M = M`. -/
theorem absMatrix_eq_self_of_nonneg {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    absMatrix M = M := by
  ext i j
  exact abs_of_nonneg (hM i j)

/-- Entrywise absolute value preserves `matrixMaxNorm`. -/
@[simp]
theorem matrixMaxNorm_absMatrix [Fintype ι] (M : Matrix ι ι ℝ) :
    matrixMaxNorm (absMatrix M) = matrixMaxNorm M := by
  refine le_antisymm ?_ ?_
  · refine (matrixMaxNorm_le_iff (matrixMaxNorm_nonneg M)).mpr fun i j ↦ ?_
    rw [absMatrix_apply, abs_abs]
    exact abs_apply_le_matrixMaxNorm M i j
  · refine (matrixMaxNorm_le_iff (matrixMaxNorm_nonneg (absMatrix M))).mpr fun i j ↦ ?_
    have h := abs_apply_le_matrixMaxNorm (absMatrix M) i j
    rwa [absMatrix_apply, abs_abs] at h

end AbsMatrix

/-! ### Part 2: Random matrix products over i.i.d. path space -/

section PathLaw

variable {κ : Type*} [MeasurableSpace κ]

/-- The i.i.d. infinite product measure `ν^{⊗ ℕ}` on one-sided infinite paths `ℕ → κ`. -/
noncomputable def prodLaw (ν : Measure κ) : Measure (ℕ → κ) :=
  Measure.infinitePi (fun _ : ℕ ↦ ν)

/-- Explicit unfolding of `prodLaw` as `Measure.infinitePi`. -/
theorem prodLaw_def (ν : Measure κ) :
    prodLaw ν = Measure.infinitePi (fun _ : ℕ ↦ ν) := by
  rfl

/-- When `ν` is a probability measure on `κ`, `prodLaw ν` is a probability measure on `ℕ → κ`. -/
scoped instance instIsProbabilityMeasureProdLaw (ν : Measure κ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (prodLaw ν) := by
  rw [prodLaw_def]
  infer_instance

/-- `prodLaw ν` is always a finite measure (a probability measure when `ν` is a probability
measure, and the zero measure otherwise). -/
scoped instance instIsFiniteMeasureProdLaw (ν : Measure κ) : IsFiniteMeasure (prodLaw ν) := by
  by_cases h : IsProbabilityMeasure ν
  · have : IsProbabilityMeasure (prodLaw ν) := instIsProbabilityMeasureProdLaw ν
    infer_instance
  · classical
    have hnot : ¬ ∀ _ : ℕ, IsProbabilityMeasure ν := fun hall ↦ h (hall 0)
    rw [prodLaw_def, Measure.infinitePi, dite_eq_right_iff.mpr fun hall ↦ (hnot hall).elim]
    infer_instance

/-- Under any probability measure `ν`, the one-sided Bernoulli shift `TauCeti.Probability.shift κ`
is ergodic with respect to `prodLaw ν`. -/
theorem ergodic_shift_prodLaw (ν : Measure κ) [IsProbabilityMeasure ν] :
    Ergodic (TauCeti.Probability.shift κ) (prodLaw ν) :=
  Measure.ergodic_shift_infinitePi_const ν

/-- Under any probability measure `ν`, the one-sided shift `TauCeti.Probability.shift κ` preserves
`prodLaw ν`. -/
theorem measurePreserving_shift_prodLaw (ν : Measure κ) [IsProbabilityMeasure ν] :
    MeasurePreserving (TauCeti.Probability.shift κ) (prodLaw ν) (prodLaw ν) :=
  (ergodic_shift_prodLaw ν).toMeasurePreserving

end PathLaw

open scoped Papers.arxiv_2509_18944

section RandMatProdAlgebraic

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Right-multiplied random product of `n` matrices along a sample path `ω : ℕ → κ`, defined by
`randMatProd mats 0 ω = 1` and `randMatProd mats (n + 1) ω = randMatProd mats n ω * mats (ω n)`. -/
def randMatProd (mats : κ → Matrix ι ι ℝ) : ℕ → (ℕ → κ) → Matrix ι ι ℝ
  | 0, _ => 1
  | n + 1, ω => randMatProd mats n ω * mats (ω n)

/-- At length `0`, the random matrix product is the identity matrix. -/
@[simp, grind =]
theorem randMatProd_zero (mats : κ → Matrix ι ι ℝ) (ω : ℕ → κ) :
    randMatProd mats 0 ω = 1 := by
  rfl

/-- At length `n + 1`, `randMatProd` multiplies on the right by `mats (ω n)`. -/
@[simp, grind =]
theorem randMatProd_succ (mats : κ → Matrix ι ι ℝ) (n : ℕ) (ω : ℕ → κ) :
    randMatProd mats (n + 1) ω = randMatProd mats n ω * mats (ω n) := by
  rfl

/-- At length `1`, the random matrix product equals `mats (ω 0)`. -/
theorem randMatProd_one (mats : κ → Matrix ι ι ℝ) (ω : ℕ → κ) :
    randMatProd mats 1 ω = mats (ω 0) := by
  simp

/-- Cocycle / multiplicativity identity along iterates of the one-sided shift:
`randMatProd mats (m + n) ω = randMatProd mats m ω * randMatProd mats n ((shift κ)^[m] ω)`. -/
theorem randMatProd_add (mats : κ → Matrix ι ι ℝ) (m n : ℕ) (ω : ℕ → κ) :
    randMatProd mats (m + n) ω =
      randMatProd mats m ω * randMatProd mats n ((TauCeti.Probability.shift κ)^[m] ω) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, randMatProd_succ, ih, randMatProd_succ, Matrix.mul_assoc,
      TauCeti.Probability.shift_iterate_apply, Nat.add_comm n m]

/-- `randMatProd mats n ω` depends only on the first `n` coordinates of `ω`. -/
theorem randMatProd_congr (mats : κ → Matrix ι ι ℝ) (n : ℕ) {ω₁ ω₂ : ℕ → κ}
    (h : ∀ k < n, ω₁ k = ω₂ k) :
    randMatProd mats n ω₁ = randMatProd mats n ω₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [randMatProd_succ, randMatProd_succ, ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk),
      h n (Nat.lt_succ_self n)]

/-- If every matrix `mats c` has nonnegative entries, then every product `randMatProd mats n ω`
has nonnegative entries. -/
theorem randMatProd_nonneg {mats : κ → Matrix ι ι ℝ} (hm : ∀ c i j, 0 ≤ mats c i j)
    (n : ℕ) (ω : ℕ → κ) (i j : ι) :
    0 ≤ randMatProd mats n ω i j := by
  induction n generalizing i j with
  | zero =>
    rw [randMatProd_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [randMatProd_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (hm (ω n) l j)

/-- Deterministic uniform bound on `matrixMaxNorm (randMatProd mats n ω)` over a finite alphabet
`κ`. -/
theorem matrixMaxNorm_randMatProd_le [Fintype κ] (mats : κ → Matrix ι ι ℝ) (n : ℕ) (ω : ℕ → κ) :
    matrixMaxNorm (randMatProd mats n ω) ≤ (1 + ∑ c : κ, scaledMaxNorm (mats c)) ^ n := by
  set M₀ : ℝ := ∑ c : κ, scaledMaxNorm (mats c)
  have hM₀_nonneg : 0 ≤ M₀ := Finset.sum_nonneg fun c _ ↦ scaledMaxNorm_nonneg (mats c)
  induction n with
  | zero =>
    rw [randMatProd_zero, pow_zero]
    refine (matrixMaxNorm_le_iff zero_le_one).mpr fun i j ↦ ?_
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    have hstep : scaledMaxNorm (mats (ω n)) ≤ 1 + M₀ := by
      have hle : scaledMaxNorm (mats (ω n)) ≤ M₀ :=
        Finset.single_le_sum (fun c _ ↦ scaledMaxNorm_nonneg (mats c)) (Finset.mem_univ (ω n))
      linarith
    calc
      matrixMaxNorm (randMatProd mats (n + 1) ω)
        = matrixMaxNorm (randMatProd mats n ω * mats (ω n)) := rfl
      _ ≤ (Fintype.card ι : ℝ) * matrixMaxNorm (randMatProd mats n ω) *
            matrixMaxNorm (mats (ω n)) :=
        matrixMaxNorm_mul_le _ _
      _ = matrixMaxNorm (randMatProd mats n ω) * scaledMaxNorm (mats (ω n)) := by
        rw [scaledMaxNorm_def]
        ring
      _ ≤ (1 + M₀) ^ n * (1 + M₀) :=
        mul_le_mul ih hstep (scaledMaxNorm_nonneg _) (by positivity)
      _ = (1 + M₀) ^ (n + 1) := (pow_succ _ _).symm

/-- Entrywise dominance of `randMatProd mats n ω` by the product of entrywise absolute-value
matrices `absMatrix (mats c)`. -/
theorem abs_randMatProd_apply_le (mats : κ → Matrix ι ι ℝ) (n : ℕ) (ω : ℕ → κ) (i j : ι) :
    |(randMatProd mats n ω) i j| ≤ randMatProd (fun c ↦ absMatrix (mats c)) n ω i j := by
  induction n generalizing i j with
  | zero =>
    rw [randMatProd_zero, randMatProd_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [randMatProd_succ, randMatProd_succ, Matrix.mul_apply, Matrix.mul_apply]
    calc
      |∑ l, randMatProd mats n ω i l * mats (ω n) l j|
        ≤ ∑ l, |randMatProd mats n ω i l * mats (ω n) l j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l, |randMatProd mats n ω i l| * |mats (ω n) l j| := by simp_rw [abs_mul]
      _ ≤ ∑ l, randMatProd (fun c ↦ absMatrix (mats c)) n ω i l *
            absMatrix (mats (ω n)) l j :=
        Finset.sum_le_sum fun l _ ↦ by
          rw [absMatrix_apply]
          exact mul_le_mul_of_nonneg_right (ih i l) (abs_nonneg _)

/-- Max-norm dominance of `randMatProd mats n ω` by the product of entrywise absolute-value
matrices `absMatrix (mats c)`. -/
theorem matrixMaxNorm_randMatProd_le_abs (mats : κ → Matrix ι ι ℝ) (n : ℕ) (ω : ℕ → κ) :
    matrixMaxNorm (randMatProd mats n ω) ≤
      matrixMaxNorm (randMatProd (fun c ↦ absMatrix (mats c)) n ω) := by
  refine (matrixMaxNorm_le_iff (matrixMaxNorm_nonneg _)).mpr fun i j ↦ ?_
  calc
    |(randMatProd mats n ω) i j|
      ≤ randMatProd (fun c ↦ absMatrix (mats c)) n ω i j :=
        abs_randMatProd_apply_le mats n ω i j
    _ ≤ |randMatProd (fun c ↦ absMatrix (mats c)) n ω i j| := le_abs_self _
    _ ≤ matrixMaxNorm (randMatProd (fun c ↦ absMatrix (mats c)) n ω) :=
        abs_apply_le_matrixMaxNorm _ i j

/-- Auxiliary finite-prefix matrix product on `Finset.range m → κ` matching `randMatProd mats m`. -/
private def prefixMatProd (mats : κ → Matrix ι ι ℝ) :
    ∀ m : ℕ, (Finset.range m → κ) → Matrix ι ι ℝ
  | 0, _ => 1
  | m + 1, u =>
    prefixMatProd mats m
      (fun k ↦ u ⟨k.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp k.2))⟩) *
      mats (u ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m)⟩)

private theorem prefixMatProd_restrict_eq (mats : κ → Matrix ι ι ℝ) (m : ℕ) (ω : ℕ → κ) :
    prefixMatProd mats m ((Finset.range m).restrict ω) = randMatProd mats m ω := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [prefixMatProd, randMatProd_succ]
    rw [← ih]
    rfl

end RandMatProdAlgebraic

section ExpectationMatrixBasic

variable {κ ι : Type*} [MeasurableSpace κ]

/-- Entrywise expectation matrix `Matrix.of fun i j ↦ ∫ c, mats c i j ∂ν` associated to a family of
matrices `mats : κ → Matrix ι ι ℝ` and a measure `ν` on `κ`. -/
noncomputable def expectationMatrix (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ c, mats c i j ∂ν

/-- Explicit unfolding of `expectationMatrix`. -/
theorem expectationMatrix_def (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) :
    expectationMatrix mats ν = Matrix.of fun i j ↦ ∫ c, mats c i j ∂ν := by
  rfl

/-- Entrywise evaluation of `expectationMatrix`. -/
@[simp, grind =]
theorem expectationMatrix_apply (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) (i j : ι) :
    expectationMatrix mats ν i j = ∫ c, mats c i j ∂ν := by
  rfl

/-- If every matrix `mats c` is entrywise nonnegative, then `expectationMatrix mats ν` is entrywise
nonnegative. -/
theorem expectationMatrix_nonneg {mats : κ → Matrix ι ι ℝ} {ν : Measure κ}
    (hm : ∀ c i j, 0 ≤ mats c i j) (i j : ι) :
    0 ≤ expectationMatrix mats ν i j := by
  rw [expectationMatrix_apply]
  exact integral_nonneg fun c ↦ hm c i j

/-- Over a finite measurable singleton alphabet `κ` and a finite measure `ν`, each entry of
`expectationMatrix mats ν` expands as the finite weighted sum `∑ c, ν.real {c} * mats c i j`. -/
theorem expectationMatrix_apply_eq_sum [Fintype κ] [MeasurableSingletonClass κ]
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsFiniteMeasure ν] (i j : ι) :
    expectationMatrix mats ν i j = ∑ c : κ, ν.real {c} * mats c i j := by
  rw [expectationMatrix_apply, integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul]

/-- Entrywise expectation of the entrywise absolute-value matrices
`Matrix.of fun i j ↦ ∫ c, |mats c i j| ∂ν`. -/
noncomputable def absExpectationMatrix (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) : Matrix ι ι ℝ :=
  expectationMatrix (fun c ↦ absMatrix (mats c)) ν

/-- Explicit unfolding of `absExpectationMatrix`. -/
theorem absExpectationMatrix_def (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) :
    absExpectationMatrix mats ν = expectationMatrix (fun c ↦ absMatrix (mats c)) ν := by
  rfl

/-- Entrywise evaluation of `absExpectationMatrix`. -/
@[simp, grind =]
theorem absExpectationMatrix_apply (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) (i j : ι) :
    absExpectationMatrix mats ν i j = ∫ c, |mats c i j| ∂ν := by
  rfl

/-- Every entry of `absExpectationMatrix mats ν` is nonnegative. -/
theorem absExpectationMatrix_nonneg (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) (i j : ι) :
    0 ≤ absExpectationMatrix mats ν i j :=
  expectationMatrix_nonneg (fun c i' j' ↦ absMatrix_nonneg (mats c) i' j') i j

/-- When every matrix `mats c` is entrywise nonnegative, `absExpectationMatrix mats ν` agrees with
`expectationMatrix mats ν`. -/
theorem absExpectationMatrix_eq_of_nonneg {mats : κ → Matrix ι ι ℝ} {ν : Measure κ}
    (hm : ∀ c i j, 0 ≤ mats c i j) :
    absExpectationMatrix mats ν = expectationMatrix mats ν := by
  have h : (fun c ↦ absMatrix (mats c)) = mats :=
    funext fun c ↦ absMatrix_eq_self_of_nonneg (hm c)
  rw [absExpectationMatrix_def, h]

/-- Over a finite measurable singleton alphabet `κ` and a finite measure `ν`, each entry of
`absExpectationMatrix mats ν` expands as `∑ c, ν.real {c} * |mats c i j|`. -/
theorem absExpectationMatrix_apply_eq_sum [Fintype κ] [MeasurableSingletonClass κ]
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsFiniteMeasure ν] (i j : ι) :
    absExpectationMatrix mats ν i j = ∑ c : κ, ν.real {c} * |mats c i j| := by
  rw [absExpectationMatrix_def, expectationMatrix_apply_eq_sum]
  simp_rw [absMatrix_apply]

end ExpectationMatrixBasic

section RandMatProdMeasure

variable {κ ι : Type*} [MeasurableSpace κ] [Fintype ι] [DecidableEq ι]

/-- Entrywise measurability of `randMatProd mats n` whenever each matrix entry `c ↦ mats c i j` is
measurable. -/
theorem measurable_randMatProd_apply (mats : κ → Matrix ι ι ℝ)
    (hm : ∀ i j, Measurable (fun c ↦ mats c i j)) (n : ℕ) (i j : ι) :
    Measurable (fun ω ↦ (randMatProd mats n ω) i j) := by
  induction n generalizing i j with
  | zero =>
    simp only [randMatProd_zero]
    exact measurable_const
  | succ n ih =>
    simp_rw [randMatProd_succ, Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      (ih i l).mul ((hm l j).comp (measurable_pi_apply n))

private theorem measurable_prefixMatProd_apply (mats : κ → Matrix ι ι ℝ)
    (hm : ∀ i j, Measurable (fun c ↦ mats c i j)) (m : ℕ) (i j : ι) :
    Measurable (fun u : Finset.range m → κ ↦ (prefixMatProd mats m u) i j) := by
  induction m generalizing i j with
  | zero =>
    simp only [prefixMatProd]
    exact measurable_const
  | succ m ih =>
    simp_rw [prefixMatProd, Matrix.mul_apply]
    refine Finset.measurable_sum Finset.univ fun l _ ↦ ?_
    have hproj : Measurable (fun u : Finset.range (m + 1) → κ ↦
        fun k : Finset.range m ↦
          u ⟨k.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp k.2))⟩) :=
      measurable_pi_iff.mpr fun k ↦ by
        let idx : Finset.range (m + 1) :=
          ⟨k.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp k.2))⟩
        exact measurable_pi_apply idx
    let topIdx : Finset.range (m + 1) := ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m)⟩
    exact ((ih i l).comp hproj).mul ((hm l j).comp (measurable_pi_apply topIdx))

/-- Over a finite discrete alphabet `κ`, every entry `ω ↦ (randMatProd mats n ω) i j` is integrable
with respect to `prodLaw ν`. -/
theorem integrable_randMatProd_apply [Finite κ] [DiscreteMeasurableSpace κ]
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) (n : ℕ) (i j : ι) :
    Integrable (fun ω ↦ (randMatProd mats n ω) i j) (prodLaw ν) := by
  cases nonempty_fintype κ
  have hm := measurable_randMatProd_apply mats (fun _ _ ↦ Measurable.of_discrete) n i j
  refine Integrable.of_bound hm.aestronglyMeasurable
    ((1 + ∑ c : κ, scaledMaxNorm (mats c)) ^ n) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_apply_le_matrixMaxNorm _ i j).trans (matrixMaxNorm_randMatProd_le mats n ω)

private theorem measurable_finset_sup_nnreal {Ω α : Type*} [MeasurableSpace Ω]
    (s : Finset α) {g : α → Ω → ℝ≥0} (hg : ∀ a ∈ s, Measurable (g a)) :
    Measurable (fun ω ↦ s.sup fun a ↦ g a ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact measurable_const
  | insert a s ha ih =>
    simp_rw [Finset.sup_insert]
    exact (hg a (Finset.mem_insert_self a s)).sup
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

/-- Over a finite discrete alphabet `κ`, `ω ↦ matrixMaxNorm (randMatProd mats n ω)` is integrable
with respect to `prodLaw ν`. -/
theorem integrable_matrixMaxNorm_randMatProd [Finite κ] [DiscreteMeasurableSpace κ]
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) (n : ℕ) :
    Integrable (fun ω ↦ matrixMaxNorm (randMatProd mats n ω)) (prodLaw ν) := by
  cases nonempty_fintype κ
  have hmeas_sup : Measurable (fun ω : ℕ → κ ↦
      (Finset.univ : Finset ι).sup fun i ↦
        (Finset.univ : Finset ι).sup fun j ↦ ‖randMatProd mats n ω i j‖₊) :=
    measurable_finset_sup_nnreal Finset.univ fun i _ ↦
      measurable_finset_sup_nnreal Finset.univ fun j _ ↦
        (measurable_randMatProd_apply mats (fun _ _ ↦ Measurable.of_discrete) n i j).nnNorm
  have hmeas : Measurable (fun ω ↦ matrixMaxNorm (randMatProd mats n ω)) := by
    have heq : (fun ω ↦ matrixMaxNorm (randMatProd mats n ω)) =
        fun ω ↦ (((Finset.univ : Finset ι).sup fun i ↦
          (Finset.univ : Finset ι).sup fun j ↦ ‖randMatProd mats n ω i j‖₊ : ℝ≥0) : ℝ) := by
      funext ω
      exact Matrix.norm_eq_sup_sup_nnNorm (randMatProd mats n ω)
    rw [heq]
    exact NNReal.continuous_coe.measurable.comp hmeas_sup
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    ((1 + ∑ c : κ, scaledMaxNorm (mats c)) ^ n) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (matrixMaxNorm_nonneg _)]
  exact matrixMaxNorm_randMatProd_le mats n ω

/-- **Fundamental expectation identity for i.i.d. random matrix products**: under a probability
measure `ν` on a finite discrete alphabet `κ`, the expectation of each entry of the `n`-step random
product equals the corresponding entry of the `n`-th power of the expectation matrix:
`∫ ω, (randMatProd mats n ω) i j ∂(prodLaw ν) = ((expectationMatrix mats ν) ^ n) i j`. -/
theorem integral_randMatProd_apply_eq_pow [Finite κ] [DiscreteMeasurableSpace κ]
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν] (n : ℕ) (i j : ι) :
    ∫ ω, (randMatProd mats n ω) i j ∂(prodLaw ν) = ((expectationMatrix mats ν) ^ n) i j := by
  cases nonempty_fintype κ
  induction n generalizing i j with
  | zero =>
    simp [randMatProd_zero]
  | succ n ih =>
    have hcoord : iIndepFun (fun k (ω : ℕ → κ) ↦ ω k) (prodLaw ν) := by
      rw [prodLaw_def]
      exact iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
    have hdisj : Disjoint (Finset.range n) ({n} : Finset ℕ) :=
      Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
    have hblock :
        IndepFun (fun (ω : ℕ → κ) (k : Finset.range n) ↦ ω k)
          (fun (ω : ℕ → κ) (k : ({n} : Finset ℕ)) ↦ ω k) (prodLaw ν) :=
      hcoord.indepFun_finset (Finset.range n) {n} hdisj fun k ↦ measurable_pi_apply k
    have hindep : ∀ l : ι,
        IndepFun (fun ω ↦ (randMatProd mats n ω) i l) (fun ω ↦ mats (ω n) l j) (prodLaw ν) := by
      intro l
      have hstep_m : Measurable (fun c : κ ↦ mats c l j) := Measurable.of_discrete
      have hcomp := hblock.comp
        (measurable_prefixMatProd_apply mats (fun _ _ ↦ Measurable.of_discrete) n i l)
        (hstep_m.comp (measurable_pi_apply ⟨n, Finset.mem_singleton_self n⟩))
      refine hcomp.congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
      exact congrArg (fun M : Matrix ι ι ℝ ↦ M i l) (prefixMatProd_restrict_eq mats n ω)
    have hint_step : ∀ l : ι, Integrable (fun ω : ℕ → κ ↦ mats (ω n) l j) (prodLaw ν) := by
      intro l
      have hstep_m : Measurable (fun c : κ ↦ mats c l j) := Measurable.of_discrete
      let B : ℝ := ∑ c : κ, |mats c l j|
      refine Integrable.of_bound
        (hstep_m.comp (measurable_pi_apply n)).aestronglyMeasurable B
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun c : κ ↦ |mats c l j|)
        (fun c _ ↦ abs_nonneg _) (Finset.mem_univ (ω n))
    have hint_mul : ∀ l ∈ (Finset.univ : Finset ι),
        Integrable (fun ω ↦ (randMatProd mats n ω) i l * mats (ω n) l j) (prodLaw ν) :=
      fun l _ ↦ (hindep l).integrable_mul (integrable_randMatProd_apply mats ν n i l) (hint_step l)
    have heval_int : ∀ l : ι,
        ∫ ω, mats (ω n) l j ∂(prodLaw ν) = expectationMatrix mats ν l j := by
      intro l
      have hstep_m : Measurable (fun c : κ ↦ mats c l j) := Measurable.of_discrete
      have hpi : Measurable (fun ω : ℕ → κ ↦ ω n) := measurable_pi_apply n
      have hmap : (prodLaw ν).map (fun ω : ℕ → κ ↦ ω n) = ν := by
        rw [prodLaw_def]
        exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) n
      calc
        ∫ ω, mats (ω n) l j ∂(prodLaw ν)
          = ∫ c, mats c l j ∂((prodLaw ν).map (fun ω : ℕ → κ ↦ ω n)) :=
            (integral_map hpi.aemeasurable hstep_m.aestronglyMeasurable).symm
        _ = ∫ c, mats c l j ∂ν := by rw [hmap]
        _ = expectationMatrix mats ν l j := (expectationMatrix_apply mats ν l j).symm
    simp_rw [randMatProd_succ, Matrix.mul_apply]
    rw [integral_finsetSum Finset.univ hint_mul]
    have hterm : ∀ l : ι,
        ∫ ω, (randMatProd mats n ω) i l * mats (ω n) l j ∂(prodLaw ν) =
          ((expectationMatrix mats ν) ^ n) i l * expectationMatrix mats ν l j := by
      intro l
      rw [(hindep l).integral_fun_mul_eq_mul_integral
        (integrable_randMatProd_apply mats ν n i l).aestronglyMeasurable
        (hint_step l).aestronglyMeasurable, ih i l, heval_int l]
    simp_rw [hterm]
    rw [← Matrix.mul_apply, ← pow_succ]

end RandMatProdMeasure

/-! ### Part 3: Binary Bernoulli matrix product specialization -/

section BinarySpecialization

variable {ι : Type*}

/-- Binary matrix selector returning `A` on `true` and `B` on `false`. -/
def boolMatChoice (A B : Matrix ι ι ℝ) : Bool → Matrix ι ι ℝ :=
  fun b ↦ if b then A else B

/-- Explicit unfolding of `boolMatChoice`. -/
theorem boolMatChoice_def (A B : Matrix ι ι ℝ) :
    boolMatChoice A B = fun b ↦ if b then A else B := by
  rfl

/-- Evaluation of `boolMatChoice` at `true`. -/
@[simp, grind =]
theorem boolMatChoice_true (A B : Matrix ι ι ℝ) :
    boolMatChoice A B true = A := by
  rfl

/-- Evaluation of `boolMatChoice` at `false`. -/
@[simp, grind =]
theorem boolMatChoice_false (A B : Matrix ι ι ℝ) :
    boolMatChoice A B false = B := by
  rfl

/-- Bernoulli probability measure on `Bool` assigning mass `p` to `true` and `1 - p` to `false`. -/
noncomputable def binaryLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨p, hp0, hp1⟩

/-- Explicit unfolding of `binaryLaw` as `ProbabilityTheory.bernoulliMeasure`. -/
theorem binaryLaw_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryLaw p hp0 hp1 = ProbabilityTheory.bernoulliMeasure true false ⟨p, hp0, hp1⟩ := by
  rfl

/-- `binaryLaw p hp0 hp1` is a probability measure on `Bool`. -/
scoped instance instIsProbabilityMeasureBinaryLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (binaryLaw p hp0 hp1) := by
  rw [binaryLaw_def]
  infer_instance

open scoped Papers.arxiv_2509_18944

/-- Real-valued measure of `{true}` under `binaryLaw p hp0 hp1`. -/
@[simp, grind =]
theorem binaryLaw_real_singleton_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (binaryLaw p hp0 hp1).real {true} = p := by
  rw [binaryLaw_def]
  exact ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
    (measurableSet_singleton true) (Set.mem_singleton true) (by simp)

/-- Real-valued measure of `{false}` under `binaryLaw p hp0 hp1`. -/
@[simp, grind =]
theorem binaryLaw_real_singleton_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (binaryLaw p hp0 hp1).real {false} = 1 - p := by
  rw [binaryLaw_def]
  exact ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem _
    (measurableSet_singleton false) (by simp) (Set.mem_singleton false)

/-- Measure of `{true}` under `binaryLaw p hp0 hp1`. -/
@[simp, grind =]
theorem binaryLaw_singleton_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryLaw p hp0 hp1 {true} = ENNReal.ofReal p := by
  calc
    binaryLaw p hp0 hp1 {true}
      = ENNReal.ofReal ((binaryLaw p hp0 hp1).real {true}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ = ENNReal.ofReal p := by rw [binaryLaw_real_singleton_true p hp0 hp1]

/-- Measure of `{false}` under `binaryLaw p hp0 hp1`. -/
@[simp, grind =]
theorem binaryLaw_singleton_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryLaw p hp0 hp1 {false} = ENNReal.ofReal (1 - p) := by
  calc
    binaryLaw p hp0 hp1 {false}
      = ENNReal.ofReal ((binaryLaw p hp0 hp1).real {false}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ = ENNReal.ofReal (1 - p) := by rw [binaryLaw_real_singleton_false p hp0 hp1]

/-- Expectation matrix `p • A + (1 - p) • B` for a binary Bernoulli choice between `A` and `B`. -/
noncomputable def binaryExpectation (p : ℝ) (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  p • A + (1 - p) • B

/-- Explicit unfolding of `binaryExpectation`. -/
theorem binaryExpectation_def (p : ℝ) (A B : Matrix ι ι ℝ) :
    binaryExpectation p A B = p • A + (1 - p) • B := by
  rfl

/-- Entrywise evaluation of `binaryExpectation`. -/
@[simp, grind =]
theorem binaryExpectation_apply (p : ℝ) (A B : Matrix ι ι ℝ) (i j : ι) :
    binaryExpectation p A B i j = p * A i j + (1 - p) * B i j := by
  rfl

/-- The general `expectationMatrix` of `boolMatChoice A B` under `binaryLaw p hp0 hp1` equals
`binaryExpectation p A B`. -/
@[simp, grind =]
theorem expectationMatrix_boolMatChoice_binaryLaw (A B : Matrix ι ι ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectationMatrix (boolMatChoice A B) (binaryLaw p hp0 hp1) = binaryExpectation p A B := by
  ext i j
  simp [expectationMatrix_apply, binaryLaw_def, ProbabilityTheory.integral_bernoulliMeasure]

/-- Expectation matrix `p • absMatrix A + (1 - p) • absMatrix B` of the entrywise absolute values
for a binary Bernoulli choice between `A` and `B`. -/
noncomputable def binaryAbsExpectation (p : ℝ) (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  p • absMatrix A + (1 - p) • absMatrix B

/-- Explicit unfolding of `binaryAbsExpectation`. -/
theorem binaryAbsExpectation_def (p : ℝ) (A B : Matrix ι ι ℝ) :
    binaryAbsExpectation p A B = p • absMatrix A + (1 - p) • absMatrix B := by
  rfl

/-- Entrywise evaluation of `binaryAbsExpectation`. -/
@[simp, grind =]
theorem binaryAbsExpectation_apply (p : ℝ) (A B : Matrix ι ι ℝ) (i j : ι) :
    binaryAbsExpectation p A B i j = p * |A i j| + (1 - p) * |B i j| := by
  rfl

/-- When `0 ≤ p ≤ 1`, every entry of `binaryAbsExpectation p A B` is nonnegative. -/
theorem binaryAbsExpectation_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A B : Matrix ι ι ℝ) (i j : ι) :
    0 ≤ binaryAbsExpectation p A B i j := by
  rw [binaryAbsExpectation_apply]
  exact add_nonneg (mul_nonneg hp0 (abs_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hp1) (abs_nonneg _))

/-- When `A` and `B` are entrywise nonnegative, `binaryAbsExpectation p A B` agrees with
`binaryExpectation p A B`. -/
theorem binaryAbsExpectation_eq_of_nonneg {p : ℝ} {A B : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    binaryAbsExpectation p A B = binaryExpectation p A B := by
  rw [binaryAbsExpectation_def, absMatrix_eq_self_of_nonneg hA,
    absMatrix_eq_self_of_nonneg hB, binaryExpectation_def]

/-- The general `absExpectationMatrix` of `boolMatChoice A B` under `binaryLaw p hp0 hp1` equals
`binaryAbsExpectation p A B`. -/
@[simp, grind =]
theorem absExpectationMatrix_boolMatChoice_binaryLaw (A B : Matrix ι ι ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    absExpectationMatrix (boolMatChoice A B) (binaryLaw p hp0 hp1) =
      binaryAbsExpectation p A B := by
  ext i j
  simp [absExpectationMatrix_apply, binaryLaw_def, ProbabilityTheory.integral_bernoulliMeasure]

/-- The i.i.d. Bernoulli path law on `ℕ → Bool` with parameter `p ∈ [0, 1]`. -/
noncomputable def binaryProdLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure (ℕ → Bool) :=
  prodLaw (binaryLaw p hp0 hp1)

/-- Explicit unfolding of `binaryProdLaw`. -/
theorem binaryProdLaw_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryProdLaw p hp0 hp1 = prodLaw (binaryLaw p hp0 hp1) := by
  rfl

/-- `binaryProdLaw p hp0 hp1` is a probability measure on `ℕ → Bool`. -/
scoped instance instIsProbabilityMeasureBinaryProdLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (binaryProdLaw p hp0 hp1) := by
  rw [binaryProdLaw_def]
  infer_instance

/-- The one-sided shift `TauCeti.Probability.shift Bool` is ergodic for
`binaryProdLaw p hp0 hp1`. -/
theorem ergodic_shift_binaryProdLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Ergodic (TauCeti.Probability.shift Bool) (binaryProdLaw p hp0 hp1) := by
  rw [binaryProdLaw_def]
  exact ergodic_shift_prodLaw (binaryLaw p hp0 hp1)

/-- The one-sided shift `TauCeti.Probability.shift Bool` preserves `binaryProdLaw p hp0 hp1`. -/
theorem measurePreserving_shift_binaryProdLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MeasurePreserving (TauCeti.Probability.shift Bool)
      (binaryProdLaw p hp0 hp1) (binaryProdLaw p hp0 hp1) :=
  (ergodic_shift_binaryProdLaw p hp0 hp1).toMeasurePreserving

section BinaryProduct

variable [Fintype ι] [DecidableEq ι]

/-- Binary random matrix product choosing `A` when `ω k = true` and `B` when `ω k = false`. -/
def binaryRandMatProd (A B : Matrix ι ι ℝ) : ℕ → (ℕ → Bool) → Matrix ι ι ℝ :=
  randMatProd (boolMatChoice A B)

/-- Explicit unfolding of `binaryRandMatProd`. -/
theorem binaryRandMatProd_def (A B : Matrix ι ι ℝ) :
    binaryRandMatProd A B = randMatProd (boolMatChoice A B) := by
  rfl

/-- At length `0`, `binaryRandMatProd` is the identity matrix. -/
@[simp, grind =]
theorem binaryRandMatProd_zero (A B : Matrix ι ι ℝ) (ω : ℕ → Bool) :
    binaryRandMatProd A B 0 ω = 1 := by
  rfl

/-- At length `n + 1`, `binaryRandMatProd` multiplies on the right by `boolMatChoice A B (ω n)`. -/
@[simp, grind =]
theorem binaryRandMatProd_succ (A B : Matrix ι ι ℝ) (n : ℕ) (ω : ℕ → Bool) :
    binaryRandMatProd A B (n + 1) ω = binaryRandMatProd A B n ω * boolMatChoice A B (ω n) := by
  rfl

/-- At length `1`, `binaryRandMatProd` evaluates to `boolMatChoice A B (ω 0)`. -/
theorem binaryRandMatProd_one (A B : Matrix ι ι ℝ) (ω : ℕ → Bool) :
    binaryRandMatProd A B 1 ω = boolMatChoice A B (ω 0) :=
  randMatProd_one (boolMatChoice A B) ω

/-- Shift cocycle identity for `binaryRandMatProd`. -/
theorem binaryRandMatProd_add (A B : Matrix ι ι ℝ) (m n : ℕ) (ω : ℕ → Bool) :
    binaryRandMatProd A B (m + n) ω =
      binaryRandMatProd A B m ω *
        binaryRandMatProd A B n ((TauCeti.Probability.shift Bool)^[m] ω) :=
  randMatProd_add (boolMatChoice A B) m n ω

/-- Entrywise nonnegativity of `binaryRandMatProd A B n ω` when both `A` and `B` have nonnegative
entries. -/
theorem binaryRandMatProd_nonneg {A B : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (n : ℕ) (ω : ℕ → Bool) (i j : ι) :
    0 ≤ binaryRandMatProd A B n ω i j :=
  randMatProd_nonneg (fun b i' j' ↦ by cases b <;> simp [hA i' j', hB i' j']) n ω i j

/-- Entrywise dominance of `binaryRandMatProd A B n ω` by
`binaryRandMatProd (absMatrix A) (absMatrix B) n ω`. -/
theorem abs_binaryRandMatProd_apply_le (A B : Matrix ι ι ℝ) (n : ℕ) (ω : ℕ → Bool) (i j : ι) :
    |(binaryRandMatProd A B n ω) i j| ≤
      binaryRandMatProd (absMatrix A) (absMatrix B) n ω i j := by
  have hchoice : (fun b ↦ absMatrix (boolMatChoice A B b)) =
      boolMatChoice (absMatrix A) (absMatrix B) := by
    funext b
    cases b <;> rfl
  rw [binaryRandMatProd_def, binaryRandMatProd_def, ← hchoice]
  exact abs_randMatProd_apply_le (boolMatChoice A B) n ω i j

/-- Every entry of `binaryRandMatProd A B n` is integrable under `binaryProdLaw p hp0 hp1`. -/
theorem integrable_binaryRandMatProd_apply (A B : Matrix ι ι ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (i j : ι) :
    Integrable (fun ω ↦ (binaryRandMatProd A B n ω) i j) (binaryProdLaw p hp0 hp1) :=
  integrable_randMatProd_apply (boolMatChoice A B) (binaryLaw p hp0 hp1) n i j

/-- `matrixMaxNorm` of `binaryRandMatProd A B n` is integrable under `binaryProdLaw p hp0 hp1`. -/
theorem integrable_matrixMaxNorm_binaryRandMatProd (A B : Matrix ι ι ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    Integrable (fun ω ↦ matrixMaxNorm (binaryRandMatProd A B n ω)) (binaryProdLaw p hp0 hp1) :=
  integrable_matrixMaxNorm_randMatProd (boolMatChoice A B) (binaryLaw p hp0 hp1) n

/-- Entrywise expectation of the `n`-step binary Bernoulli random matrix product equals the
corresponding entry of `(p • A + (1 - p) • B) ^ n`. -/
theorem integral_binaryRandMatProd_apply_eq_pow (A B : Matrix ι ι ℝ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (i j : ι) :
    ∫ ω, (binaryRandMatProd A B n ω) i j ∂(binaryProdLaw p hp0 hp1) =
      ((binaryExpectation p A B) ^ n) i j := by
  rw [binaryRandMatProd_def, binaryProdLaw_def, integral_randMatProd_apply_eq_pow,
    expectationMatrix_boolMatChoice_binaryLaw]

end BinaryProduct

end BinarySpecialization

end Papers.arxiv_2509_18944
