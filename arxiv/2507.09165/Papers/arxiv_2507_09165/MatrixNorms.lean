module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shucheng Kang, Haoyu Han, Antoine Groudiev, and Heng Yang, "Factorization-free Orthogonal
Projection onto the Positive Semidefinite Cone with Composite Polynomial Filtering",
arXiv:2507.09165 (2025), https://arxiv.org/abs/2507.09165. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Scalar ReLU/Sign and Disambiguated Matrix Norm Equivalences

Scalar activation/sign functions and canonical matrix norms for the factorization-free PSD cone
projection framework of Kang, Han, Groudiev, and Yang (`arXiv:2507.09165`):
1. **Scalar ReLU and sign**: `frelu`, `freluIcc`, and `signPaper` (`1 / 2` at `0`), with
   `frelu x = (x + |x|) / 2 = (1 / 2) * x * (1 + signPaper x)`.
2. **Disambiguated matrix norms**: `frobNorm`, `l2OpNorm`, and `infOpNorm` wrapping Mathlib's
   canonical scoped `Matrix.Norms.Frobenius`, `Matrix.Norms.L2Operator`, and
   `Matrix.Norms.Operator` instances without typeclass diamonds.
3. **Matrix norm equivalences and spectral bounds**:
   `‖X‖₂ ≤ ‖X‖_F ≤ √n ‖X‖₂`, `‖X‖₂ ≤ ‖X‖_∞ ≤ √n ‖X‖₂` for symmetric `X`, and functional
   calculus `cfc` bounds.

## Main declarations

`Papers.arxiv_2507_09165.frelu`, `Papers.arxiv_2507_09165.freluIcc`,
`Papers.arxiv_2507_09165.signPaper`, `Papers.arxiv_2507_09165.frobNorm`,
`Papers.arxiv_2507_09165.l2OpNorm`, `Papers.arxiv_2507_09165.infOpNorm`,
`Papers.arxiv_2507_09165.l2OpNorm_le_frobNorm`,
`Papers.arxiv_2507_09165.frobNorm_le_sqrt_card_mul_l2OpNorm`,
`Papers.arxiv_2507_09165.l2OpNorm_le_infOpNorm_of_isHermitian`,
`Papers.arxiv_2507_09165.infOpNorm_le_sqrt_card_mul_l2OpNorm_of_isHermitian`,
`Papers.arxiv_2507_09165.l2OpNorm_cfc_le`, `Papers.arxiv_2507_09165.frobNorm_cfc_le`.

## Source correspondence

Compiled TeX in `arXiv:2507.09165`:
- `sections/intro-new.tex`: scalar ReLU `\mathrm{f}_{\mathrm{ReLU}}(x) = \max\{x, 0\}`.
- `sections/method_new.tex`: `\label{eq:comp:sign}` (`signPaper` and `frelu` identity), and the
  matrix norm equivalence inequalities `‖X‖₂ ≤ ‖X‖_F ≤ √n ‖X‖₂` and `‖X‖₂ ≤ ‖X‖_∞ ≤ √n ‖X‖₂`.
-/

public section

open scoped Real Matrix

namespace Papers.arxiv_2507_09165

/-! ### 1. Scalar ReLU and Paper Sign Function -/

section ScalarFunctions

/-- Scalar ReLU activation $\mathrm{f}_{\mathrm{ReLU}}(x) = \max(x, 0)$. -/
noncomputable def frelu (x : ℝ) : ℝ := max x 0

/-- Definitional unfolding of `frelu`. -/
theorem frelu_def : frelu = fun x : ℝ ↦ max x 0 := by rfl

/-- Pointwise evaluation of `frelu`. -/
@[simp, grind =] theorem frelu_apply (x : ℝ) : frelu x = max x 0 := by rfl

/-- `frelu x` is nonnegative for every real `x`. -/
theorem frelu_nonneg (x : ℝ) : 0 ≤ frelu x := le_max_right x 0

/-- For nonnegative `x`, `frelu x = x`. -/
theorem frelu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : frelu x = x := max_eq_left hx

/-- For nonpositive `x`, `frelu x = 0`. -/
theorem frelu_of_nonpos {x : ℝ} (hx : x ≤ 0) : frelu x = 0 := max_eq_right hx

/-- `frelu` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_frelu : Continuous frelu := continuous_id.max continuous_const

/-- Expresses `frelu x` via absolute value: `frelu x = (x + |x|) / 2`. -/
theorem frelu_eq_add_abs_div_two (x : ℝ) : frelu x = (x + |x|) / 2 := by
  rcases le_total 0 x with hx | hx
  · rw [frelu_of_nonneg hx, abs_of_nonneg hx]; ring
  · rw [frelu_of_nonpos hx, abs_of_nonpos hx]; ring

/-- The continuous scalar ReLU map `x ↦ frelu x` on `Set.Icc (-1 : ℝ) 1`. -/
noncomputable def freluIcc : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ frelu x.1, continuous_frelu.comp continuous_subtype_val⟩

/-- Definitional unfolding of `freluIcc`. -/
theorem freluIcc_def :
    freluIcc = ⟨fun x ↦ frelu x.1, continuous_frelu.comp continuous_subtype_val⟩ := by rfl

/-- Pointwise evaluation of `freluIcc`. -/
@[simp, grind =]
theorem freluIcc_apply (x : Set.Icc (-1 : ℝ) 1) : freluIcc x = frelu x.1 := by rfl

/-- Paper sign function mapping `x > 0` to `1`, `0` to `1 / 2`, and `x < 0` to `-1`. -/
noncomputable def signPaper (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x = 0 then (1 / 2 : ℝ) else -1

/-- Definitional unfolding of `signPaper`. -/
theorem signPaper_def :
    signPaper = fun x : ℝ ↦ if 0 < x then 1 else if x = 0 then (1 / 2 : ℝ) else -1 := by rfl

/-- On strictly positive reals, `signPaper x = 1`. -/
@[simp] theorem signPaper_pos {x : ℝ} (hx : 0 < x) : signPaper x = 1 := by simp [signPaper, hx]

/-- At zero, `signPaper 0 = 1 / 2`. -/
@[simp] theorem signPaper_zero : signPaper 0 = 1 / 2 := by simp [signPaper]

/-- On strictly negative reals, `signPaper x = -1`. -/
@[simp] theorem signPaper_neg {x : ℝ} (hx : x < 0) : signPaper x = -1 := by
  simp [signPaper, hx.not_gt, hx.ne]

/-- On nonzero reals `x ≠ 0`, `signPaper` is odd: `signPaper (-x) = -signPaper x`. -/
theorem signPaper_neg_of_ne_zero {x : ℝ} (hx : x ≠ 0) : signPaper (-x) = -signPaper x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [signPaper_neg h, signPaper_pos (neg_pos.mpr h), neg_neg]
  · exact absurd h hx
  · rw [signPaper_pos h, signPaper_neg (neg_neg_of_pos h)]

/-- On nonzero reals `x ≠ 0`, `signPaper x` equals `Real.sign x`. -/
theorem signPaper_eq_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : signPaper x = Real.sign x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [signPaper_neg h, Real.sign_of_neg h]
  · exact absurd h hx
  · rw [signPaper_pos h, Real.sign_of_pos h]

/-- Identity expressing `frelu` via `signPaper` for all `x : ℝ`. -/
theorem frelu_eq_half_mul_one_add_signPaper (x : ℝ) :
    frelu x = (1 / 2 : ℝ) * x * (1 + signPaper x) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [frelu_of_nonpos h.le, signPaper_neg h]; ring
  · simp
  · rw [frelu_of_nonneg h.le, signPaper_pos h]; ring

end ScalarFunctions

/-! ### 2. Disambiguated Matrix Norms -/

section FrobNorm

open scoped Matrix.Norms.Frobenius

/-- Explicit Frobenius norm wrapper on `Matrix m n ℝ`, avoiding scoped norm-instance diamonds. -/
noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ := ‖A‖

/-- Definitional unfolding of `frobNorm` via `Matrix.Norms.Frobenius`. -/
theorem frobNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A = ‖A‖ := by rfl

/-- `frobNorm` is nonnegative. -/
theorem frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNorm A := norm_nonneg A

/-- The Frobenius norm of the zero matrix is `0`. -/
@[simp] theorem frobNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobNorm (0 : Matrix m n ℝ) = 0 := norm_zero

/-- Scalar homogeneity of `frobNorm`. -/
theorem frobNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  rw [frobNorm_def, frobNorm_def, norm_smul, Real.norm_eq_abs]

/-- Symmetry of Frobenius distance: `frobNorm (A - B) = frobNorm (B - A)`. -/
theorem frobNorm_sub_comm {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A - B) = frobNorm (B - A) := norm_sub_rev A B

/-- Triangle inequality for `frobNorm`. -/
theorem frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := norm_add_le A B

/-- Squared Frobenius norm as the double sum of squared entries. -/
theorem frobNorm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [frobNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- `frobNorm A = 0` if and only if `A = 0`. -/
@[simp] theorem frobNorm_eq_zero {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} :
    frobNorm A = 0 ↔ A = 0 := norm_eq_zero

end FrobNorm

section L2OpNorm

open scoped Matrix.Norms.L2Operator

/-- Explicit Euclidean `ℓ²` operator norm wrapper on `Matrix m n ℝ`, avoiding scoped norm-instance
diamonds. -/
noncomputable def l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ := ‖A‖

/-- Definitional unfolding of `l2OpNorm` via `Matrix.Norms.L2Operator`. -/
theorem l2OpNorm_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    l2OpNorm A = ‖A‖ := by rfl

/-- `l2OpNorm` is nonnegative. -/
theorem l2OpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : 0 ≤ l2OpNorm A := norm_nonneg A

/-- The `ℓ²` operator norm of the zero matrix is `0`. -/
@[simp] theorem l2OpNorm_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    l2OpNorm (0 : Matrix m n ℝ) = 0 := norm_zero

/-- Scalar homogeneity of `l2OpNorm`. -/
theorem l2OpNorm_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (c : ℝ) (A : Matrix m n ℝ) : l2OpNorm (c • A) = |c| * l2OpNorm A := by
  rw [l2OpNorm_def, l2OpNorm_def, norm_smul, Real.norm_eq_abs]

/-- Symmetry of `ℓ²` operator distance: `l2OpNorm (A - B) = l2OpNorm (B - A)`. -/
theorem l2OpNorm_sub_comm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) : l2OpNorm (A - B) = l2OpNorm (B - A) := norm_sub_rev A B

/-- Triangle inequality for `l2OpNorm`. -/
theorem l2OpNorm_add_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) : l2OpNorm (A + B) ≤ l2OpNorm A + l2OpNorm B := norm_add_le A B

/-- `l2OpNorm A = 0` if and only if `A = 0`. -/
@[simp] theorem l2OpNorm_eq_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} : l2OpNorm A = 0 ↔ A = 0 := norm_eq_zero

/-- Submultiplicativity of `l2OpNorm`. -/
theorem l2OpNorm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    l2OpNorm (A * B) ≤ l2OpNorm A * l2OpNorm B := Matrix.l2_opNorm_mul A B

/-- For a real symmetric matrix `A`, `l2OpNorm A` equals the sup norm of its eigenvalue family. -/
theorem l2OpNorm_eq_norm_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    l2OpNorm A = ‖hA.eigenvalues‖ := hA.l2_opNorm_eq_norm_eigenvalues

private lemma l2OpNorm_eq_toEuclideanCLM_norm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    l2OpNorm A = ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A‖ := rfl

private lemma l2OpNorm_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ x)‖ ≤ l2OpNorm A * ‖x‖ := A.l2_opNorm_mulVec x

end L2OpNorm

section InfOpNorm

open scoped Matrix.Norms.Operator

/-- Explicit row-sum infinity operator norm wrapper `‖A‖_∞ = sup_i ∑_j |A i j|` on `Matrix m n ℝ`,
delegating to Mathlib's scoped `Matrix.Norms.Operator` instance. -/
noncomputable def infOpNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ := ‖A‖

/-- Definitional unfolding of `infOpNorm` via `Matrix.Norms.Operator`. -/
theorem infOpNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    infOpNorm A = ‖A‖ := by rfl

/-- `infOpNorm` is nonnegative. -/
theorem infOpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ infOpNorm A := norm_nonneg A

/-- The infinity operator norm of the zero matrix is `0`. -/
@[simp] theorem infOpNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    infOpNorm (0 : Matrix m n ℝ) = 0 := norm_zero

/-- On an empty row index type, `infOpNorm A = 0`. -/
@[simp] theorem infOpNorm_of_isEmpty {m n : Type*} [Fintype m] [Fintype n] [IsEmpty m]
    (A : Matrix m n ℝ) : infOpNorm A = 0 := by
  rw [infOpNorm_def, Matrix.linfty_opNorm_def, Finset.univ_eq_empty, Finset.sup_empty]; simp

/-- Scalar homogeneity of `infOpNorm`. -/
theorem infOpNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    infOpNorm (c • A) = |c| * infOpNorm A := by
  rw [infOpNorm_def, infOpNorm_def, norm_smul, Real.norm_eq_abs]

/-- Every row `ℓ¹` sum is bounded by `infOpNorm A`. -/
theorem row_sum_abs_le_infOpNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) : ∑ j : n, |A i j| ≤ infOpNorm A := by
  have hle : ∑ j : n, ‖A i j‖₊ ≤ Finset.univ.sup fun k ↦ ∑ j : n, ‖A k j‖₊ :=
    Finset.le_sup (f := fun k ↦ ∑ j : n, ‖A k j‖₊) (Finset.mem_univ i)
  rw [infOpNorm_def, Matrix.linfty_opNorm_def]
  simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hle

/-- Characterization of `infOpNorm A ≤ c` for `0 ≤ c` via row `ℓ¹` sums. -/
theorem infOpNorm_le_iff {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {c : ℝ}
    (hc : 0 ≤ c) : infOpNorm A ≤ c ↔ ∀ i : m, ∑ j : n, |A i j| ≤ c := by
  refine ⟨fun h i ↦ (row_sum_abs_le_infOpNorm A i).trans h, fun h ↦ ?_⟩
  rw [infOpNorm_def, Matrix.linfty_opNorm_def, ← NNReal.coe_mk c hc, NNReal.coe_le_coe,
    Finset.sup_le_iff]
  intro i _
  rw [← NNReal.coe_le_coe]
  simpa [Real.norm_eq_abs] using h i

/-- On a nonempty row index type, `infOpNorm A` equals the `Finset.sup'` of row `ℓ¹` norms. -/
theorem infOpNorm_eq_sup' {m n : Type*} [Fintype m] [Fintype n] [Nonempty m]
    (A : Matrix m n ℝ) :
    infOpNorm A = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : n, |A i j| := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ j : n, |A i j| :=
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
      (Finset.le_sup' (fun i ↦ ∑ j : n, |A i j|) (Finset.mem_univ i₀))
  refine le_antisymm ?_ ?_
  · rw [infOpNorm_le_iff hnn]
    exact fun i ↦ Finset.le_sup' (fun k ↦ ∑ j : n, |A k j|) (Finset.mem_univ i)
  · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ row_sum_abs_le_infOpNorm A i

end InfOpNorm

/-! ### 3. Matrix Norm Equivalences and Functional-Calculus Norm Bounds -/

section NormEquivalence

/-- The `ℓ²` operator norm is bounded above by the Frobenius norm for every real matrix. -/
theorem l2OpNorm_le_frobNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : l2OpNorm A ≤ frobNorm A := by
  rw [l2OpNorm_eq_toEuclideanCLM_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobNorm_nonneg A) (norm_nonneg x))).mp ?_
  rw [mul_pow, frobNorm_sq_eq_sum_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : ‖(((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A) x) i‖ ^ 2 = (∑ j : n, A i j * x j) ^ 2 := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)
  rw [hcoord]
  refine hcs.trans_eq ?_
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- The Frobenius norm is bounded above by `√(Fintype.card n)` times the `ℓ²` operator norm. -/
theorem frobNorm_le_sqrt_card_mul_l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : frobNorm A ≤ √(Fintype.card n : ℝ) * l2OpNorm A := by
  rw [frobNorm_def, l2OpNorm_def]
  exact Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm A

/-- For a real symmetric matrix `A`, `l2OpNorm A ≤ infOpNorm A`. -/
theorem l2OpNorm_le_infOpNorm_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    l2OpNorm A ≤ infOpNorm A := by
  rw [l2OpNorm_eq_norm_eigenvalues hA, pi_norm_le_iff_of_nonneg (infOpNorm_nonneg A)]
  intro i
  rw [Real.norm_eq_abs]
  let v : n → ℝ := ⇑(hA.eigenvectorBasis i)
  have _ : Nonempty n := ⟨i⟩
  obtain ⟨k, -, hk_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j : n ↦ |v j|) Finset.univ_nonempty
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hnorm := hA.eigenvectorBasis.orthonormal.norm_eq_one i
    have hv_zero : hA.eigenvectorBasis i = 0 := by ext j; exact congrFun hv0 j
    rw [hv_zero, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hvk_pos : 0 < |v k| := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
    exact (abs_pos.mpr hj).trans_le (hk_max j (Finset.mem_univ j))
  have heig : (A *ᵥ v) k = hA.eigenvalues i * v k := by
    simpa only [v, Pi.smul_apply, smul_eq_mul] using congrFun (hA.mulVec_eigenvectorBasis i) k
  have hmul : |hA.eigenvalues i| * |v k| ≤ infOpNorm A * |v k| := by
    calc |hA.eigenvalues i| * |v k|
        = |hA.eigenvalues i * v k| := (abs_mul _ _).symm
      _ = |(A *ᵥ v) k| := by rw [heig]
      _ = |∑ j : n, A k j * v j| := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : n, |A k j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : n, |A k j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : n, |A k j| * |v k| := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hk_max j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j : n, |A k j|) * |v k| := (Finset.sum_mul _ _ _).symm
      _ ≤ infOpNorm A * |v k| :=
          mul_le_mul_of_nonneg_right (row_sum_abs_le_infOpNorm A k) (abs_nonneg _)
  exact le_of_mul_le_mul_right hmul hvk_pos

/-- For a real symmetric matrix `A`, `infOpNorm A ≤ √(Fintype.card n) * l2OpNorm A`. -/
theorem infOpNorm_le_sqrt_card_mul_l2OpNorm_of_isHermitian {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    infOpNorm A ≤ √(Fintype.card n : ℝ) * l2OpNorm A := by
  rw [infOpNorm_le_iff (mul_nonneg (Real.sqrt_nonneg _) (l2OpNorm_nonneg A))]
  intro i
  have hrow_sq : (∑ j : n, |A i j|) ^ 2 ≤ (Fintype.card n : ℝ) * ∑ j : n, A i j ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : n ↦ (1 : ℝ))
      (fun j ↦ |A i j|)
  have hcol_sq : ∑ j : n, A i j ^ 2 ≤ l2OpNorm A ^ 2 := by
    let e : EuclideanSpace ℝ n := PiLp.single 2 i (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    have hsym : ∀ j : n, A i j = A j i := fun j ↦ by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hA.eq j) i
    have hnorm : ∑ j : n, A i j ^ 2 = ‖(EuclideanSpace.equiv n ℝ).symm (A *ᵥ e)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [e, Matrix.mulVec_single, hsym j, Real.norm_eq_abs]
    rw [hnorm]
    simpa only [he, mul_one] using pow_le_pow_left₀ (norm_nonneg _) (l2OpNorm_mulVec_le A e) 2
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (l2OpNorm_nonneg A))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hrow_sq.trans (mul_le_mul_of_nonneg_left hcol_sq (Nat.cast_nonneg _))

end NormEquivalence

section FunctionalCalculusNorms

/-- Spectral `ℓ²` operator norm bound for the continuous functional calculus: if `0 ≤ δ` and
`|f μ| ≤ δ` on `spectrum ℝ X`, then `l2OpNorm (cfc f X) ≤ δ`. -/
theorem l2OpNorm_cfc_le {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℝ}
    (hX : X.IsHermitian) {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ μ ∈ spectrum ℝ X, |f μ| ≤ δ) :
    l2OpNorm (cfc f X) ≤ δ := by
  have hcfc : cfc f X = (hX.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal (f ∘ hX.eigenvalues) * (hX.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
    rw [hX.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose]
    rfl
  rw [hcfc, l2OpNorm_def, Matrix.l2_opNorm_unitary_conj, Matrix.l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg hδ]
  intro i; rw [Function.comp_apply, Real.norm_eq_abs]
  exact hf (hX.eigenvalues i) (hX.eigenvalues_mem_spectrum_real i)

/-- Spectral Frobenius norm bound for the continuous functional calculus: if `0 ≤ δ` and
`|f μ| ≤ δ` on `spectrum ℝ X`, then `frobNorm (cfc f X) ≤ √(Fintype.card n) * δ`. -/
theorem frobNorm_cfc_le {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℝ}
    (hX : X.IsHermitian) {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ μ ∈ spectrum ℝ X, |f μ| ≤ δ) :
    frobNorm (cfc f X) ≤ √(Fintype.card n : ℝ) * δ :=
  (frobNorm_le_sqrt_card_mul_l2OpNorm _).trans
    (mul_le_mul_of_nonneg_left (l2OpNorm_cfc_le hX hδ hf) (Real.sqrt_nonneg _))

end FunctionalCalculusNorms

end Papers.arxiv_2507_09165
