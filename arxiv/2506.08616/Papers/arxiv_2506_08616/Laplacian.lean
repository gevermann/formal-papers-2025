module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Fageot, Peva Blanchard, Gilles
   Bareilles, Lê-Nguyên Hoang, "Generalizing while preserving monotonicity in comparison-based
   preference learning models", arXiv:2506.08616, https://arxiv.org/abs/2506.08616. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Basic

/-!
# Laplacian, Super-Laplacian, Diffusion, and Good Embedding Matrices

Matrix-theoretic foundation for linear Generalized Bradley–Terry (GBT) preference learning models
with prior similarities and feature embeddings over finite alternative and feature sets:

1. **Difference vectors, Laplacians, and single-edge Laplacians**: `diffVec`, `IsLaplacian`, zero
   row-sum equivalence, closure laws, Dirichlet energy identity, `PosSemidef`, `edgeLaplacian`.
2. **Super-Laplacian and max-diagonally dominant matrices**: `IsSuperLaplacian`, strict row
   diagonal dominance, `PosDef`, `IsUnit`, closure laws, `IsMaxDiagDominant`,
   `IsStrictlyMaxDiagDominant`.
3. **Inverse of a super-Laplacian, sub-stochastic walk, and `diagDom`**: nonnegativity and strict
   max-diagonal dominance of `Δ⁻¹`, `Δ = D (1 - P)` via `superLaplacianSubStochastic`, and
   `0 < diagDom Y` for Laplacian `Y` on `[Nontrivial Alt]`.
4. **Good and diffusion embeddings**: `gramMatrix`, invertibility of `1 + X * Y`, symmetry and
   scaling of `(1 + X * Y)⁻¹ * X`, `IsGoodGramFor`, `IsGoodFor`, `IsGoodEmbedding`, `IsGoodGram`,
   `IsDiffusionEmbedding`, and `IsDiffusionEmbedding.isGoodEmbedding`.
5. **One-hot and residual embeddings**: `oneHotMatrix`, `IsOneHotEncoding`, `partialOneHotMatrix`,
   `IsSubOneHotEncoding`, `stackEmbeddings`, `appendScaledIdentity`, and diffusion/goodness of both
   `x` and `appendScaledIdentity x s`.

## Main declarations

- `diffVec`, `IsLaplacian`, `IsLaplacian.quadraticForm_eq_half_sum_erase`,
  `IsLaplacian.posSemidef`, `edgeLaplacian`, `isLaplacian_edgeLaplacian`.
- `IsSuperLaplacian`, `IsMaxDiagDominant`, `IsStrictlyMaxDiagDominant`,
  `IsSuperLaplacian.inv_nonneg`, `IsSuperLaplacian.inv_strictlyMaxDiagDominant`,
  `IsSuperLaplacian.inv_isMaxDiagDominant`, `superLaplacianSubStochastic`, `diagDom`.
- `gramMatrix`, `isUnit_one_add_mul_of_posSemidef`, `one_add_smul_mul_inv_mul_smul`,
  `IsGoodGramFor`, `IsGoodFor`, `IsGoodEmbedding`, `IsGoodGram`, `IsDiffusionEmbedding`,
  `IsDiffusionEmbedding.isGoodEmbedding`.
- `oneHotMatrix`, `IsOneHotEncoding`, `IsSubOneHotEncoding`, `appendScaledIdentity`,
  `IsOneHotEncoding.isDiffusionEmbedding`,
  `isDiffusionEmbedding_appendScaledIdentity_of_isOneHotEncoding`.

## Source correspondence

- `learning.tex` (lines 38–47, 91–106, 148–158): `IsLaplacian`,
  `IsLaplacian.quadraticForm_eq_half_sum_erase`, `IsSuperLaplacian`, `IsDiffusionEmbedding`,
  `oneHotMatrix`, `IsOneHotEncoding`, `appendScaledIdentity`.
- `heat.tex` (lines 101–102, 139–147, 214–234): `edgeLaplacian`, `IsGoodGramFor`, `IsGoodFor`,
  `IsGoodEmbedding`, `IsDiffusionEmbedding.isGoodEmbedding`.
- `app_prooflemmasuperlaplacian.tex` (lines 4–47): `IsSuperLaplacian.inv_nonneg`,
  `IsSuperLaplacian.inv_strictlyMaxDiagDominant`, `IsSuperLaplacian.inv_isMaxDiagDominant`,
  `superLaplacianSubStochastic`, `IsSuperLaplacian.eq_diagonal_mul_one_sub`.
- `app_theoonehot.tex` (lines 4–54): `IsOneHotEncoding.isDiffusionEmbedding`,
  `isDiffusionEmbedding_appendScaledIdentity_of_isOneHotEncoding`.
- `app_A2D1.tex` (lines 6–8): `IsMaxDiagDominant`.
- `app_XproofI.tex` (lines 11, 59–60): `diagDom`, `diagDom_le_sub`, `IsLaplacian.diagDom_pos`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix
open scoped ComplexOrder Topology

namespace Papers.arxiv_2506_08616

/-! ### 1. Difference vectors, Laplacian matrices, and single-edge Laplacians -/

section DiffVec
variable {Alt : Type*} [DecidableEq Alt]

/-- The signed pair indicator vector `e_a - e_b` (`e_{ab}`) for alternatives `a, b : Alt`. -/
def diffVec (a b : Alt) : Alt → ℝ := Pi.single a 1 - Pi.single b 1
/-- Definitional expansion of `diffVec`. -/
theorem diffVec_def (a b : Alt) : diffVec a b = (Pi.single a 1 : Alt → ℝ) - Pi.single b 1 := rfl
/-- Coordinatewise evaluation of `diffVec a b` at `c : Alt`. -/
@[simp, grind =] theorem diffVec_apply (a b c : Alt) :
    diffVec a b c = (if c = a then 1 else 0) - (if c = b then 1 else 0) := by
  simp [diffVec, Pi.single_apply]
/-- The difference vector `diffVec a a` vanishes identically. -/
@[simp] theorem diffVec_self (a : Alt) : diffVec a a = 0 := sub_self _
/-- Swapping the two alternatives negates `diffVec`. -/
theorem diffVec_swap (a b : Alt) : diffVec b a = -diffVec a b := by
  ext c; simp only [Pi.neg_apply, diffVec_apply]; ring
/-- Right dot product with `diffVec a b` extracts the score difference `θ a - θ b`. -/
@[simp] theorem dotProduct_diffVec [Fintype Alt] (θ : Alt → ℝ) (a b : Alt) :
    θ ⬝ᵥ diffVec a b = θ a - θ b := by simp [diffVec_def, dotProduct_sub]
/-- Left dot product with `diffVec a b` extracts the score difference `θ a - θ b`. -/
@[simp] theorem diffVec_dotProduct [Fintype Alt] (a b : Alt) (θ : Alt → ℝ) :
    diffVec a b ⬝ᵥ θ = θ a - θ b := by rw [dotProduct_comm, dotProduct_diffVec]
/-- Action of a square matrix `M` on `diffVec a b` computes column differences. -/
@[simp] theorem mulVec_diffVec_apply [Fintype Alt] (M : Matrix Alt Alt ℝ) (a b c : Alt) :
    (M *ᵥ diffVec a b) c = M c a - M c b := by simp [diffVec_def, mulVec_sub]
/-- Testing `M *ᵥ diffVec a b` against `e_a` extracts `M a a - M a b`. -/
theorem single_dotProduct_mulVec_diffVec [Fintype Alt] (M : Matrix Alt Alt ℝ) (a b : Alt) :
    Pi.single a (1 : ℝ) ⬝ᵥ (M *ᵥ diffVec a b) = M a a - M a b := by
  simp [single_dotProduct, one_mul, mulVec_diffVec_apply]
end DiffVec

section Laplacian
variable {Alt : Type*} [Fintype Alt] [DecidableEq Alt]

/-- A real square matrix `L` on `Alt` is a Laplacian matrix if it is symmetric, has nonpositive
off-diagonal entries, and satisfies `L a a = ∑ b ∈ Finset.univ.erase a, |L a b|` for every `a`. -/
def IsLaplacian (L : Matrix Alt Alt ℝ) : Prop :=
  L.IsSymm ∧ (∀ a b, a ≠ b → L a b ≤ 0) ∧ ∀ a, L a a = ∑ b ∈ Finset.univ.erase a, |L a b|
/-- Definitional expansion of `IsLaplacian`. -/
theorem isLaplacian_def (L : Matrix Alt Alt ℝ) : IsLaplacian L ↔ L.IsSymm ∧
    (∀ a b, a ≠ b → L a b ≤ 0) ∧ ∀ a, L a a = ∑ b ∈ Finset.univ.erase a, |L a b| := Iff.rfl
/-- Characterization of `IsLaplacian`. -/
@[grind =] theorem isLaplacian_iff {L : Matrix Alt Alt ℝ} : IsLaplacian L ↔ L.IsSymm ∧
    (∀ a b, a ≠ b → L a b ≤ 0) ∧ ∀ a, L a a = ∑ b ∈ Finset.univ.erase a, |L a b| := Iff.rfl
/-- Every Laplacian matrix is symmetric. -/
theorem IsLaplacian.isSymm {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) : L.IsSymm := hL.1
/-- Every real Laplacian matrix is Hermitian. -/
theorem IsLaplacian.isHermitian {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) : L.IsHermitian :=
  isHermitian_iff_isSymm.mpr hL.isSymm
/-- Entrywise symmetry `L a b = L b a` of a Laplacian matrix. -/
theorem IsLaplacian.apply_symm {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) (a b : Alt) :
    L a b = L b a := hL.isSymm.apply b a
/-- Off-diagonal entries of a Laplacian matrix are nonpositive. -/
theorem IsLaplacian.offDiag_nonpos {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) {a b : Alt}
    (hab : a ≠ b) : L a b ≤ 0 := hL.2.1 a b hab
/-- Each diagonal entry of a Laplacian matrix equals its off-diagonal absolute row sum. -/
theorem IsLaplacian.diag_eq_sum_abs {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) (a : Alt) :
    L a a = ∑ b ∈ Finset.univ.erase a, |L a b| := hL.2.2 a
/-- Diagonal entries of a Laplacian matrix are nonnegative. -/
theorem IsLaplacian.diag_nonneg {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) (a : Alt) :
    0 ≤ L a a := by rw [hL.diag_eq_sum_abs a]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
/-- Each diagonal entry of a Laplacian matrix equals the negated off-diagonal row sum. -/
theorem IsLaplacian.diag_eq_neg_sum_erase {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) (a : Alt) :
    L a a = -∑ b ∈ Finset.univ.erase a, L a b := by
  rw [hL.diag_eq_sum_abs a, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b hb ↦
    abs_of_nonpos (hL.offDiag_nonpos (Finset.ne_of_mem_erase hb).symm)
/-- Every row of a Laplacian matrix sums to zero. -/
theorem IsLaplacian.rowSum_eq_zero {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) (a : Alt) :
    ∑ b, L a b = 0 := by
  rw [← Finset.add_sum_erase Finset.univ (fun b ↦ L a b) (Finset.mem_univ a),
    hL.diag_eq_neg_sum_erase a, neg_add_cancel]
/-- Every column of a Laplacian matrix sums to zero. -/
theorem IsLaplacian.colSum_eq_zero {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) (b : Alt) :
    ∑ a, L a b = 0 := by simp_rw [hL.apply_symm _ b]; exact hL.rowSum_eq_zero b

/-- Equivalent characterization of `IsLaplacian` via vanishing row sums. -/
theorem isLaplacian_iff_rowSum_eq_zero {L : Matrix Alt Alt ℝ} :
    IsLaplacian L ↔ L.IsSymm ∧ (∀ a b, a ≠ b → L a b ≤ 0) ∧ ∀ a, ∑ b, L a b = 0 := by
  refine ⟨fun hL ↦ ⟨hL.isSymm, hL.2.1, hL.rowSum_eq_zero⟩,
    fun ⟨hsym, hoff, hrow⟩ ↦ ⟨hsym, hoff, fun a ↦ ?_⟩⟩
  have ha := hrow a
  rw [← Finset.add_sum_erase Finset.univ (fun b ↦ L a b) (Finset.mem_univ a)] at ha
  rw [eq_neg_of_add_eq_zero_left ha, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b hb ↦
    (abs_of_nonpos (hoff a b (Finset.ne_of_mem_erase hb).symm)).symm

/-- Every Laplacian matrix is weakly row diagonally dominant. -/
theorem IsLaplacian.isRowDiagDominant {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) :
    L.IsRowDiagDominant := fun a ↦ by
  rw [Matrix.offDiagRowSum_def, Real.norm_eq_abs, abs_of_nonneg (hL.diag_nonneg a),
    hL.diag_eq_sum_abs a]
  exact Finset.sum_le_sum fun b _ ↦ by rw [Real.norm_eq_abs]
/-- The zero matrix is a Laplacian matrix. -/
@[simp] theorem isLaplacian_zero : IsLaplacian (0 : Matrix Alt Alt ℝ) :=
  isLaplacian_iff_rowSum_eq_zero.mpr ⟨isSymm_zero, fun _ _ _ ↦ le_rfl, fun _ ↦ by simp⟩
/-- The sum of two Laplacian matrices is a Laplacian matrix. -/
theorem IsLaplacian.add {L₁ L₂ : Matrix Alt Alt ℝ} (hL₁ : IsLaplacian L₁)
    (hL₂ : IsLaplacian L₂) : IsLaplacian (L₁ + L₂) :=
  isLaplacian_iff_rowSum_eq_zero.mpr ⟨hL₁.isSymm.add hL₂.isSymm,
    fun _ _ hab ↦ add_nonpos (hL₁.offDiag_nonpos hab) (hL₂.offDiag_nonpos hab),
    fun a ↦ by simp [Matrix.add_apply, Finset.sum_add_distrib,
      hL₁.rowSum_eq_zero a, hL₂.rowSum_eq_zero a]⟩
/-- Any finite sum of Laplacian matrices is a Laplacian matrix. -/
theorem isLaplacian_sum {ι : Type*} (s : Finset ι) {f : ι → Matrix Alt Alt ℝ}
    (hf : ∀ i ∈ s, IsLaplacian (f i)) : IsLaplacian (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
/-- Scaling a Laplacian matrix by a nonnegative scalar preserves `IsLaplacian`. -/
theorem IsLaplacian.smul {c : ℝ} (hc : 0 ≤ c) {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) :
    IsLaplacian (c • L) :=
  isLaplacian_iff_rowSum_eq_zero.mpr ⟨hL.isSymm.smul c,
    fun _ _ hab ↦ mul_nonpos_of_nonneg_of_nonpos hc (hL.offDiag_nonpos hab),
    fun a ↦ by simp [Matrix.smul_apply, ← Finset.mul_sum, hL.rowSum_eq_zero a]⟩
/-- Principal reindexing along a bijection `τ : Alt' ≃ Alt` preserves `IsLaplacian`. -/
theorem IsLaplacian.submatrix_equiv {Alt' : Type*} [Fintype Alt'] [DecidableEq Alt']
    {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) (τ : Alt' ≃ Alt) :
    IsLaplacian (L.submatrix τ τ) :=
  isLaplacian_iff_rowSum_eq_zero.mpr ⟨hL.isSymm.submatrix τ,
    fun _ _ hab ↦ hL.offDiag_nonpos (τ.injective.ne hab), fun a ↦ by
      simp only [submatrix_apply]; rw [Equiv.sum_comp τ fun b ↦ L (τ a) b]
      exact hL.rowSum_eq_zero (τ a)⟩

/-- Dirichlet energy identity for Laplacian matrices: for every score vector `θ : Alt → ℝ`,
`∑ a, ∑ b, θ a * L a b * θ b = (1 / 2) * ∑ a, ∑ b ∈ Finset.univ.erase a, |L a b| * (θ a - θ b)²`. -/
theorem IsLaplacian.quadraticForm_eq_half_sum_erase {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (θ : Alt → ℝ) : (∑ a, ∑ b, θ a * L a b * θ b) =
      (1 / 2 : ℝ) * ∑ a, ∑ b ∈ Finset.univ.erase a, |L a b| * (θ a - θ b) ^ 2 := by
  have herase : ∀ a : Alt, (∑ b ∈ Finset.univ.erase a, |L a b| * (θ a - θ b) ^ 2) =
      ∑ b, (-L a b) * (θ a - θ b) ^ 2 := fun a ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun b ↦ (-L a b) * (θ a - θ b) ^ 2)
      (Finset.mem_univ a)]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add]
    exact Finset.sum_congr rfl fun b hb ↦ by
      rw [abs_of_nonpos (hL.offDiag_nonpos (Finset.ne_of_mem_erase hb).symm)]
  simp_rw [herase]
  have hexp : (∑ a, ∑ b, (-L a b) * (θ a - θ b) ^ 2) =
      -(∑ a, (∑ b, L a b) * θ a ^ 2) + 2 * (∑ a, ∑ b, θ a * L a b * θ b) -
        ∑ b, (∑ a, L a b) * θ b ^ 2 := by
    have h1 : (∑ a, ∑ b, (-L a b) * (θ a - θ b) ^ 2) =
        ∑ a, ∑ b, (-(L a b * θ a ^ 2) + 2 * (θ a * L a b * θ b) - L a b * θ b ^ 2) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_comm (f := fun a b ↦ L a b * θ b ^ 2)]; simp_rw [← Finset.sum_mul]
  rw [hexp]; simp_rw [hL.rowSum_eq_zero, hL.colSum_eq_zero, zero_mul, Finset.sum_const_zero]; ring

/-- Dot-product Dirichlet energy identity `θ ⬝ᵥ (L *ᵥ θ)` for a Laplacian matrix `L`. -/
theorem IsLaplacian.dotProduct_mulVec_eq_half_sum_erase {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L)
    (θ : Alt → ℝ) : θ ⬝ᵥ (L *ᵥ θ) =
      (1 / 2 : ℝ) * ∑ a, ∑ b ∈ Finset.univ.erase a, |L a b| * (θ a - θ b) ^ 2 := by
  rw [← hL.quadraticForm_eq_half_sum_erase θ]; simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
/-- Every Laplacian matrix is positive semidefinite. -/
theorem IsLaplacian.posSemidef {L : Matrix Alt Alt ℝ} (hL : IsLaplacian L) : L.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hL.isHermitian fun θ ↦ ?_
  change 0 ≤ θ ⬝ᵥ (L *ᵥ θ); rw [hL.dotProduct_mulVec_eq_half_sum_erase θ]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (abs_nonneg _) (sq_nonneg _))
end Laplacian

section EdgeLaplacian
variable {Alt : Type*} [DecidableEq Alt]

/-- The single-edge Laplacian matrix `S_{ab} = (e_a - e_b)(e_a - e_b)ᵀ` on `Alt` with unit weight
on `{a, b}` (and zero when `a = b`). -/
def edgeLaplacian (a b : Alt) : Matrix Alt Alt ℝ :=
  Matrix.vecMulVec (Pi.single a 1 - Pi.single b 1) (Pi.single a 1 - Pi.single b 1)
/-- Definitional expansion of `edgeLaplacian`. -/
theorem edgeLaplacian_def (a b : Alt) : edgeLaplacian a b =
    Matrix.vecMulVec (Pi.single a 1 - Pi.single b 1) (Pi.single a 1 - Pi.single b 1) := rfl
/-- Factorization of `edgeLaplacian a b` as `vecMulVec (diffVec a b) (diffVec a b)`. -/
theorem edgeLaplacian_eq_vecMulVec_diffVec (a b : Alt) :
    edgeLaplacian a b = Matrix.vecMulVec (diffVec a b) (diffVec a b) := rfl
/-- Entrywise formula for `edgeLaplacian a b`. -/
@[simp, grind =] theorem edgeLaplacian_apply (a b c d : Alt) :
    edgeLaplacian a b c d = diffVec a b c * diffVec a b d := rfl
/-- When `a = b`, `edgeLaplacian a a` is the zero matrix. -/
@[simp] theorem edgeLaplacian_self (a : Alt) : edgeLaplacian a a = 0 := by ext c d; simp
/-- Symmetry of `edgeLaplacian a b` in the edge endpoints `a` and `b`. -/
theorem edgeLaplacian_comm (a b : Alt) : edgeLaplacian a b = edgeLaplacian b a := by
  ext c d; simp only [edgeLaplacian_apply, diffVec_apply]; ring
/-- `edgeLaplacian a b` is a symmetric matrix. -/
theorem isSymm_edgeLaplacian (a b : Alt) : (edgeLaplacian a b).IsSymm := by
  ext c d; simp [mul_comm]
/-- Diagonal entry `(a, a)` of `edgeLaplacian a b` equals `1` when `a ≠ b`. -/
theorem edgeLaplacian_apply_aa {a b : Alt} (hab : a ≠ b) : edgeLaplacian a b a a = 1 := by
  simp [hab]
/-- Diagonal entry `(b, b)` of `edgeLaplacian a b` equals `1` when `a ≠ b`. -/
theorem edgeLaplacian_apply_bb {a b : Alt} (hab : a ≠ b) : edgeLaplacian a b b b = 1 := by
  simp [hab.symm]
/-- Off-diagonal entry `(a, b)` of `edgeLaplacian a b` equals `-1` when `a ≠ b`. -/
theorem edgeLaplacian_apply_ab {a b : Alt} (hab : a ≠ b) : edgeLaplacian a b a b = -1 := by
  simp [hab, hab.symm]
/-- Off-diagonal entry `(b, a)` of `edgeLaplacian a b` equals `-1` when `a ≠ b`. -/
theorem edgeLaplacian_apply_ba {a b : Alt} (hab : a ≠ b) : edgeLaplacian a b b a = -1 := by
  simp [hab, hab.symm]
/-- Entries of `edgeLaplacian a b` outside `{a, b} × {a, b}` vanish. -/
theorem edgeLaplacian_apply_other {a b c d : Alt}
    (h : (c ≠ a ∧ c ≠ b) ∨ (d ≠ a ∧ d ≠ b)) : edgeLaplacian a b c d = 0 := by
  rcases h with ⟨hca, hcb⟩ | ⟨hda, hdb⟩ <;> simp [*]

/-- Every single-edge Laplacian `edgeLaplacian a b` is a Laplacian matrix. -/
theorem isLaplacian_edgeLaplacian [Fintype Alt] (a b : Alt) : IsLaplacian (edgeLaplacian a b) := by
  refine isLaplacian_iff_rowSum_eq_zero.mpr ⟨isSymm_edgeLaplacian a b, fun c d hcd ↦ ?_, fun c ↦ ?_⟩
  · by_cases hca : c = a
    · subst hca; by_cases hdb : d = b
      · subst hdb; rw [edgeLaplacian_apply_ab hcd]; norm_num
      · rw [edgeLaplacian_apply_other (Or.inr ⟨hcd.symm, hdb⟩)]
    · by_cases hcb : c = b
      · subst hcb; by_cases hda : d = a
        · subst hda; rw [edgeLaplacian_apply_ba hcd.symm]; norm_num
        · rw [edgeLaplacian_apply_other (Or.inr ⟨hda, hcd.symm⟩)]
      · rw [edgeLaplacian_apply_other (Or.inl ⟨hca, hcb⟩)]
  · simp only [edgeLaplacian_apply, ← Finset.mul_sum]
    have hsum : ∑ d : Alt, diffVec a b d = 0 := by simp
    rw [hsum, mul_zero]

/-- Matrix-vector product of `edgeLaplacian a b` with `θ`. -/
theorem edgeLaplacian_mulVec [Fintype Alt] (a b : Alt) (θ : Alt → ℝ) :
    edgeLaplacian a b *ᵥ θ = (θ a - θ b) • diffVec a b := by
  ext c
  have hdot : (∑ d : Alt, diffVec a b d * θ d) = θ a - θ b := by
    simpa [dotProduct] using diffVec_dotProduct a b θ
  calc (edgeLaplacian a b *ᵥ θ) c
      = diffVec a b c * ∑ d : Alt, diffVec a b d * θ d := by
        simp only [mulVec, dotProduct, edgeLaplacian_apply, mul_assoc, ← Finset.mul_sum]
    _ = ((θ a - θ b) • diffVec a b) c := by rw [hdot, Pi.smul_apply, smul_eq_mul, mul_comm]
/-- Quadratic form of `edgeLaplacian a b` on `θ` equals `(θ a - θ b) ^ 2`. -/
theorem dotProduct_edgeLaplacian_mulVec [Fintype Alt] (a b : Alt) (θ : Alt → ℝ) :
    θ ⬝ᵥ (edgeLaplacian a b *ᵥ θ) = (θ a - θ b) ^ 2 := by
  rw [edgeLaplacian_mulVec, dotProduct_smul, dotProduct_diffVec, smul_eq_mul, sq]
end EdgeLaplacian

/-! ### 2. Super-Laplacian and max-diagonally dominant matrices -/

section SuperLaplacian
variable {Alt : Type*} [Fintype Alt] [DecidableEq Alt]

/-- A real square matrix `Δ` on `Alt` is a super-Laplacian matrix if it is symmetric, has
nonpositive off-diagonal entries, and satisfies `- ∑ b ∈ Finset.univ.erase a, Δ a b < Δ a a`
for every alternative `a`. -/
def IsSuperLaplacian (Δ : Matrix Alt Alt ℝ) : Prop :=
  Δ.IsSymm ∧ (∀ a b, a ≠ b → Δ a b ≤ 0) ∧ ∀ a, -(∑ b ∈ Finset.univ.erase a, Δ a b) < Δ a a
/-- Definitional expansion of `IsSuperLaplacian`. -/
theorem isSuperLaplacian_def (Δ : Matrix Alt Alt ℝ) : IsSuperLaplacian Δ ↔ Δ.IsSymm ∧
    (∀ a b, a ≠ b → Δ a b ≤ 0) ∧ ∀ a, -(∑ b ∈ Finset.univ.erase a, Δ a b) < Δ a a := Iff.rfl
/-- Characterization of `IsSuperLaplacian`. -/
@[simp, grind =] theorem isSuperLaplacian_iff {Δ : Matrix Alt Alt ℝ} : IsSuperLaplacian Δ ↔
    Δ.IsSymm ∧ (∀ a b, a ≠ b → Δ a b ≤ 0) ∧
      ∀ a, -(∑ b ∈ Finset.univ.erase a, Δ a b) < Δ a a := Iff.rfl
/-- Every super-Laplacian matrix is symmetric. -/
theorem IsSuperLaplacian.isSymm {Δ : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ) : Δ.IsSymm := hΔ.1
/-- Every real super-Laplacian matrix is Hermitian. -/
theorem IsSuperLaplacian.isHermitian {Δ : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ) :
    Δ.IsHermitian := isHermitian_iff_isSymm.mpr hΔ.isSymm
/-- Entrywise symmetry `Δ a b = Δ b a` of a super-Laplacian matrix. -/
theorem IsSuperLaplacian.apply_symm {Δ : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ) (a b : Alt) :
    Δ a b = Δ b a := hΔ.isSymm.apply b a
/-- Off-diagonal entries of a super-Laplacian matrix are nonpositive. -/
theorem IsSuperLaplacian.offDiag_nonpos {Δ : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ)
    {a b : Alt} (hab : a ≠ b) : Δ a b ≤ 0 := hΔ.2.1 a b hab
/-- Strict off-diagonal sum inequality `- ∑ b ∈ Finset.univ.erase a, Δ a b < Δ a a`. -/
theorem IsSuperLaplacian.neg_sum_erase_lt_diag {Δ : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ)
    (a : Alt) : -(∑ b ∈ Finset.univ.erase a, Δ a b) < Δ a a := hΔ.2.2 a
/-- Each off-diagonal `ℓ₁` row sum of a super-Laplacian is strictly less than the diagonal entry. -/
theorem IsSuperLaplacian.sum_abs_erase_lt_diag {Δ : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ)
    (a : Alt) : (∑ b ∈ Finset.univ.erase a, |Δ a b|) < Δ a a := by
  have heq : (∑ b ∈ Finset.univ.erase a, |Δ a b|) = -(∑ b ∈ Finset.univ.erase a, Δ a b) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b hb ↦
      abs_of_nonpos (hΔ.offDiag_nonpos (Finset.ne_of_mem_erase hb).symm)
  rw [heq]; exact hΔ.neg_sum_erase_lt_diag a
/-- Every diagonal entry of a super-Laplacian matrix is strictly positive. -/
theorem IsSuperLaplacian.diag_pos {Δ : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ) (a : Alt) :
    0 < Δ a a :=
  lt_of_le_of_lt (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hΔ.sum_abs_erase_lt_diag a)
/-- Every row sum of a super-Laplacian matrix is strictly positive. -/
theorem IsSuperLaplacian.rowSum_pos {Δ : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ) (a : Alt) :
    0 < ∑ b, Δ a b := by
  rw [← Finset.add_sum_erase Finset.univ (fun b ↦ Δ a b) (Finset.mem_univ a)]
  linarith [hΔ.neg_sum_erase_lt_diag a]
/-- Equivalent characterization of `IsSuperLaplacian` via strict positivity of every row sum. -/
theorem isSuperLaplacian_iff_rowSum_pos {Δ : Matrix Alt Alt ℝ} :
    IsSuperLaplacian Δ ↔ Δ.IsSymm ∧ (∀ a b, a ≠ b → Δ a b ≤ 0) ∧ ∀ a, 0 < ∑ b, Δ a b := by
  refine ⟨fun hΔ ↦ ⟨hΔ.isSymm, hΔ.2.1, hΔ.rowSum_pos⟩,
    fun ⟨hsym, hoff, hrow⟩ ↦ ⟨hsym, hoff, fun a ↦ ?_⟩⟩
  have ha := hrow a
  rw [← Finset.add_sum_erase Finset.univ (fun b ↦ Δ a b) (Finset.mem_univ a)] at ha; linarith
/-- Every super-Laplacian matrix is strictly row diagonally dominant. -/
theorem IsSuperLaplacian.isStrictlyRowDiagDominant {Δ : Matrix Alt Alt ℝ}
    (hΔ : IsSuperLaplacian Δ) : Δ.IsStrictlyRowDiagDominant := fun a ↦ by
  rw [Matrix.offDiagRowSum_def, Real.norm_eq_abs, abs_of_pos (hΔ.diag_pos a)]
  simpa only [Real.norm_eq_abs] using hΔ.sum_abs_erase_lt_diag a
/-- Every super-Laplacian matrix is positive definite. -/
theorem IsSuperLaplacian.posDef {Δ : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ) : Δ.PosDef :=
  hΔ.isHermitian.posDef_of_isStrictlyRowDiagDominant
    (fun a ↦ (hΔ.diag_pos a).le) hΔ.isStrictlyRowDiagDominant
/-- Every super-Laplacian matrix is invertible (`IsUnit Δ`). -/
theorem IsSuperLaplacian.isUnit {Δ : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ) : IsUnit Δ :=
  hΔ.isStrictlyRowDiagDominant.isUnit
/-- The determinant of a super-Laplacian matrix is nonzero. -/
theorem IsSuperLaplacian.det_ne_zero {Δ : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ) :
    Δ.det ≠ 0 := hΔ.isStrictlyRowDiagDominant.det_ne_zero
/-- The determinant of a super-Laplacian matrix is strictly positive. -/
theorem IsSuperLaplacian.det_pos {Δ : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ) : 0 < Δ.det :=
  hΔ.posDef.det_pos

/-- Adding a Laplacian matrix to a super-Laplacian matrix yields a super-Laplacian matrix. -/
theorem IsSuperLaplacian.add_isLaplacian {Δ Y : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ)
    (hY : IsLaplacian Y) : IsSuperLaplacian (Δ + Y) :=
  isSuperLaplacian_iff_rowSum_pos.mpr ⟨hΔ.isSymm.add hY.isSymm,
    fun _ _ hab ↦ add_nonpos (hΔ.offDiag_nonpos hab) (hY.offDiag_nonpos hab), fun a ↦ by
      simp only [Matrix.add_apply, Finset.sum_add_distrib, hY.rowSum_eq_zero a, add_zero]
      exact hΔ.rowSum_pos a⟩
/-- Adding a super-Laplacian matrix to a Laplacian matrix yields a super-Laplacian matrix. -/
theorem IsLaplacian.add_isSuperLaplacian {Y Δ : Matrix Alt Alt ℝ} (hY : IsLaplacian Y)
    (hΔ : IsSuperLaplacian Δ) : IsSuperLaplacian (Y + Δ) := add_comm Y Δ ▸ hΔ.add_isLaplacian hY
/-- The sum of two super-Laplacian matrices is a super-Laplacian matrix. -/
theorem IsSuperLaplacian.add {Δ₁ Δ₂ : Matrix Alt Alt ℝ} (hΔ₁ : IsSuperLaplacian Δ₁)
    (hΔ₂ : IsSuperLaplacian Δ₂) : IsSuperLaplacian (Δ₁ + Δ₂) :=
  isSuperLaplacian_iff_rowSum_pos.mpr ⟨hΔ₁.isSymm.add hΔ₂.isSymm,
    fun _ _ hab ↦ add_nonpos (hΔ₁.offDiag_nonpos hab) (hΔ₂.offDiag_nonpos hab), fun a ↦ by
      simp only [Matrix.add_apply, Finset.sum_add_distrib]
      exact add_pos (hΔ₁.rowSum_pos a) (hΔ₂.rowSum_pos a)⟩
/-- Scaling a super-Laplacian matrix by a positive constant preserves `IsSuperLaplacian`. -/
theorem IsSuperLaplacian.smul {c : ℝ} (hc : 0 < c) {Δ : Matrix Alt Alt ℝ}
    (hΔ : IsSuperLaplacian Δ) : IsSuperLaplacian (c • Δ) :=
  isSuperLaplacian_iff_rowSum_pos.mpr ⟨hΔ.isSymm.smul c,
    fun _ _ hab ↦ mul_nonpos_of_nonneg_of_nonpos hc.le (hΔ.offDiag_nonpos hab), fun a ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact mul_pos hc (hΔ.rowSum_pos a)⟩
/-- The identity matrix is a super-Laplacian matrix. -/
theorem isSuperLaplacian_one : IsSuperLaplacian (1 : Matrix Alt Alt ℝ) :=
  isSuperLaplacian_iff_rowSum_pos.mpr
    ⟨isSymm_one, fun _ _ hab ↦ by simp [hab], fun _ ↦ by simp [Matrix.one_apply]⟩
/-- Any positive scalar multiple `lam • 1` (`0 < lam`) of the identity is super-Laplacian. -/
theorem isSuperLaplacian_smul_one {lam : ℝ} (hlam : 0 < lam) :
    IsSuperLaplacian (lam • (1 : Matrix Alt Alt ℝ)) := isSuperLaplacian_one.smul hlam
/-- Shifting a Laplacian matrix `Y` by `lam • 1` (`0 < lam`) yields a super-Laplacian matrix. -/
theorem IsLaplacian.isSuperLaplacian_smul_one_add {lam : ℝ} (hlam : 0 < lam) {Y : Matrix Alt Alt ℝ}
    (hY : IsLaplacian Y) : IsSuperLaplacian (lam • (1 : Matrix Alt Alt ℝ) + Y) :=
  (isSuperLaplacian_smul_one hlam).add_isLaplacian hY
/-- For every Laplacian matrix `Y`, `1 + Y` is a super-Laplacian matrix. -/
theorem IsLaplacian.isSuperLaplacian_one_add {Y : Matrix Alt Alt ℝ} (hY : IsLaplacian Y) :
    IsSuperLaplacian (1 + Y) := isSuperLaplacian_one.add_isLaplacian hY
/-- Principal reindexing along a bijection `τ : Alt' ≃ Alt` preserves `IsSuperLaplacian`. -/
theorem IsSuperLaplacian.submatrix_equiv {Alt' : Type*} [Fintype Alt'] [DecidableEq Alt']
    {Δ : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ) (τ : Alt' ≃ Alt) :
    IsSuperLaplacian (Δ.submatrix τ τ) :=
  isSuperLaplacian_iff_rowSum_pos.mpr ⟨hΔ.isSymm.submatrix τ,
    fun _ _ hab ↦ hΔ.offDiag_nonpos (τ.injective.ne hab), fun a ↦ by
      simp only [submatrix_apply]; rw [Equiv.sum_comp τ fun b ↦ Δ (τ a) b]
      exact hΔ.rowSum_pos (τ a)⟩
end SuperLaplacian

section MaxDiagDominant
variable {Alt : Type*}

/-- A real square matrix `M` on `Alt` is max-diagonally dominant if `M a b ≤ M a a` for all
`a, b : Alt`. -/
def IsMaxDiagDominant (M : Matrix Alt Alt ℝ) : Prop := ∀ a b : Alt, M a b ≤ M a a
/-- Definitional expansion of `IsMaxDiagDominant`. -/
theorem isMaxDiagDominant_def (M : Matrix Alt Alt ℝ) :
    IsMaxDiagDominant M ↔ ∀ a b : Alt, M a b ≤ M a a := Iff.rfl
/-- Characterization of `IsMaxDiagDominant`. -/
@[simp, grind =] theorem isMaxDiagDominant_iff {M : Matrix Alt Alt ℝ} :
    IsMaxDiagDominant M ↔ ∀ a b : Alt, M a b ≤ M a a := Iff.rfl
/-- Equivalent nonnegativity form `0 ≤ M a a - M a b` of `IsMaxDiagDominant`. -/
theorem isMaxDiagDominant_iff_sub_nonneg {M : Matrix Alt Alt ℝ} :
    IsMaxDiagDominant M ↔ ∀ a b : Alt, 0 ≤ M a a - M a b := by simp [IsMaxDiagDominant, sub_nonneg]
/-- Vector-form characterization of `IsMaxDiagDominant` via `e_a ⬝ᵥ (M *ᵥ e_{ab}) ≥ 0`. -/
theorem isMaxDiagDominant_iff_dotProduct_diffVec [Fintype Alt] [DecidableEq Alt]
    {M : Matrix Alt Alt ℝ} :
    IsMaxDiagDominant M ↔ ∀ a b : Alt, 0 ≤ Pi.single a (1 : ℝ) ⬝ᵥ (M *ᵥ diffVec a b) := by simp
/-- A real square matrix `M` on `Alt` is strictly max-diagonally dominant if `M a b < M a a` for
all distinct pairs `a ≠ b`. -/
def IsStrictlyMaxDiagDominant (M : Matrix Alt Alt ℝ) : Prop := ∀ a b : Alt, a ≠ b → M a b < M a a
/-- Definitional expansion of `IsStrictlyMaxDiagDominant`. -/
theorem isStrictlyMaxDiagDominant_def (M : Matrix Alt Alt ℝ) :
    IsStrictlyMaxDiagDominant M ↔ ∀ a b : Alt, a ≠ b → M a b < M a a := Iff.rfl
/-- Characterization of `IsStrictlyMaxDiagDominant`. -/
@[simp, grind =] theorem isStrictlyMaxDiagDominant_iff {M : Matrix Alt Alt ℝ} :
    IsStrictlyMaxDiagDominant M ↔ ∀ a b : Alt, a ≠ b → M a b < M a a := Iff.rfl
/-- Every strictly max-diagonally dominant matrix is max-diagonally dominant. -/
theorem IsStrictlyMaxDiagDominant.isMaxDiagDominant {M : Matrix Alt Alt ℝ}
    (hM : IsStrictlyMaxDiagDominant M) : IsMaxDiagDominant M := fun a b ↦ by
  by_cases hab : a = b
  · subst hab; exact le_rfl
  · exact (hM a b hab).le
/-- Nonnegative scalar multiplication preserves `IsMaxDiagDominant`. -/
theorem IsMaxDiagDominant.smul {c : ℝ} (hc : 0 ≤ c) {M : Matrix Alt Alt ℝ}
    (hM : IsMaxDiagDominant M) : IsMaxDiagDominant (c • M) := fun a b ↦
  mul_le_mul_of_nonneg_left (hM a b) hc
end MaxDiagDominant

/-! ### 3. Inverse of a super-Laplacian, sub-stochastic factorization, and `diagDom` -/

section SuperLaplacianSubStochasticDefs
variable {Alt : Type*} [DecidableEq Alt]

/-- The off-diagonal sub-stochastic walk matrix `P` associated with a super-Laplacian `Δ`, given by
`P a a = 0` and `P a b = |Δ a b| / Δ a a` for `a ≠ b`. -/
noncomputable def superLaplacianSubStochastic (Δ : Matrix Alt Alt ℝ) : Matrix Alt Alt ℝ :=
  fun a b ↦ if a = b then 0 else |Δ a b| / Δ a a
/-- Definitional expansion of `superLaplacianSubStochastic`. -/
theorem superLaplacianSubStochastic_def (Δ : Matrix Alt Alt ℝ) :
    superLaplacianSubStochastic Δ = fun a b ↦ if a = b then 0 else |Δ a b| / Δ a a := rfl
/-- Diagonal entries of `superLaplacianSubStochastic Δ` vanish. -/
@[simp, grind =] theorem superLaplacianSubStochastic_apply_self (Δ : Matrix Alt Alt ℝ) (a : Alt) :
    superLaplacianSubStochastic Δ a a = 0 := by simp [superLaplacianSubStochastic]
/-- Off-diagonal entries of `superLaplacianSubStochastic Δ`. -/
theorem superLaplacianSubStochastic_apply_of_ne (Δ : Matrix Alt Alt ℝ) {a b : Alt}
    (hab : a ≠ b) : superLaplacianSubStochastic Δ a b = |Δ a b| / Δ a a := by
  simp [superLaplacianSubStochastic, hab]
end SuperLaplacianSubStochasticDefs

section SuperLaplacianInverse
variable {Alt : Type*} [Fintype Alt] [DecidableEq Alt]

/-- The inverse of a super-Laplacian matrix is symmetric. -/
theorem IsSuperLaplacian.inv_isSymm {Δ : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ) :
    Δ⁻¹.IsSymm := by
  rw [IsSymm, transpose_nonsing_inv, hΔ.isSymm.eq]

private lemma superLaplacian_mul_inv_apply {Δ : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ)
    (a c : Alt) : (∑ b, Δ a b * Δ⁻¹ b c) = if a = c then 1 else 0 := by
  have hmul : Δ * Δ⁻¹ = 1 := mul_nonsing_inv Δ ((isUnit_iff_isUnit_det _).mp hΔ.isUnit)
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul a) c

/-- Every entry of the inverse `Δ⁻¹` of a super-Laplacian matrix `Δ` is nonnegative. -/
theorem IsSuperLaplacian.inv_nonneg {Δ : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ)
    (a c : Alt) : 0 ≤ Δ⁻¹ a c := by
  obtain ⟨a₀, -, ha₀_min⟩ :=
    Finset.exists_min_image Finset.univ (fun b ↦ Δ⁻¹ b c) ⟨a, Finset.mem_univ a⟩
  suffices h0 : 0 ≤ Δ⁻¹ a₀ c from h0.trans (ha₀_min a (Finset.mem_univ a))
  by_contra! hneg
  have hsum := superLaplacian_mul_inv_apply hΔ a₀ c
  have hle : (∑ b, Δ a₀ b * Δ⁻¹ b c) ≤ (∑ b, Δ a₀ b) * Δ⁻¹ a₀ c := by
    rw [← Finset.add_sum_erase Finset.univ (fun b ↦ Δ a₀ b * Δ⁻¹ b c) (Finset.mem_univ a₀),
      ← Finset.add_sum_erase Finset.univ (fun b ↦ Δ a₀ b) (Finset.mem_univ a₀), add_mul,
      Finset.sum_mul]
    exact add_le_add le_rfl (Finset.sum_le_sum fun b hb ↦
      mul_le_mul_of_nonpos_left (ha₀_min b (Finset.mem_univ b))
        (hΔ.offDiag_nonpos (Finset.ne_of_mem_erase hb).symm))
  have hlt : (∑ b, Δ a₀ b) * Δ⁻¹ a₀ c < 0 := mul_neg_of_pos_of_neg (hΔ.rowSum_pos a₀) hneg
  have hrhs : (0 : ℝ) ≤ if a₀ = c then 1 else 0 := by split_ifs <;> norm_num
  linarith

/-- Every diagonal entry of `Δ⁻¹` for a super-Laplacian matrix `Δ` is strictly positive. -/
theorem IsSuperLaplacian.inv_diag_pos {Δ : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ)
    (c : Alt) : 0 < Δ⁻¹ c c := hΔ.posDef.inv.diag_pos

private lemma superLaplacian_inv_col_not_max_of_ne {Δ : Matrix Alt Alt ℝ}
    (hΔ : IsSuperLaplacian Δ) {b c : Alt} (hbc : b ≠ c) :
    ¬∀ d : Alt, Δ⁻¹ d c ≤ Δ⁻¹ b c := by
  intro hmax
  have hsum := superLaplacian_mul_inv_apply hΔ b c
  simp only [hbc, ↓reduceIte] at hsum
  have hge : (∑ d, Δ b d) * Δ⁻¹ b c ≤ ∑ d, Δ b d * Δ⁻¹ d c := by
    rw [← Finset.add_sum_erase Finset.univ (fun d ↦ Δ b d) (Finset.mem_univ b), add_mul,
      Finset.sum_mul, ← Finset.add_sum_erase Finset.univ (fun d ↦ Δ b d * Δ⁻¹ d c)
      (Finset.mem_univ b)]
    exact add_le_add le_rfl (Finset.sum_le_sum fun d hd ↦
      mul_le_mul_of_nonpos_left (hmax d) (hΔ.offDiag_nonpos (Finset.ne_of_mem_erase hd).symm))
  have hvb0 : Δ⁻¹ b c ≤ 0 := nonpos_of_mul_nonpos_right (hge.trans_eq hsum) (hΔ.rowSum_pos b)
  linarith [hmax c, hΔ.inv_diag_pos c]

/-- **Strict max-diagonal dominance of a super-Laplacian inverse**: for any super-Laplacian matrix
`Δ` and distinct alternatives `a ≠ b`, `Δ⁻¹ a b < Δ⁻¹ a a`. -/
theorem IsSuperLaplacian.inv_strictlyMaxDiagDominant {Δ : Matrix Alt Alt ℝ}
    (hΔ : IsSuperLaplacian Δ) {a b : Alt} (hab : a ≠ b) : Δ⁻¹ a b < Δ⁻¹ a a := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_max_image Finset.univ (fun d ↦ Δ⁻¹ d a) ⟨a, Finset.mem_univ a⟩
  have hmax : ∀ d : Alt, Δ⁻¹ d a ≤ Δ⁻¹ m a := fun d ↦ hm d (Finset.mem_univ d)
  have hma : m = a := by by_contra hne; exact superLaplacian_inv_col_not_max_of_ne hΔ hne hmax
  rw [hma] at hmax
  have hne_val : Δ⁻¹ b a ≠ Δ⁻¹ a a := fun heq ↦
    superLaplacian_inv_col_not_max_of_ne hΔ hab.symm (fun d ↦ (hmax d).trans_eq heq.symm)
  rw [hΔ.inv_isSymm.apply b a]; exact lt_of_le_of_ne (hmax b) hne_val

/-- For every super-Laplacian matrix `Δ`, `Δ⁻¹` satisfies `IsStrictlyMaxDiagDominant`. -/
theorem IsSuperLaplacian.inv_isStrictlyMaxDiagDominant {Δ : Matrix Alt Alt ℝ}
    (hΔ : IsSuperLaplacian Δ) : IsStrictlyMaxDiagDominant Δ⁻¹ :=
  fun _ _ hab ↦ hΔ.inv_strictlyMaxDiagDominant hab
/-- For every super-Laplacian matrix `Δ`, `Δ⁻¹` is max-diagonally dominant. -/
theorem IsSuperLaplacian.inv_isMaxDiagDominant {Δ : Matrix Alt Alt ℝ}
    (hΔ : IsSuperLaplacian Δ) : IsMaxDiagDominant Δ⁻¹ :=
  hΔ.inv_isStrictlyMaxDiagDominant.isMaxDiagDominant
/-- Nonnegativity `Δ⁻¹ a a - Δ⁻¹ a b ≥ 0` for any super-Laplacian matrix `Δ` and `a, b : Alt`. -/
theorem IsSuperLaplacian.inv_sub_nonneg {Δ : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ)
    (a b : Alt) : 0 ≤ Δ⁻¹ a a - Δ⁻¹ a b := sub_nonneg.mpr (hΔ.inv_isMaxDiagDominant a b)
/-- Vector-form nonnegativity `e_a ⬝ᵥ (Δ⁻¹ *ᵥ e_{ab}) ≥ 0` for any super-Laplacian matrix `Δ`. -/
theorem IsSuperLaplacian.dotProduct_inv_mulVec_diffVec_nonneg {Δ : Matrix Alt Alt ℝ}
    (hΔ : IsSuperLaplacian Δ) (a b : Alt) :
    0 ≤ Pi.single a (1 : ℝ) ⬝ᵥ (Δ⁻¹ *ᵥ diffVec a b) := by
  rw [single_dotProduct_mulVec_diffVec]; exact hΔ.inv_sub_nonneg a b

/-- Entries of `superLaplacianSubStochastic Δ` are nonnegative when `Δ` is a super-Laplacian. -/
theorem IsSuperLaplacian.superLaplacianSubStochastic_nonneg {Δ : Matrix Alt Alt ℝ}
    (hΔ : IsSuperLaplacian Δ) (a b : Alt) : 0 ≤ superLaplacianSubStochastic Δ a b := by
  simp only [superLaplacianSubStochastic]; split_ifs
  · exact le_rfl
  · exact div_nonneg (abs_nonneg _) (hΔ.diag_pos a).le
/-- Every row of `superLaplacianSubStochastic Δ` sums to strictly less than `1`. -/
theorem IsSuperLaplacian.rowSum_superLaplacianSubStochastic_lt_one {Δ : Matrix Alt Alt ℝ}
    (hΔ : IsSuperLaplacian Δ) (a : Alt) : ∑ b, superLaplacianSubStochastic Δ a b < 1 := by
  rw [← Finset.add_sum_erase Finset.univ (fun b ↦ superLaplacianSubStochastic Δ a b)
    (Finset.mem_univ a), superLaplacianSubStochastic_apply_self, zero_add]
  have heq : (∑ b ∈ Finset.univ.erase a, superLaplacianSubStochastic Δ a b) =
      (∑ b ∈ Finset.univ.erase a, |Δ a b|) / Δ a a := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun b hb ↦
      superLaplacianSubStochastic_apply_of_ne Δ (Finset.ne_of_mem_erase hb).symm
  rw [heq, div_lt_one (hΔ.diag_pos a)]; exact hΔ.sum_abs_erase_lt_diag a
/-- For every super-Laplacian `Δ`, `superLaplacianSubStochastic Δ` is row-substochastic. -/
theorem IsSuperLaplacian.isRowSubstochastic_superLaplacianSubStochastic {Δ : Matrix Alt Alt ℝ}
    (hΔ : IsSuperLaplacian Δ) : (superLaplacianSubStochastic Δ).IsRowSubstochastic :=
  ⟨hΔ.superLaplacianSubStochastic_nonneg,
    fun a ↦ (hΔ.rowSum_superLaplacianSubStochastic_lt_one a).le⟩
/-- On any nonempty alternative set, `superLaplacianSubStochastic Δ` is strictly
row-substochastic. -/
theorem IsSuperLaplacian.isStrictlyRowSubstochastic_superLaplacianSubStochastic [Nonempty Alt]
    {Δ : Matrix Alt Alt ℝ} (hΔ : IsSuperLaplacian Δ) :
    (superLaplacianSubStochastic Δ).IsStrictlyRowSubstochastic :=
  let ⟨a₀⟩ := ‹Nonempty Alt›
  ⟨hΔ.isRowSubstochastic_superLaplacianSubStochastic,
    ⟨a₀, hΔ.rowSum_superLaplacianSubStochastic_lt_one a₀⟩⟩
/-- Sub-stochastic factorization `Δ = diagonal (diag Δ) * (1 - superLaplacianSubStochastic Δ)`. -/
theorem IsSuperLaplacian.eq_diagonal_mul_one_sub {Δ : Matrix Alt Alt ℝ}
    (hΔ : IsSuperLaplacian Δ) :
    Δ = Matrix.diagonal (Matrix.diag Δ) * (1 - superLaplacianSubStochastic Δ) := by
  ext a b; rw [Matrix.diagonal_mul, Matrix.sub_apply, Matrix.diag_apply]
  by_cases hab : a = b
  · subst hab; simp
  · rw [Matrix.one_apply_ne hab, superLaplacianSubStochastic_apply_of_ne Δ hab, zero_sub,
      mul_neg, mul_div_cancel₀ _ (hΔ.diag_pos a).ne', abs_of_nonpos (hΔ.offDiag_nonpos hab),
      neg_neg]
end SuperLaplacianInverse

section DiagDom
variable {Alt : Type*} [Fintype Alt] [DecidableEq Alt] [Nontrivial Alt]

/-- The minimum strict max-diagonal dominance margin
`min_{a ≠ b} ((1 + Y)⁻¹ a a - (1 + Y)⁻¹ a b)` of `(1 + Y)⁻¹` on a nontrivial alternative set. -/
noncomputable def diagDom (Y : Matrix Alt Alt ℝ) : ℝ :=
  Finset.inf' (Finset.offDiag Finset.univ)
    (by
      obtain ⟨a, b, hab⟩ := exists_pair_ne Alt
      exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩⟩)
    (fun p ↦ (1 + Y)⁻¹ p.1 p.1 - (1 + Y)⁻¹ p.1 p.2)
/-- Definitional expansion of `diagDom`. -/
theorem diagDom_def (Y : Matrix Alt Alt ℝ) : diagDom Y =
    Finset.inf' (Finset.offDiag Finset.univ)
      (by
        obtain ⟨a, b, hab⟩ := exists_pair_ne Alt
        exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩⟩)
      (fun p ↦ (1 + Y)⁻¹ p.1 p.1 - (1 + Y)⁻¹ p.1 p.2) := rfl
/-- `diagDom Y` bounds `(1 + Y)⁻¹ a a - (1 + Y)⁻¹ a b` from below for all `a ≠ b`. -/
theorem diagDom_le_sub (Y : Matrix Alt Alt ℝ) {a b : Alt} (hab : a ≠ b) :
    diagDom Y ≤ (1 + Y)⁻¹ a a - (1 + Y)⁻¹ a b :=
  Finset.inf'_le (b := (a, b)) (fun p : Alt × Alt ↦ (1 + Y)⁻¹ p.1 p.1 - (1 + Y)⁻¹ p.1 p.2)
    (Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩)
/-- For every Laplacian matrix `Y` on a nontrivial alternative set, `0 < diagDom Y`. -/
theorem IsLaplacian.diagDom_pos {Y : Matrix Alt Alt ℝ} (hY : IsLaplacian Y) :
    0 < diagDom Y := by
  rw [diagDom_def, Finset.lt_inf'_iff]; intro p hp
  exact sub_pos.mpr
    (hY.isSuperLaplacian_one_add.inv_strictlyMaxDiagDominant (Finset.mem_offDiag.mp hp).2.2)
end DiagDom

/-! ### 4. Gram matrices, good embeddings, diffusion embeddings, and limit theorem -/

section GramBasic
variable {Alt Feat : Type*} [Fintype Feat]

/-- The Gram matrix `xᵀ * x` of a feature embedding `x : Matrix Feat Alt ℝ`. -/
def gramMatrix (x : Matrix Feat Alt ℝ) : Matrix Alt Alt ℝ := xᵀ * x
/-- Definitional expansion of `gramMatrix`. -/
theorem gramMatrix_def (x : Matrix Feat Alt ℝ) : gramMatrix x = xᵀ * x := rfl
/-- Entrywise inner-product formula for `gramMatrix x`. -/
@[simp, grind =] theorem gramMatrix_apply (x : Matrix Feat Alt ℝ) (a b : Alt) :
    gramMatrix x a b = ∑ d : Feat, x d a * x d b := by simp [gramMatrix, Matrix.mul_apply]
/-- Every Gram matrix `gramMatrix x` is symmetric. -/
theorem isSymm_gramMatrix (x : Matrix Feat Alt ℝ) : (gramMatrix x).IsSymm := by
  rw [gramMatrix_def, IsSymm, transpose_mul, transpose_transpose]
/-- Every Gram matrix `gramMatrix x` is positive semidefinite. -/
theorem posSemidef_gramMatrix [Finite Alt] (x : Matrix Feat Alt ℝ) :
    (gramMatrix x).PosSemidef := by
  simpa [gramMatrix, conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self x
end GramBasic

section GramIdentities
variable {Alt : Type*} [Fintype Alt] [DecidableEq Alt]

/-- **Unconditional invertibility of `1 + X * Y`** for positive semidefinite `X` and `Y`. -/
theorem isUnit_one_add_mul_of_posSemidef {X Y : Matrix Alt Alt ℝ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) : IsUnit (1 + X * Y) := by
  rw [← mulVec_injective_iff_isUnit]; intro u v huv
  have h0 : (1 + X * Y) *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
  suffices hz : u - v = 0 from sub_eq_zero.mp hz
  set z := u - v; rw [add_mulVec, one_mulVec, ← mulVec_mulVec] at h0
  set w := Y *ᵥ z
  have hzw : z = -(X *ᵥ w) := eq_neg_of_add_eq_zero_left h0
  have hwz_nonneg : 0 ≤ w ⬝ᵥ z := by rw [dotProduct_comm]; simpa using hY.dotProduct_mulVec_nonneg z
  have hwxw_nonneg : 0 ≤ w ⬝ᵥ (X *ᵥ w) := by simpa using hX.dotProduct_mulVec_nonneg w
  have hwxw_zero : w ⬝ᵥ (X *ᵥ w) = 0 := by
    have hneg : w ⬝ᵥ z = -(w ⬝ᵥ (X *ᵥ w)) := by rw [hzw, dotProduct_neg]
    linarith
  have hXw : X *ᵥ w = 0 := hX.dotProduct_mulVec_zero_iff.mp (by simpa using hwxw_zero)
  rw [hzw, hXw, neg_zero]
/-- Nonvanishing determinant `(1 + X * Y).det ≠ 0` for positive semidefinite `X` and `Y`. -/
theorem det_one_add_mul_ne_zero_of_posSemidef {X Y : Matrix Alt Alt ℝ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) : (1 + X * Y).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (isUnit_one_add_mul_of_posSemidef hX hY))
/-- For any positive semidefinite matrix `X` and Laplacian matrix `Y`, `1 + X * Y` is invertible. -/
theorem isUnit_one_add_mul_of_isLaplacian {X Y : Matrix Alt Alt ℝ} (hX : X.PosSemidef)
    (hY : IsLaplacian Y) : IsUnit (1 + X * Y) :=
  isUnit_one_add_mul_of_posSemidef hX hY.posSemidef

/-- Symmetry of `(1 + X * Y)⁻¹ * X` whenever `X` and `Y` are symmetric and `1 + X * Y` is a unit. -/
theorem isSymm_inv_one_add_mul_mul {X Y : Matrix Alt Alt ℝ} (hX : X.IsSymm) (hY : Y.IsSymm)
    (hu : IsUnit (1 + X * Y)) : ((1 + X * Y)⁻¹ * X).IsSymm := by
  have htr : (1 + X * Y)ᵀ = 1 + Y * X := by
    rw [transpose_add, transpose_one, transpose_mul, hX.eq, hY.eq]
  have huT : IsUnit (1 + Y * X) := by
    rw [← htr, isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]; exact hu
  have hdet1 : IsUnit (1 + X * Y).det := (isUnit_iff_isUnit_det _).mp hu
  have hdet2 : IsUnit (1 + Y * X).det := (isUnit_iff_isUnit_det _).mp huT
  have hcomm : (1 + X * Y) * X = X * (1 + Y * X) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  have hpush : (1 + X * Y)⁻¹ * X = X * (1 + Y * X)⁻¹ :=
    calc (1 + X * Y)⁻¹ * X
        = (1 + X * Y)⁻¹ * (X * (1 + Y * X)) * (1 + Y * X)⁻¹ := by
          rw [← Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ hdet2]
      _ = (1 + X * Y)⁻¹ * ((1 + X * Y) * X) * (1 + Y * X)⁻¹ := by rw [hcomm]
      _ = X * (1 + Y * X)⁻¹ := by rw [nonsing_inv_mul_cancel_left _ _ hdet1]
  rw [IsSymm, transpose_mul, transpose_nonsing_inv, hX.eq, htr, ← hpush]

/-- Algebraic identity `(1 + X * Y)⁻¹ * X = (X⁻¹ + Y)⁻¹` when `X` and `X⁻¹ + Y` are invertible. -/
theorem inv_one_add_mul_mul_eq_inv_inv_add {X Y : Matrix Alt Alt ℝ} (hX : IsUnit X)
    (hXY : IsUnit (X⁻¹ + Y)) : (1 + X * Y)⁻¹ * X = (X⁻¹ + Y)⁻¹ := by
  have hdX : IsUnit X.det := (isUnit_iff_isUnit_det _).mp hX
  have hdXY : IsUnit (X⁻¹ + Y).det := (isUnit_iff_isUnit_det _).mp hXY
  have hfac : 1 + X * Y = X * (X⁻¹ + Y) := by rw [Matrix.mul_add, mul_nonsing_inv _ hdX]
  have hd1 : IsUnit (1 + X * Y).det := by rw [hfac, det_mul]; exact hdX.mul hdXY
  have hmul : ((1 + X * Y)⁻¹ * X) * (X⁻¹ + Y) = 1 := by
    rw [Matrix.mul_assoc, ← hfac, nonsing_inv_mul _ hd1]
  calc (1 + X * Y)⁻¹ * X
      = ((1 + X * Y)⁻¹ * X) * (X⁻¹ + Y) * (X⁻¹ + Y)⁻¹ :=
        (mul_nonsing_inv_cancel_right _ _ hdXY).symm
    _ = (X⁻¹ + Y)⁻¹ := by rw [hmul, Matrix.one_mul]

/-- Unconditional scalar push-through
`(1 + (c • X) * Y)⁻¹ * (c • X) = c • ((1 + X * (c • Y))⁻¹ * X)` for every `c : ℝ`. -/
theorem one_add_smul_mul_inv_mul_smul (c : ℝ) (X Y : Matrix Alt Alt ℝ) :
    (1 + (c • X) * Y)⁻¹ * (c • X) = c • ((1 + X * (c • Y))⁻¹ * X) := by
  rw [smul_mul_assoc, ← mul_smul_comm c X Y, mul_smul_comm c _ X]

/-- A Gram matrix `X` is `Y`-good (`IsGoodGramFor X Y`) if `(1 + X * Y)⁻¹ * X` is max-diagonally
dominant. -/
def IsGoodGramFor (X Y : Matrix Alt Alt ℝ) : Prop := IsMaxDiagDominant ((1 + X * Y)⁻¹ * X)
/-- Definitional expansion of `IsGoodGramFor`. -/
theorem isGoodGramFor_def (X Y : Matrix Alt Alt ℝ) :
    IsGoodGramFor X Y ↔ IsMaxDiagDominant ((1 + X * Y)⁻¹ * X) := Iff.rfl
/-- Entrywise characterization of `IsGoodGramFor`. -/
@[simp, grind =] theorem isGoodGramFor_iff {X Y : Matrix Alt Alt ℝ} :
    IsGoodGramFor X Y ↔ ∀ a b : Alt, ((1 + X * Y)⁻¹ * X) a b ≤ ((1 + X * Y)⁻¹ * X) a a := Iff.rfl
/-- Vector-form characterization `e_a ⬝ᵥ (((1 + X * Y)⁻¹ * X) *ᵥ e_{ab}) ≥ 0` of `IsGoodGramFor`. -/
theorem isGoodGramFor_iff_dotProduct_diffVec {X Y : Matrix Alt Alt ℝ} :
    IsGoodGramFor X Y ↔
      ∀ a b : Alt, 0 ≤ Pi.single a (1 : ℝ) ⬝ᵥ (((1 + X * Y)⁻¹ * X) *ᵥ diffVec a b) :=
  isMaxDiagDominant_iff_dotProduct_diffVec
/-- A matrix `X : Matrix Alt Alt ℝ` is a good Gram matrix if it is positive semidefinite and
`Y`-good for every Laplacian matrix `Y`. -/
def IsGoodGram (X : Matrix Alt Alt ℝ) : Prop :=
  X.PosSemidef ∧ ∀ Y : Matrix Alt Alt ℝ, IsLaplacian Y → IsGoodGramFor X Y
/-- Definitional expansion of `IsGoodGram`. -/
theorem isGoodGram_def (X : Matrix Alt Alt ℝ) :
    IsGoodGram X ↔ X.PosSemidef ∧ ∀ Y : Matrix Alt Alt ℝ, IsLaplacian Y → IsGoodGramFor X Y :=
  Iff.rfl
/-- Characterization of `IsGoodGram`. -/
@[simp, grind =] theorem isGoodGram_iff {X : Matrix Alt Alt ℝ} :
    IsGoodGram X ↔ X.PosSemidef ∧ ∀ Y : Matrix Alt Alt ℝ, IsLaplacian Y → IsGoodGramFor X Y :=
  Iff.rfl
/-- Scaling invariance: if `X` is `(c • Y)`-good and `0 ≤ c`, then `c • X` is `Y`-good. -/
theorem IsGoodGramFor.smul_left {c : ℝ} (hc : 0 ≤ c) {X Y : Matrix Alt Alt ℝ}
    (h : IsGoodGramFor X (c • Y)) : IsGoodGramFor (c • X) Y := by
  rw [isGoodGramFor_def, one_add_smul_mul_inv_mul_smul]; exact h.smul hc
end GramIdentities

section GoodAndDiffusion
variable {Alt Feat : Type*} [Fintype Alt] [DecidableEq Alt] [Fintype Feat]

/-- An embedding `x : Matrix Feat Alt ℝ` is `Y`-good (`IsGoodFor x Y`) if its Gram matrix `xᵀ * x`
satisfies `IsGoodGramFor (xᵀ * x) Y`. -/
def IsGoodFor (x : Matrix Feat Alt ℝ) (Y : Matrix Alt Alt ℝ) : Prop := IsGoodGramFor (xᵀ * x) Y
/-- Definitional expansion of `IsGoodFor`. -/
theorem isGoodFor_def (x : Matrix Feat Alt ℝ) (Y : Matrix Alt Alt ℝ) :
    IsGoodFor x Y ↔ IsGoodGramFor (xᵀ * x) Y := Iff.rfl
/-- Vector-form characterization of `IsGoodFor x Y`. -/
theorem isGoodFor_iff_dotProduct_diffVec {x : Matrix Feat Alt ℝ} {Y : Matrix Alt Alt ℝ} :
    IsGoodFor x Y ↔ ∀ a b : Alt,
      0 ≤ Pi.single a (1 : ℝ) ⬝ᵥ (((1 + (xᵀ * x) * Y)⁻¹ * (xᵀ * x)) *ᵥ diffVec a b) :=
  isGoodGramFor_iff_dotProduct_diffVec
/-- An embedding `x : Matrix Feat Alt ℝ` is a good embedding if it is `Y`-good for every Laplacian
matrix `Y`. -/
def IsGoodEmbedding (x : Matrix Feat Alt ℝ) : Prop :=
  ∀ Y : Matrix Alt Alt ℝ, IsLaplacian Y → IsGoodFor x Y
/-- Definitional expansion of `IsGoodEmbedding`. -/
theorem isGoodEmbedding_def (x : Matrix Feat Alt ℝ) :
    IsGoodEmbedding x ↔ ∀ Y : Matrix Alt Alt ℝ, IsLaplacian Y → IsGoodFor x Y := Iff.rfl
/-- Characterization of `IsGoodEmbedding`. -/
@[simp, grind =] theorem isGoodEmbedding_iff {x : Matrix Feat Alt ℝ} :
    IsGoodEmbedding x ↔ ∀ Y : Matrix Alt Alt ℝ, IsLaplacian Y → IsGoodFor x Y := Iff.rfl
/-- `x` is a good embedding if and only if its Gram matrix `xᵀ * x` satisfies `IsGoodGram`. -/
theorem isGoodEmbedding_iff_isGoodGram {x : Matrix Feat Alt ℝ} :
    IsGoodEmbedding x ↔ IsGoodGram (xᵀ * x) :=
  ⟨fun hx ↦ ⟨posSemidef_gramMatrix x, hx⟩, fun hx ↦ hx.2⟩
/-- For any good embedding `x`, `c ≥ 0`, and Laplacian `Y`, `c • (xᵀ * x)` is `Y`-good. -/
theorem IsGoodEmbedding.isGoodGramFor_smul_gramMatrix {x : Matrix Feat Alt ℝ}
    (hx : IsGoodEmbedding x) {c : ℝ} (hc : 0 ≤ c) {Y : Matrix Alt Alt ℝ} (hY : IsLaplacian Y) :
    IsGoodGramFor (c • (xᵀ * x)) Y := (hx (c • Y) (hY.smul hc)).smul_left hc
/-- Scaling a good embedding `x` by any scalar `σ : ℝ` preserves `IsGoodEmbedding`. -/
theorem IsGoodEmbedding.smul {x : Matrix Feat Alt ℝ} (hx : IsGoodEmbedding x) (σ : ℝ) :
    IsGoodEmbedding (σ • x) := by
  intro Y hY
  rw [isGoodFor_def, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
  exact hx.isGoodGramFor_smul_gramMatrix (sq_nonneg σ) hY

/-- An embedding `x : Matrix Feat Alt ℝ` is a diffusion embedding if `(xᵀ * x + lam • 1)⁻¹` is a
super-Laplacian matrix for every `lam > 0`. -/
def IsDiffusionEmbedding (x : Matrix Feat Alt ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam → IsSuperLaplacian ((xᵀ * x + lam • (1 : Matrix Alt Alt ℝ))⁻¹)
/-- Definitional expansion of `IsDiffusionEmbedding`. -/
theorem isDiffusionEmbedding_def (x : Matrix Feat Alt ℝ) : IsDiffusionEmbedding x ↔
    ∀ lam : ℝ, 0 < lam → IsSuperLaplacian ((xᵀ * x + lam • (1 : Matrix Alt Alt ℝ))⁻¹) := Iff.rfl
/-- Characterization of `IsDiffusionEmbedding`. -/
@[simp, grind =] theorem isDiffusionEmbedding_iff {x : Matrix Feat Alt ℝ} : IsDiffusionEmbedding x ↔
    ∀ lam : ℝ, 0 < lam → IsSuperLaplacian ((xᵀ * x + lam • (1 : Matrix Alt Alt ℝ))⁻¹) := Iff.rfl

/-- **Diffusion embeddings are good embeddings**: if `(xᵀ * x + lam • 1)⁻¹` is super-Laplacian for
every `lam > 0`, then `x` is a good embedding. -/
theorem IsDiffusionEmbedding.isGoodEmbedding {x : Matrix Feat Alt ℝ}
    (hx : IsDiffusionEmbedding x) : IsGoodEmbedding x := by
  intro Y hY a b
  set X : Matrix Alt Alt ℝ := xᵀ * x
  have hX : X.PosSemidef := posSemidef_gramMatrix x
  have hA₀_det : (1 + X * Y).det ≠ 0 := det_one_add_mul_ne_zero_of_posSemidef hX hY.posSemidef
  set Xl : ℝ → Matrix Alt Alt ℝ := fun lam ↦ X + lam • (1 : Matrix Alt Alt ℝ)
  set Al : ℝ → Matrix Alt Alt ℝ := fun lam ↦ 1 + Xl lam * Y
  have hstep : ∀ lam : ℝ, 0 < lam → ((Al lam)⁻¹ * Xl lam) a b ≤ ((Al lam)⁻¹ * Xl lam) a a := by
    intro lam hlam
    have hXl_pd : (Xl lam).PosDef := PosDef.posSemidef_add hX (PosDef.one.smul hlam)
    have hinv_sl : IsSuperLaplacian ((Xl lam)⁻¹ + Y) := (hx lam hlam).add_isLaplacian hY
    rw [inv_one_add_mul_mul_eq_inv_inv_add hXl_pd.isUnit hinv_sl.isUnit]
    exact hinv_sl.inv_isMaxDiagDominant a b
  set u : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hu_lim : Tendsto u atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hXl_cont : Continuous Xl := by fun_prop
  have hAl_cont : Continuous Al := by fun_prop
  have hinv_cont : ContinuousAt Inv.inv (1 + X * Y) :=
    continuousAt_matrix_inv (1 + X * Y)
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hA₀_det)
  have hAl_lim : Tendsto (Al ∘ u) atTop (𝓝 (1 + X * Y)) := by
    simpa [Al, Xl] using hAl_cont.continuousAt.tendsto.comp hu_lim
  have hXl_lim : Tendsto (Xl ∘ u) atTop (𝓝 X) := by
    simpa [Xl] using hXl_cont.continuousAt.tendsto.comp hu_lim
  have hM_tendsto :
      Tendsto (fun n : ℕ ↦ (Al (u n))⁻¹ * Xl (u n)) atTop (𝓝 ((1 + X * Y)⁻¹ * X)) :=
    (hinv_cont.tendsto.comp hAl_lim).mul hXl_lim
  have hentry : ∀ c d : Alt, Tendsto (fun n : ℕ ↦ ((Al (u n))⁻¹ * Xl (u n)) c d) atTop
      (𝓝 (((1 + X * Y)⁻¹ * X) c d)) := fun c d ↦
    ((continuous_apply_apply c d).continuousAt.tendsto).comp hM_tendsto
  exact le_of_tendsto_of_tendsto (hentry a b) (hentry a a)
    (Eventually.of_forall fun n ↦ hstep (u n) (by positivity))

/-- The Gram matrix `xᵀ * x` of any diffusion embedding `x` is a good Gram matrix. -/
theorem IsDiffusionEmbedding.isGoodGram {x : Matrix Feat Alt ℝ} (hx : IsDiffusionEmbedding x) :
    IsGoodGram (xᵀ * x) := isGoodEmbedding_iff_isGoodGram.mp hx.isGoodEmbedding
end GoodAndDiffusion

/-! ### 5. One-hot encodings, residual embeddings, and diffusion theorem -/

section OneHotDefinitions
variable {Alt Feat : Type*}

/-- The one-hot encoding matrix `x : Matrix Feat Alt ℝ` associated with `cls : Alt → Feat`. -/
def oneHotMatrix [DecidableEq Feat] (cls : Alt → Feat) : Matrix Feat Alt ℝ :=
  fun d a ↦ if cls a = d then 1 else 0
/-- Definitional expansion of `oneHotMatrix`. -/
theorem oneHotMatrix_def [DecidableEq Feat] (cls : Alt → Feat) :
    oneHotMatrix cls = fun d a ↦ if cls a = d then 1 else 0 := rfl
/-- Entrywise evaluation of `oneHotMatrix cls`. -/
@[simp, grind =] theorem oneHotMatrix_apply [DecidableEq Feat]
    (cls : Alt → Feat) (d : Feat) (a : Alt) :
    oneHotMatrix cls d a = if cls a = d then 1 else 0 := rfl
/-- A matrix `x : Matrix Feat Alt ℝ` is a one-hot encoding if all entries belong to `{0, 1}` and
each alternative `a` has a unique feature class `d` with `x d a = 1`. -/
def IsOneHotEncoding (x : Matrix Feat Alt ℝ) : Prop :=
  (∀ d a, x d a = 0 ∨ x d a = 1) ∧ ∀ a, ∃! d, x d a = 1
/-- Definitional expansion of `IsOneHotEncoding`. -/
theorem isOneHotEncoding_def (x : Matrix Feat Alt ℝ) :
    IsOneHotEncoding x ↔ (∀ d a, x d a = 0 ∨ x d a = 1) ∧ ∀ a, ∃! d, x d a = 1 := Iff.rfl
/-- Characterization of `IsOneHotEncoding`. -/
@[simp, grind =] theorem isOneHotEncoding_iff {x : Matrix Feat Alt ℝ} :
    IsOneHotEncoding x ↔ (∀ d a, x d a = 0 ∨ x d a = 1) ∧ ∀ a, ∃! d, x d a = 1 := Iff.rfl
/-- Every `oneHotMatrix cls` satisfies `IsOneHotEncoding`. -/
theorem isOneHotEncoding_oneHotMatrix [DecidableEq Feat] (cls : Alt → Feat) :
    IsOneHotEncoding (oneHotMatrix cls) :=
  ⟨fun d a ↦ by by_cases h : cls a = d <;> simp [oneHotMatrix, h],
    fun a ↦ ⟨cls a, by simp [oneHotMatrix], fun d hd ↦ by
      by_contra hne; simp [oneHotMatrix, Ne.symm hne] at hd⟩⟩
/-- Every matrix satisfying `IsOneHotEncoding` equals `oneHotMatrix cls` for some map
`cls : Alt → Feat`. -/
theorem IsOneHotEncoding.exists_eq_oneHotMatrix [DecidableEq Feat] {x : Matrix Feat Alt ℝ}
    (hx : IsOneHotEncoding x) : ∃ cls : Alt → Feat, x = oneHotMatrix cls := by
  refine ⟨fun a ↦ (hx.2 a).choose, ?_⟩; ext d a
  obtain ⟨h1, huniq⟩ := (hx.2 a).choose_spec; rw [oneHotMatrix_apply]
  split_ifs with hd
  · rw [← hd, h1]
  · exact (hx.1 d a).resolve_right fun h1' ↦ hd (huniq d h1').symm

/-- Partial one-hot encoding matrix associated with an optional map `cls : Alt → Option Feat`. -/
def partialOneHotMatrix [DecidableEq Feat] (cls : Alt → Option Feat) : Matrix Feat Alt ℝ :=
  fun d a ↦ if cls a = some d then 1 else 0
/-- A matrix `x : Matrix Feat Alt ℝ` is a sub-one-hot encoding if all entries belong to `{0, 1}`
and each alternative `a` has at most one feature `d` with `x d a = 1`. -/
def IsSubOneHotEncoding (x : Matrix Feat Alt ℝ) : Prop :=
  (∀ d a, x d a = 0 ∨ x d a = 1) ∧ ∀ a d₁ d₂, x d₁ a = 1 → x d₂ a = 1 → d₁ = d₂
/-- Every one-hot encoding is a sub-one-hot encoding. -/
theorem IsOneHotEncoding.isSubOneHotEncoding {x : Matrix Feat Alt ℝ} (hx : IsOneHotEncoding x) :
    IsSubOneHotEncoding x :=
  ⟨hx.1, fun a d₁ d₂ h₁ h₂ ↦
    let ⟨_, _, huniq⟩ := hx.2 a; (huniq d₁ h₁).trans (huniq d₂ h₂).symm⟩
/-- Every sub-one-hot encoding equals `partialOneHotMatrix cls` for some
`cls : Alt → Option Feat`. -/
theorem IsSubOneHotEncoding.exists_eq_partialOneHotMatrix [DecidableEq Feat]
    {x : Matrix Feat Alt ℝ} (hx : IsSubOneHotEncoding x) :
    ∃ cls : Alt → Option Feat, x = partialOneHotMatrix cls := by
  classical
  refine ⟨fun a ↦ if h : ∃ d, x d a = 1 then some h.choose else none, ?_⟩
  ext d a; simp only [partialOneHotMatrix]
  by_cases h : ∃ d', x d' a = 1
  · simp only [h, ↓reduceDIte, Option.some.injEq]; split_ifs with hd
    · exact hd ▸ h.choose_spec
    · exact (hx.1 d a).resolve_right fun h1 ↦ hd (hx.2 a h.choose d h.choose_spec h1)
  · simp only [h, ↓reduceDIte, reduceCtorEq, ↓reduceIte]
    exact (hx.1 d a).resolve_right fun h1 ↦ h ⟨d, h1⟩

/-- Row-stacking concatenation `[x₁ᵀ, x₂ᵀ]ᵀ` of two embeddings on the same alternative set `Alt`. -/
def stackEmbeddings {Feat₁ Feat₂ : Type*} (x₁ : Matrix Feat₁ Alt ℝ) (x₂ : Matrix Feat₂ Alt ℝ) :
    Matrix (Feat₁ ⊕ Feat₂) Alt ℝ :=
  fun k a ↦ match k with | Sum.inl d₁ => x₁ d₁ a | Sum.inr d₂ => x₂ d₂ a
/-- The Gram matrix of `stackEmbeddings x₁ x₂` is the sum of the individual Gram matrices. -/
@[simp] theorem transpose_stackEmbeddings_mul_self {Feat₁ Feat₂ : Type*}
    [Fintype Feat₁] [Fintype Feat₂] (x₁ : Matrix Feat₁ Alt ℝ) (x₂ : Matrix Feat₂ Alt ℝ) :
    (stackEmbeddings x₁ x₂)ᵀ * stackEmbeddings x₁ x₂ = x₁ᵀ * x₁ + x₂ᵀ * x₂ := by
  ext a b; simp [stackEmbeddings, Matrix.mul_apply, Fintype.sum_sum_type]
/-- The residual-augmented embedding `[xᵀ, s I]ᵀ : Matrix (Feat ⊕ Alt) Alt ℝ` appending `s • 1`. -/
def appendScaledIdentity [DecidableEq Alt] (x : Matrix Feat Alt ℝ) (s : ℝ) :
    Matrix (Feat ⊕ Alt) Alt ℝ :=
  fun k a ↦ match k with | Sum.inl d => x d a | Sum.inr b => if b = a then s else 0
/-- Definitional expansion of `appendScaledIdentity`. -/
theorem appendScaledIdentity_def [DecidableEq Alt] (x : Matrix Feat Alt ℝ) (s : ℝ) :
    appendScaledIdentity x s = fun k a ↦
      match k with | Sum.inl d => x d a | Sum.inr b => if b = a then s else 0 := rfl
/-- Evaluation of `appendScaledIdentity x s` on original feature rows `Sum.inl d`. -/
@[simp, grind =] theorem appendScaledIdentity_inl [DecidableEq Alt]
    (x : Matrix Feat Alt ℝ) (s : ℝ) (d : Feat) (a : Alt) :
    appendScaledIdentity x s (Sum.inl d) a = x d a := rfl
/-- Evaluation of `appendScaledIdentity x s` on residual identity rows `Sum.inr b`. -/
@[simp, grind =] theorem appendScaledIdentity_inr [DecidableEq Alt]
    (x : Matrix Feat Alt ℝ) (s : ℝ) (b a : Alt) :
    appendScaledIdentity x s (Sum.inr b) a = if b = a then s else 0 := rfl
/-- `appendScaledIdentity x s` is `stackEmbeddings x (s • 1)`. -/
theorem appendScaledIdentity_eq_stackEmbeddings [DecidableEq Alt]
    (x : Matrix Feat Alt ℝ) (s : ℝ) :
    appendScaledIdentity x s = stackEmbeddings x (s • (1 : Matrix Alt Alt ℝ)) := by
  ext k a; cases k <;> simp [appendScaledIdentity, stackEmbeddings, Matrix.one_apply]
/-- Gram matrix identity
`(appendScaledIdentity x s)ᵀ * appendScaledIdentity x s = xᵀ * x + s² • 1`. -/
@[simp] theorem transpose_appendScaledIdentity_mul_self [Fintype Alt] [DecidableEq Alt]
    [Fintype Feat] (x : Matrix Feat Alt ℝ) (s : ℝ) :
    (appendScaledIdentity x s)ᵀ * appendScaledIdentity x s =
      xᵀ * x + (s ^ 2) • (1 : Matrix Alt Alt ℝ) := by
  rw [appendScaledIdentity_eq_stackEmbeddings, transpose_stackEmbeddings_mul_self,
    transpose_smul, transpose_one, smul_mul_assoc, Matrix.one_mul, smul_smul, ← sq]
end OneHotDefinitions

section OneHotDiffusion

private lemma gram_partialOneHotMatrix_apply {Alt Feat : Type*} [Fintype Feat] [DecidableEq Feat]
    (cls : Alt → Option Feat) (a b : Alt) :
    ((partialOneHotMatrix cls)ᵀ * partialOneHotMatrix cls) a b =
      match cls a with | none => 0 | some d => if cls b = some d then 1 else 0 := by
  simp only [Matrix.mul_apply, transpose_apply, partialOneHotMatrix]
  cases ha : cls a with
  | none => simp
  | some d₀ =>
    rw [Finset.sum_eq_single d₀]
    · simp
    · intro d _ hd; simp [(Option.some_injective Feat).ne hd.symm]
    · intro hd₀; exact absurd (Finset.mem_univ d₀) hd₀

private noncomputable def partialOneHotShiftedInv {Alt Feat : Type*} [Fintype Alt]
    [DecidableEq Alt] [DecidableEq Feat] (cls : Alt → Option Feat) (μ : ℝ) : Matrix Alt Alt ℝ :=
  fun a b ↦ (1 / μ) * ((if a = b then 1 else 0) -
    match cls a with
    | none => 0
    | some d => if cls b = some d then
        1 / (((Finset.univ.filter fun c : Alt ↦ cls c = some d).card : ℝ) + μ) else 0)

private lemma mul_partialOneHotShiftedInv {Alt Feat : Type*} [Fintype Alt] [DecidableEq Alt]
    [Fintype Feat] [DecidableEq Feat] (cls : Alt → Option Feat) {μ : ℝ} (hμ : 0 < μ) :
    ((partialOneHotMatrix cls)ᵀ * partialOneHotMatrix cls + μ • (1 : Matrix Alt Alt ℝ)) *
        partialOneHotShiftedInv cls μ = 1 := by
  have hμ0 : μ ≠ 0 := hμ.ne'
  ext a b
  rw [Matrix.add_mul, smul_mul_assoc, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.one_apply]
  simp_rw [gram_partialOneHotMatrix_apply]
  cases ha : cls a with
  | none =>
    simp only [zero_mul, Finset.sum_const_zero, partialOneHotShiftedInv, ha, sub_zero, zero_add]
    field_simp [hμ0]
  | some d =>
    set S := Finset.univ.filter fun c : Alt ↦ cls c = some d
    set A_d : ℝ := (S.card : ℝ)
    have hden0 : A_d + μ ≠ 0 := (by positivity : 0 < A_d + μ).ne'
    have heval : ∀ k : Alt, cls k = some d → partialOneHotShiftedInv cls μ k b =
        (1 / μ) * ((if k = b then 1 else 0) - (if cls b = some d then 1 / (A_d + μ) else 0)) :=
      fun k hk ↦ by dsimp only [partialOneHotShiftedInv, A_d, S]; rw [hk]
    have hμB : μ * partialOneHotShiftedInv cls μ a b =
        (if a = b then 1 else 0) - (if cls b = some d then 1 / (A_d + μ) else 0) := by
      rw [heval a ha]; field_simp [hμ0]
    have hsum : (∑ k : Alt, (if cls k = some d then (1 : ℝ) else 0) *
          partialOneHotShiftedInv cls μ k b) = if cls b = some d then 1 / (A_d + μ) else 0 := by
      have hfilt : (∑ k : Alt, (if cls k = some d then (1 : ℝ) else 0) *
            partialOneHotShiftedInv cls μ k b) = ∑ k ∈ S, partialOneHotShiftedInv cls μ k b := by
        simp [S, ← Finset.sum_filter]
      rw [hfilt, Finset.sum_congr rfl fun k hk ↦ heval k (Finset.mem_filter.mp hk).2,
        ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      split_ifs with hcb
      · have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hcb⟩
        rw [show (∑ k ∈ S, if k = b then (1 : ℝ) else 0) = 1 by simp [Finset.sum_ite_eq', hbS]]
        change (1 / μ) * (1 - A_d * (1 / (A_d + μ))) = 1 / (A_d + μ); field_simp [hμ0, hden0]; ring
      · have hbS : b ∉ S := fun hb ↦ hcb (Finset.mem_filter.mp hb).2
        rw [show (∑ k ∈ S, if k = b then (1 : ℝ) else 0) = 0 by simp [Finset.sum_ite_eq', hbS]]
        ring
    rw [hsum, hμB]; ring

private lemma isSuperLaplacian_partialOneHotShiftedInv {Alt Feat : Type*} [Fintype Alt]
    [DecidableEq Alt] [DecidableEq Feat] (cls : Alt → Option Feat) {μ : ℝ} (hμ : 0 < μ) :
    IsSuperLaplacian (partialOneHotShiftedInv cls μ) := by
  have hμ0 : μ ≠ 0 := hμ.ne'
  refine isSuperLaplacian_iff_rowSum_pos.mpr ⟨?_, ?_, ?_⟩
  · ext a b; dsimp only [transpose_apply, partialOneHotShiftedInv]
    by_cases hab : a = b
    · subst hab; rfl
    · simp only [hab, Ne.symm hab, ↓reduceIte]
      rcases cls a with _ | d₁ <;> rcases cls b with _ | d₂ <;> simp
      by_cases hd : d₁ = d₂
      · subst hd; simp
      · simp [hd, Ne.symm hd]
  · intro a b hab
    simp only [partialOneHotShiftedInv, hab, ↓reduceIte, zero_sub, mul_neg]
    cases ha : cls a with
    | none => simp
    | some d =>
      dsimp only; split_ifs
      · exact neg_nonpos.mpr (by positivity)
      · simp
  · intro a
    cases ha : cls a with
    | none =>
      rw [show (∑ b : Alt, partialOneHotShiftedInv cls μ a b) = 1 / μ by
        simp [partialOneHotShiftedInv, ha]]
      positivity
    | some d =>
      set S := Finset.univ.filter fun c : Alt ↦ cls c = some d
      set A_d : ℝ := (S.card : ℝ)
      have hden0 : A_d + μ ≠ 0 := (by positivity : 0 < A_d + μ).ne'
      have hrow : (∑ b : Alt, partialOneHotShiftedInv cls μ a b) = 1 / (A_d + μ) := by
        rw [Finset.sum_congr rfl fun b _ ↦ (by
            dsimp only [partialOneHotShiftedInv, A_d, S]; rw [ha] :
            partialOneHotShiftedInv cls μ a b =
              (1 / μ) * ((if a = b then 1 else 0) - (if cls b = some d then 1 / (A_d + μ) else 0))),
          ← Finset.mul_sum, Finset.sum_sub_distrib,
          show (∑ b : Alt, if a = b then (1 : ℝ) else 0) = 1 by simp,
          show (∑ b : Alt, if cls b = some d then 1 / (A_d + μ) else 0) = A_d * (1 / (A_d + μ)) by
            simp [S, A_d, ← Finset.sum_filter, nsmul_eq_mul]]
        field_simp [hμ0, hden0]; ring
      rw [hrow]; positivity

variable {Alt Feat : Type*} [Fintype Alt] [DecidableEq Alt] [Fintype Feat]

/-- For any sub-one-hot encoding `x` and `μ > 0`, `(xᵀ * x + μ • 1)⁻¹` is a super-Laplacian
matrix. -/
theorem IsSubOneHotEncoding.isSuperLaplacian_inv_add_smul_one {x : Matrix Feat Alt ℝ}
    (hx : IsSubOneHotEncoding x) {μ : ℝ} (hμ : 0 < μ) :
    IsSuperLaplacian ((xᵀ * x + μ • (1 : Matrix Alt Alt ℝ))⁻¹) := by
  classical
  obtain ⟨cls, rfl⟩ := hx.exists_eq_partialOneHotMatrix
  set M := (partialOneHotMatrix cls)ᵀ * partialOneHotMatrix cls + μ • (1 : Matrix Alt Alt ℝ)
  have hM_pd : M.PosDef :=
    PosDef.posSemidef_add (posSemidef_gramMatrix (partialOneHotMatrix cls)) (PosDef.one.smul hμ)
  have hdM : IsUnit M.det := (isUnit_iff_isUnit_det _).mp hM_pd.isUnit
  have hinv : M⁻¹ = partialOneHotShiftedInv cls μ := by
    calc M⁻¹ = M⁻¹ * (M * partialOneHotShiftedInv cls μ) := by
          rw [mul_partialOneHotShiftedInv cls hμ, Matrix.mul_one]
      _ = partialOneHotShiftedInv cls μ := nonsing_inv_mul_cancel_left _ _ hdM
  rw [hinv]; exact isSuperLaplacian_partialOneHotShiftedInv cls hμ
/-- Every sub-one-hot encoding is a diffusion embedding. -/
theorem IsSubOneHotEncoding.isDiffusionEmbedding {x : Matrix Feat Alt ℝ}
    (hx : IsSubOneHotEncoding x) : IsDiffusionEmbedding x :=
  fun _ hlam ↦ hx.isSuperLaplacian_inv_add_smul_one hlam
/-- Appending any scaled identity `s • 1` to a sub-one-hot encoding `x` yields a diffusion
embedding. -/
theorem isDiffusionEmbedding_appendScaledIdentity_of_isSubOneHotEncoding {x : Matrix Feat Alt ℝ}
    (hx : IsSubOneHotEncoding x) (s : ℝ) : IsDiffusionEmbedding (appendScaledIdentity x s) := by
  intro lam hlam; rw [transpose_appendScaledIdentity_mul_self, add_assoc, ← add_smul]
  exact hx.isSuperLaplacian_inv_add_smul_one (add_pos_of_nonneg_of_pos (sq_nonneg s) hlam)
/-- Every one-hot encoding `x : Matrix Feat Alt ℝ` is a diffusion embedding. -/
theorem IsOneHotEncoding.isDiffusionEmbedding {x : Matrix Feat Alt ℝ} (hx : IsOneHotEncoding x) :
    IsDiffusionEmbedding x := hx.isSubOneHotEncoding.isDiffusionEmbedding
/-- **One-hot residual embedding theorem**: for any one-hot encoding `x : Matrix Feat Alt ℝ` and
any real constant `s : ℝ`, the concatenated embedding `appendScaledIdentity x s` (`[xᵀ, s I]ᵀ`) is
a diffusion embedding. -/
theorem isDiffusionEmbedding_appendScaledIdentity_of_isOneHotEncoding {x : Matrix Feat Alt ℝ}
    (hx : IsOneHotEncoding x) (s : ℝ) : IsDiffusionEmbedding (appendScaledIdentity x s) :=
  isDiffusionEmbedding_appendScaledIdentity_of_isSubOneHotEncoding hx.isSubOneHotEncoding s
/-- Every one-hot encoding `x : Matrix Feat Alt ℝ` is a good embedding. -/
theorem IsOneHotEncoding.isGoodEmbedding {x : Matrix Feat Alt ℝ} (hx : IsOneHotEncoding x) :
    IsGoodEmbedding x := hx.isDiffusionEmbedding.isGoodEmbedding
/-- For any one-hot encoding `x : Matrix Feat Alt ℝ` and `s : ℝ`, `appendScaledIdentity x s` is a
good embedding. -/
theorem isGoodEmbedding_appendScaledIdentity_of_isOneHotEncoding {x : Matrix Feat Alt ℝ}
    (hx : IsOneHotEncoding x) (s : ℝ) : IsGoodEmbedding (appendScaledIdentity x s) :=
  (isDiffusionEmbedding_appendScaledIdentity_of_isOneHotEncoding hx s).isGoodEmbedding
end OneHotDiffusion

/-! ### 6. Concrete non-vacuity sanity checks -/

section SanityChecks
/-- On `Fin 3` alternatives and `Fin 2` classes, the nontrivial partition `(0 ↦ 0, 1 ↦ 0, 2 ↦ 1)`
and path Laplacian `S_{01} + S_{12}` satisfy `IsOneHotEncoding`, `IsDiffusionEmbedding`,
`IsGoodEmbedding`, `IsLaplacian`, and `0 < diagDom`. -/
theorem exists_nontrivial_oneHot_and_laplacian_fin_three :
    ∃ (x : Matrix (Fin 2) (Fin 3) ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ),
      IsOneHotEncoding x ∧ IsDiffusionEmbedding x ∧
        IsDiffusionEmbedding (appendScaledIdentity x 2) ∧ IsGoodEmbedding x ∧
        IsLaplacian L ∧ L ≠ 0 ∧ 0 < diagDom L := by
  let cls : Fin 3 → Fin 2 := ![0, 0, 1]
  let x : Matrix (Fin 2) (Fin 3) ℝ := oneHotMatrix cls
  let L : Matrix (Fin 3) (Fin 3) ℝ := edgeLaplacian 0 1 + edgeLaplacian 1 2
  have hx : IsOneHotEncoding x := isOneHotEncoding_oneHotMatrix cls
  have hL : IsLaplacian L := (isLaplacian_edgeLaplacian 0 1).add (isLaplacian_edgeLaplacian 1 2)
  have hL_ne : L ≠ 0 := by
    intro h0
    have h00 : L 0 0 = 0 := by rw [h0]; rfl
    have hcalc : L 0 0 = 1 := by
      change edgeLaplacian 0 1 0 0 + edgeLaplacian 1 2 0 0 = 1
      rw [edgeLaplacian_apply_aa (by decide),
        edgeLaplacian_apply_other (Or.inl ⟨by decide, by decide⟩), add_zero]
    linarith
  exact ⟨x, L, hx, hx.isDiffusionEmbedding,
    isDiffusionEmbedding_appendScaledIdentity_of_isOneHotEncoding hx 2,
    hx.isGoodEmbedding, hL, hL_ne, hL.diagDom_pos⟩
end SanityChecks

end Papers.arxiv_2506_08616
