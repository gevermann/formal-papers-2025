module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Hou, Tianyun Tang, Kim-Chuan Toh,
   "RiNNAL+: a Riemannian ALM Solver for SDP-RLT Relaxations of Mixed-Binary Quadratic
   Programs", arXiv:2507.13776 (v1), https://arxiv.org/abs/2507.13776. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2507_13776.ConvexLifting
public import Papers.arxiv_2507_13776.Relaxations

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Preprocessing Technique and Warm-Start Dual Recovery

This module formalizes Subsections 4.1 (`subsec-preprocess`) and 4.3 (`subsec-recover-dual`) of
Di Hou, Tianyun Tang, and Kim-Chuan Toh, "RiNNAL+: a Riemannian ALM Solver for SDP-RLT Relaxations
of Mixed-Binary Quadratic Programs" (`arXiv:2507.13776v1`,
`main.tex`), under standard Lean axioms:

1. **Constraint matrices & `\eqref{ALM-sub-1}`**: `preprocH0`, `preprocHk`, `preprocHLast`,
   `almSubFeasible`, and `almSubFeasible_eq_inter_rltEqualitiesSet`.
2. **Congruence preprocessing & `\eqref{proj-1}`**: `preprocK`, `preprocKInv`, `isUnit_preprocK`,
   congruence identities (`conjSymm_preprocK_preprocH0`, `conjSymm_preprocK_preprocHk`,
   `four_smul_conjSymm_preprocK_preprocHk_add`, `conjSymm_gramOuter`), `preprocN`,
   `rank_preprocN_eq_of_rank_eq`, `preprocDiagMap`, `preprocDiagRhs`, `almSub2Feasible`,
   `preprocProjFeasible`, bijection `bijOn_conjSymm_preprocK_transpose_preprocProjFeasible`, and
   optimal value equivalences (`sInf_preprocProjFeasible_eq`, `sInf_ereal_preprocProjFeasible_eq`).
3. **Preprocessed projection & dual (`\eqref{ALM-sub-3}`, `\eqref{ALM-sub-3-dual}`)**:
   `preprocProjDualObj`, `hasGradientAt_preprocProjDualObj`, `weak_duality_preprocProj`,
   `IsPreprocProjDualKKT`, `isPreprocProjDualKKT_iff_stationarity`, `kkt_duality_preprocProj`,
   and `kkt_of_strong_duality_preprocProj`.
4. **Shor BIQ $\leftrightarrow$ Max-Cut SDP (`\eqref{shor-biq-without-pre}`,
   `\eqref{shor-biq-with-pre}`)**: `shorBiqFeasible`, `maxCutSdpFeasible`,
   `bijOn_conjSymm_preprocK_transpose_maxCutSdp`, `shorBiqOptVal_eq_maxCutSdpOptVal`, and
   `shorBiqRealOptVal_eq_maxCutSdpRealOptVal`.
5. **Warm-start dual recovery (`subsec-recover-dual`)**: `IsAlmSubKKT`, `IsPreprocProjKKT`,
   `warmStartY`, `warmStartY0`, `warmStartS2`, `isPreprocProjKKT_warmStart_iff`,
   `hasGradientAt_zero_preprocProjDualObj_of_warmStart`, and
   `exists_nondegenerate_preprocessing_warmStart_witness`.

-/

@[expose] public section

namespace Papers.arxiv_2507_13776

open Matrix
open scoped Matrix

/-! ### Constraint matrices and ALM subproblem formulation -/

section ConstraintMatrices

/-- Homogenizing constraint matrix $H_0 = [1, 0; 0, 0]$ in `Matrix.SymmFrobenius (Unit ⊕ Fin n)`. -/
def preprocH0 (n : ℕ) : Matrix.SymmFrobenius (Unit ⊕ Fin n) := blockSymm 1 0 0

/-- Definitional formula for `preprocH0`. -/
lemma preprocH0_def (n : ℕ) : preprocH0 n = blockSymm 1 0 0 := rfl
/-- `preprocH0 n` equals the symmetric basis matrix `symmSingle (.inl ()) (.inl ())`. -/
theorem preprocH0_eq_symmSingle (n : ℕ) :
    preprocH0 n = Matrix.SymmFrobenius.symmSingle (.inl ()) (.inl ()) := by
  ext a b; rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | j <;>
    simp [preprocH0_def, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
/-- Frobenius inner product of `preprocH0 n` with `Y` equals `blockZ Y`. -/
@[simp] theorem inner_preprocH0_left {n : ℕ} (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    inner ℝ (preprocH0 n) Y = blockZ Y := by
  rw [preprocH0_eq_symmSingle, Matrix.SymmFrobenius.inner_symmSingle_self_left, blockZ_def]

/-- Binary constraint matrix
$H_k = [0, -\frac{1}{2} e_k^\top; -\frac{1}{2} e_k, \mathrm{diag}(e_k)]$. -/
noncomputable def preprocHk {n : ℕ} (k : Fin n) : Matrix.SymmFrobenius (Unit ⊕ Fin n) :=
  Matrix.SymmFrobenius.symmSingle (.inr k) (.inr k) -
    (1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle (.inl ()) (.inr k)
/-- Definitional formula for `preprocHk`. -/
lemma preprocHk_def {n : ℕ} (k : Fin n) :
    preprocHk k = Matrix.SymmFrobenius.symmSingle (.inr k) (.inr k) -
      (1 / 2 : ℝ) • Matrix.SymmFrobenius.symmSingle (.inl ()) (.inr k) := rfl
/-- Frobenius inner product of `preprocHk k` with `Y` equals
`(blockMat Y).toMatrix k k - blockVec Y k`. -/
@[simp] theorem inner_preprocHk_left {n : ℕ} (k : Fin n)
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    inner ℝ (preprocHk k) Y = (blockMat Y).toMatrix k k - blockVec Y k := by
  rw [preprocHk_def, inner_sub_left, inner_smul_left,
    Matrix.SymmFrobenius.inner_symmSingle_self_left,
    Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (by simp),
    toMatrix_blockMat_apply, toMatrix_inl_inr_eq_blockVec, RCLike.conj_to_real]; ring

/-- Homogenized linear-equality constraint matrix $H_{n+1} = P P^\top$. -/
def preprocHLast {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Matrix.SymmFrobenius (Unit ⊕ Fin n) := gramOuter (rltConeMatrix A b)
/-- Definitional formula for `preprocHLast`. -/
lemma preprocHLast_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    preprocHLast A b = gramOuter (rltConeMatrix A b) := rfl

/-- Feasible set of the reformulated ALM subproblem defined by `preprocH0`, `preprocHk`,
`preprocHLast`, and PSD membership. -/
def almSubFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) : Set (Matrix.SymmFrobenius (Unit ⊕ Fin n)) :=
  {Y | inner ℝ (preprocH0 n) Y = 1 ∧ (∀ k ∈ B, inner ℝ (preprocHk k) Y = 0) ∧
    inner ℝ (preprocHLast A b) Y = 0 ∧ Y ∈ ProperCone.psdCone (Unit ⊕ Fin n)}
/-- Membership characterization for `almSubFeasible`. -/
@[simp, grind =] lemma mem_almSubFeasible_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) {Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)} :
    Y ∈ almSubFeasible A b B ↔
      inner ℝ (preprocH0 n) Y = 1 ∧ (∀ k ∈ B, inner ℝ (preprocHk k) Y = 0) ∧
      inner ℝ (preprocHLast A b) Y = 0 ∧ Y ∈ ProperCone.psdCone (Unit ⊕ Fin n) := .rfl

/-- `almSubFeasible A b B` equals `rltEqualitiesSet A b B ∩ ProperCone.psdCone (Unit ⊕ Fin n)`. -/
theorem almSubFeasible_eq_inter_rltEqualitiesSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) :
    almSubFeasible A b B =
      rltEqualitiesSet A b B ∩
        (ProperCone.psdCone (Unit ⊕ Fin n) : Set (Matrix.SymmFrobenius (Unit ⊕ Fin n))) := by
  rw [← inter_rltCone_hyperplane_eq A b B]; ext Y
  simp only [mem_almSubFeasible_iff, inner_preprocH0_left, inner_preprocHk_left,
    preprocHLast_def, Set.mem_inter_iff, SetLike.mem_coe, mem_subspacePsdCone_iff,
    mem_rltHyperplaneSet_iff, sub_eq_zero]; tauto

end ConstraintMatrices

/-! ### Invertible congruence matrix `K`, congruence identities, and diagonal reformulation -/

section PreprocessingTransform

/-- Invertible preprocessing matrix $K = [1, \frac{1}{2} e^\top; 0, \frac{1}{2} I_n]$. -/
noncomputable def preprocK (n : ℕ) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | .inl (), .inl () => 1 | .inl (), .inr _ => (1 / 2 : ℝ)
    | .inr _, .inl () => 0 | .inr i, .inr j => if i = j then (1 / 2 : ℝ) else 0
/-- Top-left entry of `preprocK n` is `1`. -/
@[simp, grind =] lemma preprocK_inl_inl (n : ℕ) : preprocK n (.inl ()) (.inl ()) = 1 := rfl
/-- Top-right border entries of `preprocK n` equal `1/2`. -/
@[simp, grind =] lemma preprocK_inl_inr (n : ℕ) (j : Fin n) :
    preprocK n (.inl ()) (.inr j) = (1 / 2 : ℝ) := rfl
/-- Bottom-left border entries of `preprocK n` vanish. -/
@[simp, grind =] lemma preprocK_inr_inl (n : ℕ) (i : Fin n) :
    preprocK n (.inr i) (.inl ()) = 0 := rfl
/-- Bottom-right block entries of `preprocK n` equal `(1/2) I_n`. -/
@[simp, grind =] lemma preprocK_inr_inr (n : ℕ) (i j : Fin n) :
    preprocK n (.inr i) (.inr j) = if i = j then (1 / 2 : ℝ) else 0 := rfl

/-- Explicit inverse matrix $K^{-1} = [1, -e^\top; 0, 2 I_n]$ of `preprocK n`. -/
def preprocKInv (n : ℕ) : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | .inl (), .inl () => 1 | .inl (), .inr _ => -1
    | .inr _, .inl () => 0 | .inr i, .inr j => if i = j then 2 else 0
/-- Top-left entry of `preprocKInv n` is `1`. -/
@[simp, grind =] lemma preprocKInv_inl_inl (n : ℕ) : preprocKInv n (.inl ()) (.inl ()) = 1 := rfl
/-- Top-right border entries of `preprocKInv n` equal `-1`. -/
@[simp, grind =] lemma preprocKInv_inl_inr (n : ℕ) (j : Fin n) :
    preprocKInv n (.inl ()) (.inr j) = -1 := rfl
/-- Bottom-left border entries of `preprocKInv n` vanish. -/
@[simp, grind =] lemma preprocKInv_inr_inl (n : ℕ) (i : Fin n) :
    preprocKInv n (.inr i) (.inl ()) = 0 := rfl
/-- Bottom-right block entries of `preprocKInv n` equal `2 I_n`. -/
@[simp, grind =] lemma preprocKInv_inr_inr (n : ℕ) (i j : Fin n) :
    preprocKInv n (.inr i) (.inr j) = if i = j then 2 else 0 := rfl

/-- Right inverse identity `preprocK n * preprocKInv n = 1`. -/
@[simp] theorem preprocK_mul_inv (n : ℕ) : preprocK n * preprocKInv n = 1 := by
  ext a b; rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | j <;>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, preprocK_inl_inl, preprocK_inl_inr, preprocK_inr_inl, preprocK_inr_inr,
      preprocKInv_inl_inl, preprocKInv_inl_inr, preprocKInv_inr_inl, preprocKInv_inr_inr,
      Matrix.one_apply]
  · simp
  · simp only [one_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      reduceCtorEq]; norm_num
  · simp
  · simp only [zero_mul, zero_add, ite_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Sum.inr.injEq]; split_ifs <;> norm_num

/-- Left inverse identity `preprocKInv n * preprocK n = 1`. -/
@[simp] theorem preprocKInv_mul (n : ℕ) : preprocKInv n * preprocK n = 1 := by
  ext a b; rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | j <;>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, preprocK_inl_inl, preprocK_inl_inr, preprocK_inr_inl, preprocK_inr_inr,
      preprocKInv_inl_inl, preprocKInv_inl_inr, preprocKInv_inr_inl, preprocKInv_inr_inr,
      Matrix.one_apply]
  · simp
  · simp only [one_mul, neg_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, reduceCtorEq]; norm_num
  · simp
  · simp only [zero_mul, zero_add, ite_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Sum.inr.injEq]; split_ifs <;> norm_num

/-- `preprocK n` is invertible in the matrix ring. -/
theorem isUnit_preprocK (n : ℕ) : IsUnit (preprocK n) :=
  ⟨⟨preprocK n, preprocKInv n, preprocK_mul_inv n, preprocKInv_mul n⟩, rfl⟩

/-- Left congruence inverse identity `conjSymm K (conjSymm K⁻¹ Y) = Y`. -/
@[simp] theorem conjSymm_preprocK_conjSymm_preprocKInv {n : ℕ}
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    conjSymm (preprocK n) (conjSymm (preprocKInv n) Y) = Y := by
  rw [← conjSymm_mul, preprocK_mul_inv, conjSymm_one]
/-- Right congruence inverse identity `conjSymm K⁻¹ (conjSymm K Y) = Y`. -/
@[simp] theorem conjSymm_preprocKInv_conjSymm_preprocK {n : ℕ}
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    conjSymm (preprocKInv n) (conjSymm (preprocK n) Y) = Y := by
  rw [← conjSymm_mul, preprocKInv_mul, conjSymm_one]
/-- Transposed left congruence inverse identity `conjSymm Kᵀ (conjSymm (K⁻¹)ᵀ Y) = Y`. -/
@[simp] theorem conjSymm_preprocK_transpose_conjSymm_preprocKInv_transpose {n : ℕ}
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    conjSymm (preprocK n)ᵀ (conjSymm (preprocKInv n)ᵀ Y) = Y := by
  rw [← conjSymm_mul, ← Matrix.transpose_mul, preprocKInv_mul, Matrix.transpose_one, conjSymm_one]
/-- Transposed right congruence inverse identity `conjSymm (K⁻¹)ᵀ (conjSymm Kᵀ Y) = Y`. -/
@[simp] theorem conjSymm_preprocKInv_transpose_conjSymm_preprocK_transpose {n : ℕ}
    (Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    conjSymm (preprocKInv n)ᵀ (conjSymm (preprocK n)ᵀ Y) = Y := by
  rw [← conjSymm_mul, ← Matrix.transpose_mul, preprocK_mul_inv, Matrix.transpose_one, conjSymm_one]
/-- Injectivity of congruence by `preprocK n`. -/
theorem conjSymm_preprocK_injective (n : ℕ) : Function.Injective (conjSymm (preprocK n)) :=
  Function.LeftInverse.injective (conjSymm_preprocKInv_conjSymm_preprocK (n := n))
/-- Injectivity of congruence by `(preprocK n)ᵀ`. -/
theorem conjSymm_preprocK_transpose_injective (n : ℕ) :
    Function.Injective (conjSymm (preprocK n)ᵀ) :=
  Function.LeftInverse.injective
    (conjSymm_preprocKInv_transpose_conjSymm_preprocK_transpose (n := n))

/-- Congruence by `preprocK n` preserves and reflects membership in `ProperCone.psdCone`. -/
theorem conjSymm_preprocK_mem_psdCone_iff {n : ℕ} {Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)} :
    conjSymm (preprocK n) Y ∈ ProperCone.psdCone (Unit ⊕ Fin n) ↔
      Y ∈ ProperCone.psdCone (Unit ⊕ Fin n) :=
  ⟨fun h ↦ by
    rw [← conjSymm_preprocKInv_conjSymm_preprocK Y]
    exact conjSymm_mem_psdCone (preprocKInv n) h, conjSymm_mem_psdCone (preprocK n)⟩

/-- Congruence by `(preprocK n)ᵀ` preserves and reflects membership in `ProperCone.psdCone`. -/
theorem conjSymm_preprocK_transpose_mem_psdCone_iff {n : ℕ}
    {Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n)} :
    conjSymm (preprocK n)ᵀ Yhat ∈ ProperCone.psdCone (Unit ⊕ Fin n) ↔
      Yhat ∈ ProperCone.psdCone (Unit ⊕ Fin n) :=
  ⟨fun h ↦ by
    rw [← conjSymm_preprocKInv_transpose_conjSymm_preprocK_transpose Yhat]
    exact conjSymm_mem_psdCone (preprocKInv n)ᵀ h, conjSymm_mem_psdCone (preprocK n)ᵀ⟩

/-- Adjoint identity `inner ℝ C (conjSymm Kᵀ Yhat) = inner ℝ (conjSymm K C) Yhat`. -/
theorem inner_conjSymm_preprocK_right {n : ℕ}
    (C Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    inner ℝ C (conjSymm (preprocK n)ᵀ Yhat) = inner ℝ (conjSymm (preprocK n) C) Yhat :=
  (inner_conjSymm_left (preprocK n) C Yhat).symm

/-- Congruence transforms rank-one outer products: `conjSymm M (outerSelf v) = outerSelf (M *ᵥ v)`.
-/
theorem conjSymm_outerSelf {k : Type*} [Fintype k] (M : Matrix k k ℝ) (v : EuclideanSpace ℝ k) :
    conjSymm M (Matrix.SymmFrobenius.outerSelf v) =
      Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (M *ᵥ v.ofLp)) := by
  ext i j
  simp only [toMatrix_conjSymm, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- Congruence invariance of $H_0$: `conjSymm (preprocK n) (preprocH0 n) = preprocH0 n`. -/
@[simp] theorem conjSymm_preprocK_preprocH0 (n : ℕ) :
    conjSymm (preprocK n) (preprocH0 n) = preprocH0 n := by
  let u : EuclideanSpace ℝ (Unit ⊕ Fin n) := WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) 0)
  have hu : preprocH0 n = Matrix.SymmFrobenius.outerSelf u := by
    ext a b; rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | j <;> simp [preprocH0_def, u]
  have hKu : preprocK n *ᵥ u.ofLp = u.ofLp := by
    ext a; rcases a with ⟨⟨⟩⟩ | i <;> simp [u, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hu, conjSymm_outerSelf, hKu]

/-- Fundamental diagonalization identity
$4 K H_k K^\top + K H_0 K^\top = \mathrm{symmSingle}\,(\mathrm{.inr}\,k)\,(\mathrm{.inr}\,k)$. -/
theorem four_smul_conjSymm_preprocK_preprocHk_add {n : ℕ} (k : Fin n) :
    (4 : ℝ) • conjSymm (preprocK n) (preprocHk k) + conjSymm (preprocK n) (preprocH0 n) =
      Matrix.SymmFrobenius.symmSingle (.inr k) (.inr k) := by
  let v : EuclideanSpace ℝ (Unit ⊕ Fin n) :=
    WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ (-1 : ℝ)) (fun i : Fin n ↦ if i = k then 2 else 0))
  let w : EuclideanSpace ℝ (Unit ⊕ Fin n) :=
    WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ (0 : ℝ)) (fun i : Fin n ↦ if i = k then 1 else 0))
  have hv : (4 : ℝ) • preprocHk k + preprocH0 n = Matrix.SymmFrobenius.outerSelf v := by
    ext a b; rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | j <;>
      simp [preprocHk_def, preprocH0_eq_symmSingle,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply, v]
    · by_cases hj : j = k <;> simp [hj]; norm_num
    · by_cases hi : i = k <;> simp [hi]; norm_num
    · by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]; norm_num
  have hw : Matrix.SymmFrobenius.outerSelf w =
      Matrix.SymmFrobenius.symmSingle (.inr k) (.inr k) := by
    ext a b; rcases a with ⟨⟨⟩⟩ | i <;> rcases b with ⟨⟨⟩⟩ | j <;>
      simp [Matrix.SymmFrobenius.toMatrix_symmSingle_apply, w]
    · by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
  have hKv : preprocK n *ᵥ v.ofLp = w.ofLp := by
    ext a; rcases a with ⟨⟨⟩⟩ | i <;>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton, preprocK_inl_inl, preprocK_inl_inr,
        preprocK_inr_inl, preprocK_inr_inr, Sum.elim_inl, Sum.elim_inr, v, w]
    · simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
    · simp only [zero_mul, zero_add, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      split_ifs <;> norm_num
  rw [← map_smul, ← map_add, hv, conjSymm_outerSelf, hKv, hw]

/-- Explicit congruence formula $K H_k K^\top = \frac{1}{4} E_{kk} - \frac{1}{4} H_0$. -/
theorem conjSymm_preprocK_preprocHk {n : ℕ} (k : Fin n) :
    conjSymm (preprocK n) (preprocHk k) =
      (1 / 4 : ℝ) • Matrix.SymmFrobenius.symmSingle (.inr k) (.inr k) -
        (1 / 4 : ℝ) • preprocH0 n := by
  have h := four_smul_conjSymm_preprocK_preprocHk_add k
  rw [conjSymm_preprocK_preprocH0] at h
  have hscale := congrArg (fun X ↦ (1 / 4 : ℝ) • X) (eq_sub_of_add_eq h)
  simpa only [smul_smul, smul_sub, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul] using hscale

/-- Congruence distributes over Gram outer products: `conjSymm M (gramOuter P) = gramOuter (M * P)`.
-/
theorem conjSymm_gramOuter {k r : Type*} [Fintype k] [Fintype r]
    (M : Matrix k k ℝ) (P : Matrix k r ℝ) :
    conjSymm M (gramOuter P) = gramOuter (M * P) := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  simp only [toMatrix_conjSymm, toMatrix_gramOuter, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Preprocessed subspace constraint matrix $N = K P$ where $P = \mathrm{rltConeMatrix}\, A\, b$. -/
noncomputable def preprocN {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Matrix (Unit ⊕ Fin n) (Fin m) ℝ := preprocK n * rltConeMatrix A b
/-- Definitional formula for `preprocN`. -/
lemma preprocN_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    preprocN A b = preprocK n * rltConeMatrix A b := rfl
/-- Congruence of $H_{n+1} = P P^\top$ by `preprocK n` equals `gramOuter (preprocN A b)`. -/
@[simp] theorem conjSymm_preprocK_preprocHLast {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    conjSymm (preprocK n) (preprocHLast A b) = gramOuter (preprocN A b) :=
  conjSymm_gramOuter (preprocK n) (rltConeMatrix A b)

/-- Whenever `A : Matrix (Fin m) (Fin n) ℝ` has full row rank `m`, `preprocN A b` has full column
rank `m`. -/
theorem rank_preprocN_eq_of_rank_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ)
    (hA : A.rank = m) : (preprocN A b).rank = m := by
  have hP : (rltConeMatrix A b).rank = Fintype.card (Fin m) :=
    (rank_rltConeMatrix_eq_of_rank_eq b hA).trans (Fintype.card_fin m).symm
  have hinjP := (Matrix.rank_eq_card_iff_mulVec_injective (rltConeMatrix A b)).mp hP
  have hinjN : Function.Injective (preprocN A b).mulVec := fun v₁ v₂ hv ↦ hinjP <| by
    simpa only [preprocN_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, preprocKInv_mul,
      Matrix.one_mul] using congrArg (preprocKInv n).mulVec hv
  exact ((Matrix.rank_eq_card_iff_mulVec_injective (preprocN A b)).mpr hinjN).trans
    (Fintype.card_fin m)

/-- Diagonal constraint operator
$\mathcal{D}(\widehat{Y}) = [\widehat{Y}_{11}; \mathrm{diag}_B(\widehat{Y}_{22})]$. -/
noncomputable def preprocDiagMap {n : ℕ} (B : Finset (Fin n)) :
    Matrix.SymmFrobenius (Unit ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Unit ⊕ ↥B) :=
  let L : Matrix.SymmFrobenius (Unit ⊕ Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Unit ⊕ ↥B) :=
    { toFun := fun Yhat ↦ WithLp.toLp 2
        (Sum.elim (fun _ : Unit ↦ blockZ Yhat) (fun k : ↥B ↦ (blockMat Yhat).toMatrix k.1 k.1))
      map_add' := fun _ _ ↦ by ext (⟨⟨⟩⟩ | k) <;> simp
      map_smul' := fun _ _ ↦ by ext (⟨⟨⟩⟩ | k) <;> simp }
  ⟨L, LinearMap.continuous_of_finiteDimensional L⟩

/-- Leading coordinate `.inl ()` of `preprocDiagMap B Yhat` equals `blockZ Yhat`. -/
@[simp, grind =] lemma preprocDiagMap_apply_inl {n : ℕ} (B : Finset (Fin n))
    (Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    (preprocDiagMap B Yhat).ofLp (.inl ()) = blockZ Yhat := rfl
/-- Binary-index coordinate `.inr k` of `preprocDiagMap B Yhat`. -/
@[simp, grind =] lemma preprocDiagMap_apply_inr {n : ℕ} (B : Finset (Fin n))
    (Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n)) (k : ↥B) :
    (preprocDiagMap B Yhat).ofLp (.inr k) = (blockMat Yhat).toMatrix k.1 k.1 := rfl
/-- All-ones right-hand side vector $e \in \mathbb{R}^{1 + |B|}$ for `preprocDiagMap`. -/
noncomputable def preprocDiagRhs {n : ℕ} (B : Finset (Fin n)) : EuclideanSpace ℝ (Unit ⊕ ↥B) :=
  WithLp.toLp 2 (fun _ : Unit ⊕ ↥B ↦ (1 : ℝ))
/-- Leading coordinate `.inl ()` of `preprocDiagRhs B` equals `1`. -/
@[simp, grind =] lemma preprocDiagRhs_apply_inl {n : ℕ} (B : Finset (Fin n)) :
    (preprocDiagRhs B).ofLp (.inl ()) = 1 := rfl
/-- Binary-index coordinate `.inr k` of `preprocDiagRhs B` equals `1`. -/
@[simp, grind =] lemma preprocDiagRhs_apply_inr {n : ℕ} (B : Finset (Fin n)) (k : ↥B) :
    (preprocDiagRhs B).ofLp (.inr k) = 1 := rfl

/-- Characterization of `preprocDiagMap B Yhat = preprocDiagRhs B` by diagonal entries. -/
theorem preprocDiagMap_eq_rhs_iff {n : ℕ} (B : Finset (Fin n))
    {Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n)} :
    preprocDiagMap B Yhat = preprocDiagRhs B ↔
      blockZ Yhat = 1 ∧ ∀ k ∈ B, (blockMat Yhat).toMatrix k k = 1 := by
  refine ⟨fun h ↦ ⟨by simpa using congrFun (congrArg WithLp.ofLp h) (.inl ()),
      fun k hk ↦ by simpa using congrFun (congrArg WithLp.ofLp h) (.inr ⟨k, hk⟩)⟩,
    fun ⟨hz, hB⟩ ↦ ?_⟩
  ext (⟨⟨⟩⟩ | ⟨k, hk⟩)
  · simp [hz]
  · simpa using hB k hk

/-- Explicit adjoint formula for `(preprocDiagMap B).adjoint`. -/
theorem adjoint_preprocDiagMap {n : ℕ} (B : Finset (Fin n))
    (y : EuclideanSpace ℝ (Unit ⊕ ↥B)) :
    (preprocDiagMap B).adjoint y =
      y.ofLp (.inl ()) • preprocH0 n +
        ∑ k : ↥B, y.ofLp (.inr k) • Matrix.SymmFrobenius.symmSingle (.inr k.1) (.inr k.1) := by
  apply ext_inner_left ℝ; intro X
  rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, inner_add_right, inner_smul_right, real_inner_comm (preprocH0 n),
    inner_preprocH0_left, inner_sum]
  simp only [preprocDiagMap_apply_inl, preprocDiagMap_apply_inr, inner_smul_right,
    Matrix.SymmFrobenius.inner_symmSingle_self_right, toMatrix_blockMat_apply]

/-- Intermediate preprocessed feasible set obtained from the congruence change of variables
$\widehat{Y} = (K^{-1})^\top Y K^{-1}$. -/
def almSub2Feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) : Set (Matrix.SymmFrobenius (Unit ⊕ Fin n)) :=
  {Yhat | inner ℝ (conjSymm (preprocK n) (preprocH0 n)) Yhat = 1 ∧
    (∀ k ∈ B, inner ℝ ((4 : ℝ) • conjSymm (preprocK n) (preprocHk k) +
      conjSymm (preprocK n) (preprocH0 n)) Yhat = 1) ∧
    inner ℝ (conjSymm (preprocK n) (preprocHLast A b)) Yhat = 0 ∧
    Yhat ∈ ProperCone.psdCone (Unit ⊕ Fin n)}
/-- Membership characterization for `almSub2Feasible`. -/
@[simp, grind =] lemma mem_almSub2Feasible_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) {Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n)} :
    Yhat ∈ almSub2Feasible A b B ↔
      inner ℝ (conjSymm (preprocK n) (preprocH0 n)) Yhat = 1 ∧
      (∀ k ∈ B, inner ℝ ((4 : ℝ) • conjSymm (preprocK n) (preprocHk k) +
        conjSymm (preprocK n) (preprocH0 n)) Yhat = 1) ∧
      inner ℝ (conjSymm (preprocK n) (preprocHLast A b)) Yhat = 0 ∧
      Yhat ∈ ProperCone.psdCone (Unit ⊕ Fin n) := .rfl

/-- Preprocessed feasible set
$\{\widehat{Y} : \mathcal{D}(\widehat{Y}) = e,\ \langle N N^\top, \widehat{Y} \rangle = 0,\
\widehat{Y} \succeq 0\}$. -/
def preprocProjFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) : Set (Matrix.SymmFrobenius (Unit ⊕ Fin n)) :=
  {Yhat | preprocDiagMap B Yhat = preprocDiagRhs B ∧
    inner ℝ (gramOuter (preprocN A b)) Yhat = 0 ∧ Yhat ∈ ProperCone.psdCone (Unit ⊕ Fin n)}
/-- Membership characterization for `preprocProjFeasible`. -/
@[simp, grind =] lemma mem_preprocProjFeasible_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) {Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n)} :
    Yhat ∈ preprocProjFeasible A b B ↔
      preprocDiagMap B Yhat = preprocDiagRhs B ∧
      inner ℝ (gramOuter (preprocN A b)) Yhat = 0 ∧
      Yhat ∈ ProperCone.psdCone (Unit ⊕ Fin n) := .rfl
/-- Characterization of `preprocProjFeasible A b B` using `subspacePsdCone (preprocN A b)`. -/
theorem mem_preprocProjFeasible_iff_subspacePsdCone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) {Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n)} :
    Yhat ∈ preprocProjFeasible A b B ↔
      Yhat ∈ subspacePsdCone (preprocN A b) ∧ preprocDiagMap B Yhat = preprocDiagRhs B := by
  simp only [mem_preprocProjFeasible_iff, mem_subspacePsdCone_iff]; tauto

/-- Equivalence of the intermediate preprocessed feasible set `almSub2Feasible` and
`preprocProjFeasible`. -/
theorem almSub2Feasible_eq_preprocProjFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) :
    almSub2Feasible A b B = preprocProjFeasible A b B := by
  ext Yhat; simp only [mem_almSub2Feasible_iff, mem_preprocProjFeasible_iff,
    four_smul_conjSymm_preprocK_preprocHk_add]
  simp only [conjSymm_preprocK_preprocH0, inner_preprocH0_left,
    Matrix.SymmFrobenius.inner_symmSingle_self_left, conjSymm_preprocK_preprocHLast,
    preprocDiagMap_eq_rhs_iff, toMatrix_blockMat_apply]; tauto

/-- Membership correspondence between `preprocProjFeasible A b B` and `almSubFeasible A b B` under
`conjSymm (preprocK n)ᵀ`. -/
theorem mem_preprocProjFeasible_iff_conjSymm_mem_almSubFeasible {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (B : Finset (Fin n))
    {Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n)} :
    Yhat ∈ preprocProjFeasible A b B ↔ conjSymm (preprocK n)ᵀ Yhat ∈ almSubFeasible A b B := by
  rw [← almSub2Feasible_eq_preprocProjFeasible]
  simp only [mem_almSub2Feasible_iff, mem_almSubFeasible_iff, inner_conjSymm_preprocK_right,
    conjSymm_preprocK_transpose_mem_psdCone_iff, inner_add_left, inner_smul_left,
    RCLike.conj_to_real]
  exact ⟨fun ⟨h0, hB, hl, hp⟩ ↦ ⟨h0, fun k hk ↦ by linarith [hB k hk], hl, hp⟩,
    fun ⟨h0, hB, hl, hp⟩ ↦ ⟨h0, fun k hk ↦ by rw [hB k hk, h0]; norm_num, hl, hp⟩⟩

/-- Congruence by `(preprocK n)ᵀ` is a bijection from `preprocProjFeasible A b B` onto
`rltEqualitiesSet A b B ∩ ProperCone.psdCone (Unit ⊕ Fin n)`. -/
theorem bijOn_conjSymm_preprocK_transpose_preprocProjFeasible {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (B : Finset (Fin n)) :
    Set.BijOn (conjSymm (preprocK n)ᵀ) (preprocProjFeasible A b B)
      (rltEqualitiesSet A b B ∩
        (ProperCone.psdCone (Unit ⊕ Fin n) : Set (Matrix.SymmFrobenius (Unit ⊕ Fin n)))) := by
  rw [← almSubFeasible_eq_inter_rltEqualitiesSet]
  refine ⟨fun _ h ↦ (mem_preprocProjFeasible_iff_conjSymm_mem_almSubFeasible A b B).mp h,
    (conjSymm_preprocK_transpose_injective n).injOn, fun Y hY ↦
      ⟨conjSymm (preprocKInv n)ᵀ Y, ?_,
        conjSymm_preprocK_transpose_conjSymm_preprocKInv_transpose Y⟩⟩
  rw [mem_preprocProjFeasible_iff_conjSymm_mem_almSubFeasible,
    conjSymm_preprocK_transpose_conjSymm_preprocKInv_transpose]; exact hY

/-- Objective value images of `rltEqualitiesSet A b B ∩ psdCone` under `L` and of
`preprocProjFeasible A b B` under `Yhat ↦ L (conjSymm (preprocK n)ᵀ Yhat)` coincide. -/
theorem image_preprocProjFeasible_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (L : Matrix.SymmFrobenius (Unit ⊕ Fin n) → ℝ) :
    L '' (rltEqualitiesSet A b B ∩
        (ProperCone.psdCone (Unit ⊕ Fin n) : Set (Matrix.SymmFrobenius (Unit ⊕ Fin n)))) =
      (fun Yhat ↦ L (conjSymm (preprocK n)ᵀ Yhat)) '' preprocProjFeasible A b B := by
  rw [← (bijOn_conjSymm_preprocK_transpose_preprocProjFeasible A b B).image_eq, Set.image_image]
/-- Real optimal value equivalence between the original and preprocessed ALM subproblems. -/
theorem sInf_preprocProjFeasible_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (L : Matrix.SymmFrobenius (Unit ⊕ Fin n) → ℝ) :
    sInf (L '' (rltEqualitiesSet A b B ∩
        (ProperCone.psdCone (Unit ⊕ Fin n) : Set (Matrix.SymmFrobenius (Unit ⊕ Fin n))))) =
      sInf ((fun Yhat ↦ L (conjSymm (preprocK n)ᵀ Yhat)) '' preprocProjFeasible A b B) := by
  rw [image_preprocProjFeasible_eq]
/-- Extended-real optimal value equivalence between original and preprocessed ALM subproblems. -/
theorem sInf_ereal_preprocProjFeasible_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (L : Matrix.SymmFrobenius (Unit ⊕ Fin n) → ℝ) :
    sInf ((fun Y ↦ (L Y : EReal)) '' (rltEqualitiesSet A b B ∩
        (ProperCone.psdCone (Unit ⊕ Fin n) : Set (Matrix.SymmFrobenius (Unit ⊕ Fin n))))) =
      sInf ((fun Yhat ↦ (L (conjSymm (preprocK n)ᵀ Yhat) : EReal)) ''
        preprocProjFeasible A b B) := by
  rw [← (bijOn_conjSymm_preprocK_transpose_preprocProjFeasible A b B).image_eq, Set.image_image]

end PreprocessingTransform

/-! ### Preprocessed projection subproblem and dual optimality -/

section PreprocProjectionDual

/-- Dual objective function for the preprocessed projection subproblem:
`y ↦ (1/2) * ‖Π_{S_+}(J (Ghat + D^*(y)) J)‖^2 - ⟨e, y⟩` where `J = orthProjJ (preprocN A b)`. -/
noncomputable def preprocProjDualObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (Ghat : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (Unit ⊕ ↥B)) : ℝ :=
  (1 / 2 : ℝ) *
      ‖(ProperCone.psdCone (Unit ⊕ Fin n)).proj
        (conjSymm (orthProjJ (preprocN A b)) (Ghat + (preprocDiagMap B).adjoint y))‖ ^ 2 -
    inner ℝ (preprocDiagRhs B) y

private lemma rank_preprocN_eq_card {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ)
    (hA : A.rank = m) : (preprocN A b).rank = Fintype.card (Fin m) :=
  (rank_preprocN_eq_of_rank_eq b hA).trans (Fintype.card_fin m).symm

/-- Whenever `A` has full row rank `m`, `preprocProjDualObj` coincides with the projection dual
formed directly on `subspacePsdCone (preprocN A b)`. -/
theorem preprocProjDualObj_eq_subspaceProj {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : Fin m → ℝ) (B : Finset (Fin n)) (Ghat : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (hA : A.rank = m) (y : EuclideanSpace ℝ (Unit ⊕ ↥B)) :
    preprocProjDualObj A b B Ghat y =
      (1 / 2 : ℝ) *
          ‖(subspacePsdCone (preprocN A b)).proj (Ghat + (preprocDiagMap B).adjoint y)‖ ^ 2 -
        inner ℝ (preprocDiagRhs B) y := by
  rw [preprocProjDualObj, lemma_proj_JGJ (rank_preprocN_eq_card b hA)]

private lemma hasGradientAt_half_norm_sq_proj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : ProperCone ℝ E) (z : E) :
    HasGradientAt (fun w : E ↦ (1 / 2 : ℝ) * ‖K.proj w‖ ^ 2) (K.proj z) z := by
  open scoped Topology in
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hle : ∀ h : E, ‖(1 / 2 : ℝ) * ‖K.proj (z + h)‖ ^ 2 - (1 / 2 : ℝ) * ‖K.proj z‖ ^ 2 -
      (InnerProductSpace.toDual ℝ E (K.proj z)) h‖ ≤ ‖h‖ ^ 2 := fun h ↦ by
    set p := K.proj z; set q := K.proj (z + h)
    have hsplit : ∀ w : E, ‖K.proj w‖ ^ 2 = ‖w‖ ^ 2 - ‖w - K.proj w‖ ^ 2 := fun w ↦ by
      have hpol : K.polar.proj w = w - K.proj w := eq_sub_of_add_eq' (K.add_polar_proj_eq_self w)
      linarith [K.norm_sq_eq_norm_proj_sq_add_norm_polar_proj_sq w,
        show ‖K.polar.proj w‖ ^ 2 = ‖w - K.proj w‖ ^ 2 by rw [hpol]]
    have hdist : ∀ w u : E, u ∈ K → ‖w - K.proj w‖ ^ 2 ≤ ‖w - u‖ ^ 2 := fun w u hu ↦
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr <| by
        rw [K.norm_sub_proj_eq_iInf w]
        exact ciInf_le (⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ :
          BddBelow (Set.range fun v : K ↦ ‖w - v.1‖)) ⟨u, hu⟩
    have hdist_q := hdist (z + h) p (K.proj_mem z); have hdist_p := hdist z q (K.proj_mem (z + h))
    have h2 := norm_add_sq_real z h
    have hlow : inner ℝ p h ≤ (1 / 2 : ℝ) * ‖q‖ ^ 2 - (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
      rw [show (z + h) - p = (z - p) + h by abel, norm_add_sq_real] at hdist_q
      have h3 : inner ℝ z h - inner ℝ (z - p) h = inner ℝ p h := by
        rw [← inner_sub_left, sub_sub_cancel]
      rw [hsplit (z + h), hsplit z]; linarith
    have hhigh : (1 / 2 : ℝ) * ‖q‖ ^ 2 - (1 / 2 : ℝ) * ‖p‖ ^ 2 ≤ inner ℝ q h := by
      have h1 : ‖z - q‖ ^ 2 = ‖(z + h) - q‖ ^ 2 - 2 * inner ℝ ((z + h) - q) h + ‖h‖ ^ 2 := by
        rw [show z - q = ((z + h) - q) - h by abel, norm_sub_sq_real]
      have h3 : inner ℝ z h - inner ℝ ((z + h) - q) h = inner ℝ q h - ‖h‖ ^ 2 := by
        rw [← inner_sub_left, show z - ((z + h) - q) = q - h by abel, inner_sub_left,
          real_inner_self_eq_norm_sq]
      rw [hsplit (z + h), hsplit z]; linarith
    have hcs : inner ℝ q h - inner ℝ p h ≤ ‖h‖ ^ 2 := by
      rw [← inner_sub_left]
      have hlip : ‖q - p‖ ≤ ‖h‖ := by
        simpa [q, p, add_sub_cancel_left] using K.lipschitzWith_one_proj.norm_sub_le (z + h) z
      calc inner ℝ (q - p) h ≤ ‖q - p‖ * ‖h‖ := real_inner_le_norm (q - p) h
        _ ≤ ‖h‖ * ‖h‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg h)
        _ = ‖h‖ ^ 2 := (sq ‖h‖).symm
    rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  refine (Asymptotics.isBigO_of_le (𝓝 (0 : E)) fun h ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg ‖h‖)]; exact hle h).trans_isLittleO
    (Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh; rw [Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

/-- Exact gradient of `preprocProjDualObj A b B Ghat` at `y`:
`preprocDiagMap B (conjSymm J ((psdCone _).proj (conjSymm J (Ghat + D^*(y))))) - e`. -/
theorem hasGradientAt_preprocProjDualObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (Ghat : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (Unit ⊕ ↥B)) :
    HasGradientAt (preprocProjDualObj A b B Ghat)
      (preprocDiagMap B
        (conjSymm (orthProjJ (preprocN A b))
          ((ProperCone.psdCone (Unit ⊕ Fin n)).proj
            (conjSymm (orthProjJ (preprocN A b)) (Ghat + (preprocDiagMap B).adjoint y)))) -
        preprocDiagRhs B) y := by
  let J := orthProjJ (preprocN A b)
  let L : EuclideanSpace ℝ (Unit ⊕ ↥B) →L[ℝ] Matrix.SymmFrobenius (Unit ⊕ Fin n) :=
    (conjSymmCLM J).comp (preprocDiagMap B).adjoint
  let P₀ := (ProperCone.psdCone (Unit ⊕ Fin n)).proj
    (conjSymm J (Ghat + (preprocDiagMap B).adjoint y))
  have hg : HasFDerivAt (fun w ↦ conjSymm J (Ghat + (preprocDiagMap B).adjoint w)) L y := by
    rw [show (fun w ↦ conjSymm J (Ghat + (preprocDiagMap B).adjoint w)) =
      fun w ↦ conjSymm J Ghat + L w by ext w a b; simp [L, map_add]]
    exact L.hasFDerivAt.const_add (conjSymm J Ghat)
  have hf := (hasGradientAt_half_norm_sq_proj (ProperCone.psdCone (Unit ⊕ Fin n))
    (conjSymm J (Ghat + (preprocDiagMap B).adjoint y))).hasFDerivAt
  have hsub := (hf.comp y hg).sub
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Unit ⊕ ↥B)) (preprocDiagRhs B)).hasFDerivAt
      (x := y))
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Unit ⊕ ↥B))
        (preprocDiagMap B (conjSymm J P₀) - preprocDiagRhs B) =
      (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Unit ⊕ Fin n)) P₀).comp L -
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Unit ⊕ ↥B)) (preprocDiagRhs B) := by
    ext v
    simp only [sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      InnerProductSpace.toDual_apply_apply, map_sub, L, conjSymmCLM_apply]
    rw [← inner_conjSymm_symm (orthProjJ_isSymm (preprocN A b)),
      ContinuousLinearMap.adjoint_inner_right]
  rwa [hdual]

private lemma preproc_duality_identity_aux {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : Fin m → ℝ) (B : Finset (Fin n)) (Ghat : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (hA : A.rank = m) {Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n)}
    (hDY : preprocDiagMap B Yhat = preprocDiagRhs B) (y : EuclideanSpace ℝ (Unit ⊕ ↥B)) :
    ‖Yhat - Ghat‖ ^ 2 / 2 + preprocProjDualObj A b B Ghat y - ‖Ghat‖ ^ 2 / 2 =
      (‖Yhat - (Ghat + (preprocDiagMap B).adjoint y)‖ ^ 2 -
        ‖(subspacePsdCone (preprocN A b)).proj (Ghat + (preprocDiagMap B).adjoint y) -
          (Ghat + (preprocDiagMap B).adjoint y)‖ ^ 2) / 2 := by
  set N := preprocN A b; set Z := Ghat + (preprocDiagMap B).adjoint y
  have hZ : ‖Z‖ ^ 2 =
      ‖(subspacePsdCone N).proj Z‖ ^ 2 + ‖(subspacePsdCone N).proj Z - Z‖ ^ 2 := by
    have hpol : (subspacePsdCone N).polar.proj Z = Z - (subspacePsdCone N).proj Z :=
      eq_sub_of_add_eq' ((subspacePsdCone N).add_polar_proj_eq_self Z)
    rw [norm_sub_rev ((subspacePsdCone N).proj Z) Z, ← hpol]
    exact (subspacePsdCone N).norm_sq_eq_norm_proj_sq_add_norm_polar_proj_sq Z
  have hadj : inner ℝ (Yhat - Ghat) ((preprocDiagMap B).adjoint y) =
      inner ℝ (preprocDiagRhs B) y - inner ℝ Ghat ((preprocDiagMap B).adjoint y) := by
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_right, hDY,
      ContinuousLinearMap.adjoint_inner_right]
  have h1 : ‖Yhat - Z‖ ^ 2 = ‖Yhat - Ghat‖ ^ 2 -
      2 * inner ℝ (Yhat - Ghat) ((preprocDiagMap B).adjoint y) +
      ‖(preprocDiagMap B).adjoint y‖ ^ 2 := by
    rw [show Yhat - Z = (Yhat - Ghat) - (preprocDiagMap B).adjoint y by dsimp [Z]; abel]
    exact norm_sub_sq_real _ _
  have h2 := norm_add_sq_real Ghat ((preprocDiagMap B).adjoint y)
  rw [preprocProjDualObj_eq_subspaceProj b B Ghat hA y]; linarith

/-- Weak duality between the preprocessed projection problem and its dual `preprocProjDualObj`
whenever `A` has full row rank `m`. -/
theorem weak_duality_preprocProj {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ)
    (B : Finset (Fin n)) (Ghat : Matrix.SymmFrobenius (Unit ⊕ Fin n)) (hA : A.rank = m)
    {Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n)} (hYhat : Yhat ∈ preprocProjFeasible A b B)
    (y : EuclideanSpace ℝ (Unit ⊕ ↥B)) :
    ‖Ghat‖ ^ 2 / 2 - preprocProjDualObj A b B Ghat y ≤ ‖Yhat - Ghat‖ ^ 2 / 2 := by
  rw [mem_preprocProjFeasible_iff_subspacePsdCone] at hYhat
  set Z := Ghat + (preprocDiagMap B).adjoint y
  have hid := preproc_duality_identity_aux b B Ghat hA hYhat.2 y
  have hmin : ‖(subspacePsdCone (preprocN A b)).proj Z - Z‖ ^ 2 ≤ ‖Yhat - Z‖ ^ 2 :=
    isMinOn_proj_subspacePsdCone (preprocN A b) Z hYhat.1
  linarith

/-- Conic KKT optimality predicate for a primal-dual pair `(Yhat, y)` of the preprocessed
projection subproblem. -/
def IsPreprocProjDualKKT {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (Ghat Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (Unit ⊕ ↥B)) : Prop :=
  Yhat ∈ subspacePsdCone (preprocN A b) ∧ preprocDiagMap B Yhat = preprocDiagRhs B ∧
    Yhat - (Ghat + (preprocDiagMap B).adjoint y) ∈
      ProperCone.innerDual (subspacePsdCone (preprocN A b) : Set _) ∧
    inner ℝ Yhat (Yhat - (Ghat + (preprocDiagMap B).adjoint y)) = 0
/-- Characterization of `IsPreprocProjDualKKT`. -/
@[grind =] lemma isPreprocProjDualKKT_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) (Ghat Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (Unit ⊕ ↥B)) :
    IsPreprocProjDualKKT A b B Ghat Yhat y ↔
      Yhat ∈ subspacePsdCone (preprocN A b) ∧ preprocDiagMap B Yhat = preprocDiagRhs B ∧
        Yhat - (Ghat + (preprocDiagMap B).adjoint y) ∈
          ProperCone.innerDual (subspacePsdCone (preprocN A b) : Set _) ∧
        inner ℝ Yhat (Yhat - (Ghat + (preprocDiagMap B).adjoint y)) = 0 := .rfl

/-- Characterization of `IsPreprocProjDualKKT` via dual stationarity whenever `A` has full row
rank `m`. -/
theorem isPreprocProjDualKKT_iff_stationarity {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : Fin m → ℝ) (B : Finset (Fin n)) (Ghat Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (Unit ⊕ ↥B)) (hA : A.rank = m) :
    IsPreprocProjDualKKT A b B Ghat Yhat y ↔
      Yhat = (ProperCone.psdCone (Unit ⊕ Fin n)).proj
        (conjSymm (orthProjJ (preprocN A b)) (Ghat + (preprocDiagMap B).adjoint y)) ∧
      HasGradientAt (preprocProjDualObj A b B Ghat) 0 y := by
  set Z := Ghat + (preprocDiagMap B).adjoint y
  have hproj := lemma_proj_JGJ (rank_preprocN_eq_card b hA) Z
  have hgrad := hasGradientAt_preprocProjDualObj A b B Ghat y
  rw [isPreprocProjDualKKT_iff, ← hproj]
  constructor
  · rintro ⟨hK, hD, hdual, hcomp⟩
    have hYeq : Yhat = (subspacePsdCone (preprocN A b)).proj Z := by
      rw [ProperCone.eq_proj_iff]
      refine ⟨hK, ?_, ?_⟩
      · rw [show Z - Yhat = -(Yhat - Z) by abel, inner_neg_left, real_inner_comm, hcomp, neg_zero]
      · rw [ProperCone.mem_polar_iff_neg_mem_innerDual, show -(Z - Yhat) = Yhat - Z by abel]
        exact hdual
    refine ⟨hYeq, ?_⟩
    have hzero : preprocDiagMap B (conjSymm (orthProjJ (preprocN A b))
        ((ProperCone.psdCone (Unit ⊕ Fin n)).proj (conjSymm (orthProjJ (preprocN A b)) Z))) -
        preprocDiagRhs B = 0 := by
      rw [← hproj, ← hYeq, conjSymm_orthProjJ_of_mem hK, hD, sub_self]
    rwa [← hzero]
  · rintro ⟨rfl, h0⟩
    set Y₀ := (subspacePsdCone (preprocN A b)).proj Z
    have hK := (subspacePsdCone (preprocN A b)).proj_mem Z
    have hD : preprocDiagMap B Y₀ = preprocDiagRhs B := by
      have heq := hgrad.unique h0
      rw [← hproj, conjSymm_orthProjJ_of_mem hK] at heq; exact sub_eq_zero.mp heq
    refine ⟨hK, hD, ?_, ?_⟩
    · rw [← ProperCone.neg_mem_polar_iff_mem_innerDual, show -(Y₀ - Z) = Z - Y₀ by abel]
      exact (subspacePsdCone (preprocN A b)).sub_proj_mem_polar Z
    · rw [real_inner_comm, show Y₀ - Z = -(Z - Y₀) by abel, inner_neg_left,
        (subspacePsdCone (preprocN A b)).inner_sub_proj_self, neg_zero]

/-- KKT sufficiency and strong duality for the preprocessed projection subproblem when `A` has full
row rank `m`. -/
theorem kkt_duality_preprocProj {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ)
    (B : Finset (Fin n)) (Ghat Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (Unit ⊕ ↥B)) (hA : A.rank = m)
    (hKKT : IsPreprocProjDualKKT A b B Ghat Yhat y) :
    IsMinOn (fun Z ↦ ‖Z - Ghat‖ ^ 2 / 2) (preprocProjFeasible A b B) Yhat ∧
      IsMinOn (preprocProjDualObj A b B Ghat) Set.univ y ∧
      ‖Yhat - Ghat‖ ^ 2 / 2 + preprocProjDualObj A b B Ghat y = ‖Ghat‖ ^ 2 / 2 := by
  obtain ⟨hYeq, _⟩ := (isPreprocProjDualKKT_iff_stationarity b B Ghat Yhat y hA).mp hKKT
  have hYproj : Yhat = (subspacePsdCone (preprocN A b)).proj
      (Ghat + (preprocDiagMap B).adjoint y) := by
    rw [hYeq, lemma_proj_JGJ (rank_preprocN_eq_card b hA)]
  have hid := preproc_duality_identity_aux b B Ghat hA hKKT.2.1 y
  have hgap : ‖Yhat - Ghat‖ ^ 2 / 2 + preprocProjDualObj A b B Ghat y = ‖Ghat‖ ^ 2 / 2 := by
    rw [← hYproj, sub_self] at hid; linarith
  have hfeas := (mem_preprocProjFeasible_iff_subspacePsdCone A b B).mpr ⟨hKKT.1, hKKT.2.1⟩
  refine ⟨fun Z hZ ↦ ?_, fun y' _ ↦ ?_, hgap⟩
  · change ‖Yhat - Ghat‖ ^ 2 / 2 ≤ ‖Z - Ghat‖ ^ 2 / 2
    linarith only [hgap, weak_duality_preprocProj b B Ghat hA hZ y]
  · change preprocProjDualObj A b B Ghat y ≤ preprocProjDualObj A b B Ghat y'
    linarith only [hgap, weak_duality_preprocProj b B Ghat hA hfeas y']

/-- Converse KKT theorem for the preprocessed projection subproblem: primal feasibility and zero
duality gap imply `IsPreprocProjDualKKT A b B Ghat Yhat y`. -/
theorem kkt_of_strong_duality_preprocProj {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ)
    (B : Finset (Fin n)) (Ghat Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (Unit ⊕ ↥B)) (hA : A.rank = m)
    (hYhat : Yhat ∈ preprocProjFeasible A b B)
    (hgap : ‖Yhat - Ghat‖ ^ 2 / 2 + preprocProjDualObj A b B Ghat y = ‖Ghat‖ ^ 2 / 2) :
    IsPreprocProjDualKKT A b B Ghat Yhat y := by
  rw [mem_preprocProjFeasible_iff_subspacePsdCone] at hYhat
  have hid := preproc_duality_identity_aux b B Ghat hA hYhat.2 y
  set Z := Ghat + (preprocDiagMap B).adjoint y; set Y₀ := (subspacePsdCone (preprocN A b)).proj Z
  have hnorm_eq : ‖Yhat - Z‖ ^ 2 = ‖Y₀ - Z‖ ^ 2 := by linarith
  have hYeq := eq_proj_subspacePsdCone_of_isMinOn (preprocN A b) Z Yhat hYhat.1 fun W hW ↦ by
    change ‖Yhat - Z‖ ^ 2 ≤ ‖W - Z‖ ^ 2
    rw [hnorm_eq]; exact isMinOn_proj_subspacePsdCone (preprocN A b) Z hW
  have hproj := lemma_proj_JGJ (rank_preprocN_eq_card b hA) Z
  rw [isPreprocProjDualKKT_iff_stationarity b B Ghat Yhat y hA]
  refine ⟨hYeq.trans hproj, ?_⟩
  have hgrad := hasGradientAt_preprocProjDualObj A b B Ghat y
  have hzero : preprocDiagMap B (conjSymm (orthProjJ (preprocN A b))
      ((ProperCone.psdCone (Unit ⊕ Fin n)).proj (conjSymm (orthProjJ (preprocN A b)) Z))) -
      preprocDiagRhs B = 0 := by
    rw [← hproj, ← hYeq, conjSymm_orthProjJ_of_mem hYhat.1, hYhat.2, sub_self]
  rwa [← hzero]

/-- Any stationary point `y` of `preprocProjDualObj A b B Ghat` yields the primal optimal
projection onto `preprocProjFeasible A b B` when `A` has full row rank `m`. -/
theorem isMinOn_of_hasGradientAt_zero_preprocProjDualObj {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ) (B : Finset (Fin n))
    (Ghat : Matrix.SymmFrobenius (Unit ⊕ Fin n)) (y : EuclideanSpace ℝ (Unit ⊕ ↥B))
    (hA : A.rank = m) (hgrad : HasGradientAt (preprocProjDualObj A b B Ghat) 0 y) :
    let Yhat := (ProperCone.psdCone (Unit ⊕ Fin n)).proj
      (conjSymm (orthProjJ (preprocN A b)) (Ghat + (preprocDiagMap B).adjoint y))
    Yhat ∈ preprocProjFeasible A b B ∧
      IsMinOn (fun Z ↦ ‖Z - Ghat‖ ^ 2 / 2) (preprocProjFeasible A b B) Yhat := by
  intro Yhat
  have hKKT := (isPreprocProjDualKKT_iff_stationarity b B Ghat Yhat y hA).mpr ⟨rfl, hgrad⟩
  exact ⟨(mem_preprocProjFeasible_iff_subspacePsdCone A b B).mpr ⟨hKKT.1, hKKT.2.1⟩,
    (kkt_duality_preprocProj b B Ghat Yhat y hA hKKT).1⟩

end PreprocProjectionDual

/-! ### Shor BIQ to Max-Cut SDP reformulation -/

section ShorBiqMaxCut

/-- Feasible set of the Shor BIQ SDP:
$\{Y \in \mathbb{S}_+^{n+1} : Y_{11} = 1,\ \mathrm{diag}(X) = x\}$. -/
def shorBiqFeasible (n : ℕ) : Set (Matrix.SymmFrobenius (Unit ⊕ Fin n)) :=
  {Y | Y ∈ ProperCone.psdCone (Unit ⊕ Fin n) ∧
    blockZ Y = 1 ∧ ∀ k : Fin n, (blockMat Y).toMatrix k k = blockVec Y k}
/-- Membership characterization for `shorBiqFeasible`. -/
@[simp, grind =] lemma mem_shorBiqFeasible_iff {n : ℕ} {Y : Matrix.SymmFrobenius (Unit ⊕ Fin n)} :
    Y ∈ shorBiqFeasible n ↔ Y ∈ ProperCone.psdCone (Unit ⊕ Fin n) ∧
      blockZ Y = 1 ∧ ∀ k : Fin n, (blockMat Y).toMatrix k k = blockVec Y k := .rfl
/-- Feasible set of the Max-Cut SDP:
$\{\widehat{Y} \in \mathbb{S}_+^{n+1} : \widehat{Y}_{11} = 1,\ \mathrm{diag}(\widehat{X}) = e\}$.
-/
def maxCutSdpFeasible (n : ℕ) : Set (Matrix.SymmFrobenius (Unit ⊕ Fin n)) :=
  {Yhat | Yhat ∈ ProperCone.psdCone (Unit ⊕ Fin n) ∧
    blockZ Yhat = 1 ∧ ∀ k : Fin n, (blockMat Yhat).toMatrix k k = 1}
/-- Membership characterization for `maxCutSdpFeasible`. -/
@[simp, grind =] lemma mem_maxCutSdpFeasible_iff {n : ℕ}
    {Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n)} :
    Yhat ∈ maxCutSdpFeasible n ↔ Yhat ∈ ProperCone.psdCone (Unit ⊕ Fin n) ∧
      blockZ Yhat = 1 ∧ ∀ k : Fin n, (blockMat Yhat).toMatrix k k = 1 := .rfl

/-- Membership equivalence between `maxCutSdpFeasible n` and `shorBiqFeasible n` via
`conjSymm (preprocK n)ᵀ`. -/
theorem mem_maxCutSdpFeasible_iff_conjSymm_mem_shorBiq {n : ℕ}
    {Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n)} :
    Yhat ∈ maxCutSdpFeasible n ↔ conjSymm (preprocK n)ᵀ Yhat ∈ shorBiqFeasible n := by
  have h1 : Yhat ∈ maxCutSdpFeasible n ↔
      Yhat ∈ preprocProjFeasible (0 : Matrix (Fin 0) (Fin n) ℝ) Fin.elim0 Finset.univ := by
    simp only [mem_maxCutSdpFeasible_iff, mem_preprocProjFeasible_iff, preprocDiagMap_eq_rhs_iff,
      Finset.mem_univ, forall_const, inner_gramOuter_left, Matrix.trace_eq_zero_of_isEmpty,
      true_and]; tauto
  have h2 : conjSymm (preprocK n)ᵀ Yhat ∈ shorBiqFeasible n ↔
      conjSymm (preprocK n)ᵀ Yhat ∈
        almSubFeasible (0 : Matrix (Fin 0) (Fin n) ℝ) Fin.elim0 Finset.univ := by
    simp only [mem_shorBiqFeasible_iff, mem_almSubFeasible_iff, inner_preprocH0_left,
      inner_preprocHk_left, preprocHLast_def, inner_gramOuter_left,
      Matrix.trace_eq_zero_of_isEmpty, Finset.mem_univ, forall_const, sub_eq_zero, true_and]; tauto
  rw [h1, h2]; exact mem_preprocProjFeasible_iff_conjSymm_mem_almSubFeasible _ _ _

/-- Congruence by `(preprocK n)ᵀ` is a bijection from `maxCutSdpFeasible n` onto
`shorBiqFeasible n`. -/
theorem bijOn_conjSymm_preprocK_transpose_maxCutSdp (n : ℕ) :
    Set.BijOn (conjSymm (preprocK n)ᵀ) (maxCutSdpFeasible n) (shorBiqFeasible n) := by
  refine ⟨fun _ h ↦ mem_maxCutSdpFeasible_iff_conjSymm_mem_shorBiq.mp h,
    (conjSymm_preprocK_transpose_injective n).injOn, fun Y hY ↦
      ⟨conjSymm (preprocKInv n)ᵀ Y, ?_,
        conjSymm_preprocK_transpose_conjSymm_preprocKInv_transpose Y⟩⟩
  rw [mem_maxCutSdpFeasible_iff_conjSymm_mem_shorBiq,
    conjSymm_preprocK_transpose_conjSymm_preprocKInv_transpose]; exact hY

/-- Extended-real optimal value of the Shor BIQ SDP. -/
noncomputable def shorBiqOptVal {n : ℕ} (C : Matrix.SymmFrobenius (Unit ⊕ Fin n)) : EReal :=
  sInf ((fun Y ↦ (inner ℝ C Y : EReal)) '' shorBiqFeasible n)
/-- Real optimal value of the Shor BIQ SDP. -/
noncomputable def shorBiqRealOptVal {n : ℕ} (C : Matrix.SymmFrobenius (Unit ⊕ Fin n)) : ℝ :=
  sInf ((fun Y ↦ inner ℝ C Y) '' shorBiqFeasible n)
/-- Extended-real optimal value of the Max-Cut SDP. -/
noncomputable def maxCutSdpOptVal {n : ℕ} (C : Matrix.SymmFrobenius (Unit ⊕ Fin n)) : EReal :=
  sInf ((fun Yhat ↦ (inner ℝ C Yhat : EReal)) '' maxCutSdpFeasible n)
/-- Real optimal value of the Max-Cut SDP. -/
noncomputable def maxCutSdpRealOptVal {n : ℕ} (C : Matrix.SymmFrobenius (Unit ⊕ Fin n)) : ℝ :=
  sInf ((fun Yhat ↦ inner ℝ C Yhat) '' maxCutSdpFeasible n)
/-- Equality of objective images between the Shor BIQ SDP and the Max-Cut SDP. -/
theorem image_shorBiqFeasible_eq {n : ℕ} (C : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    (fun Y ↦ inner ℝ C Y) '' shorBiqFeasible n =
      (fun Yhat ↦ inner ℝ (conjSymm (preprocK n) C) Yhat) '' maxCutSdpFeasible n := by
  rw [← (bijOn_conjSymm_preprocK_transpose_maxCutSdp n).image_eq, Set.image_image]
  congr 1; ext Yhat; exact inner_conjSymm_preprocK_right C Yhat
/-- Exact equality of real optimal values between the Shor BIQ SDP and Max-Cut SDP. -/
theorem shorBiqRealOptVal_eq_maxCutSdpRealOptVal {n : ℕ}
    (C : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    shorBiqRealOptVal C = maxCutSdpRealOptVal (conjSymm (preprocK n) C) := by
  rw [shorBiqRealOptVal, maxCutSdpRealOptVal, image_shorBiqFeasible_eq]
/-- Exact equality of extended-real optimal values between the Shor BIQ SDP and Max-Cut SDP. -/
theorem shorBiqOptVal_eq_maxCutSdpOptVal {n : ℕ} (C : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    shorBiqOptVal C = maxCutSdpOptVal (conjSymm (preprocK n) C) := by
  rw [shorBiqOptVal, maxCutSdpOptVal,
    ← (bijOn_conjSymm_preprocK_transpose_maxCutSdp n).image_eq, Set.image_image]
  refine congrArg sInf (congrArg (· '' maxCutSdpFeasible n) ?_)
  ext Yhat; exact congrArg (fun r : ℝ ↦ (r : EReal)) (inner_conjSymm_preprocK_right C Yhat)

end ShorBiqMaxCut

/-! ### Warm-start dual variable recovery -/

section WarmStartDualRecovery

/-- KKT system of the reformulated ALM subproblem on `almSubFeasible A b B`. -/
def IsAlmSubKKT {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (gradL Y : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (α : ℝ) (μ : ↥B → ℝ) (β : ℝ) (S₁ : Matrix.SymmFrobenius (Unit ⊕ Fin n)) : Prop :=
  gradL - α • preprocH0 n - ∑ k : ↥B, μ k • preprocHk k.1 - β • preprocHLast A b = S₁ ∧
    inner ℝ S₁ Y = 0 ∧ S₁ ∈ ProperCone.psdCone (Unit ⊕ Fin n)
/-- Characterization of `IsAlmSubKKT`. -/
@[grind =] lemma isAlmSubKKT_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (gradL Y : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (α : ℝ) (μ : ↥B → ℝ) (β : ℝ) (S₁ : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    IsAlmSubKKT A b B gradL Y α μ β S₁ ↔
      gradL - α • preprocH0 n - ∑ k : ↥B, μ k • preprocHk k.1 - β • preprocHLast A b = S₁ ∧
        inner ℝ S₁ Y = 0 ∧ S₁ ∈ ProperCone.psdCone (Unit ⊕ Fin n) := .rfl
/-- KKT system of the preprocessed projection subproblem on `preprocProjFeasible A b B`. -/
def IsPreprocProjKKT {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (Ghat Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (Unit ⊕ ↥B)) (y₀ : ℝ)
    (S₂ : Matrix.SymmFrobenius (Unit ⊕ Fin n)) : Prop :=
  Yhat - Ghat - (preprocDiagMap B).adjoint y - y₀ • gramOuter (preprocN A b) = S₂ ∧
    inner ℝ S₂ Yhat = 0 ∧ S₂ ∈ ProperCone.psdCone (Unit ⊕ Fin n)
/-- Characterization of `IsPreprocProjKKT`. -/
@[grind =] lemma isPreprocProjKKT_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (Ghat Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (Unit ⊕ ↥B)) (y₀ : ℝ)
    (S₂ : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    IsPreprocProjKKT A b B Ghat Yhat y y₀ S₂ ↔
      Yhat - Ghat - (preprocDiagMap B).adjoint y - y₀ • gramOuter (preprocN A b) = S₂ ∧
        inner ℝ S₂ Yhat = 0 ∧ S₂ ∈ ProperCone.psdCone (Unit ⊕ Fin n) := .rfl

/-- Warm-start dual multiplier $y = t [\alpha - \frac{1}{4} \sum_{k \in B} \mu_k;\ \frac{1}{4}\mu]$.
-/
noncomputable def warmStartY {n : ℕ} {B : Finset (Fin n)} (t α : ℝ) (μ : ↥B → ℝ) :
    EuclideanSpace ℝ (Unit ⊕ ↥B) :=
  t • WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ α - (1 / 4 : ℝ) * ∑ k : ↥B, μ k)
    (fun k : ↥B ↦ (1 / 4 : ℝ) * μ k))
/-- Leading coordinate `.inl ()` of `warmStartY t α μ`. -/
@[simp, grind =] lemma warmStartY_apply_inl {n : ℕ} {B : Finset (Fin n)} (t α : ℝ) (μ : ↥B → ℝ) :
    (warmStartY t α μ).ofLp (.inl ()) = t * (α - (1 / 4 : ℝ) * ∑ k : ↥B, μ k) := rfl
/-- Binary-index coordinate `.inr k` of `warmStartY t α μ`. -/
@[simp, grind =] lemma warmStartY_apply_inr {n : ℕ} {B : Finset (Fin n)} (t α : ℝ) (μ : ↥B → ℝ)
    (k : ↥B) : (warmStartY t α μ).ofLp (.inr k) = t * ((1 / 4 : ℝ) * μ k) := rfl
/-- Warm-start scalar multiplier $y_0 = t \beta$ for $\langle N N^\top, \widehat{Y} \rangle = 0$. -/
def warmStartY0 (t β : ℝ) : ℝ := t * β
/-- Warm-start dual PSD matrix $S_2 = t K S_1 K^\top$. -/
noncomputable def warmStartS2 {n : ℕ} (t : ℝ) (S₁ : Matrix.SymmFrobenius (Unit ⊕ Fin n)) :
    Matrix.SymmFrobenius (Unit ⊕ Fin n) := t • conjSymm (preprocK n) S₁

/-- Exact adjoint identity mapping `warmStartY t α μ` to the congruent ALM linear combination
`t • conjSymm (preprocK n) (α • preprocH0 n + ∑ k : ↥B, μ k • preprocHk k.1)`. -/
theorem adjoint_preprocDiagMap_warmStartY {n : ℕ} {B : Finset (Fin n)}
    (t α : ℝ) (μ : ↥B → ℝ) :
    (preprocDiagMap B).adjoint (warmStartY t α μ) =
      t • conjSymm (preprocK n) (α • preprocH0 n + ∑ k : ↥B, μ k • preprocHk k.1) := by
  rw [adjoint_preprocDiagMap, map_add, map_smul, map_sum, conjSymm_preprocK_preprocH0]
  simp only [warmStartY_apply_inl, warmStartY_apply_inr, map_smul, conjSymm_preprocK_preprocHk,
    smul_sub, Finset.sum_sub_distrib, smul_add, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_smul, mul_sub, sub_smul]
  have hsum : (∑ x : ↥B, t * (μ x * (1 / 4 : ℝ))) • preprocH0 n =
      (t * ((1 / 4 : ℝ) * ∑ k : ↥B, μ k)) • preprocH0 n := by
    congr 1; rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hdiag : (∑ k : ↥B, (t * ((1 / 4 : ℝ) * μ k)) •
        Matrix.SymmFrobenius.symmSingle (Sum.inr k.1 : Unit ⊕ Fin n) (Sum.inr k.1)) =
      ∑ k : ↥B, (t * (μ k * (1 / 4 : ℝ))) •
        Matrix.SymmFrobenius.symmSingle (Sum.inr k.1 : Unit ⊕ Fin n) (Sum.inr k.1) :=
    Finset.sum_congr rfl fun k _ ↦ by congr 1; ring
  rw [hsum, hdiag]; abel

/-- Exact KKT equivalence for warm-start dual recovery: for `0 < t`,
`Yhat = conjSymm (preprocKInv n)ᵀ Y`, and `Ghat = Yhat - t • conjSymm (preprocK n) gradL`,
`(α, μ, β, S₁)` satisfies `IsAlmSubKKT` if and only if
`(warmStartY t α μ, warmStartY0 t β, warmStartS2 t S₁)` satisfies `IsPreprocProjKKT`. -/
theorem isPreprocProjKKT_warmStart_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Finset (Fin n)) (gradL Y : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (α : ℝ) (μ : ↥B → ℝ) (β : ℝ) (S₁ : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    {t : ℝ} (ht : 0 < t) :
    let Yhat := conjSymm (preprocKInv n)ᵀ Y
    let Ghat := Yhat - t • conjSymm (preprocK n) gradL
    IsPreprocProjKKT A b B Ghat Yhat (warmStartY t α μ) (warmStartY0 t β) (warmStartS2 t S₁) ↔
      IsAlmSubKKT A b B gradL Y α μ β S₁ := by
  intro Yhat Ghat; have htne : t ≠ 0 := ne_of_gt ht
  rw [isPreprocProjKKT_iff, isAlmSubKKT_iff]
  have hstat :
      (Yhat - Ghat - (preprocDiagMap B).adjoint (warmStartY t α μ) -
          warmStartY0 t β • gramOuter (preprocN A b) = warmStartS2 t S₁) ↔
        (gradL - α • preprocH0 n - ∑ k : ↥B, μ k • preprocHk k.1 - β • preprocHLast A b = S₁) := by
    have hlhs : Yhat - Ghat - (preprocDiagMap B).adjoint (warmStartY t α μ) -
          warmStartY0 t β • gramOuter (preprocN A b) = t • conjSymm (preprocK n)
          (gradL - α • preprocH0 n - ∑ k : ↥B, μ k • preprocHk k.1 - β • preprocHLast A b) := by
      rw [show Yhat - Ghat = t • conjSymm (preprocK n) gradL by dsimp only [Ghat]; abel,
        adjoint_preprocDiagMap_warmStartY, warmStartY0, ← conjSymm_preprocK_preprocHLast]
      simp only [map_sub, map_add, map_smul, smul_sub, smul_add, smul_smul]; abel
    rw [hlhs, warmStartS2]
    exact ⟨fun h ↦ conjSymm_preprocK_injective n (smul_right_injective _ htne h),
      fun h ↦ by rw [h]⟩
  have hcomp : inner ℝ (warmStartS2 t S₁) Yhat = 0 ↔ inner ℝ S₁ Y = 0 := by
    rw [warmStartS2, inner_smul_left, RCLike.conj_to_real, inner_conjSymm_left,
      conjSymm_preprocK_transpose_conjSymm_preprocKInv_transpose, mul_eq_zero]; simp [htne]
  have hpsd : warmStartS2 t S₁ ∈ ProperCone.psdCone (Unit ⊕ Fin n) ↔
      S₁ ∈ ProperCone.psdCone (Unit ⊕ Fin n) := by
    rw [warmStartS2]
    refine ⟨fun h ↦ conjSymm_preprocK_mem_psdCone_iff.mp ?_, fun h ↦
      (ProperCone.psdCone (Unit ⊕ Fin n)).smul_mem (conjSymm_mem_psdCone (preprocK n) h) ht.le⟩
    have hinv := (ProperCone.psdCone (Unit ⊕ Fin n)).smul_mem h (inv_nonneg.mpr ht.le)
    rwa [smul_smul, inv_mul_cancel₀ htne, one_smul] at hinv
  exact and_congr hstat (and_congr hcomp hpsd)

/-- Every solution `(y, y₀, S₂)` of `IsPreprocProjKKT` at `Yhat ∈ preprocProjFeasible A b B`
satisfies `IsPreprocProjDualKKT A b B Ghat Yhat y`. -/
theorem isPreprocProjDualKKT_of_isPreprocProjKKT {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (B : Finset (Fin n)) (Ghat Yhat : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (y : EuclideanSpace ℝ (Unit ⊕ ↥B)) (y₀ : ℝ) (S₂ : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (hYhat : Yhat ∈ preprocProjFeasible A b B)
    (hKKT : IsPreprocProjKKT A b B Ghat Yhat y y₀ S₂) :
    IsPreprocProjDualKKT A b B Ghat Yhat y := by
  rw [mem_preprocProjFeasible_iff_subspacePsdCone] at hYhat
  rcases hKKT with ⟨hstat, hcomp, hS₂⟩
  have hres : Yhat - (Ghat + (preprocDiagMap B).adjoint y) =
      S₂ + y₀ • gramOuter (preprocN A b) := by rw [← hstat]; abel
  rw [isPreprocProjDualKKT_iff]
  refine ⟨hYhat.1, hYhat.2, ProperCone.mem_innerDual.mpr fun X hX ↦ ?_, ?_⟩
  · rw [hres, inner_add_right, inner_smul_right, real_inner_comm (gramOuter (preprocN A b)) X,
      (mem_subspacePsdCone_iff.mp hX).2, mul_zero, add_zero]
    exact ProperCone.inner_nonneg_of_mem_psdCone hX.1 hS₂
  · rw [hres, inner_add_right, inner_smul_right, real_inner_comm S₂ Yhat, hcomp,
      real_inner_comm (gramOuter (preprocN A b)) Yhat, hYhat.1.2, mul_zero, add_zero]

/-- Optimality transfer for warm-start recovery: if `A.rank = m`, `0 < t`, `Y` is primal feasible
for the ALM subproblem, and `(α, μ, β, S₁)` satisfies `IsAlmSubKKT`, then `warmStartY t α μ` is a
stationary point of `preprocProjDualObj` and `Yhat = conjSymm (preprocKInv n)ᵀ Y` minimizes the
preprocessed projection problem. -/
theorem hasGradientAt_zero_preprocProjDualObj_of_warmStart {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : Fin m → ℝ) (B : Finset (Fin n))
    (gradL Y : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    (α : ℝ) (μ : ↥B → ℝ) (β : ℝ) (S₁ : Matrix.SymmFrobenius (Unit ⊕ Fin n))
    {t : ℝ} (hA : A.rank = m) (ht : 0 < t)
    (hY : Y ∈ rltEqualitiesSet A b B ∩
      (ProperCone.psdCone (Unit ⊕ Fin n) : Set (Matrix.SymmFrobenius (Unit ⊕ Fin n))))
    (hKKT : IsAlmSubKKT A b B gradL Y α μ β S₁) :
    let Yhat := conjSymm (preprocKInv n)ᵀ Y
    let Ghat := Yhat - t • conjSymm (preprocK n) gradL
    HasGradientAt (preprocProjDualObj A b B Ghat) 0 (warmStartY t α μ) ∧
      IsMinOn (fun Z ↦ ‖Z - Ghat‖ ^ 2 / 2) (preprocProjFeasible A b B) Yhat := by
  intro Yhat Ghat
  have hYhat_feas : Yhat ∈ preprocProjFeasible A b B := by
    rw [mem_preprocProjFeasible_iff_conjSymm_mem_almSubFeasible,
      conjSymm_preprocK_transpose_conjSymm_preprocKInv_transpose,
      almSubFeasible_eq_inter_rltEqualitiesSet]; exact hY
  have hdualKKT := isPreprocProjDualKKT_of_isPreprocProjKKT A b B Ghat Yhat (warmStartY t α μ)
    (warmStartY0 t β) (warmStartS2 t S₁) hYhat_feas
    ((isPreprocProjKKT_warmStart_iff A b B gradL Y α μ β S₁ ht).mpr hKKT)
  exact ⟨((isPreprocProjDualKKT_iff_stationarity b B Ghat Yhat _ hA).mp hdualKKT).2,
    (kkt_duality_preprocProj b B Ghat Yhat _ hA hdualKKT).1⟩

/-- Concrete non-degenerate joint non-vacuity witness on `m = 1, n = 2, B = {0}, t = 1`
inhabiting full row rank `A.rank = 1`, `b ≠ 0`, nontrivial dual slack `S₁ ≠ 0`, primal feasibility
of `Y` and `Yhat = conjSymm (preprocKInv 2)ᵀ Y`, `IsAlmSubKKT`, `IsPreprocProjKKT`, and dual
stationarity of `preprocProjDualObj`. -/
theorem exists_nondegenerate_preprocessing_warmStart_witness :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (B : Finset (Fin 2))
      (gradL Y : Matrix.SymmFrobenius (Unit ⊕ Fin 2))
      (α : ℝ) (μ : ↥B → ℝ) (β : ℝ) (S₁ : Matrix.SymmFrobenius (Unit ⊕ Fin 2)),
      A.rank = 1 ∧ b ≠ 0 ∧ S₁ ≠ 0 ∧
        Y ∈ rltEqualitiesSet A b B ∩
          (ProperCone.psdCone (Unit ⊕ Fin 2) : Set (Matrix.SymmFrobenius (Unit ⊕ Fin 2))) ∧
        conjSymm (preprocKInv 2)ᵀ Y ∈ preprocProjFeasible A b B ∧
        IsAlmSubKKT A b B gradL Y α μ β S₁ ∧
        IsPreprocProjKKT A b B
          (conjSymm (preprocKInv 2)ᵀ Y - (1 : ℝ) • conjSymm (preprocK 2) gradL)
          (conjSymm (preprocKInv 2)ᵀ Y)
          (warmStartY (1 : ℝ) α μ) (warmStartY0 (1 : ℝ) β) (warmStartS2 (1 : ℝ) S₁) ∧
        HasGradientAt
          (preprocProjDualObj A b B
            (conjSymm (preprocKInv 2)ᵀ Y - (1 : ℝ) • conjSymm (preprocK 2) gradL))
          0 (warmStartY (1 : ℝ) α μ) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ ![1, 1] j
  let b : Fin 1 → ℝ := ![1]; let B : Finset (Fin 2) := {0}
  let v : EuclideanSpace ℝ (Unit ⊕ Fin 2) :=
    WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) ![1, 0])
  let Y : Matrix.SymmFrobenius (Unit ⊕ Fin 2) := Matrix.SymmFrobenius.outerSelf v
  let S₁ : Matrix.SymmFrobenius (Unit ⊕ Fin 2) :=
    Matrix.SymmFrobenius.symmSingle (.inr 1) (.inr 1)
  let α : ℝ := 1; let μ : ↥B → ℝ := fun _ ↦ 2; let β : ℝ := 1
  let gradL : Matrix.SymmFrobenius (Unit ⊕ Fin 2) :=
    S₁ + α • preprocH0 2 + ∑ k : ↥B, μ k • preprocHk k.1 + β • preprocHLast A b
  have hrank : A.rank = 1 := by
    have hcard := Matrix.rank_eq_card_iff_vecMul_injective A
    rw [Fintype.card_fin, ← Matrix.coe_vecMulLinear, injective_iff_map_eq_zero] at hcard
    rw [hcard]; intro u hu; ext i; fin_cases i
    simpa [A, Matrix.vecMul, dotProduct] using congrFun hu 0
  have hY_mem : Y ∈ rltEqualitiesSet A b B ∩
      (ProperCone.psdCone (Unit ⊕ Fin 2) : Set (Matrix.SymmFrobenius (Unit ⊕ Fin 2))) := by
    refine ⟨⟨?_, ?_, ?_, by simp [Y, v, blockZ_def]⟩, ProperCone.outerSelf_mem_psdCone v⟩
    · ext i; fin_cases i; simp [A, b, Y, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · ext i j; fin_cases i; fin_cases j <;>
        simp [A, b, Y, v, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two, blockVec_def]
    · intro i hi; rw [Finset.mem_singleton] at hi; subst hi; simp [Y, v]
  have hYhat_mem : conjSymm (preprocKInv 2)ᵀ Y ∈ preprocProjFeasible A b B := by
    rw [mem_preprocProjFeasible_iff_conjSymm_mem_almSubFeasible,
      conjSymm_preprocK_transpose_conjSymm_preprocKInv_transpose,
      almSubFeasible_eq_inter_rltEqualitiesSet]; exact hY_mem
  have hAlmKKT : IsAlmSubKKT A b B gradL Y α μ β S₁ :=
    ⟨by dsimp only [gradL]; abel, by
      rw [Matrix.SymmFrobenius.inner_symmSingle_self_left]; simp [Y, v],
      ProperCone.symmSingle_self_mem_psdCone (Sum.inr 1 : Unit ⊕ Fin 2)⟩
  exact ⟨A, b, B, gradL, Y, α, μ, β, S₁, hrank, fun h ↦ one_ne_zero (congrFun h 0),
    Matrix.SymmFrobenius.symmSingle_ne_zero (Sum.inr 1 : Unit ⊕ Fin 2) (Sum.inr 1), hY_mem,
    hYhat_mem, hAlmKKT,
    (isPreprocProjKKT_warmStart_iff A b B gradL Y α μ β S₁ zero_lt_one).mpr hAlmKKT,
    (hasGradientAt_zero_preprocProjDualObj_of_warmStart b B gradL Y α μ β S₁
      hrank zero_lt_one hY_mem hAlmKKT).1⟩

end WarmStartDualRecovery

end Papers.arxiv_2507_13776
