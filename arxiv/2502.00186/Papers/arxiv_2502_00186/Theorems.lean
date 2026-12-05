module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vibhu Dalal, "Formalising Propositional
   Information via Implication Hypergraphs", arXiv:2502.00186, https://arxiv.org/abs/2502.00186.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2502_00186.Defs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
# Well-Definedness and Configuredness Theorems for Propositional Information

Linear-algebraic characterizations of propositional information systems, unique solvability and
closed-form matrix formulas, necessary two-step cycle bounds for configured hypergraphs, and
sufficient zero-diagonal matrix-power criteria for Vibhu Dalal, *Formalising Propositional
Information via Implication Hypergraphs* (`arXiv:2502.00186`), formalized in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2502_00186.isUnit_sub_one_iff_isUnit_one_sub` and
  `Papers.arxiv_2502_00186.isUnit_sub_one_iff_not_hasEigenvalue_one`: equivalence between
  invertibility of `A - 1`, invertibility of `1 - A`, and `1` not being an eigenvalue of
  `Matrix.toLin' A`.
- `Papers.arxiv_2502_00186.DirectedHypergraph.isPropInfoSolution_iff_one_sub_adjMatrix_mulVec`
  and `ImplicationHypergraph.isPropInfoSolution_iff_one_sub_adjMatrix_mulVec`: reformulation of
  the implicit propositional information equations as the linear system
  `(1 - A) I = ε A 1 + ν l` (together with tail-normalized duals).
- `Papers.arxiv_2502_00186.ImplicationHypergraph.isWellDefined_of_isUnit_adjMatrix_sub_one`,
  `Papers.arxiv_2502_00186.ImplicationHypergraph.propInfo_eq_of_isUnit_adjMatrix_sub_one`,
  `Papers.arxiv_2502_00186.ImplicationHypergraph.isWellDefined_of_not_hasEigenvalue_one`, and
  `Papers.arxiv_2502_00186.ImplicationHypergraph.propInfo_eq_of_not_hasEigenvalue_one`: unique
  solvability and the closed-form matrix formula `(1 - A)⁻¹ (ε A 1 + ν l)` (plus
  `DirectedHypergraph` and tail-normalized versions).
- `Papers.arxiv_2502_00186.ImplicationHypergraph.adjMatrix_twoCycle_bounds_of_isConfigured`:
  necessary two-step cycle inequality `0 ≤ ∑ j, A i j * A j i < 1` for every vertex `i` of a
  configured hypergraph when `0 < ε` (plus `DirectedHypergraph`, solution-level, and
  tail-normalized duals).
- `Papers.arxiv_2502_00186.matrix_pow_pos_iff_exists_walk`,
  `Papers.arxiv_2502_00186.matrix_pow_card_eq_zero_of_diag_pow_eq_zero`, and
  `Papers.arxiv_2502_00186.one_sub_inv_eq_sum_pow_of_diag_pow_eq_zero`: positive-walk
  characterization, nilpotency `A ^ |V| = 0`, and finite Neumann-series inverse for entrywise
  nonnegative matrices whose powers `A ^ k` (`1 ≤ k ≤ |V|`) have zero diagonal.
- `Papers.arxiv_2502_00186.ImplicationHypergraph.isConfigured_of_diag_adjMatrix_pow_eq_zero`:
  sufficient zero-diagonal matrix-power criterion for configuredness when `0 < ν` and `0 < ε`
  (plus `DirectedHypergraph` and tail-normalized duals).

## Source correspondence

- `\label{prop:well-defined}`: `isUnit_sub_one_iff_isUnit_one_sub`,
  `isUnit_sub_one_iff_not_hasEigenvalue_one`,
  `DirectedHypergraph.isPropInfoSolution_iff_one_sub_adjMatrix_mulVec`,
  `DirectedHypergraph.isWellDefined_of_isUnit_adjMatrix_sub_one`,
  `DirectedHypergraph.propInfo_eq_of_isUnit_adjMatrix_sub_one`,
  `ImplicationHypergraph.isPropInfoSolution_iff_one_sub_adjMatrix_mulVec`,
  `ImplicationHypergraph.isWellDefined_of_isUnit_adjMatrix_sub_one`,
  `ImplicationHypergraph.propInfo_eq_of_isUnit_adjMatrix_sub_one`,
  `ImplicationHypergraph.isWellDefined_of_not_hasEigenvalue_one`,
  `ImplicationHypergraph.propInfo_eq_of_not_hasEigenvalue_one`, and tail-normalized duals.
- `\label{thm:nec}`: `DirectedHypergraph.isPropInfoSolution_adjMatrix_twoCycle_bounds`,
  `DirectedHypergraph.adjMatrix_twoCycle_nonneg`,
  `DirectedHypergraph.adjMatrix_twoCycle_lt_one_of_isConfigured`,
  `DirectedHypergraph.adjMatrix_twoCycle_bounds_of_isConfigured`,
  `ImplicationHypergraph.adjMatrix_twoCycle_nonneg`,
  `ImplicationHypergraph.adjMatrix_twoCycle_lt_one_of_isConfigured`,
  `ImplicationHypergraph.adjMatrix_twoCycle_bounds_of_isConfigured`, and tail-normalized duals.
- `\label{thm:example2}`: `matrix_pow_nonneg`, `matrix_pow_pos_iff_exists_walk`,
  `matrix_pow_card_eq_zero_of_diag_pow_eq_zero`, `isUnit_one_sub_of_diag_pow_eq_zero`,
  `isUnit_sub_one_of_diag_pow_eq_zero`, `one_sub_inv_eq_sum_pow_of_diag_pow_eq_zero`,
  `DirectedHypergraph.isConfigured_of_diag_adjMatrix_pow_eq_zero`,
  `ImplicationHypergraph.isConfigured_of_diag_adjMatrix_pow_eq_zero`, and tail-normalized duals.

## Formalization Notes

In `arXiv:2502.00186`, two minor proof steps in Section 3 are strengthened directly in the
formalized arguments:
- In the proof of `\label{thm:nec}`, when a vertex `p_k` belongs to `L(H)`, the head-indexed
  definition `\label{def:prop_info}` makes the `k`-th row `A_{kj} = 0` vanish rather than the
  `k`-th column `A_{jk} = 0`; in either case every summand `A_{kj} A_{jk}` is `0`, so the bound
  `∑ j, A_{kj} A_{jk} < 1` holds unchanged.
- In the proof of `\label{thm:example2}`, ruling out eigenvalue `1` via `\mathrm{trace}(A^2) > 0`
  does not account for potential cancellation among squared complex eigenvalues of a general real
  matrix. Using entrywise nonnegativity of `A` together with `\mathrm{diag}(A^k) = 0` for
  `1 ≤ k ≤ |V|` proves the stronger nilpotency identity `A ^ |V| = 0`, from which both
  invertibility of `1 - A` and strict positivity follow via the finite Neumann series.
-/

public section

namespace Papers.arxiv_2502_00186

/-! ### Matrix invertibility and eigenvalue-1 equivalence -/

section MatrixInvertibility

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any square matrix `A`, `A - 1` is invertible if and only if `1 - A` is invertible. -/
theorem isUnit_sub_one_iff_isUnit_one_sub (A : Matrix V V ℝ) :
    IsUnit (A - 1) ↔ IsUnit (1 - A) :=
  ⟨fun h ↦ neg_sub A 1 ▸ h.neg, fun h ↦ neg_sub 1 A ▸ h.neg⟩

/-- For a real square matrix `A`, `A - 1` is invertible if and only if `1` is not an eigenvalue
of the associated linear endomorphism `Matrix.toLin' A`. -/
theorem isUnit_sub_one_iff_not_hasEigenvalue_one (A : Matrix V V ℝ) :
    IsUnit (A - 1) ↔ ¬ Module.End.HasEigenvalue (Matrix.toLin' A) 1 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨v, hv, hmul⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmul
    refine Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨?_, hv⟩)
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul]; exact hmul
  · intro hEig
    rcases hEig.exists_hasEigenvector with ⟨v, hv⟩
    rcases Module.End.hasEigenvector_iff.mp hv with ⟨hmem, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul] at hmem
    refine ⟨v, hv_ne, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]; exact hmem

private lemma mulVec_eq_iff_eq_inv_mulVec {M : Matrix V V ℝ} (hM : IsUnit M) (I b : V → ℝ) :
    M.mulVec I = b ↔ I = M⁻¹.mulVec b := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  constructor
  · intro h
    calc
      I = (1 : Matrix V V ℝ).mulVec I := (Matrix.one_mulVec I).symm
      _ = (M⁻¹ * M).mulVec I := by rw [Matrix.nonsing_inv_mul M hdet]
      _ = M⁻¹.mulVec (M.mulVec I) := by rw [Matrix.mulVec_mulVec]
      _ = M⁻¹.mulVec b := by rw [h]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]

end MatrixInvertibility

/-! ### Linear-system characterization, unique solvability, and closed-form formula -/

namespace DirectedHypergraph

section WellDefinedness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vector `I : V → ℝ` solves the head-normalized propositional information equations of `H` at
`(ν, ε)` if and only if `(1 - H.adjMatrix).mulVec I = ε • H.adjMatrix.mulVec (onesVec V) +
ν • H.leafVec`. -/
theorem isPropInfoSolution_iff_one_sub_adjMatrix_mulVec (H : DirectedHypergraph V) (ν ε : ℝ)
    (I : V → ℝ) :
    H.IsPropInfoSolution ν ε I ↔
      (1 - H.adjMatrix).mulVec I = ε • H.adjMatrix.mulVec (onesVec V) + ν • H.leafVec := by
  rw [H.isPropInfoSolution_iff, funext_iff]
  have hcoord : ∀ i : V,
      ((1 - H.adjMatrix).mulVec I i =
          (ε • H.adjMatrix.mulVec (onesVec V) + ν • H.leafVec) i) ↔
        (i ∉ H.leafSet → I i = ∑ j, H.adjMatrix i j * (I j + ε)) ∧
          (i ∈ H.leafSet → I i = ν) := by
    intro i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_apply_eq_sum, onesVec_apply, mul_one]
    by_cases hi : i ∈ H.leafSet
    · have hzero : ∀ j, H.adjMatrix i j = 0 :=
        H.mem_leafSet_iff_forall_adjMatrix_eq_zero.mp hi
      rw [H.leafVec_of_mem hi]
      simp [hi, hzero]
    · rw [H.leafVec_of_notMem hi]
      simp only [hi, not_false_eq_true, true_imp_iff, false_imp_iff, and_true,
        mul_zero, add_zero, sub_eq_iff_eq_add]
      have hrhs : ε * (∑ j, H.adjMatrix i j) + ∑ j, H.adjMatrix i j * I j =
          ∑ j, H.adjMatrix i j * (I j + ε) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hrhs]
  simp only [hcoord, forall_and]

/-- A vector `I : V → ℝ` solves the tail-normalized propositional information equations of `H` at
`(ν, ε)` if and only if `(1 - H.tailAdjMatrix).mulVec I =
ε • H.tailAdjMatrix.mulVec (onesVec V) + ν • H.sinkLeafVec`. -/
theorem isTailPropInfoSolution_iff_one_sub_tailAdjMatrix_mulVec (H : DirectedHypergraph V)
    (ν ε : ℝ) (I : V → ℝ) :
    H.IsTailPropInfoSolution ν ε I ↔
      (1 - H.tailAdjMatrix).mulVec I =
        ε • H.tailAdjMatrix.mulVec (onesVec V) + ν • H.sinkLeafVec := by
  rw [← H.isPropInfoSolution_reverse_iff, H.reverse.isPropInfoSolution_iff_one_sub_adjMatrix_mulVec,
    H.adjMatrix_reverse, H.leafVec_reverse]

/-- When `H.adjMatrix - 1` is invertible, `I` solves `H.IsPropInfoSolution ν ε I` if and only if
`I` equals `(1 - H.adjMatrix)⁻¹.mulVec (ε • H.adjMatrix.mulVec (onesVec V) + ν • H.leafVec)`. -/
theorem isPropInfoSolution_iff_eq_inv_mulVec {H : DirectedHypergraph V} (ν ε : ℝ) {I : V → ℝ}
    (hA : IsUnit (H.adjMatrix - 1)) :
    H.IsPropInfoSolution ν ε I ↔
      I = (1 - H.adjMatrix)⁻¹.mulVec (ε • H.adjMatrix.mulVec (onesVec V) + ν • H.leafVec) := by
  rw [H.isPropInfoSolution_iff_one_sub_adjMatrix_mulVec,
    mulVec_eq_iff_eq_inv_mulVec ((isUnit_sub_one_iff_isUnit_one_sub H.adjMatrix).mp hA)]

/-- If `H.adjMatrix - 1` is invertible, then propositional information on `H` is well-defined for
every pair of parameters `(ν, ε)`. -/
theorem isWellDefined_of_isUnit_adjMatrix_sub_one {H : DirectedHypergraph V} (ν ε : ℝ)
    (hA : IsUnit (H.adjMatrix - 1)) :
    H.IsWellDefined ν ε := by
  rw [H.isWellDefined_iff]
  refine ⟨(1 - H.adjMatrix)⁻¹.mulVec (ε • H.adjMatrix.mulVec (onesVec V) + ν • H.leafVec),
    (H.isPropInfoSolution_iff_eq_inv_mulVec ν ε hA).mpr rfl,
    fun I hI ↦ (H.isPropInfoSolution_iff_eq_inv_mulVec ν ε hA).mp hI⟩

/-- Closed-form matrix expression for `H.propInfo ν ε` when `H.adjMatrix - 1` is invertible. -/
theorem propInfo_eq_of_isUnit_adjMatrix_sub_one {H : DirectedHypergraph V} (ν ε : ℝ)
    (hA : IsUnit (H.adjMatrix - 1)) :
    H.propInfo ν ε =
      (1 - H.adjMatrix)⁻¹.mulVec (ε • H.adjMatrix.mulVec (onesVec V) + ν • H.leafVec) := by
  rw [(H.isWellDefined_of_isUnit_adjMatrix_sub_one ν ε hA).propInfo_eq_iff]
  exact (H.isPropInfoSolution_iff_eq_inv_mulVec ν ε hA).mpr rfl

/-- If `H.adjMatrix - 1` is invertible and `I` satisfies `H.IsPropInfoSolution ν ε I`, then
`H.propInfo ν ε = I`. -/
theorem propInfo_eq_of_isPropInfoSolution_of_isUnit_adjMatrix_sub_one {H : DirectedHypergraph V}
    {ν ε : ℝ} {I : V → ℝ} (hA : IsUnit (H.adjMatrix - 1)) (hI : H.IsPropInfoSolution ν ε I) :
    H.propInfo ν ε = I :=
  ((H.isWellDefined_of_isUnit_adjMatrix_sub_one ν ε hA).eq_propInfo hI).symm

/-- If `1` is not an eigenvalue of `Matrix.toLin' H.adjMatrix`, then propositional information on
`H` is well-defined at `(ν, ε)`. -/
theorem isWellDefined_of_not_hasEigenvalue_one {H : DirectedHypergraph V} (ν ε : ℝ)
    (hEig : ¬ Module.End.HasEigenvalue (Matrix.toLin' H.adjMatrix) 1) :
    H.IsWellDefined ν ε :=
  H.isWellDefined_of_isUnit_adjMatrix_sub_one ν ε
    ((isUnit_sub_one_iff_not_hasEigenvalue_one H.adjMatrix).mpr hEig)

/-- Closed-form matrix expression for `H.propInfo ν ε` when `1` is not an eigenvalue of
`Matrix.toLin' H.adjMatrix`. -/
theorem propInfo_eq_of_not_hasEigenvalue_one {H : DirectedHypergraph V} (ν ε : ℝ)
    (hEig : ¬ Module.End.HasEigenvalue (Matrix.toLin' H.adjMatrix) 1) :
    H.propInfo ν ε =
      (1 - H.adjMatrix)⁻¹.mulVec (ε • H.adjMatrix.mulVec (onesVec V) + ν • H.leafVec) :=
  H.propInfo_eq_of_isUnit_adjMatrix_sub_one ν ε
    ((isUnit_sub_one_iff_not_hasEigenvalue_one H.adjMatrix).mpr hEig)

/-- If `H.tailAdjMatrix - 1` is invertible, then tail-normalized propositional information on `H`
is well-defined at `(ν, ε)`. -/
theorem isTailWellDefined_of_isUnit_tailAdjMatrix_sub_one {H : DirectedHypergraph V} (ν ε : ℝ)
    (hA : IsUnit (H.tailAdjMatrix - 1)) :
    H.IsTailWellDefined ν ε := by
  rw [← H.isWellDefined_reverse_iff]
  refine H.reverse.isWellDefined_of_isUnit_adjMatrix_sub_one ν ε ?_
  rwa [H.adjMatrix_reverse]

/-- Closed-form matrix expression for `H.tailPropInfo ν ε` when `H.tailAdjMatrix - 1` is
invertible. -/
theorem tailPropInfo_eq_of_isUnit_tailAdjMatrix_sub_one {H : DirectedHypergraph V} (ν ε : ℝ)
    (hA : IsUnit (H.tailAdjMatrix - 1)) :
    H.tailPropInfo ν ε =
      (1 - H.tailAdjMatrix)⁻¹.mulVec
        (ε • H.tailAdjMatrix.mulVec (onesVec V) + ν • H.sinkLeafVec) := by
  have hRev : IsUnit (H.reverse.adjMatrix - 1) := by rwa [H.adjMatrix_reverse]
  rw [← H.propInfo_reverse, H.reverse.propInfo_eq_of_isUnit_adjMatrix_sub_one ν ε hRev,
    H.adjMatrix_reverse, H.leafVec_reverse]

end WellDefinedness

end DirectedHypergraph

namespace ImplicationHypergraph

section WellDefinedness

variable {Ω V : Type*} [Fintype V] [DecidableEq V]

/-- Linear-system characterization of head-normalized propositional information solutions on an
implication hypergraph `H`. -/
theorem isPropInfoSolution_iff_one_sub_adjMatrix_mulVec (H : ImplicationHypergraph Ω V) (ν ε : ℝ)
    (I : V → ℝ) :
    H.IsPropInfoSolution ν ε I ↔
      (1 - H.adjMatrix).mulVec I = ε • H.adjMatrix.mulVec (onesVec V) + ν • H.leafVec := by
  rw [← H.isPropInfoSolution_toDirectedHypergraph_iff,
    H.toDirectedHypergraph.isPropInfoSolution_iff_one_sub_adjMatrix_mulVec,
    H.adjMatrix_toDirectedHypergraph, H.leafVec_toDirectedHypergraph]

/-- Linear-system characterization of tail-normalized propositional information solutions on an
implication hypergraph `H`. -/
theorem isTailPropInfoSolution_iff_one_sub_tailAdjMatrix_mulVec (H : ImplicationHypergraph Ω V)
    (ν ε : ℝ) (I : V → ℝ) :
    H.IsTailPropInfoSolution ν ε I ↔
      (1 - H.tailAdjMatrix).mulVec I =
        ε • H.tailAdjMatrix.mulVec (onesVec V) + ν • H.sinkLeafVec := by
  rw [← H.isTailPropInfoSolution_toDirectedHypergraph_iff,
    H.toDirectedHypergraph.isTailPropInfoSolution_iff_one_sub_tailAdjMatrix_mulVec,
    H.tailAdjMatrix_toDirectedHypergraph, H.sinkLeafVec_toDirectedHypergraph]

/-- If `H.adjMatrix - 1` is invertible, then propositional information on the implication
hypergraph `H` is well-defined at `(ν, ε)`. -/
theorem isWellDefined_of_isUnit_adjMatrix_sub_one {H : ImplicationHypergraph Ω V} (ν ε : ℝ)
    (hA : IsUnit (H.adjMatrix - 1)) :
    H.IsWellDefined ν ε := by
  rw [← H.isWellDefined_toDirectedHypergraph_iff]
  refine H.toDirectedHypergraph.isWellDefined_of_isUnit_adjMatrix_sub_one ν ε ?_
  rwa [H.adjMatrix_toDirectedHypergraph]

/-- Closed-form matrix expression for `H.propInfo ν ε` on an implication hypergraph when
`H.adjMatrix - 1` is invertible. -/
theorem propInfo_eq_of_isUnit_adjMatrix_sub_one {H : ImplicationHypergraph Ω V} (ν ε : ℝ)
    (hA : IsUnit (H.adjMatrix - 1)) :
    H.propInfo ν ε =
      (1 - H.adjMatrix)⁻¹.mulVec (ε • H.adjMatrix.mulVec (onesVec V) + ν • H.leafVec) := by
  have hDir : IsUnit (H.toDirectedHypergraph.adjMatrix - 1) := by
    rwa [H.adjMatrix_toDirectedHypergraph]
  rw [← H.propInfo_toDirectedHypergraph,
    H.toDirectedHypergraph.propInfo_eq_of_isUnit_adjMatrix_sub_one ν ε hDir,
    H.adjMatrix_toDirectedHypergraph, H.leafVec_toDirectedHypergraph]

/-- If `H.adjMatrix - 1` is invertible and `I` satisfies `H.IsPropInfoSolution ν ε I`, then
`H.propInfo ν ε = I`. -/
theorem propInfo_eq_of_isPropInfoSolution_of_isUnit_adjMatrix_sub_one
    {H : ImplicationHypergraph Ω V} {ν ε : ℝ} {I : V → ℝ}
    (hA : IsUnit (H.adjMatrix - 1)) (hI : H.IsPropInfoSolution ν ε I) :
    H.propInfo ν ε = I :=
  ((H.isWellDefined_of_isUnit_adjMatrix_sub_one ν ε hA).eq_propInfo hI).symm

/-- If `1` is not an eigenvalue of `Matrix.toLin' H.adjMatrix`, then propositional information on
the implication hypergraph `H` is well-defined at `(ν, ε)`. -/
theorem isWellDefined_of_not_hasEigenvalue_one {H : ImplicationHypergraph Ω V} (ν ε : ℝ)
    (hEig : ¬ Module.End.HasEigenvalue (Matrix.toLin' H.adjMatrix) 1) :
    H.IsWellDefined ν ε :=
  H.isWellDefined_of_isUnit_adjMatrix_sub_one ν ε
    ((isUnit_sub_one_iff_not_hasEigenvalue_one H.adjMatrix).mpr hEig)

/-- Closed-form matrix expression for `H.propInfo ν ε` on an implication hypergraph when `1` is
not an eigenvalue of `Matrix.toLin' H.adjMatrix`. -/
theorem propInfo_eq_of_not_hasEigenvalue_one {H : ImplicationHypergraph Ω V} (ν ε : ℝ)
    (hEig : ¬ Module.End.HasEigenvalue (Matrix.toLin' H.adjMatrix) 1) :
    H.propInfo ν ε =
      (1 - H.adjMatrix)⁻¹.mulVec (ε • H.adjMatrix.mulVec (onesVec V) + ν • H.leafVec) :=
  H.propInfo_eq_of_isUnit_adjMatrix_sub_one ν ε
    ((isUnit_sub_one_iff_not_hasEigenvalue_one H.adjMatrix).mpr hEig)

/-- If `H.tailAdjMatrix - 1` is invertible, then tail-normalized propositional information on the
implication hypergraph `H` is well-defined at `(ν, ε)`. -/
theorem isTailWellDefined_of_isUnit_tailAdjMatrix_sub_one {H : ImplicationHypergraph Ω V}
    (ν ε : ℝ) (hA : IsUnit (H.tailAdjMatrix - 1)) :
    H.IsTailWellDefined ν ε := by
  rw [← H.isTailWellDefined_toDirectedHypergraph_iff]
  refine H.toDirectedHypergraph.isTailWellDefined_of_isUnit_tailAdjMatrix_sub_one ν ε ?_
  rwa [H.tailAdjMatrix_toDirectedHypergraph]

/-- Closed-form matrix expression for `H.tailPropInfo ν ε` on an implication hypergraph when
`H.tailAdjMatrix - 1` is invertible. -/
theorem tailPropInfo_eq_of_isUnit_tailAdjMatrix_sub_one {H : ImplicationHypergraph Ω V} (ν ε : ℝ)
    (hA : IsUnit (H.tailAdjMatrix - 1)) :
    H.tailPropInfo ν ε =
      (1 - H.tailAdjMatrix)⁻¹.mulVec
        (ε • H.tailAdjMatrix.mulVec (onesVec V) + ν • H.sinkLeafVec) := by
  have hDir : IsUnit (H.toDirectedHypergraph.tailAdjMatrix - 1) := by
    rwa [H.tailAdjMatrix_toDirectedHypergraph]
  rw [← H.tailPropInfo_toDirectedHypergraph,
    H.toDirectedHypergraph.tailPropInfo_eq_of_isUnit_tailAdjMatrix_sub_one ν ε hDir,
    H.tailAdjMatrix_toDirectedHypergraph, H.sinkLeafVec_toDirectedHypergraph]

end WellDefinedness

end ImplicationHypergraph

/-! ### Necessary two-step cycle bound for configured hypergraphs -/

namespace DirectedHypergraph

section NecessaryTwoCycleBound

variable {V : Type*} [Fintype V]

/-- For every vertex `i` of a finite directed hypergraph `H`, the two-step return weight
`∑ j, H.adjMatrix i j * H.adjMatrix j i` is nonnegative. -/
theorem adjMatrix_twoCycle_nonneg (H : DirectedHypergraph V) (i : V) :
    0 ≤ ∑ j, H.adjMatrix i j * H.adjMatrix j i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (H.adjMatrix_nonneg i j) (H.adjMatrix_nonneg j i)

/-- If `I` is a strictly positive solution of `H.IsPropInfoSolution ν ε I` with `0 < ε`, then
every vertex `i` satisfies `∑ j, H.adjMatrix i j * H.adjMatrix j i < 1`. -/
theorem isPropInfoSolution_adjMatrix_twoCycle_lt_one {H : DirectedHypergraph V} {ν ε : ℝ}
    {I : V → ℝ} (hSol : H.IsPropInfoSolution ν ε I) (hε : 0 < ε) (hPos : ∀ k : V, 0 < I k)
    (i : V) :
    (∑ j, H.adjMatrix i j * H.adjMatrix j i) < 1 := by
  by_cases hi : i ∈ H.leafSet
  · have hzero : ∀ j, H.adjMatrix i j = 0 :=
      H.mem_leafSet_iff_forall_adjMatrix_eq_zero.mp hi
    simp [hzero]
  · have hIi : I i = ∑ j, H.adjMatrix i j * (I j + ε) := hSol.eq_of_notMem_leafSet hi
    have hterm : ∀ j : V,
        H.adjMatrix i j * H.adjMatrix j i * I i + H.adjMatrix i j * ε ≤
          H.adjMatrix i j * (I j + ε) := by
      intro j
      have hAij : 0 ≤ H.adjMatrix i j := H.adjMatrix_nonneg i j
      by_cases hj : j ∈ H.leafSet
      · have hji : H.adjMatrix j i = 0 :=
          H.mem_leafSet_iff_forall_adjMatrix_eq_zero.mp hj i
        rw [hji, mul_zero, zero_mul, zero_add]
        exact mul_le_mul_of_nonneg_left (by linarith [hPos j]) hAij
      · have hIj : I j = ∑ l, H.adjMatrix j l * (I l + ε) := hSol.eq_of_notMem_leafSet hj
        have hle_sum : H.adjMatrix j i * (I i + ε) ≤ I j := by
          rw [hIj]
          exact Finset.single_le_sum (f := fun l ↦ H.adjMatrix j l * (I l + ε))
            (fun l _ ↦ mul_nonneg (H.adjMatrix_nonneg j l) (by linarith [hPos l]))
            (Finset.mem_univ i)
        have hAji : 0 ≤ H.adjMatrix j i := H.adjMatrix_nonneg j i
        have hle_Ij : H.adjMatrix j i * I i ≤ I j :=
          le_trans (mul_le_mul_of_nonneg_left (by linarith) hAji) hle_sum
        calc
          H.adjMatrix i j * H.adjMatrix j i * I i + H.adjMatrix i j * ε =
              H.adjMatrix i j * (H.adjMatrix j i * I i + ε) := by ring
          _ ≤ H.adjMatrix i j * (I j + ε) :=
              mul_le_mul_of_nonneg_left (by linarith) hAij
    have hsum_le :
        (∑ j, H.adjMatrix i j * H.adjMatrix j i) * I i + (∑ j, H.adjMatrix i j) * ε ≤ I i := by
      calc
        (∑ j, H.adjMatrix i j * H.adjMatrix j i) * I i + (∑ j, H.adjMatrix i j) * ε =
            ∑ j, (H.adjMatrix i j * H.adjMatrix j i * I i + H.adjMatrix i j * ε) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
        _ ≤ ∑ j, H.adjMatrix i j * (I j + ε) := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = I i := hIi.symm
    rcases H.notMem_leafSet_iff_exists_adjMatrix_pos.mp hi with ⟨j₀, hj₀⟩
    have hrow_pos : 0 < ∑ j, H.adjMatrix i j :=
      lt_of_lt_of_le hj₀
        (Finset.single_le_sum (fun j _ ↦ H.adjMatrix_nonneg i j) (Finset.mem_univ j₀))
    have hbuf_pos : 0 < (∑ j, H.adjMatrix i j) * ε := mul_pos hrow_pos hε
    have hlt_Ii : (∑ j, H.adjMatrix i j * H.adjMatrix j i) * I i < 1 * I i := by
      rw [one_mul]
      linarith
    exact lt_of_mul_lt_mul_right hlt_Ii (hPos i).le

/-- Solution-level two-step cycle bounds: any strictly positive solution of
`H.IsPropInfoSolution ν ε` with `0 < ε` forces `0 ≤ ∑ j, H.adjMatrix i j * H.adjMatrix j i < 1`
at every vertex `i`. -/
theorem isPropInfoSolution_adjMatrix_twoCycle_bounds {H : DirectedHypergraph V} {ν ε : ℝ}
    {I : V → ℝ} (hSol : H.IsPropInfoSolution ν ε I) (hε : 0 < ε) (hPos : ∀ k : V, 0 < I k)
    (i : V) :
    0 ≤ (∑ j, H.adjMatrix i j * H.adjMatrix j i) ∧
      (∑ j, H.adjMatrix i j * H.adjMatrix j i) < 1 :=
  ⟨H.adjMatrix_twoCycle_nonneg i, H.isPropInfoSolution_adjMatrix_twoCycle_lt_one hSol hε hPos i⟩

/-- If `H` is configured at `(ν, ε)` with `0 < ε`, then every vertex `i` satisfies the strict
two-step cycle upper bound `∑ j, H.adjMatrix i j * H.adjMatrix j i < 1`. -/
theorem adjMatrix_twoCycle_lt_one_of_isConfigured {H : DirectedHypergraph V} {ν ε : ℝ}
    (hε : 0 < ε) (hConf : H.IsConfigured ν ε) (i : V) :
    (∑ j, H.adjMatrix i j * H.adjMatrix j i) < 1 :=
  H.isPropInfoSolution_adjMatrix_twoCycle_lt_one hConf.isWellDefined.isPropInfoSolution hε
    hConf.propInfo_pos i

/-- Necessary condition for configuredness on a finite directed hypergraph: if `0 < ε` and `H` is
configured at `(ν, ε)`, then `0 ≤ ∑ j, H.adjMatrix i j * H.adjMatrix j i < 1` for every vertex
`i`. -/
theorem adjMatrix_twoCycle_bounds_of_isConfigured {H : DirectedHypergraph V} {ν ε : ℝ}
    (hε : 0 < ε) (hConf : H.IsConfigured ν ε) (i : V) :
    0 ≤ (∑ j, H.adjMatrix i j * H.adjMatrix j i) ∧
      (∑ j, H.adjMatrix i j * H.adjMatrix j i) < 1 :=
  ⟨H.adjMatrix_twoCycle_nonneg i, H.adjMatrix_twoCycle_lt_one_of_isConfigured hε hConf i⟩

/-- For every vertex `i` of a finite directed hypergraph `H`, the tail-normalized two-step return
weight `∑ j, H.tailAdjMatrix i j * H.tailAdjMatrix j i` is nonnegative. -/
theorem tailAdjMatrix_twoCycle_nonneg (H : DirectedHypergraph V) (i : V) :
    0 ≤ ∑ j, H.tailAdjMatrix i j * H.tailAdjMatrix j i := by
  rw [← H.adjMatrix_reverse]
  exact H.reverse.adjMatrix_twoCycle_nonneg i

/-- If `H` is tail-configured at `(ν, ε)` with `0 < ε`, then every vertex `i` satisfies
`∑ j, H.tailAdjMatrix i j * H.tailAdjMatrix j i < 1`. -/
theorem tailAdjMatrix_twoCycle_lt_one_of_isTailConfigured {H : DirectedHypergraph V} {ν ε : ℝ}
    (hε : 0 < ε) (hConf : H.IsTailConfigured ν ε) (i : V) :
    (∑ j, H.tailAdjMatrix i j * H.tailAdjMatrix j i) < 1 := by
  rw [← H.adjMatrix_reverse]
  exact H.reverse.adjMatrix_twoCycle_lt_one_of_isConfigured hε
    (H.isConfigured_reverse_iff.mpr hConf) i

/-- Necessary condition for tail-configuredness: if `0 < ε` and `H` is tail-configured at `(ν, ε)`,
then `0 ≤ ∑ j, H.tailAdjMatrix i j * H.tailAdjMatrix j i < 1` for every vertex `i`. -/
theorem tailAdjMatrix_twoCycle_bounds_of_isTailConfigured {H : DirectedHypergraph V} {ν ε : ℝ}
    (hε : 0 < ε) (hConf : H.IsTailConfigured ν ε) (i : V) :
    0 ≤ (∑ j, H.tailAdjMatrix i j * H.tailAdjMatrix j i) ∧
      (∑ j, H.tailAdjMatrix i j * H.tailAdjMatrix j i) < 1 :=
  ⟨H.tailAdjMatrix_twoCycle_nonneg i,
    H.tailAdjMatrix_twoCycle_lt_one_of_isTailConfigured hε hConf i⟩

end NecessaryTwoCycleBound

end DirectedHypergraph

namespace ImplicationHypergraph

section NecessaryTwoCycleBound

variable {Ω V : Type*} [Fintype V]

/-- For every vertex `i` of a finite implication hypergraph `H`, the two-step return weight
`∑ j, H.adjMatrix i j * H.adjMatrix j i` is nonnegative. -/
theorem adjMatrix_twoCycle_nonneg (H : ImplicationHypergraph Ω V) (i : V) :
    0 ≤ ∑ j, H.adjMatrix i j * H.adjMatrix j i := by
  rw [← H.adjMatrix_toDirectedHypergraph]
  exact H.toDirectedHypergraph.adjMatrix_twoCycle_nonneg i

/-- If an implication hypergraph `H` is configured at `(ν, ε)` with `0 < ε`, then every vertex `i`
satisfies `∑ j, H.adjMatrix i j * H.adjMatrix j i < 1`. -/
theorem adjMatrix_twoCycle_lt_one_of_isConfigured {H : ImplicationHypergraph Ω V} {ν ε : ℝ}
    (hε : 0 < ε) (hConf : H.IsConfigured ν ε) (i : V) :
    (∑ j, H.adjMatrix i j * H.adjMatrix j i) < 1 := by
  rw [← H.adjMatrix_toDirectedHypergraph]
  exact H.toDirectedHypergraph.adjMatrix_twoCycle_lt_one_of_isConfigured hε
    ((H.isConfigured_toDirectedHypergraph_iff ν ε).mpr hConf) i

/-- Necessary condition for configuredness of an implication hypergraph: if `0 < ε` and `H` is
configured at `(ν, ε)`, then `0 ≤ ∑ j, H.adjMatrix i j * H.adjMatrix j i < 1` for every vertex
`i`. -/
theorem adjMatrix_twoCycle_bounds_of_isConfigured {H : ImplicationHypergraph Ω V} {ν ε : ℝ}
    (hε : 0 < ε) (hConf : H.IsConfigured ν ε) (i : V) :
    0 ≤ (∑ j, H.adjMatrix i j * H.adjMatrix j i) ∧
      (∑ j, H.adjMatrix i j * H.adjMatrix j i) < 1 :=
  ⟨H.adjMatrix_twoCycle_nonneg i, H.adjMatrix_twoCycle_lt_one_of_isConfigured hε hConf i⟩

/-- For every vertex `i` of a finite implication hypergraph `H`, the tail-normalized two-step
return weight `∑ j, H.tailAdjMatrix i j * H.tailAdjMatrix j i` is nonnegative. -/
theorem tailAdjMatrix_twoCycle_nonneg (H : ImplicationHypergraph Ω V) (i : V) :
    0 ≤ ∑ j, H.tailAdjMatrix i j * H.tailAdjMatrix j i := by
  rw [← H.tailAdjMatrix_toDirectedHypergraph]
  exact H.toDirectedHypergraph.tailAdjMatrix_twoCycle_nonneg i

/-- If an implication hypergraph `H` is tail-configured at `(ν, ε)` with `0 < ε`, then every vertex
`i` satisfies `∑ j, H.tailAdjMatrix i j * H.tailAdjMatrix j i < 1`. -/
theorem tailAdjMatrix_twoCycle_lt_one_of_isTailConfigured {H : ImplicationHypergraph Ω V} {ν ε : ℝ}
    (hε : 0 < ε) (hConf : H.IsTailConfigured ν ε) (i : V) :
    (∑ j, H.tailAdjMatrix i j * H.tailAdjMatrix j i) < 1 := by
  rw [← H.tailAdjMatrix_toDirectedHypergraph]
  exact H.toDirectedHypergraph.tailAdjMatrix_twoCycle_lt_one_of_isTailConfigured hε
    ((H.isTailConfigured_toDirectedHypergraph_iff ν ε).mpr hConf) i

/-- Necessary condition for tail-configuredness of an implication hypergraph: if `0 < ε` and `H`
is tail-configured at `(ν, ε)`, then `0 ≤ ∑ j, H.tailAdjMatrix i j * H.tailAdjMatrix j i < 1` for
every vertex `i`. -/
theorem tailAdjMatrix_twoCycle_bounds_of_isTailConfigured {H : ImplicationHypergraph Ω V} {ν ε : ℝ}
    (hε : 0 < ε) (hConf : H.IsTailConfigured ν ε) (i : V) :
    0 ≤ (∑ j, H.tailAdjMatrix i j * H.tailAdjMatrix j i) ∧
      (∑ j, H.tailAdjMatrix i j * H.tailAdjMatrix j i) < 1 :=
  ⟨H.tailAdjMatrix_twoCycle_nonneg i,
    H.tailAdjMatrix_twoCycle_lt_one_of_isTailConfigured hε hConf i⟩

end NecessaryTwoCycleBound

end ImplicationHypergraph

/-! ### Nonnegative matrix powers, zero-diagonal nilpotency, and sufficient condition -/

section NonnegZeroDiagonalPowers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every power `A ^ k` of an entrywise nonnegative real matrix `A` is entrywise nonnegative. -/
theorem matrix_pow_nonneg {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : V) :
    0 ≤ (A ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (hA l j)

/-- Walk characterization of strictly positive entries in powers of a nonnegative matrix `A`:
`0 < (A ^ k) i j` holds if and only if there is a `k`-step vertex walk from `i` to `j` all of
whose transitions have strictly positive weight in `A`. -/
theorem matrix_pow_pos_iff_exists_walk {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (k : ℕ)
    (i j : V) :
    0 < (A ^ k) i j ↔
      ∃ f : Fin (k + 1) → V, f 0 = i ∧ f (Fin.last k) = j ∧
        ∀ r : Fin k, 0 < A (f r.castSucc) (f r.succ) := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    constructor
    · intro hpos
      split_ifs at hpos with hij
      · subst hij; exact ⟨fun _ ↦ i, rfl, rfl, fun r ↦ Fin.elim0 r⟩
      · exact (lt_irrefl 0 hpos).elim
    · rintro ⟨f, hf0, hflast, -⟩
      have hij : i = j := hf0.symm.trans ((congrArg f (Fin.ext rfl)).trans hflast)
      simp [hij]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hterm_nonneg : ∀ l : V, 0 ≤ (A ^ k) i l * A l j :=
      fun l ↦ mul_nonneg (matrix_pow_nonneg hA k i l) (hA l j)
    constructor
    · intro hsum
      have hex : ∃ l : V, 0 < (A ^ k) i l * A l j := by
        by_contra! hle
        exact hsum.ne' (Finset.sum_eq_zero fun l _ ↦ le_antisymm (hle l) (hterm_nonneg l))
      rcases hex with ⟨l, hmul_pos⟩
      have hpow_pos : 0 < (A ^ k) i l := by
        by_contra! hle
        rw [le_antisymm hle (matrix_pow_nonneg hA k i l), zero_mul] at hmul_pos
        exact lt_irrefl 0 hmul_pos
      have hAlj_pos : 0 < A l j := by
        by_contra! hle
        rw [le_antisymm hle (hA l j), mul_zero] at hmul_pos
        exact lt_irrefl 0 hmul_pos
      rcases (ih i l).mp hpow_pos with ⟨g, hg0, hglast, hgstep⟩
      let f : Fin (k + 2) → V := fun x ↦ if hx : x.val < k + 1 then g ⟨x.val, hx⟩ else j
      refine ⟨f, by simp [f, hg0], by simp [f], fun r ↦ ?_⟩
      have hf_cast : f r.castSucc = g r := by
        dsimp only [f]; split_ifs with hx
        · congr 1
        · exfalso; rw [Fin.val_castSucc] at hx; exact hx r.isLt
      by_cases hr : r.val < k
      · let r' : Fin k := ⟨r.val, hr⟩
        have hf_succ : f r.succ = g r'.succ := by
          dsimp only [f]; split_ifs with hx
          · congr 1
          · exfalso; rw [Fin.val_succ] at hx; omega
        have hg_cast : g r = g r'.castSucc := by congr 1
        rw [hf_cast, hg_cast, hf_succ]; exact hgstep r'
      · have hrlast : r = Fin.last k := Fin.ext (by simp; omega)
        have hf_succ : f r.succ = j := by
          dsimp only [f]; split_ifs with hx
          · exfalso; rw [Fin.val_succ] at hx; omega
          · rfl
        rw [hf_cast, hf_succ, hrlast, hglast]; exact hAlj_pos
    · rintro ⟨f, hf0, hflast, hfstep⟩
      let l : V := f (Fin.last k).castSucc
      let g : Fin (k + 1) → V := fun x ↦ f x.castSucc
      have hg_pos : 0 < (A ^ k) i l := by
        refine (ih i l).mpr ⟨g, by simpa [g] using hf0, rfl, fun r ↦ ?_⟩
        have hsucc : r.succ.castSucc = r.castSucc.succ := by
          ext; simp [Fin.val_castSucc, Fin.val_succ]
        simpa [g, hsucc] using hfstep r.castSucc
      have hAlj_pos : 0 < A l j := by
        have hlast : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
        have hstep := hfstep (Fin.last k)
        rwa [hlast, hflast] at hstep
      exact lt_of_lt_of_le (mul_pos hg_pos hAlj_pos)
        (Finset.single_le_sum (fun m _ ↦ hterm_nonneg m) (Finset.mem_univ l))

/-- If `A` is an entrywise nonnegative `V × V` real matrix and `Matrix.diag (A ^ k) = 0` for every
`k ∈ Finset.Icc 1 (Fintype.card V)`, then `A ^ Fintype.card V = 0`. -/
theorem matrix_pow_card_eq_zero_of_diag_pow_eq_zero {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hDiag : ∀ k ∈ Finset.Icc 1 (Fintype.card V), Matrix.diag (A ^ k) = 0) :
    A ^ Fintype.card V = 0 := by
  let n : ℕ := Fintype.card V
  ext i j; change (A ^ n) i j = 0
  refine le_antisymm ?_ (matrix_pow_nonneg hA n i j)
  by_contra! hpos
  rcases (matrix_pow_pos_iff_exists_walk hA n i j).mp hpos with ⟨f, -, -, hfstep⟩
  rcases Fintype.exists_ne_map_eq_of_card_lt f (by simp [n]) with ⟨x, y, hxy, hfxy⟩
  have hab_ex : ∃ a b : Fin (n + 1), a < b ∧ f a = f b := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨x, y, hlt, hfxy⟩
    · exact ⟨y, x, hgt, hfxy.symm⟩
  rcases hab_ex with ⟨a, b, hab, hfab⟩
  have hab_val : a.val < b.val := hab
  let m : ℕ := b.val - a.val
  have hm_mem : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let g : Fin (m + 1) → V := fun t ↦ f ⟨a.val + t.val, by omega⟩
  have hclosed_pos : 0 < (A ^ m) (f a) (f a) := by
    refine (matrix_pow_pos_iff_exists_walk hA m (f a) (f a)).mpr ⟨g, by simp [g], ?_, fun r ↦ ?_⟩
    · dsimp only [g]
      have hlast_eq : (⟨a.val + (Fin.last m).val, by omega⟩ : Fin (n + 1)) = b := by
        ext; simp [m]; omega
      rw [hlast_eq, hfab]
    · let r' : Fin n := ⟨a.val + r.val, by omega⟩
      have hcast : g r.castSucc = f r'.castSucc := by simp [g, r', Fin.castSucc]
      have hsucc : g r.succ = f r'.succ := congrArg f (by ext; simp [r', Fin.val_succ]; omega)
      rw [hcast, hsucc]; exact hfstep r'
  exact hclosed_pos.ne' (congrFun (hDiag m hm_mem) (f a))

private lemma one_sub_mul_geom_sum (A : Matrix V V ℝ) (m : ℕ) :
    (1 - A) * (∑ k ∈ Finset.range m, A ^ k) = 1 - A ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

private lemma geom_sum_mul_one_sub (A : Matrix V V ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range m, A ^ k) * (1 - A) = 1 - A ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

/-- If `A` is entrywise nonnegative and `Matrix.diag (A ^ k) = 0` for `1 ≤ k ≤ Fintype.card V`,
then `1 - A` is invertible. -/
theorem isUnit_one_sub_of_diag_pow_eq_zero {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hDiag : ∀ k ∈ Finset.Icc 1 (Fintype.card V), Matrix.diag (A ^ k) = 0) :
    IsUnit (1 - A) := by
  have hpow : A ^ Fintype.card V = 0 := matrix_pow_card_eq_zero_of_diag_pow_eq_zero hA hDiag
  refine isUnit_iff_exists.mpr ⟨∑ k ∈ Finset.range (Fintype.card V), A ^ k, ?_, ?_⟩
  · rw [one_sub_mul_geom_sum, hpow, sub_zero]
  · rw [geom_sum_mul_one_sub, hpow, sub_zero]

/-- If `A` is entrywise nonnegative and `Matrix.diag (A ^ k) = 0` for `1 ≤ k ≤ Fintype.card V`,
then `A - 1` is invertible. -/
theorem isUnit_sub_one_of_diag_pow_eq_zero {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hDiag : ∀ k ∈ Finset.Icc 1 (Fintype.card V), Matrix.diag (A ^ k) = 0) :
    IsUnit (A - 1) :=
  (isUnit_sub_one_iff_isUnit_one_sub A).mpr (isUnit_one_sub_of_diag_pow_eq_zero hA hDiag)

/-- Finite Neumann-series formula for `(1 - A)⁻¹` when `A` is entrywise nonnegative and
`Matrix.diag (A ^ k) = 0` for `1 ≤ k ≤ Fintype.card V`. -/
theorem one_sub_inv_eq_sum_pow_of_diag_pow_eq_zero {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hDiag : ∀ k ∈ Finset.Icc 1 (Fintype.card V), Matrix.diag (A ^ k) = 0) :
    (1 - A)⁻¹ = ∑ k ∈ Finset.range (Fintype.card V), A ^ k := by
  have hpow : A ^ Fintype.card V = 0 := matrix_pow_card_eq_zero_of_diag_pow_eq_zero hA hDiag
  refine Matrix.inv_eq_right_inv ?_
  rw [one_sub_mul_geom_sum, hpow, sub_zero]

end NonnegZeroDiagonalPowers

namespace DirectedHypergraph

section SufficientZeroDiagonalCondition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finite Neumann-series expansion of `H.propInfo ν ε` when `Matrix.diag (H.adjMatrix ^ k) = 0`
for all `1 ≤ k ≤ Fintype.card V`. -/
theorem propInfo_eq_sum_pow_of_diag_adjMatrix_pow_eq_zero {H : DirectedHypergraph V} (ν ε : ℝ)
    (hDiag : ∀ k ∈ Finset.Icc 1 (Fintype.card V), Matrix.diag (H.adjMatrix ^ k) = 0) :
    H.propInfo ν ε =
      (∑ k ∈ Finset.range (Fintype.card V), H.adjMatrix ^ k).mulVec
        (ε • H.adjMatrix.mulVec (onesVec V) + ν • H.leafVec) := by
  rw [H.propInfo_eq_of_isUnit_adjMatrix_sub_one ν ε
      (isUnit_sub_one_of_diag_pow_eq_zero H.adjMatrix_nonneg hDiag),
    one_sub_inv_eq_sum_pow_of_diag_pow_eq_zero H.adjMatrix_nonneg hDiag]

/-- Sufficient condition for configuredness on a finite directed hypergraph: if `0 < ν`, `0 < ε`,
and `Matrix.diag (H.adjMatrix ^ k) = 0` for all `k ∈ Finset.Icc 1 (Fintype.card V)`, then `H` is
configured at `(ν, ε)`. -/
theorem isConfigured_of_diag_adjMatrix_pow_eq_zero {H : DirectedHypergraph V} {ν ε : ℝ}
    (hν : 0 < ν) (hε : 0 < ε)
    (hDiag : ∀ k ∈ Finset.Icc 1 (Fintype.card V), Matrix.diag (H.adjMatrix ^ k) = 0) :
    H.IsConfigured ν ε := by
  rw [H.isConfigured_iff]
  refine ⟨H.isWellDefined_of_isUnit_adjMatrix_sub_one ν ε
    (isUnit_sub_one_of_diag_pow_eq_zero H.adjMatrix_nonneg hDiag), ?_⟩
  let b : V → ℝ := ε • H.adjMatrix.mulVec (onesVec V) + ν • H.leafVec
  have hb_pos : ∀ j : V, 0 < b j := by
    intro j
    simp only [b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply_eq_sum,
      onesVec_apply, mul_one]
    by_cases hj : j ∈ H.leafSet
    · have hsum_nonneg : 0 ≤ ε * ∑ l, H.adjMatrix j l :=
        mul_nonneg hε.le (Finset.sum_nonneg fun l _ ↦ H.adjMatrix_nonneg j l)
      rw [H.leafVec_of_mem hj, mul_one]
      linarith
    · rcases H.notMem_leafSet_iff_exists_adjMatrix_pos.mp hj with ⟨l₀, hl₀⟩
      have hsum_pos : 0 < ∑ l, H.adjMatrix j l :=
        lt_of_lt_of_le hl₀
          (Finset.single_le_sum (fun l _ ↦ H.adjMatrix_nonneg j l) (Finset.mem_univ l₀))
      rw [H.leafVec_of_notMem hj, mul_zero, add_zero]
      exact mul_pos hε hsum_pos
  intro i
  rw [H.propInfo_eq_sum_pow_of_diag_adjMatrix_pow_eq_zero ν ε hDiag]
  change 0 < ((∑ k ∈ Finset.range (Fintype.card V), H.adjMatrix ^ k).mulVec b) i
  have hsum_eval :
      ((∑ k ∈ Finset.range (Fintype.card V), H.adjMatrix ^ k).mulVec b) i =
        ∑ k ∈ Finset.range (Fintype.card V), ((H.adjMatrix ^ k).mulVec b) i := by
    simp only [Matrix.mulVec_apply_eq_sum, Matrix.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hsum_eval]
  have h0_mem : 0 ∈ Finset.range (Fintype.card V) :=
    Finset.mem_range.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  have hk_nonneg : ∀ k ∈ Finset.range (Fintype.card V),
      0 ≤ ((H.adjMatrix ^ k).mulVec b) i := by
    intro k _
    rw [Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (matrix_pow_nonneg H.adjMatrix_nonneg k i j) (hb_pos j).le
  have hle : ((H.adjMatrix ^ 0).mulVec b) i ≤
      ∑ k ∈ Finset.range (Fintype.card V), ((H.adjMatrix ^ k).mulVec b) i :=
    Finset.single_le_sum hk_nonneg h0_mem
  rw [pow_zero, Matrix.one_mulVec] at hle
  exact lt_of_lt_of_le (hb_pos i) hle

/-- Sufficient condition for tail-configuredness on a finite directed hypergraph: if `0 < ν`,
`0 < ε`, and `Matrix.diag (H.tailAdjMatrix ^ k) = 0` for all `k ∈ Finset.Icc 1 (Fintype.card V)`,
then `H` is tail-configured at `(ν, ε)`. -/
theorem isTailConfigured_of_diag_tailAdjMatrix_pow_eq_zero {H : DirectedHypergraph V} {ν ε : ℝ}
    (hν : 0 < ν) (hε : 0 < ε)
    (hDiag : ∀ k ∈ Finset.Icc 1 (Fintype.card V), Matrix.diag (H.tailAdjMatrix ^ k) = 0) :
    H.IsTailConfigured ν ε := by
  rw [← H.isConfigured_reverse_iff]
  refine H.reverse.isConfigured_of_diag_adjMatrix_pow_eq_zero hν hε ?_
  rwa [H.adjMatrix_reverse]

end SufficientZeroDiagonalCondition

end DirectedHypergraph

namespace ImplicationHypergraph

section SufficientZeroDiagonalCondition

variable {Ω V : Type*} [Fintype V] [DecidableEq V]

/-- Finite Neumann-series expansion of `H.propInfo ν ε` on an implication hypergraph when
`Matrix.diag (H.adjMatrix ^ k) = 0` for all `1 ≤ k ≤ Fintype.card V`. -/
theorem propInfo_eq_sum_pow_of_diag_adjMatrix_pow_eq_zero {H : ImplicationHypergraph Ω V}
    (ν ε : ℝ)
    (hDiag : ∀ k ∈ Finset.Icc 1 (Fintype.card V), Matrix.diag (H.adjMatrix ^ k) = 0) :
    H.propInfo ν ε =
      (∑ k ∈ Finset.range (Fintype.card V), H.adjMatrix ^ k).mulVec
        (ε • H.adjMatrix.mulVec (onesVec V) + ν • H.leafVec) := by
  rw [H.propInfo_eq_of_isUnit_adjMatrix_sub_one ν ε
      (isUnit_sub_one_of_diag_pow_eq_zero H.adjMatrix_nonneg hDiag),
    one_sub_inv_eq_sum_pow_of_diag_pow_eq_zero H.adjMatrix_nonneg hDiag]

/-- Sufficient condition for configuredness of a finite implication hypergraph: if `0 < ν`,
`0 < ε`, and `Matrix.diag (H.adjMatrix ^ k) = 0` for all `k ∈ Finset.Icc 1 (Fintype.card V)`,
then `H` is configured at `(ν, ε)`. -/
theorem isConfigured_of_diag_adjMatrix_pow_eq_zero {H : ImplicationHypergraph Ω V} {ν ε : ℝ}
    (hν : 0 < ν) (hε : 0 < ε)
    (hDiag : ∀ k ∈ Finset.Icc 1 (Fintype.card V), Matrix.diag (H.adjMatrix ^ k) = 0) :
    H.IsConfigured ν ε := by
  rw [← H.isConfigured_toDirectedHypergraph_iff]
  refine H.toDirectedHypergraph.isConfigured_of_diag_adjMatrix_pow_eq_zero hν hε ?_
  rwa [H.adjMatrix_toDirectedHypergraph]

/-- Sufficient condition for tail-configuredness of a finite implication hypergraph: if `0 < ν`,
`0 < ε`, and `Matrix.diag (H.tailAdjMatrix ^ k) = 0` for all `k ∈ Finset.Icc 1 (Fintype.card V)`,
then `H` is tail-configured at `(ν, ε)`. -/
theorem isTailConfigured_of_diag_tailAdjMatrix_pow_eq_zero {H : ImplicationHypergraph Ω V}
    {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hDiag : ∀ k ∈ Finset.Icc 1 (Fintype.card V), Matrix.diag (H.tailAdjMatrix ^ k) = 0) :
    H.IsTailConfigured ν ε := by
  rw [← H.isTailConfigured_toDirectedHypergraph_iff]
  refine H.toDirectedHypergraph.isTailConfigured_of_diag_tailAdjMatrix_pow_eq_zero hν hε ?_
  rwa [H.tailAdjMatrix_toDirectedHypergraph]

end SufficientZeroDiagonalCondition

end ImplicationHypergraph

end Papers.arxiv_2502_00186
