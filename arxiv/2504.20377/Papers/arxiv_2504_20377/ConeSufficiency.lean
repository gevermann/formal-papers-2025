module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Punit Kumar Yadav, K. Palpandi, "On Column
   sufficiency and Extended Horizontal Linear Complementarity Problem", arXiv:2504.20377,
   https://arxiv.org/abs/2504.20377. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.ColumnRepresentative

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Column Sufficiency and Cone Column Sufficiency for Matrix Tuples

This module formalizes the column sufficient-`W` (`cS-W`) property and the cone column
sufficient-`W` (`cone cS-W`) property for `(k + 1)`-tuples of real square matrices from
Punit Kumar Yadav and K. Palpandi, *On Column sufficiency and Extended Horizontal Linear
Complementarity Problem* (`arXiv:2504.20377v1`, https://arxiv.org/abs/2504.20377):

1. **Column sufficient-`W` property**: `HasColumnSufficientW`, its unfolding API
   (`hasColumnSufficientW_def`, `hasColumnSufficientW_iff`), base cases
   (`hasColumnSufficientW_zero`, `hasColumnSufficientW_of_isEmpty`), and invariance under
   simultaneous coordinate reindexing (`HasColumnSufficientW.submatrix_equiv`,
   `hasColumnSufficientW_submatrix_equiv`).
2. **Cone column sufficient-`W` property**: `HasConeColumnSufficientW`, its unfolding API
   (`hasConeColumnSufficientW_def`, `hasConeColumnSufficientW_iff`), reindexing invariance
   (`HasConeColumnSufficientW.submatrix_equiv`, `hasConeColumnSufficientW_submatrix_equiv`), and
   the unconditional forward implication `HasColumnSufficientW.hasConeColumnSufficientW`.
3. **Z-matrix equivalence**: when `C 0` is invertible and `(C 0)⁻¹ * C i.succ` is a Z-matrix for
   every `i : Fin k`, `HasColumnSufficientW C` and `HasConeColumnSufficientW C` are equivalent
   (`hasColumnSufficientW_iff_hasConeColumnSufficientW_of_isZMatrix`).
4. **Planar skew-symmetric rotation example and alternative index reading**: the `2 × 2` tuple
   `example44Tuple` (`![1, example44Rot, 1]`) satisfies `HasColumnSufficientW`
   (`hasColumnSufficientW_example44Tuple`), whereas the literal alternative reading
   `example44AltTuple` (`![1, 1, example44Rot]`) fails `HasColumnSufficientW`
   (`not_hasColumnSufficientW_example44AltTuple`).
5. **Non-degenerate Z-matrix witness and hypothesis sharpness**: an explicit non-diagonal `2 × 2`
   triple `zMatrixConeWitness` whose `C 0` is invertible and non-diagonal and whose normalized
   blocks `(C 0)⁻¹ * C 1` and `(C 0)⁻¹ * C 2` are distinct non-diagonal Z-matrices, verified on
   the nonnegative cone and upgraded to `HasColumnSufficientW`
   (`hasColumnSufficientW_zMatrixConeWitness`), paired with a non-Z-matrix `2 × 2` sharpness
   counterexample `nonZMatrixConeWitness` satisfying `IsUnit (nonZMatrixConeWitness 0)` and
   `HasConeColumnSufficientW` while refuting `HasColumnSufficientW`
   (`not_hasColumnSufficientW_nonZMatrixConeWitness`).

## Main declarations

* `HasColumnSufficientW`, `hasColumnSufficientW_def`, `hasColumnSufficientW_iff`,
  `HasColumnSufficientW.submatrix_equiv`, `hasColumnSufficientW_submatrix_equiv`.
* `HasConeColumnSufficientW`, `hasConeColumnSufficientW_def`, `hasConeColumnSufficientW_iff`,
  `HasConeColumnSufficientW.submatrix_equiv`, `hasConeColumnSufficientW_submatrix_equiv`,
  `HasColumnSufficientW.hasConeColumnSufficientW`.
* `HasConeColumnSufficientW.hasColumnSufficientW_of_isZMatrix`,
  `hasColumnSufficientW_iff_hasConeColumnSufficientW_of_isZMatrix`.
* `example44Rot`, `example44Tuple`, `hasColumnSufficientW_example44Tuple`,
  `hasConeColumnSufficientW_example44Tuple`, `example44AltTuple`,
  `not_hasColumnSufficientW_example44AltTuple`.
* `zMatrixWitnessC0`, `zMatrixWitnessZ1`, `zMatrixWitnessZ2`, `zMatrixConeWitness`,
  `isUnit_zMatrixConeWitness_zero`, `isZMatrix_inv_zero_mul_zMatrixConeWitness`,
  `hasConeColumnSufficientW_zMatrixConeWitness`, `hasColumnSufficientW_zMatrixConeWitness`.
* `nonZMatrixConeBlock`, `nonZMatrixConeWitness`, `hasConeColumnSufficientW_nonZMatrixConeWitness`,
  `not_hasColumnSufficientW_nonZMatrixConeWitness`,
  `exists_hasConeColumnSufficientW_and_not_hasColumnSufficientW_fin_two`.

## Source correspondence

Source file: `main.tex` (`arXiv:2504.20377v1`).

* Section 3, Definition `\label{csww}`: `HasColumnSufficientW`, `hasColumnSufficientW_def`,
  `hasColumnSufficientW_iff`, `hasColumnSufficientW_submatrix_equiv`.
* Section 4, Example (`\label{3.2.6}`, lines 443--469): `example44Rot`, `example44Tuple`,
  `hasColumnSufficientW_example44Tuple`, `example44AltTuple`,
  `not_hasColumnSufficientW_example44AltTuple`.
* Section 4, Definition `\label{ccSW}`: `HasConeColumnSufficientW`,
  `hasConeColumnSufficientW_def`, `hasConeColumnSufficientW_iff`,
  `HasColumnSufficientW.hasConeColumnSufficientW`.
* Section 4, Theorem `\label{cssm}`:
  `HasConeColumnSufficientW.hasColumnSufficientW_of_isZMatrix`,
  `hasColumnSufficientW_iff_hasConeColumnSufficientW_of_isZMatrix`,
  `hasColumnSufficientW_zMatrixConeWitness`,
  `exists_hasConeColumnSufficientW_and_not_hasColumnSufficientW_fin_two`.

## Formalization Notes

* Section 4, Example on lines 444--448 of `arXiv:2504.20377v1`: the displayed matrix assignment
  prints `C_0 = C_2 = I` followed by `C_2 = [[0, 1], [-1, 0]]`, omitting `C_1`. Equation (10) on
  line 453 (`x_1 = y_2 + z_1`, `x_2 = -y_1 + z_2`) and the proof on lines 456--468 use the tuple
  `(I, [[0, 1], [-1, 0]], I)`, formalized as `example44Tuple` and verified in
  `hasColumnSufficientW_example44Tuple`. Under the alternative assignment
  `(I, I, [[0, 1], [-1, 0]])`, formalized as `example44AltTuple`, the `cS-W` property does not
  hold (`not_hasColumnSufficientW_example44AltTuple`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2504_20377

open Complementarity

/-! ### Column Sufficient-`W` (`cS-W`) Property -/

section ColumnSufficientW

variable {k : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A `(k + 1)`-tuple `C : Fin (k + 1) → Matrix ι ι ℝ` of real square matrices has the
**column sufficient-`W` (`cS-W`) property** if for every `(k + 1)`-tuple of vectors
`x : Fin (k + 1) → ι → ℝ` satisfying `0 ≤ x i.succ * x j.succ` for all `i < j` in `Fin k`,
`C 0 *ᵥ x 0 = ∑ i : Fin k, C i.succ *ᵥ x i.succ`, and `x 0 * x i.succ ≤ 0` for all `i : Fin k`,
every adjacent Hadamard product vanishes: `x i.castSucc * x i.succ = 0` for all `i : Fin k`. -/
def HasColumnSufficientW (C : Fin (k + 1) → Matrix ι ι ℝ) : Prop :=
  ∀ x : Fin (k + 1) → ι → ℝ,
    (∀ i j : Fin k, i < j → 0 ≤ x i.succ * x j.succ) →
    C 0 *ᵥ x 0 = (∑ i : Fin k, C i.succ *ᵥ x i.succ) →
    (∀ i : Fin k, x 0 * x i.succ ≤ 0) →
    ∀ i : Fin k, x i.castSucc * x i.succ = 0

/-- Definitional unfolding of `HasColumnSufficientW`. -/
theorem hasColumnSufficientW_def (C : Fin (k + 1) → Matrix ι ι ℝ) :
    HasColumnSufficientW C ↔
      ∀ x : Fin (k + 1) → ι → ℝ,
        (∀ i j : Fin k, i < j → 0 ≤ x i.succ * x j.succ) →
        C 0 *ᵥ x 0 = (∑ i : Fin k, C i.succ *ᵥ x i.succ) →
        (∀ i : Fin k, x 0 * x i.succ ≤ 0) →
        ∀ i : Fin k, x i.castSucc * x i.succ = 0 :=
  Iff.rfl

/-- Logical equivalence characterizing `HasColumnSufficientW`. -/
@[simp, grind =]
theorem hasColumnSufficientW_iff {C : Fin (k + 1) → Matrix ι ι ℝ} :
    HasColumnSufficientW C ↔
      ∀ x : Fin (k + 1) → ι → ℝ,
        (∀ i j : Fin k, i < j → 0 ≤ x i.succ * x j.succ) →
        C 0 *ᵥ x 0 = (∑ i : Fin k, C i.succ *ᵥ x i.succ) →
        (∀ i : Fin k, x 0 * x i.succ ≤ 0) →
        ∀ i : Fin k, x i.castSucc * x i.succ = 0 :=
  Iff.rfl

/-- Every singleton tuple `C : Fin 1 → Matrix ι ι ℝ` vacuously satisfies
`HasColumnSufficientW`. -/
theorem hasColumnSufficientW_zero (C : Fin 1 → Matrix ι ι ℝ) : HasColumnSufficientW C :=
  fun _ _ _ _ i ↦ Fin.elim0 i

/-- Over an empty index type, every matrix tuple satisfies `HasColumnSufficientW`. -/
theorem hasColumnSufficientW_of_isEmpty [IsEmpty ι] (C : Fin (k + 1) → Matrix ι ι ℝ) :
    HasColumnSufficientW C :=
  fun _ _ _ _ _ ↦ funext fun r ↦ isEmptyElim r

private lemma submatrix_equiv_mulVec_apply (M : Matrix ι ι ℝ) (e : κ ≃ ι) (v : κ → ℝ) (a : κ) :
    ((M.submatrix e e) *ᵥ v) a = (M *ᵥ (v ∘ e.symm)) (e a) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  simpa [e.symm_apply_apply] using e.sum_comp (fun s ↦ M (e a) s * v (e.symm s))

/-- Simultaneous principal reindexing along an equivalence `e : κ ≃ ι` preserves
`HasColumnSufficientW`. -/
theorem HasColumnSufficientW.submatrix_equiv {C : Fin (k + 1) → Matrix ι ι ℝ}
    (hC : HasColumnSufficientW C) (e : κ ≃ ι) :
    HasColumnSufficientW (fun m ↦ (C m).submatrix e e) := by
  intro x hpair hlin h0 m
  set y : Fin (k + 1) → ι → ℝ := fun l ↦ x l ∘ e.symm
  have hy_pair : ∀ i j : Fin k, i < j → 0 ≤ y i.succ * y j.succ :=
    fun i j hij s ↦ hpair i j hij (e.symm s)
  have hy_lin : C 0 *ᵥ y 0 = ∑ i : Fin k, C i.succ *ᵥ y i.succ := by
    ext s
    have hcongr := congr_fun hlin (e.symm s)
    simp only [Finset.sum_apply, submatrix_equiv_mulVec_apply, e.apply_symm_apply] at hcongr
    simpa [Finset.sum_apply, y] using hcongr
  have hy0 : ∀ i : Fin k, y 0 * y i.succ ≤ 0 := fun i s ↦ h0 i (e.symm s)
  have hy_zero := hC y hy_pair hy_lin hy0 m
  ext a
  simpa [y, Pi.mul_apply, e.symm_apply_apply] using congr_fun hy_zero (e a)

/-- Simultaneous principal reindexing along `e : κ ≃ ι` preserves and reflects
`HasColumnSufficientW`. -/
theorem hasColumnSufficientW_submatrix_equiv {C : Fin (k + 1) → Matrix ι ι ℝ} (e : κ ≃ ι) :
    HasColumnSufficientW (fun m ↦ (C m).submatrix e e) ↔ HasColumnSufficientW C :=
  ⟨fun h ↦ by
      convert h.submatrix_equiv e.symm with m
      ext r s
      simp,
    fun h ↦ h.submatrix_equiv e⟩

end ColumnSufficientW

/-! ### Cone Column Sufficient-`W` (`cone cS-W`) Property -/

section ConeColumnSufficientW

variable {k : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A `(k + 1)`-tuple `C : Fin (k + 1) → Matrix ι ι ℝ` of real square matrices has the
**cone column sufficient-`W` (`cone cS-W`) property** if for every `(k + 1)`-tuple of vectors
`x : Fin (k + 1) → ι → ℝ` satisfying `C 0 *ᵥ x 0 = ∑ i : Fin k, C i.succ *ᵥ x i.succ`,
`0 ≤ x i.succ` for all `i : Fin k`, and `x 0 * x i.succ ≤ 0` for all `i : Fin k`, every adjacent
Hadamard product vanishes: `x i.castSucc * x i.succ = 0` for all `i : Fin k`. -/
def HasConeColumnSufficientW (C : Fin (k + 1) → Matrix ι ι ℝ) : Prop :=
  ∀ x : Fin (k + 1) → ι → ℝ,
    C 0 *ᵥ x 0 = (∑ i : Fin k, C i.succ *ᵥ x i.succ) →
    (∀ i : Fin k, 0 ≤ x i.succ) →
    (∀ i : Fin k, x 0 * x i.succ ≤ 0) →
    ∀ i : Fin k, x i.castSucc * x i.succ = 0

/-- Definitional unfolding of `HasConeColumnSufficientW`. -/
theorem hasConeColumnSufficientW_def (C : Fin (k + 1) → Matrix ι ι ℝ) :
    HasConeColumnSufficientW C ↔
      ∀ x : Fin (k + 1) → ι → ℝ,
        C 0 *ᵥ x 0 = (∑ i : Fin k, C i.succ *ᵥ x i.succ) →
        (∀ i : Fin k, 0 ≤ x i.succ) →
        (∀ i : Fin k, x 0 * x i.succ ≤ 0) →
        ∀ i : Fin k, x i.castSucc * x i.succ = 0 :=
  Iff.rfl

/-- Logical equivalence characterizing `HasConeColumnSufficientW`. -/
@[simp, grind =]
theorem hasConeColumnSufficientW_iff {C : Fin (k + 1) → Matrix ι ι ℝ} :
    HasConeColumnSufficientW C ↔
      ∀ x : Fin (k + 1) → ι → ℝ,
        C 0 *ᵥ x 0 = (∑ i : Fin k, C i.succ *ᵥ x i.succ) →
        (∀ i : Fin k, 0 ≤ x i.succ) →
        (∀ i : Fin k, x 0 * x i.succ ≤ 0) →
        ∀ i : Fin k, x i.castSucc * x i.succ = 0 :=
  Iff.rfl

/-- Every singleton tuple `C : Fin 1 → Matrix ι ι ℝ` vacuously satisfies
`HasConeColumnSufficientW`. -/
theorem hasConeColumnSufficientW_zero (C : Fin 1 → Matrix ι ι ℝ) : HasConeColumnSufficientW C :=
  fun _ _ _ _ i ↦ Fin.elim0 i

/-- Over an empty index type, every matrix tuple satisfies `HasConeColumnSufficientW`. -/
theorem hasConeColumnSufficientW_of_isEmpty [IsEmpty ι] (C : Fin (k + 1) → Matrix ι ι ℝ) :
    HasConeColumnSufficientW C :=
  fun _ _ _ _ _ ↦ funext fun r ↦ isEmptyElim r

/-- Simultaneous principal reindexing along an equivalence `e : κ ≃ ι` preserves
`HasConeColumnSufficientW`. -/
theorem HasConeColumnSufficientW.submatrix_equiv {C : Fin (k + 1) → Matrix ι ι ℝ}
    (hC : HasConeColumnSufficientW C) (e : κ ≃ ι) :
    HasConeColumnSufficientW (fun m ↦ (C m).submatrix e e) := by
  intro x hlin hnonneg h0 m
  set y : Fin (k + 1) → ι → ℝ := fun l ↦ x l ∘ e.symm
  have hy_lin : C 0 *ᵥ y 0 = ∑ i : Fin k, C i.succ *ᵥ y i.succ := by
    ext s
    have hcongr := congr_fun hlin (e.symm s)
    simp only [Finset.sum_apply, submatrix_equiv_mulVec_apply, e.apply_symm_apply] at hcongr
    simpa [Finset.sum_apply, y] using hcongr
  have hy_nonneg : ∀ i : Fin k, 0 ≤ y i.succ := fun i s ↦ hnonneg i (e.symm s)
  have hy0 : ∀ i : Fin k, y 0 * y i.succ ≤ 0 := fun i s ↦ h0 i (e.symm s)
  have hy_zero := hC y hy_lin hy_nonneg hy0 m
  ext a
  simpa [y, Pi.mul_apply, e.symm_apply_apply] using congr_fun hy_zero (e a)

/-- Simultaneous principal reindexing along `e : κ ≃ ι` preserves and reflects
`HasConeColumnSufficientW`. -/
theorem hasConeColumnSufficientW_submatrix_equiv {C : Fin (k + 1) → Matrix ι ι ℝ} (e : κ ≃ ι) :
    HasConeColumnSufficientW (fun m ↦ (C m).submatrix e e) ↔ HasConeColumnSufficientW C :=
  ⟨fun h ↦ by
      convert h.submatrix_equiv e.symm with m
      ext r s
      simp,
    fun h ↦ h.submatrix_equiv e⟩

/-- Every matrix tuple with the column sufficient-`W` property also satisfies the cone column
sufficient-`W` property, since entrywise nonnegativity `0 ≤ x i.succ` implies pairwise Hadamard
nonnegativity `0 ≤ x i.succ * x j.succ`. -/
theorem HasColumnSufficientW.hasConeColumnSufficientW {C : Fin (k + 1) → Matrix ι ι ℝ}
    (hC : HasColumnSufficientW C) : HasConeColumnSufficientW C :=
  fun x hlin hnonneg h0 ↦
    hC x (fun i j _ r ↦ mul_nonneg (hnonneg i r) (hnonneg j r)) hlin h0

end ConeColumnSufficientW

/-! ### Equivalence with Cone Column Sufficiency under Z-Matrix Normalization -/

section ZMatrixEquivalence

private lemma mulVec_finset_sum {m : ℕ} {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (v : Fin m → ι → ℝ) :
    M *ᵥ (∑ i : Fin m, v i) = ∑ i : Fin m, M *ᵥ v i := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma inv_mul_sum_mulVec_of_eq {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Fin (k + 1) → Matrix ι ι ℝ} (hC0 : IsUnit (C 0))
    {x : Fin (k + 1) → ι → ℝ} (hlin : C 0 *ᵥ x 0 = ∑ i : Fin k, C i.succ *ᵥ x i.succ) :
    x 0 = ∑ i : Fin k, ((C 0)⁻¹ * C i.succ) *ᵥ x i.succ := by
  have hdet : IsUnit (C 0).det := (Matrix.isUnit_iff_isUnit_det (C 0)).mp hC0
  calc x 0
      = ((C 0)⁻¹ * C 0) *ᵥ x 0 := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (C 0)⁻¹ *ᵥ (C 0 *ᵥ x 0) := by
          rw [Matrix.mulVec_mulVec]
    _ = (C 0)⁻¹ *ᵥ (∑ i : Fin k, C i.succ *ᵥ x i.succ) := by
          rw [hlin]
    _ = ∑ i : Fin k, ((C 0)⁻¹ * C i.succ) *ᵥ x i.succ := by
          rw [mulVec_finset_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Matrix.mulVec_mulVec (x i.succ) (C 0)⁻¹ (C i.succ)

private lemma zMatrix_abs_hadamard_le {k : ℕ} {ι : Type*} [Fintype ι]
    {M : Fin k → Matrix ι ι ℝ} (hZ : ∀ i : Fin k, (M i).IsZMatrix)
    {u : Fin k → ι → ℝ} (hpair : ∀ (i j : Fin k) (r : ι), 0 ≤ u i r * u j r)
    (j : Fin k) (r : ι) :
    ((∑ i : Fin k, M i *ᵥ fun s ↦ |u i s|) * fun s ↦ |u j s|) r ≤
      ((∑ i : Fin k, M i *ᵥ u i) * u j) r := by
  simp only [Pi.mul_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
  rw [mul_assoc, mul_assoc]
  rcases eq_or_ne r s with rfl | hrs
  · rw [← abs_mul, abs_of_nonneg (hpair i j r)]
  · have hoff : M i r s ≤ 0 := (hZ i).offDiag_nonpos hrs
    have habs : u i s * u j r ≤ |u i s| * |u j r| := by
      rw [← abs_mul]
      exact le_abs_self (u i s * u j r)
    exact mul_le_mul_of_nonpos_left habs hoff

/-- If `C 0` is invertible and `(C 0)⁻¹ * C i.succ` is a Z-matrix for every `i : Fin k`, then
`HasConeColumnSufficientW C` implies `HasColumnSufficientW C`. -/
theorem HasConeColumnSufficientW.hasColumnSufficientW_of_isZMatrix {k : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {C : Fin (k + 1) → Matrix ι ι ℝ}
    (hCone : HasConeColumnSufficientW C) (hC0 : IsUnit (C 0))
    (hZ : ∀ i : Fin k, ((C 0)⁻¹ * C i.succ).IsZMatrix) :
    HasColumnSufficientW C := by
  rcases k with _ | k
  · exact hasColumnSufficientW_zero C
  intro x hpair hlin h0
  have hdet : IsUnit (C 0).det := (Matrix.isUnit_iff_isUnit_det (C 0)).mp hC0
  have hx0 : x 0 = ∑ i : Fin (k + 1), ((C 0)⁻¹ * C i.succ) *ᵥ x i.succ :=
    inv_mul_sum_mulVec_of_eq hC0 hlin
  have hpair_all : ∀ (i j : Fin (k + 1)) (r : ι), 0 ≤ x i.succ r * x j.succ r := by
    intro i j r
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hpair i j hij r
    · exact mul_self_nonneg (x i.succ r)
    · simpa [mul_comm] using hpair j i hji r
  set uAbs : Fin (k + 1) → ι → ℝ := fun i s ↦ |x i.succ s|
  set y0 : ι → ℝ := ∑ i : Fin (k + 1), ((C 0)⁻¹ * C i.succ) *ᵥ uAbs i
  set y : Fin (k + 2) → ι → ℝ := Fin.cons y0 uAbs
  have hy_lin : C 0 *ᵥ y 0 = ∑ i : Fin (k + 1), C i.succ *ᵥ y i.succ := by
    simp only [y, y0, Fin.cons_zero, Fin.cons_succ, mulVec_finset_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  have hy_nonneg : ∀ i : Fin (k + 1), 0 ≤ y i.succ := fun i r ↦ abs_nonneg (x i.succ r)
  have hy_le_x : ∀ (j : Fin (k + 1)) (r : ι),
      (y 0 * y j.succ) r ≤ (x 0 * x j.succ) r := by
    intro j r
    have hstep := zMatrix_abs_hadamard_le hZ hpair_all j r
    simpa only [y, y0, uAbs, Fin.cons_zero, Fin.cons_succ, ← hx0] using hstep
  have hy0 : ∀ j : Fin (k + 1), y 0 * y j.succ ≤ 0 :=
    fun j r ↦ (hy_le_x j r).trans (h0 j r)
  have hy_adj := hCone y hy_lin hy_nonneg hy0
  intro m
  cases m using Fin.cases with
  | zero =>
      ext r
      simp only [Fin.castSucc_zero, Pi.zero_apply]
      have hy01 : (y 0 * y (0 : Fin (k + 1)).succ) r = 0 := by
        simpa [Fin.castSucc_zero] using congr_fun (hy_adj 0) r
      have hnonneg01 : 0 ≤ (x 0 * x (0 : Fin (k + 1)).succ) r := by
        linarith [hy_le_x 0 r]
      exact le_antisymm (h0 0 r) hnonneg01
  | succ j =>
      ext r
      have hyj : |x j.castSucc.succ r| * |x j.succ.succ r| = 0 := by
        simpa [y, uAbs, Fin.castSucc_succ, Pi.mul_apply] using congr_fun (hy_adj j.succ) r
      rw [← abs_mul] at hyj
      simpa [Fin.castSucc_succ, Pi.mul_apply] using abs_eq_zero.mp hyj

/-- **Equivalence of column sufficiency and cone column sufficiency for Z-matrices**: when `C 0`
is invertible and `(C 0)⁻¹ * C i.succ` is a Z-matrix for every `i : Fin k`, the tuple `C` has the
column sufficient-`W` property if and only if it has the cone column sufficient-`W` property. -/
theorem hasColumnSufficientW_iff_hasConeColumnSufficientW_of_isZMatrix {k : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {C : Fin (k + 1) → Matrix ι ι ℝ}
    (hC0 : IsUnit (C 0)) (hZ : ∀ i : Fin k, ((C 0)⁻¹ * C i.succ).IsZMatrix) :
    HasColumnSufficientW C ↔ HasConeColumnSufficientW C :=
  ⟨HasColumnSufficientW.hasConeColumnSufficientW,
    fun hCone ↦ hCone.hasColumnSufficientW_of_isZMatrix hC0 hZ⟩

end ZMatrixEquivalence

/-! ### Planar Skew-Symmetric Rotation Tuple and Alternative Reading -/

section PlanarRotationExample

/-- The `2 × 2` quarter-turn skew-symmetric matrix `[[0, 1], [-1, 0]]`. -/
def example44Rot : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-1, 0]]

/-- Definitional unfolding of `example44Rot`. -/
theorem example44Rot_def :
    example44Rot = Matrix.of ![![(0 : ℝ), 1], ![-1, 0]] :=
  rfl

/-- Matrix triple `![1, example44Rot, 1]` corresponding to the planar system
`x 0 0 = x 1 1 + x 2 0` and `x 0 1 = -x 1 0 + x 2 1`. -/
def example44Tuple : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![1, example44Rot, 1]

/-- Definitional unfolding of `example44Tuple`. -/
theorem example44Tuple_def :
    example44Tuple = ![1, example44Rot, 1] :=
  rfl

/-- The planar matrix triple `example44Tuple` (`![1, example44Rot, 1]`) satisfies the column
sufficient-`W` property. -/
theorem hasColumnSufficientW_example44Tuple : HasColumnSufficientW example44Tuple := by
  intro x hpair hlin h0 m
  have hyz0 : 0 ≤ x 1 0 * x 2 0 := hpair 0 1 (by decide) 0
  have hyz1 : 0 ≤ x 1 1 * x 2 1 := hpair 0 1 (by decide) 1
  have hxy0 : x 0 0 * x 1 0 ≤ 0 := h0 0 0
  have hxy1 : x 0 1 * x 1 1 ≤ 0 := h0 0 1
  have hx00 : x 0 0 = x 1 1 + x 2 0 := by
    have h := congr_fun hlin 0
    simp [example44Tuple, example44Rot, Fin.sum_univ_two, Matrix.mulVec, dotProduct] at h
    linarith
  have hx01 : x 0 1 = -x 1 0 + x 2 1 := by
    have h := congr_fun hlin 1
    simp [example44Tuple, example44Rot, Fin.sum_univ_two, Matrix.mulVec, dotProduct] at h
    linarith
  have hcancel : x 0 0 * x 1 0 + x 0 1 * x 1 1 = x 1 0 * x 2 0 + x 1 1 * x 2 1 := by
    rw [hx00, hx01]
    ring
  have hx01_0 : x 0 0 * x 1 0 = 0 := by linarith
  have hx01_1 : x 0 1 * x 1 1 = 0 := by linarith
  have hx12_0 : x 1 0 * x 2 0 = 0 := by linarith
  have hx12_1 : x 1 1 * x 2 1 = 0 := by linarith
  fin_cases m <;> ext r <;> fin_cases r <;> simp [hx01_0, hx01_1, hx12_0, hx12_1]

/-- Consequently, `example44Tuple` also satisfies the cone column sufficient-`W` property. -/
theorem hasConeColumnSufficientW_example44Tuple : HasConeColumnSufficientW example44Tuple :=
  hasColumnSufficientW_example44Tuple.hasConeColumnSufficientW

/-- Alternative `2 × 2` matrix triple `![1, 1, example44Rot]` placing the identity in slot `1`
and `example44Rot` in slot `2`. -/
def example44AltTuple : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![1, 1, example44Rot]

/-- Definitional unfolding of `example44AltTuple`. -/
theorem example44AltTuple_def :
    example44AltTuple = ![1, 1, example44Rot] :=
  rfl

/-- The alternative matrix triple `example44AltTuple` (`![1, 1, example44Rot]`) does not satisfy
`HasColumnSufficientW`, refuted by `x = ![![-1, 0], ![1, 0], ![0, -2]]`. -/
theorem not_hasColumnSufficientW_example44AltTuple : ¬ HasColumnSufficientW example44AltTuple := by
  intro hC
  set x : Fin 3 → Fin 2 → ℝ := ![![-1, 0], ![1, 0], ![0, -2]]
  have hpair : ∀ i j : Fin 2, i < j → 0 ≤ x i.succ * x j.succ := by
    intro i j hij r
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
    fin_cases r <;> norm_num [x]
  have hlin : example44AltTuple 0 *ᵥ x 0 =
      ∑ i : Fin 2, example44AltTuple i.succ *ᵥ x i.succ := by
    ext r
    fin_cases r <;>
      norm_num [x, example44AltTuple, example44Rot, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  have h0 : ∀ i : Fin 2, x 0 * x i.succ ≤ 0 := by
    intro i r
    fin_cases i <;> fin_cases r <;> simp [x]
  have hadj := congr_fun (hC x hpair hlin h0 0) 0
  norm_num [x] at hadj

end PlanarRotationExample

/-! ### Non-Degenerate `2 × 2` Z-Matrix Witness and Sharpness Counterexample -/

section ZMatrixWitnessAndSharpness

/-- Invertible non-diagonal `2 × 2` base matrix `[[2, -1], [-1, 2]]` (`det = 3`). -/
def zMatrixWitnessC0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, -1], ![-1, 2]]

/-- Definitional unfolding of `zMatrixWitnessC0`. -/
theorem zMatrixWitnessC0_def :
    zMatrixWitnessC0 = Matrix.of ![![(2 : ℝ), -1], ![-1, 2]] :=
  rfl

/-- First non-diagonal `2 × 2` Z-matrix factor `[[2, -1], [-1, 2]]`. -/
def zMatrixWitnessZ1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, -1], ![-1, 2]]

/-- Definitional unfolding of `zMatrixWitnessZ1`. -/
theorem zMatrixWitnessZ1_def :
    zMatrixWitnessZ1 = Matrix.of ![![(2 : ℝ), -1], ![-1, 2]] :=
  rfl

/-- Second non-diagonal `2 × 2` Z-matrix factor `[[1, -1], [-1, 1]]` (singular). -/
def zMatrixWitnessZ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -1], ![-1, 1]]

/-- Definitional unfolding of `zMatrixWitnessZ2`. -/
theorem zMatrixWitnessZ2_def :
    zMatrixWitnessZ2 = Matrix.of ![![(1 : ℝ), -1], ![-1, 1]] :=
  rfl

/-- Non-degenerate `2 × 2` matrix triple `![C₀, C₀ * Z₁, C₀ * Z₂]` whose leading matrix `C₀` is
invertible and non-diagonal and whose normalized blocks `C₀⁻¹ * C₁ = Z₁` and `C₀⁻¹ * C₂ = Z₂` are
distinct non-diagonal Z-matrices. -/
def zMatrixConeWitness : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![zMatrixWitnessC0, zMatrixWitnessC0 * zMatrixWitnessZ1, zMatrixWitnessC0 * zMatrixWitnessZ2]

/-- Definitional unfolding of `zMatrixConeWitness`. -/
theorem zMatrixConeWitness_def :
    zMatrixConeWitness =
      ![zMatrixWitnessC0, zMatrixWitnessC0 * zMatrixWitnessZ1,
        zMatrixWitnessC0 * zMatrixWitnessZ2] :=
  rfl

/-- The leading matrix `zMatrixConeWitness 0` has determinant `3` and is therefore a unit. -/
theorem isUnit_zMatrixConeWitness_zero : IsUnit (zMatrixConeWitness 0) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (zMatrixConeWitness 0).det = 3 := by
    simp [zMatrixConeWitness, zMatrixWitnessC0, Matrix.det_fin_two]
    norm_num
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Both off-diagonal entries of `zMatrixConeWitness 0` are nonzero (`-1 ≠ 0`). -/
theorem zMatrixConeWitness_zero_offDiag_ne_zero :
    zMatrixConeWitness 0 0 1 ≠ 0 ∧ zMatrixConeWitness 0 1 0 ≠ 0 := by
  simp [zMatrixConeWitness, zMatrixWitnessC0]

/-- Normalizing `zMatrixConeWitness 1` on the left by `(zMatrixConeWitness 0)⁻¹` recovers
`zMatrixWitnessZ1`. -/
theorem inv_zero_mul_zMatrixConeWitness_one :
    (zMatrixConeWitness 0)⁻¹ * zMatrixConeWitness 1 = zMatrixWitnessZ1 := by
  have hdet : IsUnit zMatrixWitnessC0.det :=
    (Matrix.isUnit_iff_isUnit_det zMatrixWitnessC0).mp isUnit_zMatrixConeWitness_zero
  change zMatrixWitnessC0⁻¹ * (zMatrixWitnessC0 * zMatrixWitnessZ1) = zMatrixWitnessZ1
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Normalizing `zMatrixConeWitness 2` on the left by `(zMatrixConeWitness 0)⁻¹` recovers
`zMatrixWitnessZ2`. -/
theorem inv_zero_mul_zMatrixConeWitness_two :
    (zMatrixConeWitness 0)⁻¹ * zMatrixConeWitness 2 = zMatrixWitnessZ2 := by
  have hdet : IsUnit zMatrixWitnessC0.det :=
    (Matrix.isUnit_iff_isUnit_det zMatrixWitnessC0).mp isUnit_zMatrixConeWitness_zero
  change zMatrixWitnessC0⁻¹ * (zMatrixWitnessC0 * zMatrixWitnessZ2) = zMatrixWitnessZ2
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Every normalized block `(zMatrixConeWitness 0)⁻¹ * zMatrixConeWitness i.succ` is a non-diagonal
Z-matrix. -/
theorem isZMatrix_inv_zero_mul_zMatrixConeWitness :
    ∀ i : Fin 2, ((zMatrixConeWitness 0)⁻¹ * zMatrixConeWitness i.succ).IsZMatrix := by
  intro i
  rw [Matrix.isZMatrix_iff]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Fin.succ_zero_eq_one, inv_zero_mul_zMatrixConeWitness_one]
    intro r s hrs
    fin_cases r <;> fin_cases s <;> simp_all [zMatrixWitnessZ1]
  · simp only [Fin.mk_one, Fin.isValue, Fin.succ_one_eq_two, inv_zero_mul_zMatrixConeWitness_two]
    intro r s hrs
    fin_cases r <;> fin_cases s <;> simp_all [zMatrixWitnessZ2]

/-- Both normalized blocks `(zMatrixConeWitness 0)⁻¹ * zMatrixConeWitness i.succ` have nonzero
off-diagonal entries. -/
theorem inv_zero_mul_zMatrixConeWitness_offDiag_ne_zero (i : Fin 2) :
    ((zMatrixConeWitness 0)⁻¹ * zMatrixConeWitness i.succ) 0 1 ≠ 0 := by
  fin_cases i
  · simp [inv_zero_mul_zMatrixConeWitness_one, zMatrixWitnessZ1]
  · simp [inv_zero_mul_zMatrixConeWitness_two, zMatrixWitnessZ2]

/-- The triple `zMatrixConeWitness` satisfies `HasConeColumnSufficientW`: for `u, v ≥ 0`, the
quadratic pairing `(Z₁ u + Z₂ v) ⬝ᵥ (u + v)` dominates `((u 0 + v 0) - (u 1 + v 1)) ^ 2 +
u 0 ^ 2 + u 1 ^ 2`, forcing `u = 0`. -/
theorem hasConeColumnSufficientW_zMatrixConeWitness :
    HasConeColumnSufficientW zMatrixConeWitness := by
  intro x hlin hnonneg h0 m
  have hx0 : x 0 = zMatrixWitnessZ1 *ᵥ x 1 + zMatrixWitnessZ2 *ᵥ x 2 := by
    have hsum := inv_mul_sum_mulVec_of_eq isUnit_zMatrixConeWitness_zero hlin
    simpa only [Fin.sum_univ_two, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      inv_zero_mul_zMatrixConeWitness_one, inv_zero_mul_zMatrixConeWitness_two] using hsum
  have hx00 : x 0 0 = 2 * x 1 0 - x 1 1 + x 2 0 - x 2 1 := by
    have h := congr_fun hx0 0
    simp only [zMatrixWitnessZ1, zMatrixWitnessZ2, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    linarith
  have hx01 : x 0 1 = -x 1 0 + 2 * x 1 1 - x 2 0 + x 2 1 := by
    have h := congr_fun hx0 1
    simp only [zMatrixWitnessZ1, zMatrixWitnessZ2, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h
    linarith
  have hu0 : 0 ≤ x 1 0 := hnonneg 0 0
  have hu1 : 0 ≤ x 1 1 := hnonneg 0 1
  have hv0 : 0 ≤ x 2 0 := hnonneg 1 0
  have hv1 : 0 ≤ x 2 1 := hnonneg 1 1
  have hp00 : x 0 0 * x 1 0 ≤ 0 := h0 0 0
  have hp01 : x 0 1 * x 1 1 ≤ 0 := h0 0 1
  have hp10 : x 0 0 * x 2 0 ≤ 0 := h0 1 0
  have hp11 : x 0 1 * x 2 1 ≤ 0 := h0 1 1
  have hquad : x 0 0 * x 1 0 + x 0 1 * x 1 1 + x 0 0 * x 2 0 + x 0 1 * x 2 1 =
      ((x 1 0 + x 2 0) - (x 1 1 + x 2 1)) ^ 2 +
        x 1 0 ^ 2 + x 1 0 * x 2 0 + x 1 1 ^ 2 + x 1 1 * x 2 1 := by
    rw [hx00, hx01]
    ring
  have hx10_zero : x 1 0 = 0 := by
    nlinarith [sq_nonneg ((x 1 0 + x 2 0) - (x 1 1 + x 2 1)), mul_nonneg hu0 hv0,
      mul_nonneg hu1 hv1]
  have hx11_zero : x 1 1 = 0 := by
    nlinarith [sq_nonneg ((x 1 0 + x 2 0) - (x 1 1 + x 2 1)), mul_nonneg hu0 hv0,
      mul_nonneg hu1 hv1]
  fin_cases m <;> ext r <;> fin_cases r <;>
    simp [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      hx10_zero, hx11_zero]

/-- Applying `hasColumnSufficientW_iff_hasConeColumnSufficientW_of_isZMatrix` upgrades
`hasConeColumnSufficientW_zMatrixConeWitness` to full column sufficiency `HasColumnSufficientW`
over all signed vector triples. -/
theorem hasColumnSufficientW_zMatrixConeWitness : HasColumnSufficientW zMatrixConeWitness :=
  (hasColumnSufficientW_iff_hasConeColumnSufficientW_of_isZMatrix
    isUnit_zMatrixConeWitness_zero
    isZMatrix_inv_zero_mul_zMatrixConeWitness).mpr
    hasConeColumnSufficientW_zMatrixConeWitness

/-- Positive-off-diagonal `2 × 2` matrix `[[1, 2], [2, 1]]` violating `Matrix.IsZMatrix`. -/
def nonZMatrixConeBlock : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 2], ![2, 1]]

/-- Definitional unfolding of `nonZMatrixConeBlock`. -/
theorem nonZMatrixConeBlock_def :
    nonZMatrixConeBlock = Matrix.of ![![(1 : ℝ), 2], ![2, 1]] :=
  rfl

/-- Sharpness witness `![1, nonZMatrixConeBlock, nonZMatrixConeBlock]` on `Fin 2` with invertible
leading matrix `1` and positive off-diagonal entries in `(C 0)⁻¹ * C i.succ`. -/
def nonZMatrixConeWitness : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![1, nonZMatrixConeBlock, nonZMatrixConeBlock]

/-- Definitional unfolding of `nonZMatrixConeWitness`. -/
theorem nonZMatrixConeWitness_def :
    nonZMatrixConeWitness = ![1, nonZMatrixConeBlock, nonZMatrixConeBlock] :=
  rfl

/-- The leading matrix of `nonZMatrixConeWitness` is invertible (`1`). -/
theorem isUnit_nonZMatrixConeWitness_zero : IsUnit (nonZMatrixConeWitness 0) :=
  isUnit_one

/-- The Z-matrix hypothesis fails for `nonZMatrixConeWitness` because entry `(0, 1)` equals `2`. -/
theorem not_isZMatrix_inv_zero_mul_nonZMatrixConeWitness :
    ¬ ∀ i : Fin 2, ((nonZMatrixConeWitness 0)⁻¹ * nonZMatrixConeWitness i.succ).IsZMatrix := by
  intro hZ
  have hoff := (hZ 0).offDiag_nonpos (by decide : (0 : Fin 2) ≠ 1)
  simp [nonZMatrixConeWitness, nonZMatrixConeBlock] at hoff
  linarith

/-- Despite failing `IsZMatrix`, `nonZMatrixConeWitness` satisfies `HasConeColumnSufficientW`
because entrywise nonnegative vectors `x 1, x 2 ≥ 0` map into the nonnegative orthant with
`x 1 r ≤ x 0 r`. -/
theorem hasConeColumnSufficientW_nonZMatrixConeWitness :
    HasConeColumnSufficientW nonZMatrixConeWitness := by
  intro x hlin hnonneg h0 m
  have hx00 : x 0 0 = x 1 0 + 2 * x 1 1 + x 2 0 + 2 * x 2 1 := by
    have h := congr_fun hlin 0
    simp [nonZMatrixConeWitness, nonZMatrixConeBlock, Fin.sum_univ_two, Matrix.mulVec,
      dotProduct] at h
    linarith
  have hx01 : x 0 1 = 2 * x 1 0 + x 1 1 + 2 * x 2 0 + x 2 1 := by
    have h := congr_fun hlin 1
    simp [nonZMatrixConeWitness, nonZMatrixConeBlock, Fin.sum_univ_two, Matrix.mulVec,
      dotProduct] at h
    linarith
  have hu0 : 0 ≤ x 1 0 := hnonneg 0 0
  have hu1 : 0 ≤ x 1 1 := hnonneg 0 1
  have hv0 : 0 ≤ x 2 0 := hnonneg 1 0
  have hv1 : 0 ≤ x 2 1 := hnonneg 1 1
  have hp00 : x 0 0 * x 1 0 ≤ 0 := h0 0 0
  have hp01 : x 0 1 * x 1 1 ≤ 0 := h0 0 1
  have hx10_zero : x 1 0 = 0 := by nlinarith
  have hx11_zero : x 1 1 = 0 := by nlinarith
  fin_cases m <;> ext r <;> fin_cases r <;>
    simp [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      hx10_zero, hx11_zero]

/-- Without the Z-matrix hypothesis, `nonZMatrixConeWitness` fails `HasColumnSufficientW`, as
witnessed by the signed vector triple `![![-2, 2], ![1, -1], ![1, -1]]`. -/
theorem not_hasColumnSufficientW_nonZMatrixConeWitness :
    ¬ HasColumnSufficientW nonZMatrixConeWitness := by
  intro hC
  set x : Fin 3 → Fin 2 → ℝ := ![![-2, 2], ![1, -1], ![1, -1]]
  have hpair : ∀ i j : Fin 2, i < j → 0 ≤ x i.succ * x j.succ := by
    intro i j hij r
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
    fin_cases r <;> norm_num [x]
  have hlin : nonZMatrixConeWitness 0 *ᵥ x 0 =
      ∑ i : Fin 2, nonZMatrixConeWitness i.succ *ᵥ x i.succ := by
    ext r
    fin_cases r <;>
      norm_num [x, nonZMatrixConeWitness, nonZMatrixConeBlock, Fin.sum_univ_two,
        Matrix.mulVec, dotProduct]
  have h0 : ∀ i : Fin 2, x 0 * x i.succ ≤ 0 := by
    intro i r
    fin_cases i <;> fin_cases r <;> norm_num [x]
  have hadj := congr_fun (hC x hpair hlin h0 0) 0
  norm_num [x] at hadj

/-- **Sharpness of the Z-matrix hypothesis**: on `Fin 2` there exists a matrix triple `C` with
`IsUnit (C 0)` that satisfies `HasConeColumnSufficientW C` yet fails `HasColumnSufficientW C`. -/
theorem exists_hasConeColumnSufficientW_and_not_hasColumnSufficientW_fin_two :
    ∃ C : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit (C 0) ∧ HasConeColumnSufficientW C ∧ ¬ HasColumnSufficientW C :=
  ⟨nonZMatrixConeWitness, isUnit_nonZMatrixConeWitness_zero,
    hasConeColumnSufficientW_nonZMatrixConeWitness,
    not_hasColumnSufficientW_nonZMatrixConeWitness⟩

end ZMatrixWitnessAndSharpness

end Papers.arxiv_2504_20377
