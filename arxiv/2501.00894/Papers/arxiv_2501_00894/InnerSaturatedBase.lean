module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Zhang, Peng Ding, "A stronger
   Sylvester's criterion for positive semidefinite matrices", arXiv:2501.00894 (v1),
   https://arxiv.org/abs/2501.00894v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Minimal

import PaperLib.Analysis.TotalPositivity.PosDefCriterion
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Principal Submatrices, Inner-Saturated Index Sets, and Benchmark Examples

This module formalizes Section 1 definitions and benchmark examples of Mingrui Zhang and Peng Ding,
*"A stronger Sylvester's criterion for positive semidefinite matrices"* (`arXiv:2501.00894v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_00894.isHermitian_iff_isSymm`,
  `Papers.arxiv_2501_00894.posDef_iff_isSymm_and_dotProduct_pos`,
  `Papers.arxiv_2501_00894.posSemidef_iff_isSymm_and_dotProduct_nonneg`: real symmetric
  quadratic-form characterizations of PD and PSD matrices.
* `Papers.arxiv_2501_00894.principalSubmatrix`, `Papers.arxiv_2501_00894.sylvester_posDef_iff`,
  `Papers.arxiv_2501_00894.sylvester_posSemidef_iff`: order-preserving principal submatrices and
  classic Sylvester's criterion for PD and PSD matrices.
* `Papers.arxiv_2501_00894.consecutiveSubmatrix`,
  `Papers.arxiv_2501_00894.card_consecutivePairs`,
  `Papers.arxiv_2501_00894.upperLeftSubmatrix`, `Papers.arxiv_2501_00894.lowerRightSubmatrix`,
  `Papers.arxiv_2501_00894.interiorSubmatrix`, `Papers.arxiv_2501_00894.updateCornerSymm`:
  consecutive principal submatrices, corner-deleted blocks, and symmetric corner updates.
* `Papers.arxiv_2501_00894.borderIndices`, `Papers.arxiv_2501_00894.innerIndices`,
  `Papers.arxiv_2501_00894.IsInnerColBasis`,
  `Papers.arxiv_2501_00894.IsInnerSaturatedIndexSet`: inner column bases and inner-saturated
  principal index sets, with existence, maximality, corner-invariance, and invertibility/PD APIs.
* `Papers.arxiv_2501_00894.isInnerSaturatedIndexSet_fin3_iff`,
  `Papers.arxiv_2501_00894.example1Matrix`, `Papers.arxiv_2501_00894.example2Matrix`,
  `Papers.arxiv_2501_00894.remarkIndefiniteMatrix`,
  `Papers.arxiv_2501_00894.exists_isSymm_innerSaturated_det_pos_and_det_neg`: `3 × 3`, `4 × 4`,
  and `5 × 5` benchmark examples and the mixed-sign indefinite `4 × 4` witness.

## Source correspondence

* `sylvester.tex` (`arXiv:2501.00894v1`):
  - Section 1.1, line 127 -> `isHermitian_iff_isSymm`, `posDef_iff_isSymm_and_dotProduct_pos`,
    `posSemidef_iff_isSymm_and_dotProduct_nonneg`
  - Definition 1 (, lines 132–134) -> `principalSubmatrix`,
    `det_principalSubmatrix`, `principalSubmatrix_Iic`
  - Theorem 1 (, lines 138–142) -> `sylvester_posDef_iff`,
    `sylvester_posSemidef_iff`, `card_nonempty_principal_index_sets`
  - Definition 2 (, lines 149–153) -> `consecutiveSubmatrix`,
    `det_consecutiveSubmatrix_eq_principalMinor_Icc`, `card_consecutivePairs`
  - Definition 3 (, lines 155–161) -> `borderIndices`,
    `innerIndices`, `IsInnerColBasis`, `IsInnerSaturatedIndexSet`
  - Section 1.2 examples and remark (lines 163–242) -> `isInnerSaturatedIndexSet_fin3_iff`,
    `example1Matrix`, `example2Matrix`, `remarkIndefiniteMatrix`,
    `exists_isSymm_innerSaturated_det_pos_and_det_neg`

## Formalization Notes

None.
-/

public section

open scoped Finset Matrix BigOperators

namespace Papers.arxiv_2501_00894

/-! ### 1. Real symmetric quadratic-form characterizations -/

/-- Over `ℝ`, Hermitian matrices coincide with symmetric matrices. -/
theorem isHermitian_iff_isSymm {ι : Type*} {X : Matrix ι ι ℝ} : X.IsHermitian ↔ X.IsSymm :=
  Matrix.isHermitian_iff_isSymm

/-- An `m × m` real matrix `X` is PD iff `X` is symmetric and `c ⬝ᵥ X *ᵥ c > 0` for all `c ≠ 0`. -/
theorem posDef_iff_isSymm_and_dotProduct_pos {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} :
    X.PosDef ↔ X.IsSymm ∧ ∀ c : Fin m → ℝ, c ≠ 0 → 0 < c ⬝ᵥ X *ᵥ c := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]; simp

/-- An `m × m` real matrix `X` is PSD iff `X` is symmetric and `c ⬝ᵥ X *ᵥ c ≥ 0` for all `c`. -/
theorem posSemidef_iff_isSymm_and_dotProduct_nonneg {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} :
    X.PosSemidef ↔ X.IsSymm ∧ ∀ c : Fin m → ℝ, 0 ≤ c ⬝ᵥ X *ᵥ c := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]; simp

/-! ### 2. Principal submatrices and classic Sylvester's criterion -/

/-- The `#I × #I` principal submatrix `X_{I, I}` indexed in increasing order by `orderEmbOfFin`. -/
def principalSubmatrix {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (I : Finset (Fin m)) :
    Matrix (Fin #I) (Fin #I) ℝ :=
  X.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)

/-- Definitional unfolding of `principalSubmatrix`. -/
theorem principalSubmatrix_def {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (I : Finset (Fin m)) :
    principalSubmatrix X I = X.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl) := by rfl

/-- Entrywise evaluation of `principalSubmatrix`. -/
@[simp, grind =]
theorem principalSubmatrix_apply {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (I : Finset (Fin m))
    (i j : Fin #I) :
    principalSubmatrix X I i j = X (I.orderEmbOfFin rfl i) (I.orderEmbOfFin rfl j) := by rfl

/-- The determinant of `principalSubmatrix X I` equals `X.principalMinor I`. -/
@[simp]
theorem det_principalSubmatrix {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (I : Finset (Fin m)) :
    (principalSubmatrix X I).det = X.principalMinor I := by
  rw [principalSubmatrix_def, Matrix.principalMinor_def]
  exact Matrix.det_submatrix_equiv_self (I.orderIsoOfFin rfl).toEquiv
    (X.submatrix (Subtype.val : I → Fin m) Subtype.val)

/-- Every principal submatrix of a symmetric matrix is symmetric. -/
theorem isSymm_principalSubmatrix {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.IsSymm)
    (I : Finset (Fin m)) : (principalSubmatrix X I).IsSymm := hX.submatrix _

/-- Every principal submatrix of a positive definite matrix is positive definite. -/
theorem posDef_principalSubmatrix {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.PosDef)
    (I : Finset (Fin m)) : (principalSubmatrix X I).PosDef :=
  hX.submatrix (I.orderEmbOfFin rfl).injective

/-- Every principal submatrix of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_principalSubmatrix {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.PosSemidef)
    (I : Finset (Fin m)) : (principalSubmatrix X I).PosSemidef := hX.submatrix _

private theorem principalSubmatrix_eq_submatrix_of_strictMono {m k : ℕ}
    (X : Matrix (Fin m) (Fin m) ℝ) (I : Finset (Fin m)) (f : Fin k → Fin m) (hcard : #I = k)
    (hmem : ∀ x, f x ∈ I) (hmono : StrictMono f) :
    principalSubmatrix X I = (X.submatrix f f).submatrix (finCongr hcard) (finCongr hcard) := by
  have hf := Finset.orderEmbOfFin_unique hcard hmem hmono
  ext i j
  have hi := congrFun hf (finCongr hcard i); have hj := congrFun hf (finCongr hcard j)
  simp only [Finset.orderEmbOfFin_apply] at hi hj
  exact congrArg₂ X hi.symm hj.symm

/-- On `Finset.univ`, `principalSubmatrix` recovers `X` along `finCongr`. -/
theorem principalSubmatrix_univ {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    principalSubmatrix X Finset.univ =
      X.submatrix (finCongr (Finset.card_fin m)) (finCongr (Finset.card_fin m)) :=
  principalSubmatrix_eq_submatrix_of_strictMono X Finset.univ id (Finset.card_fin m)
    (fun i ↦ Finset.mem_univ i) strictMono_id

/-- On `∅`, `principalSubmatrix X ∅` is the `0 × 0` zero matrix. -/
@[simp]
theorem principalSubmatrix_empty {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    principalSubmatrix X ∅ = 0 := by ext i j; exact Fin.elim0 (finCongr Finset.card_empty i)

/-- Determinant of a singleton principal submatrix `X_{{a}, {a}}`. -/
theorem det_principalSubmatrix_singleton {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (a : Fin m) :
    (principalSubmatrix X {a}).det = X a a := by
  rw [principalSubmatrix_eq_submatrix_of_strictMono X {a} (fun _ : Fin 1 ↦ a) rfl
    (fun _ ↦ Finset.mem_singleton_self a)
    (fun x y h ↦ False.elim ((Subsingleton.elim x y).not_lt h)),
    Matrix.det_submatrix_equiv_self, Matrix.det_fin_one, Matrix.submatrix_apply]

/-- Composition of `principalSubmatrix` along `Finset.map` of `I.orderEmbOfFin rfl`. -/
theorem principalSubmatrix_principalSubmatrix {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ)
    (I : Finset (Fin m)) (K : Finset (Fin #I)) :
    principalSubmatrix (principalSubmatrix X I) K =
      (principalSubmatrix X (K.map (I.orderEmbOfFin rfl).toEmbedding)).submatrix
        (finCongr (Finset.card_map _).symm) (finCongr (Finset.card_map _).symm) := by
  let e := (I.orderEmbOfFin rfl).toEmbedding
  have hsub := principalSubmatrix_eq_submatrix_of_strictMono X (K.map e)
    (fun x ↦ I.orderEmbOfFin rfl (K.orderEmbOfFin rfl x)) (Finset.card_map e)
    (fun x ↦ Finset.mem_map.mpr ⟨K.orderEmbOfFin rfl x, Finset.orderEmbOfFin_mem K rfl x, rfl⟩)
    ((I.orderEmbOfFin rfl).strictMono.comp (K.orderEmbOfFin rfl).strictMono)
  ext i j
  have hij := congrFun (congrFun hsub (finCongr (Finset.card_map e).symm i))
    (finCongr (Finset.card_map e).symm j)
  simpa [principalSubmatrix_apply, e] using hij.symm

theorem exists_map_orderEmbOfFin_eq_of_subset {m : ℕ} {I I' : Finset (Fin m)}
    (hsub : I' ⊆ I) : ∃ K : Finset (Fin #I), K.map (I.orderEmbOfFin rfl).toEmbedding = I' := by
  refine ⟨Finset.univ.filter fun k : Fin #I ↦ I.orderEmbOfFin rfl k ∈ I', ?_⟩
  ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding]
  refine ⟨fun ⟨k, hk, hkx⟩ ↦ hkx ▸ hk, fun hx ↦ ?_⟩
  let e := I.orderIsoOfFin rfl
  have he : I.orderEmbOfFin rfl (e.symm ⟨x, hsub hx⟩) = x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨x, hsub hx⟩)
  exact ⟨e.symm ⟨x, hsub hx⟩, he.symm ▸ hx, he⟩

/-- On `Finset.Iic b`, `principalSubmatrix` agrees with `Matrix.leadingPrincipalSubmatrix`. -/
theorem principalSubmatrix_Iic {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (b : Fin m) :
    principalSubmatrix X (Finset.Iic b) =
      (X.leadingPrincipalSubmatrix (Nat.succ_le_of_lt b.isLt)).submatrix
        (finCongr (Fin.card_Iic b)) (finCongr (Fin.card_Iic b)) :=
  principalSubmatrix_eq_submatrix_of_strictMono X (Finset.Iic b)
    (Fin.castLE (Nat.succ_le_of_lt b.isLt)) (Fin.card_Iic b)
    (fun x ↦ Finset.mem_Iic.mpr (Fin.le_def.mpr (Nat.lt_succ_iff.mp x.isLt))) (fun _ _ h ↦ h)

/-- **Sylvester's criterion for positive definite matrices** (`1 ≤ b ≤ m` formulation). -/
theorem sylvester_posDef_iff {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.IsSymm) :
    X.PosDef ↔ ∀ (b : ℕ) (_ : 1 ≤ b) (hbm : b ≤ m), 0 < X.leadingPrincipalMinor hbm := by
  rw [(Matrix.isHermitian_iff_isSymm.mpr hX).posDef_iff_leadingPrincipalMinor_pos]
  refine ⟨fun h b _ hbm ↦ h b hbm, fun h b hbm ↦ ?_⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb <;> [simp; exact h b hb hbm]

/-- **Sylvester's criterion for positive semidefinite matrices** (nonempty subsets formulation). -/
theorem sylvester_posSemidef_iff {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.IsSymm) :
    X.PosSemidef ↔ ∀ I : Finset (Fin m), I.Nonempty → 0 ≤ (principalSubmatrix X I).det := by
  rw [(Matrix.isHermitian_iff_isSymm.mpr hX).posSemidef_iff_principalMinor_nonneg]
  refine ⟨fun h I _ ↦ by rw [det_principalSubmatrix]; exact h I, fun h I ↦ ?_⟩
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [← det_principalSubmatrix]; exact h I hne

/-- An `m × m` matrix has `2^m - 1` nonempty principal index sets. -/
theorem card_nonempty_principal_index_sets (m : ℕ) :
    #(Finset.univ.filter fun I : Finset (Fin m) ↦ I.Nonempty) = 2 ^ m - 1 := by
  have hf : (Finset.univ.filter fun I : Finset (Fin m) ↦ I.Nonempty) = Finset.univ.erase ∅ := by
    ext I; simp [Finset.nonempty_iff_ne_empty]
  rw [hf, Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]

/-! ### 3. Consecutive principal submatrices, corner blocks, and symmetric corner updates -/

/-- The `(b - a + 1) × (b - a + 1)` consecutive principal submatrix `X_{a:b, a:b}` for `a ≤ b`. -/
def consecutiveSubmatrix {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m) (hab : a ≤ b) :
    Matrix (Fin (b.val - a.val + 1)) (Fin (b.val - a.val + 1)) ℝ :=
  Matrix.of fun i j ↦
    X ⟨a.val + i.val, by have := Fin.le_def.mp hab; omega⟩
      ⟨a.val + j.val, by have := Fin.le_def.mp hab; omega⟩

/-- Definitional unfolding of `consecutiveSubmatrix`. -/
theorem consecutiveSubmatrix_def {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m)
    (hab : a ≤ b) :
    consecutiveSubmatrix X a b hab = Matrix.of fun i j ↦
      X ⟨a.val + i.val, by have := Fin.le_def.mp hab; omega⟩
        ⟨a.val + j.val, by have := Fin.le_def.mp hab; omega⟩ := by rfl

/-- Entrywise evaluation of `consecutiveSubmatrix`. -/
@[simp, grind =]
theorem consecutiveSubmatrix_apply {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m)
    (hab : a ≤ b) (i j : Fin (b.val - a.val + 1)) :
    consecutiveSubmatrix X a b hab i j =
      X ⟨a.val + i.val, by have := Fin.le_def.mp hab; omega⟩
        ⟨a.val + j.val, by have := Fin.le_def.mp hab; omega⟩ := by rfl

private theorem strictMono_consecutiveIdx {m : ℕ} (a b : Fin m) (hab : a ≤ b) :
    StrictMono (fun i : Fin (b.val - a.val + 1) ↦
      (⟨a.val + i.val, by have := Fin.le_def.mp hab; omega⟩ : Fin m)) :=
  fun _ _ hij ↦ Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; dsimp; omega)

/-- Every consecutive principal submatrix of a symmetric matrix is symmetric. -/
theorem isSymm_consecutiveSubmatrix {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.IsSymm)
    (a b : Fin m) (hab : a ≤ b) : (consecutiveSubmatrix X a b hab).IsSymm := hX.submatrix _

/-- Every consecutive principal submatrix of a positive definite matrix is positive definite. -/
theorem posDef_consecutiveSubmatrix {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.PosDef)
    (a b : Fin m) (hab : a ≤ b) : (consecutiveSubmatrix X a b hab).PosDef :=
  hX.submatrix (strictMono_consecutiveIdx a b hab).injective

/-- Every consecutive principal submatrix of a PSD matrix is PSD. -/
theorem posSemidef_consecutiveSubmatrix {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.PosSemidef)
    (a b : Fin m) (hab : a ≤ b) : (consecutiveSubmatrix X a b hab).PosSemidef := hX.submatrix _

/-- Iterating `consecutiveSubmatrix` yields a consecutive principal submatrix of `X`. -/
theorem consecutiveSubmatrix_consecutiveSubmatrix {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ)
    (a b : Fin m) (hab : a ≤ b) (a' b' : Fin (b.val - a.val + 1)) (hab' : a' ≤ b') :
    consecutiveSubmatrix (consecutiveSubmatrix X a b hab) a' b' hab' =
      (consecutiveSubmatrix X
        ⟨a.val + a'.val, by have := Fin.le_def.mp hab; omega⟩
        ⟨a.val + b'.val, by have := Fin.le_def.mp hab; omega⟩
        (by rw [Fin.le_def] at hab' ⊢; dsimp; omega)).submatrix
        (finCongr (by dsimp; omega)) (finCongr (by dsimp; omega)) := by
  ext i j; simp only [consecutiveSubmatrix_apply, Matrix.submatrix_apply, finCongr_apply,
    Fin.val_cast]; congr 1 <;> exact Fin.ext (by dsimp; omega)

/-- `consecutiveSubmatrix X a b hab` agrees with `principalSubmatrix X (Finset.Icc a b)`. -/
theorem consecutiveSubmatrix_eq_principalSubmatrix_Icc {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ)
    (a b : Fin m) (hab : a ≤ b) :
    consecutiveSubmatrix X a b hab =
      (principalSubmatrix X (Finset.Icc a b)).submatrix
        (finCongr (by rw [Fin.card_Icc]; have := Fin.le_def.mp hab; omega))
        (finCongr (by rw [Fin.card_Icc]; have := Fin.le_def.mp hab; omega)) := by
  have hcard : #(Finset.Icc a b) = b.val - a.val + 1 := by
    rw [Fin.card_Icc]; have := Fin.le_def.mp hab; omega
  have hsub := principalSubmatrix_eq_submatrix_of_strictMono X (Finset.Icc a b)
    (fun i : Fin (b.val - a.val + 1) ↦ ⟨a.val + i.val, by have := Fin.le_def.mp hab; omega⟩)
    hcard (fun x ↦ Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by dsimp; omega),
      Fin.le_def.mpr (by dsimp; omega)⟩) (strictMono_consecutiveIdx a b hab)
  ext i j; simpa [consecutiveSubmatrix_apply] using
    (congrFun (congrFun hsub (finCongr hcard.symm i)) (finCongr hcard.symm j)).symm

/-- The determinant of `consecutiveSubmatrix X a b hab` equals `X.principalMinor (Finset.Icc a b)`.
-/
theorem det_consecutiveSubmatrix_eq_principalMinor_Icc {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ)
    (a b : Fin m) (hab : a ≤ b) :
    (consecutiveSubmatrix X a b hab).det = X.principalMinor (Finset.Icc a b) := by
  rw [consecutiveSubmatrix_eq_principalSubmatrix_Icc, Matrix.det_submatrix_equiv_self,
    det_principalSubmatrix]

/-- Every positive-order leading principal submatrix (`1 ≤ b ≤ m`) is a consecutive submatrix. -/
theorem leadingPrincipalSubmatrix_eq_consecutiveSubmatrix {m b : ℕ}
    (X : Matrix (Fin m) (Fin m) ℝ) (hb : 1 ≤ b) (hbm : b ≤ m) :
    X.leadingPrincipalSubmatrix hbm =
      (consecutiveSubmatrix X ⟨0, by omega⟩ ⟨b - 1, by omega⟩
        (Fin.le_def.mpr (Nat.zero_le _))).submatrix
        (finCongr (by dsimp; omega)) (finCongr (by dsimp; omega)) := by
  ext; simp only [Matrix.leadingPrincipalSubmatrix_apply, Matrix.submatrix_apply,
    consecutiveSubmatrix_apply, finCongr_apply, Fin.val_cast, zero_add]; rfl

/-- The number of consecutive index pairs `(a, b)` with `a ≤ b` in `Fin m` is `m * (m + 1) / 2`. -/
theorem card_consecutivePairs (m : ℕ) :
    #(Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≤ p.2) = m * (m + 1) / 2 := by
  set S₁ := Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≤ p.2
  set S₂ := Finset.univ.filter fun p : Fin m × Fin m ↦ p.2 ≤ p.1
  have hswap : #S₂ = #S₁ := Finset.card_bij (fun p _ ↦ p.swap)
    (fun _ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun p hp ↦ ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
      Prod.swap_swap p⟩)
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; exact le_total p.1 p.2
  have hinter : S₁ ∩ S₂ = Finset.univ.image fun i : Fin m ↦ (i, i) := by
    ext ⟨i, j⟩; simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i, rfl, le_antisymm h1 h2⟩, fun ⟨_, h1, h2⟩ ↦ by subst h1 h2; simp⟩
  have hdiag : #(Finset.univ.image fun i : Fin m ↦ (i, i)) = m := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_fin]
  have hsum := Finset.card_union_add_card_inter S₁ S₂
  rw [hunion, hinter, hdiag, hswap, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsum
  have hmul : m * m + m = m * (m + 1) := by ring
  have hdiv := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)
  omega

/-- The `(m - 1) × (m - 1)` upper-left principal submatrix `X_{1:(m-1), 1:(m-1)}`. -/
def upperLeftSubmatrix {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ :=
  Matrix.of fun i j ↦ X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

/-- Definitional unfolding of `upperLeftSubmatrix`. -/
theorem upperLeftSubmatrix_def {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    upperLeftSubmatrix X = Matrix.of fun i j ↦ X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by rfl

/-- Entrywise evaluation of `upperLeftSubmatrix`. -/
@[simp, grind =]
theorem upperLeftSubmatrix_apply {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (i j : Fin (m - 1)) :
    upperLeftSubmatrix X i j = X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by rfl

/-- The `(m - 1) × (m - 1)` lower-right principal submatrix `X_{2:m, 2:m}`. -/
def lowerRightSubmatrix {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ :=
  Matrix.of fun i j ↦ X ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩

/-- Definitional unfolding of `lowerRightSubmatrix`. -/
theorem lowerRightSubmatrix_def {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    lowerRightSubmatrix X = Matrix.of fun i j ↦ X ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ := by
  rfl

/-- Entrywise evaluation of `lowerRightSubmatrix`. -/
@[simp, grind =]
theorem lowerRightSubmatrix_apply {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (i j : Fin (m - 1)) :
    lowerRightSubmatrix X i j = X ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ := by rfl

/-- The `(m - 2) × (m - 2)` interior principal submatrix `X_{2:(m-1), 2:(m-1)}`. -/
def interiorSubmatrix {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m - 2)) (Fin (m - 2)) ℝ :=
  Matrix.of fun i j ↦ X ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩

/-- Definitional unfolding of `interiorSubmatrix`. -/
theorem interiorSubmatrix_def {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    interiorSubmatrix X = Matrix.of fun i j ↦ X ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ := by
  rfl

/-- Entrywise evaluation of `interiorSubmatrix`. -/
@[simp, grind =]
theorem interiorSubmatrix_apply {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (i j : Fin (m - 2)) :
    interiorSubmatrix X i j = X ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ := by rfl

/-- Symmetric corner update setting `X_{1, m} = X_{m, 1} = k` and leaving other entries unchanged.
-/
def updateCornerSymm {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (k : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if (i.val = 0 ∧ j.val + 1 = m) ∨ (i.val + 1 = m ∧ j.val = 0) then k else X i j

/-- Definitional unfolding of `updateCornerSymm`. -/
theorem updateCornerSymm_def {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (k : ℝ) :
    updateCornerSymm X k = Matrix.of fun i j ↦
      if (i.val = 0 ∧ j.val + 1 = m) ∨ (i.val + 1 = m ∧ j.val = 0) then k else X i j := by rfl

/-- Entrywise evaluation of `updateCornerSymm`. -/
@[simp, grind =]
theorem updateCornerSymm_apply {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (k : ℝ) (i j : Fin m) :
    updateCornerSymm X k i j =
      if (i.val = 0 ∧ j.val + 1 = m) ∨ (i.val + 1 = m ∧ j.val = 0) then k else X i j := by rfl

/-- `upperLeftSubmatrix X` coincides with `X.leadingPrincipalSubmatrix (Nat.sub_le m 1)`. -/
theorem upperLeftSubmatrix_eq_leadingPrincipalSubmatrix {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    upperLeftSubmatrix X = X.leadingPrincipalSubmatrix (Nat.sub_le m 1) := by rfl

/-- Leading principal minors of `upperLeftSubmatrix X` match those of `X`. -/
@[simp]
theorem leadingPrincipalMinor_upperLeftSubmatrix {m b : ℕ} (X : Matrix (Fin m) (Fin m) ℝ)
    (hb : b ≤ m - 1) :
    (upperLeftSubmatrix X).leadingPrincipalMinor hb =
      X.leadingPrincipalMinor (hb.trans (Nat.sub_le m 1)) := by rfl

/-- `upperLeftSubmatrix` preserves symmetry. -/
theorem isSymm_upperLeftSubmatrix {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.IsSymm) :
    (upperLeftSubmatrix X).IsSymm := hX.submatrix _

/-- `lowerRightSubmatrix` preserves symmetry. -/
theorem isSymm_lowerRightSubmatrix {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.IsSymm) :
    (lowerRightSubmatrix X).IsSymm := hX.submatrix _

/-- `interiorSubmatrix` preserves symmetry. -/
theorem isSymm_interiorSubmatrix {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.IsSymm) :
    (interiorSubmatrix X).IsSymm := hX.submatrix _

/-- `upperLeftSubmatrix` preserves positive definiteness. -/
theorem posDef_upperLeftSubmatrix {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.PosDef) :
    (upperLeftSubmatrix X).PosDef := hX.leadingPrincipalSubmatrix (Nat.sub_le m 1)

/-- `lowerRightSubmatrix` preserves positive definiteness. -/
theorem posDef_lowerRightSubmatrix {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.PosDef) :
    (lowerRightSubmatrix X).PosDef :=
  hX.submatrix fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

/-- `interiorSubmatrix` preserves positive definiteness. -/
theorem posDef_interiorSubmatrix {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.PosDef) :
    (interiorSubmatrix X).PosDef := posDef_lowerRightSubmatrix (posDef_upperLeftSubmatrix hX)

/-- `upperLeftSubmatrix` preserves positive semidefiniteness. -/
theorem posSemidef_upperLeftSubmatrix {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.PosSemidef) :
    (upperLeftSubmatrix X).PosSemidef := hX.submatrix _

/-- `lowerRightSubmatrix` preserves positive semidefiniteness. -/
theorem posSemidef_lowerRightSubmatrix {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.PosSemidef) :
    (lowerRightSubmatrix X).PosSemidef := hX.submatrix _

/-- `interiorSubmatrix` preserves positive semidefiniteness. -/
theorem posSemidef_interiorSubmatrix {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.PosSemidef) :
    (interiorSubmatrix X).PosSemidef := hX.submatrix _

/-- PSD of `upperLeftSubmatrix X` implies PSD of `interiorSubmatrix X`. -/
theorem posSemidef_interiorSubmatrix_of_upperLeftSubmatrix {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    (h : (upperLeftSubmatrix X).PosSemidef) : (interiorSubmatrix X).PosSemidef :=
  posSemidef_lowerRightSubmatrix h

/-- `updateCornerSymm` preserves symmetry. -/
theorem isSymm_updateCornerSymm {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hX : X.IsSymm) (k : ℝ) :
    (updateCornerSymm X k).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, updateCornerSymm_apply]
  split_ifs <;> [rfl; (exfalso; tauto); (exfalso; tauto); exact hX.apply i j]

/-- Repeated symmetric corner updates overwrite the previous corner value. -/
@[simp]
theorem updateCornerSymm_updateCornerSymm {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (k₁ k₂ : ℝ) :
    updateCornerSymm (updateCornerSymm X k₁) k₂ = updateCornerSymm X k₂ := by
  ext i j; simp only [updateCornerSymm_apply]; split_ifs <;> rfl

/-- `upperLeftSubmatrix` is invariant under `updateCornerSymm`. -/
@[simp]
theorem upperLeftSubmatrix_updateCornerSymm {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (k : ℝ) :
    upperLeftSubmatrix (updateCornerSymm X k) = upperLeftSubmatrix X := by
  ext i j; rw [upperLeftSubmatrix_apply, updateCornerSymm_apply]
  exact ite_eq_right_iff.mpr fun h ↦ by
    have := i.isLt; have := j.isLt; rcases h with ⟨_, h1⟩ | ⟨h1, _⟩ <;> (dsimp at h1; omega)

/-- `lowerRightSubmatrix` is invariant under `updateCornerSymm`. -/
@[simp]
theorem lowerRightSubmatrix_updateCornerSymm {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (k : ℝ) :
    lowerRightSubmatrix (updateCornerSymm X k) = lowerRightSubmatrix X := by
  ext i j; rw [lowerRightSubmatrix_apply, updateCornerSymm_apply]
  exact ite_eq_right_iff.mpr fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> (dsimp at h1; omega)

/-- `interiorSubmatrix` is invariant under `updateCornerSymm`. -/
@[simp]
theorem interiorSubmatrix_updateCornerSymm {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (k : ℝ) :
    interiorSubmatrix (updateCornerSymm X k) = interiorSubmatrix X := by
  ext i j; rw [interiorSubmatrix_apply, updateCornerSymm_apply]
  exact ite_eq_right_iff.mpr fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> (dsimp at h1; omega)

/-- Updating the corners of symmetric `X` (`1 ≤ m`) with `X_{1, m}` returns `X`. -/
@[simp]
theorem updateCornerSymm_self {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} (hm : 1 ≤ m)
    (hX : X.IsSymm) : updateCornerSymm X (X ⟨0, hm⟩ ⟨m - 1, by omega⟩) = X := by
  ext i j; rw [updateCornerSymm_apply]; split_ifs with h
  · rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [show i = ⟨0, hm⟩ from Fin.ext hi,
        show j = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    · rw [show i = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega),
        show j = ⟨0, hm⟩ from Fin.ext hj]; exact hX.apply _ _
  · rfl

/-- On `0` to `m - 1` (`1 ≤ m`), `consecutiveSubmatrix` recovers `X` up to `finCongr`. -/
theorem consecutiveSubmatrix_zero_last {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (hm : 1 ≤ m) :
    consecutiveSubmatrix X ⟨0, hm⟩ ⟨m - 1, by omega⟩ (Fin.le_def.mpr (Nat.zero_le _)) =
      X.submatrix (finCongr (by dsimp; omega)) (finCongr (by dsimp; omega)) := by
  ext; simp only [consecutiveSubmatrix_apply, Matrix.submatrix_apply, finCongr_apply, zero_add]; rfl

/-- When `b.val + 1 < m`, `consecutiveSubmatrix X a b hab` is a consecutive submatrix of
`upperLeftSubmatrix X`. -/
theorem consecutiveSubmatrix_eq_consecutiveSubmatrix_upperLeftSubmatrix {m : ℕ}
    (X : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m) (hab : a ≤ b) (hb : b.val + 1 < m) :
    consecutiveSubmatrix X a b hab =
      consecutiveSubmatrix (upperLeftSubmatrix X) ⟨a.val, by have := Fin.le_def.mp hab; omega⟩
        ⟨b.val, by omega⟩ (Fin.le_def.mpr (Fin.le_def.mp hab)) := by
  ext; simp [consecutiveSubmatrix_apply, upperLeftSubmatrix_apply]

/-- When `0 < a.val`, `consecutiveSubmatrix X a b hab` is a consecutive submatrix of
`lowerRightSubmatrix X` up to `finCongr`. -/
theorem consecutiveSubmatrix_eq_consecutiveSubmatrix_lowerRightSubmatrix {m : ℕ}
    (X : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m) (hab : a ≤ b) (ha : 0 < a.val) :
    consecutiveSubmatrix X a b hab =
      (consecutiveSubmatrix (lowerRightSubmatrix X)
        ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by have := b.isLt; omega⟩
        (by rw [Fin.le_def] at hab ⊢; dsimp; omega)).submatrix
        (finCongr (by have := Fin.le_def.mp hab; dsimp; omega))
        (finCongr (by have := Fin.le_def.mp hab; dsimp; omega)) := by
  ext i j; simp only [consecutiveSubmatrix_apply, Matrix.submatrix_apply, lowerRightSubmatrix_apply,
    finCongr_apply, Fin.val_cast]; congr 1 <;> exact Fin.ext (by dsimp; omega)

/-! ### 4. Inner column bases and inner-saturated submatrices -/

/-- Border index set `{0, m - 1}` of `Fin m`. -/
def borderIndices (m : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ i.val = 0 ∨ i.val + 1 = m

/-- Definitional unfolding of `borderIndices`. -/
theorem borderIndices_def (m : ℕ) :
    borderIndices m = Finset.univ.filter fun i ↦ i.val = 0 ∨ i.val + 1 = m := by rfl

/-- Membership characterization for `borderIndices`. -/
@[simp, grind =]
theorem mem_borderIndices {m : ℕ} {i : Fin m} :
    i ∈ borderIndices m ↔ i.val = 0 ∨ i.val + 1 = m := by simp [borderIndices]

/-- Interior index set `{1, …, m - 2}` of `Fin m`. -/
def innerIndices (m : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ 0 < i.val ∧ i.val + 1 < m

/-- Definitional unfolding of `innerIndices`. -/
theorem innerIndices_def (m : ℕ) :
    innerIndices m = Finset.univ.filter fun i ↦ 0 < i.val ∧ i.val + 1 < m := by rfl

/-- Membership characterization for `innerIndices`. -/
@[simp, grind =]
theorem mem_innerIndices {m : ℕ} {i : Fin m} :
    i ∈ innerIndices m ↔ 0 < i.val ∧ i.val + 1 < m := by simp [innerIndices]

private theorem disjoint_borderIndices_innerIndices (m : ℕ) :
    Disjoint (borderIndices m) (innerIndices m) :=
  Finset.disjoint_left.mpr fun _ hb hi ↦ by
    rw [mem_borderIndices] at hb; rw [mem_innerIndices] at hi; omega

theorem borderIndices_union_innerIndices (m : ℕ) :
    borderIndices m ∪ innerIndices m = Finset.univ := by
  ext i; simp only [Finset.mem_union, mem_borderIndices, mem_innerIndices, Finset.mem_univ,
    iff_true]; have := i.isLt; omega

private theorem innerIndices_eq_empty_of_le_two {m : ℕ} (hm : m ≤ 2) : innerIndices m = ∅ := by
  ext i; simp only [mem_innerIndices, Finset.notMem_empty, iff_false]; have := i.isLt; omega

theorem borderIndices_eq_pair {m : ℕ} (hm : 2 ≤ m) :
    borderIndices m = {⟨0, by omega⟩, ⟨m - 1, by omega⟩} := by
  ext i; simp only [mem_borderIndices, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega

private theorem card_borderIndices_of_two_le {m : ℕ} (hm : 2 ≤ m) : #(borderIndices m) = 2 := by
  rw [borderIndices_eq_pair hm, Finset.card_pair]
  intro h; have := congrArg Fin.val h; dsimp at this; omega

private theorem card_innerIndices (m : ℕ) : #(innerIndices m) = m - 2 := by
  rcases le_or_gt m 2 with hm | hm
  · rw [innerIndices_eq_empty_of_le_two hm, Finset.card_empty]; omega
  · have h := Finset.card_union_of_disjoint (disjoint_borderIndices_innerIndices m)
    rw [borderIndices_union_innerIndices, Finset.card_fin,
      card_borderIndices_of_two_le (by omega)] at h; omega

private theorem principalSubmatrix_innerIndices {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    principalSubmatrix X (innerIndices m) =
      (interiorSubmatrix X).submatrix
        (finCongr (card_innerIndices m)) (finCongr (card_innerIndices m)) :=
  principalSubmatrix_eq_submatrix_of_strictMono X (innerIndices m)
    (fun k : Fin (m - 2) ↦ ⟨k.val + 1, by omega⟩) (card_innerIndices m)
    (fun _ ↦ mem_innerIndices.mpr ⟨by dsimp; omega, by dsimp; omega⟩)
    (fun _ _ h ↦ Fin.lt_def.mpr (by have := Fin.lt_def.mp h; dsimp; omega))

/-- Predicate that `J` indexes a maximal linearly independent subset of columns of
`X_{2:(m-1), 2:(m-1)}` (with `J = ∅` when `m ≤ 2`). -/
def IsInnerColBasis {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (J : Finset (Fin m)) : Prop :=
  if m ≤ 2 then J = ∅
  else
    J ⊆ innerIndices m ∧
      LinearIndependent ℝ (fun (j : J) (i : innerIndices m) ↦ X i.1 j.1) ∧
      ∀ k ∈ innerIndices m,
        (fun i : innerIndices m ↦ X i.1 k) ∈
          Submodule.span ℝ (Set.range fun (j : J) (i : innerIndices m) ↦ X i.1 j.1)

/-- Definitional unfolding of `IsInnerColBasis`. -/
theorem isInnerColBasis_def {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (J : Finset (Fin m)) :
    IsInnerColBasis X J =
      if m ≤ 2 then J = ∅
      else
        J ⊆ innerIndices m ∧
          LinearIndependent ℝ (fun (j : J) (i : innerIndices m) ↦ X i.1 j.1) ∧
          ∀ k ∈ innerIndices m,
            (fun i : innerIndices m ↦ X i.1 k) ∈
              Submodule.span ℝ (Set.range fun (j : J) (i : innerIndices m) ↦ X i.1 j.1) := by
  rfl

/-- For `m ≤ 2`, `IsInnerColBasis X J ↔ J = ∅`. -/
@[simp]
theorem isInnerColBasis_of_le_two {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} {J : Finset (Fin m)}
    (hm : m ≤ 2) : IsInnerColBasis X J ↔ J = ∅ := by simp [IsInnerColBasis, hm]

/-- For `3 ≤ m`, `IsInnerColBasis X J` unfolds to interior containment, linear independence, and
spanning of all interior columns. -/
theorem isInnerColBasis_of_three_le {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} {J : Finset (Fin m)}
    (hm : 3 ≤ m) :
    IsInnerColBasis X J ↔
      J ⊆ innerIndices m ∧
        LinearIndependent ℝ (fun (j : J) (i : innerIndices m) ↦ X i.1 j.1) ∧
        ∀ k ∈ innerIndices m,
          (fun i : innerIndices m ↦ X i.1 k) ∈
            Submodule.span ℝ (Set.range fun (j : J) (i : innerIndices m) ↦ X i.1 j.1) := by
  simp [IsInnerColBasis, show ¬ m ≤ 2 by omega]

theorem isInnerColBasis_iff {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} {J : Finset (Fin m)} :
    IsInnerColBasis X J ↔
      J ⊆ innerIndices m ∧
        LinearIndependent ℝ (fun (j : J) (i : innerIndices m) ↦ X i.1 j.1) ∧
        ∀ k ∈ innerIndices m,
          (fun i : innerIndices m ↦ X i.1 k) ∈
            Submodule.span ℝ (Set.range fun (j : J) (i : innerIndices m) ↦ X i.1 j.1) := by
  rcases le_or_gt m 2 with hm | hm
  · rw [isInnerColBasis_of_le_two hm]
    refine ⟨?_, fun ⟨hsub, _, _⟩ ↦
      Finset.subset_empty.mp (innerIndices_eq_empty_of_le_two hm ▸ hsub)⟩
    rintro rfl; refine ⟨Finset.empty_subset _, linearIndependent_empty_type, fun k hk ↦ ?_⟩
    rw [innerIndices_eq_empty_of_le_two hm] at hk; exact False.elim (Finset.notMem_empty k hk)
  · exact isInnerColBasis_of_three_le hm

/-- Equivalence between `IsInnerColBasis` and `Maximal` linearly independent interior column index
sets. -/
theorem isInnerColBasis_iff_maximal {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ} {J : Finset (Fin m)} :
    IsInnerColBasis X J ↔
      Maximal (fun K : Finset (Fin m) ↦
        K ⊆ innerIndices m ∧
          LinearIndependent ℝ (fun (j : K) (i : innerIndices m) ↦ X i.1 j.1)) J := by
  rw [isInnerColBasis_iff]
  let v : Fin m → innerIndices m → ℝ := fun k i ↦ X i.1 k
  refine ⟨fun ⟨hJsub, hJli, hJspan⟩ ↦ ⟨⟨hJsub, hJli⟩, fun K ⟨hKsub, hKli⟩ hJK k hkK ↦ ?_⟩,
    fun ⟨⟨hJsub, hJli⟩, hmax⟩ ↦ ⟨hJsub, hJli, fun k hk ↦ ?_⟩⟩
  · by_contra hkJ
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hJspan k (hKsub hkK))
    let f : K → ℝ := fun x ↦ if hx : x.1 ∈ J then c ⟨x.1, hx⟩ else if x.1 = k then -1 else 0
    have hsum : ∑ x : K, f x • v x.1 = 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : K ↦ x.1 ∈ J)]
      have h1 : (∑ x ∈ Finset.univ.filter (fun x : K ↦ x.1 ∈ J), f x • v x.1) =
          ∑ j : J, c j • v j.1 :=
        Finset.sum_bij (fun x hx ↦ (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : J))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun j _ ↦ ⟨⟨j.1, hJK j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
          (fun x hx ↦ by simp [f, (Finset.mem_filter.mp hx).2])
      have h2 : (∑ x ∈ Finset.univ.filter (fun x : K ↦ x.1 ∉ J), f x • v x.1) = -v k := by
        rw [Finset.sum_eq_single (⟨k, hkK⟩ : K)
          (fun x hx hxk ↦ by
            have hne : x.1 ≠ k := fun hv ↦ hxk (Subtype.ext hv)
            simp [f, (Finset.mem_filter.mp hx).2, hne])
          (fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkJ⟩)))]
        simp [f, hkJ]
      rw [h1, hc, h2, add_neg_cancel]
    have hf0 := Fintype.linearIndependent_iff.mp hKli f hsum ⟨k, hkK⟩; simp [f, hkJ] at hf0
  · by_cases hkJ : k ∈ J
    · exact Submodule.subset_span ⟨⟨k, hkJ⟩, rfl⟩
    · by_contra hnot_span
      let K := insert k J
      have hKli : LinearIndependent ℝ (fun j : K ↦ v j.1) := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hg_split : g ⟨k, Finset.mem_insert_self k J⟩ • v k +
            ∑ j : J, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • v j.1 = 0 := by
          rw [← hg]; symm
          have hf : (Finset.univ : Finset K) = insert (⟨k, Finset.mem_insert_self k J⟩ : K)
              (Finset.univ.filter fun x : K ↦ x.1 ∈ J) := by
            ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
              true_iff]; exact (Finset.mem_insert.mp x.2).imp Subtype.ext id
          rw [hf, Finset.sum_insert (by simp [hkJ])]; congr 1
          exact Finset.sum_bij (fun x hx ↦ (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : J))
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            (fun j _ ↦ ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩) (fun _ _ ↦ rfl)
        have hgk : g ⟨k, Finset.mem_insert_self k J⟩ = 0 := by
          by_contra hne; apply hnot_span; rw [Submodule.mem_span_range_iff_exists_fun ℝ]
          refine ⟨fun j : J ↦ -(g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ /
            g ⟨k, Finset.mem_insert_self k J⟩), ?_⟩
          ext i; apply mul_left_cancel₀ hne
          have hi := congrFun hg_split i
          simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply,
            v] at hi ⊢
          rw [Finset.mul_sum]
          have hmul : ∀ x : J, g ⟨k, Finset.mem_insert_self k J⟩ *
              (-(g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ / g ⟨k, Finset.mem_insert_self k J⟩) *
                X i.1 x.1) = -(g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ * X i.1 x.1) := fun x ↦ by
            field_simp [hne]
          simp_rw [hmul, Finset.sum_neg_distrib]; linarith
        rw [hgk, zero_smul, zero_add] at hg_split
        have hgj := Fintype.linearIndependent_iff.mp hJli
          (fun j : J ↦ g ⟨j.1, Finset.mem_insert_of_mem j.2⟩) hg_split
        intro x; rcases Finset.mem_insert.mp x.2 with hxk | hxJ
        · have hx' : x = ⟨k, Finset.mem_insert_self k J⟩ := Subtype.ext hxk; rw [hx', hgk]
        · exact hgj ⟨x.1, hxJ⟩
      exact hkJ (hmax ⟨Finset.insert_subset_iff.mpr ⟨hk, hJsub⟩, hKli⟩
        (Finset.subset_insert k J) (Finset.mem_insert_self k J))

/-- Every linearly independent subset `K ⊆ innerIndices m` extends to an inner column basis `J`. -/
theorem exists_isInnerColBasis_superset {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ)
    {K : Finset (Fin m)} (hKsub : K ⊆ innerIndices m)
    (hKli : LinearIndependent ℝ (fun (j : K) (i : innerIndices m) ↦ X i.1 j.1)) :
    ∃ J : Finset (Fin m), K ⊆ J ∧ IsInnerColBasis X J := by
  classical
  let S := Finset.univ.filter fun J : Finset (Fin m) ↦
    K ⊆ J ∧ J ⊆ innerIndices m ∧
      LinearIndependent ℝ (fun (j : J) (i : innerIndices m) ↦ X i.1 j.1)
  have hKmem : K ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hKsub, hKli⟩
  obtain ⟨J, hJS, hJmax⟩ := Finset.exists_max_image S Finset.card ⟨K, hKmem⟩
  obtain ⟨hKJ, hJsub, hJli⟩ := (Finset.mem_filter.mp hJS).2
  refine ⟨J, hKJ, isInnerColBasis_iff_maximal.mpr
    ⟨⟨hJsub, hJli⟩, fun J' ⟨hJ'sub, hJ'li⟩ hJJ' ↦ ?_⟩⟩
  exact (Finset.eq_of_subset_of_card_le hJJ'
    (hJmax J' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKJ.trans hJJ', hJ'sub, hJ'li⟩))).symm.le

/-- Every real `m × m` matrix possesses at least one inner column basis. -/
theorem exists_isInnerColBasis {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    ∃ J : Finset (Fin m), IsInnerColBasis X J := by
  obtain ⟨J, -, hJ⟩ :=
    exists_isInnerColBasis_superset X (Finset.empty_subset _) linearIndependent_empty_type
  exact ⟨J, hJ⟩

/-- `IsInnerColBasis` is invariant under symmetric corner updates. -/
@[simp]
theorem isInnerColBasis_updateCornerSymm {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (k : ℝ)
    (J : Finset (Fin m)) : IsInnerColBasis (updateCornerSymm X k) J ↔ IsInnerColBasis X J := by
  have heq : ∀ (i : innerIndices m) (x : Fin m), updateCornerSymm X k i.1 x = X i.1 x := by
    intro ⟨i, hi⟩ x; rw [mem_innerIndices] at hi; dsimp only [updateCornerSymm_apply]
    exact ite_eq_right_iff.mpr fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  simp only [isInnerColBasis_iff, heq]

/-- Predicate that `I` indexes an inner-saturated principal submatrix `X_{I, I}` of `X`. -/
def IsInnerSaturatedIndexSet {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (I : Finset (Fin m)) : Prop :=
  ∃ J : Finset (Fin m), IsInnerColBasis X J ∧ I = borderIndices m ∪ J

/-- Definitional unfolding of `IsInnerSaturatedIndexSet`. -/
theorem isInnerSaturatedIndexSet_def {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) (I : Finset (Fin m)) :
    IsInnerSaturatedIndexSet X I =
      ∃ J : Finset (Fin m), IsInnerColBasis X J ∧ I = borderIndices m ∪ J := by rfl

/-- Quantifier-free characterization of `IsInnerSaturatedIndexSet`. -/
theorem isInnerSaturatedIndexSet_iff {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    {I : Finset (Fin m)} :
    IsInnerSaturatedIndexSet X I ↔
      borderIndices m ⊆ I ∧ IsInnerColBasis X (I ∩ innerIndices m) := by
  refine ⟨?_, fun ⟨hb, hJ⟩ ↦ ⟨I ∩ innerIndices m, hJ, ?_⟩⟩
  · rintro ⟨J, hJ, rfl⟩
    have hdisj := Finset.disjoint_iff_inter_eq_empty.mp (disjoint_borderIndices_innerIndices m)
    have hJi := Finset.inter_eq_left.mpr (isInnerColBasis_iff.mp hJ).1
    rw [Finset.union_inter_distrib_right, hdisj, hJi, Finset.empty_union]
    exact ⟨Finset.subset_union_left, hJ⟩
  · ext x; simp only [Finset.mem_union, Finset.mem_inter]
    refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun hbx ↦ hb hbx) (fun hix ↦ hix.1)⟩
    rcases Finset.mem_union.mp (borderIndices_union_innerIndices m ▸ Finset.mem_univ x) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩

/-- Every real `m × m` matrix has at least one inner-saturated index set. -/
theorem exists_isInnerSaturatedIndexSet {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ) :
    ∃ I : Finset (Fin m), IsInnerSaturatedIndexSet X I := by
  obtain ⟨J, hJ⟩ := exists_isInnerColBasis X; exact ⟨borderIndices m ∪ J, J, hJ, rfl⟩

/-- When `m ≤ 2`, the unique inner-saturated index set of `X` is `Finset.univ`. -/
@[simp]
theorem isInnerSaturatedIndexSet_of_le_two {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    {I : Finset (Fin m)} (hm : m ≤ 2) : IsInnerSaturatedIndexSet X I ↔ I = Finset.univ := by
  have hb : borderIndices m = Finset.univ := by
    rw [← borderIndices_union_innerIndices m, innerIndices_eq_empty_of_le_two hm,
      Finset.union_empty]
  simp [IsInnerSaturatedIndexSet, isInnerColBasis_of_le_two hm, hb]

/-- `IsInnerSaturatedIndexSet` is invariant under symmetric corner updates. -/
@[simp]
theorem isInnerSaturatedIndexSet_updateCornerSymm {m : ℕ} (X : Matrix (Fin m) (Fin m) ℝ)
    (k : ℝ) (I : Finset (Fin m)) :
    IsInnerSaturatedIndexSet (updateCornerSymm X k) I ↔ IsInnerSaturatedIndexSet X I := by
  simp [IsInnerSaturatedIndexSet]

theorem isInnerSaturatedIndexSet_submatrix_finCongr {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (X : Matrix (Fin m₂) (Fin m₂) ℝ) (I : Finset (Fin m₁)) :
    IsInnerSaturatedIndexSet (X.submatrix (finCongr h) (finCongr h)) I ↔
      IsInnerSaturatedIndexSet X (I.map (finCongr h).toEmbedding) := by
  subst h; have hmap : I.map (finCongr rfl).toEmbedding = I := by ext x; simp
  rw [hmap]; rfl

theorem two_le_card_of_borderIndices_subset {m : ℕ} {I : Finset (Fin m)} (hm : 2 ≤ m)
    (hb : borderIndices m ⊆ I) : 2 ≤ #I :=
  card_borderIndices_of_two_le hm ▸ Finset.card_le_card hb

/-- When `2 ≤ m`, every inner-saturated index set `I` satisfies `2 ≤ #I`. -/
theorem two_le_card_of_isInnerSaturatedIndexSet {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    {I : Finset (Fin m)} (hm : 2 ≤ m) (hI : IsInnerSaturatedIndexSet X I) : 2 ≤ #I :=
  two_le_card_of_borderIndices_subset hm (isInnerSaturatedIndexSet_iff.mp hI).1

theorem card_inter_innerIndices_of_borderIndices_subset {m : ℕ} {I : Finset (Fin m)}
    (hm : 2 ≤ m) (hb : borderIndices m ⊆ I) : #(I ∩ innerIndices m) = #I - 2 := by
  have hpart : borderIndices m ∪ (I ∩ innerIndices m) = I := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    refine ⟨fun h ↦ h.elim (fun hbx ↦ hb hbx) (fun hix ↦ hix.1), fun hx ↦ ?_⟩
    rcases Finset.mem_union.mp (borderIndices_union_innerIndices m ▸ Finset.mem_univ x) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have hdisj : Disjoint (borderIndices m) (I ∩ innerIndices m) :=
    (disjoint_borderIndices_innerIndices m).mono_right Finset.inter_subset_right
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hpart, card_borderIndices_of_two_le hm] at hc; omega

theorem orderEmbOfFin_border_eq {m : ℕ} {I : Finset (Fin m)} (hm : 2 ≤ m)
    (hb : borderIndices m ⊆ I) :
    let hJ := card_inter_innerIndices_of_borderIndices_subset hm hb
    ∀ r : Fin #I,
      I.orderEmbOfFin rfl r =
        if hr0 : r.val = 0 then ⟨0, by omega⟩
        else if hr1 : r.val + 1 = #I then ⟨m - 1, by omega⟩
        else (I ∩ innerIndices m).orderEmbOfFin rfl ⟨r.val - 1, by omega⟩ := by
  intro hJ
  have hcardI := two_le_card_of_borderIndices_subset hm hb
  let f : Fin #I → Fin m := fun r ↦
    if hr0 : r.val = 0 then ⟨0, by omega⟩
    else if hr1 : r.val + 1 = #I then ⟨m - 1, by omega⟩
    else (I ∩ innerIndices m).orderEmbOfFin rfl ⟨r.val - 1, by omega⟩
  have hf_mem : ∀ r, f r ∈ I := fun r ↦ by
    dsimp only [f]; split_ifs
    · exact hb (by simp)
    · exact hb (by simp; omega)
    · exact (Finset.mem_inter.mp (Finset.orderEmbOfFin_mem (I ∩ innerIndices m) rfl _)).1
  have hf_mono : StrictMono f := fun a b hab ↦ by
    have hab' := Fin.lt_def.mp hab; dsimp only [f]; split_ifs with ha0 ha1 hb0 hb1
    · omega
    · exact Fin.lt_def.mpr (by dsimp; omega)
    · exact Fin.lt_def.mpr (mem_innerIndices.mp (Finset.mem_inter.mp
        (Finset.orderEmbOfFin_mem (I ∩ innerIndices m) rfl ⟨b.val - 1, by omega⟩)).2).1
    · omega
    · omega
    · omega
    · omega
    · have hlt := (mem_innerIndices.mp (Finset.mem_inter.mp
        (Finset.orderEmbOfFin_mem (I ∩ innerIndices m) rfl ⟨a.val - 1, by omega⟩)).2).2
      exact Fin.lt_def.mpr (by dsimp; omega)
    · exact ((I ∩ innerIndices m).orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (by dsimp; omega))
  exact fun r ↦ (congrFun (Finset.orderEmbOfFin_unique (rfl : #I = #I) hf_mem hf_mono) r).symm

private theorem val_orderEmbOfFin_eq_zero_iff {m : ℕ} {I : Finset (Fin m)} (hm : 2 ≤ m)
    (hb : borderIndices m ⊆ I) (r : Fin #I) :
    (I.orderEmbOfFin rfl r).val = 0 ↔ r.val = 0 := by
  have hJ := card_inter_innerIndices_of_borderIndices_subset hm hb
  rw [orderEmbOfFin_border_eq hm hb r]; split_ifs with hr0 hr1
  · simp [hr0]
  · simp only [hr0, iff_false]; dsimp; omega
  · simp only [hr0, iff_false]
    have hmem := Finset.orderEmbOfFin_mem (I ∩ innerIndices m) rfl ⟨r.val - 1, by omega⟩
    have := (mem_innerIndices.mp (Finset.mem_inter.mp hmem).2).1; omega

private theorem val_orderEmbOfFin_succ_eq_iff {m : ℕ} {I : Finset (Fin m)} (hm : 2 ≤ m)
    (hb : borderIndices m ⊆ I) (r : Fin #I) :
    (I.orderEmbOfFin rfl r).val + 1 = m ↔ r.val + 1 = #I := by
  have hJ := card_inter_innerIndices_of_borderIndices_subset hm hb
  rw [orderEmbOfFin_border_eq hm hb r]; split_ifs with hr0 hr1
  · have := two_le_card_of_borderIndices_subset hm hb; dsimp; omega
  · dsimp; omega
  · simp only [hr1, iff_false]
    have hmem := Finset.orderEmbOfFin_mem (I ∩ innerIndices m) rfl ⟨r.val - 1, by omega⟩
    have := (mem_innerIndices.mp (Finset.mem_inter.mp hmem).2).2; omega

theorem principalSubmatrix_updateCornerSymm_of_borderIndices_subset {m : ℕ}
    (X : Matrix (Fin m) (Fin m) ℝ) (k : ℝ) {I : Finset (Fin m)} (hm : 2 ≤ m)
    (hb : borderIndices m ⊆ I) :
    principalSubmatrix (updateCornerSymm X k) I = updateCornerSymm (principalSubmatrix X I) k := by
  ext r s; simp only [principalSubmatrix_apply, updateCornerSymm_apply,
    val_orderEmbOfFin_eq_zero_iff hm hb, val_orderEmbOfFin_succ_eq_iff hm hb]

/-- When `2 ≤ m` and `IsInnerSaturatedIndexSet X I`, `principalSubmatrix _ I` commutes with
`updateCornerSymm`. -/
theorem principalSubmatrix_updateCornerSymm_of_isInnerSaturatedIndexSet {m : ℕ}
    (X : Matrix (Fin m) (Fin m) ℝ) (k : ℝ) {I : Finset (Fin m)} (hm : 2 ≤ m)
    (hI : IsInnerSaturatedIndexSet X I) :
    principalSubmatrix (updateCornerSymm X k) I = updateCornerSymm (principalSubmatrix X I) k :=
  principalSubmatrix_updateCornerSymm_of_borderIndices_subset X k hm
    (isInnerSaturatedIndexSet_iff.mp hI).1

theorem principalSubmatrix_apply_zero_last_of_borderIndices_subset {m : ℕ}
    (X : Matrix (Fin m) (Fin m) ℝ) {I : Finset (Fin m)} (hm : 2 ≤ m)
    (hb : borderIndices m ⊆ I) :
    principalSubmatrix X I
      ⟨0, by have := two_le_card_of_borderIndices_subset hm hb; omega⟩
      ⟨#I - 1, by have := two_le_card_of_borderIndices_subset hm hb; omega⟩ =
      X ⟨0, by omega⟩ ⟨m - 1, by omega⟩ := by
  have hcardI := two_le_card_of_borderIndices_subset hm hb
  have h0 := orderEmbOfFin_border_eq hm hb ⟨0, by omega⟩
  have h1 := orderEmbOfFin_border_eq hm hb ⟨#I - 1, by omega⟩
  simp only [↓reduceDIte] at h0
  simp only [show ¬ (#I - 1 = 0) by omega, show #I - 1 + 1 = #I by omega, ↓reduceDIte] at h1
  simp only [principalSubmatrix_apply, h0, h1]

theorem interiorSubmatrix_principalSubmatrix_of_borderIndices_subset {m : ℕ}
    (X : Matrix (Fin m) (Fin m) ℝ) {I : Finset (Fin m)} (hm : 2 ≤ m)
    (hb : borderIndices m ⊆ I) :
    interiorSubmatrix (principalSubmatrix X I) =
      (principalSubmatrix X (I ∩ innerIndices m)).submatrix
        (finCongr (card_inter_innerIndices_of_borderIndices_subset hm hb).symm)
        (finCongr (card_inter_innerIndices_of_borderIndices_subset hm hb).symm) := by
  ext i j
  have hi := orderEmbOfFin_border_eq hm hb ⟨i.val + 1, by omega⟩
  have hj := orderEmbOfFin_border_eq hm hb ⟨j.val + 1, by omega⟩
  simp only [show ¬ (i.val + 1 = 0) by omega, show ¬ (i.val + 1 + 1 = #I) by omega,
    ↓reduceDIte] at hi
  simp only [show ¬ (j.val + 1 = 0) by omega, show ¬ (j.val + 1 + 1 = #I) by omega,
    ↓reduceDIte] at hj
  simp only [interiorSubmatrix_apply, principalSubmatrix_apply, Matrix.submatrix_apply, hi, hj]; rfl

theorem posSemidef_upperLeftSubmatrix_principalSubmatrix {m : ℕ}
    {X : Matrix (Fin m) (Fin m) ℝ} {I : Finset (Fin m)} (hm : 2 ≤ m)
    (hb : borderIndices m ⊆ I) (h1 : (upperLeftSubmatrix X).PosSemidef) :
    (upperLeftSubmatrix (principalSubmatrix X I)).PosSemidef := by
  have hlt : ∀ k : Fin (#I - 1), (I.orderEmbOfFin rfl ⟨k.val, by omega⟩).val < m - 1 := fun k ↦ by
    have hne : (I.orderEmbOfFin rfl ⟨k.val, by omega⟩).val + 1 ≠ m := by
      rw [ne_eq, val_orderEmbOfFin_succ_eq_iff hm hb]; dsimp; omega
    have := (I.orderEmbOfFin rfl ⟨k.val, by omega⟩).isLt; omega
  have hsub : upperLeftSubmatrix (principalSubmatrix X I) = (upperLeftSubmatrix X).submatrix
      (fun k ↦ ⟨(I.orderEmbOfFin rfl ⟨k.val, by omega⟩).val, hlt k⟩)
      (fun k ↦ ⟨(I.orderEmbOfFin rfl ⟨k.val, by omega⟩).val, hlt k⟩) := by ext; rfl
  exact hsub ▸ h1.submatrix _

theorem posSemidef_lowerRightSubmatrix_principalSubmatrix {m : ℕ}
    {X : Matrix (Fin m) (Fin m) ℝ} {I : Finset (Fin m)} (hm : 2 ≤ m)
    (hb : borderIndices m ⊆ I) (h2 : (lowerRightSubmatrix X).PosSemidef) :
    (lowerRightSubmatrix (principalSubmatrix X I)).PosSemidef := by
  have hpos : ∀ k : Fin (#I - 1), 0 < (I.orderEmbOfFin rfl ⟨k.val + 1, by omega⟩).val := fun k ↦ by
    have hne : (I.orderEmbOfFin rfl ⟨k.val + 1, by omega⟩).val ≠ 0 := by
      rw [ne_eq, val_orderEmbOfFin_eq_zero_iff hm hb]; dsimp; omega
    omega
  have hsub : lowerRightSubmatrix (principalSubmatrix X I) = (lowerRightSubmatrix X).submatrix
      (fun k ↦ ⟨(I.orderEmbOfFin rfl ⟨k.val + 1, by omega⟩).val - 1, by
        have := (I.orderEmbOfFin rfl ⟨k.val + 1, by omega⟩).isLt; omega⟩)
      (fun k ↦ ⟨(I.orderEmbOfFin rfl ⟨k.val + 1, by omega⟩).val - 1, by
        have := (I.orderEmbOfFin rfl ⟨k.val + 1, by omega⟩).isLt; omega⟩) := by
    ext i j; simp only [lowerRightSubmatrix_apply, principalSubmatrix_apply, Matrix.submatrix_apply]
    congr 1 <;> exact Fin.ext (by have := hpos i; have := hpos j; dsimp; omega)
  exact hsub ▸ h2.submatrix _

/-- Invertibility of `principalSubmatrix X K` (`K ⊆ innerIndices m`) implies linear independence of
the interior columns indexed by `K`. -/
theorem linearIndependent_of_isUnit_principalSubmatrix {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    {K : Finset (Fin m)} (hK : K ⊆ innerIndices m) (hu : IsUnit (principalSubmatrix X K)) :
    LinearIndependent ℝ (fun (j : K) (i : innerIndices m) ↦ X i.1 j.1) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  let e : Fin #K ≃ K := (K.orderIsoOfFin rfl).toEquiv
  have hmul : (principalSubmatrix X K) *ᵥ (c ∘ e) = 0 := by
    ext r; have hr := congrFun hc ⟨(e r).1, hK (e r).2⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← hr]
    exact Finset.sum_bij (fun s _ ↦ e s) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun j _ ↦ ⟨e.symm j, Finset.mem_univ _, e.apply_symm_apply j⟩) (fun _ _ ↦ mul_comm _ _)
  have hce : c ∘ e = 0 := Matrix.mulVec_injective_of_isUnit hu (by rw [hmul, Matrix.mulVec_zero])
  exact fun j ↦ by simpa [e] using congrFun hce (e.symm j)

/-- For symmetric `X` and `IsInnerColBasis X J`, `principalSubmatrix X J` is invertible. -/
theorem isUnit_principalSubmatrix_of_isInnerColBasis {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    {J : Finset (Fin m)} (hX : X.IsSymm) (hJ : IsInnerColBasis X J) :
    IsUnit (principalSubmatrix X J) := by
  obtain ⟨hJsub, hJli, hJspan⟩ := isInnerColBasis_iff.mp hJ
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro w₁ w₂ hw
  suffices h0 : ∀ w : Fin #J → ℝ, (principalSubmatrix X J) *ᵥ w = 0 → w = 0 from
    sub_eq_zero.mp (h0 (w₁ - w₂) (by rw [Matrix.mulVec_sub, hw, sub_self]))
  intro w hw0
  let e : Fin #J ≃ J := (J.orderIsoOfFin rfl).toEquiv
  have hrow : ∀ s : J, ∑ r : J, X s.1 r.1 * w (e.symm r) = 0 := fun s ↦ by
    have hs := congrFun hw0 (e.symm s)
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hs; rw [← hs]
    refine Finset.sum_bij (fun r _ ↦ e.symm r) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun k _ ↦ ⟨e k, Finset.mem_univ _, e.symm_apply_apply k⟩) fun r _ ↦ ?_
    have he1 : J.orderEmbOfFin rfl (e.symm s) = s.1 := congrArg Subtype.val (e.apply_symm_apply s)
    have he2 : J.orderEmbOfFin rfl (e.symm r) = r.1 := congrArg Subtype.val (e.apply_symm_apply r)
    rw [principalSubmatrix_apply, he1, he2]
  have hlin : ∑ r : J, w (e.symm r) • (fun i : innerIndices m ↦ X i.1 r.1) = 0 := by
    ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hJspan i.1 i.2)
    have hci : ∀ r : J, X i.1 r.1 = ∑ s : J, c s * X s.1 r.1 := fun r ↦ by
      rw [hX.apply r.1 i.1]
      have hr := congrFun hc ⟨r.1, hJsub r.2⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hr
      rw [← hr]; exact Finset.sum_congr rfl fun s _ ↦ by rw [hX.apply s.1 r.1]
    calc
      ∑ r : J, w (e.symm r) * X i.1 r.1
          = ∑ r : J, ∑ s : J, c s * (X s.1 r.1 * w (e.symm r)) :=
            Finset.sum_congr rfl fun r _ ↦ by
              rw [hci r, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ s : J, c s * ∑ r : J, X s.1 r.1 * w (e.symm r) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      _ = 0 := Finset.sum_eq_zero fun s _ ↦ by rw [hrow s, mul_zero]
  have hw_zero := Fintype.linearIndependent_iff.mp hJli (fun r : J ↦ w (e.symm r)) hlin
  ext k; simpa using hw_zero (e k)

/-- For symmetric `X` and `IsInnerColBasis X J`, `(principalSubmatrix X J).det ≠ 0`. -/
theorem det_principalSubmatrix_ne_zero_of_isInnerColBasis {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    {J : Finset (Fin m)} (hX : X.IsSymm) (hJ : IsInnerColBasis X J) :
    (principalSubmatrix X J).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_principalSubmatrix_of_isInnerColBasis hX hJ)).ne_zero

/-- When `X` is symmetric, `IsInnerColBasis X J`, and `interiorSubmatrix X` is PSD,
`principalSubmatrix X J` is PD. -/
theorem posDef_principalSubmatrix_of_isInnerColBasis {m : ℕ} {X : Matrix (Fin m) (Fin m) ℝ}
    {J : Finset (Fin m)} (hX : X.IsSymm) (hJ : IsInnerColBasis X J)
    (hA : (interiorSubmatrix X).PosSemidef) : (principalSubmatrix X J).PosDef := by
  obtain ⟨L, hL⟩ := exists_map_orderEmbOfFin_eq_of_subset (isInnerColBasis_iff.mp hJ).1
  have hpsd_in : (principalSubmatrix X (innerIndices m)).PosSemidef := by
    rw [principalSubmatrix_innerIndices]; exact hA.submatrix _
  have hpsd_map := (Matrix.posSemidef_submatrix_equiv _).mp
    (principalSubmatrix_principalSubmatrix X (innerIndices m) L ▸
      posSemidef_principalSubmatrix hpsd_in L)
  rw [hL] at hpsd_map
  exact hpsd_map.posDef_iff_isUnit.mpr (isUnit_principalSubmatrix_of_isInnerColBasis hX hJ)

/-- When `2 ≤ m`, `X` is symmetric, `IsInnerSaturatedIndexSet X I`, and `interiorSubmatrix X` is
PSD, `interiorSubmatrix (principalSubmatrix X I)` is PD. -/
theorem posDef_interiorSubmatrix_principalSubmatrix_of_isInnerSaturatedIndexSet {m : ℕ}
    {X : Matrix (Fin m) (Fin m) ℝ} {I : Finset (Fin m)} (hm : 2 ≤ m) (hX : X.IsSymm)
    (hI : IsInnerSaturatedIndexSet X I) (hA : (interiorSubmatrix X).PosSemidef) :
    (interiorSubmatrix (principalSubmatrix X I)).PosDef := by
  obtain ⟨hb, hJ⟩ := isInnerSaturatedIndexSet_iff.mp hI
  rw [interiorSubmatrix_principalSubmatrix_of_borderIndices_subset X hm hb]
  exact (posDef_principalSubmatrix_of_isInnerColBasis hX hJ hA).submatrix (Equiv.injective _)

/-- When `interiorSubmatrix X` is invertible, the unique inner-saturated index set is `Finset.univ`.
-/
theorem isInnerSaturatedIndexSet_iff_eq_univ_of_isUnit_interiorSubmatrix {m : ℕ}
    {X : Matrix (Fin m) (Fin m) ℝ} {I : Finset (Fin m)} (hu : IsUnit (interiorSubmatrix X)) :
    IsInnerSaturatedIndexSet X I ↔ I = Finset.univ := by
  have hu_in : IsUnit (principalSubmatrix X (innerIndices m)) := by
    rw [principalSubmatrix_innerIndices, Matrix.isUnit_iff_isUnit_det,
      Matrix.det_submatrix_equiv_self, ← Matrix.isUnit_iff_isUnit_det]; exact hu
  have hli := linearIndependent_of_isUnit_principalSubmatrix le_rfl hu_in
  have hbasis : ∀ J, IsInnerColBasis X J ↔ J = innerIndices m := fun J ↦ by
    rw [isInnerColBasis_iff_maximal]
    exact ⟨fun ⟨⟨hsub, _⟩, hmax⟩ ↦ le_antisymm hsub (hmax ⟨le_rfl, hli⟩ hsub),
      by rintro rfl; exact ⟨⟨le_rfl, hli⟩, fun _ ⟨hsub, _⟩ _ ↦ hsub⟩⟩
  simp [IsInnerSaturatedIndexSet, hbasis, borderIndices_union_innerIndices]

/-! ### 5. Benchmark examples and indefinite mixed-sign remark -/

/-- For a `3 × 3` matrix `X`, the unique inner-saturated index set is `{0, 2}` if `X 1 1 = 0` and
`Finset.univ` otherwise. -/
theorem isInnerSaturatedIndexSet_fin3_iff (X : Matrix (Fin 3) (Fin 3) ℝ) (I : Finset (Fin 3)) :
    IsInnerSaturatedIndexSet X I ↔ I = if X 1 1 = 0 then {0, 2} else Finset.univ := by
  have hborder : borderIndices 3 = {0, 2} := by ext i; fin_cases i <;> decide
  have hinner : innerIndices 3 = {1} := by ext i; fin_cases i <;> decide
  by_cases h0 : X 1 1 = 0
  · simp only [h0, ↓reduceIte, IsInnerSaturatedIndexSet, hborder]
    have hbasis : ∀ J : Finset (Fin 3), IsInnerColBasis X J ↔ J = ∅ := fun J ↦ by
      rw [isInnerColBasis_of_three_le (by omega), hinner]
      refine ⟨fun ⟨hsub, hli, _⟩ ↦ ?_, ?_⟩
      · by_contra hne
        obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hc : ∑ x : J, (1 : ℝ) • (fun i : innerIndices 3 ↦ X i.1 x.1) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            ext ⟨i, hi⟩
            simp [Finset.mem_singleton.mp (hinner ▸ hi), Finset.mem_singleton.mp (hsub x.2), h0]
        exact one_ne_zero (Fintype.linearIndependent_iff.mp hli (fun _ ↦ 1) hc ⟨j, hj⟩)
      · rintro rfl; refine ⟨Finset.empty_subset _, linearIndependent_empty_type, fun k hk ↦ ?_⟩
        have hz : (fun i : innerIndices 3 ↦ X i.1 k) = 0 := by
          ext ⟨i, hi⟩; simp [Finset.mem_singleton.mp (hinner ▸ hi), Finset.mem_singleton.mp hk, h0]
        exact hz ▸ Submodule.zero_mem _
    simp [hbasis]
  · simp only [h0, ↓reduceIte]
    refine isInnerSaturatedIndexSet_iff_eq_univ_of_isUnit_interiorSubmatrix ?_
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (interiorSubmatrix X).det = X 1 1 := by rw [Matrix.det_fin_one]; rfl
    exact hdet ▸ IsUnit.mk0 _ h0

/-- The `4 × 4` symmetric Hankel matrix `X_{i, j} = i + j + 1`. -/
def example1Matrix : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ (i.val + j.val + 1 : ℝ)

/-- Definitional unfolding of `example1Matrix`. -/
theorem example1Matrix_def :
    example1Matrix = Matrix.of fun i j : Fin 4 ↦ (i.val + j.val + 1 : ℝ) := by rfl

/-- Entrywise evaluation of `example1Matrix`. -/
@[simp, grind =]
theorem example1Matrix_apply (i j : Fin 4) : example1Matrix i j = (i.val + j.val + 1 : ℝ) := by
  rfl

/-- `example1Matrix` is symmetric. -/
theorem isSymm_example1Matrix : example1Matrix.IsSymm := by ext i j; simp [add_comm]

/-- `example1Matrix` is the unique inner-saturated submatrix of itself. -/
theorem isInnerSaturatedIndexSet_example1Matrix_iff (I : Finset (Fin 4)) :
    IsInnerSaturatedIndexSet example1Matrix I ↔ I = Finset.univ := by
  refine isInnerSaturatedIndexSet_iff_eq_univ_of_isUnit_interiorSubmatrix ?_
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (interiorSubmatrix example1Matrix).det = -1 := by
    rw [Matrix.det_fin_two]; norm_num [interiorSubmatrix_apply, example1Matrix_apply]
  rw [hdet]; norm_num

/-- The `5 × 5` symmetric Hankel matrix `X_{i, j} = i + j + 1`. -/
def example2Matrix : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦ (i.val + j.val + 1 : ℝ)

/-- Definitional unfolding of `example2Matrix`. -/
theorem example2Matrix_def :
    example2Matrix = Matrix.of fun i j : Fin 5 ↦ (i.val + j.val + 1 : ℝ) := by rfl

/-- Entrywise evaluation of `example2Matrix`. -/
@[simp, grind =]
theorem example2Matrix_apply (i j : Fin 5) : example2Matrix i j = (i.val + j.val + 1 : ℝ) := by
  rfl

/-- `example2Matrix` is symmetric. -/
theorem isSymm_example2Matrix : example2Matrix.IsSymm := by ext i j; simp [add_comm]

private theorem det_principalSubmatrix_of_strictMono {m k : ℕ} (X : Matrix (Fin m) (Fin m) ℝ)
    (I : Finset (Fin m)) (f : Fin k → Fin m) (hcard : #I = k) (hmem : ∀ x, f x ∈ I)
    (hmono : StrictMono f) : (principalSubmatrix X I).det = (X.submatrix f f).det := by
  rw [principalSubmatrix_eq_submatrix_of_strictMono X I f hcard hmem hmono,
    Matrix.det_submatrix_equiv_self]

/-- `example2Matrix` has exactly three inner-saturated index sets: `{0, 1, 2, 4}`, `{0, 1, 3, 4}`,
and `{0, 2, 3, 4}`. -/
theorem isInnerSaturatedIndexSet_example2Matrix_iff (I : Finset (Fin 5)) :
    IsInnerSaturatedIndexSet example2Matrix I ↔
      I = {0, 1, 2, 4} ∨ I = {0, 1, 3, 4} ∨ I = {0, 2, 3, 4} := by
  have hborder : borderIndices 5 = {0, 4} := by ext i; fin_cases i <;> decide
  have hinner : innerIndices 5 = {1, 2, 3} := by ext i; fin_cases i <;> decide
  let P : Finset (Fin 5) → Prop := fun K ↦ K ⊆ innerIndices 5 ∧
    LinearIndependent ℝ (fun (j : K) (i : innerIndices 5) ↦ example2Matrix i.1 j.1)
  have hpair : ∀ (a b : Fin 5), a < b → a ∈ innerIndices 5 → b ∈ innerIndices 5 →
      example2Matrix a a * example2Matrix b b - example2Matrix a b * example2Matrix b a ≠ 0 →
      P {a, b} := fun a b hab ha hb hdet ↦ by
    refine ⟨Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩,
      linearIndependent_of_isUnit_principalSubmatrix
        (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩) ?_⟩
    rw [Matrix.isUnit_iff_isUnit_det, det_principalSubmatrix_of_strictMono example2Matrix {a, b}
      ![a, b] (Finset.card_pair hab.ne) (fun i ↦ by fin_cases i <;> simp)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all), Matrix.det_fin_two]
    exact IsUnit.mk0 _ hdet
  have hP12 : P {1, 2} := hpair 1 2 (by decide) (by decide) (by decide) (by norm_num)
  have hP13 : P {1, 3} := hpair 1 3 (by decide) (by decide) (by decide) (by norm_num)
  have hP23 : P {2, 3} := hpair 2 3 (by decide) (by decide) (by decide) (by norm_num)
  have hnot123 : ¬ P {1, 2, 3} := by
    rintro ⟨-, hli⟩; rw [Fintype.linearIndependent_iff] at hli
    let c : ({1, 2, 3} : Finset (Fin 5)) → ℝ :=
      fun j ↦ if j.1 = 1 then 1 else if j.1 = 2 then -2 else 1
    have hc : ∑ x : ({1, 2, 3} : Finset (Fin 5)),
        c x • (fun i : innerIndices 5 ↦ example2Matrix i.1 x.1) = 0 := by
      ext ⟨i, _⟩; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_coe_sort ({1, 2, 3} : Finset (Fin 5))
        (fun x ↦ (if x = 1 then 1 else if x = 2 then -2 else 1) * example2Matrix i x)]
      simp only [Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2, 3} : Finset (Fin 5))),
        Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3} : Finset (Fin 5))),
        Finset.sum_singleton, show ¬ ((2 : Fin 5) = 1) by decide,
        show ¬ ((3 : Fin 5) = 1) by decide, show ¬ ((3 : Fin 5) = 2) by decide, ↓reduceIte,
        example2Matrix_apply]
      norm_num; ring
    have := hli c hc ⟨1, by decide⟩; simp [c] at this
  have hpow : ∀ J ∈ ({1, 2, 3} : Finset (Fin 5)).powerset,
      J = {1, 2, 3} ∨ (J = {1, 2} ∨ J = {1, 3} ∨ J = {2, 3}) ∨ J ⊂ {1, 2} ∨ J ⊂ {1, 3} := by
    decide
  have hbasis : ∀ J : Finset (Fin 5),
      IsInnerColBasis example2Matrix J ↔ J = {1, 2} ∨ J = {1, 3} ∨ J = {2, 3} := fun J ↦ by
    rw [isInnerColBasis_iff_maximal]
    refine ⟨fun ⟨hPJ, hmax⟩ ↦ ?_, ?_⟩
    · rcases hpow J (Finset.mem_powerset.mpr (hinner ▸ hPJ.1)) with
        rfl | h2eq | hss12 | hss13
      · exact False.elim (hnot123 hPJ)
      · exact h2eq
      · exact False.elim (hss12.not_subset (hmax hP12 hss12.subset))
      · exact False.elim (hss13.not_subset (hmax hP13 hss13.subset))
    · have hmax_pair : ∀ (a b c : Fin 5), ({a, b, c} : Finset (Fin 5)) = {1, 2, 3} →
          P {a, b} → Maximal P {a, b} := fun a b c habc hPab ↦
        ⟨hPab, fun K hPK hsubK x hxK ↦ by
          by_contra hnot
          have hxabc : x ∈ ({a, b, c} : Finset (Fin 5)) := habc.symm ▸ hinner ▸ hPK.1 hxK
          have hxc : x = c := by
            rcases Finset.mem_insert.mp hxabc with rfl | hx'
            · exact False.elim (hnot (by simp))
            · rcases Finset.mem_insert.mp hx' with rfl | hx'' <;>
                [exact False.elim (hnot (by simp)); exact Finset.mem_singleton.mp hx'']
          have hKeq : K = {1, 2, 3} := Finset.Subset.antisymm (hinner ▸ hPK.1) (habc ▸ fun y hy ↦ by
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact hsubK (by simp)
            · rcases Finset.mem_insert.mp hy' with rfl | hy'' <;>
                [exact hsubK (by simp); exact Finset.mem_singleton.mp hy'' ▸ hxc ▸ hxK])
          exact hnot123 (hKeq ▸ hPK)⟩
      rintro (rfl | rfl | rfl)
      · exact hmax_pair 1 2 3 rfl hP12
      · exact hmax_pair 1 3 2 (by decide) hP13
      · exact hmax_pair 2 3 1 (by decide) hP23
  rw [IsInnerSaturatedIndexSet]
  refine ⟨fun ⟨J, hJ, hIJ⟩ ↦ ?_, ?_⟩
  · subst hIJ; rw [hborder]
    rcases (hbasis J).mp hJ with rfl | rfl | rfl <;> [left; (right; left); (right; right)] <;>
      decide
  · rintro (rfl | rfl | rfl)
    · exact ⟨{1, 2}, (hbasis {1, 2}).mpr (Or.inl rfl), by rw [hborder]; decide⟩
    · exact ⟨{1, 3}, (hbasis {1, 3}).mpr (Or.inr (Or.inl rfl)), by rw [hborder]; decide⟩
    · exact ⟨{2, 3}, (hbasis {2, 3}).mpr (Or.inr (Or.inr rfl)), by rw [hborder]; decide⟩

/-- Symmetric `4 × 4` indefinite matrix exhibiting inner-saturated submatrices with determinants
`1 > 0` and `-5 < 0`. -/
def remarkIndefiniteMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 3, 0; 0, 1, 2, 0; 3, 2, 4, 0; 0, 0, 0, 1]

/-- Definitional unfolding of `remarkIndefiniteMatrix`. -/
theorem remarkIndefiniteMatrix_def :
    remarkIndefiniteMatrix = !![1, 0, 3, 0; 0, 1, 2, 0; 3, 2, 4, 0; 0, 0, 0, 1] := by rfl

/-- `remarkIndefiniteMatrix` is symmetric. -/
theorem isSymm_remarkIndefiniteMatrix : remarkIndefiniteMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Witness that an indefinite symmetric matrix can simultaneously possess inner-saturated
submatrices of strictly positive and strictly negative determinant. -/
theorem exists_isSymm_innerSaturated_det_pos_and_det_neg :
    ∃ (X : Matrix (Fin 4) (Fin 4) ℝ) (I₁ I₂ : Finset (Fin 4)),
      X.IsSymm ∧ IsInnerSaturatedIndexSet X I₁ ∧ IsInnerSaturatedIndexSet X I₂ ∧
        0 < (principalSubmatrix X I₁).det ∧ (principalSubmatrix X I₂).det < 0 := by
  have hsingle : ∀ (j : Fin 4) (c₁ c₂ : ℝ), j ∈ innerIndices 4 →
      remarkIndefiniteMatrix j j ≠ 0 →
      (∀ i : Fin 4, i ∈ innerIndices 4 →
        remarkIndefiniteMatrix i 1 = c₁ * remarkIndefiniteMatrix i j ∧
        remarkIndefiniteMatrix i 2 = c₂ * remarkIndefiniteMatrix i j) →
      IsInnerColBasis remarkIndefiniteMatrix {j} := fun j c₁ c₂ hj hjj hsc ↦ by
    rw [isInnerColBasis_of_three_le (by omega)]
    refine ⟨Finset.singleton_subset_iff.mpr hj, ?_, fun k hk ↦ ?_⟩
    · refine linearIndependent_of_isUnit_principalSubmatrix (Finset.singleton_subset_iff.mpr hj) ?_
      rw [Matrix.isUnit_iff_isUnit_det, det_principalSubmatrix_of_strictMono remarkIndefiniteMatrix
        {j} (fun _ : Fin 1 ↦ j) rfl (fun _ ↦ Finset.mem_singleton_self j)
        (fun a b hab ↦ False.elim ((Subsingleton.elim a b).not_lt hab)), Matrix.det_fin_one]
      exact IsUnit.mk0 _ hjj
    · rw [Submodule.mem_span_range_iff_exists_fun ℝ]
      have hk12 : k = 1 ∨ k = 2 := by fin_cases k <;> simp_all
      rcases hk12 with rfl | rfl
      · refine ⟨fun _ ↦ c₁, ?_⟩; ext ⟨i, hi⟩; simp [Finset.univ_unique, (hsc i hi).1]
      · refine ⟨fun _ ↦ c₂, ?_⟩; ext ⟨i, hi⟩; simp [Finset.univ_unique, (hsc i hi).2]
  refine ⟨remarkIndefiniteMatrix, {0, 1, 3}, {0, 2, 3}, isSymm_remarkIndefiniteMatrix,
    ⟨{1}, hsingle 1 1 2 (by decide) (by norm_num [remarkIndefiniteMatrix])
      (fun i hi ↦ by fin_cases i <;> simp_all [remarkIndefiniteMatrix]; norm_num), by decide⟩,
    ⟨{2}, hsingle 2 (1 / 2) 1 (by decide) (by norm_num [remarkIndefiniteMatrix])
      (fun i hi ↦ by fin_cases i <;> simp_all [remarkIndefiniteMatrix]; norm_num), by decide⟩,
    ?_, ?_⟩
  · rw [det_principalSubmatrix_of_strictMono remarkIndefiniteMatrix {0, 1, 3} ![0, 1, 3] rfl
      (fun i ↦ by fin_cases i <;> decide) (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all),
      Matrix.det_fin_three]; norm_num [remarkIndefiniteMatrix]
  · rw [det_principalSubmatrix_of_strictMono remarkIndefiniteMatrix {0, 2, 3} ![0, 2, 3] rfl
      (fun i ↦ by fin_cases i <;> decide) (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all),
      Matrix.det_fin_three]; norm_num [remarkIndefiniteMatrix]

end Papers.arxiv_2501_00894
