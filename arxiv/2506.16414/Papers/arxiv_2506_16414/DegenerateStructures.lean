module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Agustín Martínez, "On the
   Existence and Uniqueness of Symmetric Structures Generating Complete Ordered Pairs",
   arXiv:2506.16414, https://arxiv.org/abs/2506.16414. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16414.HierarchicalNesting

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# First- and Second-Order Degenerate Harmonic Structures

Formalization of first-order and second-order degenerate harmonic structures, alternative
permutator generation, low-order classification results, and the order-`8` family comparison,
under standard Lean axioms.

## Main declarations

- `IsFirstOrderDegenerateHarmonicMatrix`, `isFirstOrderDegenerateHarmonicMatrix_def`,
  `isFirstOrderDegenerateHarmonicMatrix_iff`: harmonic matrices preserving main- and
  secondary-diagonal symmetries that are not isomorphic to `fundamentalHarmonic n hn`.
- `alphaPermSix`, `alphaPermMatrixSix`, `alphaPermMatrixSix_apply`, `alphaPermMatrixSix_eq`,
  `orderOf_alphaPermSix`, `harmonicSixDegenerate`,
  `isDihedralHarmonicMatrix_harmonicSixDegenerate`, `matrixIso_iterPermMatrix_alphaPermSix`,
  `not_matrixIso_harmonicSix_harmonicSixDegenerate`,
  `isFirstOrderDegenerateHarmonicMatrix_harmonicSixDegenerate`: the order-`6` permutator
  `α_π^(6)` of order `6` and the first-order degenerate matrix `{A'_μ}^(6)`.
- `matrixIso_harmonicFour_of_isHarmonicMatrix`: uniqueness of harmonic matrices of order `4`
  up to `MatrixIso`.
- `matrixIso_harmonicSix_or_degenerate_of_isSymmetricHarmonicMatrix`, `asymmetricHarmonicSix`,
  `isHarmonicMatrix_asymmetricHarmonicSix`, `not_isSymmetricHarmonicMatrix_asymmetricHarmonicSix`,
  `not_matrixIso_asymmetricHarmonicSix_harmonicSix`,
  `not_matrixIso_asymmetricHarmonicSix_harmonicSixDegenerate`: exhaustive classification of
  symmetric harmonic matrices of order `6` into `harmonicSix` and `harmonicSixDegenerate`,
  together with an asymmetric harmonic matrix outside both classes.
- `IsSecondOrderDegenerateHarmonicMatrix`, `isSecondOrderDegenerateHarmonicMatrix_def`,
  `isSecondOrderDegenerateHarmonicMatrix_iff`, `harmonicEightDegenerate`,
  `isDihedralHarmonicMatrix_harmonicEightDegenerate`,
  `not_matrixIso_harmonicEight_harmonicEightDegenerate`,
  `isFirstOrderDegenerateHarmonicMatrix_harmonicEightDegenerate`,
  `not_reducedAlphabet_harmonicEightDegenerate`,
  `not_admitsSecondaryBandReduction_harmonicEightDegenerate`,
  `secondaryBandReduceRaw_harmonicEightDegenerate_out_of_range`,
  `harmonicEightSecondDegenerate`, `isHarmonicMatrix_harmonicEightSecondDegenerate`,
  `not_transpose_eq_harmonicEightSecondDegenerate`, `not_secDiag_harmonicEightSecondDegenerate`,
  `not_isHarmonicMatrix_transpose_harmonicEightSecondDegenerate`,
  `isSecondOrderDegenerateHarmonicMatrix_harmonicEightSecondDegenerate`,
  `not_admitsSecondaryBandReduction_harmonicEightSecondDegenerate`,
  `not_matrixIso_harmonicEight_harmonicEightSecondDegenerate`,
  `not_matrixIso_harmonicEightDegenerate_harmonicEightSecondDegenerate`,
  `harmonicEightDisplayTypo`, `not_isHarmonicMatrix_harmonicEightDisplayTypo`: second-order
  degenerate structures, failure of unclamped secondary-band reduction, pairwise inequivalence
  across all three order-`8` families, and the comparison-table typographical note.

## Source correspondence

Formalizes Sections 1.4, 1.6, and 4.1–4.4 (`arXiv:2506.16414v1`):
- Section 1.4 & Sections 4.1–4.2: `alphaPermSix`, `alphaPermMatrixSix`, `orderOf_alphaPermSix`,
  `harmonicSixDegenerate`, `matrixIso_iterPermMatrix_alphaPermSix`,
  `not_matrixIso_harmonicSix_harmonicSixDegenerate`,
  `isFirstOrderDegenerateHarmonicMatrix_harmonicSixDegenerate`.
- Section 1.6 & Section 4.2.1: `matrixIso_harmonicFour_of_isHarmonicMatrix`,
  `matrixIso_harmonicSix_or_degenerate_of_isSymmetricHarmonicMatrix`, `asymmetricHarmonicSix`.
- Sections 4.3–4.4: `IsSecondOrderDegenerateHarmonicMatrix`, `harmonicEightDegenerate`,
  `harmonicEightSecondDegenerate`, `harmonicEightDisplayTypo`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16414

open Matrix

/-! ### First-order degenerate harmonic matrices -/

section FirstOrderDegenerate

/-- A square `n × n` matrix `M` over `Fin n` is a first-order degenerate harmonic matrix if it
is harmonic, symmetric across both the main diagonal (`Mᵀ = M`) and the secondary diagonal
(`M i j = M (Fin.rev j) (Fin.rev i)`), and not isomorphic to `fundamentalHarmonic n hn`. -/
def IsFirstOrderDegenerateHarmonicMatrix {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Fin n)) : Prop :=
  IsHarmonicMatrix M ∧
    Mᵀ = M ∧
    (∀ i j : Fin n, M i j = M (Fin.rev j) (Fin.rev i)) ∧
    ∀ hn : Even n, ¬ MatrixIso M (fundamentalHarmonic n hn)

/-- Definitional unfolding of `IsFirstOrderDegenerateHarmonicMatrix`. -/
lemma isFirstOrderDegenerateHarmonicMatrix_def {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Fin n)) :
    IsFirstOrderDegenerateHarmonicMatrix M ↔
      IsHarmonicMatrix M ∧
        Mᵀ = M ∧
        (∀ i j : Fin n, M i j = M (Fin.rev j) (Fin.rev i)) ∧
        ∀ hn : Even n, ¬ MatrixIso M (fundamentalHarmonic n hn) :=
  Iff.rfl

/-- Characterization of `IsFirstOrderDegenerateHarmonicMatrix`. -/
@[simp, grind =]
lemma isFirstOrderDegenerateHarmonicMatrix_iff {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} :
    IsFirstOrderDegenerateHarmonicMatrix M ↔
      IsHarmonicMatrix M ∧
        Mᵀ = M ∧
        (∀ i j : Fin n, M i j = M (Fin.rev j) (Fin.rev i)) ∧
        ∀ hn : Even n, ¬ MatrixIso M (fundamentalHarmonic n hn) :=
  Iff.rfl

/-- A first-order degenerate harmonic matrix is harmonic. -/
theorem IsFirstOrderDegenerateHarmonicMatrix.isHarmonicMatrix {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsFirstOrderDegenerateHarmonicMatrix M) :
    IsHarmonicMatrix M :=
  hM.1

/-- A first-order degenerate harmonic matrix equals its transpose. -/
theorem IsFirstOrderDegenerateHarmonicMatrix.transpose_eq {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsFirstOrderDegenerateHarmonicMatrix M) :
    Mᵀ = M :=
  hM.2.1

/-- Entrywise main-diagonal symmetry `M j i = M i j` of a first-order degenerate harmonic
matrix. -/
lemma IsFirstOrderDegenerateHarmonicMatrix.apply_symm {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsFirstOrderDegenerateHarmonicMatrix M)
    (i j : Fin n) :
    M j i = M i j :=
  congrFun (congrFun hM.2.1 i) j

/-- Secondary-diagonal symmetry `M i j = M (Fin.rev j) (Fin.rev i)` of a first-order degenerate
harmonic matrix. -/
lemma IsFirstOrderDegenerateHarmonicMatrix.apply_rev_diag {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsFirstOrderDegenerateHarmonicMatrix M)
    (i j : Fin n) :
    M i j = M (Fin.rev j) (Fin.rev i) :=
  hM.2.2.1 i j

/-- Central `180°` rotational symmetry `M (Fin.rev i) (Fin.rev j) = M i j` of a first-order
degenerate harmonic matrix. -/
lemma IsFirstOrderDegenerateHarmonicMatrix.apply_rev_both {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsFirstOrderDegenerateHarmonicMatrix M)
    (i j : Fin n) :
    M (Fin.rev i) (Fin.rev j) = M i j := by
  rw [← hM.apply_rev_diag j i, hM.apply_symm j i]

/-- A first-order degenerate harmonic matrix is a symmetric harmonic matrix. -/
theorem IsFirstOrderDegenerateHarmonicMatrix.isSymmetricHarmonicMatrix {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsFirstOrderDegenerateHarmonicMatrix M) :
    IsSymmetricHarmonicMatrix M :=
  ⟨hM.1, hM.2.1⟩

/-- A first-order degenerate harmonic matrix of even order `n` is not isomorphic to
`fundamentalHarmonic n hn`. -/
theorem IsFirstOrderDegenerateHarmonicMatrix.not_matrixIso_fundamentalHarmonic {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsFirstOrderDegenerateHarmonicMatrix M)
    (hn : Even n) :
    ¬ MatrixIso M (fundamentalHarmonic n hn) :=
  hM.2.2.2 hn

/-- Every dihedral harmonic matrix not isomorphic to `fundamentalHarmonic n hn` is first-order
degenerate. -/
theorem isFirstOrderDegenerateHarmonicMatrix_of_isDihedralHarmonicMatrix {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsDihedralHarmonicMatrix M)
    (hne : ∀ hn : Even n, ¬ MatrixIso M (fundamentalHarmonic n hn)) :
    IsFirstOrderDegenerateHarmonicMatrix M :=
  ⟨hM.1, hM.2.1, hM.2.2.1, hne⟩

end FirstOrderDegenerate

private def forallFin : (k : ℕ) → (Fin k → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p ⟨0, Nat.zero_lt_succ k⟩ && forallFin k fun i ↦ p i.succ

private lemma forallFin_apply {k : ℕ} {p : Fin k → Bool} (h : forallFin k p = true)
    (i : Fin k) : p i = true := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    simp only [forallFin, Bool.and_eq_true] at h
    exact Fin.cases h.1 (fun j ↦ ih h.2 j) i

private def checkMatEqB {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℕ) : Bool :=
  forallFin n fun i ↦ forallFin n fun j ↦ Nat.beq (M i j) (N i j)

private lemma matrix_eq_of_checkMatEqB {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℕ}
    (h : checkMatEqB M N = true) : M = N := by
  refine Matrix.ext fun i j ↦ ?_
  have hij := forallFin_apply (forallFin_apply h i) j
  exact Nat.beq_eq.mp hij

private def checkFinMatEqB {n m : ℕ} (M N : Matrix (Fin n) (Fin n) (Fin m)) : Bool :=
  forallFin n fun i ↦ forallFin n fun j ↦ Nat.beq (M i j).val (N i j).val

private lemma finMatrix_eq_of_checkFinMatEqB {n m : ℕ} {M N : Matrix (Fin n) (Fin n) (Fin m)}
    (h : checkFinMatEqB M N = true) : M = N := by
  refine Matrix.ext fun i j ↦ ?_
  have hij := forallFin_apply (forallFin_apply h i) j
  exact Fin.ext (Nat.beq_eq.mp hij)

private def tabulateRow : {n : ℕ} → (Fin n → ℕ) → List ℕ
  | 0, _ => []
  | _ + 1, f => f 0 :: tabulateRow (fun i ↦ f i.succ)

private lemma getD_tabulateRow {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    (tabulateRow f).getD j.val 0 = f j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    exact Fin.cases rfl (fun k ↦ ih (fun i ↦ f i.succ) k) j

private def tabulateRows : {k n : ℕ} → (Fin k → Fin n → ℕ) → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, _, g => tabulateRow (g 0) :: tabulateRows (fun i ↦ g i.succ)

private lemma getD_tabulateRows {k n : ℕ} (g : Fin k → Fin n → ℕ) (i : Fin k) (j : Fin n) :
    ((tabulateRows g).getD i.val []).getD j.val 0 = g i j := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    exact Fin.cases (getD_tabulateRow (g 0) j) (fun i' ↦ ih (fun r ↦ g r.succ) i') i

private def matGet (t : List (List ℕ)) (i j : ℕ) : ℕ :=
  (t.getD i []).getD j 0

private lemma matGet_tabulateRows {n m : ℕ} (M : Matrix (Fin n) (Fin n) (Fin m))
    (i j : Fin n) :
    matGet (tabulateRows (fun r c ↦ (M r c).val)) i.val j.val = (M i j).val :=
  getD_tabulateRows (fun r c ↦ (M r c).val) i j

private def checkHarmB {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) : Bool :=
  let t := tabulateRows (fun r c ↦ (M r c).val)
  (forallFin n fun i ↦ forallFin n fun x ↦ forallFin n fun y ↦
    !(Nat.beq (matGet t i.val x.val) (matGet t i.val y.val)) || Nat.beq x.val y.val) &&
  (forallFin n fun i₁ ↦ forallFin (n - 1) fun j₁ ↦
    forallFin n fun i₂ ↦ forallFin (n - 1) fun j₂ ↦
      !(Nat.beq (matGet t i₁.val (transitionLeft j₁).val)
          (matGet t i₂.val (transitionLeft j₂).val) &&
        Nat.beq (matGet t i₁.val (transitionRight j₁).val)
          (matGet t i₂.val (transitionRight j₂).val)) ||
      (Nat.beq i₁.val i₂.val && Nat.beq j₁.val j₂.val))

private lemma isHarmonicMatrix_of_checkHarmB {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n))
    (h : checkHarmB M = true) : IsHarmonicMatrix M := by
  simp only [checkHarmB, Bool.and_eq_true] at h
  refine isHarmonicMatrix_of_decidable M (fun i x y hxy ↦ ?_) (fun p q h1 h2 ↦ ?_)
  · have hx := forallFin_apply (forallFin_apply (forallFin_apply h.1 i) x) y
    rw [matGet_tabulateRows, matGet_tabulateRows] at hx
    have heq : Nat.beq (M i x).val (M i y).val = true := Nat.beq_eq.mpr (congrArg Fin.val hxy)
    rw [heq] at hx
    simp only [Bool.not_true, Bool.false_or, Nat.beq_eq] at hx
    exact Fin.ext hx
  · have hp := forallFin_apply
      (forallFin_apply (forallFin_apply (forallFin_apply h.2 p.1) p.2) q.1) q.2
    rw [matGet_tabulateRows, matGet_tabulateRows,
      matGet_tabulateRows, matGet_tabulateRows] at hp
    have heq1 :
        Nat.beq (M p.1 (transitionLeft p.2)).val (M q.1 (transitionLeft q.2)).val = true :=
      Nat.beq_eq.mpr (congrArg Fin.val h1)
    have heq2 :
        Nat.beq (M p.1 (transitionRight p.2)).val (M q.1 (transitionRight q.2)).val = true :=
      Nat.beq_eq.mpr (congrArg Fin.val h2)
    rw [heq1, heq2] at hp
    simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.beq_eq] at hp
    exact Prod.ext (Fin.ext hp.1) (Fin.ext hp.2)

private def checkDihedralB {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) : Bool :=
  let t := tabulateRows (fun r c ↦ (M r c).val)
  checkHarmB M &&
  (forallFin n fun i ↦ forallFin n fun j ↦
    Nat.beq (matGet t j.val i.val) (matGet t i.val j.val)) &&
  (forallFin n fun i ↦ forallFin n fun j ↦
    Nat.beq (matGet t i.val j.val) (matGet t (Fin.rev j).val (Fin.rev i).val)) &&
  (forallFin n fun i ↦ forallFin n fun j ↦
    Nat.beq (matGet t (Fin.rev i).val j.val) (Fin.rev (M i j)).val)

private lemma isDihedralHarmonicMatrix_of_checkDihedralB {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Fin n)) (h : checkDihedralB M = true) :
    IsDihedralHarmonicMatrix M := by
  simp only [checkDihedralB, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  refine ⟨isHarmonicMatrix_of_checkHarmB M h1, Matrix.ext fun i j ↦ ?_,
    fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have hij := forallFin_apply (forallFin_apply h2 i) j
    rw [matGet_tabulateRows, matGet_tabulateRows] at hij
    exact Fin.ext (Nat.beq_eq.mp hij)
  · have hij := forallFin_apply (forallFin_apply h3 i) j
    rw [matGet_tabulateRows, matGet_tabulateRows] at hij
    exact Fin.ext (Nat.beq_eq.mp hij)
  · have hij := forallFin_apply (forallFin_apply h4 i) j
    rw [matGet_tabulateRows] at hij
    exact Fin.ext (Nat.beq_eq.mp hij)

/-! ### Order-6 degenerate structure `{A'_μ}^(6)` and permutator `α_π^(6)` -/

section OrderSixDegenerate

/-- The alternative permutator `α_π^(6)` of order `6` on `Fin 6`, mapping
`(0, 1, 2, 3, 4, 5) ↦ (4, 2, 0, 5, 3, 1)`. -/
def alphaPermSix : Equiv.Perm (Fin 6) where
  toFun
    | 0 => 4
    | 1 => 2
    | 2 => 0
    | 3 => 5
    | 4 => 3
    | 5 => 1
  invFun
    | 0 => 2
    | 1 => 5
    | 2 => 1
    | 3 => 4
    | 4 => 0
    | 5 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv j := by fin_cases j <;> rfl

/-- Evaluation of `alphaPermSix` on concrete elements of `Fin 6`. -/
theorem alphaPermSix_values :
    (alphaPermSix 0, alphaPermSix 1, alphaPermSix 2,
      alphaPermSix 3, alphaPermSix 4, alphaPermSix 5) =
      (4, 2, 0, 5, 3, 1) := by
  decide

/-- The `6 × 6` permutation matrix over `ℕ` associated with `alphaPermSix`. -/
def alphaPermMatrixSix : Matrix (Fin 6) (Fin 6) ℕ :=
  alphaPermSix.toPEquiv.toMatrix

/-- Entrywise evaluation of `alphaPermMatrixSix`. -/
@[simp, grind =]
lemma alphaPermMatrixSix_apply (i j : Fin 6) :
    alphaPermMatrixSix i j = if alphaPermSix i = j then 1 else 0 := by
  simp [alphaPermMatrixSix, PEquiv.toMatrix_apply, eq_comm]

/-- Explicit matrix representation of `alphaPermMatrixSix` matching `α_π^(6)`. -/
theorem alphaPermMatrixSix_eq :
    alphaPermMatrixSix =
      ![![0, 0, 0, 0, 1, 0],
        ![0, 0, 1, 0, 0, 0],
        ![1, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 1],
        ![0, 0, 0, 1, 0, 0],
        ![0, 1, 0, 0, 0, 0]] :=
  matrix_eq_of_checkMatEqB (by decide)

/-- The permutator `alphaPermSix` has order `6` in `Equiv.Perm (Fin 6)`. -/
theorem orderOf_alphaPermSix : orderOf alphaPermSix = 6 := by
  rw [orderOf_eq_iff (by decide : 0 < 6)]
  refine ⟨?_, fun m hm hpos h ↦ ?_⟩
  · ext i
    fin_cases i <;> decide
  · interval_cases m <;> exact absurd (DFunLike.congr_fun h 0) (by decide)

/-- The canonical order-`6` first-order degenerate harmonic matrix `{A'_μ}^(6)` (`0`-indexed). -/
def harmonicSixDegenerate : Matrix (Fin 6) (Fin 6) (Fin 6) :=
  ![![0, 1, 2, 3, 4, 5],
    ![1, 3, 5, 0, 2, 4],
    ![2, 5, 1, 4, 0, 3],
    ![3, 0, 4, 1, 5, 2],
    ![4, 2, 0, 5, 3, 1],
    ![5, 4, 3, 2, 1, 0]]

/-- `harmonicSixDegenerate` is a dihedral harmonic matrix. -/
theorem isDihedralHarmonicMatrix_harmonicSixDegenerate :
    IsDihedralHarmonicMatrix harmonicSixDegenerate :=
  isDihedralHarmonicMatrix_of_checkDihedralB harmonicSixDegenerate (by decide)

/-- `harmonicSixDegenerate` is a harmonic matrix. -/
theorem isHarmonicMatrix_harmonicSixDegenerate : IsHarmonicMatrix harmonicSixDegenerate :=
  isDihedralHarmonicMatrix_harmonicSixDegenerate.isHarmonicMatrix

/-- `harmonicSixDegenerate` is a symmetric harmonic matrix. -/
theorem isSymmetricHarmonicMatrix_harmonicSixDegenerate :
    IsSymmetricHarmonicMatrix harmonicSixDegenerate :=
  isDihedralHarmonicMatrix_harmonicSixDegenerate.isSymmetricHarmonicMatrix

/-- The iterative matrix generated by powers of `alphaPermSix` is isomorphic to
`harmonicSixDegenerate` via a row permutation and the identity symbol relabeling. -/
theorem matrixIso_iterPermMatrix_alphaPermSix :
    MatrixIso (iterPermMatrix alphaPermSix) harmonicSixDegenerate := by
  let τ : Equiv.Perm (Fin 6) :=
    { toFun := fun
        | 0 => 0
        | 1 => 2
        | 2 => 1
        | 3 => 5
        | 4 => 3
        | 5 => 4
      invFun := fun
        | 0 => 0
        | 1 => 2
        | 2 => 1
        | 3 => 4
        | 4 => 5
        | 5 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  have heq : Matrix.of (fun i j ↦ harmonicSixDegenerate (τ i) j) =
      iterPermMatrix alphaPermSix :=
    finMatrix_eq_of_checkFinMatEqB (by decide)
  exact ⟨Equiv.refl (Fin 6), τ, fun i j ↦ congrFun (congrFun heq i) j⟩

/-- `1`-indexed row-vector generation identity for `alphaPermSix`. -/
theorem iterPermMatrix_alphaPermSix_oneBased_eq_vecMul (i : Fin 6) :
    (fun k : Fin 6 ↦ k.val + 1) ᵥ* (alphaPermMatrixSix ^ i.val) =
      fun j : Fin 6 ↦ (iterPermMatrix alphaPermSix i j).val + 1 :=
  iterPermMatrix_oneBased_eq_vecMul alphaPermSix i

private lemma iterate_conj {α : Type*} (f g : α → α) (σ : Equiv.Perm α)
    (h : ∀ x, g (σ x) = σ (f x)) (k : ℕ) (x : α) :
    g^[k] (σ x) = σ (f^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, ih, h]

private def checkColZeroIdB {n : ℕ} (z : Fin n) (M : Matrix (Fin n) (Fin n) (Fin n)) : Bool :=
  forallFin n fun i ↦ Nat.beq (M i z).val i.val

private lemma colZero_id_of_checkColZeroIdB {n : ℕ} {z : Fin n}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (h : checkColZeroIdB z M = true) (i : Fin n) :
    M i z = i :=
  Fin.ext (Nat.beq_eq.mp (forallFin_apply h i))

private def checkColOneInjB {n : ℕ} (o : Fin n) (M : Matrix (Fin n) (Fin n) (Fin n)) : Bool :=
  let c := tabulateRow (fun x ↦ (M x o).val)
  forallFin n fun x ↦ forallFin n fun y ↦
    !(Nat.beq (c.getD x.val 0) (c.getD y.val 0)) || Nat.beq x.val y.val

private lemma colOne_inj_of_checkColOneInjB {n : ℕ} {o : Fin n}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (h : checkColOneInjB o M = true) :
    Function.Injective (fun x : Fin n ↦ M x o) := by
  intro x y hxy
  have hx := forallFin_apply (forallFin_apply h x) y
  rw [getD_tabulateRow, getD_tabulateRow] at hx
  have heq : Nat.beq (M x o).val (M y o).val = true :=
    Nat.beq_eq.mpr (congrArg Fin.val hxy)
  rw [heq] at hx
  simp only [Bool.not_true, Bool.false_or, Nat.beq_eq] at hx
  exact Fin.ext hx

private def iterListGet : ℕ → List ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, c, x => c.getD (iterListGet k c x) 0

private lemma iterListGet_tabulateRow {n : ℕ} (f : Fin n → Fin n) :
    ∀ (k : ℕ) (y : Fin n),
      iterListGet k (tabulateRow (fun x ↦ (f x).val)) y.val = (f^[k] y).val
  | 0, _ => rfl
  | k + 1, y => by
    have ih := iterListGet_tabulateRow f k y
    rw [iterListGet, ih, getD_tabulateRow, Function.iterate_succ_apply']

private def checkColOneIterIdB {n : ℕ} (o : Fin n) (N : Matrix (Fin n) (Fin n) (Fin n))
    (k : ℕ) : Bool :=
  let c := tabulateRow (fun x ↦ (N x o).val)
  forallFin n fun y ↦ Nat.beq (iterListGet k c y.val) y.val

private lemma colOne_iter_id_of_checkB {n : ℕ} {o : Fin n}
    {N : Matrix (Fin n) (Fin n) (Fin n)} {k : ℕ} (h : checkColOneIterIdB o N k = true)
    (y : Fin n) :
    (fun x ↦ N x o)^[k] y = y := by
  have hy := forallFin_apply h y
  rw [iterListGet_tabulateRow (fun x ↦ N x o) k y] at hy
  exact Fin.ext (Nat.beq_eq.mp hy)

/-- Non-isomorphism criterion via column-`1` iteration order when both matrices have `id` as
column `0`. -/
private lemma not_matrixIso_of_colOne_iterate {n : ℕ} [NeZero n] (o : Fin n)
    (M N : Matrix (Fin n) (Fin n) (Fin n))
    (hM0 : checkColZeroIdB 0 M = true)
    (hN0 : checkColZeroIdB 0 N = true)
    (k : ℕ) (x₀ : Fin n)
    (hNk : checkColOneIterIdB o N k = true)
    (hMk : iterListGet k (tabulateRow (fun x ↦ (M x o).val)) x₀.val ≠ x₀.val) :
    ¬ MatrixIso M N := by
  intro hiso
  obtain ⟨σ, τ, hmap⟩ := hiso
  have hστ : σ = τ := by
    ext i
    have h0 := hmap i 0
    rw [colZero_id_of_checkColZeroIdB hN0, colZero_id_of_checkColZeroIdB hM0] at h0
    exact congrArg Fin.val h0.symm
  cases hστ
  have hit := iterate_conj (fun x ↦ M x o) (fun x ↦ N x o) σ (fun i ↦ hmap i o) k x₀
  rw [colOne_iter_id_of_checkB hNk (σ x₀)] at hit
  have hMx : (fun x ↦ M x o)^[k] x₀ = x₀ := σ.injective hit.symm
  apply hMk
  rw [iterListGet_tabulateRow (fun x ↦ M x o) k x₀, hMx]

/-- Non-isomorphism criterion when `M` and `N` have `id` as column `0` and column `o` of `N` fails
injectivity at two distinct indices while column `o` of `M` is injective. -/
private lemma not_matrixIso_of_colOne_not_inj {n : ℕ} [NeZero n] (o : Fin n)
    (M N : Matrix (Fin n) (Fin n) (Fin n))
    (hM0 : checkColZeroIdB 0 M = true)
    (hN0 : checkColZeroIdB 0 N = true)
    (hMinj : checkColOneInjB o M = true)
    (y₁ y₂ : Fin n) (hne : y₁ ≠ y₂)
    (heqB : Nat.beq (N y₁ o).val (N y₂ o).val = true) :
    ¬ MatrixIso M N := by
  intro hiso
  have heq : N y₁ o = N y₂ o := Fin.ext (Nat.beq_eq.mp heqB)
  obtain ⟨σ, τ, hmap⟩ := hiso
  have hστ : σ = τ := by
    ext i
    have h0 := hmap i 0
    rw [colZero_id_of_checkColZeroIdB hN0, colZero_id_of_checkColZeroIdB hM0] at h0
    exact congrArg Fin.val h0.symm
  cases hστ
  have hc1 := hmap (σ.symm y₁) o
  have hc2 := hmap (σ.symm y₂) o
  rw [Equiv.apply_symm_apply] at hc1 hc2
  have hM_eq : M (σ.symm y₁) o = M (σ.symm y₂) o :=
    σ.injective (hc1.symm.trans (heq.trans hc2))
  exact hne (σ.symm.injective (colOne_inj_of_checkColOneInjB hMinj hM_eq))

/-- `harmonicSix` and `harmonicSixDegenerate` are not isomorphic (`A_μ^(6) ≇ {A'_μ}^(6)`):
column `1` is a single `6`-cycle in `harmonicSix` versus two disjoint `3`-cycles in
`harmonicSixDegenerate`. -/
theorem not_matrixIso_harmonicSix_harmonicSixDegenerate :
    ¬ MatrixIso harmonicSix harmonicSixDegenerate :=
  not_matrixIso_of_colOne_iterate 1
    harmonicSix harmonicSixDegenerate (by decide) (by decide) 3 0 (by decide) (by decide)

/-- `harmonicSixDegenerate` is a first-order degenerate harmonic matrix. -/
theorem isFirstOrderDegenerateHarmonicMatrix_harmonicSixDegenerate :
    IsFirstOrderDegenerateHarmonicMatrix harmonicSixDegenerate := by
  refine isFirstOrderDegenerateHarmonicMatrix_of_isDihedralHarmonicMatrix
    isDihedralHarmonicMatrix_harmonicSixDegenerate fun hn hiso ↦ ?_
  have hne : harmonicSix = fundamentalHarmonic 6 hn := harmonicSix_eq_fundamentalHarmonic
  exact not_matrixIso_harmonicSix_harmonicSixDegenerate
    (hne ▸ hiso.symm)

end OrderSixDegenerate

/-! ### Uniqueness at order `4` and classification at order `6` -/

section Classification

private lemma IsHarmonicMatrix.eq_of_transition_eq {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsHarmonicMatrix M)
    (i₁ i₂ : Fin n) (j₁ j₂ : Fin (n - 1))
    (h1 : M i₁ (transitionLeft j₁) = M i₂ (transitionLeft j₂))
    (h2 : M i₁ (transitionRight j₁) = M i₂ (transitionRight j₂)) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hab : M i₁ (transitionLeft j₁) ≠ M i₁ (transitionRight j₁) :=
    fun h ↦ transitionLeft_ne_transitionRight j₁ (hM.row_injective i₁ h)
  have hp := (hM.transition_unique hab).unique
    (y₁ := (i₁, j₁)) (y₂ := (i₂, j₂)) ⟨rfl, rfl⟩ ⟨h1.symm, h2.symm⟩
  exact Prod.ext_iff.mp hp

private def edgeBit (n u v : ℕ) : ℕ := 1 <<< (u * n + v)

private def tryEdge (n u v used : ℕ) (k : ℕ → Bool) : Bool :=
  if used.testBit (u * n + v) then true else k (used ||| edgeBit n u v)

private def guardNe {n : ℕ} (x : Fin n) (ys : List (Fin n)) (k : Bool) : Bool :=
  if ys.any fun y ↦ x.val == y.val then true else k

private lemma testBit_edgeBit (n u v k : ℕ) :
    (edgeBit n u v).testBit k = (k == u * n + v) := by
  simp only [edgeBit, Nat.testBit_shiftLeft]
  by_cases hk : k = u * n + v
  · subst hk
    simp [Nat.testBit]
  · by_cases hle : u * n + v ≤ k
    · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - (u * n + v) ≠ 0)
      have hdiv : 1 / 2 ^ (d + 1) = 0 :=
        Nat.div_eq_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero d) (by decide))
      simp [hle, hd, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, beq_false_of_ne hk]
    · simp [hle, beq_false_of_ne hk]

private lemma eq_of_mul_add_eq {n : ℕ} {a b u v : Fin n}
    (h : a.val * n + b.val = u.val * n + v.val) : a = u ∧ b = v := by
  have h1 : a.val = u.val := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hle : a.val * n + n ≤ u.val * n := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right n hlt
      omega
    · have hle : u.val * n + n ≤ a.val * n := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right n hlt
      omega
  exact ⟨Fin.ext h1, Fin.ext (Nat.add_left_cancel (h1 ▸ h))⟩

private def MaskUpTo {n : ℕ} (N : Matrix (Fin n) (Fin n) (Fin n)) (bound mask : ℕ) : Prop :=
  ∀ a b : Fin n, mask.testBit (a.val * n + b.val) = true →
    ∃ p : Fin n × Fin (n - 1), p.1.val * (n - 1) + p.2.val < bound ∧
      N p.1 (transitionLeft p.2) = a ∧ N p.1 (transitionRight p.2) = b

private lemma of_tryEdge {n : ℕ} {N : Matrix (Fin n) (Fin n) (Fin n)} (hN : IsHarmonicMatrix N)
    (i : Fin n) (j : Fin (n - 1)) {u v : Fin n}
    (hu : N i (transitionLeft j) = u) (hv : N i (transitionRight j) = v)
    {bound mask : ℕ} (hbound : bound ≤ i.val * (n - 1) + j.val)
    (hmask : MaskUpTo N bound mask) {k : ℕ → Bool}
    (htry : tryEdge n u.val v.val mask k = true) :
    ∃ mask', k mask' = true ∧ MaskUpTo N (i.val * (n - 1) + j.val + 1) mask' := by
  have hbit : mask.testBit (u.val * n + v.val) = false := by
    by_contra htrue
    have htb : mask.testBit (u.val * n + v.val) = true := Bool.eq_true_of_not_eq_false htrue
    obtain ⟨p, hp_lt, hp1, hp2⟩ := hmask u v htb
    obtain ⟨hi, hj⟩ := hN.eq_of_transition_eq p.1 i p.2 j (hp1.trans hu.symm) (hp2.trans hv.symm)
    subst hi hj
    omega
  refine ⟨mask ||| edgeBit n u.val v.val, ?_, fun a b hab ↦ ?_⟩
  · simpa [tryEdge, hbit] using htry
  · rw [Nat.testBit_or, Bool.or_eq_true, testBit_edgeBit, beq_iff_eq] at hab
    rcases hab with ha | ha
    · obtain ⟨p, hp_lt, hp1, hp2⟩ := hmask a b ha
      exact ⟨p, by omega, hp1, hp2⟩
    · obtain ⟨ha_eq, hb_eq⟩ := eq_of_mul_add_eq ha
      exact ⟨(i, j), Nat.lt_succ_self _, hu.trans ha_eq.symm, hv.trans hb_eq.symm⟩

private lemma of_guardNe {n : ℕ} {x : Fin n} {ys : List (Fin n)} {k : Bool}
    (hne : ∀ y ∈ ys, x ≠ y) (h : guardNe x ys k = true) : k = true := by
  have hany : (ys.any fun y ↦ x.val == y.val) = false := by
    rw [List.any_eq_false]
    intro y hy
    simp only [beq_iff_eq]
    intro hv
    exact hne y hy (Fin.ext hv)
  dsimp [guardNe] at h
  rw [hany] at h
  exact h

private lemma of_guardNe_row {n : ℕ} {N : Matrix (Fin n) (Fin n) (Fin n)}
    (hN : IsHarmonicMatrix N) (i j : Fin n) (cs : List (Fin n))
    (hcs : ∀ c ∈ cs, c ≠ j) {ys : List (Fin n)} (hys : ys = cs.map (N i))
    {k : Bool} (h : guardNe (N i j) ys k = true) : k = true := by
  subst hys
  refine of_guardNe (fun y hy ↦ ?_) h
  rw [List.mem_map] at hy
  obtain ⟨c, hc, rfl⟩ := hy
  exact fun eq ↦ hcs c hc (hN.row_injective i eq).symm

private lemma of_guardNe_row_col {n : ℕ} {N : Matrix (Fin n) (Fin n) (Fin n)}
    (hN : IsSymmetricHarmonicMatrix N) (i j : Fin n) (cs rs : List (Fin n))
    (hcs : ∀ c ∈ cs, c ≠ j) (hrs : ∀ r ∈ rs, r ≠ i)
    {ys : List (Fin n)} (hys : ys = cs.map (N i) ++ rs.map (fun r ↦ N r j))
    {k : Bool} (h : guardNe (N i j) ys k = true) : k = true := by
  subst hys
  refine of_guardNe (fun y hy ↦ ?_) h
  rw [List.mem_append, List.mem_map, List.mem_map] at hy
  rcases hy with ⟨c, hc, rfl⟩ | ⟨r, hr, rfl⟩
  · exact fun eq ↦ hcs c hc (hN.isHarmonicMatrix.row_injective i eq).symm
  · exact fun eq ↦ hrs r hr ((hN.col_bijective j).injective eq).symm

private def e0Four : ℕ :=
  edgeBit 4 0 1 ||| edgeBit 4 1 2 ||| edgeBit 4 2 3

private lemma e0Four_testBit (a b : Fin 4)
    (h : e0Four.testBit (a.val * 4 + b.val) = true) :
    ∃ j : Fin 3, transitionLeft j = a ∧ transitionRight j = b := by
  revert a b h
  decide

private lemma maskUpTo_e0Four {N : Matrix (Fin 4) (Fin 4) (Fin 4)}
    (hrow0 : ∀ j : Fin 4, N 0 j = j) : MaskUpTo N 3 e0Four := by
  intro a b hab
  obtain ⟨j, hj1, hj2⟩ := e0Four_testBit a b hab
  exact ⟨(0, j), by simp, (hrow0 _).trans hj1, (hrow0 _).trans hj2⟩

private def mkNormFour (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : Fin 4) :
    Matrix (Fin 4) (Fin 4) (Fin 4) :=
  ![![0, 1, 2, 3],
    ![1, a₁, a₂, a₃],
    ![2, b₁, b₂, b₃],
    ![3, c₁, c₂, c₃]]

private lemma eq_mkNormFour (N : Matrix (Fin 4) (Fin 4) (Fin 4))
    (hrow0 : ∀ j : Fin 4, N 0 j = j) (hcol0 : ∀ i : Fin 4, N i 0 = i) :
    N = mkNormFour (N 1 1) (N 1 2) (N 1 3) (N 2 1) (N 2 2) (N 2 3) (N 3 1) (N 3 2) (N 3 3) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [mkNormFour, hrow0, hcol0]

private def checkNormFour : Bool :=
  forallFin 4 fun a₁ ↦
    guardNe a₁ [1] <|
    tryEdge 4 1 a₁.val e0Four fun u ↦
  forallFin 4 fun a₂ ↦
    guardNe a₂ [1, a₁] <|
    tryEdge 4 a₁.val a₂.val u fun u ↦
  forallFin 4 fun a₃ ↦
    guardNe a₃ [1, a₁, a₂] <|
    tryEdge 4 a₂.val a₃.val u fun u ↦
  forallFin 4 fun b₁ ↦
    guardNe b₁ [2] <|
    tryEdge 4 2 b₁.val u fun u ↦
  forallFin 4 fun b₂ ↦
    guardNe b₂ [2, b₁] <|
    tryEdge 4 b₁.val b₂.val u fun u ↦
  forallFin 4 fun b₃ ↦
    guardNe b₃ [2, b₁, b₂] <|
    tryEdge 4 b₂.val b₃.val u fun u ↦
  forallFin 4 fun c₁ ↦
    guardNe c₁ [3] <|
    tryEdge 4 3 c₁.val u fun u ↦
  forallFin 4 fun c₂ ↦
    guardNe c₂ [3, c₁] <|
    tryEdge 4 c₁.val c₂.val u fun u ↦
  forallFin 4 fun c₃ ↦
    guardNe c₃ [3, c₁, c₂] <|
    tryEdge 4 c₂.val c₃.val u fun _ ↦
    (a₁.val == 3 && a₂.val == 0 && a₃.val == 2 &&
     b₁.val == 0 && b₂.val == 3 && b₃.val == 1 &&
     c₁.val == 2 && c₂.val == 1 && c₃.val == 0)

private lemma checkNormFour_ok : checkNormFour = true := by decide

private lemma checkNormFour_sound (N : Matrix (Fin 4) (Fin 4) (Fin 4))
    (hN : IsHarmonicMatrix N) (hrow0 : ∀ j : Fin 4, N 0 j = j)
    (hcol0 : ∀ i : Fin 4, N i 0 = i) :
    N = harmonicFour := by
  have h := checkNormFour_ok
  have hu : MaskUpTo N 3 e0Four := maskUpTo_e0Four hrow0
  have h := forallFin_apply h (N 1 1)
  have h := of_guardNe_row hN 1 1 [0] (by decide) (by simp [hcol0]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hN 1 0 (hcol0 1) rfl (by decide) hu h
  have h := forallFin_apply h (N 1 2)
  have h := of_guardNe_row hN 1 2 [0, 1] (by decide) (by simp [hcol0]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hN 1 1 rfl rfl (by decide) hu h
  have h := forallFin_apply h (N 1 3)
  have h := of_guardNe_row hN 1 3 [0, 1, 2] (by decide) (by simp [hcol0]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hN 1 2 rfl rfl (by decide) hu h
  have h := forallFin_apply h (N 2 1)
  have h := of_guardNe_row hN 2 1 [0] (by decide) (by simp [hcol0]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hN 2 0 (hcol0 2) rfl (by decide) hu h
  have h := forallFin_apply h (N 2 2)
  have h := of_guardNe_row hN 2 2 [0, 1] (by decide) (by simp [hcol0]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hN 2 1 rfl rfl (by decide) hu h
  have h := forallFin_apply h (N 2 3)
  have h := of_guardNe_row hN 2 3 [0, 1, 2] (by decide) (by simp [hcol0]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hN 2 2 rfl rfl (by decide) hu h
  have h := forallFin_apply h (N 3 1)
  have h := of_guardNe_row hN 3 1 [0] (by decide) (by simp [hcol0]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hN 3 0 (hcol0 3) rfl (by decide) hu h
  have h := forallFin_apply h (N 3 2)
  have h := of_guardNe_row hN 3 2 [0, 1] (by decide) (by simp [hcol0]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hN 3 1 rfl rfl (by decide) hu h
  have h := forallFin_apply h (N 3 3)
  have h := of_guardNe_row hN 3 3 [0, 1, 2] (by decide) (by simp [hcol0]) h
  obtain ⟨u, h, _⟩ := of_tryEdge hN 3 2 rfl rfl (by decide) hu h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h11, h12⟩, h13⟩, h21⟩, h22⟩, h23⟩, h31⟩, h32⟩, h33⟩
  rw [eq_mkNormFour N hrow0 hcol0,
    show N 1 1 = 3 from Fin.ext h11, show N 1 2 = 0 from Fin.ext h12,
    show N 1 3 = 2 from Fin.ext h13, show N 2 1 = 0 from Fin.ext h21,
    show N 2 2 = 3 from Fin.ext h22, show N 2 3 = 1 from Fin.ext h23,
    show N 3 1 = 2 from Fin.ext h31, show N 3 2 = 1 from Fin.ext h32,
    show N 3 3 = 0 from Fin.ext h33]
  exact finMatrix_eq_of_checkFinMatEqB (by decide)

/-- Uniqueness at order `4`: every harmonic matrix of order `4` is isomorphic to
`harmonicFour`. -/
theorem matrixIso_harmonicFour_of_isHarmonicMatrix :
    ∀ M : Matrix (Fin 4) (Fin 4) (Fin 4),
      IsHarmonicMatrix M → MatrixIso M harmonicFour := by
  intro M hM
  obtain ⟨N, hN, hiso, hrow0, hcol0⟩ :=
    exists_matrixIso_rowZero_colZero_id_of_isHarmonicMatrix (by decide : 0 < 4) hM
  rw [checkNormFour_sound N hN hrow0 hcol0] at hiso
  exact hiso

private def e0Six : ℕ :=
  edgeBit 6 0 1 ||| edgeBit 6 1 2 ||| edgeBit 6 2 3 ||| edgeBit 6 3 4 ||| edgeBit 6 4 5

private lemma e0Six_testBit (a b : Fin 6)
    (h : e0Six.testBit (a.val * 6 + b.val) = true) :
    ∃ j : Fin 5, transitionLeft j = a ∧ transitionRight j = b := by
  revert a b h
  decide

private lemma maskUpTo_e0Six {N : Matrix (Fin 6) (Fin 6) (Fin 6)}
    (hrow0 : ∀ j : Fin 6, N 0 j = j) : MaskUpTo N 5 e0Six := by
  intro a b hab
  obtain ⟨j, hj1, hj2⟩ := e0Six_testBit a b hab
  exact ⟨(0, j), by simp, (hrow0 _).trans hj1, (hrow0 _).trans hj2⟩

private def mkSymSix (a₁ a₂ a₃ a₄ a₅ b₂ b₃ b₄ b₅ c₃ c₄ c₅ d₄ d₅ e₅ : Fin 6) :
    Matrix (Fin 6) (Fin 6) (Fin 6) :=
  ![![0, 1, 2, 3, 4, 5],
    ![1, a₁, a₂, a₃, a₄, a₅],
    ![2, a₂, b₂, b₃, b₄, b₅],
    ![3, a₃, b₃, c₃, c₄, c₅],
    ![4, a₄, b₄, c₄, d₄, d₅],
    ![5, a₅, b₅, c₅, d₅, e₅]]

private lemma eq_mkSymSix (N : Matrix (Fin 6) (Fin 6) (Fin 6))
    (hN : IsSymmetricHarmonicMatrix N) (hrow0 : ∀ j : Fin 6, N 0 j = j)
    (hcol0 : ∀ i : Fin 6, N i 0 = i) :
    N = mkSymSix (N 1 1) (N 1 2) (N 1 3) (N 1 4) (N 1 5)
      (N 2 2) (N 2 3) (N 2 4) (N 2 5) (N 3 3) (N 3 4) (N 3 5)
      (N 4 4) (N 4 5) (N 5 5) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [mkSymSix, hrow0, hcol0, hN.apply_symm]

private def checkSymSix : Bool :=
  forallFin 6 fun a₁ ↦
    guardNe a₁ [1] <|
    tryEdge 6 1 a₁.val e0Six fun u ↦
  forallFin 6 fun a₂ ↦
    guardNe a₂ [1, a₁, 2] <|
    tryEdge 6 a₁.val a₂.val u fun u ↦
  forallFin 6 fun a₃ ↦
    guardNe a₃ [1, a₁, a₂, 3] <|
    tryEdge 6 a₂.val a₃.val u fun u ↦
  forallFin 6 fun a₄ ↦
    guardNe a₄ [1, a₁, a₂, a₃, 4] <|
    tryEdge 6 a₃.val a₄.val u fun u ↦
  forallFin 6 fun a₅ ↦
    guardNe a₅ [1, a₁, a₂, a₃, a₄, 5] <|
    tryEdge 6 a₄.val a₅.val u fun u ↦
    tryEdge 6 2 a₂.val u fun u ↦
  forallFin 6 fun b₂ ↦
    guardNe b₂ [2, a₂] <|
    tryEdge 6 a₂.val b₂.val u fun u ↦
  forallFin 6 fun b₃ ↦
    guardNe b₃ [2, a₂, b₂, 3, a₃] <|
    tryEdge 6 b₂.val b₃.val u fun u ↦
  forallFin 6 fun b₄ ↦
    guardNe b₄ [2, a₂, b₂, b₃, 4, a₄] <|
    tryEdge 6 b₃.val b₄.val u fun u ↦
  forallFin 6 fun b₅ ↦
    guardNe b₅ [2, a₂, b₂, b₃, b₄, 5, a₅] <|
    tryEdge 6 b₄.val b₅.val u fun u ↦
    tryEdge 6 3 a₃.val u fun u ↦
    tryEdge 6 a₃.val b₃.val u fun u ↦
  forallFin 6 fun c₃ ↦
    guardNe c₃ [3, a₃, b₃] <|
    tryEdge 6 b₃.val c₃.val u fun u ↦
  forallFin 6 fun c₄ ↦
    guardNe c₄ [3, a₃, b₃, c₃, 4, a₄, b₄] <|
    tryEdge 6 c₃.val c₄.val u fun u ↦
  forallFin 6 fun c₅ ↦
    guardNe c₅ [3, a₃, b₃, c₃, c₄, 5, a₅, b₅] <|
    tryEdge 6 c₄.val c₅.val u fun u ↦
    tryEdge 6 4 a₄.val u fun u ↦
    tryEdge 6 a₄.val b₄.val u fun u ↦
    tryEdge 6 b₄.val c₄.val u fun u ↦
  forallFin 6 fun d₄ ↦
    guardNe d₄ [4, a₄, b₄, c₄] <|
    tryEdge 6 c₄.val d₄.val u fun u ↦
  forallFin 6 fun d₅ ↦
    guardNe d₅ [4, a₄, b₄, c₄, d₄, 5, a₅, b₅, c₅] <|
    tryEdge 6 d₄.val d₅.val u fun u ↦
    tryEdge 6 5 a₅.val u fun u ↦
    tryEdge 6 a₅.val b₅.val u fun u ↦
    tryEdge 6 b₅.val c₅.val u fun u ↦
    tryEdge 6 c₅.val d₅.val u fun u ↦
  forallFin 6 fun e₅ ↦
    guardNe e₅ [5, a₅, b₅, c₅, d₅] <|
    tryEdge 6 d₅.val e₅.val u fun _ ↦
    ((a₁.val == 3 && a₂.val == 0 && a₃.val == 5 && a₄.val == 2 && a₅.val == 4 &&
      b₂.val == 4 && b₃.val == 1 && b₄.val == 5 && b₅.val == 3 &&
      c₃.val == 4 && c₄.val == 0 && c₅.val == 2 &&
      d₄.val == 3 && d₅.val == 1 && e₅.val == 0) ||
     (a₁.val == 3 && a₂.val == 5 && a₃.val == 0 && a₄.val == 2 && a₅.val == 4 &&
      b₂.val == 1 && b₃.val == 4 && b₄.val == 0 && b₅.val == 3 &&
      c₃.val == 1 && c₄.val == 5 && c₅.val == 2 &&
      d₄.val == 3 && d₅.val == 1 && e₅.val == 0))

private lemma checkSymSix_ok : checkSymSix = true := by decide

private lemma checkSymSix_sound (N : Matrix (Fin 6) (Fin 6) (Fin 6))
    (hN : IsSymmetricHarmonicMatrix N) (hrow0 : ∀ j : Fin 6, N 0 j = j)
    (hcol0 : ∀ i : Fin 6, N i 0 = i) :
    N = harmonicSix ∨ N = harmonicSixDegenerate := by
  have h := checkSymSix_ok
  have hu : MaskUpTo N 5 e0Six := maskUpTo_e0Six hrow0
  have h21 : N 2 1 = N 1 2 := hN.apply_symm 1 2
  have h31 : N 3 1 = N 1 3 := hN.apply_symm 1 3
  have h32 : N 3 2 = N 2 3 := hN.apply_symm 2 3
  have h41 : N 4 1 = N 1 4 := hN.apply_symm 1 4
  have h42 : N 4 2 = N 2 4 := hN.apply_symm 2 4
  have h43 : N 4 3 = N 3 4 := hN.apply_symm 3 4
  have h51 : N 5 1 = N 1 5 := hN.apply_symm 1 5
  have h52 : N 5 2 = N 2 5 := hN.apply_symm 2 5
  have h53 : N 5 3 = N 3 5 := hN.apply_symm 3 5
  have h54 : N 5 4 = N 4 5 := hN.apply_symm 4 5
  have hm := hN.isHarmonicMatrix
  have h := forallFin_apply h (N 1 1)
  have h := of_guardNe_row_col hN 1 1 [0] [] (by decide) (by decide) (by simp [hcol0]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 1 0 (hcol0 1) rfl (by decide) hu h
  have h := forallFin_apply h (N 1 2)
  have h := of_guardNe_row_col hN 1 2 [0, 1] [0]
    (by decide) (by decide) (by simp [hcol0, hrow0]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 1 1 rfl rfl (by decide) hu h
  have h := forallFin_apply h (N 1 3)
  have h := of_guardNe_row_col hN 1 3 [0, 1, 2] [0]
    (by decide) (by decide) (by simp [hcol0, hrow0]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 1 2 rfl rfl (by decide) hu h
  have h := forallFin_apply h (N 1 4)
  have h := of_guardNe_row_col hN 1 4 [0, 1, 2, 3] [0]
    (by decide) (by decide) (by simp [hcol0, hrow0]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 1 3 rfl rfl (by decide) hu h
  have h := forallFin_apply h (N 1 5)
  have h := of_guardNe_row_col hN 1 5 [0, 1, 2, 3, 4] [0]
    (by decide) (by decide) (by simp [hcol0, hrow0]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 1 4 rfl rfl (by decide) hu h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 2 0 (hcol0 2) h21 (by decide) hu h
  have h := forallFin_apply h (N 2 2)
  have h := of_guardNe_row_col hN 2 2 [0, 1] [] (by decide) (by decide) (by simp [hcol0, h21]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 2 1 h21 rfl (by decide) hu h
  have h := forallFin_apply h (N 2 3)
  have h := of_guardNe_row_col hN 2 3 [0, 1, 2] [0, 1]
    (by decide) (by decide) (by simp [hcol0, hrow0, h21]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 2 2 rfl rfl (by decide) hu h
  have h := forallFin_apply h (N 2 4)
  have h := of_guardNe_row_col hN 2 4 [0, 1, 2, 3] [0, 1]
    (by decide) (by decide) (by simp [hcol0, hrow0, h21]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 2 3 rfl rfl (by decide) hu h
  have h := forallFin_apply h (N 2 5)
  have h := of_guardNe_row_col hN 2 5 [0, 1, 2, 3, 4] [0, 1]
    (by decide) (by decide) (by simp [hcol0, hrow0, h21]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 2 4 rfl rfl (by decide) hu h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 3 0 (hcol0 3) h31 (by decide) hu h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 3 1 h31 h32 (by decide) hu h
  have h := forallFin_apply h (N 3 3)
  have h := of_guardNe_row_col hN 3 3 [0, 1, 2] []
    (by decide) (by decide) (by simp [hcol0, h31, h32]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 3 2 h32 rfl (by decide) hu h
  have h := forallFin_apply h (N 3 4)
  have h := of_guardNe_row_col hN 3 4 [0, 1, 2, 3] [0, 1, 2]
    (by decide) (by decide) (by simp [hcol0, hrow0, h31, h32]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 3 3 rfl rfl (by decide) hu h
  have h := forallFin_apply h (N 3 5)
  have h := of_guardNe_row_col hN 3 5 [0, 1, 2, 3, 4] [0, 1, 2]
    (by decide) (by decide) (by simp [hcol0, hrow0, h31, h32]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 3 4 rfl rfl (by decide) hu h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 4 0 (hcol0 4) h41 (by decide) hu h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 4 1 h41 h42 (by decide) hu h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 4 2 h42 h43 (by decide) hu h
  have h := forallFin_apply h (N 4 4)
  have h := of_guardNe_row_col hN 4 4 [0, 1, 2, 3] []
    (by decide) (by decide) (by simp [hcol0, h41, h42, h43]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 4 3 h43 rfl (by decide) hu h
  have h := forallFin_apply h (N 4 5)
  have h := of_guardNe_row_col hN 4 5 [0, 1, 2, 3, 4] [0, 1, 2, 3]
    (by decide) (by decide) (by simp [hcol0, hrow0, h41, h42, h43]) h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 4 4 rfl rfl (by decide) hu h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 5 0 (hcol0 5) h51 (by decide) hu h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 5 1 h51 h52 (by decide) hu h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 5 2 h52 h53 (by decide) hu h
  obtain ⟨u, h, hu⟩ := of_tryEdge hm 5 3 h53 h54 (by decide) hu h
  have h := forallFin_apply h (N 5 5)
  have h := of_guardNe_row_col hN 5 5 [0, 1, 2, 3, 4] []
    (by decide) (by decide) (by simp [hcol0, h51, h52, h53, h54]) h
  obtain ⟨u, h, _⟩ := of_tryEdge hm 5 4 h54 rfl (by decide) hu h
  rw [Bool.or_eq_true] at h
  rcases h with h6 | h6d
  · left
    simp only [Bool.and_eq_true, beq_iff_eq] at h6
    rcases h6 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h11, h12⟩, h13⟩, h14⟩, h15⟩,
      h22⟩, h23⟩, h24⟩, h25⟩, h33⟩, h34⟩, h35⟩, h44⟩, h45⟩, h55⟩
    rw [eq_mkSymSix N hN hrow0 hcol0,
      show N 1 1 = 3 from Fin.ext h11, show N 1 2 = 0 from Fin.ext h12,
      show N 1 3 = 5 from Fin.ext h13, show N 1 4 = 2 from Fin.ext h14,
      show N 1 5 = 4 from Fin.ext h15, show N 2 2 = 4 from Fin.ext h22,
      show N 2 3 = 1 from Fin.ext h23, show N 2 4 = 5 from Fin.ext h24,
      show N 2 5 = 3 from Fin.ext h25, show N 3 3 = 4 from Fin.ext h33,
      show N 3 4 = 0 from Fin.ext h34, show N 3 5 = 2 from Fin.ext h35,
      show N 4 4 = 3 from Fin.ext h44, show N 4 5 = 1 from Fin.ext h45,
      show N 5 5 = 0 from Fin.ext h55]
    exact finMatrix_eq_of_checkFinMatEqB (by decide)
  · right
    simp only [Bool.and_eq_true, beq_iff_eq] at h6d
    rcases h6d with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h11, h12⟩, h13⟩, h14⟩, h15⟩,
      h22⟩, h23⟩, h24⟩, h25⟩, h33⟩, h34⟩, h35⟩, h44⟩, h45⟩, h55⟩
    rw [eq_mkSymSix N hN hrow0 hcol0,
      show N 1 1 = 3 from Fin.ext h11, show N 1 2 = 5 from Fin.ext h12,
      show N 1 3 = 0 from Fin.ext h13, show N 1 4 = 2 from Fin.ext h14,
      show N 1 5 = 4 from Fin.ext h15, show N 2 2 = 1 from Fin.ext h22,
      show N 2 3 = 4 from Fin.ext h23, show N 2 4 = 0 from Fin.ext h24,
      show N 2 5 = 3 from Fin.ext h25, show N 3 3 = 1 from Fin.ext h33,
      show N 3 4 = 5 from Fin.ext h34, show N 3 5 = 2 from Fin.ext h35,
      show N 4 4 = 3 from Fin.ext h44, show N 4 5 = 1 from Fin.ext h45,
      show N 5 5 = 0 from Fin.ext h55]
    exact finMatrix_eq_of_checkFinMatEqB (by decide)

/-- Classification at order `6` for symmetric harmonic matrices: every symmetric harmonic
matrix of order `6` is isomorphic to either `harmonicSix` (fundamental) or
`harmonicSixDegenerate` (first-order degenerate). -/
theorem matrixIso_harmonicSix_or_degenerate_of_isSymmetricHarmonicMatrix :
    ∀ M : Matrix (Fin 6) (Fin 6) (Fin 6),
      IsSymmetricHarmonicMatrix M →
        MatrixIso M harmonicSix ∨ MatrixIso M harmonicSixDegenerate := by
  intro M hM
  obtain ⟨N, hN, hiso, hrow0, hcol0⟩ :=
    exists_matrixIso_rowZero_id_of_isSymmetricHarmonicMatrix (by decide : 0 < 6) hM
  rcases checkSymSix_sound N hN hrow0 hcol0 with h6 | h6d
  · left
    rw [h6] at hiso
    exact hiso
  · right
    rw [h6d] at hiso
    exact hiso

/-- An explicit asymmetric harmonic matrix of order `6` (`0`-indexed), demonstrating that
omitting transpose symmetry admits harmonic structures outside the isomorphism classes of both
`harmonicSix` and `harmonicSixDegenerate`. -/
def asymmetricHarmonicSix : Matrix (Fin 6) (Fin 6) (Fin 6) :=
  ![![0, 1, 2, 3, 4, 5],
    ![1, 0, 2, 5, 4, 3],
    ![2, 0, 3, 5, 1, 4],
    ![3, 1, 5, 0, 4, 2],
    ![4, 0, 5, 3, 2, 1],
    ![5, 2, 4, 1, 3, 0]]

/-- `asymmetricHarmonicSix` is a harmonic matrix. -/
theorem isHarmonicMatrix_asymmetricHarmonicSix :
    IsHarmonicMatrix asymmetricHarmonicSix :=
  isHarmonicMatrix_of_checkHarmB asymmetricHarmonicSix (by decide)

/-- `asymmetricHarmonicSix` is not a symmetric harmonic matrix. -/
theorem not_isSymmetricHarmonicMatrix_asymmetricHarmonicSix :
    ¬ IsSymmetricHarmonicMatrix asymmetricHarmonicSix := by
  intro hsym
  have h12 : asymmetricHarmonicSix 2 1 = asymmetricHarmonicSix 1 2 := hsym.apply_symm 1 2
  have hne : asymmetricHarmonicSix 2 1 ≠ asymmetricHarmonicSix 1 2 := by decide
  exact hne h12

/-- `asymmetricHarmonicSix` is not isomorphic to `harmonicSix`. -/
theorem not_matrixIso_asymmetricHarmonicSix_harmonicSix :
    ¬ MatrixIso asymmetricHarmonicSix harmonicSix := by
  intro hiso
  exact not_matrixIso_of_colOne_not_inj 1
    harmonicSix asymmetricHarmonicSix (by decide) (by decide) (by decide) 1 2
    (by decide) (by decide) hiso.symm

/-- `asymmetricHarmonicSix` is not isomorphic to `harmonicSixDegenerate`. -/
theorem not_matrixIso_asymmetricHarmonicSix_harmonicSixDegenerate :
    ¬ MatrixIso asymmetricHarmonicSix harmonicSixDegenerate := by
  intro hiso
  exact not_matrixIso_of_colOne_not_inj 1
    harmonicSixDegenerate asymmetricHarmonicSix (by decide) (by decide) (by decide) 1 2
    (by decide) (by decide) hiso.symm

end Classification

/-! ### Second-order degenerate harmonic matrices and order-8 comparison -/

section SecondOrderAndEight

/-- A square `n × n` matrix `M` over `Fin n` is a second-order degenerate harmonic matrix if
`M` is harmonic (`IsHarmonicMatrix M`) while its transpose `Mᵀ` is not harmonic
(`¬ IsHarmonicMatrix Mᵀ`). -/
def IsSecondOrderDegenerateHarmonicMatrix {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Fin n)) : Prop :=
  IsHarmonicMatrix M ∧ ¬ IsHarmonicMatrix Mᵀ

/-- Definitional unfolding of `IsSecondOrderDegenerateHarmonicMatrix`. -/
lemma isSecondOrderDegenerateHarmonicMatrix_def {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Fin n)) :
    IsSecondOrderDegenerateHarmonicMatrix M ↔ IsHarmonicMatrix M ∧ ¬ IsHarmonicMatrix Mᵀ :=
  Iff.rfl

/-- Characterization of `IsSecondOrderDegenerateHarmonicMatrix`. -/
@[simp, grind =]
lemma isSecondOrderDegenerateHarmonicMatrix_iff {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} :
    IsSecondOrderDegenerateHarmonicMatrix M ↔ IsHarmonicMatrix M ∧ ¬ IsHarmonicMatrix Mᵀ :=
  Iff.rfl

/-- A second-order degenerate harmonic matrix is harmonic. -/
theorem IsSecondOrderDegenerateHarmonicMatrix.isHarmonicMatrix {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsSecondOrderDegenerateHarmonicMatrix M) :
    IsHarmonicMatrix M :=
  hM.1

/-- The transpose of a second-order degenerate harmonic matrix is not harmonic. -/
theorem IsSecondOrderDegenerateHarmonicMatrix.not_isHarmonicMatrix_transpose {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsSecondOrderDegenerateHarmonicMatrix M) :
    ¬ IsHarmonicMatrix Mᵀ :=
  hM.2

/-- A second-order degenerate harmonic matrix does not equal its own transpose. -/
theorem IsSecondOrderDegenerateHarmonicMatrix.not_transpose_eq {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsSecondOrderDegenerateHarmonicMatrix M) :
    Mᵀ ≠ M := by
  intro ht
  exact hM.2 (ht ▸ hM.1)

/-- A second-order degenerate harmonic matrix is not a symmetric harmonic matrix. -/
theorem IsSecondOrderDegenerateHarmonicMatrix.not_isSymmetricHarmonicMatrix {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Fin n)} (hM : IsSecondOrderDegenerateHarmonicMatrix M) :
    ¬ IsSymmetricHarmonicMatrix M :=
  fun hsym ↦ hM.not_transpose_eq hsym.2

/-- The order-`8` first-order degenerate harmonic matrix `{A'_μ}^(8)` (`0`-indexed). -/
def harmonicEightDegenerate : Matrix (Fin 8) (Fin 8) (Fin 8) :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 3, 7, 5, 2, 0, 4, 6],
    ![2, 7, 4, 1, 6, 3, 0, 5],
    ![3, 5, 1, 7, 0, 6, 2, 4],
    ![4, 2, 6, 0, 7, 1, 5, 3],
    ![5, 0, 3, 6, 1, 4, 7, 2],
    ![6, 4, 0, 2, 5, 7, 3, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0]]

/-- `harmonicEightDegenerate` is a dihedral harmonic matrix. -/
theorem isDihedralHarmonicMatrix_harmonicEightDegenerate :
    IsDihedralHarmonicMatrix harmonicEightDegenerate :=
  isDihedralHarmonicMatrix_of_checkDihedralB harmonicEightDegenerate (by decide)

/-- `harmonicEightDegenerate` is a harmonic matrix. -/
theorem isHarmonicMatrix_harmonicEightDegenerate : IsHarmonicMatrix harmonicEightDegenerate :=
  isDihedralHarmonicMatrix_harmonicEightDegenerate.isHarmonicMatrix

/-- `harmonicEightDegenerate` is a symmetric harmonic matrix. -/
theorem isSymmetricHarmonicMatrix_harmonicEightDegenerate :
    IsSymmetricHarmonicMatrix harmonicEightDegenerate :=
  isDihedralHarmonicMatrix_harmonicEightDegenerate.isSymmetricHarmonicMatrix

/-- `harmonicEight` and `harmonicEightDegenerate` are not isomorphic (`A_μ^(8) ≇ {A'_μ}^(8)`):
column `1` is an `8`-cycle in `harmonicEight`, whereas in `harmonicEightDegenerate` it
decomposes into a `3`-cycle `(0 1 3)`, a `4`-cycle `(2 7 6 4)`, and a fixed point `5`
(all satisfying `f^[12] y = y`). -/
theorem not_matrixIso_harmonicEight_harmonicEightDegenerate :
    ¬ MatrixIso harmonicEight harmonicEightDegenerate :=
  not_matrixIso_of_colOne_iterate 1
    harmonicEight harmonicEightDegenerate (by decide) (by decide) 12 0 (by decide) (by decide)

/-- `harmonicEightDegenerate` is a first-order degenerate harmonic matrix. -/
theorem isFirstOrderDegenerateHarmonicMatrix_harmonicEightDegenerate :
    IsFirstOrderDegenerateHarmonicMatrix harmonicEightDegenerate := by
  refine isFirstOrderDegenerateHarmonicMatrix_of_isDihedralHarmonicMatrix
    isDihedralHarmonicMatrix_harmonicEightDegenerate fun hn hiso ↦ ?_
  have hne : harmonicEight = fundamentalHarmonic 8 hn := harmonicEight_eq_fundamentalHarmonic
  exact not_matrixIso_harmonicEight_harmonicEightDegenerate
    (hne ▸ hiso.symm)

/-- Under elimination of the secondary diagonal band `B`, the surviving upper-left region
`M^{up}` and lower-right region `M^{down}` of `harmonicEightDegenerate` fail to land in the
reduced alphabet `Fin 6`: `(1, 2), (2, 1) ∈ upperLeftRegion 8` and
`(5, 6), (6, 5) ∈ lowerRightRegion 8` carry entry `7` (`8` in `1`-based indexing), while rows `1`
and `2` of `M^{up}` and rows `5` and `6` of `M^{down}` omit `0` (`1` in `1`-based indexing). -/
theorem not_reducedAlphabet_harmonicEightDegenerate :
    ((1 : Fin 8), (2 : Fin 8)) ∈ upperLeftRegion 8 ∧
    ((2 : Fin 8), (1 : Fin 8)) ∈ upperLeftRegion 8 ∧
    ((5 : Fin 8), (6 : Fin 8)) ∈ lowerRightRegion 8 ∧
    ((6 : Fin 8), (5 : Fin 8)) ∈ lowerRightRegion 8 ∧
    (harmonicEightDegenerate 1 2).val = 7 ∧
    (harmonicEightDegenerate 2 1).val = 7 ∧
    (harmonicEightDegenerate 5 6).val = 7 ∧
    (harmonicEightDegenerate 6 5).val = 7 ∧
    (∀ j : Fin 8, ((1 : Fin 8), j) ∈ upperLeftRegion 8 → harmonicEightDegenerate 1 j ≠ 0) ∧
    (∀ j : Fin 8, ((5 : Fin 8), j) ∈ lowerRightRegion 8 → harmonicEightDegenerate 5 j ≠ 0) := by
  refine ⟨by simp, by simp, by simp, by simp,
    by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp only [mem_upperLeftRegion_iff]
    decide
  · simp only [mem_lowerRightRegion_iff]
    decide

/-- Unlike `harmonicEight`, `harmonicEightDegenerate` does not admit unclamped secondary-band
reduction into `Fin 6`, since `(1, 2)` lies outside `inSecondaryBand 8` while
`(harmonicEightDegenerate 1 2).val = 7 ≥ 6`. -/
theorem not_admitsSecondaryBandReduction_harmonicEightDegenerate :
    ¬ AdmitsSecondaryBandReduction harmonicEightDegenerate := by
  intro hadm
  have hnot : ¬ inSecondaryBand 8 1 2 := by rw [inSecondaryBand_iff]; decide
  have hlt := hadm.1 1 2 hnot
  have hval : (harmonicEightDegenerate 1 2).val = 7 := by decide
  omega

/-- The unclamped secondary-band reduction `secondaryBandReduceRaw harmonicEightDegenerate` takes
value `7` (`≥ 6`) at `(1, 2)`, lying outside the reduced alphabet `Fin 6`. -/
theorem secondaryBandReduceRaw_harmonicEightDegenerate_out_of_range :
    (secondaryBandReduceRaw harmonicEightDegenerate 1 2).val = 7 ∧
      ¬ ((secondaryBandReduceRaw harmonicEightDegenerate 1 2).val < 6) := by
  decide

/-- The order-`8` second-order degenerate harmonic matrix `{A''_μ}^(8)` (`0`-indexed). -/
def harmonicEightSecondDegenerate : Matrix (Fin 8) (Fin 8) (Fin 8) :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 3, 7, 5, 2, 0, 4, 6],
    ![2, 7, 4, 1, 6, 3, 0, 5],
    ![3, 5, 1, 7, 0, 6, 2, 4],
    ![4, 2, 6, 0, 7, 1, 5, 3],
    ![5, 7, 3, 6, 1, 4, 0, 2],
    ![6, 4, 7, 2, 5, 0, 3, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0]]

/-- `harmonicEightSecondDegenerate` is a harmonic matrix. -/
theorem isHarmonicMatrix_harmonicEightSecondDegenerate :
    IsHarmonicMatrix harmonicEightSecondDegenerate :=
  isHarmonicMatrix_of_checkHarmB harmonicEightSecondDegenerate (by decide)

/-- `harmonicEightSecondDegenerate` fails main-diagonal transpose symmetry. -/
theorem not_transpose_eq_harmonicEightSecondDegenerate :
    harmonicEightSecondDegenerateᵀ ≠ harmonicEightSecondDegenerate := by
  intro ht
  have h15 : harmonicEightSecondDegenerate 5 1 = harmonicEightSecondDegenerate 1 5 :=
    congrFun (congrFun ht 1) 5
  have hne : harmonicEightSecondDegenerate 5 1 ≠ harmonicEightSecondDegenerate 1 5 := by decide
  exact hne h15

/-- `harmonicEightSecondDegenerate` fails secondary-diagonal symmetry. -/
theorem not_secDiag_harmonicEightSecondDegenerate :
    ¬ (∀ i j : Fin 8,
      harmonicEightSecondDegenerate i j =
        harmonicEightSecondDegenerate (Fin.rev j) (Fin.rev i)) := by
  intro hs
  have h12 := hs 1 2
  have hne :
      harmonicEightSecondDegenerate 1 2 ≠
        harmonicEightSecondDegenerate (Fin.rev 2) (Fin.rev 1) := by
    decide
  exact hne h12

/-- The transpose of `harmonicEightSecondDegenerate` is not harmonic: rows `1`, `2`, `5`, and `6`
contain repeated entries, and consecutive transitions such as `(7, 5)` (`8 → 6` in `1`-based
indexing) repeat across rows. -/
theorem not_isHarmonicMatrix_transpose_harmonicEightSecondDegenerate :
    ¬ IsHarmonicMatrix harmonicEightSecondDegenerateᵀ := by
  intro ht
  have hinj := ht.row_injective 1
  have h25 : harmonicEightSecondDegenerateᵀ 1 2 = harmonicEightSecondDegenerateᵀ 1 5 := by decide
  exact absurd (hinj h25) (by decide)

/-- Explicit verification of the repeated row entries and repeated consecutive transition `(7, 5)`
(`8 → 6` in `1`-based indexing) in `harmonicEightSecondDegenerateᵀ`. -/
theorem harmonicEightSecondDegenerate_transpose_violations :
    harmonicEightSecondDegenerateᵀ 1 2 = harmonicEightSecondDegenerateᵀ 1 5 ∧
    harmonicEightSecondDegenerateᵀ 2 1 = harmonicEightSecondDegenerateᵀ 2 6 ∧
    harmonicEightSecondDegenerateᵀ 5 1 = harmonicEightSecondDegenerateᵀ 5 6 ∧
    harmonicEightSecondDegenerateᵀ 6 2 = harmonicEightSecondDegenerateᵀ 6 5 ∧
    (harmonicEightSecondDegenerateᵀ 1 2 = 7 ∧ harmonicEightSecondDegenerateᵀ 1 3 = 5) ∧
    (harmonicEightSecondDegenerateᵀ 2 6 = 7 ∧ harmonicEightSecondDegenerateᵀ 2 7 = 5) := by
  decide

/-- `harmonicEightSecondDegenerate` is a second-order degenerate harmonic matrix. -/
theorem isSecondOrderDegenerateHarmonicMatrix_harmonicEightSecondDegenerate :
    IsSecondOrderDegenerateHarmonicMatrix harmonicEightSecondDegenerate :=
  ⟨isHarmonicMatrix_harmonicEightSecondDegenerate,
    not_isHarmonicMatrix_transpose_harmonicEightSecondDegenerate⟩

/-- `harmonicEightSecondDegenerate` does not admit unclamped secondary-band reduction into
`Fin 6`, since `(1, 2)` lies outside `inSecondaryBand 8` while
`(harmonicEightSecondDegenerate 1 2).val = 7 ≥ 6`. -/
theorem not_admitsSecondaryBandReduction_harmonicEightSecondDegenerate :
    ¬ AdmitsSecondaryBandReduction harmonicEightSecondDegenerate := by
  intro hadm
  have hnot : ¬ inSecondaryBand 8 1 2 := by rw [inSecondaryBand_iff]; decide
  have hlt := hadm.1 1 2 hnot
  have hval : (harmonicEightSecondDegenerate 1 2).val = 7 := by decide
  omega

/-- `harmonicEight` and `harmonicEightSecondDegenerate` are not isomorphic
(`A_μ^(8) ≇ {A''_μ}^(8)`), since column `1` of `harmonicEightSecondDegenerate` repeats value `7`
at indices `2` and `5`. -/
theorem not_matrixIso_harmonicEight_harmonicEightSecondDegenerate :
    ¬ MatrixIso harmonicEight harmonicEightSecondDegenerate :=
  not_matrixIso_of_colOne_not_inj 1
    harmonicEight harmonicEightSecondDegenerate (by decide) (by decide) (by decide)
    2 5 (by decide) (by decide)

/-- `harmonicEightDegenerate` and `harmonicEightSecondDegenerate` are not isomorphic
(`{A'_μ}^(8) ≇ {A''_μ}^(8)`), since column `1` of `harmonicEightDegenerate` is injective
whereas column `1` of `harmonicEightSecondDegenerate` repeats value `7` at indices `2` and `5`. -/
theorem not_matrixIso_harmonicEightDegenerate_harmonicEightSecondDegenerate :
    ¬ MatrixIso harmonicEightDegenerate harmonicEightSecondDegenerate :=
  not_matrixIso_of_colOne_not_inj 1
    harmonicEightDegenerate harmonicEightSecondDegenerate (by decide) (by decide) (by decide)
    2 5 (by decide) (by decide)

/-- The `8 × 8` matrix obtained from `harmonicEight` when row `2` (`3` in `1`-based indexing) is
written as `[2, 0, 4, 1, 0, 3, 4, 5]`, repeating symbols `0` and `4` in place of `6` and `7`. -/
def harmonicEightDisplayTypo : Matrix (Fin 8) (Fin 8) (Fin 8) :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 3, 0, 5, 2, 7, 4, 6],
    ![2, 0, 4, 1, 0, 3, 4, 5],
    ![3, 5, 1, 7, 0, 6, 2, 4],
    ![4, 2, 6, 0, 7, 1, 5, 3],
    ![5, 7, 3, 6, 1, 4, 0, 2],
    ![6, 4, 7, 2, 5, 0, 3, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0]]

/-- `harmonicEightDisplayTypo` is not a harmonic matrix because its row `2` fails injectivity
(`harmonicEightDisplayTypo 2 1 = 0 = harmonicEightDisplayTypo 2 4`). -/
theorem not_isHarmonicMatrix_harmonicEightDisplayTypo :
    ¬ IsHarmonicMatrix harmonicEightDisplayTypo := by
  intro hm
  have h14 : harmonicEightDisplayTypo 2 1 = harmonicEightDisplayTypo 2 4 := by decide
  exact absurd (hm.row_injective 2 h14) (by decide)

end SecondOrderAndEight

end Papers.arxiv_2506_16414
