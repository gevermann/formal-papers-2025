module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Huang, Jungong Xue, "Exact deflation
   for accurate SVD computation of nonnegative bidiagonal products of arbitrary rank",
   arXiv:2510.10502, https://arxiv.org/abs/2510.10502v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10502.BDRep
public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.LinearAlgebra.Matrix.Adjugate
public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg

import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total Nonnegativity, Minor Perturbations, and Koev's Singular-Value Bound

This module establishes rectangular total nonnegativity (`Matrix.IsTotallyNonnegRect`,
`Matrix.IsTotallyNonneg`) of nonnegative bidiagonal factors, chains (`BidiagProd`), and condensed
representations (`BDRep`), together with relative compound-minor perturbations, exact rank
preservation, and Koev's singular-value relative perturbation theorem
(`JOMP-FinalVersion.tex`, `arXiv:2510.10502v1`, Section 1,
line 192 and Section 4.3, lines 853, 865–873), under standard Lean
axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_10502

open Matrix Finset
open scoped InnerProductSpace

/-! ### 1. Rectangular total nonnegativity and bidiagonal factor closure -/

section CompoundNonneg

/-- Equivalence between `Fin k ↪o Fin d` and compound-matrix indices `Fin (d.choose k)`. -/
noncomputable def orderEmbChooseEquiv (d k : ℕ) : (Fin k ↪o Fin d) ≃ Fin (d.choose k) :=
  Set.powersetCard.ofFinEmbEquiv.trans (Set.powersetCard.finChooseEquiv d k)

/-- Evaluating `Matrix.compound k A` at `orderEmbChooseEquiv` indices gives the minor det. -/
theorem compound_orderEmbChooseEquiv {m n k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (α : Fin k ↪o Fin m) (β : Fin k ↪o Fin n) :
    Matrix.compound k A (orderEmbChooseEquiv m k α) (orderEmbChooseEquiv n k β) =
      (A.submatrix α β).det := by
  have hα := (orderEmbChooseEquiv m k).symm_apply_apply α
  have hβ := (orderEmbChooseEquiv n k).symm_apply_apply β
  rw [Matrix.compound_apply]; dsimp [orderEmbChooseEquiv] at hα hβ ⊢; rw [hα, hβ]

/-- Equivalence between `A.IsTotallyNonnegRect` and entrywise nonnegativity of all compound
matrices `Matrix.compound k A`. -/
theorem isTotallyNonnegRect_iff_compound_nonneg {m n : ℕ} {R : Type*} [CommRing R]
    [PartialOrder R] {A : Matrix (Fin m) (Fin n) R} :
    A.IsTotallyNonnegRect ↔
      ∀ k (r : Fin (m.choose k)) (c : Fin (n.choose k)), 0 ≤ Matrix.compound k A r c :=
  ⟨fun h k r c ↦ by
     rw [Matrix.compound_apply]
     exact h (OrderEmbedding.strictMono _) (OrderEmbedding.strictMono _),
   fun h k rows cols hr hc ↦ by
     have hdet : Matrix.compound k A (orderEmbChooseEquiv m k (.ofStrictMono rows hr))
         (orderEmbChooseEquiv n k (.ofStrictMono cols hc)) = (A.submatrix rows cols).det :=
       compound_orderEmbChooseEquiv A (.ofStrictMono rows hr) (.ofStrictMono cols hc)
     rw [← hdet]; exact h k _ _⟩

/-- Characterization of `Matrix.IsTotallyNonnegRect` via all `k × k` order-embedded submatrix
minors. -/
theorem isTotallyNonnegRect_iff_forall_orderEmb {m n : ℕ} {R : Type*} [CommRing R]
    [PartialOrder R] {A : Matrix (Fin m) (Fin n) R} :
    A.IsTotallyNonnegRect ↔
      ∀ k (α : Fin k ↪o Fin m) (β : Fin k ↪o Fin n), 0 ≤ (A.submatrix α β).det :=
  ⟨fun h _ _ _ ↦ h (OrderEmbedding.strictMono _) (OrderEmbedding.strictMono _),
   fun h _ r c hr hc ↦ h _ (.ofStrictMono r hr) (.ofStrictMono c hc)⟩

/-- Minor determinant formula for `Matrix.rectDiagMatrix d` on order embeddings `α` and `β`. -/
theorem det_submatrix_rectDiagMatrix {n m k : ℕ} {R : Type*} [CommRing R]
    (d : Fin (min n m) → R) (α : Fin k ↪o Fin n) (β : Fin k ↪o Fin m) :
    ((Matrix.rectDiagMatrix d).submatrix α β).det =
      if h : ∀ i : Fin k, (α i : ℕ) = (β i : ℕ) then
        ∏ i : Fin k, d ⟨α i, Nat.lt_min.mpr ⟨(α i).2, h i ▸ (β i).2⟩⟩
      else 0 := by
  by_cases h : ∀ i : Fin k, (α i : ℕ) = (β i : ℕ)
  · rw [dite_eq_left h]
    have hdiag : (Matrix.rectDiagMatrix d).submatrix α β =
        Matrix.diagonal (fun i : Fin k ↦ d ⟨α i, Nat.lt_min.mpr ⟨(α i).2, h i ▸ (β i).2⟩⟩) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.rectDiagMatrix_apply, dite_eq_left (h i)]
      · have hne : (α i : ℕ) ≠ (β j : ℕ) := by rw [h i]; exact fun e ↦ hij (β.injective (Fin.ext e))
        simp [Matrix.rectDiagMatrix_apply, hij, dite_eq_right hne]
    rw [hdiag, Matrix.det_diagonal]
  · rw [dite_eq_right h]
    by_cases hex : ∃ i : Fin k, ∀ j : Fin k, (α i : ℕ) ≠ (β j : ℕ)
    · obtain ⟨i, hi⟩ := hex
      exact det_eq_zero_of_row_eq_zero i fun j ↦ by
        simp [Matrix.rectDiagMatrix_apply, dite_eq_right (hi j)]
    · push Not at hex; choose f hf using hex
      have hfm : StrictMono f := fun i₁ i₂ hi ↦
        β.strictMono.lt_iff_lt.mp (Fin.lt_def.mpr (by rw [← hf i₁, ← hf i₂]; exact α.strictMono hi))
      have hfid : f = id := hfm.eq_of_range_eq strictMono_id
        (by rw [(Finite.injective_iff_bijective.mp hfm.injective).2.range_eq, Set.range_id])
      exact absurd (fun i ↦ by simpa [hfid] using hf i) h

section OrderedCommRing
variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]

/-- The square identity matrix is rectangularly totally nonnegative. -/
theorem isTotallyNonnegRect_one (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) R).IsTotallyNonnegRect :=
  (Matrix.isTotallyNonnegRect_iff_isTotallyNonneg _).mpr Matrix.IsTotallyNonneg.one

/-- Every nonnegative `Matrix.rectDiagMatrix d` is rectangularly totally nonnegative. -/
theorem isTotallyNonnegRect_rectDiagMatrix {n m : ℕ} {d : Fin (min n m) → R}
    (hd : ∀ i, 0 ≤ d i) : (Matrix.rectDiagMatrix d).IsTotallyNonnegRect := by
  rw [isTotallyNonnegRect_iff_forall_orderEmb]; intro k α β
  rw [det_submatrix_rectDiagMatrix]
  split_ifs; exacts [Finset.prod_nonneg fun _ _ ↦ hd _, le_rfl]

/-- Every square nonnegative `Matrix.rectDiagMatrix d` is totally nonnegative. -/
theorem isTotallyNonneg_rectDiagMatrix {n : ℕ} {d : Fin (min n n) → R} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.rectDiagMatrix d).IsTotallyNonneg :=
  (Matrix.isTotallyNonnegRect_iff_isTotallyNonneg _).mp (isTotallyNonnegRect_rectDiagMatrix hd)

/-- Every rectangular identity matrix `rectId n m R` is rectangularly totally nonnegative. -/
theorem isTotallyNonnegRect_rectId (n m : ℕ) : (rectId n m R).IsTotallyNonnegRect := by
  rw [show rectId n m R = Matrix.rectDiagMatrix (m := n) (n := m) fun _ ↦ 1 by
    ext; simp [rectId_apply, Matrix.rectDiagMatrix_apply]]
  exact isTotallyNonnegRect_rectDiagMatrix fun _ ↦ zero_le_one

/-- Every square `rectId n n R` is totally nonnegative. -/
theorem isTotallyNonneg_rectId (n : ℕ) : (rectId n n R).IsTotallyNonneg :=
  (Matrix.isTotallyNonnegRect_iff_isTotallyNonneg _).mp (isTotallyNonnegRect_rectId n n)

/-- Every nonnegative elementary lower bidiagonal matrix `elemLow n p u v` is totally
nonnegative. -/
theorem isTotallyNonneg_elemLow (n p : ℕ) {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (elemLow n p u v).IsTotallyNonneg := by
  have hlow : (elemLow n p u v).IsLowerBidiagonal :=
    isLowerBidiagonal_bilow n p (p + 1) (fun _ ↦ u) (fun _ ↦ v)
  have hnn : ∀ a b, 0 ≤ elemLow n p u v a b :=
    bilow_apply_nonneg n p (p + 1) (fun _ _ _ ↦ hu) (fun _ _ _ ↦ hv)
  intro k; induction k with
  | zero => intro _ _ _ _; simp
  | succ d ih =>
    intro rows cols hrows hcols
    let M := (elemLow n p u v).submatrix rows cols
    rcases lt_trichotomy (rows 0 : ℕ) (cols 0 : ℕ) with hlt | heq | hgt
    · refine le_of_eq (Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ ?_).symm
      have := hcols.monotone (Fin.zero_le j); exact hlow (rows 0) (cols j) ⟨by omega, by omega⟩
    · have hzero : ∀ j : Fin d, M 0 j.succ = 0 := fun j ↦ by
        have := hcols (Fin.succ_pos j); exact hlow (rows 0) (cols j.succ) ⟨by omega, by omega⟩
      have hrest : (∑ x : Fin d, (-1 : R) ^ (x.succ : ℕ) * M 0 x.succ *
          (M.submatrix Fin.succ x.succ.succAbove).det) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [hzero x, mul_zero, zero_mul]
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, hrest, add_zero, Fin.val_zero, pow_zero,
        one_mul, Fin.succAbove_zero]
      exact mul_nonneg (hnn _ _)
        (ih (hrows.comp Fin.strictMono_succ) (hcols.comp Fin.strictMono_succ))
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq1 | hgt1
      · have hzero : ∀ i : Fin d, M i.succ 0 = 0 := fun i ↦ by
          have := hrows (Fin.succ_pos i); exact hlow (rows i.succ) (cols 0) ⟨by omega, by omega⟩
        have hrest : (∑ x : Fin d, (-1 : R) ^ (x.succ : ℕ) * M x.succ 0 *
            (M.submatrix x.succ.succAbove Fin.succ).det) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by rw [hzero x, mul_zero, zero_mul]
        rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, hrest, add_zero, Fin.val_zero,
          pow_zero, one_mul, Fin.succAbove_zero]
        exact mul_nonneg (hnn _ _)
          (ih (hrows.comp Fin.strictMono_succ) (hcols.comp Fin.strictMono_succ))
      · refine le_of_eq (Matrix.det_eq_zero_of_column_eq_zero 0 fun i ↦ ?_).symm
        have := hrows.monotone (Fin.zero_le i); exact hlow (rows i) (cols 0) ⟨by omega, by omega⟩

/-- Every nonnegative `elemLow n p u v` is rectangularly totally nonnegative. -/
theorem isTotallyNonnegRect_elemLow (n p : ℕ) {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (elemLow n p u v).IsTotallyNonnegRect :=
  (Matrix.isTotallyNonnegRect_iff_isTotallyNonneg _).mpr (isTotallyNonneg_elemLow n p hu hv)

/-- Every nonnegative `elemUpp n p u v` is totally nonnegative. -/
theorem isTotallyNonneg_elemUpp (n p : ℕ) {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (elemUpp n p u v).IsTotallyNonneg := by
  rw [← transpose_elemLow]; exact (isTotallyNonneg_elemLow n p hu hv).transpose

/-- Every nonnegative `elemUpp n p u v` is rectangularly totally nonnegative. -/
theorem isTotallyNonnegRect_elemUpp (n p : ℕ) {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (elemUpp n p u v).IsTotallyNonnegRect :=
  (Matrix.isTotallyNonnegRect_iff_isTotallyNonneg _).mpr (isTotallyNonneg_elemUpp n p hu hv)

end OrderedCommRing

section LinearOrderedCommRing
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Ascending range products of totally nonnegative square matrices are totally nonnegative. -/
theorem isTotallyNonnegRect_rangeProdAsc {n a b : ℕ} {F : ℕ → Matrix (Fin n) (Fin n) R}
    (hF : ∀ k, a ≤ k → k < b → (F k).IsTotallyNonnegRect) :
    (rangeProdAsc a b F).IsTotallyNonnegRect := by
  induction b with
  | zero => rw [rangeProdAsc_of_le (Nat.zero_le a)]; exact isTotallyNonnegRect_one n
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [rangeProdAsc_succ_right hab]
      exact (ih fun k hk1 hk2 ↦ hF k hk1 (Nat.lt_succ_of_lt hk2)).mul
        (hF b hab (Nat.lt_succ_self b))
    · rw [rangeProdAsc_of_le (by omega)]; exact isTotallyNonnegRect_one n

/-- Descending range products of totally nonnegative square matrices are totally nonnegative. -/
theorem isTotallyNonnegRect_rangeProdDesc {n a b : ℕ} {F : ℕ → Matrix (Fin n) (Fin n) R}
    (hF : ∀ k, a ≤ k → k < b → (F k).IsTotallyNonnegRect) :
    (rangeProdDesc a b F).IsTotallyNonnegRect := by
  rw [← Matrix.isTotallyNonnegRect_transpose_iff, transpose_rangeProdDesc]
  exact isTotallyNonnegRect_rangeProdAsc fun k hk1 hk2 ↦ (hF k hk1 hk2).transpose

/-- Heterogeneous chains `chainMatProd` of rectangularly totally nonnegative matrices preserve
`Matrix.IsTotallyNonnegRect`. -/
theorem isTotallyNonnegRect_chainMatProd (dims : ℕ → ℕ)
    (M : ∀ k : ℕ, Matrix (Fin (dims k)) (Fin (dims (k + 1))) R) {a b : ℕ} (hab : a ≤ b)
    (hM : ∀ k, a ≤ k → k < b → (M k).IsTotallyNonnegRect) :
    (chainMatProd dims M a b hab).IsTotallyNonnegRect := by
  induction hab with
  | refl => rw [chainMatProd_self]; exact isTotallyNonnegRect_one _
  | @step c hac ih =>
    rw [chainMatProd_succ_right dims M hac]
    exact (ih fun k hk1 hk2 ↦ hM k hk1 (Nat.lt_succ_of_lt hk2)).mul
      (hM c hac (Nat.lt_succ_self c))

/-- Every nonnegative `bilow n a b xBar x` is rectangularly totally nonnegative. -/
theorem isTotallyNonnegRect_bilow (n a b : ℕ) {xBar x : ℕ → R}
    (hxBar : ∀ p, a ≤ p → p < b → 0 ≤ xBar p) (hx : ∀ p, a ≤ p → p < b → 0 ≤ x p) :
    (bilow n a b xBar x).IsTotallyNonnegRect := by
  rw [bilow_eq_rangeProdAsc]
  exact isTotallyNonnegRect_rangeProdAsc fun p hp1 hp2 ↦
    isTotallyNonnegRect_elemLow n p (hxBar p hp1 hp2) (hx p hp1 hp2)

/-- Every nonnegative `bilow n a b xBar x` is totally nonnegative. -/
theorem isTotallyNonneg_bilow (n a b : ℕ) {xBar x : ℕ → R}
    (hxBar : ∀ p, a ≤ p → p < b → 0 ≤ xBar p) (hx : ∀ p, a ≤ p → p < b → 0 ≤ x p) :
    (bilow n a b xBar x).IsTotallyNonneg :=
  (Matrix.isTotallyNonnegRect_iff_isTotallyNonneg _).mp (isTotallyNonnegRect_bilow n a b hxBar hx)

/-- Every nonnegative `biupp n a b yBar y` is rectangularly totally nonnegative. -/
theorem isTotallyNonnegRect_biupp (n a b : ℕ) {yBar y : ℕ → R}
    (hyBar : ∀ p, a ≤ p → p < b → 0 ≤ yBar p) (hy : ∀ p, a ≤ p → p < b → 0 ≤ y p) :
    (biupp n a b yBar y).IsTotallyNonnegRect := by
  rw [← transpose_bilow]; exact (isTotallyNonnegRect_bilow n a b hyBar hy).transpose

/-- Every nonnegative `biupp n a b yBar y` is totally nonnegative. -/
theorem isTotallyNonneg_biupp (n a b : ℕ) {yBar y : ℕ → R}
    (hyBar : ∀ p, a ≤ p → p < b → 0 ≤ yBar p) (hy : ∀ p, a ≤ p → p < b → 0 ≤ y p) :
    (biupp n a b yBar y).IsTotallyNonneg :=
  (Matrix.isTotallyNonnegRect_iff_isTotallyNonneg _).mp (isTotallyNonnegRect_biupp n a b hyBar hy)

/-- Every nonnegative `BidiagFactor` evaluates to a rectangularly totally nonnegative matrix. -/
theorem BidiagFactor.isTotallyNonnegRect {n m : ℕ} {F : BidiagFactor n m R} (hF : F.IsNonneg) :
    F.eval.IsTotallyNonnegRect := by
  rw [BidiagFactor.eval_def]; split_ifs
  · exact (isTotallyNonnegRect_rectId n m).mul (isTotallyNonnegRect_biupp m _ _ hF.1 hF.2)
  · exact (isTotallyNonnegRect_bilow n _ _ hF.1 hF.2).mul (isTotallyNonnegRect_rectId n m)

/-- Every square nonnegative `BidiagFactor` evaluates to a totally nonnegative matrix. -/
theorem BidiagFactor.isTotallyNonneg {n : ℕ} {F : BidiagFactor n n R} (hF : F.IsNonneg) :
    F.eval.IsTotallyNonneg :=
  (Matrix.isTotallyNonnegRect_iff_isTotallyNonneg _).mp (F.isTotallyNonnegRect hF)

/-- Left split `P.leftSplit T` (`T ≤ K`) of a nonnegative `BidiagProd` is rectangularly totally
nonnegative. -/
theorem BidiagProd.isTotallyNonnegRect_leftSplit {K : ℕ} {dims : ℕ → ℕ}
    {P : BidiagProd K dims R} (hP : P.IsNonneg) {T : ℕ} (hT : T ≤ K) :
    (P.leftSplit T).IsTotallyNonnegRect :=
  isTotallyNonnegRect_chainMatProd dims _ (Nat.zero_le T) fun k _ hk ↦
    (P.factors k).isTotallyNonnegRect (hP k (lt_of_lt_of_le hk hT))

/-- Right split `P.rightSplit T hT` of a nonnegative `BidiagProd` is rectangularly totally
nonnegative. -/
theorem BidiagProd.isTotallyNonnegRect_rightSplit {K : ℕ} {dims : ℕ → ℕ}
    {P : BidiagProd K dims R} (hP : P.IsNonneg) {T : ℕ} (hT : T ≤ K) :
    (P.rightSplit T hT).IsTotallyNonnegRect :=
  isTotallyNonnegRect_chainMatProd dims _ hT fun k _ hk ↦
    (P.factors k).isTotallyNonnegRect (hP k hk)

/-- Every nonnegative `BidiagProd` evaluates to a rectangularly totally nonnegative matrix. -/
theorem BidiagProd.isTotallyNonnegRect {K : ℕ} {dims : ℕ → ℕ} {P : BidiagProd K dims R}
    (hP : P.IsNonneg) : P.eval.IsTotallyNonnegRect := P.isTotallyNonnegRect_leftSplit hP le_rfl

/-- Every constant-dimension nonnegative `BidiagProd` evaluates to a totally nonnegative matrix. -/
theorem BidiagProd.isTotallyNonneg {K n : ℕ} {P : BidiagProd K (fun _ ↦ n) R} (hP : P.IsNonneg) :
    P.eval.IsTotallyNonneg :=
  (Matrix.isTotallyNonnegRect_iff_isTotallyNonneg _).mp (P.isTotallyNonnegRect hP)

private lemma isTotallyNonnegRect_bdLowerFactor {n m : ℕ} {B : BDRep n m R} (hB : B.IsNonneg)
    {k : ℕ} (hk : 1 ≤ k) : (B.lowerFactor k).IsTotallyNonnegRect := by
  refine isTotallyNonnegRect_bilow n _ _ (fun p _ _ ↦ ?_) (fun p _ _ ↦ ?_) <;> split_ifs with hp
  · exact hB.1 _ _ (by dsimp; omega)
  · exact zero_le_one
  · exact hB.2 _ _
  · exact le_rfl

/-- Every nonnegative condensed representation `B : BDRep n m R` has rectangularly totally
nonnegative eval. -/
theorem BDRep.isTotallyNonnegRect {n m : ℕ} {B : BDRep n m R} (hB : B.IsNonneg) :
    B.eval.IsTotallyNonnegRect := by
  rw [BDRep.eval_def]
  refine ((isTotallyNonnegRect_rangeProdDesc fun k hk1 _ ↦
    isTotallyNonnegRect_bdLowerFactor hB hk1).mul
    (isTotallyNonnegRect_rectDiagMatrix fun _ ↦ hB.2 _ _)).mul
    (isTotallyNonnegRect_rangeProdAsc fun l hl1 _ ↦ ?_)
  rw [← Matrix.isTotallyNonnegRect_transpose_iff, BDRep.transpose_upperFactor]
  exact isTotallyNonnegRect_bdLowerFactor (BDRep.isNonneg_transpose_iff.mpr hB) hl1

/-- Every square nonnegative `BDRep n n R` evaluates to a totally nonnegative matrix. -/
theorem BDRep.isTotallyNonneg {n : ℕ} {B : BDRep n n R} (hB : B.IsNonneg) :
    B.eval.IsTotallyNonneg :=
  (Matrix.isTotallyNonnegRect_iff_isTotallyNonneg _).mp (B.isTotallyNonnegRect hB)

end LinearOrderedCommRing
end CompoundNonneg

/-! ### 2. Entrywise relative minor perturbations and exact rank preservation -/

section MinorPerturbation

/-- Uniform entrywise relative minor perturbation of bound `ε` across all compound matrices. -/
def HasRelMinorPerturb {m n : ℕ} (ε : ℝ) (A Â : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ k (r : Fin (m.choose k)) (c : Fin (n.choose k)),
    ∃ δ : ℝ, |δ| ≤ ε ∧ Matrix.compound k Â r c = (1 + δ) * Matrix.compound k A r c

/-- Definitional expansion of `HasRelMinorPerturb`. -/
theorem hasRelMinorPerturb_def {m n : ℕ} (ε : ℝ) (A Â : Matrix (Fin m) (Fin n) ℝ) :
    HasRelMinorPerturb ε A Â ↔ ∀ k (r : Fin (m.choose k)) (c : Fin (n.choose k)),
      ∃ δ : ℝ, |δ| ≤ ε ∧ Matrix.compound k Â r c = (1 + δ) * Matrix.compound k A r c := Iff.rfl

/-- Characterization of `HasRelMinorPerturb` via all `k × k` order-embedded submatrix minors. -/
theorem hasRelMinorPerturb_iff_forall_orderEmb {m n : ℕ} {ε : ℝ}
    {A Â : Matrix (Fin m) (Fin n) ℝ} : HasRelMinorPerturb ε A Â ↔
      ∀ k (α : Fin k ↪o Fin m) (β : Fin k ↪o Fin n),
        ∃ δ : ℝ, |δ| ≤ ε ∧ (Â.submatrix α β).det = (1 + δ) * (A.submatrix α β).det :=
  ⟨fun h k α β ↦ by
     rw [← compound_orderEmbChooseEquiv Â, ← compound_orderEmbChooseEquiv A]; exact h k _ _,
   fun h k r c ↦ by rw [Matrix.compound_apply, Matrix.compound_apply]; exact h k _ _⟩

/-- Reflexivity of `HasRelMinorPerturb` for `0 ≤ ε`. -/
theorem HasRelMinorPerturb.refl {m n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (A : Matrix (Fin m) (Fin n) ℝ) : HasRelMinorPerturb ε A A :=
  fun _ _ _ ↦ ⟨0, by rwa [abs_zero], by ring⟩

/-- Monotonicity of `HasRelMinorPerturb` in `ε`. -/
theorem HasRelMinorPerturb.mono {m n : ℕ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    {A Â : Matrix (Fin m) (Fin n) ℝ} (h : HasRelMinorPerturb ε₁ A Â) :
    HasRelMinorPerturb ε₂ A Â :=
  fun k r c ↦ let ⟨δ, hδ, heq⟩ := h k r c; ⟨δ, hδ.trans hε, heq⟩

/-- Transposition preserves `HasRelMinorPerturb`. -/
theorem HasRelMinorPerturb.transpose {m n : ℕ} {ε : ℝ} {A Â : Matrix (Fin m) (Fin n) ℝ}
    (h : HasRelMinorPerturb ε A Â) : HasRelMinorPerturb ε Aᵀ Âᵀ := fun k r c ↦ by
  rw [Matrix.compound_transpose, Matrix.compound_transpose, Matrix.transpose_apply,
    Matrix.transpose_apply]; exact h k c r

/-- Transposition equivalence for `HasRelMinorPerturb`. -/
@[simp] theorem hasRelMinorPerturb_transpose_iff {m n : ℕ} {ε : ℝ}
    {A Â : Matrix (Fin m) (Fin n) ℝ} : HasRelMinorPerturb ε Aᵀ Âᵀ ↔ HasRelMinorPerturb ε A Â :=
  ⟨fun h ↦ by simpa using h.transpose, HasRelMinorPerturb.transpose⟩

/-- Extracting an order-embedded submatrix preserves `HasRelMinorPerturb`. -/
theorem HasRelMinorPerturb.submatrix {m n p q : ℕ} {ε : ℝ} {A Â : Matrix (Fin m) (Fin n) ℝ}
    (h : HasRelMinorPerturb ε A Â) (f : Fin p ↪o Fin m) (g : Fin q ↪o Fin n) :
    HasRelMinorPerturb ε (A.submatrix f g) (Â.submatrix f g) := by
  rw [hasRelMinorPerturb_iff_forall_orderEmb] at h ⊢
  intro k α β; rw [Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
  exact h k (α.trans f) (β.trans g)

private lemma abs_rel_mul_le {ε₁ ε₂ δ₁ δ₂ : ℝ} (hε₁ : 0 ≤ ε₁)
    (h₁ : |δ₁| ≤ ε₁) (h₂ : |δ₂| ≤ ε₂) :
    |δ₁ + δ₂ + δ₁ * δ₂| ≤ (1 + ε₁) * (1 + ε₂) - 1 := by
  have hmul : |δ₁ * δ₂| ≤ ε₁ * ε₂ := by rw [abs_mul]; exact mul_le_mul h₁ h₂ (abs_nonneg _) hε₁
  have htri := (abs_add_le (δ₁ + δ₂) (δ₁ * δ₂)).trans (add_le_add_left (abs_add_le _ _) _)
  linarith

/-- Sequential transitivity of `HasRelMinorPerturb`. -/
theorem HasRelMinorPerturb.trans {m n : ℕ} {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁)
    {A B C : Matrix (Fin m) (Fin n) ℝ}
    (h₁ : HasRelMinorPerturb ε₁ A B) (h₂ : HasRelMinorPerturb ε₂ B C) :
    HasRelMinorPerturb ((1 + ε₁) * (1 + ε₂) - 1) A C := fun k r c ↦ by
  obtain ⟨δ₁, hδ₁, heq₁⟩ := h₁ k r c; obtain ⟨δ₂, hδ₂, heq₂⟩ := h₂ k r c
  exact ⟨δ₁ + δ₂ + δ₁ * δ₂, abs_rel_mul_le hε₁ hδ₁ hδ₂, by rw [heq₂, heq₁]; ring⟩

/-- **Multiplicative composition of nonnegative minor perturbations.** -/
theorem HasRelMinorPerturb.mul {l m n : ℕ} {ε₁ ε₂ : ℝ}
    {A Â : Matrix (Fin l) (Fin m) ℝ} {B B' : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyNonnegRect) (hB : B.IsTotallyNonnegRect) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hA_pert : HasRelMinorPerturb ε₁ A Â) (hB_pert : HasRelMinorPerturb ε₂ B B') :
    HasRelMinorPerturb ((1 + ε₁) * (1 + ε₂) - 1) (A * B) (Â * B') := fun k r c ↦ by
  let η : ℝ := (1 + ε₁) * (1 + ε₂) - 1
  have hη : 0 ≤ η := by dsimp [η]; nlinarith
  choose δ₁ hδ₁ heq₁ using fun s ↦ hA_pert k r s
  choose δ₂ hδ₂ heq₂ using fun s ↦ hB_pert k s c
  have hA_comp := isTotallyNonnegRect_iff_compound_nonneg.mp hA
  have hB_comp := isTotallyNonnegRect_iff_compound_nonneg.mp hB
  let w : Fin (m.choose k) → ℝ := fun s ↦ Matrix.compound k A r s * Matrix.compound k B s c
  let θ : Fin (m.choose k) → ℝ := fun s ↦ δ₁ s + δ₂ s + δ₁ s * δ₂ s
  have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ mul_nonneg (hA_comp k r s) (hB_comp k s c)
  have hθ_le : ∀ s, |θ s| ≤ η := fun s ↦ abs_rel_mul_le hε₁ (hδ₁ s) (hδ₂ s)
  have hexact : Matrix.compound k (A * B) r c = ∑ s, w s := by
    rw [Matrix.compound_mul, Matrix.mul_apply]
  have hpert : Matrix.compound k (Â * B') r c = ∑ s, w s + ∑ s, θ s * w s := by
    rw [Matrix.compound_mul, Matrix.mul_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [heq₁ s, heq₂ s]; dsimp [w, θ]; ring
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun s _ ↦ hw_nn s) with hS0 | hSpos
  · have hw0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hw_nn s).mp hS0.symm
    refine ⟨0, by rwa [abs_zero], ?_⟩
    rw [hexact, hpert, ← hS0, zero_add, mul_zero,
      Finset.sum_eq_zero fun s hs ↦ by rw [hw0 s hs, mul_zero]]
  · refine ⟨(∑ s, θ s * w s) / ∑ s, w s, ?_,
      by rw [hexact, hpert, add_mul, one_mul, div_mul_cancel₀ _ hSpos.ne']⟩
    rw [abs_div, abs_of_pos hSpos, div_le_iff₀ hSpos, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hw_nn s)]
    exact mul_le_mul_of_nonneg_right (hθ_le s) (hw_nn s)

/-- Ascending product perturbation bound for totally nonnegative square factors. -/
theorem hasRelMinorPerturb_rangeProdAsc {n a b : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {F F' : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hF : ∀ p, a ≤ p → p < b → (F p).IsTotallyNonnegRect)
    (hpert : ∀ p, a ≤ p → p < b → HasRelMinorPerturb ε (F p) (F' p)) :
    HasRelMinorPerturb ((1 + ε) ^ (b - a) - 1) (rangeProdAsc a b F) (rangeProdAsc a b F') := by
  induction b with
  | zero => simpa [rangeProdAsc_of_le (Nat.zero_le a)] using HasRelMinorPerturb.refl le_rfl _
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [Nat.succ_sub hab, rangeProdAsc_succ_right hab, rangeProdAsc_succ_right hab]
      have hcomp := HasRelMinorPerturb.mul
        (isTotallyNonnegRect_rangeProdAsc fun p hp1 hp2 ↦ hF p hp1 (Nat.lt_succ_of_lt hp2))
        (hF b hab (Nat.lt_succ_self b)) (sub_nonneg.mpr (one_le_pow₀ (by linarith))) hε
        (ih (fun p hp1 hp2 ↦ hF p hp1 (Nat.lt_succ_of_lt hp2))
          (fun p hp1 hp2 ↦ hpert p hp1 (Nat.lt_succ_of_lt hp2)))
        (hpert b hab (Nat.lt_succ_self b))
      rwa [show (1 + ((1 + ε) ^ (b - a) - 1)) * (1 + ε) - 1 =
        (1 + ε) ^ ((b - a) + 1) - 1 by ring] at hcomp
    · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero, sub_self,
        rangeProdAsc_of_le (by omega), rangeProdAsc_of_le (by omega)]
      exact HasRelMinorPerturb.refl le_rfl _

/-- Perturbing the active entries `(u, v)` of `elemLow n p u v` within relative error `ε` (`0 ≤ ε`)
causes at most `ε` relative perturbation in every minor. -/
theorem hasRelMinorPerturb_elemLow (n p : ℕ) {ε u v u' v' : ℝ} (hε : 0 ≤ ε)
    (hu : ∃ δ : ℝ, |δ| ≤ ε ∧ u' = (1 + δ) * u)
    (hv : ∃ δ : ℝ, |δ| ≤ ε ∧ v' = (1 + δ) * v) :
    HasRelMinorPerturb ε (elemLow n p u v) (elemLow n p u' v') := by
  obtain ⟨δu, hδu, rfl⟩ := hu; obtain ⟨δv, hδv, rfl⟩ := hv
  rw [hasRelMinorPerturb_iff_forall_orderEmb]; intro k α β
  let E := elemLow n p u v; let E' := elemLow n p ((1 + δu) * u) ((1 + δv) * v)
  have hcol_ne : ∀ (a b : Fin n), (b : ℕ) ≠ p → E' a b = E a b := fun a b hb ↦ by
    simp only [E', E, elemLow_def, bilow_apply]; split_ifs <;> first | rfl | (exfalso; omega)
  by_cases hβ : ∃ j₀ : Fin k, (β j₀ : ℕ) = p
  · obtain ⟨j₀, hj₀⟩ := hβ
    have hj_ne : ∀ j ≠ j₀, (β j : ℕ) ≠ p := fun j hj heq ↦
      hj (β.injective (Fin.ext (heq.trans hj₀.symm)))
    let rest (σ : Equiv.Perm (Fin k)) : ℝ := ∏ j ∈ Finset.univ.erase j₀, E (α (σ j)) (β j)
    have hdet_scale : ∀ δ : ℝ,
        (∀ σ : Equiv.Perm (Fin k), E' (α (σ j₀)) (β j₀) * rest σ =
          (1 + δ) * (E (α (σ j₀)) (β j₀) * rest σ)) →
        (E'.submatrix α β).det = (1 + δ) * (E.submatrix α β).det := fun δ hterm ↦ by
      rw [Matrix.det_apply', Matrix.det_apply', Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hE : (∏ j : Fin k, (E.submatrix α β) (σ j) j) = E (α (σ j₀)) (β j₀) * rest σ :=
        (Finset.mul_prod_erase Finset.univ (fun j ↦ E (α (σ j)) (β j)) (Finset.mem_univ j₀)).symm
      have hE' : (∏ j : Fin k, (E'.submatrix α β) (σ j) j) = E' (α (σ j₀)) (β j₀) * rest σ := by
        simp only [Matrix.submatrix_apply]
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ E' (α (σ j)) (β j)) (Finset.mem_univ j₀)]
        exact congrArg (E' (α (σ j₀)) (β j₀) * ·)
          (Finset.prod_congr rfl fun j hj ↦ hcol_ne _ _ (hj_ne j (Finset.mem_erase.mp hj).1))
      rw [hE', hE, hterm σ]; ring
    by_cases hαp : ∃ i₀ : Fin k, (α i₀ : ℕ) = p
    · obtain ⟨i₀, hi₀⟩ := hαp
      refine ⟨δu, hδu, hdet_scale δu fun σ ↦ ?_⟩
      by_cases hσ : σ j₀ = i₀
      · have hent : E' (α i₀) (β j₀) = (1 + δu) * E (α i₀) (β j₀) := by
          simp [E', E, elemLow_def, bilow_apply, hi₀, hj₀]
        rw [hσ, hent, mul_assoc]
      · let j' : Fin k := σ.symm i₀
        have hj'ne : j' ≠ j₀ := fun h ↦ hσ (by simpa [j'] using congrArg σ h.symm)
        have h0 : E (α (σ j')) (β j') = 0 := by
          have hbne := hj_ne j' hj'ne; have hrow : (α (σ j') : ℕ) = p := by simpa [j'] using hi₀
          simp only [E, elemLow_def, bilow_apply, hrow]
          split_ifs <;> first | rfl | (exfalso; omega)
        have hrest0 : rest σ = 0 := prod_eq_zero (mem_erase.mpr ⟨hj'ne, mem_univ _⟩) h0
        rw [hrest0]; ring
    · push Not at hαp
      by_cases hαp1 : ∃ i₁ : Fin k, (α i₁ : ℕ) = p + 1
      · obtain ⟨i₁, hi₁⟩ := hαp1
        refine ⟨δv, hδv, hdet_scale δv fun σ ↦ ?_⟩
        by_cases hσ : σ j₀ = i₁
        · have hent : E' (α i₁) (β j₀) = (1 + δv) * E (α i₁) (β j₀) := by
            simp [E', E, elemLow_def, bilow_apply, hi₁, hj₀]
          rw [hσ, hent, mul_assoc]
        · have hne1 : (α (σ j₀) : ℕ) ≠ p + 1 := fun heq ↦
            hσ (α.injective (Fin.ext (heq.trans hi₁.symm)))
          simp [E', E, elemLow_def, bilow_apply, hj₀, hαp (σ j₀), hne1]
      · push Not at hαp1; refine ⟨0, by rwa [abs_zero], ?_⟩
        rw [Matrix.det_eq_zero_of_column_eq_zero j₀ fun i ↦ by
              simp [elemLow_def, bilow_apply, hj₀, hαp i, hαp1 i],
            Matrix.det_eq_zero_of_column_eq_zero j₀ fun i ↦ by
              simp [elemLow_def, bilow_apply, hj₀, hαp i, hαp1 i], mul_zero]
  · push Not at hβ
    have heq_sub : E'.submatrix α β = E.submatrix α β := by ext i j; exact hcol_ne _ _ (hβ j)
    exact ⟨0, by rwa [abs_zero], by rw [heq_sub]; ring⟩

/-- Perturbing the active entries `(u, v)` of `elemUpp n p u v` within relative error `ε` (`0 ≤ ε`)
causes at most `ε` relative perturbation in every minor. -/
theorem hasRelMinorPerturb_elemUpp (n p : ℕ) {ε u v u' v' : ℝ} (hε : 0 ≤ ε)
    (hu : ∃ δ : ℝ, |δ| ≤ ε ∧ u' = (1 + δ) * u)
    (hv : ∃ δ : ℝ, |δ| ≤ ε ∧ v' = (1 + δ) * v) :
    HasRelMinorPerturb ε (elemUpp n p u v) (elemUpp n p u' v') := by
  rw [← hasRelMinorPerturb_transpose_iff, transpose_elemUpp, transpose_elemUpp]
  exact hasRelMinorPerturb_elemLow n p hε hu hv

private lemma bilow_eq_bilow_min (n a b : ℕ) {R : Type*} [Zero R] [One R] (xBar x : ℕ → R) :
    bilow n a b xBar x = bilow n a (min b n) xBar x := by
  ext i j
  have hi : ((i : ℕ) < min b n) ↔ ((i : ℕ) < b) := by have := i.2; omega
  have hj : ((j : ℕ) < min b n) ↔ ((j : ℕ) < b) := by have := j.2; omega
  simp [bilow_apply, hi, hj]

/-- Entrywise relative perturbation of a nonnegative `bilow n a b xBar x` causes at most
`(1 + ε) ^ (min b n - a) - 1` relative perturbation in every minor. -/
theorem hasRelMinorPerturb_bilow (n a b : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {xBar x xBar' x' : ℕ → ℝ}
    (hxBar_nn : ∀ p, a ≤ p → p < b → 0 ≤ xBar p) (hx_nn : ∀ p, a ≤ p → p < b → 0 ≤ x p)
    (hxBar : ∀ p, a ≤ p → p < b → ∃ δ : ℝ, |δ| ≤ ε ∧ xBar' p = (1 + δ) * xBar p)
    (hx : ∀ p, a ≤ p → p < b → ∃ δ : ℝ, |δ| ≤ ε ∧ x' p = (1 + δ) * x p) :
    HasRelMinorPerturb ((1 + ε) ^ (min b n - a) - 1)
      (bilow n a b xBar x) (bilow n a b xBar' x') := by
  rw [bilow_eq_bilow_min n a b xBar x, bilow_eq_bilow_min n a b xBar' x',
    bilow_eq_rangeProdAsc, bilow_eq_rangeProdAsc]
  exact hasRelMinorPerturb_rangeProdAsc hε
    (fun p hp1 hp2 ↦ isTotallyNonnegRect_elemLow n p
      (hxBar_nn p hp1 (lt_of_lt_of_le hp2 (min_le_left b n)))
      (hx_nn p hp1 (lt_of_lt_of_le hp2 (min_le_left b n))))
    (fun p hp1 hp2 ↦ hasRelMinorPerturb_elemLow n p hε
      (hxBar p hp1 (lt_of_lt_of_le hp2 (min_le_left b n)))
      (hx p hp1 (lt_of_lt_of_le hp2 (min_le_left b n))))

/-- Entrywise relative perturbation of a nonnegative `biupp n a b yBar y` causes at most
`(1 + ε) ^ (min b n - a) - 1` relative perturbation in every minor. -/
theorem hasRelMinorPerturb_biupp (n a b : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {yBar y yBar' y' : ℕ → ℝ}
    (hyBar_nn : ∀ p, a ≤ p → p < b → 0 ≤ yBar p) (hy_nn : ∀ p, a ≤ p → p < b → 0 ≤ y p)
    (hyBar : ∀ p, a ≤ p → p < b → ∃ δ : ℝ, |δ| ≤ ε ∧ yBar' p = (1 + δ) * yBar p)
    (hy : ∀ p, a ≤ p → p < b → ∃ δ : ℝ, |δ| ≤ ε ∧ y' p = (1 + δ) * y p) :
    HasRelMinorPerturb ((1 + ε) ^ (min b n - a) - 1)
      (biupp n a b yBar y) (biupp n a b yBar' y') := by
  rw [← hasRelMinorPerturb_transpose_iff, transpose_biupp, transpose_biupp]
  exact hasRelMinorPerturb_bilow n a b hε hyBar_nn hy_nn hyBar hy

/-- **Single-bidiagonal-factor minor perturbation.** Perturbing active entries of a nonnegative
`F : BidiagFactor n m ℝ` within `ε` (`0 ≤ ε`) yields minor perturbation bound
`(1 + ε) ^ F.numPairs - 1`. -/
theorem BidiagFactor.hasRelMinorPerturb_eval {n m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {F F' : BidiagFactor n m ℝ} (hF : F.IsNonneg)
    (hup : F'.isUpper = F.isUpper) (hfirst : F'.firstIdx = F.firstIdx)
    (hend : F'.endIdx = F.endIdx)
    (hbar : ∀ p, F.firstIdx ≤ p → p < F.endIdx →
      ∃ δ : ℝ, |δ| ≤ ε ∧ F'.barVal p = (1 + δ) * F.barVal p)
    (hoff : ∀ p, F.firstIdx ≤ p → p < F.endIdx →
      ∃ δ : ℝ, |δ| ≤ ε ∧ F'.offVal p = (1 + δ) * F.offVal p) :
    HasRelMinorPerturb ((1 + ε) ^ F.numPairs - 1) F.eval F'.eval := by
  have hnp : F.numPairs = min F.endIdx (if F.isUpper then m else n) - F.firstIdx := rfl
  rw [BidiagFactor.eval_def, BidiagFactor.eval_def, hnp, hup, hfirst, hend]
  have hpow_nn : ∀ s : ℕ, 0 ≤ (1 + ε) ^ s - 1 := fun s ↦ sub_nonneg.mpr (one_le_pow₀ (by linarith))
  split_ifs
  · simpa using HasRelMinorPerturb.mul (isTotallyNonnegRect_rectId n m)
      (isTotallyNonnegRect_biupp m _ _ hF.1 hF.2) le_rfl (hpow_nn _)
      (HasRelMinorPerturb.refl le_rfl _)
      (hasRelMinorPerturb_biupp m F.firstIdx F.endIdx hε hF.1 hF.2 hbar hoff)
  · simpa using HasRelMinorPerturb.mul (isTotallyNonnegRect_bilow n _ _ hF.1 hF.2)
      (isTotallyNonnegRect_rectId n m) (hpow_nn _) le_rfl
      (hasRelMinorPerturb_bilow n F.firstIdx F.endIdx hε hF.1 hF.2 hbar hoff)
      (HasRelMinorPerturb.refl le_rfl _)

private lemma exists_orderEmb_comp_perm {p d : ℕ} (r : Fin p ↪ Fin d) :
    ∃ (α : Fin p ↪o Fin d) (σ : Equiv.Perm (Fin p)), ∀ i, α (σ i) = r i := by
  let s : Finset (Fin d) := Finset.univ.map r
  let α : Fin p ↪o Fin d := s.orderEmbOfFin (by simp [s])
  have hr : Set.range r = Set.range α := by rw [Finset.range_orderEmbOfFin]; simp [s]
  let esub : Set.range r ≃ Set.range α :=
    ⟨fun y ↦ ⟨y.1, hr ▸ y.2⟩, fun y ↦ ⟨y.1, hr.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨α, (Equiv.ofInjective r r.injective).trans
    (esub.trans (Equiv.ofInjective α α.injective).symm), fun i ↦ ?_⟩
  change ((Subtype.val : Set.range α → Fin d) ((Equiv.ofInjective α α.injective)
    ((Equiv.ofInjective α α.injective).symm (esub ((Equiv.ofInjective r r.injective) i))))) = r i
  rw [Equiv.apply_symm_apply]; rfl

/-- Over `ℝ`, existence of a nonzero `p × p` minor over injective embeddings is equivalent to
existence over strictly increasing order embeddings. -/
theorem exists_det_submatrix_ne_zero_iff_orderEmb {m n p : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (∃ (r : Fin p ↪ Fin m) (c : Fin p ↪ Fin n), (M.submatrix r c).det ≠ 0) ↔
      ∃ (α : Fin p ↪o Fin m) (β : Fin p ↪o Fin n), (M.submatrix α β).det ≠ 0 := by
  refine ⟨?_, fun ⟨α, β, h⟩ ↦ ⟨α.toEmbedding, β.toEmbedding, h⟩⟩
  rintro ⟨r, c, hne⟩
  obtain ⟨α, σr, hα⟩ := exists_orderEmb_comp_perm r
  obtain ⟨β, σc, hβ⟩ := exists_orderEmb_comp_perm c
  have hsub : M.submatrix r c = ((M.submatrix α β).submatrix σr id).submatrix id σc := by
    ext i j; simp [hα, hβ]
  exact ⟨α, β, fun h0 ↦ hne (by rw [hsub, Matrix.det_permute', Matrix.det_permute, h0]; simp)⟩

/-- **Exact rank preservation under minor perturbation.** If `HasRelMinorPerturb ε A Â` holds with
`ε < 1`, then `Â.rank = A.rank`. -/
theorem HasRelMinorPerturb.rank_eq {m n : ℕ} {ε : ℝ} {A Â : Matrix (Fin m) (Fin n) ℝ}
    (h : HasRelMinorPerturb ε A Â) (hε : ε < 1) : Â.rank = A.rank := by
  refine eq_of_forall_le_iff fun p ↦ ?_
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero,
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero,
    exists_det_submatrix_ne_zero_iff_orderEmb, exists_det_submatrix_ne_zero_iff_orderEmb]
  refine exists_congr fun α ↦ exists_congr fun β ↦ ?_
  obtain ⟨δ, hδ, heq⟩ := hasRelMinorPerturb_iff_forall_orderEmb.mp h p α β
  have h1pos : 0 < 1 + δ := by have := neg_le_abs δ; linarith
  rw [heq, mul_ne_zero_iff, and_iff_right h1pos.ne']

end MinorPerturbation

/-! ### 3. Koev's compound-matrix singular-value relative perturbation theorem -/

section KoevSingularValues

private lemma transpose_mem_orthogonalGroup {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) : Qᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ

/-- If `Q` is orthogonal, then `Matrix.compound k Q` is orthogonal. -/
theorem compound_mem_orthogonalGroup {d : ℕ} (k : ℕ) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Matrix.compound k Q ∈ Matrix.orthogonalGroup (Fin (d.choose k)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hQ ⊢
  rw [← Matrix.compound_transpose, ← Matrix.compound_mul, hQ, Matrix.compound_one]

private lemma norm_toEuclideanLin_orthogonal {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    ‖Q.toEuclideanLin x‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    show Qᵀ.toEuclideanLin (Q.toEuclideanLin x) = (Qᵀ * Q).toEuclideanLin x by
      simp [Matrix.toEuclideanLin],
    (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hQ]
  simp [Matrix.toEuclideanLin]

/-- Left and right multiplication by orthogonal matrices preserves the Euclidean operator norm. -/
theorem l2_opNorm_orthogonal_mul_mul {p q : ℕ}
    {U : Matrix (Fin p) (Fin p) ℝ} {V : Matrix (Fin q) (Fin q) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin q) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ) :
    ‖(U * M * V).toEuclideanLin.toContinuousLinearMap‖ =
      ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  have hbound : ∀ (U' : Matrix (Fin p) (Fin p) ℝ) (V' : Matrix (Fin q) (Fin q) ℝ),
      U' ∈ Matrix.orthogonalGroup (Fin p) ℝ → V' ∈ Matrix.orthogonalGroup (Fin q) ℝ →
      ∀ N : Matrix (Fin p) (Fin q) ℝ, ‖(U' * N * V').toEuclideanLin.toContinuousLinearMap‖ ≤
        ‖N.toEuclideanLin.toContinuousLinearMap‖ := fun U' V' hU' hV' N ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      rw [show (U' * N * V').toEuclideanLin.toContinuousLinearMap x =
        U'.toEuclideanLin (N.toEuclideanLin.toContinuousLinearMap (V'.toEuclideanLin x)) by
          simp [Matrix.toEuclideanLin], norm_toEuclideanLin_orthogonal hU']
      exact (ContinuousLinearMap.le_opNorm _ _).trans_eq
        (by rw [norm_toEuclideanLin_orthogonal hV'])
  refine le_antisymm (hbound U V hU hV M) ?_
  have hinv : Uᵀ * (U * M * V) * Vᵀ = M := by
    calc Uᵀ * (U * M * V) * Vᵀ = (Uᵀ * U) * M * (V * Vᵀ) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [(Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hU,
        (Matrix.mem_orthogonalGroup_iff (Fin q) ℝ).mp hV, Matrix.one_mul, Matrix.mul_one]
  simpa only [hinv] using hbound Uᵀ Vᵀ
    (transpose_mem_orthogonalGroup hU) (transpose_mem_orthogonalGroup hV) (U * M * V)

private lemma strictMono_fin_id_le {k d : ℕ} (α : Fin k ↪o Fin d) (i : Fin k) :
    (i : ℕ) ≤ (α i : ℕ) := by
  obtain ⟨v, hv⟩ := i
  induction v with
  | zero => exact Nat.zero_le _
  | succ v ih =>
    have hαlt : (α ⟨v, Nat.lt_of_succ_lt hv⟩ : ℕ) < (α ⟨v + 1, hv⟩ : ℕ) :=
      α.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self v))
    have hprev : v ≤ (α ⟨v, Nat.lt_of_succ_lt hv⟩ : ℕ) := ih (Nat.lt_of_succ_lt hv)
    change v + 1 ≤ (α ⟨v + 1, hv⟩ : ℕ); omega

private lemma sum_sq_of_atMostOne {d : ℕ} {v : Fin d → ℝ} {P : ℝ}
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ P) (huniq : ∀ i₁ i₂, v i₁ ≠ 0 → v i₂ ≠ 0 → i₁ = i₂) :
    (∑ i, v i ^ 2) ≤ P ^ 2 ∧ ∀ w : Fin d → ℝ, (∑ i, v i * w i) ^ 2 ≤ ∑ i, v i ^ 2 * w i ^ 2 := by
  by_cases hex : ∃ i₀, v i₀ ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hex
    have hother : ∀ i ≠ i₀, v i = 0 := fun i hi ↦ not_ne_iff.mp fun hni ↦ hi (huniq i i₀ hni hi₀)
    refine ⟨?_, fun w ↦ ?_⟩
    · rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hother i hi, sq, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      exact pow_le_pow_left₀ (hv i₀).1 (hv i₀).2 2
    · rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hother i hi, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h), mul_pow]
      exact single_le_sum (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ i₀)
  · push Not at hex; exact ⟨by simp [hex, sq_nonneg P], fun _ ↦ by simp [hex]⟩

/-- **Euclidean operator norm of a compound matrix.** For `k ≤ min m n`, the Euclidean operator
norm of `Matrix.compound k A` equals the product of the top `k` singular values of `A`. -/
theorem l2_opNorm_compound_eq_prod_singularValues {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hk : k ≤ min m n) :
    ‖(Matrix.compound k A).toEuclideanLin.toContinuousLinearMap‖ =
      ∏ j : Fin k, (A.toEuclideanLin).singularValues j := by
  obtain ⟨D, hU, hV, hs_nn, hs_anti, hA_eq⟩ := Matrix.exists_fullSVD A
  have hDfull : D.IsFullSVD A := ⟨hU, hV, hs_nn, hs_anti, hA_eq⟩
  let P : ℝ := ∏ j : Fin k, D.s (Fin.castLE hk j)
  have hP_eq : P = ∏ j : Fin k, (A.toEuclideanLin).singularValues j :=
    Finset.prod_congr rfl fun j _ ↦ hDfull.singularValues_eq (Fin.castLE hk j)
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ hs_nn _
  have hcomp_eq : Matrix.compound k A =
      Matrix.compound k D.U * Matrix.compound k D.sigmaMatrix * (Matrix.compound k D.V)ᵀ := by
    rw [hA_eq, FullSVD.eval_def, Matrix.compound_mul, Matrix.compound_mul,
      Matrix.compound_transpose]
  rw [hcomp_eq, l2_opNorm_orthogonal_mul_mul (compound_mem_orthogonalGroup k hU)
    (transpose_mem_orthogonalGroup (compound_mem_orthogonalGroup k hV)), ← hP_eq]
  let Sk := Matrix.compound k D.sigmaMatrix
  let αOf : Fin (m.choose k) → (Fin k ↪o Fin m) := (orderEmbChooseEquiv m k).symm
  let βOf : Fin (n.choose k) → (Fin k ↪o Fin n) := (orderEmbChooseEquiv n k).symm
  have hS_entry : ∀ r c, Sk r c =
      if h : ∀ i : Fin k, (αOf r i : ℕ) = (βOf c i : ℕ) then
        ∏ i : Fin k, D.s ⟨αOf r i, Nat.lt_min.mpr ⟨(αOf r i).2, h i ▸ (βOf c i).2⟩⟩
      else 0 := fun r c ↦ by
    change Matrix.compound k (Matrix.rectDiagMatrix D.s) r c = _
    rw [← (orderEmbChooseEquiv m k).apply_symm_apply r,
      ← (orderEmbChooseEquiv n k).apply_symm_apply c, compound_orderEmbChooseEquiv]
    simp only [Equiv.symm_apply_apply, αOf, βOf, det_submatrix_rectDiagMatrix]
  have hS_nn_le : ∀ r c, 0 ≤ Sk r c ∧ Sk r c ≤ P := fun r c ↦ by
    rw [hS_entry]; split_ifs with h
    · exact ⟨Finset.prod_nonneg fun _ _ ↦ hs_nn _, Finset.prod_le_prod₀ (fun _ _ ↦ hs_nn _)
        fun i _ ↦ hs_anti (Fin.le_def.mpr (strictMono_fin_id_le (αOf r) i))⟩
    · exact ⟨le_rfl, hP_nn⟩
  have hS_match : ∀ {r c}, Sk r c ≠ 0 → ∀ i : Fin k, (αOf r i : ℕ) = (βOf c i : ℕ) :=
    fun {r c} hne ↦ not_not.mp fun h ↦ hne (by rw [hS_entry, dite_eq_right h])
  have hrow_uniq : ∀ r c₁ c₂, Sk r c₁ ≠ 0 → Sk r c₂ ≠ 0 → c₁ = c₂ := fun r c₁ c₂ h₁ h₂ ↦
    (orderEmbChooseEquiv n k).symm.injective
      (by ext i; exact (hS_match h₁ i).symm.trans (hS_match h₂ i))
  have hcol_uniq : ∀ c r₁ r₂, Sk r₁ c ≠ 0 → Sk r₂ c ≠ 0 → r₁ = r₂ := fun c r₁ r₂ h₁ h₂ ↦
    (orderEmbChooseEquiv m k).symm.injective
      (by ext i; exact (hS_match h₁ i).trans (hS_match h₂ i).symm)
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hP_nn fun x ↦ ?_) ?_
  · refine le_of_sq_le_sq ?_ (mul_nonneg hP_nn (norm_nonneg x))
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
    calc (∑ r, ‖(Sk.toEuclideanLin.toContinuousLinearMap x) r‖ ^ 2)
        = ∑ r, (∑ c, Sk r c * x c) ^ 2 := Finset.sum_congr rfl fun r _ ↦ by
          simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ r, ∑ c, (Sk r c) ^ 2 * (x c) ^ 2 := Finset.sum_le_sum fun r _ ↦
          (sum_sq_of_atMostOne (hS_nn_le r) (hrow_uniq r)).2 x.ofLp
      _ = ∑ c, (∑ r, (Sk r c) ^ 2) * (x c) ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ c, P ^ 2 * (x c) ^ 2 := Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right
          (sum_sq_of_atMostOne (fun r ↦ hS_nn_le r c) (hcol_uniq c)).1 (sq_nonneg _)
      _ = P ^ 2 * ∑ c, ‖x c‖ ^ 2 := by
          rw [← Finset.mul_sum]; exact congrArg (P ^ 2 * ·)
            (Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs])
  · let r₀ := orderEmbChooseEquiv m k (Fin.castLEOrderEmb (hk.trans (min_le_left m n)))
    let c₀ := orderEmbChooseEquiv n k (Fin.castLEOrderEmb (hk.trans (min_le_right m n)))
    have hr₀c₀ : Sk r₀ c₀ = P := by
      change Matrix.compound k (Matrix.rectDiagMatrix D.s) r₀ c₀ = P
      rw [compound_orderEmbChooseEquiv, det_submatrix_rectDiagMatrix]
      split_ifs with h; exacts [rfl, absurd (fun _ ↦ rfl) h]
    let e : EuclideanSpace ℝ (Fin (n.choose k)) := WithLp.toLp 2 (Pi.single c₀ (1 : ℝ))
    have he_norm : ‖e‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single c₀ (fun c _ hc ↦ by
        simp [e, Pi.single_eq_of_ne hc]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [e]
    have happly : (Sk.toEuclideanLin.toContinuousLinearMap e) r₀ = P := by
      simp [e, Matrix.toEuclideanLin, Matrix.mulVec_single, hr₀c₀]
    calc P = ‖(Sk.toEuclideanLin.toContinuousLinearMap e) r₀‖ := by
          rw [happly, Real.norm_eq_abs, abs_of_nonneg hP_nn]
      _ ≤ ‖Sk.toEuclideanLin.toContinuousLinearMap e‖ := PiLp.norm_apply_le _ r₀
      _ ≤ ‖Sk.toEuclideanLin.toContinuousLinearMap‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ e
      _ = ‖Sk.toEuclideanLin.toContinuousLinearMap‖ := by rw [he_norm, mul_one]

/-- **Entrywise relative operator-norm perturbation bound.** -/
theorem l2_opNorm_sub_le_of_entrywise_rel {p q : ℕ} {η : ℝ} (hη : 0 ≤ η)
    {M M' : Matrix (Fin p) (Fin q) ℝ} (hrel : ∀ r c, |M' r c - M r c| ≤ η * M r c) :
    ‖(M' - M).toEuclideanLin.toContinuousLinearMap‖ ≤
      η * ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hη (norm_nonneg _)) fun x ↦ ?_
  let xAbs : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun c ↦ |x c|)
  have hxAbs_norm : ‖xAbs‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [xAbs, Real.norm_eq_abs]
  have hcoord : ∀ r : Fin p, |((M' - M).toEuclideanLin.toContinuousLinearMap x) r| ≤
      η * ((M.toEuclideanLin.toContinuousLinearMap xAbs) r) := fun r ↦ by
    have hM_app : (M.toEuclideanLin.toContinuousLinearMap xAbs) r = ∑ c, M r c * |x c| := by
      simp [xAbs, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    have hsub_app : ((M' - M).toEuclideanLin.toContinuousLinearMap x) r =
        ∑ c, (M' r c - M r c) * x c := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, sub_mul]
    rw [hsub_app, hM_app, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    rw [abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hrel r c) (abs_nonneg _)
  have hsq_le : ‖(M' - M).toEuclideanLin.toContinuousLinearMap x‖ ^ 2 ≤
      (η * ‖M.toEuclideanLin.toContinuousLinearMap xAbs‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ ↦ by
      simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (hcoord r) 2
  exact (le_of_sq_le_sq hsq_le (mul_nonneg hη (norm_nonneg _))).trans <|
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hη).trans_eq
      (by rw [hxAbs_norm, mul_assoc])

/-- **Koev's compound-matrix singular-value relative perturbation theorem.** If `A` is
rectangularly totally nonnegative and `Â` satisfies `HasRelMinorPerturb η A Â` with `0 ≤ η < 1`,
then `Â.rank = A.rank` and every singular value of `Â` agrees with the corresponding singular
value of `A` to relative error at most `2 * η / (1 - η)` (with zero singular values preserved
exactly). -/
theorem koev_singularValues_rel_perturbation {m n : ℕ} {η : ℝ} {A Â : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyNonnegRect) (hpert : HasRelMinorPerturb η A Â) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    Â.rank = A.rank ∧
      ∀ i : Fin (min m n), ∃ δ : ℝ, |δ| ≤ 2 * η / (1 - η) ∧
        (Â.toEuclideanLin).singularValues i = (1 + δ) * (A.toEuclideanLin).singularValues i := by
  have hrank : Â.rank = A.rank := hpert.rank_eq hη1
  have hA_comp := isTotallyNonnegRect_iff_compound_nonneg.mp hA
  refine ⟨hrank, fun i ↦ ?_⟩
  have h1sub : 0 < 1 - η := by linarith
  have h1add : 0 < 1 + η := by linarith
  have hbound_nn : 0 ≤ 2 * η / (1 - η) := div_nonneg (by linarith) h1sub.le
  have hpos_sv : ∀ (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin (min m n)),
      0 < (M.toEuclideanLin).singularValues j ↔ (j : ℕ) < M.rank := fun M j ↦ by
    have hthin := isOrderedThinSVD_canonicalThinSVD M
    rw [← hthin.singularValues_eq j]; exact hthin.singularValues_pos_iff_lt_rank j
  by_cases hi : (i : ℕ) < A.rank
  · have hprod_bounds : ∀ d : ℕ, d ≤ min m n →
        (1 - η) * (∏ j : Fin d, (A.toEuclideanLin).singularValues j) ≤
          (∏ j : Fin d, (Â.toEuclideanLin).singularValues j) ∧
        (∏ j : Fin d, (Â.toEuclideanLin).singularValues j) ≤
          (1 + η) * (∏ j : Fin d, (A.toEuclideanLin).singularValues j) := fun d hd ↦ by
      let M := Matrix.compound d A; let M' := Matrix.compound d Â
      have hrel : ∀ r c, |M' r c - M r c| ≤ η * M r c := fun r c ↦ by
        obtain ⟨θ, hθ, heq⟩ := hpert d r c
        rw [show M' r c - M r c = θ * M r c by dsimp [M', M]; rw [heq]; ring,
          abs_mul, abs_of_nonneg (hA_comp d r c)]
        exact mul_le_mul_of_nonneg_right hθ (hA_comp d r c)
      have hmap_sub : (M' - M).toEuclideanLin.toContinuousLinearMap =
          M'.toEuclideanLin.toContinuousLinearMap - M.toEuclideanLin.toContinuousLinearMap := by
        ext x r; simp [Matrix.toEuclideanLin]
      have habs := (abs_norm_sub_norm_le _ _).trans
        (hmap_sub ▸ l2_opNorm_sub_le_of_entrywise_rel hη0 hrel)
      rw [l2_opNorm_compound_eq_prod_singularValues Â hd,
        l2_opNorm_compound_eq_prod_singularValues A hd] at habs
      obtain ⟨h1, h2⟩ := abs_le.mp habs; exact ⟨by linarith, by linarith⟩
    let k : ℕ := i; let Pk : ℝ := ∏ j : Fin k, (A.toEuclideanLin).singularValues j
    let Pk' : ℝ := ∏ j : Fin k, (Â.toEuclideanLin).singularValues j
    let si : ℝ := (A.toEuclideanLin).singularValues i
    let si' : ℝ := (Â.toEuclideanLin).singularValues i
    have hPk_pos : 0 < Pk := Finset.prod_pos fun j _ ↦
      (hpos_sv A ⟨j, lt_trans j.2 i.2⟩).mpr (lt_trans j.2 hi)
    have hsi_pos : 0 < si := (hpos_sv A i).mpr hi
    have hsi'_nn : 0 ≤ si' := (Â.toEuclideanLin).singularValues_nonneg i
    obtain ⟨hk_lo, hk_hi⟩ := hprod_bounds k i.2.le
    obtain ⟨hk1_lo, hk1_hi⟩ := hprod_bounds (k + 1) i.2
    rw [show (∏ j : Fin (k + 1), (A.toEuclideanLin).singularValues j) = Pk * si from
          Fin.prod_univ_castSucc _,
        show (∏ j : Fin (k + 1), (Â.toEuclideanLin).singularValues j) = Pk' * si' from
          Fin.prod_univ_castSucc _] at hk1_lo hk1_hi
    refine ⟨si' / si - 1, abs_le.mpr ⟨?_, ?_⟩,
      by rw [add_sub_cancel, div_mul_cancel₀ _ hsi_pos.ne']⟩
    · have hlo2 : (1 - η) * Pk * si ≤ ((1 + η) * Pk) * si' :=
        (by linarith : (1 - η) * Pk * si ≤ Pk' * si').trans
          (mul_le_mul_of_nonneg_right hk_hi hsi'_nn)
      have hlo3 : (1 - η) * si ≤ (1 + η) * si' := le_of_mul_le_mul_left (by linarith) hPk_pos
      have hdiv_lo : (1 - η) / (1 + η) ≤ si' / si := by rw [div_le_div_iff₀ h1add hsi_pos]; linarith
      have hfrac_le : 2 * η / (1 + η) ≤ 2 * η / (1 - η) :=
        div_le_div_of_nonneg_left (by linarith) h1sub (by linarith)
      have heq_sub : 1 - (1 - η) / (1 + η) = 2 * η / (1 + η) := by field_simp [h1add.ne']; ring
      linarith
    · have hhi1 : ((1 - η) * Pk) * si' ≤ (1 + η) * Pk * si :=
        (mul_le_mul_of_nonneg_right hk_lo hsi'_nn).trans (by linarith)
      have hhi2 : (1 - η) * si' ≤ (1 + η) * si := le_of_mul_le_mul_left (by linarith) hPk_pos
      have hdiv_hi : si' / si ≤ (1 + η) / (1 - η) := by rw [div_le_div_iff₀ hsi_pos h1sub]; linarith
      have heq_add : (1 + η) / (1 - η) - 1 = 2 * η / (1 - η) := by field_simp [h1sub.ne']; ring
      linarith
  · have h0_A : (A.toEuclideanLin).singularValues i = 0 :=
      le_antisymm (le_of_not_gt (mt (hpos_sv A i).mp hi))
        ((A.toEuclideanLin).singularValues_nonneg i)
    have h0_A' : (Â.toEuclideanLin).singularValues i = 0 :=
      le_antisymm (le_of_not_gt (mt (hpos_sv Â i).mp (hrank ▸ hi)))
        ((Â.toEuclideanLin).singularValues_nonneg i)
    exact ⟨0, by rwa [abs_zero], by rw [h0_A, h0_A', mul_zero]⟩

end KoevSingularValues

end Papers.arxiv_2510_10502
