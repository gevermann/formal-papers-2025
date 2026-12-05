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

public import Papers.arxiv_2510_10502.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Bidiagonal Product Chains and Rectangular BD Representations

This module formalizes arbitrary-rank rectangular bidiagonal product chains (`eq:biprod`,
`eq:lb`) and rectangular condensed bidiagonal representations
$\mathcal{BD}(A) = (\{\bar{g}_{ij}, g_{ij}\})$ (`eq:rp`, `eq:gbf`, `eq:c1.2`) for
`arXiv:2510.10502v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.BidiagFactor`, `Papers.arxiv_2510_10502.BidiagProd`: rectangular
  bidiagonal factors (`eq:lb`) and arbitrary-rank bidiagonal product chains (`eq:biprod`) with
  minimum-dimension splitting $A = A_2 A_1$ and surjectivity onto all rectangular bidiagonal
  matrices.
* `Papers.arxiv_2510_10502.BDRep`: rectangular condensed bidiagonal representation
  $\mathcal{BD}(A) = (\{\bar{g}_{ij}, g_{ij}\})$ (`eq:rp`, `eq:gbf`), transpose duality
 , diagonal-bar invariance, nonnegativity preservation, and `BDRep.identity`.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 1
  (`\label{eq:biprod}`, line 191), Section 3 (`\label{rp}`, lines 351–359, 493–495), and Section
  4.2 (lines 685–688).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

/-! ### 1. Rectangular bidiagonal factors and arbitrary-rank bidiagonal products -/

section BidiagProd

/-- A rectangular `n × m` lower or upper bidiagonal factor written in normal form:
`rectId n m R * biupp m firstIdx endIdx barVal offVal` when `isUpper = true`, and
`bilow n firstIdx endIdx barVal offVal * rectId n m R` when `isUpper = false`. -/
structure BidiagFactor (n m : ℕ) (R : Type*) where
  /-- `true` for an upper bidiagonal factor $I_{n, m} B'$, `false` for lower $B' I_{n, m}$. -/
  isUpper : Bool
  /-- Inclusive `0`-based start of the active element-pair interval `[firstIdx, endIdx)`. -/
  firstIdx : ℕ
  /-- Exclusive `0`-based end of the active element-pair interval `[firstIdx, endIdx)`. -/
  endIdx : ℕ
  /-- Diagonal element-pair entries $\bar{x}_p$ (or $\bar{y}_p$). -/
  barVal : ℕ → R
  /-- Off-diagonal element-pair entries $x_p$ (or $y_p$). -/
  offVal : ℕ → R

/-- Ambient dimension of the underlying square bidiagonal factor $B'$. -/
def BidiagFactor.ambientDim {n m : ℕ} {R : Type*} (F : BidiagFactor n m R) : ℕ :=
  if F.isUpper then m else n

/-- Evaluated `n × m` matrix of a `BidiagFactor`. -/
def BidiagFactor.eval {n m : ℕ} {R : Type*} [NonAssocSemiring R]
    (F : BidiagFactor n m R) : Matrix (Fin n) (Fin m) R :=
  if F.isUpper then
    rectId n m R * biupp m F.firstIdx F.endIdx F.barVal F.offVal
  else
    bilow n F.firstIdx F.endIdx F.barVal F.offVal * rectId n m R

/-- Definitional expansion of `BidiagFactor.eval`. -/
theorem BidiagFactor.eval_def {n m : ℕ} {R : Type*} [NonAssocSemiring R]
    (F : BidiagFactor n m R) :
    F.eval = if F.isUpper then
        rectId n m R * biupp m F.firstIdx F.endIdx F.barVal F.offVal
      else
        bilow n F.firstIdx F.endIdx F.barVal F.offVal * rectId n m R := rfl

/-- Number of nontrivial element pairs $s_i$ active in `F`. -/
def BidiagFactor.numPairs {n m : ℕ} {R : Type*} (F : BidiagFactor n m R) : ℕ :=
  min F.endIdx (if F.isUpper then m else n) - F.firstIdx

/-- Nonnegativity of the active element pairs of `F`. -/
def BidiagFactor.IsNonneg {n m : ℕ} {R : Type*} [Zero R] [Preorder R]
    (F : BidiagFactor n m R) : Prop :=
  (∀ p, F.firstIdx ≤ p → p < F.endIdx → 0 ≤ F.barVal p) ∧
    (∀ p, F.firstIdx ≤ p → p < F.endIdx → 0 ≤ F.offVal p)

/-- Definitional expansion of `BidiagFactor.IsNonneg`. -/
theorem BidiagFactor.isNonneg_def {n m : ℕ} {R : Type*} [Zero R] [Preorder R]
    (F : BidiagFactor n m R) :
    F.IsNonneg ↔
      (∀ p, F.firstIdx ≤ p → p < F.endIdx → 0 ≤ F.barVal p) ∧
        (∀ p, F.firstIdx ≤ p → p < F.endIdx → 0 ≤ F.offVal p) := Iff.rfl

/-- Every `BidiagFactor` evaluates to an upper or lower bidiagonal `n × m` matrix. -/
theorem BidiagFactor.isUpper_or_isLower {n m : ℕ} {R : Type*} [NonAssocSemiring R]
    (F : BidiagFactor n m R) :
    F.eval.IsUpperBidiagonal ∨ F.eval.IsLowerBidiagonal := by
  rw [BidiagFactor.eval]
  split_ifs with hup
  · left
    intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : (i : ℕ) = (k : ℕ)
    · have hkj : (j : ℕ) ≠ (k : ℕ) ∧ (j : ℕ) ≠ (k : ℕ) + 1 := ⟨by omega, by omega⟩
      rw [(isUpperBidiagonal_biupp m F.firstIdx F.endIdx F.barVal F.offVal) k j hkj, mul_zero]
    · simp [rectId_apply, hik]
  · right
    intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : (k : ℕ) = (j : ℕ)
    · have hik : (i : ℕ) ≠ (k : ℕ) ∧ (i : ℕ) ≠ (k : ℕ) + 1 := ⟨by omega, by omega⟩
      rw [(isLowerBidiagonal_bilow n F.firstIdx F.endIdx F.barVal F.offVal) i k hik, zero_mul]
    · simp [rectId_apply, hkj]

/-- Every nonnegative `BidiagFactor` evaluates to an entrywise nonnegative matrix. -/
theorem BidiagFactor.eval_apply_nonneg {n m : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {F : BidiagFactor n m R} (hF : F.IsNonneg) (i : Fin n) (j : Fin m) :
    0 ≤ F.eval i j := by
  rw [BidiagFactor.eval]
  split_ifs with hup
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (rectId_apply_nonneg n m i k) (biupp_apply_nonneg m _ _ hF.1 hF.2 k j)
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (bilow_apply_nonneg n _ _ hF.1 hF.2 i k) (rectId_apply_nonneg n m k j)

/-- **Universal rectangular upper bidiagonal representation.** Every `n × m` upper
bidiagonal matrix `B` equals `F.eval` for an explicit `BidiagFactor` (preserving nonnegativity). -/
theorem exists_bidiagFactor_of_isUpperBidiagonal {n m : ℕ} {R : Type*} [NonAssocSemiring R]
    {B : Matrix (Fin n) (Fin m) R} (hB : B.IsUpperBidiagonal) :
    ∃ F : BidiagFactor n m R, F.isUpper = true ∧ F.eval = B ∧
      ∀ [PartialOrder R], (∀ i j, 0 ≤ B i j) → F.IsNonneg := by
  let barVal : ℕ → R := fun p ↦ if hp : p < n ∧ p < m then B ⟨p, hp.1⟩ ⟨p, hp.2⟩ else 0
  let offVal : ℕ → R := fun p ↦ if hp : p < n ∧ p + 1 < m then B ⟨p, hp.1⟩ ⟨p + 1, hp.2⟩ else 0
  refine ⟨⟨true, 0, m, barVal, offVal⟩, rfl, ?_, fun hpos ↦ ⟨fun p _ _ ↦ ?_, fun p _ _ ↦ ?_⟩⟩
  · ext i j
    rw [BidiagFactor.eval, ite_eq_left rfl, Matrix.mul_apply]
    by_cases him : (i : ℕ) < m
    · let k₀ : Fin m := ⟨i, him⟩
      rw [Finset.sum_eq_single k₀]
      · simp only [rectId_apply, k₀, ↓reduceIte, one_mul, biupp_apply, zero_le, true_and]
        by_cases hij : (i : ℕ) = (j : ℕ)
        · have hj : j = ⟨i, him⟩ := Fin.ext hij.symm
          rw [hj]
          simp [barVal, i.2, him]
        · by_cases hij1 : (j : ℕ) = (i : ℕ) + 1
          · have hj : j = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext hij1
            have hp : (i : ℕ) < n ∧ (i : ℕ) + 1 < m := ⟨i.2, hij1 ▸ j.2⟩
            rw [ite_eq_right hij, ite_eq_left ⟨hij1, him⟩, hj]
            exact dite_eq_left hp
          · simp [hij, hij1, hB i j ⟨Ne.symm hij, hij1⟩]
      · intro k _ hk
        have hik : (i : ℕ) ≠ (k : ℕ) := fun e ↦ hk (Fin.ext e.symm)
        simp [rectId_apply, hik]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    · have hzero : ∀ k : Fin m, rectId n m R i k = 0 := fun k ↦ by
        simp [rectId_apply, show (i : ℕ) ≠ (k : ℕ) by omega]
      rw [Finset.sum_eq_zero fun k _ ↦ by rw [hzero k, zero_mul]]
      exact (hB i j ⟨by omega, by omega⟩).symm
  · dsimp [barVal]
    split_ifs with hp
    · exact hpos _ _
    · exact le_rfl
  · dsimp [offVal]
    split_ifs with hp
    · exact hpos _ _
    · exact le_rfl

/-- **Universal rectangular lower bidiagonal representation.** Every `n × m` lower
bidiagonal matrix `B` equals `F.eval` for an explicit `BidiagFactor` (preserving nonnegativity). -/
theorem exists_bidiagFactor_of_isLowerBidiagonal {n m : ℕ} {R : Type*} [NonAssocSemiring R]
    {B : Matrix (Fin n) (Fin m) R} (hB : B.IsLowerBidiagonal) :
    ∃ F : BidiagFactor n m R, F.isUpper = false ∧ F.eval = B ∧
      ∀ [PartialOrder R], (∀ i j, 0 ≤ B i j) → F.IsNonneg := by
  let barVal : ℕ → R := fun p ↦ if hp : p < n ∧ p < m then B ⟨p, hp.1⟩ ⟨p, hp.2⟩ else 0
  let offVal : ℕ → R := fun p ↦ if hp : p + 1 < n ∧ p < m then B ⟨p + 1, hp.1⟩ ⟨p, hp.2⟩ else 0
  refine ⟨⟨false, 0, n, barVal, offVal⟩, rfl, ?_, fun hpos ↦ ⟨fun p _ _ ↦ ?_, fun p _ _ ↦ ?_⟩⟩
  · ext i j
    rw [BidiagFactor.eval, ite_eq_right Bool.false_ne_true, Matrix.mul_apply]
    by_cases hjn : (j : ℕ) < n
    · let k₀ : Fin n := ⟨j, hjn⟩
      rw [Finset.sum_eq_single k₀]
      · simp only [rectId_apply, k₀, ↓reduceIte, mul_one, bilow_apply, zero_le, true_and]
        by_cases hij : (i : ℕ) = (j : ℕ)
        · have hi : i = ⟨j, hjn⟩ := Fin.ext hij
          rw [hi]
          simp [barVal, j.2, hjn]
        · by_cases hij1 : (i : ℕ) = (j : ℕ) + 1
          · have hi : i = ⟨(j : ℕ) + 1, by omega⟩ := Fin.ext hij1
            have hp : (j : ℕ) + 1 < n ∧ (j : ℕ) < m := ⟨hij1 ▸ i.2, j.2⟩
            rw [ite_eq_right hij, ite_eq_left ⟨hij1, hjn⟩, hi]
            exact dite_eq_left hp
          · simp [hij, hij1, hB i j ⟨hij, hij1⟩]
      · intro k _ hk
        have hkj : (k : ℕ) ≠ (j : ℕ) := fun e ↦ hk (Fin.ext e)
        simp [rectId_apply, hkj]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    · have hzero : ∀ k : Fin n, rectId n m R k j = 0 := fun k ↦ by
        simp [rectId_apply, show (k : ℕ) ≠ (j : ℕ) by omega]
      rw [Finset.sum_eq_zero fun k _ ↦ by rw [hzero k, mul_zero]]
      exact (hB i j ⟨by omega, by omega⟩).symm
  · dsimp [barVal]
    split_ifs with hp
    · exact hpos _ _
    · exact le_rfl
  · dsimp [offVal]
    split_ifs with hp
    · exact hpos _ _
    · exact le_rfl

/-- Composable product $M_a M_{a+1} \cdots M_{b-1}$ of a heterogeneously-dimensioned chain of
matrices over `a ≤ k < b` along dimension sequence `dims : ℕ → ℕ`. -/
def chainMatProd (dims : ℕ → ℕ) {R : Type*} [Semiring R]
    (M : ∀ k : ℕ, Matrix (Fin (dims k)) (Fin (dims (k + 1))) R) :
    ∀ (a b : ℕ), a ≤ b → Matrix (Fin (dims a)) (Fin (dims b)) R
  | a, 0, hab => by
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    exact 1
  | a, b + 1, hab =>
    if h : a ≤ b then
      chainMatProd dims M a b h * M b
    else by
      have ha : a = b + 1 := by omega
      subst ha
      exact 1

@[simp]
theorem chainMatProd_self (dims : ℕ → ℕ) {R : Type*} [Semiring R]
    (M : ∀ k : ℕ, Matrix (Fin (dims k)) (Fin (dims (k + 1))) R) (a : ℕ) :
    chainMatProd dims M a a le_rfl = 1 := by
  cases a with
  | zero => rfl
  | succ b => simp [chainMatProd]

theorem chainMatProd_succ_right (dims : ℕ → ℕ) {R : Type*} [Semiring R]
    (M : ∀ k : ℕ, Matrix (Fin (dims k)) (Fin (dims (k + 1))) R) {a b : ℕ} (hab : a ≤ b) :
    chainMatProd dims M a (b + 1) (Nat.le_succ_of_le hab) =
      chainMatProd dims M a b hab * M b := by
  simp [chainMatProd, hab]

/-- Exact interval concatenation `chainMatProd dims M a b * chainMatProd dims M b c =
chainMatProd dims M a c` for `a ≤ b ≤ c`. -/
theorem chainMatProd_mul_chainMatProd (dims : ℕ → ℕ) {R : Type*} [Semiring R]
    (M : ∀ k : ℕ, Matrix (Fin (dims k)) (Fin (dims (k + 1))) R)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    chainMatProd dims M a b hab * chainMatProd dims M b c hbc =
      chainMatProd dims M a c (le_trans hab hbc) := by
  induction hbc with
  | refl => simp
  | @step m hbm ih =>
    rw [chainMatProd_succ_right dims M hbm, ← Matrix.mul_assoc, ih,
      chainMatProd_succ_right dims M (le_trans hab hbm)]

/-- Left step recursion `chainMatProd dims M a b = M a * chainMatProd dims M (a + 1) b` when
`a < b`. -/
theorem chainMatProd_succ_left (dims : ℕ → ℕ) {R : Type*} [Semiring R]
    (M : ∀ k : ℕ, Matrix (Fin (dims k)) (Fin (dims (k + 1))) R) {a b : ℕ} (hab : a < b) :
    chainMatProd dims M a b hab.le = M a * chainMatProd dims M (a + 1) b hab := by
  have h1 : chainMatProd dims M a (a + 1) (Nat.le_succ a) = M a := by
    rw [chainMatProd_succ_right dims M le_rfl, chainMatProd_self, Matrix.one_mul]
  rw [← chainMatProd_mul_chainMatProd dims M (Nat.le_succ a) hab, h1]

/-- Arbitrary-rank bidiagonal product chain
$A = B_1 B_2 \cdots B_K \in R^{\mathrm{dims}(0) \times \mathrm{dims}(K)}$, storing
`K` rectangular bidiagonal factors along dimension sequence `dims : ℕ → ℕ`. -/
structure BidiagProd (K : ℕ) (dims : ℕ → ℕ) (R : Type*) where
  /-- The `K` rectangular bidiagonal factors $B_1, \dots, B_K$ (`0 ≤ k < K`). -/
  factors : ∀ k : ℕ, BidiagFactor (dims k) (dims (k + 1)) R

/-- Evaluated matrix $A = B_1 B_2 \cdots B_K \in R^{\mathrm{dims}(0) \times \mathrm{dims}(K)}$ of
a `BidiagProd`. -/
def BidiagProd.eval {K : ℕ} {dims : ℕ → ℕ} {R : Type*} [Semiring R]
    (P : BidiagProd K dims R) : Matrix (Fin (dims 0)) (Fin (dims K)) R :=
  chainMatProd dims (fun k ↦ (P.factors k).eval) 0 K (Nat.zero_le K)

/-- Left split factor $A_2 = B_1 \cdots B_T \in R^{\mathrm{dims}(0) \times \mathrm{dims}(T)}$ at
cut index `T ≤ K`. -/
def BidiagProd.leftSplit {K : ℕ} {dims : ℕ → ℕ} {R : Type*} [Semiring R]
    (P : BidiagProd K dims R) (T : ℕ) : Matrix (Fin (dims 0)) (Fin (dims T)) R :=
  chainMatProd dims (fun k ↦ (P.factors k).eval) 0 T (Nat.zero_le T)

/-- Definitional expansion of `BidiagProd.leftSplit`. -/
theorem BidiagProd.leftSplit_def {K : ℕ} {dims : ℕ → ℕ} {R : Type*} [Semiring R]
    (P : BidiagProd K dims R) (T : ℕ) :
    P.leftSplit T = chainMatProd dims (fun k ↦ (P.factors k).eval) 0 T (Nat.zero_le T) := rfl

@[simp] theorem BidiagProd.leftSplit_zero {K : ℕ} {dims : ℕ → ℕ} {R : Type*} [Semiring R]
    (P : BidiagProd K dims R) : P.leftSplit 0 = 1 :=
  chainMatProd_self dims (fun k ↦ (P.factors k).eval) 0

/-- Right split factor $A_1 = B_{T+1} \cdots B_K \in R^{\mathrm{dims}(T) \times \mathrm{dims}(K)}$
at cut index `T ≤ K`. -/
def BidiagProd.rightSplit {K : ℕ} {dims : ℕ → ℕ} {R : Type*} [Semiring R]
    (P : BidiagProd K dims R) (T : ℕ) (hT : T ≤ K) :
    Matrix (Fin (dims T)) (Fin (dims K)) R :=
  chainMatProd dims (fun k ↦ (P.factors k).eval) T K hT

/-- Definitional expansion of `BidiagProd.rightSplit`. -/
theorem BidiagProd.rightSplit_def {K : ℕ} {dims : ℕ → ℕ} {R : Type*} [Semiring R]
    (P : BidiagProd K dims R) (T : ℕ) (hT : T ≤ K) :
    P.rightSplit T hT = chainMatProd dims (fun k ↦ (P.factors k).eval) T K hT := rfl

@[simp] theorem BidiagProd.rightSplit_self {K : ℕ} {dims : ℕ → ℕ} {R : Type*} [Semiring R]
    (P : BidiagProd K dims R) (hK : K ≤ K) : P.rightSplit K hK = 1 :=
  chainMatProd_self dims (fun k ↦ (P.factors k).eval) K

/-- Exact splitting `P.eval = P.leftSplit T * P.rightSplit T hT` at any cut index `T ≤ K`. -/
theorem BidiagProd.eval_eq_leftSplit_mul_rightSplit {K : ℕ} {dims : ℕ → ℕ} {R : Type*}
    [Semiring R] (P : BidiagProd K dims R) {T : ℕ} (hT : T ≤ K) :
    P.eval = P.leftSplit T * P.rightSplit T hT :=
  (chainMatProd_mul_chainMatProd dims (fun k ↦ (P.factors k).eval) (Nat.zero_le T) hT).symm

/-- Total number of nontrivial element pairs $S = \sum_{k=0}^{K-1} s_k$ across the `K` factors. -/
def BidiagProd.totalPairs {K : ℕ} {dims : ℕ → ℕ} {R : Type*}
    (P : BidiagProd K dims R) : ℕ :=
  ∑ k ∈ Finset.range K, (P.factors k).numPairs

/-- Number of nontrivial element pairs $S_2$ in the left split $A_2 = B_1 \cdots B_T$. -/
def BidiagProd.leftPairs {K : ℕ} {dims : ℕ → ℕ} {R : Type*}
    (P : BidiagProd K dims R) (T : ℕ) : ℕ :=
  ∑ k ∈ Finset.range T, (P.factors k).numPairs

/-- Number of nontrivial element pairs $S_1$ in the right split $A_1 = B_{T+1} \cdots B_K$. -/
def BidiagProd.rightPairs {K : ℕ} {dims : ℕ → ℕ} {R : Type*}
    (P : BidiagProd K dims R) (T : ℕ) : ℕ :=
  ∑ k ∈ Finset.Ico T K, (P.factors k).numPairs

/-- Pair-count additivity $S = S_2 + S_1$ across any split `T ≤ K`. -/
theorem BidiagProd.totalPairs_eq_leftPairs_add_rightPairs {K : ℕ} {dims : ℕ → ℕ} {R : Type*}
    (P : BidiagProd K dims R) {T : ℕ} (hT : T ≤ K) :
    P.totalPairs = P.leftPairs T + P.rightPairs T :=
  (Finset.sum_range_add_sum_Ico _ hT).symm

/-- Minimum intermediate dimension $r = \min_{0 \le k \le K} \mathrm{dims}(k)$. -/
def BidiagProd.minDim {K : ℕ} {dims : ℕ → ℕ} {R : Type*}
    (_P : BidiagProd K dims R) : ℕ :=
  (Finset.range (K + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩ dims

/-- Existence of a cut index `T ≤ K` attaining `dims T = P.minDim`. -/
theorem BidiagProd.exists_minDim_index {K : ℕ} {dims : ℕ → ℕ} {R : Type*}
    (P : BidiagProd K dims R) :
    ∃ T, T ≤ K ∧ dims T = P.minDim ∧ ∀ l, l ≤ K → P.minDim ≤ dims l := by
  obtain ⟨T, hTm, hT⟩ :=
    Finset.exists_mem_eq_inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩ dims
  rw [Finset.mem_range, Nat.lt_succ_iff] at hTm
  exact ⟨T, hTm, hT.symm, fun l hl ↦
    Finset.inf'_le dims (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))⟩

/-- All `K` active factors in `P` have nonnegative element pairs. -/
def BidiagProd.IsNonneg {K : ℕ} {dims : ℕ → ℕ} {R : Type*} [Zero R] [Preorder R]
    (P : BidiagProd K dims R) : Prop :=
  ∀ k, k < K → (P.factors k).IsNonneg

end BidiagProd

/-! ### 6. Rectangular condensed representation $\mathcal{BD}(A) = (\{\bar{g}_{ij}, g_{ij}\})$ -/

section BDRep

/-- Rectangular `n × m` condensed bidiagonal representation
$\mathcal{BD}(A) = (\{\bar{g}_{ij}, g_{ij}\}_{i,j=1}^{n,m})$, encoding
$A \in R^{n \times m}$ via the bidiagonal product form
($A = L_{n-1} \cdots L_1 D U_1 \cdots U_{m-1}$). -/
@[ext]
structure BDRep (n m : ℕ) (R : Type*) where
  /-- Matrix of diagonal-slot multipliers $\bar{g}_{ij}$ (with $\bar{g}_{ii}$ unused). -/
  gBar : Matrix (Fin n) (Fin m) R
  /-- Matrix of diagonal entries $g_{ii}$ and off-diagonal bidiagonal entries $g_{ij}$ (`i ≠ j`). -/
  g : Matrix (Fin n) (Fin m) R

/-- Rectangular diagonal middle factor $D = \mathbf{diag}(\{g_{ii}\}_{i=1}^{\min(n,m)})$ of `B`. -/
def BDRep.diagFactor {n m : ℕ} {R : Type*} [Zero R] (B : BDRep n m R) :
    Matrix (Fin n) (Fin m) R :=
  Matrix.rectDiagMatrix (fun i ↦ B.g ⟨i, (Nat.lt_min.mp i.2).1⟩ ⟨i, (Nat.lt_min.mp i.2).2⟩)

/-- `k`-th lower bidiagonal factor $L_k$ (`1 ≤ k < n`). -/
def BDRep.lowerFactor {n m : ℕ} {R : Type*} [Zero R] [One R] (B : BDRep n m R) (k : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  bilow n (k - 1) (min (n - 1) (m + k - 1))
    (fun p ↦ if hp : p + 1 < n ∧ p + 1 - k < m ∧ k ≤ p + 1 then
      B.gBar ⟨p + 1, hp.1⟩ ⟨p + 1 - k, hp.2.1⟩ else 1)
    (fun p ↦ if hp : p + 1 < n ∧ p + 1 - k < m ∧ k ≤ p + 1 then
      B.g ⟨p + 1, hp.1⟩ ⟨p + 1 - k, hp.2.1⟩ else 0)

/-- `l`-th upper bidiagonal factor $U_l$ (`1 ≤ l < m`). -/
def BDRep.upperFactor {n m : ℕ} {R : Type*} [Zero R] [One R] (B : BDRep n m R) (l : ℕ) :
    Matrix (Fin m) (Fin m) R :=
  biupp m (l - 1) (min (m - 1) (n + l - 1))
    (fun p ↦ if hp : p + 1 - l < n ∧ p + 1 < m ∧ l ≤ p + 1 then
      B.gBar ⟨p + 1 - l, hp.1⟩ ⟨p + 1, hp.2.1⟩ else 1)
    (fun p ↦ if hp : p + 1 - l < n ∧ p + 1 < m ∧ l ≤ p + 1 then
      B.g ⟨p + 1 - l, hp.1⟩ ⟨p + 1, hp.2.1⟩ else 0)

/-- Evaluated `n × m` matrix $A = L_{n-1} \cdots L_1 D U_1 \cdots U_{m-1}$ of `B`. -/
def BDRep.eval {n m : ℕ} {R : Type*} [Semiring R] (B : BDRep n m R) :
    Matrix (Fin n) (Fin m) R :=
  rangeProdDesc 1 n B.lowerFactor * B.diagFactor * rangeProdAsc 1 m B.upperFactor

/-- Definitional expansion of `BDRep.eval`. -/
theorem BDRep.eval_def {n m : ℕ} {R : Type*} [Semiring R] (B : BDRep n m R) :
    B.eval = rangeProdDesc 1 n B.lowerFactor * B.diagFactor * rangeProdAsc 1 m B.upperFactor := rfl

/-- Transpose of a `BDRep`, transposing both `gBar` and `g`. -/
def BDRep.transpose {n m : ℕ} {R : Type*} (B : BDRep n m R) : BDRep m n R :=
  ⟨B.gBarᵀ, B.gᵀ⟩

/-- Definitional expansion of `BDRep.transpose`. -/
theorem BDRep.transpose_def {n m : ℕ} {R : Type*} (B : BDRep n m R) :
    B.transpose = ⟨B.gBarᵀ, B.gᵀ⟩ := rfl

@[simp, grind =]
theorem BDRep.transpose_gBar {n m : ℕ} {R : Type*} (B : BDRep n m R) :
    B.transpose.gBar = B.gBarᵀ := rfl

@[simp, grind =]
theorem BDRep.transpose_g {n m : ℕ} {R : Type*} (B : BDRep n m R) :
    B.transpose.g = B.gᵀ := rfl

@[simp]
theorem BDRep.transpose_transpose {n m : ℕ} {R : Type*} (B : BDRep n m R) :
    B.transpose.transpose = B := rfl

/-- Transposing `B.lowerFactor k` yields `B.transpose.upperFactor k`. -/
@[simp]
theorem BDRep.transpose_lowerFactor {n m : ℕ} {R : Type*} [Zero R] [One R]
    (B : BDRep n m R) (k : ℕ) :
    (B.lowerFactor k)ᵀ = B.transpose.upperFactor k := by
  rw [BDRep.lowerFactor, BDRep.upperFactor, transpose_bilow]
  ext i j
  simp only [biupp_apply, BDRep.transpose_gBar, BDRep.transpose_g, transpose_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rw [ite_eq_left hij, ite_eq_left hij]
    by_cases h1 : k - 1 ≤ (i : ℕ) ∧ (i : ℕ) < min (n - 1) (m + k - 1)
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases h2 : (i : ℕ) + 1 < n ∧ (i : ℕ) + 1 - k < m ∧ k ≤ (i : ℕ) + 1
      · have h2' : (i : ℕ) + 1 - k < m ∧ (i : ℕ) + 1 < n ∧ k ≤ (i : ℕ) + 1 :=
          ⟨h2.2.1, h2.1, h2.2.2⟩
        rw [dite_eq_left h2, dite_eq_left h2']
      · have h2' : ¬ ((i : ℕ) + 1 - k < m ∧ (i : ℕ) + 1 < n ∧ k ≤ (i : ℕ) + 1) :=
          fun h ↦ h2 ⟨h.2.1, h.1, h.2.2⟩
        rw [dite_eq_right h2, dite_eq_right h2']
    · rw [ite_eq_right h1, ite_eq_right h1]
  · rw [ite_eq_right hij, ite_eq_right hij]
    by_cases h1 : (j : ℕ) = (i : ℕ) + 1 ∧ k - 1 ≤ (i : ℕ) ∧ (i : ℕ) < min (n - 1) (m + k - 1)
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases h2 : (i : ℕ) + 1 < n ∧ (i : ℕ) + 1 - k < m ∧ k ≤ (i : ℕ) + 1
      · have h2' : (i : ℕ) + 1 - k < m ∧ (i : ℕ) + 1 < n ∧ k ≤ (i : ℕ) + 1 :=
          ⟨h2.2.1, h2.1, h2.2.2⟩
        rw [dite_eq_left h2, dite_eq_left h2']
      · have h2' : ¬ ((i : ℕ) + 1 - k < m ∧ (i : ℕ) + 1 < n ∧ k ≤ (i : ℕ) + 1) :=
          fun h ↦ h2 ⟨h.2.1, h.1, h.2.2⟩
        rw [dite_eq_right h2, dite_eq_right h2']
    · rw [ite_eq_right h1, ite_eq_right h1]

/-- Transposing `B.upperFactor l` yields `B.transpose.lowerFactor l`. -/
@[simp]
theorem BDRep.transpose_upperFactor {n m : ℕ} {R : Type*} [Zero R] [One R]
    (B : BDRep n m R) (l : ℕ) :
    (B.upperFactor l)ᵀ = B.transpose.lowerFactor l := by
  rw [← transpose_inj, Matrix.transpose_transpose, B.transpose.transpose_lowerFactor,
    BDRep.transpose_transpose]

/-- Transposing `B.diagFactor` yields `B.transpose.diagFactor`. -/
@[simp]
theorem BDRep.transpose_diagFactor {n m : ℕ} {R : Type*} [Zero R] (B : BDRep n m R) :
    B.diagFactorᵀ = B.transpose.diagFactor := by
  ext j i
  simp only [transpose_apply, BDRep.diagFactor, Matrix.rectDiagMatrix_apply, BDRep.transpose_g]
  by_cases h : (j : ℕ) = (i : ℕ)
  · rw [dite_eq_left h.symm, dite_eq_left h]
    congr 1 <;> exact Fin.ext h.symm
  · have h' : (i : ℕ) ≠ (j : ℕ) := fun e ↦ h e.symm
    rw [dite_eq_right h', dite_eq_right h]

/-- **Transpose duality of $\mathcal{BD}(A)$.** Over a commutative semiring,
evaluating `B.transpose` equals `B.evalᵀ`. -/
@[simp]
theorem BDRep.transpose_eval {n m : ℕ} {R : Type*} [CommSemiring R] (B : BDRep n m R) :
    B.transpose.eval = B.evalᵀ := by
  rw [BDRep.eval_def, BDRep.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
    transpose_rangeProdAsc, transpose_rangeProdDesc, B.transpose_diagFactor, Matrix.mul_assoc]
  simp

/-- Diagonal entries $\bar{g}_{ii}$ of `gBar` have no effect on `BDRep.eval`. -/
theorem BDRep.eval_congr_offDiag {n m : ℕ} {R : Type*} [Semiring R] {B₁ B₂ : BDRep n m R}
    (hbar : ∀ (i : Fin n) (j : Fin m), (i : ℕ) ≠ (j : ℕ) → B₁.gBar i j = B₂.gBar i j)
    (hg : B₁.g = B₂.g) : B₁.eval = B₂.eval := by
  have hD : B₁.diagFactor = B₂.diagFactor := by simp [BDRep.diagFactor, hg]
  have hL : rangeProdDesc 1 n B₁.lowerFactor = rangeProdDesc 1 n B₂.lowerFactor := by
    refine rangeProdDesc_congr fun k hk1 _ ↦ ?_
    ext i j
    simp only [BDRep.lowerFactor, bilow_apply, hg]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · rw [ite_eq_left hij, ite_eq_left hij]
      by_cases hr : k - 1 ≤ (i : ℕ) ∧ (i : ℕ) < min (n - 1) (m + k - 1)
      · rw [ite_eq_left hr, ite_eq_left hr]
        split_ifs with hp
        · exact hbar _ _ (by dsimp; omega)
        · rfl
      · rw [ite_eq_right hr, ite_eq_right hr]
    · rw [ite_eq_right hij, ite_eq_right hij]
  have hU : rangeProdAsc 1 m B₁.upperFactor = rangeProdAsc 1 m B₂.upperFactor := by
    refine rangeProdAsc_congr fun l hl1 _ ↦ ?_
    ext i j
    simp only [BDRep.upperFactor, biupp_apply, hg]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · rw [ite_eq_left hij, ite_eq_left hij]
      by_cases hr : l - 1 ≤ (i : ℕ) ∧ (i : ℕ) < min (m - 1) (n + l - 1)
      · rw [ite_eq_left hr, ite_eq_left hr]
        split_ifs with hp
        · exact hbar _ _ (by dsimp; omega)
        · rfl
      · rw [ite_eq_right hr, ite_eq_right hr]
    · rw [ite_eq_right hij, ite_eq_right hij]
  rw [BDRep.eval, BDRep.eval, hL, hD, hU]

/-- Nonnegativity predicate $\mathcal{BD}(A) \ge 0$: all entries of `gBar` (off the
unused main diagonal) and `g` are nonnegative. -/
def BDRep.IsNonneg {n m : ℕ} {R : Type*} [Zero R] [Preorder R] (B : BDRep n m R) : Prop :=
  (∀ (i : Fin n) (j : Fin m), (i : ℕ) ≠ (j : ℕ) → 0 ≤ B.gBar i j) ∧
    (∀ (i : Fin n) (j : Fin m), 0 ≤ B.g i j)

/-- Definitional expansion of `BDRep.IsNonneg`. -/
theorem BDRep.isNonneg_def {n m : ℕ} {R : Type*} [Zero R] [Preorder R] (B : BDRep n m R) :
    B.IsNonneg ↔
      (∀ (i : Fin n) (j : Fin m), (i : ℕ) ≠ (j : ℕ) → 0 ≤ B.gBar i j) ∧
        (∀ (i : Fin n) (j : Fin m), 0 ≤ B.g i j) := Iff.rfl

@[simp]
theorem BDRep.isNonneg_transpose_iff {n m : ℕ} {R : Type*} [Zero R] [Preorder R]
    {B : BDRep n m R} : B.transpose.IsNonneg ↔ B.IsNonneg := by
  refine ⟨fun h ↦ ⟨fun i j hij ↦ h.1 j i hij.symm, fun i j ↦ h.2 j i⟩,
    fun h ↦ ⟨fun j i hji ↦ h.1 i j hji.symm, fun j i ↦ h.2 i j⟩⟩

/-- Unit-normalized off-diagonal bar predicate: every off-diagonal $\bar{g}_{ij} \in \{0, 1\}$. -/
def BDRep.IsUnitNormalized {n m : ℕ} {R : Type*} [Zero R] [One R] (B : BDRep n m R) : Prop :=
  ∀ (i : Fin n) (j : Fin m), (i : ℕ) ≠ (j : ℕ) → B.gBar i j = 0 ∨ B.gBar i j = 1

/-- Prefix-diagonal nonvanishing predicate $g_{ii} \neq 0$ for `i + 1 < min n m`. -/
def BDRep.HasNonzeroDiagPrefix {n m : ℕ} {R : Type*} [Zero R] (B : BDRep n m R) : Prop :=
  ∀ i : Fin (min n m), (i : ℕ) + 1 < min n m →
    B.g ⟨i, (Nat.lt_min.mp i.2).1⟩ ⟨i, (Nat.lt_min.mp i.2).2⟩ ≠ 0

/-- Every nonnegative `BDRep` evaluates to an entrywise nonnegative matrix. -/
theorem BDRep.eval_apply_nonneg {n m : ℕ} {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {B : BDRep n m R} (hB : B.IsNonneg) (i : Fin n) (j : Fin m) :
    0 ≤ B.eval i j := by
  have h10 : ∀ {d : ℕ} (r c : Fin d), 0 ≤ (1 : Matrix (Fin d) (Fin d) R) r c := fun r c ↦ by
    rw [Matrix.one_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  have hprod_asc : ∀ {d a b : ℕ} (F : ℕ → Matrix (Fin d) (Fin d) R),
      (∀ k, a ≤ k → k < b → ∀ r c, 0 ≤ F k r c) → ∀ r c, 0 ≤ rangeProdAsc a b F r c := by
    intro d a b F
    rcases le_or_gt b a with hba | hab
    · intro _ r c
      rw [rangeProdAsc_of_le hba]
      exact h10 r c
    · obtain ⟨t, rfl⟩ : ∃ t, b = a + t := ⟨b - a, by omega⟩
      induction t with
      | zero =>
        intro _ r c
        rw [Nat.add_zero, rangeProdAsc_of_le le_rfl]
        exact h10 r c
      | succ t ih =>
        intro hF r c
        rw [Nat.add_succ, rangeProdAsc_succ_right (Nat.le_add_right a t), Matrix.mul_apply]
        refine Finset.sum_nonneg fun s _ ↦
          mul_nonneg ?_ (hF (a + t) (Nat.le_add_right a t) (by omega) s c)
        rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht
        · rw [Nat.add_zero, rangeProdAsc_of_le le_rfl]
          exact h10 r s
        · exact ih (by omega) (fun k hk1 hk2 ↦ hF k hk1 (by omega)) r s
  have hL : ∀ r c, 0 ≤ rangeProdDesc 1 n B.lowerFactor r c := by
    intro r c
    have htr := hprod_asc (a := 1) (b := n) (fun k ↦ (B.lowerFactor k)ᵀ)
      (fun k hk1 _ u v ↦ by
        rw [transpose_apply, BDRep.lowerFactor]
        refine bilow_apply_nonneg n _ _ (fun p _ _ ↦ ?_) (fun p _ _ ↦ ?_) v u
        · split_ifs with hp
          · exact hB.1 _ _ (by dsimp; omega)
          · exact zero_le_one
        · split_ifs with hp
          · exact hB.2 _ _
          · exact le_rfl) c r
    rwa [← transpose_rangeProdDesc, transpose_apply] at htr
  have hU : ∀ r c, 0 ≤ rangeProdAsc 1 m B.upperFactor r c :=
    hprod_asc B.upperFactor fun l hl1 _ r c ↦ by
      rw [BDRep.upperFactor]
      refine biupp_apply_nonneg m _ _ (fun p _ _ ↦ ?_) (fun p _ _ ↦ ?_) r c
      · split_ifs with hp
        · exact hB.1 _ _ (by dsimp; omega)
        · exact zero_le_one
      · split_ifs with hp
        · exact hB.2 _ _
        · exact le_rfl
  have hD : ∀ r c, 0 ≤ B.diagFactor r c :=
    rectDiagMatrix_nonneg_iff.mpr fun _ ↦ hB.2 _ _
  rw [BDRep.eval, Matrix.mul_apply]
  refine Finset.sum_nonneg fun s _ ↦ mul_nonneg ?_ (hU s j)
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (hL i t) (hD t s)

/-- Canonical `BDRep` representation $\mathcal{BD}(I_n)$ of the `n × n` identity matrix `1`. -/
def BDRep.identity (n : ℕ) (R : Type*) [Zero R] [One R] : BDRep n n R where
  gBar := of fun _ _ ↦ 1
  g := 1

@[simp, grind =]
theorem BDRep.identity_gBar (n : ℕ) (R : Type*) [Zero R] [One R] :
    (BDRep.identity n R).gBar = of fun _ _ ↦ 1 := rfl

@[simp, grind =]
theorem BDRep.identity_g (n : ℕ) (R : Type*) [Zero R] [One R] :
    (BDRep.identity n R).g = 1 := rfl

/-- Evaluating `BDRep.identity n R` yields the identity matrix `1`. -/
@[simp]
theorem BDRep.identity_eval (n : ℕ) (R : Type*) [CommSemiring R] :
    (BDRep.identity n R).eval = 1 := by
  have hL : ∀ k, 1 ≤ k → k < n → (BDRep.identity n R).lowerFactor k = 1 := by
    intro k hk1 _
    ext i j
    simp only [BDRep.lowerFactor, BDRep.identity, bilow_apply, Matrix.one_apply, of_apply]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hij' : i = j := Fin.ext hij
      rw [ite_eq_left hij, ite_eq_left hij']
      split_ifs <;> rfl
    · have hne : i ≠ j := fun e ↦ hij (congrArg Fin.val e)
      rw [ite_eq_right hij, ite_eq_right hne]
      by_cases hr : (i : ℕ) = (j : ℕ) + 1 ∧ k - 1 ≤ (j : ℕ) ∧ (j : ℕ) < min (n - 1) (n + k - 1)
      · rw [ite_eq_left hr]
        by_cases hp : (j : ℕ) + 1 < n ∧ (j : ℕ) + 1 - k < n ∧ k ≤ (j : ℕ) + 1
        · rw [dite_eq_left hp]
          have hne' : (⟨(j : ℕ) + 1, hp.1⟩ : Fin n) ≠ ⟨(j : ℕ) + 1 - k, hp.2.1⟩ := by
            intro e; have := congrArg Fin.val e; dsimp at this; omega
          exact ite_eq_right hne'
        · exact dite_eq_right hp
      · exact ite_eq_right hr
  have hU : ∀ l, 1 ≤ l → l < n → (BDRep.identity n R).upperFactor l = 1 := by
    intro l hl1 hln
    have htr : (BDRep.identity n R).transpose = BDRep.identity n R := by
      ext i j <;> simp [BDRep.identity, BDRep.transpose, Matrix.one_apply]
    rw [← transpose_inj, transpose_upperFactor, htr, hL l hl1 hln, transpose_one]
  have hLP : rangeProdDesc 1 n (BDRep.identity n R).lowerFactor = 1 := by
    rw [rangeProdDesc_congr (g := fun _ ↦ 1) hL, rangeProdDesc_one]
  have hUP : rangeProdAsc 1 n (BDRep.identity n R).upperFactor = 1 := by
    rw [rangeProdAsc_congr (g := fun _ ↦ 1) hU, rangeProdAsc_one]
  have hD : (BDRep.identity n R).diagFactor = 1 := by
    ext i j
    simp [BDRep.diagFactor, BDRep.identity, Matrix.one_apply, Fin.ext_iff]
  rw [BDRep.eval, hLP, hD, hUP, mul_one, mul_one]

/-- `BDRep.identity n R` is nonnegative and unit-normalized. -/
theorem BDRep.isNonneg_identity (n : ℕ) (R : Type*) [Zero R] [One R] [Preorder R]
    [ZeroLEOneClass R] :
    (BDRep.identity n R).IsNonneg ∧ (BDRep.identity n R).IsUnitNormalized := by
  refine ⟨⟨fun _ _ _ ↦ zero_le_one, fun i j ↦ ?_⟩, fun _ _ _ ↦ Or.inr rfl⟩
  simp only [BDRep.identity, Matrix.one_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

end BDRep

end Papers.arxiv_2510_10502
