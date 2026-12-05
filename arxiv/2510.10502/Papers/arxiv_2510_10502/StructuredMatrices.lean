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
public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Order.Field.Basic

/-!
# Repeated-Node Structured Matrices and Bidiagonal Expansions

This module formalizes composable rectangular bidiagonal chains (`BidiagChain`), the general
bidiagonal product expansion of structured matrices with consecutive repeated nodes (`eq:bfs`),
and explicit repeated-node factorizations for rectangular Cauchy, Vandermonde,
Cauchy–Vandermonde, and Bernstein–Vandermonde matrices from Rong Huang and Jungong Xue
(`arXiv:2510.10502v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.BidiagChain`, `Papers.arxiv_2510_10502.BDRep.toBidiagChain`:
  dimension-indexed composable chains of rectangular `BidiagFactor`s and bridges to `BidiagProd`
  and `BDRep`.
* `Papers.arxiv_2510_10502.runIndex`, `Papers.arxiv_2510_10502.runStartEmb`,
  `Papers.arxiv_2510_10502.rowShiftStage`, `Papers.arxiv_2510_10502.rowRepeatStage`,
  `Papers.arxiv_2510_10502.rowRepeatFactor`, `Papers.arxiv_2510_10502.rowRepeatChain`:
  consecutive-run indexing and left bidiagonal shift/repeat expansion operators.
* `Papers.arxiv_2510_10502.repeatedNode_factorization`,
  `Papers.arxiv_2510_10502.repeatedNode_eq_bfs`,
  `Papers.arxiv_2510_10502.repeatedNodeBidiagProd`,
  `Papers.arxiv_2510_10502.repeatedNodeBidiagProd_evalCast`: general distinct-node submatrix
  factorization and nonnegative `BidiagProd` representation of repeated-node matrices.
* `Papers.arxiv_2510_10502.rectCauchyMatrix`, `Papers.arxiv_2510_10502.repeatedVandermonde`,
  `Papers.arxiv_2510_10502.cauchyVandermonde`, `Papers.arxiv_2510_10502.bernsteinVandermonde`:
  concrete structured matrix families and their `repeatedNode_*` factorizations.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 2.1
  (`\label{sec2.1}`, lines 304–323) and Section 5 (`\label{sec5}`, lines 927–938).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

/-! ### 1. Composable `BidiagChain` combinators and `BidiagProd` / `BDRep` bridges -/

section ChainCombinators
variable {R : Type*}

/-- Re-indexes the outer dimensions `(n₁, m₁)` of a `BidiagFactor` to `(n₂, m₂)`, preserving its
orientation, active element-pair interval, and entry sequences. -/
def BidiagFactor.recast {n₁ m₁ : ℕ} (n₂ m₂ : ℕ) (F : BidiagFactor n₁ m₁ R) :
    BidiagFactor n₂ m₂ R :=
  ⟨F.isUpper, F.firstIdx, F.endIdx, F.barVal, F.offVal⟩

/-- Evaluating `F.recast n₂ m₂` under dimension equalities `hn : n₁ = n₂` and `hm : m₁ = m₂`
agrees with re-indexing `F.eval` via `Fin.cast`. -/
theorem BidiagFactor.recast_eval {n₁ m₁ n₂ m₂ : ℕ} [NonAssocSemiring R] (F : BidiagFactor n₁ m₁ R)
    (hn : n₁ = n₂) (hm : m₁ = m₂) :
    (F.recast n₂ m₂).eval = F.eval.submatrix (Fin.cast hn.symm) (Fin.cast hm.symm) := by
  subst hn; subst hm; rfl

/-- Formal transpose of a rectangular `BidiagFactor`, toggling `isUpper` while keeping the active
interval and entry sequences unchanged. -/
def BidiagFactor.transpose {n m : ℕ} (F : BidiagFactor n m R) : BidiagFactor m n R :=
  ⟨!F.isUpper, F.firstIdx, F.endIdx, F.barVal, F.offVal⟩

/-- Over a commutative semiring, evaluating `F.transpose` yields the matrix transpose `F.evalᵀ`. -/
@[simp]
theorem BidiagFactor.transpose_eval {n m : ℕ} [CommSemiring R] (F : BidiagFactor n m R) :
    F.transpose.eval = F.evalᵀ := by
  rw [BidiagFactor.eval_def, BidiagFactor.eval_def]
  cases h : F.isUpper <;> simp [BidiagFactor.transpose, h, Matrix.transpose_mul]

/-- Evaluates a `BidiagProd K dims R` chain as an `n × m` matrix using endpoint dimension
equalities `dims 0 = n` and `dims K = m`. -/
def BidiagProd.evalCast {K n m : ℕ} {dims : ℕ → ℕ} [Semiring R] (P : BidiagProd K dims R)
    (h0 : dims 0 = n) (hK : dims K = m) : Matrix (Fin n) (Fin m) R :=
  P.eval.submatrix (Fin.cast h0.symm) (Fin.cast hK.symm)

/-- Dimension-indexed composable chain of rectangular `BidiagFactor` factors from row dimension `n`
to column dimension `m`. -/
inductive BidiagChain (R : Type*) : ℕ → ℕ → Type _
  /-- Empty bidiagonal chain of square dimension `n × n`, evaluating to the identity matrix. -/
  | nil (n : ℕ) : BidiagChain R n n
  /-- Prepends an `n × p` rectangular bidiagonal factor `F` onto a `p × m` chain `C`. -/
  | cons {n p m : ℕ} (F : BidiagFactor n p R) (C : BidiagChain R p m) : BidiagChain R n m

/-- Evaluates a `BidiagChain R n m` to the matrix product `Matrix (Fin n) (Fin m) R` of its
constituent factors. -/
def BidiagChain.eval [Semiring R] : ∀ {n m : ℕ}, BidiagChain R n m → Matrix (Fin n) (Fin m) R
  | _, _, .nil _ => 1
  | _, _, .cons F C => F.eval * C.eval

/-- Evaluating the empty chain `BidiagChain.nil n` returns the `n × n` identity matrix `1`. -/
theorem BidiagChain.eval_nil (n : ℕ) [Semiring R] :
    (BidiagChain.nil (R := R) n).eval = 1 := rfl

/-- Evaluating `BidiagChain.cons F C` returns `F.eval * C.eval`. -/
theorem BidiagChain.eval_cons {n p m : ℕ} [Semiring R] (F : BidiagFactor n p R)
    (C : BidiagChain R p m) : (BidiagChain.cons F C).eval = F.eval * C.eval := rfl

/-- Componentwise nonnegativity predicate requiring every factor in a `BidiagChain` to satisfy
`BidiagFactor.IsNonneg`. -/
def BidiagChain.IsNonneg [Zero R] [Preorder R] : ∀ {n m : ℕ}, BidiagChain R n m → Prop
  | _, _, .nil _ => True
  | _, _, .cons F C => F.IsNonneg ∧ C.IsNonneg

/-- Singleton `BidiagChain` wrapping a single rectangular `BidiagFactor`. -/
abbrev BidiagChain.single {n m : ℕ} (F : BidiagFactor n m R) : BidiagChain R n m :=
  .cons F (.nil m)

/-- Evaluating a singleton chain `BidiagChain.single F` returns `F.eval`. -/
@[simp]
theorem BidiagChain.single_eval {n m : ℕ} [Semiring R] (F : BidiagFactor n m R) :
    (BidiagChain.single F).eval = F.eval := Matrix.mul_one F.eval

/-- Concatenates a `BidiagChain R n p` with a `BidiagChain R p m` into a `BidiagChain R n m`. -/
def BidiagChain.append : ∀ {n p m : ℕ}, BidiagChain R n p → BidiagChain R p m → BidiagChain R n m
  | _, _, _, .nil _, C₂ => C₂
  | _, _, _, .cons F C₁, C₂ => .cons F (C₁.append C₂)

/-- Concatenating two `BidiagChain`s multiplies their evaluated matrices and preserves
`BidiagChain.IsNonneg` if and only if both chains are nonnegative. -/
theorem BidiagChain.append_eval_nonneg {n p m : ℕ} (C₁ : BidiagChain R n p)
    (C₂ : BidiagChain R p m) :
    (∀ [Semiring R], (C₁.append C₂).eval = C₁.eval * C₂.eval) ∧
      (∀ [Zero R] [Preorder R], (C₁.append C₂).IsNonneg ↔ C₁.IsNonneg ∧ C₂.IsNonneg) := by
  induction C₁ with
  | nil => exact ⟨fun {_} ↦ (Matrix.one_mul _).symm, fun {_ _} ↦ by simp [append, IsNonneg]⟩
  | cons _ _ ih =>
    exact ⟨fun {_} ↦ by dsimp only [append, eval]; rw [(ih C₂).1, Matrix.mul_assoc],
      fun {_ _} ↦ by dsimp only [append, IsNonneg]; rw [(ih C₂).2, and_assoc]⟩

/-- Transports a `BidiagChain R n₁ m₁` along dimension equalities `n₁ = n₂` and `m₁ = m₂`. -/
def BidiagChain.cast {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (C : BidiagChain R n₁ m₁) : BidiagChain R n₂ m₂ := hn ▸ hm ▸ C

/-- Casting a `BidiagChain` re-indexes its evaluated matrix via `Fin.cast` and preserves
`BidiagChain.IsNonneg`. -/
theorem BidiagChain.cast_eval_nonneg {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (C : BidiagChain R n₁ m₁) :
    (∀ [Semiring R], (C.cast hn hm).eval = C.eval.submatrix (Fin.cast hn.symm) (Fin.cast hm.symm)) ∧
      (∀ [Zero R] [Preorder R], (C.cast hn hm).IsNonneg ↔ C.IsNonneg) := by
  subst hn; subst hm; exact ⟨fun {_} ↦ rfl, fun {_ _} ↦ Iff.rfl⟩

/-- Reverses a `BidiagChain R n m` and transposes each constituent `BidiagFactor` to form a
`BidiagChain R m n`. -/
def BidiagChain.transpose : ∀ {n m : ℕ}, BidiagChain R n m → BidiagChain R m n
  | _, _, .nil n => .nil n
  | _, _, .cons F C => C.transpose.append (.single F.transpose)

/-- Transposing a `BidiagChain` transposes its evaluated matrix over a commutative semiring and
preserves `BidiagChain.IsNonneg`. -/
theorem BidiagChain.transpose_eval_nonneg {n m : ℕ} (C : BidiagChain R n m) :
    (∀ [CommSemiring R], C.transpose.eval = C.evalᵀ) ∧
      (∀ [Zero R] [Preorder R], C.transpose.IsNonneg ↔ C.IsNonneg) := by
  induction C with
  | nil => exact ⟨fun {_} ↦ transpose_one.symm, fun {_ _} ↦ Iff.rfl⟩
  | cons F _ ih =>
    refine ⟨fun {_} ↦ by
      dsimp only [transpose, eval]
      rw [(append_eval_nonneg _ _).1, ih.1, single_eval, F.transpose_eval, transpose_mul],
      fun {_ _} ↦ (append_eval_nonneg _ _).2.trans
        ⟨fun ⟨hC, hF, _⟩ ↦ ⟨hF, ih.2.mp hC⟩, fun ⟨hF, hC⟩ ↦ ⟨ih.2.mpr hC, hF, trivial⟩⟩⟩

/-- Concatenates a family of square `n × n` `BidiagChain`s indexed by `L : List ℕ` in list order. -/
def BidiagChain.prodList {n : ℕ} (f : ℕ → BidiagChain R n n) : List ℕ → BidiagChain R n n
  | [] => .nil n
  | k :: ks => (f k).append (prodList f ks)

/-- Evaluating `BidiagChain.prodList f L` yields the ordered list product of `(f k).eval`, and
factorwise nonnegativity on `L` implies `IsNonneg` of the combined chain. -/
theorem BidiagChain.prodList_eval_nonneg {n : ℕ} (f : ℕ → BidiagChain R n n) (L : List ℕ) :
    (∀ [Semiring R], (prodList f L).eval = (L.map fun k ↦ (f k).eval).prod) ∧
      (∀ [Zero R] [Preorder R], (∀ k ∈ L, (f k).IsNonneg) → (prodList f L).IsNonneg) := by
  induction L with
  | nil => exact ⟨fun {_} ↦ rfl, fun {_ _} _ ↦ trivial⟩
  | cons k _ ih =>
    refine ⟨fun {_} ↦ by simp [prodList, (append_eval_nonneg _ _).1, ih.1],
      fun {_ _} hL ↦ (append_eval_nonneg _ _).2.mpr
        ⟨hL k List.mem_cons_self, ih.2 fun j hj ↦ hL j (List.mem_cons_of_mem _ hj)⟩⟩

/-- Concatenates square `BidiagChain`s `f k` over the half-open interval `[a, b)` in ascending
(`rev = false`) or descending (`rev = true`) index order. -/
def BidiagChain.onRange {n : ℕ} (rev : Bool) (a b : ℕ) (f : ℕ → BidiagChain R n n) :
    BidiagChain R n n :=
  prodList (fun t ↦ f (a + t)) (if rev then (List.range (b - a)).reverse else List.range (b - a))

/-- Evaluating `BidiagChain.onRange` matches `rangeProdAsc` when `rev = false` and `rangeProdDesc`
when `rev = true`, preserving `IsNonneg` whenever `f k` is nonnegative for `a ≤ k < b`. -/
theorem BidiagChain.onRange_eval_nonneg {n : ℕ} (a b : ℕ) (f : ℕ → BidiagChain R n n) :
    (∀ [Semiring R], (onRange false a b f).eval = rangeProdAsc a b fun k ↦ (f k).eval) ∧
      (∀ [Semiring R], (onRange true a b f).eval = rangeProdDesc a b fun k ↦ (f k).eval) ∧
      (∀ [Zero R] [Preorder R] (rev : Bool),
        (∀ k, a ≤ k → k < b → (f k).IsNonneg) → (onRange rev a b f).IsNonneg) :=
  ⟨fun {_} ↦ by simp [onRange, (prodList_eval_nonneg _ _).1, rangeProdAsc_def],
    fun {_} ↦ by simp [onRange, (prodList_eval_nonneg _ _).1, rangeProdDesc_def],
    fun {_ _} rev hf ↦ (prodList_eval_nonneg _ _).2 fun t ht ↦ by
      cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_reverse] at ht
      all_goals rw [List.mem_range] at ht; exact hf (a + t) (by omega) (by omega)⟩

/-- Number of `BidiagFactor` steps in a `BidiagChain`. -/
abbrev BidiagChain.length : ∀ {n m : ℕ}, BidiagChain R n m → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ C => C.length + 1

/-- Prepends an initial matrix dimension `n` onto a dimension sequence `dims : ℕ → ℕ`. -/
abbrev consDims (n : ℕ) (dims : ℕ → ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => dims k

/-- Sequence of intermediate matrix dimensions along a `BidiagChain`. -/
abbrev BidiagChain.dims : ∀ {n m : ℕ}, BidiagChain R n m → ℕ → ℕ
  | n, _, .nil _ => fun _ ↦ n
  | n, _, .cons _ C => consDims n C.dims

/-- The initial dimension `C.dims 0` of `C : BidiagChain R n m` equals `n`. -/
theorem BidiagChain.dims_zero {n m : ℕ} (C : BidiagChain R n m) : C.dims 0 = n := by
  cases C <;> rfl

/-- The terminal dimension `C.dims C.length` of `C : BidiagChain R n m` equals `m`. -/
theorem BidiagChain.dims_end : ∀ {n m : ℕ} (C : BidiagChain R n m), C.dims C.length = m
  | _, _, .nil _ => rfl
  | _, _, .cons _ C => C.dims_end

/-- Converts a composable `C : BidiagChain R n m` into an indexed `BidiagProd C.length C.dims R`. -/
def BidiagChain.toBidiagProd [Zero R] [One R] :
    ∀ {n m : ℕ} (C : BidiagChain R n m), BidiagProd C.length C.dims R
  | _, _, .nil _ => ⟨fun _ ↦ ⟨false, 0, 0, fun _ ↦ 1, fun _ ↦ 0⟩⟩
  | n, _, .cons F C => ⟨fun | 0 => F.recast n (C.dims 0) | k' + 1 => C.toBidiagProd.factors k'⟩

/-- Converting `C : BidiagChain R n m` via `toBidiagProd` preserves both matrix evaluation
(`evalCast`) and `IsNonneg`. -/
theorem BidiagChain.toBidiagProd_eval_nonneg {n m : ℕ} (C : BidiagChain R n m) :
    (∀ [Semiring R], C.toBidiagProd.evalCast C.dims_zero C.dims_end = C.eval) ∧
      (∀ [Zero R] [One R] [Preorder R], C.toBidiagProd.IsNonneg ↔ C.IsNonneg) := by
  induction C with
  | nil m =>
    exact ⟨fun {_} ↦ chainMatProd_self (fun _ ↦ m)
      (fun k ↦ (((BidiagChain.nil (R := R) m).toBidiagProd).factors k).eval) 0,
      fun {_ _ _} ↦ ⟨fun _ ↦ trivial, fun _ _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩⟩
  | @cons n _ _ F C ih =>
    refine ⟨fun {_} ↦ ?_, fun {_ _ _} ↦
      ⟨fun h ↦ ⟨h 0 (Nat.zero_lt_succ _), ih.2.mp fun k hk ↦ h (k + 1) (Nat.succ_lt_succ hk)⟩,
        fun ⟨hF, hC⟩ k hk ↦ ?_⟩⟩
    · let M := fun k ↦ ((BidiagChain.cons F C).toBidiagProd.factors k).eval
      have hsh : ∀ t, chainMatProd (consDims n C.dims) M 1 (t + 1)
          (Nat.succ_le_succ (Nat.zero_le t)) =
          chainMatProd C.dims (fun k ↦ M (k + 1)) 0 t (Nat.zero_le t) := fun t ↦ by
        induction t with
        | zero => rw [chainMatProd_self, chainMatProd_self]
        | succ t iht => rw [chainMatProd_succ_right _ _ (Nat.succ_le_succ (Nat.zero_le t)), iht,
            chainMatProd_succ_right _ _ (Nat.zero_le t)]
      change (chainMatProd _ M 0 (C.length + 1) (Nat.zero_le _)).submatrix _ _ = _
      rw [chainMatProd_succ_left _ _ (Nat.zero_lt_succ C.length),
        show M 0 = (F.recast n (C.dims 0)).eval from rfl,
        BidiagFactor.recast_eval F rfl C.dims_zero.symm, hsh C.length]
      ext; rw [submatrix_apply, Matrix.mul_apply, BidiagChain.eval, ← ih.1, Matrix.mul_apply]
      exact Fintype.sum_equiv (Fin.castOrderIso C.dims_zero).toEquiv _ _ fun _ ↦ rfl
    · cases k with | zero => exact hF | succ k => exact ih.2.mpr hC k (Nat.lt_of_succ_lt_succ hk)

/-- Prefix `BidiagChain` constructed from the first `k` factors of an indexed factor family `F`. -/
def BidiagProd.toChainAux {dims : ℕ → ℕ} (F : ∀ k, BidiagFactor (dims k) (dims (k + 1)) R) :
    ∀ k : ℕ, BidiagChain R (dims 0) (dims k)
  | 0 => .nil (dims 0)
  | k + 1 => (toChainAux F k).append (.single (F k))

/-- Converts a `BidiagProd K dims R` with endpoint equalities `dims 0 = n` and `dims K = m` into a
composable `BidiagChain R n m`. -/
def BidiagProd.toChain {K n m : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims R) (h0 : dims 0 = n)
    (hK : dims K = m) : BidiagChain R n m :=
  (BidiagProd.toChainAux P.factors K).cast h0 hK

/-- Converting `P : BidiagProd K dims R` via `toChain` agrees with `P.evalCast` and preserves
`IsNonneg`. -/
theorem BidiagProd.toChain_eval_nonneg {K n m : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims R)
    (h0 : dims 0 = n) (hK : dims K = m) :
    (∀ [Semiring R], (P.toChain h0 hK).eval = P.evalCast h0 hK) ∧
      (∀ [Zero R] [Preorder R], P.IsNonneg → (P.toChain h0 hK).IsNonneg) := by
  refine ⟨fun {_} ↦ ?_, fun {_ _} hP ↦ ?_⟩
  · suffices ∀ k, (toChainAux P.factors k).eval =
        chainMatProd dims (fun t ↦ (P.factors t).eval) 0 k (Nat.zero_le k) by
      rw [toChain, (BidiagChain.cast_eval_nonneg h0 hK _).1, this K]; rfl
    intro k; induction k with
    | zero => exact (chainMatProd_self _ _ 0).symm
    | succ k ih =>
      dsimp only [toChainAux]; rw [(BidiagChain.append_eval_nonneg _ _).1, ih,
        BidiagChain.single_eval, chainMatProd_succ_right dims _ (Nat.zero_le k)]
  · rw [toChain, (BidiagChain.cast_eval_nonneg h0 hK _).2]
    suffices ∀ k ≤ K, (toChainAux P.factors k).IsNonneg from this K le_rfl
    intro k hk; induction k with
    | zero => trivial
    | succ _ ih =>
      exact (BidiagChain.append_eval_nonneg _ _).2.mpr
        ⟨ih (Nat.le_of_succ_le hk), hP _ hk, trivial⟩

/-- Square lower bidiagonal `BidiagFactor n n R` encoding `bilow n a b xBar x`. -/
def bilowFactor (n a b : ℕ) (xBar x : ℕ → R) : BidiagFactor n n R := ⟨false, a, b, xBar, x⟩

/-- Evaluating `bilowFactor n a b xBar x` produces `bilow n a b xBar x`. -/
@[simp]
theorem bilowFactor_eval (n a b : ℕ) [Semiring R] (xBar x : ℕ → R) :
    (bilowFactor n a b xBar x).eval = bilow n a b xBar x := by
  change (BidiagFactor.mk false a b xBar x).eval = _
  rw [BidiagFactor.eval_def, ite_eq_right Bool.false_ne_true, rectId_self, mul_one]

/-- Rectangular identity `BidiagFactor n m R` encoding `rectId n m R` with no active pairs. -/
def rectIdFactor (n m : ℕ) (R : Type*) [Zero R] [One R] : BidiagFactor n m R :=
  ⟨false, 0, 0, fun _ ↦ 1, fun _ ↦ 0⟩

/-- Evaluating `rectIdFactor n m R` produces `rectId n m R`. -/
@[simp]
theorem rectIdFactor_eval (n m : ℕ) (R : Type*) [Semiring R] :
    (rectIdFactor n m R).eval = rectId n m R := by
  change (BidiagFactor.mk false 0 0 (fun _ ↦ (1 : R)) (fun _ ↦ 0)).eval = _
  rw [BidiagFactor.eval_def, ite_eq_right Bool.false_ne_true, bilow_of_le n le_rfl, Matrix.one_mul]

/-- The `k`-th square lower bidiagonal `BidiagFactor n n R` associated with a rectangular
condensed representation `B : BDRep n m R`. -/
def BDRep.lowerBidiagFactor {n m : ℕ} [Zero R] [One R] (B : BDRep n m R) (k : ℕ) :
    BidiagFactor n n R :=
  bilowFactor n (k - 1) (min (n - 1) (m + k - 1))
    (fun p ↦ if hp : p + 1 < n ∧ p + 1 - k < m ∧ k ≤ p + 1 then
      B.gBar ⟨p + 1, hp.1⟩ ⟨p + 1 - k, hp.2.1⟩ else 1)
    (fun p ↦ if hp : p + 1 < n ∧ p + 1 - k < m ∧ k ≤ p + 1 then
      B.g ⟨p + 1, hp.1⟩ ⟨p + 1 - k, hp.2.1⟩ else 0)

/-- Rectangular diagonal `BidiagFactor n m R` extracting the main diagonal entries of a
`BDRep n m R`. -/
def BDRep.diagBidiagFactor {n m : ℕ} [Zero R] (B : BDRep n m R) : BidiagFactor n m R :=
  ⟨true, 0, m, fun p ↦ if hp : p < min n m then
      B.g ⟨p, (Nat.lt_min.mp hp).1⟩ ⟨p, (Nat.lt_min.mp hp).2⟩ else 0, fun _ ↦ 0⟩

/-- Expands a rectangular condensed bidiagonal representation `B : BDRep n m R` into a
`BidiagChain R n m` of lower, diagonal, and upper bidiagonal factors. -/
def BDRep.toBidiagChain {n m : ℕ} [Zero R] [One R] (B : BDRep n m R) : BidiagChain R n m :=
  let low : ∀ {a b}, BDRep a b R → BidiagChain R a a := fun {a _} X ↦
    BidiagChain.onRange true 1 a fun k ↦ .single (X.lowerBidiagFactor k)
  ((low B).append (.single B.diagBidiagFactor)).append (low B.transpose).transpose

/-- Expanding `B : BDRep n m R` via `toBidiagChain` evaluates to `B.eval` over any commutative
semiring and preserves `IsNonneg`. -/
theorem BDRep.toBidiagChain_eval_nonneg {n m : ℕ} (B : BDRep n m R) :
    (∀ [CommSemiring R], B.toBidiagChain.eval = B.eval) ∧
      (∀ [Zero R] [One R] [Preorder R] [ZeroLEOneClass R],
        B.IsNonneg → B.toBidiagChain.IsNonneg) := by
  refine ⟨fun {_} ↦ ?_, fun {_ _ _ _} hB ↦ ?_⟩
  · have hL : ∀ {a b : ℕ} (X : BDRep a b R),
        (BidiagChain.onRange true 1 a fun k ↦ .single (X.lowerBidiagFactor k)).eval =
          rangeProdDesc 1 a X.lowerFactor := fun {a _} X ↦ by
      rw [(BidiagChain.onRange_eval_nonneg 1 a _).2.1]
      exact rangeProdDesc_congr fun _ _ _ ↦ by simp [BDRep.lowerBidiagFactor]; rfl
    have hD : B.diagBidiagFactor.eval = B.diagFactor := by
      let d : ℕ → R := fun p ↦ if hp : p < min n m then
        B.g ⟨p, (Nat.lt_min.mp hp).1⟩ ⟨p, (Nat.lt_min.mp hp).2⟩ else 0
      have hbi : biupp m 0 m d (fun _ ↦ 0) = diagonal (fun j : Fin m ↦ d j) := by
        ext i j; simp only [biupp_apply, diagonal_apply, Fin.ext_iff, zero_le, true_and]
        by_cases h : (i : ℕ) = (j : ℕ)
        · rw [ite_eq_left h, ite_eq_left i.2, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h]; split_ifs <;> rfl
      change rectId n m R * biupp m 0 m d (fun _ ↦ 0) = Matrix.rectDiagMatrix _
      rw [hbi]; ext i j
      simp only [mul_diagonal, rectId_apply, Matrix.rectDiagMatrix_apply, d]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [ite_eq_left hij, one_mul, dite_eq_left hij,
          dite_eq_left (Nat.lt_min.mpr ⟨hij ▸ i.2, j.2⟩)]
        congr 1 <;> exact Fin.ext hij.symm
      · rw [ite_eq_right hij, zero_mul, dite_eq_right hij]
    rw [BDRep.toBidiagChain, (BidiagChain.append_eval_nonneg _ _).1,
      (BidiagChain.append_eval_nonneg _ _).1, hL, BidiagChain.single_eval, hD,
      (BidiagChain.transpose_eval_nonneg _).1, hL, transpose_rangeProdDesc, B.eval_def]
    simp
  · have hL : ∀ {a b : ℕ} {X : BDRep a b R}, X.IsNonneg →
        (BidiagChain.onRange true 1 a fun k ↦ .single (X.lowerBidiagFactor k)).IsNonneg :=
      fun hX ↦ by
        rw [BDRep.isNonneg_def] at hX; refine (BidiagChain.onRange_eval_nonneg 1 _ _).2.2 true
          fun k hk1 _ ↦ ⟨⟨fun p _ _ ↦ ?_, fun p _ _ ↦ ?_⟩, trivial⟩ <;>
          dsimp only [BDRep.lowerBidiagFactor, bilowFactor] <;> split_ifs
        exacts [hX.1 _ _ (show p + 1 ≠ p + 1 - k by omega), zero_le_one, hX.2 _ _, le_rfl]
    rw [BDRep.toBidiagChain, (BidiagChain.append_eval_nonneg _ _).2,
      (BidiagChain.append_eval_nonneg _ _).2, (BidiagChain.transpose_eval_nonneg _).2]
    refine ⟨⟨hL hB, ⟨fun _ _ _ ↦ ?_, fun _ _ _ ↦ le_rfl⟩, trivial⟩,
      hL (BDRep.isNonneg_transpose_iff.mpr hB)⟩
    rw [BDRep.isNonneg_def] at hB; dsimp only [BDRep.diagBidiagFactor]; split_ifs
    exacts [hB.2 _ _, le_rfl]
end ChainCombinators

/-! ### 2. Repeated-node structured matrix expansion -/

section RepeatedNodeExpansion

/-- Every strictly increasing sequence `rowStart : Fin (n₁ + 1) → ℕ` satisfies `u ≤ rowStart u`. -/
theorem le_rowStart {n₁ : ℕ} {rowStart : Fin (n₁ + 1) → ℕ} (hmono : StrictMono rowStart)
    (u : Fin (n₁ + 1)) : (u : ℕ) ≤ rowStart u := by
  induction u using Fin.induction with
  | zero => exact Nat.zero_le _
  | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hmono k.castSucc_lt_succ))

/-- For strictly increasing `rowStart : Fin (n₁ + 1) → ℕ` ending at `n`, every run start
`rowStart k.castSucc` is strictly less than `n`. -/
theorem rowStart_castSucc_lt {n n₁ : ℕ} {rowStart : Fin (n₁ + 1) → ℕ}
    (hlast : rowStart (Fin.last n₁) = n) (hmono : StrictMono rowStart) (k : Fin n₁) :
    rowStart k.castSucc < n :=
  lt_of_lt_of_le (hmono k.castSucc_lt_succ) (hlast ▸ hmono.monotone (Fin.le_last k.succ))

/-- Strictly increasing order embedding `Fin n₁ ↪o Fin n` mapping each run index `k` to its
starting row index `rowStart k.castSucc`. -/
def runStartEmb {n n₁ : ℕ} (rowStart : Fin (n₁ + 1) → ℕ) (hlast : rowStart (Fin.last n₁) = n)
    (hmono : StrictMono rowStart) : Fin n₁ ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun k ↦ ⟨rowStart k.castSucc, rowStart_castSucc_lt hlast hmono k⟩)
    (fun _ _ hk ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hk))

/-- Coercing `runStartEmb rowStart hlast hmono k` to `ℕ` yields `rowStart k.castSucc`. -/
@[simp]
theorem coe_runStartEmb {n n₁ : ℕ} (rowStart : Fin (n₁ + 1) → ℕ)
    (hlast : rowStart (Fin.last n₁) = n) (hmono : StrictMono rowStart) (k : Fin n₁) :
    (runStartEmb rowStart hlast hmono k : ℕ) = rowStart k.castSucc := rfl

/-- Unique run index `k : Fin n₁` containing `i : Fin n`, characterized by
`rowStart k.castSucc ≤ i < rowStart k.succ`. -/
def runIndex {n n₁ : ℕ} (rowStart : Fin (n₁ + 1) → ℕ) (h0 : rowStart 0 = 0)
    (hlast : rowStart (Fin.last n₁) = n) (hmono : StrictMono rowStart) (i : Fin n) : Fin n₁ :=
  match n₁, rowStart, h0, hlast, hmono with
  | 0, _, h0, hlast, _ => False.elim (by have := hlast.symm.trans h0; exact absurd i.2 (by omega))
  | m + 1, rs, h0, _, hmono =>
    if h : rs (Fin.castSucc (Fin.last m)) ≤ (i : ℕ) then Fin.last m
    else (runIndex (n := rs (Fin.castSucc (Fin.last m))) (n₁ := m) (fun k ↦ rs k.castSucc) h0 rfl
      (fun (a b : Fin (m + 1)) (hab : a < b) ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hab))
      ⟨i, Nat.lt_of_not_ge h⟩).castSucc

/-- Representative starting index `rowStart k.castSucc : Fin n` of the run containing `i`. -/
abbrev runRep {n n₁ : ℕ} (rowStart : Fin (n₁ + 1) → ℕ) (h0 : rowStart 0 = 0)
    (hlast : rowStart (Fin.last n₁) = n) (hmono : StrictMono rowStart) (i : Fin n) : Fin n :=
  runStartEmb rowStart hlast hmono (runIndex rowStart h0 hlast hmono i)

/-- Every index `i : Fin n` lies in `[rowStart k.castSucc, rowStart k.succ)` for
`k = runIndex rowStart h0 hlast hmono i`. -/
theorem runIndex_bounds {n n₁ : ℕ} {rowStart : Fin (n₁ + 1) → ℕ} (h0 : rowStart 0 = 0)
    (hlast : rowStart (Fin.last n₁) = n) (hmono : StrictMono rowStart) (i : Fin n) :
    rowStart (runIndex rowStart h0 hlast hmono i).castSucc ≤ (i : ℕ) ∧
      (i : ℕ) < rowStart (runIndex rowStart h0 hlast hmono i).succ := by
  induction n₁ generalizing n with
  | zero => have := hlast.symm.trans h0; exact absurd i.2 (by omega)
  | succ m ih =>
    dsimp only [runIndex]; by_cases h : rowStart (Fin.castSucc (Fin.last m)) ≤ (i : ℕ)
    · rw [dite_eq_left h]; exact ⟨h, hlast ▸ i.2⟩
    · rw [dite_eq_right h]; exact ih h0 rfl
        (fun _ _ hab ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hab)) ⟨i, Nat.lt_of_not_ge h⟩

/-- Entrywise formula for left multiplication of an `n × p` matrix `Y` by the elementary lower
bidiagonal matrix `elemLow n t u v`. -/
theorem elemLow_mul_apply {n p : ℕ} {R : Type*} [NonAssocSemiring R] (t : ℕ) (u v : R)
    (Y : Matrix (Fin n) (Fin p) R) (i : Fin n) (j : Fin p) :
    (elemLow n t u v * Y) i j = if (i : ℕ) = t then u * Y i j
      else if h : (i : ℕ) = t + 1 then v * Y ⟨t, by omega⟩ j + Y i j else Y i j := by
  rw [elemLow_def, Matrix.mul_apply]
  have hz : ∀ s : Fin n, s ≠ i → (i : ℕ) ≠ t + 1 ∨ (s : ℕ) ≠ t →
      bilow n t (t + 1) (fun _ ↦ u) (fun _ ↦ v) i s * Y s j = 0 := fun s hsi hst ↦ by
    rw [bilow_apply, ite_eq_right fun e ↦ hsi (Fin.ext e.symm), ite_eq_right (by omega), zero_mul]
  by_cases hit1 : (i : ℕ) = t + 1
  · let s₀ : Fin n := ⟨t, by omega⟩
    rw [ite_eq_right (by omega), dite_eq_left hit1, Finset.sum_eq_add s₀ i
      (fun e ↦ by have := congrArg Fin.val e; dsimp only [s₀] at this; omega)
      (fun s _ ⟨h1, h2⟩ ↦ hz s h2 (Or.inr fun e ↦ h1 (Fin.ext e)))
      (fun h ↦ absurd (mem_univ _) h) (fun h ↦ absurd (mem_univ _) h),
      bilow_apply, ite_eq_right (by dsimp only [s₀]; omega),
      ite_eq_left ⟨by dsimp only [s₀]; omega, le_rfl, Nat.lt_succ_self t⟩,
      bilow_apply, ite_eq_left rfl, ite_eq_right (by omega), one_mul]
  · rw [Finset.sum_eq_single i (fun s _ hs ↦ hz s hs (Or.inl hit1)) (fun h ↦ absurd (mem_univ _) h),
      bilow_apply, ite_eq_left rfl]
    by_cases hit : (i : ℕ) = t
    · rw [ite_eq_left hit, ite_eq_left ⟨by omega, by omega⟩]
    · rw [ite_eq_right hit, dite_eq_right hit1, ite_eq_right (by omega), one_mul]

/-- Square `n × n` product of elementary lower bidiagonal shift matrices `elemLow n t 0 1` moving
rows `0, ..., n₁ - 1` to the run starting positions `rowStart k.castSucc`. -/
def rowShiftStage (n n₁ : ℕ) (rowStart : Fin (n₁ + 1) → ℕ) (R : Type*) [Semiring R] :
    Matrix (Fin n) (Fin n) R :=
  rangeProdAsc 1 n₁ fun k ↦ if hk : k < n₁ then
    rangeProdDesc k (rowStart (Fin.castSucc ⟨k, hk⟩)) (fun t ↦ elemLow n t 0 1) else 1

/-- Square `n × n` product of elementary lower bidiagonal cumulative-copy matrices
`elemLow n t 1 1` propagating each run start across its consecutive repeated rows. -/
def rowRepeatStage (n n₁ : ℕ) (rowStart : Fin (n₁ + 1) → ℕ) (R : Type*) [Semiring R] :
    Matrix (Fin n) (Fin n) R :=
  rangeProdAsc 0 n₁ fun k ↦ if hk : k < n₁ then
    rangeProdDesc (rowStart (Fin.castSucc ⟨k, hk⟩)) (rowStart (Fin.succ ⟨k, hk⟩) - 1)
      (fun t ↦ elemLow n t 1 1) else 1

/-- Rectangular `n × n₁` bidiagonal expansion matrix `rowRepeatStage * rowShiftStage * rectId`
duplicating `n₁` distinct rows across consecutive runs determined by `rowStart`. -/
def rowRepeatFactor (n n₁ : ℕ) (rowStart : Fin (n₁ + 1) → ℕ) (R : Type*) [Semiring R] :
    Matrix (Fin n) (Fin n₁) R :=
  rowRepeatStage n n₁ rowStart R * rowShiftStage n n₁ rowStart R * rectId n n₁ R

private theorem rangeProdDesc_elemLow_mul_apply {n p a b : ℕ} {R : Type*} [Semiring R]
    (hab : a ≤ b) (hb : b < n) (d : R) {Y : Matrix (Fin n) (Fin p) R} {j : Fin p}
    (hz : ∀ i : Fin n, a < (i : ℕ) → (i : ℕ) ≤ b → Y i j = 0) (i : Fin n) :
    (rangeProdDesc a b (fun t ↦ elemLow n t d 1) * Y) i j =
      if (i : ℕ) = b then Y ⟨a, lt_of_le_of_lt hab hb⟩ j
      else if a ≤ (i : ℕ) ∧ (i : ℕ) < b then d * Y ⟨a, lt_of_le_of_lt hab hb⟩ j else Y i j := by
  induction hab generalizing i with
  | refl =>
    rw [rangeProdDesc_of_le le_rfl, Matrix.one_mul]; split_ifs with h1 <;>
      first | exact congrArg (Y · j) (Fin.ext h1) | omega | rfl
  | @step c hac ih =>
    have hac' : a ≤ c := hac
    have ih' := ih (Nat.lt_of_succ_lt hb) (fun q h1 h2 ↦ hz q h1 (Nat.le_succ_of_le h2))
    rw [rangeProdDesc_succ_right hac', Matrix.mul_assoc, elemLow_mul_apply]
    by_cases hit : (i : ℕ) = c
    · rw [ite_eq_left hit, ih' i, ite_eq_left hit, ite_eq_right (by omega),
        ite_eq_left ⟨by omega, by omega⟩]
    · rw [ite_eq_right hit]; by_cases hit1 : (i : ℕ) = c + 1
      · rw [dite_eq_left hit1, one_mul, ih' ⟨c, by omega⟩, ite_eq_left rfl, ih' i,
          ite_eq_right (by omega), ite_eq_right (by omega), hz i (by omega) (by omega), add_zero,
          ite_eq_left hit1]
      · rw [dite_eq_right hit1, ih' i]; split_ifs <;> first | rfl | omega

private theorem rangeProdAsc_elemLow_colIndicator {n n₁ : ℕ} {R : Type*} [Semiring R]
    {a b : Fin n₁ → ℕ} (ha : StrictMono a) (hab : ∀ u, a u ≤ b u) (hb : ∀ u, b u < n)
    (d : R) (Y : Matrix (Fin n) (Fin n₁) R) (Q : Fin n → Fin n₁ → Prop)
    [∀ r k, Decidable (Q r k)] (d₀ : ℕ) (hd₀ : d₀ ≤ n₁)
    (hY : ∀ r k, Y r k = if (r : ℕ) = a k then 1 else 0)
    (heq : ∀ u (r : Fin n),
      (if (r : ℕ) = b u then (1 : R) else if a u ≤ (r : ℕ) ∧ (r : ℕ) < b u then d * 1
        else if (r : ℕ) = a u then 1 else 0) = if Q r u then 1 else 0)
    (hgt : ∀ c u : Fin n₁, u < c → ∀ q : Fin n, (q : ℕ) ≤ b u → ¬ Q q c)
    (r : Fin n) (k : Fin n₁) :
    (rangeProdAsc (n₁ - d₀) n₁ (fun m ↦ if hm : m < n₁ then
      rangeProdDesc (a ⟨m, hm⟩) (b ⟨m, hm⟩) (fun t ↦ elemLow n t d 1) else 1) * Y) r k =
      if (k : ℕ) < n₁ - d₀ then (if (r : ℕ) = a k then 1 else 0)
      else (if Q r k then 1 else 0) := by
  let fn : ℕ → Matrix (Fin n) (Fin n) R := fun m ↦ if hm : m < n₁ then
    rangeProdDesc (a ⟨m, hm⟩) (b ⟨m, hm⟩) (fun t ↦ elemLow n t d 1) else 1
  induction d₀ generalizing r k with
  | zero => rw [Nat.sub_zero, rangeProdAsc_of_le le_rfl, Matrix.one_mul, ite_eq_left k.2, hY]
  | succ d₀ ih =>
    set s := n₁ - (d₀ + 1); have hs : s < n₁ := by omega
    let u : Fin n₁ := ⟨s, hs⟩; let Z := rangeProdAsc (n₁ - d₀) n₁ fn * Y
    have ih' : ∀ (q : Fin n) (c : Fin n₁), Z q c =
        if (c : ℕ) < s + 1 then (if (q : ℕ) = a c then 1 else 0) else (if Q q c then 1 else 0) :=
      fun q c ↦ by dsimp only [Z]; rw [ih (by omega) q c, show n₁ - d₀ = s + 1 by omega]
    change (rangeProdAsc s n₁ fn * Y) r k = _
    rw [rangeProdAsc_succ_left hs, show s + 1 = n₁ - d₀ by omega, Matrix.mul_assoc]
    dsimp only [fn]; rw [dite_eq_left hs]
    change (rangeProdDesc (a u) (b u) (fun t ↦ elemLow n t d 1) * Z) r k = _
    by_cases hku : k = u
    · rw [hku, rangeProdDesc_elemLow_mul_apply (hab u) (hb u) d (fun q h1 _ ↦ by
          rw [ih' q u, ite_eq_left (Nat.lt_succ_self s), ite_eq_right (by omega)]) r,
        ih', ite_eq_left (Nat.lt_succ_self s), ite_eq_left rfl, ih' r u,
        ite_eq_left (Nat.lt_succ_self s), ite_eq_right (Nat.lt_irrefl s)]
      exact heq u r
    · have hne : (k : ℕ) ≠ s := fun e ↦ hku (Fin.ext e)
      have hz0 : ∀ q : Fin n, a u ≤ (q : ℕ) → (q : ℕ) ≤ b u → Z q k = 0 := fun q h1 h2 ↦ by
        rw [ih' q k]; by_cases hks : (k : ℕ) < s + 1
        · have := ha (show k < u by rw [Fin.lt_def]; change (k : ℕ) < s; omega)
          rw [ite_eq_left hks, ite_eq_right (by omega)]
        · rw [ite_eq_right hks, ite_eq_right
            (hgt k u (by rw [Fin.lt_def]; change s < (k : ℕ); omega) q h2)]
      rw [rangeProdDesc_elemLow_mul_apply (hab u) (hb u) d (fun q h1 h2 ↦ hz0 q h1.le h2) r,
        hz0 ⟨a u, lt_of_le_of_lt (hab u) (hb u)⟩ le_rfl (hab u), mul_zero]
      have hleft : (if (r : ℕ) = b u then 0 else if a u ≤ (r : ℕ) ∧ (r : ℕ) < b u then 0
          else Z r k) = Z r k := by
        split_ifs with h1 h2
        exacts [(hz0 r (h1 ▸ hab u) (h1 ▸ le_rfl)).symm, (hz0 r h2.1 h2.2.le).symm, rfl]
      rw [hleft, ih' r k]; by_cases hks : (k : ℕ) < s
      · rw [ite_eq_left (by omega), ite_eq_left hks]
      · rw [ite_eq_right (by omega), ite_eq_right hks]

/-- Entrywise indicator formula for `rowShiftStage n n₁ rowStart R * rectId n n₁ R`, placing `1` at
`(rowStart k.castSucc, k)` and `0` elsewhere. -/
theorem rowShiftStage_mul_rectId_apply {n n₁ : ℕ} {rowStart : Fin (n₁ + 1) → ℕ}
    (h0 : rowStart 0 = 0) (hlast : rowStart (Fin.last n₁) = n) (hmono : StrictMono rowStart)
    (R : Type*) [Semiring R] (i : Fin n) (k : Fin n₁) :
    (rowShiftStage n n₁ rowStart R * rectId n n₁ R) i k =
      if (i : ℕ) = rowStart k.castSucc then 1 else 0 := by
  have h1 := rangeProdAsc_elemLow_colIndicator (a := fun u ↦ (u : ℕ))
    (b := fun u ↦ rowStart u.castSucc) (fun _ _ h ↦ h) (fun u ↦ le_rowStart hmono u.castSucc)
    (rowStart_castSucc_lt hlast hmono) (0 : R) (rectId n n₁ R)
    (fun r c ↦ (r : ℕ) = rowStart c.castSucc) (n₁ - 1) (Nat.sub_le _ _) (fun _ _ ↦ rfl)
    (fun u r ↦ by
      have : (u : ℕ) ≤ rowStart u.castSucc := le_rowStart hmono u.castSucc
      rw [zero_mul]; split_ifs <;> first | rfl | omega)
    (fun c u huc _ h2 ↦ by have := hmono (Fin.castSucc_lt_castSucc_iff.mpr huc); omega) i k
  rw [show n₁ - (n₁ - 1) = 1 by have := k.2; omega] at h1
  rw [rowShiftStage]; refine h1.trans ?_
  by_cases hk0 : (k : ℕ) < 1
  · have hk_eq : k.castSucc = 0 := Fin.ext (by simp only [Fin.val_castSucc, Fin.val_zero]; omega)
    rw [ite_eq_left hk0, hk_eq, h0, show (k : ℕ) = 0 by omega]
  · rw [ite_eq_right hk0]

section RunProps
variable {n n₁ : ℕ} {rowStart : Fin (n₁ + 1) → ℕ} (h0 : rowStart 0 = 0)
  (hlast : rowStart (Fin.last n₁) = n) (hmono : StrictMono rowStart)

/-- An index `i : Fin n` satisfies `rowStart k.castSucc ≤ i < rowStart k.succ` if and only if
`runIndex rowStart h0 hlast hmono i = k`. -/
theorem rowStart_le_and_lt_iff_runIndex_eq (i : Fin n) (k : Fin n₁) :
    (rowStart k.castSucc ≤ (i : ℕ) ∧ (i : ℕ) < rowStart k.succ) ↔
      runIndex rowStart h0 hlast hmono i = k := by
  refine ⟨fun ⟨hle, hlt⟩ ↦ ?_, fun heq ↦ heq ▸ runIndex_bounds h0 hlast hmono i⟩
  obtain ⟨hle₀, hlt₀⟩ := runIndex_bounds h0 hlast hmono i
  rcases lt_trichotomy (runIndex rowStart h0 hlast hmono i) k with hk | heq | hk
  · have := hmono.monotone (Fin.succ_le_castSucc_iff.mpr hk); omega
  · exact heq
  · have := hmono.monotone (Fin.succ_le_castSucc_iff.mpr hk); omega

/-- Evaluating `runIndex` at the `k`-th run start `runStartEmb rowStart hlast hmono k` recovers
`k`. -/
@[simp]
theorem runIndex_runStartEmb (k : Fin n₁) :
    runIndex rowStart h0 hlast hmono (runStartEmb rowStart hlast hmono k) = k :=
  (rowStart_le_and_lt_iff_runIndex_eq h0 hlast hmono _ k).mp ⟨le_rfl, hmono k.castSucc_lt_succ⟩

/-- Entrywise indicator formula for `rowRepeatFactor`: entry `(i, k)` equals `1` when
`runIndex rowStart h0 hlast hmono i = k` and `0` otherwise. -/
theorem rowRepeatFactor_apply (R : Type*) [Semiring R] (i : Fin n) (k : Fin n₁) :
    rowRepeatFactor n n₁ rowStart R i k =
      if runIndex rowStart h0 hlast hmono i = k then 1 else 0 := by
  have hfull := rangeProdAsc_elemLow_colIndicator (a := fun u ↦ rowStart u.castSucc)
    (b := fun u ↦ rowStart u.succ - 1) (fun _ _ h ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr h))
    (fun u ↦ Nat.le_sub_one_of_lt (hmono u.castSucc_lt_succ))
    (fun u ↦ by
      have := hmono u.castSucc_lt_succ
      have : rowStart u.succ ≤ n := hlast ▸ hmono.monotone (Fin.le_last u.succ); omega)
    (1 : R) (rowShiftStage n n₁ rowStart R * rectId n n₁ R)
    (fun r c ↦ rowStart c.castSucc ≤ (r : ℕ) ∧ (r : ℕ) < rowStart c.succ) n₁ le_rfl
    (rowShiftStage_mul_rectId_apply h0 hlast hmono R)
    (fun u r ↦ by have := hmono u.castSucc_lt_succ; rw [one_mul]; split_ifs <;> first | rfl | omega)
    (fun c u huc _ h2 ↦ by
      have := hmono u.castSucc_lt_succ
      have := hmono.monotone (Fin.succ_le_castSucc_iff.mpr huc); omega) i k
  simp only [Nat.sub_self, Nat.not_lt_zero, ↓reduceIte,
    rowStart_le_and_lt_iff_runIndex_eq h0 hlast hmono i k] at hfull
  rw [rowRepeatFactor, Matrix.mul_assoc, rowRepeatStage]; exact hfull

/-- Left-multiplying an `n₁ × p` matrix `M` by `rowRepeatFactor n n₁ rowStart R` copies row
`runIndex rowStart h0 hlast hmono i` of `M` into row `i`. -/
theorem rowRepeatFactor_mul_apply {p : ℕ} {R : Type*} [Semiring R] (M : Matrix (Fin n₁) (Fin p) R)
    (i : Fin n) (j : Fin p) :
    (rowRepeatFactor n n₁ rowStart R * M) i j = M (runIndex rowStart h0 hlast hmono i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (runIndex rowStart h0 hlast hmono i)
    (fun _ _ hk ↦ by rw [rowRepeatFactor_apply h0 hlast hmono, ite_eq_right hk.symm, zero_mul])
    (fun hk ↦ absurd (mem_univ _) hk), rowRepeatFactor_apply h0 hlast hmono, ite_eq_left rfl,
    one_mul]
end RunProps

/-- Transpose identity expressing `(rowRepeatFactor m m₁ colStart R)ᵀ` as `rectId m₁ m R` followed
by the transposed shift and repeat stages. -/
theorem transpose_rowRepeatFactor (m m₁ : ℕ) (colStart : Fin (m₁ + 1) → ℕ) (R : Type*)
    [CommSemiring R] : (rowRepeatFactor m m₁ colStart R)ᵀ =
      rectId m₁ m R * (rowShiftStage m m₁ colStart R)ᵀ * (rowRepeatStage m m₁ colStart R)ᵀ := by
  rw [rowRepeatFactor, Matrix.transpose_mul, Matrix.transpose_mul, rectId_transpose,
    ← Matrix.mul_assoc]

/-- Explicit `BidiagChain R n n₁` of elementary lower bidiagonal factors and `rectIdFactor`
realizing `rowRepeatFactor n n₁ rowStart R`. -/
def rowRepeatChain (n n₁ : ℕ) (rowStart : Fin (n₁ + 1) → ℕ) (R : Type*) [Zero R] [One R] :
    BidiagChain R n n₁ :=
  ((BidiagChain.onRange false 0 n₁ fun k ↦ if hk : k < n₁ then
      BidiagChain.onRange true (rowStart (Fin.castSucc ⟨k, hk⟩)) (rowStart (Fin.succ ⟨k, hk⟩) - 1)
        (fun t ↦ .single (bilowFactor n t (t + 1) (fun _ ↦ (1 : R)) (fun _ ↦ 1)))
      else .nil n).append
    (BidiagChain.onRange false 1 n₁ fun k ↦ if hk : k < n₁ then
      BidiagChain.onRange true k (rowStart (Fin.castSucc ⟨k, hk⟩))
        (fun t ↦ .single (bilowFactor n t (t + 1) (fun _ ↦ (0 : R)) (fun _ ↦ 1)))
      else .nil n)).append (.single (rectIdFactor n n₁ R))

/-- Evaluating `rowRepeatChain n n₁ rowStart R` yields `rowRepeatFactor n n₁ rowStart R`, and all
of its factors satisfy `IsNonneg` over any preordered structure with `0 ≤ 1`. -/
theorem rowRepeatChain_eval_nonneg (n n₁ : ℕ) (rowStart : Fin (n₁ + 1) → ℕ) (R : Type*) :
    (∀ [Semiring R], (rowRepeatChain n n₁ rowStart R).eval = rowRepeatFactor n n₁ rowStart R) ∧
      (∀ [Zero R] [One R] [Preorder R] [ZeroLEOneClass R],
        (rowRepeatChain n n₁ rowStart R).IsNonneg) := by
  refine ⟨fun {_} ↦ ?_, fun {_ _ _ _} ↦ ?_⟩
  · rw [rowRepeatChain, (BidiagChain.append_eval_nonneg _ _).1,
      (BidiagChain.append_eval_nonneg _ _).1, (BidiagChain.onRange_eval_nonneg 0 n₁ _).1,
      (BidiagChain.onRange_eval_nonneg 1 n₁ _).1, BidiagChain.single_eval, rectIdFactor_eval,
      rowRepeatFactor, rowRepeatStage, rowShiftStage]
    congr 2 <;> refine rangeProdAsc_congr fun k _ hk ↦ ?_ <;>
      simp [hk, (BidiagChain.onRange_eval_nonneg _ _ _).2.1, elemLow_def]
  · rw [rowRepeatChain, (BidiagChain.append_eval_nonneg _ _).2,
      (BidiagChain.append_eval_nonneg _ _).2]
    refine ⟨⟨(BidiagChain.onRange_eval_nonneg 0 n₁ _).2.2 false fun _ _ hk ↦ ?_,
        (BidiagChain.onRange_eval_nonneg 1 n₁ _).2.2 false fun _ _ hk ↦ ?_⟩,
      ⟨fun _ _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
      trivial⟩
    · rw [dite_eq_left hk]; exact (BidiagChain.onRange_eval_nonneg _ _ _).2.2 true fun _ _ _ ↦
        ⟨⟨fun _ _ _ ↦ zero_le_one, fun _ _ _ ↦ zero_le_one⟩, trivial⟩
    · rw [dite_eq_left hk]; exact (BidiagChain.onRange_eval_nonneg _ _ _).2.2 true fun _ _ _ ↦
        ⟨⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ zero_le_one⟩, trivial⟩

/-- Complete `BidiagProd` representation of an `n × m` repeated-node matrix built from row/column
run partitions `rowStart`, `colStart` and a distinct-node representation `B : BDRep n₁ m₁ R`. -/
def repeatedNodeBidiagProd (n n₁ m m₁ : ℕ) (rowStart : Fin (n₁ + 1) → ℕ)
    (colStart : Fin (m₁ + 1) → ℕ) {R : Type*} [Zero R] [One R] (B : BDRep n₁ m₁ R) :=
  (((rowRepeatChain n n₁ rowStart R).append B.toBidiagChain).append
    (rowRepeatChain m m₁ colStart R).transpose).toBidiagProd

/-- Nonnegativity of the distinct-node representation `B : BDRep n₁ m₁ R` implies nonnegativity of
`repeatedNodeBidiagProd n n₁ m m₁ rowStart colStart B`. -/
theorem isNonneg_repeatedNodeBidiagProd (n n₁ m m₁ : ℕ) (rowStart : Fin (n₁ + 1) → ℕ)
    (colStart : Fin (m₁ + 1) → ℕ) {R : Type*} [Zero R] [One R] [Preorder R] [ZeroLEOneClass R]
    {B : BDRep n₁ m₁ R} (hB : B.IsNonneg) :
    (repeatedNodeBidiagProd n n₁ m m₁ rowStart colStart B).IsNonneg := by
  rw [repeatedNodeBidiagProd, (BidiagChain.toBidiagProd_eval_nonneg _).2,
    (BidiagChain.append_eval_nonneg _ _).2, (BidiagChain.append_eval_nonneg _ _).2,
    (BidiagChain.transpose_eval_nonneg _).2]
  exact ⟨⟨(rowRepeatChain_eval_nonneg n n₁ rowStart R).2, (B.toBidiagChain_eval_nonneg).2 hB⟩,
    (rowRepeatChain_eval_nonneg m m₁ colStart R).2⟩

section BfsFactorization
variable {n n₁ m m₁ : ℕ} {rowStart : Fin (n₁ + 1) → ℕ} {colStart : Fin (m₁ + 1) → ℕ}
  (hr0 : rowStart 0 = 0) (hrlast : rowStart (Fin.last n₁) = n) (hrmono : StrictMono rowStart)
  (hc0 : colStart 0 = 0) (hclast : colStart (Fin.last m₁) = m) (hcmono : StrictMono colStart)

/-- Any `n × m` matrix `A` that is constant on the consecutive row and column runs determined by
`rowStart` and `colStart` factors through its `n₁ × m₁` distinct-node submatrix via left and right
multiplication by `rowRepeatFactor` and `rowRepeatFactorᵀ`. -/
theorem repeatedNode_factorization {R : Type*} [Semiring R] (A : Matrix (Fin n) (Fin m) R)
    (hconst : ∀ i j, A i j =
      A (runRep rowStart hr0 hrlast hrmono i) (runRep colStart hc0 hclast hcmono j)) :
    A = rowRepeatFactor n n₁ rowStart R *
      A.submatrix (runStartEmb rowStart hrlast hrmono) (runStartEmb colStart hclast hcmono) *
      (rowRepeatFactor m m₁ colStart R)ᵀ := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (runIndex colStart hc0 hclast hcmono j)
    (fun _ _ hl ↦ by
      rw [transpose_apply, rowRepeatFactor_apply hc0 hclast hcmono, ite_eq_right hl.symm, mul_zero])
    (fun hl ↦ absurd (mem_univ _) hl), transpose_apply, rowRepeatFactor_apply hc0 hclast hcmono,
    ite_eq_left rfl, mul_one, rowRepeatFactor_mul_apply hr0 hrlast hrmono, submatrix_apply,
    ← hconst i j]

/-- Expanded bidiagonal product factorization of a repeated-node matrix `A` whose distinct-node
submatrix admits a condensed bidiagonal representation `B : BDRep n₁ m₁ R`. -/
theorem repeatedNode_eq_bfs {R : Type*} [CommSemiring R] {A : Matrix (Fin n) (Fin m) R}
    (hconst : ∀ i j, A i j =
      A (runRep rowStart hr0 hrlast hrmono i) (runRep colStart hc0 hclast hcmono j))
    {B : BDRep n₁ m₁ R} (hB : A.submatrix (runStartEmb rowStart hrlast hrmono)
      (runStartEmb colStart hclast hcmono) = B.eval) :
    A = rowRepeatStage n n₁ rowStart R * rowShiftStage n n₁ rowStart R * rectId n n₁ R *
      (rangeProdDesc 1 n₁ B.lowerFactor * B.diagFactor * rangeProdAsc 1 m₁ B.upperFactor) *
      (rectId m₁ m R * (rowShiftStage m m₁ colStart R)ᵀ * (rowRepeatStage m m₁ colStart R)ᵀ) := by
  rw [repeatedNode_factorization hr0 hrlast hrmono hc0 hclast hcmono A hconst, hB, B.eval_def,
    rowRepeatFactor, transpose_rowRepeatFactor]

/-- Evaluating `repeatedNodeBidiagProd n n₁ m m₁ rowStart colStart B` recovers the repeated-node
matrix `A` whenever the distinct-node submatrix of `A` equals `B.eval`. -/
theorem repeatedNodeBidiagProd_evalCast {R : Type*} [CommSemiring R] {A : Matrix (Fin n) (Fin m) R}
    (hconst : ∀ i j, A i j =
      A (runRep rowStart hr0 hrlast hrmono i) (runRep colStart hc0 hclast hcmono j))
    (B : BDRep n₁ m₁ R) (hB : A.submatrix (runStartEmb rowStart hrlast hrmono)
      (runStartEmb colStart hclast hcmono) = B.eval) :
    (repeatedNodeBidiagProd n n₁ m m₁ rowStart colStart B).evalCast
        (BidiagChain.dims_zero _) (BidiagChain.dims_end _) = A := by
  rw [repeatedNodeBidiagProd, (BidiagChain.toBidiagProd_eval_nonneg _).1,
    (BidiagChain.append_eval_nonneg _ _).1, (BidiagChain.append_eval_nonneg _ _).1,
    (rowRepeatChain_eval_nonneg n n₁ rowStart R).1, (B.toBidiagChain_eval_nonneg).1,
    (BidiagChain.transpose_eval_nonneg _).1, (rowRepeatChain_eval_nonneg m m₁ colStart R).1, ← hB,
    ← repeatedNode_factorization hr0 hrlast hrmono hc0 hclast hcmono A hconst]
end BfsFactorization
end RepeatedNodeExpansion

/-! ### 3. Concrete structured matrices with repeated nodes -/

section ConcreteStructuredMatrices
variable {n n₁ m m₁ : ℕ} {rowStart : Fin (n₁ + 1) → ℕ} {colStart : Fin (m₁ + 1) → ℕ}

/-- Rectangular `n × m` Cauchy matrix with `(i, j)` entry `(x i + y j)⁻¹` over a field `K`. -/
def rectCauchyMatrix {K : Type*} [Field K] (x : Fin n → K) (y : Fin m → K) :
    Matrix (Fin n) (Fin m) K :=
  of fun i j ↦ (x i + y j)⁻¹

/-- Entry `(i, j)` of `rectCauchyMatrix x y` equals `(x i + y j)⁻¹`. -/
@[simp, grind =]
theorem rectCauchyMatrix_apply {K : Type*} [Field K] (x : Fin n → K)
    (y : Fin m → K) (i : Fin n) (j : Fin m) :
    rectCauchyMatrix x y i j = (x i + y j)⁻¹ := rfl

/-- Square `rectCauchyMatrix x y` coincides with the canonical square `Matrix.cauchyMatrix x y`. -/
@[simp]
theorem rectCauchyMatrix_self {K : Type*} [Field K] (x y : Fin n → K) :
    rectCauchyMatrix x y = Matrix.cauchyMatrix x y := rfl

/-- Over a strictly ordered field, `rectCauchyMatrix x y` has nonnegative entries whenever
`0 < x i + y j` for all `i` and `j`. -/
theorem rectCauchyMatrix_apply_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x : Fin n → K} {y : Fin m → K} (h : ∀ i j, 0 < x i + y j) (i : Fin n) (j : Fin m) :
    0 ≤ rectCauchyMatrix x y i j := inv_nonneg.mpr (h i j).le

/-- Rectangular `n × m` Vandermonde matrix with row nodes `x : Fin n → R` and column degree map
`colIdx : Fin m → Fin m₁`, having `(i, j)` entry `x i ^ (colIdx j : ℕ)`. -/
def repeatedVandermonde {R : Type*} [CommSemiring R] (x : Fin n → R) (colIdx : Fin m → Fin m₁) :
    Matrix (Fin n) (Fin m) R :=
  of fun i j ↦ x i ^ (colIdx j : ℕ)

/-- Entry `(i, j)` of `repeatedVandermonde x colIdx` equals `x i ^ (colIdx j : ℕ)`. -/
@[simp, grind =]
theorem repeatedVandermonde_apply {R : Type*} [CommSemiring R] (x : Fin n → R)
    (colIdx : Fin m → Fin m₁) (i : Fin n) (j : Fin m) :
    repeatedVandermonde x colIdx i j = x i ^ (colIdx j : ℕ) := rfl

/-- Square `repeatedVandermonde x id` coincides with the canonical square `Matrix.vandermonde x`. -/
@[simp]
theorem repeatedVandermonde_id_self {R : Type*} [CommRing R] (x : Fin n → R) :
    repeatedVandermonde x (id : Fin n → Fin n) = Matrix.vandermonde x := by
  ext; rw [repeatedVandermonde_apply, id_eq, Matrix.vandermonde_apply]

/-- Over an ordered commutative semiring, `repeatedVandermonde x c` has nonnegative entries
whenever all nodes `x i` are nonnegative. -/
theorem repeatedVandermonde_apply_nonneg {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {x : Fin n → R} (hx : ∀ i, 0 ≤ x i) (c : Fin m → Fin m₁) (i : Fin n)
    (j : Fin m) : 0 ≤ repeatedVandermonde x c i j := pow_nonneg (hx i) _

/-- Rectangular `n × m` Cauchy–Vandermonde matrix whose columns with reduced index `c j < l` are
Cauchy columns `(x i + y₀ ⟨c j, _⟩)⁻¹` and remaining columns are monomials `x i ^ (c j - l)`. -/
def cauchyVandermonde {l : ℕ} {K : Type*} [Field K] (x : Fin n → K) (y₀ : Fin l → K)
    (c : Fin m → Fin m₁) : Matrix (Fin n) (Fin m) K :=
  of fun i j ↦ if hc : (c j : ℕ) < l then (x i + y₀ ⟨c j, hc⟩)⁻¹ else x i ^ ((c j : ℕ) - l)

/-- Entrywise formula for `cauchyVandermonde x y₀ c`. -/
@[simp, grind =]
theorem cauchyVandermonde_apply {l : ℕ} {K : Type*} [Field K] (x : Fin n → K)
    (y₀ : Fin l → K) (c : Fin m → Fin m₁) (i : Fin n) (j : Fin m) :
    cauchyVandermonde x y₀ c i j =
      if hc : (c j : ℕ) < l then (x i + y₀ ⟨c j, hc⟩)⁻¹ else x i ^ ((c j : ℕ) - l) := rfl

/-- Over a strictly ordered field, `cauchyVandermonde x y₀ c` has nonnegative entries when
`0 ≤ x i` and `0 < x i + y₀ r` for all `i` and `r`. -/
theorem cauchyVandermonde_apply_nonneg {l : ℕ} {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {x : Fin n → K} {y₀ : Fin l → K} (hx : ∀ i, 0 ≤ x i)
    (hxy : ∀ i c, 0 < x i + y₀ c) (c : Fin m → Fin m₁) (i : Fin n) (j : Fin m) :
    0 ≤ cauchyVandermonde x y₀ c i j := by
  rw [cauchyVandermonde_apply]; split_ifs with hc
  exacts [inv_nonneg.mpr (hxy i ⟨c j, hc⟩).le, pow_nonneg (hx i) _]

/-- Rectangular `n × m` Bernstein–Vandermonde matrix of degree `m₁ - 1` with row nodes
`x : Fin n → R` and column basis-index map `c : Fin m → Fin m₁`. -/
def bernsteinVandermonde {R : Type*} [CommRing R] (x : Fin n → R) (c : Fin m → Fin m₁) :
    Matrix (Fin n) (Fin m) R :=
  of fun i j ↦
    ((m₁ - 1).choose (c j : ℕ) : R) * (1 - x i) ^ (m₁ - 1 - (c j : ℕ)) * x i ^ (c j : ℕ)

/-- Entrywise formula for `bernsteinVandermonde x c`. -/
@[simp, grind =]
theorem bernsteinVandermonde_apply {R : Type*} [CommRing R] (x : Fin n → R)
    (c : Fin m → Fin m₁) (i : Fin n) (j : Fin m) :
    bernsteinVandermonde x c i j = ((m₁ - 1).choose (c j : ℕ) : R) *
      (1 - x i) ^ (m₁ - 1 - (c j : ℕ)) * x i ^ (c j : ℕ) := rfl

/-- Over an ordered commutative ring, `bernsteinVandermonde x c` has nonnegative entries whenever
`0 ≤ x i ≤ 1` for all `i`. -/
theorem bernsteinVandermonde_apply_nonneg {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {x : Fin n → R} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (c : Fin m → Fin m₁)
    (i : Fin n) (j : Fin m) : 0 ≤ bernsteinVandermonde x c i j :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr (hx i).2) _))
    (pow_nonneg (hx i).1 _)

section Factorizations
variable (hr0 : rowStart 0 = 0) (hrlast : rowStart (Fin.last n₁) = n) (hrmono : StrictMono rowStart)

private theorem repeatedNode_entryFn (hc0 : colStart 0 = 0) (hclast : colStart (Fin.last m₁) = m)
    (hcmono : StrictMono colStart) {α R : Type*} [Semiring R] (φ : α → Fin m₁ → R) (x : Fin n → α)
    (hx : ∀ i, x i = x (runRep rowStart hr0 hrlast hrmono i)) :
    (of fun i j ↦ φ (x i) (runIndex colStart hc0 hclast hcmono j)) =
      rowRepeatFactor n n₁ rowStart R *
        (of fun r c ↦ φ (x (runStartEmb rowStart hrlast hrmono r)) c) *
        (rowRepeatFactor m m₁ colStart R)ᵀ := by
  have hsub : (of fun i j ↦ φ (x i) (runIndex colStart hc0 hclast hcmono j)).submatrix
      (runStartEmb rowStart hrlast hrmono) (runStartEmb colStart hclast hcmono) =
      of fun r c ↦ φ (x (runStartEmb rowStart hrlast hrmono r)) c := by ext; simp
  rw [← hsub]; exact repeatedNode_factorization hr0 hrlast hrmono hc0 hclast hcmono _ fun i _ ↦ by
    simp only [of_apply, runRep, runIndex_runStartEmb, ← hx i]

/-- Distinct-node bidiagonal expansion factorization of a rectangular Cauchy matrix
`rectCauchyMatrix x y` with consecutive repeated row and column nodes. -/
theorem repeatedNode_rectCauchyMatrix (hc0 : colStart 0 = 0) (hclast : colStart (Fin.last m₁) = m)
    (hcmono : StrictMono colStart) {K : Type*} [Field K] (x : Fin n → K) (y : Fin m → K)
    (hx : ∀ i, x i = x (runRep rowStart hr0 hrlast hrmono i))
    (hy : ∀ j, y j = y (runRep colStart hc0 hclast hcmono j)) :
    rectCauchyMatrix x y = rowRepeatFactor n n₁ rowStart K *
      rectCauchyMatrix (x ∘ runStartEmb rowStart hrlast hrmono)
        (y ∘ runStartEmb colStart hclast hcmono) * (rowRepeatFactor m m₁ colStart K)ᵀ :=
  repeatedNode_factorization hr0 hrlast hrmono hc0 hclast hcmono _ fun i j ↦ by
    rw [rectCauchyMatrix_apply, rectCauchyMatrix_apply, ← hx i, ← hy j]

/-- Factorization of a rectangular repeated-node Cauchy matrix `rectCauchyMatrix x y` with equal
row and column run counts `n₁` through the canonical square `Matrix.cauchyMatrix`. -/
theorem repeatedNode_cauchyMatrix {cs : Fin (n₁ + 1) → ℕ} (hc0 : cs 0 = 0)
    (hclast : cs (Fin.last n₁) = m) (hcmono : StrictMono cs) {K : Type*} [Field K]
    (x : Fin n → K) (y : Fin m → K) (hx : ∀ i, x i = x (runRep rowStart hr0 hrlast hrmono i))
    (hy : ∀ j, y j = y (runRep cs hc0 hclast hcmono j)) :
    rectCauchyMatrix x y = rowRepeatFactor n n₁ rowStart K *
      Matrix.cauchyMatrix (x ∘ runStartEmb rowStart hrlast hrmono)
        (y ∘ runStartEmb cs hclast hcmono) * (rowRepeatFactor m n₁ cs K)ᵀ :=
  repeatedNode_rectCauchyMatrix hr0 hrlast hrmono hc0 hclast hcmono x y hx hy

/-- Distinct-node bidiagonal expansion factorization of `repeatedVandermonde` with consecutive
repeated row nodes and run-indexed column degrees. -/
theorem repeatedNode_repeatedVandermonde (hc0 : colStart 0 = 0)
    (hclast : colStart (Fin.last m₁) = m) (hcmono : StrictMono colStart) {R : Type*}
    [CommSemiring R] (x : Fin n → R) (hx : ∀ i, x i = x (runRep rowStart hr0 hrlast hrmono i)) :
    repeatedVandermonde x (runIndex colStart hc0 hclast hcmono) = rowRepeatFactor n n₁ rowStart R *
      repeatedVandermonde (x ∘ runStartEmb rowStart hrlast hrmono) id *
      (rowRepeatFactor m m₁ colStart R)ᵀ :=
  repeatedNode_entryFn hr0 hrlast hrmono hc0 hclast hcmono (fun a c ↦ a ^ (c : ℕ)) x hx

/-- Factorization of `repeatedVandermonde` with equal row and column run counts `n₁` through the
canonical square `Matrix.vandermonde` matrix. -/
theorem repeatedNode_vandermonde {cs : Fin (n₁ + 1) → ℕ} (hc0 : cs 0 = 0)
    (hclast : cs (Fin.last n₁) = m) (hcmono : StrictMono cs) {R : Type*} [CommRing R]
    (x : Fin n → R) (hx : ∀ i, x i = x (runRep rowStart hr0 hrlast hrmono i)) :
    repeatedVandermonde x (runIndex cs hc0 hclast hcmono) = rowRepeatFactor n n₁ rowStart R *
      Matrix.vandermonde (x ∘ runStartEmb rowStart hrlast hrmono) *
      (rowRepeatFactor m n₁ cs R)ᵀ := by
  rw [repeatedNode_repeatedVandermonde hr0 hrlast hrmono hc0 hclast hcmono x hx,
    repeatedVandermonde_id_self]

/-- Distinct-node bidiagonal expansion factorization of `cauchyVandermonde` with consecutive
repeated row nodes and run-indexed columns. -/
theorem repeatedNode_cauchyVandermonde (hc0 : colStart 0 = 0) (hclast : colStart (Fin.last m₁) = m)
    (hcmono : StrictMono colStart) {l : ℕ} {K : Type*} [Field K] (x : Fin n → K) (y₀ : Fin l → K)
    (hx : ∀ i, x i = x (runRep rowStart hr0 hrlast hrmono i)) :
    cauchyVandermonde x y₀ (runIndex colStart hc0 hclast hcmono) = rowRepeatFactor n n₁ rowStart K *
      cauchyVandermonde (x ∘ runStartEmb rowStart hrlast hrmono) y₀ id *
      (rowRepeatFactor m m₁ colStart K)ᵀ :=
  repeatedNode_entryFn hr0 hrlast hrmono hc0 hclast hcmono
    (fun a c ↦ if hc : (c : ℕ) < l then (a + y₀ ⟨c, hc⟩)⁻¹ else a ^ ((c : ℕ) - l)) x hx

/-- Distinct-node bidiagonal expansion factorization of `bernsteinVandermonde` with consecutive
repeated row nodes and run-indexed columns. -/
theorem repeatedNode_bernsteinVandermonde (hc0 : colStart 0 = 0)
    (hclast : colStart (Fin.last m₁) = m) (hcmono : StrictMono colStart) {R : Type*} [CommRing R]
    (x : Fin n → R) (hx : ∀ i, x i = x (runRep rowStart hr0 hrlast hrmono i)) :
    bernsteinVandermonde x (runIndex colStart hc0 hclast hcmono) = rowRepeatFactor n n₁ rowStart R *
      bernsteinVandermonde (x ∘ runStartEmb rowStart hrlast hrmono) id *
      (rowRepeatFactor m m₁ colStart R)ᵀ :=
  repeatedNode_entryFn hr0 hrlast hrmono hc0 hclast hcmono
    (fun a c ↦ ((m₁ - 1).choose (c : ℕ) : R) * (1 - a) ^ (m₁ - 1 - (c : ℕ)) * a ^ (c : ℕ)) x hx
end Factorizations
end ConcreteStructuredMatrices

end Papers.arxiv_2510_10502
