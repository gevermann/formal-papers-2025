module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buji Xu, Xiaoming Sun, "Utilizing Circulant
   Structure to Optimize the Implementations of Linear Layers", arXiv:2511.18226,
   https://arxiv.org/abs/2511.18226. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Papers.arxiv_2511_18226.Elementary

import Mathlib.Tactic.Ring

/-!
# Circulant Matrix Triangularization (Theorem 3 and Improvement 1)

This module formalizes Section 4.1 (Theorem 3, `main.tex:246-342`) and
Section 4.2 (Improvement 1, Equations 20–22, `main.tex:344-400`) of Buji Xu and Xiaoming Sun,
*Utilizing Circulant Structure to Optimize the Implementations of Linear Layers*
(`arXiv:2511.18226`).

## Main definitions

* `IsCirculant`: the shift-invariance condition `M i j = M (i - 1) (j - 1)` (`main.tex:317`),
  proved equivalent to `∃ v, M = Matrix.circulant v`.
* `AddOp n`: an elementary unit addition operation `(dst, src)` (`dst ≠ src`), whose matrix
  `AddOp.toMatrix R` is `1 + Matrix.single dst src 1` (equal to `Matrix.transvection dst src 1`
  over any `CommRing R`, and working equally over noncommutative rings of characteristic `2` such
  as `Matrix (Fin d) (Fin d) (ZMod 2)`).
* `powTwoSplitEquiv k`: the order-preserving equivalence
  `Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1))`.

## Main results

* `circulant_reindex_powTwoSplitEquiv`: every `2^(k+1) × 2^(k+1)` circulant matrix has block form
  `fromBlocks A B B A` (`main.tex:253-257`).
* `circulant_half_add_eq_circulant`: the sum `A + B` of the two half-size blocks is circulant
  (`main.tex:277-337`).
* `circulant_to_upperTriangular_charTwo`: Theorem 3 over an arbitrary ring `R` of characteristic 2
  — any `2^k × 2^k` circulant matrix transforms into an upper-triangular matrix using `k * 2^k`
  elementary row and column addition operations (with every diagonal entry equal to `∑ j, v j`).
* `thm_circ_tri`: literal specialization of Theorem 3 (`\label{thm:circ_tri}`, `main.tex:246-248`)
  to `Polynomial (ZMod 2)` ($\mathbb{F}_2[x]$).
* `block_elim_M'`, `block_elim_M''`, `block_elim_M'''`, `block_elim_M''''`: all four block
  transformations of Section 4.1–4.2 (`main.tex:260-275, 347-380`).
* `perm_equiv_M'_M'''`, `perm_equiv_M''_M''''`: permutation equivalence of the first-layer pairs
  (`main.tex:381, 395`).
* `prod_four_pow_two_pow`, `half_four_pow_two_pow`: counting formulas (Equation 22,
  `main.tex:391-396`), together with the verified correction `improvement1_case_counts` showing
  `2 ^ (2 ^ (3 + 1) - 3) = 8192 ≠ 32768` (`main.tex:396`).
-/

public section

namespace Papers.arxiv_2511_18226

open Matrix Polynomial

/-! ### Elementary addition operations over arbitrary rings -/

section AddOp

/-- An elementary unit addition operation on index type `n`: left multiplication adds row `src` to
row `dst`, and right multiplication adds column `dst` to column `src`. -/
@[ext]
structure AddOp (n : Type*) where
  /-- Row modified by left multiplication (and column added by right multiplication). -/
  dst : n
  /-- Row added by left multiplication (and column modified by right multiplication). -/
  src : n
  /-- The two indices are distinct. -/
  ne : dst ≠ src
  deriving DecidableEq

namespace AddOp

/-- The elementary matrix `1 + single dst src 1` over an arbitrary ring `R`. -/
@[expose]
def toMatrix (R : Type*) [Ring R] {n : Type*} [DecidableEq n] (op : AddOp n) : Matrix n n R :=
  1 + Matrix.single op.dst op.src 1

/-- Over a commutative ring `R`, `AddOp.toMatrix R` coincides with `Matrix.transvection`. -/
theorem toMatrix_eq_transvection {R n : Type*} [CommRing R] [DecidableEq n] (op : AddOp n) :
    op.toMatrix R = Matrix.transvection op.dst op.src 1 :=
  rfl

/-- Lift an `AddOp n` to the left summand of `n ⊕ m`. -/
@[expose, simps dst src]
def inl {n m : Type*} (op : AddOp n) : AddOp (n ⊕ m) where
  dst := Sum.inl op.dst
  src := Sum.inl op.src
  ne := fun h => op.ne (Sum.inl.inj h)

/-- Lift an `AddOp m` to the right summand of `n ⊕ m`. -/
@[expose, simps dst src]
def inr {n m : Type*} (op : AddOp m) : AddOp (n ⊕ m) where
  dst := Sum.inr op.dst
  src := Sum.inr op.src
  ne := fun h => op.ne (Sum.inr.inj h)

/-- Transport an `AddOp n` along an equivalence `e : n ≃ m`. -/
@[expose, simps dst src]
def reindex {n m : Type*} (e : n ≃ m) (op : AddOp n) : AddOp m where
  dst := e op.dst
  src := e op.src
  ne := fun h => op.ne (e.injective h)

/-- Product of `AddOp.toMatrix R` over a list of operations. -/
@[expose]
def prodMatrix (R : Type*) [Ring R] {n : Type*} [DecidableEq n] [Fintype n]
    (L : List (AddOp n)) : Matrix n n R :=
  (L.map (toMatrix R)).prod

@[simp]
theorem prodMatrix_nil (R : Type*) [Ring R] {n : Type*} [DecidableEq n] [Fintype n] :
    prodMatrix R ([] : List (AddOp n)) = 1 :=
  rfl

@[simp]
theorem prodMatrix_cons (R : Type*) [Ring R] {n : Type*} [DecidableEq n] [Fintype n]
    (op : AddOp n) (L : List (AddOp n)) :
    prodMatrix R (op :: L) = op.toMatrix R * prodMatrix R L :=
  rfl

@[simp]
theorem prodMatrix_append (R : Type*) [Ring R] {n : Type*} [DecidableEq n] [Fintype n]
    (L₁ L₂ : List (AddOp n)) :
    prodMatrix R (L₁ ++ L₂) = prodMatrix R L₁ * prodMatrix R L₂ := by
  simp [prodMatrix]

/-- Lifting `op` to the left summand gives `fromBlocks (op.toMatrix R) 0 0 1`. -/
theorem toMatrix_inl (R : Type*) [Ring R] {n m : Type*} [DecidableEq n] [DecidableEq m]
    (op : AddOp n) :
    (op.inl (m := m)).toMatrix R = Matrix.fromBlocks (op.toMatrix R) 0 0 1 := by
  ext a b
  cases a with
  | inl a =>
    cases b with
    | inl b => simp [toMatrix, inl, Matrix.one_apply, Matrix.single]
    | inr b => simp [toMatrix, inl, Matrix.single]
  | inr a =>
    cases b with
    | inl b => simp [toMatrix, inl, Matrix.single]
    | inr b => simp [toMatrix, inl, Matrix.one_apply, Matrix.single]

/-- Lifting `op` to the right summand gives `fromBlocks 1 0 0 (op.toMatrix R)`. -/
theorem toMatrix_inr (R : Type*) [Ring R] {n m : Type*} [DecidableEq n] [DecidableEq m]
    (op : AddOp m) :
    (op.inr (n := n)).toMatrix R = Matrix.fromBlocks 1 0 0 (op.toMatrix R) := by
  ext a b
  cases a with
  | inl a =>
    cases b with
    | inl b => simp [toMatrix, inr, Matrix.one_apply, Matrix.single]
    | inr b => simp [toMatrix, inr, Matrix.single]
  | inr a =>
    cases b with
    | inl b => simp [toMatrix, inr, Matrix.single]
    | inr b => simp [toMatrix, inr, Matrix.one_apply, Matrix.single]

theorem prodMatrix_map_inl (R : Type*) [Ring R] {n m : Type*}
    [DecidableEq n] [DecidableEq m] [Fintype n] [Fintype m] (L : List (AddOp n)) :
    prodMatrix R (L.map (inl (m := m))) = Matrix.fromBlocks (prodMatrix R L) 0 0 1 := by
  induction L with
  | nil => simp [Matrix.fromBlocks_one]
  | cons op L ih =>
    simp [ih, toMatrix_inl, Matrix.fromBlocks_multiply]

theorem prodMatrix_map_inr (R : Type*) [Ring R] {n m : Type*}
    [DecidableEq n] [DecidableEq m] [Fintype n] [Fintype m] (L : List (AddOp m)) :
    prodMatrix R (L.map (inr (n := n))) = Matrix.fromBlocks 1 0 0 (prodMatrix R L) := by
  induction L with
  | nil => simp [Matrix.fromBlocks_one]
  | cons op L ih =>
    simp [ih, toMatrix_inr, Matrix.fromBlocks_multiply]

theorem toMatrix_reindex (R : Type*) [Ring R] {n m : Type*} [DecidableEq n] [DecidableEq m]
    (e : n ≃ m) (op : AddOp n) :
    (op.reindex e).toMatrix R = Matrix.reindex e e (op.toMatrix R) := by
  ext a b
  simp only [toMatrix, reindex, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.single, Matrix.of_apply]
  have h1 : (a = b) ↔ (e.symm a = e.symm b) := e.symm.injective.eq_iff.symm
  have h2 : (e op.dst = a) ↔ (op.dst = e.symm a) := by
    rw [Equiv.eq_symm_apply, eq_comm]
  have h3 : (e op.src = b) ↔ (op.src = e.symm b) := by
    rw [Equiv.eq_symm_apply, eq_comm]
  simp only [h1, h2, h3]

theorem prodMatrix_map_reindex (R : Type*) [Ring R] {n m : Type*}
    [DecidableEq n] [DecidableEq m] [Fintype n] [Fintype m]
    (e : n ≃ m) (L : List (AddOp n)) :
    prodMatrix R (L.map (reindex e)) = Matrix.reindex e e (prodMatrix R L) := by
  induction L with
  | nil =>
    ext a b
    simp only [List.map_nil, prodMatrix_nil, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  | cons op L ih =>
    simp only [List.map_cons, prodMatrix_cons, toMatrix_reindex, ih, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv]

/-- Block operation list adding each left-block row `inl i` to `inr i` (`r₂ ← r₂ + r₁`),
or (under right multiplication) adding each right-block column `inr i` to `inl i`
(`c₁ ← c₁ + c₂`). -/
def blockLowerOps (m : ℕ) : List (AddOp (Fin m ⊕ Fin m)) :=
  (List.finRange m).map fun i => ⟨Sum.inr i, Sum.inl i, by simp⟩

/-- Block operation list adding each right-block row `inr i` to `inl i` (`r₁ ← r₁ + r₂`),
or (under right multiplication) adding each left-block column `inl i` to `inr i`
(`c₂ ← c₂ + c₁`). -/
def blockUpperOps (m : ℕ) : List (AddOp (Fin m ⊕ Fin m)) :=
  (List.finRange m).map fun i => ⟨Sum.inl i, Sum.inr i, by simp⟩

@[simp]
theorem length_blockLowerOps (m : ℕ) : (blockLowerOps m).length = m := by
  simp [blockLowerOps]

@[simp]
theorem length_blockUpperOps (m : ℕ) : (blockUpperOps m).length = m := by
  simp [blockUpperOps]

/-- Product of `blockLowerOps m` equals `fromBlocks 1 0 1 1`. -/
theorem prodMatrix_blockLowerOps (R : Type*) [Ring R] (m : ℕ) :
    prodMatrix R (blockLowerOps m) =
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 1 1 := by
  have hgen : ∀ (l : List (Fin m)), l.Nodup →
      prodMatrix R (l.map fun i => ⟨Sum.inr i, Sum.inl i, by simp⟩) =
        Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0
          (Matrix.of fun a b => if a = b ∧ a ∈ l then (1 : R) else 0)
          (1 : Matrix (Fin m) (Fin m) R) := by
    intro l
    induction l with
    | nil =>
      intro _
      ext a b
      cases a <;> cases b <;> simp [Matrix.one_apply]
    | cons i l ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, prodMatrix_cons, ih hnd.2]
      ext a b
      rw [Matrix.mul_apply]
      simp only [toMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply,
        add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      cases a with
      | inl a =>
        cases b with
        | inl b => simp [Matrix.one_apply]
        | inr b => simp
      | inr a =>
        cases b with
        | inl b =>
          by_cases hai : a = i
          · subst hai
            have hnot : a ∉ l := hnd.1
            simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
              List.mem_cons, true_or, and_true, hnot, and_false]
            have hsum : ∑ x : Fin m ⊕ Fin m,
                (if Sum.inl a = x then (1 : R) else 0) *
                  Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0
                    (Matrix.of fun r c => if r = c ∧ r ∈ l then (1 : R) else 0)
                    (1 : Matrix (Fin m) (Fin m) R) x (Sum.inl b) =
                (if a = b then 1 else 0) := by
              simp [Matrix.one_apply]
            simpa [eq_comm] using hsum
          · simp [hai, Ne.symm hai]
        | inr b =>
          by_cases hai : a = i
          · subst hai
            simp [Matrix.one_apply]
          · simp [Ne.symm hai, Matrix.one_apply]
  rw [blockLowerOps, hgen (List.finRange m) (List.nodup_finRange m)]
  ext a b
  cases a <;> cases b <;> simp [Matrix.one_apply]

/-- Product of `blockUpperOps m` equals `fromBlocks 1 1 0 1`. -/
theorem prodMatrix_blockUpperOps (R : Type*) [Ring R] (m : ℕ) :
    prodMatrix R (blockUpperOps m) =
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 1 0 1 := by
  have hgen : ∀ (l : List (Fin m)), l.Nodup →
      prodMatrix R (l.map fun i => ⟨Sum.inl i, Sum.inr i, by simp⟩) =
        Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R)
          (Matrix.of fun a b => if a = b ∧ a ∈ l then (1 : R) else 0) 0
          (1 : Matrix (Fin m) (Fin m) R) := by
    intro l
    induction l with
    | nil =>
      intro _
      ext a b
      cases a <;> cases b <;> simp [Matrix.one_apply]
    | cons i l ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, prodMatrix_cons, ih hnd.2]
      ext a b
      rw [Matrix.mul_apply]
      simp only [toMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply,
        add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          by_cases hai : a = i
          · subst hai
            simp [Matrix.one_apply]
          · simp [Ne.symm hai, Matrix.one_apply]
        | inr b =>
          by_cases hai : a = i
          · subst hai
            have hnot : a ∉ l := hnd.1
            simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
              List.mem_cons, true_or, and_true, hnot, and_false]
            have hsum : ∑ x : Fin m ⊕ Fin m,
                (if Sum.inr a = x then (1 : R) else 0) *
                  Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R)
                    (Matrix.of fun r c => if r = c ∧ r ∈ l then (1 : R) else 0) 0
                    (1 : Matrix (Fin m) (Fin m) R) x (Sum.inr b) =
                (if a = b then 1 else 0) := by
              simp [Matrix.one_apply]
            simpa [eq_comm] using hsum
          · simp [hai, Ne.symm hai]
      | inr a =>
        cases b with
        | inl b => simp
        | inr b => simp [Matrix.one_apply]
  rw [blockUpperOps, hgen (List.finRange m) (List.nodup_finRange m)]
  ext a b
  cases a <;> cases b <;> simp [Matrix.one_apply]

end AddOp

end AddOp

/-! ### Circulant matrices and half-size block decomposition (`main.tex:251-338`) -/

section CirculantBlocks

/-- Shift-invariance definition of a circulant matrix (`main.tex:317`):
`∀ i j, M i j = M (i - 1) (j - 1)`. -/
def IsCirculant {R : Type*} {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, M i j = M (i - 1) (j - 1)

/-- Shift-invariance is equivalent to being `Matrix.circulant v` for some vector `v`. -/
theorem isCirculant_iff_exists_circulant {R : Type*} {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) R) :
    IsCirculant M ↔ ∃ v : Fin n → R, M = Matrix.circulant v := by
  constructor
  · intro hM
    refine ⟨fun r => M r 0, ?_⟩
    have hshift : ∀ (d : ℕ) (i j : Fin n),
        M i j = M (i - Fin.ofNat n d) (j - Fin.ofNat n d) := by
      intro d
      induction d with
      | zero =>
        intro i j
        simp
      | succ d ih =>
        intro i j
        rw [ih, hM]
        have hsucc : Fin.ofNat n (d + 1) = Fin.ofNat n d + 1 := by
          apply Fin.ext
          simp [Fin.val_add, Nat.add_mod]
        rw [hsucc, sub_add_eq_sub_sub, sub_add_eq_sub_sub]
    ext i j
    rw [Matrix.circulant_apply, hshift j.val i j]
    have hj : Fin.ofNat n j.val = j := by
      apply Fin.ext
      simp
    rw [hj, sub_self]
  · rintro ⟨v, rfl⟩ i j
    simp [Matrix.circulant_apply]

/-- Order-preserving equivalence splitting `Fin (2 ^ (k + 1))` into two halves of size `2 ^ k`. -/
@[expose]
def powTwoSplitEquiv (k : ℕ) : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
  finSumFinEquiv.trans (finCongr (by ring))

@[simp]
theorem powTwoSplitEquiv_inl_val (k : ℕ) (i : Fin (2 ^ k)) :
    (powTwoSplitEquiv k (Sum.inl i)).val = i.val :=
  rfl

@[simp]
theorem powTwoSplitEquiv_inr_val (k : ℕ) (i : Fin (2 ^ k)) :
    (powTwoSplitEquiv k (Sum.inr i)).val = 2 ^ k + i.val :=
  rfl

/-- Explicit `ℕ` value of modular subtraction on `Fin N` when `y ≤ x`. -/
private theorem fin_val_sub_of_le {N : ℕ} {x y : Fin N} (h : y.val ≤ x.val) :
    (x - y).val = x.val - y.val := by
  rw [Fin.val_sub]
  have heq : N - y.val + x.val = N + (x.val - y.val) := by omega
  rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- Explicit `ℕ` value of modular subtraction on `Fin N` when `x < y`. -/
private theorem fin_val_sub_of_lt {N : ℕ} {x y : Fin N} (h : x.val < y.val) :
    (x - y).val = N + x.val - y.val := by
  rw [Fin.val_sub]
  have hlt : N - y.val + x.val < N := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

/-- `powTwoSplitEquiv` transports block upper-triangular matrices with upper-triangular diagonal
blocks to upper-triangular matrices on `Fin (2 ^ (k + 1))`. -/
theorem isUpperTriangular_reindex_powTwoSplitEquiv {R : Type*} [Zero R] {k : ℕ}
    {U₁ B U₂ : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R}
    (hU₁ : U₁.IsUpperTriangular) (hU₂ : U₂.IsUpperTriangular) :
    (Matrix.reindex (powTwoSplitEquiv k) (powTwoSplitEquiv k)
      (Matrix.fromBlocks U₁ B 0 U₂)).IsUpperTriangular := by
  intro a b hba
  have hlt : (powTwoSplitEquiv k ((powTwoSplitEquiv k).symm b)).val <
      (powTwoSplitEquiv k ((powTwoSplitEquiv k).symm a)).val := by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hba
  change Matrix.fromBlocks U₁ B 0 U₂ ((powTwoSplitEquiv k).symm a) ((powTwoSplitEquiv k).symm b) = 0
  cases hx : (powTwoSplitEquiv k).symm a with
  | inl i =>
    cases hy : (powTwoSplitEquiv k).symm b with
    | inl j =>
      rw [hx, hy, powTwoSplitEquiv_inl_val, powTwoSplitEquiv_inl_val] at hlt
      exact hU₁ hlt
    | inr j =>
      rw [hx, hy, powTwoSplitEquiv_inr_val, powTwoSplitEquiv_inl_val] at hlt
      have hi := i.isLt
      omega
  | inr i =>
    cases hy : (powTwoSplitEquiv k).symm b with
    | inl j =>
      rfl
    | inr j =>
      rw [hx, hy, powTwoSplitEquiv_inr_val, powTwoSplitEquiv_inr_val] at hlt
      have hji : j < i := by
        change j.val < i.val
        omega
      exact hU₂ hji

/-- Half-size circulant blocks `A` and `B` of a `2 ^ (k + 1) × 2 ^ (k + 1)` circulant matrix
(`main.tex:253-258`). -/
theorem circulant_reindex_powTwoSplitEquiv {R : Type*} {k : ℕ}
    (v : Fin (2 ^ (k + 1)) → R) :
    ∃ (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R),
      Matrix.reindex (powTwoSplitEquiv k).symm (powTwoSplitEquiv k).symm (Matrix.circulant v) =
        Matrix.fromBlocks A B B A ∧
      (∀ i j, A i j = v (powTwoSplitEquiv k (Sum.inl i) - powTwoSplitEquiv k (Sum.inl j))) ∧
      (∀ i j, B i j = v (powTwoSplitEquiv k (Sum.inl i) - powTwoSplitEquiv k (Sum.inr j))) := by
  let A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R :=
    Matrix.of fun i j => v (powTwoSplitEquiv k (Sum.inl i) - powTwoSplitEquiv k (Sum.inl j))
  let B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R :=
    Matrix.of fun i j => v (powTwoSplitEquiv k (Sum.inl i) - powTwoSplitEquiv k (Sum.inr j))
  refine ⟨A, B, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  ext x y
  have hmod : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  cases x with
  | inl i =>
    cases y with
    | inl j => simp [A, Matrix.circulant_apply]
    | inr j => simp [B, Matrix.circulant_apply]
  | inr i =>
    cases y with
    | inl j =>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.circulant_apply, Matrix.fromBlocks_apply₂₁, B, Matrix.of_apply]
      congr 1
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      rw [fin_val_sub_of_le (by simp; omega), fin_val_sub_of_lt (by simp; omega),
        powTwoSplitEquiv_inr_val, powTwoSplitEquiv_inl_val,
        powTwoSplitEquiv_inl_val, powTwoSplitEquiv_inr_val]
      omega
    | inr j =>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.circulant_apply, Matrix.fromBlocks_apply₂₂, A, Matrix.of_apply]
      congr 1
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      by_cases hji : j.val ≤ i.val
      · rw [fin_val_sub_of_le (by simp; omega), fin_val_sub_of_le (by simp; omega),
          powTwoSplitEquiv_inr_val, powTwoSplitEquiv_inr_val,
          powTwoSplitEquiv_inl_val, powTwoSplitEquiv_inl_val]
        omega
      · rw [fin_val_sub_of_lt (by simp; omega), fin_val_sub_of_lt (by simp; omega),
          powTwoSplitEquiv_inr_val, powTwoSplitEquiv_inr_val,
          powTwoSplitEquiv_inl_val, powTwoSplitEquiv_inl_val]
        omega

/-- **Key Claim (`main.tex:277-337`)**: The sum `A + B` of the two half-size blocks of a
`2 ^ (k + 1) × 2 ^ (k + 1)` circulant matrix `Matrix.circulant v` is itself a `2 ^ k × 2 ^ k`
circulant matrix with first column `w r = v(r) + v(r + 2 ^ k)`. -/
theorem circulant_half_add_eq_circulant {R : Type*} [AddCommMonoid R] {k : ℕ}
    (v : Fin (2 ^ (k + 1)) → R)
    {A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R}
    (hA : ∀ i j, A i j = v (powTwoSplitEquiv k (Sum.inl i) - powTwoSplitEquiv k (Sum.inl j)))
    (hB : ∀ i j, B i j = v (powTwoSplitEquiv k (Sum.inl i) - powTwoSplitEquiv k (Sum.inr j))) :
    A + B = Matrix.circulant
      (fun r : Fin (2 ^ k) =>
        v (powTwoSplitEquiv k (Sum.inl r)) + v (powTwoSplitEquiv k (Sum.inr r))) := by
  ext i j
  rw [Matrix.add_apply, hA i j, hB i j, Matrix.circulant_apply]
  have hmod : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  have hi := i.isLt
  have hj := j.isLt
  by_cases hij : j.val ≤ i.val
  · have h1 : powTwoSplitEquiv k (Sum.inl i) - powTwoSplitEquiv k (Sum.inl j) =
        powTwoSplitEquiv k (Sum.inl (i - j)) := by
      apply Fin.ext
      rw [fin_val_sub_of_le (by simp; omega), powTwoSplitEquiv_inl_val, powTwoSplitEquiv_inl_val,
        powTwoSplitEquiv_inl_val, fin_val_sub_of_le hij]
    have h2 : powTwoSplitEquiv k (Sum.inl i) - powTwoSplitEquiv k (Sum.inr j) =
        powTwoSplitEquiv k (Sum.inr (i - j)) := by
      apply Fin.ext
      rw [fin_val_sub_of_lt (by simp; omega), powTwoSplitEquiv_inl_val, powTwoSplitEquiv_inr_val,
        powTwoSplitEquiv_inr_val, fin_val_sub_of_le hij]
      omega
    rw [h1, h2]
  · have hij' : i.val < j.val := Nat.lt_of_not_ge hij
    have h1 : powTwoSplitEquiv k (Sum.inl i) - powTwoSplitEquiv k (Sum.inl j) =
        powTwoSplitEquiv k (Sum.inr (i - j)) := by
      apply Fin.ext
      rw [fin_val_sub_of_lt (by simp; omega), powTwoSplitEquiv_inl_val, powTwoSplitEquiv_inl_val,
        powTwoSplitEquiv_inr_val, fin_val_sub_of_lt hij']
      omega
    have h2 : powTwoSplitEquiv k (Sum.inl i) - powTwoSplitEquiv k (Sum.inr j) =
        powTwoSplitEquiv k (Sum.inl (i - j)) := by
      apply Fin.ext
      rw [fin_val_sub_of_lt (by simp; omega), powTwoSplitEquiv_inl_val, powTwoSplitEquiv_inr_val,
        powTwoSplitEquiv_inl_val, fin_val_sub_of_lt hij']
      omega
    rw [h1, h2, add_comm]

/-! ### Four block transformations (Sections 4.1–4.2, Equations 14, 20, 21) -/

/-- **Equation (14) (`main.tex:260-275`)**: Over any ring `R` of characteristic 2, applying
`r₂ ← r₂ + r₁` and `c₁ ← c₁ + c₂` to `fromBlocks A B B A` yields
`fromBlocks (A + B) B 0 (A + B)`. -/
theorem block_elim_M' {R : Type*} [Ring R] [CharP R 2] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) R) :
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 1 1 *
      Matrix.fromBlocks A B B A *
      Matrix.fromBlocks 1 0 1 1 =
      Matrix.fromBlocks (A + B) B 0 (A + B) := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  · simp
  · simp
  · ext i j
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.zero_apply]
    rw [add_comm (B i j) (A i j)]
    exact CharTwo.add_self_eq_zero _
  · simp [add_comm]

/-- **Equation (20) (`main.tex:347-362`)**: Applying `r₁ ← r₁ + r₂` and `c₁ ← c₁ + c₂` to
`fromBlocks A B B A` yields `M'' = fromBlocks 0 (A + B) (A + B) A`. -/
theorem block_elim_M'' {R : Type*} [Ring R] [CharP R 2] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) R) :
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 1 0 1 *
      Matrix.fromBlocks A B B A *
      Matrix.fromBlocks 1 0 1 1 =
      Matrix.fromBlocks 0 (A + B) (A + B) A := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  · ext i j
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.zero_apply]
    rw [add_comm (B i j) (A i j)]
    exact CharTwo.add_self_eq_zero _
  · simp [add_comm]
  · simp [add_comm]
  · simp

/-- **Equation (21) (`main.tex:365-380`)**: Applying `r₁ ← r₁ + r₂` and `c₂ ← c₂ + c₁` to
`fromBlocks A B B A` yields `M''' = fromBlocks (A + B) 0 B (A + B)`. -/
theorem block_elim_M''' {R : Type*} [Ring R] [CharP R 2] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) R) :
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 1 0 1 *
      Matrix.fromBlocks A B B A *
      Matrix.fromBlocks 1 1 0 1 =
      Matrix.fromBlocks (A + B) 0 B (A + B) := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  · simp
  · ext i j
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.zero_apply]
    rw [add_comm (B i j) (A i j)]
    exact CharTwo.add_self_eq_zero _
  · simp
  · simp [add_comm]

/-- Fourth block transformation (`main.tex:385-386`): Applying `r₂ ← r₂ + r₁` and `c₂ ← c₂ + c₁`
to `fromBlocks A B B A` yields `fromBlocks A (A + B) (A + B) 0`. -/
theorem block_elim_M'''' {R : Type*} [Ring R] [CharP R 2] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) R) :
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 1 1 *
      Matrix.fromBlocks A B B A *
      Matrix.fromBlocks 1 1 0 1 =
      Matrix.fromBlocks A (A + B) (A + B) 0 := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  · simp
  · simp
  · simp
  · ext i j
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.zero_apply]
    rw [add_comm (B i j) (A i j)]
    exact CharTwo.add_self_eq_zero _

/-- **Permutation equivalence (`main.tex:381, 395`)**: Conjugating `M'` by the block-swap
permutation matrix `S = fromBlocks 0 1 1 0` yields `M'''`. -/
theorem perm_equiv_M'_M''' {R : Type*} [Ring R] {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) :
    Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) R) 1 1 0 *
      Matrix.fromBlocks (A + B) B 0 (A + B) *
      Matrix.fromBlocks 0 1 1 0 =
      Matrix.fromBlocks (A + B) 0 B (A + B) := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- **Permutation equivalence (`main.tex:395`)**: Conjugating `M''` by `S = fromBlocks 0 1 1 0`
yields the fourth transformation `fromBlocks A (A + B) (A + B) 0`. -/
theorem perm_equiv_M''_M'''' {R : Type*} [Ring R] {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) :
    Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) R) 1 1 0 *
      Matrix.fromBlocks 0 (A + B) (A + B) A *
      Matrix.fromBlocks 0 1 1 0 =
      Matrix.fromBlocks A (A + B) (A + B) 0 := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- **Theorem 3 (general characteristic-2 ring form, `main.tex:246-342`)**: Every `2^k × 2^k`
circulant matrix `M` over any ring `R` of characteristic 2 can be transformed into an
upper-triangular matrix using `k * 2^k` elementary addition operations (`k * 2^(k-1)` row operations
and `k * 2^(k-1)` column operations for `k ≥ 1`, and `0` operations for `k = 0`). Moreover, every
diagonal entry of the resulting upper-triangular matrix equals `∑ j, v j`. -/
theorem circulant_to_upperTriangular_charTwo {R : Type*} [Ring R] [CharP R 2] (k : ℕ)
    (v : Fin (2 ^ k) → R) :
    ∃ (L_r L_c : List (AddOp (Fin (2 ^ k)))),
      L_r.length + L_c.length = k * 2 ^ k ∧
      L_r.length = L_c.length ∧
      let U := AddOp.prodMatrix R L_r * Matrix.circulant v * AddOp.prodMatrix R L_c
      U.IsUpperTriangular ∧ ∀ i : Fin (2 ^ k), U i i = ∑ j : Fin (2 ^ k), v j := by
  induction k with
  | zero =>
    refine ⟨[], [], by simp, rfl, ?_, ?_⟩
    · intro i j hji
      omega
    · intro i
      fin_cases i
      simp [Matrix.circulant_apply]
  | succ k ih =>
    rcases circulant_reindex_powTwoSplitEquiv v with ⟨A, B, hMB, hA, hB⟩
    let w : Fin (2 ^ k) → R := fun r =>
      v (powTwoSplitEquiv k (Sum.inl r)) + v (powTwoSplitEquiv k (Sum.inr r))
    have hAB : A + B = Matrix.circulant w := circulant_half_add_eq_circulant v hA hB
    rcases ih w with ⟨L_r, L_c, hlen, hbal, hU_tri, hU_diag⟩
    let e := powTwoSplitEquiv k
    let L_r' : List (AddOp (Fin (2 ^ (k + 1)))) :=
      ((L_r.map AddOp.inl ++ L_r.map AddOp.inr) ++ AddOp.blockLowerOps (2 ^ k)).map
        (AddOp.reindex e)
    let L_c' : List (AddOp (Fin (2 ^ (k + 1)))) :=
      (AddOp.blockLowerOps (2 ^ k) ++ (L_c.map AddOp.inl ++ L_c.map AddOp.inr)).map
        (AddOp.reindex e)
    have hM : Matrix.circulant v = Matrix.reindex e e (Matrix.fromBlocks A B B A) := by
      rw [← hMB]
      ext a b
      simp [Matrix.reindex_apply, e]
    have hPr : AddOp.prodMatrix R L_r' =
        Matrix.reindex e e
          (Matrix.fromBlocks (AddOp.prodMatrix R L_r) 0 0 (AddOp.prodMatrix R L_r) *
            Matrix.fromBlocks 1 0 1 1) := by
      simp only [L_r', AddOp.prodMatrix_map_reindex, AddOp.prodMatrix_append,
        AddOp.prodMatrix_map_inl, AddOp.prodMatrix_map_inr, AddOp.prodMatrix_blockLowerOps,
        Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add]
    have hPc : AddOp.prodMatrix R L_c' =
        Matrix.reindex e e
          (Matrix.fromBlocks 1 0 1 1 *
            Matrix.fromBlocks (AddOp.prodMatrix R L_c) 0 0 (AddOp.prodMatrix R L_c)) := by
      simp only [L_c', AddOp.prodMatrix_map_reindex, AddOp.prodMatrix_append,
        AddOp.prodMatrix_map_inl, AddOp.prodMatrix_map_inr, AddOp.prodMatrix_blockLowerOps,
        Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add]
    have hprod : AddOp.prodMatrix R L_r' * Matrix.circulant v * AddOp.prodMatrix R L_c' =
        Matrix.reindex e e
          (Matrix.fromBlocks
            (AddOp.prodMatrix R L_r * Matrix.circulant w * AddOp.prodMatrix R L_c)
            (AddOp.prodMatrix R L_r * B * AddOp.prodMatrix R L_c)
            0
            (AddOp.prodMatrix R L_r * Matrix.circulant w * AddOp.prodMatrix R L_c)) := by
      rw [hPr, hM, hPc]
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      congr 1
      calc
        Matrix.fromBlocks (AddOp.prodMatrix R L_r) 0 0 (AddOp.prodMatrix R L_r) *
            Matrix.fromBlocks 1 0 1 1 * Matrix.fromBlocks A B B A *
            (Matrix.fromBlocks 1 0 1 1 *
              Matrix.fromBlocks (AddOp.prodMatrix R L_c) 0 0 (AddOp.prodMatrix R L_c))
          = Matrix.fromBlocks (AddOp.prodMatrix R L_r) 0 0 (AddOp.prodMatrix R L_r) *
            (Matrix.fromBlocks 1 0 1 1 * Matrix.fromBlocks A B B A *
              Matrix.fromBlocks 1 0 1 1) *
            Matrix.fromBlocks (AddOp.prodMatrix R L_c) 0 0 (AddOp.prodMatrix R L_c) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.fromBlocks (AddOp.prodMatrix R L_r) 0 0 (AddOp.prodMatrix R L_r) *
            Matrix.fromBlocks (A + B) B 0 (A + B) *
            Matrix.fromBlocks (AddOp.prodMatrix R L_c) 0 0 (AddOp.prodMatrix R L_c) := by
              rw [block_elim_M']
        _ = Matrix.fromBlocks
              (AddOp.prodMatrix R L_r * (A + B) * AddOp.prodMatrix R L_c)
              (AddOp.prodMatrix R L_r * B * AddOp.prodMatrix R L_c)
              0
              (AddOp.prodMatrix R L_r * (A + B) * AddOp.prodMatrix R L_c) := by
              simp [Matrix.fromBlocks_multiply]
        _ = _ := by rw [hAB]
    refine ⟨L_r', L_c', ?_, ?_, ?_, ?_⟩
    · simp only [L_r', L_c', List.length_map, List.length_append, AddOp.length_blockLowerOps]
      have hmul : (k + 1) * 2 ^ (k + 1) = 2 * (k * 2 ^ k) + 2 * 2 ^ k := by
        rw [pow_succ']
        ring
      omega
    · simp only [L_r', L_c', List.length_map, List.length_append, AddOp.length_blockLowerOps]
      omega
    · rw [hprod]
      exact isUpperTriangular_reindex_powTwoSplitEquiv hU_tri hU_tri
    · intro i
      rw [hprod]
      have hsum_w : ∑ r : Fin (2 ^ k), w r = ∑ j : Fin (2 ^ (k + 1)), v j := by
        rw [← Equiv.sum_comp e]
        simp only [Fintype.sum_sum_type, w, e, Finset.sum_add_distrib]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      cases h : e.symm i with
      | inl r =>
        simpa [hsum_w] using hU_diag r
      | inr r =>
        simpa [hsum_w] using hU_diag r

/-- **Theorem 3 (`\label{thm:circ_tri}`, `main.tex:246-248`)**: Every `2^k × 2^k` circulant matrix
over $\mathbb{F}_2[x]$ (`(ZMod 2)[X]`) can be transformed into an upper-triangular matrix using
`k * 2^k` elementary addition operations (`Matrix.transvection i j 1`). -/
theorem thm_circ_tri (k : ℕ) (M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2)[X])
    (hM : IsCirculant M) :
    ∃ (L_r L_c : List (AddOp (Fin (2 ^ k)))),
      L_r.length + L_c.length = k * 2 ^ k ∧
      ((L_r.map fun op => Matrix.transvection op.dst op.src (1 : (ZMod 2)[X])).prod * M *
        (L_c.map fun op => Matrix.transvection op.dst op.src (1 : (ZMod 2)[X])).prod
        ).IsUpperTriangular := by
  rcases (isCirculant_iff_exists_circulant M).mp hM with ⟨v, rfl⟩
  rcases circulant_to_upperTriangular_charTwo (R := (ZMod 2)[X]) k v with
    ⟨L_r, L_c, hlen, _, hU, _⟩
  exact ⟨L_r, L_c, hlen, hU⟩

/-- Corollary of Theorem 3: Over any commutative ring `R` of characteristic 2, the determinant of a
`2^k × 2^k` circulant matrix `Matrix.circulant v` equals `(∑ j, v j) ^ (2 ^ k)`. -/
theorem det_circulant_pow_two_charTwo {R : Type*} [CommRing R] [CharP R 2] (k : ℕ)
    (v : Fin (2 ^ k) → R) :
    (Matrix.circulant v).det = (∑ j : Fin (2 ^ k), v j) ^ (2 ^ k) := by
  rcases circulant_to_upperTriangular_charTwo (R := R) k v with ⟨L_r, L_c, _, _, hU_tri, hU_diag⟩
  have hdet_op : ∀ L : List (AddOp (Fin (2 ^ k))), (AddOp.prodMatrix R L).det = 1 := by
    intro L
    induction L with
    | nil => simp
    | cons op L ih =>
      rw [AddOp.prodMatrix_cons, Matrix.det_mul, AddOp.toMatrix_eq_transvection,
        Matrix.det_transvection_of_ne _ _ op.ne, one_mul, ih]
  have hdet_eq :
      (AddOp.prodMatrix R L_r * Matrix.circulant v * AddOp.prodMatrix R L_c).det =
        (Matrix.circulant v).det := by
    rw [Matrix.det_mul, Matrix.det_mul, hdet_op L_r, hdet_op L_c, one_mul, mul_one]
  rw [← hdet_eq, Matrix.det_of_isUpperTriangular hU_tri]
  simp [hU_diag]

/-! ### Section 4.2: Transformation Counting (Equation 22, `main.tex:389-399`) -/

/-- **Equation (22) (`main.tex:391-393`)**: The total number of transformation choices across
recursion depths `d = 1, ..., k` is `∏_{d=1}^k 4^(2^(d-1)) = 4^(2^k - 1)`. -/
theorem prod_four_pow_two_pow (k : ℕ) :
    ∏ d ∈ Finset.range k, 4 ^ (2 ^ d) = 4 ^ (2 ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, ← pow_add]
    congr 1
    have hge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega

/-- Saving a `1/2` factor in the first layer yields `4^(2^k - 1) / 2 = 2^(2^(k+1) - 3)` for `k ≥ 1`
(`main.tex:395-396`). -/
theorem half_four_pow_two_pow {k : ℕ} (hk : 1 ≤ k) :
    4 ^ (2 ^ k - 1) = 2 * 2 ^ (2 ^ (k + 1) - 3) := by
  have h4 : (4 : ℕ) ^ (2 ^ k - 1) = 2 ^ (2 * (2 ^ k - 1)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4, ← pow_succ']
  congr 1
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  omega

/-- Verified values of `2^(2^(k+1) - 3)` for `k = 1, 2, 3, 4` (`main.tex:396-398`).
Note (`## Formalization Notes`): at `k = 3`, `2^(2^4 - 3) = 2^13 = 8192 ≠ 32768`. -/
theorem improvement1_case_counts :
    2 ^ (2 ^ (1 + 1) - 3) = 2 ∧
    2 ^ (2 ^ (2 + 1) - 3) = 32 ∧
    2 ^ (2 ^ (3 + 1) - 3) = 8192 ∧
    2 ^ (2 ^ (3 + 1) - 3) ≠ 32768 ∧
    2 ^ (2 ^ (4 + 1) - 3) = 536870912 ∧
    500000000 < 2 ^ (2 ^ (4 + 1) - 3) := by
  decide

/-! ### Non-vacuity witness for Theorem 3 over $\mathbb{F}_2[x]$ -/

/-- Non-degenerate 4×4 circulant matrix over `(ZMod 2)[X]` with non-constant polynomial entries
witnessing `thm_circ_tri` (`k = 2`). -/
theorem thm_circ_tri_nonvacuity_witness :
    let v : Fin 4 → (ZMod 2)[X] := ![X, X + 1, 1, 1]
    IsCirculant (Matrix.circulant v) ∧
      Matrix.circulant v ≠ 0 ∧
      (Matrix.circulant v).det = 1 := by
  refine ⟨(isCirculant_iff_exists_circulant _).mpr ⟨_, rfl⟩, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Matrix.circulant_apply] at h00
  · change (Matrix.circulant (![X, X + 1, 1, 1] : Fin (2 ^ 2) → (ZMod 2)[X])).det = 1
    rw [det_circulant_pow_two_charTwo 2]
    have hsum : ∑ j : Fin (2 ^ 2), (![X, X + 1, 1, 1] : Fin (2 ^ 2) → (ZMod 2)[X]) j = 1 := by
      change ∑ j : Fin 4, (![X, X + 1, 1, 1] : Fin 4 → (ZMod 2)[X]) j = 1
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three]
      have hX : (X : (ZMod 2)[X]) + X = 0 := CharTwo.add_self_eq_zero X
      have h1 : (1 : (ZMod 2)[X]) + 1 = 0 := CharTwo.add_self_eq_zero 1
      calc X + (X + 1) + 1 + 1 = (X + X) + (1 + 1) + 1 := by ring
        _ = 0 + 0 + 1 := by rw [hX, h1]
        _ = 1 := by ring
    rw [hsum, one_pow]

end CirculantBlocks

end Papers.arxiv_2511_18226
