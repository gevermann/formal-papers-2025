module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nan An, "Expected First Return Times for
   Random Walks on Bounded Grids", arXiv:2505.00641 (main.tex, 2025-05-02),
   https://arxiv.org/abs/2505.00641. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author or copyright holder is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Probability.RandomWalk.GraphGreenKernel
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# The Waiting Room Construction and Absorbing Block Matrix Series

This module formalizes Section 2 ("The Waiting Room Construction") of Nan An, *"Expected First
Return Times for Random Walks on Bounded Grids"* (`arXiv:2505.00641`, `main.tex`), on finite
transition matrices and finite connected simple graphs:

1. **Waiting-room augmented chain**: given a transition matrix `U : Matrix V V ℝ` and a
   distinguished vertex `o : V`, we define the transient submatrix
   `waitingRoomQ U o : Matrix {x : V // x ≠ o} {x : V // x ≠ o} ℝ`, the waiting-room
   exit matrix `waitingRoomR U o : Matrix {x : V // x ≠ o} (Fin 2) ℝ`, the $2 \times 2$
   absorbing block `waitingRoomT`, the block transition matrix
   `waitingRoomMatrix U o := Matrix.fromBlocks Q R 0 T` on `{x : V // x ≠ o} ⊕ Fin 2`,
   the departure/return vectors `waitingRoomOutRow U o` and `waitingRoomInCol U o`,
   and the explicit index bijection `waitingRoomFlat` onto `Fin (Fintype.card V + 1)`.
2. **Sub-stochastic spectral properties and repaired Perron-Frobenius lemma**: we prove
   row-substochasticity, strict sub-stochasticity on rows reaching `o`, and
   `Matrix.perronRoot Q < 1` (together with `spectralRadius ℂ (Q.map Complex.ofReal) < 1`)
   both for irreducible stochastic matrices and for connected nontrivial finite graphs
   `G.srwMatrix`—without falsely claiming that `Q` is irreducible when `o` is a cut
   vertex—and formalize the repaired version of the paper's sub-stochastic spectral-radius
   lemma assuming `Matrix.IsStrictlyRowSubstochastic`.
3. **Block matrix powers and Neumann series**: we prove the explicit formula for
   `(waitingRoomMatrix U o) ^ k` ($k \ge 1$), show that `(M ^ (k + 1)) (.inl a) (.inr 0)` equals
   `(Q ^ k * R) a 0`, and establish convergence of both $\sum_{k=0}^\infty Q^k = (I - Q)^{-1}$
   and $\sum_{k=0}^\infty (k + 1) Q^k = (I - Q)^{-2}$ whenever $\rho(Q) < 1$.

## Main declarations

* `waitingRoomQ`, `waitingRoomR`, `waitingRoomT`, `waitingRoomMatrix`, `waitingRoomOutRow`,
  `waitingRoomInCol`, `waitingRoomMatrix_mem_rowStochastic`.
* `waitingRoomCompl`, `waitingRoomFlat`, `waitingRoomMatrix_reindex_flat`.
* `waitingRoomQ_isRowSubstochastic`, `perronRoot_waitingRoomQ_lt_one`,
  `waitingRoomQ_properties`, `perronRoot_lt_one_of_isStrictlyRowSubstochastic_of_isIrreducible`,
  `spectralRadius_lt_one_of_isStrictlyRowSubstochastic_of_isIrreducible`.
* `waitingRoomMatrix_pow`, `waitingRoomMatrix_pow_inl_inr_zero`,
  `summable_pow_of_perronRoot_lt_one`, `tsum_pow_of_perronRoot_lt_one`,
  `summable_succ_nsmul_pow_of_perronRoot_lt_one`, `hasSum_succ_nsmul_pow_of_perronRoot_lt_one`,
  `tsum_succ_nsmul_pow_of_perronRoot_lt_one`.

## Source correspondence

* `main.tex`, Section 2, Waiting Room Definition (lines 57–109):
  `waitingRoomQ`, `waitingRoomR`, `waitingRoomT`, `waitingRoomMatrix`, `waitingRoomFlat`,
  `waitingRoomMatrix_reindex_flat`.
* `main.tex`, Section 2, First Proposition (lines 111–128):
  `waitingRoomQ_isRowSubstochastic`, `perronRoot_waitingRoomQ_lt_one`, `waitingRoomQ_properties`,
  `waitingRoomT_mul_self`.
* `main.tex`, Section 2, Lemma on sub-stochastic irreducible matrices (lines 130–167, repaired):
  `perronRoot_lt_one_of_isStrictlyRowSubstochastic_of_isIrreducible`,
  `spectralRadius_lt_one_of_isStrictlyRowSubstochastic_of_isIrreducible`.
* `main.tex`, Section 2, Power Formula Proposition (lines 169–199):
  `waitingRoomMatrix_pow`, `waitingRoomMatrix_pow_inl_inr_zero`.
* `main.tex`, Section 2, Matrix Series Proposition (lines 201–226):
  `summable_pow_of_perronRoot_lt_one`, `tsum_pow_of_perronRoot_lt_one`,
  `summable_succ_nsmul_pow_of_perronRoot_lt_one`, `hasSum_succ_nsmul_pow_of_perronRoot_lt_one`,
  `tsum_succ_nsmul_pow_of_perronRoot_lt_one`,
  `tsum_pow_and_succ_nsmul_pow_of_spectralRadius_lt_one`.

## Formalization Notes

* The proof sketch for the first proposition of Section 2 (`main.tex`, line 127) asserts that `Q`
  is irreducible whenever `G` is connected, which fails at cut vertices; here `perronRoot Q < 1`
  is proved directly from vertex reachability to `o` without assuming `Q` is irreducible.
* The spectral-radius lemma (`main.tex`, lines 130–167) defines sub-stochastic via row sums
  at most `1` without requiring a row sum strictly below `1`; we add
  `Matrix.IsStrictlyRowSubstochastic` in the repaired statement.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2505_00641

/-! ### 1. Waiting Room Block Construction and Piecewise Matrix Entries -/

section WaitingRoomDef

variable {V : Type*}

/-- The transient submatrix `Q` obtained by deleting the origin row and column `o` from `U`. -/
def waitingRoomQ (U : Matrix V V ℝ) (o : V) :
    Matrix {x : V // x ≠ o} {x : V // x ≠ o} ℝ :=
  Matrix.submatrixClass U {x : V | x ≠ o}

/-- Definitional equality for `waitingRoomQ`. -/
theorem waitingRoomQ_def (U : Matrix V V ℝ) (o : V) :
    waitingRoomQ U o = Matrix.submatrixClass U {x : V | x ≠ o} :=
  rfl

/-- Entrywise evaluation of `waitingRoomQ`. -/
@[simp, grind =]
theorem waitingRoomQ_apply (U : Matrix V V ℝ) (o : V) (x y : {x : V // x ≠ o}) :
    waitingRoomQ U o x y = U x.1 y.1 :=
  rfl

/-- The exit block `R` recording transitions from `V \ {o}` into the waiting room state `0` and
`0` into the absorbing state `1`. -/
def waitingRoomR (U : Matrix V V ℝ) (o : V) : Matrix {x : V // x ≠ o} (Fin 2) ℝ :=
  Matrix.of fun x j ↦ if j = 0 then U x.1 o else 0

/-- Definitional equality for `waitingRoomR`. -/
theorem waitingRoomR_def (U : Matrix V V ℝ) (o : V) :
    waitingRoomR U o = Matrix.of fun x j ↦ if j = 0 then U x.1 o else 0 :=
  rfl

/-- First column entries of `waitingRoomR` equal transitions into `o`. -/
@[simp, grind =]
theorem waitingRoomR_apply_zero (U : Matrix V V ℝ) (o : V) (x : {x : V // x ≠ o}) :
    waitingRoomR U o x 0 = U x.1 o :=
  rfl

/-- Second column entries of `waitingRoomR` vanish. -/
@[simp, grind =]
theorem waitingRoomR_apply_one (U : Matrix V V ℝ) (o : V) (x : {x : V // x ≠ o}) :
    waitingRoomR U o x 1 = 0 :=
  rfl

/-- The `2 × 2` absorbing waiting-room block sending waiting state `0` to absorbing state `1` with
probability `1` and keeping state `1` fixed with probability `1`. -/
def waitingRoomT : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 1 then 1 else 0

/-- Definitional equality for `waitingRoomT`. -/
theorem waitingRoomT_def :
    waitingRoomT = Matrix.of fun _ j : Fin 2 ↦ if j = 1 then (1 : ℝ) else 0 :=
  rfl

/-- Entrywise evaluation of `waitingRoomT`. -/
@[simp, grind =]
theorem waitingRoomT_apply (i j : Fin 2) :
    waitingRoomT i j = if j = 1 then (1 : ℝ) else 0 :=
  rfl

/-- Explicit entries of `waitingRoomT`. -/
theorem waitingRoomT_entries :
    waitingRoomT 0 0 = 0 ∧ waitingRoomT 0 1 = 1 ∧
      waitingRoomT 1 0 = 0 ∧ waitingRoomT 1 1 = 1 := by
  simp

/-- `waitingRoomT` is idempotent: `T * T = T`. -/
@[simp]
theorem waitingRoomT_mul_self : waitingRoomT * waitingRoomT = waitingRoomT := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Every positive natural power of `waitingRoomT` equals `waitingRoomT`. -/
@[simp]
theorem waitingRoomT_pow {m : ℕ} (hm : 1 ≤ m) : waitingRoomT ^ m = waitingRoomT := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih (Nat.le_add_left 1 k), waitingRoomT_mul_self]

/-- Every row of `waitingRoomT` is nonnegative and sums to `1`. -/
theorem waitingRoomT_mem_rowStochastic : waitingRoomT ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ by fin_cases j <;> simp, fun i ↦ ?_⟩
  simp

/-- The waiting-room transition matrix `M = [[Q, R], [0, T]]` on `(V \ {o}) ⊕ Fin 2`, where
`Sum.inr 0` is the waiting room state `l` and `Sum.inr 1` is the absorbing state `b`. -/
def waitingRoomMatrix (U : Matrix V V ℝ) (o : V) :
    Matrix ({x : V // x ≠ o} ⊕ Fin 2) ({x : V // x ≠ o} ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (waitingRoomQ U o) (waitingRoomR U o) 0 waitingRoomT

/-- Definitional equality for `waitingRoomMatrix`. -/
theorem waitingRoomMatrix_def (U : Matrix V V ℝ) (o : V) :
    waitingRoomMatrix U o =
      Matrix.fromBlocks (waitingRoomQ U o) (waitingRoomR U o) 0 waitingRoomT :=
  rfl

/-- Transitions inside `V \ {o}` under `waitingRoomMatrix` agree with `U`. -/
@[simp, grind =]
theorem waitingRoomMatrix_inl_inl (U : Matrix V V ℝ) (o : V) (x y : {x : V // x ≠ o}) :
    waitingRoomMatrix U o (Sum.inl x) (Sum.inl y) = U x.1 y.1 :=
  rfl

/-- Transitions from `x ∈ V \ {o}` to the waiting state `l = Sum.inr 0` equal `U x.1 o`. -/
@[simp, grind =]
theorem waitingRoomMatrix_inl_inr_zero (U : Matrix V V ℝ) (o : V) (x : {x : V // x ≠ o}) :
    waitingRoomMatrix U o (Sum.inl x) (Sum.inr 0) = U x.1 o :=
  rfl

/-- Direct transitions from `V \ {o}` to the absorbing state `b = Sum.inr 1` vanish. -/
@[simp, grind =]
theorem waitingRoomMatrix_inl_inr_one (U : Matrix V V ℝ) (o : V) (x : {x : V // x ≠ o}) :
    waitingRoomMatrix U o (Sum.inl x) (Sum.inr 1) = 0 :=
  rfl

/-- No transitions leave `{l, b}` back into `V \ {o}`. -/
@[simp, grind =]
theorem waitingRoomMatrix_inr_inl (U : Matrix V V ℝ) (o : V) (i : Fin 2)
    (y : {x : V // x ≠ o}) : waitingRoomMatrix U o (Sum.inr i) (Sum.inl y) = 0 :=
  rfl

/-- Transitions on `{l, b}` are given by `waitingRoomT`. -/
@[simp, grind =]
theorem waitingRoomMatrix_inr_inr (U : Matrix V V ℝ) (o : V) (i j : Fin 2) :
    waitingRoomMatrix U o (Sum.inr i) (Sum.inr j) = waitingRoomT i j :=
  rfl

/-- Departure row vector `s` from `o` restricted to `V \ {o}`. -/
def waitingRoomOutRow (U : Matrix V V ℝ) (o : V) : {x : V // x ≠ o} → ℝ :=
  fun x ↦ U o x.1

/-- Definitional equality for `waitingRoomOutRow`. -/
theorem waitingRoomOutRow_def (U : Matrix V V ℝ) (o : V) :
    waitingRoomOutRow U o = fun x : {x : V // x ≠ o} ↦ U o x.1 :=
  rfl

/-- Entrywise evaluation of `waitingRoomOutRow`. -/
@[simp, grind =]
theorem waitingRoomOutRow_apply (U : Matrix V V ℝ) (o : V) (x : {x : V // x ≠ o}) :
    waitingRoomOutRow U o x = U o x.1 :=
  rfl

/-- Return column vector `s'` into `o` restricted to `V \ {o}`. -/
def waitingRoomInCol (U : Matrix V V ℝ) (o : V) : {x : V // x ≠ o} → ℝ :=
  fun x ↦ U x.1 o

/-- Definitional equality for `waitingRoomInCol`. -/
theorem waitingRoomInCol_def (U : Matrix V V ℝ) (o : V) :
    waitingRoomInCol U o = fun x : {x : V // x ≠ o} ↦ U x.1 o :=
  rfl

/-- Entrywise evaluation of `waitingRoomInCol`. -/
@[simp, grind =]
theorem waitingRoomInCol_apply (U : Matrix V V ℝ) (o : V) (x : {x : V // x ≠ o}) :
    waitingRoomInCol U o x = U x.1 o :=
  rfl

/-- If `U` is row-stochastic, then the waiting-room matrix `waitingRoomMatrix U o` is also
row-stochastic. -/
theorem waitingRoomMatrix_mem_rowStochastic [Fintype V] [DecidableEq V] {U : Matrix V V ℝ}
    (hU : U ∈ Matrix.rowStochastic ℝ V) (o : V) :
    waitingRoomMatrix U o ∈ Matrix.rowStochastic ℝ ({x : V // x ≠ o} ⊕ Fin 2) := by
  classical
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨?_, ?_⟩
  · rintro (x | i) (y | j)
    · exact Matrix.nonneg_of_mem_rowStochastic hU
    · fin_cases j
      · exact Matrix.nonneg_of_mem_rowStochastic hU
      · simp
    · simp
    · fin_cases j <;> simp
  · rintro (x | i)
    · have hsum_x := Matrix.sum_row_of_mem_rowStochastic hU x.1
      have hsplit : ∑ y : V, U x.1 y =
          U x.1 o + ∑ y : {v : V // v ≠ o}, U x.1 y.1 := by
        have hpart := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun v : V ↦ v = o) (f := fun v ↦ U x.1 v)).symm
        have hsing : Finset.univ.filter (fun v : V ↦ v = o) = {o} := by
          ext v; simp
        rw [hsing, Finset.sum_singleton] at hpart
        have hcomp : ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ≠ o), U x.1 v =
            ∑ y : {v : V // v ≠ o}, U x.1 y.1 := by
          rw [← Finset.sum_subtype (Finset.univ.filter fun v : V ↦ v ≠ o)
            (fun v ↦ by simp)]
        linarith
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      simp only [waitingRoomMatrix_inl_inl, waitingRoomMatrix_inl_inr_zero,
        waitingRoomMatrix_inl_inr_one, add_zero]
      linarith
    · rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      simp

end WaitingRoomDef

/-! ### 2. Flattening Bijection onto `Fin (|V| + 1)` -/

section Flattening

variable {V : Type*} [Fintype V]

/-- Explicit indexing bijection from `{x : V // x ≠ o}` onto `Fin (Fintype.card V - 1)` induced
by an indexing `f : V ≃ Fin (Fintype.card V)` via dropping `f o` and shifting indices above
`f o` down by `1`. -/
def waitingRoomCompl (f : V ≃ Fin (Fintype.card V)) (o : V) :
    {x : V // x ≠ o} ≃ Fin (Fintype.card V - 1) where
  toFun x :=
    if h : (f x.1).1 < (f o).1 then ⟨(f x.1).1, by omega⟩
    else ⟨(f x.1).1 - 1, by
      have hne : (f x.1).1 ≠ (f o).1 := fun heq ↦ x.2 (f.injective (Fin.ext heq))
      have hlt := (f x.1).2
      omega⟩
  invFun k :=
    if h : k.1 < (f o).1 then
      ⟨f.symm ⟨k.1, by omega⟩, fun heq ↦ by
        have hval := congrArg (fun v ↦ (f v).1) heq
        simp only [Equiv.apply_symm_apply] at hval
        omega⟩
    else
      ⟨f.symm ⟨k.1 + 1, by omega⟩, fun heq ↦ by
        have hval := congrArg (fun v ↦ (f v).1) heq
        simp only [Equiv.apply_symm_apply] at hval
        omega⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    have hne : (f x.1).1 ≠ (f o).1 := fun heq ↦ x.2 (f.injective (Fin.ext heq))
    split_ifs with h1 h2
    · exact f.symm_apply_apply x.1
    · dsimp only at h2
      omega
    · have hk : ((f x.1).1 - 1) + 1 = (f x.1).1 := by omega
      apply f.injective
      simp [hk]
  right_inv k := by
    apply Fin.ext
    dsimp only
    split_ifs with h1 h2 h2
    · simp
    · simp only [Equiv.apply_symm_apply] at h2
      omega
    · simp only [Equiv.apply_symm_apply] at h2
      omega
    · simp

/-- Explicit flattening bijection `f*` from the waiting-room state space `{x : V // x ≠ o} ⊕ Fin 2`
onto `Fin (Fintype.card V + 1)`, sending `V \ {o}` to `{0, ..., N - 2}` (skipping `f o`),
`l = Sum.inr 0` to `N - 1`, and `b = Sum.inr 1` to `N`. -/
def waitingRoomFlat (f : V ≃ Fin (Fintype.card V)) (o : V) :
    ({x : V // x ≠ o} ⊕ Fin 2) ≃ Fin (Fintype.card V + 1) :=
  ((Equiv.sumCongr (waitingRoomCompl f o) (Equiv.refl (Fin 2))).trans finSumFinEquiv).trans
    (finCongr (by have := Fintype.card_pos_iff.mpr ⟨o⟩; omega))

/-- Definitional equality for `waitingRoomFlat`. -/
theorem waitingRoomFlat_def (f : V ≃ Fin (Fintype.card V)) (o : V) :
    waitingRoomFlat f o =
      ((Equiv.sumCongr (waitingRoomCompl f o) (Equiv.refl (Fin 2))).trans finSumFinEquiv).trans
        (finCongr (by have := Fintype.card_pos_iff.mpr ⟨o⟩; omega)) :=
  rfl

/-- On `x ∈ V \ {o}` with `f x < f o`, `waitingRoomFlat f o` returns `f x`. -/
@[simp, grind =]
theorem waitingRoomFlat_inl_lt (f : V ≃ Fin (Fintype.card V)) (o : V) (x : {x : V // x ≠ o})
    (hx : (f x.1).1 < (f o).1) :
    (waitingRoomFlat f o (Sum.inl x)).1 = (f x.1).1 := by
  have hx' : f x.1 < f o := Fin.lt_def.mpr hx
  simp [waitingRoomFlat, waitingRoomCompl, show (f x.1 < f o) ↔ True from iff_true_intro hx']

/-- On `x ∈ V \ {o}` with `f o < f x`, `waitingRoomFlat f o` returns `f x - 1`. -/
@[simp, grind =]
theorem waitingRoomFlat_inl_gt (f : V ≃ Fin (Fintype.card V)) (o : V) (x : {x : V // x ≠ o})
    (hx : (f o).1 < (f x.1).1) :
    (waitingRoomFlat f o (Sum.inl x)).1 = (f x.1).1 - 1 := by
  have hn : ¬ f x.1 < f o := not_lt.mpr (Fin.le_def.mpr hx.le)
  simp [waitingRoomFlat, waitingRoomCompl, show (f x.1 < f o) ↔ False from iff_false_intro hn]

/-- On the waiting room state `Sum.inr 0`, `waitingRoomFlat f o` returns `Fintype.card V - 1`. -/
@[simp, grind =]
theorem waitingRoomFlat_inr_zero (f : V ≃ Fin (Fintype.card V)) (o : V) :
    (waitingRoomFlat f o (Sum.inr 0)).1 = Fintype.card V - 1 := by
  simp [waitingRoomFlat]

/-- On the absorbing state `Sum.inr 1`, `waitingRoomFlat f o` returns `Fintype.card V`. -/
@[simp, grind =]
theorem waitingRoomFlat_inr_one (f : V ≃ Fin (Fintype.card V)) (o : V) :
    (waitingRoomFlat f o (Sum.inr 1)).1 = Fintype.card V := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
  simp only [waitingRoomFlat, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.refl_apply, finSumFinEquiv_apply_right, finCongr_apply_coe, Fin.val_natAdd, Fin.val_one]
  omega

/-- Reindexing `waitingRoomMatrix U o` via `waitingRoomFlat f o` matches the `(N - 1) + 2`
block matrix `fromBlocks Q' R' 0 T` transported along `finSumFinEquiv` and `finCongr`. -/
theorem waitingRoomMatrix_reindex_flat (f : V ≃ Fin (Fintype.card V))
    (U : Matrix V V ℝ) (o : V) :
    let e := waitingRoomCompl f o
    let castEq : Fintype.card V - 1 + 2 = Fintype.card V + 1 := by
      have := Fintype.card_pos_iff.mpr ⟨o⟩; omega
    Matrix.reindex (waitingRoomFlat f o) (waitingRoomFlat f o)
        (waitingRoomMatrix U o) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr castEq))
        (finSumFinEquiv.trans (finCongr castEq))
        (Matrix.fromBlocks (Matrix.reindex e e (waitingRoomQ U o))
          (Matrix.reindex e (Equiv.refl (Fin 2)) (waitingRoomR U o)) 0 waitingRoomT) := by
  intro e castEq
  ext i j
  rw [waitingRoomFlat_def, Matrix.reindex_apply, Matrix.reindex_apply]
  have htrans : ∀ (p : Fin (Fintype.card V + 1)),
      ((Equiv.sumCongr (waitingRoomCompl f o) (Equiv.refl (Fin 2))).trans
          finSumFinEquiv |>.trans (finCongr castEq)).symm p =
        Sum.map (waitingRoomCompl f o).symm id
          ((finSumFinEquiv.trans (finCongr castEq)).symm p) := by
    intro p
    simp only [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.refl_symm]
    rcases finSumFinEquiv.symm ((finCongr castEq).symm p) with a | b <;> rfl
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, htrans i, htrans j]
  set a := (finSumFinEquiv.trans (finCongr castEq)).symm i
  set b := (finSumFinEquiv.trans (finCongr castEq)).symm j
  rcases a with a₁ | a₂ <;> rcases b with b₁ | b₂ <;> simp [waitingRoomMatrix_def, e]

end Flattening

/-! ### 3. Substochasticity, Spectral Radius < 1, and Repaired Lemma 2.3 -/

section SubstochasticWaitingRoom

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any row-stochastic matrix `U`, the transient submatrix `waitingRoomQ U o` is
row-substochastic, and every row `x` with `0 < U x.1 o` has row sum strictly less than `1`. -/
theorem waitingRoomQ_isRowSubstochastic {U : Matrix V V ℝ} (hU : U ∈ Matrix.rowStochastic ℝ V)
    (o : V) :
    (waitingRoomQ U o).IsRowSubstochastic ∧
      ∀ x : {x : V // x ≠ o}, 0 < U x.1 o → ∑ y, waitingRoomQ U o x y < 1 := by
  have hsub : (waitingRoomQ U o).IsRowSubstochastic :=
    (Matrix.IsRowSubstochastic.of_mem_rowStochastic hU).submatrixClass {x : V | x ≠ o}
  refine ⟨hsub, fun x hx ↦ ?_⟩
  have hpart : ∑ y : {v : V // v ≠ o}, U x.1 y.1 + U x.1 o = ∑ y : V, U x.1 y := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun v : V ↦ v = o) (f := fun v ↦ U x.1 v)).symm
    have hsing : Finset.univ.filter (fun v : V ↦ v = o) = {o} := by
      ext v; simp
    rw [hsing, Finset.sum_singleton] at hsplit
    have hcomp : ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ≠ o), U x.1 v =
        ∑ y : {v : V // v ≠ o}, U x.1 y.1 := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun v : V ↦ v ≠ o)
        (fun v ↦ by simp)]
    linarith
  have hrow1 := Matrix.sum_row_of_mem_rowStochastic hU x.1
  change ∑ y : {v : V // v ≠ o}, U x.1 y.1 < 1
  linarith

/-- If `U` is row-stochastic and every state `x ≠ o` reaches `o` in `U.supportDigraph`, then
`Matrix.perronRoot (waitingRoomQ U o) < 1` and its complex `spectralRadius` is `< 1`. -/
theorem perronRoot_waitingRoomQ_lt_one {U : Matrix V V ℝ} (hU : U ∈ Matrix.rowStochastic ℝ V)
    (o : V) (hreach : ∀ x : V, x ≠ o → Relation.ReflTransGen U.supportDigraph.Adj x o) :
    Matrix.perronRoot (waitingRoomQ U o) < 1 ∧
      spectralRadius ℂ ((waitingRoomQ U o).map Complex.ofReal) < 1 := by
  have hsub : Matrix.IsRowSubstochastic U := Matrix.IsRowSubstochastic.of_mem_rowStochastic hU
  have hρ : Matrix.perronRoot (waitingRoomQ U o) < 1 :=
    Matrix.perronRoot_submatrixClass_lt_one_of_forall_reaches_compl hsub {x : V | x ≠ o}
      fun i hi ↦ ⟨o, fun ho ↦ ho rfl, hreach i hi⟩
  refine ⟨hρ, ?_⟩
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot]
  exact ENNReal.ofReal_lt_one.mpr hρ

/-- If `U` is irreducible and row-stochastic, then `Matrix.perronRoot (waitingRoomQ U o) < 1` and
`spectralRadius ℂ ((waitingRoomQ U o).map Complex.ofReal) < 1` for every `o : V`. -/
theorem perronRoot_waitingRoomQ_lt_one_of_isIrreducible {U : Matrix V V ℝ}
    (hU : U ∈ Matrix.rowStochastic ℝ V) (hirr : U.IsIrreducible) (o : V) :
    Matrix.perronRoot (waitingRoomQ U o) < 1 ∧
      spectralRadius ℂ ((waitingRoomQ U o).map Complex.ofReal) < 1 :=
  perronRoot_waitingRoomQ_lt_one hU o fun x _ ↦
    hirr.isStronglyConnected_supportDigraph x o

/-- **Repaired spectral-radius lemma for sub-stochastic irreducible matrices**: every irreducible,
strictly row-substochastic matrix `A` has `Matrix.perronRoot A < 1`. (Assuming only row sums `≤ 1`
allows irreducible stochastic matrices with Perron root `1`, such as `completeConsensus (Fin 2)`.)
-/
theorem perronRoot_lt_one_of_isStrictlyRowSubstochastic_of_isIrreducible {ι : Type*}
    [Fintype ι] {A : Matrix ι ι ℝ} (hsub : A.IsStrictlyRowSubstochastic)
    (hirr : A.IsIrreducible) : Matrix.perronRoot A < 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hsub.exists_rowSum_lt_one
  refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hsub.isRowSubstochastic
    fun i ↦ ?_
  have hconn := hirr.isStronglyConnected_supportDigraph i i₀
  obtain ⟨m, hm⟩ :=
    (Matrix.reflTransGen_supportDigraph_iff_exists_pow_pos hsub.isRowSubstochastic.nonneg i i₀).mp
      hconn
  refine ⟨m + 1, Nat.succ_pos m, ?_⟩
  rw [pow_succ]
  calc ∑ j : ι, (A ^ m * A) i j
      = ∑ k : ι, (A ^ m) i k * ∑ j : ι, A k j := by
        simp_rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ k ∈ Finset.univ.erase i₀, (A ^ m) i k * ∑ j : ι, A k j +
          (A ^ m) i i₀ * ∑ j : ι, A i₀ j := by
        rw [add_comm ((∑ k ∈ Finset.univ.erase i₀, _)),
          Finset.add_sum_erase Finset.univ (fun k ↦ (A ^ m) i k * ∑ j : ι, A k j)
            (Finset.mem_univ i₀)]
    _ < ∑ k ∈ Finset.univ.erase i₀, (A ^ m) i k * 1 + (A ^ m) i i₀ * 1 := by
        refine add_lt_add_of_le_of_lt (Finset.sum_le_sum fun k _ ↦ ?_) ?_
        · exact mul_le_mul_of_nonneg_left (hsub.isRowSubstochastic.rowSum_le_one k)
            (Matrix.pow_apply_nonneg hsub.isRowSubstochastic.nonneg m i k)
        · exact mul_lt_mul_of_pos_left hi₀ hm
    _ = ∑ k : ι, (A ^ m) i k := by
        simp_rw [mul_one]
        rw [add_comm ((∑ k ∈ Finset.univ.erase i₀, _)),
          Finset.add_sum_erase Finset.univ (fun k ↦ (A ^ m) i k) (Finset.mem_univ i₀)]
    _ ≤ 1 := (hsub.isRowSubstochastic.pow m).rowSum_le_one i

/-- Complex spectral radius `< 1` corollary for strictly row-substochastic irreducible matrices. -/
theorem spectralRadius_lt_one_of_isStrictlyRowSubstochastic_of_isIrreducible {ι : Type*}
    [Fintype ι] {A : Matrix ι ι ℝ} (hsub : A.IsStrictlyRowSubstochastic)
    (hirr : A.IsIrreducible) : spectralRadius ℂ (A.map Complex.ofReal) < 1 := by
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot]
  exact ENNReal.ofReal_lt_one.mpr
    (perronRoot_lt_one_of_isStrictlyRowSubstochastic_of_isIrreducible hsub hirr)

end SubstochasticWaitingRoom

/-! ### 4. Connected Finite Simple Graph Specialization -/

section GraphSpecialization

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- For a connected nontrivial finite graph `G`, `G.srwMatrix` lies in
`Matrix.rowStochastic ℝ V`. -/
theorem srwMatrix_mem_rowStochastic [Fintype V] [DecidableEq V] [Nontrivial V]
    (hconn : G.Connected) :
    (Matrix.of G.srwMatrix : Matrix V V ℝ) ∈ Matrix.rowStochastic ℝ V := by
  have hsto := G.isStochasticMatrix_srwMatrix_of_connected hconn
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨G.srwMatrix_nonneg, fun x ↦ ?_⟩
  simpa only [Matrix.of_apply, tsum_fintype] using (hsto.2 x).2

/-- On a connected nontrivial finite graph `G`, every pair of vertices is joined by a
positive-length directed walk in `(Matrix.of G.srwMatrix : Matrix V V ℝ).supportDigraph`, hence
`G.srwMatrix` is irreducible. -/
theorem isIrreducible_srwMatrix [Nontrivial V] (hconn : G.Connected) :
    (Matrix.of G.srwMatrix : Matrix V V ℝ).IsIrreducible := by
  have hreach : ∀ x y : V,
      Relation.ReflTransGen
        (Matrix.of G.srwMatrix : Matrix V V ℝ).supportDigraph.Adj x y := fun x y ↦ by
    obtain ⟨p⟩ := hconn x y
    induction p with
    | nil => exact .refl
    | @cons u v w huv q ih =>
      have hadj : (Matrix.of G.srwMatrix : Matrix V V ℝ).supportDigraph.Adj u v := by
        change 0 < G.srwMatrix u v
        rw [G.srwMatrix_of_adj huv, inv_pos]
        exact Nat.cast_pos.mpr huv.degree_pos_left
      exact .head hadj ih
  exact (Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph
    G.srwMatrix_nonneg).mpr hreach

/-- Exit-column consistency with `G.neighborSet o`: `(waitingRoomR (Matrix.of G.srwMatrix) o) x 0`
vanishes off `G.neighborSet o` and equals `G.srwMatrix x.1 o` on `G.neighborSet o`. -/
theorem waitingRoomR_srwMatrix_apply_zero (o : V) (x : {x : V // x ≠ o})
    [Decidable (x.1 ∈ G.neighborSet o)] :
    waitingRoomR (Matrix.of G.srwMatrix : Matrix V V ℝ) o x 0 =
      if x.1 ∈ G.neighborSet o then G.srwMatrix x.1 o else 0 := by
  rw [waitingRoomR_apply_zero, Matrix.of_apply]
  split_ifs with hx
  · rfl
  · rw [SimpleGraph.mem_neighborSet, SimpleGraph.adj_comm] at hx
    exact G.srwMatrix_of_not_adj hx

/-- **Waiting-room proposition for simple random walks on connected nontrivial finite graphs**:
1. `Q` is row-substochastic, has row sum strictly less than `1` at every neighbor of `o`, and has
   `Matrix.perronRoot Q < 1` (and complex `spectralRadius < 1`);
2. `R` has `R x 0 = G.srwMatrix x.1 o` (vanishing outside `G.neighborSet o`) and `R x 1 = 0`;
3. `T = waitingRoomT` satisfies `T * T = T`. -/
theorem waitingRoomQ_properties [Fintype V] [DecidableEq V] [Nontrivial V] (hconn : G.Connected)
    (o : V) :
    let U : Matrix V V ℝ := Matrix.of G.srwMatrix
    (waitingRoomQ U o).IsRowSubstochastic ∧
      (∀ x : {x : V // x ≠ o}, x.1 ∈ G.neighborSet o → ∑ y, waitingRoomQ U o x y < 1) ∧
      Matrix.perronRoot (waitingRoomQ U o) < 1 ∧
      spectralRadius ℂ ((waitingRoomQ U o).map Complex.ofReal) < 1 ∧
      (∀ x : {x : V // x ≠ o}, ∀ [Decidable (x.1 ∈ G.neighborSet o)], waitingRoomR U o x 0 =
        (if x.1 ∈ G.neighborSet o then U x.1 o else 0) ∧ waitingRoomR U o x 1 = 0) ∧
      waitingRoomT * waitingRoomT = waitingRoomT := by
  classical
  have hsto := srwMatrix_mem_rowStochastic G hconn
  have hirr := isIrreducible_srwMatrix G hconn
  obtain ⟨hsub, hstrict⟩ := waitingRoomQ_isRowSubstochastic hsto o
  obtain ⟨hρ, hspec⟩ := perronRoot_waitingRoomQ_lt_one_of_isIrreducible hsto hirr o
  refine ⟨hsub, fun x hx ↦ hstrict x ?_, hρ, hspec, fun x _ ↦
    ⟨waitingRoomR_srwMatrix_apply_zero G o x, waitingRoomR_apply_one _ o x⟩,
    waitingRoomT_mul_self⟩
  rw [SimpleGraph.mem_neighborSet, SimpleGraph.adj_comm] at hx
  rw [Matrix.of_apply, G.srwMatrix_of_adj hx, inv_pos]
  exact Nat.cast_pos.mpr hx.degree_pos_left

end GraphSpecialization

/-! ### 5. Powers of the Waiting Room Matrix and Matrix Series -/

section WaitingRoomPowers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Block power formula for the waiting-room matrix**: for every `k ≥ 1`,
`M ^ k = Matrix.fromBlocks (Q ^ k) (∑ j ∈ Finset.range k, Q ^ j * R * T ^ (k - 1 - j)) 0 T`. -/
theorem waitingRoomMatrix_pow (U : Matrix V V ℝ) (o : V) {k : ℕ} (hk : 1 ≤ k) :
    (waitingRoomMatrix U o) ^ k =
      Matrix.fromBlocks (waitingRoomQ U o ^ k)
        (∑ j ∈ Finset.range k,
          waitingRoomQ U o ^ j * waitingRoomR U o * waitingRoomT ^ (k - 1 - j))
        0 waitingRoomT := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    simp [waitingRoomMatrix_def]
  | succ m ih =>
    have hsucc : m + 1 + 1 = (m + 1) + 1 := rfl
    rw [hsucc, pow_succ, ih, waitingRoomMatrix_def, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have hupper :
        waitingRoomQ U o ^ (m + 1) * waitingRoomR U o +
          (∑ j ∈ Finset.range (m + 1),
            waitingRoomQ U o ^ j * waitingRoomR U o * waitingRoomT ^ (m - j)) *
              waitingRoomT =
          ∑ j ∈ Finset.range (m + 1 + 1),
            waitingRoomQ U o ^ j * waitingRoomR U o * waitingRoomT ^ (m + 1 - j) := by
      rw [Matrix.sum_mul, Finset.sum_range_succ (n := m + 1),
        add_comm (waitingRoomQ U o ^ (m + 1) * _)]
      simp only [Nat.sub_self, pow_zero, Matrix.mul_one]
      refine congrArg (fun S ↦ S + waitingRoomQ U o ^ (m + 1) * waitingRoomR U o) ?_
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m + 1 := Finset.mem_range.mp hj
      have hexp : m - j + 1 = m + 1 - j := by omega
      rw [Matrix.mul_assoc, ← pow_succ, hexp]
    simp only [Nat.add_sub_cancel] at hupper ⊢
    rw [← pow_succ, hupper, waitingRoomT_mul_self]

/-- **Waiting-room absorption column formula**: for every `k : ℕ` and `a : {x : V // x ≠ o}`,
the probability `(M ^ (k + 1)) (.inl a) (.inr 0)` of hitting the waiting room state `l` at step
`k + 1` equals `(Q ^ k * R) a 0`. -/
theorem waitingRoomMatrix_pow_inl_inr_zero (U : Matrix V V ℝ) (o : V) (k : ℕ)
    (a : {x : V // x ≠ o}) :
    ((waitingRoomMatrix U o) ^ (k + 1)) (Sum.inl a) (Sum.inr 0) =
      (waitingRoomQ U o ^ k * waitingRoomR U o) a 0 := by
  rw [waitingRoomMatrix_pow U o (Nat.succ_pos k), Matrix.fromBlocks_apply₁₂,
    Matrix.sum_apply (s := Finset.range (k + 1))
      (g := fun j ↦ waitingRoomQ U o ^ j * waitingRoomR U o * waitingRoomT ^ (k + 1 - 1 - j)),
    Finset.sum_range_succ]
  have hzero : ∀ j ∈ Finset.range k,
      (waitingRoomQ U o ^ j * waitingRoomR U o * waitingRoomT ^ (k + 1 - 1 - j)) a 0 = 0 := by
    intro j hj
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hpow : waitingRoomT ^ (k + 1 - 1 - j) = waitingRoomT := waitingRoomT_pow (by omega)
    rw [hpow, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun b _ ↦ by simp
  rw [Finset.sum_eq_zero hzero, zero_add]
  simp

end WaitingRoomPowers

section MatrixSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Geometric matrix series convergence**: if `Matrix.perronRoot Q < 1`, then `fun k ↦ Q ^ k` is
summable with sum `(1 - Q)⁻¹`. -/
theorem summable_pow_of_perronRoot_lt_one {Q : Matrix ι ι ℝ} (hρ : Matrix.perronRoot Q < 1) :
    Summable (fun k : ℕ ↦ Q ^ k) := by
  simpa using Matrix.summable_inv_pow_smul_pow_of_perronRoot_lt hρ

/-- **Geometric matrix series value**: if `Matrix.perronRoot Q < 1`, then
`∑' k : ℕ, Q ^ k = (1 - Q)⁻¹`. -/
theorem tsum_pow_of_perronRoot_lt_one {Q : Matrix ι ι ℝ} (hρ : Matrix.perronRoot Q < 1) :
    ∑' k : ℕ, Q ^ k = (1 - Q)⁻¹ :=
  (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ).tsum_eq

private lemma partial_sum_succ_smul_pow_mul_one_sub (Q : Matrix ι ι ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k + 1 : ℝ) • Q ^ k)) * (1 - Q) =
      (∑ k ∈ Finset.range n, Q ^ k) - (n : ℝ) • Q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Matrix.add_mul, ih, Finset.sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [mul_sub, Matrix.mul_one, Matrix.smul_mul, ← pow_succ]
    simp only [add_smul, one_smul]
    abel

/-- **Differentiated geometric matrix series convergence**: if `Matrix.perronRoot Q < 1`, then
`fun k : ℕ ↦ ((k + 1 : ℝ) • Q ^ k)` is summable. -/
theorem summable_succ_nsmul_pow_of_perronRoot_lt_one {Q : Matrix ι ι ℝ}
    (hρ : Matrix.perronRoot Q < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℝ) • Q ^ k)) := by
  obtain ⟨C, _, ρ, ⟨hρ0, hρ1⟩, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hρ
  have hnorm : ‖ρ‖ < 1 := by simpa [Real.norm_of_nonneg hρ0.le] using hρ1
  have h1 : Summable (fun k : ℕ ↦ C * ρ ^ k) :=
    (summable_geometric_of_lt_one hρ0.le hρ1).mul_left C
  have h2 : Summable (fun k : ℕ ↦ (k : ℝ) * ρ ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hsum : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * (C * ρ ^ k)) :=
    ((h2.mul_left C).add h1).congr fun k ↦ by ring
  refine Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ ?_
  refine Summable.of_norm_bounded hsum fun k ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)]
  exact mul_le_mul_of_nonneg_left (hbound k i j) (by positivity)

/-- **Differentiated geometric matrix series `HasSum` limit**: if `Matrix.perronRoot Q < 1`, then
`HasSum (fun k : ℕ ↦ ((k + 1 : ℝ) • Q ^ k)) ((1 - Q)⁻¹ * (1 - Q)⁻¹)`. -/
theorem hasSum_succ_nsmul_pow_of_perronRoot_lt_one {Q : Matrix ι ι ℝ}
    (hρ : Matrix.perronRoot Q < 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℝ) • Q ^ k)) ((1 - Q)⁻¹ * (1 - Q)⁻¹) := by
  have hsum := summable_succ_nsmul_pow_of_perronRoot_lt_one hρ
  have hinv_unit := Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ
  have hmul_inv : ((1 : Matrix ι ι ℝ) - Q) * (1 - Q)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hinv_unit)
  obtain ⟨C, _, ρ, ⟨hρ0, hρ1⟩, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hρ
  have hnorm : ‖ρ‖ < 1 := by simpa [Real.norm_of_nonneg hρ0.le] using hρ1
  have h2 : Summable (fun k : ℕ ↦ (k : ℝ) * ρ ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hterm_zero : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) * ρ ^ n)) atTop (𝓝 0) := by
    simpa [mul_zero] using h2.tendsto_atTop_zero.const_mul C
  have htail : Tendsto (fun n : ℕ ↦ (n : ℝ) • Q ^ n) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
      squeeze_zero_norm (fun n ↦ ?_) hterm_zero
    rw [Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n)]
    calc (n : ℝ) * |(Q ^ n) i j| ≤ (n : ℝ) * (C * ρ ^ n) :=
          mul_le_mul_of_nonneg_left (hbound n i j) (Nat.cast_nonneg n)
      _ = C * ((n : ℝ) * ρ ^ n) := by ring
  have hS1 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, Q ^ k) atTop (𝓝 (1 - Q)⁻¹) :=
    (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ).tendsto_sum_nat
  have hpart : Tendsto
      (fun n : ℕ ↦ (∑ k ∈ Finset.range n, ((k + 1 : ℝ) • Q ^ k)) * (1 - Q))
      atTop (𝓝 (1 - Q)⁻¹) := by
    simpa only [partial_sum_succ_smul_pow_mul_one_sub, sub_zero] using hS1.sub htail
  have hlim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ((k + 1 : ℝ) • Q ^ k))
      atTop (𝓝 ((1 - Q)⁻¹ * (1 - Q)⁻¹)) := by
    have hcont : Continuous (fun X : Matrix ι ι ℝ ↦ X * (1 - Q)⁻¹) :=
      continuous_id.matrix_mul continuous_const
    have hmul : Tendsto (fun n : ℕ ↦
        (∑ k ∈ Finset.range n, ((k + 1 : ℝ) • Q ^ k)) * (1 - Q) * (1 - Q)⁻¹)
        atTop (𝓝 ((1 - Q)⁻¹ * (1 - Q)⁻¹)) :=
      (hcont.tendsto _).comp hpart
    refine hmul.congr fun n ↦ ?_
    simp only [Matrix.mul_assoc, hmul_inv, Matrix.mul_one]
  exact hsum.hasSum_iff_tendsto_nat.mpr hlim

/-- **Differentiated geometric matrix series value**: if `Matrix.perronRoot Q < 1`, then
`∑' k : ℕ, ((k + 1 : ℝ) • Q ^ k) = (1 - Q)⁻¹ ^ 2`. -/
theorem tsum_succ_nsmul_pow_of_perronRoot_lt_one {Q : Matrix ι ι ℝ}
    (hρ : Matrix.perronRoot Q < 1) :
    ∑' k : ℕ, ((k + 1 : ℝ) • Q ^ k) = (1 - Q)⁻¹ ^ 2 := by
  rw [sq, (hasSum_succ_nsmul_pow_of_perronRoot_lt_one hρ).tsum_eq]

/-- Complex spectral-radius formulation of the matrix geometric and differentiated geometric series
identities (`spectralRadius ℂ (Q.map Complex.ofReal) < 1`). -/
theorem tsum_pow_and_succ_nsmul_pow_of_spectralRadius_lt_one {Q : Matrix ι ι ℝ}
    (hspec : spectralRadius ℂ (Q.map Complex.ofReal) < 1) :
    Summable (fun k : ℕ ↦ Q ^ k) ∧
      (∑' k : ℕ, Q ^ k = (1 - Q)⁻¹) ∧
      Summable (fun k : ℕ ↦ ((k + 1 : ℝ) • Q ^ k)) ∧
      (∑' k : ℕ, ((k + 1 : ℝ) • Q ^ k) = (1 - Q)⁻¹ ^ 2) := by
  have hρ : Matrix.perronRoot Q < 1 := by
    rw [← ENNReal.ofReal_lt_one, Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot]
    exact hspec
  exact ⟨summable_pow_of_perronRoot_lt_one hρ, tsum_pow_of_perronRoot_lt_one hρ,
    summable_succ_nsmul_pow_of_perronRoot_lt_one hρ,
    tsum_succ_nsmul_pow_of_perronRoot_lt_one hρ⟩

end MatrixSeries

end Papers.arxiv_2505_00641
