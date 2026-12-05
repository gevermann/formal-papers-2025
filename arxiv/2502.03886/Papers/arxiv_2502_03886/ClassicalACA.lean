module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladislav A. Yastrebov and Camille Noûs, "Adaptive Cross Approximation with a Geometrical Pivot
Choice: ACA-GP Method", arXiv:2502.03886 (v1, 2025-02-06), https://arxiv.org/abs/2502.03886.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2502_03886.CrossApproximation

/-!
# Classical Partial-Pivoting Adaptive Cross Approximation (`arXiv:2502.03886`)

This module formalizes the classical partial-pivoting Adaptive Cross Approximation (ACA) algorithm
(Algorithm 1) from Section 2.2 of Vladislav A. Yastrebov and Camille Noûs,
*Adaptive Cross Approximation with a Geometrical Pivot Choice: ACA-GP Method*
(`arXiv:2502.03886v1`), inside `namespace Papers.arxiv_2502_03886`:

1. **Algorithmic state and single partial-pivoting step**:
   `ClassicalACAState`, `ClassicalACAState.output`, `ClassicalACAState.pivotSeq`,
   `classicalACAInit`, `classicalACAPivotCol`, and `classicalACAStep`.
2. **Stopping criterion, fuel-bounded loop, and correctness invariants**:
   `classicalACAShouldStop`, `classicalACALoop`, `runClassicalACA`, `classicalACASteps`,
   `runClassicalACA_output_eq_acaApprox`, `runClassicalACA_rank_le`,
   `runClassicalACA_abs_residual_row_le_abs_pivot`, `classicalACASteps_le_card`,
   `runClassicalACA_stops`, and `runClassicalACA_fin_two_witness`.

## Main declarations

- `ClassicalACAState`, `ClassicalACAState.output`, `ClassicalACAState.pivotSeq`,
  `classicalACAInit`, `classicalACAPivotCol`, `classicalACAStep`, `classicalACAShouldStop`,
  `classicalACALoop`, `runClassicalACA`, `classicalACASteps`,
  `runClassicalACA_output_eq_acaApprox`, `runClassicalACA_rank_le`,
  `runClassicalACA_abs_residual_row_le_abs_pivot`, `classicalACASteps_le_card`,
  `runClassicalACA_stops`, `runClassicalACA_fin_two_witness`.

## Source correspondence

- `arxiv_article.tex` (`arXiv:2502.03886v1`), §2.2, lines 289–315:
  `ClassicalACAState`, `classicalACAInit`, `classicalACAPivotCol`, `classicalACAStep`,
  `classicalACAShouldStop`, `classicalACALoop`, `runClassicalACA`, `classicalACASteps`,
  `runClassicalACA_output_eq_acaApprox`, `runClassicalACA_rank_le`,
  `runClassicalACA_abs_residual_row_le_abs_pivot`, `classicalACASteps_le_card`,
  `runClassicalACA_stops`.

## Formalization Notes

- **Typographical shorthand `\sqrt{p_k}` vs `\sqrt{|p_k|}` in skeleton renormalization**:
  In `\label{alg:aca}` (line 309) of `arXiv:2502.03886v1`, the denominator of the skeleton vector
  scaling is written `\sqrt{p_k}` without absolute value bars, whereas lines 337–338 write
  `\sqrt{|p(i_l, j_l)|}` explicitly. `classicalACAStep` uses `acaSkeletonCol` and
  `acaSkeletonRow` with `Real.sqrt |p|`.
-/

@[expose] public section

namespace Papers.arxiv_2502_03886

open Matrix

section ClassicalACA

/-- Algorithmic state of **classical partial-pivoting Adaptive Cross Approximation (ACA)** on an
`N × M` real matrix. -/
@[ext]
structure ClassicalACAState (N M : Type*) where
  /-- Number of accumulated rank-one cross terms. -/
  rank : ℕ
  /-- Set `I` of inspected pivot row indices. -/
  rowSet : Finset N
  /-- Set `J` of selected pivot column indices. -/
  colSet : Finset M
  /-- Selected `(row, col)` pivot pairs for the `rank` accumulated terms. -/
  pivots : Fin rank → N × M
  /-- Accumulated column skeleton factor `U : Matrix N (Fin rank) ℝ`. -/
  U : Matrix N (Fin rank) ℝ
  /-- Accumulated row skeleton factor `V : Matrix M (Fin rank) ℝ`. -/
  V : Matrix M (Fin rank) ℝ
  /-- Bebendorf accumulator for `‖U * Vᵀ‖_F^2`. -/
  approxNormSq : ℝ
  /-- Frobenius norm `‖u_k‖_2 * ‖v_k‖_2` of the most recently added rank-one term. -/
  lastStepNorm : ℝ

/-- Dense low-rank matrix `s.U * s.Vᵀ` represented by `s : ClassicalACAState N M`. -/
def ClassicalACAState.output {N M : Type*} (s : ClassicalACAState N M) : Matrix N M ℝ :=
  s.U * s.Vᵀ

/-- Definitional expansion of `ClassicalACAState.output`. -/
theorem ClassicalACAState.output_def {N M : Type*} (s : ClassicalACAState N M) :
    s.output = s.U * s.Vᵀ := rfl

@[simp, grind =] theorem ClassicalACAState.output_apply {N M : Type*}
    (s : ClassicalACAState N M) (i : N) (j : M) :
    s.output i j = ∑ l : Fin s.rank, s.U i l * s.V j l := by
  simp [ClassicalACAState.output_def, Matrix.mul_apply]

/-- Total pivot stream `ℕ → N × M` extending `s.pivots : Fin s.rank → N × M`. -/
noncomputable def ClassicalACAState.pivotSeq {N M : Type*} [Nonempty N] [Nonempty M]
    (s : ClassicalACAState N M) : ℕ → N × M :=
  fun l ↦ if hl : l < s.rank then s.pivots ⟨l, hl⟩ else
    (Classical.arbitrary N, Classical.arbitrary M)

/-- Definitional expansion of `ClassicalACAState.pivotSeq`. -/
theorem ClassicalACAState.pivotSeq_def {N M : Type*} [Nonempty N] [Nonempty M]
    (s : ClassicalACAState N M) (l : ℕ) :
    s.pivotSeq l = if hl : l < s.rank then s.pivots ⟨l, hl⟩ else
      (Classical.arbitrary N, Classical.arbitrary M) := rfl

@[simp, grind =] theorem ClassicalACAState.pivotSeq_coe {N M : Type*} [Nonempty N] [Nonempty M]
    (s : ClassicalACAState N M) (l : Fin s.rank) :
    s.pivotSeq l = s.pivots l := by simp [ClassicalACAState.pivotSeq_def, l.isLt]

/-- Initial empty state (`rank = 0`, `I = ∅`, `J = ∅`, `U = 0`, `V = 0`) of classical ACA. -/
def classicalACAInit (N M : Type*) : ClassicalACAState N M :=
  { rank := 0, rowSet := ∅, colSet := ∅, pivots := Fin.elim0,
    U := 0, V := 0, approxNormSq := 0, lastStepNorm := 0 }

/-- Definitional expansion of `classicalACAInit`. -/
theorem classicalACAInit_def (N M : Type*) :
    classicalACAInit N M =
      { rank := 0, rowSet := ∅, colSet := ∅, pivots := Fin.elim0,
        U := 0, V := 0, approxNormSq := 0, lastStepNorm := 0 } := rfl

@[simp, grind =] theorem classicalACAInit_rank (N M : Type*) :
    (classicalACAInit N M).rank = 0 := rfl

@[simp, grind =] theorem classicalACAInit_rowSet (N M : Type*) :
    (classicalACAInit N M).rowSet = ∅ := rfl

@[simp, grind =] theorem classicalACAInit_colSet (N M : Type*) :
    (classicalACAInit N M).colSet = ∅ := rfl

@[simp, grind =] theorem classicalACAInit_approxNormSq (N M : Type*) :
    (classicalACAInit N M).approxNormSq = 0 := rfl

@[simp, grind =] theorem classicalACAInit_output (N M : Type*) :
    (classicalACAInit N M).output = 0 := by
  ext i j; rw [ClassicalACAState.output_apply]; exact Fin.sum_univ_zero _

/-- Partial-pivoting column selector `argmax_{j ∈ M} |vTilde j|` on a nonempty finite `M`. -/
noncomputable def classicalACAPivotCol {M : Type*} [Fintype M] [Nonempty M] (vTilde : M → ℝ) : M :=
  (Finset.exists_max_image Finset.univ (fun j ↦ |vTilde j|) Finset.univ_nonempty).choose

/-- Definitional expansion of `classicalACAPivotCol`. -/
theorem classicalACAPivotCol_def {M : Type*} [Fintype M] [Nonempty M] (vTilde : M → ℝ) :
    classicalACAPivotCol vTilde =
      (Finset.exists_max_image Finset.univ (fun j ↦ |vTilde j|) Finset.univ_nonempty).choose := rfl

/-- `classicalACAPivotCol vTilde` maximizes `|vTilde j|` over all `j : M`. -/
theorem abs_le_classicalACAPivotCol {M : Type*} [Fintype M] [Nonempty M]
    (vTilde : M → ℝ) (j : M) :
    |vTilde j| ≤ |vTilde (classicalACAPivotCol vTilde)| :=
  (Finset.exists_max_image Finset.univ (fun j' ↦ |vTilde j'|)
    Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)

@[simp, grind =] theorem classicalACAPivotCol_unique {M : Type*} [Fintype M] [Unique M]
    (vTilde : M → ℝ) : classicalACAPivotCol vTilde = default :=
  Subsingleton.elim _ _

/-- Whenever `vTilde ≠ 0`, `vTilde (classicalACAPivotCol vTilde) ≠ 0`. -/
theorem classicalACAPivotCol_ne_zero_of_ne_zero {M : Type*} [Fintype M] [Nonempty M]
    {vTilde : M → ℝ} (hv : vTilde ≠ 0) :
    vTilde (classicalACAPivotCol vTilde) ≠ 0 := by
  have hex : ∃ j : M, vTilde j ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨j, hj⟩ := hex
  exact abs_pos.mp (lt_of_lt_of_le (abs_pos.mpr hj) (abs_le_classicalACAPivotCol vTilde j))

/-- One iteration of **classical partial-pivoting ACA**: selects `i_k = rowRule s.rowSet`,
evaluates `vTilde` by iterative subtraction, updates `I ← I ∪ {i_k}`, and—whenever `vTilde ≠ 0`—
selects `j_k = classicalACAPivotCol vTilde`, updates `J ← J ∪ {j_k}`, computes `uTilde`, scales
`(u_k, v_k)`, appends to `(U, V)`, and updates the Bebendorf norm accumulator. -/
noncomputable def classicalACAStep {N M : Type*} [Fintype N] [Fintype M] [Nonempty M]
    (A : Matrix N M ℝ) (rowRule : Finset N → N) (s : ClassicalACAState N M) :
    ClassicalACAState N M := by
  classical
  let i_k : N := rowRule s.rowSet
  let vTilde : M → ℝ := fun j ↦ A i_k j - ∑ l : Fin s.rank, s.U i_k l * s.V j l
  let rowSet' : Finset N := insert i_k s.rowSet
  exact if vTilde = 0 then
    { rank := s.rank, rowSet := rowSet', colSet := s.colSet, pivots := s.pivots,
      U := s.U, V := s.V, approxNormSq := s.approxNormSq, lastStepNorm := 0 }
  else
    let j_k : M := classicalACAPivotCol vTilde
    let p_k : ℝ := vTilde j_k
    let uTilde : N → ℝ := fun i ↦ A i j_k - ∑ l : Fin s.rank, s.V j_k l * s.U i l
    let u_k : N → ℝ := acaSkeletonCol p_k uTilde
    let v_k : M → ℝ := acaSkeletonRow p_k vTilde
    let crossSum : ℝ :=
      ∑ l : Fin s.rank, (u_k ⬝ᵥ fun i ↦ s.U i l) * ((fun j ↦ s.V j l) ⬝ᵥ v_k)
    { rank := s.rank + 1, rowSet := rowSet', colSet := insert j_k s.colSet,
      pivots := Fin.snoc (α := fun _ ↦ N × M) s.pivots (i_k, j_k),
      U := Matrix.of fun i ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun l ↦ s.U i l) (u_k i),
      V := Matrix.of fun j ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun l ↦ s.V j l) (v_k j),
      approxNormSq :=
        s.approxNormSq + 2 * crossSum + ‖WithLp.toLp 2 u_k‖ ^ 2 * ‖WithLp.toLp 2 v_k‖ ^ 2,
      lastStepNorm := ‖WithLp.toLp 2 u_k‖ * ‖WithLp.toLp 2 v_k‖ }

/-- Definitional expansion of `classicalACAStep`. -/
theorem classicalACAStep_def {N M : Type*} [Fintype N] [Fintype M] [Nonempty M]
    (A : Matrix N M ℝ) (rowRule : Finset N → N) (s : ClassicalACAState N M) :
    classicalACAStep A rowRule s = (by
      classical
      let i_k : N := rowRule s.rowSet
      let vTilde : M → ℝ := fun j ↦ A i_k j - ∑ l : Fin s.rank, s.U i_k l * s.V j l
      let rowSet' : Finset N := insert i_k s.rowSet
      exact if vTilde = 0 then
        { rank := s.rank, rowSet := rowSet', colSet := s.colSet, pivots := s.pivots,
          U := s.U, V := s.V, approxNormSq := s.approxNormSq, lastStepNorm := 0 }
      else
        let j_k : M := classicalACAPivotCol vTilde
        let p_k : ℝ := vTilde j_k
        let uTilde : N → ℝ := fun i ↦ A i j_k - ∑ l : Fin s.rank, s.V j_k l * s.U i l
        let u_k : N → ℝ := acaSkeletonCol p_k uTilde
        let v_k : M → ℝ := acaSkeletonRow p_k vTilde
        let crossSum : ℝ :=
          ∑ l : Fin s.rank, (u_k ⬝ᵥ fun i ↦ s.U i l) * ((fun j ↦ s.V j l) ⬝ᵥ v_k)
        { rank := s.rank + 1, rowSet := rowSet', colSet := insert j_k s.colSet,
          pivots := Fin.snoc (α := fun _ ↦ N × M) s.pivots (i_k, j_k),
          U := Matrix.of fun i ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun l ↦ s.U i l) (u_k i),
          V := Matrix.of fun j ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun l ↦ s.V j l) (v_k j),
          approxNormSq :=
            s.approxNormSq + 2 * crossSum + ‖WithLp.toLp 2 u_k‖ ^ 2 * ‖WithLp.toLp 2 v_k‖ ^ 2,
          lastStepNorm := ‖WithLp.toLp 2 u_k‖ * ‖WithLp.toLp 2 v_k‖ }) := rfl

@[simp, grind =] theorem classicalACAStep_zero_init {N M : Type*} [Fintype N] [Fintype M]
    [Nonempty M] (rowRule : Finset N → N) :
    (classicalACAStep (0 : Matrix N M ℝ) rowRule (classicalACAInit N M)).rank = 0 := by
  classical
  dsimp only [classicalACAStep, classicalACAInit]
  rw [ite_eq_left (by ext j; simp)]

/-- Stopping criterion of classical ACA after transitioning from `s` to `s'`. -/
def classicalACAShouldStop {N M : Type*} [Fintype N] [Fintype M]
    (ε : ℝ) (s s' : ClassicalACAState N M) : Prop :=
  (s.rank < s'.rank ∧ s'.lastStepNorm ≤ ε * Real.sqrt s'.approxNormSq) ∨
    Fintype.card N ≤ s'.rowSet.card ∨ Fintype.card M ≤ s'.colSet.card

/-- Definitional expansion of `classicalACAShouldStop`. -/
theorem classicalACAShouldStop_def {N M : Type*} [Fintype N] [Fintype M]
    (ε : ℝ) (s s' : ClassicalACAState N M) :
    classicalACAShouldStop ε s s' ↔
      (s.rank < s'.rank ∧ s'.lastStepNorm ≤ ε * Real.sqrt s'.approxNormSq) ∨
        Fintype.card N ≤ s'.rowSet.card ∨ Fintype.card M ≤ s'.colSet.card := Iff.rfl

@[simp, grind =] theorem classicalACAShouldStop_iff {N M : Type*} [Fintype N] [Fintype M]
    (ε : ℝ) (s s' : ClassicalACAState N M) :
    classicalACAShouldStop ε s s' ↔
      (s.rank < s'.rank ∧ s'.lastStepNorm ≤ ε * Real.sqrt s'.approxNormSq) ∨
        Fintype.card N ≤ s'.rowSet.card ∨ Fintype.card M ≤ s'.colSet.card := Iff.rfl

/-- Bounded-fuel iteration loop for classical partial-pivoting ACA, returning the final
`ClassicalACAState` together with the number of `classicalACAStep` calls executed. -/
noncomputable def classicalACALoop {N M : Type*} [Fintype N] [Fintype M] [Nonempty M]
    (A : Matrix N M ℝ) (rowRule : Finset N → N) (ε : ℝ) :
    ℕ → ClassicalACAState N M → ClassicalACAState N M × ℕ :=
  Nat.rec (fun s ↦ (s, 0)) fun _ step s ↦ by
    classical
    let s' := classicalACAStep A rowRule s
    exact if classicalACAShouldStop ε s s' then (s', 1)
      else let res := step s'; (res.1, res.2 + 1)

/-- Definitional recursion formula for `classicalACALoop`. -/
theorem classicalACALoop_def {N M : Type*} [Fintype N] [Fintype M] [Nonempty M]
    (A : Matrix N M ℝ) (rowRule : Finset N → N) (ε : ℝ) :
    classicalACALoop A rowRule ε = Nat.rec (fun s ↦ (s, 0)) fun _ step s ↦ (by
      classical
      let s' := classicalACAStep A rowRule s
      exact if classicalACAShouldStop ε s s' then (s', 1)
        else let res := step s'; (res.1, res.2 + 1)) := rfl

@[simp, grind =] theorem classicalACALoop_zero {N M : Type*} [Fintype N] [Fintype M] [Nonempty M]
    (A : Matrix N M ℝ) (rowRule : Finset N → N) (ε : ℝ) (s : ClassicalACAState N M) :
    classicalACALoop A rowRule ε 0 s = (s, 0) := rfl

/-- Execute **classical partial-pivoting ACA** (`Repeat ... Until`) on `A : Matrix N M ℝ` with row
selection rule `rowRule` and relative tolerance `ε`, bounded by `Fintype.card N` iterations. -/
noncomputable def runClassicalACA {N M : Type*} [Fintype N] [Fintype M] [Nonempty M]
    (A : Matrix N M ℝ) (rowRule : Finset N → N) (ε : ℝ) : ClassicalACAState N M :=
  (classicalACALoop A rowRule ε (Fintype.card N) (classicalACAInit N M)).1

/-- Definitional expansion of `runClassicalACA`. -/
theorem runClassicalACA_def {N M : Type*} [Fintype N] [Fintype M] [Nonempty M]
    (A : Matrix N M ℝ) (rowRule : Finset N → N) (ε : ℝ) :
    runClassicalACA A rowRule ε =
      (classicalACALoop A rowRule ε (Fintype.card N) (classicalACAInit N M)).1 := rfl

/-- Number of `classicalACAStep` iterations executed by `runClassicalACA A rowRule ε`. -/
noncomputable def classicalACASteps {N M : Type*} [Fintype N] [Fintype M] [Nonempty M]
    (A : Matrix N M ℝ) (rowRule : Finset N → N) (ε : ℝ) : ℕ :=
  (classicalACALoop A rowRule ε (Fintype.card N) (classicalACAInit N M)).2

/-- Definitional expansion of `classicalACASteps`. -/
theorem classicalACASteps_def {N M : Type*} [Fintype N] [Fintype M] [Nonempty M]
    (A : Matrix N M ℝ) (rowRule : Finset N → N) (ε : ℝ) :
    classicalACASteps A rowRule ε =
      (classicalACALoop A rowRule ε (Fintype.card N) (classicalACAInit N M)).2 := rfl

@[simp, grind =] theorem runClassicalACA_isEmpty_left {N M : Type*} [Fintype N] [IsEmpty N]
    [Fintype M] [Nonempty M] (A : Matrix N M ℝ) (rowRule : Finset N → N) (ε : ℝ) :
    runClassicalACA A rowRule ε = classicalACAInit N M := by simp [runClassicalACA_def]

@[simp, grind =] theorem classicalACASteps_isEmpty_left {N M : Type*} [Fintype N] [IsEmpty N]
    [Fintype M] [Nonempty M] (A : Matrix N M ℝ) (rowRule : Finset N → N) (ε : ℝ) :
    classicalACASteps A rowRule ε = 0 := by simp [classicalACASteps_def]

open scoped Matrix.Norms.Frobenius in
private def classicalACAInv {N M : Type*} [Fintype N] [Fintype M] [Nonempty N] [Nonempty M]
    (A : Matrix N M ℝ) (s : ClassicalACAState N M) : Prop :=
  s.U = acaSkeletonU A s.pivotSeq s.rank ∧
  s.V = acaSkeletonV A s.pivotSeq s.rank ∧
  s.output = acaApprox A s.pivotSeq s.rank ∧
  (∀ l : Fin s.rank, acaResidual A s.pivotSeq l (s.pivots l).1 (s.pivots l).2 ≠ 0) ∧
  (∀ (l : Fin s.rank) (j : M),
    |acaResidual A s.pivotSeq l (s.pivots l).1 j| ≤
      |acaResidual A s.pivotSeq l (s.pivots l).1 (s.pivots l).2|) ∧
  s.approxNormSq = ‖s.output‖ ^ 2 ∧
  s.colSet.card = s.rank ∧
  s.rank ≤ s.rowSet.card ∧
  (∀ i ∈ s.rowSet, ∀ j : M, acaResidual A s.pivotSeq s.rank i j = 0) ∧
  (∀ j ∈ s.colSet, ∀ i : N, acaResidual A s.pivotSeq s.rank i j = 0)

private lemma classicalACAInv_init {N M : Type*} [Fintype N] [Fintype M]
    [Nonempty N] [Nonempty M] (A : Matrix N M ℝ) :
    classicalACAInv A (classicalACAInit N M) := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨by ext _ l; exact Fin.elim0 l, by ext _ l; exact Fin.elim0 l, by simp,
    fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, by simp, rfl, le_rfl,
    fun _ hi ↦ by simp at hi, fun _ hj ↦ by simp at hj⟩

private lemma classicalACAInv_snoc_skeleton {N M : Type*}
    [Nonempty N] [Nonempty M] (A : Matrix N M ℝ) {s s' : ClassicalACAState N M}
    {i_k : N} {j_k : M} {p_k : ℝ} {uTilde : N → ℝ} {vTilde : M → ℝ}
    (hs_rk : s'.rank = s.rank + 1)
    (hs_piv : ∀ l < s.rank, s'.pivotSeq l = s.pivotSeq l)
    (hs_last : s'.pivotSeq s.rank = (i_k, j_k))
    (hU : s.U = acaSkeletonU A s.pivotSeq s.rank)
    (hV : s.V = acaSkeletonV A s.pivotSeq s.rank)
    (hs_U : ∀ i (l : Fin s'.rank), s'.U i l =
      Fin.snoc (α := fun _ ↦ ℝ) (fun m ↦ s.U i m) (acaSkeletonCol p_k uTilde i) (l.cast hs_rk))
    (hs_V : ∀ j (l : Fin s'.rank), s'.V j l =
      Fin.snoc (α := fun _ ↦ ℝ) (fun m ↦ s.V j m) (acaSkeletonRow p_k vTilde j) (l.cast hs_rk))
    (huTilde : ∀ i, uTilde i = acaResidual A s.pivotSeq s.rank i j_k)
    (hvTilde : ∀ j, vTilde j = acaResidual A s.pivotSeq s.rank i_k j)
    (hp_eq : p_k = vTilde j_k) :
    s'.U = acaSkeletonU A s'.pivotSeq s'.rank ∧ s'.V = acaSkeletonV A s'.pivotSeq s'.rank := by
  have hres : ∀ l ≤ s.rank, acaResidual A s'.pivotSeq l = acaResidual A s.pivotSeq l :=
    fun l hl ↦ acaResidual_congr A fun m hm ↦ hs_piv m (lt_of_lt_of_le hm hl)
  refine ⟨?_, ?_⟩
  · ext i l; rw [hs_U i l]
    refine Fin.lastCases (motive := fun m : Fin (s.rank + 1) ↦
      Fin.snoc (α := fun _ ↦ ℝ) (fun r ↦ s.U i r) (acaSkeletonCol p_k uTilde i) m =
        acaSkeletonU A s'.pivotSeq s'.rank i (m.cast hs_rk.symm)) ?_ ?_ (l.cast hs_rk)
    · rw [Fin.snoc_last, acaSkeletonU_apply, show ((Fin.last s.rank).cast hs_rk.symm).val = s.rank
        from rfl, hs_last, hres s.rank le_rfl, hp_eq, ← hvTilde j_k,
        show (fun i' ↦ acaResidual A s.pivotSeq s.rank i' j_k) = uTilde from
          funext fun i' ↦ (huTilde i').symm]
    · intro m
      rw [Fin.snoc_castSucc, hU, acaSkeletonU_apply, acaSkeletonU_apply,
        show (m.castSucc.cast hs_rk.symm).val = m.val from rfl, hs_piv m m.isLt, hres m m.isLt.le]
  · ext j l; rw [hs_V j l]
    refine Fin.lastCases (motive := fun m : Fin (s.rank + 1) ↦
      Fin.snoc (α := fun _ ↦ ℝ) (fun r ↦ s.V j r) (acaSkeletonRow p_k vTilde j) m =
        acaSkeletonV A s'.pivotSeq s'.rank j (m.cast hs_rk.symm)) ?_ ?_ (l.cast hs_rk)
    · rw [Fin.snoc_last, acaSkeletonV_apply, show ((Fin.last s.rank).cast hs_rk.symm).val = s.rank
        from rfl, hs_last, hres s.rank le_rfl, hp_eq]
      simp only [← hvTilde]
    · intro m
      rw [Fin.snoc_castSucc, hV, acaSkeletonV_apply, acaSkeletonV_apply,
        show (m.castSucc.cast hs_rk.symm).val = m.val from rfl, hs_piv m m.isLt, hres m m.isLt.le]

private lemma fin_snoc_forall {r : ℕ} {α : Type*} (P : ℕ → α → Prop) (f : Fin r → α) (x : α)
    (hx : P r x) (hf : ∀ m : Fin r, P m (f m)) (l : Fin (r + 1)) :
    P l (Fin.snoc (α := fun _ ↦ α) f x l) := by
  refine Fin.lastCases ?_ ?_ l
  · rw [Fin.snoc_last, Fin.val_last]; exact hx
  · intro m; rw [Fin.snoc_castSucc, Fin.val_castSucc]; exact hf m

private lemma classicalACAInv_step {N M : Type*} [Fintype N] [Fintype M]
    [Nonempty N] [Nonempty M] (A : Matrix N M ℝ) (rowRule : Finset N → N)
    {s : ClassicalACAState N M} (hs : classicalACAInv A s) :
    classicalACAInv A (classicalACAStep A rowRule s) := by
  classical
  open scoped Matrix.Norms.Frobenius in
  rcases hs with ⟨hU, hV, hout, hpiv, hmax, hnorm, hcolCard, hrankRow, hrowZero, hcolZero⟩
  let i_k : N := rowRule s.rowSet
  let vTilde : M → ℝ := fun j ↦ A i_k j - ∑ l : Fin s.rank, s.U i_k l * s.V j l
  have hpiv_lt : ∀ l < s.rank, acaResidual A s.pivotSeq l (s.pivotSeq l).1 (s.pivotSeq l).2 ≠ 0 :=
    fun l hl ↦ by simpa only [ClassicalACAState.pivotSeq_coe s ⟨l, hl⟩] using hpiv ⟨l, hl⟩
  have hvTilde_eq : ∀ j : M, vTilde j = acaResidual A s.pivotSeq s.rank i_k j := fun j ↦ by
    dsimp only [vTilde]; rw [hU, hV]; exact acaResidual_row_eq_sub_sum_skeleton A hpiv_lt i_k j
  dsimp only [classicalACAStep]
  split_ifs with hv
  · refine ⟨hU, hV, hout, hpiv, hmax, hnorm, hcolCard,
      hrankRow.trans (Finset.card_le_card (Finset.subset_insert _ _)), ?_, hcolZero⟩
    intro i hi j
    rcases Finset.mem_insert.mp hi with rfl | his
    · change acaResidual A s.pivotSeq s.rank i_k j = 0; rw [← hvTilde_eq j]; exact congr_fun hv j
    · exact hrowZero i his j
  · let j_k : M := classicalACAPivotCol vTilde
    let p_k : ℝ := vTilde j_k
    let uTilde : N → ℝ := fun i ↦ A i j_k - ∑ l : Fin s.rank, s.V j_k l * s.U i l
    let u_k : N → ℝ := acaSkeletonCol p_k uTilde
    let v_k : M → ℝ := acaSkeletonRow p_k vTilde
    let s' : ClassicalACAState N M :=
      { rank := s.rank + 1, rowSet := insert i_k s.rowSet, colSet := insert j_k s.colSet,
        pivots := Fin.snoc (α := fun _ ↦ N × M) s.pivots (i_k, j_k),
        U := Matrix.of fun i ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun l ↦ s.U i l) (u_k i),
        V := Matrix.of fun j ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun l ↦ s.V j l) (v_k j),
        approxNormSq := s.approxNormSq +
          2 * (∑ l : Fin s.rank, (u_k ⬝ᵥ fun i ↦ s.U i l) * ((fun j ↦ s.V j l) ⬝ᵥ v_k)) +
          ‖WithLp.toLp 2 u_k‖ ^ 2 * ‖WithLp.toLp 2 v_k‖ ^ 2,
        lastStepNorm := ‖WithLp.toLp 2 u_k‖ * ‖WithLp.toLp 2 v_k‖ }
    change classicalACAInv A s'
    have hp_ne : p_k ≠ 0 := classicalACAPivotCol_ne_zero_of_ne_zero hv
    have huTilde_eq : ∀ i : N, uTilde i = acaResidual A s.pivotSeq s.rank i j_k := fun i ↦ by
      dsimp only [uTilde]; rw [hU, hV]; exact acaResidual_col_eq_sub_sum_skeleton A hpiv_lt i j_k
    have hpiv_snoc : ∀ l < s.rank, s'.pivotSeq l = s.pivotSeq l := fun l hl ↦ by
      have hl1 : l < s.rank + 1 := Nat.lt_succ_of_lt hl
      rw [ClassicalACAState.pivotSeq_def]; split_ifs with hlt
      · change Fin.snoc (α := fun _ ↦ N × M) s.pivots (i_k, j_k) (⟨l, hl⟩ : Fin s.rank).castSucc = _
        rw [Fin.snoc_castSucc, ← ClassicalACAState.pivotSeq_coe s ⟨l, hl⟩]
      · exact absurd hl1 hlt
    have hpiv_last : s'.pivotSeq s.rank = (i_k, j_k) := by
      have hl1 : s.rank < s.rank + 1 := Nat.lt_succ_self s.rank
      rw [ClassicalACAState.pivotSeq_def]; split_ifs with hlt
      · change Fin.snoc (α := fun _ ↦ N × M) s.pivots (i_k, j_k) (Fin.last s.rank) = _
        rw [Fin.snoc_last]
      · exact absurd hl1 hlt
    have hres_agree : ∀ l ≤ s.rank, acaResidual A s'.pivotSeq l = acaResidual A s.pivotSeq l :=
      fun l hl ↦ acaResidual_congr A fun m hm ↦ hpiv_snoc m (lt_of_lt_of_le hm hl)
    obtain ⟨hU_eq, hV_eq⟩ := classicalACAInv_snoc_skeleton A rfl hpiv_snoc hpiv_last hU hV
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) huTilde_eq hvTilde_eq rfl
    have hpiv_s' : ∀ l : Fin s'.rank,
        acaResidual A s'.pivotSeq l (s'.pivots l).1 (s'.pivots l).2 ≠ 0 := fun l ↦
      fin_snoc_forall (fun r p ↦ acaResidual A s'.pivotSeq r p.1 p.2 ≠ 0) s.pivots (i_k, j_k)
        (by rw [hres_agree s.rank le_rfl, ← hvTilde_eq j_k]; exact hp_ne)
        (fun m ↦ by rw [hres_agree m m.isLt.le]; exact hpiv m) l
    have hout_s' : s'.output = acaApprox A s'.pivotSeq s'.rank := by
      rw [ClassicalACAState.output_def, hU_eq, hV_eq]
      exact acaApprox_eq_mul_transpose_skeleton A fun l hl ↦ by
        simpa only [ClassicalACAState.pivotSeq_coe s' ⟨l, hl⟩] using hpiv_s' ⟨l, hl⟩
    have hmax_s' : ∀ (l : Fin s'.rank) (j : M),
        |acaResidual A s'.pivotSeq l (s'.pivots l).1 j| ≤
          |acaResidual A s'.pivotSeq l (s'.pivots l).1 (s'.pivots l).2| := fun l j ↦
      fin_snoc_forall
        (fun r p ↦ |acaResidual A s'.pivotSeq r p.1 j| ≤ |acaResidual A s'.pivotSeq r p.1 p.2|)
        s.pivots (i_k, j_k)
        (by rw [hres_agree s.rank le_rfl, ← hvTilde_eq j, ← hvTilde_eq j_k]
            exact abs_le_classicalACAPivotCol vTilde j)
        (fun m ↦ by rw [hres_agree m m.isLt.le]; exact hmax m j) l
    have hnorm_s' : s'.approxNormSq = ‖s'.output‖ ^ 2 := by
      let uFam : Fin (s.rank + 1) → N → ℝ :=
        fun l i ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun m ↦ s.U i m) (u_k i) l
      let vFam : Fin (s.rank + 1) → M → ℝ :=
        fun l j ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun m ↦ s.V j m) (v_k j) l
      have hout_sum : s'.output = ∑ l : Fin (s.rank + 1), vecMulVec (uFam l) (vFam l) := by
        rw [ClassicalACAState.output_def, mul_transpose_eq_sum_vecMulVec]; rfl
      have hout_prev :
          s.output = ∑ l : Fin s.rank, vecMulVec (uFam l.castSucc) (vFam l.castSucc) := by
        rw [ClassicalACAState.output_def, mul_transpose_eq_sum_vecMulVec]
        exact Finset.sum_congr rfl fun l _ ↦ by simp [uFam, vFam]
      rw [hout_sum, frobenius_norm_sum_vecMulVec_succ_sq, ← hout_prev, ← hnorm,
        show uFam (Fin.last s.rank) = u_k by ext i; simp [uFam],
        show vFam (Fin.last s.rank) = v_k by ext j; simp [vFam]]
      simp only [show ∀ l : Fin s.rank, uFam l.castSucc = fun i ↦ s.U i l from
          fun l ↦ by ext i; simp [uFam],
        show ∀ l : Fin s.rank, vFam l.castSucc = fun j ↦ s.V j l from
          fun l ↦ by ext j; simp [vFam], s']
    have hj_not_mem : j_k ∉ s.colSet := fun hj_mem ↦
      hp_ne ((hvTilde_eq j_k).trans (hcolZero j_k hj_mem i_k))
    have hi_not_mem : i_k ∉ s.rowSet := fun hi_mem ↦
      hv (funext fun j ↦ (hvTilde_eq j).trans (hrowZero i_k hi_mem j))
    have hres_succ : acaResidual A s'.pivotSeq s'.rank =
        acaStep (acaResidual A s.pivotSeq s.rank) i_k j_k := by
      change acaResidual A s'.pivotSeq (s.rank + 1) = _
      rw [acaResidual_succ, hres_agree s.rank le_rfl, hpiv_last]
    have hp_step : acaResidual A s.pivotSeq s.rank i_k j_k ≠ 0 := by rwa [← hvTilde_eq j_k]
    refine ⟨hU_eq, hV_eq, hout_s', hpiv_s', hmax_s', hnorm_s', ?_, ?_, ?_, ?_⟩
    · change (insert j_k s.colSet).card = s.rank + 1
      rw [Finset.card_insert_of_notMem hj_not_mem, hcolCard]
    · change s.rank + 1 ≤ (insert i_k s.rowSet).card
      rw [Finset.card_insert_of_notMem hi_not_mem]; exact Nat.succ_le_succ hrankRow
    · intro i hi j; rw [hres_succ]
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact acaStep_pivot_row hp_step j
      · exact acaStep_row_eq_zero_of_row_eq_zero i_k j_k (hrowZero i his) j
    · intro j hj i; rw [hres_succ]
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact acaStep_pivot_col hp_step i
      · exact acaStep_col_eq_zero_of_col_eq_zero i_k j_k (hcolZero j hjs) i

private lemma classicalACALoop_inv {N M : Type*} [Fintype N] [Fintype M]
    [Nonempty N] [Nonempty M] (A : Matrix N M ℝ) (rowRule : Finset N → N) (ε : ℝ) :
    ∀ (fuel : ℕ) {s : ClassicalACAState N M}, classicalACAInv A s →
      classicalACAInv A (classicalACALoop A rowRule ε fuel s).1 ∧
      (classicalACALoop A rowRule ε fuel s).2 ≤ fuel
  | 0, _, hs => ⟨hs, le_rfl⟩
  | fuel + 1, s, hs => by
    classical
    dsimp only [classicalACALoop]
    have hs' := classicalACAInv_step A rowRule hs
    split_ifs with hstop
    · exact ⟨hs', Nat.succ_le_succ (Nat.zero_le _)⟩
    · obtain ⟨hinv, hsteps⟩ := classicalACALoop_inv A rowRule ε fuel hs'
      exact ⟨hinv, Nat.succ_le_succ hsteps⟩

/-- **Output equivalence of `runClassicalACA` with `acaApprox`**: for
`s = runClassicalACA A rowRule ε`, `s.output = acaApprox A s.pivotSeq s.rank`, its skeleton factors
agree with `acaSkeletonU` / `acaSkeletonV`, and `s.approxNormSq = ‖s.output‖_F^2`. -/
theorem runClassicalACA_output_eq_acaApprox {N M : Type*} [Fintype N] [Fintype M]
    [Nonempty N] [Nonempty M] (A : Matrix N M ℝ) (rowRule : Finset N → N) (ε : ℝ) :
    open scoped Matrix.Norms.Frobenius in
    let s := runClassicalACA A rowRule ε
    s.output = acaApprox A s.pivotSeq s.rank ∧
      s.U = acaSkeletonU A s.pivotSeq s.rank ∧
      s.V = acaSkeletonV A s.pivotSeq s.rank ∧
      s.approxNormSq = ‖s.output‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  dsimp only [runClassicalACA]
  obtain ⟨⟨hU, hV, hout, _, _, hnorm, _, _, _, _⟩, _⟩ :=
    classicalACALoop_inv A rowRule ε (Fintype.card N) (classicalACAInv_init A)
  exact ⟨hout, hU, hV, hnorm⟩

/-- **Rank bounds for `runClassicalACA`**: `s.rank ≤ min (Fintype.card N) (Fintype.card M)` and
`s.output.rank ≤ s.rank`. -/
theorem runClassicalACA_rank_le {N M : Type*} [Fintype N] [Fintype M] [Nonempty M]
    (A : Matrix N M ℝ) (rowRule : Finset N → N) (ε : ℝ) :
    let s := runClassicalACA A rowRule ε
    s.rank ≤ min (Fintype.card N) (Fintype.card M) ∧ s.output.rank ≤ s.rank := by
  intro s; refine ⟨?_, rank_mul_transpose_le s.U s.V⟩
  rcases isEmpty_or_nonempty N with hN | hN
  · rw [show s = classicalACAInit N M from runClassicalACA_isEmpty_left A rowRule ε]
    exact Nat.zero_le _
  · dsimp only [s, runClassicalACA]
    obtain ⟨⟨_, _, _, _, _, _, hcolCard, hrankRow, _, _⟩, _⟩ :=
      classicalACALoop_inv A rowRule ε (Fintype.card N) (classicalACAInv_init A)
    exact le_min (hrankRow.trans (Finset.card_le_univ _)) (hcolCard ▸ Finset.card_le_univ _)

/-- **Partial-pivoting maximality invariant at selected columns**: every recorded pivot `(i_l, j_l)`
of `runClassicalACA A rowRule ε` is nonzero in `acaResidual A s.pivotSeq l` and maximizes
`|R_l i_l j|` across all `j : M`. -/
theorem runClassicalACA_abs_residual_row_le_abs_pivot {N M : Type*} [Fintype N] [Fintype M]
    [Nonempty N] [Nonempty M] (A : Matrix N M ℝ) (rowRule : Finset N → N) (ε : ℝ)
    (l : Fin (runClassicalACA A rowRule ε).rank) (j : M) :
    let s := runClassicalACA A rowRule ε
    acaResidual A s.pivotSeq l (s.pivots l).1 (s.pivots l).2 ≠ 0 ∧
      |acaResidual A s.pivotSeq l (s.pivots l).1 j| ≤
        |acaResidual A s.pivotSeq l (s.pivots l).1 (s.pivots l).2| := by
  dsimp only [runClassicalACA] at l ⊢
  obtain ⟨⟨_, _, _, hpiv, hmax, _, _, _, _, _⟩, _⟩ :=
    classicalACALoop_inv A rowRule ε (Fintype.card N) (classicalACAInv_init A)
  exact ⟨hpiv l, hmax l j⟩

/-- Single-step partial-pivoting maximality of `classicalACAPivotCol` on the evaluated row
`vTilde`. -/
theorem classicalACAStep_abs_residual_row_le_abs_pivot {N M : Type*} [Fintype M]
    [Nonempty M] (A : Matrix N M ℝ) (rowRule : Finset N → N) (s : ClassicalACAState N M) (j : M) :
    let i_k := rowRule s.rowSet
    let vTilde : M → ℝ := fun j' ↦ A i_k j' - ∑ l : Fin s.rank, s.U i_k l * s.V j' l
    |vTilde j| ≤ |vTilde (classicalACAPivotCol vTilde)| := by
  intro i_k vTilde; exact abs_le_classicalACAPivotCol vTilde j

/-- **Finite termination bound**: `runClassicalACA A rowRule ε` executes at most `Fintype.card N`
iterations of `classicalACAStep`. -/
theorem classicalACASteps_le_card {N M : Type*} [Fintype N] [Fintype M] [Nonempty M]
    (A : Matrix N M ℝ) (rowRule : Finset N → N) (ε : ℝ) :
    classicalACASteps A rowRule ε ≤ Fintype.card N := by
  rcases isEmpty_or_nonempty N with hN | hN
  · simp
  · rw [classicalACASteps_def]
    exact (classicalACALoop_inv A rowRule ε (Fintype.card N) (classicalACAInv_init A)).2

private lemma classicalACALoop_stops {N M : Type*} [Fintype N] [Fintype M]
    [Nonempty N] [Nonempty M] (A : Matrix N M ℝ) {rowRule : Finset N → N}
    (hrule : ∀ I : Finset N, I.card < Fintype.card N → rowRule I ∉ I) (ε : ℝ) :
    ∀ {fuel : ℕ} {s : ClassicalACAState N M},
      1 ≤ fuel → Fintype.card N ≤ s.rowSet.card + fuel →
      let out := (classicalACALoop A rowRule ε fuel s).1
      (0 < out.rank ∧ out.lastStepNorm ≤ ε * Real.sqrt out.approxNormSq) ∨
        out.rowSet.card = Fintype.card N ∨ out.colSet.card = Fintype.card M
  | 0, _, h1, _ => absurd h1 (Nat.not_succ_le_zero 0)
  | fuel + 1, s, _, hcard => by
    classical
    dsimp only [classicalACALoop]
    let s' := classicalACAStep A rowRule s
    have hgrow : Fintype.card N ≤ s'.rowSet.card + fuel := by
      by_cases hlt : s.rowSet.card < Fintype.card N
      · have hrs : s'.rowSet = insert (rowRule s.rowSet) s.rowSet := by
          dsimp only [s', classicalACAStep]; split_ifs <;> rfl
        rw [hrs, Finset.card_insert_of_notMem (hrule s.rowSet hlt)]; omega
      · have hsub : s.rowSet ⊆ s'.rowSet := by
          dsimp only [s', classicalACAStep]; split_ifs <;> exact Finset.subset_insert _ _
        have hle := Finset.card_le_card hsub; omega
    split_ifs with hstop
    · rcases hstop with ⟨hrk, htol⟩ | hrow | hcol
      · exact Or.inl ⟨lt_of_le_of_lt (Nat.zero_le _) hrk, htol⟩
      · exact Or.inr (Or.inl (le_antisymm s'.rowSet.card_le_univ hrow))
      · exact Or.inr (Or.inr (le_antisymm s'.colSet.card_le_univ hcol))
    · rcases Nat.eq_zero_or_pos fuel with rfl | hpos
      · exact False.elim (hstop (Or.inr (Or.inl (by simpa using hgrow))))
      · exact classicalACALoop_stops A hrule ε hpos hgrow

/-- **Exact termination postcondition of classical ACA**: when `rowRule` selects unvisited rows
(`∀ I, I.card < Fintype.card N → rowRule I ∉ I`), `runClassicalACA A rowRule ε` terminates within
`Fintype.card N` steps satisfying the stopping criterion. -/
theorem runClassicalACA_stops {N M : Type*} [Fintype N] [Fintype M] [Nonempty M]
    (A : Matrix N M ℝ) {rowRule : Finset N → N}
    (hrule : ∀ I : Finset N, I.card < Fintype.card N → rowRule I ∉ I) (ε : ℝ) :
    let s := runClassicalACA A rowRule ε
    (0 < s.rank ∧ s.lastStepNorm ≤ ε * Real.sqrt s.approxNormSq) ∨
      s.rowSet.card = Fintype.card N ∨ s.colSet.card = Fintype.card M := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact Or.inr (Or.inl (by simp [Fintype.card_eq_zero]))
  · dsimp only [runClassicalACA]
    exact classicalACALoop_stops A hrule ε Fintype.card_pos (by simp)

/-- **Exact full-matrix recovery under negative tolerance**: for any `ε < 0` with an unvisited-row
selection rule `hrule`, `(runClassicalACA A rowRule ε).output = A`. -/
theorem runClassicalACA_output_eq_self_of_neg_tol {N M : Type*} [Fintype N] [Fintype M]
    [Nonempty M] (A : Matrix N M ℝ) {rowRule : Finset N → N}
    (hrule : ∀ I : Finset N, I.card < Fintype.card N → rowRule I ∉ I) {ε : ℝ} (hε : ε < 0) :
    (runClassicalACA A rowRule ε).output = A := by
  rcases isEmpty_or_nonempty N with hN | hN
  · ext i; exact isEmptyElim i
  · open scoped Matrix.Norms.Frobenius in
    have hstop := runClassicalACA_stops A hrule ε
    dsimp only [runClassicalACA] at hstop ⊢
    let s := (classicalACALoop A rowRule ε (Fintype.card N) (classicalACAInit N M)).1
    change s.output = A
    change (0 < s.rank ∧ s.lastStepNorm ≤ ε * Real.sqrt s.approxNormSq) ∨
      s.rowSet.card = Fintype.card N ∨ s.colSet.card = Fintype.card M at hstop
    obtain ⟨⟨_, _, hout, hpiv, _, hnorm, _, _, hrowZero, hcolZero⟩, _⟩ :=
      classicalACALoop_inv A rowRule ε (Fintype.card N) (classicalACAInv_init A)
    rcases hstop with ⟨hrk, htol⟩ | hrow | hcol
    · have hstep_nn : 0 ≤ s.lastStepNorm := by
        suffices ∀ (fuel : ℕ) (st : ClassicalACAState N M),
            0 ≤ st.lastStepNorm → 0 ≤ (classicalACALoop A rowRule ε fuel st).1.lastStepNorm from
          this (Fintype.card N) (classicalACAInit N M) le_rfl
        intro fuel; induction fuel with
        | zero => intro _ hst; exact hst
        | succ _ ih =>
          intro st _
          classical
          dsimp only [classicalACALoop]
          have hst' : 0 ≤ (classicalACAStep A rowRule st).lastStepNorm := by
            dsimp only [classicalACAStep]
            split_ifs <;> [exact le_rfl; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)]
          split_ifs <;> [exact hst'; exact ih _ hst']
      rcases eq_or_lt_of_le (Real.sqrt_nonneg s.approxNormSq) with hsq0 | hsq_pos
      · have hsq_eq : s.approxNormSq = 0 := by
          nlinarith [Real.sq_sqrt (by rw [hnorm]; exact sq_nonneg _ : 0 ≤ s.approxNormSq)]
        have hout0 : s.output = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hnorm ▸ hsq_eq))
        let l₀ : Fin s.rank := ⟨0, hrk⟩
        have hp0 : A (s.pivots l₀).1 (s.pivots l₀).2 ≠ 0 := by simpa [l₀] using hpiv l₀
        have hpiv_lt : ∀ l < s.rank,
            acaResidual A s.pivotSeq l (s.pivotSeq l).1 (s.pivotSeq l).2 ≠ 0 :=
          fun l hl ↦ by simpa only [ClassicalACAState.pivotSeq_coe s ⟨l, hl⟩] using hpiv ⟨l, hl⟩
        have hinterp : s.output (s.pivots l₀).1 (s.pivots l₀).2 =
            A (s.pivots l₀).1 (s.pivots l₀).2 := by
          have hp0_eq : s.pivotSeq 0 = s.pivots l₀ := ClassicalACAState.pivotSeq_coe s l₀
          change s.output (s.pivots l₀).1 (s.pivots l₀).2 = _
          rw [hout, ← hp0_eq]; exact acaApprox_row_eq hpiv_lt hrk (s.pivotSeq 0).2
        rw [hout0, Matrix.zero_apply] at hinterp
        exact absurd hinterp.symm hp0
      · linarith [mul_neg_of_neg_of_pos hε hsq_pos]
    · have huniv : s.rowSet = Finset.univ := Finset.eq_univ_of_card s.rowSet hrow
      have hres0 : acaResidual A s.pivotSeq s.rank = 0 :=
        ext fun i j ↦ hrowZero i (huniv.symm ▸ Finset.mem_univ i) j
      rw [hout, acaApprox_def, hres0, sub_zero]
    · have huniv : s.colSet = Finset.univ := Finset.eq_univ_of_card s.colSet hcol
      have hres0 : acaResidual A s.pivotSeq s.rank = 0 :=
        ext fun i j ↦ hcolZero j (huniv.symm ▸ Finset.mem_univ j) i
      rw [hout, acaApprox_def, hres0, sub_zero]

/-- **Concrete `2 × 2` witness for `ClassicalACAState` and `runClassicalACA`**: on the full-rank
non-diagonal real matrix `A = ![![1, 2], ![3, 5]]` with sequential unvisited-row selection and
`ε = -1`, `runClassicalACA` terminates in at most `2` steps with `s.rank = 2` and `s.output = A`. -/
theorem runClassicalACA_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![3, 5]]
    let rowRule : Finset (Fin 2) → Fin 2 := fun I ↦ if (0 : Fin 2) ∈ I then 1 else 0
    let s := runClassicalACA A rowRule (-1)
    s.output = A ∧ s.rank = 2 ∧ classicalACASteps A rowRule (-1) ≤ 2 := by
  intro A rowRule s
  have hrule : ∀ I : Finset (Fin 2), I.card < Fintype.card (Fin 2) → rowRule I ∉ I := by
    intro I hI; dsimp only [rowRule]; split_ifs with h0
    · intro h1
      have hsub : Finset.univ ⊆ I := fun x _ ↦ by fin_cases x <;> [exact h0; exact h1]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hcard; rw [Fintype.card_fin] at hI; omega
    · exact h0
  have hout : s.output = A := runClassicalACA_output_eq_self_of_neg_tol A hrule (by norm_num)
  have hdet : A.det ≠ 0 := by rw [Matrix.det_fin_two]; norm_num [A]
  have hA_rk : A.rank = 2 := (rank_of_det_ne_zero hdet).trans (Fintype.card_fin 2)
  obtain ⟨hrk_le, hout_rk_le⟩ := runClassicalACA_rank_le A rowRule (-1)
  have hge : 2 ≤ s.rank := calc
    2 = A.rank := hA_rk.symm
    _ = s.output.rank := by rw [hout]
    _ ≤ s.rank := hout_rk_le
  have hle : s.rank ≤ 2 := by simpa using hrk_le
  exact ⟨hout, by omega, by simpa using classicalACASteps_le_card A rowRule (-1)⟩

end ClassicalACA


end Papers.arxiv_2502_03886
