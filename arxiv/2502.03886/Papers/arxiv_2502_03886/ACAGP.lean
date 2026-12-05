module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladislav A. Yastrebov and Camille Noûs, "Adaptive Cross Approximation with a Geometrical Pivot
Choice: ACA-GP Method", arXiv:2502.03886 (v1, 2025-02-06), https://arxiv.org/abs/2502.03886.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2502_03886.ClassicalACA
public import Papers.arxiv_2502_03886.PivotSelection

import TauCeti.Analysis.Matrix.Frobenius

/-!
# End-to-End ACA-GP Algorithm and Superiority Witness (`arXiv:2502.03886`)

This module formalizes the complete Adaptive Cross Approximation with Geometrical Pivots (ACA-GP)
algorithm (Algorithm 5) and a concrete separated planar Green-matrix
superiority witness over classical partial-pivoting ACA from Sections 2.5 and 3.1 of Vladislav A.
Yastrebov and Camille Noûs, *Adaptive Cross Approximation with a Geometrical Pivot Choice:
ACA-GP Method* (`arXiv:2502.03886v1`), inside `namespace Papers.arxiv_2502_03886`.

## Main declarations

* `ACAGPConfig`, `ACAGPState`, `ACAGPState.output`, `ACAGPState.pivotSeq`,
  `acagpZeroState`, `acagpInit`, `acagpSelectPivot`, `acagpStep`, `acagpShouldStop`,
  `acagpLoop`, `runACAGP`.
* `acagpSelectPivot_mem`, `runACAGP_output_eq_acaApprox`, `runACAGP_rank_le`,
  `runACAGP_pivot_tol_bound`, `runACAGP_interpolates_pivots`.
* `acagpWitnessX`, `acagpWitnessY`, `exists_admissible_greenMatrix_runACAGP_lt_runClassicalACA`.

## Source correspondence

* `arxiv_article.tex`, Section 2.5 (`\label{alg:acagp}`, lines
  601–673) and Section 3.1 (lines 744–746): `ACAGPConfig`, `ACAGPState`, `acagpInit`,
  `acagpSelectPivot`, `acagpStep`, `acagpShouldStop`, `acagpLoop`, `runACAGP`,
  `runACAGP_output_eq_acaApprox`, `runACAGP_rank_le`, `runACAGP_pivot_tol_bound`,
  `runACAGP_interpolates_pivots`, `exists_admissible_greenMatrix_runACAGP_lt_runClassicalACA`.

## Formalization Notes

* **Section 2.5, `\label{alg:acagp}` (lines 613–614, 638) and line 659 (`\sqrt{p_k}` vs
  `\sqrt{|p_k|}`)**: `acagpInit` and `acagpStep` normalize skeleton factors via `acaSkeletonCol`
  and `acaSkeletonRow` using `Real.sqrt |p_r|` as in lines 337–338, so negative higher-rank pivots
  are handled cleanly over `ℝ`.
-/

@[expose] public section

namespace Papers.arxiv_2502_03886

open Matrix EuclideanGeometry

section ACAGPAlgorithm

/-- Algorithmic configuration parameters for **ACA-GP** (Algorithm 5): target stopping tolerance
`eps`, maximal rank `kMax`, pivot cutoff tolerance `epsP`, central subset fraction `epsR`,
central-subset rank offset `delta`, diameter bounds `diamX` and `diamY`, rank-2 circle switch
`useCircleRank2`, and trial-row selector `trialRow` on nonempty candidate row sets. -/
@[ext]
structure ACAGPConfig (N : Type*) where
  /-- Global relative Frobenius stopping tolerance `ε`. -/
  eps : ℝ
  /-- Maximal allowed approximation rank `k_max`. -/
  kMax : ℕ
  /-- Pivot magnitude cutoff threshold `ε_p`. -/
  epsP : ℝ
  /-- Initial central-subset diameter fraction `ε_r`. -/
  epsR : ℝ
  /-- Central-subset cardinality offset `Δ`. -/
  delta : ℕ
  /-- Diameter bound `diam(X)` for central-subset selection in cloud `X`. -/
  diamX : ℝ
  /-- Diameter bound `diam(Y)` for central-subset selection in cloud `Y`. -/
  diamY : ℝ
  /-- Whether rank `k = 2` uses the circle-proximity selector (`true`) or higher-rank rook
  pivoting (`false`). -/
  useCircleRank2 : Bool
  /-- Rule choosing a trial row `i_t ∈ S` from any nonempty finite candidate set `S`. -/
  trialRow : ∀ S : Finset N, S.Nonempty → N
  /-- Proof that `trialRow S hS ∈ S` for every nonempty finite candidate set `S`. -/
  trialRow_mem : ∀ (S : Finset N) (hS : S.Nonempty), trialRow S hS ∈ S

/-- Algorithmic state of **ACA-GP** on an `N × M` real interaction matrix. -/
@[ext]
structure ACAGPState (N M : Type*) where
  /-- Current approximation rank `r` (number of accumulated outer-product skeleton terms). -/
  rank : ℕ
  /-- Set `I` of all selected pivot row indices. -/
  rowSet : Finset N
  /-- Set `J` of all selected pivot column indices. -/
  colSet : Finset M
  /-- Remaining central row candidate set `I_c`. -/
  centralRows : Finset N
  /-- Remaining central column candidate set `J_c`. -/
  centralCols : Finset M
  /-- Recorded `(row, col)` pivot pairs for the `rank` accumulated terms. -/
  pivots : Fin rank → N × M
  /-- Accumulated column skeleton factor `U : Matrix N (Fin rank) ℝ`. -/
  U : Matrix N (Fin rank) ℝ
  /-- Accumulated row skeleton factor `V : Matrix M (Fin rank) ℝ`. -/
  V : Matrix M (Fin rank) ℝ
  /-- Bebendorf accumulator for `‖U * Vᵀ‖_F^2`. -/
  approxNormSq : ℝ
  /-- Frobenius norm `‖u_k‖_2 * ‖v_k‖_2` of the most recently added rank-one term. -/
  lastStepNorm : ℝ
  /-- Flag recording early termination triggered when `|p_r| < ε_p` or `p_r = 0` or exhausted
  candidates. -/
  haltedByPivotTol : Bool

/-- Dense low-rank matrix `s.U * s.Vᵀ` represented by `s : ACAGPState N M`. -/
def ACAGPState.output {N M : Type*} (s : ACAGPState N M) : Matrix N M ℝ :=
  s.U * s.Vᵀ

/-- Definitional expansion of `ACAGPState.output`. -/
lemma ACAGPState.output_def {N M : Type*} (s : ACAGPState N M) :
    s.output = s.U * s.Vᵀ := rfl

@[simp, grind =]
lemma ACAGPState.output_apply {N M : Type*} (s : ACAGPState N M) (i : N) (j : M) :
    s.output i j = ∑ l : Fin s.rank, s.U i l * s.V j l := by
  simp [ACAGPState.output_def, Matrix.mul_apply]

/-- Total pivot stream `ℕ → N × M` extending `s.pivots : Fin s.rank → N × M`. -/
noncomputable def ACAGPState.pivotSeq {N M : Type*} [Nonempty N] [Nonempty M]
    (s : ACAGPState N M) : ℕ → N × M :=
  fun l ↦ if hl : l < s.rank then s.pivots ⟨l, hl⟩ else
    (Classical.arbitrary N, Classical.arbitrary M)

/-- Definitional expansion of `ACAGPState.pivotSeq`. -/
lemma ACAGPState.pivotSeq_def {N M : Type*} [Nonempty N] [Nonempty M]
    (s : ACAGPState N M) (l : ℕ) :
    s.pivotSeq l = if hl : l < s.rank then s.pivots ⟨l, hl⟩ else
      (Classical.arbitrary N, Classical.arbitrary M) := rfl

@[simp, grind =]
lemma ACAGPState.pivotSeq_coe {N M : Type*} [Nonempty N] [Nonempty M]
    (s : ACAGPState N M) (l : Fin s.rank) :
    s.pivotSeq l = s.pivots l := by
  simp [ACAGPState.pivotSeq_def, l.isLt]

/-- Rank-0 fallback state used when `kMax = 0` or the initial first pivot fails the cutoff check
`|p₁| < ε_p` / `p₁ = 0`. -/
def acagpZeroState (N M : Type*) (halted : Bool) : ACAGPState N M :=
  { rank := 0, rowSet := ∅, colSet := ∅, centralRows := ∅, centralCols := ∅,
    pivots := Fin.elim0, U := 0, V := 0, approxNormSq := 0, lastStepNorm := 0,
    haltedByPivotTol := halted }

/-- Definitional expansion of `acagpZeroState`. -/
lemma acagpZeroState_def (N M : Type*) (halted : Bool) :
    acagpZeroState N M halted =
      { rank := 0, rowSet := ∅, colSet := ∅, centralRows := ∅, centralCols := ∅,
        pivots := Fin.elim0, U := 0, V := 0, approxNormSq := 0, lastStepNorm := 0,
        haltedByPivotTol := halted } := rfl

@[simp, grind =]
lemma acagpZeroState_rank (N M : Type*) (halted : Bool) :
    (acagpZeroState N M halted).rank = 0 := rfl

@[simp, grind =]
lemma acagpZeroState_output (N M : Type*) (halted : Bool) :
    (acagpZeroState N M halted).output = 0 := by
  ext i j; rw [ACAGPState.output_apply]; exact Fin.sum_univ_zero _

/-- Step 1 initialization of **ACA-GP**: selects `(i₁, j₁)` via half-space barycenter proximity,
evaluates `p₁ = κ (x i₁) (y j₁)`, halts with rank `0` if `kMax = 0` or `p₁ = 0` or `|p₁| < epsP`,
and otherwise builds `u¹, v¹`, initializes `approxNormSq = ‖u¹‖² * ‖v¹‖²`, and constructs central
subsets `I_c` and `J_c` excluding `i₁` and `j₁`. -/
noncomputable def acagpInit {N M : Type*} [Fintype N] [Fintype M] [Nonempty N] [Nonempty M]
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (cfg : ACAGPConfig N) : ACAGPState N M := by
  classical
  exact if cfg.kMax = 0 then
    acagpZeroState N M false
  else
    let i₁ : N := selectFirstPivotRow x y
    let j₁ : M := selectFirstPivotCol x y
    let p₁ : ℝ := κ (x i₁) (y j₁)
    if p₁ = 0 ∨ |p₁| < cfg.epsP then
      acagpZeroState N M true
    else
      let u₁ : N → ℝ := acaSkeletonCol p₁ (fun i ↦ κ (x i) (y j₁))
      let v₁ : M → ℝ := acaSkeletonRow p₁ (fun j ↦ κ (x i₁) (y j))
      let normProd : ℝ := ‖WithLp.toLp 2 u₁‖ * ‖WithLp.toLp 2 v₁‖
      let I_c_full := selectCentralSubset x i₁ cfg.diamX cfg.epsR
        (min (cfg.kMax + cfg.delta) (Fintype.card N))
      let J_c_full := selectCentralSubset y j₁ cfg.diamY cfg.epsR
        (min (cfg.kMax + cfg.delta) (Fintype.card M))
      { rank := 1
        rowSet := {i₁}
        colSet := {j₁}
        centralRows := I_c_full.erase i₁
        centralCols := J_c_full.erase j₁
        pivots := fun _ ↦ (i₁, j₁)
        U := Matrix.of fun i _ ↦ u₁ i
        V := Matrix.of fun j _ ↦ v₁ j
        approxNormSq := ‖WithLp.toLp 2 u₁‖ ^ 2 * ‖WithLp.toLp 2 v₁‖ ^ 2
        lastStepNorm := normProd
        haltedByPivotTol := false }

/-- Definitional expansion of `acagpInit`. -/
lemma acagpInit_def {N M : Type*} [Fintype N] [Fintype M] [Nonempty N] [Nonempty M]
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (cfg : ACAGPConfig N) :
    acagpInit x y κ cfg = (by
      classical
      exact if cfg.kMax = 0 then
        acagpZeroState N M false
      else
        let i₁ : N := selectFirstPivotRow x y
        let j₁ : M := selectFirstPivotCol x y
        let p₁ : ℝ := κ (x i₁) (y j₁)
        if p₁ = 0 ∨ |p₁| < cfg.epsP then
          acagpZeroState N M true
        else
          let u₁ : N → ℝ := acaSkeletonCol p₁ (fun i ↦ κ (x i) (y j₁))
          let v₁ : M → ℝ := acaSkeletonRow p₁ (fun j ↦ κ (x i₁) (y j))
          let normProd : ℝ := ‖WithLp.toLp 2 u₁‖ * ‖WithLp.toLp 2 v₁‖
          let I_c_full := selectCentralSubset x i₁ cfg.diamX cfg.epsR
            (min (cfg.kMax + cfg.delta) (Fintype.card N))
          let J_c_full := selectCentralSubset y j₁ cfg.diamY cfg.epsR
            (min (cfg.kMax + cfg.delta) (Fintype.card M))
          { rank := 1
            rowSet := {i₁}
            colSet := {j₁}
            centralRows := I_c_full.erase i₁
            centralCols := J_c_full.erase j₁
            pivots := fun _ ↦ (i₁, j₁)
            U := Matrix.of fun i _ ↦ u₁ i
            V := Matrix.of fun j _ ↦ v₁ j
            approxNormSq := ‖WithLp.toLp 2 u₁‖ ^ 2 * ‖WithLp.toLp 2 v₁‖ ^ 2
            lastStepNorm := normProd
            haltedByPivotTol := false }) := rfl

/-- Pivot selector for the `r = s.rank + 1` iteration of **ACA-GP** over nonempty remaining
candidate sets `I_cand` and `J_cand`:
* at `s.rank = 1` (`r = 2`), uses `selectRank2Col` when `cfg.useCircleRank2` holds and the triple
  `![x i₁, y j₁, x i₂]` is affinely independent, otherwise uses `selectHigherRankPivot`;
* at `s.rank = 2` (`r = 3`), uses `selectRank3Pivot` when `![x i₁, y j₁, x i₂]` is affinely
  independent, otherwise uses `selectHigherRankPivot`;
* at `s.rank ≥ 3` (`r ≥ 4`), uses `selectHigherRankPivot`. -/
noncomputable def acagpSelectPivot {N M : Type*}
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (cfg : ACAGPConfig N) (s : ACAGPState N M)
    (I_cand : Finset N) (hI : I_cand.Nonempty) (J_cand : Finset M) (hJ : J_cand.Nonempty) :
    N × M := by
  classical
  let A : Matrix N M ℝ := Matrix.of fun i j ↦ κ (x i) (y j)
  let R_cur : Matrix N M ℝ := Matrix.of fun i j ↦ A i j - ∑ l : Fin s.rank, s.U i l * s.V j l
  exact if hr1 : s.rank = 1 then
    let p₁ := s.pivots ⟨0, by omega⟩
    let i₂ := cfg.trialRow I_cand hI
    if h_ind : cfg.useCircleRank2 = true ∧ AffineIndependent ℝ ![x p₁.1, y p₁.2, x i₂] then
      (i₂, selectRank2Col A x y p₁.1 i₂ p₁.2 h_ind.2 J_cand hJ)
    else
      selectHigherRankPivot R_cur i₂ I_cand hI J_cand hJ
  else if hr2 : s.rank = 2 then
    let p₁ := s.pivots ⟨0, by omega⟩
    let p₂ := s.pivots ⟨1, by omega⟩
    if h_ind : AffineIndependent ℝ ![x p₁.1, y p₁.2, x p₂.1] then
      selectRank3Pivot R_cur x y p₁.1 p₂.1 p₁.2 h_ind I_cand hI J_cand hJ
    else
      let i_t := cfg.trialRow I_cand hI
      selectHigherRankPivot R_cur i_t I_cand hI J_cand hJ
  else
    let i_t := cfg.trialRow I_cand hI
    selectHigherRankPivot R_cur i_t I_cand hI J_cand hJ

/-- Definitional unfolding of `acagpSelectPivot`. -/
lemma acagpSelectPivot_def {N M : Type*}
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (cfg : ACAGPConfig N) (s : ACAGPState N M)
    (I_cand : Finset N) (hI : I_cand.Nonempty) (J_cand : Finset M) (hJ : J_cand.Nonempty) :
    acagpSelectPivot x y κ cfg s I_cand hI J_cand hJ = (by
      classical
      let A : Matrix N M ℝ := Matrix.of fun i j ↦ κ (x i) (y j)
      let R_cur : Matrix N M ℝ :=
        Matrix.of fun i j ↦ A i j - ∑ l : Fin s.rank, s.U i l * s.V j l
      exact if hr1 : s.rank = 1 then
        let p₁ := s.pivots ⟨0, by omega⟩
        let i₂ := cfg.trialRow I_cand hI
        if h_ind : cfg.useCircleRank2 = true ∧ AffineIndependent ℝ ![x p₁.1, y p₁.2, x i₂] then
          (i₂, selectRank2Col A x y p₁.1 i₂ p₁.2 h_ind.2 J_cand hJ)
        else
          selectHigherRankPivot R_cur i₂ I_cand hI J_cand hJ
      else if hr2 : s.rank = 2 then
        let p₁ := s.pivots ⟨0, by omega⟩
        let p₂ := s.pivots ⟨1, by omega⟩
        if h_ind : AffineIndependent ℝ ![x p₁.1, y p₁.2, x p₂.1] then
          selectRank3Pivot R_cur x y p₁.1 p₂.1 p₁.2 h_ind I_cand hI J_cand hJ
        else
          let i_t := cfg.trialRow I_cand hI
          selectHigherRankPivot R_cur i_t I_cand hI J_cand hJ
      else
        let i_t := cfg.trialRow I_cand hI
        selectHigherRankPivot R_cur i_t I_cand hI J_cand hJ) := rfl

/-- Any pivot selected by `acagpSelectPivot` has row component in `I_cand` and column component in
`J_cand`. -/
theorem acagpSelectPivot_mem {N M : Type*}
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (cfg : ACAGPConfig N) (s : ACAGPState N M)
    (I_cand : Finset N) (hI : I_cand.Nonempty) (J_cand : Finset M) (hJ : J_cand.Nonempty) :
    let p := acagpSelectPivot x y κ cfg s I_cand hI J_cand hJ
    p.1 ∈ I_cand ∧ p.2 ∈ J_cand := by
  classical
  rw [acagpSelectPivot_def]
  dsimp only
  split_ifs with hr1 h_ind1 hr2 h_ind2
  · exact ⟨cfg.trialRow_mem I_cand hI, selectRank2Col_mem _ _ _ _ _ _ _ J_cand hJ⟩
  · exact selectHigherRankPivot_mem _ _ I_cand hI J_cand hJ
  · exact selectRank3Pivot_mem _ _ _ _ _ _ _ I_cand hI J_cand hJ
  · exact selectHigherRankPivot_mem _ _ I_cand hI J_cand hJ
  · exact selectHigherRankPivot_mem _ _ I_cand hI J_cand hJ

/-- One main-loop iteration of **ACA-GP** (Algorithm 5, lines 620–643): forms candidate sets
`I_cand` (preferring `s.centralRows` and falling back to `univ \ s.rowSet` only if empty) and
`J_cand` (preferring `s.centralCols` and falling back to `univ \ s.colSet` only if empty); if
either candidate set is empty, or if the evaluated residual pivot `p_r` satisfies `p_r = 0 ∨ |p_r| <
cfg.epsP`, marks `haltedByPivotTol := true`; otherwise computes `ũ^r, ṽ^r` by iterative
subtraction, scales `u^r, v^r` via `acaSkeletonCol` and `acaSkeletonRow`, appends to `U, V`, and
updates `lastStepNorm` and Bebendorf's `approxNormSq`. -/
noncomputable def acagpStep {N M : Type*} [Fintype N] [Fintype M]
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (cfg : ACAGPConfig N) (s : ACAGPState N M) : ACAGPState N M := by
  classical
  let I_cand : Finset N :=
    if s.centralRows.Nonempty then s.centralRows else Finset.univ \ s.rowSet
  let J_cand : Finset M :=
    if s.centralCols.Nonempty then s.centralCols else Finset.univ \ s.colSet
  exact if hcand : I_cand.Nonempty ∧ J_cand.Nonempty then
    let p_r_idx := acagpSelectPivot x y κ cfg s I_cand hcand.1 J_cand hcand.2
    let i_r := p_r_idx.1
    let j_r := p_r_idx.2
    let centralRows' := s.centralRows.erase i_r
    let centralCols' := s.centralCols.erase j_r
    let rowSet' := insert i_r s.rowSet
    let colSet' := insert j_r s.colSet
    let p_r : ℝ := κ (x i_r) (y j_r) - ∑ l : Fin s.rank, s.U i_r l * s.V j_r l
    if p_r = 0 ∨ |p_r| < cfg.epsP then
      { rank := s.rank
        rowSet := s.rowSet
        colSet := s.colSet
        centralRows := s.centralRows
        centralCols := s.centralCols
        pivots := s.pivots
        U := s.U
        V := s.V
        approxNormSq := s.approxNormSq
        lastStepNorm := s.lastStepNorm
        haltedByPivotTol := true }
    else
      let uTilde : N → ℝ := fun i ↦ κ (x i) (y j_r) - ∑ l : Fin s.rank, s.V j_r l * s.U i l
      let vTilde : M → ℝ := fun j ↦ κ (x i_r) (y j) - ∑ l : Fin s.rank, s.U i_r l * s.V j l
      let u_r : N → ℝ := acaSkeletonCol p_r uTilde
      let v_r : M → ℝ := acaSkeletonRow p_r vTilde
      let crossSum : ℝ :=
        ∑ l : Fin s.rank, (u_r ⬝ᵥ fun i ↦ s.U i l) * ((fun j ↦ s.V j l) ⬝ᵥ v_r)
      { rank := s.rank + 1
        rowSet := rowSet'
        colSet := colSet'
        centralRows := centralRows'
        centralCols := centralCols'
        pivots := Fin.snoc (α := fun _ ↦ N × M) s.pivots (i_r, j_r)
        U := Matrix.of fun i ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun l ↦ s.U i l) (u_r i)
        V := Matrix.of fun j ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun l ↦ s.V j l) (v_r j)
        approxNormSq :=
          s.approxNormSq + 2 * crossSum + ‖WithLp.toLp 2 u_r‖ ^ 2 * ‖WithLp.toLp 2 v_r‖ ^ 2
        lastStepNorm := ‖WithLp.toLp 2 u_r‖ * ‖WithLp.toLp 2 v_r‖
        haltedByPivotTol := false }
  else
    { rank := s.rank
      rowSet := s.rowSet
      colSet := s.colSet
      centralRows := s.centralRows
      centralCols := s.centralCols
      pivots := s.pivots
      U := s.U
      V := s.V
      approxNormSq := s.approxNormSq
      lastStepNorm := s.lastStepNorm
      haltedByPivotTol := true }

/-- Definitional expansion of `acagpStep`. -/
lemma acagpStep_def {N M : Type*} [Fintype N] [Fintype M]
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (cfg : ACAGPConfig N) (s : ACAGPState N M) :
    acagpStep x y κ cfg s = (by
      classical
      let I_cand : Finset N :=
        if s.centralRows.Nonempty then s.centralRows else Finset.univ \ s.rowSet
      let J_cand : Finset M :=
        if s.centralCols.Nonempty then s.centralCols else Finset.univ \ s.colSet
      exact if hcand : I_cand.Nonempty ∧ J_cand.Nonempty then
        let p_r_idx := acagpSelectPivot x y κ cfg s I_cand hcand.1 J_cand hcand.2
        let i_r := p_r_idx.1
        let j_r := p_r_idx.2
        let centralRows' := s.centralRows.erase i_r
        let centralCols' := s.centralCols.erase j_r
        let rowSet' := insert i_r s.rowSet
        let colSet' := insert j_r s.colSet
        let p_r : ℝ := κ (x i_r) (y j_r) - ∑ l : Fin s.rank, s.U i_r l * s.V j_r l
        if p_r = 0 ∨ |p_r| < cfg.epsP then
          { rank := s.rank
            rowSet := s.rowSet
            colSet := s.colSet
            centralRows := s.centralRows
            centralCols := s.centralCols
            pivots := s.pivots
            U := s.U
            V := s.V
            approxNormSq := s.approxNormSq
            lastStepNorm := s.lastStepNorm
            haltedByPivotTol := true }
        else
          let uTilde : N → ℝ := fun i ↦ κ (x i) (y j_r) - ∑ l : Fin s.rank, s.V j_r l * s.U i l
          let vTilde : M → ℝ := fun j ↦ κ (x i_r) (y j) - ∑ l : Fin s.rank, s.U i_r l * s.V j l
          let u_r : N → ℝ := acaSkeletonCol p_r uTilde
          let v_r : M → ℝ := acaSkeletonRow p_r vTilde
          let crossSum : ℝ :=
            ∑ l : Fin s.rank, (u_r ⬝ᵥ fun i ↦ s.U i l) * ((fun j ↦ s.V j l) ⬝ᵥ v_r)
          { rank := s.rank + 1
            rowSet := rowSet'
            colSet := colSet'
            centralRows := centralRows'
            centralCols := centralCols'
            pivots := Fin.snoc (α := fun _ ↦ N × M) s.pivots (i_r, j_r)
            U := Matrix.of fun i ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun l ↦ s.U i l) (u_r i)
            V := Matrix.of fun j ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun l ↦ s.V j l) (v_r j)
            approxNormSq :=
              s.approxNormSq + 2 * crossSum + ‖WithLp.toLp 2 u_r‖ ^ 2 * ‖WithLp.toLp 2 v_r‖ ^ 2
            lastStepNorm := ‖WithLp.toLp 2 u_r‖ * ‖WithLp.toLp 2 v_r‖
            haltedByPivotTol := false }
      else
        { rank := s.rank
          rowSet := s.rowSet
          colSet := s.colSet
          centralRows := s.centralRows
          centralCols := s.centralCols
          pivots := s.pivots
          U := s.U
          V := s.V
          approxNormSq := s.approxNormSq
          lastStepNorm := s.lastStepNorm
          haltedByPivotTol := true }) := rfl

/-- Stopping condition for the **ACA-GP** main loop (Algorithm 5, line 644 plus early pivot
cutoff): halts when `s.haltedByPivotTol`, or `s.lastStepNorm ≤ cfg.eps * Real.sqrt s.approxNormSq`,
or `Fintype.card M ≤ s.colSet.card`, or `Fintype.card N ≤ s.rowSet.card`, or
`cfg.kMax ≤ s.rank`. -/
def acagpShouldStop {N M : Type*} [Fintype N] [Fintype M]
    (cfg : ACAGPConfig N) (s : ACAGPState N M) : Prop :=
  s.haltedByPivotTol = true ∨
    s.lastStepNorm ≤ cfg.eps * Real.sqrt s.approxNormSq ∨
    Fintype.card M ≤ s.colSet.card ∨
    Fintype.card N ≤ s.rowSet.card ∨
    cfg.kMax ≤ s.rank

/-- Definitional expansion of `acagpShouldStop`. -/
lemma acagpShouldStop_def {N M : Type*} [Fintype N] [Fintype M]
    (cfg : ACAGPConfig N) (s : ACAGPState N M) :
    acagpShouldStop cfg s =
      (s.haltedByPivotTol = true ∨
        s.lastStepNorm ≤ cfg.eps * Real.sqrt s.approxNormSq ∨
        Fintype.card M ≤ s.colSet.card ∨
        Fintype.card N ≤ s.rowSet.card ∨
        cfg.kMax ≤ s.rank) := rfl

@[simp, grind =]
lemma acagpShouldStop_iff {N M : Type*} [Fintype N] [Fintype M]
    (cfg : ACAGPConfig N) (s : ACAGPState N M) :
    acagpShouldStop cfg s ↔
      s.haltedByPivotTol = true ∨
        s.lastStepNorm ≤ cfg.eps * Real.sqrt s.approxNormSq ∨
        Fintype.card M ≤ s.colSet.card ∨
        Fintype.card N ≤ s.rowSet.card ∨
        cfg.kMax ≤ s.rank := Iff.rfl

/-- Fuel-bounded main loop of **ACA-GP** (Algorithm 5, lines 620–644): immediately stops if
`acagpShouldStop cfg s` holds; otherwise advances by `acagpStep x y κ cfg s` and checks stopping
again until `fuel` steps are exhausted. -/
noncomputable def acagpLoop {N M : Type*} [Fintype N] [Fintype M]
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (cfg : ACAGPConfig N) : ℕ → ACAGPState N M → ACAGPState N M
  | 0, s => s
  | fuel + 1, s => by
      classical
      exact if acagpShouldStop cfg s then s
        else
          let s' := acagpStep x y κ cfg s
          if acagpShouldStop cfg s' then s' else acagpLoop x y κ cfg fuel s'

/-- Definitional expansion of `acagpLoop` at `fuel = 0`. -/
@[simp, grind =]
lemma acagpLoop_zero {N M : Type*} [Fintype N] [Fintype M]
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (cfg : ACAGPConfig N) (s : ACAGPState N M) :
    acagpLoop x y κ cfg 0 s = s := rfl

/-- Definitional expansion of `acagpLoop` at `fuel + 1`. -/
lemma acagpLoop_succ {N M : Type*} [Fintype N] [Fintype M]
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (cfg : ACAGPConfig N) (fuel : ℕ) (s : ACAGPState N M) :
    acagpLoop x y κ cfg (fuel + 1) s = (by
      classical
      exact if acagpShouldStop cfg s then s
        else
          let s' := acagpStep x y κ cfg s
          if acagpShouldStop cfg s' then s' else acagpLoop x y κ cfg fuel s') := rfl

/-- Execute the complete **ACA-GP** algorithm (Algorithm 5) on two nonempty finite planar point
clouds `x` and `y` with kernel `κ` and configuration `cfg`: initializes step 1 via `acagpInit` and
runs `acagpLoop` with fuel `min (cfg.kMax) (min (Fintype.card N) (Fintype.card M))`. -/
noncomputable def runACAGP {N M : Type*} [Fintype N] [Fintype M] [Nonempty N] [Nonempty M]
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (cfg : ACAGPConfig N) : ACAGPState N M :=
  acagpLoop x y κ cfg (min cfg.kMax (min (Fintype.card N) (Fintype.card M)))
    (acagpInit x y κ cfg)

/-- Definitional expansion of `runACAGP`. -/
lemma runACAGP_def {N M : Type*} [Fintype N] [Fintype M] [Nonempty N] [Nonempty M]
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (cfg : ACAGPConfig N) :
    runACAGP x y κ cfg =
      acagpLoop x y κ cfg (min cfg.kMax (min (Fintype.card N) (Fintype.card M)))
        (acagpInit x y κ cfg) := rfl

open scoped Matrix.Norms.Frobenius in
private def acagpInv {N M : Type*} [Fintype N] [Fintype M] [Nonempty N] [Nonempty M]
    (A : Matrix N M ℝ) (cfg : ACAGPConfig N) (s : ACAGPState N M) : Prop :=
  s.U = acaSkeletonU A s.pivotSeq s.rank ∧
  s.V = acaSkeletonV A s.pivotSeq s.rank ∧
  s.output = acaApprox A s.pivotSeq s.rank ∧
  (∀ l : Fin s.rank, acaResidual A s.pivotSeq l (s.pivots l).1 (s.pivots l).2 ≠ 0) ∧
  (∀ l : Fin s.rank,
    cfg.epsP ≤ |acaResidual A s.pivotSeq l (s.pivots l).1 (s.pivots l).2|) ∧
  s.approxNormSq = ‖s.output‖ ^ 2 ∧
  s.rowSet.card = s.rank ∧
  s.colSet.card = s.rank ∧
  s.rank ≤ cfg.kMax ∧
  (∀ i ∈ s.centralRows, i ∉ s.rowSet) ∧
  (∀ j ∈ s.centralCols, j ∉ s.colSet) ∧
  (∀ l : Fin s.rank, (s.pivots l).1 ∈ s.rowSet) ∧
  (∀ l : Fin s.rank, (s.pivots l).2 ∈ s.colSet)

private lemma acagpInv_zeroState {N M : Type*} [Fintype N] [Fintype M] [Nonempty N] [Nonempty M]
    (A : Matrix N M ℝ) (cfg : ACAGPConfig N) (halted : Bool) :
    acagpInv A cfg (acagpZeroState N M halted) := by
  open scoped Matrix.Norms.Frobenius in
  rw [acagpZeroState_def]
  refine ⟨by ext _ l; exact Fin.elim0 l, by ext _ l; exact Fin.elim0 l,
    by simp [ACAGPState.output_def],
    fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, by simp [ACAGPState.output_def],
    rfl, rfl, Nat.zero_le _,
    fun _ h ↦ absurd h (Finset.notMem_empty _),
    fun _ h ↦ absurd h (Finset.notMem_empty _),
    fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l⟩

private lemma acagpInv_init {N M : Type*} [Fintype N] [Fintype M] [Nonempty N] [Nonempty M]
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (cfg : ACAGPConfig N) :
    acagpInv (Matrix.of fun i j ↦ κ (x i) (y j)) cfg (acagpInit x y κ cfg) := by
  classical
  open scoped Matrix.Norms.Frobenius in
  let A : Matrix N M ℝ := Matrix.of fun i j ↦ κ (x i) (y j)
  rw [acagpInit_def]
  dsimp only
  split_ifs with hk0 hp0
  · exact acagpInv_zeroState A cfg false
  · exact acagpInv_zeroState A cfg true
  · push Not at hp0
    rcases hp0 with ⟨hp_ne, hp_tol⟩
    let i₁ : N := selectFirstPivotRow x y
    let j₁ : M := selectFirstPivotCol x y
    let p₁ : ℝ := κ (x i₁) (y j₁)
    let u₁ : N → ℝ := acaSkeletonCol p₁ (fun i ↦ κ (x i) (y j₁))
    let v₁ : M → ℝ := acaSkeletonRow p₁ (fun j ↦ κ (x i₁) (y j))
    let I_c_full := selectCentralSubset x i₁ cfg.diamX cfg.epsR
      (min (cfg.kMax + cfg.delta) (Fintype.card N))
    let J_c_full := selectCentralSubset y j₁ cfg.diamY cfg.epsR
      (min (cfg.kMax + cfg.delta) (Fintype.card M))
    let s : ACAGPState N M :=
      { rank := 1
        rowSet := {i₁}
        colSet := {j₁}
        centralRows := I_c_full.erase i₁
        centralCols := J_c_full.erase j₁
        pivots := fun _ ↦ (i₁, j₁)
        U := Matrix.of fun i _ ↦ u₁ i
        V := Matrix.of fun j _ ↦ v₁ j
        approxNormSq := ‖WithLp.toLp 2 u₁‖ ^ 2 * ‖WithLp.toLp 2 v₁‖ ^ 2
        lastStepNorm := ‖WithLp.toLp 2 u₁‖ * ‖WithLp.toLp 2 v₁‖
        haltedByPivotTol := false }
    change acagpInv A cfg s
    have hpiv0 : s.pivotSeq 0 = (i₁, j₁) := by
      simpa using ACAGPState.pivotSeq_coe s ⟨0, Nat.one_pos⟩
    have hU : s.U = acaSkeletonU A s.pivotSeq 1 := by
      ext i l
      fin_cases l
      simp only [acaSkeletonU_apply, hpiv0]
      simp [s, A, u₁, p₁]
    have hV : s.V = acaSkeletonV A s.pivotSeq 1 := by
      ext j l
      fin_cases l
      simp only [acaSkeletonV_apply, hpiv0]
      simp [s, A, v₁, p₁]
    have hp_nz : ∀ l < 1, acaResidual A s.pivotSeq l (s.pivotSeq l).1 (s.pivotSeq l).2 ≠ 0 := by
      intro l hl
      obtain rfl : l = 0 := Nat.lt_one_iff.mp hl
      simpa [A, hpiv0] using hp_ne
    have hout : s.output = acaApprox A s.pivotSeq 1 := by
      rw [ACAGPState.output_def, hU, hV]
      exact acaApprox_eq_mul_transpose_skeleton A hp_nz
    have hnorm : s.approxNormSq = ‖s.output‖ ^ 2 := by
      have hout_v : s.output = vecMulVec u₁ v₁ := by
        rw [ACAGPState.output_def, mul_transpose_eq_sum_vecMulVec, Fin.sum_univ_one]
        rfl
      rw [hout_v, frobenius_norm_vecMulVec, mul_pow]
    refine ⟨hU, hV, hout, ?_, ?_, hnorm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l; fin_cases l; simpa [A, hpiv0] using hp_ne
    · intro l; fin_cases l; simpa [A, hpiv0] using hp_tol
    · simp [s]
    · simp [s]
    · exact Nat.pos_of_ne_zero hk0
    · intro i hi
      simp only [s, Finset.mem_singleton]
      exact (Finset.mem_erase.mp hi).1
    · intro j hj
      simp only [s, Finset.mem_singleton]
      exact (Finset.mem_erase.mp hj).1
    · intro l; fin_cases l; simp [s]
    · intro l; fin_cases l; simp [s]

private lemma fin_snoc_forall_agp {r : ℕ} {α : Type*} (P : ℕ → α → Prop) (f : Fin r → α)
    (x : α) (hx : P r x) (hf : ∀ m : Fin r, P m (f m)) (l : Fin (r + 1)) :
    P l (Fin.snoc (α := fun _ ↦ α) f x l) := by
  refine Fin.lastCases ?_ ?_ l
  · rw [Fin.snoc_last, Fin.val_last]; exact hx
  · intro m; rw [Fin.snoc_castSucc, Fin.val_castSucc]; exact hf m

private lemma mem_cand_not_mem_set {α : Type*} [Fintype α] [DecidableEq α] {cent set : Finset α}
    (hcent : ∀ a ∈ cent, a ∉ set) {a : α}
    (ha : a ∈ (if cent.Nonempty then cent else Finset.univ \ set)) : a ∉ set := by
  split_ifs at ha with h
  · exact hcent a ha
  · exact (Finset.mem_sdiff.mp ha).2

private lemma acagpInv_step {N M : Type*} [Fintype N] [Fintype M] [Nonempty N] [Nonempty M]
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (cfg : ACAGPConfig N) {s : ACAGPState N M}
    (hs : acagpInv (Matrix.of fun i j ↦ κ (x i) (y j)) cfg s)
    (hstop : ¬ acagpShouldStop cfg s) :
    acagpInv (Matrix.of fun i j ↦ κ (x i) (y j)) cfg (acagpStep x y κ cfg s) := by
  classical
  open scoped Matrix.Norms.Frobenius in
  let A : Matrix N M ℝ := Matrix.of fun i j ↦ κ (x i) (y j)
  rcases hs with ⟨hU, hV, hout, hpiv, htol, hnorm, hrowCard, hcolCard, hrankLe,
    hcentRows, hcentCols, hpivRows, hpivCols⟩
  have hr_lt_kmax : s.rank < cfg.kMax := lt_of_not_ge fun h ↦ hstop (.inr (.inr (.inr (.inr h))))
  rw [acagpStep_def]
  dsimp only
  set I_cand : Finset N :=
    if s.centralRows.Nonempty then s.centralRows else Finset.univ \ s.rowSet
  set J_cand : Finset M :=
    if s.centralCols.Nonempty then s.centralCols else Finset.univ \ s.colSet
  split_ifs with hcand hp_stop
  · exact ⟨hU, hV, hout, hpiv, htol, hnorm, hrowCard, hcolCard, hrankLe, hcentRows, hcentCols,
      hpivRows, hpivCols⟩
  · push Not at hp_stop
    rcases hp_stop with ⟨hp_ne, hp_tol⟩
    obtain ⟨hi_cand, hj_cand⟩ := acagpSelectPivot_mem x y κ cfg s I_cand hcand.1 J_cand hcand.2
    have hi_not := mem_cand_not_mem_set hcentRows hi_cand
    have hj_not := mem_cand_not_mem_set hcentCols hj_cand
    set p_r_idx := acagpSelectPivot x y κ cfg s I_cand hcand.1 J_cand hcand.2
    let i_r := p_r_idx.1
    let j_r := p_r_idx.2
    let p_r : ℝ := κ (x i_r) (y j_r) - ∑ l : Fin s.rank, s.U i_r l * s.V j_r l
    let uTilde : N → ℝ := fun i ↦ κ (x i) (y j_r) - ∑ l : Fin s.rank, s.V j_r l * s.U i l
    let vTilde : M → ℝ := fun j ↦ κ (x i_r) (y j) - ∑ l : Fin s.rank, s.U i_r l * s.V j l
    let u_r : N → ℝ := acaSkeletonCol p_r uTilde
    let v_r : M → ℝ := acaSkeletonRow p_r vTilde
    let crossSum : ℝ :=
      ∑ l : Fin s.rank, (u_r ⬝ᵥ fun i ↦ s.U i l) * ((fun j ↦ s.V j l) ⬝ᵥ v_r)
    let s' : ACAGPState N M :=
      { rank := s.rank + 1
        rowSet := insert i_r s.rowSet
        colSet := insert j_r s.colSet
        centralRows := s.centralRows.erase i_r
        centralCols := s.centralCols.erase j_r
        pivots := Fin.snoc (α := fun _ ↦ N × M) s.pivots (i_r, j_r)
        U := Matrix.of fun i ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun l ↦ s.U i l) (u_r i)
        V := Matrix.of fun j ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun l ↦ s.V j l) (v_r j)
        approxNormSq :=
          s.approxNormSq + 2 * crossSum + ‖WithLp.toLp 2 u_r‖ ^ 2 * ‖WithLp.toLp 2 v_r‖ ^ 2
        lastStepNorm := ‖WithLp.toLp 2 u_r‖ * ‖WithLp.toLp 2 v_r‖
        haltedByPivotTol := false }
    change acagpInv A cfg s'
    have hpiv_lt : ∀ l < s.rank, acaResidual A s.pivotSeq l (s.pivotSeq l).1 (s.pivotSeq l).2 ≠ 0 :=
      fun l hl ↦ by simpa only [ACAGPState.pivotSeq_coe s ⟨l, hl⟩] using hpiv ⟨l, hl⟩
    have huTilde_eq : ∀ i : N, uTilde i = acaResidual A s.pivotSeq s.rank i j_r := fun i ↦ by
      dsimp only [uTilde]; rw [hU, hV]
      exact acaResidual_col_eq_sub_sum_skeleton A hpiv_lt i j_r
    have hvTilde_eq : ∀ j : M, vTilde j = acaResidual A s.pivotSeq s.rank i_r j := fun j ↦ by
      dsimp only [vTilde]; rw [hU, hV]
      exact acaResidual_row_eq_sub_sum_skeleton A hpiv_lt i_r j
    have hp_eq_v : p_r = vTilde j_r := rfl
    have hpiv_snoc : ∀ l < s.rank, s'.pivotSeq l = s.pivotSeq l := fun l hl ↦ by
      have hl1 : l < s.rank + 1 := Nat.lt_succ_of_lt hl
      rw [ACAGPState.pivotSeq_def]; split_ifs with hlt
      · change Fin.snoc (α := fun _ ↦ N × M) s.pivots (i_r, j_r) (⟨l, hl⟩ : Fin s.rank).castSucc = _
        rw [Fin.snoc_castSucc, ← ACAGPState.pivotSeq_coe s ⟨l, hl⟩]
      · exact absurd hl1 hlt
    have hpiv_last : s'.pivotSeq s.rank = (i_r, j_r) := by
      have hl1 : s.rank < s.rank + 1 := Nat.lt_succ_self s.rank
      rw [ACAGPState.pivotSeq_def]; split_ifs with hlt
      · change Fin.snoc (α := fun _ ↦ N × M) s.pivots (i_r, j_r) (Fin.last s.rank) = _
        rw [Fin.snoc_last]
      · exact absurd hl1 hlt
    have hres_agree : ∀ l ≤ s.rank, acaResidual A s'.pivotSeq l = acaResidual A s.pivotSeq l :=
      fun l hl ↦ acaResidual_congr A fun m hm ↦ hpiv_snoc m (lt_of_lt_of_le hm hl)
    have hU_eq : s'.U = acaSkeletonU A s'.pivotSeq s'.rank := by
      ext i l
      refine Fin.lastCases (motive := fun m : Fin (s.rank + 1) ↦
        s'.U i m = acaSkeletonU A s'.pivotSeq s'.rank i m) ?_ ?_ l
      · simp only [acaSkeletonU_apply, Fin.val_last, hpiv_last, hres_agree s.rank le_rfl]
        simp only [s', Matrix.of_apply, Fin.snoc_last, u_r]
        have hfn : (fun i' ↦ acaResidual A s.pivotSeq s.rank i' j_r) = uTilde :=
          funext fun i' ↦ (huTilde_eq i').symm
        rw [hfn, hp_eq_v, hvTilde_eq j_r]
      · intro m
        simp only [acaSkeletonU_apply, Fin.val_castSucc, hpiv_snoc m m.isLt, hres_agree m m.isLt.le]
        simp only [s', Matrix.of_apply, Fin.snoc_castSucc]
        rw [hU, acaSkeletonU_apply]
    have hV_eq : s'.V = acaSkeletonV A s'.pivotSeq s'.rank := by
      ext j l
      refine Fin.lastCases (motive := fun m : Fin (s.rank + 1) ↦
        s'.V j m = acaSkeletonV A s'.pivotSeq s'.rank j m) ?_ ?_ l
      · simp only [acaSkeletonV_apply, Fin.val_last, hpiv_last, hres_agree s.rank le_rfl]
        simp only [s', Matrix.of_apply, Fin.snoc_last, v_r]
        have hfn : (fun j' ↦ acaResidual A s.pivotSeq s.rank i_r j') = vTilde :=
          funext fun j' ↦ (hvTilde_eq j').symm
        rw [hfn, hp_eq_v, hvTilde_eq j_r]
      · intro m
        simp only [acaSkeletonV_apply, Fin.val_castSucc, hpiv_snoc m m.isLt, hres_agree m m.isLt.le]
        simp only [s', Matrix.of_apply, Fin.snoc_castSucc]
        rw [hV, acaSkeletonV_apply]
    have hpiv_s' : ∀ l : Fin s'.rank,
        acaResidual A s'.pivotSeq l (s'.pivots l).1 (s'.pivots l).2 ≠ 0 := fun l ↦
      fin_snoc_forall_agp (fun r p ↦ acaResidual A s'.pivotSeq r p.1 p.2 ≠ 0) s.pivots (i_r, j_r)
        (by rw [hres_agree s.rank le_rfl, ← hvTilde_eq j_r, ← hp_eq_v]; exact hp_ne)
        (fun m ↦ by rw [hres_agree m m.isLt.le]; exact hpiv m) l
    have htol_s' : ∀ l : Fin s'.rank,
        cfg.epsP ≤ |acaResidual A s'.pivotSeq l (s'.pivots l).1 (s'.pivots l).2| := fun l ↦
      fin_snoc_forall_agp (fun r p ↦ cfg.epsP ≤ |acaResidual A s'.pivotSeq r p.1 p.2|) s.pivots
        (i_r, j_r)
        (by rw [hres_agree s.rank le_rfl, ← hvTilde_eq j_r, ← hp_eq_v]; exact hp_tol)
        (fun m ↦ by rw [hres_agree m m.isLt.le]; exact htol m) l
    have hout_s' : s'.output = acaApprox A s'.pivotSeq s'.rank := by
      rw [ACAGPState.output_def, hU_eq, hV_eq]
      exact acaApprox_eq_mul_transpose_skeleton A fun l hl ↦ by
        simpa only [ACAGPState.pivotSeq_coe s' ⟨l, hl⟩] using hpiv_s' ⟨l, hl⟩
    have hnorm_s' : s'.approxNormSq = ‖s'.output‖ ^ 2 := by
      let uFam : Fin (s.rank + 1) → N → ℝ :=
        fun l i ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun m ↦ s.U i m) (u_r i) l
      let vFam : Fin (s.rank + 1) → M → ℝ :=
        fun l j ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun m ↦ s.V j m) (v_r j) l
      have hout_sum : s'.output = ∑ l : Fin (s.rank + 1), vecMulVec (uFam l) (vFam l) := by
        rw [ACAGPState.output_def, mul_transpose_eq_sum_vecMulVec]; rfl
      have hout_prev :
          s.output = ∑ l : Fin s.rank, vecMulVec (uFam l.castSucc) (vFam l.castSucc) := by
        rw [ACAGPState.output_def, mul_transpose_eq_sum_vecMulVec]
        exact Finset.sum_congr rfl fun l _ ↦ by simp [uFam, vFam]
      rw [hout_sum, frobenius_norm_sum_vecMulVec_succ_sq, ← hout_prev, ← hnorm,
        show uFam (Fin.last s.rank) = u_r by ext i; simp [uFam],
        show vFam (Fin.last s.rank) = v_r by ext j; simp [vFam]]
      simp only [show ∀ l : Fin s.rank, uFam l.castSucc = fun i ↦ s.U i l from
          fun l ↦ by ext i; simp [uFam],
        show ∀ l : Fin s.rank, vFam l.castSucc = fun j ↦ s.V j l from
          fun l ↦ by ext j; simp [vFam], s', crossSum]
    refine ⟨hU_eq, hV_eq, hout_s', hpiv_s', htol_s', hnorm_s', ?_, ?_, hr_lt_kmax, ?_, ?_, ?_, ?_⟩
    · change (insert i_r s.rowSet).card = s.rank + 1
      rw [Finset.card_insert_of_notMem hi_not, hrowCard]
    · change (insert j_r s.colSet).card = s.rank + 1
      rw [Finset.card_insert_of_notMem hj_not, hcolCard]
    · intro i hi
      simp only [s', Finset.mem_insert, not_or]
      obtain ⟨hne, hi_c⟩ := Finset.mem_erase.mp hi
      exact ⟨hne, hcentRows i hi_c⟩
    · intro j hj
      simp only [s', Finset.mem_insert, not_or]
      obtain ⟨hne, hj_c⟩ := Finset.mem_erase.mp hj
      exact ⟨hne, hcentCols j hj_c⟩
    · intro l
      exact fin_snoc_forall_agp (fun _ p ↦ p.1 ∈ insert i_r s.rowSet) s.pivots (i_r, j_r)
        (Finset.mem_insert_self i_r s.rowSet) (fun m ↦ Finset.mem_insert_of_mem (hpivRows m)) l
    · intro l
      exact fin_snoc_forall_agp (fun _ p ↦ p.2 ∈ insert j_r s.colSet) s.pivots (i_r, j_r)
        (Finset.mem_insert_self j_r s.colSet) (fun m ↦ Finset.mem_insert_of_mem (hpivCols m)) l
  · exact ⟨hU, hV, hout, hpiv, htol, hnorm, hrowCard, hcolCard, hrankLe, hcentRows, hcentCols,
      hpivRows, hpivCols⟩

private lemma acagpLoop_inv {N M : Type*} [Fintype N] [Fintype M] [Nonempty N] [Nonempty M]
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (cfg : ACAGPConfig N) :
    ∀ (fuel : ℕ) {s : ACAGPState N M},
      acagpInv (Matrix.of fun i j ↦ κ (x i) (y j)) cfg s →
      acagpInv (Matrix.of fun i j ↦ κ (x i) (y j)) cfg (acagpLoop x y κ cfg fuel s) :=
  fun fuel ↦ by
    induction fuel with
    | zero =>
      intro s hs
      exact hs
    | succ fuel ih =>
      intro s hs
      classical
      rw [acagpLoop_succ]
      dsimp only
      split_ifs with hstop1 hstop2
      · exact hs
      · exact acagpInv_step x y κ cfg hs hstop1
      · exact ih (acagpInv_step x y κ cfg hs hstop1)

/-- **Output equivalence of `runACAGP` with `acaApprox`**: for `s = runACAGP x y κ cfg` and
`A = Matrix.of fun i j ↦ κ (x i) (y j)`, `s.output = acaApprox A s.pivotSeq s.rank`,
`s.U = acaSkeletonU A s.pivotSeq s.rank`, `s.V = acaSkeletonV A s.pivotSeq s.rank`, and
`s.approxNormSq = ‖s.output‖_F^2`. -/
theorem runACAGP_output_eq_acaApprox {N M : Type*} [Fintype N] [Fintype M] [Nonempty N] [Nonempty M]
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (cfg : ACAGPConfig N) :
    open scoped Matrix.Norms.Frobenius in
    let A : Matrix N M ℝ := Matrix.of fun i j ↦ κ (x i) (y j)
    let s := runACAGP x y κ cfg
    s.output = acaApprox A s.pivotSeq s.rank ∧
      s.U = acaSkeletonU A s.pivotSeq s.rank ∧
      s.V = acaSkeletonV A s.pivotSeq s.rank ∧
      s.approxNormSq = ‖s.output‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  intro A s
  obtain ⟨hU, hV, hout, _, _, hnorm, _, _, _, _, _, _, _⟩ :=
    acagpLoop_inv x y κ cfg (min cfg.kMax (min (Fintype.card N) (Fintype.card M)))
      (acagpInv_init x y κ cfg)
  exact ⟨hout, hU, hV, hnorm⟩

/-- **Rank bounds for `runACAGP`**: `s.rank ≤ cfg.kMax`,
`s.rank ≤ min (Fintype.card N) (Fintype.card M)`, and `s.output.rank ≤ s.rank`. -/
theorem runACAGP_rank_le {N M : Type*} [Fintype N] [Fintype M] [Nonempty N] [Nonempty M]
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (cfg : ACAGPConfig N) :
    let s := runACAGP x y κ cfg
    s.rank ≤ cfg.kMax ∧
      s.rank ≤ min (Fintype.card N) (Fintype.card M) ∧
      s.output.rank ≤ s.rank := by
  intro s
  obtain ⟨_, _, _, _, _, _, hrowCard, hcolCard, hrankLe, _, _, _, _⟩ :=
    acagpLoop_inv x y κ cfg (min cfg.kMax (min (Fintype.card N) (Fintype.card M)))
      (acagpInv_init x y κ cfg)
  refine ⟨hrankLe, ?_, rank_mul_transpose_le s.U s.V⟩
  exact le_min (hrowCard ▸ Finset.card_le_univ _) (hcolCard ▸ Finset.card_le_univ _)

/-- **Pivot tolerance invariant for `runACAGP`**: every accepted pivot `(s.pivots l).1`,
`(s.pivots l).2` of `s = runACAGP x y κ cfg` has nonzero residual magnitude at least `cfg.epsP`. -/
theorem runACAGP_pivot_tol_bound {N M : Type*} [Fintype N] [Fintype M] [Nonempty N] [Nonempty M]
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (cfg : ACAGPConfig N) :
    let A : Matrix N M ℝ := Matrix.of fun i j ↦ κ (x i) (y j)
    let s := runACAGP x y κ cfg
    ∀ l : Fin s.rank,
      acaResidual A s.pivotSeq l (s.pivots l).1 (s.pivots l).2 ≠ 0 ∧
      cfg.epsP ≤ |acaResidual A s.pivotSeq l (s.pivots l).1 (s.pivots l).2| := by
  intro A s l
  obtain ⟨_, _, _, hpiv, htol, _, _, _, _, _, _, _, _⟩ :=
    acagpLoop_inv x y κ cfg (min cfg.kMax (min (Fintype.card N) (Fintype.card M)))
      (acagpInv_init x y κ cfg)
  exact ⟨hpiv l, htol l⟩

/-- **Exact pivot row and column interpolation for `runACAGP`**: `s.output` reproduces every
accepted pivot row `(s.pivots l).1` and pivot column `(s.pivots l).2` of the exact kernel matrix
`κ (x ·) (y ·)`. -/
theorem runACAGP_interpolates_pivots {N M : Type*} [Fintype N] [Fintype M] [Nonempty N] [Nonempty M]
    (x : N → EuclideanSpace ℝ (Fin 2)) (y : M → EuclideanSpace ℝ (Fin 2))
    (κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (cfg : ACAGPConfig N) :
    let s := runACAGP x y κ cfg
    ∀ l : Fin s.rank,
      (∀ j : M, s.output (s.pivots l).1 j = κ (x (s.pivots l).1) (y j)) ∧
      (∀ i : N, s.output i (s.pivots l).2 = κ (x i) (y (s.pivots l).2)) := by
  intro s l
  let A : Matrix N M ℝ := Matrix.of fun i j ↦ κ (x i) (y j)
  obtain ⟨_, _, hout, hpiv, _, _, _, _, _, _, _, _, _⟩ :=
    acagpLoop_inv x y κ cfg (min cfg.kMax (min (Fintype.card N) (Fintype.card M)))
      (acagpInv_init x y κ cfg)
  change s.output = acaApprox A s.pivotSeq s.rank at hout
  have hpiv' : ∀ l : Fin s.rank, acaResidual A s.pivotSeq l (s.pivots l).1 (s.pivots l).2 ≠ 0 :=
    hpiv
  have hpiv_lt : ∀ m < s.rank, acaResidual A s.pivotSeq m (s.pivotSeq m).1 (s.pivotSeq m).2 ≠ 0 :=
    fun m hm ↦ by simpa only [ACAGPState.pivotSeq_coe s ⟨m, hm⟩] using hpiv' ⟨m, hm⟩
  have hcoe : s.pivotSeq l = s.pivots l := ACAGPState.pivotSeq_coe s l
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · have hrow := acaApprox_row_eq hpiv_lt l.isLt j
    rw [← hout, hcoe] at hrow
    exact hrow
  · have hcol := acaApprox_col_eq hpiv_lt l.isLt i
    rw [← hout, hcoe] at hcol
    exact hcol

end ACAGPAlgorithm

/-! ### Concrete Admissible Green-Kernel Superiority Witness -/

section GreenSuperiorityWitness

/-- Concrete left point cloud in `ℝ²` (`(0, 0), (-1, 0), (1, 0)`) with barycenter `(0, 0)` and
radial diameter `2`. -/
def acagpWitnessX : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![-1, 0]
  | 2 => WithLp.toLp 2 ![1, 0]

lemma acagpWitnessX_def (i : Fin 3) :
    acagpWitnessX i =
      match i with
      | 0 => WithLp.toLp 2 ![0, 0]
      | 1 => WithLp.toLp 2 ![-1, 0]
      | 2 => WithLp.toLp 2 ![1, 0] := rfl

@[simp, grind =] lemma acagpWitnessX_zero : acagpWitnessX 0 = WithLp.toLp 2 ![0, 0] := rfl
@[simp, grind =] lemma acagpWitnessX_one : acagpWitnessX 1 = WithLp.toLp 2 ![-1, 0] := rfl
@[simp, grind =] lemma acagpWitnessX_two : acagpWitnessX 2 = WithLp.toLp 2 ![1, 0] := rfl

/-- Concrete right point cloud in `ℝ²` (`(5, 0), (4, 0), (6, 0)`) with barycenter `(5, 0)`, radial
diameter `2`, and exact separation distance `3` from `acagpWitnessX`. -/
def acagpWitnessY : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![5, 0]
  | 1 => WithLp.toLp 2 ![4, 0]
  | 2 => WithLp.toLp 2 ![6, 0]

lemma acagpWitnessY_def (j : Fin 3) :
    acagpWitnessY j =
      match j with
      | 0 => WithLp.toLp 2 ![5, 0]
      | 1 => WithLp.toLp 2 ![4, 0]
      | 2 => WithLp.toLp 2 ![6, 0] := rfl

@[simp, grind =] lemma acagpWitnessY_zero : acagpWitnessY 0 = WithLp.toLp 2 ![5, 0] := rfl
@[simp, grind =] lemma acagpWitnessY_one : acagpWitnessY 1 = WithLp.toLp 2 ![4, 0] := rfl
@[simp, grind =] lemma acagpWitnessY_two : acagpWitnessY 2 = WithLp.toLp 2 ![6, 0] := rfl

private lemma acagpWitness_norm_toLp2 {a₁ b₁ a₂ b₂ r : ℝ} (hr : 0 ≤ r)
    (hsq : (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 = r ^ 2) :
    ‖(WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![a₂, b₂]‖ = r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  rw [hsq, Real.sqrt_sq hr]

private lemma acagpWitness_barycenterX :
    cloudBarycenter acagpWitnessX = WithLp.toLp 2 ![0, 0] := by
  rw [cloudBarycenter_eq_smul_sum, Fin.sum_univ_three]
  ext k; fin_cases k <;> simp

private lemma acagpWitness_barycenterY :
    cloudBarycenter acagpWitnessY = WithLp.toLp 2 ![5, 0] := by
  rw [cloudBarycenter_eq_smul_sum, Fin.sum_univ_three]
  ext k
  fin_cases k
  · simp; norm_num
  · simp

private lemma acagpWitness_norm_sub (i j : Fin 3) :
    ‖acagpWitnessX i - acagpWitnessY j‖ =
      (![![5, 4, 6], ![6, 5, 7], ![4, 3, 5]] : Fin 3 → Fin 3 → ℝ) i j := by
  fin_cases i <;> fin_cases j <;> exact acagpWitness_norm_toLp2 (by norm_num) (by norm_num)

private lemma acagpWitness_greenMatrix_apply (i j : Fin 3) :
    greenMatrix acagpWitnessX acagpWitnessY i j =
      (![![(5 : ℝ)⁻¹, 4⁻¹, 6⁻¹], ![6⁻¹, 5⁻¹, 7⁻¹], ![4⁻¹, 3⁻¹, 5⁻¹]] : Fin 3 → Fin 3 → ℝ) i j := by
  rw [greenMatrix_apply, greenKernel_def, acagpWitness_norm_sub]
  fin_cases i <;> fin_cases j <;> rfl

private lemma acagpWitness_radialDiamX :
    radialDiam acagpWitnessX = 2 := by
  rw [radialDiam_def]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin 3 ↦ ‖acagpWitnessX i - cloudBarycenter acagpWitnessX‖) = 1 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      have h0 : ‖acagpWitnessX 0 - cloudBarycenter acagpWitnessX‖ ≤ 1 := by
        rw [acagpWitness_barycenterX, acagpWitnessX_zero]
        have h00 :
            ‖(WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![0, 0]‖ = 0 :=
          acagpWitness_norm_toLp2 (by norm_num) (by norm_num)
        linarith
      have h1 : ‖acagpWitnessX 1 - cloudBarycenter acagpWitnessX‖ ≤ 1 := by
        rw [acagpWitness_barycenterX, acagpWitnessX_one]
        exact le_of_eq (acagpWitness_norm_toLp2 (r := 1) (by norm_num) (by norm_num))
      have h2 : ‖acagpWitnessX 2 - cloudBarycenter acagpWitnessX‖ ≤ 1 := by
        rw [acagpWitness_barycenterX, acagpWitnessX_two]
        exact le_of_eq (acagpWitness_norm_toLp2 (r := 1) (by norm_num) (by norm_num))
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · have h2 := Finset.le_sup'
        (fun i : Fin 3 ↦ ‖acagpWitnessX i - cloudBarycenter acagpWitnessX‖)
        (Finset.mem_univ (2 : Fin 3))
      have h2_eq : ‖acagpWitnessX 2 - cloudBarycenter acagpWitnessX‖ = 1 := by
        rw [acagpWitness_barycenterX, acagpWitnessX_two]
        exact acagpWitness_norm_toLp2 (by norm_num) (by norm_num)
      linarith
  linarith

private lemma acagpWitness_radialDiamY :
    radialDiam acagpWitnessY = 2 := by
  rw [radialDiam_def]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin 3 ↦ ‖acagpWitnessY j - cloudBarycenter acagpWitnessY‖) = 1 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro j _
      have h0 : ‖acagpWitnessY 0 - cloudBarycenter acagpWitnessY‖ ≤ 1 := by
        rw [acagpWitness_barycenterY, acagpWitnessY_zero]
        have h00 :
            ‖(WithLp.toLp 2 ![5, 0] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![5, 0]‖ = 0 :=
          acagpWitness_norm_toLp2 (by norm_num) (by norm_num)
        linarith
      have h1 : ‖acagpWitnessY 1 - cloudBarycenter acagpWitnessY‖ ≤ 1 := by
        rw [acagpWitness_barycenterY, acagpWitnessY_one]
        exact le_of_eq (acagpWitness_norm_toLp2 (r := 1) (by norm_num) (by norm_num))
      have h2 : ‖acagpWitnessY 2 - cloudBarycenter acagpWitnessY‖ ≤ 1 := by
        rw [acagpWitness_barycenterY, acagpWitnessY_two]
        exact le_of_eq (acagpWitness_norm_toLp2 (r := 1) (by norm_num) (by norm_num))
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
    · have h2 := Finset.le_sup'
        (fun j : Fin 3 ↦ ‖acagpWitnessY j - cloudBarycenter acagpWitnessY‖)
        (Finset.mem_univ (2 : Fin 3))
      have h2_eq : ‖acagpWitnessY 2 - cloudBarycenter acagpWitnessY‖ = 1 := by
        rw [acagpWitness_barycenterY, acagpWitnessY_two]
        exact acagpWitness_norm_toLp2 (by norm_num) (by norm_num)
      linarith
  linarith

open scoped RealInnerProductSpace in
private lemma acagpWitness_firstRow :
    selectFirstPivotRow acagpWitnessX acagpWitnessY = 0 := by
  have h0_mem : 0 ≤ ⟪acagpWitnessX 0 - cloudBarycenter acagpWitnessX,
      cloudBarycenter acagpWitnessY - cloudBarycenter acagpWitnessX⟫ := by
    rw [acagpWitness_barycenterX, acagpWitness_barycenterY]
    simp [sub_self, inner_zero_left]
  have hle := norm_selectFirstPivotRow_sub_barycenter_le acagpWitnessX acagpWitnessY 0 h0_mem
  rw [acagpWitness_barycenterX] at hle
  have h0_zero : ‖acagpWitnessX 0 - WithLp.toLp 2 ![0, 0]‖ = 0 :=
    acagpWitness_norm_toLp2 (by norm_num) (by norm_num)
  rw [h0_zero, norm_le_zero_iff, sub_eq_zero] at hle
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hle
  have huniv : selectFirstPivotRow acagpWitnessX acagpWitnessY ∈
      ({0, 1, 2} : Finset (Fin 3)) := Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at huniv
  rcases huniv with h | h | h
  · exact h
  · rw [h] at hcoord; simp at hcoord
  · rw [h] at hcoord; simp at hcoord

open scoped RealInnerProductSpace in
private lemma acagpWitness_firstCol :
    selectFirstPivotCol acagpWitnessX acagpWitnessY = 0 := by
  rw [selectFirstPivotCol_def]
  have h0_mem : 0 ≤ ⟪acagpWitnessY 0 - cloudBarycenter acagpWitnessY,
      cloudBarycenter acagpWitnessX - cloudBarycenter acagpWitnessY⟫ := by
    rw [acagpWitness_barycenterX, acagpWitness_barycenterY]
    simp [sub_self, inner_zero_left]
  have hle := norm_selectFirstPivotRow_sub_barycenter_le acagpWitnessY acagpWitnessX 0 h0_mem
  rw [acagpWitness_barycenterY] at hle
  have h0_zero : ‖acagpWitnessY 0 - WithLp.toLp 2 ![5, 0]‖ = 0 :=
    acagpWitness_norm_toLp2 (by norm_num) (by norm_num)
  rw [h0_zero, norm_le_zero_iff, sub_eq_zero] at hle
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hle
  have huniv : selectFirstPivotRow acagpWitnessY acagpWitnessX ∈
      ({0, 1, 2} : Finset (Fin 3)) := Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at huniv
  rcases huniv with h | h | h
  · exact h
  · rw [h] at hcoord; simp at hcoord
  · rw [h] at hcoord; simp at hcoord

private lemma acagpWitness_frobenius_sq {M : Matrix (Fin 3) (Fin 3) ℝ} :
    open scoped Matrix.Norms.Frobenius in
    ‖M‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, (M i j) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **End-to-end rank-1 Green-matrix accuracy superiority of `runACAGP` over `runClassicalACA`**:
on the separated `1`-admissible planar clouds `acagpWitnessX` and `acagpWitnessY` (`0 < cloudDist`
and `IsAdmissibleClouds 1 2 2`), rank-1 `runACAGP` selects the central barycenter-facing pivot
`(0, 0)` whereas rank-1 `runClassicalACA` starting from boundary row `2` selects the closest
boundary pivot `(2, 1)`, yielding strictly smaller Frobenius approximation error
`‖A - (runACAGP ...).output‖_F < ‖A - (runClassicalACA ...).output‖_F`. -/
theorem exists_admissible_greenMatrix_runACAGP_lt_runClassicalACA :
    ∃ (x y : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (cfg : ACAGPConfig (Fin 3)) (rowRule : Finset (Fin 3) → Fin 3) (epsACA : ℝ),
      0 < cloudDist x y ∧
      IsAdmissibleClouds 1 (radialDiam x) (radialDiam y) x y ∧
      (runACAGP x y greenKernel cfg).rank = 1 ∧
      (runClassicalACA (greenMatrix x y) rowRule epsACA).rank = 1 ∧
      open scoped Matrix.Norms.Frobenius in
      ‖greenMatrix x y - (runACAGP x y greenKernel cfg).output‖ <
        ‖greenMatrix x y - (runClassicalACA (greenMatrix x y) rowRule epsACA).output‖ := by
  open scoped Matrix.Norms.Frobenius in
  let x := acagpWitnessX
  let y := acagpWitnessY
  let cfg : ACAGPConfig (Fin 3) :=
    { eps := 0
      kMax := 1
      epsP := 0
      epsR := 1 / 2
      delta := 0
      diamX := 2
      diamY := 2
      useCircleRank2 := true
      trialRow := fun S hS ↦ hS.choose
      trialRow_mem := fun _ hS ↦ hS.choose_spec }
  let rowRule : Finset (Fin 3) → Fin 3 := fun I ↦
    if (2 : Fin 3) ∉ I then 2 else if (1 : Fin 3) ∉ I then 1 else 0
  let epsACA : ℝ := 1
  have hdist3 : (3 : ℝ) ≤ cloudDist x y := by
    rw [le_cloudDist_iff]
    intro i j
    rw [acagpWitness_norm_sub]
    fin_cases i <;> fin_cases j <;> norm_num
  have hdist_pos : 0 < cloudDist x y := lt_of_lt_of_le (by norm_num) hdist3
  have hadm : IsAdmissibleClouds 1 (radialDiam x) (radialDiam y) x y := by
    rw [isAdmissibleClouds_iff, acagpWitness_radialDiamX,
      acagpWitness_radialDiamY, min_self, one_mul]
    linarith
  have hagp_init : acagpInit x y greenKernel cfg = (by
      classical
      let p₁ : ℝ := greenKernel (x 0) (y 0)
      let u₁ : Fin 3 → ℝ := acaSkeletonCol p₁ (fun i ↦ greenKernel (x i) (y 0))
      let v₁ : Fin 3 → ℝ := acaSkeletonRow p₁ (fun j ↦ greenKernel (x 0) (y j))
      let I_c_full := selectCentralSubset x 0 cfg.diamX cfg.epsR
        (min (cfg.kMax + cfg.delta) (Fintype.card (Fin 3)))
      let J_c_full := selectCentralSubset y 0 cfg.diamY cfg.epsR
        (min (cfg.kMax + cfg.delta) (Fintype.card (Fin 3)))
      exact
        { rank := 1
          rowSet := {0}
          colSet := {0}
          centralRows := I_c_full.erase 0
          centralCols := J_c_full.erase 0
          pivots := fun _ ↦ (0, 0)
          U := Matrix.of fun i _ ↦ u₁ i
          V := Matrix.of fun j _ ↦ v₁ j
          approxNormSq := ‖WithLp.toLp 2 u₁‖ ^ 2 * ‖WithLp.toLp 2 v₁‖ ^ 2
          lastStepNorm := ‖WithLp.toLp 2 u₁‖ * ‖WithLp.toLp 2 v₁‖
          haltedByPivotTol := false }) := by
    classical
    rw [acagpInit_def]
    have hk0 : cfg.kMax ≠ 0 := by decide
    have hp1_val : greenKernel (x 0) (y 0) = (5 : ℝ)⁻¹ := by
      have h := acagpWitness_greenMatrix_apply 0 0
      simpa only [greenMatrix_apply, Matrix.cons_val_zero] using h
    have hp_cond : ¬ (greenKernel (x 0) (y 0) = 0 ∨ |greenKernel (x 0) (y 0)| < cfg.epsP) := by
      rw [hp1_val]
      norm_num [cfg]
    simp only [hk0, ↓reduceIte]
    rw [acagpWitness_firstRow, acagpWitness_firstCol]
    simp only [hp_cond, ↓reduceIte]
    congr 1
    all_goals congr 1
    all_goals exact Subsingleton.elim _ _
  have hagp_run : runACAGP x y greenKernel cfg = acagpInit x y greenKernel cfg := by
    rw [runACAGP_def, show min cfg.kMax (min (Fintype.card (Fin 3)) (Fintype.card (Fin 3))) = 1 by
      simp [cfg]]
    rw [acagpLoop_succ]
    split_ifs with hstop
    · rfl
    · exfalso; apply hstop
      rw [acagpShouldStop_iff, hagp_init]
      right; right; right; right
      simp [cfg]
  have hagp_rk : (runACAGP x y greenKernel cfg).rank = 1 := by
    rw [hagp_run, hagp_init]
  have hagp_out : (runACAGP x y greenKernel cfg).output =
      rankOneCross (greenMatrix x y) 0 0 := by
    obtain ⟨hout, _, _, _⟩ := runACAGP_output_eq_acaApprox x y greenKernel cfg
    rw [hout]
    have hp0 : (runACAGP x y greenKernel cfg).pivotSeq 0 = (0, 0) := by
      rw [hagp_run, hagp_init]
      simp [ACAGPState.pivotSeq_def]
    have hcongr : acaApprox (Matrix.of fun i j ↦ greenKernel (x i) (y j))
        (runACAGP x y greenKernel cfg).pivotSeq (runACAGP x y greenKernel cfg).rank =
        acaApprox (Matrix.of fun i j ↦ greenKernel (x i) (y j))
          (fun _ ↦ (0, 0)) 1 := by
      rw [hagp_rk]
      exact acaApprox_congr _ fun l hl ↦ by obtain rfl : l = 0 := Nat.lt_one_iff.mp hl; exact hp0
    rw [hcongr, acaApprox_eq_sum_rankOneCross, Finset.sum_range_one, acaResidual_zero]
    rfl
  have haca_step1 : classicalACAStep (greenMatrix x y) rowRule (classicalACAInit (Fin 3) (Fin 3)) =
      (by
        classical
        let vTilde : Fin 3 → ℝ := fun j ↦ greenMatrix x y 2 j
        let uTilde : Fin 3 → ℝ := fun i ↦ greenMatrix x y i 1
        let p_k : ℝ := vTilde 1
        let u_k := acaSkeletonCol p_k uTilde
        let v_k := acaSkeletonRow p_k vTilde
        exact
          { rank := 1
            rowSet := {2}
            colSet := {1}
            pivots := Fin.snoc (α := fun _ ↦ Fin 3 × Fin 3) Fin.elim0 (2, 1)
            U := Matrix.of fun i ↦
              Fin.snoc (α := fun _ ↦ ℝ) (fun l ↦ (0 : Matrix (Fin 3) (Fin 0) ℝ) i l) (u_k i)
            V := Matrix.of fun j ↦
              Fin.snoc (α := fun _ ↦ ℝ) (fun l ↦ (0 : Matrix (Fin 3) (Fin 0) ℝ) j l) (v_k j)
            approxNormSq := 0 + 2 * 0 + ‖WithLp.toLp 2 u_k‖ ^ 2 * ‖WithLp.toLp 2 v_k‖ ^ 2
            lastStepNorm := ‖WithLp.toLp 2 u_k‖ * ‖WithLp.toLp 2 v_k‖ }) := by
    classical
    rw [classicalACAStep_def]
    have hi : rowRule ∅ = 2 := by simp [rowRule]
    have hv_nz : (fun j ↦ greenMatrix x y 2 j) ≠ 0 := by
      intro h0
      have h21 := congr_fun h0 1
      have hg := acagpWitness_greenMatrix_apply 2 1
      rw [h21] at hg
      norm_num at hg
    have hj : classicalACAPivotCol (fun j ↦ greenMatrix x y 2 j) = 1 := by
      set vT : Fin 3 → ℝ := fun j ↦ greenMatrix x y 2 j
      have hmax0 := abs_le_classicalACAPivotCol vT 1
      rw [show vT 1 = greenMatrix x y 2 1 from rfl, acagpWitness_greenMatrix_apply 2 1] at hmax0
      generalize classicalACAPivotCol vT = j_sel at hmax0 ⊢
      fin_cases j_sel
      · change |![![(5 : ℝ)⁻¹, 4⁻¹, 6⁻¹], ![6⁻¹, 5⁻¹, 7⁻¹], ![4⁻¹, 3⁻¹, 5⁻¹]] 2 1| ≤
          |vT 0| at hmax0
        rw [show vT 0 = greenMatrix x y 2 0 from rfl,
          acagpWitness_greenMatrix_apply 2 0] at hmax0
        norm_num at hmax0
      · rfl
      · change |![![(5 : ℝ)⁻¹, 4⁻¹, 6⁻¹], ![6⁻¹, 5⁻¹, 7⁻¹], ![4⁻¹, 3⁻¹, 5⁻¹]] 2 1| ≤
          |vT 2| at hmax0
        rw [show vT 2 = greenMatrix x y 2 2 from rfl,
          acagpWitness_greenMatrix_apply 2 2] at hmax0
        norm_num at hmax0
    rw [classicalACAInit_def]
    dsimp only
    simp only [Fin.sum_univ_zero, sub_zero]
    rw [hi]
    simp only [hv_nz, ↓reduceIte]
    rw [hj]
    congr 1
  have haca_stop : classicalACAShouldStop epsACA (classicalACAInit (Fin 3) (Fin 3))
      (classicalACAStep (greenMatrix x y) rowRule (classicalACAInit (Fin 3) (Fin 3))) := by
    rw [classicalACAShouldStop_iff]
    left
    refine ⟨?_, ?_⟩
    · rw [haca_step1]; simp
    · rw [haca_step1]
      dsimp only
      set u_k := acaSkeletonCol (greenMatrix x y 2 1) (fun i ↦ greenMatrix x y i 1)
      set v_k := acaSkeletonRow (greenMatrix x y 2 1) (fun j ↦ greenMatrix x y 2 j)
      have hsq : Real.sqrt (0 + 2 * 0 + ‖WithLp.toLp 2 u_k‖ ^ 2 * ‖WithLp.toLp 2 v_k‖ ^ 2) =
          ‖WithLp.toLp 2 u_k‖ * ‖WithLp.toLp 2 v_k‖ := by
        simp only [zero_add, mul_zero, ← mul_pow,
          Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      rw [hsq, show epsACA = 1 from rfl, one_mul]
  have haca_run : runClassicalACA (greenMatrix x y) rowRule epsACA =
      classicalACAStep (greenMatrix x y) rowRule (classicalACAInit (Fin 3) (Fin 3)) := by
    classical
    rw [runClassicalACA_def, Fintype.card_fin]
    rw [classicalACALoop_def]
    change (Nat.rec (motive := fun _ ↦
        ClassicalACAState (Fin 3) (Fin 3) → ClassicalACAState (Fin 3) (Fin 3) × ℕ)
      (fun s ↦ (s, 0))
      (fun _ step s ↦
        if classicalACAShouldStop epsACA s (classicalACAStep (greenMatrix x y) rowRule s) then
          (classicalACAStep (greenMatrix x y) rowRule s, 1)
        else
          ((step (classicalACAStep (greenMatrix x y) rowRule s)).1,
            (step (classicalACAStep (greenMatrix x y) rowRule s)).2 + 1))
      (2 + 1) (classicalACAInit (Fin 3) (Fin 3))).1 = _
    dsimp only
    simp only [haca_stop, ↓reduceIte]
  have haca_rk : (runClassicalACA (greenMatrix x y) rowRule epsACA).rank = 1 := by
    rw [haca_run, haca_step1]
  have haca_out : (runClassicalACA (greenMatrix x y) rowRule epsACA).output =
      rankOneCross (greenMatrix x y) 2 1 := by
    obtain ⟨hout, _, _, _⟩ := runClassicalACA_output_eq_acaApprox (greenMatrix x y) rowRule epsACA
    rw [hout]
    have hp0 : (runClassicalACA (greenMatrix x y) rowRule epsACA).pivotSeq 0 = (2, 1) := by
      rw [haca_run, haca_step1]
      simp [ClassicalACAState.pivotSeq_def, Fin.snoc]
    have hcongr : acaApprox (greenMatrix x y)
        (runClassicalACA (greenMatrix x y) rowRule epsACA).pivotSeq
        (runClassicalACA (greenMatrix x y) rowRule epsACA).rank =
        acaApprox (greenMatrix x y) (fun _ ↦ (2, 1)) 1 := by
      rw [haca_rk]
      exact acaApprox_congr _ fun l hl ↦ by obtain rfl : l = 0 := Nat.lt_one_iff.mp hl; exact hp0
    rw [hcongr, acaApprox_eq_sum_rankOneCross, Finset.sum_range_one, acaResidual_zero]
  refine ⟨x, y, cfg, rowRule, epsACA, hdist_pos, hadm, hagp_rk, haca_rk, ?_⟩
  rw [hagp_out, haca_out]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    acagpWitness_frobenius_sq, acagpWitness_frobenius_sq]
  simp only [Matrix.sub_apply, rankOneCross_apply, Fin.sum_univ_three]
  rw [acagpWitness_greenMatrix_apply 0 0, acagpWitness_greenMatrix_apply 0 1,
    acagpWitness_greenMatrix_apply 0 2, acagpWitness_greenMatrix_apply 1 0,
    acagpWitness_greenMatrix_apply 1 1, acagpWitness_greenMatrix_apply 1 2,
    acagpWitness_greenMatrix_apply 2 0, acagpWitness_greenMatrix_apply 2 1,
    acagpWitness_greenMatrix_apply 2 2]
  norm_num

end GreenSuperiorityWitness

end Papers.arxiv_2502_03886
