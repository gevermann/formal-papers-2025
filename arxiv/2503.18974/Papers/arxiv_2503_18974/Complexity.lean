module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Swastik Bhandari, "A Frequency-Based Algorithm for the Maximal Square Problem in Binary Matrices",
arXiv:2503.18974 (v4), https://arxiv.org/abs/2503.18974. Original paper copyright (c) 2025-2026
Swastik Bhandari, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Computability.QueryComplexity.StepCountedOracle
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2503_18974.Correctness

/-!
# Time Complexity, Space Complexity, and Query Lower Bound

This module formalizes Section 3.4 of `arXiv:2503.18974v4` (and Section 4.2, Theorems 3–5 and
Corollary 2 of the earlier `v1` preprint):
1. A deterministic step-counted oracle decision tree `Matrix.freqSquareAlg` over
   `_root_.QueryComplexity.OracleAlg (Fin m × Fin n) (fun _ ↦ Bool) ℕ`, proving exact functional
   agreement with `Matrix.maximalSquareAreaAlg` (and `Matrix.maxSquareArea`) and exact query count
   $m \cdot n$.
2. **Time Complexity** (Sec. 3.4 of `v4`; Theorem 3 of `v1`): explicit worst-case step bound
   `8 * (m * n) + m + n + 4` (and `17 * (m * n)` for $m, n \ge 1$) and asymptotic $O(mn)$ bound
   along `Filter.atTop ×ˢ Filter.atTop`.
3. **Space Complexity** (Sec. 3.4 of `v4`; Theorem 4 of `v1`): explicit register-space equivalence
   `Matrix.FreqSquareState n ≃ (Fin (freqSquareWordCount n) → ℕ)` where `freqSquareWordCount n =
   n + 3` ($n$ frequency words plus $3$ scalar words), value bounds along every reachable step
   (`freq j ≤ m`, scalars `≤ min m n + 1`), and $O(n)$ / $\Theta(n)$ asymptotic register count
   bounds.
4. **Computational Lower Bound & Asymptotic Optimality** (Theorem 5 & Corollary 2 of `v1`):
   query-set indistinguishability (`QueryComplexity.OracleAlg.run_eq_of_eqOn_queriedSet`),
   adversarial proof showing every correct deterministic query algorithm (or `DTree`) must query
   all $m \cdot n$ cells on the all-zero matrix, exact query optimality of `Matrix.freqSquareAlg`,
   and $\Theta(mn)$ worst-case step optimality.

## Main declarations (inside `Papers.arxiv_2503_18974`)

- `Matrix.matrixOracle`, `Matrix.freqSquareCellAlg`, `Matrix.freqSquareRowAlg`,
  `Matrix.freqSquareAlg`, `Matrix.run_freqSquareAlg`, `Matrix.queries_freqSquareAlg`:
  step-counted oracle realization of Algorithm 1.
- `Matrix.freqSquareAlg_hasStepBound`, `Matrix.worstCaseSteps_freqSquareAlg_le`,
  `Matrix.freqSquareAlg_time_isBigO`: Time Complexity (Sec. 3.4 of `v4`; Theorem 3 of `v1`).
- `Matrix.freqSquareWordCount`, `Matrix.freqSquareStateEquiv`, `Matrix.runRowsPrefix_scalars_le`,
  `Matrix.stepRowPrefix_scalars_le`, `Matrix.space_wordCount_isBigO`,
  `Matrix.space_wordCount_isTheta`: Space Complexity (Sec. 3.4 of `v4`; Theorem 4 of `v1`).
- `QueryComplexity.OracleAlg.queriedSet`,
  `QueryComplexity.OracleAlg.run_eq_of_eqOn_queriedSet`,
  `Matrix.lower_bound_queries_of_correct_area`, `Matrix.lower_bound_steps_of_correct_area`,
  `Matrix.lower_bound_worstCaseSteps_of_correct_area`,
  `Matrix.lower_bound_worstCaseSteps_isOmega`, `Matrix.lower_bound_dtree_cost_of_correct_area`,
  `Matrix.worstCaseQueries_freqSquareAlg`, `Matrix.freqSquareAlg_query_optimal`,
  `Matrix.freqSquareAlg_time_isTheta`: Theorem 5 and Corollary 2 (`v1`).

## Source correspondence

- `main.tex` (`arXiv:2503.18974v4`, Sec. 3.4; earlier `v1` Theorem 3):
  `Matrix.freqSquareAlg_hasStepBound`, `Matrix.worstCaseSteps_freqSquareAlg_le`,
  `Matrix.freqSquareAlg_time_isBigO`.
- `main.tex` (`arXiv:2503.18974v4`, Sec. 3.4; earlier `v1` Theorem 4):
  `Matrix.freqSquareWordCount`, `Matrix.freqSquareStateEquiv`, `Matrix.runRowsPrefix_freq_le`,
  `Matrix.runRowsPrefix_scalars_le`, `Matrix.stepRowPrefix_scalars_le`,
  `Matrix.space_wordCount_isBigO`, `Matrix.space_wordCount_isTheta`.
- Earlier `v1` preprint (Theorem 5):
  `Matrix.lower_bound_queries_of_correct_area`, `Matrix.lower_bound_steps_of_correct_area`,
  `Matrix.lower_bound_worstCaseSteps_of_correct_area`,
  `Matrix.lower_bound_worstCaseSteps_isOmega`,
  `Matrix.lower_bound_dtree_cost_of_correct_area`.
- Earlier `v1` preprint (Corollary 2):
  `Matrix.worstCaseQueries_freqSquareAlg`, `Matrix.freqSquareAlg_query_optimal`,
  `Matrix.freqSquareAlg_time_isTheta`.
-/

public section

namespace Papers.arxiv_2503_18974

namespace QueryComplexity.OracleAlg

section QueriedSet

open _root_.QueryComplexity
open _root_.QueryComplexity.OracleAlg

/-- Finset of oracle queries inspected along the execution path of `alg` against oracle `O`. -/
@[expose] def queriedSet {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (alg : OracleAlg Q A R) (O : ∀ q : Q, A q) : Finset Q :=
  match alg with
  | .pure _ => ∅
  | .step _ next => queriedSet next O
  | .query q next => insert q (queriedSet (next (O q)) O)

/-- Definitional unfolding of `Papers.arxiv_2503_18974.QueryComplexity.OracleAlg.queriedSet`. -/
lemma queriedSet_def {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (alg : OracleAlg Q A R) (O : ∀ q : Q, A q) :
    queriedSet alg O =
      match alg with
      | .pure _ => ∅
      | .step _ next => queriedSet next O
      | .query q next => insert q (queriedSet (next (O q)) O) := by
  cases alg <;> rfl

@[simp, grind =]
lemma queriedSet_pure {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (ret : R) (O : ∀ q : Q, A q) :
    queriedSet (OracleAlg.pure (Q := Q) (A := A) ret) O = ∅ := rfl

@[simp, grind =]
lemma queriedSet_step {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (cost : ℕ) (next : OracleAlg Q A R) (O : ∀ q : Q, A q) :
    queriedSet (OracleAlg.step cost next) O = queriedSet next O := rfl

@[simp, grind =]
lemma queriedSet_query {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (q : Q) (next : A q → OracleAlg Q A R) (O : ∀ q : Q, A q) :
    queriedSet (OracleAlg.query q next) O = insert q (queriedSet (next (O q)) O) := rfl

/-- The number of distinct queries issued against oracle `O` never exceeds `alg.queries O`. -/
theorem card_queriedSet_le_queries {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (alg : OracleAlg Q A R) (O : ∀ q : Q, A q) :
    (queriedSet alg O).card ≤ alg.queries O := by
  induction alg with
  | pure _ => simp
  | step cost next ih => simp [ih]
  | query q next ih =>
    simp only [queriedSet_query, queries_query]
    exact (Finset.card_insert_le q _).trans (Nat.add_comm 1 _ ▸ Nat.add_le_add_left (ih (O q)) 1)

/-- Oracle indistinguishability lemma: if two dependent oracles `O₁` and `O₂` agree on every
query in `queriedSet alg O₁`, then `alg` produces the exact same output on both oracles. -/
theorem run_eq_of_eqOn_queriedSet {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (alg : OracleAlg Q A R) {O₁ O₂ : ∀ q : Q, A q}
    (hAgree : ∀ q ∈ queriedSet alg O₁, O₁ q = O₂ q) :
    alg.run O₁ = alg.run O₂ := by
  induction alg with
  | pure _ => rfl
  | step cost next ih =>
    simp only [run_step]
    exact ih fun q hq ↦ hAgree q (by simpa using hq)
  | query q next ih =>
    simp only [run_query]
    have hq : O₁ q = O₂ q := hAgree q (by simp)
    have hnext := ih (O₁ q) fun q' hq' ↦ hAgree q' (by simp [hq'])
    exact hnext.trans (congrArg (fun a ↦ (next a).run O₂) hq)

end QueriedSet

end QueryComplexity.OracleAlg

namespace Matrix

section OracleImplementation

open _root_.QueryComplexity

/-- Oracle view of a binary matrix $M \in \{\mathrm{false}, \mathrm{true}\}^{m \times n}$,
answering queries $(i, j) \in \mathrm{Fin}\,m \times \mathrm{Fin}\,n$ with entry $M_{i, j}$. -/
@[expose] def matrixOracle {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    ∀ _ : Fin m × Fin n, Bool :=
  fun p ↦ M p.1 p.2

/-- Definitional equality for `Matrix.matrixOracle`. -/
lemma matrixOracle_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    matrixOracle M = fun p ↦ M p.1 p.2 := rfl

@[simp, grind =]
lemma matrixOracle_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (p : Fin m × Fin n) :
    matrixOracle M p = M p.1 p.2 := rfl

/-- Step-counted oracle subroutine for one inner-loop cell $(i, j)$ of Algorithm 1:
issues $1$ query for $M_{i, j}$ and charges the exact $O(1)$ local comparison/update steps. -/
@[expose] def freqSquareCellAlg (m n : ℕ) (i : Fin m) (s : FreqSquareState n) (j : Fin n) :
    OracleAlg (Fin m × Fin n) (fun _ ↦ Bool) (FreqSquareState n) :=
  (OracleAlg.singleQuery (Q := Fin m × Fin n) (A := fun _ ↦ Bool) (i, j)).bind fun val ↦
    .step
      (if val then
        if s.checkMaxSideLength ≤ s.freq j + 1 then
          if s.checkMaxSideLength = s.counter + 1 then 6 else 3
        else 3
      else 2)
      (.pure (stepCell s j val))

/-- Definitional equality for `Matrix.freqSquareCellAlg`. -/
lemma freqSquareCellAlg_def (m n : ℕ) (i : Fin m) (s : FreqSquareState n) (j : Fin n) :
    freqSquareCellAlg m n i s j =
      (OracleAlg.singleQuery (Q := Fin m × Fin n) (A := fun _ ↦ Bool) (i, j)).bind fun val ↦
        .step
          (if val then
            if s.checkMaxSideLength ≤ s.freq j + 1 then
              if s.checkMaxSideLength = s.counter + 1 then 6 else 3
            else 3
          else 2)
          (.pure (stepCell s j val)) := rfl

@[simp, grind =]
lemma run_freqSquareCellAlg {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (s : FreqSquareState n) (j : Fin n) :
    (freqSquareCellAlg m n i s j).run (matrixOracle M) = stepCell s j (M i j) := by
  simp [freqSquareCellAlg_def]

@[simp, grind =]
lemma queries_freqSquareCellAlg {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (s : FreqSquareState n) (j : Fin n) :
    (freqSquareCellAlg m n i s j).queries (matrixOracle M) = 1 := by
  simp [freqSquareCellAlg_def]

lemma steps_freqSquareCellAlg_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (s : FreqSquareState n) (j : Fin n) :
    (freqSquareCellAlg m n i s j).steps (matrixOracle M) ≤ 8 := by
  rw [freqSquareCellAlg_def, OracleAlg.steps_bind, OracleAlg.steps_singleQuery,
    OracleAlg.run_singleQuery, OracleAlg.steps_step, OracleAlg.steps_pure, Nat.add_zero]
  split_ifs <;> omega

/-- Step-counted oracle subroutine for one row $i$ of Algorithm 1:
charges $1$ step for the start-of-row `counter := 0` reset (`Matrix.startRow`) and then folds
`Matrix.freqSquareCellAlg` over `j : Fin n`. -/
@[expose] def freqSquareRowAlg (m n : ℕ) (s : FreqSquareState n) (i : Fin m) :
    OracleAlg (Fin m × Fin n) (fun _ ↦ Bool) (FreqSquareState n) :=
  .step 1 (OracleAlg.foldFin n (freqSquareCellAlg m n i) (startRow s))

/-- Definitional equality for `Matrix.freqSquareRowAlg`. -/
lemma freqSquareRowAlg_def (m n : ℕ) (s : FreqSquareState n) (i : Fin m) :
    freqSquareRowAlg m n s i =
      .step 1 (OracleAlg.foldFin n (freqSquareCellAlg m n i) (startRow s)) := rfl

@[simp, grind =]
lemma run_freqSquareRowAlg {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (s : FreqSquareState n) (i : Fin m) :
    (freqSquareRowAlg m n s i).run (matrixOracle M) = stepRow s (fun j ↦ M i j) := by
  rw [freqSquareRowAlg_def, OracleAlg.run_step, OracleAlg.run_foldFin, stepRow_eq_foldl]
  simp only [run_freqSquareCellAlg]

@[simp, grind =]
lemma queries_freqSquareRowAlg {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (s : FreqSquareState n) (i : Fin m) :
    (freqSquareRowAlg m n s i).queries (matrixOracle M) = n := by
  rw [freqSquareRowAlg_def, OracleAlg.queries_step, OracleAlg.queries_foldFin_eq_sum]
  simp [queries_freqSquareCellAlg]

lemma steps_freqSquareRowAlg_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (s : FreqSquareState n) (i : Fin m) :
    (freqSquareRowAlg m n s i).steps (matrixOracle M) ≤ n * 8 + 1 := by
  rw [freqSquareRowAlg_def, OracleAlg.steps_step, Nat.add_comm]
  exact Nat.add_le_add_right
    (OracleAlg.steps_foldFin_le fun acc j ↦ steps_freqSquareCellAlg_le M i acc j) 1

/-- Exact step count of `Matrix.freqSquareRowAlg` when $n = 0$: $1$ step for the row-start
reset `counter := 0`. -/
lemma steps_freqSquareRowAlg_zero {m : ℕ} (M : Matrix (Fin m) (Fin 0) Bool)
    (s : FreqSquareState 0) (i : Fin m) :
    (freqSquareRowAlg m 0 s i).steps (matrixOracle M) = 1 := by
  rw [freqSquareRowAlg_def, OracleAlg.steps_step, OracleAlg.foldFin_zero, OracleAlg.steps_pure]

/-- Full step-counted oracle decision tree realizing Algorithm 1 on
$m \times n$ binary matrices: charges $n + 3$ initialization steps (`freq[0..n-1] <- 0` plus the
$3$ scalar initializations), scans all $m$ rows sequentially, and charges $1$ final squaring step
to return `foundMaxWidth * foundMaxWidth`. -/
@[expose] def freqSquareAlg (m n : ℕ) : OracleAlg (Fin m × Fin n) (fun _ ↦ Bool) ℕ :=
  ((OracleAlg.foldFin m (freqSquareRowAlg m n) (initFreqSquareState n)).mapWithCost 1
    (fun s ↦ s.foundMaxWidth * s.foundMaxWidth)).addCost (n + 3)

/-- Definitional equality for `Matrix.freqSquareAlg`. -/
lemma freqSquareAlg_def (m n : ℕ) :
    freqSquareAlg m n =
      ((OracleAlg.foldFin m (freqSquareRowAlg m n) (initFreqSquareState n)).mapWithCost 1
        (fun s ↦ s.foundMaxWidth * s.foundMaxWidth)).addCost (n + 3) := rfl

/-- Exact functional correctness of `Matrix.freqSquareAlg`: on every matrix $M$, executing
`freqSquareAlg m n` against `matrixOracle M` returns `Matrix.maximalSquareAreaAlg M`. -/
@[simp, grind =]
theorem run_freqSquareAlg {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    (freqSquareAlg m n).run (matrixOracle M) = maximalSquareAreaAlg M := by
  rw [freqSquareAlg_def, OracleAlg.run_addCost, OracleAlg.run_mapWithCost, OracleAlg.run_foldFin]
  simp only [run_freqSquareRowAlg]
  rw [maximalSquareAreaAlg_def, maximalSquareSideAlg_def, runFreqSquare_eq_foldl]

/-- Direct geometric correctness of `Matrix.freqSquareAlg`: returns `Matrix.maxSquareArea M`. -/
theorem run_freqSquareAlg_eq_maxSquareArea {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    (freqSquareAlg m n).run (matrixOracle M) = maxSquareArea M := by
  rw [run_freqSquareAlg, maximalSquareAreaAlg_eq_maxSquareArea]

/-- Exact query count of `Matrix.freqSquareAlg` on any $m \times n$ binary matrix: $m \cdot n$. -/
@[simp, grind =]
theorem queries_freqSquareAlg {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    (freqSquareAlg m n).queries (matrixOracle M) = m * n := by
  rw [freqSquareAlg_def, OracleAlg.queries_addCost, OracleAlg.queries_mapWithCost,
    OracleAlg.queries_foldFin_eq_sum]
  simp [queries_freqSquareRowAlg]

end OracleImplementation

section TimeComplexity

open Asymptotics Filter _root_.QueryComplexity

/-- **Theorem 3 (Time Complexity — Explicit Worst-Case Step Bound)**: for all $m, n \in \mathbb{N}$,
`Matrix.freqSquareAlg m n` satisfies `HasStepBound matrixOracle (8 * (m * n) + m + n + 4)`. -/
theorem freqSquareAlg_hasStepBound (m n : ℕ) :
    (freqSquareAlg m n).HasStepBound (matrixOracle (m := m) (n := n))
      (8 * (m * n) + m + n + 4) := by
  intro M
  rw [freqSquareAlg_def, OracleAlg.steps_addCost, OracleAlg.steps_mapWithCost]
  have hfold : (OracleAlg.foldFin m (freqSquareRowAlg m n) (initFreqSquareState n)).steps
      (matrixOracle M) ≤ m * (n * 8 + 1) :=
    OracleAlg.steps_foldFin_le fun acc i ↦ steps_freqSquareRowAlg_le M acc i
  nlinarith

/-- Explicit step bound for `Matrix.freqSquareAlg` when $1 \le m$ and $1 \le n$. -/
theorem steps_freqSquareAlg_le_of_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (M : Matrix (Fin m) (Fin n) Bool) :
    (freqSquareAlg m n).steps (matrixOracle M) ≤ 17 * (m * n) := by
  have hstep := freqSquareAlg_hasStepBound m n M
  have hmle : m ≤ m * n := Nat.le_mul_of_pos_right m hn
  have hnle : n ≤ m * n := Nat.le_mul_of_pos_left n hm
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
  omega

/-- Explicit upper bound on `worstCaseSteps` for `Matrix.freqSquareAlg`. -/
theorem worstCaseSteps_freqSquareAlg_le (m n : ℕ) :
    (freqSquareAlg m n).worstCaseSteps (matrixOracle (m := m) (n := n)) ≤
      8 * (m * n) + m + n + 4 :=
  (OracleAlg.worstCaseSteps_le_iff _ _ _).mpr (freqSquareAlg_hasStepBound m n)

/-- **Theorem 3 (Time Complexity — Asymptotic $O(mn)$)**: the worst-case step complexity of
`Matrix.freqSquareAlg` is $O(mn)$ as $(m, n) \to (\infty, \infty)$. -/
theorem freqSquareAlg_time_isBigO :
    (fun p : ℕ × ℕ ↦
        (((freqSquareAlg p.1 p.2).worstCaseSteps (matrixOracle (m := p.1) (n := p.2)) : ℕ) : ℝ))
      =O[Filter.atTop ×ˢ Filter.atTop]
      fun p : ℕ × ℕ ↦ ((p.1 * p.2 : ℕ) : ℝ) := by
  refine IsBigO.of_bound 17 ?_
  rw [Filter.eventually_prod_iff]
  refine ⟨fun m ↦ 1 ≤ m, Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩,
    fun n ↦ 1 ≤ n, Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩, ?_⟩
  intro m hm n hn
  have hsteps :
      (freqSquareAlg m n).worstCaseSteps (matrixOracle (m := m) (n := n)) ≤
        17 * (m * n) :=
    (OracleAlg.worstCaseSteps_le_iff _ _ _).mpr fun M ↦ steps_freqSquareAlg_le_of_pos hm hn M
  have hle :
      ((freqSquareAlg m n).worstCaseSteps (matrixOracle (m := m) (n := n)) : ℝ) ≤
        17 * ((m * n : ℕ) : ℝ) := by
    exact_mod_cast hsteps
  simpa [Real.norm_natCast] using hle

end TimeComplexity

section SpaceComplexity

open Asymptotics Filter

/-- Total number of integer words/registers maintained by `Matrix.FreqSquareState n`:
$n$ frequency array entries plus $3$ scalar registers (`foundMaxWidth`, `checkMaxSideLength`,
`counter`). -/
@[expose] def freqSquareWordCount (n : ℕ) : ℕ := n + 3

/-- Definitional equality for `Matrix.freqSquareWordCount`. -/
lemma freqSquareWordCount_def (n : ℕ) : freqSquareWordCount n = n + 3 := rfl

/-- Explicit bijection `Matrix.FreqSquareState n ≃ (Fin (freqSquareWordCount n) → ℕ)`, showing that
the algorithm state consists of exactly `freqSquareWordCount n = n + 3` integer registers
(`n` entries of `freq` plus `3` scalars). -/
@[expose]
def freqSquareStateEquiv (n : ℕ) : FreqSquareState n ≃ (Fin (freqSquareWordCount n) → ℕ) where
  toFun s idx :=
    if h : idx.1 < n then s.freq ⟨idx.1, h⟩
    else if idx.1 = n then s.foundMaxWidth
    else if idx.1 = n + 1 then s.checkMaxSideLength
    else s.counter
  invFun v :=
    { freq := fun j ↦ v ⟨j.1, by dsimp [freqSquareWordCount]; omega⟩
      foundMaxWidth := v ⟨n, by dsimp [freqSquareWordCount]; omega⟩
      checkMaxSideLength := v ⟨n + 1, by dsimp [freqSquareWordCount]; omega⟩
      counter := v ⟨n + 2, by dsimp [freqSquareWordCount]; omega⟩ }
  left_inv s := by
    ext j
    · simp [j.isLt]
    · simp
    · simp
    · simp
  right_inv v := by
    funext idx
    have hlt : idx.1 < n + 3 := idx.isLt
    by_cases h0 : idx.1 < n
    · simp [h0]
    · rcases (show idx.1 = n ∨ idx.1 = n + 1 ∨ idx.1 = n + 2 by omega) with h1 | h2 | h3
      · have hidx : idx = ⟨n, by dsimp [freqSquareWordCount]; omega⟩ := Fin.ext h1
        rw [hidx]; simp
      · have hidx : idx = ⟨n + 1, by dsimp [freqSquareWordCount]; omega⟩ := Fin.ext h2
        rw [hidx]; simp
      · have hidx : idx = ⟨n + 2, by dsimp [freqSquareWordCount]; omega⟩ := Fin.ext h3
        rw [hidx]; simp

/-- Column frequency register upper bound: throughout outer-loop prefixes, `freq j ≤ r ≤ m`. -/
theorem runRowsPrefix_freq_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    {r : ℕ} (hr : r ≤ m) (j : Fin n) :
    (runRowsPrefix M r hr).freq j ≤ m := by
  rw [outer_loop_invariant]
  exact (colConsecOnes_le M hr j).trans hr

/-- Scalar register bounds at every outer-loop boundary: `foundMaxWidth ≤ min m n`,
`checkMaxSideLength ≤ min m n + 1`, and `counter ≤ min m n`. -/
theorem runRowsPrefix_scalars_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    {r : ℕ} (hr : r ≤ m) :
    (runRowsPrefix M r hr).foundMaxWidth ≤ min m n ∧
      (runRowsPrefix M r hr).checkMaxSideLength ≤ min m n + 1 ∧
      (runRowsPrefix M r hr).counter ≤ min m n := by
  have hUpR : HasSquareUpToRow M r (runRowsPrefix M r hr).foundMaxWidth :=
    (le_runRowsPrefix_foundMaxWidth_iff M hr _).mp le_rfl
  have hUpM : HasSquareOfOnes M (runRowsPrefix M r hr).foundMaxWidth :=
    (hasSquareUpToRow_m_iff M).mp (hUpR.mono_row hr)
  have hMin : (runRowsPrefix M r hr).foundMaxWidth ≤ min m n := hUpM.le_min
  obtain ⟨hs, hc⟩ := runRowsPrefix_invariants M hr
  exact ⟨hMin, by omega, by omega⟩

/-- Register value bounds at every inner-loop step `stepRowPrefix` during row `i : Fin m`:
all `freq j ≤ m`, `foundMaxWidth ≤ min m n`, `checkMaxSideLength ≤ min m n + 1`, and
`counter ≤ min m n`. -/
theorem stepRowPrefix_scalars_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) {k : ℕ} (hk : k ≤ n) :
    (∀ j : Fin n, (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
        (fun c ↦ M i c) k hk).freq j ≤ m) ∧
      (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
        (fun c ↦ M i c) k hk).foundMaxWidth ≤ min m n ∧
      (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
        (fun c ↦ M i c) k hk).checkMaxSideLength ≤ min m n + 1 ∧
      (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
        (fun c ↦ M i c) k hk).counter ≤ min m n := by
  have hMono : (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
        (fun c ↦ M i c) k hk).foundMaxWidth ≤
      (runRowsPrefix M (i.1 + 1) i.isLt).foundMaxWidth := by
    rw [runRowsPrefix_succ, stepRow_def]
    exact stepRowPrefix_foundMaxWidth_mono _ _ hk le_rfl
  have hNext := (runRowsPrefix_scalars_le M i.isLt).1
  have hFound : (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
      (fun c ↦ M i c) k hk).foundMaxWidth ≤ min m n := hMono.trans hNext
  obtain ⟨hs, _⟩ := runRowsPrefix_invariants M (Nat.le_of_lt i.isLt)
  have hTh := stepRowPrefix_threshold_invariant
    (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
    (fun c ↦ M i c) hk (by simpa using hs) (by simp; omega)
  refine ⟨fun j ↦ ?_, hFound, by omega, by omega⟩
  rw [stepRowPrefix_freq, startRow_freq]
  split_ifs with hjk hM
  · have hsub : (⟨i.1, i.isLt⟩ : Fin m) = i := Fin.ext rfl
    have hEq : (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)).freq j + 1 =
        colConsecOnes M (i.1 + 1) i.isLt j := by
      simp [colConsecOnes_succ, hsub, hM, outer_loop_invariant]
    rw [hEq]
    exact (colConsecOnes_le M i.isLt j).trans i.isLt
  · exact Nat.zero_le m
  · exact runRowsPrefix_freq_le M (Nat.le_of_lt i.isLt) j

/-- **Theorem 4 (Space Complexity — Asymptotic $O(n)$)**: the state register count `n + 3`
is $O(n)$ as $n \to \infty$. -/
theorem space_wordCount_isBigO :
    (fun n : ℕ ↦ ((freqSquareWordCount n : ℕ) : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) := by
  refine IsBigO.of_bound 4 ?_
  refine (Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩).mono fun n hn ↦ ?_
  have hle : (freqSquareWordCount n : ℝ) ≤ 4 * (n : ℝ) := by
    rw [freqSquareWordCount_def]
    exact_mod_cast (by omega : n + 3 ≤ 4 * n)
  simpa [Real.norm_natCast] using hle

/-- **Theorem 4 (Space Complexity — Tight $\Theta(n)$)**: the state register count `n + 3`
is $\Theta(n)$ as $n \to \infty$. -/
theorem space_wordCount_isTheta :
    (fun n : ℕ ↦ ((freqSquareWordCount n : ℕ) : ℝ)) =Θ[Filter.atTop] fun n : ℕ ↦ (n : ℝ) := by
  refine ⟨space_wordCount_isBigO, IsBigO.of_bound 1 ?_⟩
  refine Filter.Eventually.of_forall fun n ↦ ?_
  have hle : (n : ℝ) ≤ 1 * (freqSquareWordCount n : ℝ) := by
    rw [freqSquareWordCount_def]
    exact_mod_cast (by omega : n ≤ 1 * (n + 3))
  simpa [Real.norm_natCast] using hle

end SpaceComplexity

section LowerBoundAndOptimality

open Asymptotics Filter _root_.QueryComplexity

/-- Binary matrix with all entries `false`. -/
@[expose] def allZeroMatrix (m n : ℕ) : Matrix (Fin m) (Fin n) Bool :=
  _root_.Matrix.of fun _ _ ↦ false

/-- Binary matrix with a single `true` entry at cell `p` and `false` elsewhere. -/
@[expose] def singleOneMatrix {m n : ℕ} (p : Fin m × Fin n) : Matrix (Fin m) (Fin n) Bool :=
  _root_.Matrix.of fun i j ↦ decide ((i, j) = p)

@[simp, grind =]
lemma allZeroMatrix_apply {m n : ℕ} (i : Fin m) (j : Fin n) :
    allZeroMatrix m n i j = false := rfl

@[simp, grind =]
lemma singleOneMatrix_apply {m n : ℕ} (p : Fin m × Fin n) (i : Fin m) (j : Fin n) :
    singleOneMatrix p i j = decide ((i, j) = p) := rfl

/-- The all-zero binary matrix has maximal square side length $0$. -/
@[simp, grind =]
theorem maxSquareSide_allZeroMatrix (m n : ℕ) :
    maxSquareSide (allZeroMatrix m n) = 0 := by
  rw [maxSquareSide_eq_iff]
  refine ⟨hasSquareOfOnes_zero _, fun h1 ↦ ?_⟩
  rw [hasSquareOfOnes_iff_nat] at h1
  rcases h1 with ⟨r₀, c₀, hr, hc, hM⟩
  have := hM 0 0 Nat.zero_lt_one Nat.zero_lt_one
  simp at this

/-- The all-zero binary matrix has maximal square area $0$. -/
@[simp, grind =]
theorem maxSquareArea_allZeroMatrix (m n : ℕ) :
    maxSquareArea (allZeroMatrix m n) = 0 := by
  simp [maxSquareArea_def]

/-- A matrix with a single `true` entry at `p` has maximal square side length $1$. -/
@[simp, grind =]
theorem maxSquareSide_singleOneMatrix {m n : ℕ} (p : Fin m × Fin n) :
    maxSquareSide (singleOneMatrix p) = 1 := by
  rw [maxSquareSide_eq_iff]
  constructor
  · rw [hasSquareOfOnes_iff_nat]
    refine ⟨p.1.1, p.2.1, p.1.isLt, p.2.isLt, fun dr dc hdr hdc ↦ ?_⟩
    have hdr0 : dr = 0 := by omega
    have hdc0 : dc = 0 := by omega
    subst hdr0 hdc0
    simp
  · intro h2
    rw [hasSquareOfOnes_iff_nat] at h2
    rcases h2 with ⟨r₀, c₀, hr, hc, hM⟩
    have h00 := hM 0 0 (by omega) (by omega)
    have h01 := hM 0 1 (by omega) (by omega)
    simp only [singleOneMatrix_apply, decide_eq_true_eq, Prod.ext_iff, Fin.ext_iff] at h00 h01
    omega

/-- A matrix with a single `true` entry at `p` has maximal square area $1$. -/
@[simp, grind =]
theorem maxSquareArea_singleOneMatrix {m n : ℕ} (p : Fin m × Fin n) :
    maxSquareArea (singleOneMatrix p) = 1 := by
  simp [maxSquareArea_def]

private lemma queriedSet_eq_univ_of_adversary {m n : ℕ}
    (alg : OracleAlg (Fin m × Fin n) (fun _ ↦ Bool) ℕ)
    (hZero : alg.run (matrixOracle (allZeroMatrix m n)) = 0)
    (hSingle : ∀ p : Fin m × Fin n, alg.run (matrixOracle (singleOneMatrix p)) ≠ 0) :
    QueryComplexity.OracleAlg.queriedSet alg (matrixOracle (allZeroMatrix m n)) = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro p
  by_contra hp
  have hAgree : ∀ q ∈ QueryComplexity.OracleAlg.queriedSet alg (matrixOracle (allZeroMatrix m n)),
      matrixOracle (allZeroMatrix m n) q = matrixOracle (singleOneMatrix p) q := by
    intro q hq
    have hne : q ≠ p := fun hqp ↦ hp (hqp ▸ hq)
    simp [hne]
  have hEq := QueryComplexity.OracleAlg.run_eq_of_eqOn_queriedSet alg hAgree
  rw [hZero] at hEq
  exact hSingle p hEq.symm

/-- **Theorem 5 (Computational Lower Bound — Query Set)**: every deterministic oracle algorithm
that correctly computes `Matrix.maxSquareArea` on all $m \times n$ binary matrices must inspect
all $m \cdot n$ cells on the all-zero matrix. -/
theorem queriedSet_allZero_eq_univ_of_correct_area {m n : ℕ}
    (alg : OracleAlg (Fin m × Fin n) (fun _ ↦ Bool) ℕ)
    (hCorr : ∀ M : Matrix (Fin m) (Fin n) Bool, alg.run (matrixOracle M) = maxSquareArea M) :
    QueryComplexity.OracleAlg.queriedSet alg (matrixOracle (allZeroMatrix m n)) = Finset.univ :=
  queriedSet_eq_univ_of_adversary alg
    (by rw [hCorr, maxSquareArea_allZeroMatrix])
    (fun p ↦ by rw [hCorr, maxSquareArea_singleOneMatrix]; exact Nat.one_ne_zero)

/-- **Theorem 5 (Computational Lower Bound — Query Count)**: every correct deterministic oracle
algorithm requires at least $m \cdot n$ queries on the all-zero matrix (and in worst case). -/
theorem lower_bound_queries_of_correct_area {m n : ℕ}
    (alg : OracleAlg (Fin m × Fin n) (fun _ ↦ Bool) ℕ)
    (hCorr : ∀ M : Matrix (Fin m) (Fin n) Bool, alg.run (matrixOracle M) = maxSquareArea M) :
    m * n ≤ alg.queries (matrixOracle (allZeroMatrix m n)) := by
  have hcard : m * n =
      (QueryComplexity.OracleAlg.queriedSet alg (matrixOracle (allZeroMatrix m n))).card := by
    rw [queriedSet_allZero_eq_univ_of_correct_area alg hCorr, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  rw [hcard]
  exact QueryComplexity.OracleAlg.card_queriedSet_le_queries alg _

/-- **Theorem 5 (Computational Lower Bound — Step Count)**: every correct deterministic oracle
algorithm takes at least $m \cdot n$ steps on the all-zero matrix. -/
theorem lower_bound_steps_of_correct_area {m n : ℕ}
    (alg : OracleAlg (Fin m × Fin n) (fun _ ↦ Bool) ℕ)
    (hCorr : ∀ M : Matrix (Fin m) (Fin n) Bool, alg.run (matrixOracle M) = maxSquareArea M) :
    m * n ≤ alg.steps (matrixOracle (allZeroMatrix m n)) :=
  (lower_bound_queries_of_correct_area alg hCorr).trans (alg.queries_le_steps _)

/-- **Theorem 5 (Computational Lower Bound — Worst-Case Steps)**: every correct deterministic
oracle algorithm has worst-case step complexity at least $m \cdot n$ (whether computing maximal
square area or maximal square side length). -/
theorem lower_bound_worstCaseSteps_of_correct_area {m n : ℕ}
    (alg : OracleAlg (Fin m × Fin n) (fun _ ↦ Bool) ℕ)
    (hCorr : ∀ M : Matrix (Fin m) (Fin n) Bool, alg.run (matrixOracle M) = maxSquareArea M) :
    m * n ≤ alg.worstCaseSteps (matrixOracle (m := m) (n := n)) :=
  (lower_bound_steps_of_correct_area alg hCorr).trans
    (alg.steps_le_worstCaseSteps matrixOracle (allZeroMatrix m n))

/-- **Theorem 5 (Computational Lower Bound — Asymptotic $\Omega(mn)$)**: any family of correct
deterministic oracle algorithms computing `Matrix.maxSquareArea` has worst-case step complexity
$\Omega(mn)$ as $(m, n) \to (\infty, \infty)$. -/
theorem lower_bound_worstCaseSteps_isOmega
    (alg : ∀ m n : ℕ, OracleAlg (Fin m × Fin n) (fun _ ↦ Bool) ℕ)
    (hCorr : ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) Bool),
      (alg m n).run (matrixOracle M) = maxSquareArea M) :
    (fun p : ℕ × ℕ ↦ ((p.1 * p.2 : ℕ) : ℝ)) =O[Filter.atTop ×ˢ Filter.atTop]
      fun p : ℕ × ℕ ↦
        (((alg p.1 p.2).worstCaseSteps (matrixOracle (m := p.1) (n := p.2)) : ℕ) : ℝ) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun p ↦ ?_)
  have hlb : p.1 * p.2 ≤
      (alg p.1 p.2).worstCaseSteps (matrixOracle (m := p.1) (n := p.2)) :=
    lower_bound_worstCaseSteps_of_correct_area (alg p.1 p.2) (hCorr p.1 p.2)
  have hle : ((p.1 * p.2 : ℕ) : ℝ) ≤
      1 * (((alg p.1 p.2).worstCaseSteps
        (matrixOracle (m := p.1) (n := p.2)) : ℕ) : ℝ) := by
    exact_mod_cast (by omega :
      p.1 * p.2 ≤ 1 * (alg p.1 p.2).worstCaseSteps (matrixOracle (m := p.1) (n := p.2)))
  simpa [Real.norm_natCast] using hle

/-- Side-length version of **Theorem 5**: any algorithm returning `Matrix.maxSquareSide` also
requires at least $m \cdot n$ worst-case steps. -/
theorem lower_bound_worstCaseSteps_of_correct_side {m n : ℕ}
    (alg : OracleAlg (Fin m × Fin n) (fun _ ↦ Bool) ℕ)
    (hCorr : ∀ M : Matrix (Fin m) (Fin n) Bool, alg.run (matrixOracle M) = maxSquareSide M) :
    m * n ≤ alg.worstCaseSteps (matrixOracle (m := m) (n := n)) := by
  have hUniv :
      QueryComplexity.OracleAlg.queriedSet alg (matrixOracle (allZeroMatrix m n)) = Finset.univ :=
    queriedSet_eq_univ_of_adversary alg
      (by rw [hCorr, maxSquareSide_allZeroMatrix])
      (fun p ↦ by rw [hCorr, maxSquareSide_singleOneMatrix]; exact Nat.one_ne_zero)
  have hcard : m * n =
      (QueryComplexity.OracleAlg.queriedSet alg (matrixOracle (allZeroMatrix m n))).card := by
    rw [hUniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact hcard ▸ (QueryComplexity.OracleAlg.card_queriedSet_le_queries alg _).trans
    ((alg.queries_le_steps _).trans (alg.steps_le_worstCaseSteps matrixOracle _))

/-- Decision-tree (`QueryComplexity.DTree`) version of **Theorem 5**: any homogeneous deterministic
decision tree computing `Matrix.maxSquareArea` has path cost at least $m \cdot n$ on the all-zero
matrix. -/
theorem lower_bound_dtree_cost_of_correct_area {m n : ℕ}
    (T : DTree (Fin m × Fin n) Bool ℕ)
    (hCorr : ∀ M : Matrix (Fin m) (Fin n) Bool, T.eval (matrixOracle M) = maxSquareArea M) :
    m * n ≤ T.cost (matrixOracle (allZeroMatrix m n)) := by
  rw [← OracleAlg.queries_ofDTree T (matrixOracle (allZeroMatrix m n))]
  exact lower_bound_queries_of_correct_area (OracleAlg.ofDTree T) fun M ↦ by
    rw [OracleAlg.run_ofDTree, hCorr M]

/-- Exact worst-case query complexity of `Matrix.freqSquareAlg`: $m \cdot n$. -/
@[simp, grind =]
theorem worstCaseQueries_freqSquareAlg (m n : ℕ) :
    (freqSquareAlg m n).worstCaseQueries (matrixOracle (m := m) (n := n)) = m * n := by
  apply le_antisymm
  · rw [OracleAlg.worstCaseQueries_le_iff]
    intro M
    rw [queries_freqSquareAlg]
  · rw [← queries_freqSquareAlg (allZeroMatrix m n)]
    exact (freqSquareAlg m n).queries_le_worstCaseQueries matrixOracle (allZeroMatrix m n)

/-- **Corollary 2 (Exact Query Optimality)**: `Matrix.freqSquareAlg` achieves the exact minimal
worst-case query complexity among all correct deterministic algorithms for
`Matrix.maxSquareArea`. -/
theorem freqSquareAlg_query_optimal {m n : ℕ}
    (alg : OracleAlg (Fin m × Fin n) (fun _ ↦ Bool) ℕ)
    (hCorr : ∀ M : Matrix (Fin m) (Fin n) Bool, alg.run (matrixOracle M) = maxSquareArea M) :
    (freqSquareAlg m n).worstCaseQueries (matrixOracle (m := m) (n := n)) ≤
      alg.worstCaseQueries (matrixOracle (m := m) (n := n)) := by
  rw [worstCaseQueries_freqSquareAlg]
  exact (lower_bound_queries_of_correct_area alg hCorr).trans
    (alg.queries_le_worstCaseQueries matrixOracle (allZeroMatrix m n))

/-- **Corollary 2 (Asymptotic Worst-Case Time Optimality)**: the worst-case step complexity of
`Matrix.freqSquareAlg` is tight $\Theta(mn)$ as $(m, n) \to (\infty, \infty)$, matching the
$\Omega(mn)$ lower bound up to constant factors. -/
theorem freqSquareAlg_time_isTheta :
    (fun p : ℕ × ℕ ↦
        (((freqSquareAlg p.1 p.2).worstCaseSteps (matrixOracle (m := p.1) (n := p.2)) : ℕ) : ℝ))
      =Θ[Filter.atTop ×ˢ Filter.atTop]
      fun p : ℕ × ℕ ↦ ((p.1 * p.2 : ℕ) : ℝ) :=
  ⟨freqSquareAlg_time_isBigO,
    lower_bound_worstCaseSteps_isOmega freqSquareAlg fun _ _ M ↦
      run_freqSquareAlg_eq_maxSquareArea M⟩

end LowerBoundAndOptimality

end Matrix

end Papers.arxiv_2503_18974
