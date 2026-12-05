module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Heidema, H. J. van Waarde, B.
   Besselink, "Learning in Memristive Neural Networks", arXiv:2507.15324,
   https://arxiv.org/abs/2507.15324v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15324.Reading
public import Papers.arxiv_2507_15324.Writing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parallel Column Reading, Diagonal Writing, and Feasibility Boundaries

This module formalizes the parallel schedule complexity claims and structural feasibility
boundaries of Heidema, van Waarde, and Besselink (`arXiv:2507.15324v1`):

- **Remark 6 (Part 2)**: parallel column-wise reading of all layers simultaneously in finite
  horizon `4τ · max_{κ ∈ [L]} n_{κ-1}` (`corollary_reading_parallel_full`).
- **Problem 3 vs. Section VI `D^ℓ`**: formal counterexample proving `SolvesWritingProblem` is
  unsatisfiable for positive target matrices outside the realizable range `D^ℓ`
  (`not_solvesWritingProblem_outside_realizable`).
- **Remark 7 (Parallel Diagonal Writing and Bottleneck Obstruction)**: combinatorial partition of
  each `n_out × n_in` crossbar into `max {n_out, n_in}` row/column-disjoint diagonal matchings,
  simultaneous multi-path diagonal writing in `∑_{ℓ=0}^{L-1} max {n_ℓ, n_{ℓ+1}}` batches whenever
  preceding layer widths support vertex-disjoint upstream paths
  (`parallelDiagonalWriting_firstLayer` and `parallelDiagonalWriting_of_wide_prefix`), and an
  explicit bottleneck counterexample for `L = 2` with `n = (1, 2, 2)`
  (`not_parallelDiagonalWriting_bottleneck`).

## Main declarations

- `Papers.arxiv_2507_15324.maxInputWidth`,
  `Papers.arxiv_2507_15324.parallelColIndex`,
  `Papers.arxiv_2507_15324.parallelColSwitches`,
  `Papers.arxiv_2507_15324.parallelColInput`,
  `Papers.arxiv_2507_15324.theorem_reading_parallel_column`,
  `Papers.arxiv_2507_15324.readingParallelFullInput`,
  `Papers.arxiv_2507_15324.readingParallelFullSwitches`,
  `Papers.arxiv_2507_15324.corollary_reading_parallel_full`: parallel column-wise reading.
- `Papers.arxiv_2507_15324.not_solvesWritingProblem_of_bound_lt`,
  `Papers.arxiv_2507_15324.not_solvesWritingProblem_outside_realizable`: Problem 3 realizability
  obstruction.
- `Papers.arxiv_2507_15324.diagBatchTargets`,
  `Papers.arxiv_2507_15324.DisjointPathFamily`,
  `Papers.arxiv_2507_15324.parallelDiagonalWriting_firstLayer`,
  `Papers.arxiv_2507_15324.parallelDiagonalWriting_of_wide_prefix`,
  `Papers.arxiv_2507_15324.not_parallelDiagonalWriting_bottleneck`,
  `Papers.arxiv_2507_15324.parallelDiagonalWriting_firstLayer_witness`,
  `Papers.arxiv_2507_15324.not_parallelDiagonalWriting_bottleneck_arctan`: Remark 7 diagonal
  writing, bottleneck counterexample, and concrete witnesses.

## Source correspondence

- `Reading/algorithm.tex` (`Remark 6`, lines 201--204): parallel column reading in
  `T max {n_{κ-1} | κ ∈ [L]}`.
- `Memristors/Problem.tex` (`\label{writing problem}`, lines 61--67) vs.
  `Writing/controller.tex` (line 7): realizability `W_d^ℓ ∈ D^ℓ`.
- `Writing/controller.tex` (`Remark 7`, lines 96--99): diagonal parallel writing in
  `∑_{ℓ=0}^{L-1} max {n_ℓ, n_{ℓ+1}}` steps.

## Formalization notes

1. **Problem 3 vs. Section VI realizability**: `Problem.tex` (lines 61--67) formulates Problem 3 for
   arbitrary `W_d^ℓ ∈ ℝ_{>0}^{n_ℓ × n_{ℓ-1}}`, which is unsolvable outside `[W_min - ε, W_max + ε]`
   (`not_solvesWritingProblem_outside_realizable`).
2. **Remark 7 bottleneck for `ℓ ≥ 2`**: simultaneous diagonal writing of `min {n_ℓ, n_{ℓ-1}}`
   entries in layer `ℓ ≥ 2` requires `min {n_ℓ, n_{ℓ-1}} ≤ n_κ` for all upstream layers `κ < ℓ` so
   disjoint voltage paths exist (`parallelDiagonalWriting_of_wide_prefix`); when `n_0 < min {n_ℓ,
   n_{ℓ-1}}`, independent diagonal targets cannot be driven simultaneously in one call
   (`not_parallelDiagonalWriting_bottleneck`).
-/

public section

namespace Papers.arxiv_2507_15324

open MeasureTheory Set
open scoped Matrix

/-! ### Remark 6 (Part 2): Parallel Column-Wise Reading -/

section ParallelColumnReading

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

/-- Maximum column count `max_{κ ∈ [L]} n_{κ-1}` across all crossbar layers (`0` when `L = 0`). -/
def maxInputWidth {L : ℕ} (n : Fin (L + 1) → ℕ) : ℕ :=
  Finset.univ.sup fun κ : Fin L ↦ n κ.castSucc

theorem maxInputWidth_def {L : ℕ} (n : Fin (L + 1) → ℕ) :
    maxInputWidth n = Finset.univ.sup fun κ : Fin L ↦ n κ.castSucc := by rfl

theorem le_maxInputWidth {L : ℕ} (n : Fin (L + 1) → ℕ) (κ : Fin L) :
    n κ.castSucc ≤ maxInputWidth n := by
  rw [maxInputWidth_def]
  exact Finset.le_sup (f := fun κ : Fin L ↦ n κ.castSucc) (Finset.mem_univ κ)

/-- Column index closed in layer `κ` during parallel reading stage `s`: selects column `s` when
`s < n κ.castSucc`, and clamps to `n κ.castSucc - 1` once layer `κ` has finished all columns so
every layer maintains strictly positive forward voltage propagation. -/
def parallelColIndex (hn : ∀ κ : Fin (L + 1), 0 < n κ) (s : ℕ) (κ : Fin L) :
    Fin (n κ.castSucc) :=
  ⟨min s (n κ.castSucc - 1), by have := hn κ.castSucc; omega⟩

theorem parallelColIndex_def (hn : ∀ κ : Fin (L + 1), 0 < n κ) (s : ℕ) (κ : Fin L) :
    parallelColIndex hn s κ = ⟨min s (n κ.castSucc - 1), by have := hn κ.castSucc; omega⟩ := by
  rfl

theorem parallelColIndex_eq_of_lt (hn : ∀ κ : Fin (L + 1), 0 < n κ) {κ : Fin L}
    (j : Fin (n κ.castSucc)) : parallelColIndex hn j.val κ = j := by
  ext; simp [parallelColIndex, Nat.min_eq_left (Nat.le_sub_one_of_lt j.isLt)]

/-- Time-constant switch matrices closing the entire `parallelColIndex hn s κ`-th column in every
crossbar layer `κ` simultaneously. -/
def parallelColSwitches (hn : ∀ κ : Fin (L + 1), 0 < n κ) (s : ℕ) :
    ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ :=
  fun κ _ ↦ Matrix.of fun _ b ↦ if b = parallelColIndex hn s κ then 1 else 0

theorem parallelColSwitches_apply (hn : ∀ κ : Fin (L + 1), 0 < n κ) (s : ℕ) (κ : Fin L) (t : ℝ)
    (a : Fin (n κ.succ)) (b : Fin (n κ.castSucc)) :
    parallelColSwitches hn s κ t a b = if b = parallelColIndex hn s κ then 1 else 0 := by rfl

theorem isSwitchMatrix_parallelColSwitches (hn : ∀ κ : Fin (L + 1), 0 < n κ) (s : ℕ)
    (κ : Fin L) (t : ℝ) : IsSwitchMatrix (parallelColSwitches hn s κ t) :=
  isSwitchMatrix_iff.mpr fun a b ↦ by
    rw [parallelColSwitches_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- Full-input block signal `u(t)_i = Q(t - 2τ)` exciting every input terminal simultaneously. -/
noncomputable def parallelColInput {L : ℕ} {n : Fin (L + 1) → ℕ} (τ : ℝ) :
    ℝ → Fin (n 0) → ℝ :=
  inferenceEncode τ (fun _ ↦ 1)

theorem parallelColInput_def {L : ℕ} {n : Fin (L + 1) → ℕ} (τ : ℝ) :
    parallelColInput (n := n) τ = inferenceEncode τ (fun _ ↦ 1) := by rfl

@[simp]
theorem parallelColInput_apply {L : ℕ} {n : Fin (L + 1) → ℕ} (τ t : ℝ) (i : Fin (n 0)) :
    parallelColInput (n := n) τ t i = blockSignal τ (t - 2 * τ) := by
  simp [parallelColInput]

private lemma isLocallyBoundedMeasurable_parallelColSwitches
    (hn : ∀ κ : Fin (L + 1), 0 < n κ) (s : ℕ) (κ : Fin L)
    (a : Fin (n κ.succ)) (b : Fin (n κ.castSucc)) :
    IsLocallyBoundedMeasurable (fun t ↦ parallelColSwitches hn s κ t a b) :=
  isLocallyBoundedMeasurable_const _

private lemma crossbarRowCurrent_parallelCol_apply (hn : ∀ κ : Fin (L + 1), 0 < n κ) (s : ℕ)
    (W : ℝ → ℝ) (κ : Fin L) (φ_mat : Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    (P : ℝ → Fin (n κ.castSucc) → ℝ) (t : ℝ) (k : Fin (n κ.succ)) :
    crossbarRowCurrent W φ_mat (parallelColSwitches hn s κ) P t k =
      W (φ_mat k (parallelColIndex hn s κ) +
          ∫ r in (0 : ℝ)..t, P r (parallelColIndex hn s κ)) *
        P t (parallelColIndex hn s κ) := by
  let j := parallelColIndex hn s κ
  rw [crossbarRowCurrent_apply, Finset.sum_eq_single j]
  · have hfl : crossbarFluxTrajectory φ_mat (parallelColSwitches hn s κ) P t k j =
        φ_mat k j + ∫ r in (0 : ℝ)..t, P r j := by
      rw [crossbarFluxTrajectory_apply]; congr 1
      exact intervalIntegral.integral_congr fun r _ ↦ by simp [parallelColSwitches_apply, j]
    rw [hfl]; simp [parallelColSwitches_apply, j]
  · intro b _ hb; simp [parallelColSwitches_apply, j, hb]
  · exact fun hm ↦ absurd (Finset.mem_univ j) hm

/-- **Remark 6 (Simultaneous Column Reading)**: running stage `s` restores every flux in the entire
network at `2τ` and `4τ`, guarantees strictly positive midpoint voltages at every neuron, and
simultaneously identifies `W(φ₀ κ k (parallelColIndex hn s κ))` for every layer `κ` and every row
`k` from the `2τ` crossbar row currents. -/
theorem theorem_reading_parallel_column {σ W : ℝ → ℝ} {η : ℝ} (hσ : IsActivationFunction σ η)
    (hW_cont : Continuous W) (hW_pos : ∀ x : ℝ, 0 < W x)
    (hn : ∀ κ : Fin (L + 1), 0 < n κ) {τ : ℝ} (hτ : 0 < τ) (s : ℕ)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) :
    let u := parallelColInput (n := n) τ
    let S := parallelColSwitches hn s
    (∀ κ : Fin L,
      hardwareFlux σ W φ₀ S u κ (2 * τ) = φ₀ κ ∧ hardwareFlux σ W φ₀ S u κ (4 * τ) = φ₀ κ) ∧
    (∀ (κ : Fin (L + 1)) (i : Fin (n κ)),
      0 < hardwareVoltage σ W φ₀ S u κ (2 * τ) i) ∧
    (∀ (κ : Fin L) (k : Fin (n κ.succ)),
      W (φ₀ κ k (parallelColIndex hn s κ)) =
        hardwareCurrent σ W φ₀ S u κ (2 * τ) k /
          hardwareVoltage σ W φ₀ S u κ.castSucc (2 * τ) (parallelColIndex hn s κ)) ∧
    (∀ (κ : Fin L) (φ₀_bar : Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ),
      crossbarRowCurrent W (φ₀ κ) (S κ) (hardwareVoltage σ W φ₀ S u κ.castSucc) (2 * τ) =
        crossbarRowCurrent W φ₀_bar (S κ) (hardwareVoltage σ W φ₀ S u κ.castSucc) (2 * τ) →
      ∀ k : Fin (n κ.succ),
        W (φ₀ κ k (parallelColIndex hn s κ)) = W (φ₀_bar k (parallelColIndex hn s κ))) := by
  intro u S
  have hT : 0 < 4 * τ := by linarith
  have hHalf : (4 * τ) / 2 = 2 * τ := by ring
  have hV_meas := isLocallyBoundedMeasurable_hardwareVoltage hσ.continuous hW_cont φ₀
    (S := S) (u := u)
    (isLocallyBoundedMeasurable_parallelColSwitches hn s)
    (isLocallyBoundedMeasurable_inferenceEncode τ (fun _ : Fin (n 0) ↦ (1 : ℝ)))
  have hOdd : ∀ κ : Fin (L + 1),
      IsOddOnInterval (hardwareVoltage σ W φ₀ S u κ) 0 ((4 * τ) / 2) ∧
      IsOddOnInterval (hardwareVoltage σ W φ₀ S u κ) ((4 * τ) / 2) (4 * τ) :=
    Fin.induction
      (by rw [hardwareVoltage_zero, hHalf]
          exact ⟨isOddOnInterval_inferenceEncode_left hτ (fun _ : Fin (n 0) ↦ (1 : ℝ)),
            isOddOnInterval_inferenceEncode_right hτ (fun _ : Fin (n 0) ↦ (1 : ℝ))⟩)
      (fun κ ih ↦ (lemma_odd_voltage_openMidpoint hσ.odd φ₀ (S := S) (u := u) κ hT
        (fun _ _ ↦ rfl) (hV_meas κ.castSucc) ih.1 ih.2).2.2)
  have hRest : ∀ κ : Fin L,
      hardwareFlux σ W φ₀ S u κ (2 * τ) = φ₀ κ ∧
      hardwareFlux σ W φ₀ S u κ (4 * τ) = φ₀ κ := fun κ ↦ by
    simpa [hHalf] using (lemma_odd_voltage_openMidpoint hσ.odd φ₀ (S := S) (u := u) κ hT
      (fun _ _ ↦ rfl) (hV_meas κ.castSucc) (hOdd κ.castSucc).1 (hOdd κ.castSucc).2).2.1
  have hPos : ∀ (κ : Fin (L + 1)) (i : Fin (n κ)),
      0 < hardwareVoltage σ W φ₀ S u κ (2 * τ) i :=
    Fin.induction (fun i ↦ by dsimp only [u]; rw [hardwareVoltage_zero, parallelColInput_apply,
        sub_self, blockSignal_zero hτ.le]; exact zero_lt_one)
      (fun κ ih k ↦ by
        rw [hardwareVoltage_succ, applyActivation_apply, hσ.pos_iff, hardwareCurrent_def,
          crossbarRowCurrent_parallelCol_apply]
        have hint : (∫ r in (0 : ℝ)..(2 * τ),
            hardwareVoltage σ W φ₀ S u κ.castSucc r (parallelColIndex hn s κ)) = 0 := by
          have hk0 := congrArg (fun M ↦ M k (parallelColIndex hn s κ)) (hRest κ).1
          rw [hardwareFlux_apply] at hk0
          have heq : (∫ r in (0 : ℝ)..(2 * τ), S κ r k (parallelColIndex hn s κ) *
              hardwareVoltage σ W φ₀ S u κ.castSucc r (parallelColIndex hn s κ)) =
              ∫ r in (0 : ℝ)..(2 * τ),
                hardwareVoltage σ W φ₀ S u κ.castSucc r (parallelColIndex hn s κ) :=
            intervalIntegral.integral_congr fun r _ ↦ by simp [S, parallelColSwitches_apply]
          linarith
        rw [hint, add_zero]
        exact mul_pos (hW_pos _) (ih (parallelColIndex hn s κ)))
  have hint_zero : ∀ κ : Fin L, (∫ r in (0 : ℝ)..(2 * τ),
      hardwareVoltage σ W φ₀ S u κ.castSucc r (parallelColIndex hn s κ)) = 0 := fun κ ↦ by
    have hk0 := congrArg (fun M ↦ M ⟨0, hn κ.succ⟩ (parallelColIndex hn s κ)) (hRest κ).1
    rw [hardwareFlux_apply] at hk0
    have heq : (∫ r in (0 : ℝ)..(2 * τ), S κ r ⟨0, hn κ.succ⟩ (parallelColIndex hn s κ) *
        hardwareVoltage σ W φ₀ S u κ.castSucc r (parallelColIndex hn s κ)) =
        ∫ r in (0 : ℝ)..(2 * τ),
          hardwareVoltage σ W φ₀ S u κ.castSucc r (parallelColIndex hn s κ) :=
      intervalIntegral.integral_congr fun r _ ↦ by simp [S, parallelColSwitches_apply]
    linarith
  refine ⟨hRest, hPos, fun κ k ↦ ?_, fun κ φ₀_bar hJ k ↦ ?_⟩
  · have hpos := hPos κ.castSucc (parallelColIndex hn s κ)
    rw [hardwareCurrent_def, crossbarRowCurrent_parallelCol_apply, hint_zero κ, add_zero,
      mul_div_cancel_right₀ _ (ne_of_gt hpos)]
  · have hk := congrFun hJ k
    rw [crossbarRowCurrent_parallelCol_apply, crossbarRowCurrent_parallelCol_apply, hint_zero κ,
      add_zero, add_zero] at hk
    exact mul_right_cancel₀ (ne_of_gt (hPos κ.castSucc (parallelColIndex hn s κ))) hk

/-- Concatenated parallel column-reading input over a list of column stages `ss`. -/
noncomputable def readingParallelListInput {L : ℕ} {n : Fin (L + 1) → ℕ} (τ : ℝ) :
    List ℕ → ℝ → Fin (n 0) → ℝ
  | [] => fun _ _ ↦ 0
  | _ :: xs => concatSignal (4 * τ) (parallelColInput τ) (readingParallelListInput τ xs)

@[simp]
theorem readingParallelListInput_nil {L : ℕ} {n : Fin (L + 1) → ℕ} (τ : ℝ) :
    readingParallelListInput (n := n) τ [] = fun _ _ ↦ 0 := by rfl

@[simp]
theorem readingParallelListInput_cons {L : ℕ} {n : Fin (L + 1) → ℕ} (τ : ℝ) (s : ℕ) (xs : List ℕ) :
    readingParallelListInput (n := n) τ (s :: xs) =
      concatSignal (4 * τ) (parallelColInput τ) (readingParallelListInput τ xs) := by rfl

/-- Concatenated parallel column-reading switch schedules over a list of column stages `ss`. -/
noncomputable def readingParallelListSwitches (hn : ∀ κ : Fin (L + 1), 0 < n κ) (τ : ℝ) :
    List ℕ → ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ
  | [] => fun _ _ _ ↦ 0
  | s :: xs => fun κ ↦ concatSignal (4 * τ) (parallelColSwitches hn s κ)
      (readingParallelListSwitches hn τ xs κ)

@[simp]
theorem readingParallelListSwitches_nil (hn : ∀ κ : Fin (L + 1), 0 < n κ) (τ : ℝ) :
    readingParallelListSwitches hn τ [] = fun _ _ _ ↦ 0 := by rfl

@[simp]
theorem readingParallelListSwitches_cons (hn : ∀ κ : Fin (L + 1), 0 < n κ) (τ : ℝ)
    (s : ℕ) (xs : List ℕ) (κ : Fin L) :
    readingParallelListSwitches hn τ (s :: xs) κ =
      concatSignal (4 * τ) (parallelColSwitches hn s κ)
        (readingParallelListSwitches hn τ xs κ) := by rfl

private theorem readingParallelList_spec {σ W : ℝ → ℝ} {η : ℝ} (hσ : IsActivationFunction σ η)
    (hW_cont : Continuous W) (hW_pos : ∀ x : ℝ, 0 < W x)
    (hn : ∀ κ : Fin (L + 1), 0 < n κ) {τ : ℝ} (hτ : 0 < τ) (ss : List ℕ) :
    let T_ss := (4 * τ) * (ss.length : ℝ)
    let u_ss := readingParallelListInput (n := n) τ ss
    let S_ss := readingParallelListSwitches hn τ ss
    0 ≤ T_ss ∧
    (∀ (κ : Fin L) (t : ℝ), IsSwitchMatrix (S_ss κ t)) ∧
    ((∀ i, IsLocallyBoundedMeasurable (fun t ↦ u_ss t i)) ∧
      (∀ κ a b, IsLocallyBoundedMeasurable (fun t ↦ S_ss κ t a b))) ∧
    (∀ (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) (κ : Fin L),
      hardwareFlux σ W φ₀ S_ss u_ss κ T_ss = φ₀ κ) ∧
    (∀ (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
      (κ : Fin L) (s : ℕ), s ∈ ss →
      ∀ φ₀_bar : Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ,
        (∀ t ∈ Ioc 0 T_ss,
          crossbarRowCurrent W (φ₀ κ) (S_ss κ) (hardwareVoltage σ W φ₀ S_ss u_ss κ.castSucc) t =
            crossbarRowCurrent W φ₀_bar (S_ss κ)
              (hardwareVoltage σ W φ₀ S_ss u_ss κ.castSucc) t) →
        ∀ k : Fin (n κ.succ),
          W (φ₀ κ k (parallelColIndex hn s κ)) =
            W (φ₀_bar k (parallelColIndex hn s κ))) := by
  induction ss with
  | nil =>
    refine ⟨by simp, fun _ _ ↦ isSwitchMatrix_zero,
      ⟨fun _ ↦ isLocallyBoundedMeasurable_const 0, fun _ _ _ ↦ isLocallyBoundedMeasurable_const 0⟩,
      fun φ₀ κ ↦ by
        rw [List.length_nil, Nat.cast_zero, mul_zero]; exact hardwareFlux_zero _ _ _ _ _ _,
      fun _ _ _ hs ↦ False.elim (List.not_mem_nil hs)⟩
  | cons s₀ ss ih =>
    obtain ⟨hT_tail, hSw_tail, ⟨hu_tail, hS_tail⟩, hRest_tail, hId_tail⟩ := ih
    let u₁ := parallelColInput (n := n) τ; let S₁ := parallelColSwitches hn s₀
    let u₂ := readingParallelListInput (n := n) τ ss
    let S₂ := readingParallelListSwitches hn τ ss
    let T_tail := (4 * τ) * (ss.length : ℝ)
    have hT_eq : (4 * τ) * (((s₀ :: ss).length : ℕ) : ℝ) = 4 * τ + T_tail := by
      dsimp [T_tail]; push_cast; ring
    have hu₁ : ∀ i, IsLocallyBoundedMeasurable (fun t ↦ u₁ t i) := fun i ↦ by
      simpa [u₁] using isLocallyBoundedMeasurable_inferenceEncode τ (fun _ ↦ (1 : ℝ)) i
    have hS₁ := isLocallyBoundedMeasurable_parallelColSwitches hn s₀
    have hSw_cons : ∀ (κ : Fin L) (t : ℝ),
        IsSwitchMatrix (readingParallelListSwitches hn τ (s₀ :: ss) κ t) := fun κ t ↦ by
      dsimp [readingParallelListSwitches]; by_cases ht : t ≤ 4 * τ
      · rw [concatSignal_of_le ht]; exact isSwitchMatrix_parallelColSwitches hn s₀ κ t
      · rw [concatSignal_of_gt (not_le.mp ht)]; exact hSw_tail κ (t - 4 * τ)
    have hu_cons : ∀ i, IsLocallyBoundedMeasurable
        (fun t ↦ readingParallelListInput (n := n) τ (s₀ :: ss) t i) := fun i ↦ by
      have heq : (fun t ↦ readingParallelListInput (n := n) τ (s₀ :: ss) t i) =
          concatSignal (4 * τ) (fun t ↦ u₁ t i) (fun t ↦ u₂ t i) := by
        ext t; by_cases ht : t ≤ 4 * τ <;> simp [u₁, u₂, ht, not_le.mp]
      exact heq ▸ (hu₁ i).concatSignal (hu_tail i)
    have hS_cons : ∀ κ a b, IsLocallyBoundedMeasurable
        (fun t ↦ readingParallelListSwitches hn τ (s₀ :: ss) κ t a b) := fun κ a b ↦ by
      have heq : (fun t ↦ readingParallelListSwitches hn τ (s₀ :: ss) κ t a b) =
          concatSignal (4 * τ) (fun t ↦ S₁ κ t a b) (fun t ↦ S₂ κ t a b) := by
        ext t; by_cases ht : t ≤ 4 * τ <;> simp [S₁, S₂, ht, not_le.mp]
      exact heq ▸ (hS₁ κ a b).concatSignal (hS_tail κ a b)
    have hRest₁ : ∀ φ₀ (κ : Fin L), hardwareFlux σ W φ₀ S₁ u₁ κ (4 * τ) = φ₀ κ := fun φ₀ κ ↦
      ((theorem_reading_parallel_column hσ hW_cont hW_pos hn hτ s₀ φ₀).1 κ).2
    have hRest_cons : ∀ φ₀ (κ : Fin L),
        hardwareFlux σ W φ₀ (readingParallelListSwitches hn τ (s₀ :: ss))
          (readingParallelListInput (n := n) τ (s₀ :: ss)) κ
          ((4 * τ) * (((s₀ :: ss).length : ℕ) : ℝ)) = φ₀ κ := fun φ₀ κ ↦ by
      rw [hT_eq]
      have hright := (hardwareTrajectory_concatSignal_right hσ.continuous hW_cont φ₀
        hS₁ hS_tail hu₁ hu_tail (by linarith : 0 ≤ 4 * τ)).2 κ
      have hφ₁ : (fun κ' ↦ hardwareFlux σ W φ₀ S₁ u₁ κ' (4 * τ)) = φ₀ := funext (hRest₁ φ₀)
      have hfl := hright.1 T_tail hT_tail
      dsimp [readingParallelListSwitches, readingParallelListInput]
      rwa [hφ₁, hRest_tail φ₀ κ] at hfl
    refine ⟨by rw [hT_eq]; linarith, hSw_cons, ⟨hu_cons, hS_cons⟩, hRest_cons, ?_⟩
    intro φ₀ κ s hmem φ₀_bar hJ k
    rw [hT_eq] at hJ
    rcases List.mem_cons.mp hmem with rfl | hmem_tail
    · have hmid_eq := hJ (2 * τ) ⟨by linarith, by linarith⟩
      have hmid_Icc : 2 * τ ∈ Icc 0 (4 * τ) := ⟨by linarith, by linarith⟩
      dsimp [readingParallelListSwitches, readingParallelListInput] at hmid_eq
      rw [crossbarRowCurrent_concatSignal_left σ W φ₀ S₁ S₂ u₁ u₂ κ (φ₀ κ) hmid_Icc,
        crossbarRowCurrent_concatSignal_left σ W φ₀ S₁ S₂ u₁ u₂ κ φ₀_bar hmid_Icc] at hmid_eq
      exact (theorem_reading_parallel_column hσ hW_cont hW_pos hn hτ s φ₀).2.2.2
        κ φ₀_bar hmid_eq k
    · refine hId_tail φ₀ κ s hmem_tail φ₀_bar (fun t ht ↦ ?_) k
      have heq_t := hJ (4 * τ + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      dsimp [readingParallelListSwitches, readingParallelListInput] at heq_t
      rw [crossbarRowCurrent_concatSignal_right hσ.continuous hW_cont φ₀ hS₁ hS_tail hu₁
          hu_tail (by linarith) (hRest₁ φ₀) κ (φ₀ κ) ht.1,
        crossbarRowCurrent_concatSignal_right hσ.continuous hW_cont φ₀ hS₁ hS_tail hu₁
          hu_tail (by linarith) (hRest₁ φ₀) κ φ₀_bar ht.1] at heq_t
      exact heq_t

/-- Parallel column-wise external input voltage schedule for full-network reading (`Remark 6`). -/
noncomputable def readingParallelFullInput {L : ℕ} (n : Fin (L + 1) → ℕ) (τ : ℝ) :
    ℝ → Fin (n 0) → ℝ :=
  readingParallelListInput τ (List.range (maxInputWidth n))

theorem readingParallelFullInput_def {L : ℕ} (n : Fin (L + 1) → ℕ) (τ : ℝ) :
    readingParallelFullInput n τ = readingParallelListInput τ (List.range (maxInputWidth n)) := by
  rfl

/-- Parallel column-wise switch schedule for full-network reading (`Remark 6`). -/
noncomputable def readingParallelFullSwitches (hn : ∀ κ : Fin (L + 1), 0 < n κ) (τ : ℝ) :
    ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ :=
  readingParallelListSwitches hn τ (List.range (maxInputWidth n))

theorem readingParallelFullSwitches_def (hn : ∀ κ : Fin (L + 1), 0 < n κ) (τ : ℝ) :
    readingParallelFullSwitches hn τ =
      readingParallelListSwitches hn τ (List.range (maxInputWidth n)) := by rfl

/-- **Remark 6 (Part 2)** (`Reading/algorithm.tex`, lines 202--204): reading all `j`-th columns
across all layers simultaneously solves `SolvesReadingProblem` within finite time
`(4τ) · max_{κ ∈ [L]} n_{κ-1}`. -/
theorem corollary_reading_parallel_full {σ W : ℝ → ℝ} {η : ℝ}
    (hσ : IsActivationFunction σ η) (hW_cont : Continuous W) (hW_pos : ∀ x : ℝ, 0 < W x)
    (hn : ∀ κ : Fin (L + 1), 0 < n κ) {τ : ℝ} (hτ : 0 < τ) :
    SolvesReadingProblem σ W ((4 * τ) * (maxInputWidth n : ℝ))
      (readingParallelFullInput n τ) (readingParallelFullSwitches hn τ) := by
  obtain ⟨hT, hSw, ⟨hu_meas, hS_meas⟩, hRest, hId⟩ :=
    readingParallelList_spec hσ hW_cont hW_pos hn hτ (List.range (maxInputWidth n))
  rw [List.length_range] at hT hRest hId
  rw [solvesReadingProblem_def, readingParallelFullInput_def, readingParallelFullSwitches_def]
  refine ⟨hT, fun ℓ t _ ↦ hSw ℓ t, fun j ↦ (hu_meas j).intervalIntegrable 0 _,
    fun φ₀ ℓ ↦ ?_⟩
  have hV := isLocallyBoundedMeasurable_hardwareVoltage hσ.continuous hW_cont φ₀ hS_meas hu_meas
  refine ⟨fun a b ↦ ((hS_meas ℓ a b).mul (hV ℓ.castSucc b)).intervalIntegrable 0 _,
    fun φ₀_bar hJ ↦ ?_, hRest φ₀ ℓ⟩
  ext k j; simp only [memductanceMatrix_apply]
  have hj_mem : j.val ∈ List.range (maxInputWidth n) :=
    List.mem_range.mpr (lt_of_lt_of_le j.isLt (le_maxInputWidth n ℓ))
  have hcol := hId φ₀ ℓ j.val hj_mem φ₀_bar (fun t ht ↦ hJ t (Ioc_subset_Icc_self ht)) k
  rwa [parallelColIndex_eq_of_lt hn j] at hcol

end ParallelColumnReading

/-! ### Problem 3 vs. Section VI Realizability Obstruction -/

section Problem3Obstruction

/-- Any target memductance matrix entry `W_d ℓ k j > W_max + ε` makes `SolvesWritingProblem`
unsatisfiable whenever `W` is bounded above by `W_max`. -/
theorem not_solvesWritingProblem_of_bound_lt {L : ℕ} {n : Fin (L + 1) → ℕ}
    (σ : ℝ → ℝ) {W : ℝ → ℝ} {W_max : ℝ} (hW : ∀ x : ℝ, W x ≤ W_max)
    {ε : ℝ} {W_d : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    {ℓ : Fin L} {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)} (hgt : W_max + ε < W_d ℓ k j)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    (T : ℝ) (P₀ : ℝ → Fin (n 0) → ℝ)
    (S : ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) :
    ¬ SolvesWritingProblem σ W ε W_d φ₀ T P₀ S := fun hWprob ↦ by
  rw [solvesWritingProblem_def] at hWprob
  have herr := hWprob.2.2.2.2 ℓ k j
  have hle := (abs_le.mp herr).2
  linarith [hW (hardwareFlux σ W φ₀ S P₀ ℓ T k j)]

/-- **Problem 3 realizability counterexample** (`Memristors/Problem.tex`, line 62 vs.
`Writing/controller.tex`, line 7): for `W(φ) = 2 + arctan(φ)` (`W_max = 2 + π/2`), the strictly
positive matrix `W_d = 5` satisfies `Problem.tex` line 62 (`0 < W_d`), yet `W_d 0 ∉
realizableMemductanceSet W _ _` and `SolvesWritingProblem` with `ε = 1 / 2` has no solution for
any `σ, φ₀, T, P₀, S`. -/
theorem not_solvesWritingProblem_outside_realizable (σ : ℝ → ℝ) :
    let n : Fin 2 → ℕ := fun _ ↦ 1
    let W : ℝ → ℝ := fun φ ↦ 2 + Real.arctan φ
    let W_d : ∀ ℓ : Fin 1, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ :=
      fun _ ↦ Matrix.of fun _ _ ↦ 5
    (∀ (ℓ : Fin 1) (k : Fin (n ℓ.succ)) (j : Fin (n ℓ.castSucc)), 0 < W_d ℓ k j) ∧
    (W_d 0 ∉ realizableMemductanceSet W (Fin (n (0 : Fin 1).succ))
      (Fin (n (0 : Fin 1).castSucc))) ∧
    (∀ (φ₀ : ∀ ℓ : Fin 1, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ)
      (T : ℝ) (P₀ : ℝ → Fin (n 0) → ℝ)
      (S : ∀ ℓ : Fin 1, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ),
      ¬ SolvesWritingProblem σ W (1 / 2) W_d φ₀ T P₀ S) := by
  intro n W W_d
  have hbd : ∀ x : ℝ, W x ≤ 2 + Real.pi / 2 := fun x ↦ by
    dsimp [W]; linarith [Real.arctan_lt_pi_div_two x]
  refine ⟨fun _ _ _ ↦ by dsimp [W_d]; norm_num, fun hmem ↦ ?_, fun φ₀ T P₀ S ↦ ?_⟩
  · rw [mem_realizableMemductanceSet_iff] at hmem
    obtain ⟨_, φ, hφ⟩ := hmem
    have h00 := congrArg (fun M ↦ M 0 0) hφ
    simp only [W_d, Matrix.of_apply, memductanceMatrix_apply] at h00
    linarith [hbd (φ 0 0), Real.pi_lt_four]
  · refine not_solvesWritingProblem_of_bound_lt σ hbd (ℓ := 0) (k := 0) (j := 0) ?_ φ₀ T P₀ S
    dsimp [W_d]; linarith [Real.pi_lt_four]

end Problem3Obstruction

/-! ### Remark 7: Parallel Diagonal Writing and Bottleneck Obstruction -/

section ParallelDiagonalWriting

/-- `r`-th diagonal batch of `min n_out n_in` row- and column-disjoint matrix coordinates
`(k_i, j_i) ∈ Fin n_out × Fin n_in` (`r ∈ Fin (max n_out n_in)`). -/
def diagBatchTargets (n_out n_in : ℕ) (r : Fin (max n_out n_in)) :
    Fin (min n_out n_in) → Fin n_out × Fin n_in :=
  if _h : n_in ≤ n_out then
    fun i ↦
      (⟨(i.val + r.val) % n_out,
          Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le i.isLt (min_le_left _ _)))⟩,
        ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩)
  else
    fun i ↦
      (⟨i.val, lt_of_lt_of_le i.isLt (min_le_left _ _)⟩,
        ⟨(i.val + r.val) % n_in,
          Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le i.isLt (min_le_right _ _)))⟩)

private lemma nat_add_mod_inj {a b r m : ℕ} (ha : a < m) (hb : b < m)
    (heq : (a + r) % m = (b + r) % m) : a = b := by
  have hmod : a ≡ b [MOD m] := Nat.ModEq.add_right_cancel' r heq
  rw [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hmod

theorem diagBatchTargets_fst_injective (n_out n_in : ℕ) (r : Fin (max n_out n_in)) :
    Function.Injective (fun i ↦ (diagBatchTargets n_out n_in r i).1) := by
  dsimp [diagBatchTargets]; split_ifs with h
  · intro i₁ i₂ heq
    dsimp only at heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    exact Fin.ext (nat_add_mod_inj (lt_of_lt_of_le i₁.isLt (min_le_left _ _))
      (lt_of_lt_of_le i₂.isLt (min_le_left _ _)) hval)
  · intro i₁ i₂ heq
    dsimp only at heq
    have hval := congrArg Fin.val heq
    exact Fin.ext hval

theorem diagBatchTargets_snd_injective (n_out n_in : ℕ) (r : Fin (max n_out n_in)) :
    Function.Injective (fun i ↦ (diagBatchTargets n_out n_in r i).2) := by
  dsimp [diagBatchTargets]; split_ifs with h
  · intro i₁ i₂ heq
    dsimp only at heq
    have hval := congrArg Fin.val heq
    exact Fin.ext hval
  · intro i₁ i₂ heq
    dsimp only at heq
    have hval := congrArg Fin.val heq
    dsimp at hval
    exact Fin.ext (nat_add_mod_inj (lt_of_lt_of_le i₁.isLt (min_le_right _ _))
      (lt_of_lt_of_le i₂.isLt (min_le_right _ _)) hval)

theorem exists_diagBatchTargets_eq (n_out n_in : ℕ) (k : Fin n_out) (j : Fin n_in) :
    ∃ (r : Fin (max n_out n_in)) (i : Fin (min n_out n_in)),
      diagBatchTargets n_out n_in r i = (k, j) := by
  dsimp [diagBatchTargets]; split_ifs with h
  · let r₀ := (k.val + (n_out - j.val)) % n_out
    have hr₀ : r₀ < max n_out n_in := lt_of_lt_of_le (Nat.mod_lt _ k.pos) (le_max_left _ _)
    refine ⟨⟨r₀, hr₀⟩, ⟨j.val, lt_min (lt_of_lt_of_le j.isLt h) j.isLt⟩,
      Prod.ext (Fin.ext ?_) (Fin.ext rfl)⟩
    dsimp [r₀]
    rw [Nat.add_mod_mod, show j.val + (k.val + (n_out - j.val)) = k.val + n_out by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  · let r₀ := (j.val + (n_in - k.val)) % n_in
    have hr₀ : r₀ < max n_out n_in := lt_of_lt_of_le (Nat.mod_lt _ j.pos) (le_max_right _ _)
    refine ⟨⟨r₀, hr₀⟩, ⟨k.val, lt_min k.isLt (lt_of_lt_of_le k.isLt (by omega))⟩,
      Prod.ext (Fin.ext rfl) (Fin.ext ?_)⟩
    dsimp [r₀]
    rw [Nat.add_mod_mod, show k.val + (j.val + (n_in - k.val)) = j.val + n_in by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- Family of `m` memristor paths to layer `ℓ` whose vertices are pairwise disjoint at every
layer `κ ∈ {0, …, ℓ + 1}`. -/
structure DisjointPathFamily {L : ℕ} (n : Fin (L + 1) → ℕ) (ℓ : Fin L) {m : ℕ}
    (targets : Fin m → Fin (n ℓ.succ) × Fin (n ℓ.castSucc)) where
  /-- Memristor path steering the `i`-th target coordinate in layer `ℓ`. -/
  paths : ∀ i : Fin m, MemristorPath n ℓ (targets i).1 (targets i).2
  /-- Vertex-disjointness of all `m` paths at every intermediate neuron layer `κ ≤ ℓ + 1`. -/
  disjoint : ∀ κ : Fin (ℓ.val + 2), Function.Injective (fun i ↦ (paths i).vertex κ)

/-- Constructive vertex-disjoint path family whenever `m ≤ n κ` for every upstream layer `κ ≤ ℓ`
and the target pairs have distinct rows and distinct columns. -/
def canonicalDisjointPathFamily {L : ℕ} {n : Fin (L + 1) → ℕ} {ℓ : Fin L} {m : ℕ}
    (targets : Fin m → Fin (n ℓ.succ) × Fin (n ℓ.castSucc))
    (hfst : Function.Injective (fun i ↦ (targets i).1))
    (hsnd : Function.Injective (fun i ↦ (targets i).2))
    (hm : ∀ κ : Fin (ℓ.val + 1), m ≤ n ⟨κ.val, by omega⟩) :
    DisjointPathFamily n ℓ targets where
  paths i :=
    { vertex := fun κ ↦
        if h1 : κ.val = ℓ.val then Fin.cast (by congr 2; ext; exact h1.symm) (targets i).2
        else if h2 : κ.val = ℓ.val + 1 then Fin.cast (by congr 2; ext; exact h2.symm) (targets i).1
        else ⟨i.val, lt_of_lt_of_le i.isLt (hm ⟨κ.val, by omega⟩)⟩
      penultimate_eq := by simp
      last_eq := by simp }
  disjoint κ i₁ i₂ heq := by
    dsimp only at heq
    split_ifs at heq with h1 h2
    · have hval : (targets i₁).2.val = (targets i₂).2.val := by
        simpa [Fin.val_cast] using congrArg Fin.val heq
      exact hsnd (Fin.ext hval)
    · have hval : (targets i₁).1.val = (targets i₂).1.val := by
        simpa [Fin.val_cast] using congrArg Fin.val heq
      exact hfst (Fin.ext hval)
    · have hval := congrArg Fin.val heq
      exact Fin.ext hval

section FamilyDecoupling

variable {L : ℕ} {n : Fin (L + 1) → ℕ} {ℓ : Fin L} {m : ℕ}
  {targets : Fin m → Fin (n ℓ.succ) × Fin (n ℓ.castSucc)}

/-- Combined switch matrix for a disjoint path family `F`: closes `(γ_i.vertex (κ+1), γ_i.vertex κ)`
for all `i : Fin m` in layers `κ ≤ ℓ`, and opens all switches in downstream layers `κ > ℓ`. -/
noncomputable def familySwitchSchedule (F : DisjointPathFamily n ℓ targets) :
    ∀ κ : Fin L, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ :=
  fun κ _ ↦
    if hκ : κ.val ≤ ℓ.val then
      Matrix.of fun a b ↦
        ∑ i : Fin m,
          if a = (F.paths i).vertex ⟨κ.val + 1, by omega⟩ ∧
              b = (F.paths i).vertex ⟨κ.val, by omega⟩
          then 1 else 0
    else 0

theorem familySwitchSchedule_apply_of_le (F : DisjointPathFamily n ℓ targets) {κ : Fin L}
    (hκ : κ.val ≤ ℓ.val) (t : ℝ) (a : Fin (n κ.succ)) (b : Fin (n κ.castSucc)) :
    familySwitchSchedule F κ t a b =
      ∑ i : Fin m,
        if a = (F.paths i).vertex ⟨κ.val + 1, by omega⟩ ∧
            b = (F.paths i).vertex ⟨κ.val, by omega⟩
        then (1 : ℝ) else 0 := by
  simp [familySwitchSchedule, Fin.le_def.mpr hκ]

theorem familySwitchSchedule_of_gt (F : DisjointPathFamily n ℓ targets) {κ : Fin L}
    (hκ : ℓ.val < κ.val) (t : ℝ) : familySwitchSchedule F κ t = 0 := by
  dsimp [familySwitchSchedule]; split_ifs with h <;> [omega; rfl]

theorem familySwitchSchedule_eq_indicator (F : DisjointPathFamily n ℓ targets) {κ : Fin L}
    (hκ : κ.val ≤ ℓ.val) (t : ℝ) (a : Fin (n κ.succ)) (b : Fin (n κ.castSucc)) (i₀ : Fin m)
    (ha : a = (F.paths i₀).vertex ⟨κ.val + 1, by omega⟩) :
    familySwitchSchedule F κ t a b =
      if b = (F.paths i₀).vertex ⟨κ.val, by omega⟩ then 1 else 0 := by
  rw [familySwitchSchedule_apply_of_le F hκ t a b, Finset.sum_eq_single i₀]
  · simp [ha]
  · intro i _ hi
    rw [ite_eq_right_iff]; rintro ⟨ha', _⟩
    exact absurd (F.disjoint ⟨κ.val + 1, by omega⟩ (ha'.symm.trans ha)) hi
  · exact fun hm ↦ absurd (Finset.mem_univ i₀) hm

theorem isSwitchMatrix_familySwitchSchedule (F : DisjointPathFamily n ℓ targets)
    (κ : Fin L) (t : ℝ) : IsSwitchMatrix (familySwitchSchedule F κ t) := by
  by_cases hκ : κ.val ≤ ℓ.val
  · refine isSwitchMatrix_iff.mpr fun a b ↦ ?_
    by_cases hex : ∃ i₀ : Fin m, a = (F.paths i₀).vertex ⟨κ.val + 1, by omega⟩
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [familySwitchSchedule_eq_indicator F hκ t a b i₀ hi₀]
      split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    · rw [familySwitchSchedule_apply_of_le F hκ t a b, Finset.sum_eq_zero]
      · exact Or.inl rfl
      · intro i _; rw [ite_eq_right_iff]; rintro ⟨ha, _⟩; exact absurd ⟨i, ha⟩ hex
  · rw [familySwitchSchedule_of_gt F (by omega)]; exact isSwitchMatrix_zero

/-- Combined input signal applying scalar stream `u_i i t` at `(F.paths i).inputIndex`. -/
def familyInput (F : DisjointPathFamily n ℓ targets) (u_i : Fin m → ℝ → ℝ) :
    ℝ → Fin (n 0) → ℝ :=
  fun t b ↦ ∑ i : Fin m, if b = (F.paths i).inputIndex then u_i i t else 0

theorem familyInput_inputIndex (F : DisjointPathFamily n ℓ targets) (u_i : Fin m → ℝ → ℝ)
    (i₀ : Fin m) (t : ℝ) : familyInput F u_i t (F.paths i₀).inputIndex = u_i i₀ t := by
  rw [familyInput, Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi
    rw [ite_eq_right_iff]; intro heq
    rw [MemristorPath.inputIndex_def, MemristorPath.inputIndex_def] at heq
    exact absurd (F.disjoint ⟨0, by omega⟩ heq.symm) hi
  · exact fun hm ↦ absurd (Finset.mem_univ i₀) hm

/-- Scalar-driven single-path external input voltage. -/
def pathDrivenInput {L : ℕ} {n : Fin (L + 1) → ℕ} {ℓ : Fin L}
    {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)}
    (γ : MemristorPath n ℓ k j) (f : ℝ → ℝ) : ℝ → Fin (n 0) → ℝ :=
  fun t b ↦ if b = γ.inputIndex then f t else 0

@[simp]
theorem pathDrivenInput_apply {L : ℕ} {n : Fin (L + 1) → ℕ} {ℓ : Fin L}
    {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)}
    (γ : MemristorPath n ℓ k j) (f : ℝ → ℝ) (t : ℝ) (b : Fin (n 0)) :
    pathDrivenInput γ f t b = if b = γ.inputIndex then f t else 0 := by rfl

/-- Exact multi-path decoupling: under `familySwitchSchedule F` and `familyInput F u_i`, every
vertex voltage and memristor flux along path `F.paths i₀` equals the isolated single-path hardware
trajectory driven by `pathDrivenInput (F.paths i₀) (u_i i₀)`, while off-family entries (`κ ≤ ℓ`)
and downstream layers (`κ > ℓ`) remain frozen at `φ₀`. -/
theorem hardwareOnFamily_decouples {σ W : ℝ → ℝ} (hσ0 : σ 0 = 0)
    (F : DisjointPathFamily n ℓ targets)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ)
    (u_i : Fin m → ℝ → ℝ) :
    let S := familySwitchSchedule F
    let u := familyInput F u_i
    (∀ (i₀ : Fin m) (q : Fin (ℓ.val + 1)) (t : ℝ),
      hardwareVoltage σ W φ₀ S u ⟨q.val, by omega⟩ t ((F.paths i₀).vertex ⟨q.val, by omega⟩) =
        hardwareVoltage σ W φ₀ (pathSwitchSchedule (F.paths i₀))
          (pathDrivenInput (F.paths i₀) (u_i i₀)) ⟨q.val, by omega⟩ t
          ((F.paths i₀).vertex ⟨q.val, by omega⟩) ∧
      hardwareCurrent σ W φ₀ S u ⟨q.val, by omega⟩ t ((F.paths i₀).vertex ⟨q.val + 1, by omega⟩) =
        hardwareCurrent σ W φ₀ (pathSwitchSchedule (F.paths i₀))
          (pathDrivenInput (F.paths i₀) (u_i i₀)) ⟨q.val, by omega⟩ t
          ((F.paths i₀).vertex ⟨q.val + 1, by omega⟩) ∧
      hardwareFlux σ W φ₀ S u ⟨q.val, by omega⟩ t ((F.paths i₀).vertex ⟨q.val + 1, by omega⟩)
          ((F.paths i₀).vertex ⟨q.val, by omega⟩) =
        hardwareFlux σ W φ₀ (pathSwitchSchedule (F.paths i₀))
          (pathDrivenInput (F.paths i₀) (u_i i₀)) ⟨q.val, by omega⟩ t
          ((F.paths i₀).vertex ⟨q.val + 1, by omega⟩) ((F.paths i₀).vertex ⟨q.val, by omega⟩)) ∧
    (∀ (κ : Fin L) (hκ : κ.val ≤ ℓ.val) (t : ℝ)
      (a : Fin (n κ.succ)) (b : Fin (n κ.castSucc)),
      (∀ i : Fin m, ¬ (a = (F.paths i).vertex ⟨κ.val + 1, by omega⟩ ∧
          b = (F.paths i).vertex ⟨κ.val, by omega⟩)) →
      hardwareFlux σ W φ₀ S u κ t a b = φ₀ κ a b) ∧
    (∀ (κ : Fin L), ℓ.val < κ.val → ∀ t : ℝ, hardwareFlux σ W φ₀ S u κ t = φ₀ κ) := by
  intro S u
  have hS_ind : ∀ (i₀ : Fin m) (κ : Fin L) (hκ : κ.val ≤ ℓ.val) (r : ℝ)
      (a : Fin (n κ.succ)) (b : Fin (n κ.castSucc)),
      a = (F.paths i₀).vertex ⟨κ.val + 1, by omega⟩ →
      S κ r a b = pathSwitchSchedule (F.paths i₀) κ r a b := by
    intro i₀ κ hκ r a b ha
    dsimp only [S]
    rw [familySwitchSchedule_eq_indicator F hκ r a b i₀ ha,
      pathSwitchSchedule_apply_of_le (F.paths i₀) hκ]
    simp [ha]
  have hmain : ∀ (i₀ : Fin m) (q : Fin (ℓ.val + 1)) (t : ℝ),
      hardwareVoltage σ W φ₀ S u ⟨q.val, by omega⟩ t ((F.paths i₀).vertex ⟨q.val, by omega⟩) =
        hardwareVoltage σ W φ₀ (pathSwitchSchedule (F.paths i₀))
          (pathDrivenInput (F.paths i₀) (u_i i₀)) ⟨q.val, by omega⟩ t
          ((F.paths i₀).vertex ⟨q.val, by omega⟩) := by
    intro i₀; refine Fin.induction (fun t ↦ ?_) (fun q' ih t ↦ ?_)
    · change hardwareVoltage σ W φ₀ S u 0 t ((F.paths i₀).vertex ⟨(0 : Fin (ℓ.val + 1)).val,
          by omega⟩) =
        hardwareVoltage σ W φ₀ (pathSwitchSchedule (F.paths i₀))
          (pathDrivenInput (F.paths i₀) (u_i i₀)) 0 t
          ((F.paths i₀).vertex ⟨(0 : Fin (ℓ.val + 1)).val, by omega⟩)
      rw [show (F.paths i₀).vertex ⟨(0 : Fin (ℓ.val + 1)).val, by omega⟩ =
          (F.paths i₀).inputIndex by rw [MemristorPath.inputIndex_def]; rfl,
        hardwareVoltage_zero, hardwareVoltage_zero]
      dsimp only [u]; rw [familyInput_inputIndex, pathDrivenInput_apply]; simp
    · let κ : Fin L := ⟨q'.val, by omega⟩
      have hκ : κ.val ≤ ℓ.val := by dsimp [κ]; omega
      let a₀ : Fin (n κ.succ) := (F.paths i₀).vertex ⟨κ.val + 1, by omega⟩
      let b₀ : Fin (n κ.castSucc) := (F.paths i₀).vertex ⟨κ.val, by omega⟩
      have hih : ∀ r : ℝ, hardwareVoltage σ W φ₀ S u κ.castSucc r b₀ =
          hardwareVoltage σ W φ₀ (pathSwitchSchedule (F.paths i₀))
            (pathDrivenInput (F.paths i₀) (u_i i₀)) κ.castSucc r b₀ := ih
      have hfl : hardwareFlux σ W φ₀ S u κ t a₀ b₀ =
          hardwareFlux σ W φ₀ (pathSwitchSchedule (F.paths i₀))
            (pathDrivenInput (F.paths i₀) (u_i i₀)) κ t a₀ b₀ := by
        simp only [hardwareFlux_apply]; congr 1
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        rw [hS_ind i₀ κ hκ r a₀ b₀ rfl, hih r]
      have hcur : hardwareCurrent σ W φ₀ S u κ t a₀ =
          hardwareCurrent σ W φ₀ (pathSwitchSchedule (F.paths i₀))
            (pathDrivenInput (F.paths i₀) (u_i i₀)) κ t a₀ := by
        rw [hardwareCurrent_apply, hardwareCurrent_apply,
          Finset.sum_eq_single b₀, Finset.sum_eq_single b₀]
        · rw [hfl, hS_ind i₀ κ hκ t a₀ b₀ rfl, hih t]
        · intro b _ hb
          rw [pathSwitchSchedule_apply_of_le (F.paths i₀) hκ,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hb), mul_zero, zero_mul]
        · exact fun hm ↦ absurd (Finset.mem_univ b₀) hm
        · intro b _ hb
          dsimp only [S]
          rw [familySwitchSchedule_eq_indicator F hκ t a₀ b i₀ rfl,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hb), mul_zero, zero_mul]
        · exact fun hm ↦ absurd (Finset.mem_univ b₀) hm
      change hardwareVoltage σ W φ₀ S u κ.succ t a₀ =
        hardwareVoltage σ W φ₀ (pathSwitchSchedule (F.paths i₀))
          (pathDrivenInput (F.paths i₀) (u_i i₀)) κ.succ t a₀
      rw [hardwareVoltage_succ, hardwareVoltage_succ,
        applyActivation_apply, applyActivation_apply, hcur]
  refine ⟨fun i₀ q t ↦ ?_, fun κ hκ t a b hab ↦ ?_, ?_⟩
  · let κ : Fin L := ⟨q.val, by omega⟩
    have hκ : κ.val ≤ ℓ.val := Nat.lt_succ_iff.mp q.isLt
    let a₀ : Fin (n κ.succ) := (F.paths i₀).vertex ⟨κ.val + 1, by omega⟩
    let b₀ : Fin (n κ.castSucc) := (F.paths i₀).vertex ⟨κ.val, by omega⟩
    have hmq : ∀ r : ℝ, hardwareVoltage σ W φ₀ S u κ.castSucc r b₀ =
        hardwareVoltage σ W φ₀ (pathSwitchSchedule (F.paths i₀))
          (pathDrivenInput (F.paths i₀) (u_i i₀)) κ.castSucc r b₀ := hmain i₀ q
    have hfl : hardwareFlux σ W φ₀ S u κ t a₀ b₀ =
        hardwareFlux σ W φ₀ (pathSwitchSchedule (F.paths i₀))
          (pathDrivenInput (F.paths i₀) (u_i i₀)) κ t a₀ b₀ := by
      simp only [hardwareFlux_apply]; congr 1
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [hS_ind i₀ κ hκ r a₀ b₀ rfl, hmq r]
    have hcur : hardwareCurrent σ W φ₀ S u κ t a₀ =
        hardwareCurrent σ W φ₀ (pathSwitchSchedule (F.paths i₀))
          (pathDrivenInput (F.paths i₀) (u_i i₀)) κ t a₀ := by
      rw [hardwareCurrent_apply, hardwareCurrent_apply,
        Finset.sum_eq_single b₀, Finset.sum_eq_single b₀]
      · rw [hfl, hS_ind i₀ κ hκ t a₀ b₀ rfl, hmq t]
      · intro b _ hb
        rw [pathSwitchSchedule_apply_of_le (F.paths i₀) hκ,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hb), mul_zero, zero_mul]
      · exact fun hm ↦ absurd (Finset.mem_univ b₀) hm
      · intro b _ hb
        dsimp only [S]
        rw [familySwitchSchedule_eq_indicator F hκ t a₀ b i₀ rfl,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hb), mul_zero, zero_mul]
      · exact fun hm ↦ absurd (Finset.mem_univ b₀) hm
    exact ⟨hmain i₀ q t, hcur, hfl⟩
  · have hS0 : ∀ r : ℝ, S κ r a b = 0 := fun r ↦ by
      dsimp only [S]
      rw [familySwitchSchedule_apply_of_le F hκ r a b, Finset.sum_eq_zero]
      intro i _; simp [hab i]
    simp [hardwareFlux_apply, hS0]
  · have hdown : ∀ (d : ℕ) (κ : Fin L), κ.val = ℓ.val + 1 + d → ∀ t : ℝ,
        hardwareFlux σ W φ₀ S u κ t = φ₀ κ ∧ hardwareVoltage σ W φ₀ S u κ.succ t = 0 := by
      have step : ∀ (κ : Fin L),
          (∀ r a b, S κ r a b * hardwareVoltage σ W φ₀ S u κ.castSucc r b = 0) →
          ∀ t : ℝ, hardwareFlux σ W φ₀ S u κ t = φ₀ κ ∧
            hardwareVoltage σ W φ₀ S u κ.succ t = 0 := fun κ hprod t ↦ by
        have hfl : hardwareFlux σ W φ₀ S u κ t = φ₀ κ := by
          ext a b; simp [hardwareFlux_apply, hprod]
        have hv : hardwareVoltage σ W φ₀ S u κ.succ t = 0 := by
          ext a; rw [hardwareVoltage_succ, Pi.zero_apply, applyActivation_apply]
          have hcur : hardwareCurrent σ W φ₀ S u κ t a = 0 := by
            rw [hardwareCurrent_apply]
            exact Finset.sum_eq_zero fun b _ ↦ by rw [mul_assoc, hprod t a b, mul_zero]
          rw [hcur, hσ0]
        exact ⟨hfl, hv⟩
      intro d; induction d with
      | zero =>
        intro κ hκ t
        exact step κ (fun r a b ↦ by
          rw [show S κ r = 0 from familySwitchSchedule_of_gt F (by omega) r]; simp) t
      | succ d ih =>
        intro κ hκ t
        let κ₀ : Fin L := ⟨ℓ.val + 1 + d, by omega⟩
        have hcast : κ.castSucc = κ₀.succ := by ext; dsimp [κ₀]; omega
        have hv : ∀ r : ℝ, hardwareVoltage σ W φ₀ S u κ.castSucc r = 0 := fun r ↦ by
          rw [hcast]; exact (ih κ₀ rfl r).2
        exact step κ (fun r a b ↦ by simp [hv r]) t
    exact fun κ hκ t ↦ (hdown (κ.val - (ℓ.val + 1)) κ (by omega) t).1

private lemma path_zero_input_freeze {σ : ℝ → ℝ} (hσ0 : σ 0 = 0) (W : ℝ → ℝ)
    {k : Fin (n ℓ.succ)} {j : Fin (n ℓ.castSucc)} {γ : MemristorPath n ℓ k j}
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) (t : ℝ) :
    hardwareFlux σ W φ₀ (pathSwitchSchedule γ) (pathDrivenInput γ (fun _ ↦ 0)) ℓ t = φ₀ ℓ := by
  have hz : ∀ (q : Fin (ℓ.val + 1)) (r : ℝ),
      hardwareVoltage σ W φ₀ (pathSwitchSchedule γ) (pathDrivenInput γ (fun _ ↦ 0))
        ⟨q.val, by omega⟩ r (γ.vertex ⟨q.val, by omega⟩) = 0 :=
    Fin.induction (fun r ↦ by
      change hardwareVoltage σ W φ₀ (pathSwitchSchedule γ) (pathDrivenInput γ (fun _ ↦ 0))
        0 r (γ.vertex ⟨(0 : Fin (ℓ.val + 1)).val, by omega⟩) = 0
      rw [show γ.vertex ⟨(0 : Fin (ℓ.val + 1)).val, by omega⟩ = γ.inputIndex by
          rw [MemristorPath.inputIndex_def]; rfl,
        hardwareVoltage_zero, pathDrivenInput_apply]
      simp)
      (fun q' ih r ↦ by
        let κ : Fin L := ⟨q'.val, by omega⟩
        have hκ : κ.val ≤ ℓ.val := by dsimp [κ]; omega
        let a₀ : Fin (n κ.succ) := γ.vertex ⟨κ.val + 1, by omega⟩
        let b₀ : Fin (n κ.castSucc) := γ.vertex ⟨κ.val, by omega⟩
        have hih : hardwareVoltage σ W φ₀ (pathSwitchSchedule γ)
            (pathDrivenInput γ (fun _ ↦ 0)) κ.castSucc r b₀ = 0 := ih r
        have hsum : (∑ b : Fin (n κ.castSucc), W (hardwareFlux σ W φ₀ (pathSwitchSchedule γ)
            (pathDrivenInput γ (fun _ ↦ 0)) κ r a₀ b) *
            pathSwitchSchedule γ κ r a₀ b *
            hardwareVoltage σ W φ₀ (pathSwitchSchedule γ)
              (pathDrivenInput γ (fun _ ↦ 0)) κ.castSucc r b) = 0 := by
          rw [Finset.sum_eq_single b₀]
          · rw [hih, mul_zero]
          · intro b _ hb
            rw [pathSwitchSchedule_apply_of_le γ hκ, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hb,
              mul_zero, zero_mul]
          · exact fun hm ↦ absurd (Finset.mem_univ b₀) hm
        change hardwareVoltage σ W φ₀ (pathSwitchSchedule γ)
          (pathDrivenInput γ (fun _ ↦ 0)) κ.succ r a₀ = 0
        rw [hardwareVoltage_succ, applyActivation_apply, hardwareCurrent_apply, hsum, hσ0])
  ext a b; rw [hardwareFlux_apply]
  by_cases hab : a = γ.vertex ⟨ℓ.val + 1, by omega⟩ ∧ b = γ.vertex ⟨ℓ.val, by omega⟩
  · have hz' : ∀ r : ℝ, pathSwitchSchedule γ ℓ r a b *
        hardwareVoltage σ W φ₀ (pathSwitchSchedule γ) (pathDrivenInput γ (fun _ ↦ 0))
          ℓ.castSucc r b = 0 := fun r ↦ by
      have hℓv : hardwareVoltage σ W φ₀ (pathSwitchSchedule γ) (pathDrivenInput γ (fun _ ↦ 0))
          ℓ.castSucc r (γ.vertex ⟨ℓ.val, by omega⟩) = 0 := hz ⟨ℓ.val, Nat.lt_succ_self _⟩ r
      rw [hab.2, hℓv, mul_zero]
    simp [hz']
  · have hS0 : ∀ r : ℝ, pathSwitchSchedule γ ℓ r a b = 0 := fun r ↦ by
      rw [pathSwitchSchedule_apply_of_le γ le_rfl, ite_eq_right_iff]
      intro h; exact absurd h hab
    simp [hS0]

theorem parallelBatchWriting_of_disjointPaths {σ W : ℝ → ℝ} {η β W_min W_max : ℝ}
    (hσ : IsActivationFunction σ η) (hW : IsBoundedMonotoneMemductance W β W_min W_max)
    {ε : ℝ} (hε : 0 < ε) (ℓ : Fin L) {W_d_ℓ : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    (hWd : W_d_ℓ ∈ realizableMemductanceSet W (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)))
    {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (hTα : T * α ≤ 1 / (β * (η * W_max) ^ ℓ.val))
    {m : ℕ} {targets : Fin m → Fin (n ℓ.succ) × Fin (n ℓ.castSucc)}
    (F : DisjointPathFamily n ℓ targets)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) :
    ∃ (T_batch : ℝ) (u : ℝ → Fin (n 0) → ℝ),
      0 ≤ T_batch ∧
      (∀ i, IsLocallyBoundedMeasurable (fun t ↦ u t i)) ∧
      (∀ (κ : Fin L), ℓ.val < κ.val →
        hardwareFlux σ W φ₀ (familySwitchSchedule F) u κ T_batch = φ₀ κ) ∧
      (∀ a b, (∀ i : Fin m, (a, b) ≠ targets i) →
        hardwareFlux σ W φ₀ (familySwitchSchedule F) u ℓ T_batch a b = φ₀ ℓ a b) ∧
      (∀ i : Fin m,
        |W_d_ℓ (targets i).1 (targets i).2 -
          W (hardwareFlux σ W φ₀ (familySwitchSchedule F) u ℓ T_batch
            (targets i).1 (targets i).2)| ≤ ε) := by
  classical
  have hsingle : ∀ i : Fin m, ∃ m_i : ℕ, 1 ≤ m_i ∧ 0 ≤ (m_i : ℝ) * T ∧
      |W_d_ℓ (targets i).1 (targets i).2 -
        W (hardwareFlux σ W φ₀ (pathSwitchSchedule (F.paths i))
          (writingSingleInput σ W φ₀ (F.paths i) α T (W_d_ℓ (targets i).1 (targets i).2) 1 m_i)
          ℓ ((m_i : ℝ) * T) (targets i).1 (targets i).2)| ≤ ε := fun i ↦ by
    obtain ⟨m_i, hm_i, hT_nn, herr, _, _, _⟩ := theorem_writing_algorithm hσ hW hε ℓ
      (targets i).1 (targets i).2 hWd hα hT hTα (F.paths i) one_ne_zero φ₀
    exact ⟨m_i, hm_i, hT_nn, herr⟩
  choose m_step _ hm_step_nn hm_step_err using hsingle
  let M_max : ℕ := Finset.univ.sup m_step
  let T_batch : ℝ := (M_max : ℝ) * T
  let u_i : Fin m → ℝ → ℝ := fun i ↦
    concatSignal ((m_step i : ℝ) * T)
      (fun t ↦ writingSingleInput σ W φ₀ (F.paths i) α T
        (W_d_ℓ (targets i).1 (targets i).2) 1 (m_step i) t (F.paths i).inputIndex)
      (fun _ ↦ 0)
  let u := familyInput F u_i
  have hu_i_meas : ∀ i : Fin m, IsLocallyBoundedMeasurable (u_i i) := fun i ↦
    (isLocallyBoundedMeasurable_writingSingleInput σ W φ₀ (F.paths i) α T
      (W_d_ℓ (targets i).1 (targets i).2) 1 (m_step i)
      (F.paths i).inputIndex).concatSignal (isLocallyBoundedMeasurable_const 0)
  have hu_meas : ∀ j, IsLocallyBoundedMeasurable (fun t ↦ u t j) := fun j ↦ by
    have hterm : ∀ i : Fin m, IsLocallyBoundedMeasurable
        (fun t ↦ if j = (F.paths i).inputIndex then u_i i t else 0) := fun i ↦ by
      by_cases hj : j = (F.paths i).inputIndex
      · simpa [hj] using hu_i_meas i
      · simpa [hj] using isLocallyBoundedMeasurable_const 0
    have hsum : ∀ s : Finset (Fin m), IsLocallyBoundedMeasurable
        (fun t ↦ ∑ i ∈ s, if j = (F.paths i).inputIndex then u_i i t else 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using isLocallyBoundedMeasurable_const 0
      | insert i s his hs => simpa [Finset.sum_insert his] using (hterm i).add hs
    simpa only [u, familyInput] using hsum Finset.univ
  have hdec := hardwareOnFamily_decouples (W := W) hσ.map_zero F φ₀ u_i
  refine ⟨T_batch, u, mul_nonneg (Nat.cast_nonneg _) hT.le, hu_meas,
    fun κ hκ ↦ hdec.2.2 κ hκ T_batch, fun a b hab ↦ hdec.2.1 ℓ le_rfl T_batch a b fun i hmem ↦ ?_,
    fun i ↦ ?_⟩
  · exact hab i (Prod.ext (hmem.1.trans (F.paths i).last_eq)
      (hmem.2.trans (F.paths i).penultimate_eq))
  · have hon := (hdec.1 i ⟨ℓ.val, by omega⟩ T_batch).2.2
    rw [(F.paths i).last_eq, (F.paths i).penultimate_eq] at hon
    have hon' : hardwareFlux σ W φ₀ (familySwitchSchedule F) u ℓ T_batch
          (targets i).1 (targets i).2 =
        hardwareFlux σ W φ₀ (pathSwitchSchedule (F.paths i))
          (pathDrivenInput (F.paths i) (u_i i)) ℓ T_batch (targets i).1 (targets i).2 := hon
    rw [hon']
    let u_left := writingSingleInput σ W φ₀ (F.paths i) α T
      (W_d_ℓ (targets i).1 (targets i).2) 1 (m_step i)
    let u_right := pathDrivenInput (F.paths i) (fun _ ↦ 0)
    let T_i : ℝ := (m_step i : ℝ) * T
    have hcongr_in : ∀ t : ℝ, pathDrivenInput (F.paths i) (u_i i) t (F.paths i).inputIndex =
        concatSignal T_i u_left u_right t (F.paths i).inputIndex := fun t ↦ by
      by_cases ht : t ≤ T_i
      · simp [pathDrivenInput, u_i, u_left, T_i, concatSignal_of_le ht]
      · simp [pathDrivenInput, u_i, u_right, T_i, concatSignal_of_gt (not_le.mp ht)]
    have hfl_in := (hardwareTrajectory_congr_of_inputIndex_eq
      (isPathSwitchSchedule_pathSwitchSchedule (F.paths i)) σ W φ₀ hcongr_in ℓ T_batch).1
    rw [hfl_in]
    have hS_const : ∀ κ t₁ t₂,
        pathSwitchSchedule (F.paths i) κ t₁ = pathSwitchSchedule (F.paths i) κ t₂ :=
      fun κ t₁ t₂ ↦ by
      by_cases hκ : κ.val ≤ ℓ.val
      · ext a b; rw [pathSwitchSchedule_apply_of_le _ hκ, pathSwitchSchedule_apply_of_le _ hκ]
      · rw [pathSwitchSchedule_of_gt _ (by omega), pathSwitchSchedule_of_gt _ (by omega)]
    have hS_cat : (fun κ ↦ concatSignal T_i (pathSwitchSchedule (F.paths i) κ)
        (pathSwitchSchedule (F.paths i) κ)) = pathSwitchSchedule (F.paths i) := by
      ext κ t a b; by_cases ht : t ≤ T_i
      · rw [concatSignal_of_le ht]
      · rw [concatSignal_of_gt (not_le.mp ht), hS_const κ (t - T_i) t]
    have hm_le : m_step i ≤ M_max := Finset.le_sup (Finset.mem_univ i)
    have hd : 0 ≤ T_batch - T_i := by
      dsimp [T_batch, T_i]
      have hcast : (m_step i : ℝ) ≤ (M_max : ℝ) := Nat.cast_le.mpr hm_le
      nlinarith
    have hsplit : T_batch = T_i + (T_batch - T_i) := by ring
    have hu_right_meas : ∀ idx : Fin (n 0), IsLocallyBoundedMeasurable (fun t ↦ u_right t idx) :=
      fun idx ↦ by
        have heq : (fun t ↦ u_right t idx) = fun _ ↦ 0 := funext fun t ↦ by simp [u_right]
        exact heq ▸ isLocallyBoundedMeasurable_const 0
    have hright := (hardwareTrajectory_concatSignal_right hσ.continuous hW.continuous φ₀
      (isLocallyBoundedMeasurable_pathSwitchSchedule (F.paths i))
      (isLocallyBoundedMeasurable_pathSwitchSchedule (F.paths i))
      (isLocallyBoundedMeasurable_writingSingleInput σ W φ₀ (F.paths i) α T
        (W_d_ℓ (targets i).1 (targets i).2) 1 (m_step i))
      hu_right_meas (hm_step_nn i)).2 ℓ
    have hfl_right := hright.1 (T_batch - T_i) hd
    rw [hS_cat, ← hsplit] at hfl_right
    rw [hfl_right, path_zero_input_freeze hσ.map_zero W]
    exact hm_step_err i

end FamilyDecoupling

section Remark7Theorems

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

private theorem diagBatchTargets_disjoint_of_ne (n_out n_in : ℕ)
    {r₁ r₂ : Fin (max n_out n_in)} (hne : r₁ ≠ r₂)
    (i₁ i₂ : Fin (min n_out n_in)) :
    diagBatchTargets n_out n_in r₁ i₁ ≠ diagBatchTargets n_out n_in r₂ i₂ := by
  intro heq
  dsimp [diagBatchTargets] at heq; split_ifs at heq with h
  · dsimp only at heq
    have hi : i₁.val = i₂.val := congrArg (fun p : Fin n_out × Fin n_in ↦ p.2.val) heq
    have hk : (i₁.val + r₁.val) % n_out = (i₂.val + r₂.val) % n_out :=
      congrArg (fun p : Fin n_out × Fin n_in ↦ p.1.val) heq
    rw [hi, Nat.add_comm i₂.val r₁.val, Nat.add_comm i₂.val r₂.val] at hk
    have hr := nat_add_mod_inj (lt_of_lt_of_le r₁.isLt (by rw [max_eq_left h]))
      (lt_of_lt_of_le r₂.isLt (by rw [max_eq_left h])) hk
    exact hne (Fin.ext hr)
  · dsimp only at heq
    have hi : i₁.val = i₂.val := congrArg (fun p : Fin n_out × Fin n_in ↦ p.1.val) heq
    have hj : (i₁.val + r₁.val) % n_in = (i₂.val + r₂.val) % n_in :=
      congrArg (fun p : Fin n_out × Fin n_in ↦ p.2.val) heq
    rw [hi, Nat.add_comm i₂.val r₁.val, Nat.add_comm i₂.val r₂.val] at hj
    have hr := nat_add_mod_inj (lt_of_lt_of_le r₁.isLt (by rw [max_eq_right (le_of_not_ge h)]))
      (lt_of_lt_of_le r₂.isLt (by rw [max_eq_right (le_of_not_ge h)])) hj
    exact hne (Fin.ext hr)

private lemma isLocallyBoundedMeasurable_familySwitchSchedule {L : ℕ} {n : Fin (L + 1) → ℕ}
    {ℓ : Fin L} {m : ℕ} {targets : Fin m → Fin (n ℓ.succ) × Fin (n ℓ.castSucc)}
    (F : DisjointPathFamily n ℓ targets) (κ : Fin L) (a : Fin (n κ.succ))
    (b : Fin (n κ.castSucc)) :
    IsLocallyBoundedMeasurable (fun t ↦ familySwitchSchedule F κ t a b) := by
  by_cases hκ : κ.val ≤ ℓ.val
  · have hc : (fun t ↦ familySwitchSchedule F κ t a b) =
        fun _ ↦ familySwitchSchedule F κ 0 a b := by
      ext t; rw [familySwitchSchedule_apply_of_le F hκ, familySwitchSchedule_apply_of_le F hκ]
    rw [hc]; exact isLocallyBoundedMeasurable_const _
  · have hc : (fun t ↦ familySwitchSchedule F κ t a b) = fun _ ↦ 0 := by
      ext t; rw [familySwitchSchedule_of_gt F (by omega)]; rfl
    rw [hc]; exact isLocallyBoundedMeasurable_const 0

private lemma parallelLayerWriting_of_wide_prefix {σ W : ℝ → ℝ} {η β W_min W_max : ℝ}
    (hσ : IsActivationFunction σ η) (hW : IsBoundedMonotoneMemductance W β W_min W_max)
    {ε : ℝ} (hε : 0 < ε) (ℓ : Fin L) {W_d_ℓ : Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    (hWd : W_d_ℓ ∈ realizableMemductanceSet W (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)))
    {α T : ℝ} (hα : 0 < α) (hT : 0 < T) (hTα : T * α ≤ 1 / (β * (η * W_max) ^ ℓ.val))
    (hwide : ∀ κ : Fin (ℓ.val + 1), min (n ℓ.succ) (n ℓ.castSucc) ≤ n ⟨κ.val, by omega⟩)
    (rs : List (Fin (max (n ℓ.succ) (n ℓ.castSucc)))) (hrs : rs.Nodup)
    (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ) :
    ∃ (T_r : Fin (max (n ℓ.succ) (n ℓ.castSucc)) → ℝ) (c : AdmissibleSchedule L n),
      (∀ r, 0 ≤ T_r r) ∧ c.T = (rs.map T_r).sum ∧
      (∀ (κ : Fin L), ℓ.val < κ.val → hardwareFlux σ W φ₀ c.S c.u κ c.T = φ₀ κ) ∧
      (∀ a b, (∀ r ∈ rs, ∀ i : Fin (min (n ℓ.succ) (n ℓ.castSucc)),
          diagBatchTargets (n ℓ.succ) (n ℓ.castSucc) r i ≠ (a, b)) →
        hardwareFlux σ W φ₀ c.S c.u ℓ c.T a b = φ₀ ℓ a b) ∧
      (∀ r ∈ rs, ∀ i : Fin (min (n ℓ.succ) (n ℓ.castSucc)),
        let p := diagBatchTargets (n ℓ.succ) (n ℓ.castSucc) r i
        |W_d_ℓ p.1 p.2 - W (hardwareFlux σ W φ₀ c.S c.u ℓ c.T p.1 p.2)| ≤ ε) := by
  classical
  induction rs generalizing φ₀ with
  | nil =>
    exact ⟨fun _ ↦ 0, AdmissibleSchedule.idle, fun _ ↦ le_rfl, by simp,
      fun κ _ ↦ AdmissibleSchedule.flux_idle σ W φ₀ κ,
      fun a b _ ↦ by rw [AdmissibleSchedule.flux_idle],
      fun _ hr ↦ False.elim (List.not_mem_nil hr)⟩
  | cons r₀ rs ih =>
    have hr₀_not : r₀ ∉ rs := (List.nodup_cons.mp hrs).1
    have hrs_tail : rs.Nodup := (List.nodup_cons.mp hrs).2
    let targets := diagBatchTargets (n ℓ.succ) (n ℓ.castSucc) r₀
    let F := canonicalDisjointPathFamily targets
      (diagBatchTargets_fst_injective _ _ r₀) (diagBatchTargets_snd_injective _ _ r₀) hwide
    obtain ⟨T_b, u_b, hTb_nn, hu_b, hdown₁, hoff₁, herr₁⟩ :=
      parallelBatchWriting_of_disjointPaths hσ hW hε ℓ hWd hα hT hTα F φ₀
    let c₁ : AdmissibleSchedule L n := ⟨T_b, u_b, familySwitchSchedule F, hTb_nn, hu_b,
      isLocallyBoundedMeasurable_familySwitchSchedule F, isSwitchMatrix_familySwitchSchedule F⟩
    obtain ⟨T_r, c₂, hTr_nn, hc₂T, hdown₂, hoff₂, herr₂⟩ :=
      ih hrs_tail (fun κ ↦ hardwareFlux σ W φ₀ c₁.S c₁.u κ c₁.T)
    let T_r' := fun r ↦ if r = r₀ then c₁.T else T_r r
    have hsum : ((r₀ :: rs).map T_r').sum = c₁.T + c₂.T := by
      rw [List.map_cons, List.sum_cons, show T_r' r₀ = c₁.T by simp [T_r'], hc₂T]
      exact congrArg (c₁.T + ·) (congrArg List.sum (List.map_congr_left fun r hr ↦ by
        have hne : r ≠ r₀ := fun he ↦ hr₀_not (he ▸ hr)
        simp [T_r', hne]))
    refine ⟨T_r', c₁.seq c₂, fun r ↦ ?_, by rw [AdmissibleSchedule.seq_T, hsum],
      fun κ hκ ↦ ?_, fun a b hab ↦ ?_, fun r hr i ↦ ?_⟩
    · by_cases h : r = r₀ <;> [simpa [T_r', h] using hTb_nn; simpa [T_r', h] using hTr_nn r]
    · rw [c₁.flux_seq hσ.continuous hW.continuous φ₀ c₂ κ, hdown₂ κ hκ, hdown₁ κ hκ]
    · rw [c₁.flux_seq hσ.continuous hW.continuous φ₀ c₂ ℓ,
        hoff₂ a b (fun r hr i ↦ hab r (List.mem_cons_of_mem _ hr) i),
        hoff₁ a b (fun i he ↦ hab r₀ List.mem_cons_self i he.symm)]
    · rcases List.mem_cons.mp hr with rfl | hr_tail
      · dsimp only
        rw [c₁.flux_seq hσ.continuous hW.continuous φ₀ c₂ ℓ]
        change |W_d_ℓ (targets i).1 (targets i).2 -
          W (hardwareFlux σ W (fun κ' ↦ hardwareFlux σ W φ₀ c₁.S c₁.u κ' c₁.T)
            c₂.S c₂.u ℓ c₂.T (targets i).1 (targets i).2)| ≤ ε
        rw [hoff₂ (targets i).1 (targets i).2 (fun r' hr' i' he ↦
          diagBatchTargets_disjoint_of_ne (n ℓ.succ) (n ℓ.castSucc)
            (fun h ↦ by subst h; exact hr₀_not hr') i' i he)]
        exact herr₁ i
      · rw [c₁.flux_seq hσ.continuous hW.continuous φ₀ c₂ ℓ]; exact herr₂ r hr_tail i

private lemma parallelPrefixWriting_of_wide_prefix {σ W : ℝ → ℝ} {η β W_min W_max : ℝ}
    (hσ : IsActivationFunction σ η) (hW : IsBoundedMonotoneMemductance W β W_min W_max)
    {ε : ℝ} (hε : 0 < ε)
    {W_d : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    (hWd : ∀ ℓ, W_d ℓ ∈ realizableMemductanceSet W (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)))
    {α T : Fin L → ℝ}
    (hparams : ∀ ℓ : Fin L, 0 < α ℓ ∧ 0 < T ℓ ∧ T ℓ * α ℓ ≤ 1 / (β * (η * W_max) ^ ℓ.val))
    (hwide : ∀ (ℓ : Fin L) (κ : Fin (ℓ.val + 1)),
      min (n ℓ.succ) (n ℓ.castSucc) ≤ n ⟨κ.val, by omega⟩) :
    ∀ (m : ℕ) (_ : m ≤ L) (φ₀ : ∀ κ : Fin L, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ),
      ∃ (T_batch : ∀ ℓ : Fin L, Fin (max (n ℓ.castSucc) (n ℓ.succ)) → ℝ)
        (c : AdmissibleSchedule L n),
        (∀ ℓ r, 0 ≤ T_batch ℓ r) ∧
        c.T = (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.val < m),
          ∑ r : Fin (max (n ℓ.castSucc) (n ℓ.succ)), T_batch ℓ r) ∧
        (∀ κ : Fin L, m ≤ κ.val → hardwareFlux σ W φ₀ c.S c.u κ c.T = φ₀ κ) ∧
        (∀ ℓ : Fin L, ℓ.val < m → ∀ k j,
          |W_d ℓ k j - W (hardwareFlux σ W φ₀ c.S c.u ℓ c.T k j)| ≤ ε) := by
  classical
  intro m; induction m with
  | zero =>
    exact fun _ _ ↦ ⟨fun _ _ ↦ 0, AdmissibleSchedule.idle, fun _ _ ↦ le_rfl,
      by simp, fun κ _ ↦ AdmissibleSchedule.flux_idle σ W _ κ,
      fun _ hlt ↦ absurd hlt (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm φ₀
    let ℓ₀ : Fin L := ⟨m, hm⟩
    let rs := List.finRange (max (n ℓ₀.succ) (n ℓ₀.castSucc))
    obtain ⟨T_r, c₁, hTr_nn, hc₁T, hdown₁, _, herr₁⟩ :=
      parallelLayerWriting_of_wide_prefix hσ hW hε ℓ₀ (hWd ℓ₀) (hparams ℓ₀).1
        (hparams ℓ₀).2.1 (hparams ℓ₀).2.2 (hwide ℓ₀) rs (List.nodup_finRange _) φ₀
    obtain ⟨T_prev, c₂, hTp_nn, hc₂T, hpres₂, herr₂⟩ :=
      ih (Nat.le_of_succ_le hm) (fun κ ↦ hardwareFlux σ W φ₀ c₁.S c₁.u κ c₁.T)
    let hcast : max (n ℓ₀.castSucc) (n ℓ₀.succ) = max (n ℓ₀.succ) (n ℓ₀.castSucc) :=
      Nat.max_comm _ _
    let T_batch : ∀ ℓ : Fin L, Fin (max (n ℓ.castSucc) (n ℓ.succ)) → ℝ := fun ℓ r ↦
      if h : ℓ = ℓ₀ then T_r (Fin.cast (by subst h; exact hcast) r) else T_prev ℓ r
    have hfilt : Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.val < m + 1) =
        insert ℓ₀ (Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.val < m)) := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).symm.imp_left (Fin.ext ·),
        fun h ↦ h.elim (fun he ↦ he ▸ Nat.lt_succ_self m) Nat.lt_succ_of_lt⟩
    have hnot_mem : ℓ₀ ∉ Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.val < m) := by simp [ℓ₀]
    have hsum_ℓ₀ : (∑ r : Fin (max (n ℓ₀.castSucc) (n ℓ₀.succ)), T_batch ℓ₀ r) = c₁.T := by
      have heq : (∑ r : Fin (max (n ℓ₀.castSucc) (n ℓ₀.succ)), T_batch ℓ₀ r) =
          ∑ r : Fin (max (n ℓ₀.succ) (n ℓ₀.castSucc)), T_r r := by
        refine Fintype.sum_equiv (Fin.castOrderIso hcast).toEquiv _ _ fun r ↦ ?_
        simp [T_batch]
      dsimp only [rs] at hc₁T
      rw [heq, hc₁T, ← Fin.sum_univ_def]
    have hsum : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ ℓ.val < m + 1),
        ∑ r : Fin (max (n ℓ.castSucc) (n ℓ.succ)), T_batch ℓ r) = c₁.T + c₂.T := by
      rw [hfilt, Finset.sum_insert hnot_mem, hsum_ℓ₀, hc₂T]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun ℓ hℓ ↦ by
        have hne : ℓ ≠ ℓ₀ := fun h ↦ hnot_mem (h ▸ hℓ)
        simp [T_batch, hne])
    refine ⟨T_batch, c₁.seq c₂, fun ℓ r ↦ ?_, by rw [AdmissibleSchedule.seq_T, hsum],
      fun κ hκ ↦ ?_, fun ℓ hℓ k j ↦ ?_⟩
    · by_cases h : ℓ = ℓ₀
      · simpa [T_batch, h] using hTr_nn _
      · simpa [T_batch, h] using hTp_nn ℓ r
    · rw [c₁.flux_seq hσ.continuous hW.continuous φ₀ c₂ κ, hpres₂ κ (by omega), hdown₁ κ hκ]
    · rw [c₁.flux_seq hσ.continuous hW.continuous φ₀ c₂ ℓ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hℓ with hlt | heq
      · exact herr₂ ℓ hlt k j
      · have hℓ₀ : ℓ = ℓ₀ := Fin.ext heq; subst hℓ₀
        rw [hpres₂ ℓ₀ le_rfl]
        obtain ⟨r, i, hri⟩ := exists_diagBatchTargets_eq (n ℓ₀.succ) (n ℓ₀.castSucc) k j
        have hres := herr₁ r (by simp [rs]) i
        simpa [hri] using hres

/-- **Remark 7 (Parallel Diagonal Writing under Upstream Width Sufficiency)**
(`Writing/controller.tex`, lines 96--99): whenever every upstream layer `κ ≤ ℓ` has width at least
`min {n_ℓ, n_{ℓ+1}}` (e.g., first-layer networks or non-increasing architectures), partitioning each
crossbar into `max {n_ℓ, n_{ℓ+1}}` row/column-disjoint diagonal matchings solves
`SolvesWritingProblem` in `∑_{ℓ=0}^{L-1} max {n_ℓ, n_{ℓ+1}}` simultaneous parallel diagonal calls.
-/
theorem parallelDiagonalWriting_of_wide_prefix {σ W : ℝ → ℝ} {η β W_min W_max : ℝ}
    (hσ : IsActivationFunction σ η) (hW : IsBoundedMonotoneMemductance W β W_min W_max)
    {ε : ℝ} (hε : 0 < ε)
    {W_d : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    (hWd : ∀ ℓ, W_d ℓ ∈ realizableMemductanceSet W (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)))
    {α T : Fin L → ℝ}
    (hparams : ∀ ℓ : Fin L, 0 < α ℓ ∧ 0 < T ℓ ∧ T ℓ * α ℓ ≤ 1 / (β * (η * W_max) ^ ℓ.val))
    (hwide : ∀ (ℓ : Fin L) (κ : Fin (ℓ.val + 1)),
      min (n ℓ.succ) (n ℓ.castSucc) ≤ n ⟨κ.val, by omega⟩)
    (φ₀ : ∀ ℓ : Fin L, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) :
    ∃ (T_batch : ∀ ℓ : Fin L, Fin (max (n ℓ.castSucc) (n ℓ.succ)) → ℝ)
      (P₀ : ℝ → Fin (n 0) → ℝ)
      (S : ∀ ℓ : Fin L, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ),
      (∀ ℓ r, 0 ≤ T_batch ℓ r) ∧
      SolvesWritingProblem σ W ε W_d φ₀
        (∑ ℓ : Fin L, ∑ r : Fin (max (n ℓ.castSucc) (n ℓ.succ)), T_batch ℓ r) P₀ S := by
  obtain ⟨T_batch, c, hT_nn, hcT, _, herr⟩ :=
    parallelPrefixWriting_of_wide_prefix hσ hW hε hWd hparams hwide L le_rfl φ₀
  rw [Finset.filter_true_of_mem fun ℓ _ ↦ ℓ.isLt] at hcT
  refine ⟨T_batch, c.u, c.S, hT_nn, ?_⟩
  rw [solvesWritingProblem_def, ← hcT]
  exact ⟨c.hT, fun ℓ t _ ↦ c.hS_sw ℓ t, fun j ↦ c.u_intervalIntegrable j,
    fun ℓ a b ↦ c.flux_intervalIntegrable hσ.continuous hW.continuous φ₀ ℓ a b,
    fun ℓ k j ↦ herr ℓ ℓ.isLt k j⟩

/-- **Remark 7 (Single-Layer / First-Layer Parallel Diagonal Writing)**: for `L = 1` (`ℓ = 0`),
the upstream width sufficiency holds unconditionally, solving `SolvesWritingProblem` in
`max {n_0, n_1}` diagonal batches without any architectural width restriction. -/
theorem parallelDiagonalWriting_firstLayer {n : Fin 2 → ℕ} {σ W : ℝ → ℝ} {η β W_min W_max : ℝ}
    (hσ : IsActivationFunction σ η) (hW : IsBoundedMonotoneMemductance W β W_min W_max)
    {ε : ℝ} (hε : 0 < ε)
    {W_d : ∀ ℓ : Fin 1, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ}
    (hWd : ∀ ℓ, W_d ℓ ∈ realizableMemductanceSet W (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)))
    {α T : Fin 1 → ℝ} (hparams : ∀ ℓ : Fin 1, 0 < α ℓ ∧ 0 < T ℓ ∧ T ℓ * α ℓ ≤ 1 / β)
    (φ₀ : ∀ ℓ : Fin 1, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ) :
    ∃ (T_batch : Fin (max (n 0) (n 1)) → ℝ) (P₀ : ℝ → Fin (n 0) → ℝ)
      (S : ∀ ℓ : Fin 1, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ),
      (∀ r, 0 ≤ T_batch r) ∧
      SolvesWritingProblem σ W ε W_d φ₀ (∑ r : Fin (max (n 0) (n 1)), T_batch r) P₀ S := by
  have hp' : ∀ ℓ : Fin 1, 0 < α ℓ ∧ 0 < T ℓ ∧ T ℓ * α ℓ ≤ 1 / (β * (η * W_max) ^ ℓ.val) :=
    fun ℓ ↦ by have h := hparams ℓ; fin_cases ℓ; simpa using h
  have hwide : ∀ (ℓ : Fin 1) (κ : Fin (ℓ.val + 1)),
      min (n ℓ.succ) (n ℓ.castSucc) ≤ n ⟨κ.val, by omega⟩ := fun ℓ κ ↦ by
    fin_cases ℓ; fin_cases κ; exact min_le_right _ _
  obtain ⟨Tb, P₀, S, hnn, hsol⟩ :=
    parallelDiagonalWriting_of_wide_prefix hσ hW hε hWd hp' hwide φ₀
  refine ⟨fun r ↦ Tb 0 r, P₀, S, fun r ↦ hnn 0 r, ?_⟩
  simpa using hsol

/-- **Remark 7 Bottleneck Counterexample (`L = 2`, `n = ![1, 2, 2]`, `ℓ = 1`)**: when an upstream
bottleneck layer satisfies `n_0 = 1 < 2 = min {n_1, n_2}`, two diagonal entries `(0, 0)` and
`(1, 1)` of layer `2` starting from `φ₀ = 0` (`W(0) = 2`) cannot be driven simultaneously within
`ε = 1 / 2` of `diag(1, 3)` by any single time-constant binary switch configuration `(S₀, S₁)` and
any external input `u`, proving that Remark 7 requires `n_κ ≥ min {n_ℓ, n_{ℓ+1}}` for `κ ≤ ℓ`. -/
theorem not_parallelDiagonalWriting_bottleneck {σ W : ℝ → ℝ} (hσ0 : σ 0 = 0)
    (hW0 : W 0 = 2) :
    let n : Fin 3 → ℕ := ![1, 2, 2]
    let φ₀ : ∀ κ : Fin 2, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ := fun _ ↦ 0
    let W_d₁ : Matrix (Fin (n (1 : Fin 2).succ)) (Fin (n (1 : Fin 2).castSucc)) ℝ :=
      Matrix.of fun k j ↦ if k.val = j.val then (if k.val = 0 then 1 else 3) else 2
    ∀ (S₀ : Matrix (Fin (n (0 : Fin 2).succ)) (Fin (n (0 : Fin 2).castSucc)) ℝ)
      (S₁ : Matrix (Fin (n (1 : Fin 2).succ)) (Fin (n (1 : Fin 2).castSucc)) ℝ),
      IsSwitchMatrix S₀ → IsSwitchMatrix S₁ →
      ∀ (u : ℝ → Fin (n 0) → ℝ) (T : ℝ),
        let S : ∀ κ : Fin 2, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ :=
          fun κ _ ↦ match κ with | ⟨0, _⟩ => S₀ | ⟨1, _⟩ => S₁
        let k0 : Fin (n (1 : Fin 2).succ) := ⟨0, by decide⟩
        let j0 : Fin (n (1 : Fin 2).castSucc) := ⟨0, by decide⟩
        let k1 : Fin (n (1 : Fin 2).succ) := ⟨1, by decide⟩
        let j1 : Fin (n (1 : Fin 2).castSucc) := ⟨1, by decide⟩
        ¬ (|W_d₁ k0 j0 - W (hardwareFlux σ W φ₀ S u 1 T k0 j0)| ≤ 1 / 2 ∧
          |W_d₁ k1 j1 - W (hardwareFlux σ W φ₀ S u 1 T k1 j1)| ≤ 1 / 2) := by
  intro n φ₀ W_d₁ S₀ S₁ hS₀ hS₁ u T S k0 j0 k1 j1 ⟨h00, h11⟩
  rw [isSwitchMatrix_iff] at hS₀ hS₁
  have hw00 : W_d₁ k0 j0 = 1 := by simp [W_d₁, k0, j0]
  have hw11 : W_d₁ k1 j1 = 3 := by simp [W_d₁, k1, j1]
  rw [hw00] at h00; rw [hw11] at h11
  let b0 : Fin (n (0 : Fin 2).castSucc) := ⟨0, by decide⟩
  let a0 : Fin (n (0 : Fin 2).succ) := ⟨0, by decide⟩
  let a1 : Fin (n (0 : Fin 2).succ) := ⟨1, by decide⟩
  have hb_uniq : ∀ b : Fin (n (0 : Fin 2).castSucc), b = b0 := fun b ↦ by
    ext; have hb := b.isLt; dsimp [n] at hb; dsimp [b0]; omega
  have hS1_00 : S₁ k0 j0 = 1 := by
    rcases hS₁ k0 j0 with h0 | h1
    · have hfl : hardwareFlux σ W φ₀ S u 1 T k0 j0 = 0 := by
        simp [hardwareFlux_apply, φ₀, S, h0]
      rw [hfl, hW0] at h00; norm_num at h00
    · exact h1
  have hS1_11 : S₁ k1 j1 = 1 := by
    rcases hS₁ k1 j1 with h0 | h1
    · have hfl : hardwareFlux σ W φ₀ S u 1 T k1 j1 = 0 := by
        simp [hardwareFlux_apply, φ₀, S, h0]
      rw [hfl, hW0] at h11; norm_num at h11
    · exact h1
  have hS0_00 : S₀ a0 b0 = 1 := by
    rcases hS₀ a0 b0 with h0 | h1
    · have hp : ∀ r : ℝ, hardwareVoltage σ W φ₀ S u (1 : Fin 2).castSucc r j0 = 0 := fun r ↦ by
        change hardwareVoltage σ W φ₀ S u (0 : Fin 2).succ r a0 = 0
        rw [hardwareVoltage_succ, applyActivation_apply, hardwareCurrent_apply]
        have hsum : (∑ b : Fin (n (0 : Fin 2).castSucc),
            W (hardwareFlux σ W φ₀ S u 0 r a0 b) * S 0 r a0 b *
              hardwareVoltage σ W φ₀ S u (0 : Fin 2).castSucc r b) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by rw [hb_uniq b]; simp [S, h0]
        rw [hsum, hσ0]
      have hfl : hardwareFlux σ W φ₀ S u 1 T k0 j0 = 0 := by
        rw [hardwareFlux_apply, show φ₀ 1 k0 j0 = 0 from rfl, zero_add]
        have hz : (fun r ↦ S 1 r k0 j0 *
            hardwareVoltage σ W φ₀ S u (1 : Fin 2).castSucc r j0) = fun _ ↦ 0 :=
          funext fun r ↦ by rw [hp r, mul_zero]
        rw [hz, intervalIntegral.integral_zero]
      rw [hfl, hW0] at h00; norm_num at h00
    · exact h1
  have hS0_10 : S₀ a1 b0 = 1 := by
    rcases hS₀ a1 b0 with h0 | h1
    · have hp : ∀ r : ℝ, hardwareVoltage σ W φ₀ S u (1 : Fin 2).castSucc r j1 = 0 := fun r ↦ by
        change hardwareVoltage σ W φ₀ S u (0 : Fin 2).succ r a1 = 0
        rw [hardwareVoltage_succ, applyActivation_apply, hardwareCurrent_apply]
        have hsum : (∑ b : Fin (n (0 : Fin 2).castSucc),
            W (hardwareFlux σ W φ₀ S u 0 r a1 b) * S 0 r a1 b *
              hardwareVoltage σ W φ₀ S u (0 : Fin 2).castSucc r b) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by rw [hb_uniq b]; simp [S, h0]
        rw [hsum, hσ0]
      have hfl : hardwareFlux σ W φ₀ S u 1 T k1 j1 = 0 := by
        rw [hardwareFlux_apply, show φ₀ 1 k1 j1 = 0 from rfl, zero_add]
        have hz : (fun r ↦ S 1 r k1 j1 *
            hardwareVoltage σ W φ₀ S u (1 : Fin 2).castSucc r j1) = fun _ ↦ 0 :=
          funext fun r ↦ by rw [hp r, mul_zero]
        rw [hz, intervalIntegral.integral_zero]
      rw [hfl, hW0] at h11; norm_num at h11
    · exact h1
  have hp_eq : ∀ r : ℝ, hardwareVoltage σ W φ₀ S u (1 : Fin 2).castSucc r j0 =
      hardwareVoltage σ W φ₀ S u (1 : Fin 2).castSucc r j1 := fun r ↦ by
    have hfl0 : hardwareFlux σ W φ₀ S u 0 r a0 b0 = hardwareFlux σ W φ₀ S u 0 r a1 b0 := by
      simp [hardwareFlux_apply, φ₀, S, hS0_00, hS0_10]
    change hardwareVoltage σ W φ₀ S u (0 : Fin 2).succ r a0 =
      hardwareVoltage σ W φ₀ S u (0 : Fin 2).succ r a1
    simp only [hardwareVoltage_succ, applyActivation_apply, hardwareCurrent_apply]
    have hsum0 : (∑ b : Fin (n (0 : Fin 2).castSucc),
        W (hardwareFlux σ W φ₀ S u 0 r a0 b) * S 0 r a0 b *
          hardwareVoltage σ W φ₀ S u (0 : Fin 2).castSucc r b) =
        W (hardwareFlux σ W φ₀ S u 0 r a0 b0) * 1 *
          hardwareVoltage σ W φ₀ S u (0 : Fin 2).castSucc r b0 := by
      rw [Finset.sum_eq_single b0]
      · simp [S, hS0_00]
      · intro b _ hb; exact absurd (hb_uniq b) hb
      · intro hmem; exact absurd (Finset.mem_univ b0) hmem
    have hsum1 : (∑ b : Fin (n (0 : Fin 2).castSucc),
        W (hardwareFlux σ W φ₀ S u 0 r a1 b) * S 0 r a1 b *
          hardwareVoltage σ W φ₀ S u (0 : Fin 2).castSucc r b) =
        W (hardwareFlux σ W φ₀ S u 0 r a1 b0) * 1 *
          hardwareVoltage σ W φ₀ S u (0 : Fin 2).castSucc r b0 := by
      rw [Finset.sum_eq_single b0]
      · simp [S, hS0_10]
      · intro b _ hb; exact absurd (hb_uniq b) hb
      · intro hmem; exact absurd (Finset.mem_univ b0) hmem
    rw [hsum0, hsum1, hfl0]
  have hflux_eq : hardwareFlux σ W φ₀ S u 1 T k0 j0 = hardwareFlux σ W φ₀ S u 1 T k1 j1 := by
    simp only [hardwareFlux_apply]
    rw [show φ₀ 1 k0 j0 = 0 from rfl, show φ₀ 1 k1 j1 = 0 from rfl, zero_add, zero_add]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [show S 1 r k0 j0 = S₁ k0 j0 from rfl, show S 1 r k1 j1 = S₁ k1 j1 from rfl,
      hS1_00, hS1_11, hp_eq r]
  rw [hflux_eq] at h00
  have h1 := (abs_le.mp h00).1
  have h2 := (abs_le.mp h11).2
  linarith

private lemma isActivationFunction_id : IsActivationFunction id 1 :=
  isActivationFunction_iff.mpr ⟨contDiff_id, fun _ ↦ rfl, strictMono_id, zero_lt_one,
    fun x y ↦ by simp⟩

private lemma isBoundedMonotoneMemductance_two_add_arctan :
    IsBoundedMonotoneMemductance (fun φ ↦ 2 + Real.arctan φ) 1
      (2 - Real.pi / 2) (2 + Real.pi / 2) := by
  have hlip : LipschitzWith 1 Real.arctan := by
    refine lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan fun x ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one, Real.deriv_arctan]
    dsimp only
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  refine isBoundedMonotoneMemductance_iff.mpr
    ⟨fun x y hxy ↦ by linarith [Real.arctan_strictMono hxy], zero_lt_one, fun x y ↦ ?_,
      by linarith [Real.pi_lt_four], by linarith [Real.pi_pos], fun x ↦
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan x], by linarith [Real.arctan_lt_pi_div_two x]⟩⟩
  have hd := hlip.dist_le_mul x y
  rw [show (2 + Real.arctan x) - (2 + Real.arctan y) = Real.arctan x - Real.arctan y by ring]
  simpa [Real.dist_eq] using hd

/-- Concrete zero-hypothesis non-degenerate witness for `parallelDiagonalWriting_firstLayer` on
`n = ![2, 3]` with `σ = id`, `W(φ) = 2 + arctan(φ)`, `ε = 1 / 2`, `W_d = 2`, `α = 1`, `T = 1`, and
`φ₀ = 0`. -/
theorem parallelDiagonalWriting_firstLayer_witness :
    let n : Fin 2 → ℕ := ![2, 3]
    let σ : ℝ → ℝ := id
    let W : ℝ → ℝ := fun φ ↦ 2 + Real.arctan φ
    let W_d : ∀ ℓ : Fin 1, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ :=
      fun _ ↦ Matrix.of fun _ _ ↦ 2
    let φ₀ : ∀ ℓ : Fin 1, Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ := fun _ ↦ 0
    ∃ (T_batch : Fin (max (n 0) (n 1)) → ℝ) (P₀ : ℝ → Fin (n 0) → ℝ)
      (S : ∀ ℓ : Fin 1, ℝ → Matrix (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) ℝ),
      (∀ r, 0 ≤ T_batch r) ∧
      SolvesWritingProblem σ W (1 / 2) W_d φ₀
        (∑ r : Fin (max (n 0) (n 1)), T_batch r) P₀ S := by
  intro n σ W W_d φ₀
  have hWd : ∀ ℓ : Fin 1,
      W_d ℓ ∈ realizableMemductanceSet W (Fin (n ℓ.succ)) (Fin (n ℓ.castSucc)) := fun _ ↦
    mem_realizableMemductanceSet_iff.mpr
      ⟨fun _ _ ↦ by dsimp [W_d]; norm_num, 0, by ext k j; simp [W_d, W]⟩
  exact parallelDiagonalWriting_firstLayer isActivationFunction_id
    isBoundedMonotoneMemductance_two_add_arctan (by norm_num : (0 : ℝ) < 1 / 2) hWd
    (α := fun _ ↦ 1) (T := fun _ ↦ 1) (fun _ ↦ ⟨zero_lt_one, zero_lt_one, by norm_num⟩) φ₀

/-- Concrete zero-hypothesis witness for `not_parallelDiagonalWriting_bottleneck` using `σ = id`
and `W(φ) = 2 + arctan(φ)`, verifying both the standing assumptions on `(σ, W)` and realizability
`W_d₁ ∈ realizableMemductanceSet W _ _` (`1, 2, 3 ∈ (2 - π / 2, 2 + π / 2)` via
`Real.arctan_tan`). -/
theorem not_parallelDiagonalWriting_bottleneck_arctan :
    let n : Fin 3 → ℕ := ![1, 2, 2]
    let σ : ℝ → ℝ := id
    let W : ℝ → ℝ := fun φ ↦ 2 + Real.arctan φ
    let φ₀ : ∀ κ : Fin 2, Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ := fun _ ↦ 0
    let W_d₁ : Matrix (Fin (n (1 : Fin 2).succ)) (Fin (n (1 : Fin 2).castSucc)) ℝ :=
      Matrix.of fun k j ↦ if k.val = j.val then (if k.val = 0 then 1 else 3) else 2
    IsActivationFunction σ 1 ∧
    IsBoundedMonotoneMemductance W 1 (2 - Real.pi / 2) (2 + Real.pi / 2) ∧
    W_d₁ ∈ realizableMemductanceSet W (Fin (n (1 : Fin 2).succ))
      (Fin (n (1 : Fin 2).castSucc)) ∧
    ∀ (S₀ : Matrix (Fin (n (0 : Fin 2).succ)) (Fin (n (0 : Fin 2).castSucc)) ℝ)
      (S₁ : Matrix (Fin (n (1 : Fin 2).succ)) (Fin (n (1 : Fin 2).castSucc)) ℝ),
      IsSwitchMatrix S₀ → IsSwitchMatrix S₁ →
      ∀ (u : ℝ → Fin (n 0) → ℝ) (T : ℝ),
        let S : ∀ κ : Fin 2, ℝ → Matrix (Fin (n κ.succ)) (Fin (n κ.castSucc)) ℝ :=
          fun κ _ ↦ match κ with | ⟨0, _⟩ => S₀ | ⟨1, _⟩ => S₁
        let k0 : Fin (n (1 : Fin 2).succ) := ⟨0, by decide⟩
        let j0 : Fin (n (1 : Fin 2).castSucc) := ⟨0, by decide⟩
        let k1 : Fin (n (1 : Fin 2).succ) := ⟨1, by decide⟩
        let j1 : Fin (n (1 : Fin 2).castSucc) := ⟨1, by decide⟩
        ¬ (|W_d₁ k0 j0 - W (hardwareFlux σ W φ₀ S u 1 T k0 j0)| ≤ 1 / 2 ∧
          |W_d₁ k1 j1 - W (hardwareFlux σ W φ₀ S u 1 T k1 j1)| ≤ 1 / 2) := by
  intro n σ W φ₀ W_d₁
  refine ⟨isActivationFunction_id, isBoundedMonotoneMemductance_two_add_arctan, ?_,
    not_parallelDiagonalWriting_bottleneck (σ := σ) (W := W) rfl (by simp [W])⟩
  refine mem_realizableMemductanceSet_iff.mpr
    ⟨fun k j ↦ by dsimp [W_d₁]; split_ifs <;> norm_num,
      Matrix.of fun k j ↦ Real.tan (W_d₁ k j - 2), ?_⟩
  ext k j
  simp only [memductanceMatrix_apply, Matrix.of_apply, W]
  have hlo : -(Real.pi / 2) < W_d₁ k j - 2 := by
    dsimp [W_d₁]; split_ifs <;> linarith [Real.pi_gt_three]
  have hhi : W_d₁ k j - 2 < Real.pi / 2 := by
    dsimp [W_d₁]; split_ifs <;> linarith [Real.pi_gt_three]
  rw [Real.arctan_tan hlo hhi]
  ring

end Remark7Theorems

end ParallelDiagonalWriting

end Papers.arxiv_2507_15324

