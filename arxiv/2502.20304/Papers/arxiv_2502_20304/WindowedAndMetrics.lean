module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Michael Solomon, Rosemary Renaut,
   Matthias Chung, "Fast $\ell_1$-Regularized EEG Source Localization Using Variable
   Projection", arXiv:2502.20304 (v1), https://arxiv.org/abs/2502.20304v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod

import Mathlib.Tactic.FinCases

/-!
# Windowed Variable Projection Solver and EEG Reconstruction Metrics

Formalization of the overlapping moving-window time partition, sequential windowed variable
projection augmented Lagrangian solver, and quantitative reconstruction evaluation metrics from
Section 4 of Solomon, Renaut, and Chung, *Fast $\ell_1$-Regularized
EEG Source Localization Using Variable Projection* (`arXiv:2502.20304v1`).

All definitions and theorems are verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Overlapping time-window partition**: `windowTimeIndex`, `windowTimeFin`,
  `windowTimeIndex_strictMono_within`, `windowTimeIndex_overlap`, `windowTimeFin_overlap`,
  `exists_window_of_lt`, `windowRange_unit_eq`, and `exists_window_of_lt_unit`.
- **Sequential windowed VPAL solver**: `sliceTimeWindow`, `warmStartFromPrevWindow`,
  `windowedVPALSeq`, `windowedVPALSeq_zero`, `windowedVPALSeq_succ`, `assembleWindowedMatrix`,
  `assembleWindowedMatrix_zero`, `assembleWindowedMatrix_eq_window`, and
  `assembleWindowedMatrix_eq_window_of_overlap`.
- **Evaluation metrics**: `relativeError`, `relativeError_nonneg`, `relativeError_eq_zero_iff`,
  `relativeError_self`, `relativeError_smul`, `matrixMaxEntry`, `le_matrixMaxEntry`,
  `matrixMaxEntry_le`, `peakSignalToNoiseRatio`, `peakSignalToNoiseRatio_pos`, `graphTVSparsity`,
  `graphTVSparsity_nonneg`, `graphTVSparsity_le`, `graphTVSparsity_le_div`, and
  `graphTVSparsity_eq_zero_of_mul_eq_zero`.
- **Concrete `2 × 3` cortical-mesh benchmark**: `benchmarkXTrue`, `benchmarkX`, `benchmarkD2`,
  `benchmarkWindowSolve`, `benchmark_windowedVPALSeq_assemble`, `benchmark_relativeError`,
  `benchmark_peakSignalToNoiseRatio`, and `benchmark_graphTVSparsity`.

## Source correspondence

Anchored to `mainarxiv.tex`:

- : `windowTimeIndex`, `windowTimeFin`,
  `windowTimeIndex_strictMono_within`, `windowTimeIndex_overlap`, `exists_window_of_lt`,
  `windowRange_unit_eq`, and `exists_window_of_lt_unit`.
- : `sliceTimeWindow`, `warmStartFromPrevWindow`, `windowedVPALSeq`,
  `assembleWindowedMatrix`, and `assembleWindowedMatrix_eq_window`.
-  (eq. (581) and sparsity definition): `relativeError`,
  `matrixMaxEntry`, `peakSignalToNoiseRatio`, `graphTVSparsity`, and their analytical and
  benchmark properties.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_2502_20304

/-! ### Overlapping Time-Window Partition -/

section TimeWindows

/-- Global zero-based discrete time index `j * w + s` associated with window `j : Fin J` and
local offset `s : Fin (w + 1)`, where `w` is the step stride between consecutive windows. -/
def windowTimeIndex {J : ℕ} (w : ℕ) (j : Fin J) (s : Fin (w + 1)) : ℕ :=
  j.1 * w + s.1

/-- Definitional unfolding of `windowTimeIndex`. -/
@[simp, grind =]
theorem windowTimeIndex_def {J : ℕ} (w : ℕ) (j : Fin J) (s : Fin (w + 1)) :
    windowTimeIndex w j s = j.1 * w + s.1 :=
  rfl

/-- Embedded global time index in `Fin (J * w + 1)` for window `j : Fin J` and local offset
`s : Fin (w + 1)`. -/
def windowTimeFin (J w : ℕ) (j : Fin J) (s : Fin (w + 1)) :
    Fin (J * w + 1) :=
  ⟨windowTimeIndex w j s, by
    have hj : j.1 + 1 ≤ J := j.isLt
    have hs : s.1 ≤ w := Nat.lt_succ_iff.mp s.isLt
    have hmul : j.1 * w + w ≤ J * w := by
      simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right w hj
    dsimp [windowTimeIndex]
    omega⟩

/-- Definitional value of `windowTimeFin` in `ℕ`. -/
@[simp, grind =]
theorem windowTimeFin_val (J w : ℕ) (j : Fin J) (s : Fin (w + 1)) :
    (windowTimeFin J w j s).1 = windowTimeIndex w j s :=
  rfl

/-- Within each time window `j`, the global time index `s ↦ windowTimeIndex w j s` is strictly
monotone in the local offset `s`. -/
theorem windowTimeIndex_strictMono_within {J : ℕ} (w : ℕ) (j : Fin J) :
    StrictMono (windowTimeIndex w j) := by
  intro s₁ s₂ hs
  simp only [windowTimeIndex]
  omega

/-- Adjacent windows `j` and `j + 1` overlap at a single shared boundary time point: the initial
offset `0` of window `j + 1` coincides with the terminal offset `w` of window `j`. -/
theorem windowTimeIndex_overlap {J : ℕ} (w j : ℕ) (hj : j < J) (hj1 : j + 1 < J) :
    windowTimeIndex w ⟨j + 1, hj1⟩ 0 =
      windowTimeIndex w ⟨j, hj⟩ ⟨w, Nat.lt_succ_self w⟩ := by
  simp [windowTimeIndex, Nat.add_mul]

/-- Embedded `Fin (J * w + 1)` equality at the shared boundary between adjacent windows `j` and
`j + 1`. -/
theorem windowTimeFin_overlap (J w j : ℕ)
    (hj : j < J) (hj1 : j + 1 < J) :
    windowTimeFin J w ⟨j + 1, hj1⟩ 0 =
      windowTimeFin J w ⟨j, hj⟩ ⟨w, Nat.lt_succ_self w⟩ :=
  Fin.ext (windowTimeIndex_overlap w j hj hj1)

/-- Every discrete time index `t < J * w + 1` belongs to at least one overlapping window
`j : Fin J` at some local offset `s : Fin (w + 1)` whenever `0 < J` and `0 < w`. -/
theorem exists_window_of_lt {J w : ℕ} (hJ : 0 < J) (hw : 0 < w)
    {t : ℕ} (ht : t < J * w + 1) :
    ∃ (j : Fin J) (s : Fin (w + 1)), windowTimeIndex w j s = t := by
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
  · refine ⟨⟨t / w, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hlt)⟩,
      ⟨t % w, Nat.lt_succ_of_lt (Nat.mod_lt t hw)⟩, ?_⟩
    simp [windowTimeIndex, Nat.div_add_mod']
  · refine ⟨⟨J - 1, Nat.sub_lt hJ Nat.zero_lt_one⟩, ⟨w, Nat.lt_succ_self w⟩, ?_⟩
    simp only [windowTimeIndex]
    rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left w hJ)]

/-- Initial time index of window `k` in the unit-stride specialization `w = 1`. -/
theorem windowTimeIndex_unit_zero {J : ℕ} (k : Fin J) :
    windowTimeIndex 1 k 0 = k.1 := by
  simp [windowTimeIndex]

/-- Terminal time index of window `k` in the unit-stride specialization `w = 1`. -/
theorem windowTimeIndex_unit_one {J : ℕ} (k : Fin J) :
    windowTimeIndex 1 k 1 = k.1 + 1 := by
  simp [windowTimeIndex]

/-- In the unit-stride specialization `w = 1` (`T = J + 1`), the `k`-th window covers the two
consecutive time points `{k, k + 1}`. -/
theorem windowRange_unit_eq {J : ℕ} (k : Fin J) :
    Set.range (windowTimeIndex 1 k) = {k.1, k.1 + 1} := by
  ext t
  rw [Set.mem_range]
  change (∃ y : Fin 2, windowTimeIndex 1 k y = t) ↔ t ∈ ({k.1, k.1 + 1} : Set ℕ)
  rw [Fin.exists_fin_two]
  simp [windowTimeIndex, eq_comm]

/-- Every time index `t < J + 1` belongs to at least one two-point window `W_k = {k, k + 1}` in
the unit-stride specialization `w = 1` when `0 < J`. -/
theorem exists_window_of_lt_unit {J : ℕ} (hJ : 0 < J) {t : ℕ} (ht : t < J + 1) :
    ∃ (k : Fin J) (s : Fin 2), windowTimeIndex 1 k s = t := by
  simpa using exists_window_of_lt hJ Nat.zero_lt_one (by simpa using ht)

end TimeWindows

/-! ### Sequential Windowed VPAL Solver -/

section WindowedSolver

/-- Extract the `p × (w + 1)` observation submatrix corresponding to time window `j : Fin J`
from the full `p × (J * w + 1)` EEG measurement matrix `B`. -/
noncomputable def sliceTimeWindow {p J w : ℕ} (B : Matrix (Fin p) (Fin (J * w + 1)) ℝ)
    (j : Fin J) : Matrix (Fin p) (Fin (w + 1)) ℝ :=
  Matrix.of fun i s ↦ B i (windowTimeFin J w j s)

/-- Entrywise evaluation of `sliceTimeWindow`. -/
@[simp, grind =]
theorem sliceTimeWindow_apply {p J w : ℕ} (B : Matrix (Fin p) (Fin (J * w + 1)) ℝ)
    (j : Fin J) (i : Fin p) (s : Fin (w + 1)) :
    sliceTimeWindow B j i s = B i (windowTimeFin J w j s) :=
  rfl

/-- Construct the warm-start initial guess for the next time window by replicating the terminal
reconstructed column `XPrev · w` of the previous window across all `w + 1` local columns,
ensuring agreement at the overlap boundary `s = 0`. -/
noncomputable def warmStartFromPrevWindow {n w : ℕ}
    (XPrev : Matrix (Fin n) (Fin (w + 1)) ℝ) :
    Matrix (Fin n) (Fin (w + 1)) ℝ :=
  Matrix.of fun i _ ↦ XPrev i ⟨w, Nat.lt_succ_self w⟩

/-- Entrywise evaluation of `warmStartFromPrevWindow`. -/
@[simp, grind =]
theorem warmStartFromPrevWindow_apply {n w : ℕ}
    (XPrev : Matrix (Fin n) (Fin (w + 1)) ℝ) (i : Fin n) (s : Fin (w + 1)) :
    warmStartFromPrevWindow XPrev i s = XPrev i ⟨w, Nat.lt_succ_self w⟩ :=
  rfl

/-- Sequential windowed variable projection solver: computes `W_0` on the first window from
`XInit`, and for each subsequent window `j + 1`, warm-starts `solveWindow` from
`warmStartFromPrevWindow (W_j)`. -/
noncomputable def windowedVPALSeq {p n J w : ℕ}
    (solveWindow : Matrix (Fin p) (Fin (w + 1)) ℝ →
      Matrix (Fin n) (Fin (w + 1)) ℝ → Matrix (Fin n) (Fin (w + 1)) ℝ)
    (B : Matrix (Fin p) (Fin (J * w + 1)) ℝ)
    (XInit : Matrix (Fin n) (Fin (w + 1)) ℝ) (j : Fin J) :
    Matrix (Fin n) (Fin (w + 1)) ℝ :=
  Nat.rec
    (motive := fun k ↦ k < J → Matrix (Fin n) (Fin (w + 1)) ℝ)
    (fun hk ↦ solveWindow (sliceTimeWindow B ⟨0, hk⟩) XInit)
    (fun k ih hk ↦ solveWindow (sliceTimeWindow B ⟨k + 1, hk⟩)
      (warmStartFromPrevWindow (ih (Nat.lt_of_succ_lt hk))))
    j.1 j.isLt

/-- Base case of `windowedVPALSeq` at the first window `j = 0`. -/
@[simp]
theorem windowedVPALSeq_zero {p n J w : ℕ}
    (solveWindow : Matrix (Fin p) (Fin (w + 1)) ℝ →
      Matrix (Fin n) (Fin (w + 1)) ℝ → Matrix (Fin n) (Fin (w + 1)) ℝ)
    (B : Matrix (Fin p) (Fin (J * w + 1)) ℝ)
    (XInit : Matrix (Fin n) (Fin (w + 1)) ℝ) (hJ : 0 < J) :
    windowedVPALSeq solveWindow B XInit ⟨0, hJ⟩ =
      solveWindow (sliceTimeWindow B ⟨0, hJ⟩) XInit :=
  rfl

/-- Inductive step of `windowedVPALSeq` advancing from window `j` to window `j + 1` via
`warmStartFromPrevWindow`. -/
@[simp]
theorem windowedVPALSeq_succ {p n J w : ℕ}
    (solveWindow : Matrix (Fin p) (Fin (w + 1)) ℝ →
      Matrix (Fin n) (Fin (w + 1)) ℝ → Matrix (Fin n) (Fin (w + 1)) ℝ)
    (B : Matrix (Fin p) (Fin (J * w + 1)) ℝ)
    (XInit : Matrix (Fin n) (Fin (w + 1)) ℝ) (j : ℕ) (hj1 : j + 1 < J) :
    windowedVPALSeq solveWindow B XInit ⟨j + 1, hj1⟩ =
      solveWindow (sliceTimeWindow B ⟨j + 1, hj1⟩)
        (warmStartFromPrevWindow
          (windowedVPALSeq solveWindow B XInit ⟨j, Nat.lt_of_succ_lt hj1⟩)) :=
  rfl

/-- Stitch a family of per-window reconstructions `W : Fin J → Matrix (Fin n) (Fin (w + 1)) ℝ`
into a global `n × (J * w + 1)` trajectory by assigning `t = 0` to `W 0 · 0` and each
subsequent time `t ≥ 1` to the newly reconstructed column `(t - 1) % w + 1` of window
`(t - 1) / w`. -/
noncomputable def assembleWindowedMatrix {n J w : ℕ}
    (W : Fin J → Matrix (Fin n) (Fin (w + 1)) ℝ)
    (hw : 0 < w) (hJ : 0 < J) :
    Matrix (Fin n) (Fin (J * w + 1)) ℝ :=
  Matrix.of fun i t ↦
    if ht : t.1 = 0 then
      W ⟨0, hJ⟩ i 0
    else
      let m := t.1 - 1
      have hm : m < J * w := by omega
      let jIdx : Fin J := ⟨m / w, Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hm)⟩
      let sIdx : Fin (w + 1) := ⟨m % w + 1, Nat.succ_lt_succ (Nat.mod_lt m hw)⟩
      W jIdx i sIdx

/-- At the initial boundary `t = 0`, `assembleWindowedMatrix` agrees with column `0` of the first
window `W 0`. -/
@[simp]
theorem assembleWindowedMatrix_zero {n J w : ℕ}
    (W : Fin J → Matrix (Fin n) (Fin (w + 1)) ℝ)
    (hw : 0 < w) (hJ : 0 < J) (i : Fin n) :
    assembleWindowedMatrix W hw hJ i 0 = W ⟨0, hJ⟩ i 0 := by
  simp [assembleWindowedMatrix]

/-- On every window `j : Fin J` and every positive local offset `0 < s` (covering every window
interior `0 < s < w` as well as every right window boundary `s = w`, including the global terminal
time `J * w`), `assembleWindowedMatrix` reproduces `W j` at `windowTimeFin J w j s`. -/
theorem assembleWindowedMatrix_eq_window {n J w : ℕ}
    (W : Fin J → Matrix (Fin n) (Fin (w + 1)) ℝ)
    (hw : 0 < w) (hJ : 0 < J) (j : Fin J) (s : Fin (w + 1))
    (hs : 0 < s.1) (i : Fin n) :
    assembleWindowedMatrix W hw hJ i (windowTimeFin J w j s) = W j i s := by
  rw [assembleWindowedMatrix, Matrix.of_apply]
  split_ifs with ht
  · simp only [windowTimeFin_val, windowTimeIndex] at ht
    omega
  · dsimp only
    have hsLt : s.1 - 1 < w := by omega
    have hmEq : (windowTimeFin J w j s).1 - 1 = (s.1 - 1) + j.1 * w := by
      simp only [windowTimeFin_val, windowTimeIndex]
      omega
    have hjEq : (⟨((windowTimeFin J w j s).1 - 1) / w, by
        have hm : (windowTimeFin J w j s).1 - 1 < J * w := by omega
        exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hm)⟩ : Fin J) = j := by
      ext
      dsimp only
      rw [hmEq, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hsLt, Nat.zero_add]
    have hsEq : (⟨((windowTimeFin J w j s).1 - 1) % w + 1,
        Nat.succ_lt_succ (Nat.mod_lt _ hw)⟩ : Fin (w + 1)) = s := by
      ext
      dsimp only
      rw [hmEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsLt]
      omega
    rw [hjEq, hsEq]

/-- On the initial window `j = 0`, `assembleWindowedMatrix` agrees with `W 0` at every local
offset `s : Fin (w + 1)`, including the initial boundary `s = 0`. -/
theorem assembleWindowedMatrix_eq_window_of_zero {n J w : ℕ}
    (W : Fin J → Matrix (Fin n) (Fin (w + 1)) ℝ)
    (hw : 0 < w) (hJ : 0 < J) (s : Fin (w + 1)) (i : Fin n) :
    assembleWindowedMatrix W hw hJ i (windowTimeFin J w ⟨0, hJ⟩ s) =
      W ⟨0, hJ⟩ i s := by
  rcases Nat.eq_zero_or_pos s.1 with hs0 | hsPos
  · have hsZero : s = 0 := Fin.ext hs0
    subst hsZero
    have hFinZero : windowTimeFin J w ⟨0, hJ⟩ 0 = 0 := by
      ext
      simp [windowTimeIndex]
    rw [hFinZero, assembleWindowedMatrix_zero]
  · exact assembleWindowedMatrix_eq_window W hw hJ ⟨0, hJ⟩ s hsPos i

/-- When adjacent windows agree on their shared overlap boundary (`W (j + 1) · 0 = W j · w`),
`assembleWindowedMatrix` agrees with `W j` at every window `j : Fin J` and every local offset
`s : Fin (w + 1)` across both interiors and boundaries. -/
theorem assembleWindowedMatrix_eq_window_of_overlap {n J w : ℕ}
    (W : Fin J → Matrix (Fin n) (Fin (w + 1)) ℝ)
    (hw : 0 < w) (hJ : 0 < J)
    (hOverlap : ∀ (j : ℕ) (hj : j < J) (hj1 : j + 1 < J) (i : Fin n),
      W ⟨j + 1, hj1⟩ i 0 = W ⟨j, hj⟩ i ⟨w, Nat.lt_succ_self w⟩)
    (j : Fin J) (s : Fin (w + 1)) (i : Fin n) :
    assembleWindowedMatrix W hw hJ i (windowTimeFin J w j s) = W j i s := by
  rcases Nat.eq_zero_or_pos s.1 with hs0 | hsPos
  · have hsZero : s = 0 := Fin.ext hs0
    subst hsZero
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjPos
    · have hjZero : j = ⟨0, hJ⟩ := Fin.ext hj0
      subst hjZero
      exact assembleWindowedMatrix_eq_window_of_zero W hw hJ 0 i
    · have hjPrev : j.1 - 1 < J := by omega
      have hjSucc : (j.1 - 1) + 1 < J := by omega
      have hjEq : (⟨(j.1 - 1) + 1, hjSucc⟩ : Fin J) = j :=
        Fin.ext (Nat.sub_add_cancel hjPos)
      rw [← hjEq, windowTimeFin_overlap J w (j.1 - 1) hjPrev hjSucc,
        assembleWindowedMatrix_eq_window W hw hJ ⟨j.1 - 1, hjPrev⟩
          ⟨w, Nat.lt_succ_self w⟩ hw i,
        ← hOverlap (j.1 - 1) hjPrev hjSucc i]
  · exact assembleWindowedMatrix_eq_window W hw hJ j s hsPos i

end WindowedSolver

/-! ### Evaluation Metrics -/

section Metrics

/-- Relative Frobenius reconstruction error `‖X - XTrue‖_F / ‖XTrue‖_F`. -/
noncomputable def relativeError {n T : ℕ}
    (X XTrue : Matrix (Fin n) (Fin T) ℝ) : ℝ :=
  ‖X - XTrue‖ / ‖XTrue‖

/-- Definitional unfolding of `relativeError`. -/
theorem relativeError_def {n T : ℕ}
    (X XTrue : Matrix (Fin n) (Fin T) ℝ) :
    relativeError X XTrue = ‖X - XTrue‖ / ‖XTrue‖ :=
  rfl

/-- Relative Frobenius error is always nonnegative. -/
theorem relativeError_nonneg {n T : ℕ}
    (X XTrue : Matrix (Fin n) (Fin T) ℝ) :
    0 ≤ relativeError X XTrue :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For a nonzero ground-truth matrix `XTrue`, the relative error vanishes if and only if
`X = XTrue`. -/
theorem relativeError_eq_zero_iff {n T : ℕ}
    {X XTrue : Matrix (Fin n) (Fin T) ℝ} (hTrue : XTrue ≠ 0) :
    relativeError X XTrue = 0 ↔ X = XTrue := by
  rw [relativeError, div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.mpr hTrue),
    norm_eq_zero, sub_eq_zero]

/-- Relative error of a matrix against itself is zero. -/
@[simp]
theorem relativeError_self {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ) :
    relativeError X X = 0 := by
  simp [relativeError]

/-- Relative Frobenius error is invariant under simultaneous nonzero scalar scaling of the
reconstruction and ground truth. -/
theorem relativeError_smul {n T : ℕ} {c : ℝ} (hc : c ≠ 0)
    (X XTrue : Matrix (Fin n) (Fin T) ℝ) :
    relativeError (c • X) (c • XTrue) = relativeError X XTrue := by
  rw [relativeError, relativeError, ← smul_sub, norm_smul, norm_smul,
    mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)]

/-- Maximum entry of a nonempty `n × T` real matrix, computed over `Finset.univ` via
`Finset.sup'`. -/
noncomputable def matrixMaxEntry {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    (X : Matrix (Fin n) (Fin T) ℝ) : ℝ :=
  Finset.univ.sup' ⟨(⟨0, hn⟩, ⟨0, hT⟩), Finset.mem_univ _⟩
    (fun idx : Fin n × Fin T ↦ X idx.1 idx.2)

/-- Definitional unfolding of `matrixMaxEntry`. -/
theorem matrixMaxEntry_def {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    (X : Matrix (Fin n) (Fin T) ℝ) :
    matrixMaxEntry hn hT X =
      Finset.univ.sup' ⟨(⟨0, hn⟩, ⟨0, hT⟩), Finset.mem_univ _⟩
        (fun idx : Fin n × Fin T ↦ X idx.1 idx.2) :=
  rfl

/-- Every entry of `X` is bounded above by `matrixMaxEntry hn hT X`. -/
theorem le_matrixMaxEntry {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    (X : Matrix (Fin n) (Fin T) ℝ) (i : Fin n) (t : Fin T) :
    X i t ≤ matrixMaxEntry hn hT X :=
  Finset.le_sup' (fun idx : Fin n × Fin T ↦ X idx.1 idx.2) (Finset.mem_univ (i, t))

/-- Upper bound criterion for `matrixMaxEntry`. -/
theorem matrixMaxEntry_le {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    (X : Matrix (Fin n) (Fin T) ℝ) {M : ℝ} (hM : ∀ i t, X i t ≤ M) :
    matrixMaxEntry hn hT X ≤ M :=
  Finset.sup'_le _ _ fun idx _ ↦ hM idx.1 idx.2

/-- Peak signal-to-noise ratio `10 * log₁₀ (max(X)^2 / ‖X - XTrue‖_F^2)` in decibels. -/
noncomputable def peakSignalToNoiseRatio {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    (X XTrue : Matrix (Fin n) (Fin T) ℝ) : ℝ :=
  10 * Real.logb 10 ((matrixMaxEntry hn hT X) ^ 2 / ‖X - XTrue‖ ^ 2)

/-- Definitional unfolding of `peakSignalToNoiseRatio`. -/
theorem peakSignalToNoiseRatio_def {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    (X XTrue : Matrix (Fin n) (Fin T) ℝ) :
    peakSignalToNoiseRatio hn hT X XTrue =
      10 * Real.logb 10 ((matrixMaxEntry hn hT X) ^ 2 / ‖X - XTrue‖ ^ 2) :=
  rfl

/-- Whenever `X ≠ XTrue` has a positive peak entry exceeding the Frobenius reconstruction error
`‖X - XTrue‖_F`, the ratio `max(X)^2 / ‖X - XTrue‖_F^2` exceeds `1` and the peak signal-to-noise
ratio is strictly positive. -/
theorem peakSignalToNoiseRatio_pos {n T : ℕ} (hn : 0 < n) (hT : 0 < T)
    {X XTrue : Matrix (Fin n) (Fin T) ℝ} (hNe : X ≠ XTrue)
    (hMax : 0 < matrixMaxEntry hn hT X)
    (hLt : ‖X - XTrue‖ < matrixMaxEntry hn hT X) :
    0 < peakSignalToNoiseRatio hn hT X XTrue := by
  have hErrPos : 0 < ‖X - XTrue‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hNe)
  have hErrSqPos : 0 < ‖X - XTrue‖ ^ 2 := sq_pos_of_pos hErrPos
  have hNegLt : -matrixMaxEntry hn hT X < ‖X - XTrue‖ :=
    lt_trans (neg_neg_of_pos hMax) hErrPos
  have hSqLt : ‖X - XTrue‖ ^ 2 < (matrixMaxEntry hn hT X) ^ 2 :=
    sq_lt_sq' hNegLt hLt
  have hRatioGtOne : 1 < (matrixMaxEntry hn hT X) ^ 2 / ‖X - XTrue‖ ^ 2 :=
    (one_lt_div hErrSqPos).mpr hSqLt
  have hLogPos : 0 < Real.logb 10 ((matrixMaxEntry hn hT X) ^ 2 / ‖X - XTrue‖ ^ 2) :=
    Real.logb_pos (by norm_num) hRatioGtOne
  exact mul_pos (by norm_num) hLogPos

/-- Graph total-variation sparsity measure of `X ∈ ℝ^{n × T}` with respect to the edge difference
matrix `D₂ ∈ ℝ^{m × n}`, defined as the count of nonzero entries in `D₂ * X` divided by `n * T`.
-/
noncomputable def graphTVSparsity {m n T : ℕ}
    (D₂ : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin T) ℝ) : ℝ :=
  (((Finset.univ : Finset (Fin m × Fin T)).filter
    (fun idx ↦ (D₂ * X) idx.1 idx.2 ≠ 0)).card : ℝ) / ((n * T : ℕ) : ℝ)

/-- Definitional unfolding of `graphTVSparsity`. -/
theorem graphTVSparsity_def {m n T : ℕ}
    (D₂ : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin T) ℝ) :
    graphTVSparsity D₂ X =
      (((Finset.univ : Finset (Fin m × Fin T)).filter
        (fun idx ↦ (D₂ * X) idx.1 idx.2 ≠ 0)).card : ℝ) / ((n * T : ℕ) : ℝ) :=
  rfl

/-- Graph total-variation sparsity is always nonnegative. -/
theorem graphTVSparsity_nonneg {m n T : ℕ}
    (D₂ : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin T) ℝ) :
    0 ≤ graphTVSparsity D₂ X :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Graph total-variation sparsity is bounded above by `(m * T) / (n * T)`. -/
theorem graphTVSparsity_le {m n T : ℕ}
    (D₂ : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin T) ℝ) :
    graphTVSparsity D₂ X ≤ ((m * T : ℕ) : ℝ) / ((n * T : ℕ) : ℝ) := by
  rw [graphTVSparsity]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin m × Fin T)) _).trans_eq
    (by simp)

/-- For `0 < T`, graph total-variation sparsity is bounded above by the edge-to-vertex ratio
`m / n`. -/
theorem graphTVSparsity_le_div {m n T : ℕ} (hT : 0 < T)
    (D₂ : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin T) ℝ) :
    graphTVSparsity D₂ X ≤ (m : ℝ) / (n : ℝ) := by
  refine (graphTVSparsity_le D₂ X).trans_eq ?_
  push_cast
  exact mul_div_mul_right (m : ℝ) (n : ℝ) (Nat.cast_ne_zero.mpr hT.ne')

/-- When `D₂ * X = 0` (for instance, when `X` is spatially constant across every edge), the
graph total-variation sparsity vanishes. -/
theorem graphTVSparsity_eq_zero_of_mul_eq_zero {m n T : ℕ}
    {D₂ : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin T) ℝ}
    (hZero : D₂ * X = 0) :
    graphTVSparsity D₂ X = 0 := by
  simp [graphTVSparsity, hZero]

end Metrics

/-! ### Concrete `Fin 2 × Fin 3` Benchmark Witnesses -/

section BenchmarkWitness

/-- Ground-truth `2 × 3` cortical activation matrix for a 2-vertex mesh over `T = 3` time steps. -/
noncomputable def benchmarkXTrue : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i t ↦ if t.1 = 0 then 2 else if i.1 = 0 ∧ t.1 = 1 then 1 else 0

/-- Reconstructed `2 × 3` cortical activation matrix with a small residual at the third time step.
-/
noncomputable def benchmarkX : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i t ↦
    if t.1 = 0 then 2 else if i.1 = 0 ∧ t.1 = 1 then 1 else if i.1 = 0 ∧ t.1 = 2 then 1 / 5 else 0

/-- Unweighted graph total-variation incidence matrix for a single edge between 2 vertices. -/
noncomputable def benchmarkD2 : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j.1 = 0 then 1 else -1

/-- Exact Frobenius norm `‖benchmarkXTrue‖_F = 3`. -/
theorem benchmark_frobenius_norm_true : ‖benchmarkXTrue‖ = 3 := by
  rw [Matrix.frobenius_norm_def, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [benchmarkXTrue, Matrix.of_apply, Real.norm_eq_abs]
  norm_num

/-- Exact Frobenius reconstruction error `‖benchmarkX - benchmarkXTrue‖_F = 1 / 5`. -/
theorem benchmark_frobenius_norm_err : ‖benchmarkX - benchmarkXTrue‖ = 1 / 5 := by
  rw [Matrix.frobenius_norm_def, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [benchmarkX, benchmarkXTrue, Matrix.sub_apply, Matrix.of_apply, Real.norm_eq_abs]
  norm_num

/-- Exact relative Frobenius error `RE = 1 / 15` on the `2 × 3` benchmark. -/
theorem benchmark_relativeError :
    relativeError benchmarkX benchmarkXTrue = 1 / 15 := by
  rw [relativeError, benchmark_frobenius_norm_err, benchmark_frobenius_norm_true]
  norm_num

/-- Exact peak entry `max(benchmarkX) = 2` on the `2 × 3` benchmark. -/
theorem benchmark_matrixMaxEntry :
    matrixMaxEntry (by decide) (by decide) benchmarkX = 2 := by
  refine le_antisymm ?_ ?_
  · refine matrixMaxEntry_le (by decide) (by decide) benchmarkX fun i t ↦ ?_
    fin_cases i <;> fin_cases t <;> simp [benchmarkX]
    norm_num
  · have h := le_matrixMaxEntry (by decide) (by decide) benchmarkX 0 0
    simpa [benchmarkX] using h

/-- Exact peak signal-to-noise ratio `PSNR = 20` dB on the `2 × 3` benchmark. -/
theorem benchmark_peakSignalToNoiseRatio :
    peakSignalToNoiseRatio (by decide) (by decide) benchmarkX benchmarkXTrue = 20 := by
  rw [peakSignalToNoiseRatio, benchmark_matrixMaxEntry, benchmark_frobenius_norm_err]
  have hRatio : (2 : ℝ) ^ 2 / (1 / 5 : ℝ) ^ 2 = (10 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [hRatio, Real.logb_rpow (by norm_num) (by norm_num)]
  norm_num

/-- Exact graph total-variation sparsity `Sparsity = 1 / 3` on the `2 × 3` benchmark. -/
theorem benchmark_graphTVSparsity :
    graphTVSparsity benchmarkD2 benchmarkX = 1 / 3 := by
  rw [graphTVSparsity]
  have hCard : ((Finset.univ : Finset (Fin 1 × Fin 3)).filter
      (fun idx ↦ (benchmarkD2 * benchmarkX) idx.1 idx.2 ≠ 0)).card = 2 := by
    have hEq : (Finset.univ : Finset (Fin 1 × Fin 3)).filter
        (fun idx ↦ (benchmarkD2 * benchmarkX) idx.1 idx.2 ≠ 0) =
        {(0, 1), (0, 2)} := by
      ext ⟨i, t⟩
      (fin_cases i; fin_cases t) <;>
        simp [benchmarkD2, benchmarkX, Matrix.mul_apply]
    rw [hEq]
    decide
  rw [hCard]
  norm_num

/-- Simple averaging per-window update operator on `2 × 2` windows for the `J = 2`, `w = 1`
benchmark trajectory. -/
noncomputable def benchmarkWindowSolve
    (BWin X0 : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (BWin + X0)

/-- Exact assembled `2 × 3` matrix produced by `windowedVPALSeq` with `J = 2`, `w = 1`, and
`benchmarkWindowSolve` starting from zero initialization. -/
theorem benchmark_windowedVPALSeq_assemble :
    assembleWindowedMatrix
      (windowedVPALSeq benchmarkWindowSolve benchmarkX 0)
      Nat.zero_lt_one (by decide : 0 < 2) =
      Matrix.of fun i t ↦
        if t.1 = 0 then 1 else if i.1 = 0 ∧ t.1 = 1 then 1 / 2 else
          if i.1 = 0 ∧ t.1 = 2 then 7 / 20 else 0 := by
  ext i t
  fin_cases i <;> fin_cases t <;>
    simp [assembleWindowedMatrix, windowedVPALSeq, benchmarkWindowSolve,
      sliceTimeWindow, warmStartFromPrevWindow, windowTimeFin, windowTimeIndex,
      benchmarkX]
  norm_num

end BenchmarkWitness

end Papers.arxiv_2502_20304
