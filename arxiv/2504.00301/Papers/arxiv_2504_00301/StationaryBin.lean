module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00301.BinDynamics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Shift Equivariance, First-$a_N$-Liquid Equivalence, Stationary Evolutions, and the $N=2$ Example

This module formalizes rightward bin shifts, the equivalence of admissible configurations agreeing
on their first $a_N$ units of liquid, stationary configurations and stationary evolutions, and the
explicit two-rule stationary trajectory of Figure 1 (`arXiv:2504.00301`), under standard Lean
axioms:

1. **Rightward shift and equivariance**: one-bin shift `shiftBinRight` commuting with `binDyn0`,
   `binStateAtJump`, and `binDyn` (`binDyn_shiftBinRight`).
2. **First-$a_N$-liquid equivalence and stationary evolutions**: truncated bin liquid
   `firstLiquidInBin`, position equivalence `FirstLiquidEq` with truncated-tail characterization
   `firstLiquidEq_iff_min_tailSum_eq` and flow invariance `FirstLiquidEq.binDyn`, stationary
   configurations `IsStationaryBinConfig` with shift-period uniqueness
   `IsStationaryBinConfig.period_unique`, and stationary evolutions `IsStationaryBinEvolution` with
   `isStationaryBinEvolution_iff_zero`.
3. **Explicit two-rule stationary example ($N = 2$)**: `exampleParam` ($a_1 = 3/2, p_1 = 1/2,
   a_2 = 5/2, p_2 = 3/2$), `exampleBinConfig0`, `exampleBinConfig1`, `exampleBinConfig2`, exact
   jump times `nextJumpTimeBin1_example0` ($1/4$), `nextJumpTimeBin1_example1` ($1/2$), and
   `nextJumpTimeBin1_example2` ($5/8$), together with stationarity
   `firstLiquidEq_binDyn_exampleBinConfig0` and `isStationaryBinConfig_exampleBinConfig0` at shift
   period $T = 9/8$.

## Main declarations

- `Papers.arxiv_2504_00301.shiftBinRight`, `Papers.arxiv_2504_00301.binDyn_shiftBinRight`
- `Papers.arxiv_2504_00301.firstLiquidInBin`, `Papers.arxiv_2504_00301.FirstLiquidEq`,
  `Papers.arxiv_2504_00301.firstLiquidEq_iff_min_tailSum_eq`,
  `Papers.arxiv_2504_00301.FirstLiquidEq.binDyn`
- `Papers.arxiv_2504_00301.IsStationaryBinConfig`,
  `Papers.arxiv_2504_00301.IsStationaryBinConfig.period_unique`,
  `Papers.arxiv_2504_00301.IsStationaryBinEvolution`,
  `Papers.arxiv_2504_00301.isStationaryBinEvolution_iff_zero`
- `Papers.arxiv_2504_00301.exampleParam`, `Papers.arxiv_2504_00301.exampleBinConfig0`,
  `Papers.arxiv_2504_00301.firstLiquidEq_binDyn_exampleBinConfig0`,
  `Papers.arxiv_2504_00301.isStationaryBinConfig_exampleBinConfig0`

## Source correspondence

- `main.tex`:
  - `\label{fig:LMBdyn}` (line 171) and Example at lines 361–363: `exampleParam`,
    `exampleBinConfig0`, `exampleBinConfig1`, `exampleBinConfig2`, `nextJumpTimeBin1_example0`,
    `nextJumpTimeBin1_example1`, `binDyn_example1_half`, `nextJumpTimeBin1_example2`,
    `firstLiquidEq_binDyn_exampleBinConfig0`, `isStationaryBinConfig_exampleBinConfig0`,
    `eq_nine_eighths_of_firstLiquidEq_exampleBinConfig0`.
  - `\label{subsec:LBMproperties}` (line 186): `shiftBinRight`, `firstLiquidInBin`,
    `FirstLiquidEq`, `IsStationaryBinConfig`, `IsStationaryBinEvolution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00301

open Function Set

/-! ### Rightward shift, first-$a_N$-liquid equivalence, and stationary evolutions -/

section ShiftFirstLiquidStationary

private lemma isAdmissibleBinConfig_shiftRight_aux (x : BinConfig) :
    IsAdmissibleBinConfig (fun k : ℤ ↦ x.val (k - 1)) := by
  rw [isAdmissibleBinConfig_iff]
  refine ⟨fun k ↦ x.nonneg (k - 1), fun hs ↦ x.not_summable ?_, x.front + 1, fun k ↦ ?_⟩
  · exact (Equiv.subRight (1 : ℤ)).summable_iff.mp hs
  · rw [x.pos_iff_le_front]; omega

/-- One-bin rightward shift of an admissible bin configuration, moving the content of bin $k - 1$
into bin $k$. -/
def shiftBinRight (x : BinConfig) : BinConfig :=
  ⟨fun k ↦ x.val (k - 1), isAdmissibleBinConfig_shiftRight_aux x⟩

/-- Definitional formula for `(shiftBinRight x).val`. -/
theorem shiftBinRight_val (x : BinConfig) : (shiftBinRight x).val = fun k ↦ x.val (k - 1) := by rfl

@[simp, grind =]
theorem shiftBinRight_val_apply (x : BinConfig) (k : ℤ) :
    (shiftBinRight x).val k = x.val (k - 1) := by rfl

@[simp, grind =]
theorem shiftBinRight_front (x : BinConfig) : (shiftBinRight x).front = x.front + 1 :=
  BinConfig.front_eq_of_forall fun k ↦ by rw [shiftBinRight_val_apply, x.pos_iff_le_front]; omega

@[simp, grind =]
theorem tailSum_shiftBinRight (x : BinConfig) (m : ℤ) :
    tailSum (shiftBinRight x).val m = tailSum x.val (m - 1) := by
  rw [(shiftBinRight x).tailSum_eq_sum_Icc m, shiftBinRight_front, x.tailSum_eq_sum_Icc (m - 1)]
  exact Finset.sum_bij (fun k _ ↦ k - 1)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j + 1, by rw [Finset.mem_Icc] at hj ⊢; omega, by omega⟩)
    (fun _ _ ↦ rfl)

@[simp, grind =]
theorem binCursor_shiftBinRight {N : ℕ} (w : ParamSpace N) (x : BinConfig) (i : Fin N) :
    binCursor w (shiftBinRight x) i = binCursor w x i + 1 := by
  rw [binCursor_eq_iff, tailSum_shiftBinRight, tailSum_shiftBinRight, add_sub_cancel_right,
    add_sub_cancel_right]
  exact binCursor_sandwich w x i

/-- Single-step dynamics $\Phi^{(0)}$ commutes with `shiftBinRight`. -/
theorem binDyn0_shiftBinRight {N : ℕ} (w : ParamSpace N) (t : ℝ) (ht : 0 ≤ t) (x : BinConfig) :
    binDyn0 w t ht (shiftBinRight x) = shiftBinRight (binDyn0 w t ht x) := by
  ext k
  simp only [binDyn0_val_apply, shiftBinRight_val_apply, binCursor_shiftBinRight, binUnit_apply]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; exact if_congr (by omega) rfl rfl

@[simp, grind =]
theorem cursorHitTimeBin_shiftBinRight {N : ℕ} (w : ParamSpace N) (x : BinConfig) (i : Fin N) :
    cursorHitTimeBin w (shiftBinRight x) i = cursorHitTimeBin w x i := by
  simp only [cursorHitTimeBin_def, binCursor_shiftBinRight, tailSum_shiftBinRight,
    add_sub_cancel_right, add_le_add_iff_right]

@[simp, grind =]
theorem nextJumpTimeBin1_shiftBinRight {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig) :
    nextJumpTimeBin1 w hN (shiftBinRight x) = nextJumpTimeBin1 w hN x := by
  rw [nextJumpTimeBin1_eq_min, nextJumpTimeBin1_eq_min]
  congr 1; ext i
  simpa only [cursorHitTimeBin_def] using cursorHitTimeBin_shiftBinRight w x i

/-- Jump-reset states commute with `shiftBinRight`. -/
theorem binStateAtJump_shiftBinRight {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l : ℕ)
    (x : BinConfig) :
    binStateAtJump w hN l (shiftBinRight x) = shiftBinRight (binStateAtJump w hN l x) := by
  induction l with
  | zero => simp only [binStateAtJump_zero]
  | succ l ih =>
    simp only [binStateAtJump_succ, ih, nextJumpTimeBin1_shiftBinRight, binDyn0_shiftBinRight]

@[simp, grind =]
theorem jumpTimeBin_shiftBinRight {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l : ℕ)
    (x : BinConfig) : jumpTimeBin w hN l (shiftBinRight x) = jumpTimeBin w hN l x := by
  induction l with
  | zero => simp only [jumpTimeBin_zero]
  | succ l ih =>
    rw [jumpTimeBin_succ, jumpTimeBin_succ, ih, binStateAtJump_shiftBinRight,
      nextJumpTimeBin1_shiftBinRight]

/-- Full liquid bin dynamics $\Phi$ commutes with `shiftBinRight`. -/
theorem binDyn_shiftBinRight {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t)
    (x : BinConfig) : binDyn w hN t ht (shiftBinRight x) = shiftBinRight (binDyn w hN t ht x) := by
  obtain ⟨l, hlo, hhi⟩ := exists_mem_Ico_jumpTimeBin w hN ht x
  have hlo' : jumpTimeBin w hN l (shiftBinRight x) ≤ t := by rwa [jumpTimeBin_shiftBinRight]
  have hhi' : t ≤ jumpTimeBin w hN (l + 1) (shiftBinRight x) := by
    rw [jumpTimeBin_shiftBinRight]; exact hhi.le
  rw [binDyn_eq_binDyn0_of_mem_Icc w hN ht hlo' hhi',
    binDyn_eq_binDyn0_of_mem_Icc w hN ht hlo hhi.le,
    binStateAtJump_shiftBinRight, ← binDyn0_shiftBinRight]
  congr 1; simp [jumpTimeBin_shiftBinRight]

/-- Amount of liquid in bin $k$ belonging to the first $a_N$ units of liquid of $x$, counted from
right to left and from bottom to top within each bin. -/
noncomputable def firstLiquidInBin {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig)
    (k : ℤ) : ℝ :=
  max 0 (min (x.val k) (w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ - tailSum x.val (k + 1)))

/-- Definitional formula for `firstLiquidInBin`. -/
theorem firstLiquidInBin_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig) (k : ℤ) :
    firstLiquidInBin w hN x k =
      max 0 (min (x.val k)
        (w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ - tailSum x.val (k + 1))) := by rfl

/-- Difference-of-truncated-tails identity
$\mathrm{firstLiquidInBin}\,w\,hN\,x\,k = \min((\Sigma x)_k, a_N) - \min((\Sigma x)_{k+1}, a_N)$. -/
theorem firstLiquidInBin_eq_min_sub_min {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig)
    (k : ℤ) :
    firstLiquidInBin w hN x k =
      min (tailSum x.val k) (w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) -
        min (tailSum x.val (k + 1)) (w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) := by
  let aN := w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
  rw [firstLiquidInBin_def, x.tailSum_eq_add_succ k]
  change max 0 (min (x.val k) (aN - tailSum x.val (k + 1))) =
    min (x.val k + tailSum x.val (k + 1)) aN - min (tailSum x.val (k + 1)) aN
  have hxk := x.nonneg k
  by_cases h1 : aN ≤ tailSum x.val (k + 1)
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_right (by linarith),
      min_eq_right h1, sub_self]
  · rw [min_eq_left (le_of_not_ge h1)]
    by_cases h2 : x.val k ≤ aN - tailSum x.val (k + 1)
    · rw [min_eq_left h2, max_eq_right hxk, min_eq_left (by linarith)]; ring
    · rw [min_eq_right (le_of_not_ge h2), max_eq_right (by linarith), min_eq_right (by linarith)]

/-- Nonnegativity of `firstLiquidInBin`. -/
theorem firstLiquidInBin_nonneg {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig) (k : ℤ) :
    0 ≤ firstLiquidInBin w hN x k := le_max_left 0 _

/-- Upper bound `firstLiquidInBin w hN x k ≤ x.val k`. -/
theorem firstLiquidInBin_le_val {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig) (k : ℤ) :
    firstLiquidInBin w hN x k ≤ x.val k := max_le (x.nonneg k) (min_le_left _ _)

private lemma sum_Icc_sub_succ (g : ℤ → ℝ) (m : ℤ) :
    ∀ n : ℕ, ∑ k ∈ Finset.Icc m (m + n), (g k - g (k + 1)) = g m - g (m + n + 1)
  | 0 => by simp
  | n + 1 => by
    have hset : Finset.Icc m (m + ↑(n + 1)) = insert (m + ↑(n + 1)) (Finset.Icc m (m + ↑n)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + ↑(n + 1) ∉ Finset.Icc m (m + ↑n) := by simp only [Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert hnot, sum_Icc_sub_succ g m n,
      show (m + ↑(n + 1) : ℤ) = m + ↑n + 1 by push_cast; ring]
    ring

/-- Telescoping tail sum of `firstLiquidInBin` starting at bin $m$. -/
theorem tailSum_firstLiquidInBin {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig) (m : ℤ) :
    tailSum (firstLiquidInBin w hN x) m =
      min (tailSum x.val m) (w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) := by
  let iN : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
  let f := max x.front m
  have hf_ge : x.front ≤ f := le_max_left x.front m
  have hf : ∀ k : ℤ, f < k → firstLiquidInBin w hN x k = 0 := fun k hk ↦
    le_antisymm ((firstLiquidInBin_le_val w hN x k).trans_eq (x.eq_zero_of_front_lt (by omega)))
      (firstLiquidInBin_nonneg w hN x k)
  obtain ⟨d, hmf⟩ := Int.le.dest (show m ≤ f from le_max_right x.front m)
  rw [tailSum_eq_sum_Icc hf m, ← hmf, Finset.sum_congr rfl fun k _ ↦
    firstLiquidInBin_eq_min_sub_min w hN x k,
    sum_Icc_sub_succ (fun k ↦ min (tailSum x.val k) (w.loc iN)) m d,
    x.tailSum_eq_zero_of_front_lt (m := m + ↑d + 1) (by omega), min_eq_left (w.loc_pos iN).le,
    sub_zero]

@[simp, grind =]
theorem firstLiquidInBin_shiftBinRight {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig)
    (k : ℤ) : firstLiquidInBin w hN (shiftBinRight x) k = firstLiquidInBin w hN x (k - 1) := by
  rw [firstLiquidInBin_def, firstLiquidInBin_def, shiftBinRight_val_apply, tailSum_shiftBinRight,
    add_sub_cancel_right, sub_add_cancel]

/-- Equivalence of two bin configurations on their first $a_N$ units of liquid (counted from right
to left and from bottom to top within each bin). -/
def FirstLiquidEq {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x₁ x₂ : BinConfig) : Prop :=
  ∀ k : ℤ, firstLiquidInBin w hN x₁ k = firstLiquidInBin w hN x₂ k

/-- Definitional formula for `FirstLiquidEq`. -/
theorem firstLiquidEq_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x₁ x₂ : BinConfig) :
    FirstLiquidEq w hN x₁ x₂ =
      (∀ k : ℤ, firstLiquidInBin w hN x₁ k = firstLiquidInBin w hN x₂ k) := by rfl

/-- Characterization of `FirstLiquidEq` by equality of $a_N$-truncated tail liquid sums at every
bin. -/
theorem firstLiquidEq_iff_min_tailSum_eq {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {x₁ x₂ : BinConfig} :
    FirstLiquidEq w hN x₁ x₂ ↔
      ∀ k : ℤ, min (tailSum x₁.val k) (w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) =
        min (tailSum x₂.val k) (w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) :=
  ⟨fun h k ↦ by
      rw [← tailSum_firstLiquidInBin w hN x₁ k, ← tailSum_firstLiquidInBin w hN x₂ k, funext h],
    fun h k ↦ by
      rw [firstLiquidInBin_eq_min_sub_min, firstLiquidInBin_eq_min_sub_min, h k, h (k + 1)]⟩

/-- Reflexivity of `FirstLiquidEq`. -/
@[refl]
theorem FirstLiquidEq.refl {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig) :
    FirstLiquidEq w hN x x := fun _ ↦ rfl

/-- Symmetry of `FirstLiquidEq`. -/
@[symm]
theorem FirstLiquidEq.symm {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {x₁ x₂ : BinConfig}
    (h : FirstLiquidEq w hN x₁ x₂) : FirstLiquidEq w hN x₂ x₁ := fun k ↦ (h k).symm

/-- Transitivity of `FirstLiquidEq`. -/
@[trans]
theorem FirstLiquidEq.trans {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {x₁ x₂ x₃ : BinConfig}
    (h₁₂ : FirstLiquidEq w hN x₁ x₂) (h₂₃ : FirstLiquidEq w hN x₂ x₃) :
    FirstLiquidEq w hN x₁ x₃ := fun k ↦ (h₁₂ k).trans (h₂₃ k)

/-- `FirstLiquidEq w hN` is an equivalence relation on `BinConfig`. -/
theorem equivalence_firstLiquidEq {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    Equivalence (FirstLiquidEq w hN) :=
  ⟨FirstLiquidEq.refl w hN, FirstLiquidEq.symm, FirstLiquidEq.trans⟩

@[simp, grind =]
theorem firstLiquidEq_shiftBinRight_iff {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {x₁ x₂ : BinConfig} :
    FirstLiquidEq w hN (shiftBinRight x₁) (shiftBinRight x₂) ↔ FirstLiquidEq w hN x₁ x₂ :=
  ⟨fun h k ↦ by simpa using h (k + 1), fun h k ↦ by simp [h (k - 1)]⟩

/-- Configurations agreeing on their first $a_N$ units of liquid have identical cursor positions. -/
theorem FirstLiquidEq.binCursor_eq {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {x₁ x₂ : BinConfig}
    (h : FirstLiquidEq w hN x₁ x₂) : binCursor w x₁ = binCursor w x₂ := by
  have hmin := (firstLiquidEq_iff_min_tailSum_eq w hN).mp h
  ext i
  have hi_le : w.loc i ≤ w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ :=
    w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt))
  rw [binCursor_def, binCursor_def]
  congr 1; ext m
  simp only [mem_ofPred_eq]
  have h1 : w.loc i ≤ tailSum x₁.val m ↔
      w.loc i ≤ min (tailSum x₁.val m) (w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) :=
    ⟨fun hle ↦ le_min hle hi_le, fun hle ↦ hle.trans (min_le_left _ _)⟩
  have h2 : w.loc i ≤ tailSum x₂.val m ↔
      w.loc i ≤ min (tailSum x₂.val m) (w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) :=
    ⟨fun hle ↦ le_min hle hi_le, fun hle ↦ hle.trans (min_le_left _ _)⟩
  rw [h1, h2, hmin m]

/-- Configurations agreeing on their first $a_N$ units of liquid have identical cursor hit times. -/
theorem FirstLiquidEq.cursorHitTimeBin_eq {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {x₁ x₂ : BinConfig} (h : FirstLiquidEq w hN x₁ x₂) (i : Fin N) :
    cursorHitTimeBin w x₁ i = cursorHitTimeBin w x₂ i := by
  have hc := h.binCursor_eq
  have hi_le : w.loc i ≤ w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ :=
    w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt))
  have hlt₁ : tailSum x₁.val (binCursor w x₁ i + 1) ≤
      w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ :=
    (tailSum_binCursor_succ_lt w x₁ i).le.trans hi_le
  have hlt₂ : tailSum x₂.val (binCursor w x₁ i + 1) ≤
      w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ :=
    hc ▸ (tailSum_binCursor_succ_lt w x₂ i).le.trans hi_le
  have htail : tailSum x₁.val (binCursor w x₁ i + 1) = tailSum x₂.val (binCursor w x₂ i + 1) := by
    have hmin := (firstLiquidEq_iff_min_tailSum_eq w hN).mp h (binCursor w x₁ i + 1)
    rw [min_eq_left hlt₁, min_eq_left hlt₂] at hmin
    exact hc ▸ hmin
  rw [cursorHitTimeBin_def, cursorHitTimeBin_def, htail, hc]

/-- Configurations agreeing on their first $a_N$ units of liquid have the same first jump time. -/
theorem FirstLiquidEq.nextJumpTimeBin1_eq {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {x₁ x₂ : BinConfig} (h : FirstLiquidEq w hN x₁ x₂) :
    nextJumpTimeBin1 w hN x₁ = nextJumpTimeBin1 w hN x₂ := by
  rw [nextJumpTimeBin1_eq_min, nextJumpTimeBin1_eq_min]
  congr 1; ext i
  simpa only [cursorHitTimeBin_def] using h.cursorHitTimeBin_eq i

private lemma min_add_of_nonneg (s r a : ℝ) (hr : 0 ≤ r) :
    min (s + r) a = min (min s a + r) a := by
  by_cases hs : s ≤ a
  · rw [min_eq_left hs]
  · rw [min_eq_right (le_of_not_ge hs), min_eq_right (by linarith), min_eq_right (by linarith)]

/-- Single-step dynamics $\Phi^{(0)}$ preserves `FirstLiquidEq`. -/
theorem FirstLiquidEq.binDyn0 {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {x₁ x₂ : BinConfig}
    (h : FirstLiquidEq w hN x₁ x₂) (t : ℝ) (ht : 0 ≤ t) :
    FirstLiquidEq w hN (binDyn0 w t ht x₁) (binDyn0 w t ht x₂) := by
  have hc := h.binCursor_eq
  have hmin := (firstLiquidEq_iff_min_tailSum_eq w hN).mp h
  refine (firstLiquidEq_iff_min_tailSum_eq w hN).mpr fun k ↦ ?_
  have hr : 0 ≤ t * ∑ i : Fin N with k ≤ binCursor w x₂ i + 1, w.rate i :=
    mul_nonneg ht (Finset.sum_nonneg fun i _ ↦ (w.rate_pos i).le)
  rw [tailSum_binDyn0, tailSum_binDyn0, hc, min_add_of_nonneg (tailSum x₁.val k) _ _ hr,
    min_add_of_nonneg (tailSum x₂.val k) _ _ hr, hmin k]

/-- Jump-reset states preserve `FirstLiquidEq`. -/
theorem FirstLiquidEq.binStateAtJump {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {x₁ x₂ : BinConfig}
    (h : FirstLiquidEq w hN x₁ x₂) :
    ∀ l : ℕ, FirstLiquidEq w hN (binStateAtJump w hN l x₁) (binStateAtJump w hN l x₂)
  | 0 => by simpa only [binStateAtJump_zero] using h
  | l + 1 => by
    have ih := h.binStateAtJump l
    have htau := ih.nextJumpTimeBin1_eq
    rw [binStateAtJump_succ, binStateAtJump_succ]
    generalize_proofs hp₁ hp₂
    revert hp₁
    rw [htau]
    intro _
    exact ih.binDyn0 _ hp₂

/-- Configurations agreeing on their first $a_N$ units of liquid have identical jump times
$\tau_l$. -/
theorem FirstLiquidEq.jumpTimeBin_eq {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {x₁ x₂ : BinConfig}
    (h : FirstLiquidEq w hN x₁ x₂) :
    ∀ l : ℕ, jumpTimeBin w hN l x₁ = jumpTimeBin w hN l x₂
  | 0 => by simp only [jumpTimeBin_zero]
  | l + 1 => by
    rw [jumpTimeBin_succ, jumpTimeBin_succ, h.jumpTimeBin_eq l,
      (h.binStateAtJump l).nextJumpTimeBin1_eq]

/-- Full liquid bin dynamics $\Phi(t, \cdot)$ respects `FirstLiquidEq`. -/
theorem FirstLiquidEq.binDyn {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {x₁ x₂ : BinConfig}
    (h : FirstLiquidEq w hN x₁ x₂) (t : ℝ) (ht : 0 ≤ t) :
    FirstLiquidEq w hN (binDyn w hN t ht x₁) (binDyn w hN t ht x₂) := by
  obtain ⟨l, hlo₁, hhi₁⟩ := exists_mem_Ico_jumpTimeBin w hN ht x₁
  have hlo₂ : jumpTimeBin w hN l x₂ ≤ t := h.jumpTimeBin_eq l ▸ hlo₁
  have hhi₂ : t ≤ jumpTimeBin w hN (l + 1) x₂ := h.jumpTimeBin_eq (l + 1) ▸ hhi₁.le
  rw [binDyn_eq_binDyn0_of_mem_Icc w hN ht hlo₁ hhi₁.le,
    binDyn_eq_binDyn0_of_mem_Icc w hN ht hlo₂ hhi₂]
  generalize_proofs hp₁ hp₂
  revert hp₁
  rw [h.jumpTimeBin_eq l]
  intro _
  exact (h.binStateAtJump l).binDyn0 _ hp₂

private lemma tailSum_le_tailSum_binStateAtJump {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (x : BinConfig) (m : ℤ) :
    ∀ l : ℕ, tailSum x.val m ≤ tailSum (binStateAtJump w hN l x).val m
  | 0 => by simp only [binStateAtJump_zero]; exact le_rfl
  | l + 1 => (tailSum_le_tailSum_binStateAtJump w hN x m l).trans <| by
    rw [binStateAtJump_succ, tailSum_binDyn0]
    exact le_add_of_nonneg_right (mul_nonneg (nextJumpTimeBin1_pos w hN _).le
      (Finset.sum_nonneg fun i _ ↦ (w.rate_pos i).le))

/-- Nondecreasing tail liquid sums `tailSum x.val m ≤ tailSum (binDyn w hN t ht x).val m`. -/
theorem tailSum_le_tailSum_binDyn {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t)
    (x : BinConfig) (m : ℤ) : tailSum x.val m ≤ tailSum (binDyn w hN t ht x).val m := by
  obtain ⟨l, hlo, hhi⟩ := exists_mem_Ico_jumpTimeBin w hN ht x
  rw [binDyn_eq_binDyn0_of_mem_Icc w hN ht hlo hhi.le, tailSum_binDyn0]
  exact (tailSum_le_tailSum_binStateAtJump w hN x m l).trans
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hlo)
      (Finset.sum_nonneg fun i _ ↦ (w.rate_pos i).le)))

/-- Monotonicity of tail liquid sums along `binDyn` in $t \ge 0$. -/
theorem tailSum_binDyn_mono {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (ht₂ : 0 ≤ t₂) (hle : t₁ ≤ t₂) (x : BinConfig) (m : ℤ) :
    tailSum (binDyn w hN t₁ ht₁ x).val m ≤ tailSum (binDyn w hN t₂ ht₂ x).val m := by
  have heq : binDyn w hN t₂ ht₂ x =
      binDyn w hN (t₂ - t₁) (sub_nonneg.mpr hle) (binDyn w hN t₁ ht₁ x) := by
    rw [binDyn_binDyn]; congr 1; ring
  rw [heq]
  exact tailSum_le_tailSum_binDyn w hN (t₂ - t₁) (sub_nonneg.mpr hle) _ m

/-- A bin configuration $x_0 \in \mathcal{A}$ is stationary for parameters $w \in P^{2N}$ if after
some positive time $T > 0$ its first $a_N$ units of liquid coincide with those of $x_0$ shifted by
one bin to the right. -/
def IsStationaryBinConfig {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x₀ : BinConfig) : Prop :=
  ∃ T : ℝ, ∃ hT : 0 < T, FirstLiquidEq w hN (binDyn w hN T hT.le x₀) (shiftBinRight x₀)

/-- Definitional formula for `IsStationaryBinConfig`. -/
theorem isStationaryBinConfig_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x₀ : BinConfig) :
    IsStationaryBinConfig w hN x₀ =
      (∃ T : ℝ, ∃ hT : 0 < T, FirstLiquidEq w hN (binDyn w hN T hT.le x₀) (shiftBinRight x₀)) := by
  rfl

@[simp, grind =]
theorem isStationaryBinConfig_iff {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {x₀ : BinConfig} :
    IsStationaryBinConfig w hN x₀ ↔
      ∃ T : ℝ, ∃ hT : 0 < T, FirstLiquidEq w hN (binDyn w hN T hT.le x₀) (shiftBinRight x₀) := by
  rfl

/-- `IsStationaryBinConfig` is invariant under `FirstLiquidEq`. -/
theorem IsStationaryBinConfig.congr {N : ℕ} {w : ParamSpace N} {hN : 0 < N} {x₁ x₂ : BinConfig}
    (h : FirstLiquidEq w hN x₁ x₂) :
    IsStationaryBinConfig w hN x₁ → IsStationaryBinConfig w hN x₂ := by
  rintro ⟨T, hT, hstat⟩
  exact ⟨T, hT, ((h.symm.binDyn T hT.le).trans hstat).trans
    ((firstLiquidEq_shiftBinRight_iff w hN).mpr h)⟩

/-- Forward liquid bin dynamics preserves `IsStationaryBinConfig`. -/
theorem IsStationaryBinConfig.binDyn_apply {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {x₀ : BinConfig} (hs : IsStationaryBinConfig w hN x₀) (t : ℝ) (ht : 0 ≤ t) :
    IsStationaryBinConfig w hN (binDyn w hN t ht x₀) := by
  rcases hs with ⟨T, hT, hstat⟩
  refine ⟨T, hT, ?_⟩
  have hcomm : binDyn w hN T hT.le (binDyn w hN t ht x₀) =
      binDyn w hN t ht (binDyn w hN T hT.le x₀) := by
    rw [binDyn_binDyn, binDyn_binDyn]; congr 1; ring
  rw [hcomm, ← binDyn_shiftBinRight]
  exact hstat.binDyn t ht

/-- Shift invariance of `IsStationaryBinConfig` under `shiftBinRight`. -/
theorem isStationaryBinConfig_shiftBinRight_iff {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (x₀ : BinConfig) :
    IsStationaryBinConfig w hN (shiftBinRight x₀) ↔ IsStationaryBinConfig w hN x₀ := by
  refine ⟨fun ⟨T, hT, h⟩ ↦ ⟨T, hT, ?_⟩, fun ⟨T, hT, h⟩ ↦ ⟨T, hT, ?_⟩⟩
  · rw [binDyn_shiftBinRight, firstLiquidEq_shiftBinRight_iff] at h; exact h
  · rw [binDyn_shiftBinRight, firstLiquidEq_shiftBinRight_iff]; exact h

private lemma not_lt_of_firstLiquidEq_shiftBinRight {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {x₀ : BinConfig} {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (h₁ : FirstLiquidEq w hN (binDyn w hN T₁ hT₁.le x₀) (shiftBinRight x₀))
    (h₂ : FirstLiquidEq w hN (binDyn w hN T₂ hT₂.le x₀) (shiftBinRight x₀)) : ¬ T₁ < T₂ := by
  intro hlt
  let x₁ := binDyn w hN T₁ hT₁.le x₀
  let i₀ : Fin N := ⟨0, hN⟩
  let aN := w.loc ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
  have ha₀_le : w.loc i₀ ≤ aN :=
    w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  let m := binCursor w x₁ i₀ + 1
  have hshift_m : tailSum (shiftBinRight x₀).val m < aN := by
    have hc₁ : binCursor w x₁ i₀ = binCursor w x₀ i₀ + 1 := by
      rw [congr_fun h₁.binCursor_eq i₀, binCursor_shiftBinRight]
    rw [tailSum_shiftBinRight, show m - 1 = binCursor w x₀ i₀ + 1 by dsimp [m]; omega]
    exact (tailSum_binCursor_succ_lt w x₀ i₀).trans_le ha₀_le
  have hx₁_eq : tailSum x₁.val m = tailSum (shiftBinRight x₀).val m := by
    have hm₁ := (firstLiquidEq_iff_min_tailSum_eq w hN).mp h₁ m
    rwa [min_eq_left ((tailSum_binCursor_succ_lt w x₁ i₀).le.trans ha₀_le),
      min_eq_left hshift_m.le] at hm₁
  let ε := min (T₂ - T₁) (nextJumpTimeBin1 w hN x₁)
  have hε_pos : 0 < ε := lt_min (sub_pos.mpr hlt) (nextJumpTimeBin1_pos w hN x₁)
  have hstrict : tailSum (shiftBinRight x₀).val m <
      tailSum (binDyn w hN ε hε_pos.le x₁).val m := by
    rw [binDyn_eq_binDyn0_of_le w hN hε_pos.le (min_le_right _ _), tailSum_binDyn0_cursor_succ,
      hx₁_eq]
    exact lt_add_of_pos_right _ (mul_pos hε_pos (sum_rate_cursor_ge_pos w x₁ i₀))
  have hle₂ : tailSum (binDyn w hN ε hε_pos.le x₁).val m ≤
      tailSum (binDyn w hN T₂ hT₂.le x₀).val m := by
    have hcomp : binDyn w hN ε hε_pos.le x₁ =
        binDyn w hN (T₁ + ε) (add_nonneg hT₁.le hε_pos.le) x₀ :=
      binDyn_binDyn w hN hT₁.le hε_pos.le x₀
    have hT₁ε_le : T₁ + ε ≤ T₂ := by
      have hε_le : ε ≤ T₂ - T₁ := min_le_left _ _
      linarith
    rw [hcomp]
    exact tailSum_binDyn_mono w hN (add_nonneg hT₁.le hε_pos.le) hT₂.le hT₁ε_le x₀ m
  have hm₂ := (firstLiquidEq_iff_min_tailSum_eq w hN).mp h₂ m
  rw [min_eq_left hshift_m.le] at hm₂
  have hX_lt : tailSum (binDyn w hN T₂ hT₂.le x₀).val m < aN := by
    by_contra hge
    rw [min_eq_right (not_lt.mp hge)] at hm₂
    linarith
  rw [min_eq_left hX_lt.le] at hm₂
  linarith

/-- Uniqueness of the positive shift period $T > 0$ of any stationary bin configuration. -/
theorem IsStationaryBinConfig.period_unique {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {x₀ : BinConfig} {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (h₁ : FirstLiquidEq w hN (binDyn w hN T₁ hT₁.le x₀) (shiftBinRight x₀))
    (h₂ : FirstLiquidEq w hN (binDyn w hN T₂ hT₂.le x₀) (shiftBinRight x₀)) : T₁ = T₂ :=
  le_antisymm (not_lt.mp (not_lt_of_firstLiquidEq_shiftBinRight hT₂ hT₁ h₂ h₁))
    (not_lt.mp (not_lt_of_firstLiquidEq_shiftBinRight hT₁ hT₂ h₁ h₂))

/-- A stationary evolution for the liquid bin model is a trajectory $x : \mathbb{R} \to \mathcal{A}$
evolving by `binDyn` on $[0, \infty)$ such that $x(t)$ is a stationary configuration for every
$t \ge 0$. -/
def IsStationaryBinEvolution {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : ℝ → BinConfig) : Prop :=
  (∀ t : ℝ, ∀ ht : 0 ≤ t, x t = binDyn w hN t ht (x 0)) ∧
    ∀ t : ℝ, 0 ≤ t → IsStationaryBinConfig w hN (x t)

/-- Definitional formula for `IsStationaryBinEvolution`. -/
theorem isStationaryBinEvolution_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : ℝ → BinConfig) :
    IsStationaryBinEvolution w hN x =
      ((∀ t : ℝ, ∀ ht : 0 ≤ t, x t = binDyn w hN t ht (x 0)) ∧
        ∀ t : ℝ, 0 ≤ t → IsStationaryBinConfig w hN (x t)) := by rfl

@[simp, grind =]
theorem isStationaryBinEvolution_iff {N : ℕ} {w : ParamSpace N} {hN : 0 < N}
    {x : ℝ → BinConfig} :
    IsStationaryBinEvolution w hN x ↔
      (∀ t : ℝ, ∀ ht : 0 ≤ t, x t = binDyn w hN t ht (x 0)) ∧
        ∀ t : ℝ, 0 ≤ t → IsStationaryBinConfig w hN (x t) := by rfl

/-- Characterization of `IsStationaryBinEvolution` solely via stationarity at $t = 0$. -/
theorem isStationaryBinEvolution_iff_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    {x : ℝ → BinConfig} :
    IsStationaryBinEvolution w hN x ↔
      (∀ t : ℝ, ∀ ht : 0 ≤ t, x t = binDyn w hN t ht (x 0)) ∧
        IsStationaryBinConfig w hN (x 0) :=
  ⟨fun ⟨hev, hst⟩ ↦ ⟨hev, hst 0 le_rfl⟩,
    fun ⟨hev, hst0⟩ ↦ ⟨hev, fun t ht ↦ hev t ht ▸ hst0.binDyn_apply t ht⟩⟩

end ShiftFirstLiquidStationary

/-! ### Explicit two-rule stationary example ($N = 2$) -/

section ExampleTwoRules

/-- Parameter point $N = 2$ with $a_1 = 3/2, p_1 = 1/2, a_2 = 5/2, p_2 = 3/2$. -/
noncomputable def exampleParam : ParamSpace 2 :=
  ⟨(fun i ↦ if i.val = 0 then 3 / 2 else 5 / 2, fun i ↦ if i.val = 0 then 1 / 2 else 3 / 2),
    mem_paramSpace_iff.mpr ⟨fun i ↦ by dsimp; split_ifs <;> norm_num,
      fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
        rw [Fin.lt_def] at hij; dsimp at hij ⊢
        have hi0 : i = 0 := by omega
        have hj1 : j = 1 := by omega
        subst hi0; subst hj1; norm_num,
      fun i ↦ by dsimp; split_ifs <;> norm_num⟩⟩

@[simp]
theorem exampleParam_loc_zero : exampleParam.loc 0 = 3 / 2 := by
  rw [exampleParam, ParamSpace.mk_loc]; norm_num

@[simp]
theorem exampleParam_loc_one : exampleParam.loc 1 = 5 / 2 := by
  rw [exampleParam, ParamSpace.mk_loc]; norm_num

@[simp]
theorem exampleParam_rate_zero : exampleParam.rate 0 = 1 / 2 := by
  rw [exampleParam, ParamSpace.mk_rate]; norm_num

@[simp]
theorem exampleParam_rate_one : exampleParam.rate 1 = 3 / 2 := by
  rw [exampleParam, ParamSpace.mk_rate]; norm_num

/-- Initial configuration sequence $x^{(0)}_k = 3/2$ ($k \le 1$), $x^{(0)}_2 = 1$, $x^{(0)}_k = 0$
($k \ge 3$). -/
noncomputable def exampleBinSeq0 (k : ℤ) : ℝ :=
  if k ≤ 1 then 3 / 2 else if k = 2 then 1 else 0

@[simp]
theorem exampleBinSeq0_apply (k : ℤ) :
    exampleBinSeq0 k = if k ≤ 1 then 3 / 2 else if k = 2 then 1 else 0 := by rfl

private lemma isAdmissibleBinConfig_exampleBinSeq0 : IsAdmissibleBinConfig exampleBinSeq0 := by
  have hnn : ∀ k : ℤ, 0 ≤ exampleBinSeq0 k := fun k ↦ by
    rw [exampleBinSeq0_apply]; split_ifs <;> norm_num
  rw [isAdmissibleBinConfig_iff]
  refine ⟨hnn, fun hs ↦ ?_, 2, fun k ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt (∑' k : ℤ, exampleBinSeq0 k)
    have hsum : (n : ℝ) * (3 / 2) ≤ ∑' k : ℤ, exampleBinSeq0 k := by
      have hle := hs.sum_le_tsum (Finset.Icc (-(n : ℤ)) (-1)) (fun k _ ↦ hnn k)
      have heq : (∑ k ∈ Finset.Icc (-(n : ℤ)) (-1), exampleBinSeq0 k) = (n : ℝ) * (3 / 2) := by
        have hcongr : ∀ k ∈ Finset.Icc (-(n : ℤ)) (-1), exampleBinSeq0 k = 3 / 2 := fun k hk ↦ by
          have hk1 : k ≤ 1 := by have := (Finset.mem_Icc.mp hk).2; omega
          rw [exampleBinSeq0_apply, ite_eq_left_iff.mpr fun h ↦ absurd hk1 h]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Int.card_Icc,
          show (-1 : ℤ) + 1 - -(n : ℤ) = (n : ℤ) by omega, Int.toNat_natCast, nsmul_eq_mul]
      linarith
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rw [exampleBinSeq0_apply]
    split_ifs with hk1 hk2
    · exact ⟨fun _ ↦ by omega, fun _ ↦ by norm_num⟩
    · exact ⟨fun _ ↦ by omega, fun _ ↦ by norm_num⟩
    · exact ⟨fun h ↦ by norm_num at h, fun h ↦ by omega⟩

/-- Initial configuration $x^{(0)} \in \mathcal{A}$ for the two-rule example. -/
noncomputable def exampleBinConfig0 : BinConfig :=
  ⟨exampleBinSeq0, isAdmissibleBinConfig_exampleBinSeq0⟩

@[simp]
theorem exampleBinConfig0_val_apply (k : ℤ) :
    exampleBinConfig0.val k = exampleBinSeq0 k := by rfl

/-- Configuration $x^{(1)} := \Phi(1/4, x^{(0)})$ after the first cursor jump. -/
noncomputable def exampleBinConfig1 : BinConfig :=
  binDyn exampleParam Nat.zero_lt_two (1 / 4) (by norm_num) exampleBinConfig0

/-- Configuration $x^{(2)} := \Phi(3/4, x^{(0)})$ after the second cursor jump. -/
noncomputable def exampleBinConfig2 : BinConfig :=
  binDyn exampleParam Nat.zero_lt_two (3 / 4) (by norm_num) exampleBinConfig0

private lemma exampleBinConfig0_eq_zero_of_gt_two {k : ℤ} (hk : 2 < k) :
    exampleBinConfig0.val k = 0 := by
  simp [exampleBinSeq0_apply, show ¬ k ≤ 1 by omega, show k ≠ 2 by omega]

private lemma tailSum_example0_eq_zero_of_ge_three {k : ℤ} (hk : 3 ≤ k) :
    tailSum exampleBinConfig0.val k = 0 :=
  tailSum_eq_zero_of_lt (fun _ hm ↦ exampleBinConfig0_eq_zero_of_gt_two hm) (by omega)

private lemma tailSum_example0_two : tailSum exampleBinConfig0.val 2 = 1 := by
  rw [tailSum_eq_sum_Icc (fun _ hm ↦ exampleBinConfig0_eq_zero_of_gt_two hm) 2, Finset.Icc_self]
  simp [exampleBinSeq0_apply]

private lemma tailSum_example0_one : tailSum exampleBinConfig0.val 1 = 5 / 2 := by
  rw [tailSum_eq_add_succ (fun _ hm ↦ exampleBinConfig0_eq_zero_of_gt_two hm) 1,
    show (1 : ℤ) + 1 = 2 by rfl, tailSum_example0_two]
  simp [exampleBinSeq0_apply]; norm_num

private lemma binCursor_example0 (i : Fin 2) : binCursor exampleParam exampleBinConfig0 i = 1 := by
  rw [binCursor_eq_iff, show (1 : ℤ) + 1 = 2 by rfl, tailSum_example0_two, tailSum_example0_one]
  rcases i with ⟨_ | _, hi⟩
  · change (1 : ℝ) < exampleParam.loc 0 ∧ exampleParam.loc 0 ≤ 5 / 2; simp; norm_num
  · have h1 : (⟨_, hi⟩ : Fin 2) = 1 := by ext; dsimp; omega
    rw [h1]; simp; norm_num

/-- First cursor jump time $\tau_1(x^{(0)}) = 1/4$ in the two-rule example. -/
theorem nextJumpTimeBin1_example0 :
    nextJumpTimeBin1 exampleParam Nat.zero_lt_two exampleBinConfig0 = 1 / 4 := by
  have hsum : ∀ i : Fin 2,
      (∑ j : Fin 2 with binCursor exampleParam exampleBinConfig0 i ≤
        binCursor exampleParam exampleBinConfig0 j, exampleParam.rate j) = 2 := fun i ↦ by
    have hfilt : ({j : Fin 2 | binCursor exampleParam exampleBinConfig0 i ≤
        binCursor exampleParam exampleBinConfig0 j} : Finset (Fin 2)) = Finset.univ := by
      ext j; simp [binCursor_example0]
    rw [hfilt, Fin.sum_univ_two, exampleParam_rate_zero, exampleParam_rate_one]; norm_num
  have h0 : cursorHitTimeBin exampleParam exampleBinConfig0 0 = 1 / 4 := by
    rw [cursorHitTimeBin_def, hsum 0, binCursor_example0, show (1 : ℤ) + 1 = 2 by rfl,
      tailSum_example0_two, exampleParam_loc_zero]; norm_num
  have h1 : cursorHitTimeBin exampleParam exampleBinConfig0 1 = 3 / 4 := by
    rw [cursorHitTimeBin_def, hsum 1, binCursor_example0, show (1 : ℤ) + 1 = 2 by rfl,
      tailSum_example0_two, exampleParam_loc_one]; norm_num
  refine le_antisymm ((nextJumpTimeBin1_le_cursorHitTimeBin _ _ _ 0).trans_eq h0) ?_
  obtain ⟨i, hi⟩ := exists_cursorHitTimeBin_eq_nextJumpTimeBin1 exampleParam Nat.zero_lt_two
    exampleBinConfig0
  rw [← hi]
  rcases i with ⟨_ | _, hi'⟩
  · change 1 / 4 ≤ cursorHitTimeBin exampleParam exampleBinConfig0 0; linarith
  · have heq : (⟨_, hi'⟩ : Fin 2) = 1 := by ext; dsimp; omega
    rw [heq, h1]; norm_num

private lemma exampleBinConfig1_eq_binDyn0 :
    exampleBinConfig1 = binDyn0 exampleParam (1 / 4) (by norm_num) exampleBinConfig0 :=
  binDyn_eq_binDyn0_of_le exampleParam Nat.zero_lt_two (by norm_num)
    nextJumpTimeBin1_example0.symm.le

private lemma tailSum_example1_eq_zero_of_ge_three {k : ℤ} (hk : 3 ≤ k) :
    tailSum exampleBinConfig1.val k = 0 := by
  have hfilt : ({j : Fin 2 | k ≤ binCursor exampleParam exampleBinConfig0 j + 1} :
      Finset (Fin 2)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ ↦ by rw [binCursor_example0]; omega
  rw [exampleBinConfig1_eq_binDyn0, tailSum_binDyn0, tailSum_example0_eq_zero_of_ge_three hk,
    hfilt, Finset.sum_empty, mul_zero, add_zero]

private lemma tailSum_example1_two : tailSum exampleBinConfig1.val 2 = 3 / 2 := by
  have hfilt : ({j : Fin 2 | 2 ≤ binCursor exampleParam exampleBinConfig0 j + 1} :
      Finset (Fin 2)) = Finset.univ := by
    ext j; simp [binCursor_example0]
  rw [exampleBinConfig1_eq_binDyn0, tailSum_binDyn0, tailSum_example0_two, hfilt,
    Fin.sum_univ_two, exampleParam_rate_zero, exampleParam_rate_one]
  norm_num

private lemma tailSum_example1_one : tailSum exampleBinConfig1.val 1 = 3 := by
  have hfilt : ({j : Fin 2 | 1 ≤ binCursor exampleParam exampleBinConfig0 j + 1} :
      Finset (Fin 2)) = Finset.univ := by
    ext j; simp [binCursor_example0]
  rw [exampleBinConfig1_eq_binDyn0, tailSum_binDyn0, tailSum_example0_one, hfilt,
    Fin.sum_univ_two, exampleParam_rate_zero, exampleParam_rate_one]
  norm_num

private lemma binCursor_example1_zero : binCursor exampleParam exampleBinConfig1 0 = 2 := by
  rw [binCursor_eq_iff, show (2 : ℤ) + 1 = 3 by rfl,
    tailSum_example1_eq_zero_of_ge_three le_rfl, tailSum_example1_two, exampleParam_loc_zero]
  norm_num

private lemma binCursor_example1_one : binCursor exampleParam exampleBinConfig1 1 = 1 := by
  rw [binCursor_eq_iff, show (1 : ℤ) + 1 = 2 by rfl, tailSum_example1_two, tailSum_example1_one,
    exampleParam_loc_one]
  norm_num

/-- First cursor jump time $\tau_1(x^{(1)}) = 1/2$ from $x^{(1)} = \Phi(1/4, x^{(0)})$. -/
theorem nextJumpTimeBin1_example1 :
    nextJumpTimeBin1 exampleParam Nat.zero_lt_two exampleBinConfig1 = 1 / 2 := by
  have hhit0 : cursorHitTimeBin exampleParam exampleBinConfig1 0 = 3 := by
    have hfilt : ({j : Fin 2 | binCursor exampleParam exampleBinConfig1 0 ≤
        binCursor exampleParam exampleBinConfig1 j} : Finset (Fin 2)) = {0} := by
      ext ⟨j, hj⟩; rcases j with _ | _
      · change (0 : Fin 2) ∈ _ ↔ (0 : Fin 2) ∈ ({0} : Finset (Fin 2))
        simp [binCursor_example1_zero]
      · have h1 : (⟨_, hj⟩ : Fin 2) = 1 := by ext; dsimp; omega
        rw [h1]; simp [binCursor_example1_zero, binCursor_example1_one]
    rw [cursorHitTimeBin_def, hfilt, Finset.sum_singleton, binCursor_example1_zero,
      show (2 : ℤ) + 1 = 3 by rfl, tailSum_example1_eq_zero_of_ge_three le_rfl,
      exampleParam_loc_zero, exampleParam_rate_zero]
    norm_num
  have hhit1 : cursorHitTimeBin exampleParam exampleBinConfig1 1 = 1 / 2 := by
    have hfilt : ({j : Fin 2 | binCursor exampleParam exampleBinConfig1 1 ≤
        binCursor exampleParam exampleBinConfig1 j} : Finset (Fin 2)) = Finset.univ := by
      ext ⟨j, hj⟩; rcases j with _ | _
      · change (0 : Fin 2) ∈ _ ↔ _; simp [binCursor_example1_zero, binCursor_example1_one]
      · have h1 : (⟨_, hj⟩ : Fin 2) = 1 := by ext; dsimp; omega
        rw [h1]; simp [binCursor_example1_one]
    rw [cursorHitTimeBin_def, hfilt, Fin.sum_univ_two, binCursor_example1_one,
      show (1 : ℤ) + 1 = 2 by rfl, tailSum_example1_two, exampleParam_loc_one,
      exampleParam_rate_zero, exampleParam_rate_one]
    norm_num
  refine le_antisymm ((nextJumpTimeBin1_le_cursorHitTimeBin _ _ _ 1).trans_eq hhit1) ?_
  obtain ⟨i, hi⟩ := exists_cursorHitTimeBin_eq_nextJumpTimeBin1 exampleParam Nat.zero_lt_two
    exampleBinConfig1
  rw [← hi]
  rcases i with ⟨_ | _, hi'⟩
  · change 1 / 2 ≤ cursorHitTimeBin exampleParam exampleBinConfig1 0; linarith
  · have heq : (⟨_, hi'⟩ : Fin 2) = 1 := by ext; dsimp; omega
    rw [heq, hhit1]

/-- Evolution identity $\Phi(1/2, x^{(1)}) = \Phi(3/4, x^{(0)})$ in the two-rule example. -/
theorem binDyn_example1_half :
    binDyn exampleParam Nat.zero_lt_two (1 / 2) (by norm_num) exampleBinConfig1 =
      binDyn exampleParam Nat.zero_lt_two (3 / 4) (by norm_num) exampleBinConfig0 := by
  dsimp [exampleBinConfig1]
  rw [binDyn_binDyn]
  congr 1; norm_num

private lemma exampleBinConfig2_eq_binDyn0 :
    exampleBinConfig2 = binDyn0 exampleParam (1 / 2) (by norm_num) exampleBinConfig1 := by
  dsimp [exampleBinConfig2]
  rw [← binDyn_example1_half]
  exact binDyn_eq_binDyn0_of_le exampleParam Nat.zero_lt_two (by norm_num)
    nextJumpTimeBin1_example1.symm.le

private lemma tailSum_example2_eq_zero_of_ge_four {k : ℤ} (hk : 4 ≤ k) :
    tailSum exampleBinConfig2.val k = 0 := by
  have hfilt : ({j : Fin 2 | k ≤ binCursor exampleParam exampleBinConfig1 j + 1} :
      Finset (Fin 2)) = ∅ := by
    ext ⟨j, hj⟩; rcases j with _ | _
    · change (0 : Fin 2) ∈ _ ↔ _; simp [binCursor_example1_zero]; omega
    · have h1 : (⟨_, hj⟩ : Fin 2) = 1 := by ext; dsimp; omega
      rw [h1]; simp [binCursor_example1_one]; omega
  rw [exampleBinConfig2_eq_binDyn0, tailSum_binDyn0,
    tailSum_example1_eq_zero_of_ge_three (by omega), hfilt, Finset.sum_empty, mul_zero, add_zero]

private lemma tailSum_example2_three : tailSum exampleBinConfig2.val 3 = 1 / 4 := by
  have hfilt : ({j : Fin 2 | 3 ≤ binCursor exampleParam exampleBinConfig1 j + 1} :
      Finset (Fin 2)) = {0} := by
    ext ⟨j, hj⟩; rcases j with _ | _
    · change (0 : Fin 2) ∈ _ ↔ _; simp [binCursor_example1_zero]
    · have h1 : (⟨_, hj⟩ : Fin 2) = 1 := by ext; dsimp; omega
      rw [h1]; simp [binCursor_example1_one]
  rw [exampleBinConfig2_eq_binDyn0, tailSum_binDyn0, tailSum_example1_eq_zero_of_ge_three le_rfl,
    hfilt, Finset.sum_singleton, exampleParam_rate_zero]
  norm_num

private lemma tailSum_example2_two : tailSum exampleBinConfig2.val 2 = 5 / 2 := by
  have hfilt : ({j : Fin 2 | 2 ≤ binCursor exampleParam exampleBinConfig1 j + 1} :
      Finset (Fin 2)) = Finset.univ := by
    ext ⟨j, hj⟩; rcases j with _ | _
    · change (0 : Fin 2) ∈ _ ↔ _; simp [binCursor_example1_zero]
    · have h1 : (⟨_, hj⟩ : Fin 2) = 1 := by ext; dsimp; omega
      rw [h1]; simp [binCursor_example1_one]
  rw [exampleBinConfig2_eq_binDyn0, tailSum_binDyn0, tailSum_example1_two, hfilt,
    Fin.sum_univ_two, exampleParam_rate_zero, exampleParam_rate_one]
  norm_num

private lemma binCursor_example2 (i : Fin 2) : binCursor exampleParam exampleBinConfig2 i = 2 := by
  rw [binCursor_eq_iff, show (2 : ℤ) + 1 = 3 by rfl, tailSum_example2_three, tailSum_example2_two]
  rcases i with ⟨_ | _, hi⟩
  · change (1 / 4 : ℝ) < exampleParam.loc 0 ∧ exampleParam.loc 0 ≤ 5 / 2; simp; norm_num
  · have h1 : (⟨_, hi⟩ : Fin 2) = 1 := by ext; dsimp; omega
    rw [h1]; simp; norm_num

/-- First cursor jump time $\tau_1(x^{(2)}) = 5/8$ from $x^{(2)} = \Phi(3/4, x^{(0)})$. -/
theorem nextJumpTimeBin1_example2 :
    nextJumpTimeBin1 exampleParam Nat.zero_lt_two exampleBinConfig2 = 5 / 8 := by
  have hsum : ∀ i : Fin 2,
      (∑ j : Fin 2 with binCursor exampleParam exampleBinConfig2 i ≤
        binCursor exampleParam exampleBinConfig2 j, exampleParam.rate j) = 2 := fun i ↦ by
    have hfilt : ({j : Fin 2 | binCursor exampleParam exampleBinConfig2 i ≤
        binCursor exampleParam exampleBinConfig2 j} : Finset (Fin 2)) = Finset.univ := by
      ext j; simp [binCursor_example2]
    rw [hfilt, Fin.sum_univ_two, exampleParam_rate_zero, exampleParam_rate_one]; norm_num
  have h0 : cursorHitTimeBin exampleParam exampleBinConfig2 0 = 5 / 8 := by
    rw [cursorHitTimeBin_def, hsum 0, binCursor_example2, show (2 : ℤ) + 1 = 3 by rfl,
      tailSum_example2_three, exampleParam_loc_zero]; norm_num
  have h1 : cursorHitTimeBin exampleParam exampleBinConfig2 1 = 9 / 8 := by
    rw [cursorHitTimeBin_def, hsum 1, binCursor_example2, show (2 : ℤ) + 1 = 3 by rfl,
      tailSum_example2_three, exampleParam_loc_one]; norm_num
  refine le_antisymm ((nextJumpTimeBin1_le_cursorHitTimeBin _ _ _ 0).trans_eq h0) ?_
  obtain ⟨i, hi⟩ := exists_cursorHitTimeBin_eq_nextJumpTimeBin1 exampleParam Nat.zero_lt_two
    exampleBinConfig2
  rw [← hi]
  rcases i with ⟨_ | _, hi'⟩
  · change 5 / 8 ≤ cursorHitTimeBin exampleParam exampleBinConfig2 0; linarith
  · have heq : (⟨_, hi'⟩ : Fin 2) = 1 := by ext; dsimp; omega
    rw [heq, h1]; norm_num

/-- After total time $T = 9/8$ ($0.25 + 0.5 + 0.375 = 1.125$), the configuration reached from
`exampleBinConfig0` agrees on its first $a_2 = 5/2$ units of liquid with
`shiftBinRight exampleBinConfig0`. -/
theorem firstLiquidEq_binDyn_exampleBinConfig0 :
    FirstLiquidEq exampleParam Nat.zero_lt_two
      (binDyn exampleParam Nat.zero_lt_two (9 / 8) (by norm_num) exampleBinConfig0)
      (shiftBinRight exampleBinConfig0) := by
  let x3 := binDyn exampleParam Nat.zero_lt_two (9 / 8) (by norm_num) exampleBinConfig0
  have hx3_step : x3 = binDyn exampleParam Nat.zero_lt_two (3 / 8) (by norm_num)
      exampleBinConfig2 := by
    dsimp [x3, exampleBinConfig2]
    rw [binDyn_binDyn]
    congr 1; norm_num
  have hx3 : x3 = binDyn0 exampleParam (3 / 8) (by norm_num) exampleBinConfig2 := by
    rw [hx3_step]
    exact binDyn_eq_binDyn0_of_le exampleParam Nat.zero_lt_two (by norm_num)
      (by rw [nextJumpTimeBin1_example2]; norm_num)
  have hloc1 : exampleParam.loc ⟨2 - 1, Nat.sub_lt Nat.zero_lt_two Nat.zero_lt_one⟩ = 5 / 2 :=
    exampleParam_loc_one
  refine (firstLiquidEq_iff_min_tailSum_eq exampleParam Nat.zero_lt_two).mpr fun k ↦ ?_
  change min (tailSum x3.val k) _ = min (tailSum (shiftBinRight exampleBinConfig0).val k) _
  rw [hloc1]
  by_cases hk2 : k ≤ 2
  · have hlhs : 5 / 2 ≤ tailSum x3.val k := by
      have hge2 : 5 / 2 ≤ tailSum x3.val 2 := by
        rw [hx3, tailSum_binDyn0, tailSum_example2_two]
        exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun j _ ↦ (exampleParam.rate_pos j).le))
      exact hge2.trans (x3.tailSum_antitone hk2)
    have hrhs : 5 / 2 ≤ tailSum (shiftBinRight exampleBinConfig0).val k := by
      rw [tailSum_shiftBinRight]
      exact tailSum_example0_one.symm.le.trans (exampleBinConfig0.tailSum_antitone (by omega))
    rw [min_eq_right hlhs, min_eq_right hrhs]
  · by_cases hk3 : k = 3
    · subst hk3
      have hfilt : ({j : Fin 2 | 3 ≤ binCursor exampleParam exampleBinConfig2 j + 1} :
          Finset (Fin 2)) = Finset.univ := by
        ext j; simp [binCursor_example2]
      have hlhs : tailSum x3.val 3 = 1 := by
        rw [hx3, tailSum_binDyn0, tailSum_example2_three, hfilt, Fin.sum_univ_two,
          exampleParam_rate_zero, exampleParam_rate_one]
        norm_num
      have hrhs : tailSum (shiftBinRight exampleBinConfig0).val 3 = 1 := by
        rw [tailSum_shiftBinRight, show (3 : ℤ) - 1 = 2 by rfl, tailSum_example0_two]
      rw [hlhs, hrhs]
    · have hk4 : 4 ≤ k := by omega
      have hfilt : ({j : Fin 2 | k ≤ binCursor exampleParam exampleBinConfig2 j + 1} :
          Finset (Fin 2)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ ↦ by rw [binCursor_example2]; omega
      have hlhs : tailSum x3.val k = 0 := by
        rw [hx3, tailSum_binDyn0, tailSum_example2_eq_zero_of_ge_four hk4, hfilt,
          Finset.sum_empty, mul_zero, add_zero]
      have hrhs : tailSum (shiftBinRight exampleBinConfig0).val k = 0 := by
        rw [tailSum_shiftBinRight, tailSum_example0_eq_zero_of_ge_three (by omega)]
      rw [hlhs, hrhs]

/-- The initial configuration `exampleBinConfig0` is stationary under `exampleParam` (with shift
period $T = 9/8$). -/
theorem isStationaryBinConfig_exampleBinConfig0 :
    IsStationaryBinConfig exampleParam Nat.zero_lt_two exampleBinConfig0 :=
  ⟨9 / 8, by norm_num, firstLiquidEq_binDyn_exampleBinConfig0⟩

/-- Uniqueness of the shift period $T = 9/8$ witnessing stationarity of `exampleBinConfig0` under
`exampleParam`. -/
theorem eq_nine_eighths_of_firstLiquidEq_exampleBinConfig0 {T : ℝ} (hT : 0 < T)
    (h : FirstLiquidEq exampleParam Nat.zero_lt_two
      (binDyn exampleParam Nat.zero_lt_two T hT.le exampleBinConfig0)
      (shiftBinRight exampleBinConfig0)) : T = 9 / 8 :=
  IsStationaryBinConfig.period_unique hT (by norm_num) h firstLiquidEq_binDyn_exampleBinConfig0

end ExampleTwoRules

end Papers.arxiv_2504_00301

end
