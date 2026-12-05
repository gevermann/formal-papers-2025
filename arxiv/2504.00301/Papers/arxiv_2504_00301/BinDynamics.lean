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

public import Papers.arxiv_2504_00301.BinConfig
public import Papers.arxiv_2504_00301.ParameterSpace

import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Cursors, Jump Times, and Full Dynamics of the Liquid Bin Model

This module formalizes the continuous-time deterministic dynamics of the liquid bin model on
$\mathbb{Z}$, proving that cumulative cursor jump times diverge to $+\infty$ and establishing
well-posedness and the semigroup law for all nonnegative times (`arXiv:2504.00301`), under standard
Lean axioms:

1. **Liquid bin cursors and single-step flow**: `binCursor` ($c_i(x)$) with its sandwich
   characterization `binCursor_eq_iff` and antitonicity `binCursor_antitone`, together with the
   pre-jump flow `binDyn0` ($\Phi^{(0)}$) and its tail-sum evolution `tailSum_binDyn0`.
2. **First jump time and explicit minimum formula**: per-cursor hit time `cursorHitTimeBin`, first
   cursor jump time `nextJumpTimeBin1` ($\tau_1(x)$), and `nextJumpTimeBin1_eq_min`.
3. **Iterated jump times, divergence, and full semigroup flow**: recursive jump states
   `binStateAtJump` ($x^{(l)}$) and cumulative jump times `jumpTimeBin` ($\tau_l(x)$), divergence
   `tendsto_jumpTimeBin_atTop` ($\tau_l(x) \to +\infty$), full dynamics `binDyn` ($\Phi(t, x)$),
   closed-interval agreement `binDyn_eq_binDyn0_of_mem_Icc`, and the semigroup property
   `binDyn_binDyn`.

## Main declarations

- `Papers.arxiv_2504_00301.binCursor`, `Papers.arxiv_2504_00301.binDyn0`
- `Papers.arxiv_2504_00301.cursorHitTimeBin`, `Papers.arxiv_2504_00301.nextJumpTimeBin1`,
  `Papers.arxiv_2504_00301.nextJumpTimeBin1_eq_min`
- `Papers.arxiv_2504_00301.binStateAtJump`, `Papers.arxiv_2504_00301.jumpTimeBin`,
  `Papers.arxiv_2504_00301.tendsto_jumpTimeBin_atTop`
- `Papers.arxiv_2504_00301.binDyn`, `Papers.arxiv_2504_00301.binDyn_eq_binDyn0_of_mem_Icc`,
  `Papers.arxiv_2504_00301.binDyn_binDyn`

## Source correspondence

- `main.tex`:
  - `\label{subsec:defLBM}` (lines 325–360),
    `\label{remark:timesToInftyBin}`: `binCursor`, `binDyn0`, `nextJumpTimeBin1`,
    `nextJumpTimeBin1_eq_min`, `binStateAtJump`, `jumpTimeBin`, `tendsto_jumpTimeBin_atTop`,
    `binDyn`, `binDyn_binDyn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00301

open Filter Function Set
open scoped Topology

/-! ### Bin cursors, single-step dynamics, jump times, and full liquid bin dynamics -/

section BinDynamics

/-- The $i$-th bin cursor $c_i(x) = \max\{m \in \mathbb{Z} \mid \sum_{k \ge m} x_k \ge a_i\}$. -/
noncomputable def binCursor {N : ℕ} (w : ParamSpace N) (x : BinConfig) (i : Fin N) : ℤ :=
  sSup {m : ℤ | w.loc i ≤ tailSum x.val m}

/-- Definitional formula for `binCursor`. -/
theorem binCursor_def {N : ℕ} (w : ParamSpace N) (x : BinConfig) (i : Fin N) :
    binCursor w x i = sSup {m : ℤ | w.loc i ≤ tailSum x.val m} := by rfl

private lemma binCursor_set_nonempty {N : ℕ} (w : ParamSpace N) (x : BinConfig) (i : Fin N) :
    {m : ℤ | w.loc i ≤ tailSum x.val m}.Nonempty := by
  rcases eventually_atBot.mp ((tendsto_atTop.mp x.tendsto_tailSum_atBot_atTop) (w.loc i)) with
    ⟨m, hm⟩
  exact ⟨m, hm m le_rfl⟩

private lemma binCursor_set_bddAbove {N : ℕ} (w : ParamSpace N) (x : BinConfig) (i : Fin N) :
    BddAbove {m : ℤ | w.loc i ≤ tailSum x.val m} :=
  ⟨x.front, fun _ hm ↦ (x.tailSum_pos_iff_le_front _).mp ((w.loc_pos i).trans_le hm)⟩

/-- `binCursor w x i` is the greatest integer $m$ with $\sum_{k \ge m} x_k \ge a_i$. -/
theorem isGreatest_binCursor {N : ℕ} (w : ParamSpace N) (x : BinConfig) (i : Fin N) :
    IsGreatest {m : ℤ | w.loc i ≤ tailSum x.val m} (binCursor w x i) :=
  ⟨Int.csSup_mem (binCursor_set_nonempty w x i) (binCursor_set_bddAbove w x i),
    fun _ hm ↦ le_csSup (binCursor_set_bddAbove w x i) hm⟩

/-- Characterization $m \le c_i(x) \iff a_i \le \sum_{k \ge m} x_k$. -/
theorem le_binCursor_iff {N : ℕ} (w : ParamSpace N) (x : BinConfig) (i : Fin N) {m : ℤ} :
    m ≤ binCursor w x i ↔ w.loc i ≤ tailSum x.val m :=
  ⟨fun hm ↦ (isGreatest_binCursor w x i).1.trans (x.tailSum_antitone hm),
    fun hm ↦ (isGreatest_binCursor w x i).2 hm⟩

/-- Characterization $c_i(x) < m \iff \sum_{k \ge m} x_k < a_i$. -/
theorem binCursor_lt_iff {N : ℕ} (w : ParamSpace N) (x : BinConfig) (i : Fin N) {m : ℤ} :
    binCursor w x i < m ↔ tailSum x.val m < w.loc i := by
  rw [← not_le, le_binCursor_iff, not_le]

/-- Strict upper bound $\sum_{k \ge c_i(x) + 1} x_k < a_i$. -/
theorem tailSum_binCursor_succ_lt {N : ℕ} (w : ParamSpace N) (x : BinConfig) (i : Fin N) :
    tailSum x.val (binCursor w x i + 1) < w.loc i :=
  (binCursor_lt_iff w x i).mp (lt_add_one _)

/-- Lower bound $a_i \le \sum_{k \ge c_i(x)} x_k$. -/
theorem loc_le_tailSum_binCursor {N : ℕ} (w : ParamSpace N) (x : BinConfig) (i : Fin N) :
    w.loc i ≤ tailSum x.val (binCursor w x i) :=
  (le_binCursor_iff w x i).mp le_rfl

/-- Sandwich inequality $\sum_{k \ge c_i(x) + 1} x_k < a_i \le \sum_{k \ge c_i(x)} x_k$. -/
theorem binCursor_sandwich {N : ℕ} (w : ParamSpace N) (x : BinConfig) (i : Fin N) :
    tailSum x.val (binCursor w x i + 1) < w.loc i ∧ w.loc i ≤ tailSum x.val (binCursor w x i) :=
  ⟨tailSum_binCursor_succ_lt w x i, loc_le_tailSum_binCursor w x i⟩

/-- Unique characterization of `binCursor` by the sandwich inequality. -/
theorem binCursor_eq_iff {N : ℕ} (w : ParamSpace N) (x : BinConfig) (i : Fin N) {c : ℤ} :
    binCursor w x i = c ↔ tailSum x.val (c + 1) < w.loc i ∧ w.loc i ≤ tailSum x.val c := by
  rw [← binCursor_lt_iff, ← le_binCursor_iff]; omega

/-- Upper bound $c_i(x) \le f(x)$. -/
theorem binCursor_le_front {N : ℕ} (w : ParamSpace N) (x : BinConfig) (i : Fin N) :
    binCursor w x i ≤ x.front :=
  (x.tailSum_pos_iff_le_front _).mp ((w.loc_pos i).trans_le (loc_le_tailSum_binCursor w x i))

/-- Antitonicity $i \le j \implies c_j(x) \le c_i(x)$ of cursors in the rule index. -/
theorem binCursor_antitone {N : ℕ} (w : ParamSpace N) (x : BinConfig) :
    Antitone (binCursor w x) := fun _ _ hij ↦
  (le_binCursor_iff w x _).mpr ((w.loc_strictMono.monotone hij).trans
    (loc_le_tailSum_binCursor w x _))

private lemma isAdmissibleBinConfig_binDyn0_aux {N : ℕ} (w : ParamSpace N) (t : ℝ) (ht : 0 ≤ t)
    (x : BinConfig) :
    IsAdmissibleBinConfig
      (fun k ↦ x.val k + t * ∑ i : Fin N, w.rate i * binUnit (binCursor w x i + 1) k) := by
  let x' : ℤ → ℝ := fun k ↦
    x.val k + t * ∑ i : Fin N, w.rate i * binUnit (binCursor w x i + 1) k
  have hadd_nn : ∀ k : ℤ, 0 ≤ t * ∑ i : Fin N, w.rate i * binUnit (binCursor w x i + 1) k :=
    fun k ↦ mul_nonneg ht (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (w.rate_pos i).le (binUnit_nonneg _ k))
  have hle : ∀ k : ℤ, x.val k ≤ x' k := fun k ↦ le_add_of_nonneg_right (hadd_nn k)
  have hzero_gt : ∀ k : ℤ, x.front + 1 < k → x' k = 0 := fun k hk ↦ by
    have hx0 : x.val k = 0 := x.eq_zero_of_front_lt (by omega)
    have hsum0 : (∑ i : Fin N, w.rate i * binUnit (binCursor w x i + 1) k) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [binUnit_eq_zero_of_lt
          ((Int.add_le_add_right (binCursor_le_front w x i) 1).trans_lt hk), mul_zero]
    dsimp [x']; rw [hx0, hsum0, mul_zero, add_zero]
  have hpos_le : ∀ k : ℤ, k ≤ x.front → 0 < x' k := fun k hk ↦
    ((x.pos_iff_le_front k).mpr hk).trans_le (hle k)
  rw [isAdmissibleBinConfig_iff]
  refine ⟨fun k ↦ add_nonneg (x.nonneg k) (hadd_nn k),
    fun hs ↦ x.not_summable (Summable.of_nonneg_of_le x.nonneg hle hs), ?_⟩
  by_cases hfp : 0 < x' (x.front + 1)
  · refine ⟨x.front + 1, fun k ↦ ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩⟩
    · by_contra hgt; exact hk.ne' (hzero_gt k (not_le.mp hgt))
    · rcases eq_or_lt_of_le hk with rfl | hlt
      · exact hfp
      · exact hpos_le k (by omega)
  · refine ⟨x.front, fun k ↦ ⟨fun hk ↦ ?_, hpos_le k⟩⟩
    by_contra hgt
    rcases eq_or_lt_of_le (show x.front + 1 ≤ k by omega) with rfl | hlt
    · exact hfp hk
    · exact hk.ne' (hzero_gt k hlt)

/-- Single-step liquid bin dynamics
$\Phi^{(0)}(t, x) = x + t \sum_{i=1}^N p_i e(c_i(x) + 1)$ prior to the first cursor jump. -/
noncomputable def binDyn0 {N : ℕ} (w : ParamSpace N) (t : ℝ) (ht : 0 ≤ t) (x : BinConfig) :
    BinConfig :=
  ⟨fun k ↦ x.val k + t * ∑ i : Fin N, w.rate i * binUnit (binCursor w x i + 1) k,
    isAdmissibleBinConfig_binDyn0_aux w t ht x⟩

/-- Definitional formula for `(binDyn0 w t ht x).val`. -/
theorem binDyn0_val {N : ℕ} (w : ParamSpace N) (t : ℝ) (ht : 0 ≤ t) (x : BinConfig) :
    (binDyn0 w t ht x).val =
      fun k ↦ x.val k + t * ∑ i : Fin N, w.rate i * binUnit (binCursor w x i + 1) k := by rfl

@[simp, grind =]
theorem binDyn0_val_apply {N : ℕ} (w : ParamSpace N) (t : ℝ) (ht : 0 ≤ t) (x : BinConfig)
    (k : ℤ) :
    (binDyn0 w t ht x).val k =
      x.val k + t * ∑ i : Fin N, w.rate i * binUnit (binCursor w x i + 1) k := by rfl

@[simp, grind =]
theorem binDyn0_zero {N : ℕ} (w : ParamSpace N) (x : BinConfig) : binDyn0 w 0 le_rfl x = x := by
  ext k; simp

/-- Tail liquid sum along $\Phi^{(0)}(t, x)$. -/
theorem tailSum_binDyn0 {N : ℕ} (w : ParamSpace N) (t : ℝ) (ht : 0 ≤ t) (x : BinConfig) (m : ℤ) :
    tailSum (binDyn0 w t ht x).val m =
      tailSum x.val m + t * ∑ i : Fin N with m ≤ binCursor w x i + 1, w.rate i := by
  let f : ℤ := max (x.front + 1) m
  have hx_f : ∀ k : ℤ, f < k → x.val k = 0 :=
    fun _ hk ↦ x.eq_zero_of_front_lt (by have := le_max_left (x.front + 1) m; omega)
  have hu_f : ∀ (i : Fin N) (k : ℤ), f < k → binUnit (binCursor w x i + 1) k = 0 :=
    fun i _ hk ↦ binUnit_eq_zero_of_lt <|
      ((Int.add_le_add_right (binCursor_le_front w x i) 1).trans (le_max_left _ m)).trans_lt hk
  have hd_f : ∀ k : ℤ, f < k → (binDyn0 w t ht x).val k = 0 := fun k hk ↦ by
    rw [binDyn0_val_apply, hx_f k hk, Finset.sum_eq_zero fun i _ ↦ by rw [hu_f i k hk, mul_zero]]
    ring
  rw [tailSum_eq_sum_Icc hd_f m, tailSum_eq_sum_Icc hx_f m]
  simp only [binDyn0_val_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2
  rw [Finset.sum_comm]
  calc
    ∑ i : Fin N, ∑ k ∈ Finset.Icc m f, w.rate i * binUnit (binCursor w x i + 1) k
      = ∑ i : Fin N, w.rate i * tailSum (binUnit (binCursor w x i + 1)) m := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [tailSum_eq_sum_Icc (hu_f i) m, Finset.mul_sum]
    _ = ∑ i : Fin N with m ≤ binCursor w x i + 1, w.rate i := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [tailSum_binUnit]; split_ifs <;> ring

/-- Tail liquid sum at $c_i(x) + 1$ along $\Phi^{(0)}(t, x)$. -/
theorem tailSum_binDyn0_cursor_succ {N : ℕ} (w : ParamSpace N) (t : ℝ) (ht : 0 ≤ t) (x : BinConfig)
    (i : Fin N) :
    tailSum (binDyn0 w t ht x).val (binCursor w x i + 1) =
      tailSum x.val (binCursor w x i + 1) +
        t * ∑ j : Fin N with binCursor w x i ≤ binCursor w x j, w.rate j := by
  rw [tailSum_binDyn0]; congr 2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- Explicit hitting time at which cursor $i$ reaches the bottom of bin $c_i(x)$ under
$\Phi^{(0)}$. -/
noncomputable def cursorHitTimeBin {N : ℕ} (w : ParamSpace N) (x : BinConfig) (i : Fin N) : ℝ :=
  (w.loc i - tailSum x.val (binCursor w x i + 1)) /
    ∑ j : Fin N with binCursor w x i ≤ binCursor w x j, w.rate j

/-- Definitional formula for `cursorHitTimeBin`. -/
theorem cursorHitTimeBin_def {N : ℕ} (w : ParamSpace N) (x : BinConfig) (i : Fin N) :
    cursorHitTimeBin w x i =
      (w.loc i - tailSum x.val (binCursor w x i + 1)) /
        ∑ j : Fin N with binCursor w x i ≤ binCursor w x j, w.rate j := by rfl

/-- Strict positivity of the denominator $\sum_{c_j(x) \ge c_i(x)} p_j$ in `cursorHitTimeBin`. -/
theorem sum_rate_cursor_ge_pos {N : ℕ} (w : ParamSpace N) (x : BinConfig) (i : Fin N) :
    0 < ∑ j : Fin N with binCursor w x i ≤ binCursor w x j, w.rate j :=
  Finset.sum_pos (fun j _ ↦ w.rate_pos j) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩

/-- Strict positivity of `cursorHitTimeBin w x i`. -/
theorem cursorHitTimeBin_pos {N : ℕ} (w : ParamSpace N) (x : BinConfig) (i : Fin N) :
    0 < cursorHitTimeBin w x i :=
  div_pos (sub_pos.mpr (tailSum_binCursor_succ_lt w x i)) (sum_rate_cursor_ge_pos w x i)

/-- The tail liquid sum strictly right of $c_i(x)$ reaches $a_i$ under $\Phi^{(0)}$ precisely at
`cursorHitTimeBin w x i`. -/
theorem tailSum_binDyn0_eq_loc_iff {N : ℕ} (w : ParamSpace N) {t : ℝ} (ht : 0 ≤ t)
    (x : BinConfig) (i : Fin N) :
    tailSum (binDyn0 w t ht x).val (binCursor w x i + 1) = w.loc i ↔
      t = cursorHitTimeBin w x i := by
  rw [tailSum_binDyn0_cursor_succ, cursorHitTimeBin_def,
    eq_div_iff (sum_rate_cursor_ge_pos w x i).ne']
  constructor <;> intro h <;> linarith

/-- First positive jump time $\tau_1(x)$ of a cursor under $\Phi^{(0)}$. -/
noncomputable def nextJumpTimeBin1 {N : ℕ} (w : ParamSpace N) (_hN : 0 < N) (x : BinConfig) : ℝ :=
  sInf {t : ℝ | ∃ ht : 0 < t, ∃ i : Fin N,
    tailSum (binDyn0 w t ht.le x).val (binCursor w x i + 1) = w.loc i}

/-- Definitional formula for `nextJumpTimeBin1`. -/
theorem nextJumpTimeBin1_def {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig) :
    nextJumpTimeBin1 w hN x =
      sInf {t : ℝ | ∃ ht : 0 < t, ∃ i : Fin N,
        tailSum (binDyn0 w t ht.le x).val (binCursor w x i + 1) = w.loc i} := by rfl

/-- Explicit minimum formula
$\tau_1(x) = \min_{1 \le i \le N} \frac{a_i - \sum_{k \ge c_i(x)+1} x_k}{\sum_{c_j(x) \ge c_i(x)}
p_j}$. -/
theorem nextJumpTimeBin1_eq_min {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig) :
    nextJumpTimeBin1 w hN x =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) fun i ↦
        (w.loc i - tailSum x.val (binCursor w x i + 1)) /
          ∑ j : Fin N with binCursor w x i ≤ binCursor w x j, w.rate j := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  rw [nextJumpTimeBin1_def]
  change sInf _ = Finset.univ.inf' hne (cursorHitTimeBin w x)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne (cursorHitTimeBin w x)
  refine le_antisymm ?_ ?_
  · rw [hi₀]
    exact csInf_le ⟨0, fun _ ⟨ht, _⟩ ↦ ht.le⟩ ⟨cursorHitTimeBin_pos w x i₀, i₀,
      (tailSum_binDyn0_eq_loc_iff w (cursorHitTimeBin_pos w x i₀).le x i₀).mpr rfl⟩
  · refine le_csInf ⟨cursorHitTimeBin w x i₀, cursorHitTimeBin_pos w x i₀, i₀,
        (tailSum_binDyn0_eq_loc_iff w (cursorHitTimeBin_pos w x i₀).le x i₀).mpr rfl⟩ ?_
    rintro t ⟨ht, i, hi⟩
    exact (Finset.inf'_le _ (Finset.mem_univ i)).trans_eq
      ((tailSum_binDyn0_eq_loc_iff w ht.le x i).mp hi).symm

/-- Bound $\tau_1(x) \le \mathrm{cursorHitTimeBin}\,w\,x\,i$ for every rule $i$. -/
theorem nextJumpTimeBin1_le_cursorHitTimeBin {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (x : BinConfig) (i : Fin N) : nextJumpTimeBin1 w hN x ≤ cursorHitTimeBin w x i := by
  rw [nextJumpTimeBin1_eq_min]; exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Attainment of the minimum in $\tau_1(x)$ by some cursor $i \in \mathrm{Fin}\,N$. -/
theorem exists_cursorHitTimeBin_eq_nextJumpTimeBin1 {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (x : BinConfig) : ∃ i : Fin N, cursorHitTimeBin w x i = nextJumpTimeBin1 w hN x := by
  rw [nextJumpTimeBin1_eq_min]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) (cursorHitTimeBin w x)
  exact ⟨i, hi.symm⟩

/-- Strict positivity $0 < \tau_1(x)$ of the first cursor jump time. -/
theorem nextJumpTimeBin1_pos {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig) :
    0 < nextJumpTimeBin1 w hN x := by
  obtain ⟨i, hi⟩ := exists_cursorHitTimeBin_eq_nextJumpTimeBin1 w hN x
  exact hi ▸ cursorHitTimeBin_pos w x i

/-- Strictly before $\tau_1(x)$, all cursor positions remain unchanged under $\Phi^{(0)}$. -/
theorem binCursor_binDyn0_eq_of_lt {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t)
    {x : BinConfig} (hlt : t < nextJumpTimeBin1 w hN x) :
    binCursor w (binDyn0 w t ht x) = binCursor w x := by
  ext i
  refine (binCursor_eq_iff w (binDyn0 w t ht x) i).mpr ⟨?_, ?_⟩
  · have hti : t < cursorHitTimeBin w x i :=
      hlt.trans_le (nextJumpTimeBin1_le_cursorHitTimeBin w hN x i)
    rw [cursorHitTimeBin_def, lt_div_iff₀ (sum_rate_cursor_ge_pos w x i)] at hti
    rw [tailSum_binDyn0_cursor_succ]; linarith
  · rw [tailSum_binDyn0]
    exact (loc_le_tailSum_binCursor w x i).trans
      (le_add_of_nonneg_right (mul_nonneg ht (Finset.sum_nonneg fun j _ ↦ (w.rate_pos j).le)))

/-- Composition of $\Phi^{(0)}$ whenever cursor positions at the intermediate state match $x$. -/
theorem binDyn0_binDyn0_of_binCursor_eq {N : ℕ} (w : ParamSpace N) {t s : ℝ} (ht : 0 ≤ t)
    (hs : 0 ≤ s) {x : BinConfig} (hc : binCursor w (binDyn0 w t ht x) = binCursor w x) :
    binDyn0 w s hs (binDyn0 w t ht x) = binDyn0 w (t + s) (add_nonneg ht hs) x := by
  ext k; simp only [binDyn0_val_apply, hc]; ring

/-- Remaining time until the first cursor jump is $\tau_1(x) - t$ for $0 \le t < \tau_1(x)$. -/
theorem nextJumpTimeBin1_binDyn0_of_lt {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t : ℝ}
    (ht : 0 ≤ t) {x : BinConfig} (hlt : t < nextJumpTimeBin1 w hN x) :
    nextJumpTimeBin1 w hN (binDyn0 w t ht x) = nextJumpTimeBin1 w hN x - t := by
  have hc := binCursor_binDyn0_eq_of_lt w hN ht hlt
  have hhit : ∀ i : Fin N,
      cursorHitTimeBin w (binDyn0 w t ht x) i = cursorHitTimeBin w x i - t := fun i ↦ by
    have hden := (sum_rate_cursor_ge_pos w x i).ne'
    simp only [cursorHitTimeBin_def, hc, tailSum_binDyn0_cursor_succ]
    field_simp; ring
  obtain ⟨i₀, hi₀⟩ := exists_cursorHitTimeBin_eq_nextJumpTimeBin1 w hN x
  refine le_antisymm ?_ ?_
  · exact (nextJumpTimeBin1_le_cursorHitTimeBin w hN _ i₀).trans_eq (by rw [hhit i₀, hi₀])
  · obtain ⟨i₁, hi₁⟩ := exists_cursorHitTimeBin_eq_nextJumpTimeBin1 w hN (binDyn0 w t ht x)
    rw [← hi₁, hhit i₁]
    exact sub_le_sub_right (nextJumpTimeBin1_le_cursorHitTimeBin w hN x i₁) t

/-- Configuration state $x^{(l)} = \Phi(\tau_l(x), x)$ at the $l$-th cursor jump reset. -/
noncomputable def binStateAtJump {N : ℕ} (w : ParamSpace N) (hN : 0 < N) :
    ℕ → BinConfig → BinConfig
  | 0, x => x
  | l + 1, x =>
    let xl := binStateAtJump w hN l x
    binDyn0 w (nextJumpTimeBin1 w hN xl) (nextJumpTimeBin1_pos w hN xl).le xl

@[simp, grind =]
theorem binStateAtJump_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig) :
    binStateAtJump w hN 0 x = x := by rfl

/-- Step recurrence for `binStateAtJump`. -/
theorem binStateAtJump_succ {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l : ℕ) (x : BinConfig) :
    binStateAtJump w hN (l + 1) x =
      binDyn0 w (nextJumpTimeBin1 w hN (binStateAtJump w hN l x))
        (nextJumpTimeBin1_pos w hN (binStateAtJump w hN l x)).le
        (binStateAtJump w hN l x) := by rfl

/-- Cumulative cursor jump times $\tau_l(x)$ ($\tau_0(x) = 0$,
$\tau_{l+1}(x) = \tau_l(x) + \tau_1(x^{(l)})$). -/
noncomputable def jumpTimeBin {N : ℕ} (w : ParamSpace N) (hN : 0 < N) : ℕ → BinConfig → ℝ
  | 0, _ => 0
  | l + 1, x => jumpTimeBin w hN l x + nextJumpTimeBin1 w hN (binStateAtJump w hN l x)

@[simp, grind =]
theorem jumpTimeBin_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig) :
    jumpTimeBin w hN 0 x = 0 := by rfl

/-- Step recurrence for `jumpTimeBin`. -/
theorem jumpTimeBin_succ {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l : ℕ) (x : BinConfig) :
    jumpTimeBin w hN (l + 1) x =
      jumpTimeBin w hN l x + nextJumpTimeBin1 w hN (binStateAtJump w hN l x) := by rfl

/-- Nonnegativity $0 \le \tau_l(x)$ for every $l \in \mathbb{N}$. -/
theorem jumpTimeBin_nonneg {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l : ℕ) (x : BinConfig) :
    0 ≤ jumpTimeBin w hN l x := by
  induction l with
  | zero => simp
  | succ l ih =>
    linarith [jumpTimeBin_succ w hN l x, nextJumpTimeBin1_pos w hN (binStateAtJump w hN l x)]

/-- Strict monotonicity of `jumpTimeBin` in $l$. -/
theorem strictMono_jumpTimeBin {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig) :
    StrictMono (fun l : ℕ ↦ jumpTimeBin w hN l x) :=
  strictMono_nat_of_lt_succ fun l ↦ by
    rw [jumpTimeBin_succ]; linarith [nextJumpTimeBin1_pos w hN (binStateAtJump w hN l x)]

/-- Index addition law for `binStateAtJump`. -/
theorem binStateAtJump_add {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l m : ℕ) (x : BinConfig) :
    binStateAtJump w hN (l + m) x = binStateAtJump w hN m (binStateAtJump w hN l x) := by
  induction m with
  | zero => simp
  | succ m ih => simp only [Nat.add_succ, binStateAtJump_succ, ih]

/-- Index addition law for `jumpTimeBin`. -/
theorem jumpTimeBin_add {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l m : ℕ) (x : BinConfig) :
    jumpTimeBin w hN (l + m) x =
      jumpTimeBin w hN l x + jumpTimeBin w hN m (binStateAtJump w hN l x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, jumpTimeBin_succ, ih, binStateAtJump_add, jumpTimeBin_succ, add_assoc]

private lemma binStateAtJump_succ_binDyn0_of_lt {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t : ℝ}
    (ht : 0 ≤ t) {x : BinConfig} (hlt : t < nextJumpTimeBin1 w hN x) :
    ∀ m : ℕ, binStateAtJump w hN (m + 1) (binDyn0 w t ht x) = binStateAtJump w hN (m + 1) x
  | 0 => by
    rw [binStateAtJump_succ, binStateAtJump_succ, binStateAtJump_zero, binStateAtJump_zero,
      binDyn0_binDyn0_of_binCursor_eq w ht _ (binCursor_binDyn0_eq_of_lt w hN ht hlt)]
    congr 1; linarith [nextJumpTimeBin1_binDyn0_of_lt w hN ht hlt]
  | m + 1 => by
    rw [binStateAtJump_succ, binStateAtJump_succ_binDyn0_of_lt w hN ht hlt m, ← binStateAtJump_succ]

private lemma jumpTimeBin_succ_binDyn0_of_lt {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t : ℝ}
    (ht : 0 ≤ t) {x : BinConfig} (hlt : t < nextJumpTimeBin1 w hN x) :
    ∀ m : ℕ, jumpTimeBin w hN (m + 1) (binDyn0 w t ht x) = jumpTimeBin w hN (m + 1) x - t
  | 0 => by
    rw [jumpTimeBin_succ, jumpTimeBin_succ, jumpTimeBin_zero, jumpTimeBin_zero,
      binStateAtJump_zero, binStateAtJump_zero, zero_add, zero_add,
      nextJumpTimeBin1_binDyn0_of_lt w hN ht hlt]
  | m + 1 => by
    rw [jumpTimeBin_succ, jumpTimeBin_succ_binDyn0_of_lt w hN ht hlt m,
      binStateAtJump_succ_binDyn0_of_lt w hN ht hlt m, jumpTimeBin_succ w hN (m + 1) x]
    ring

private lemma tailSum_binDyn0_le_add {N : ℕ} (w : ParamSpace N) (dt : ℝ) (hdt : 0 ≤ dt)
    (y : BinConfig) (k : ℤ) :
    tailSum (binDyn0 w dt hdt y).val k ≤ tailSum y.val k + dt * ∑ j : Fin N, w.rate j := by
  rw [tailSum_binDyn0]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hdt) _
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ (w.rate_pos j).le

private lemma tailSum_binDyn0_eq_of_pred_lt {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (dt : ℝ)
    (hdt : 0 ≤ dt) (y : BinConfig) {k : ℤ} (hk : tailSum y.val (k - 1) < w.loc ⟨0, hN⟩) :
    tailSum (binDyn0 w dt hdt y).val k = tailSum y.val k := by
  rw [tailSum_binDyn0]
  have hempty : ({j : Fin N | k ≤ binCursor w y j + 1} : Finset (Fin N)) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_le]
    have hloc : w.loc ⟨0, hN⟩ ≤ w.loc j :=
      w.loc_strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.val))
    have hc : binCursor w y j < k - 1 := (binCursor_lt_iff w y j).mpr (hk.trans_le hloc)
    omega
  rw [hempty, Finset.sum_empty, mul_zero, add_zero]

private lemma tailSum_binStateAtJump_sub_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (x : BinConfig) (k : ℤ) {L₀ L : ℕ} (hL : L₀ ≤ L) :
    tailSum (binStateAtJump w hN L x).val k - tailSum (binStateAtJump w hN L₀ x).val k ≤
      (jumpTimeBin w hN L x - jumpTimeBin w hN L₀ x) * ∑ j : Fin N, w.rate j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := tailSum_binDyn0_le_add w
      (nextJumpTimeBin1 w hN (binStateAtJump w hN (L₀ + d) x))
      (nextJumpTimeBin1_pos w hN _).le (binStateAtJump w hN (L₀ + d) x) k
    rw [← binStateAtJump_succ] at hstep
    rw [Nat.add_succ, jumpTimeBin_succ]
    linarith [ih (Nat.le_add_right L₀ d)]

private lemma jumpTimeBin_ge_of_tailSum_front_add {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (x : BinConfig) :
    ∀ (m L : ℕ),
      w.loc ⟨0, hN⟩ ≤ tailSum (binStateAtJump w hN L x).val (x.front + (m : ℤ) + 1) →
        (m + 1 : ℝ) * (w.loc ⟨0, hN⟩ / ∑ j : Fin N, w.rate j) ≤ jumpTimeBin w hN L x := by
  have hQ : 0 < ∑ j : Fin N, w.rate j :=
    Finset.sum_pos (fun j _ ↦ w.rate_pos j) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  intro m
  induction m with
  | zero =>
    intro L htail
    rw [Nat.cast_zero, add_zero] at htail
    have h0 : tailSum (binStateAtJump w hN 0 x).val (x.front + 1) = 0 :=
      x.tailSum_eq_zero_of_front_lt (by omega)
    have hdiff := tailSum_binStateAtJump_sub_le w hN x (x.front + 1) (Nat.zero_le L)
    rw [h0, jumpTimeBin_zero, sub_zero, sub_zero] at hdiff
    rw [Nat.cast_zero, zero_add, one_mul, div_le_iff₀ hQ]
    exact htail.trans hdiff
  | succ m ih =>
    intro L htail
    let k : ℤ := x.front + ((m + 1 : ℕ) : ℤ) + 1
    have hk_pred : k - 1 = x.front + (m : ℤ) + 1 := by push_cast [k]; ring
    have hex : ∃ l : ℕ, w.loc ⟨0, hN⟩ ≤ tailSum (binStateAtJump w hN l x).val (k - 1) :=
      ⟨L, htail.trans ((binStateAtJump w hN L x).tailSum_antitone (by omega))⟩
    classical
    let L₀ := Nat.find hex
    have hL₀_spec : w.loc ⟨0, hN⟩ ≤ tailSum (binStateAtJump w hN L₀ x).val (k - 1) :=
      Nat.find_spec hex
    have hL₀_le : L₀ ≤ L := Nat.find_min' hex
      (htail.trans ((binStateAtJump w hN L x).tailSum_antitone (by omega)))
    have ih_L₀ : (m + 1 : ℝ) * (w.loc ⟨0, hN⟩ / ∑ j : Fin N, w.rate j) ≤ jumpTimeBin w hN L₀ x :=
      ih L₀ (hk_pred ▸ hL₀_spec)
    have hzero_L₀ : ∀ l ≤ L₀, tailSum (binStateAtJump w hN l x).val k = 0 := by
      intro l hl
      induction l with
      | zero => exact x.tailSum_eq_zero_of_front_lt (by push_cast [k]; omega)
      | succ l ihl =>
        have hlt_L₀ : l < L₀ := Nat.lt_of_succ_le hl
        rw [binStateAtJump_succ, tailSum_binDyn0_eq_of_pred_lt w hN _ _ _
          (not_le.mp (Nat.find_min hex hlt_L₀))]
        exact ihl hlt_L₀.le
    have hdiff := tailSum_binStateAtJump_sub_le w hN x k hL₀_le
    rw [hzero_L₀ L₀ le_rfl, sub_zero] at hdiff
    have hstep_time : w.loc ⟨0, hN⟩ / ∑ j : Fin N, w.rate j ≤
        jumpTimeBin w hN L x - jumpTimeBin w hN L₀ x :=
      (div_le_iff₀ hQ).mpr (htail.trans hdiff)
    push_cast; linarith

private lemma sum_binCursor_binStateAtJump_ge {N : ℕ} (w : ParamSpace N) (hN : 0 < N)
    (x : BinConfig) :
    ∀ L : ℕ, (L : ℤ) + ∑ i : Fin N, binCursor w x i ≤
      ∑ i : Fin N, binCursor w (binStateAtJump w hN L x) i
  | 0 => by simp
  | L + 1 => by
    let xL := binStateAtJump w hN L x
    have hmono : ∀ i : Fin N, binCursor w xL i ≤ binCursor w (binStateAtJump w hN (L + 1) x) i :=
      fun i ↦ (le_binCursor_iff w _ i).mpr <| by
        rw [binStateAtJump_succ, tailSum_binDyn0]
        exact (loc_le_tailSum_binCursor w xL i).trans
          (le_add_of_nonneg_right (mul_nonneg (nextJumpTimeBin1_pos w hN xL).le
            (Finset.sum_nonneg fun j _ ↦ (w.rate_pos j).le)))
    obtain ⟨i₀, hi₀⟩ := exists_cursorHitTimeBin_eq_nextJumpTimeBin1 w hN xL
    have hstrict : binCursor w xL i₀ + 1 ≤ binCursor w (binStateAtJump w hN (L + 1) x) i₀ := by
      refine (le_binCursor_iff w _ i₀).mpr ?_
      rw [binStateAtJump_succ,
        (tailSum_binDyn0_eq_loc_iff w (nextJumpTimeBin1_pos w hN xL).le xL i₀).mpr hi₀.symm]
    have h1 := Finset.sum_le_sum (s := Finset.univ.erase i₀) fun i _ ↦ hmono i
    have hsplit1 := (Finset.add_sum_erase Finset.univ (fun i ↦ binCursor w xL i)
      (Finset.mem_univ i₀)).symm
    have hsplit2 := (Finset.add_sum_erase Finset.univ
      (fun i ↦ binCursor w (binStateAtJump w hN (L + 1) x) i) (Finset.mem_univ i₀)).symm
    have ih := sum_binCursor_binStateAtJump_ge w hN x L
    push_cast; linarith

/-- Divergence $\tau_l(x) \to +\infty$ as $l \to \infty$ for every $x \in \mathcal{A}$. -/
theorem tendsto_jumpTimeBin_atTop {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig) :
    Tendsto (fun l : ℕ ↦ jumpTimeBin w hN l x) atTop atTop := by
  have hQ : 0 < ∑ j : Fin N, w.rate j :=
    Finset.sum_pos (fun j _ ↦ w.rate_pos j) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hstep_pos : 0 < w.loc ⟨0, hN⟩ / ∑ j : Fin N, w.rate j := div_pos (w.loc_pos ⟨0, hN⟩) hQ
  rw [tendsto_atTop]; intro B
  obtain ⟨m, hm⟩ := exists_nat_gt (B / (w.loc ⟨0, hN⟩ / ∑ j : Fin N, w.rate j))
  let target : ℤ := (N : ℤ) * (x.front + (m : ℤ) + 1) - ∑ i : Fin N, binCursor w x i
  refine eventually_atTop.mpr ⟨Int.toNat target, fun L hL ↦ ?_⟩
  have hL_int : target ≤ (L : ℤ) := (Int.self_le_toNat target).trans (Int.ofNat_le.mpr hL)
  have hsum_ge := sum_binCursor_binStateAtJump_ge w hN x L
  have hsum_le : ∑ i : Fin N, binCursor w (binStateAtJump w hN L x) i ≤
      (N : ℤ) * binCursor w (binStateAtJump w hN L x) ⟨0, hN⟩ := by
    calc
      ∑ i : Fin N, binCursor w (binStateAtJump w hN L x) i
        ≤ ∑ _i : Fin N, binCursor w (binStateAtJump w hN L x) ⟨0, hN⟩ :=
          Finset.sum_le_sum fun i _ ↦ binCursor_antitone w _ (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
      _ = (N : ℤ) * binCursor w (binStateAtJump w hN L x) ⟨0, hN⟩ := by simp
  have hc0 : x.front + (m : ℤ) + 1 ≤ binCursor w (binStateAtJump w hN L x) ⟨0, hN⟩ :=
    le_of_mul_le_mul_left (by linarith) (by exact_mod_cast hN : (0 : ℤ) < N)
  have htime := jumpTimeBin_ge_of_tailSum_front_add w hN x m L ((le_binCursor_iff w _ _).mp hc0)
  have hm' : B < (m : ℝ) * (w.loc ⟨0, hN⟩ / ∑ j : Fin N, w.rate j) := (div_lt_iff₀ hstep_pos).mp hm
  nlinarith

private lemma exists_lt_jumpTimeBin_succ {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ)
    (x : BinConfig) : ∃ l : ℕ, t < jumpTimeBin w hN (l + 1) x := by
  rcases eventually_atTop.mp ((tendsto_atTop.mp (tendsto_jumpTimeBin_atTop w hN x)) (t + 1)) with
    ⟨l, hl⟩
  exact ⟨l, by linarith [hl (l + 1) (Nat.le_succ l)]⟩

private noncomputable def jumpIndexBin {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ)
    (x : BinConfig) : ℕ := by classical exact Nat.find (exists_lt_jumpTimeBin_succ w hN t x)

private lemma lt_jumpTimeBin_jumpIndexBin_succ {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ)
    (x : BinConfig) : t < jumpTimeBin w hN (jumpIndexBin w hN t x + 1) x := by
  classical exact Nat.find_spec (exists_lt_jumpTimeBin_succ w hN t x)

private lemma jumpTimeBin_jumpIndexBin_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t : ℝ}
    (ht : 0 ≤ t) (x : BinConfig) : jumpTimeBin w hN (jumpIndexBin w hN t x) x ≤ t := by
  classical
  rcases eq_ : jumpIndexBin w hN t x with _ | k
  · simp [ht]
  · have hk : k < jumpIndexBin w hN t x := by omega
    exact not_lt.mp (Nat.find_min (exists_lt_jumpTimeBin_succ w hN t x) hk)

private lemma jumpIndexBin_eq_iff {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t)
    (x : BinConfig) {l : ℕ} :
    jumpIndexBin w hN t x = l ↔
      jumpTimeBin w hN l x ≤ t ∧ t < jumpTimeBin w hN (l + 1) x := by
  refine ⟨fun h ↦ h ▸ ⟨jumpTimeBin_jumpIndexBin_le w hN ht x,
    lt_jumpTimeBin_jumpIndexBin_succ w hN t x⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  have hlo' := jumpTimeBin_jumpIndexBin_le w hN ht x
  have hhi' := lt_jumpTimeBin_jumpIndexBin_succ w hN t x
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [(strictMono_jumpTimeBin w hN x).monotone (Nat.succ_le_of_lt hlt)]
  · linarith [(strictMono_jumpTimeBin w hN x).monotone (Nat.succ_le_of_lt hgt)]

/-- Every nonnegative time $t \ge 0$ lies in $[\tau_l(x), \tau_{l+1}(x))$ for some jump index
$l \in \mathbb{N}$. -/
theorem exists_mem_Ico_jumpTimeBin {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t)
    (x : BinConfig) :
    ∃ l : ℕ, jumpTimeBin w hN l x ≤ t ∧ t < jumpTimeBin w hN (l + 1) x :=
  ⟨jumpIndexBin w hN t x, jumpTimeBin_jumpIndexBin_le w hN ht x,
    lt_jumpTimeBin_jumpIndexBin_succ w hN t x⟩

/-- Full liquid bin dynamics $\Phi(t, x)$ for all $t \ge 0$, obtained by resetting $\Phi^{(0)}$ at
every cursor jump time $\tau_l(x)$. -/
noncomputable def binDyn {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t)
    (x : BinConfig) : BinConfig :=
  let l := jumpIndexBin w hN t x
  binDyn0 w (t - jumpTimeBin w hN l x) (sub_nonneg.mpr (jumpTimeBin_jumpIndexBin_le w hN ht x))
    (binStateAtJump w hN l x)

/-- On every closed jump interval $[\tau_l(x), \tau_{l+1}(x)]$ (including both endpoints),
`binDyn w hN t ht x` agrees with $\Phi^{(0)}(t - \tau_l(x), x^{(l)})$. -/
theorem binDyn_eq_binDyn0_of_mem_Icc {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t)
    {x : BinConfig} {l : ℕ} (hlo : jumpTimeBin w hN l x ≤ t)
    (hhi : t ≤ jumpTimeBin w hN (l + 1) x) :
    binDyn w hN t ht x =
      binDyn0 w (t - jumpTimeBin w hN l x) (sub_nonneg.mpr hlo) (binStateAtJump w hN l x) := by
  rcases lt_or_eq_of_le hhi with hlt | rfl
  · have hidx : jumpIndexBin w hN t x = l := (jumpIndexBin_eq_iff w hN ht x).mpr ⟨hlo, hlt⟩
    dsimp [binDyn]; generalize_proofs _; cases hidx; rfl
  · have hidx : jumpIndexBin w hN (jumpTimeBin w hN (l + 1) x) x = l + 1 :=
      (jumpIndexBin_eq_iff w hN ht x).mpr
        ⟨le_rfl, strictMono_jumpTimeBin w hN x (Nat.lt_succ_self _)⟩
    dsimp [binDyn]; generalize_proofs hsub; revert hsub; rw [hidx]; intro hsub
    simp only [sub_self, binDyn0_zero, binStateAtJump_succ]
    congr 1; simp [jumpTimeBin_succ]

@[simp, grind =]
theorem binDyn_zero {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (x : BinConfig) :
    binDyn w hN 0 le_rfl x = x := by
  rw [binDyn_eq_binDyn0_of_mem_Icc w hN le_rfl (l := 0) (by simp)
    (by rw [jumpTimeBin_succ, jumpTimeBin_zero, zero_add]; exact (nextJumpTimeBin1_pos w hN x).le)]
  simp

/-- On $[0, \tau_1(x)]$, `binDyn` agrees with `binDyn0`. -/
theorem binDyn_eq_binDyn0_of_le {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t)
    {x : BinConfig} (hle : t ≤ nextJumpTimeBin1 w hN x) :
    binDyn w hN t ht x = binDyn0 w t ht x := by
  have h := binDyn_eq_binDyn0_of_mem_Icc w hN ht (l := 0) (by simp [ht])
    (by rw [jumpTimeBin_succ, jumpTimeBin_zero, binStateAtJump_zero, zero_add]; exact hle)
  simpa using h

@[simp, grind =]
theorem binDyn_jumpTimeBin {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l : ℕ) (x : BinConfig)
    (ht : 0 ≤ jumpTimeBin w hN l x := jumpTimeBin_nonneg w hN l x) :
    binDyn w hN (jumpTimeBin w hN l x) ht x = binStateAtJump w hN l x := by
  rw [binDyn_eq_binDyn0_of_mem_Icc w hN ht le_rfl
    (strictMono_jumpTimeBin w hN x (Nat.lt_succ_self l)).le]
  simp

/-- Recurrence $\tau_{l+1}(x) = \tau_l(x) + \tau_1(\Phi(\tau_l(x), x))$ in terms of `binDyn`. -/
theorem jumpTimeBin_succ_eq_binDyn {N : ℕ} (w : ParamSpace N) (hN : 0 < N) (l : ℕ)
    (x : BinConfig) :
    jumpTimeBin w hN (l + 1) x =
      jumpTimeBin w hN l x + nextJumpTimeBin1 w hN
        (binDyn w hN (jumpTimeBin w hN l x) (jumpTimeBin_nonneg w hN l x) x) := by
  rw [binDyn_jumpTimeBin, jumpTimeBin_succ]

/-- Semigroup property $\Phi(s, \Phi(t, x)) = \Phi(t + s, x)$ for all $t, s \ge 0$. -/
theorem binDyn_binDyn {N : ℕ} (w : ParamSpace N) (hN : 0 < N) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (x : BinConfig) :
    binDyn w hN s hs (binDyn w hN t ht x) = binDyn w hN (t + s) (add_nonneg ht hs) x := by
  let l := jumpIndexBin w hN t x
  have hlo : jumpTimeBin w hN l x ≤ t := jumpTimeBin_jumpIndexBin_le w hN ht x
  have hhi : t < jumpTimeBin w hN (l + 1) x := lt_jumpTimeBin_jumpIndexBin_succ w hN t x
  let xl := binStateAtJump w hN l x
  let dt := t - jumpTimeBin w hN l x
  have hdt : 0 ≤ dt := sub_nonneg.mpr hlo
  have hdt_lt : dt < nextJumpTimeBin1 w hN xl := by
    rw [jumpTimeBin_succ] at hhi; dsimp [dt, xl]; linarith
  rw [binDyn_eq_binDyn0_of_mem_Icc w hN ht hlo hhi.le]
  let x' := binDyn0 w dt hdt xl
  change binDyn w hN s hs x' = _
  by_cases hs_lt : s < nextJumpTimeBin1 w hN x'
  · rw [binDyn_eq_binDyn0_of_le w hN hs hs_lt.le,
      binDyn0_binDyn0_of_binCursor_eq w hdt hs (binCursor_binDyn0_eq_of_lt w hN hdt hdt_lt)]
    have hts_hi : t + s ≤ jumpTimeBin w hN (l + 1) x := by
      have := nextJumpTimeBin1_binDyn0_of_lt w hN hdt hdt_lt
      rw [jumpTimeBin_succ]; dsimp [x', dt, xl] at hs_lt this ⊢; linarith
    rw [binDyn_eq_binDyn0_of_mem_Icc w hN (add_nonneg ht hs) (by linarith) hts_hi]
    congr 1; dsimp [dt]; ring
  · push Not at hs_lt
    have hm_lo := jumpTimeBin_jumpIndexBin_le w hN hs x'
    have hm_hi := lt_jumpTimeBin_jumpIndexBin_succ w hN s x'
    rcases hm_eq : jumpIndexBin w hN s x' with _ | k
    · rw [hm_eq, jumpTimeBin_succ, jumpTimeBin_zero, binStateAtJump_zero, zero_add] at hm_hi
      linarith
    · rw [hm_eq] at hm_lo hm_hi
      have hstate_eq : binStateAtJump w hN (k + 1) x' = binStateAtJump w hN (l + (k + 1)) x := by
        rw [binStateAtJump_succ_binDyn0_of_lt w hN hdt hdt_lt k, ← binStateAtJump_add]
      have htime_lo : jumpTimeBin w hN (k + 1) x' = jumpTimeBin w hN (l + (k + 1)) x - t := by
        rw [jumpTimeBin_succ_binDyn0_of_lt w hN hdt hdt_lt k, jumpTimeBin_add w hN l (k + 1) x]
        dsimp [dt, xl]; ring
      have htime_hi : jumpTimeBin w hN ((k + 1) + 1) x' =
          jumpTimeBin w hN (l + (k + 1) + 1) x - t := by
        rw [jumpTimeBin_succ_binDyn0_of_lt w hN hdt hdt_lt (k + 1), Nat.add_assoc l (k + 1) 1,
          jumpTimeBin_add w hN l (k + 1 + 1) x]
        dsimp [dt, xl]; ring
      rw [binDyn_eq_binDyn0_of_mem_Icc w hN hs hm_lo hm_hi.le,
        binDyn_eq_binDyn0_of_mem_Icc w hN (add_nonneg ht hs)
          (l := l + (k + 1)) (by linarith) (by linarith)]
      simp only [hstate_eq, htime_lo]; congr 1; ring

end BinDynamics

end Papers.arxiv_2504_00301

end
