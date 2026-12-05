module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Marc van Kreveld,
   Wouter Meulemans, Arjen Simons, "Minimizing Vertical Length in Linked Bar Charts",
   arXiv:2511.16812, https://arxiv.org/abs/2511.16812. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2511_16812.BarStacking

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generic Per-Bar Dynamic Program (`D_↓` and `D_↑`)

Provides the reusable `O((a + 1)(b + 1))` dynamic programming table `barMergeDP` for merging
`a` leftward blocks and `b` rightward blocks with arbitrary position-dependent block costs
`cL : Fin a → Fin (b + 1) → ℝ` and `cR : Fin b → Fin (a + 1) → ℝ`:

- `barMergeDP_time`: exact tick count `(a + 1) * (b + 1)`.
- `barMergeDP_ret_eq_prefix_inf`: every cell `(p, q)` equals the minimum prefix cost `D_↓(p, q)`
  over all `BarStacking p q`.
- `barMergeDP_rev_ret_eq_suffix_inf`: calling `barMergeDP` on reversed costs computes the exact
  suffix table `D_↑` over all `BarStacking rL rR`.
- `inf_filter_posL_eq`, `inf_filter_posR_eq`: pinning a single leftward or rightward block splits
  the optimal bar cost into `c(p*, k) + D_↓ + D_↑`.

Used by `ForestDL` (Lemma 3 and Theorem 1) and `TreewidthFPT` (Lemma 6).
-/

public section

open Cslib.Algorithms.Lean

namespace Papers.arxiv_2511_16812

/-! ### 1. Cost Functions for Full, Prefix, and Suffix Bar Stackings -/

/-- Total additive cost of a full bar stacking `s : BarStacking a b` under block costs `cL`, `cR`.
-/
def barMergeCost {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    (s : BarStacking a b) : ℝ :=
  (∑ i : Fin a, cL i (s.posL i)) + (∑ j : Fin b, cR j (s.posR j))

/-- Unfolding equation for `barMergeCost`. -/
lemma barMergeCost_eq {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    (s : BarStacking a b) :
    barMergeCost cL cR s = (∑ i : Fin a, cL i (s.posL i)) + (∑ j : Fin b, cR j (s.posR j)) := by
  unfold barMergeCost; rfl

/-- Cost of a lower prefix stacking `s : BarStacking p q` (`p ≤ a`, `q ≤ b`). -/
def barPrefixCost {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    (p : Fin (a + 1)) (q : Fin (b + 1)) (s : BarStacking p.val q.val) : ℝ :=
  (∑ i : Fin p.val,
      cL ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ p.isLt)⟩
        ⟨(s.posL i).val, by omega⟩) +
  (∑ j : Fin q.val,
      cR ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ q.isLt)⟩
        ⟨(s.posR j).val, by omega⟩)

/-- Evaluation formula for `barPrefixCost`. -/
lemma barPrefixCost_eq {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    (p : Fin (a + 1)) (q : Fin (b + 1)) (s : BarStacking p.val q.val) :
    barPrefixCost cL cR p q s =
      (∑ i : Fin p.val,
        cL ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ p.isLt)⟩
          ⟨(s.posL i).val, by omega⟩) +
      (∑ j : Fin q.val,
        cR ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ q.isLt)⟩
          ⟨(s.posR j).val, by omega⟩) := by
  unfold barPrefixCost; rfl

/-- Cost of an upper suffix stacking `s : BarStacking rL rR` placed above the bottom `a - rL`
leftward blocks and `b - rR` rightward blocks. -/
def barSuffixCost {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    (rL : Fin (a + 1)) (rR : Fin (b + 1)) (s : BarStacking rL.val rR.val) : ℝ :=
  (∑ i : Fin rL.val,
      cL ⟨a - rL.val + i.val, by omega⟩ ⟨b - rR.val + (s.posL i).val, by omega⟩) +
  (∑ j : Fin rR.val,
      cR ⟨b - rR.val + j.val, by omega⟩ ⟨a - rL.val + (s.posR j).val, by omega⟩)

/-- Evaluation formula for `barSuffixCost`. -/
lemma barSuffixCost_eq {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    (rL : Fin (a + 1)) (rR : Fin (b + 1)) (s : BarStacking rL.val rR.val) :
    barSuffixCost cL cR rL rR s =
      (∑ i : Fin rL.val,
        cL ⟨a - rL.val + i.val, by omega⟩ ⟨b - rR.val + (s.posL i).val, by omega⟩) +
      (∑ j : Fin rR.val,
        cR ⟨b - rR.val + j.val, by omega⟩ ⟨a - rL.val + (s.posR j).val, by omega⟩) := by
  unfold barSuffixCost; rfl

/-- Reversed leftward cost table for computing `D_↑` via `barMergeDP`. -/
def revCostL (a b : ℕ) (cL : Fin a → Fin (b + 1) → ℝ) (i : Fin a) (k : Fin (b + 1)) : ℝ :=
  cL ⟨a - 1 - i.val, by omega⟩ ⟨b - k.val, by omega⟩

/-- Reversed rightward cost table for computing `D_↑` via `barMergeDP`. -/
def revCostR (a b : ℕ) (cR : Fin b → Fin (a + 1) → ℝ) (j : Fin b) (k : Fin (a + 1)) : ℝ :=
  cR ⟨b - 1 - j.val, by omega⟩ ⟨a - k.val, by omega⟩

lemma barPrefixCost_last {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    (s : BarStacking a b) :
    barPrefixCost cL cR (Fin.last a) (Fin.last b) s = barMergeCost cL cR s := by
  unfold barPrefixCost barMergeCost
  rfl

/-! ### 2. `O((a + 1)(b + 1))` Dynamic Program in `TimeM ℕ` -/

private noncomputable def barMergeRow0 (a b : ℕ) (cR : Fin b → Fin (a + 1) → ℝ) :
    (q : ℕ) → q ≤ b → TimeM ℕ (Fin (b + 1) → ℝ)
  | 0, _ => do
    TimeM.tick 1
    pure fun _ => 0
  | q + 1, hq => do
    let row ← barMergeRow0 a b cR q (Nat.le_of_succ_le hq)
    TimeM.tick 1
    let val := row ⟨q, by omega⟩ + cR ⟨q, hq⟩ ⟨0, Nat.zero_lt_succ a⟩
    pure fun j => if j.val = q + 1 then val else row j

private noncomputable def barMergeStepRow (a b : ℕ)
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    (p : ℕ) (hp : p < a) (prevRow : Fin (b + 1) → ℝ) :
    (q : ℕ) → q ≤ b → TimeM ℕ (Fin (b + 1) → ℝ)
  | 0, _ => do
    TimeM.tick 1
    let val := prevRow ⟨0, Nat.zero_lt_succ b⟩ + cL ⟨p, hp⟩ ⟨0, Nat.zero_lt_succ b⟩
    pure fun _ => val
  | q + 1, hq => do
    let curRow ← barMergeStepRow a b cL cR p hp prevRow q (Nat.le_of_succ_le hq)
    TimeM.tick 1
    let fromL := prevRow ⟨q + 1, Nat.lt_succ_of_le hq⟩ + cL ⟨p, hp⟩ ⟨q + 1, Nat.lt_succ_of_le hq⟩
    let fromR := curRow ⟨q, by omega⟩ + cR ⟨q, hq⟩ ⟨p + 1, Nat.succ_lt_succ hp⟩
    let val := min fromL fromR
    pure fun j => if j.val = q + 1 then val else curRow j

private noncomputable def barMergeRows (a b : ℕ)
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ) :
    (p : ℕ) → p ≤ a → TimeM ℕ (Fin (a + 1) → Fin (b + 1) → ℝ)
  | 0, _ => do
    let r0 ← barMergeRow0 a b cR b le_rfl
    pure fun _ => r0
  | p + 1, hp => do
    let tbl ← barMergeRows a b cL cR p (Nat.le_of_succ_le hp)
    let rp ← barMergeStepRow a b cL cR p hp (tbl ⟨p, by omega⟩) b le_rfl
    pure fun i => if i.val = p + 1 then rp else tbl i

/-- Bottom-up `(a + 1) × (b + 1)` dynamic program computing `D(p, q)` for all `p ≤ a, q ≤ b`. -/
noncomputable def barMergeDP (a b : ℕ)
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ) :
    TimeM ℕ (Fin (a + 1) → Fin (b + 1) → ℝ) :=
  barMergeRows a b cL cR a le_rfl

private lemma barMergeRow0_time (a b : ℕ) (cR : Fin b → Fin (a + 1) → ℝ) (q : ℕ) (hq : q ≤ b) :
    (barMergeRow0 a b cR q hq).time = q + 1 := by
  induction q with
  | zero => simp [barMergeRow0]
  | succ q ih =>
    simp only [barMergeRow0, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      ih (Nat.le_of_succ_le hq)]

private lemma barMergeStepRow_time (a b : ℕ)
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    (p : ℕ) (hp : p < a) (prevRow : Fin (b + 1) → ℝ) (q : ℕ) (hq : q ≤ b) :
    (barMergeStepRow a b cL cR p hp prevRow q hq).time = q + 1 := by
  induction q with
  | zero => simp [barMergeStepRow]
  | succ q ih =>
    simp only [barMergeStepRow, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      ih (Nat.le_of_succ_le hq)]

private lemma barMergeRows_time (a b : ℕ)
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ) (p : ℕ) (hp : p ≤ a) :
    (barMergeRows a b cL cR p hp).time = (p + 1) * (b + 1) := by
  induction p with
  | zero => simp [barMergeRows, barMergeRow0_time]
  | succ p ih =>
    simp only [barMergeRows, TimeM.time_bind, TimeM.time_pure, add_zero,
      ih (Nat.le_of_succ_le hp), barMergeStepRow_time]
    ring

/-- Exact running time of `barMergeDP`: `(a + 1) * (b + 1)` ticks. -/
theorem barMergeDP_time (a b : ℕ)
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ) :
    (barMergeDP a b cL cR).time = (a + 1) * (b + 1) :=
  barMergeRows_time a b cL cR a le_rfl

private lemma barMergeRow0_ret_of_le (a b : ℕ) (cR : Fin b → Fin (a + 1) → ℝ)
    {q₁ q₂ : ℕ} (h12 : q₁ ≤ q₂) (hq₂ : q₂ ≤ b) (j : Fin (b + 1)) (hj : j.val ≤ q₁) :
    (barMergeRow0 a b cR q₂ hq₂).ret j = (barMergeRow0 a b cR q₁ (h12.trans hq₂)).ret j := by
  induction q₂ with
  | zero =>
    have : q₁ = 0 := by omega
    subst this; rfl
  | succ q ih =>
    by_cases h : q₁ = q + 1
    · subst h; rfl
    · have h1q : q₁ ≤ q := by omega
      simp only [barMergeRow0, TimeM.ret_bind, TimeM.ret_pure]
      have hne : j.val ≠ q + 1 := by omega
      rw [ite_eq_right hne]
      exact ih h1q (Nat.le_of_succ_le hq₂)

private lemma barMergeStepRow_ret_of_le (a b : ℕ)
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    (p : ℕ) (hp : p < a) (prevRow : Fin (b + 1) → ℝ)
    {q₁ q₂ : ℕ} (h12 : q₁ ≤ q₂) (hq₂ : q₂ ≤ b) (j : Fin (b + 1)) (hj : j.val ≤ q₁) :
    (barMergeStepRow a b cL cR p hp prevRow q₂ hq₂).ret j =
      (barMergeStepRow a b cL cR p hp prevRow q₁ (h12.trans hq₂)).ret j := by
  induction q₂ with
  | zero =>
    have : q₁ = 0 := by omega
    subst this; rfl
  | succ q ih =>
    by_cases h : q₁ = q + 1
    · subst h; rfl
    · have h1q : q₁ ≤ q := by omega
      simp only [barMergeStepRow, TimeM.ret_bind, TimeM.ret_pure]
      have hne : j.val ≠ q + 1 := by omega
      rw [ite_eq_right hne]
      exact ih h1q (Nat.le_of_succ_le hq₂)

private lemma barMergeRows_ret_of_le (a b : ℕ)
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    {p₁ p₂ : ℕ} (h12 : p₁ ≤ p₂) (hp₂ : p₂ ≤ a) (i : Fin (a + 1)) (hi : i.val ≤ p₁) :
    (barMergeRows a b cL cR p₂ hp₂).ret i = (barMergeRows a b cL cR p₁ (h12.trans hp₂)).ret i := by
  induction p₂ with
  | zero =>
    have : p₁ = 0 := by omega
    subst this; rfl
  | succ p ih =>
    by_cases h : p₁ = p + 1
    · subst h; rfl
    · have h1p : p₁ ≤ p := by omega
      simp only [barMergeRows, TimeM.ret_bind, TimeM.ret_pure]
      have hne : i.val ≠ p + 1 := by omega
      rw [ite_eq_right hne]
      exact ih h1p (Nat.le_of_succ_le hp₂)

private lemma barMergeDP_zero_zero (a b : ℕ)
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ) :
    (barMergeDP a b cL cR).ret ⟨0, Nat.zero_lt_succ a⟩ ⟨0, Nat.zero_lt_succ b⟩ = 0 := by
  unfold barMergeDP
  rw [barMergeRows_ret_of_le a b cL cR (Nat.zero_le a) le_rfl ⟨0, _⟩ le_rfl]
  simp only [barMergeRows, TimeM.ret_bind, TimeM.ret_pure]
  rw [barMergeRow0_ret_of_le a b cR (Nat.zero_le b) le_rfl ⟨0, _⟩ le_rfl]
  simp [barMergeRow0]

private lemma barMergeDP_zero_succ (a b : ℕ)
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    (q : ℕ) (hq : q < b) :
    (barMergeDP a b cL cR).ret ⟨0, Nat.zero_lt_succ a⟩ ⟨q + 1, Nat.succ_lt_succ hq⟩ =
      (barMergeDP a b cL cR).ret ⟨0, Nat.zero_lt_succ a⟩ ⟨q, Nat.lt_succ_of_lt hq⟩ +
        cR ⟨q, hq⟩ ⟨0, Nat.zero_lt_succ a⟩ := by
  unfold barMergeDP
  rw [barMergeRows_ret_of_le a b cL cR (Nat.zero_le a) le_rfl ⟨0, _⟩ le_rfl]
  simp only [barMergeRows, TimeM.ret_bind, TimeM.ret_pure]
  rw [barMergeRow0_ret_of_le a b cR (Nat.succ_le_of_lt hq) le_rfl ⟨q + 1, _⟩ le_rfl]
  rw [barMergeRow0_ret_of_le a b cR (Nat.le_of_lt hq) le_rfl ⟨q, _⟩ le_rfl]
  simp [barMergeRow0]

private lemma barMergeDP_succ_zero (a b : ℕ)
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    (p : ℕ) (hp : p < a) :
    (barMergeDP a b cL cR).ret ⟨p + 1, Nat.succ_lt_succ hp⟩ ⟨0, Nat.zero_lt_succ b⟩ =
      (barMergeDP a b cL cR).ret ⟨p, Nat.lt_succ_of_lt hp⟩ ⟨0, Nat.zero_lt_succ b⟩ +
        cL ⟨p, hp⟩ ⟨0, Nat.zero_lt_succ b⟩ := by
  unfold barMergeDP
  rw [barMergeRows_ret_of_le a b cL cR (Nat.succ_le_of_lt hp) le_rfl ⟨p + 1, _⟩ le_rfl]
  rw [barMergeRows_ret_of_le a b cL cR (Nat.le_of_lt hp) le_rfl ⟨p, _⟩ le_rfl]
  simp only [barMergeRows, TimeM.ret_bind, TimeM.ret_pure, ite_true]
  rw [barMergeStepRow_ret_of_le a b cL cR p hp _ (Nat.zero_le b) le_rfl ⟨0, _⟩ le_rfl]
  simp [barMergeStepRow]

private lemma barMergeDP_succ_succ (a b : ℕ)
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    (p : ℕ) (hp : p < a) (q : ℕ) (hq : q < b) :
    (barMergeDP a b cL cR).ret ⟨p + 1, Nat.succ_lt_succ hp⟩ ⟨q + 1, Nat.succ_lt_succ hq⟩ =
      min
        ((barMergeDP a b cL cR).ret ⟨p, Nat.lt_succ_of_lt hp⟩ ⟨q + 1, Nat.succ_lt_succ hq⟩ +
          cL ⟨p, hp⟩ ⟨q + 1, Nat.succ_lt_succ hq⟩)
        ((barMergeDP a b cL cR).ret ⟨p + 1, Nat.succ_lt_succ hp⟩ ⟨q, Nat.lt_succ_of_lt hq⟩ +
          cR ⟨q, hq⟩ ⟨p + 1, Nat.succ_lt_succ hp⟩) := by
  unfold barMergeDP
  rw [barMergeRows_ret_of_le a b cL cR (Nat.succ_le_of_lt hp) le_rfl ⟨p + 1, _⟩ le_rfl]
  rw [barMergeRows_ret_of_le a b cL cR (Nat.le_of_lt hp) le_rfl ⟨p, _⟩ le_rfl]
  simp only [barMergeRows, TimeM.ret_bind, TimeM.ret_pure, ite_true]
  rw [barMergeStepRow_ret_of_le a b cL cR p hp _ (Nat.succ_le_of_lt hq) le_rfl ⟨q + 1, _⟩ le_rfl]
  rw [barMergeStepRow_ret_of_le a b cL cR p hp _ (Nat.le_of_lt hq) le_rfl ⟨q, _⟩ le_rfl]
  simp [barMergeStepRow]

/-! ### 3. Exact Optimality of `D_↓` (`barPrefixCost`) and `D_↑` (`barSuffixCost`) -/

private lemma barPrefixCost_pushL {a b : ℕ}
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    {p q : ℕ} (hp : p < a) (hq : q ≤ b) (s : BarStacking p q) :
    barPrefixCost cL cR ⟨p + 1, Nat.succ_lt_succ hp⟩ ⟨q, Nat.lt_succ_of_le hq⟩ s.pushL =
      barPrefixCost cL cR ⟨p, Nat.lt_succ_of_lt hp⟩ ⟨q, Nat.lt_succ_of_le hq⟩ s +
        cL ⟨p, hp⟩ ⟨q, Nat.lt_succ_of_le hq⟩ := by
  unfold barPrefixCost
  rw [Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin p,
      cL ⟨i.castSucc.val, lt_of_lt_of_le i.castSucc.isLt (Nat.le_of_lt_succ (Nat.succ_lt_succ hp))⟩
        ⟨(s.pushL.posL i.castSucc).val, by omega⟩ =
      cL ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt hp)⟩ ⟨(s.posL i).val, by omega⟩ := by
    intro i
    congr 1
    ext
    exact s.posL_pushL_castSucc i
  have h2 :
      cL ⟨(Fin.last p).val,
          lt_of_lt_of_le (Fin.last p).isLt (Nat.le_of_lt_succ (Nat.succ_lt_succ hp))⟩
        ⟨(s.pushL.posL (Fin.last p)).val, by omega⟩ =
      cL ⟨p, hp⟩ ⟨q, Nat.lt_succ_of_le hq⟩ := by
    congr 1
    ext
    exact s.posL_pushL_last
  have h3 : ∀ j : Fin q,
      cR ⟨j.val, lt_of_lt_of_le j.isLt hq⟩ ⟨(s.pushL.posR j).val, by omega⟩ =
      cR ⟨j.val, lt_of_lt_of_le j.isLt hq⟩ ⟨(s.posR j).val, by omega⟩ := by
    intro j
    congr 1
    ext
    exact s.posR_pushL j
  simp_rw [h1, h2, h3]
  ring

private lemma barPrefixCost_pushR {a b : ℕ}
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    {p q : ℕ} (hp : p ≤ a) (hq : q < b) (s : BarStacking p q) :
    barPrefixCost cL cR ⟨p, Nat.lt_succ_of_le hp⟩ ⟨q + 1, Nat.succ_lt_succ hq⟩ s.pushR =
      barPrefixCost cL cR ⟨p, Nat.lt_succ_of_le hp⟩ ⟨q, Nat.lt_succ_of_lt hq⟩ s +
        cR ⟨q, hq⟩ ⟨p, Nat.lt_succ_of_le hp⟩ := by
  unfold barPrefixCost
  rw [Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin p,
      cL ⟨i.val, lt_of_lt_of_le i.isLt hp⟩ ⟨(s.pushR.posL i).val, by omega⟩ =
      cL ⟨i.val, lt_of_lt_of_le i.isLt hp⟩ ⟨(s.posL i).val, by omega⟩ := by
    intro i
    congr 1
    ext
    exact s.posL_pushR i
  have h2 : ∀ j : Fin q,
      cR ⟨j.castSucc.val, lt_of_lt_of_le j.castSucc.isLt (Nat.le_of_lt_succ (Nat.succ_lt_succ hq))⟩
        ⟨(s.pushR.posR j.castSucc).val, by omega⟩ =
      cR ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt hq)⟩ ⟨(s.posR j).val, by omega⟩ := by
    intro j
    congr 1
    ext
    exact s.posR_pushR_castSucc j
  have h3 :
      cR ⟨(Fin.last q).val,
          lt_of_lt_of_le (Fin.last q).isLt (Nat.le_of_lt_succ (Nat.succ_lt_succ hq))⟩
        ⟨(s.pushR.posR (Fin.last q)).val, by omega⟩ =
      cR ⟨q, hq⟩ ⟨p, Nat.lt_succ_of_le hp⟩ := by
    congr 1
    ext
    exact s.posR_pushR_last
  simp_rw [h1, h2, h3]
  ring

/-- Every cell `(p, q)` of `barMergeDP` equals the exact minimum prefix cost `D_↓(p, q)`. -/
theorem barMergeDP_ret_eq_prefix_inf (a b : ℕ)
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    (p : Fin (a + 1)) (q : Fin (b + 1)) :
    (barMergeDP a b cL cR).ret p q =
      Finset.inf' Finset.univ Finset.univ_nonempty (barPrefixCost cL cR p q) := by
  rcases p with ⟨p, hp⟩
  rcases q with ⟨q, hq⟩
  induction p generalizing q with
  | zero =>
    induction q with
    | zero =>
      rw [barMergeDP_zero_zero]
      apply le_antisymm
      · exact Finset.le_inf' _ _ fun s _ => by simp [barPrefixCost]
      · exact (Finset.inf'_le (barPrefixCost cL cR ⟨0, hp⟩ ⟨0, hq⟩)
          (Finset.mem_univ default)).trans (by simp [barPrefixCost])
    | succ q ihq =>
      have hqb : q < b := Nat.lt_of_succ_lt_succ hq
      rw [barMergeDP_zero_succ a b cL cR q hqb, ihq (Nat.lt_succ_of_lt hqb)]
      apply le_antisymm
      · refine Finset.le_inf' _ _ fun s _ => ?_
        obtain ⟨s', rfl⟩ := BarStacking.eq_pushR_of_left_zero s
        rw [barPrefixCost_pushR cL cR (Nat.zero_le a) hqb s']
        have hle := Finset.inf'_le (barPrefixCost cL cR ⟨0, hp⟩ ⟨q, Nat.lt_succ_of_lt hqb⟩)
          (Finset.mem_univ s')
        linarith
      · obtain ⟨s', _, hs'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (barPrefixCost cL cR ⟨0, hp⟩ ⟨q, Nat.lt_succ_of_lt hqb⟩)
        rw [hs', ← barPrefixCost_pushR cL cR (Nat.zero_le a) hqb s']
        exact Finset.inf'_le _ (Finset.mem_univ s'.pushR)
  | succ p ihp =>
    have hpa : p < a := Nat.lt_of_succ_lt_succ hp
    induction q with
    | zero =>
      rw [barMergeDP_succ_zero a b cL cR p hpa, ihp (Nat.lt_succ_of_lt hpa) 0 hq]
      apply le_antisymm
      · refine Finset.le_inf' _ _ fun s _ => ?_
        obtain ⟨s', rfl⟩ := BarStacking.eq_pushL_of_right_zero s
        rw [barPrefixCost_pushL cL cR hpa (Nat.zero_le b) s']
        have hle := Finset.inf'_le (barPrefixCost cL cR ⟨p, Nat.lt_succ_of_lt hpa⟩ ⟨0, hq⟩)
          (Finset.mem_univ s')
        linarith
      · obtain ⟨s', _, hs'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (barPrefixCost cL cR ⟨p, Nat.lt_succ_of_lt hpa⟩ ⟨0, hq⟩)
        rw [hs', ← barPrefixCost_pushL cL cR hpa (Nat.zero_le b) s']
        exact Finset.inf'_le _ (Finset.mem_univ s'.pushL)
    | succ q ihq =>
      have hqb : q < b := Nat.lt_of_succ_lt_succ hq
      rw [barMergeDP_succ_succ a b cL cR p hpa q hqb,
        ihp (Nat.lt_succ_of_lt hpa) (q + 1) hq, ihq (Nat.lt_succ_of_lt hqb)]
      apply le_antisymm
      · refine Finset.le_inf' _ _ fun s _ => ?_
        rcases BarStacking.eq_pushL_or_pushR_succ s with ⟨s', rfl⟩ | ⟨s', rfl⟩
        · rw [barPrefixCost_pushL cL cR hpa (Nat.succ_le_of_lt hqb) s']
          have hle := Finset.inf'_le (barPrefixCost cL cR ⟨p, Nat.lt_succ_of_lt hpa⟩ ⟨q + 1, hq⟩)
            (Finset.mem_univ s')
          exact (min_le_left _ _).trans (by linarith)
        · rw [barPrefixCost_pushR cL cR (Nat.succ_le_of_lt hpa) hqb s']
          have hle := Finset.inf'_le (barPrefixCost cL cR ⟨p + 1, hp⟩ ⟨q, Nat.lt_succ_of_lt hqb⟩)
            (Finset.mem_univ s')
          exact (min_le_right _ _).trans (by linarith)
      · refine le_min ?_ ?_
        · obtain ⟨s', _, hs'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
            (barPrefixCost cL cR ⟨p, Nat.lt_succ_of_lt hpa⟩ ⟨q + 1, hq⟩)
          rw [hs', ← barPrefixCost_pushL cL cR hpa (Nat.succ_le_of_lt hqb) s']
          exact Finset.inf'_le _ (Finset.mem_univ s'.pushL)
        · obtain ⟨s', _, hs'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
            (barPrefixCost cL cR ⟨p + 1, hp⟩ ⟨q, Nat.lt_succ_of_lt hqb⟩)
          rw [hs', ← barPrefixCost_pushR cL cR (Nat.succ_le_of_lt hpa) hqb s']
          exact Finset.inf'_le _ (Finset.mem_univ s'.pushR)

/-- The top-right corner `(a, b)` of `barMergeDP` equals the exact optimal full-bar cost. -/
theorem barMergeDP_ret_last_eq_inf (a b : ℕ)
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ) :
    (barMergeDP a b cL cR).ret (Fin.last a) (Fin.last b) =
      Finset.inf' Finset.univ Finset.univ_nonempty (barMergeCost cL cR) := by
  rw [barMergeDP_ret_eq_prefix_inf]
  congr 1

private lemma eq_consL_or_consR {a b : ℕ} (s : BarStacking (a + 1) (b + 1)) :
    (∃ s' : BarStacking a (b + 1), s = s'.consL) ∨
    (∃ s' : BarStacking (a + 1) b, s = s'.consR) := by
  cases hm : s.moves with
  | nil =>
    have hlen := s.length_moves
    rw [hm, List.length_nil] at hlen
    omega
  | cons x t =>
    cases x
    · left
      have hcf := s.count_false
      have hct := s.count_true
      rw [hm, List.count_cons_self] at hcf
      rw [hm, List.count_cons] at hct
      simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero] at hct
      let s' : BarStacking a (b + 1) := ⟨t, by omega, hct⟩
      exact ⟨s', BarStacking.ext (hm.trans s'.moves_consL.symm)⟩
    · right
      have hcf := s.count_false
      have hct := s.count_true
      rw [hm, List.count_cons] at hcf
      simp only [beq_iff_eq, Bool.true_eq_false, ↓reduceIte, add_zero] at hcf
      rw [hm, List.count_cons_self] at hct
      let s' : BarStacking (a + 1) b := ⟨t, hcf, by omega⟩
      exact ⟨s', BarStacking.ext (hm.trans s'.moves_consR.symm)⟩

private lemma eq_consL_of_right_zero {a : ℕ} (s : BarStacking (a + 1) 0) :
    ∃ s' : BarStacking a 0, s = s'.consL := by
  cases hm : s.moves with
  | nil =>
    have hlen := s.length_moves
    rw [hm, List.length_nil] at hlen
    omega
  | cons x t =>
    cases x
    · have hcf := s.count_false
      have hct := s.count_true
      rw [hm, List.count_cons_self] at hcf
      rw [hm, List.count_cons] at hct
      simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero] at hct
      let s' : BarStacking a 0 := ⟨t, by omega, hct⟩
      exact ⟨s', BarStacking.ext (hm.trans s'.moves_consL.symm)⟩
    · have hct := s.count_true
      rw [hm, List.count_cons_self] at hct
      omega

private lemma eq_consR_of_left_zero {b : ℕ} (s : BarStacking 0 (b + 1)) :
    ∃ s' : BarStacking 0 b, s = s'.consR := by
  cases hm : s.moves with
  | nil =>
    have hlen := s.length_moves
    rw [hm, List.length_nil] at hlen
    omega
  | cons x t =>
    cases x
    · have hcf := s.count_false
      rw [hm, List.count_cons_self] at hcf
      omega
    · have hcf := s.count_false
      have hct := s.count_true
      rw [hm, List.count_cons] at hcf
      simp only [beq_iff_eq, Bool.true_eq_false, ↓reduceIte, add_zero] at hcf
      rw [hm, List.count_cons_self] at hct
      let s' : BarStacking 0 b := ⟨t, hcf, by omega⟩
      exact ⟨s', BarStacking.ext (hm.trans s'.moves_consR.symm)⟩

private lemma barSuffixCost_consL {a b : ℕ}
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    {rL rR : ℕ} (hL : rL < a) (hR : rR ≤ b) (s : BarStacking rL rR) :
    barSuffixCost cL cR ⟨rL + 1, Nat.succ_lt_succ hL⟩ ⟨rR, Nat.lt_succ_of_le hR⟩ s.consL =
      barSuffixCost cL cR ⟨rL, Nat.lt_succ_of_lt hL⟩ ⟨rR, Nat.lt_succ_of_le hR⟩ s +
        revCostL a b cL ⟨rL, hL⟩ ⟨rR, Nat.lt_succ_of_le hR⟩ := by
  unfold barSuffixCost revCostL
  rw [Fin.sum_univ_succ]
  have h0 :
      cL ⟨a - (rL + 1) + (0 : Fin (rL + 1)).val, by omega⟩
        ⟨b - rR + (s.consL.posL 0).val, by omega⟩ =
      cL ⟨a - 1 - rL, by omega⟩ ⟨b - rR, by omega⟩ := by
    congr 1
    · ext; simp only [Fin.val_zero]; omega
    · ext; dsimp only; rw [s.posL_consL_zero]; omega
  have h1 : ∀ i : Fin rL,
      cL ⟨a - (rL + 1) + i.succ.val, by omega⟩ ⟨b - rR + (s.consL.posL i.succ).val, by omega⟩ =
      cL ⟨a - rL + i.val, by omega⟩ ⟨b - rR + (s.posL i).val, by omega⟩ := by
    intro i
    congr 1
    · ext; simp only [Fin.val_succ]; omega
    · ext; dsimp only; rw [s.posL_consL_succ i]
  have h2 : ∀ j : Fin rR,
      cR ⟨b - rR + j.val, by omega⟩ ⟨a - (rL + 1) + (s.consL.posR j).val, by omega⟩ =
      cR ⟨b - rR + j.val, by omega⟩ ⟨a - rL + (s.posR j).val, by omega⟩ := by
    intro j
    congr 1
    ext
    dsimp only
    rw [s.posR_consL j]
    omega
  rw [h0]
  simp_rw [h1, h2]
  ring

private lemma barSuffixCost_consR {a b : ℕ}
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    {rL rR : ℕ} (hL : rL ≤ a) (hR : rR < b) (s : BarStacking rL rR) :
    barSuffixCost cL cR ⟨rL, Nat.lt_succ_of_le hL⟩ ⟨rR + 1, Nat.succ_lt_succ hR⟩ s.consR =
      barSuffixCost cL cR ⟨rL, Nat.lt_succ_of_le hL⟩ ⟨rR, Nat.lt_succ_of_lt hR⟩ s +
        revCostR a b cR ⟨rR, hR⟩ ⟨rL, Nat.lt_succ_of_le hL⟩ := by
  unfold barSuffixCost revCostR
  rw [Fin.sum_univ_succ]
  have h0 :
      cR ⟨b - (rR + 1) + (0 : Fin (rR + 1)).val, by omega⟩
        ⟨a - rL + (s.consR.posR 0).val, by omega⟩ =
      cR ⟨b - 1 - rR, by omega⟩ ⟨a - rL, by omega⟩ := by
    congr 1
    · ext; simp only [Fin.val_zero]; omega
    · ext; dsimp only; rw [s.posR_consR_zero]; omega
  have h1 : ∀ j : Fin rR,
      cR ⟨b - (rR + 1) + j.succ.val, by omega⟩ ⟨a - rL + (s.consR.posR j.succ).val, by omega⟩ =
      cR ⟨b - rR + j.val, by omega⟩ ⟨a - rL + (s.posR j).val, by omega⟩ := by
    intro j
    congr 1
    · ext; simp only [Fin.val_succ]; omega
    · ext; dsimp only; rw [s.posR_consR_succ j]
  have h2 : ∀ i : Fin rL,
      cL ⟨a - rL + i.val, by omega⟩ ⟨b - (rR + 1) + (s.consR.posL i).val, by omega⟩ =
      cL ⟨a - rL + i.val, by omega⟩ ⟨b - rR + (s.posL i).val, by omega⟩ := by
    intro i
    congr 1
    ext
    dsimp only
    rw [s.posL_consR i]
    omega
  rw [h0]
  simp_rw [h1, h2]
  ring

/-- Running `barMergeDP` on reversed costs computes the exact suffix minimum table `D_↑`. -/
theorem barMergeDP_rev_ret_eq_suffix_inf (a b : ℕ)
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    (rL : Fin (a + 1)) (rR : Fin (b + 1)) :
    (barMergeDP a b (revCostL a b cL) (revCostR a b cR)).ret rL rR =
      Finset.inf' Finset.univ Finset.univ_nonempty (barSuffixCost cL cR rL rR) := by
  rcases rL with ⟨rL, hL⟩
  rcases rR with ⟨rR, hR⟩
  induction rL generalizing rR with
  | zero =>
    induction rR with
    | zero =>
      rw [barMergeDP_zero_zero]
      apply le_antisymm
      · exact Finset.le_inf' _ _ fun s _ => by simp [barSuffixCost]
      · exact (Finset.inf'_le (barSuffixCost cL cR ⟨0, hL⟩ ⟨0, hR⟩)
          (Finset.mem_univ default)).trans (by simp [barSuffixCost])
    | succ rR ihR =>
      have hRb : rR < b := Nat.lt_of_succ_lt_succ hR
      rw [barMergeDP_zero_succ a b _ _ rR hRb, ihR (Nat.lt_succ_of_lt hRb)]
      apply le_antisymm
      · refine Finset.le_inf' _ _ fun s _ => ?_
        obtain ⟨s', rfl⟩ := eq_consR_of_left_zero s
        rw [barSuffixCost_consR cL cR (Nat.zero_le a) hRb s']
        have hle := Finset.inf'_le (barSuffixCost cL cR ⟨0, hL⟩ ⟨rR, Nat.lt_succ_of_lt hRb⟩)
          (Finset.mem_univ s')
        linarith
      · obtain ⟨s', _, hs'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (barSuffixCost cL cR ⟨0, hL⟩ ⟨rR, Nat.lt_succ_of_lt hRb⟩)
        rw [hs', ← barSuffixCost_consR cL cR (Nat.zero_le a) hRb s']
        exact Finset.inf'_le _ (Finset.mem_univ s'.consR)
  | succ rL ihL =>
    have hLa : rL < a := Nat.lt_of_succ_lt_succ hL
    induction rR with
    | zero =>
      rw [barMergeDP_succ_zero a b _ _ rL hLa, ihL (Nat.lt_succ_of_lt hLa) 0 hR]
      apply le_antisymm
      · refine Finset.le_inf' _ _ fun s _ => ?_
        obtain ⟨s', rfl⟩ := eq_consL_of_right_zero s
        rw [barSuffixCost_consL cL cR hLa (Nat.zero_le b) s']
        have hle := Finset.inf'_le (barSuffixCost cL cR ⟨rL, Nat.lt_succ_of_lt hLa⟩ ⟨0, hR⟩)
          (Finset.mem_univ s')
        linarith
      · obtain ⟨s', _, hs'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (barSuffixCost cL cR ⟨rL, Nat.lt_succ_of_lt hLa⟩ ⟨0, hR⟩)
        rw [hs', ← barSuffixCost_consL cL cR hLa (Nat.zero_le b) s']
        exact Finset.inf'_le _ (Finset.mem_univ s'.consL)
    | succ rR ihR =>
      have hRb : rR < b := Nat.lt_of_succ_lt_succ hR
      rw [barMergeDP_succ_succ a b _ _ rL hLa rR hRb,
        ihL (Nat.lt_succ_of_lt hLa) (rR + 1) hR, ihR (Nat.lt_succ_of_lt hRb)]
      apply le_antisymm
      · refine Finset.le_inf' _ _ fun s _ => ?_
        rcases eq_consL_or_consR s with ⟨s', rfl⟩ | ⟨s', rfl⟩
        · rw [barSuffixCost_consL cL cR hLa (Nat.succ_le_of_lt hRb) s']
          have hle := Finset.inf'_le (barSuffixCost cL cR ⟨rL, Nat.lt_succ_of_lt hLa⟩ ⟨rR + 1, hR⟩)
            (Finset.mem_univ s')
          exact (min_le_left _ _).trans (by linarith)
        · rw [barSuffixCost_consR cL cR (Nat.succ_le_of_lt hLa) hRb s']
          have hle := Finset.inf'_le (barSuffixCost cL cR ⟨rL + 1, hL⟩ ⟨rR, Nat.lt_succ_of_lt hRb⟩)
            (Finset.mem_univ s')
          exact (min_le_right _ _).trans (by linarith)
      · refine le_min ?_ ?_
        · obtain ⟨s', _, hs'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
            (barSuffixCost cL cR ⟨rL, Nat.lt_succ_of_lt hLa⟩ ⟨rR + 1, hR⟩)
          rw [hs', ← barSuffixCost_consL cL cR hLa (Nat.succ_le_of_lt hRb) s']
          exact Finset.inf'_le _ (Finset.mem_univ s'.consL)
        · obtain ⟨s', _, hs'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
            (barSuffixCost cL cR ⟨rL + 1, hL⟩ ⟨rR, Nat.lt_succ_of_lt hRb⟩)
          rw [hs', ← barSuffixCost_consR cL cR (Nat.succ_le_of_lt hLa) hRb s']
          exact Finset.inf'_le _ (Finset.mem_univ s'.consR)

/-! ### 4. Pinning Splitting Identities (`P(B, k) = D_↓ + D_↑`) -/

private lemma sum_fin_split_at {a : ℕ} (f : Fin a → ℝ) (p : Fin a) :
    ∑ i : Fin a, f i =
      (∑ i : Fin p.val, f ⟨i.val, lt_trans i.isLt p.isLt⟩) +
      f p +
      (∑ i : Fin (a - p.val - 1), f ⟨p.val + 1 + i.val, by omega⟩) := by
  have hpart : (Finset.univ : Finset (Fin a)) =
      (Finset.univ.filter fun i : Fin a => i.val < p.val) ∪
      ({p} ∪ (Finset.univ.filter fun i : Fin a => p.val < i.val)) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      true_and, true_iff]
    rcases lt_trichotomy i.val p.val with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr h)
  have hd1 : Disjoint (Finset.univ.filter fun i : Fin a => i.val < p.val)
      ({p} ∪ (Finset.univ.filter fun i : Fin a => p.val < i.val)) := by
    rw [Finset.disjoint_left]
    intro i hi h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton] at hi h2
    rcases h2 with rfl | h2 <;> omega
  have hd2 : Disjoint ({p} : Finset (Fin a))
      (Finset.univ.filter fun i : Fin a => p.val < i.val) := by
    rw [Finset.disjoint_left]
    intro i hi h2
    simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hi h2
    subst hi; omega
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, ← add_assoc]
  congr 1
  · congr 1
    refine (Finset.sum_bij (fun (i : Fin p.val) _ => (⟨i.val, lt_trans i.isLt p.isLt⟩ : Fin a))
      (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun x hx => ⟨⟨x.val, (Finset.mem_filter.1 hx).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).symm
  · refine (Finset.sum_bij
      (fun (i : Fin (a - p.val - 1)) _ => (⟨p.val + 1 + i.val, by omega⟩ : Fin a))
      (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun x hx => ⟨⟨x.val - p.val - 1, by have := (Finset.mem_filter.1 hx).2; omega⟩,
        Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.1 hx).2; dsimp; omega)⟩)
      (fun _ _ => rfl)).symm

private lemma sum_fin_split_cut {b : ℕ} (f : Fin b → ℝ) (k : Fin (b + 1)) :
    ∑ j : Fin b, f j =
      (∑ j : Fin k.val, f ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩) +
      (∑ j : Fin (b - k.val), f ⟨k.val + j.val, by omega⟩) := by
  have hpart : (Finset.univ : Finset (Fin b)) =
      (Finset.univ.filter fun j : Fin b => j.val < k.val) ∪
      (Finset.univ.filter fun j : Fin b => k.val ≤ j.val) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hd : Disjoint (Finset.univ.filter fun j : Fin b => j.val < k.val)
      (Finset.univ.filter fun j : Fin b => k.val ≤ j.val) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hpart, Finset.sum_union hd]
  congr 1
  · refine (Finset.sum_bij
      (fun (j : Fin k.val) _ => (⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩ : Fin b))
      (fun j _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun x hx => ⟨⟨x.val, (Finset.mem_filter.1 hx).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).symm
  · refine (Finset.sum_bij
      (fun (j : Fin (b - k.val)) _ => (⟨k.val + j.val, by omega⟩ : Fin b))
      (fun j _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun x hx => ⟨⟨x.val - k.val, by have := (Finset.mem_filter.1 hx).2; omega⟩,
        Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.1 hx).2; dsimp; omega)⟩)
      (fun _ _ => rfl)).symm

/-- Exact additive decomposition of `barMergeCost` under `BarStacking.glueAtLeft`. -/
theorem barMergeCost_glueAtLeft {a b : ℕ}
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    (p : Fin a) (k : Fin (b + 1))
    (s₁ : BarStacking p.val k.val)
    (s₂ : BarStacking (a - p.val - 1) (b - k.val)) :
    barMergeCost cL cR (BarStacking.glueAtLeft p k s₁ s₂) =
      cL p k +
      barPrefixCost cL cR p.castSucc k s₁ +
      barSuffixCost cL cR ⟨a - p.val - 1, by omega⟩ ⟨b - k.val, by omega⟩ s₂ := by
  unfold barMergeCost barPrefixCost barSuffixCost
  rw [sum_fin_split_at (fun i => cL i ((BarStacking.glueAtLeft p k s₁ s₂).posL i)) p]
  rw [sum_fin_split_cut (fun j => cR j ((BarStacking.glueAtLeft p k s₁ s₂).posR j)) k]
  rw [BarStacking.posL_glueAtLeft_self]
  have hL1 : ∀ i : Fin p.val,
      cL ⟨i.val, lt_trans i.isLt p.isLt⟩
        ((BarStacking.glueAtLeft p k s₁ s₂).posL ⟨i.val, lt_trans i.isLt p.isLt⟩) =
      cL ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ p.castSucc.isLt)⟩
        ⟨(s₁.posL i).val, by omega⟩ := by
    intro i
    congr 1
    ext
    exact BarStacking.posL_glueAtLeft_lt p k s₁ s₂ ⟨i.val, lt_trans i.isLt p.isLt⟩ i.isLt
  have hL2 : ∀ i : Fin (a - p.val - 1),
      cL ⟨p.val + 1 + i.val, by omega⟩
        ((BarStacking.glueAtLeft p k s₁ s₂).posL ⟨p.val + 1 + i.val, by omega⟩) =
      cL ⟨a - (a - p.val - 1) + i.val, by omega⟩
        ⟨b - (b - k.val) + (s₂.posL i).val, by omega⟩ := by
    intro i
    congr 1
    · ext; dsimp only; omega
    · ext
      dsimp only
      rw [BarStacking.posL_glueAtLeft_gt p k s₁ s₂ ⟨p.val + 1 + i.val, by omega⟩ (by dsimp; omega)]
      have hidx : (⟨p.val + 1 + i.val - p.val - 1, by omega⟩ : Fin (a - p.val - 1)) = i := by
        ext; dsimp only; omega
      rw [hidx]
      omega
  have hR1 : ∀ j : Fin k.val,
      cR ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩
        ((BarStacking.glueAtLeft p k s₁ s₂).posR
          ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩) =
      cR ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩
        ⟨(s₁.posR j).val, by omega⟩ := by
    intro j
    congr 1
    ext
    exact BarStacking.posR_glueAtLeft_lt p k s₁ s₂ _ j.isLt
  have hR2 : ∀ j : Fin (b - k.val),
      cR ⟨k.val + j.val, by omega⟩
        ((BarStacking.glueAtLeft p k s₁ s₂).posR ⟨k.val + j.val, by omega⟩) =
      cR ⟨b - (b - k.val) + j.val, by omega⟩
        ⟨a - (a - p.val - 1) + (s₂.posR j).val, by omega⟩ := by
    intro j
    congr 1
    · ext; dsimp only; omega
    · ext
      dsimp only
      rw [BarStacking.posR_glueAtLeft_ge p k s₁ s₂ ⟨k.val + j.val, by omega⟩ (by dsimp; omega)]
      have hidx : (⟨k.val + j.val - k.val, by omega⟩ : Fin (b - k.val)) = j := by
        ext; dsimp only; omega
      rw [hidx]
      omega
  simp_rw [hL1, hL2, hR1, hR2]
  simp only [Fin.val_castSucc]
  ring

/-- Exact additive decomposition of `barMergeCost` under `BarStacking.glueAtRight`. -/
theorem barMergeCost_glueAtRight {a b : ℕ}
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    (q : Fin b) (k : Fin (a + 1))
    (s₁ : BarStacking k.val q.val)
    (s₂ : BarStacking (a - k.val) (b - q.val - 1)) :
    barMergeCost cL cR (BarStacking.glueAtRight q k s₁ s₂) =
      cR q k +
      barPrefixCost cL cR k q.castSucc s₁ +
      barSuffixCost cL cR ⟨a - k.val, by omega⟩ ⟨b - q.val - 1, by omega⟩ s₂ := by
  unfold barMergeCost barPrefixCost barSuffixCost
  rw [sum_fin_split_cut (fun i => cL i ((BarStacking.glueAtRight q k s₁ s₂).posL i)) k]
  rw [sum_fin_split_at (fun j => cR j ((BarStacking.glueAtRight q k s₁ s₂).posR j)) q]
  rw [BarStacking.posR_glueAtRight_self]
  have hL1 : ∀ i : Fin k.val,
      cL ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ k.isLt)⟩
        ((BarStacking.glueAtRight q k s₁ s₂).posL
          ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ k.isLt)⟩) =
      cL ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ k.isLt)⟩
        ⟨(s₁.posL i).val, by omega⟩ := by
    intro i
    congr 1
    ext
    exact BarStacking.posL_glueAtRight_lt q k s₁ s₂ _ i.isLt
  have hL2 : ∀ i : Fin (a - k.val),
      cL ⟨k.val + i.val, by omega⟩
        ((BarStacking.glueAtRight q k s₁ s₂).posL ⟨k.val + i.val, by omega⟩) =
      cL ⟨a - (a - k.val) + i.val, by omega⟩
        ⟨b - (b - q.val - 1) + (s₂.posL i).val, by omega⟩ := by
    intro i
    congr 1
    · ext; dsimp only; omega
    · ext
      dsimp only
      rw [BarStacking.posL_glueAtRight_ge q k s₁ s₂ ⟨k.val + i.val, by omega⟩ (by dsimp; omega)]
      have hidx : (⟨k.val + i.val - k.val, by omega⟩ : Fin (a - k.val)) = i := by
        ext; dsimp only; omega
      rw [hidx]
      omega
  have hR1 : ∀ j : Fin q.val,
      cR ⟨j.val, lt_trans j.isLt q.isLt⟩
        ((BarStacking.glueAtRight q k s₁ s₂).posR ⟨j.val, lt_trans j.isLt q.isLt⟩) =
      cR ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ q.castSucc.isLt)⟩
        ⟨(s₁.posR j).val, by omega⟩ := by
    intro j
    congr 1
    ext
    exact BarStacking.posR_glueAtRight_lt q k s₁ s₂ ⟨j.val, lt_trans j.isLt q.isLt⟩ j.isLt
  have hR2 : ∀ j : Fin (b - q.val - 1),
      cR ⟨q.val + 1 + j.val, by omega⟩
        ((BarStacking.glueAtRight q k s₁ s₂).posR ⟨q.val + 1 + j.val, by omega⟩) =
      cR ⟨b - (b - q.val - 1) + j.val, by omega⟩
        ⟨a - (a - k.val) + (s₂.posR j).val, by omega⟩ := by
    intro j
    congr 1
    · ext; dsimp only; omega
    · ext
      dsimp only
      rw [BarStacking.posR_glueAtRight_gt q k s₁ s₂ ⟨q.val + 1 + j.val, by omega⟩
        (by dsimp; omega)]
      have hidx : (⟨q.val + 1 + j.val - q.val - 1, by omega⟩ : Fin (b - q.val - 1)) = j := by
        ext; dsimp only; omega
      rw [hidx]
      omega
  simp_rw [hL1, hL2, hR1, hR2]
  simp only [Fin.val_castSucc]
  ring

/-- Nonemptiness of the set of bar stackings pinning leftward block `p` at position `k`. -/
lemma filter_posL_nonempty {a b : ℕ} (p : Fin a) (k : Fin (b + 1)) :
    (Finset.univ.filter fun s : BarStacking a b => s.posL p = k).Nonempty :=
  ⟨BarStacking.glueAtLeft p k default default,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, BarStacking.posL_glueAtLeft_self p k _ _⟩⟩

/-- Nonemptiness of the set of bar stackings pinning rightward block `q` at position `k`. -/
lemma filter_posR_nonempty {a b : ℕ} (q : Fin b) (k : Fin (a + 1)) :
    (Finset.univ.filter fun s : BarStacking a b => s.posR q = k).Nonempty :=
  ⟨BarStacking.glueAtRight q k default default,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, BarStacking.posR_glueAtRight_self q k _ _⟩⟩

/-- Pinning leftward block `p` at position `k` splits the optimal cost into `cL p k + D_↓ + D_↑`. -/
theorem inf_filter_posL_eq {a b : ℕ}
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    (p : Fin a) (k : Fin (b + 1)) :
    Finset.inf' (Finset.univ.filter fun s : BarStacking a b => s.posL p = k)
      (filter_posL_nonempty p k) (barMergeCost cL cR) =
      cL p k +
      (barMergeDP a b cL cR).ret p.castSucc k +
      (barMergeDP a b (revCostL a b cL) (revCostR a b cR)).ret
        ⟨a - p.val - 1, by omega⟩ ⟨b - k.val, by omega⟩ := by
  rw [barMergeDP_ret_eq_prefix_inf, barMergeDP_rev_ret_eq_suffix_inf]
  apply le_antisymm
  · obtain ⟨s₁, _, hs₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (barPrefixCost cL cR p.castSucc k)
    obtain ⟨s₂, _, hs₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (barSuffixCost cL cR ⟨a - p.val - 1, by omega⟩ ⟨b - k.val, by omega⟩)
    rw [hs₁, hs₂, ← barMergeCost_glueAtLeft cL cR p k s₁ s₂]
    exact Finset.inf'_le (barMergeCost cL cR)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, BarStacking.posL_glueAtLeft_self p k s₁ s₂⟩)
  · refine Finset.le_inf' _ _ fun s hs => ?_
    have hk : s.posL p = k := (Finset.mem_filter.1 hs).2
    obtain ⟨s₁, s₂, hmoves⟩ := s.exists_split_at_left p
    let s₁' : BarStacking p.val k.val := ⟨s₁.moves, s₁.count_false, hk ▸ s₁.count_true⟩
    let s₂' : BarStacking (a - p.val - 1) (b - k.val) :=
      ⟨s₂.moves, s₂.count_false, hk ▸ s₂.count_true⟩
    have hseq : s = BarStacking.glueAtLeft p k s₁' s₂' :=
      BarStacking.ext (hmoves.trans (BarStacking.moves_glueAtLeft p k s₁' s₂').symm)
    rw [hseq, barMergeCost_glueAtLeft]
    have h1 := Finset.inf'_le (barPrefixCost cL cR p.castSucc k) (Finset.mem_univ s₁')
    have h2 := Finset.inf'_le
      (barSuffixCost cL cR ⟨a - p.val - 1, by omega⟩ ⟨b - k.val, by omega⟩) (Finset.mem_univ s₂')
    linarith

/-- Pinning rightward block `q` at position `k` splits the optimal cost into `cR q k + D_↓ + D_↑`.
-/
theorem inf_filter_posR_eq {a b : ℕ}
    (cL : Fin a → Fin (b + 1) → ℝ) (cR : Fin b → Fin (a + 1) → ℝ)
    (q : Fin b) (k : Fin (a + 1)) :
    Finset.inf' (Finset.univ.filter fun s : BarStacking a b => s.posR q = k)
      (filter_posR_nonempty q k) (barMergeCost cL cR) =
      cR q k +
      (barMergeDP a b cL cR).ret k q.castSucc +
      (barMergeDP a b (revCostL a b cL) (revCostR a b cR)).ret
        ⟨a - k.val, by omega⟩ ⟨b - q.val - 1, by omega⟩ := by
  rw [barMergeDP_ret_eq_prefix_inf, barMergeDP_rev_ret_eq_suffix_inf]
  apply le_antisymm
  · obtain ⟨s₁, _, hs₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (barPrefixCost cL cR k q.castSucc)
    obtain ⟨s₂, _, hs₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (barSuffixCost cL cR ⟨a - k.val, by omega⟩ ⟨b - q.val - 1, by omega⟩)
    rw [hs₁, hs₂, ← barMergeCost_glueAtRight cL cR q k s₁ s₂]
    exact Finset.inf'_le (barMergeCost cL cR)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, BarStacking.posR_glueAtRight_self q k s₁ s₂⟩)
  · refine Finset.le_inf' _ _ fun s hs => ?_
    have hk : s.posR q = k := (Finset.mem_filter.1 hs).2
    obtain ⟨s₁, s₂, hmoves⟩ := s.exists_split_at_right q
    let s₁' : BarStacking k.val q.val := ⟨s₁.moves, hk ▸ s₁.count_false, s₁.count_true⟩
    let s₂' : BarStacking (a - k.val) (b - q.val - 1) :=
      ⟨s₂.moves, hk ▸ s₂.count_false, s₂.count_true⟩
    have hseq : s = BarStacking.glueAtRight q k s₁' s₂' :=
      BarStacking.ext (hmoves.trans (BarStacking.moves_glueAtRight q k s₁' s₂').symm)
    rw [hseq, barMergeCost_glueAtRight]
    have h1 := Finset.inf'_le (barPrefixCost cL cR k q.castSucc) (Finset.mem_univ s₁')
    have h2 := Finset.inf'_le
      (barSuffixCost cL cR ⟨a - k.val, by omega⟩ ⟨b - q.val - 1, by omega⟩) (Finset.mem_univ s₂')
    linarith

end Papers.arxiv_2511_16812
