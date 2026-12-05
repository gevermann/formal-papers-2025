module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. C. Papadopoulos, "Southwest
   Tree: A Low-Memory Data Structure for Partial Accumulations by Non-Commutative Invertible
   Operations", arXiv:2502.01603, https://arxiv.org/abs/2502.01603. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.DataStructure.StateTransition.Resource
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2502_01603.Correctness

/-!
# Southwest Tree: Time Complexity, Space Complexity, Ongoing Example, and Non-Commutative Witnesses

This module formalizes Section 5 (Complexity Comparison, `main.tex:467-492`) and the concrete
examples/witnesses from Sections 1 and 3 (`main.tex:114, 154, 162-178, 192-198, 211-218, 354`) of
Nicholas J. C. Papadopoulos, *Southwest Tree: A Low-Memory Data Structure for Partial Accumulations
by Non-Commutative Invertible Operations* (`arXiv:2502.01603`):

* **Timed Algorithms (`Cslib.Algorithms.Lean.TimeM ℕ`)**: `buildM`, `accumulate0M`, `accumulateM`,
  `update0M`, `updateM` instrument exact recursive call counts while returning identical results to
  `build`, `accumulate0`, `accumulate`, `update0`, and `update`.
* **Section 5.1.1 (Update and Accumulate Time, `main.tex:474-477`)**: `accumulateM_time_le`,
  `updateM_time_le`, `southwestTimedImpl_bound`, and `treeHeight_isBigO_log2` establish worst-case
  step complexity `≤ ⌊log₂ N⌋ + 1 = O(log₂ N)` and certify a `Cslib.DataStructure.Bound`.
* **Section 5.1.2 (Build Time & Phantom Nodes, `main.tex:479-486`)**: `buildM_time`,
  `rootIndex1_best_case`, `phantomCount_best_case`, `rootIndex1_worst_case`,
  `phantomCount_worst_case`, `rootIndex1_le_two_mul_sub_one`, `phantomCount_le_sub_one`,
  `buildM_time_le`, and `build_time_isBigO` establish exact node counts (`N` in the best case
  `N = 2^x - 1` with `0` phantom nodes; `2N - 1` in the worst case `N = 2^x` with `N - 1` phantom
  nodes) and `O(N)` build complexity.
* **Section 5.2 (Space Complexity, `main.tex:488-491`)**: `buildDepth_le`, `accDepth_le`, and
  `updateDepth_le` bound recursion stack depth by `treeHeight N = O(log₂ N)`, alongside exact
  in-place array size `N` (`build_size`, `update_size`).
* **Ongoing Example & Non-Commutative Matrix Witnesses**: verifies the paper's odd-numbers example
  `[1, 3, 5, 7, 9, 11, 13, 15, 17]` and constructs an unconditional non-degenerate witness on
  non-commutative invertible `2 × 2` integer matrices
  `Additive (Matrix.GeneralLinearGroup (Fin 2) ℤ)`.
-/

public section

namespace Papers.arxiv_2502_01603

open Cslib.Algorithms.Lean
open Cslib.DataStructure
open Cslib.DataStructure.PrefixSums

/-! ## TimeM-Instrumented Algorithms (`Cslib.Algorithms.Lean.TimeM`) -/

/-- `TimeM ℕ`-instrumented version of `buildRec` counting exact recursive node visits
(Section 5.1.2, `main.tex:480`). -/
@[expose] def buildRecM {α : Type*} [AddMonoid α] (a : Array α) (curr : ℕ) :
    ℕ → TimeM ℕ (Array α)
  | 0 => pure a
  | 1 => do
    TimeM.tick 1
    pure a
  | h + 2 => do
    TimeM.tick 1
    let left := 2 ^ (h + 1)
    let a₁ ← buildRecM a (curr - left) (h + 1)
    let a₂ ← buildRecM a₁ (curr - 1) (h + 1)
    pure (combineChildren a₂ curr left)

/-- `TimeM ℕ`-instrumented version of `build`. -/
@[expose] def buildM {α : Type*} [AddMonoid α] (a : Array α) : TimeM ℕ (SouthwestTree α) :=
  if a.size = 0 then pure ⟨a⟩
  else do
    let a' ← buildRecM a (rootIndex0 a.size) (treeHeight a.size)
    pure ⟨a'⟩

/-- `TimeM ℕ`-instrumented version of `accRec` counting exact recursive steps
(Section 5.1.1, `main.tex:475-476`). -/
@[expose] def accRecM {α : Type*} [AddMonoid α] (a : Array α) (i curr : ℕ) :
    ℕ → TimeM ℕ α
  | 0 => do
    TimeM.tick 1
    pure (a.getD curr 0)
  | 1 => do
    TimeM.tick 1
    pure (a.getD curr 0)
  | h + 2 => do
    TimeM.tick 1
    if curr = i then pure (a.getD curr 0)
    else
      let left := 2 ^ (h + 1)
      let val ← accRecM a i (getChild i curr left) (h + 1)
      pure (if curr - left < i then a.getD (curr - left) 0 + val else val)

/-- `TimeM ℕ`-instrumented version of `accumulate0`. -/
@[expose] def accumulate0M {α : Type*} [AddMonoid α] (t : SouthwestTree α) (i : ℕ) :
    TimeM ℕ α :=
  if t.size = 0 then pure 0
  else accRecM t.data i (rootIndex0 t.size) (treeHeight t.size)

/-- `TimeM ℕ`-instrumented version of `accumulate`. -/
@[expose] def accumulateM {α : Type*} [AddMonoid α] (t : SouthwestTree α) (i : ℕ) :
    TimeM ℕ α :=
  if i = 0 ∨ t.size = 0 then pure 0
  else accumulate0M t (min i t.size - 1)

/-- `TimeM ℕ`-instrumented version of `updateRec` counting exact recursive steps
(Section 5.1.1, `main.tex:475-476`). -/
@[expose] def updateRecM {α : Type*} [AddGroup α] (a : Array α) (i : ℕ) (d : α) (curr : ℕ) :
    ℕ → TimeM ℕ (Array α)
  | 0 => do
    TimeM.tick 1
    pure (if h : i < a.size then a.set i (a[i] + d) h else a)
  | 1 => do
    TimeM.tick 1
    pure (if h : i < a.size then a.set i (a[i] + d) h else a)
  | h + 2 => do
    TimeM.tick 1
    if curr = i then
      pure (if hlt : i < a.size then a.set i (a[i] + d) hlt else a)
    else
      let left := 2 ^ (h + 1)
      let a₁ := invertChildren a curr left
      let a₂ ← updateRecM a₁ i d (getChild i curr left) (h + 1)
      pure (combineChildren a₂ curr left)

/-- `TimeM ℕ`-instrumented version of `update0`. -/
@[expose] def update0M {α : Type*} [AddGroup α] (t : SouthwestTree α) (i : ℕ) (d : α) :
    TimeM ℕ (SouthwestTree α) :=
  if i < t.size then do
    let a' ← updateRecM t.data i d (rootIndex0 t.size) (treeHeight t.size)
    pure ⟨a'⟩
  else pure t

/-- `TimeM ℕ`-instrumented version of `update`. -/
@[expose] def updateM {α : Type*} [AddGroup α] (t : SouthwestTree α) (i : ℕ) (d : α) :
    TimeM ℕ (SouthwestTree α) :=
  if i = 0 then pure t else update0M t (i - 1) d

/-! ## Equivalence of Instrumented `.ret` Values with Core Operations -/

@[simp]
theorem buildRecM_ret {α : Type*} [AddMonoid α] (a : Array α) (curr h : ℕ) :
    (buildRecM a curr h).ret = buildRec a curr h := by
  induction h generalizing a curr with
  | zero => simp [buildRecM]
  | succ h ih =>
    cases h with
    | zero => simp [buildRecM]
    | succ h =>
      rw [buildRec_succ_succ]
      simp only [buildRecM, TimeM.ret_bind, TimeM.ret_pure, ih]

@[simp]
theorem buildM_ret {α : Type*} [AddMonoid α] (a : Array α) :
    (buildM a).ret = build a := by
  by_cases h0 : a.size = 0
  · rw [build_of_size_zero h0]
    simp [buildM, h0]
  · rw [build_of_size_ne_zero h0]
    simp [buildM, h0]

@[simp]
theorem accRecM_ret {α : Type*} [AddMonoid α] (a : Array α) (i curr h : ℕ) :
    (accRecM a i curr h).ret = accRec a i curr h := by
  induction h generalizing curr with
  | zero => simp [accRecM]
  | succ h ih =>
    cases h with
    | zero => simp [accRecM]
    | succ h =>
      by_cases hcurr : curr = i
      · rw [accRec_succ_succ_of_eq a h hcurr]
        simp [accRecM, hcurr]
      · rw [accRec_succ_succ_of_ne a h hcurr]
        simp [accRecM, hcurr, ih]

@[simp]
theorem accumulate0M_ret {α : Type*} [AddMonoid α] (t : SouthwestTree α) (i : ℕ) :
    (accumulate0M t i).ret = accumulate0 t i := by
  by_cases h0 : t.size = 0
  · rw [accumulate0_of_size_zero h0]
    simp [accumulate0M, h0]
  · rw [accumulate0_of_size_ne_zero h0]
    simp [accumulate0M, h0]

@[simp]
theorem accumulateM_ret {α : Type*} [AddMonoid α] (t : SouthwestTree α) (i : ℕ) :
    (accumulateM t i).ret = accumulate t i := by
  by_cases h0 : i = 0 ∨ t.size = 0
  · rw [accumulate_of_zero_or_empty h0]
    simp [accumulateM, h0]
  · push Not at h0
    rw [accumulate_of_pos h0.1 h0.2]
    have hnot : ¬(i = 0 ∨ t.size = 0) := by tauto
    simp [accumulateM, hnot]

@[simp]
theorem updateRecM_ret {α : Type*} [AddGroup α] (a : Array α) (i : ℕ) (d : α) (curr h : ℕ) :
    (updateRecM a i d curr h).ret = updateRec a i d curr h := by
  induction h generalizing a curr with
  | zero =>
    rw [updateRec_zero]
    simp [updateRecM]
  | succ h ih =>
    cases h with
    | zero =>
      rw [updateRec_one]
      simp [updateRecM]
    | succ h =>
      by_cases hcurr : curr = i
      · rw [updateRec_succ_succ_of_eq a d h hcurr]
        simp [updateRecM, hcurr]
      · rw [updateRec_succ_succ_of_ne a d h hcurr]
        simp [updateRecM, hcurr, ih]

@[simp]
theorem update0M_ret {α : Type*} [AddGroup α] (t : SouthwestTree α) (i : ℕ) (d : α) :
    (update0M t i d).ret = update0 t i d := by
  by_cases hi : i < t.size
  · rw [update0_of_lt hi]
    simp [update0M, hi]
  · rw [update0_of_le (by omega)]
    simp [update0M, hi]

@[simp]
theorem updateM_ret {α : Type*} [AddGroup α] (t : SouthwestTree α) (i : ℕ) (d : α) :
    (updateM t i d).ret = update t i d := by
  by_cases h0 : i = 0
  · subst h0
    simp [updateM]
  · rw [update_of_ne_zero t h0]
    simp [updateM, h0]

/-! ## Section 5.1.1: Update and Accumulate Time Complexity (`O(log₂ N)`) -/

/-- Exact step count bound for `accRecM`: at most `h` recursive steps for a subtree of
height `h`. -/
theorem accRecM_time_le {α : Type*} [AddMonoid α] (a : Array α) (i curr : ℕ) :
    ∀ h, 1 ≤ h → (accRecM a i curr h).time ≤ h := by
  intro h
  induction h generalizing curr with
  | zero => intro hh; omega
  | succ h ih =>
    cases h with
    | zero =>
      intro _
      simp [accRecM]
    | succ h =>
      intro _
      by_cases hcurr : curr = i
      · simp [accRecM, hcurr]
      · simp only [accRecM, hcurr, ↓reduceIte, TimeM.time_bind, TimeM.time_tick,
          TimeM.time_pure, add_zero]
        have hrec := ih (getChild i curr (2 ^ (h + 1))) (by omega)
        omega

/-- **Section 5.1.1 (`main.tex:474-477`)**: `accumulate0M` takes at most
`treeHeight t.size = ⌊log₂ N⌋ + 1` steps. -/
theorem accumulate0M_time_le {α : Type*} [AddMonoid α] (t : SouthwestTree α) (i : ℕ) :
    (accumulate0M t i).time ≤ treeHeight t.size := by
  unfold accumulate0M
  split_ifs with h0
  · simp
  · exact accRecM_time_le t.data i (rootIndex0 t.size) (treeHeight t.size)
      (treeHeight_pos (Nat.pos_of_ne_zero h0))

/-- **Section 5.1.1 (`main.tex:474-477`)**: `accumulateM` takes at most
`treeHeight t.size = ⌊log₂ N⌋ + 1` steps. -/
theorem accumulateM_time_le {α : Type*} [AddMonoid α] (t : SouthwestTree α) (i : ℕ) :
    (accumulateM t i).time ≤ treeHeight t.size := by
  unfold accumulateM
  split_ifs with h0
  · simp
  · exact accumulate0M_time_le t (min i t.size - 1)

/-- Exact step count bound for `updateRecM`: at most `h` recursive steps for a subtree of
height `h`. -/
theorem updateRecM_time_le {α : Type*} [AddGroup α] (a : Array α) (i : ℕ) (d : α) :
    ∀ h curr, 1 ≤ h → (updateRecM a i d curr h).time ≤ h := by
  intro h
  induction h generalizing a with
  | zero => intro _ hh; omega
  | succ h ih =>
    cases h with
    | zero =>
      intro curr _
      simp [updateRecM]
    | succ h =>
      intro curr _
      by_cases hcurr : curr = i
      · simp [updateRecM, hcurr]
      · simp only [updateRecM, hcurr, ↓reduceIte, TimeM.time_bind, TimeM.time_tick,
          TimeM.time_pure, add_zero]
        have hrec := ih (invertChildren a curr (2 ^ (h + 1)))
          (getChild i curr (2 ^ (h + 1))) (by omega)
        omega

/-- **Section 5.1.1 (`main.tex:474-477`)**: `update0M` takes at most
`treeHeight t.size = ⌊log₂ N⌋ + 1` steps. -/
theorem update0M_time_le {α : Type*} [AddGroup α] (t : SouthwestTree α) (i : ℕ) (d : α) :
    (update0M t i d).time ≤ treeHeight t.size := by
  unfold update0M
  split_ifs with hi
  · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
    exact updateRecM_time_le t.data i d (treeHeight t.size) (rootIndex0 t.size)
      (treeHeight_pos (by omega))
  · simp

/-- **Section 5.1.1 (`main.tex:474-477`)**: `updateM` takes at most
`treeHeight t.size = ⌊log₂ N⌋ + 1` steps. -/
theorem updateM_time_le {α : Type*} [AddGroup α] (t : SouthwestTree α) (i : ℕ) (d : α) :
    (updateM t i d).time ≤ treeHeight t.size := by
  unfold updateM
  split_ifs with h0
  · simp
  · exact update0M_time_le t (i - 1) d

/-- Timed native execution of `SouthwestTree α` on `partialSumsSpec α`, recording the exact
`TimeM` recursive step count in the `ℕ` execution trace. -/
@[expose] def southwestTimedExec {α : Type} [AddGroup α] :
    Execution (partialSumsSpec α) (SouthwestTree α) ℕ
  | t, .add pos δ, (), t', steps =>
      t' = (update0M t pos δ).ret ∧ steps = (update0M t pos δ).time
  | t, .sum len, a, t', steps =>
      t' = t ∧ a = (accumulateM t len).ret ∧ steps = (accumulateM t len).time

/-- Timed `StateTransitionImpl` of `partialSumsSpec α` backed by `SouthwestTree α`. -/
def southwestTimedImpl (α : Type) [AddGroup α] :
    StateTransitionImpl (partialSumsSpec α) (southwestTimedExec (α := α)) :=
  StateTransitionImpl.ofFn
    (rep := fun I t ↦ t.Valid I)
    (total := fun {I t} o _ _ ↦ by
      cases o with
      | add pos δ => exact ⟨(), (update0M t pos δ).ret, (update0M t pos δ).time, rfl, rfl⟩
      | sum len => exact ⟨(accumulateM t len).ret, t, (accumulateM t len).time, rfl, rfl, rfl⟩)
    (correct := fun {I t o a t' steps} hr _ hexec ↦ by
      cases o with
      | add pos δ =>
        cases a
        rcases hexec with ⟨rfl, _⟩
        rw [update0M_ret]
        exact ⟨rfl, update0_valid hr pos δ⟩
      | sum len =>
        rcases hexec with ⟨rfl, rfl, _⟩
        rw [accumulateM_ret]
        exact ⟨accumulate_eq hr len, hr⟩)

/-- **Section 5.1.1 (`main.tex:474-477`) — Certified `Cslib.DataStructure.Bound`**: every `update`
and `accumulate` operation executed by `southwestTimedImpl α` uses at most `treeHeight s.length`
(`= ⌊log₂ N⌋ + 1`) recursive steps. -/
theorem southwestTimedImpl_bound (α : Type) [AddGroup α] :
    Bound (southwestTimedImpl α) id (fun s _ ↦ treeHeight s.length) := by
  intro s t o a t' steps hr _ hexec
  have hsz : t.size = s.length := hr.size_eq
  cases o with
  | add pos δ =>
    rcases hexec with ⟨_, rfl⟩
    simpa only [id_eq, hsz] using update0M_time_le t pos δ
  | sum len =>
    rcases hexec with ⟨_, _, rfl⟩
    simpa only [id_eq, hsz] using accumulateM_time_le t len

/-- **Section 5.1.1 (`main.tex:476`) — Asymptotic `O(log₂ N)` bound**: the tree height
`treeHeight N = ⌊log₂ N⌋ + 1` is `O(log₂ N)` as `N → ∞`. -/
theorem treeHeight_isBigO_log2 :
    (fun n : ℕ ↦ (treeHeight n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h2le
  have hone_le : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos, one_mul]
    exact hlog2_le
  have hpow_le : (2 ^ Nat.log 2 n : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hpow_pos : (0 : ℝ) < (2 ^ Nat.log 2 n : ℝ) := by positivity
  have hlog_pow : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log hpow_pos hpow_le
    rwa [Real.log_pow] at h1
  have hnatlog_le : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    rwa [le_div_iff₀ hlog2_pos]
  have hth : (treeHeight n : ℝ) = (Nat.log 2 n : ℝ) + 1 := by
    rw [treeHeight_of_pos (by omega : 0 < n)]
    push_cast
    rfl
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg (le_trans hlog2_pos.le hlog2_le) hlog2_pos.le), hth]
  linarith

/-! ## Section 5.1.2: Build Time Complexity (`O(N)`) and Phantom Node Bounds -/

/-- Exact node visit count of `buildRecM`: every perfect subtree of height `h` visits exactly
`2 ^ h - 1` nodes (Section 5.1.2, `main.tex:480`). -/
@[simp]
theorem buildRecM_time {α : Type*} [AddMonoid α] (a : Array α) (curr h : ℕ) :
    (buildRecM a curr h).time = 2 ^ h - 1 := by
  induction h generalizing a curr with
  | zero => simp [buildRecM]
  | succ h ih =>
    cases h with
    | zero => simp [buildRecM]
    | succ h =>
      simp only [buildRecM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, ih]
      have hpow : 1 ≤ 2 ^ (h + 1) := Nat.one_le_pow _ 2 (by decide)
      omega

/-- **Section 5.1.2 (`main.tex:480`)**: `buildM a` visits exactly `rootIndex1 a.size =
2 ^ treeHeight a.size - 1` nodes. -/
@[simp]
theorem buildM_time {α : Type*} [AddMonoid α] (a : Array α) :
    (buildM a).time = rootIndex1 a.size := by
  unfold buildM
  split_ifs with h0
  · simp [h0]
  · simp [rootIndex1_eq_two_pow_sub_one]

/-- **Section 5.1.2 Best Case (`main.tex:481-482`)**: when `N = 2 ^ x - 1` (`x ≥ 1`), the tree has
exact size `N` and `0` phantom nodes. -/
theorem rootIndex1_best_case {x : ℕ} (hx : 1 ≤ x) :
    rootIndex1 (2 ^ x - 1) = 2 ^ x - 1 := by
  have hpow : 2 ≤ 2 ^ x := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hx
  have hpow_prev : 2 ^ (x - 1) ≤ 2 ^ x - 1 := by
    have h2 : 2 ^ x = 2 * 2 ^ (x - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hx, pow_succ']
    omega
  have hlt : 2 ^ x - 1 < 2 ^ x := by omega
  have hlog : Nat.log 2 (2 ^ x - 1) = x - 1 := by
    apply le_antisymm
    · have hlt' : Nat.log 2 (2 ^ x - 1) < x := Nat.log_lt_of_lt_pow (by omega) hlt
      omega
    · exact Nat.le_log_of_pow_le (by decide) hpow_prev
  rw [rootIndex1_eq_two_pow_sub_one, treeHeight_of_pos (by omega), hlog, Nat.sub_add_cancel hx]

/-- **Section 5.1.2 Best Case (`main.tex:482`)**: zero phantom nodes when `N = 2 ^ x - 1`
(`x ≥ 1`). -/
theorem phantomCount_best_case {x : ℕ} (hx : 1 ≤ x) :
    phantomCount (2 ^ x - 1) = 0 := by
  rw [phantomCount_eq_sub, rootIndex1_best_case hx, Nat.sub_self]

/-- **Section 5.1.2 Worst Case (`main.tex:483-484`)**: when `N = 2 ^ x`, the tree has
`2 * N - 1` nodes. -/
theorem rootIndex1_worst_case (x : ℕ) :
    rootIndex1 (2 ^ x) = 2 * 2 ^ x - 1 := by
  have hpos : 0 < 2 ^ x := Nat.pos_of_ne_zero (by positivity)
  rw [rootIndex1_eq_two_pow_sub_one, treeHeight_of_pos hpos, Nat.log_pow (by decide : 1 < 2),
    pow_succ']

/-- **Section 5.1.2 Worst Case (`main.tex:484`)**: `N - 1` phantom nodes when `N = 2 ^ x`. -/
theorem phantomCount_worst_case (x : ℕ) :
    phantomCount (2 ^ x) = 2 ^ x - 1 := by
  have hpos : 1 ≤ 2 ^ x := Nat.one_le_pow _ 2 (by decide)
  rw [phantomCount_eq_sub, rootIndex1_worst_case]
  omega

/-- General upper bound for Section 5.1.2: for every `n ≥ 1`, `rootIndex1 n ≤ 2 * n - 1`. -/
theorem rootIndex1_le_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    rootIndex1 n ≤ 2 * n - 1 := by
  have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  rw [rootIndex1_eq_two_pow_sub_one, treeHeight_of_pos hn, pow_succ']
  omega

/-- General phantom node upper bound: for every `n ≥ 1`, `phantomCount n ≤ n - 1`. -/
theorem phantomCount_le_sub_one {n : ℕ} (hn : 1 ≤ n) :
    phantomCount n ≤ n - 1 := by
  have h := rootIndex1_le_two_mul_sub_one hn
  rw [phantomCount_eq_sub]
  omega

/-- **Section 5.1.2 (`main.tex:486`)**: for any nonempty array `a`, `buildM a` visits at most
`2 * a.size - 1` nodes. -/
theorem buildM_time_le {α : Type*} [AddMonoid α] {a : Array α} (ha : 1 ≤ a.size) :
    (buildM a).time ≤ 2 * a.size - 1 := by
  rw [buildM_time]
  exact rootIndex1_le_two_mul_sub_one ha

/-- **Section 5.1.2 (`main.tex:486`) — Asymptotic `O(N)` build complexity**: the total node count
`rootIndex1 N = 2 ^ (⌊log₂ N⌋ + 1) - 1` is `O(N)` as `N → ∞`. -/
theorem build_time_isBigO :
    (fun n : ℕ ↦ (rootIndex1 n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hle : (rootIndex1 n : ℝ) ≤ 2 * (n : ℝ) := by
    have hnat : rootIndex1 n ≤ 2 * n :=
      (rootIndex1_le_two_mul_sub_one hn).trans (Nat.sub_le _ _)
    exact_mod_cast hnat
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hle

/-! ## Section 5.2: Space Complexity (In-Place Storage & `O(log₂ N)` Stack Depth) -/

/-- Recursion stack depth of `buildRec` on a subtree of height `h`. -/
@[expose] def buildDepth : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | h + 2 => 1 + max (buildDepth (h + 1)) (buildDepth (h + 1))

/-- Recursion stack depth of `accRec` from `(curr, h)` to target `i`. -/
@[expose] def accDepth (i curr : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | h + 2 =>
    if curr = i then 1
    else 1 + accDepth i (getChild i curr (2 ^ (h + 1))) (h + 1)

/-- Recursion stack depth of `updateRec` from `(curr, h)` to target `i`. -/
@[expose] def updateDepth (i curr : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | h + 2 =>
    if curr = i then 1
    else 1 + updateDepth i (getChild i curr (2 ^ (h + 1))) (h + 1)

/-- **Section 5.2 (`main.tex:489`)**: `build` uses stack depth equal to `h`
(`treeHeight n = O(log₂ n)`). -/
theorem buildDepth_eq (h : ℕ) : buildDepth h = h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    cases h with
    | zero => rfl
    | succ h =>
      simp only [buildDepth, ih, max_self]
      omega

/-- **Section 5.2 (`main.tex:489`)**: `accumulate` uses stack depth at most
`treeHeight n = O(log₂ n)`. -/
theorem accDepth_le (i : ℕ) : ∀ h curr, accDepth i curr h ≤ h := by
  intro h
  induction h with
  | zero => intro _; simp [accDepth]
  | succ h ih =>
    cases h with
    | zero => intro _; simp [accDepth]
    | succ h =>
      intro curr
      by_cases hcurr : curr = i
      · simp [accDepth, hcurr]
      · simp only [accDepth, hcurr, ↓reduceIte]
        have hrec := ih (getChild i curr (2 ^ (h + 1)))
        omega

/-- **Section 5.2 (`main.tex:489`)**: `update` uses stack depth at most
`treeHeight n = O(log₂ n)`. -/
theorem updateDepth_le (i : ℕ) : ∀ h curr, updateDepth i curr h ≤ h := by
  intro h
  induction h with
  | zero => intro _; simp [updateDepth]
  | succ h ih =>
    cases h with
    | zero => intro _; simp [updateDepth]
    | succ h =>
      intro curr
      by_cases hcurr : curr = i
      · simp [updateDepth, hcurr]
      · simp only [updateDepth, hcurr, ↓reduceIte]
        have hrec := ih (getChild i curr (2 ^ (h + 1)))
        omega

/-! ## Section 3 Ongoing Example (`[1, 3, 5, 7, 9, 11, 13, 15, 17]`) -/

/-- The ongoing example input array from Section 3 (`main.tex:162, 176`):
`[1, 3, 5, 7, 9, 11, 13, 15, 17]`. -/
@[expose] def ongoingExampleInput : List ℤ :=
  [1, 3, 5, 7, 9, 11, 13, 15, 17]

/-- Verification of Section 3.1 (`main.tex:195-196`): node `7` has height `3`, left child `3`,
and right child `6`. -/
theorem ongoingExample_children_seven :
    nodeHeight 7 = 3 ∧ leftChild1 7 = 3 ∧ rightChild1 7 = 6 := by
  have h7 : nodeHeight 7 = 3 := by simpa using nodeHeight_mersenne (k := 3) (by decide)
  exact ⟨h7, by rw [leftChild1_eq_sub, h7]; decide, rfl⟩

/-- Verification of Fig. 2(b) and Section 3.2 (`main.tex:176, 214-216`): building the Southwest
Tree on `[1, 3, 5, 7, 9, 11, 13, 15, 17]` yields `[1, 3, 9, 7, 9, 27, 49, 15, 17]` (with `A[7] = 49`
and `6` phantom nodes `10 .. 15`). -/
theorem ongoingExample_build :
    (build ongoingExampleInput.toArray).data = #[1, 3, 9, 7, 9, 27, 49, 15, 17] ∧
      phantomCount ongoingExampleInput.length = 6 := by
  decide

/-- Verification of Section 4.1 (`main.tex:354`): the traversal path to `1`-based index `5` in
Fig. 2(a) is `[1, 0, 0]` (`[true, false, false]`) and `accumulate 5 = 25`. -/
theorem ongoingExample_path_and_accumulate_five :
    pathDirections1 5 (rootIndex1 ongoingExampleInput.length)
        (treeHeight ongoingExampleInput.length) = [true, false, false] ∧
      accumulate (build ongoingExampleInput.toArray) 5 = 25 := by
  decide

/-! ## Intended-Domain Non-Commutative Invertible Matrix Witness (`GL₂(ℤ)`) -/

/-- Upper shear matrix `U = [[1, 1], [0, 1]] ∈ GL₂(ℤ)` with inverse `[[1, -1], [0, 1]]`
(Section 1 & Section 3, `main.tex:114, 154`). -/
def shearUpperGL : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := Matrix.of fun i j : Fin 2 ↦ if i = 0 then (1 : ℤ) else if j = 0 then 0 else 1
  inv := Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then (1 : ℤ) else -1)
    else if j = 0 then 0 else 1
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Lower shear matrix `L = [[1, 0], [1, 1]] ∈ GL₂(ℤ)` with inverse `[[1, 0], [-1, 1]]`
(Section 1 & Section 3, `main.tex:114, 154`). -/
def shearLowerGL : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := Matrix.of fun i j : Fin 2 ↦ if j = 0 then (1 : ℤ) else if i = 0 then 0 else 1
  inv := Matrix.of fun i j : Fin 2 ↦ if j = 0 then (if i = 0 then (1 : ℤ) else -1)
    else if i = 0 then 0 else 1
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Additive-notation carrier element for `U ∈ GL₂(ℤ)`. -/
def shearUpperAdd : Additive (Matrix.GeneralLinearGroup (Fin 2) ℤ) :=
  Additive.ofMul shearUpperGL

/-- Additive-notation carrier element for `L ∈ GL₂(ℤ)`. -/
def shearLowerAdd : Additive (Matrix.GeneralLinearGroup (Fin 2) ℤ) :=
  Additive.ofMul shearLowerGL

/-- Non-commutativity of the intended-domain carrier `Additive (GL₂(ℤ))`:
`U · L ≠ L · U` (so `FenwickTree` / `[AddCommMonoid α]` does not apply). -/
theorem shear_noncommutative : shearUpperAdd + shearLowerAdd ≠ shearLowerAdd + shearUpperAdd := by
  intro heq
  have hmul : shearUpperGL * shearLowerGL = shearLowerGL * shearUpperGL :=
    Additive.ofMul.injective heq
  have hmat : (shearUpperGL * shearLowerGL).val 0 0 = (shearLowerGL * shearUpperGL).val 0 0 :=
    congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) ℤ ↦ M.val 0 0) hmul
  simp [shearUpperGL, shearLowerGL, Matrix.mul_apply] at hmat

/-- Unconditional intended-domain joint witness on a length-`5` array of non-commutative
invertible `2 × 2` integer matrices (tree height `3`, `2` phantom nodes):
* `build` produces a valid Southwest Tree of exact length `5`;
* `accumulate` preserves strict non-commutative multiplication order (`U · L ≠ L · U`);
* `update` at internal node `3` preserves validity and updates all subsequent accumulations;
* `updateM` and `accumulateM` both execute in at most `treeHeight 5 = 3` steps. -/
theorem noncommutative_matrix_joint_witness :
    let I : List (Additive (Matrix.GeneralLinearGroup (Fin 2) ℤ)) :=
      [shearUpperAdd, shearLowerAdd, shearUpperAdd, shearLowerAdd, shearUpperAdd]
    let t := build I.toArray
    let t' := update t 3 shearLowerAdd
    t.Valid I ∧
      t.size = 5 ∧
      phantomCount I.length = 2 ∧
      accumulate t 2 ≠ shearLowerAdd + shearUpperAdd ∧
      accumulate t 5 = (I.take 5).sum ∧
      t'.Valid (addAt I 2 shearLowerAdd) ∧
      t'.size = 5 ∧
      accumulate t' 5 = ((addAt I 2 shearLowerAdd).take 5).sum ∧
      (accumulateM t 5).time ≤ treeHeight 5 ∧
      (updateM t 3 shearLowerAdd).time ≤ treeHeight 5 := by
  intro I t t'
  have hv : t.Valid I := build_valid I
  have hacc2 : accumulate t 2 = shearUpperAdd + shearLowerAdd := by
    rw [accumulate_eq hv 2]
    simp [I]
  refine ⟨hv, by simp [t, I], by decide, ?_, accumulate_eq hv 5, update_valid hv (by decide) _,
    by simp [t', t, I], accumulate_update hv (by decide) _ 5, ?_, ?_⟩
  · rw [hacc2]
    exact shear_noncommutative
  · simpa [t, I] using accumulateM_time_le t 5
  · simpa [t, I] using updateM_time_le t 3 shearLowerAdd

end Papers.arxiv_2502_01603
