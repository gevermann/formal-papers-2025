module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Bringolf, Anne-Laure Ehresmann,
   Hovhannes A. Harutyunyan, "A Linear-Time 1.5-Approximation for Broadcasting in k-Cycle
   Graphs", arXiv:2509.26426, https://arxiv.org/abs/2509.26426. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2509_26426.SimpleKCycle

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Appendix: Performance of `SIMPLE-K-CYCLE` in Specific Cases

Formalizes all results in the Appendix (Section 7, `main.tex:443-476`) of
Bringolf, Ehresmann, and Harutyunyan (`arXiv:2509.26426`), together with:
* exact broadcast time and sandwich bounds for equal-length `k`-cycle graphs (`main.tex:449-458`),
* a formal proof that every equal-length `k`-cycle graph satisfies `t_A(v_c) / t_opt(v_c) ≤ 4/3`
  (disproving the claim in `main.tex:459` that equal-length cycles approach `1.5`),
* the tight `1.5`-approximation family `tightApproxFamily` (`l_1 = 2k + 2, l_2 = … = l_k = 2`,
  `k ≥ 2`) with the explicit limit `t_A(v_c) / t_opt(v_c) → 3/2` as `k → ∞` (as well as the
  `l_1 = 2k + 3` variant `tightApproxGraph`),
* both optimality families (`t_A(v_c) ≥ 2k` with `l_i = l_{i+1} + 2`, and `t_A(v_c) < 2k` with
  `l_i = k + 2p - 2i` for `i < p` and `l_j = p + k - j` for `p ≤ j`, clarifying the `2p + k - 1`
  vs. `p + k - 1` offset typo on `main.tex:475`), and
* a joint non-vacuity witness on a non-degenerate `3`-cycle graph with lengths `[8, 6, 4]`.

## Main definitions

* `Papers.arxiv_2509_26426.equalLengthGraph`: `k`-cycle graph with `l_1 = … = l_k = l`.
* `Papers.arxiv_2509_26426.tightApproxFamily`: `k`-cycle graph with `l_1 = 2k + 2`, `l_{i≥2} = 2`.
* `Papers.arxiv_2509_26426.tightApproxGraph`: `k`-cycle graph with `l_1 = 2k + 3`, `l_{i≥2} = 2`.
* `Papers.arxiv_2509_26426.exampleKCycleGraph`: non-degenerate `3`-cycle witness (`[8, 6, 4]`).

## Main results

* `Papers.arxiv_2509_26426.broadcastTime_center_equalLength`: exact `t_opt(v_c) = ⌈(2k+l-1)/2⌉`.
* `Papers.arxiv_2509_26426.equalLength_ratio_sandwich`: exact `main.tex:457` ratio bounds.
* `Papers.arxiv_2509_26426.equalLength_ratio_le_four_thirds`: every equal-length `k`-cycle
  graph has ratio `≤ 4/3` (attained at `k = 2, l = 3`).
* `Papers.arxiv_2509_26426.tightApproxFamily_ratio_tendsto`: explicit limit
  `t_A(v_c) / t_opt(v_c) → 3/2` as `k → ∞` on `tightApproxFamily k`.
* `Papers.arxiv_2509_26426.approx_ratio_approaches_three_halves`: asymptotic `1.5`-tightness.
* `Papers.arxiv_2509_26426.simpleKCycle_optimal_stepTwo`: optimality for `l_i = l_{i+1} + 2`
  and `t_A(v_c) ≥ 2k` (`main.tex:471-472`).
* `Papers.arxiv_2509_26426.simpleKCycle_optimal_lt_two_mul`: optimality for the `t_A(v_c) < 2k`
  family (`main.tex:467, 474-475`).
* `Papers.arxiv_2509_26426.appendix_line475_offset_correction`: arithmetic clarification of the
  `main.tex:475` offset typo (`2p + k - 1` vs. `p + k - 1`).
-/

public section

namespace Papers.arxiv_2509_26426

/-! ### Equal-length `k`-cycle graphs (`main.tex:446-459`) -/

/-- A `k`-cycle graph in which all `k` cycles share the same non-central length `l ≥ 2`. -/
def equalLengthGraph (k l : ℕ) (hk : 1 ≤ k) (hl : 2 ≤ l) : KCycleGraph where
  numCycles := k
  cycleLen := fun _ ↦ l
  numCycles_pos := hk
  two_le_cycleLen := fun _ ↦ hl
  cycleLen_antitone := fun _ _ _ ↦ le_rfl

/-- Exact `SIMPLE-K-CYCLE` broadcast time on `equalLengthGraph k l` when `l ≥ k + 1`
(equivalently `t_A(v_c) ≥ 2k`, `main.tex:449`): `t_A(v_c) = ⌈(l + 3k - 2) / 2⌉`. -/
theorem simpleKCycleTimeCenter_equalLength_of_gt (k l : ℕ) (hk : 1 ≤ k) (hl : 2 ≤ l)
    (hgt : k + 1 ≤ l) :
    simpleKCycleTimeCenter (equalLengthGraph k l hk hl) = (l + 3 * k - 1) / 2 := by
  apply le_antisymm
  · refine simpleKCycleTimeCenter_le fun i ↦ ?_
    change cycleFinishCenter k i.val l ≤ (l + 3 * k - 1) / 2
    rw [cycleFinishCenter_of_gt (by omega)]
    have hi : i.val < k := i.isLt
    omega
  · let last : Fin (equalLengthGraph k l hk hl).numCycles := ⟨k - 1, by change k - 1 < k; omega⟩
    have hle := cycleFinishCenter_le_simpleKCycleTimeCenter (equalLengthGraph k l hk hl) last
    have hle' : cycleFinishCenter k (k - 1) l ≤
        simpleKCycleTimeCenter (equalLengthGraph k l hk hl) := hle
    rw [cycleFinishCenter_of_gt (by omega)] at hle'
    omega

/-- Exact `SIMPLE-K-CYCLE` broadcast time on `equalLengthGraph k l` when `l ≤ k`:
no cycle receives a second call before completion, so `t_A(v_c) = k + l - 1`. -/
theorem simpleKCycleTimeCenter_equalLength_of_le (k l : ℕ) (hk : 1 ≤ k) (hl : 2 ≤ l)
    (hle_k : l ≤ k) :
    simpleKCycleTimeCenter (equalLengthGraph k l hk hl) = k + l - 1 := by
  apply le_antisymm
  · refine simpleKCycleTimeCenter_le fun i ↦ ?_
    change cycleFinishCenter k i.val l ≤ k + l - 1
    rw [cycleFinishCenter_of_le hle_k]
    have hi : i.val < k := i.isLt
    omega
  · let last : Fin (equalLengthGraph k l hk hl).numCycles := ⟨k - 1, by change k - 1 < k; omega⟩
    have hle := cycleFinishCenter_le_simpleKCycleTimeCenter (equalLengthGraph k l hk hl) last
    have hle' : cycleFinishCenter k (k - 1) l ≤
        simpleKCycleTimeCenter (equalLengthGraph k l hk hl) := hle
    rw [cycleFinishCenter_of_le hle_k] at hle'
    omega

/-- Exact optimal broadcast time from `center` on `equalLengthGraph k l` (`main.tex:451-454`):
achieved by calling cycles in order `1, …, k` and then in reverse order `k, …, 1`, giving
`b(v_c, G) = k + ⌈(l - 1) / 2⌉ = ⌈(2k + l - 1) / 2⌉ = (2k + l) / 2`. -/
theorem broadcastTime_center_equalLength (k l : ℕ) (hk : 1 ≤ k) (hl : 2 ≤ l) :
    broadcastTime (equalLengthGraph k l hk hl).toSimpleGraph .center = (2 * k + l) / 2 := by
  classical
  let K := equalLengthGraph k l hk hl
  let T : ℕ := (2 * k + l) / 2
  have hlb : T ≤ broadcastTime K.toSimpleGraph .center := by
    let last : Fin K.numCycles := ⟨k - 1, by change k - 1 < k; omega⟩
    have h := lemma1_cycle_lower_bound_two_mul K last
    change l + 2 * (k - 1 + 1) - 1 ≤ 2 * broadcastTime K.toSimpleGraph .center at h
    omega
  have hub : broadcastTime K.toSimpleGraph .center ≤ T := by
    have hi_lt : ∀ i : Fin K.numCycles, i.val < T := fun i ↦ by
      have hi : i.val < k := i.isLt
      omega
    let R : Fin K.numCycles → Finset (Fin T) := fun i ↦
      if h2 : 2 * k - 1 - i.val < T then
        {⟨i.val, hi_lt i⟩, ⟨2 * k - 1 - i.val, h2⟩}
      else
        {⟨i.val, hi_lt i⟩}
    have hS : Nonempty (BroadcastScheme K.toSimpleGraph .center T) := by
      refine K.exists_scheme_from_center_of_schedule T R ?_ ?_ ?_
      · intro i
        dsimp only [R]
        split
        · rename_i h2
          have hne : (⟨i.val, hi_lt i⟩ : Fin T) ≠ ⟨2 * k - 1 - i.val, h2⟩ := by
            intro h
            have hval : (⟨i.val, hi_lt i⟩ : Fin T).val =
                (⟨2 * k - 1 - i.val, h2⟩ : Fin T).val := congrArg Fin.val h
            dsimp only at hval
            have hi : i.val < k := i.isLt
            omega
          rw [Finset.card_pair hne]; omega
        · rw [Finset.card_singleton]; omega
      · intro i j hij
        rw [Finset.disjoint_left]
        intro r hri hrj
        have hmem : ∀ a : Fin K.numCycles, r ∈ R a →
            r.val = a.val ∨ r.val = 2 * k - 1 - a.val := by
          intro a ha
          dsimp only [R] at ha
          split at ha
          · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl
            · left; rfl
            · right; rfl
          · simp only [Finset.mem_singleton] at ha
            left; rw [ha]
        have hi := hmem i hri
        have hj := hmem j hrj
        have hli : i.val < k := i.isLt
        have hlj : j.val < k := j.isLt
        exact hij (Fin.ext (by omega))
      · intro i
        change l ≤ ∑ r ∈ R i, (T - r.val)
        dsimp only [R]
        have hli : i.val < k := i.isLt
        split
        · rename_i h2
          have hne : (⟨i.val, hi_lt i⟩ : Fin T) ≠ ⟨2 * k - 1 - i.val, h2⟩ := by
            intro h
            have hval : (⟨i.val, hi_lt i⟩ : Fin T).val =
                (⟨2 * k - 1 - i.val, h2⟩ : Fin T).val := congrArg Fin.val h
            dsimp only at hval
            omega
          rw [Finset.sum_pair hne]
          dsimp only [T]
          omega
        · rename_i hnot
          rw [Finset.sum_singleton]
          dsimp only [T] at hnot ⊢
          omega
    obtain ⟨S⟩ := hS
    exact broadcastTime_le_of_scheme S
  exact le_antisymm hub hlb

/-- Exact ratio sandwich from `main.tex:457` for equal-length `k`-cycle graphs with `l ≥ k + 1`
(`t_A(v_c) ≥ 2k`):
`(l + 3k - 2) / (l + 2k) ≤ t_A(v_c) / t_opt(v_c) ≤ (l + 3k - 1) / (l + 2k - 1)`. -/
theorem equalLength_ratio_sandwich (k l : ℕ) (hk : 1 ≤ k) (hl : 2 ≤ l) (hgt : k + 1 ≤ l) :
    ((l + 3 * k - 2 : ℝ) / (l + 2 * k : ℝ)) ≤
      (simpleKCycleTimeCenter (equalLengthGraph k l hk hl) : ℝ) /
        (broadcastTime (equalLengthGraph k l hk hl).toSimpleGraph .center : ℝ) ∧
    (simpleKCycleTimeCenter (equalLengthGraph k l hk hl) : ℝ) /
        (broadcastTime (equalLengthGraph k l hk hl).toSimpleGraph .center : ℝ) ≤
      ((l + 3 * k - 1 : ℝ) / (l + 2 * k - 1 : ℝ)) := by
  rw [simpleKCycleTimeCenter_equalLength_of_gt k l hk hl hgt,
    broadcastTime_center_equalLength k l hk hl]
  have ha1 : (l + 3 * k - 2 : ℝ) ≤ 2 * ((l + 3 * k - 1) / 2 : ℕ) := by
    have hnat : l + 3 * k - 2 ≤ 2 * ((l + 3 * k - 1) / 2) := by omega
    have hcast : ((l + 3 * k - 2 : ℕ) : ℝ) ≤ (2 * ((l + 3 * k - 1) / 2) : ℕ) := by
      exact_mod_cast hnat
    have hsub : ((l + 3 * k - 2 : ℕ) : ℝ) = (l : ℝ) + 3 * (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub] at hcast; push_cast at hcast; linarith
  have ha2 : 2 * (((l + 3 * k - 1) / 2 : ℕ) : ℝ) ≤ (l + 3 * k - 1 : ℝ) := by
    have hnat : 2 * ((l + 3 * k - 1) / 2) ≤ l + 3 * k - 1 := by omega
    have hcast : ((2 * ((l + 3 * k - 1) / 2) : ℕ) : ℝ) ≤ ((l + 3 * k - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hsub : ((l + 3 * k - 1 : ℕ) : ℝ) = (l : ℝ) + 3 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub] at hcast; push_cast at hcast; linarith
  have hb1 : (2 * k + l - 1 : ℝ) ≤ 2 * (((2 * k + l) / 2 : ℕ) : ℝ) := by
    have hnat : 2 * k + l - 1 ≤ 2 * ((2 * k + l) / 2) := by omega
    have hcast : ((2 * k + l - 1 : ℕ) : ℝ) ≤ ((2 * ((2 * k + l) / 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hsub : ((2 * k + l - 1 : ℕ) : ℝ) = 2 * (k : ℝ) + (l : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub] at hcast; push_cast at hcast; linarith
  have hb2 : 2 * (((2 * k + l) / 2 : ℕ) : ℝ) ≤ (2 * k + l : ℝ) := by
    have hnat : 2 * ((2 * k + l) / 2) ≤ 2 * k + l := by omega
    have hcast : ((2 * ((2 * k + l) / 2) : ℕ) : ℝ) ≤ ((2 * k + l : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast; linarith
  have hopt_pos : (0 : ℝ) < (((2 * k + l) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < (2 * k + l) / 2)
  have hd1_pos : (0 : ℝ) < (l + 2 * k : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
    linarith
  have hd2_pos : (0 : ℝ) < (l + 2 * k - 1 : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    linarith
  constructor
  · rw [div_le_div_iff₀ hd1_pos hopt_pos]
    nlinarith
  · rw [div_le_div_iff₀ hopt_pos hd2_pos]
    nlinarith

/-- **Refutation of the equal-length `1.5`-approach claim** (`main.tex:459`, `arXiv:2509.26426`):
for **every** equal-length `k`-cycle graph (`k ≥ 1`, `l ≥ 2`), the approximation ratio of
`SIMPLE-K-CYCLE` from `center` is at most `4 / 3`, never approaching `1.5`. (The condition
`t_A(v_c) ≥ 2k` forces `l ≥ k + 1`, preventing `k` from growing arbitrarily large relative to `l`,
and for `l ≤ k` the ratio is strictly less than `4 / 3` as well.) -/
theorem equalLength_ratio_le_four_thirds (k l : ℕ) (hk : 1 ≤ k) (hl : 2 ≤ l) :
    (simpleKCycleTimeCenter (equalLengthGraph k l hk hl) : ℝ) /
      (broadcastTime (equalLengthGraph k l hk hl).toSimpleGraph .center : ℝ) ≤
      (4 : ℝ) / 3 := by
  rw [broadcastTime_center_equalLength k l hk hl]
  have hopt_pos : (0 : ℝ) < (((2 * k + l) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < (2 * k + l) / 2)
  rw [div_le_iff₀ hopt_pos]
  have hnat : 3 * simpleKCycleTimeCenter (equalLengthGraph k l hk hl) ≤ 4 * ((2 * k + l) / 2) := by
    by_cases hle : l ≤ k
    · rw [simpleKCycleTimeCenter_equalLength_of_le k l hk hl hle]; omega
    · rw [simpleKCycleTimeCenter_equalLength_of_gt k l hk hl (by omega)]; omega
  have hcast : ((3 * simpleKCycleTimeCenter (equalLengthGraph k l hk hl) : ℕ) : ℝ) ≤
      ((4 * ((2 * k + l) / 2) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hcast
  linarith

/-- The `4 / 3` upper bound for equal-length `k`-cycle graphs is attained at `k = 2, l = 3`
(`t_A = 4`, `t_opt = 3`). -/
theorem equalLength_ratio_attains_four_thirds :
    (simpleKCycleTimeCenter (equalLengthGraph 2 3 (by decide) (by decide)) : ℝ) /
      (broadcastTime (equalLengthGraph 2 3 (by decide) (by decide)).toSimpleGraph .center : ℝ) =
      (4 : ℝ) / 3 := by
  rw [simpleKCycleTimeCenter_equalLength_of_gt 2 3 (by decide) (by decide) (by decide),
    broadcastTime_center_equalLength 2 3 (by decide) (by decide)]
  norm_num

/-! ### Sharp Repair Family for Asymptotic `1.5`-Tightness -/

/-- A `k`-cycle graph (`k ≥ 2`) with one long cycle `l_1 = 2k + 3` and `k - 1` triangles
`l_2 = … = l_k = 2`. On this family, `t_opt(v_c) = k + 2` while
`t_A(v_c) = ⌈(3k + 3) / 2⌉`, so `t_A(v_c) / t_opt(v_c) → 1.5` as `k → ∞`. -/
def tightApproxGraph (k : ℕ) (hk : 2 ≤ k) : KCycleGraph where
  numCycles := k
  cycleLen := fun i ↦ if i.val = 0 then 2 * k + 3 else 2
  numCycles_pos := by omega
  two_le_cycleLen := fun i ↦ by split <;> omega
  cycleLen_antitone := fun i j hij ↦ by
    dsimp only
    have hval : i.val ≤ j.val := hij
    split <;> split <;> omega

/-- Exact optimal broadcast time on `tightApproxGraph k`: `b(v_c) = k + 2`. -/
theorem broadcastTime_center_tightApproxGraph (k : ℕ) (hk : 2 ≤ k) :
    broadcastTime (tightApproxGraph k hk).toSimpleGraph .center = k + 2 := by
  classical
  let K := tightApproxGraph k hk
  have hlb : k + 2 ≤ broadcastTime K.toSimpleGraph .center := by
    let i0 : Fin K.numCycles := ⟨0, by change 0 < k; omega⟩
    have h := lemma1_cycle_lower_bound_two_mul K i0
    change (2 * k + 3) + 2 * (0 + 1) - 1 ≤ 2 * broadcastTime K.toSimpleGraph .center at h
    omega
  have hub : broadcastTime K.toSimpleGraph .center ≤ k + 2 := by
    -- Call `C_1` at rounds `0` and `1` (capacity `(k+2) + (k+1) = 2k+3`), and each `C_{i+1}`
    -- (`i ≥ 1`) at round `i + 1 ≤ k` (capacity `k + 2 - (i + 1) ≥ 2`).
    let R : Fin K.numCycles → Finset (Fin (k + 2)) := fun i ↦
      if i.val = 0 then {⟨0, by omega⟩, ⟨1, by omega⟩}
      else {⟨i.val + 1, by have hi : i.val < k := i.isLt; omega⟩}
    have h01 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨1, by omega⟩ := by
      intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    have hS : Nonempty (BroadcastScheme K.toSimpleGraph .center (k + 2)) := by
      refine K.exists_scheme_from_center_of_schedule (k + 2) R ?_ ?_ ?_
      · intro i
        dsimp only [R]
        split
        · rw [Finset.card_pair h01]; omega
        · rw [Finset.card_singleton]; omega
      · intro i j hij
        rw [Finset.disjoint_left]
        intro r hri hrj
        dsimp only [R] at hri hrj
        by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
        · exact hij (Fin.ext (hi0.trans hj0.symm))
        · simp only [hi0, hj0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hri hrj
          rcases hri with rfl | rfl <;> have hval := congrArg Fin.val hrj <;>
            dsimp only at hval <;> omega
        · simp only [hi0, hj0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hri hrj
          rcases hrj with rfl | rfl <;> have hval := congrArg Fin.val hri <;>
            dsimp only at hval <;> omega
        · simp only [hi0, hj0, ↓reduceIte, Finset.mem_singleton] at hri hrj
          have hval := congrArg Fin.val (hri.symm.trans hrj)
          dsimp only at hval
          exact hij (Fin.ext (by omega))
      · intro i
        change (if i.val = 0 then 2 * k + 3 else 2) ≤ ∑ r ∈ R i, (k + 2 - r.val)
        dsimp only [R]
        split
        · rw [Finset.sum_pair h01]; dsimp only; omega
        · rw [Finset.sum_singleton]; dsimp only
          have hi : i.val < k := i.isLt; omega
    obtain ⟨S⟩ := hS
    exact broadcastTime_le_of_scheme S
  exact le_antisymm hub hlb

/-- Exact `SIMPLE-K-CYCLE` broadcast time on `tightApproxGraph k`:
`t_A(v_c) = ⌈(3k + 3) / 2⌉ = (3k + 4) / 2`. -/
theorem simpleKCycleTimeCenter_tightApproxGraph (k : ℕ) (hk : 2 ≤ k) :
    simpleKCycleTimeCenter (tightApproxGraph k hk) = (3 * k + 4) / 2 := by
  apply le_antisymm
  · refine simpleKCycleTimeCenter_le fun i ↦ ?_
    change cycleFinishCenter k i.val (if i.val = 0 then 2 * k + 3 else 2) ≤ (3 * k + 4) / 2
    have hi : i.val < k := i.isLt
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]
      rw [cycleFinishCenter_of_gt (by omega)]
      omega
    · simp only [h0, ↓reduceIte]
      rw [cycleFinishCenter_of_le hk]
      omega
  · let i0 : Fin (tightApproxGraph k hk).numCycles := ⟨0, by change 0 < k; omega⟩
    have hle := cycleFinishCenter_le_simpleKCycleTimeCenter (tightApproxGraph k hk) i0
    have hle' : cycleFinishCenter k 0 (2 * k + 3) ≤
        simpleKCycleTimeCenter (tightApproxGraph k hk) := hle
    rw [cycleFinishCenter_of_gt (by omega)] at hle'
    omega

/-- **Asymptotic `1.5`-Tightness (repaired Appendix Theorem)** (`main.tex:444, 446-459`):
for every `ε > 0`, there exists a `k`-cycle graph `K` (namely `tightApproxGraph k` for
sufficiently large `k`) whose `SIMPLE-K-CYCLE` approximation ratio satisfies
`3 / 2 - ε < t_A(v_c, K) / b(v_c, K) < 3 / 2`. -/
theorem approx_ratio_approaches_three_halves :
    ∀ ε : ℝ, 0 < ε → ∃ K : KCycleGraph,
      (3 : ℝ) / 2 - ε <
        (simpleKCycleTimeCenter K : ℝ) / (broadcastTime K.toSimpleGraph .center : ℝ) ∧
      (simpleKCycleTimeCenter K : ℝ) / (broadcastTime K.toSimpleGraph .center : ℝ) <
        (3 : ℝ) / 2 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / (2 * ε))
  let k : ℕ := max 2 N
  have hk2 : 2 ≤ k := le_max_left 2 N
  let K := tightApproxGraph k hk2
  refine ⟨K, ?_, (theorem1_center_approx_ratio K).2⟩
  rw [simpleKCycleTimeCenter_tightApproxGraph k hk2, broadcastTime_center_tightApproxGraph k hk2]
  have hk_gt : 3 / (2 * ε) < (k : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_right 2 N)
  have hden_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 2)
  rw [lt_div_iff₀ hden_pos]
  have hnat : 3 * k + 3 ≤ 2 * ((3 * k + 4) / 2) := by omega
  have hcast : ((3 * k + 3 : ℕ) : ℝ) ≤ ((2 * ((3 * k + 4) / 2) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast ⊢
  have hmul : 3 < 2 * ε * (k : ℝ) := by
    have h2e : (0 : ℝ) < 2 * ε := by linarith
    have := (div_lt_iff₀ h2e).mp hk_gt
    linarith
  nlinarith

/-! ### Exact `l_1 = 2k + 2` Tightness Family and `3/2` Limit -/

/-- A `k`-cycle graph (`k ≥ 2`) with one long cycle `l_1 = 2k + 2` and `k - 1` triangles
`l_2 = … = l_k = 2`. On this family, `b(v_c) = k + 2` while
`t_A(v_c) = ⌈(3k + 2) / 2⌉ = (3k + 3) / 2`, so `t_A(v_c) / b(v_c) → 3/2` as `k → ∞`. -/
def tightApproxFamily (k : ℕ) (hk : 2 ≤ k) : KCycleGraph where
  numCycles := k
  cycleLen := fun i ↦ if i.val = 0 then 2 * k + 2 else 2
  numCycles_pos := by omega
  two_le_cycleLen := fun i ↦ by split <;> omega
  cycleLen_antitone := fun i j hij ↦ by
    dsimp only
    have hval : i.val ≤ j.val := hij
    split <;> split <;> omega

/-- Number of cycles in `tightApproxFamily k hk`. -/
theorem tightApproxFamily_numCycles (k : ℕ) (hk : 2 ≤ k) :
    (tightApproxFamily k hk).numCycles = k := by rfl

/-- Cycle lengths in `tightApproxFamily k hk`: `l_1 = 2k + 2` and `l_2 = … = l_k = 2`. -/
theorem tightApproxFamily_cycleLen (k : ℕ) (hk : 2 ≤ k)
    (i : Fin (tightApproxFamily k hk).numCycles) :
    (tightApproxFamily k hk).cycleLen i = if i.val = 0 then 2 * k + 2 else 2 := by rfl

/-- Exact optimal broadcast time on `tightApproxFamily k`: `b(v_c) = k + 2`. -/
theorem broadcastTime_center_tightApproxFamily (k : ℕ) (hk : 2 ≤ k) :
    broadcastTime (tightApproxFamily k hk).toSimpleGraph .center = k + 2 := by
  classical
  let K := tightApproxFamily k hk
  have hlb : k + 2 ≤ broadcastTime K.toSimpleGraph .center := by
    let i0 : Fin K.numCycles := ⟨0, by change 0 < k; omega⟩
    have h := lemma1_cycle_lower_bound_two_mul K i0
    change (2 * k + 2) + 2 * (0 + 1) - 1 ≤ 2 * broadcastTime K.toSimpleGraph .center at h
    omega
  have hub : broadcastTime K.toSimpleGraph .center ≤ k + 2 := by
    let R : Fin K.numCycles → Finset (Fin (k + 2)) := fun i ↦
      if i.val = 0 then {⟨0, by omega⟩, ⟨1, by omega⟩}
      else {⟨i.val + 1, by have hi : i.val < k := i.isLt; omega⟩}
    have h01 : (⟨0, by omega⟩ : Fin (k + 2)) ≠ ⟨1, by omega⟩ := by
      intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    have hS : Nonempty (BroadcastScheme K.toSimpleGraph .center (k + 2)) := by
      refine K.exists_scheme_from_center_of_schedule (k + 2) R ?_ ?_ ?_
      · intro i
        dsimp only [R]
        split
        · rw [Finset.card_pair h01]; omega
        · rw [Finset.card_singleton]; omega
      · intro i j hij
        rw [Finset.disjoint_left]
        intro r hri hrj
        dsimp only [R] at hri hrj
        by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
        · exact hij (Fin.ext (hi0.trans hj0.symm))
        · simp only [hi0, hj0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hri hrj
          rcases hri with rfl | rfl <;> have hval := congrArg Fin.val hrj <;>
            dsimp only at hval <;> omega
        · simp only [hi0, hj0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hri hrj
          rcases hrj with rfl | rfl <;> have hval := congrArg Fin.val hri <;>
            dsimp only at hval <;> omega
        · simp only [hi0, hj0, ↓reduceIte, Finset.mem_singleton] at hri hrj
          have hval := congrArg Fin.val (hri.symm.trans hrj)
          dsimp only at hval
          exact hij (Fin.ext (by omega))
      · intro i
        change (if i.val = 0 then 2 * k + 2 else 2) ≤ ∑ r ∈ R i, (k + 2 - r.val)
        dsimp only [R]
        split
        · rw [Finset.sum_pair h01]; dsimp only; omega
        · rw [Finset.sum_singleton]; dsimp only
          have hi : i.val < k := i.isLt; omega
    obtain ⟨S⟩ := hS
    exact broadcastTime_le_of_scheme S
  exact le_antisymm hub hlb

/-- Exact `SIMPLE-K-CYCLE` broadcast time on `tightApproxFamily k`:
`t_A(v_c) = ⌈(3k + 2) / 2⌉ = (3k + 3) / 2`. -/
theorem simpleKCycleTimeCenter_tightApproxFamily (k : ℕ) (hk : 2 ≤ k) :
    simpleKCycleTimeCenter (tightApproxFamily k hk) = (3 * k + 3) / 2 := by
  apply le_antisymm
  · refine simpleKCycleTimeCenter_le fun i ↦ ?_
    change cycleFinishCenter k i.val (if i.val = 0 then 2 * k + 2 else 2) ≤ (3 * k + 3) / 2
    have hi : i.val < k := i.isLt
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]
      rw [cycleFinishCenter_of_gt (by omega)]
      omega
    · simp only [h0, ↓reduceIte]
      rw [cycleFinishCenter_of_le hk]
      omega
  · let i0 : Fin (tightApproxFamily k hk).numCycles := ⟨0, by change 0 < k; omega⟩
    have hle := cycleFinishCenter_le_simpleKCycleTimeCenter (tightApproxFamily k hk) i0
    have hle' : cycleFinishCenter k 0 (2 * k + 2) ≤
        simpleKCycleTimeCenter (tightApproxFamily k hk) := hle
    rw [cycleFinishCenter_of_gt (by omega)] at hle'
    omega

/-- Explicit `ε`-`N` asymptotic `3/2`-tightness on the `l_1 = 2k + 2, l_2 = … = l_k = 2` family:
for every `ε > 0`, there exists `N ≥ 2` such that for all `k ≥ N`,
`3/2 - ε < t_A(v_c) / b(v_c) < 3/2` on `tightApproxFamily k`. -/
theorem tightApproxFamily_ratio_eventually :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 2 ≤ N ∧ ∀ (k : ℕ) (hk : 2 ≤ k), N ≤ k →
      (3 : ℝ) / 2 - ε <
        (simpleKCycleTimeCenter (tightApproxFamily k hk) : ℝ) /
          (broadcastTime (tightApproxFamily k hk).toSimpleGraph .center : ℝ) ∧
      (simpleKCycleTimeCenter (tightApproxFamily k hk) : ℝ) /
          (broadcastTime (tightApproxFamily k hk).toSimpleGraph .center : ℝ) <
        (3 : ℝ) / 2 := by
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 / ε)
  refine ⟨max 2 N0, le_max_left 2 N0, fun k hk hNk ↦ ?_⟩
  refine ⟨?_, (theorem1_center_approx_ratio (tightApproxFamily k hk)).2⟩
  rw [simpleKCycleTimeCenter_tightApproxFamily k hk,
    broadcastTime_center_tightApproxFamily k hk]
  have hk_gt : 2 / ε < (k : ℝ) :=
    lt_of_lt_of_le hN0 (by exact_mod_cast (le_max_right 2 N0).trans hNk)
  have hden_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 2)
  rw [lt_div_iff₀ hden_pos]
  have hnat : 3 * k + 2 ≤ 2 * ((3 * k + 3) / 2) := by omega
  have hcast : ((3 * k + 2 : ℕ) : ℝ) ≤ ((2 * ((3 * k + 3) / 2) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast ⊢
  have hmul : 2 < ε * (k : ℝ) := by
    have hkε : 2 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk_gt
    linarith
  nlinarith

/-- Explicit limit `t_A(v_c) / b(v_c) → 3/2` as `k → ∞` on the `l_1 = 2k + 2, l_2 = … = l_k = 2`
family `tightApproxFamily k`. -/
theorem tightApproxFamily_ratio_tendsto :
    Filter.Tendsto
      (fun k : ℕ ↦
        if hk : 2 ≤ k then
          (simpleKCycleTimeCenter (tightApproxFamily k hk) : ℝ) /
            (broadcastTime (tightApproxFamily k hk).toSimpleGraph .center : ℝ)
        else 0)
      Filter.atTop (nhds ((3 : ℝ) / 2)) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hε : (0 : ℝ) < (3 : ℝ) / 2 - b := by linarith
    obtain ⟨N, hN2, hN⟩ := tightApproxFamily_ratio_eventually ((3 : ℝ) / 2 - b) hε
    rw [Filter.eventually_atTop]
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk2 : 2 ≤ k := hN2.trans hk
    simp only [dite_eq_left_of_eq_true (eq_true hk2)]
    have hlow := (hN k hk2 hk).1
    linarith
  · rw [Filter.eventually_atTop]
    refine ⟨2, fun k hk2 ↦ ?_⟩
    simp only [dite_eq_left_of_eq_true (eq_true hk2)]
    exact (theorem1_center_approx_ratio (tightApproxFamily k hk2)).2.trans hb

/-! ### Optimality of `SIMPLE-K-CYCLE` (`main.tex:461-476`) -/

/-- Helper: if `l_i = l_{i+1} + 2` for all `i + 1 < k`, then `l_i = l_{k-1} + 2 * (k - 1 - i)`. -/
private theorem cycleLen_stepTwo_formula (K : KCycleGraph)
    (hstep : ∀ i : Fin K.numCycles, (hi : i.val + 1 < K.numCycles) →
      K.cycleLen i = K.cycleLen ⟨i.val + 1, hi⟩ + 2) :
    ∀ i : Fin K.numCycles,
      K.cycleLen i =
        K.cycleLen ⟨K.numCycles - 1, Nat.sub_lt K.numCycles_pos Nat.one_pos⟩ +
          2 * (K.numCycles - 1 - i.val) := by
  let last : Fin K.numCycles := ⟨K.numCycles - 1, Nat.sub_lt K.numCycles_pos Nat.one_pos⟩
  suffices h : ∀ d (i : Fin K.numCycles), K.numCycles - 1 - i.val = d →
      K.cycleLen i = K.cycleLen last + 2 * d by
    intro i; exact h (K.numCycles - 1 - i.val) i rfl
  intro d
  induction d with
  | zero =>
    intro i hi
    have heq : i = last := Fin.ext (by have := i.isLt; dsimp only [last]; omega)
    rw [heq, mul_zero, add_zero]
  | succ d ih =>
    intro i hi
    have hlt : i.val + 1 < K.numCycles := by omega
    have h1 := hstep i hlt
    have h2 := ih ⟨i.val + 1, hlt⟩ (by dsimp only; omega)
    omega

/-- **Appendix Optimality Theorem, Case 1 (`t_A(v_c) ≥ 2k` and `l_i = l_{i+1} + 2`)**
(`main.tex:471-472`, `arXiv:2509.26426`): whenever consecutive cycle lengths differ by `2` and
`t_A(v_c) ≥ 2k`, `SIMPLE-K-CYCLE` produces an optimal broadcast scheme from `center`. -/
theorem simpleKCycle_optimal_stepTwo (K : KCycleGraph)
    (hstep : ∀ i : Fin K.numCycles, (hi : i.val + 1 < K.numCycles) →
      K.cycleLen i = K.cycleLen ⟨i.val + 1, hi⟩ + 2)
    (hge : 2 * K.numCycles ≤ simpleKCycleTimeCenter K) :
    simpleKCycleTimeCenter K = broadcastTime K.toSimpleGraph .center := by
  have hform := cycleLen_stepTwo_formula K hstep
  set k := K.numCycles
  set last : Fin k := ⟨k - 1, Nat.sub_lt K.numCycles_pos Nat.one_pos⟩
  set lk := K.cycleLen last
  have hk_pos : 1 ≤ k := K.numCycles_pos
  have hform' : ∀ i : Fin k, K.cycleLen i = lk + 2 * (k - 1 - i.val) := hform
  -- Exact value `t_A(v_c) = (3 * k + lk - 1) / 2` and `lk ≥ k + 1`.
  have hlk_gt : k + 1 ≤ lk := by
    by_contra hlt
    have hle_k : lk ≤ k := by omega
    have hsup : simpleKCycleTimeCenter K ≤ 2 * k - 1 := by
      refine simpleKCycleTimeCenter_le fun i ↦ ?_
      change cycleFinishCenter k i.val (K.cycleLen i) ≤ 2 * k - 1
      have hli := hform' i
      have hi := i.isLt
      by_cases hle : K.cycleLen i ≤ k
      · rw [cycleFinishCenter_of_le hle]; omega
      · rw [cycleFinishCenter_of_gt (by omega)]; omega
    omega
  have htA_eq : simpleKCycleTimeCenter K = (3 * k + lk - 1) / 2 := by
    apply le_antisymm
    · refine simpleKCycleTimeCenter_le fun i ↦ ?_
      change cycleFinishCenter k i.val (K.cycleLen i) ≤ (3 * k + lk - 1) / 2
      have hli := hform' i
      have hi := i.isLt
      rw [cycleFinishCenter_of_gt (by omega)]
      omega
    · have hle := cycleFinishCenter_le_simpleKCycleTimeCenter K last
      change cycleFinishCenter k (k - 1) lk ≤ simpleKCycleTimeCenter K at hle
      rw [cycleFinishCenter_of_gt (by omega)] at hle
      omega
  -- Sum of cycle lengths is `k * (lk + k - 1)`.
  have hsum_len : ∑ i : Fin k, K.cycleLen i = k * (lk + k - 1) := by
    have h1 : ∑ i : Fin k, K.cycleLen i = ∑ i : Fin k, (lk + 2 * (k - 1 - i.val)) :=
      Finset.sum_congr rfl fun i _ ↦ hform' i
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum]
    have hsum_rev : 2 * ∑ i : Fin k, (k - 1 - i.val) = k * (k - 1) := by
      clear h1 hform hform' htA_eq hlk_gt hge hstep lk last
      induction k with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_cancel]
        have hstep_sum : ∑ x : Fin n, (n - (x.val + 1)) = ∑ x : Fin n, (n - 1 - x.val) :=
          Finset.sum_congr rfl fun x _ ↦ by omega
        rw [hstep_sum, mul_add, ih]
        cases n with
        | zero => simp
        | succ m =>
          have h1 : 1 ≤ m + 1 := by omega
          zify [h1]
          ring
    rw [hsum_rev]
    zify [(by omega : 1 ≤ lk + k), (by omega : 1 ≤ k)]
    ring
  -- By `sum_cycleLen_le_two_mul_cap`, no broadcast scheme from `center` finishes in `< t_A`.
  apply le_antisymm
  · obtain ⟨S⟩ := exists_broadcastScheme_broadcastTime K.connected .center
    set T := broadcastTime K.toSimpleGraph .center
    by_contra hlt
    have hT_le : T ≤ simpleKCycleTimeCenter K - 1 := by omega
    by_cases h2k : 2 * k ≤ T + 1
    · have hcap := sum_cycleLen_le_two_mul_cap K T S h2k
      change ∑ i : Fin k, K.cycleLen i ≤ k * (2 * T - 2 * k + 1) at hcap
      rw [hsum_len] at hcap
      have hbound : 2 * T - 2 * k + 1 ≤ lk + k - 2 := by omega
      have hstrict : k * (2 * T - 2 * k + 1) < k * (lk + k - 1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hk_pos
      omega
    · have hcap := sum_cycleLen_le_triangular K T S
      change ∑ i : Fin k, K.cycleLen i ≤ T * (T + 1) / 2 at hcap
      rw [hsum_len] at hcap
      -- `T ≤ 2k - 2`, so `T*(T + 1) ≤ (2k - 2)*(2k - 1) < 2*k*(lk + k - 1)`.
      have h2T : T * (T + 1) ≤ (2 * k - 2) * (2 * k - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hlt_sq : (2 * k - 2) * (2 * k - 1) < 2 * (k * (lk + k - 1)) := by
        zify [(by omega : 2 ≤ 2 * k), (by omega : 1 ≤ 2 * k), (by omega : 1 ≤ lk + k)]
        nlinarith
      omega
  · exact broadcastTime_le_simpleKCycleTime K .center

/-- **Appendix Optimality Theorem, Case 2 (`t_A(v_c) < 2k`)** (`main.tex:467, 474-475`,
`arXiv:2509.26426`): for any `1 ≤ p < k`, if the cycle lengths satisfy the exact `main.tex:467`
profile `l_i = k + 2p - 2i` for `0 ≤ i < p` (1-indexed: `k + 2p - 2i + 2`) and
`l_j = p + k - j` for `p ≤ j < k` (1-indexed: `p + k - j + 1`), then
`t_A(v_c) = p + k < 2k` and `SIMPLE-K-CYCLE` is optimal (`t_A(v_c) = b(v_c, G)`). -/
theorem simpleKCycle_optimal_lt_two_mul (K : KCycleGraph) (p : ℕ)
    (hp1 : 1 ≤ p) (hpk : p < K.numCycles)
    (hhi : ∀ i : Fin K.numCycles, i.val < p → K.cycleLen i = K.numCycles + 2 * p - 2 * i.val)
    (hlo : ∀ i : Fin K.numCycles, p ≤ i.val → K.cycleLen i = p + K.numCycles - i.val) :
    simpleKCycleTimeCenter K = p + K.numCycles ∧
      simpleKCycleTimeCenter K < 2 * K.numCycles ∧
      simpleKCycleTimeCenter K = broadcastTime K.toSimpleGraph .center := by
  set k := K.numCycles
  -- Step 1: exact `t_A(v_c) = p + k`.
  have htA : simpleKCycleTimeCenter K = p + k := by
    apply le_antisymm
    · refine simpleKCycleTimeCenter_le fun i ↦ ?_
      change cycleFinishCenter k i.val (K.cycleLen i) ≤ p + k
      by_cases hip : i.val < p
      · have hli := hhi i hip
        rw [cycleFinishCenter_of_gt (by omega)]
        omega
      · have hli := hlo i (Nat.not_lt.mp hip)
        rw [cycleFinishCenter_of_le (by omega)]
        omega
    · let i0 : Fin k := ⟨0, K.numCycles_pos⟩
      have hle := cycleFinishCenter_le_simpleKCycleTimeCenter K i0
      change cycleFinishCenter k 0 (K.cycleLen i0) ≤ simpleKCycleTimeCenter K at hle
      have hli : K.cycleLen i0 = k + 2 * p := by
        have := hhi i0 (by dsimp only [i0]; omega)
        dsimp only [i0] at this; omega
      rw [cycleFinishCenter_of_gt (by omega)] at hle
      omega
  -- Step 2: `∑ i, l_i = (p + k) * (p + k + 1) / 2` (exact triangular saturation!).
  have hsum : 2 * ∑ i : Fin k, K.cycleLen i = (p + k) * (p + k + 1) := by
    -- Split `Fin k` into `i < p` and `i ≥ p`.
    let S1 : Finset (Fin k) := Finset.univ.filter fun i ↦ i.val < p
    let S2 : Finset (Fin k) := Finset.univ.filter fun i ↦ ¬(i.val < p)
    have hsplit : ∑ i : Fin k, K.cycleLen i =
        (∑ i ∈ S1, K.cycleLen i) + (∑ i ∈ S2, K.cycleLen i) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i.val < p)
        K.cycleLen).symm
    have hS1 : ∑ i ∈ S1, K.cycleLen i = ∑ j ∈ Finset.range p, (k + 2 * p - 2 * j) := by
      refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro a _ b _ hab; exact Fin.ext hab
      · intro j hj
        have hjp : j < p := Finset.mem_range.mp hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjp⟩, rfl⟩
      · intro i hi; exact hhi i (Finset.mem_filter.mp hi).2
    have hS2 : ∑ i ∈ S2, K.cycleLen i = ∑ j ∈ Finset.range (k - p), (k - j) := by
      refine Finset.sum_bij (fun i _ ↦ i.val - p) ?_ ?_ ?_ ?_
      · intro i hi
        have hge : p ≤ i.val := Nat.not_lt.mp (Finset.mem_filter.mp hi).2
        have hilt : i.val < k := i.isLt
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab
        have hga : p ≤ a.val := Nat.not_lt.mp (Finset.mem_filter.mp ha).2
        have hgb : p ≤ b.val := Nat.not_lt.mp (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      · intro j hj
        have hjm : j < k - p := Finset.mem_range.mp hj
        exact ⟨⟨p + j, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩
      · intro i hi
        have hge : p ≤ i.val := Nat.not_lt.mp (Finset.mem_filter.mp hi).2
        have := hlo i hge
        omega
    have hval1 : 2 * ∑ j ∈ Finset.range p, (k + 2 * p - 2 * j) = 2 * p * (k + p + 1) := by
      suffices ∀ m ≤ p, 2 * ∑ j ∈ Finset.range m, (k + 2 * p - 2 * j) =
          2 * m * (k + 2 * p + 1 - m) by
        have h := this p le_rfl
        have : k + 2 * p + 1 - p = k + p + 1 := by omega
        rwa [this] at h
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, mul_add, ih (by omega)]
        zify [(by omega : 2 * m ≤ k + 2 * p), (by omega : m ≤ k + 2 * p + 1),
          (by omega : m + 1 ≤ k + 2 * p + 1)]
        ring
    have hval2 : 2 * ∑ j ∈ Finset.range (k - p), (k - j) = (k - p) * (k + p + 1) := by
      suffices ∀ n ≤ k, 2 * ∑ j ∈ Finset.range n, (k - j) = n * (2 * k + 1 - n) by
        have h := this (k - p) (by omega)
        have hsub : 2 * k + 1 - (k - p) = k + p + 1 := by omega
        rwa [hsub] at h
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, mul_add, ih (by omega)]
        zify [(by omega : n ≤ k), (by omega : n ≤ 2 * k + 1),
          (by omega : n + 1 ≤ 2 * k + 1)]
        ring
    rw [hsplit, hS1, hS2, mul_add, hval1, hval2]
    zify [(by omega : p ≤ k)]
    ring
  -- Step 3: conclude optimality via `sum_cycleLen_le_triangular`.
  refine ⟨htA, by omega, ?_⟩
  apply le_antisymm
  · obtain ⟨S⟩ := exists_broadcastScheme_broadcastTime K.connected .center
    set T := broadcastTime K.toSimpleGraph .center
    have hcap : ∑ i : Fin k, K.cycleLen i ≤ T * (T + 1) / 2 := sum_cycleLen_le_triangular K T S
    have h2 : (p + k) * (p + k + 1) ≤ T * (T + 1) := by omega
    by_contra hlt
    have hT_le : T + 1 ≤ p + k := by omega
    have hstrict : T * (T + 1) < (p + k) * (p + k + 1) := by nlinarith
    omega
  · exact broadcastTime_le_simpleKCycleTime K .center

/-- Clarification of the arithmetic typo on `main.tex:475`: for the `t_A(v_c) < 2k` optimality
family defined on `main.tex:467` (`l_1 = k + 2p`, `l_k = p + 1`), the true offset is
`l_1 = l_k + p + k - 1`, whereas the literal equation `l_1 = l_k + 2p + k - 1` from `main.tex:475`
would force `l_k = 1`, contradicting `l_k ≥ 2`. -/
theorem appendix_line475_offset_correction (k p l1 lk : ℕ) (hp : 1 ≤ p) (hpk : p < k)
    (hl1 : l1 = k + 2 * p) :
    (lk = p + 1 → l1 = lk + p + k - 1) ∧
    (l1 = lk + 2 * p + k - 1 → lk < 2) := by
  omega

/-! ### Joint Non-Vacuity Witness -/

/-- Non-degenerate `3`-cycle graph with strictly decreasing cycle lengths `[8, 6, 4]`
(`k = 3`, `l_1 = 8 > l_2 = 6 > l_3 = 4 ≥ 2`, `l_i = l_{i+1} + 2`, and `t_A(v_c) = 6 = 2k`). -/
@[expose]
def exampleKCycleGraph : KCycleGraph where
  numCycles := 3
  cycleLen := fun i ↦ match i.val with
    | 0 => 8
    | 1 => 6
    | _ => 4
  numCycles_pos := by decide
  two_le_cycleLen := fun i ↦ by fin_cases i <;> decide
  cycleLen_antitone := fun i j hij ↦ by
    have hval : i.val ≤ j.val := hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- Joint non-vacuity witness instantiating `Theorem 1`, `Theorem 2`, `Lemma 1`, repaired
`Lemma 2`, and the Appendix `l_i = l_{i+1} + 2` optimality theorem on the non-degenerate
`3`-cycle graph `exampleKCycleGraph` (`l = [8, 6, 4]`), with non-central originator `u` on `C_1`
at distance `d = 2` from `center`. -/
theorem joint_non_vacuity_witness :
    let K := exampleKCycleGraph
    let u : KCycleVertex K := .cycle ⟨0, by decide⟩ ⟨1, by decide⟩
    Fintype.card (KCycleVertex K) = 19 ∧
    K.toSimpleGraph.dist u .center = 2 ∧
    simpleKCycleTimeCenter K = 6 ∧
    broadcastTime K.toSimpleGraph .center = 6 ∧
    (simpleKCycleTimeCenter K : ℝ) / (broadcastTime K.toSimpleGraph .center : ℝ) < (3 : ℝ) / 2 ∧
    (simpleKCycleTime K u : ℝ) / (broadcastTime K.toSimpleGraph u : ℝ) < (3 : ℝ) / 2 := by
  let K := exampleKCycleGraph
  let u : KCycleVertex K := .cycle ⟨0, by decide⟩ ⟨1, by decide⟩
  have hcard : Fintype.card (KCycleVertex K) = 19 := by
    rw [K.card_vertex]
    decide
  have hdist : K.toSimpleGraph.dist u .center = 2 := by
    rw [K.dist_cycle_center]
    decide
  have htA : simpleKCycleTimeCenter K = 6 := by
    decide
  have hopt : broadcastTime K.toSimpleGraph .center = 6 := by
    have heq := simpleKCycle_optimal_stepTwo K
      (fun i hi ↦ by
        fin_cases i
        · rfl
        · rfl
        · exfalso; exact Nat.not_lt.mpr le_rfl hi)
      (by rw [htA]; decide)
    omega
  exact ⟨hcard, hdist, htA, hopt, (theorem1_center_approx_ratio K).2,
    (simpleKCycle_approx_ratio K u).2⟩

end Papers.arxiv_2509_26426

end
