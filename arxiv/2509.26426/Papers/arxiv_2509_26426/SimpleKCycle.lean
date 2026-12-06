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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2509_26426.OriginatorComparison

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The `SIMPLE-K-CYCLE` Algorithm and `1.5`-Approximation Theorems

Formalizes `Algorithm 1` (`SIMPLE-K-CYCLE`, Section 3),
`Theorem 1` (Section 4, `main.tex:178-222`: broadcasting from the central vertex `v_c`), and
`Theorem 2` (Section 5, `main.tex:229-276`: broadcasting from a non-central cycle vertex `u`)
from Bringolf, Ehresmann, and Harutyunyan (`arXiv:2509.26426`).

## Main definitions

* `Papers.arxiv_2509_26426.cycleFinishCenter`: exact completion time of cycle `C_{i+1}`
  under `SIMPLE-K-CYCLE` when the originator is `v_c`.
* `Papers.arxiv_2509_26426.cycleFinishFromCycle`: exact completion time of cycle `C_{i+1}`
  under `SIMPLE-K-CYCLE` when the originator lies on `C_{m+1}` at distance `d` from `v_c`.
* `Papers.arxiv_2509_26426.simpleKCycleTimeCenter`, `simpleKCycleTimeCycle`, `simpleKCycleTime`:
  the broadcast time `t_A(u, G)` achieved by `SIMPLE-K-CYCLE`.
* `Papers.arxiv_2509_26426.simpleKCycleCenterCalls`, `simpleKCycleCycleCalls`: candidate
  1-indexed call times made by `v_c` to each cycle in `Algorithm 1`.
* `Papers.arxiv_2509_26426.simpleKCycleCenterCallsExact`, `simpleKCycleCycleCallsExact`:
  length-aware 1-indexed call times suppressing the second call (`none`) whenever the cycle has
  no remaining uninformed vertices at the candidate second call time.

## Main results

* `Papers.arxiv_2509_26426.simpleKCycle_exists_scheme_center`,
  `Papers.arxiv_2509_26426.simpleKCycle_exists_scheme_cycle`,
  `Papers.arxiv_2509_26426.simpleKCycle_exists_scheme`: constructive verification that
  `SIMPLE-K-CYCLE` produces a valid telephone broadcast scheme finishing in `t_A(u, G)` rounds.
* `Papers.arxiv_2509_26426.theorem1_center_approx_ratio`: `Theorem 1`,
  `t_A(v_c) / b(v_c, G) ≤ 3/2 - 1 / (2 * b(v_c, G)) < 3/2`.
* `Papers.arxiv_2509_26426.theorem2_cycle_approx_ratio`: `Theorem 2`,
  `t_A(u) / b(u, G) ≤ 3/2 - 1 / (2 * b(u, G)) < 3/2` for every cycle vertex `u ≠ v_c`.
* `Papers.arxiv_2509_26426.simpleKCycle_approx_ratio` & `simpleKCycle_graph_approx_ratio`:
  unified vertex-level and graph-level `(1.5 - ε)`-approximation theorems.
-/

public section

namespace Papers.arxiv_2509_26426

/-- The 1-indexed pair `(t₁, t₂) = (i + 1, k + i + 1)` of candidate time units at which `v_c`
calls cycle `C_{i+1}` in `Algorithm 1` (`SIMPLE-K-CYCLE`, `main.tex:139-144`) when `u = v_c`. -/
@[expose]
def simpleKCycleCenterCalls (k i : ℕ) : ℕ × ℕ :=
  (i + 1, k + i + 1)

/-- The 1-indexed candidate call schedule `(firstCall, secondCall)` of `v_c` to cycle `C_{i+1}` in
`Algorithm 1` (`SIMPLE-K-CYCLE`, `main.tex:150-158`) when the originator lies on `C_{m+1}` at
distance `d` from `v_c`: cycles `i < m` are called at `d + i + 1` and `d + k + i`, cycle `m` is
skipped in the first pass (`none`) and candidate-called at `d + k + m`, and cycles `i > m` are
called at `d + i` and `d + k + i`. -/
@[expose]
def simpleKCycleCycleCalls (k d m i : ℕ) : Option ℕ × ℕ :=
  (if i < m then some (d + i + 1) else if i = m then none else some (d + i), d + k + i)

/-- Length-aware 1-indexed call schedule `(firstCall, secondCall)` of `v_c` to cycle `C_{i+1}`
in `Algorithm 1` (`SIMPLE-K-CYCLE`) when `u = v_c`, suppressing the second call (`none`) when
the first wave has already informed all `l` vertices before time unit `k + i + 1` (`l ≤ k`). -/
@[expose]
def simpleKCycleCenterCallsExact (k i l : ℕ) : ℕ × Option ℕ :=
  (i + 1, if k < l then some (k + i + 1) else none)

/-- Length-aware 1-indexed call schedule `(firstCall, secondCall)` of `v_c` to cycle `C_{i+1}`
in `Algorithm 1` (`SIMPLE-K-CYCLE`) when the originator lies on `C_{m+1}` at distance `d` from
`v_c`, suppressing the second call (`none`) whenever cycle `C_{i+1}` has no remaining
uninformed vertices at the candidate second call time `d + k + i`. -/
@[expose]
def simpleKCycleCycleCallsExact (k d m i l : ℕ) : Option ℕ × Option ℕ :=
  if i < m then
    (some (d + i + 1), if k - 1 < l then some (d + k + i) else none)
  else if i = m then
    (none, if d + k + m - 2 < l - d then some (d + k + m) else none)
  else
    (some (d + i), if k < l then some (d + k + i) else none)

/-- Exact completion time of `0`-indexed cycle `i` of length `l` under `SIMPLE-K-CYCLE` when
the originator is `v_c` (called at time units `i + 1` and `k + i + 1`). If `l ≤ k`, the first
wave finishes before the second call at time `i + l`; otherwise it finishes at
`k + i + ⌈(l - k) / 2⌉ = k + i + (l - k + 1) / 2`. -/
@[expose]
def cycleFinishCenter (k i l : ℕ) : ℕ :=
  if l ≤ k then i + l else k + i + (l - k + 1) / 2

/-- Exact completion time of cycle `i < m` of length `l` under `SIMPLE-K-CYCLE` from a vertex on
cycle `m` at distance `d` from `v_c` (called at time units `d + i + 1` and `d + k + i`, gap
`k - 1`). -/
@[expose]
def cycleFinishBefore (k d i l : ℕ) : ℕ :=
  if l ≤ k - 1 then d + i + l else d + k - 1 + i + (l - (k - 1) + 1) / 2

/-- Exact completion time of cycle `i > m` of length `l` under `SIMPLE-K-CYCLE` from a vertex on
cycle `m` at distance `d` from `v_c` (called at time units `d + i` and `d + k + i`, gap `k`). -/
@[expose]
def cycleFinishAfter (k d i l : ℕ) : ℕ :=
  if l ≤ k then d + i - 1 + l else d + k - 1 + i + (l - k + 1) / 2

/-- Exact completion time of the originator's own cycle `m` of length `l` under `SIMPLE-K-CYCLE`
when the originator lies on `C_{m+1}` at distance `d` from `v_c` (`v_c` calls the far end of
`C_{m+1}` at time unit `d + k + m` if not already informed by the longer-side wave from `u`). -/
@[expose]
def cycleFinishOrigin (k d m l : ℕ) : ℕ :=
  if l - d ≤ d + k + m - 2 then 1 + (l - d)
  else d + k - 1 + m + (l - d - (d + k + m - 2) + 1) / 2

/-- Completion time of cycle `i` of length `l` under `SIMPLE-K-CYCLE` when the originator lies on
cycle `m` at distance `d` from `v_c`. -/
@[expose]
def cycleFinishFromCycle (k d m i l : ℕ) : ℕ :=
  if i < m then cycleFinishBefore k d i l
  else if i = m then cycleFinishOrigin k d m l
  else cycleFinishAfter k d i l

/-- Broadcast time `t_A(v_c, G)` achieved by `SIMPLE-K-CYCLE` when the originator is `center`. -/
@[expose]
def simpleKCycleTimeCenter (K : KCycleGraph) : ℕ :=
  Finset.univ.sup fun i : Fin K.numCycles ↦ cycleFinishCenter K.numCycles i.val (K.cycleLen i)

/-- Broadcast time `t_A(u, G)` achieved by `SIMPLE-K-CYCLE` when the originator is `cycle m p`. -/
@[expose]
def simpleKCycleTimeCycle (K : KCycleGraph) (m : Fin K.numCycles) (p : Fin (K.cycleLen m)) : ℕ :=
  let d := min (p.val + 1) (K.cycleLen m - p.val)
  Finset.univ.sup fun i : Fin K.numCycles ↦
    cycleFinishFromCycle K.numCycles d m.val i.val (K.cycleLen i)

/-- Broadcast time `t_A(u, G)` achieved by `SIMPLE-K-CYCLE` for an arbitrary originator `u`. -/
@[expose]
def simpleKCycleTime (K : KCycleGraph) : KCycleVertex K → ℕ
  | .center => simpleKCycleTimeCenter K
  | .cycle m p => simpleKCycleTimeCycle K m p

/-- Every cycle's completion time from `center` satisfies `cycleFinishCenter k i l ≤ t_A(v_c)`. -/
theorem cycleFinishCenter_le_simpleKCycleTimeCenter (K : KCycleGraph) (i : Fin K.numCycles) :
    cycleFinishCenter K.numCycles i.val (K.cycleLen i) ≤ simpleKCycleTimeCenter K :=
  Finset.le_sup (f := fun j : Fin K.numCycles ↦ cycleFinishCenter K.numCycles j.val (K.cycleLen j))
    (Finset.mem_univ i)

/-- Every cycle's completion time from `cycle m p` is bounded by `simpleKCycleTimeCycle K m p`. -/
theorem cycleFinishFromCycle_le_simpleKCycleTimeCycle (K : KCycleGraph) (m : Fin K.numCycles)
    (p : Fin (K.cycleLen m)) (i : Fin K.numCycles) :
    cycleFinishFromCycle K.numCycles (min (p.val + 1) (K.cycleLen m - p.val)) m.val i.val
        (K.cycleLen i) ≤
      simpleKCycleTimeCycle K m p :=
  Finset.le_sup
    (f := fun j : Fin K.numCycles ↦
      cycleFinishFromCycle K.numCycles (min (p.val + 1) (K.cycleLen m - p.val)) m.val j.val
        (K.cycleLen j))
    (Finset.mem_univ i)

/-- First call time from `center` to `0`-indexed cycle `i`. -/
theorem simpleKCycleCenterCalls_fst (k i : ℕ) : (simpleKCycleCenterCalls k i).1 = i + 1 := rfl

/-- Second call time from `center` to `0`-indexed cycle `i`. -/
theorem simpleKCycleCenterCalls_snd (k i : ℕ) : (simpleKCycleCenterCalls k i).2 = k + i + 1 := rfl

/-- First call time from `center` to cycle `i < m` when originator lies on `C_m` at distance `d`. -/
theorem simpleKCycleCycleCalls_fst_of_lt {k d m i : ℕ} (h : i < m) :
    (simpleKCycleCycleCalls k d m i).1 = some (d + i + 1) := by
  simp only [simpleKCycleCycleCalls, h, ↓reduceIte]

/-- First call time from `center` to the originator's own cycle `i = m` (`none`, skipped). -/
theorem simpleKCycleCycleCalls_fst_of_eq (k d m : ℕ) :
    (simpleKCycleCycleCalls k d m m).1 = none := by
  simp only [simpleKCycleCycleCalls, lt_irrefl, ↓reduceIte]

/-- First call time from `center` to cycle `i > m` when originator lies on `C_m` at distance `d`. -/
theorem simpleKCycleCycleCalls_fst_of_gt {k d m i : ℕ} (h : m < i) :
    (simpleKCycleCycleCalls k d m i).1 = some (d + i) := by
  have h1 : ¬(i < m) := by omega
  have h2 : i ≠ m := by omega
  simp only [simpleKCycleCycleCalls, h1, h2, ↓reduceIte]

/-- Second call time from `center` to cycle `i` when originator lies on `C_m` at distance `d`. -/
theorem simpleKCycleCycleCalls_snd (k d m i : ℕ) :
    (simpleKCycleCycleCalls k d m i).2 = d + k + i := rfl

/-- First call time in `simpleKCycleCenterCallsExact`. -/
theorem simpleKCycleCenterCallsExact_fst (k i l : ℕ) :
    (simpleKCycleCenterCallsExact k i l).1 = i + 1 := rfl

/-- Second call time in `simpleKCycleCenterCallsExact` when `k < l`. -/
theorem simpleKCycleCenterCallsExact_snd_of_gt {k i l : ℕ} (h : k < l) :
    (simpleKCycleCenterCallsExact k i l).2 = some (k + i + 1) := by
  simp only [simpleKCycleCenterCallsExact, h, ↓reduceIte]

/-- Suppressed second call (`none`) in `simpleKCycleCenterCallsExact` when `l ≤ k`. -/
theorem simpleKCycleCenterCallsExact_snd_of_le {k i l : ℕ} (h : l ≤ k) :
    (simpleKCycleCenterCallsExact k i l).2 = none := by
  have hnot : ¬(k < l) := by omega
  simp only [simpleKCycleCenterCallsExact, hnot, ↓reduceIte]

/-- Length-aware call schedule for cycle `i < m`. -/
theorem simpleKCycleCycleCallsExact_of_lt {k d m i l : ℕ} (h : i < m) :
    simpleKCycleCycleCallsExact k d m i l =
      (some (d + i + 1), if k - 1 < l then some (d + k + i) else none) := by
  simp only [simpleKCycleCycleCallsExact, h, ↓reduceIte]

/-- Length-aware call schedule for the originator's own cycle `i = m`. -/
theorem simpleKCycleCycleCallsExact_of_eq (k d m l : ℕ) :
    simpleKCycleCycleCallsExact k d m m l =
      (none, if d + k + m - 2 < l - d then some (d + k + m) else none) := by
  simp only [simpleKCycleCycleCallsExact, lt_irrefl, ↓reduceIte]

/-- Length-aware call schedule for cycle `m < i`. -/
theorem simpleKCycleCycleCallsExact_of_gt {k d m i l : ℕ} (h : m < i) :
    simpleKCycleCycleCallsExact k d m i l =
      (some (d + i), if k < l then some (d + k + i) else none) := by
  have h1 : ¬(i < m) := by omega
  have h2 : i ≠ m := by omega
  simp only [simpleKCycleCycleCallsExact, h1, h2, ↓reduceIte]

/-- Completion time of cycle `i` from `center` when `l ≤ k` (single wave). -/
theorem cycleFinishCenter_of_le {k i l : ℕ} (h : l ≤ k) :
    cycleFinishCenter k i l = i + l := by
  simp only [cycleFinishCenter, h, ↓reduceIte]

/-- Completion time of cycle `i` from `center` when `k < l` (two waves). -/
theorem cycleFinishCenter_of_gt {k i l : ℕ} (h : k < l) :
    cycleFinishCenter k i l = k + i + (l - k + 1) / 2 := by
  have hnot : ¬(l ≤ k) := by omega
  simp only [cycleFinishCenter, hnot, ↓reduceIte]

/-- Completion time of cycle `i < m` when `l ≤ k - 1` (single wave). -/
theorem cycleFinishBefore_of_le {k d i l : ℕ} (h : l ≤ k - 1) :
    cycleFinishBefore k d i l = d + i + l := by
  simp only [cycleFinishBefore, h, ↓reduceIte]

/-- Completion time of cycle `i < m` when `k - 1 < l` (two waves). -/
theorem cycleFinishBefore_of_gt {k d i l : ℕ} (h : k - 1 < l) :
    cycleFinishBefore k d i l = d + k - 1 + i + (l - (k - 1) + 1) / 2 := by
  have hnot : ¬(l ≤ k - 1) := by omega
  simp only [cycleFinishBefore, hnot, ↓reduceIte]

/-- Completion time of cycle `i > m` when `l ≤ k` (single wave). -/
theorem cycleFinishAfter_of_le {k d i l : ℕ} (h : l ≤ k) :
    cycleFinishAfter k d i l = d + i - 1 + l := by
  simp only [cycleFinishAfter, h, ↓reduceIte]

/-- Completion time of cycle `i > m` when `k < l` (two waves). -/
theorem cycleFinishAfter_of_gt {k d i l : ℕ} (h : k < l) :
    cycleFinishAfter k d i l = d + k - 1 + i + (l - k + 1) / 2 := by
  have hnot : ¬(l ≤ k) := by omega
  simp only [cycleFinishAfter, hnot, ↓reduceIte]

/-- Completion time of the originator's own cycle `m` when `l - d ≤ d + k + m - 2`. -/
theorem cycleFinishOrigin_of_le {k d m l : ℕ} (h : l - d ≤ d + k + m - 2) :
    cycleFinishOrigin k d m l = 1 + (l - d) := by
  simp only [cycleFinishOrigin, h, ↓reduceIte]

/-- Completion time of the originator's own cycle `m` when `d + k + m - 2 < l - d`. -/
theorem cycleFinishOrigin_of_gt {k d m l : ℕ} (h : d + k + m - 2 < l - d) :
    cycleFinishOrigin k d m l = d + k - 1 + m + (l - d - (d + k + m - 2) + 1) / 2 := by
  have hnot : ¬(l - d ≤ d + k + m - 2) := by omega
  simp only [cycleFinishOrigin, hnot, ↓reduceIte]

/-- `cycleFinishFromCycle` reduces to `cycleFinishBefore` for `i < m`. -/
theorem cycleFinishFromCycle_of_lt {k d m i l : ℕ} (h : i < m) :
    cycleFinishFromCycle k d m i l = cycleFinishBefore k d i l := by
  simp only [cycleFinishFromCycle, h, ↓reduceIte]

/-- `cycleFinishFromCycle` reduces to `cycleFinishOrigin` for `i = m`. -/
theorem cycleFinishFromCycle_of_eq (k d m l : ℕ) :
    cycleFinishFromCycle k d m m l = cycleFinishOrigin k d m l := by
  simp only [cycleFinishFromCycle, lt_irrefl, ↓reduceIte]

/-- `cycleFinishFromCycle` reduces to `cycleFinishAfter` for `m < i`. -/
theorem cycleFinishFromCycle_of_gt {k d m i l : ℕ} (h : m < i) :
    cycleFinishFromCycle k d m i l = cycleFinishAfter k d i l := by
  have h1 : ¬(i < m) := by omega
  have h2 : i ≠ m := by omega
  simp only [cycleFinishFromCycle, h1, h2, ↓reduceIte]

/-- Evaluation of `simpleKCycleTime` at `center`. -/
theorem simpleKCycleTime_center (K : KCycleGraph) :
    simpleKCycleTime K .center = simpleKCycleTimeCenter K := rfl

/-- Evaluation of `simpleKCycleTime` at `cycle m p`. -/
theorem simpleKCycleTime_cycle (K : KCycleGraph) (m : Fin K.numCycles) (p : Fin (K.cycleLen m)) :
    simpleKCycleTime K (.cycle m p) = simpleKCycleTimeCycle K m p := rfl

/-- Upper bound criterion for `simpleKCycleTimeCenter`. -/
theorem simpleKCycleTimeCenter_le {K : KCycleGraph} {b : ℕ}
    (h : ∀ i : Fin K.numCycles, cycleFinishCenter K.numCycles i.val (K.cycleLen i) ≤ b) :
    simpleKCycleTimeCenter K ≤ b :=
  Finset.sup_le fun i _ ↦ h i

/-- Upper bound criterion for `simpleKCycleTimeCycle`. -/
theorem simpleKCycleTimeCycle_le {K : KCycleGraph} {m : Fin K.numCycles}
    {p : Fin (K.cycleLen m)} {b : ℕ}
    (h : ∀ i : Fin K.numCycles,
      cycleFinishFromCycle K.numCycles (min (p.val + 1) (K.cycleLen m - p.val)) m.val i.val
        (K.cycleLen i) ≤ b) :
    simpleKCycleTimeCycle K m p ≤ b :=
  Finset.sup_le fun i _ ↦ h i

/-- `SIMPLE-K-CYCLE` produces a valid broadcast scheme from `center` finishing in
`simpleKCycleTimeCenter K` time units (`Algorithm 1`, `main.tex:138-144`). -/
theorem simpleKCycle_exists_scheme_center (K : KCycleGraph) :
    Nonempty (BroadcastScheme K.toSimpleGraph .center (simpleKCycleTimeCenter K)) := by
  classical
  let T := simpleKCycleTimeCenter K
  have hi_lt : ∀ i : Fin K.numCycles, i.val < T := fun i ↦ by
    have hle := cycleFinishCenter_le_simpleKCycleTimeCenter K i
    have hli := K.two_le_cycleLen i
    dsimp only [cycleFinishCenter] at hle
    split at hle <;> omega
  have hki_lt : ∀ i : Fin K.numCycles, K.numCycles < K.cycleLen i → K.numCycles + i.val < T := by
    intro i hgt
    have hle := cycleFinishCenter_le_simpleKCycleTimeCenter K i
    dsimp only [cycleFinishCenter] at hle
    have hcond : ¬(K.cycleLen i ≤ K.numCycles) := by omega
    simp only [hcond, ↓reduceIte] at hle
    omega
  let R : Fin K.numCycles → Finset (Fin T) := fun i ↦
    if hgt : K.numCycles < K.cycleLen i then
      {⟨i.val, hi_lt i⟩, ⟨K.numCycles + i.val, hki_lt i hgt⟩}
    else
      {⟨i.val, hi_lt i⟩}
  refine K.exists_scheme_from_center_of_schedule T R ?_ ?_ ?_
  · intro i
    dsimp only [R]
    split
    · rename_i hgt
      have hne : (⟨i.val, hi_lt i⟩ : Fin T) ≠ ⟨K.numCycles + i.val, hki_lt i hgt⟩ := by
        intro h
        have hval : (⟨i.val, hi_lt i⟩ : Fin T).val =
            (⟨K.numCycles + i.val, hki_lt i hgt⟩ : Fin T).val := congrArg Fin.val h
        dsimp only at hval
        have := K.numCycles_pos
        omega
      rw [Finset.card_pair hne]
      omega
    · rw [Finset.card_singleton]; omega
  · intro i j hij
    rw [Finset.disjoint_left]
    intro r hri hrj
    have hmem : ∀ (a : Fin K.numCycles), r ∈ R a →
        r.val = a.val ∨ r.val = K.numCycles + a.val := by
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
    have := i.isLt
    have := j.isLt
    exact hij (Fin.ext (by omega))
  · intro i
    have hle := cycleFinishCenter_le_simpleKCycleTimeCenter K i
    dsimp only [cycleFinishCenter] at hle
    dsimp only [R]
    split
    · rename_i hgt
      have hcond : ¬(K.cycleLen i ≤ K.numCycles) := by omega
      simp only [hcond, ↓reduceIte] at hle
      have hne : (⟨i.val, hi_lt i⟩ : Fin T) ≠ ⟨K.numCycles + i.val, hki_lt i hgt⟩ := by
        intro h
        have hval : (⟨i.val, hi_lt i⟩ : Fin T).val =
            (⟨K.numCycles + i.val, hki_lt i hgt⟩ : Fin T).val := congrArg Fin.val h
        dsimp only at hval
        have := K.numCycles_pos
        omega
      rw [Finset.sum_pair hne]
      dsimp only
      omega
    · rename_i hle_k
      have hcond : K.cycleLen i ≤ K.numCycles := by omega
      simp only [hcond, ↓reduceIte] at hle
      rw [Finset.sum_singleton]
      dsimp only
      omega

/-- Helper: construct the `SIMPLE-K-CYCLE` broadcast scheme from `cycle m p` when `p` lies on
the first half of `C_{m+1}` (`p + 1 ≤ l_m - p`, so `d = p + 1`). -/
private theorem simpleKCycle_exists_scheme_cycle_of_le (K : KCycleGraph) (m : Fin K.numCycles)
    (p : Fin (K.cycleLen m)) (hp : p.val + 1 ≤ K.cycleLen m - p.val) :
    Nonempty (BroadcastScheme K.toSimpleGraph (.cycle m p) (simpleKCycleTimeCycle K m p)) := by
  let k := K.numCycles
  let d := p.val + 1
  have hd_eq : min (p.val + 1) (K.cycleLen m - p.val) = d := min_eq_left hp
  let T := simpleKCycleTimeCycle K m p
  have hT_i : ∀ i : Fin k, cycleFinishFromCycle k d m.val i.val (K.cycleLen i) ≤ T := fun i ↦ by
    have h := cycleFinishFromCycle_le_simpleKCycleTimeCycle K m p i
    rwa [hd_eq] at h
  have hlm2 : 2 ≤ K.cycleLen m := K.two_le_cycleLen m
  have hd_pos : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  have hk_pos : 1 ≤ k := K.numCycles_pos
  -- Basic time bounds for cycle `m` and for `center`.
  have hTm : cycleFinishOrigin k d m.val (K.cycleLen m) ≤ T := by
    have h := hT_i m
    simp only [cycleFinishFromCycle, lt_irrefl, ↓reduceIte] at h
    exact h
  have hd_le_T : d ≤ T := by
    dsimp only [cycleFinishOrigin] at hTm
    split at hTm <;> omega
  -- For `i ≠ m`, first call round `r1 i` and second call round `r2 i`.
  let r1 : Fin k → ℕ := fun i ↦ if i.val < m.val then d + i.val else d + i.val - 1
  let r2 : Fin k → ℕ := fun i ↦ d + k - 1 + i.val
  -- Split point `cut i = T - r1 i` for `i ≠ m`, and `cutM = T - 1` for the longer side of `C_m`.
  let cut : Fin k → ℕ := fun i ↦ T - r1 i
  let cutM : ℕ := T - 1
  have hT_r1 : ∀ i : Fin k, i ≠ m → r1 i < T := by
    intro i him
    have hi := hT_i i
    have hli := K.two_le_cycleLen i
    dsimp only [cycleFinishFromCycle] at hi
    by_cases hlt : i.val < m.val
    · simp only [hlt, ↓reduceIte] at hi
      dsimp only [cycleFinishBefore] at hi
      dsimp only [r1]
      simp only [hlt, ↓reduceIte]
      split at hi <;> omega
    · have hgt : m.val < i.val := by have := Fin.val_ne_of_ne him; omega
      simp only [hlt, (Fin.val_ne_of_ne him), ↓reduceIte] at hi
      dsimp only [cycleFinishAfter] at hi
      dsimp only [r1]
      simp only [hlt, ↓reduceIte]
      split at hi <;> omega
  have hcap_other : ∀ i : Fin k, i ≠ m →
      K.cycleLen i ≤ cut i ∨
        (r1 i < r2 i ∧ r2 i < T ∧ K.cycleLen i - cut i ≤ T - r2 i) := by
    intro i him
    have hi := hT_i i
    have hli := K.two_le_cycleLen i
    dsimp only [cycleFinishFromCycle] at hi
    by_cases hlt : i.val < m.val
    · simp only [hlt, ↓reduceIte] at hi
      dsimp only [cycleFinishBefore] at hi
      dsimp only [cut, r1, r2]
      simp only [hlt, ↓reduceIte]
      split at hi
      · left; omega
      · by_cases hcut : K.cycleLen i ≤ T - (d + i.val)
        · left; exact hcut
        · right; omega
    · have hgt : m.val < i.val := by have := Fin.val_ne_of_ne him; omega
      simp only [hlt, (Fin.val_ne_of_ne him), ↓reduceIte] at hi
      dsimp only [cycleFinishAfter] at hi
      dsimp only [cut, r1, r2]
      simp only [hlt, ↓reduceIte]
      split at hi
      · left; omega
      · by_cases hcut : K.cycleLen i ≤ T - (d + i.val - 1)
        · left; exact hcut
        · right; omega
  have hcap_m : K.cycleLen m - d ≤ cutM ∨
      (d ≤ r2 m ∧ r2 m < T ∧ K.cycleLen m - d - cutM ≤ T - r2 m) := by
    dsimp only [cycleFinishOrigin] at hTm
    dsimp only [cutM, r2]
    split at hTm
    · left; omega
    · by_cases hcut : K.cycleLen m - d ≤ T - 1
      · left; exact hcut
      · right; omega
  -- Explicit infection times `birth` and parents `parent`.
  let birth : KCycleVertex K → ℕ
    | .center => d
    | .cycle i q =>
        if i = m then
          if q.val ≤ p.val then p.val - q.val
          else if q.val - p.val ≤ cutM then 1 + (q.val - p.val)
          else r2 m + 1 + (K.cycleLen m - 1 - q.val)
        else
          if q.val < cut i then r1 i + 1 + q.val
          else r2 i + 1 + (K.cycleLen i - 1 - q.val)
  let parent : KCycleVertex K → Option (KCycleVertex K)
    | .center => some (.cycle m ⟨0, by omega⟩)
    | .cycle i q =>
        if him : i = m then
          if hle : q.val ≤ p.val then
            if hqp : q.val = p.val then none
            else some (.cycle i ⟨q.val + 1, by subst him; have := p.isLt; omega⟩)
          else if q.val - p.val ≤ cutM then
            some (.cycle i ⟨q.val - 1, by omega⟩)
          else if hlast : q.val + 1 = K.cycleLen i then
            some .center
          else
            some (.cycle i ⟨q.val + 1, by omega⟩)
        else
          if q.val < cut i then
            if h0 : q.val = 0 then some .center
            else some (.cycle i ⟨q.val - 1, by omega⟩)
          else
            if hlast : q.val + 1 = K.cycleLen i then some .center
            else some (.cycle i ⟨q.val + 1, by omega⟩)
  have hbirth_u : birth (.cycle m p) = 0 := by
    simp only [birth, ↓reduceIte, le_rfl, Nat.sub_self]
  refine ⟨BroadcastScheme.ofBirth birth parent hbirth_u ?_ ?_ ?_⟩
  · -- `birth x ≤ T`
    intro x
    cases x with
    | center => exact hd_le_T
    | cycle i q =>
      dsimp only [birth]
      by_cases him : i = m
      · subst him
        simp only [↓reduceIte]
        by_cases hqp : q.val ≤ p.val
        · simp only [hqp, ↓reduceIte]; omega
        · simp only [hqp, ↓reduceIte]
          by_cases hcut : q.val - p.val ≤ cutM
          · simp only [hcut, ↓reduceIte]; dsimp only [cutM] at hcut; omega
          · simp only [hcut, ↓reduceIte]
            rcases hcap_m with hle | ⟨_, _, htwo⟩
            · omega
            · omega
      · simp only [him, ↓reduceIte]
        by_cases hcut : q.val < cut i
        · simp only [hcut, ↓reduceIte]; dsimp only [cut] at hcut; omega
        · simp only [hcut, ↓reduceIte]
          rcases hcap_other i him with hle | ⟨_, _, htwo⟩
          · omega
          · omega
  · -- `parent` specification: adjacency and `birth u < birth x`
    intro x hxu
    cases x with
    | center =>
      refine ⟨.cycle m ⟨0, by omega⟩, rfl, ?_, ?_⟩
      · simp only [KCycleGraph.adj_cycle_center_iff, true_or]
      · simp only [birth, ↓reduceIte, Nat.zero_le, Nat.sub_zero, d]
        omega
    | cycle i q =>
      by_cases him : i = m
      · subst him
        dsimp only [parent]
        simp only [↓reduceDIte]
        by_cases hqp : q.val ≤ p.val
        · simp only [hqp, ↓reduceDIte]
          have hne_p : q.val ≠ p.val := fun heq ↦
            hxu (congrArg (KCycleVertex.cycle i) (Fin.ext heq))
          simp only [hne_p, ↓reduceDIte]
          refine ⟨.cycle i ⟨q.val + 1, by omega⟩, rfl, ?_, ?_⟩
          · simp only [KCycleGraph.adj_cycle_cycle_iff, true_and, or_true]
          · simp only [birth, ↓reduceIte, hqp]
            have hcond : q.val + 1 ≤ p.val := by omega
            simp only [hcond, ↓reduceIte]
            omega
        · simp only [hqp, ↓reduceDIte]
          by_cases hcut : q.val - p.val ≤ cutM
          · simp only [hcut, ↓reduceIte]
            refine ⟨.cycle i ⟨q.val - 1, by omega⟩, rfl, ?_, ?_⟩
            · simp only [KCycleGraph.adj_cycle_cycle_iff, true_and]; left; omega
            · simp only [birth, ↓reduceIte, hqp, hcut]
              by_cases hprev : q.val - 1 ≤ p.val
              · simp only [hprev, ↓reduceIte]; omega
              · have hc : q.val - 1 - p.val ≤ cutM := by omega
                simp only [hprev, hc, ↓reduceIte]; omega
          · simp only [hcut, ↓reduceIte]
            by_cases hlast : q.val + 1 = K.cycleLen i
            · simp only [hlast, ↓reduceDIte]
              refine ⟨.center, rfl, ?_, ?_⟩
              · simp only [KCycleGraph.adj_center_cycle_iff, hlast, or_true]
              · simp only [birth, ↓reduceIte, hqp, hcut]
                dsimp only [r2, d]
                omega
            · simp only [hlast, ↓reduceDIte]
              refine ⟨.cycle i ⟨q.val + 1, by omega⟩, rfl, ?_, ?_⟩
              · simp only [KCycleGraph.adj_cycle_cycle_iff, true_and, or_true]
              · simp only [birth, ↓reduceIte, hqp, hcut]
                have hc1 : ¬(q.val + 1 ≤ p.val) := by omega
                have hc2 : ¬(q.val + 1 - p.val ≤ cutM) := by omega
                simp only [hc1, hc2, ↓reduceIte]
                omega
      · dsimp only [parent]
        simp only [him, ↓reduceDIte]
        by_cases hcut : q.val < cut i
        · simp only [hcut, ↓reduceIte]
          by_cases h0 : q.val = 0
          · simp only [h0, ↓reduceDIte]
            refine ⟨.center, rfl, ?_, ?_⟩
            · simp only [KCycleGraph.adj_center_cycle_iff, h0, true_or]
            · simp only [birth, him, hcut, ↓reduceIte]
              dsimp only [r1]
              split <;> omega
          · simp only [h0, ↓reduceDIte]
            refine ⟨.cycle i ⟨q.val - 1, by omega⟩, rfl, ?_, ?_⟩
            · simp only [KCycleGraph.adj_cycle_cycle_iff, true_and]; left; omega
            · have hlt1 : q.val - 1 < cut i := by omega
              simp only [birth, him, hcut, hlt1, ↓reduceIte]
              omega
        · simp only [hcut, ↓reduceIte]
          by_cases hlast : q.val + 1 = K.cycleLen i
          · simp only [hlast, ↓reduceDIte]
            refine ⟨.center, rfl, ?_, ?_⟩
            · simp only [KCycleGraph.adj_center_cycle_iff, hlast, or_true]
            · simp only [birth, him, hcut, ↓reduceIte]
              dsimp only [r2]
              omega
          · simp only [hlast, ↓reduceDIte]
            refine ⟨.cycle i ⟨q.val + 1, by omega⟩, rfl, ?_, ?_⟩
            · simp only [KCycleGraph.adj_cycle_cycle_iff, true_and, or_true]
            · have hge1 : ¬q.val + 1 < cut i := by omega
              simp only [birth, him, hcut, hge1, ↓reduceIte]
              omega
  · -- Injectivity of `(parent, birth)`: every sender places at most one call per round.
    -- First classify all children of `center`.
    have hchild_center : ∀ x : KCycleVertex K, parent x = some .center →
        ∃ (i : Fin k) (q : Fin (K.cycleLen i)), x = .cycle i q ∧
          ((i = m ∧ q.val + 1 = K.cycleLen m ∧ birth x = r2 m + 1) ∨
           (i ≠ m ∧ q.val = 0 ∧ birth x = r1 i + 1) ∨
           (i ≠ m ∧ q.val + 1 = K.cycleLen i ∧ cut i ≤ q.val ∧ birth x = r2 i + 1)) := by
      intro x hx
      cases x with
      | center => simp only [parent, Option.some.injEq, reduceCtorEq] at hx
      | cycle i q =>
        refine ⟨i, q, rfl, ?_⟩
        dsimp only [parent] at hx
        by_cases him : i = m
        · subst him
          simp only [↓reduceDIte] at hx
          by_cases hqp : q.val ≤ p.val
          · simp only [hqp, ↓reduceDIte] at hx
            split at hx <;> simp only [Option.some.injEq, reduceCtorEq] at hx
          · simp only [hqp, ↓reduceDIte] at hx
            by_cases hcut : q.val - p.val ≤ cutM
            · simp only [hcut, ↓reduceIte] at hx
              simp only [Option.some.injEq, reduceCtorEq] at hx
            · simp only [hcut, ↓reduceIte] at hx
              by_cases hlast : q.val + 1 = K.cycleLen i
              · left
                refine ⟨rfl, hlast, ?_⟩
                simp only [birth, ↓reduceIte, hqp, hcut]
                omega
              · simp only [hlast, ↓reduceDIte] at hx
                simp only [Option.some.injEq, reduceCtorEq] at hx
        · simp only [him, ↓reduceDIte] at hx
          by_cases hcut : q.val < cut i
          · simp only [hcut, ↓reduceIte] at hx
            by_cases h0 : q.val = 0
            · right; left
              refine ⟨him, h0, ?_⟩
              simp only [birth, him, hcut, ↓reduceIte]; omega
            · simp only [h0, ↓reduceDIte] at hx
              simp only [Option.some.injEq, reduceCtorEq] at hx
          · simp only [hcut, ↓reduceIte] at hx
            by_cases hlast : q.val + 1 = K.cycleLen i
            · right; right
              refine ⟨him, hlast, Nat.not_lt.mp hcut, ?_⟩
              simp only [birth, him, hcut, ↓reduceIte]
              omega
            · simp only [hlast, ↓reduceDIte] at hx
              simp only [Option.some.injEq, reduceCtorEq] at hx
    -- Helper: `r1 i` (`i ≠ m`) lies in `[d, d + k - 2]` and is injective; `r2 j` lies in
    -- `[d + k - 1, d + 2k - 2]` and is injective.
    have hr1_range : ∀ i : Fin k, i ≠ m → r1 i < d + k - 1 := by
      intro i him
      dsimp only [r1]
      have := i.isLt
      have := m.isLt
      split <;> omega
    have hr1_inj : ∀ i₁ i₂ : Fin k, i₁ ≠ m → i₂ ≠ m → r1 i₁ = r1 i₂ → i₁ = i₂ := by
      intro i₁ i₂ h1 h2 heq
      dsimp only [r1] at heq
      have hv1 := Fin.val_ne_of_ne h1
      have hv2 := Fin.val_ne_of_ne h2
      split at heq <;> split at heq <;> exact Fin.ext (by omega)
    have hr2_range : ∀ i : Fin k, d + k - 1 ≤ r2 i := fun i ↦ by dsimp only [r2]; omega
    have hr2_inj : ∀ i₁ i₂ : Fin k, r2 i₁ = r2 i₂ → i₁ = i₂ := fun i₁ i₂ heq ↦ by
      dsimp only [r2] at heq; exact Fin.ext (by omega)
    intro x₁ x₂ u hp₁ hp₂ hb
    cases u with
    | center =>
      obtain ⟨i₁, q₁, rfl, h1⟩ := hchild_center x₁ hp₁
      obtain ⟨i₂, q₂, rfl, h2⟩ := hchild_center x₂ hp₂
      rcases h1 with ⟨rfl, hq1, hb1⟩ | ⟨hi1, hq1, hb1⟩ | ⟨hi1, hq1, _, hb1⟩ <;>
      rcases h2 with ⟨rfl, hq2, hb2⟩ | ⟨hi2, hq2, hb2⟩ | ⟨hi2, hq2, _, hb2⟩
      · congr 1; exact Fin.ext (by omega)
      · have := hr1_range i₂ hi2; have := hr2_range i₁; omega
      · have heq := hr2_inj i₁ i₂ (by omega); exact absurd heq.symm hi2
      · have := hr1_range i₁ hi1; have := hr2_range i₂; omega
      · have heq := hr1_inj i₁ i₂ hi1 hi2 (by omega); subst heq
        congr 1; exact Fin.ext (by omega)
      · have := hr1_range i₁ hi1; have := hr2_range i₂; omega
      · have heq := hr2_inj i₁ i₂ (by omega); exact absurd heq hi1
      · have := hr1_range i₂ hi2; have := hr2_range i₁; omega
      · have heq := hr2_inj i₁ i₂ (by omega); subst heq
        congr 1; exact Fin.ext (by omega)
    | cycle j q =>
      -- Classify children of `cycle j q`: `birth` separates `p`'s two children (`1` vs `2`),
      -- and every other cycle vertex has at most one child (at distance 1 in its wave direction).
      have hchild_cyc : ∀ x : KCycleVertex K, parent x = some (.cycle j q) →
          (x = .center ∧ j = m ∧ q.val = 0 ∧ birth x = d) ∨
          ∃ q' : Fin (K.cycleLen j), x = .cycle j q' ∧
            ((j = m ∧ q'.val + 1 = q.val ∧ q'.val < p.val ∧ birth x = p.val - q'.val) ∨
             (j = m ∧ q'.val = q.val + 1 ∧ p.val < q'.val ∧ q'.val - p.val ≤ cutM ∧
               birth x = 1 + (q'.val - p.val)) ∨
             (j = m ∧ q'.val + 1 = q.val ∧ p.val < q'.val ∧ cutM < q'.val - p.val) ∨
             (j ≠ m ∧ q'.val = q.val + 1 ∧ q'.val < cut j) ∨
             (j ≠ m ∧ q'.val + 1 = q.val ∧ cut j ≤ q'.val)) := by
        intro x hx
        cases x with
        | center =>
          simp only [parent, Option.some.injEq, KCycleVertex.cycle.injEq] at hx
          obtain ⟨rfl, hq⟩ := hx
          have hqv : (0 : ℕ) = q.val := congrArg Fin.val (eq_of_heq hq)
          exact Or.inl ⟨rfl, rfl, hqv.symm, rfl⟩
        | cycle i q' =>
          right
          dsimp only [parent] at hx
          by_cases him : i = m
          · subst him
            simp only [↓reduceDIte] at hx
            by_cases hqp : q'.val ≤ p.val
            · simp only [hqp, ↓reduceDIte] at hx
              by_cases hqpeq : q'.val = p.val
              · simp only [hqpeq, ↓reduceDIte] at hx; cases hx
              · simp only [hqpeq, ↓reduceDIte] at hx
                simp only [Option.some.injEq, KCycleVertex.cycle.injEq] at hx
                obtain ⟨rfl, hqeq⟩ := hx
                have hqv : q'.val + 1 = q.val := congrArg Fin.val (eq_of_heq hqeq)
                refine ⟨q', rfl, Or.inl ⟨rfl, hqv, by omega, ?_⟩⟩
                simp only [birth, ↓reduceIte, hqp]
            · simp only [hqp, ↓reduceDIte] at hx
              by_cases hcut : q'.val - p.val ≤ cutM
              · simp only [hcut, ↓reduceIte] at hx
                simp only [Option.some.injEq, KCycleVertex.cycle.injEq] at hx
                obtain ⟨rfl, hqeq⟩ := hx
                have hqv : q'.val - 1 = q.val := congrArg Fin.val (eq_of_heq hqeq)
                refine ⟨q', rfl, Or.inr (Or.inl ⟨rfl, by omega, by omega, hcut, ?_⟩)⟩
                simp only [birth, ↓reduceIte, hqp, hcut]
              · simp only [hcut, ↓reduceIte] at hx
                by_cases hlast : q'.val + 1 = K.cycleLen i
                · simp only [hlast, ↓reduceDIte] at hx
                  simp only [Option.some.injEq, reduceCtorEq] at hx
                · simp only [hlast, ↓reduceDIte] at hx
                  simp only [Option.some.injEq, KCycleVertex.cycle.injEq] at hx
                  obtain ⟨rfl, hqeq⟩ := hx
                  have hqv : q'.val + 1 = q.val := congrArg Fin.val (eq_of_heq hqeq)
                  exact ⟨q', rfl, Or.inr (Or.inr (Or.inl ⟨rfl, hqv, by omega, by omega⟩))⟩
          · simp only [him, ↓reduceDIte] at hx
            by_cases hcut : q'.val < cut i
            · simp only [hcut, ↓reduceIte] at hx
              by_cases h0 : q'.val = 0
              · simp only [h0, ↓reduceDIte] at hx
                simp only [Option.some.injEq, reduceCtorEq] at hx
              · simp only [h0, ↓reduceDIte] at hx
                simp only [Option.some.injEq, KCycleVertex.cycle.injEq] at hx
                obtain ⟨rfl, hqeq⟩ := hx
                have hqv : q'.val - 1 = q.val := congrArg Fin.val (eq_of_heq hqeq)
                exact ⟨q', rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨him, by omega, hcut⟩)))⟩
            · simp only [hcut, ↓reduceIte] at hx
              by_cases hlast : q'.val + 1 = K.cycleLen i
              · simp only [hlast, ↓reduceDIte] at hx
                simp only [Option.some.injEq, reduceCtorEq] at hx
              · simp only [hlast, ↓reduceDIte] at hx
                simp only [Option.some.injEq, KCycleVertex.cycle.injEq] at hx
                obtain ⟨rfl, hqeq⟩ := hx
                have hqv : q'.val + 1 = q.val := congrArg Fin.val (eq_of_heq hqeq)
                exact ⟨q', rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨him, hqv, Nat.not_lt.mp hcut⟩)))⟩
      rcases hchild_cyc x₁ hp₁ with ⟨rfl, hjm1, hq0, hb1⟩ | ⟨q₁, rfl, h1⟩ <;>
      rcases hchild_cyc x₂ hp₂ with ⟨rfl, hjm2, hq0', hb2⟩ | ⟨q₂, rfl, h2⟩
      · rfl
      · subst hjm1
        rcases h2 with ⟨_, hstep, _, _⟩ | ⟨_, hstep, hgt, _, hb2⟩ | ⟨_, hstep, _, _⟩ |
            ⟨hne, _, _⟩ | ⟨hne, _, _⟩
        · omega
        · -- `q.val = 0`, `q₂.val = 1`, `p.val < 1` => `p.val = 0`, `d = 1`, `birth x₂ = 2 ≠ 1 = d`!
          dsimp only [d] at hb1; omega
        · omega
        · exact absurd rfl hne
        · exact absurd rfl hne
      · subst hjm2
        rcases h1 with ⟨_, hstep, _, _⟩ | ⟨_, hstep, hgt, _, hb1⟩ | ⟨_, hstep, _, _⟩ |
            ⟨hne, _, _⟩ | ⟨hne, _, _⟩
        · omega
        · dsimp only [d] at hb2; omega
        · omega
        · exact absurd rfl hne
        · exact absurd rfl hne
      · congr 1
        apply Fin.ext
        rcases h1 with ⟨rfl, hs1, hp1, hb1⟩ | ⟨rfl, hs1, hp1, hc1, hb1⟩ | ⟨rfl, hs1, hp1, hc1⟩ |
            ⟨hne1, hs1, hc1⟩ | ⟨hne1, hs1, hc1⟩ <;>
        rcases h2 with ⟨_, hs2, hp2, hb2⟩ | ⟨_, hs2, hp2, hc2, hb2⟩ | ⟨_, hs2, hp2, hc2⟩ |
            ⟨hne2, hs2, hc2⟩ | ⟨hne2, hs2, hc2⟩ <;>
        omega

/-- `SIMPLE-K-CYCLE` produces a valid broadcast scheme from any non-central cycle vertex
`cycle m p` finishing in `simpleKCycleTimeCycle K m p` time units (`Algorithm 1`,
`main.tex:145-159`). -/
theorem simpleKCycle_exists_scheme_cycle (K : KCycleGraph) (m : Fin K.numCycles)
    (p : Fin (K.cycleLen m)) :
    Nonempty (BroadcastScheme K.toSimpleGraph (.cycle m p) (simpleKCycleTimeCycle K m p)) := by
  by_cases hp : p.val + 1 ≤ K.cycleLen m - p.val
  · exact simpleKCycle_exists_scheme_cycle_of_le K m p hp
  · -- Flip cycle `m` so `p' = l_m - 1 - p` satisfies `p' + 1 ≤ l_m - p'`.
    let p' : Fin (K.cycleLen m) := ⟨K.cycleLen m - 1 - p.val, by omega⟩
    have hp' : p'.val + 1 ≤ K.cycleLen m - p'.val := by dsimp only [p']; omega
    have htime_eq : simpleKCycleTimeCycle K m p' = simpleKCycleTimeCycle K m p := by
      simp only [simpleKCycleTimeCycle]
      have hd_eq : min (p'.val + 1) (K.cycleLen m - p'.val) =
          min (p.val + 1) (K.cycleLen m - p.val) := by
        dsimp only [p']; omega
      rw [hd_eq]
    obtain ⟨S'⟩ := simpleKCycle_exists_scheme_cycle_of_le K m p' hp'
    rw [htime_eq] at S'
    let e := K.flipCycleIso m
    have he : e (.cycle m p') = .cycle m p := by
      rw [K.flipCycleIso_cycle_self]
      congr 1
      ext; dsimp only [p']; have := p.isLt; omega
    exact ⟨he ▸ S'.mapIso e⟩

/-- `SIMPLE-K-CYCLE` produces a valid broadcast scheme from any vertex `u` of `K.toSimpleGraph`
finishing in `simpleKCycleTime K u` time units. -/
theorem simpleKCycle_exists_scheme (K : KCycleGraph) (u : KCycleVertex K) :
    Nonempty (BroadcastScheme K.toSimpleGraph u (simpleKCycleTime K u)) := by
  cases u with
  | center => exact simpleKCycle_exists_scheme_center K
  | cycle m p => exact simpleKCycle_exists_scheme_cycle K m p

/-- The optimal broadcast time never exceeds the broadcast time of `SIMPLE-K-CYCLE`. -/
theorem broadcastTime_le_simpleKCycleTime (K : KCycleGraph) (u : KCycleVertex K) :
    broadcastTime K.toSimpleGraph u ≤ simpleKCycleTime K u := by
  obtain ⟨S⟩ := simpleKCycle_exists_scheme K u
  exact broadcastTime_le_of_scheme S

/-- Upper bound `2 * cycleFinishCenter k i l ≤ 2 * i + k + l + 1` (covering both `l ≤ k` and
`l > k`). -/
theorem two_mul_cycleFinishCenter_le (k i l : ℕ) :
    2 * cycleFinishCenter k i l ≤ 2 * i + k + l + 1 := by
  dsimp only [cycleFinishCenter]
  split <;> omega

/-- **Theorem 1** (Section 4, `main.tex:178-222`), additive form:
`t_A(v_c) ≤ b(v_c, G) + ⌈(k - 1) / 2⌉` (with `⌈(k - 1) / 2⌉ = k / 2` in `ℕ`). -/
theorem theorem1_center_add_bound (K : KCycleGraph) :
    simpleKCycleTimeCenter K ≤ broadcastTime K.toSimpleGraph .center + K.numCycles / 2 := by
  refine Finset.sup_le fun i _ ↦ ?_
  have h1 := two_mul_cycleFinishCenter_le K.numCycles i.val (K.cycleLen i)
  have h2 := lemma1_cycle_lower_bound_two_mul K i
  omega

/-- **Theorem 1** (Section 4, `main.tex:178-222`), exact integer ratio bound:
`2 * t_A(v_c) ≤ 3 * b(v_c, G) - 1`. -/
theorem theorem1_center_two_mul (K : KCycleGraph) :
    2 * simpleKCycleTimeCenter K ≤ 3 * broadcastTime K.toSimpleGraph .center - 1 := by
  have hadd := theorem1_center_add_bound K
  have hk := lemma1_numCycles_add_one_le K
  omega

/-- **Theorem 1** (Section 4, `main.tex:178-222`):
when the originator is the central vertex `v_c`, `SIMPLE-K-CYCLE` achieves approximation ratio
at most `3 / 2 - 1 / (2 * b(v_c, G)) < 3 / 2` (with `ε = 1 / (2 * b(v_c, G)) > 0`). -/
theorem theorem1_center_approx_ratio (K : KCycleGraph) :
    (simpleKCycleTimeCenter K : ℝ) / (broadcastTime K.toSimpleGraph .center : ℝ) ≤
      (3 : ℝ) / 2 - 1 / (2 * (broadcastTime K.toSimpleGraph .center : ℝ)) ∧
    (simpleKCycleTimeCenter K : ℝ) / (broadcastTime K.toSimpleGraph .center : ℝ) < (3 : ℝ) / 2 := by
  have hopt_ge2 : 2 ≤ broadcastTime K.toSimpleGraph .center := by
    have h1 := lemma1_numCycles_add_one_le K
    have hk := K.numCycles_pos
    omega
  have hopt_pos : (0 : ℝ) < (broadcastTime K.toSimpleGraph .center : ℝ) := by
    exact_mod_cast (by omega : 0 < broadcastTime K.toSimpleGraph .center)
  have hint := theorem1_center_two_mul K
  have hreal : (2 : ℝ) * (simpleKCycleTimeCenter K : ℝ) ≤
      3 * (broadcastTime K.toSimpleGraph .center : ℝ) - 1 := by
    have : 2 * simpleKCycleTimeCenter K + 1 ≤ 3 * broadcastTime K.toSimpleGraph .center := by omega
    have hcast : (2 * simpleKCycleTimeCenter K + 1 : ℝ) ≤
        (3 * broadcastTime K.toSimpleGraph .center : ℝ) := by exact_mod_cast this
    linarith
  have hle : (simpleKCycleTimeCenter K : ℝ) / (broadcastTime K.toSimpleGraph .center : ℝ) ≤
      (3 : ℝ) / 2 - 1 / (2 * (broadcastTime K.toSimpleGraph .center : ℝ)) := by
    rw [div_le_iff₀ hopt_pos]
    have hmul : ((3 : ℝ) / 2 - 1 / (2 * (broadcastTime K.toSimpleGraph .center : ℝ))) *
        (broadcastTime K.toSimpleGraph .center : ℝ) =
        (3 * (broadcastTime K.toSimpleGraph .center : ℝ) - 1) / 2 := by
      field_simp
    rw [hmul]
    linarith
  have hlt : (simpleKCycleTimeCenter K : ℝ) / (broadcastTime K.toSimpleGraph .center : ℝ) <
      (3 : ℝ) / 2 := by
    have hpos_eps : (0 : ℝ) < 1 / (2 * (broadcastTime K.toSimpleGraph .center : ℝ)) := by
      positivity
    linarith
  exact ⟨hle, hlt⟩

/-- The originator's own cycle `C_m` finishes no later when starting from `u ∈ C_m` than when
starting from `center` (`main.tex:234`). -/
theorem cycleFinishOrigin_le_cycleFinishCenter {k d m l : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hdl : 2 * d ≤ l + 1) :
    cycleFinishOrigin k d m l ≤ cycleFinishCenter k m l := by
  dsimp only [cycleFinishOrigin, cycleFinishCenter]
  split <;> split <;> omega

/-- Upper bound for cycles `i < m`: `2 * cycleFinishBefore k d i l ≤ 2 * d + 2 * i + k + l`
(for `1 ≤ k`). -/
private theorem two_mul_cycleFinishBefore_le {k d i l : ℕ} (hk : 1 ≤ k) :
    2 * cycleFinishBefore k d i l ≤ 2 * d + 2 * i + k + l := by
  dsimp only [cycleFinishBefore]
  split <;> omega

/-- Upper bound for cycles `i > m`: `2 * cycleFinishAfter k d i l ≤ 2 * d + 2 * i + k + l - 1`
(for `1 ≤ k`, `1 ≤ i`). -/
private theorem two_mul_cycleFinishAfter_le {k d i l : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i) :
    2 * cycleFinishAfter k d i l ≤ 2 * d + 2 * i + k + l - 1 := by
  dsimp only [cycleFinishAfter]
  split <;> omega

/-- **Theorem 2** (Section 5, `main.tex:229-276`), additive form:
for every cycle vertex `u = cycle m p`,
`t_A(u) ≤ b(u, G) + ⌈(k - 1) / 2⌉` (with `⌈(k - 1) / 2⌉ = k / 2` in `ℕ`). -/
theorem theorem2_cycle_add_bound (K : KCycleGraph) (m : Fin K.numCycles)
    (p : Fin (K.cycleLen m)) :
    simpleKCycleTimeCycle K m p ≤
      broadcastTime K.toSimpleGraph (.cycle m p) + K.numCycles / 2 := by
  dsimp only [simpleKCycleTimeCycle]
  set d := min (p.val + 1) (K.cycleLen m - p.val)
  have hd_dist : K.toSimpleGraph.dist (.cycle m p) .center = d := K.dist_cycle_center m p
  have hd_le_opt : d ≤ broadcastTime K.toSimpleGraph (.cycle m p) := by
    rw [← hd_dist]
    exact dist_le_broadcastTime K.connected (.cycle m p) .center
  refine Finset.sup_le fun i _ ↦ ?_
  dsimp only [cycleFinishFromCycle]
  by_cases hlt : i.val < m.val
  · simp only [hlt, ↓reduceIte]
    have h1 := two_mul_cycleFinishBefore_le (d := d) (i := i.val) (l := K.cycleLen i)
      K.numCycles_pos
    have h2 := lemma2_lower_bound_of_lt K m p i hlt
    rw [hd_dist] at h2
    omega
  · by_cases heq : i.val = m.val
    · have him : i = m := Fin.ext heq
      subst him
      simp only [lt_irrefl, ↓reduceIte]
      have hd1 : 1 ≤ d := by dsimp only [d]; omega
      have hdl : 2 * d ≤ K.cycleLen i + 1 := by dsimp only [d]; omega
      calc cycleFinishOrigin K.numCycles d i.val (K.cycleLen i)
          ≤ cycleFinishCenter K.numCycles i.val (K.cycleLen i) :=
            cycleFinishOrigin_le_cycleFinishCenter K.numCycles_pos hd1 hdl
        _ ≤ simpleKCycleTimeCenter K := cycleFinishCenter_le_simpleKCycleTimeCenter K i
        _ ≤ broadcastTime K.toSimpleGraph .center + K.numCycles / 2 :=
            theorem1_center_add_bound K
        _ ≤ broadcastTime K.toSimpleGraph (.cycle i p) + K.numCycles / 2 :=
            Nat.add_le_add_right (broadcastTime_center_le K (.cycle i p)) _
    · simp only [hlt, heq, ↓reduceIte]
      have hgt : m < i := by change m.val < i.val; omega
      have hi1 : 1 ≤ i.val := by omega
      have h1 := two_mul_cycleFinishAfter_le (d := d) (l := K.cycleLen i) K.numCycles_pos hi1
      have h2 := lemma2_lower_bound_of_gt K m p i hgt
      rw [hd_dist] at h2
      omega

/-- **Theorem 2** (Section 5, `main.tex:229-276`), exact integer ratio bound:
`2 * t_A(u) ≤ 3 * b(u, G) - 1`. -/
theorem theorem2_cycle_two_mul (K : KCycleGraph) (m : Fin K.numCycles)
    (p : Fin (K.cycleLen m)) :
    2 * simpleKCycleTimeCycle K m p ≤ 3 * broadcastTime K.toSimpleGraph (.cycle m p) - 1 := by
  have hadd := theorem2_cycle_add_bound K m p
  have hk := numCycles_add_one_le_broadcastTime K (.cycle m p)
  omega

/-- **Theorem 2** (Section 5, `main.tex:229-276`):
when the originator `u = cycle m p` is not `center`, `SIMPLE-K-CYCLE` achieves approximation
ratio at most `3 / 2 - 1 / (2 * b(u, G)) < 3 / 2`. -/
theorem theorem2_cycle_approx_ratio (K : KCycleGraph) (m : Fin K.numCycles)
    (p : Fin (K.cycleLen m)) :
    (simpleKCycleTimeCycle K m p : ℝ) / (broadcastTime K.toSimpleGraph (.cycle m p) : ℝ) ≤
      (3 : ℝ) / 2 - 1 / (2 * (broadcastTime K.toSimpleGraph (.cycle m p) : ℝ)) ∧
    (simpleKCycleTimeCycle K m p : ℝ) / (broadcastTime K.toSimpleGraph (.cycle m p) : ℝ) <
      (3 : ℝ) / 2 := by
  have hopt_ge2 : 2 ≤ broadcastTime K.toSimpleGraph (.cycle m p) := by
    have h1 := numCycles_add_one_le_broadcastTime K (.cycle m p)
    have hk := K.numCycles_pos
    omega
  have hopt_pos : (0 : ℝ) < (broadcastTime K.toSimpleGraph (.cycle m p) : ℝ) := by
    exact_mod_cast (by omega : 0 < broadcastTime K.toSimpleGraph (.cycle m p))
  have hint := theorem2_cycle_two_mul K m p
  have hreal : (2 : ℝ) * (simpleKCycleTimeCycle K m p : ℝ) ≤
      3 * (broadcastTime K.toSimpleGraph (.cycle m p) : ℝ) - 1 := by
    have : 2 * simpleKCycleTimeCycle K m p + 1 ≤
        3 * broadcastTime K.toSimpleGraph (.cycle m p) := by omega
    have hcast : (2 * simpleKCycleTimeCycle K m p + 1 : ℝ) ≤
        (3 * broadcastTime K.toSimpleGraph (.cycle m p) : ℝ) := by exact_mod_cast this
    linarith
  have hle : (simpleKCycleTimeCycle K m p : ℝ) /
      (broadcastTime K.toSimpleGraph (.cycle m p) : ℝ) ≤
      (3 : ℝ) / 2 - 1 / (2 * (broadcastTime K.toSimpleGraph (.cycle m p) : ℝ)) := by
    rw [div_le_iff₀ hopt_pos]
    have hmul : ((3 : ℝ) / 2 - 1 / (2 * (broadcastTime K.toSimpleGraph (.cycle m p) : ℝ))) *
        (broadcastTime K.toSimpleGraph (.cycle m p) : ℝ) =
        (3 * (broadcastTime K.toSimpleGraph (.cycle m p) : ℝ) - 1) / 2 := by
      field_simp
    rw [hmul]
    linarith
  have hlt : (simpleKCycleTimeCycle K m p : ℝ) /
      (broadcastTime K.toSimpleGraph (.cycle m p) : ℝ) < (3 : ℝ) / 2 := by
    have hpos_eps : (0 : ℝ) < 1 / (2 * (broadcastTime K.toSimpleGraph (.cycle m p) : ℝ)) := by
      positivity
    linarith
  exact ⟨hle, hlt⟩

/-- Unified vertex-level `(1.5 - ε)`-approximation theorem combining `Theorem 1` and
`Theorem 2` for every originator `u ∈ V(G_k)`. -/
theorem simpleKCycle_approx_ratio (K : KCycleGraph) (u : KCycleVertex K) :
    (simpleKCycleTime K u : ℝ) / (broadcastTime K.toSimpleGraph u : ℝ) ≤
      (3 : ℝ) / 2 - 1 / (2 * (broadcastTime K.toSimpleGraph u : ℝ)) ∧
    (simpleKCycleTime K u : ℝ) / (broadcastTime K.toSimpleGraph u : ℝ) < (3 : ℝ) / 2 := by
  cases u with
  | center => exact theorem1_center_approx_ratio K
  | cycle m p => exact theorem2_cycle_approx_ratio K m p

/-- Graph-level `(1.5 - ε)`-approximation corollary for `b(G) = max_{u} b(u, G)`:
taking `max_{u} t_A(u, G)` approximates `graphBroadcastTime K.toSimpleGraph` within strictly
less than `3 / 2`. -/
theorem simpleKCycle_graph_approx_ratio (K : KCycleGraph) :
    ((Finset.univ.sup (simpleKCycleTime K) : ℕ) : ℝ) / (graphBroadcastTime K.toSimpleGraph : ℝ) ≤
      (3 : ℝ) / 2 - 1 / (2 * (graphBroadcastTime K.toSimpleGraph : ℝ)) ∧
    ((Finset.univ.sup (simpleKCycleTime K) : ℕ) : ℝ) / (graphBroadcastTime K.toSimpleGraph : ℝ) <
      (3 : ℝ) / 2 := by
  have htwo : 2 * Finset.univ.sup (simpleKCycleTime K) ≤
      3 * graphBroadcastTime K.toSimpleGraph - 1 := by
    have hge2 : 2 ≤ graphBroadcastTime K.toSimpleGraph := by
      have h1 := lemma1_numCycles_add_one_le K
      have h2 := broadcastTime_le_graphBroadcastTime K.toSimpleGraph .center
      have hk := K.numCycles_pos
      omega
    have hsup : Finset.univ.sup (simpleKCycleTime K) ≤
        (3 * graphBroadcastTime K.toSimpleGraph - 1) / 2 := by
      refine Finset.sup_le fun u _ ↦ ?_
      have hu : 2 * simpleKCycleTime K u ≤ 3 * broadcastTime K.toSimpleGraph u - 1 := by
        cases u with
        | center => exact theorem1_center_two_mul K
        | cycle m p => exact theorem2_cycle_two_mul K m p
      have hle := broadcastTime_le_graphBroadcastTime K.toSimpleGraph u
      omega
    omega
  have hge2 : 2 ≤ graphBroadcastTime K.toSimpleGraph := by
    have h1 := lemma1_numCycles_add_one_le K
    have h2 := broadcastTime_le_graphBroadcastTime K.toSimpleGraph .center
    have hk := K.numCycles_pos
    omega
  have hpos : (0 : ℝ) < (graphBroadcastTime K.toSimpleGraph : ℝ) := by
    exact_mod_cast (by omega : 0 < graphBroadcastTime K.toSimpleGraph)
  have hreal : (2 : ℝ) * ((Finset.univ.sup (simpleKCycleTime K) : ℕ) : ℝ) ≤
      3 * (graphBroadcastTime K.toSimpleGraph : ℝ) - 1 := by
    have : 2 * Finset.univ.sup (simpleKCycleTime K) + 1 ≤
        3 * graphBroadcastTime K.toSimpleGraph := by omega
    have hcast : ((2 * Finset.univ.sup (simpleKCycleTime K) + 1 : ℕ) : ℝ) ≤
        ((3 * graphBroadcastTime K.toSimpleGraph : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast
    linarith
  have hle : ((Finset.univ.sup (simpleKCycleTime K) : ℕ) : ℝ) /
      (graphBroadcastTime K.toSimpleGraph : ℝ) ≤
      (3 : ℝ) / 2 - 1 / (2 * (graphBroadcastTime K.toSimpleGraph : ℝ)) := by
    rw [div_le_iff₀ hpos]
    have hmul : ((3 : ℝ) / 2 - 1 / (2 * (graphBroadcastTime K.toSimpleGraph : ℝ))) *
        (graphBroadcastTime K.toSimpleGraph : ℝ) =
        (3 * (graphBroadcastTime K.toSimpleGraph : ℝ) - 1) / 2 := by
      field_simp
    rw [hmul]
    linarith
  have hlt : ((Finset.univ.sup (simpleKCycleTime K) : ℕ) : ℝ) /
      (graphBroadcastTime K.toSimpleGraph : ℝ) < (3 : ℝ) / 2 := by
    have hpos_eps : (0 : ℝ) < 1 / (2 * (graphBroadcastTime K.toSimpleGraph : ℝ)) := by
      positivity
    linarith
  exact ⟨hle, hlt⟩

end Papers.arxiv_2509_26426

end
