module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meixuan Wang, Yinyu Ye, Zijie Zhou, "LLM
   Serving Optimization with Variable Prefill and Decode Lengths", arXiv:2508.06133 (v5),
   https://arxiv.org/abs/2508.06133. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Model, Feasibility, and Quality Metric

Core definitions and API for the offline KV-cache memory-constrained LLM serving scheduling model
of Wang, Ye, and Zhou (`arXiv:2508.06133v5`), including requests, valid instances, discrete-time
schedules, total end-to-end latency (TEL), optimal latency, batch dynamic memory feasibility, the
batch quality metric $F(\mathcal{X})$, Phase 1 lexicographic batch optimality, and approximation
ratio.

## Main declarations

- `Request`, `Instance`, `Instance.IsValid`, `Instance.peakMem`: request pairs $(s_i, o_i)$,
  instances with KV-cache budget $M$, validity bounds $1 \le s_i, o_i$ and $s_i + o_i \le M$, and
  peak per-request memory $L(M) = \max_i (s_i + o_i)$.
- `Schedule`, `Schedule.completionTime`, `Schedule.memAt`, `Schedule.IsFeasible`,
  `Schedule.tel`, `Instance.optTel`: discrete-time schedules with $0$-indexed start times $p_i$,
  step memory usage $\sum_{p_i < t \le p_i + o_i} (s_i + t - p_i)$, feasibility, TEL, and optimal
  TEL with existence of an optimal schedule (`Instance.exists_optSchedule`).
- `Instance.batchMem`, `Instance.IsBatchFeasible`, `Instance.isBatchFeasible_iff_Icc`,
  `Instance.IsPeakSumFeasible`, `Instance.sumOutput`, `Instance.avgOutput`, `Instance.fMetric`,
  `Instance.throughputDensity`, `Instance.IsOptimalBatchFor`, `Instance.IsOptimalBatch`,
  `Instance.IsOptimalStaticBatch`, `approxRatio`: dynamic batch feasibility (equivalent to checking
  breakpoints $t^* = o_j$ or step range $1 \le u \le \max_{i \in \mathcal{X}} o_i$), static
  peak-sum feasibility, batch quality metric $F(\mathcal{X}) = \sum o_i / |\mathcal{X}|^2$,
  Phase 1 lexicographic optimality minimizing $(F(\mathcal{X}), -|\mathcal{X}|)$ for general,
  dynamic, and static candidate families, and worst-case approximation ratio.

## Source correspondence

- `model.tex` (`\label{sec:model}`, `\label{eqn:Constraint}`):
  `Request`, `Instance`, `Instance.IsValid`, `Instance.peakMem`, `Schedule`, `Schedule.IsFeasible`,
  `Schedule.tel`, `Instance.optTel`, `approxRatio`.
- `algorithm.tex` (`\label{sec:algorithm}`,
  Lemma~\ref{lemma:output_balance}) and `appendalg.tex`
  (`\label{algorithm_1}`): `Instance.batchMem`, `Instance.IsBatchFeasible`,
  `Instance.isBatchFeasible_iff_Icc`, `Instance.IsPeakSumFeasible`, `Instance.sumOutput`,
  `Instance.avgOutput`, `Instance.fMetric`, `Instance.throughputDensity`,
  `Instance.IsOptimalBatchFor`, `Instance.IsOptimalBatch`, `Instance.IsOptimalStaticBatch`.
-/

public section

namespace Papers.arxiv_2508_06133

/-! ### Requests, Instances, and Schedules -/

/-- A single LLM inference request with prefill (input) size `s` and decode (output) length `o`. -/
@[ext]
structure Request where
  /-- Prefill (input prompt) token length $s_i$. -/
  s : ℕ
  /-- Decode (output response) token length $o_i$. -/
  o : ℕ
  deriving DecidableEq, Repr

/-- An offline LLM serving scheduling instance with `n` requests and KV-cache capacity `M`. -/
structure Instance where
  /-- Number of requests $n$. -/
  n : ℕ
  /-- Request parameters $(s_i, o_i)$ for each $i \in \mathrm{Fin}\ n$. -/
  req : Fin n → Request
  /-- KV-cache memory capacity $M$. -/
  M : ℕ

/-- An instance is valid when $M > 0$ and every request satisfies $s_i \ge 1$, $o_i \ge 1$, and
$s_i + o_i \le M$. -/
def Instance.IsValid (I : Instance) : Prop :=
  0 < I.M ∧ ∀ i : Fin I.n, 1 ≤ (I.req i).s ∧ 1 ≤ (I.req i).o ∧ (I.req i).s + (I.req i).o ≤ I.M

/-- Definitional unfolding of `Instance.IsValid`. -/
lemma Instance.isValid_def (I : Instance) :
    I.IsValid =
      (0 < I.M ∧ ∀ i : Fin I.n,
        1 ≤ (I.req i).s ∧ 1 ≤ (I.req i).o ∧ (I.req i).s + (I.req i).o ≤ I.M) := by
  rfl

/-- Equivalence characterization of `Instance.IsValid`. -/
@[grind =]
lemma Instance.isValid_iff {I : Instance} :
    I.IsValid ↔
      0 < I.M ∧ ∀ i : Fin I.n,
        1 ≤ (I.req i).s ∧ 1 ≤ (I.req i).o ∧ (I.req i).s + (I.req i).o ≤ I.M := by
  rfl

/-- Every request in a valid instance has strictly positive prefill size. -/
lemma Instance.IsValid.s_pos {I : Instance} (hI : I.IsValid) (i : Fin I.n) :
    0 < (I.req i).s :=
  (hI.2 i).1

/-- Every request in a valid instance has strictly positive decode length. -/
lemma Instance.IsValid.o_pos {I : Instance} (hI : I.IsValid) (i : Fin I.n) :
    0 < (I.req i).o :=
  (hI.2 i).2.1

/-- Every request in a valid instance fits within the KV-cache budget $M$. -/
lemma Instance.IsValid.peak_le {I : Instance} (hI : I.IsValid) (i : Fin I.n) :
    (I.req i).s + (I.req i).o ≤ I.M :=
  (hI.2 i).2.2

/-- Peak per-request memory $L(M) := \max_{i} (s_i + o_i)$ (equal to `0` when $n = 0$). -/
def Instance.peakMem (I : Instance) : ℕ :=
  Finset.univ.sup fun i : Fin I.n ↦ (I.req i).s + (I.req i).o

/-- Definitional unfolding of `Instance.peakMem`. -/
lemma Instance.peakMem_def (I : Instance) :
    I.peakMem = Finset.univ.sup fun i : Fin I.n ↦ (I.req i).s + (I.req i).o := by
  rfl

/-- Every request's peak memory $s_i + o_i$ is bounded above by `I.peakMem`. -/
lemma Instance.le_peakMem (I : Instance) (i : Fin I.n) :
    (I.req i).s + (I.req i).o ≤ I.peakMem :=
  Finset.le_sup (f := fun j : Fin I.n ↦ (I.req j).s + (I.req j).o) (Finset.mem_univ i)

/-- In a valid instance, `I.peakMem ≤ I.M`. -/
lemma Instance.peakMem_le_M {I : Instance} (hI : I.IsValid) : I.peakMem ≤ I.M :=
  Finset.sup_le fun i _ ↦ hI.peak_le i

/-- A schedule assigns each request $i \in \mathrm{Fin}\ n$ a $0$-indexed start time `start i`.
Request `i` is processed during discrete steps `t ∈ {start i + 1, ..., start i + o_i}`, consuming
KV-cache memory `s_i + (t - start i)` at step `t`, and completes at time `start i + o_i`. -/
@[ext]
structure Schedule (I : Instance) where
  /-- Initiation time $p_i \in \mathbb{N}$ of request $i$. -/
  start : Fin I.n → ℕ

/-- Completion time $c_i(\Lambda) = p_i + o_i$ of request `i` under schedule `sched`. -/
def Schedule.completionTime {I : Instance} (sched : Schedule I) (i : Fin I.n) : ℕ :=
  sched.start i + (I.req i).o

/-- Definitional unfolding of `Schedule.completionTime`. -/
lemma Schedule.completionTime_def {I : Instance} (sched : Schedule I) (i : Fin I.n) :
    sched.completionTime i = sched.start i + (I.req i).o := by
  rfl

/-- Evaluation lemma for `Schedule.completionTime`. -/
@[grind =]
lemma Schedule.completionTime_apply {I : Instance} (sched : Schedule I) (i : Fin I.n) :
    sched.completionTime i = sched.start i + (I.req i).o := by
  rfl

/-- Total KV-cache memory used by `sched` at discrete processing step `t`. -/
def Schedule.memAt {I : Instance} (sched : Schedule I) (t : ℕ) : ℕ :=
  ∑ i : Fin I.n,
    if sched.start i < t ∧ t ≤ sched.start i + (I.req i).o then
      (I.req i).s + (t - sched.start i)
    else 0

/-- Definitional unfolding of `Schedule.memAt`. -/
lemma Schedule.memAt_def {I : Instance} (sched : Schedule I) (t : ℕ) :
    sched.memAt t =
      ∑ i : Fin I.n,
        if sched.start i < t ∧ t ≤ sched.start i + (I.req i).o then
          (I.req i).s + (t - sched.start i)
        else 0 := by
  rfl

/-- At step `t = 0`, no request is active so `memAt 0 = 0`. -/
@[simp]
lemma Schedule.memAt_zero {I : Instance} (sched : Schedule I) : sched.memAt 0 = 0 := by
  simp [Schedule.memAt_def]

/-- A schedule is feasible if its KV-cache memory usage never exceeds `I.M` at any step `t`. -/
def Schedule.IsFeasible {I : Instance} (sched : Schedule I) : Prop :=
  ∀ t : ℕ, sched.memAt t ≤ I.M

/-- Definitional unfolding of `Schedule.IsFeasible`. -/
lemma Schedule.isFeasible_def {I : Instance} (sched : Schedule I) :
    sched.IsFeasible = (∀ t : ℕ, sched.memAt t ≤ I.M) := by
  rfl

/-- Equivalence characterization of `Schedule.IsFeasible`. -/
@[grind =]
lemma Schedule.isFeasible_iff {I : Instance} {sched : Schedule I} :
    sched.IsFeasible ↔ ∀ t : ℕ, sched.memAt t ≤ I.M := by
  rfl

/-- Total end-to-end latency $\mathrm{TEL}(\Lambda; \mathcal{I}) = \sum_i c_i(\Lambda)$. -/
def Schedule.tel {I : Instance} (sched : Schedule I) : ℕ :=
  ∑ i : Fin I.n, sched.completionTime i

/-- Definitional unfolding of `Schedule.tel`. -/
lemma Schedule.tel_def {I : Instance} (sched : Schedule I) :
    sched.tel = ∑ i : Fin I.n, sched.completionTime i := by
  rfl

/-- For any schedule, `∑ i, (I.req i).o ≤ sched.tel`. -/
theorem Schedule.sum_o_le_tel {I : Instance} (sched : Schedule I) :
    ∑ i : Fin I.n, (I.req i).o ≤ sched.tel := by
  rw [Schedule.tel_def]
  exact Finset.sum_le_sum fun i _ ↦ Nat.le_add_left _ _

/-- Every valid instance admits a feasible (one-by-one sequential) schedule. -/
theorem Instance.exists_feasible_schedule {I : Instance} (hI : I.IsValid) :
    ∃ sched : Schedule I, sched.IsFeasible := by
  refine ⟨⟨fun i ↦ ∑ j ∈ Finset.univ.filter (· < i), (I.req j).o⟩, fun t ↦ ?_⟩
  rw [Schedule.memAt_def]
  set p : Fin I.n → ℕ := fun i ↦ ∑ j ∈ Finset.univ.filter (· < i), (I.req j).o
  have hmono : ∀ a b : Fin I.n, a < b → p a + (I.req a).o ≤ p b := by
    intro a b hab
    have hsub : insert a (Finset.univ.filter (· < a)) ⊆ Finset.univ.filter (· < b) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx').2.trans hab⟩
    have hnotmem : a ∉ Finset.univ.filter (· < a) := by simp
    calc p a + (I.req a).o
        = ∑ j ∈ insert a (Finset.univ.filter (· < a)), (I.req j).o := by
            rw [Finset.sum_insert hnotmem, add_comm]
      _ ≤ ∑ j ∈ Finset.univ.filter (· < b), (I.req j).o :=
            Finset.sum_le_sum_of_subset hsub
  by_cases hex : ∃ i : Fin I.n, p i < t ∧ t ≤ p i + (I.req i).o
  · obtain ⟨i₀, hi₀⟩ := hex
    have huniq : ∀ j : Fin I.n, p j < t ∧ t ≤ p j + (I.req j).o → j = i₀ := by
      intro j hj
      rcases lt_trichotomy j i₀ with hlt | rfl | hgt
      · exfalso; have := hmono j i₀ hlt; omega
      · rfl
      · exfalso; have := hmono i₀ j hgt; omega
    have hsum : (∑ i : Fin I.n,
        if p i < t ∧ t ≤ p i + (I.req i).o then (I.req i).s + (t - p i) else 0) =
        (I.req i₀).s + (t - p i₀) := by
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro j _ hne
        simp only [ite_eq_right_iff]
        intro h
        exact absurd (huniq j h) hne
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hsum]
    have hpk := hI.peak_le i₀
    omega
  · push Not at hex
    have hzero : (∑ i : Fin I.n,
        if p i < t ∧ t ≤ p i + (I.req i).o then (I.req i).s + (t - p i) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp only [ite_eq_right_iff]
      intro h
      exact absurd h.2 (not_le.mpr (hex i h.1))
    rw [hzero]
    exact Nat.zero_le _

/-- Optimal total end-to-end latency $\mathrm{TEL}(\mathrm{OPT}; \mathcal{I})$ over all feasible
schedules of `I` (defaulting to `0` if no feasible schedule exists). -/
noncomputable def Instance.optTel (I : Instance) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, ∃ sched : Schedule I, sched.IsFeasible ∧ sched.tel = k then
    Nat.find h
  else 0

/-- Every feasible schedule has TEL at least `I.optTel`. -/
theorem Instance.optTel_le_tel {I : Instance} (sched : Schedule I) (h : sched.IsFeasible) :
    I.optTel ≤ sched.tel := by
  classical
  have hex : ∃ k : ℕ, ∃ s : Schedule I, s.IsFeasible ∧ s.tel = k := ⟨sched.tel, sched, h, rfl⟩
  change (if h' : ∃ k : ℕ, ∃ s : Schedule I, s.IsFeasible ∧ s.tel = k then Nat.find h' else 0) ≤ _
  split_ifs
  exact Nat.find_min' hex ⟨sched, h, rfl⟩

/-- Every valid instance attains `I.optTel` at some feasible optimal schedule. -/
theorem Instance.exists_optSchedule {I : Instance} (hI : I.IsValid) :
    ∃ sched : Schedule I, sched.IsFeasible ∧ sched.tel = I.optTel := by
  classical
  obtain ⟨s₀, hs₀⟩ := I.exists_feasible_schedule hI
  have hex : ∃ k : ℕ, ∃ s : Schedule I, s.IsFeasible ∧ s.tel = k := ⟨s₀.tel, s₀, hs₀, rfl⟩
  have hspec := Nat.find_spec hex
  have heq : I.optTel = Nat.find hex := by
    change (if h' : ∃ k : ℕ, ∃ s : Schedule I, s.IsFeasible ∧ s.tel = k then Nat.find h' else 0) = _
    split_ifs
    rfl
  rw [heq]
  exact hspec

/-- For any valid instance, `∑ i, (I.req i).o ≤ I.optTel`. -/
theorem Instance.sum_o_le_optTel {I : Instance} (hI : I.IsValid) :
    ∑ i : Fin I.n, (I.req i).o ≤ I.optTel := by
  obtain ⟨sched, _, htel⟩ := I.exists_optSchedule hI
  rw [← htel]
  exact sched.sum_o_le_tel

/-- For any valid instance with at least one request, `0 < I.optTel`. -/
theorem Instance.optTel_pos {I : Instance} (hI : I.IsValid) (hn : 0 < I.n) :
    0 < I.optTel := by
  have h1 : 1 ≤ ∑ i : Fin I.n, (I.req i).o := by
    let i₀ : Fin I.n := ⟨0, hn⟩
    calc 1 ≤ (I.req i₀).o := hI.o_pos i₀
      _ ≤ ∑ i : Fin I.n, (I.req i).o :=
          Finset.single_le_sum (f := fun i : Fin I.n ↦ (I.req i).o)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  exact lt_of_lt_of_le Nat.zero_lt_one (h1.trans (I.sum_o_le_optTel hI))

/-! ### Batch Feasibility and the F-Metric -/

/-- Memory consumed at step `t` when all requests in `X` start simultaneously at time `0`:
$M(\mathcal{X}, t) = \sum_{r_i \in \mathcal{X}} (s_i + t)\,\mathbb{1}_{1 \le t \le o_i}$. -/
def Instance.batchMem (I : Instance) (X : Finset (Fin I.n)) (t : ℕ) : ℕ :=
  ∑ i ∈ X, if 1 ≤ t ∧ t ≤ (I.req i).o then (I.req i).s + t else 0

/-- Definitional unfolding of `Instance.batchMem`. -/
lemma Instance.batchMem_def (I : Instance) (X : Finset (Fin I.n)) (t : ℕ) :
    I.batchMem X t = ∑ i ∈ X, if 1 ≤ t ∧ t ≤ (I.req i).o then (I.req i).s + t else 0 := by
  rfl

/-- At `t = 0`, `batchMem` vanishes. -/
@[simp]
lemma Instance.batchMem_zero (I : Instance) (X : Finset (Fin I.n)) :
    I.batchMem X 0 = 0 := by
  simp [Instance.batchMem_def]

/-- `batchMem` is monotone in the subset `X`. -/
lemma Instance.batchMem_mono (I : Instance) {X Y : Finset (Fin I.n)} (hXY : X ⊆ Y) (t : ℕ) :
    I.batchMem X t ≤ I.batchMem Y t :=
  Finset.sum_le_sum_of_subset hXY

/-- Dynamic batch feasibility (simultaneous start at time `0`): $M(\mathcal{X}, t) \le M$ for all
steps $t \in \mathbb{N}$. -/
def Instance.IsBatchFeasible (I : Instance) (X : Finset (Fin I.n)) : Prop :=
  ∀ t : ℕ, I.batchMem X t ≤ I.M

/-- Definitional unfolding of `Instance.IsBatchFeasible`. -/
lemma Instance.isBatchFeasible_def (I : Instance) (X : Finset (Fin I.n)) :
    I.IsBatchFeasible X = (∀ t : ℕ, I.batchMem X t ≤ I.M) := by
  rfl

/-- Equivalence characterization of `Instance.IsBatchFeasible`. -/
@[grind =]
lemma Instance.isBatchFeasible_iff {I : Instance} {X : Finset (Fin I.n)} :
    I.IsBatchFeasible X ↔ ∀ t : ℕ, I.batchMem X t ≤ I.M := by
  rfl

/-- Checking dynamic batch feasibility at all $t \in \mathbb{N}$ is equivalent to checking only the
breakpoints $t = o_j$ for $r_j \in \mathcal{X}$. -/
theorem Instance.isBatchFeasible_iff_forall_mem (I : Instance) (X : Finset (Fin I.n)) :
    I.IsBatchFeasible X ↔ ∀ j ∈ X, I.batchMem X (I.req j).o ≤ I.M := by
  constructor
  · intro h j _
    exact h (I.req j).o
  · intro h t
    by_cases ht0 : t = 0
    · subst ht0; simp
    have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
    set S := X.filter fun i ↦ t ≤ (I.req i).o
    by_cases hS : S.Nonempty
    · obtain ⟨j₀, hj₀S, hj₀min⟩ := Finset.exists_min_image S (fun i ↦ (I.req i).o) hS
      have hj₀X : j₀ ∈ X := (Finset.mem_filter.mp hj₀S).1
      have ht_le : t ≤ (I.req j₀).o := (Finset.mem_filter.mp hj₀S).2
      have ho1 : 1 ≤ (I.req j₀).o := ht1.trans ht_le
      calc I.batchMem X t
          ≤ I.batchMem X (I.req j₀).o := by
            rw [Instance.batchMem_def, Instance.batchMem_def]
            refine Finset.sum_le_sum fun i hi ↦ ?_
            split_ifs with h1 h2
            · omega
            · exfalso
              have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hi, h1.2⟩
              exact h2 ⟨ho1, hj₀min i hiS⟩
            · exact Nat.zero_le _
            · exact le_rfl
        _ ≤ I.M := h j₀ hj₀X
    · have hzero : I.batchMem X t = 0 := by
        rw [Instance.batchMem_def]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp only [ite_eq_right_iff]
        intro h1
        exact absurd ⟨i, Finset.mem_filter.mpr ⟨hi, h1.2⟩⟩ hS
      rw [hzero]
      exact Nat.zero_le _

/-- Dynamic batch feasibility is equivalent to checking the active-request memory inequality at
every decode step $u \in \{1, \dots, \max_{i \in \mathcal{X}} o_i\}$. -/
theorem Instance.isBatchFeasible_iff_Icc (I : Instance) (X : Finset (Fin I.n)) :
    I.IsBatchFeasible X ↔
      ∀ u ∈ Finset.Icc 1 (X.sup fun i ↦ (I.req i).o),
        (∑ i ∈ X.filter (fun i ↦ u ≤ (I.req i).o), ((I.req i).s + u)) ≤ I.M := by
  have hsum_eq : ∀ {u : ℕ}, 1 ≤ u →
      (∑ i ∈ X.filter (fun i ↦ u ≤ (I.req i).o), ((I.req i).s + u)) = I.batchMem X u := by
    intro u hu
    rw [Instance.batchMem_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hu, true_and]
  constructor
  · intro h u hu
    rw [hsum_eq (Finset.mem_Icc.mp hu).1]
    exact h u
  · intro h t
    by_cases ht0 : t = 0
    · subst ht0; simp
    have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
    by_cases ht_sup : t ≤ X.sup fun i ↦ (I.req i).o
    · rw [← hsum_eq ht1]
      exact h t (Finset.mem_Icc.mpr ⟨ht1, ht_sup⟩)
    · have hzero : I.batchMem X t = 0 := by
        rw [Instance.batchMem_def]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hle : (I.req i).o ≤ X.sup fun j ↦ (I.req j).o :=
          Finset.le_sup (f := fun j ↦ (I.req j).o) hi
        have hnot : ¬ t ≤ (I.req i).o := fun hle' ↦ ht_sup (hle'.trans hle)
        simp only [hnot, and_false, ↓reduceIte]
      rw [hzero]
      exact Nat.zero_le _

/-- Decidability of `Instance.IsBatchFeasible` via its finite breakpoint characterization. -/
instance Instance.instDecidableIsBatchFeasible (I : Instance) (X : Finset (Fin I.n)) :
    Decidable (I.IsBatchFeasible X) :=
  decidable_of_iff (∀ j ∈ X, I.batchMem X (I.req j).o ≤ I.M)
    (I.isBatchFeasible_iff_forall_mem X).symm

/-- Any subset of a dynamically feasible batch is dynamically feasible. -/
lemma Instance.IsBatchFeasible.subset {I : Instance} {X Y : Finset (Fin I.n)}
    (hY : I.IsBatchFeasible Y) (hXY : X ⊆ Y) : I.IsBatchFeasible X :=
  fun t ↦ (I.batchMem_mono hXY t).trans (hY t)

/-- Every singleton batch is dynamically feasible in a valid instance. -/
lemma Instance.isBatchFeasible_singleton {I : Instance} (hI : I.IsValid) (i : Fin I.n) :
    I.IsBatchFeasible {i} := by
  rw [I.isBatchFeasible_iff_forall_mem]
  intro j hj
  rw [Finset.mem_singleton.mp hj, Instance.batchMem_def, Finset.sum_singleton]
  simp only [le_refl, and_true]
  split_ifs
  · exact hI.peak_le i
  · exact Nat.zero_le _

/-- Static peak-sum batch feasibility: $\sum_{i \in \mathcal{X}} (s_i + o_i) \le M$. -/
def Instance.IsPeakSumFeasible (I : Instance) (X : Finset (Fin I.n)) : Prop :=
  ∑ i ∈ X, ((I.req i).s + (I.req i).o) ≤ I.M

/-- Definitional unfolding of `Instance.IsPeakSumFeasible`. -/
lemma Instance.isPeakSumFeasible_def (I : Instance) (X : Finset (Fin I.n)) :
    I.IsPeakSumFeasible X = (∑ i ∈ X, ((I.req i).s + (I.req i).o) ≤ I.M) := by
  rfl

/-- Equivalence characterization of `Instance.IsPeakSumFeasible`. -/
@[simp, grind =]
lemma Instance.isPeakSumFeasible_iff {I : Instance} {X : Finset (Fin I.n)} :
    I.IsPeakSumFeasible X ↔ ∑ i ∈ X, ((I.req i).s + (I.req i).o) ≤ I.M := by
  rfl

/-- Static peak-sum feasibility implies dynamic batch feasibility. -/
theorem Instance.IsPeakSumFeasible.isBatchFeasible {I : Instance} {X : Finset (Fin I.n)}
    (h : I.IsPeakSumFeasible X) : I.IsBatchFeasible X := by
  intro t
  calc I.batchMem X t
      ≤ ∑ i ∈ X, ((I.req i).s + (I.req i).o) := by
        rw [Instance.batchMem_def]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with ht
        · omega
        · exact Nat.zero_le _
    _ ≤ I.M := h

/-- Any subset of a static peak-sum feasible batch is static peak-sum feasible. -/
lemma Instance.IsPeakSumFeasible.subset {I : Instance} {X Y : Finset (Fin I.n)}
    (hY : I.IsPeakSumFeasible Y) (hXY : X ⊆ Y) : I.IsPeakSumFeasible X :=
  (Finset.sum_le_sum_of_subset hXY).trans hY

/-- Every singleton batch is static peak-sum feasible in a valid instance. -/
lemma Instance.isPeakSumFeasible_singleton {I : Instance} (hI : I.IsValid) (i : Fin I.n) :
    I.IsPeakSumFeasible {i} := by
  rw [Instance.isPeakSumFeasible_def, Finset.sum_singleton]
  exact hI.peak_le i

/-- Total decode length $\sum_{i \in \mathcal{X}} o_i$ of a batch `X`. -/
def Instance.sumOutput (I : Instance) (X : Finset (Fin I.n)) : ℕ :=
  ∑ i ∈ X, (I.req i).o

/-- Definitional unfolding of `Instance.sumOutput`. -/
lemma Instance.sumOutput_def (I : Instance) (X : Finset (Fin I.n)) :
    I.sumOutput X = ∑ i ∈ X, (I.req i).o := by
  rfl

/-- For a nonempty batch in a valid instance, `0 < I.sumOutput X`. -/
lemma Instance.sumOutput_pos {I : Instance} (hI : I.IsValid) {X : Finset (Fin I.n)}
    (hX : X.Nonempty) : 0 < I.sumOutput X := by
  obtain ⟨i, hi⟩ := hX
  rw [Instance.sumOutput_def]
  calc 0 < (I.req i).o := hI.o_pos i
    _ ≤ ∑ j ∈ X, (I.req j).o :=
        Finset.single_le_sum (f := fun j : Fin I.n ↦ (I.req j).o) (fun _ _ ↦ Nat.zero_le _) hi

/-- Average decode length $\bar{o}(\mathcal{X}) = (\sum_{i \in \mathcal{X}} o_i) / |\mathcal{X}|$.
-/
noncomputable def Instance.avgOutput (I : Instance) (X : Finset (Fin I.n)) : ℝ :=
  (I.sumOutput X : ℝ) / (X.card : ℝ)

/-- Definitional unfolding of `Instance.avgOutput`. -/
lemma Instance.avgOutput_def (I : Instance) (X : Finset (Fin I.n)) :
    I.avgOutput X = (I.sumOutput X : ℝ) / (X.card : ℝ) := by
  rfl

/-- Batch quality metric $F(\mathcal{X}) = (\sum_{i \in \mathcal{X}} o_i) / |\mathcal{X}|^2$. -/
noncomputable def Instance.fMetric (I : Instance) (X : Finset (Fin I.n)) : ℝ :=
  (I.sumOutput X : ℝ) / ((X.card : ℝ) ^ 2)

/-- Definitional unfolding of `Instance.fMetric`. -/
lemma Instance.fMetric_def (I : Instance) (X : Finset (Fin I.n)) :
    I.fMetric X = (I.sumOutput X : ℝ) / ((X.card : ℝ) ^ 2) := by
  rfl

/-- Throughput density $\Phi(\mathcal{X}) = |\mathcal{X}| / \bar{o}(\mathcal{X})$. -/
noncomputable def Instance.throughputDensity (I : Instance) (X : Finset (Fin I.n)) : ℝ :=
  (X.card : ℝ) / I.avgOutput X

/-- Definitional unfolding of `Instance.throughputDensity`. -/
lemma Instance.throughputDensity_def (I : Instance) (X : Finset (Fin I.n)) :
    I.throughputDensity X = (X.card : ℝ) / I.avgOutput X := by
  rfl

/-- Relation $F(\mathcal{X}) = \bar{o}(\mathcal{X}) / |\mathcal{X}|$. -/
theorem Instance.fMetric_eq_avgOutput_div_card (I : Instance) (X : Finset (Fin I.n)) :
    I.fMetric X = I.avgOutput X / (X.card : ℝ) := by
  rw [Instance.fMetric_def, Instance.avgOutput_def, div_div, sq]

/-- Relation $\Phi(\mathcal{X}) = 1 / F(\mathcal{X})$. -/
theorem Instance.throughputDensity_eq_inv_fMetric (I : Instance) (X : Finset (Fin I.n)) :
    I.throughputDensity X = (I.fMetric X)⁻¹ := by
  rw [Instance.throughputDensity_def, Instance.avgOutput_def, Instance.fMetric_def,
    inv_div, div_div_eq_mul_div, sq]

/-- For a nonempty batch in a valid instance, $0 < F(\mathcal{X})$. -/
lemma Instance.fMetric_pos {I : Instance} (hI : I.IsValid) {X : Finset (Fin I.n)}
    (hX : X.Nonempty) : 0 < I.fMetric X := by
  rw [Instance.fMetric_def]
  have h1 : (0 : ℝ) < I.sumOutput X := Nat.cast_pos.mpr (I.sumOutput_pos hI hX)
  have _h2 : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  positivity

/-- Exact integer cross-multiplication criterion for $F(\mathcal{X}) \le F(\mathcal{Y})$. -/
theorem Instance.fMetric_le_iff {I : Instance} {X Y : Finset (Fin I.n)}
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    I.fMetric X ≤ I.fMetric Y ↔ I.sumOutput X * Y.card ^ 2 ≤ I.sumOutput Y * X.card ^ 2 := by
  have hXc : (0 : ℝ) < (X.card : ℝ) ^ 2 := by
    have : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos; positivity
  have hYc : (0 : ℝ) < (Y.card : ℝ) ^ 2 := by
    have : (0 : ℝ) < Y.card := Nat.cast_pos.mpr hY.card_pos; positivity
  rw [Instance.fMetric_def, Instance.fMetric_def, div_le_div_iff₀ hXc hYc]
  exact_mod_cast Iff.rfl

/-- Exact integer cross-multiplication criterion for $F(\mathcal{X}) < F(\mathcal{Y})$. -/
theorem Instance.fMetric_lt_iff {I : Instance} {X Y : Finset (Fin I.n)}
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    I.fMetric X < I.fMetric Y ↔ I.sumOutput X * Y.card ^ 2 < I.sumOutput Y * X.card ^ 2 := by
  have hXc : (0 : ℝ) < (X.card : ℝ) ^ 2 := by
    have : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos; positivity
  have hYc : (0 : ℝ) < (Y.card : ℝ) ^ 2 := by
    have : (0 : ℝ) < Y.card := Nat.cast_pos.mpr hY.card_pos; positivity
  rw [Instance.fMetric_def, Instance.fMetric_def, div_lt_div_iff₀ hXc hYc]
  exact_mod_cast Iff.rfl

/-- Exact integer cross-multiplication criterion for $F(\mathcal{X}) = F(\mathcal{Y})$. -/
theorem Instance.fMetric_eq_iff {I : Instance} {X Y : Finset (Fin I.n)}
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    I.fMetric X = I.fMetric Y ↔ I.sumOutput X * Y.card ^ 2 = I.sumOutput Y * X.card ^ 2 := by
  constructor
  · intro h
    exact le_antisymm ((I.fMetric_le_iff hX hY).mp h.le) ((I.fMetric_le_iff hY hX).mp h.ge)
  · intro h
    exact le_antisymm ((I.fMetric_le_iff hX hY).mpr h.le) ((I.fMetric_le_iff hY hX).mpr h.ge)

/-- Generic lexicographic Phase 1 optimality of a batch `X ⊆ R` within a candidate family `P`:
`X` is nonempty, satisfies `P`, and minimizes `(F(X), -|X|)` over all nonempty `Y ⊆ R` satisfying
`P`. -/
def Instance.IsOptimalBatchFor (I : Instance) (P : Finset (Fin I.n) → Prop)
    (R X : Finset (Fin I.n)) : Prop :=
  X.Nonempty ∧ X ⊆ R ∧ P X ∧
    ∀ Y, Y ⊆ R → Y.Nonempty → P Y →
      I.fMetric X < I.fMetric Y ∨ (I.fMetric X = I.fMetric Y ∧ Y.card ≤ X.card)

/-- Definitional unfolding of `Instance.IsOptimalBatchFor`. -/
lemma Instance.isOptimalBatchFor_def (I : Instance) (P : Finset (Fin I.n) → Prop)
    (R X : Finset (Fin I.n)) :
    I.IsOptimalBatchFor P R X =
      (X.Nonempty ∧ X ⊆ R ∧ P X ∧
        ∀ Y, Y ⊆ R → Y.Nonempty → P Y →
          I.fMetric X < I.fMetric Y ∨ (I.fMetric X = I.fMetric Y ∧ Y.card ≤ X.card)) := by
  rfl

/-- A `P`-optimal batch `X` satisfies $F(\mathcal{X}) \le F(\mathcal{Y})$ for every nonempty
`Y ⊆ R` satisfying `P`. -/
lemma Instance.IsOptimalBatchFor.fMetric_le {I : Instance} {P : Finset (Fin I.n) → Prop}
    {R X Y : Finset (Fin I.n)} (hopt : I.IsOptimalBatchFor P R X) (hYR : Y ⊆ R)
    (hYne : Y.Nonempty) (hPY : P Y) : I.fMetric X ≤ I.fMetric Y := by
  rcases hopt.2.2.2 Y hYR hYne hPY with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Any nonempty `Y ⊆ R` satisfying `P` with strictly larger cardinality than a `P`-optimal batch
`X` has strictly larger $F$-metric. -/
lemma Instance.IsOptimalBatchFor.fMetric_lt_of_card_lt {I : Instance} {P : Finset (Fin I.n) → Prop}
    {R X Y : Finset (Fin I.n)} (hopt : I.IsOptimalBatchFor P R X) (hYR : Y ⊆ R)
    (hYne : Y.Nonempty) (hPY : P Y) (hcard : X.card < Y.card) : I.fMetric X < I.fMetric Y := by
  rcases hopt.2.2.2 Y hYR hYne hPY with hlt | ⟨_, hle⟩
  · exact hlt
  · exact absurd hle (not_le.mpr hcard)

/-- Lexicographic Phase 1 optimality of a batch `X ⊆ R`: `X` is nonempty, dynamically feasible,
and minimizes `(F(X), -|X|)` over all nonempty feasible subsets of `R`. -/
def Instance.IsOptimalBatch (I : Instance) (R X : Finset (Fin I.n)) : Prop :=
  X.Nonempty ∧ X ⊆ R ∧ I.IsBatchFeasible X ∧
    ∀ Y, Y ⊆ R → Y.Nonempty → I.IsBatchFeasible Y →
      I.fMetric X < I.fMetric Y ∨ (I.fMetric X = I.fMetric Y ∧ Y.card ≤ X.card)

/-- Definitional unfolding of `Instance.IsOptimalBatch`. -/
lemma Instance.isOptimalBatch_def (I : Instance) (R X : Finset (Fin I.n)) :
    I.IsOptimalBatch R X =
      (X.Nonempty ∧ X ⊆ R ∧ I.IsBatchFeasible X ∧
        ∀ Y, Y ⊆ R → Y.Nonempty → I.IsBatchFeasible Y →
          I.fMetric X < I.fMetric Y ∨ (I.fMetric X = I.fMetric Y ∧ Y.card ≤ X.card)) := by
  rfl

/-- An optimal batch `X` satisfies $F(\mathcal{X}) \le F(\mathcal{Y})$ for every nonempty feasible
`Y ⊆ R`. -/
lemma Instance.IsOptimalBatch.fMetric_le {I : Instance} {R X Y : Finset (Fin I.n)}
    (hopt : I.IsOptimalBatch R X) (hYR : Y ⊆ R) (hYne : Y.Nonempty)
    (hYfeas : I.IsBatchFeasible Y) : I.fMetric X ≤ I.fMetric Y := by
  rcases hopt.2.2.2 Y hYR hYne hYfeas with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Any nonempty feasible `Y ⊆ R` with strictly larger cardinality than an optimal batch `X` has
strictly larger $F$-metric. -/
lemma Instance.IsOptimalBatch.fMetric_lt_of_card_lt {I : Instance} {R X Y : Finset (Fin I.n)}
    (hopt : I.IsOptimalBatch R X) (hYR : Y ⊆ R) (hYne : Y.Nonempty)
    (hYfeas : I.IsBatchFeasible Y) (hcard : X.card < Y.card) : I.fMetric X < I.fMetric Y := by
  rcases hopt.2.2.2 Y hYR hYne hYfeas with hlt | ⟨_, hle⟩
  · exact hlt
  · exact absurd hle (not_le.mpr hcard)

/-- Dynamic Phase 1 optimality coincides with `Instance.IsOptimalBatchFor I.IsBatchFeasible`. -/
lemma Instance.isOptimalBatch_iff_for (I : Instance) (R X : Finset (Fin I.n)) :
    I.IsOptimalBatch R X ↔ I.IsOptimalBatchFor I.IsBatchFeasible R X :=
  Iff.rfl

/-- Static lexicographic Phase 1 optimality of a batch `X ⊆ R` over the peak-sum feasible
candidate family `I.IsPeakSumFeasible`. -/
def Instance.IsOptimalStaticBatch (I : Instance) (R X : Finset (Fin I.n)) : Prop :=
  I.IsOptimalBatchFor I.IsPeakSumFeasible R X

/-- Definitional unfolding of `Instance.IsOptimalStaticBatch`. -/
lemma Instance.isOptimalStaticBatch_def (I : Instance) (R X : Finset (Fin I.n)) :
    I.IsOptimalStaticBatch R X = I.IsOptimalBatchFor I.IsPeakSumFeasible R X := by
  rfl

/-- A static optimal batch `X` satisfies $F(\mathcal{X}) \le F(\mathcal{Y})$ for every nonempty
static peak-sum feasible `Y ⊆ R`. -/
lemma Instance.IsOptimalStaticBatch.fMetric_le {I : Instance} {R X Y : Finset (Fin I.n)}
    (hopt : I.IsOptimalStaticBatch R X) (hYR : Y ⊆ R) (hYne : Y.Nonempty)
    (hYfeas : I.IsPeakSumFeasible Y) : I.fMetric X ≤ I.fMetric Y :=
  Instance.IsOptimalBatchFor.fMetric_le hopt hYR hYne hYfeas

/-- Any nonempty static peak-sum feasible `Y ⊆ R` with strictly larger cardinality than a static
optimal batch `X` has strictly larger $F$-metric. -/
lemma Instance.IsOptimalStaticBatch.fMetric_lt_of_card_lt {I : Instance} {R X Y : Finset (Fin I.n)}
    (hopt : I.IsOptimalStaticBatch R X) (hYR : Y ⊆ R) (hYne : Y.Nonempty)
    (hYfeas : I.IsPeakSumFeasible Y) (hcard : X.card < Y.card) : I.fMetric X < I.fMetric Y :=
  Instance.IsOptimalBatchFor.fMetric_lt_of_card_lt hopt hYR hYne hYfeas hcard

/-- Approximation ratio of a scheduling policy `policy : (I : Instance) → Schedule I` over all
nonempty valid instances (defined via `sSup`). -/
noncomputable def approxRatio (policy : (I : Instance) → Schedule I) : ℝ :=
  sSup {r : ℝ | ∃ I : Instance, I.IsValid ∧ 0 < I.n ∧
    r = ((policy I).tel : ℝ) / (I.optTel : ℝ)}

/-- Definitional unfolding of `approxRatio`. -/
lemma approxRatio_def (policy : (I : Instance) → Schedule I) :
    approxRatio policy =
      sSup {r : ℝ | ∃ I : Instance, I.IsValid ∧ 0 < I.n ∧
        r = ((policy I).tel : ℝ) / (I.optTel : ℝ)} := by
  rfl

/-- If a scheduling policy achieves ratio `≤ C` on every nonempty valid instance, then its
approximation ratio is `≤ C`. -/
theorem approxRatio_le_of_forall {policy : (I : Instance) → Schedule I} {C : ℝ}
    (h : ∀ I : Instance, I.IsValid → 0 < I.n → ((policy I).tel : ℝ) ≤ C * (I.optTel : ℝ)) :
    approxRatio policy ≤ C := by
  rw [approxRatio_def]
  refine csSup_le (α := ℝ) ?_ ?_
  · let I₀ : Instance := ⟨1, fun _ ↦ ⟨1, 1⟩, 2⟩
    have hI₀ : I₀.IsValid := by simp [I₀, Instance.isValid_iff]
    exact ⟨((policy I₀).tel : ℝ) / (I₀.optTel : ℝ), I₀, hI₀, Nat.zero_lt_one, rfl⟩
  · rintro r ⟨I, hI, hn, rfl⟩
    have hopt : (0 : ℝ) < I.optTel := Nat.cast_pos.mpr (I.optTel_pos hI hn)
    exact (div_le_iff₀ hopt).mpr (h I hI hn)

end Papers.arxiv_2508_06133
