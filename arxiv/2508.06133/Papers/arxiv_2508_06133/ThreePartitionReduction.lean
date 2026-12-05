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

public import Papers.arxiv_2508_06133.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Restricted 3-Partition Reduction for Total End-to-End Latency Minimization

Formalization of the restricted 3-Partition reduction from Appendix B (`appendmodel.tex`, Proof of
Theorem `\ref{thm:latencynp}`) of Wang, Ye, and Zhou (`arXiv:2508.06133v5`): reducing the strongly
$\mathrm{NP}$-hard restricted 3-Partition problem ($T/4 < x_i < T/2$, $\sum_{i=1}^{3m} x_i = m T$)
to unit-decode LLM serving instances $(x_i, 1)$ with KV-cache capacity $M = T + 3$ and optimal
total end-to-end latency threshold $3 m (m + 1) / 2$.

## Main declarations

- `memAt_succ_of_unit_o`, `tel_of_unit_o`, `sum_start_add_one_ge`,
  `tight_batches_of_sum_start_le`: reusable unit-decode memory, latency, and batch-cardinality
  lower-bound lemmas.
- `RestrictedThreePartition`, `RestrictedThreePartition.HasSolution`,
  `RestrictedThreePartition.toLLMInstance`, `RestrictedThreePartition.toLLMInstance_isValid`,
  `RestrictedThreePartition.tel_ge`, `RestrictedThreePartition.hasSolution_iff_exists_tel`,
  `RestrictedThreePartition.hasSolution_iff_optTel`: the paper's restricted 3-Partition reduction
  and exact optimal-TEL equivalence.
- `restrictedThreePartitionYesWitness`, `restrictedThreePartitionNoWitness`,
  `restrictedThreePartition_witness_separation`: concrete non-degenerate YES/NO witnesses and
  optimal-latency separation.

## Source correspondence

- `appendmodel.tex` (Proof of Theorem `\ref{thm:latencynp}`):
  `RestrictedThreePartition`, `RestrictedThreePartition.toLLMInstance`,
  `RestrictedThreePartition.toLLMInstance_isValid`, `RestrictedThreePartition.tel_ge`,
  `RestrictedThreePartition.hasSolution_iff_exists_tel`,
  `RestrictedThreePartition.hasSolution_iff_optTel`.
-/

public section

namespace Papers.arxiv_2508_06133

/-! ### Unit-Decode and Batch-Cardinality Lower Bound Helpers -/

/-- Step memory usage at step `k + 1` for a unit-decode instance (`o_i = 1` for all `i`). -/
lemma memAt_succ_of_unit_o {I : Instance} (ho : ∀ i : Fin I.n, (I.req i).o = 1)
    (sched : Schedule I) (k : ℕ) :
    sched.memAt (k + 1) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin I.n ↦ sched.start i = k), ((I.req i).s + 1) := by
  rw [Schedule.memAt_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ho i]
  by_cases h : sched.start i = k
  · subst h; simp
  · have hcond : ¬ (sched.start i < k + 1 ∧ k + 1 ≤ sched.start i + 1) := by omega
    simp only [hcond, h, ↓reduceIte]

/-- Total end-to-end latency for a unit-decode instance (`o_i = 1` for all `i`). -/
lemma tel_of_unit_o {I : Instance} (ho : ∀ i : Fin I.n, (I.req i).o = 1)
    (sched : Schedule I) :
    sched.tel = ∑ i : Fin I.n, (sched.start i + 1) := by
  rw [Schedule.tel_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Schedule.completionTime_apply, ho i]

private lemma two_mul_sum_range_succ_mul (c m : ℕ) :
    2 * ∑ k ∈ Finset.range m, (k + 1) * c = c * m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma sum_range_succ_mul (c m : ℕ) :
    ∑ k ∈ Finset.range m, (k + 1) * c = c * m * (m + 1) / 2 := by
  have h := two_mul_sum_range_succ_mul c m
  omega

/-- Lower bound on `∑ i, (start i + 1)` over `c * m` requests when at most `c` requests start at
each time step `k`. -/
lemma sum_start_add_one_ge (c m : ℕ) (start : Fin (c * m) → ℕ)
    (hcard : ∀ k : ℕ, (Finset.univ.filter fun i : Fin (c * m) ↦ start i = k).card ≤ c) :
    c * m * (m + 1) / 2 + (Finset.univ.filter fun i : Fin (c * m) ↦ m ≤ start i).card ≤
      ∑ i : Fin (c * m), (start i + 1) := by
  set A : Finset (Fin (c * m)) := Finset.univ.filter fun i ↦ start i < m
  set B : Finset (Fin (c * m)) := Finset.univ.filter fun i ↦ m ≤ start i
  set S : ℕ → Finset (Fin (c * m)) := fun k ↦ Finset.univ.filter fun i ↦ start i = k
  have hAB_disj : Disjoint A B :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hAB_union : A ∪ B = Finset.univ := by
    ext i
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge (start i) m
  have hAB_card : A.card + B.card = c * m := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, Finset.card_univ, Fintype.card_fin]
  have hsum_split :
      ∑ i : Fin (c * m), (start i + 1) = (∑ i ∈ A, (start i + 1)) + ∑ i ∈ B, (start i + 1) := by
    rw [← hAB_union, Finset.sum_union hAB_disj]
  have hS_eq : ∀ k ∈ Finset.range m, A.filter (fun i ↦ start i = k) = S k := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    ext i
    simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  have hA_card : A.card = ∑ k ∈ Finset.range m, (S k).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := start) (t := Finset.range m)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hS_eq k hk]
  have hA_sum : ∑ i ∈ A, (start i + 1) = ∑ k ∈ Finset.range m, (k + 1) * (S k).card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := start) (t := Finset.range m)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hS_eq k hk]
    calc ∑ i ∈ S k, (start i + 1)
        = ∑ _i ∈ S k, (k + 1) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      _ = (k + 1) * (S k).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hrem_sum : ∑ k ∈ Finset.range m, (c - (S k).card) = B.card := by
    have htot : (∑ k ∈ Finset.range m, (S k).card) + ∑ k ∈ Finset.range m, (c - (S k).card) =
        c * m := by
      rw [← Finset.sum_add_distrib]
      calc ∑ k ∈ Finset.range m, ((S k).card + (c - (S k).card))
          = ∑ _k ∈ Finset.range m, c :=
            Finset.sum_congr rfl fun k _ ↦ Nat.add_sub_of_le (hcard k)
        _ = c * m := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    omega
  have htri_split :
      c * m * (m + 1) / 2 =
        (∑ k ∈ Finset.range m, (k + 1) * (S k).card) +
          ∑ k ∈ Finset.range m, (k + 1) * (c - (S k).card) := by
    rw [← sum_range_succ_mul c m, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_add, Nat.add_sub_of_le (hcard k)]
  have hrem_le : ∑ k ∈ Finset.range m, (k + 1) * (c - (S k).card) ≤ m * B.card := by
    calc ∑ k ∈ Finset.range m, (k + 1) * (c - (S k).card)
        ≤ ∑ k ∈ Finset.range m, m * (c - (S k).card) :=
          Finset.sum_le_sum fun k hk ↦ Nat.mul_le_mul_right _ (Finset.mem_range.mp hk)
      _ = m * ∑ k ∈ Finset.range m, (c - (S k).card) := (Finset.mul_sum _ _ _).symm
      _ = m * B.card := by rw [hrem_sum]
  have hB_ge : m * B.card + B.card ≤ ∑ i ∈ B, (start i + 1) := by
    calc m * B.card + B.card
        = (m + 1) * B.card := by rw [Nat.add_one_mul]
      _ = ∑ _i ∈ B, (m + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ B, (start i + 1) := Finset.sum_le_sum fun i hi ↦ by
          have := (Finset.mem_filter.mp hi).2; omega
  omega

/-- Equality characterization in `sum_start_add_one_ge`: if
`∑ i, (start i + 1) ≤ c * m * (m + 1) / 2` and at most `c` requests start at each step, then all
requests start in `{0, ..., m - 1}` with exactly `c` requests starting at each step `k < m`. -/
lemma tight_batches_of_sum_start_le (c m : ℕ) (start : Fin (c * m) → ℕ)
    (hcard : ∀ k : ℕ, (Finset.univ.filter fun i : Fin (c * m) ↦ start i = k).card ≤ c)
    (hle : ∑ i : Fin (c * m), (start i + 1) ≤ c * m * (m + 1) / 2) :
    (∀ i : Fin (c * m), start i < m) ∧
      ∀ k < m, (Finset.univ.filter fun i : Fin (c * m) ↦ start i = k).card = c := by
  have hge := sum_start_add_one_ge c m start hcard
  have hB0 : (Finset.univ.filter fun i : Fin (c * m) ↦ m ≤ start i).card = 0 := by omega
  have hlt : ∀ i : Fin (c * m), start i < m := by
    intro i
    by_contra hge_i
    have hmem : i ∈ Finset.univ.filter (fun j : Fin (c * m) ↦ m ≤ start j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hpos : 0 < (Finset.univ.filter fun j : Fin (c * m) ↦ m ≤ start j).card :=
      Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  refine ⟨hlt, fun k hk ↦ ?_⟩
  have htot :
      ∑ r ∈ Finset.range m, (Finset.univ.filter fun i : Fin (c * m) ↦ start i = r).card =
        ∑ _r ∈ Finset.range m, c := by
    have hfib : (Finset.univ : Finset (Fin (c * m))).card =
        ∑ r ∈ Finset.range m, (Finset.univ.filter fun i : Fin (c * m) ↦ start i = r).card :=
      Finset.card_eq_sum_card_fiberwise (f := start) (s := Finset.univ)
        (t := Finset.range m) (fun i _ ↦ Finset.mem_range.mpr (hlt i))
    rw [Finset.card_univ, Fintype.card_fin] at hfib
    rw [← hfib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  exact (Finset.sum_eq_sum_iff_of_le fun r _ ↦ hcard r).mp htot k (Finset.mem_range.mpr hk)

/-! ### Restricted 3-Partition Reduction (`appendmodel.tex`) -/

/-- An instance of the restricted 3-Partition problem: `3 * m` integers `x_i` satisfying
`T / 4 < x_i < T / 2` (expressed without integer division as `T < 4 * x_i` and `2 * x_i < T`)
and summing to `m * T`. -/
structure RestrictedThreePartition where
  /-- Number of 3-element groups $m$. -/
  m : ℕ
  /-- Common group target sum $T$. -/
  T : ℕ
  /-- Input integer weights $x_i$ for $i \in \mathrm{Fin}\ (3 m)$. -/
  x : Fin (3 * m) → ℕ
  /-- Strict lower bound $T/4 < x_i$, expressed as $T < 4 x_i$. -/
  hlower : ∀ i, T < 4 * x i
  /-- Strict upper bound $x_i < T/2$, expressed as $2 x_i < T$. -/
  hupper : ∀ i, 2 * x i < T
  /-- Total sum constraint $\sum_i x_i = m T$. -/
  hsum : ∑ i, x i = m * T

/-- A restricted 3-Partition instance has a solution if its `3 * m` elements can be partitioned
into `m` groups (indexed by `Fin m`) whose weights each sum to `T`. -/
def RestrictedThreePartition.HasSolution (P : RestrictedThreePartition) : Prop :=
  ∃ assign : Fin (3 * P.m) → Fin P.m,
    ∀ k : Fin P.m, ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = k), P.x i = P.T

/-- Definitional unfolding of `RestrictedThreePartition.HasSolution`. -/
lemma RestrictedThreePartition.hasSolution_def (P : RestrictedThreePartition) :
    P.HasSolution =
      (∃ assign : Fin (3 * P.m) → Fin P.m,
        ∀ k : Fin P.m, ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = k), P.x i = P.T) := by
  rfl

/-- Equivalence characterization of `RestrictedThreePartition.HasSolution`. -/
@[grind =]
lemma RestrictedThreePartition.hasSolution_iff (P : RestrictedThreePartition) :
    P.HasSolution ↔
      ∃ assign : Fin (3 * P.m) → Fin P.m,
        ∀ k : Fin P.m, ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = k), P.x i = P.T := by
  rfl

/-- Unit-decode LLM serving instance constructed from a restricted 3-Partition instance `P`:
`3 * P.m` requests `(x_i, 1)` with KV-cache capacity `M = P.T + 3`. -/
def RestrictedThreePartition.toLLMInstance (P : RestrictedThreePartition) : Instance :=
  ⟨3 * P.m, fun i ↦ ⟨P.x i, 1⟩, P.T + 3⟩

/-- Definitional unfolding of `RestrictedThreePartition.toLLMInstance`. -/
lemma RestrictedThreePartition.toLLMInstance_def (P : RestrictedThreePartition) :
    P.toLLMInstance = ⟨3 * P.m, fun i ↦ ⟨P.x i, 1⟩, P.T + 3⟩ := by
  rfl

/-- The LLM serving instance `P.toLLMInstance` satisfies all validity conditions (`1 ≤ s_i`,
`1 ≤ o_i`, `s_i + o_i ≤ M`, and `0 < M`). -/
theorem RestrictedThreePartition.toLLMInstance_isValid (P : RestrictedThreePartition) :
    P.toLLMInstance.IsValid := by
  rw [Instance.isValid_iff]
  refine ⟨by change 0 < P.T + 3; omega, fun i ↦ ?_⟩
  have hl := P.hlower i
  have hu := P.hupper i
  change 1 ≤ P.x i ∧ 1 ≤ 1 ∧ P.x i + 1 ≤ P.T + 3
  exact ⟨by omega, le_rfl, by omega⟩

private lemma RestrictedThreePartition.batch_card_le_three (P : RestrictedThreePartition)
    {sched : Schedule P.toLLMInstance} (hfeas : sched.IsFeasible) (k : ℕ) :
    (Finset.univ.filter fun i : Fin P.toLLMInstance.n ↦ sched.start i = k).card ≤ 3 := by
  set S : Finset (Fin P.toLLMInstance.n) := Finset.univ.filter fun i ↦ sched.start i = k
  have hmem : ∑ i ∈ S, (P.x i + 1) ≤ P.T + 3 := by
    have h := (Schedule.isFeasible_iff.mp hfeas) (k + 1)
    rw [memAt_succ_of_unit_o (fun _ ↦ rfl) sched k] at h
    exact h
  have hlb : S.card * (P.T + 5) ≤ 4 * ∑ i ∈ S, (P.x i + 1) := by
    calc S.card * (P.T + 5)
        = ∑ _i ∈ S, (P.T + 5) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ S, (4 * P.x i + 4) := Finset.sum_le_sum fun i _ ↦ by
          have := P.hlower i; omega
      _ = 4 * ∑ i ∈ S, (P.x i + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  by_contra hgt
  have h4 : 4 * (P.T + 5) ≤ S.card * (P.T + 5) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Every feasible schedule for `P.toLLMInstance` has total end-to-end latency at least
`3 * P.m * (P.m + 1) / 2`. -/
theorem RestrictedThreePartition.tel_ge (P : RestrictedThreePartition)
    {sched : Schedule P.toLLMInstance} (hfeas : sched.IsFeasible) :
    3 * P.m * (P.m + 1) / 2 ≤ sched.tel := by
  rw [tel_of_unit_o (fun _ ↦ rfl) sched]
  exact le_trans (Nat.le_add_right _ _)
    (sum_start_add_one_ge 3 P.m sched.start (P.batch_card_le_three hfeas))

private lemma RestrictedThreePartition.group_card_eq_three (P : RestrictedThreePartition)
    (assign : Fin (3 * P.m) → Fin P.m)
    (hsum : ∀ k : Fin P.m, ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = k), P.x i = P.T)
    (k : Fin P.m) :
    (Finset.univ.filter fun i ↦ assign i = k).card = 3 := by
  set S := Finset.univ.filter fun i ↦ assign i = k
  have hkT : 0 < P.T := by
    have hi0 : 0 < 3 * P.m := by have := k.2; omega
    have hu := P.hupper ⟨0, hi0⟩
    omega
  have hlo : 3 ≤ S.card := by
    by_contra hlt
    by_cases hne : S.Nonempty
    · have hstrict : 2 * ∑ i ∈ S, P.x i < S.card * P.T := by
        calc 2 * ∑ i ∈ S, P.x i
            = ∑ i ∈ S, 2 * P.x i := Finset.mul_sum _ _ _
          _ < ∑ _i ∈ S, P.T := Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ P.hupper i
          _ = S.card * P.T := by rw [Finset.sum_const, smul_eq_mul]
      have hle2 : S.card * P.T ≤ 2 * P.T := Nat.mul_le_mul_right P.T (by omega)
      rw [hsum k] at hstrict
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 := hsum k
      change ∑ i ∈ S, P.x i = P.T at h0
      rw [hne, Finset.sum_empty] at h0
      omega
  have hhi : S.card ≤ 3 := by
    by_contra hgt
    have hstrict : S.card * (P.T + 1) ≤ 4 * ∑ i ∈ S, P.x i := by
      calc S.card * (P.T + 1)
          = ∑ _i ∈ S, (P.T + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ S, 4 * P.x i := Finset.sum_le_sum fun i _ ↦ P.hlower i
        _ = 4 * ∑ i ∈ S, P.x i := (Finset.mul_sum _ _ _).symm
    have h4 : 4 * (P.T + 1) ≤ S.card * (P.T + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [hsum k] at hstrict
    omega
  omega

/-- Exact reduction equivalence (`appendmodel.tex`): a restricted 3-Partition instance `P` has a
solution if and only if `P.toLLMInstance` admits a feasible schedule with total end-to-end
latency `3 * P.m * (P.m + 1) / 2`. -/
theorem RestrictedThreePartition.hasSolution_iff_exists_tel (P : RestrictedThreePartition) :
    P.HasSolution ↔
      ∃ sched : Schedule P.toLLMInstance,
        sched.IsFeasible ∧ sched.tel = 3 * P.m * (P.m + 1) / 2 := by
  constructor
  · rintro ⟨assign, hassign⟩
    let sched : Schedule P.toLLMInstance := ⟨fun i ↦ (assign i).1⟩
    refine ⟨sched, ?_, ?_⟩
    · rw [Schedule.isFeasible_iff]
      intro t
      cases t with
      | zero => simp
      | succ k =>
        rw [memAt_succ_of_unit_o (fun _ ↦ rfl) sched k]
        change ∑ i ∈ Finset.univ.filter (fun i : Fin (3 * P.m) ↦ (assign i).1 = k),
            (P.x i + 1) ≤ P.T + 3
        by_cases hk : k < P.m
        · let kf : Fin P.m := ⟨k, hk⟩
          have hfilt :
              (Finset.univ.filter fun i : Fin (3 * P.m) ↦ (assign i).1 = k) =
                Finset.univ.filter fun i ↦ assign i = kf := by
            ext i; simp [kf, Fin.ext_iff]
          rw [hfilt, Finset.sum_add_distrib, hassign kf, Finset.sum_const, smul_eq_mul, mul_one,
            P.group_card_eq_three assign hassign kf]
        · have hemp : (Finset.univ.filter fun i : Fin (3 * P.m) ↦ (assign i).1 = k) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            have := (assign i).2; omega
          rw [hemp, Finset.sum_empty]
          exact Nat.zero_le _
    · rw [tel_of_unit_o (fun _ ↦ rfl) sched]
      change ∑ i : Fin (3 * P.m), ((assign i).1 + 1) = 3 * P.m * (P.m + 1) / 2
      calc ∑ i : Fin (3 * P.m), ((assign i).1 + 1)
          = ∑ k : Fin P.m, ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = k), ((assign i).1 + 1) :=
            (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
        _ = ∑ k : Fin P.m, (k.1 + 1) * 3 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            calc ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = k), ((assign i).1 + 1)
                = ∑ _i ∈ Finset.univ.filter (fun i ↦ assign i = k), (k.1 + 1) :=
                  Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
              _ = (k.1 + 1) * 3 := by
                  rw [Finset.sum_const, smul_eq_mul, mul_comm,
                    P.group_card_eq_three assign hassign k]
        _ = ∑ k ∈ Finset.range P.m, (k + 1) * 3 :=
            Fin.sum_univ_eq_sum_range (fun k ↦ (k + 1) * 3) _
        _ = 3 * P.m * (P.m + 1) / 2 := sum_range_succ_mul 3 P.m
  · rintro ⟨sched, hfeas, htel⟩
    rw [tel_of_unit_o (fun _ ↦ rfl) sched] at htel
    obtain ⟨hlt, hcard3⟩ :=
      tight_batches_of_sum_start_le 3 P.m sched.start (P.batch_card_le_three hfeas) htel.le
    let assign : Fin (3 * P.m) → Fin P.m := fun i ↦ ⟨sched.start i, hlt i⟩
    refine ⟨assign, ?_⟩
    have hle_T : ∀ k : Fin P.m,
        ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = k), P.x i ≤ P.T := by
      intro k
      have hmem := (Schedule.isFeasible_iff.mp hfeas) (k.1 + 1)
      rw [memAt_succ_of_unit_o (fun _ ↦ rfl) sched k.1] at hmem
      have hsum_add :
          (∑ i ∈ Finset.univ.filter (fun i : Fin P.toLLMInstance.n ↦ sched.start i = k.1),
            ((P.toLLMInstance.req i).s + 1)) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin (3 * P.m) ↦ assign i = k), P.x i) + 3 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        have hc : (Finset.univ.filter (fun i : Fin P.toLLMInstance.n ↦ sched.start i = k.1)).card =
            3 := hcard3 k.1 k.2
        rw [hc]
        congr 1
      change (∑ i ∈ Finset.univ.filter (fun i : Fin P.toLLMInstance.n ↦ sched.start i = k.1),
        ((P.toLLMInstance.req i).s + 1)) ≤ P.T + 3 at hmem
      rw [hsum_add] at hmem
      omega
    have hsum_eq :
        ∑ k : Fin P.m, ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = k), P.x i =
          ∑ _k : Fin P.m, P.T := by
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), P.hsum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    intro k
    exact (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle_T j).mp hsum_eq k (Finset.mem_univ k)

/-- Optimal-TEL formulation of the restricted 3-Partition reduction: `P` has a solution if and
only if `P.toLLMInstance.optTel = 3 * P.m * (P.m + 1) / 2`. -/
theorem RestrictedThreePartition.hasSolution_iff_optTel (P : RestrictedThreePartition) :
    P.HasSolution ↔ P.toLLMInstance.optTel = 3 * P.m * (P.m + 1) / 2 := by
  constructor
  · intro hsol
    obtain ⟨sched, hfeas, htel⟩ := P.hasSolution_iff_exists_tel.mp hsol
    have hle : P.toLLMInstance.optTel ≤ 3 * P.m * (P.m + 1) / 2 :=
      htel ▸ P.toLLMInstance.optTel_le_tel sched hfeas
    obtain ⟨opt, hopt_feas, hopt_tel⟩ := P.toLLMInstance.exists_optSchedule P.toLLMInstance_isValid
    have hge : 3 * P.m * (P.m + 1) / 2 ≤ P.toLLMInstance.optTel :=
      hopt_tel ▸ P.tel_ge hopt_feas
    omega
  · intro hopt
    obtain ⟨sched, hfeas, htel⟩ := P.toLLMInstance.exists_optSchedule P.toLLMInstance_isValid
    exact P.hasSolution_iff_exists_tel.mpr ⟨sched, hfeas, htel.trans hopt⟩

/-- Concrete YES-instance witness for `RestrictedThreePartition`: `m = 2`, `T = 10`, weights
`[3, 3, 4, 3, 3, 4]`. -/
def restrictedThreePartitionYesWitness : RestrictedThreePartition where
  m := 2
  T := 10
  x := fun i ↦ [3, 3, 4, 3, 3, 4][i.1]'i.2
  hlower := by decide
  hupper := by decide
  hsum := by decide

/-- Definitional unfolding of `restrictedThreePartitionYesWitness`. -/
lemma restrictedThreePartitionYesWitness_def :
    restrictedThreePartitionYesWitness =
      { m := 2, T := 10, x := fun i ↦ [3, 3, 4, 3, 3, 4][i.1]'i.2,
        hlower := by decide, hupper := by decide, hsum := by decide } := by
  rfl

/-- Concrete NO-instance witness for `RestrictedThreePartition`: `m = 2`, `T = 15`, all-even
weights `[4, 4, 4, 6, 6, 6]` (cannot sum to odd `15`). -/
def restrictedThreePartitionNoWitness : RestrictedThreePartition where
  m := 2
  T := 15
  x := fun i ↦ [4, 4, 4, 6, 6, 6][i.1]'i.2
  hlower := by decide
  hupper := by decide
  hsum := by decide

/-- Definitional unfolding of `restrictedThreePartitionNoWitness`. -/
lemma restrictedThreePartitionNoWitness_def :
    restrictedThreePartitionNoWitness =
      { m := 2, T := 15, x := fun i ↦ [4, 4, 4, 6, 6, 6][i.1]'i.2,
        hlower := by decide, hupper := by decide, hsum := by decide } := by
  rfl

/-- Non-vacuity YES/NO separation for the restricted 3-Partition reduction:
`restrictedThreePartitionYesWitness` attains optimal TEL `9`, while
`restrictedThreePartitionNoWitness` has no solution and strictly larger optimal TEL. -/
theorem restrictedThreePartition_witness_separation :
    (restrictedThreePartitionYesWitness.HasSolution ∧
      restrictedThreePartitionYesWitness.toLLMInstance.optTel = 9) ∧
    (¬ restrictedThreePartitionNoWitness.HasSolution ∧
      9 < restrictedThreePartitionNoWitness.toLLMInstance.optTel) := by
  have hyes : restrictedThreePartitionYesWitness.HasSolution := by
    refine ⟨fun i ↦ if i.1 < 3 then ⟨0, by decide⟩ else ⟨1, by decide⟩, fun k ↦ ?_⟩
    fin_cases k <;> decide
  have hno : ¬ restrictedThreePartitionNoWitness.HasSolution := by
    rintro ⟨assign, hassign⟩
    let k0 : Fin restrictedThreePartitionNoWitness.m := ⟨0, by decide⟩
    have h0 := hassign k0
    have ha2 : ∀ a : Fin (3 * restrictedThreePartitionNoWitness.m),
        restrictedThreePartitionNoWitness.x a % 2 = 0 := by decide
    have heven : ∀ S : Finset (Fin (3 * restrictedThreePartitionNoWitness.m)),
        (∑ i ∈ S, restrictedThreePartitionNoWitness.x i) % 2 = 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have := ha2 a
        omega
    have hmod := heven (Finset.univ.filter fun i ↦ assign i = k0)
    rw [h0] at hmod
    exact absurd hmod (by decide)
  have hopt_yes : restrictedThreePartitionYesWitness.toLLMInstance.optTel = 9 :=
    restrictedThreePartitionYesWitness.hasSolution_iff_optTel.mp hyes
  have hopt_no : 9 < restrictedThreePartitionNoWitness.toLLMInstance.optTel := by
    obtain ⟨opt, hfeas, htel⟩ :=
      restrictedThreePartitionNoWitness.toLLMInstance.exists_optSchedule
        restrictedThreePartitionNoWitness.toLLMInstance_isValid
    have hge : 9 ≤ restrictedThreePartitionNoWitness.toLLMInstance.optTel :=
      htel ▸ restrictedThreePartitionNoWitness.tel_ge hfeas
    have hne : restrictedThreePartitionNoWitness.toLLMInstance.optTel ≠ 9 := by
      intro heq
      exact hno (restrictedThreePartitionNoWitness.hasSolution_iff_optTel.mpr heq)
    omega
  exact ⟨⟨hyes, hopt_yes⟩, ⟨hno, hopt_no⟩⟩

end Papers.arxiv_2508_06133
