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

public import Papers.arxiv_2508_06133.SortedFTransformations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant Approximation Ratio of `Sorted-F`

Formalization of Section 4 and Appendix D (`proof.tex` and
`proofappend.tex`) of Wang, Ye, and Zhou (`arXiv:2508.06133v5`),
establishing Lemma 3 (`\label{lemma:sf_deadline}`), Lemma 4 (`\label{lemma:sf_lower_bound}`), and
Theorem 3 (`\label{thm:cr}`) with approximation factor $40$ for both dynamic synchronous
feasibility and static peak-memory Phase 1 batch selection.

## Main declarations

- `reqWork`, `reqWork_def`, `two_mul_reqWork_eq`, `two_mul_reqWork_ge`,
  `sum_reqWork_le_M_mul_of_completion_le`: memory-time work and capacity-times-horizon lower bound.
- `greedyPackAux`, `greedyPack`, `greedyPack_def`, `greedyPackAux_core`, `greedyPack_spec`,
  `greedyPack_sum_maxOutput_le`: descending-$o$ greedy peak-sum packing and $\sum_j D(\mathcal{B}_j)
  \le 5 t^*$ deadline bound.
- `lemma_sf_deadline`: Lemma 3 (`\label{lemma:sf_deadline}`), partitioning any set of requests
  completing by $t > 0$ into static peak-sum feasible batches with total maximum output at most
  $5 t$.
- `completedCount`, `completedCount_def`, `unfinishedCount`, `unfinishedCount_def`,
  `lemma_sf_lower_bound_of_decomp`, `lemma_sf_lower_bound`, `lemma_sf_lower_bound_static`: Lemma 4
  (`\label{lemma:sf_lower_bound}`), proving $q_k(t) f_k \le 5 t$ and $H / 20 \le
  \mathrm{TEL}(\textup{OPT}; \mathcal{I})$ via finite-breakpoint rectangle domination.
- `thm_cr_tel_of_decomp`, `thm_cr_tel`, `thm_cr_tel_nat`, `thm_cr_static_tel`,
  `thm_cr_static_tel_nat`, `thm_cr`, `thm_cr_static`, `thm_cr_both`: Theorem 3 (`\label{thm:cr}`),
  establishing $\mathrm{TEL}(\textup{Sorted-F}; \mathcal{I}) \le 40\,\mathrm{TEL}(\textup{OPT};
  \mathcal{I})$ and $\mathrm{AR}(\textup{Sorted-F}) \le 40$ for both dynamic and static Phase 1
  selection rules.

## Source correspondence

- `proof.tex` (`\label{thm:cr}`, `\label{lemma:sf_deadline}`,
  `\label{lemma:sf_lower_bound}`, lines 12–130).
- `proofappend.tex` (proofs of Lemma~\ref{lemma:sf_deadline} and
  Lemma~\ref{lemma:sf_lower_bound}, lines 57–173).
-/

public section

namespace Papers.arxiv_2508_06133

/-! ### Part 1: Memory-Time Work and Greedy Peak-Sum Packing -/

/-- Total KV-cache memory-time work $\sum_{j = 0}^{o - 1} (s + j + 1)$ consumed by a request `r`
over its `r.o` active decoding steps. -/
def reqWork (r : Request) : ℕ :=
  ∑ j ∈ Finset.range r.o, (r.s + (j + 1))

/-- Definitional unfolding of `reqWork`. -/
lemma reqWork_def (r : Request) : reqWork r = ∑ j ∈ Finset.range r.o, (r.s + (j + 1)) := by rfl

/-- Exact doubled memory-time identity: $2\,\mathrm{reqWork}(r) = 2 o s + o(o + 1)$. -/
theorem two_mul_reqWork_eq (r : Request) : 2 * reqWork r = 2 * r.o * r.s + r.o * (r.o + 1) := by
  rw [reqWork_def]
  induction r.o with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring

/-- Lower bound $o (s + o) \le 2\,\mathrm{reqWork}(r)$ for any request `r`. -/
theorem two_mul_reqWork_ge (r : Request) : r.o * (r.s + r.o) ≤ 2 * reqWork r := by
  rw [two_mul_reqWork_eq]; nlinarith

/-- Capacity-times-horizon work bound: in any feasible schedule `sched`, any subset `A` of requests
completing by step `tStar` consumes total memory-time work at most `I.M * tStar`. -/
theorem sum_reqWork_le_M_mul_of_completion_le {I : Instance} {sched : Schedule I}
    (hfeas : sched.IsFeasible) {tStar : ℕ} {A : Finset (Fin I.n)}
    (hcomp : ∀ i ∈ A, sched.completionTime i ≤ tStar) :
    ∑ i ∈ A, reqWork (I.req i) ≤ I.M * tStar := by
  have hreq_eq : ∀ i ∈ A, reqWork (I.req i) =
      ∑ t ∈ Finset.Icc 1 tStar,
        if sched.start i < t ∧ t ≤ sched.start i + (I.req i).o then
          (I.req i).s + (t - sched.start i) else 0 := fun i hi ↦ by
    have hci : sched.start i + (I.req i).o ≤ tStar := by
      simpa [Schedule.completionTime_apply] using hcomp i hi
    rw [reqWork_def, ← Finset.sum_filter]
    refine Finset.sum_bij' (fun j _ ↦ sched.start i + j + 1) (fun t _ ↦ t - sched.start i - 1)
      (fun j hj ↦ by have := Finset.mem_range.mp hj; rw [Finset.mem_filter, Finset.mem_Icc]; omega)
      (fun t ht ↦ by have := Finset.mem_filter.mp ht; rw [Finset.mem_range]; omega)
      (fun _ _ ↦ by omega) (fun t ht ↦ by have := Finset.mem_filter.mp ht; omega)
      (fun _ _ ↦ by omega)
  calc ∑ i ∈ A, reqWork (I.req i)
      = ∑ t ∈ Finset.Icc 1 tStar, ∑ i ∈ A,
          if sched.start i < t ∧ t ≤ sched.start i + (I.req i).o then
            (I.req i).s + (t - sched.start i) else 0 := by
          rw [Finset.sum_congr rfl hreq_eq, Finset.sum_comm]
    _ ≤ ∑ t ∈ Finset.Icc 1 tStar, sched.memAt t := Finset.sum_le_sum fun t _ ↦ by
          rw [Schedule.memAt_def]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ A)
    _ ≤ ∑ _t ∈ Finset.Icc 1 tStar, I.M :=
        Finset.sum_le_sum fun t _ ↦ Schedule.isFeasible_iff.mp hfeas t
    _ = I.M * tStar := by simp [Nat.mul_comm]

/-- Auxiliary greedy peak-sum packer scanning `rem` and accumulating a nonempty batch `cur`. -/
def greedyPackAux (I : Instance) (cur : Finset (Fin I.n)) :
    List (Fin I.n) → List (Finset (Fin I.n))
  | [] => [cur]
  | x :: xs =>
      if I.IsPeakSumFeasible (insert x cur) then greedyPackAux I (insert x cur) xs
      else cur :: greedyPackAux I {x} xs

/-- Evaluation of `greedyPackAux` on the empty list. -/
@[simp]
lemma greedyPackAux_nil (I : Instance) (cur : Finset (Fin I.n)) :
    greedyPackAux I cur [] = [cur] := by rfl

/-- Evaluation of `greedyPackAux` on a cons list. -/
@[simp]
lemma greedyPackAux_cons (I : Instance) (cur : Finset (Fin I.n)) (x : Fin I.n)
    (xs : List (Fin I.n)) :
    greedyPackAux I cur (x :: xs) =
      if I.IsPeakSumFeasible (insert x cur) then greedyPackAux I (insert x cur) xs
      else cur :: greedyPackAux I {x} xs := by rfl

/-- Descending-$o$ greedy peak-sum partition of a finset `A` (returning `[]` when `A = ∅`). -/
def greedyPack (I : Instance) (A : Finset (Fin I.n)) : List (Finset (Fin I.n)) :=
  match (I.sortBatchByOutput A).reverse with | [] => [] | x :: xs => greedyPackAux I {x} xs

/-- Definitional unfolding of `greedyPack`. -/
lemma greedyPack_def (I : Instance) (A : Finset (Fin I.n)) :
    greedyPack I A = match (I.sortBatchByOutput A).reverse with
      | [] => [] | x :: xs => greedyPackAux I {x} xs := by rfl

/-- Structural invariant of `greedyPackAux`: nonemptiness, peak-sum feasibility, pairwise
disjointness, exact coverage, cardinality conservation, key monotonicity across batches, and
consecutive-batch near-saturation. -/
theorem greedyPackAux_core {I : Instance} (hI : I.IsValid) (key : Fin I.n → ℕ) :
    ∀ (rem : List (Fin I.n)) (cur : Finset (Fin I.n)),
      cur.Nonempty → I.IsPeakSumFeasible cur → rem.Nodup → (∀ z ∈ rem, z ∉ cur) →
      (∀ x ∈ cur, ∀ y ∈ rem, key x ≤ key y) → rem.Pairwise (fun a b ↦ key a ≤ key b) →
      let Ws := greedyPackAux I cur rem
      0 < Ws.length ∧ (∀ h0 : 0 < Ws.length, cur ⊆ Ws[0]'h0) ∧
      (∀ W ∈ Ws, W.Nonempty ∧ I.IsPeakSumFeasible W ∧ W ⊆ cur ∪ rem.toFinset) ∧
      Ws.Pairwise Disjoint ∧ (∀ a, a ∈ cur ∪ rem.toFinset ↔ ∃ W ∈ Ws, a ∈ W) ∧
      (Ws.map Finset.card).sum = cur.card + rem.length ∧
      (∀ (h₁ h₂ : Fin Ws.length) (a b : Fin I.n),
        a ∈ Ws[h₁.1]'h₁.2 → b ∈ Ws[h₂.1]'h₂.2 → key a < key b → h₁.1 ≤ h₂.1) ∧
      (∀ j (hj1 : j + 1 < Ws.length), ∃ x ∈ Ws[j + 1]'hj1,
        I.M < (∑ i ∈ Ws[j]'(Nat.lt_of_succ_lt hj1), ((I.req i).s + (I.req i).o)) +
          ((I.req x).s + (I.req x).o) ∧
        (∀ i ∈ Ws[j]'(Nat.lt_of_succ_lt hj1), key i ≤ key x) ∧
        (∀ y ∈ Ws[j + 1]'hj1, key x ≤ key y))
  | [], cur, hne, hpf, _, _, _, _ => by
    refine ⟨by simp [greedyPackAux], fun _ ↦ by simp [greedyPackAux],
      fun W hW ↦ by rw [List.mem_singleton.mp hW]; exact ⟨hne, hpf, by simp⟩,
      by simp [greedyPackAux], fun a ↦ by simp [greedyPackAux], by simp [greedyPackAux],
      fun _ _ _ _ _ _ _ ↦ by have : (greedyPackAux I cur []).length = 1 := rfl; omega,
      fun j hj1 ↦ by simp [greedyPackAux] at hj1⟩
  | x :: xs, cur, hne, hpf, hnd, hdisj, hkey_cr, hkey_pw => by
    rw [List.nodup_cons] at hnd; rw [List.pairwise_cons] at hkey_pw
    have hx_not : x ∉ cur := hdisj x List.mem_cons_self
    by_cases hins : I.IsPeakSumFeasible (insert x cur)
    · have hrec : greedyPackAux I cur (x :: xs) = greedyPackAux I (insert x cur) xs := by
        simp only [greedyPackAux_cons, hins, ↓reduceIte]
      obtain ⟨hlen, hsub0, hall, hpwW, hcovW, hcardW, hordW, hstepW⟩ :=
        greedyPackAux_core hI key xs (insert x cur) (Finset.insert_nonempty x cur) hins hnd.2
          (fun z hz hm ↦ (Finset.mem_insert.mp hm).elim (fun h ↦ hnd.1 (h ▸ hz))
            (hdisj z (List.mem_cons_of_mem _ hz)))
          (fun u hu v hv ↦ (Finset.mem_insert.mp hu).elim (· ▸ hkey_pw.1 v hv)
            (fun hc ↦ hkey_cr u hc v (List.mem_cons_of_mem _ hv))) hkey_pw.2
      dsimp only; rw [hrec]
      refine ⟨hlen, fun h0 ↦ (Finset.subset_insert x cur).trans (hsub0 h0), fun W hW ↦ ?_, hpwW,
        fun a ↦ ?_, by rw [hcardW, Finset.card_insert_of_notMem hx_not, List.length_cons]; omega,
        hordW, hstepW⟩
      · obtain ⟨h1, h2, h3⟩ := hall W hW; refine ⟨h1, h2, fun a ha ↦ ?_⟩
        have := h3 ha; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
          List.mem_cons] at this ⊢; tauto
      · rw [← hcovW a]
        simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]; tauto
    · have hrec : greedyPackAux I cur (x :: xs) = cur :: greedyPackAux I {x} xs := by
        simp only [greedyPackAux_cons, hins, ↓reduceIte]
      have hx_pf : I.IsPeakSumFeasible {x} := by
        rw [Instance.isPeakSumFeasible_iff, Finset.sum_singleton]; exact hI.peak_le x
      obtain ⟨hlen, hsub0, hall, hpwW, hcovW, hcardW, hordW, hstepW⟩ :=
        greedyPackAux_core hI key xs {x} (Finset.singleton_nonempty x) hx_pf hnd.2
          (fun z hz hm ↦ hnd.1 (Finset.mem_singleton.mp hm ▸ hz))
          (fun u hu v hv ↦ by rw [Finset.mem_singleton.mp hu]; exact hkey_pw.1 v hv) hkey_pw.2
      dsimp only; rw [hrec]
      refine ⟨by simp, fun _ ↦ by simp, fun W hW ↦ ?_, ?_, fun a ↦ ?_,
        by simp only [List.map_cons, List.sum_cons, hcardW, Finset.card_singleton,
             List.length_cons]; omega, ?_, ?_⟩
      · rcases List.mem_cons.mp hW with rfl | hW'
        · exact ⟨hne, hpf, fun a ha ↦ Finset.mem_union_left _ ha⟩
        · obtain ⟨h1, h2, h3⟩ := hall W hW'; refine ⟨h1, h2, fun a ha ↦ ?_⟩
          have := h3 ha; simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset,
            List.mem_cons] at this ⊢; tauto
      · rw [List.pairwise_cons]
        refine ⟨fun W hW ↦ Finset.disjoint_left.mpr fun a hac haW ↦ ?_, hpwW⟩
        have ha' := (hall W hW).2.2 haW
        simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at ha'
        exact ha'.elim (fun h ↦ hx_not (h ▸ hac)) fun hxs ↦
          hdisj a (List.mem_cons_of_mem _ hxs) hac
      · constructor
        · intro ha; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at ha
          rcases ha with hac | rfl | hxs
          · exact ⟨cur, List.mem_cons_self, hac⟩
          · obtain ⟨W, hW, haW⟩ :=
              (hcovW a).mp (Finset.mem_union_left _ (Finset.mem_singleton_self a))
            exact ⟨W, List.mem_cons_of_mem _ hW, haW⟩
          · obtain ⟨W, hW, haW⟩ :=
              (hcovW a).mp (Finset.mem_union_right _ (List.mem_toFinset.mpr hxs))
            exact ⟨W, List.mem_cons_of_mem _ hW, haW⟩
        · rintro ⟨W, hW, haW⟩; rcases List.mem_cons.mp hW with rfl | hW'
          · exact Finset.mem_union_left _ haW
          · have := (hcovW a).mpr ⟨W, hW', haW⟩; simp only [Finset.mem_union,
              Finset.mem_singleton, List.mem_toFinset, List.mem_cons] at this ⊢; tauto
      · intro h₁ h₂ a b ha hb hab
        have hh1_lt : h₁.1 < (greedyPackAux I {x} xs).length + 1 := by simpa using h₁.2
        have hh2_lt : h₂.1 < (greedyPackAux I {x} xs).length + 1 := by simpa using h₂.2
        cases hh1 : h₁.1 with | zero => omega | succ k₁ =>
          cases hh2 : h₂.1 with
          | zero =>
            exfalso; simp only [hh1, hh2, List.getElem_cons_succ, List.getElem_cons_zero] at ha hb
            have ha_mem := (hcovW a).mpr ⟨_, List.getElem_mem (by omega), ha⟩
            simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at ha_mem
            have hba : key b ≤ key a :=
              ha_mem.elim (fun h ↦ h ▸ hkey_cr b hb x List.mem_cons_self) fun hxs ↦
                hkey_cr b hb a (List.mem_cons_of_mem _ hxs)
            omega
          | succ k₂ =>
            simp only [hh1, hh2, List.getElem_cons_succ] at ha hb
            have := hordW ⟨k₁, by omega⟩ ⟨k₂, by omega⟩ a b ha hb hab; dsimp at this; omega
      · intro j hj1; cases j with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.zero_add]
          rw [Instance.isPeakSumFeasible_iff, not_le, Finset.sum_insert hx_not] at hins
          refine ⟨x, hsub0 hlen (Finset.mem_singleton_self x), by omega,
            fun i hi ↦ hkey_cr i hi x List.mem_cons_self, fun y hy ↦ ?_⟩
          have hy' := (hall _ (List.getElem_mem hlen)).2.2 hy
          simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at hy'
          exact hy'.elim (fun h ↦ h ▸ le_rfl) fun hxs ↦ hkey_pw.1 y hxs
        | succ j' =>
          simp only [List.getElem_cons_succ]; exact hstepW j' (Nat.lt_of_succ_lt_succ hj1)

/-- Specification of `greedyPack I A` on any nonempty `A`: nonemptiness, peak-sum feasibility,
pairwise disjointness, exact foldr-union coverage of `A`, cardinality sum, and consecutive-batch
near-saturation. -/
theorem greedyPack_spec {I : Instance} (hI : I.IsValid) {A : Finset (Fin I.n)}
    (hA : A.Nonempty) :
    let Ys := greedyPack I A
    0 < Ys.length ∧ (∀ Y ∈ Ys, Y.Nonempty ∧ I.IsPeakSumFeasible Y ∧ Y ⊆ A) ∧
    Ys.Pairwise Disjoint ∧ Ys.foldr (· ∪ ·) ∅ = A ∧ (Ys.map Finset.card).sum = A.card ∧
    (∀ j (hj1 : j + 1 < Ys.length), ∃ x ∈ Ys[j + 1]'hj1,
      I.M < (∑ i ∈ Ys[j]'(Nat.lt_of_succ_lt hj1), ((I.req i).s + (I.req i).o)) +
        ((I.req x).s + (I.req x).o) ∧
      (∀ i ∈ Ys[j]'(Nat.lt_of_succ_lt hj1), (I.req x).o ≤ (I.req i).o) ∧
      I.batchMaxOutput (Ys[j + 1]'hj1) = (I.req x).o) := by
  let key : Fin I.n → ℕ := fun i ↦ I.M - (I.req i).o
  have hkey_iff : ∀ a b : Fin I.n, key a ≤ key b ↔ (I.req b).o ≤ (I.req a).o := fun a b ↦ by
    have := hI.peak_le a; have := hI.peak_le b; dsimp only [key]; omega
  have hrev_pw : (I.sortBatchByOutput A).reverse.Pairwise (fun a b ↦ key a ≤ key b) :=
    (List.pairwise_reverse.mpr (I.sortBatchByOutput_pairwise A)).imp fun h ↦ (hkey_iff _ _).mpr h
  have hrev_nd : (I.sortBatchByOutput A).reverse.Nodup :=
    List.nodup_reverse.mpr (I.sortBatchByOutput_nodup A)
  have hrev_len : (I.sortBatchByOutput A).reverse.length = A.card := by simp
  rw [greedyPack_def]; cases hrev : (I.sortBatchByOutput A).reverse with
  | nil => rw [hrev] at hrev_len; have := hA.card_pos; simp at hrev_len; omega
  | cons x xs =>
    rw [hrev, List.pairwise_cons] at hrev_pw; rw [hrev, List.nodup_cons] at hrev_nd
    rw [hrev, List.length_cons] at hrev_len
    have hx_pf : I.IsPeakSumFeasible {x} := by
      rw [Instance.isPeakSumFeasible_iff, Finset.sum_singleton]; exact hI.peak_le x
    obtain ⟨hlen, _, hall, hpwY, hcovY, hcardY, _, hstepY⟩ :=
      greedyPackAux_core hI key xs {x} (Finset.singleton_nonempty x) hx_pf hrev_nd.2
        (fun z hz hm ↦ hrev_nd.1 (Finset.mem_singleton.mp hm ▸ hz))
        (fun u hu v hv ↦ by rw [Finset.mem_singleton.mp hu]; exact hrev_pw.1 v hv) hrev_pw.2
    have hfoldr : (greedyPackAux I {x} xs).foldr (· ∪ ·) ∅ = A := by
      ext a
      have ha_mem : a ∈ (greedyPackAux I {x} xs).foldr (· ∪ ·) ∅ ↔
          ∃ Y ∈ greedyPackAux I {x} xs, a ∈ Y := by
        simpa [batchSuffixUnion_def] using mem_batchSuffixUnion_iff (greedyPackAux I {x} xs) 0 a
      rw [ha_mem, ← hcovY a]
      simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset]
      constructor
      · intro h
        have hmem : a ∈ (I.sortBatchByOutput A).reverse := by
          rw [hrev]; exact h.elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem _)
        exact (I.mem_sortBatchByOutput A a).mp (List.mem_reverse.mp hmem)
      · intro ha
        have hmem : a ∈ (I.sortBatchByOutput A).reverse :=
          List.mem_reverse.mpr ((I.mem_sortBatchByOutput A a).mpr ha)
        rwa [hrev, List.mem_cons] at hmem
    refine ⟨hlen, fun Y hY ↦ ?_, hpwY, hfoldr, by rw [hcardY, Finset.card_singleton]; omega,
      fun j hj1 ↦ ?_⟩
    · obtain ⟨hne, hpf, hsub⟩ := hall Y hY; refine ⟨hne, hpf, fun a ha ↦ ?_⟩
      have ha' := hsub ha
      simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at ha'
      have hmem : a ∈ (I.sortBatchByOutput A).reverse := by
        rw [hrev]; exact ha'.elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem _)
      exact (I.mem_sortBatchByOutput A a).mp (List.mem_reverse.mp hmem)
    · obtain ⟨r, hr, hMlt, hle1, hle2⟩ := hstepY j hj1
      exact ⟨r, hr, hMlt, fun i hi ↦ (hkey_iff i r).mp (hle1 i hi), le_antisymm
        (I.batchMaxOutput_le fun y hy ↦ (hkey_iff r y).mp (hle2 y hy)) (I.le_batchMaxOutput hr)⟩

/-- Integer deadline packing bound: if every request in a nonempty set `A` finishes by `tStar`
in a feasible schedule, then the maximum decode lengths of `greedyPack I A` sum to at most
`5 * tStar`. -/
theorem greedyPack_sum_maxOutput_le {I : Instance} (hI : I.IsValid)
    {sched : Schedule I} (hfeas : sched.IsFeasible) {tStar : ℕ} {A : Finset (Fin I.n)}
    (hA : A.Nonempty) (hcomp : ∀ i ∈ A, sched.completionTime i ≤ tStar) :
    ((greedyPack I A).map I.batchMaxOutput).sum ≤ 5 * tStar := by
  obtain ⟨hlen, hall, hpw, _, _, hstep⟩ := greedyPack_spec hI hA; set Ys := greedyPack I A
  have hMpos : 0 < I.M := (Instance.isValid_iff.mp hI).1
  let W : Fin Ys.length → ℕ := fun j ↦ ∑ i ∈ Ys[j.1]'j.2, reqWork (I.req i)
  have hstep_work : ∀ j (hj1 : j + 1 < Ys.length), I.M * I.batchMaxOutput (Ys[j + 1]'hj1) ≤
      2 * W ⟨j, Nat.lt_of_succ_lt hj1⟩ + 2 * W ⟨j + 1, hj1⟩ := fun j hj1 ↦ by
    have hj : j < Ys.length := Nat.lt_of_succ_lt hj1
    obtain ⟨x, hx_mem, hM_lt, hx_le, hmax_eq⟩ := hstep j hj1
    have hsum1 : (∑ i ∈ Ys[j]'hj, ((I.req i).s + (I.req i).o)) * (I.req x).o ≤ 2 * W ⟨j, hj⟩ := by
      dsimp only [W]; rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ (Nat.mul_le_mul_left _ (hx_le i hi)).trans
        (by rw [Nat.mul_comm]; exact two_mul_reqWork_ge (I.req i))
    have hsum2 : ((I.req x).s + (I.req x).o) * (I.req x).o ≤ 2 * W ⟨j + 1, hj1⟩ := by
      have h1 : reqWork (I.req x) ≤ W ⟨j + 1, hj1⟩ := Finset.single_le_sum
        (f := fun i ↦ reqWork (I.req i)) (fun _ _ ↦ Nat.zero_le _) hx_mem
      have h2 := two_mul_reqWork_ge (I.req x); rw [Nat.mul_comm] at h2; omega
    have := Nat.mul_le_mul_right (I.req x).o hM_lt.le; rw [hmax_eq]; nlinarith
  have h0_le : I.batchMaxOutput (Ys[0]'hlen) ≤ tStar := I.batchMaxOutput_le fun i hi ↦ by
    have := hcomp i ((hall (Ys[0]'hlen) (List.getElem_mem hlen)).2.2 hi)
    rw [Schedule.completionTime_apply] at this; omega
  have hsum_work_Ys : (Ys.map fun Y ↦ ∑ i ∈ Y, reqWork (I.req i)).sum ≤
      ∑ i ∈ A, reqWork (I.req i) := by
    have hgen : ∀ L : List (Finset (Fin I.n)), L.Pairwise Disjoint →
        (L.map fun Y ↦ ∑ i ∈ Y, reqWork (I.req i)).sum =
          ∑ i ∈ L.foldr (· ∪ ·) ∅, reqWork (I.req i) := fun L ↦ by
      induction L with | nil => intro _; simp | cons Y rest ih =>
        intro hpwL; rw [List.pairwise_cons] at hpwL
        have hdisj : Disjoint Y (rest.foldr (· ∪ ·) ∅) := Finset.disjoint_left.mpr fun a haY hr ↦ by
          obtain ⟨Z, hZ, haZ⟩ := (mem_batchSuffixUnion_iff rest 0 a).mp
            (by simpa [batchSuffixUnion_def] using hr)
          rw [List.drop_zero] at hZ; exact Finset.disjoint_left.mp (hpwL.1 Z hZ) haY haZ
        rw [List.map_cons, List.sum_cons, List.foldr_cons, Finset.sum_union hdisj, ih hpwL.2]
    rw [hgen Ys hpw]; refine Finset.sum_le_sum_of_subset fun a ha ↦ ?_
    obtain ⟨Y, hY, haY⟩ :=
      (mem_batchSuffixUnion_iff Ys 0 a).mp (by simpa [batchSuffixUnion_def] using ha)
    rw [List.drop_zero] at hY; exact (hall Y hY).2.2 haY
  have hmap_sum : ∀ (f : Finset (Fin I.n) → ℕ),
      (Ys.map f).sum = ∑ j : Fin Ys.length, f (Ys[j.1]'j.2) := fun f ↦ by
    rw [show Ys.map f = List.ofFn (fun j : Fin Ys.length ↦ f (Ys[j.1]'j.2)) from
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.sum_ofFn]
  have hM_mul_sum : I.M * (Ys.map I.batchMaxOutput).sum ≤
      I.M * tStar + 4 * ∑ j : Fin Ys.length, W j := by
    rw [hmap_sum, Finset.mul_sum]
    let fB : ℕ → ℕ := fun j ↦ if h : j < Ys.length then I.M * I.batchMaxOutput (Ys[j]'h) else 0
    let fW : ℕ → ℕ := fun j ↦ if h : j < Ys.length then W ⟨j, h⟩ else 0
    have hstep_range : ∀ k : ℕ, k < Ys.length → ∑ j ∈ Finset.range (k + 1), fB j ≤
        I.M * tStar + 2 * (∑ j ∈ Finset.range k, fW j) +
          2 * (∑ j ∈ Finset.range (k + 1), fW j) := fun k ↦ by
      induction k with
      | zero =>
        intro _; rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, fB, hlen, ↓reduceDIte]
        have := Nat.mul_le_mul_left I.M h0_le; omega
      | succ m ih =>
        intro hm1; have hprev := ih (Nat.lt_of_succ_lt hm1)
        rw [Finset.sum_range_succ fB (m + 1), Finset.sum_range_succ fW m,
          Finset.sum_range_succ fW (m + 1)]
        have hlast := hstep_work m hm1; have hm0 : m < Ys.length := Nat.lt_of_succ_lt hm1
        simp only [fB, fW, hm1, hm0, ↓reduceDIte] at hprev ⊢; omega
    have htop := hstep_range (Ys.length - 1) (by omega)
    rw [show Ys.length - 1 + 1 = Ys.length by omega] at htop
    have hB_eq : ∑ j ∈ Finset.range Ys.length, fB j =
        ∑ j : Fin Ys.length, I.M * I.batchMaxOutput (Ys[j.1]'j.2) := by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by simp [fB, j.2]
    have hW_eq : ∑ j ∈ Finset.range Ys.length, fW j = ∑ j : Fin Ys.length, W j := by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by simp [fW, j.2]
    have hW_sub : ∑ j ∈ Finset.range (Ys.length - 1), fW j ≤
        ∑ j ∈ Finset.range Ys.length, fW j :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    omega
  have hW_le : ∑ j : Fin Ys.length, W j ≤ ∑ i ∈ A, reqWork (I.req i) := by
    have heq := hmap_sum (fun Y ↦ ∑ i ∈ Y, reqWork (I.req i))
    dsimp only [W]; rw [← heq]; exact hsum_work_Ys
  have hwork_le := sum_reqWork_le_M_mul_of_completion_le hfeas hcomp
  exact Nat.le_of_mul_le_mul_left
    (by nlinarith : I.M * (Ys.map I.batchMaxOutput).sum ≤ I.M * (5 * tStar)) hMpos

/-! ### Part 2: Deadline-Bounded Batching (`lemma:sf_deadline`) -/

/-- Deadline-bounded static peak-sum batching (`lemma:sf_deadline`, `proof.tex:70-84`,
`proofappend.tex:57-117`): any subset `S` of requests completing by real time `t > 0` in a feasible
schedule admits a partition into nonempty static peak-sum feasible batches whose maximum decode
lengths sum to at most `5 * t`. -/
theorem lemma_sf_deadline {I : Instance} (hI : I.IsValid)
    {sched : Schedule I} (hfeas : sched.IsFeasible)
    (S : Finset (Fin I.n)) {t : ℝ} (ht : 0 < t)
    (hcomp : ∀ i ∈ S, (sched.completionTime i : ℝ) ≤ t) :
    ∃ Bs : List (Finset (Fin I.n)),
      (∀ B ∈ Bs, B.Nonempty ∧ I.IsPeakSumFeasible B) ∧
      Bs.Pairwise Disjoint ∧
      Bs.foldr (· ∪ ·) ∅ = S ∧
      ((Bs.map I.batchMaxOutput).sum : ℝ) ≤ 5 * t := by
  by_cases hS : S.Nonempty
  · obtain ⟨_, hall, hpw, hunion, _, _⟩ := greedyPack_spec hI hS
    have hcomp_nat : ∀ i ∈ S, sched.completionTime i ≤ Nat.floor t :=
      fun i hi ↦ Nat.le_floor (hcomp i hi)
    have hsum_nat := greedyPack_sum_maxOutput_le hI hfeas hS hcomp_nat
    have hsum_real : (((greedyPack I S).map I.batchMaxOutput).sum : ℝ) ≤
        5 * (Nat.floor t : ℝ) := by exact_mod_cast hsum_nat
    have hfloor_le : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht.le
    refine ⟨greedyPack I S, fun B hB ↦ ⟨(hall B hB).1, (hall B hB).2.1⟩, hpw, hunion, ?_⟩
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    refine ⟨[], fun _ hB ↦ absurd hB List.not_mem_nil, List.Pairwise.nil, rfl, ?_⟩
    simp only [List.map_nil, List.sum_nil, Nat.cast_zero]
    linarith

/-! ### Part 3: Residual-Set Lower Bound (`lemma:sf_lower_bound`) and `thm:cr` -/

/-- Completed residual count $q_k(t) = |\{r_i \in R : c_i(\Lambda) \le t\}|$ of requests in `R`
completing by real time `t`. -/
noncomputable def completedCount (I : Instance) (sched : Schedule I)
    (R : Finset (Fin I.n)) (t : ℝ) : ℕ := by
  classical
  exact (R.filter fun i ↦ (sched.completionTime i : ℝ) ≤ t).card

/-- Definitional unfolding of `completedCount`. -/
lemma completedCount_def (I : Instance) (sched : Schedule I)
    (R : Finset (Fin I.n)) (t : ℝ)
    [DecidablePred fun i : Fin I.n ↦ (sched.completionTime i : ℝ) ≤ t] :
    completedCount I sched R t =
      (R.filter fun i ↦ (sched.completionTime i : ℝ) ≤ t).card := by
  rw [completedCount]
  congr 1
  ext i
  simp only [Finset.mem_filter]

/-- Unfinished count $N^*(t) = |\{r_i \in \mathcal{I} : c_i(\Lambda) > t\}|$ of requests not yet
completed at real time `t`. -/
noncomputable def unfinishedCount (I : Instance) (sched : Schedule I) (t : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin I.n ↦ t < (sched.completionTime i : ℝ)).card

/-- Definitional unfolding of `unfinishedCount`. -/
lemma unfinishedCount_def (I : Instance) (sched : Schedule I) (t : ℝ)
    [DecidablePred fun i : Fin I.n ↦ t < (sched.completionTime i : ℝ)] :
    unfinishedCount I sched t =
      (Finset.univ.filter fun i : Fin I.n ↦ t < (sched.completionTime i : ℝ)).card := by
  rw [unfinishedCount]
  congr 1
  ext i
  simp only [Finset.mem_filter]

private lemma card_foldr_union_of_pairwise_disjoint {n : ℕ} {Bs : List (Finset (Fin n))}
    (hpw : Bs.Pairwise Disjoint) :
    (Bs.foldr (fun A B : Finset (Fin n) ↦ A ∪ B) ∅).card = (Bs.map Finset.card).sum := by
  induction Bs with
  | nil => simp
  | cons X rest ih =>
    rw [List.pairwise_cons] at hpw
    have hdisj : Disjoint X (rest.foldr (fun A B : Finset (Fin n) ↦ A ∪ B) ∅) := by
      rw [Finset.disjoint_left]
      intro a haX harest
      have hmem : a ∈ batchSuffixUnion rest 0 := by simpa [batchSuffixUnion_def] using harest
      obtain ⟨Y, hY, haY⟩ := (mem_batchSuffixUnion_iff rest 0 a).mp hmem
      rw [List.drop_zero] at hY
      exact Finset.disjoint_left.mp (hpw.1 Y hY) haX haY
    rw [List.foldr_cons, List.map_cons, List.sum_cons, Finset.card_union_of_disjoint hdisj,
      ih hpw.2]

private lemma list_sum_card_mul_le {I : Instance} (L : List (Finset (Fin I.n))) (c : ℝ)
    (h : ∀ Y ∈ L, (Y.card : ℝ) * c ≤ (I.batchMaxOutput Y : ℝ)) :
    ((L.map Finset.card).sum : ℝ) * c ≤ ((L.map I.batchMaxOutput).sum : ℝ) := by
  induction L with
  | nil => simp
  | cons Y rest ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    have h1 := h Y List.mem_cons_self
    have h2 := ih fun Z hZ ↦ h Z (List.mem_cons_of_mem _ hZ)
    linarith

private lemma completedCount_mul_fMetric_le {I : Instance} (hI : I.IsValid)
    {P : Finset (Fin I.n) → Prop} {Bs : List (Finset (Fin I.n))}
    (hBs : I.IsPhase1Decomp P Bs) (hpeak : ∀ X, I.IsPeakSumFeasible X → P X)
    {sched : Schedule I} (hfeas : sched.IsFeasible)
    (k : Fin Bs.length) {t : ℝ} (ht : 0 ≤ t) :
    (completedCount I sched (batchSuffixUnion Bs k.1) t : ℝ) * I.fMetric (Bs[k.1]'k.2) ≤
      5 * t := by
  classical
  have hBs' := hBs
  rw [Instance.isPhase1Decomp_def] at hBs'
  set R := batchSuffixUnion Bs k.1
  set S := R.filter fun i ↦ (sched.completionTime i : ℝ) ≤ t
  have hq : completedCount I sched R t = S.card := by rw [completedCount_def]
  by_cases ht0 : t = 0
  · subst ht0
    have hS_empty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hle : (sched.completionTime i : ℝ) ≤ 0 := (Finset.mem_filter.mp hi).2
      have hle_nat : sched.completionTime i ≤ 0 := by exact_mod_cast hle
      have hpos : 0 < sched.completionTime i := by
        rw [Schedule.completionTime_apply]; exact Nat.add_pos_right _ (hI.o_pos i)
      omega
    rw [hq, hS_empty, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    by_cases hS : S.Nonempty
    · obtain ⟨Ys, hYprops, hYpw, hYunion, hYsum⟩ :=
        lemma_sf_deadline hI hfeas S ht_pos fun i hi ↦ (Finset.mem_filter.mp hi).2
      have hScard : S.card = (Ys.map Finset.card).sum := by
        rw [← hYunion]; exact card_foldr_union_of_pairwise_disjoint hYpw
      have hopt := hBs'.2.2 k.1 k.2
      have hYbound : ∀ Y ∈ Ys,
          (Y.card : ℝ) * I.fMetric (Bs[k.1]'k.2) ≤ (I.batchMaxOutput Y : ℝ) := by
        intro Y hY
        obtain ⟨hYne, hYpeak⟩ := hYprops Y hY
        have hYR : Y ⊆ R := fun a ha ↦ by
          have ha_foldr : a ∈ Ys.foldr (· ∪ ·) ∅ := by
            have ha_suf : a ∈ batchSuffixUnion Ys 0 :=
              (mem_batchSuffixUnion_iff Ys 0 a).mpr ⟨Y, by simpa using hY, ha⟩
            simpa [batchSuffixUnion_def] using ha_suf
          rw [hYunion] at ha_foldr
          exact (Finset.mem_filter.mp ha_foldr).1
        have hfle := hopt.fMetric_le hYR hYne (hpeak Y hYpeak)
        have hYc : (0 : ℝ) < Y.card := Nat.cast_pos.mpr hYne.card_pos
        have havg_eq : (Y.card : ℝ) * I.fMetric Y = I.avgOutput Y := by
          rw [I.fMetric_eq_avgOutput_div_card, mul_comm, div_mul_cancel₀ _ (ne_of_gt hYc)]
        have havg_le : I.avgOutput Y ≤ (I.batchMaxOutput Y : ℝ) :=
          I.avgOutput_le_batchMaxOutput hYne
        nlinarith
      have hprod := list_sum_card_mul_le Ys (I.fMetric (Bs[k.1]'k.2)) hYbound
      rw [hq, hScard]
      exact hprod.trans hYsum
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      rw [hq, hS, Finset.card_empty, Nat.cast_zero, zero_mul]
      linarith

private lemma card_le_completedCount_add_unfinishedCount (I : Instance) (sched : Schedule I)
    (R : Finset (Fin I.n)) (t : ℝ) :
    R.card ≤ completedCount I sched R t + unfinishedCount I sched t := by
  classical
  rw [completedCount_def, unfinishedCount_def]
  have hsub : R ⊆ (R.filter fun i ↦ (sched.completionTime i : ℝ) ≤ t) ∪
      (Finset.univ.filter fun i : Fin I.n ↦ t < (sched.completionTime i : ℝ)) := fun i hi ↦ by
    by_cases h : (sched.completionTime i : ℝ) ≤ t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp h⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma sum_half_card_le_unfinishedCount {I : Instance} (hI : I.IsValid)
    {P : Finset (Fin I.n) → Prop} {Bs : List (Finset (Fin I.n))}
    (hBs : I.IsPhase1Decomp P Bs) (hpeak : ∀ X, I.IsPeakSumFeasible X → P X)
    {sched : Schedule I} (hfeas : sched.IsFeasible)
    {t : ℝ} (ht : 0 ≤ t) (S : Finset (Fin Bs.length))
    (hS_le : ∀ k ∈ S, t ≤ (I.residualCardIn Bs k.1 : ℝ) * I.fMetric (Bs[k.1]'k.2) / 10) :
    (∑ k ∈ S, ((Bs[k.1]'k.2).card : ℝ) / 2) ≤ (unfinishedCount I sched t : ℝ) := by
  classical
  have hBs' := hBs
  rw [Instance.isPhase1Decomp_def] at hBs'
  by_cases hS : S.Nonempty
  · obtain ⟨k₀, hk₀S, hk₀min⟩ := Finset.exists_min_image S (fun k : Fin Bs.length ↦ k.1) hS
    set R₀ := batchSuffixUnion Bs k₀.1
    have hsum_nat : ∑ k ∈ S, (Bs[k.1]'k.2).card ≤ I.residualCardIn Bs k₀.1 := by
      rw [I.residualCardIn_eq_sum hBs'.1 k₀.1, ← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ k, hk₀min k hk⟩
    have hsum_half : (∑ k ∈ S, ((Bs[k.1]'k.2).card : ℝ) / 2) ≤
        (R₀.card : ℝ) / 2 := by
      rw [← I.residualCardIn_def]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv]
      have hcast : ((∑ k ∈ S, (Bs[k.1]'k.2).card : ℕ) : ℝ) ≤ (I.residualCardIn Bs k₀.1 : ℝ) := by
        exact_mod_cast hsum_nat
      push_cast at hcast
      linarith
    have hk₀w : t ≤ (R₀.card : ℝ) * I.fMetric (Bs[k₀.1]'k₀.2) / 10 := by
      simpa [Instance.residualCardIn_def] using hS_le k₀ hk₀S
    have hq_mul := completedCount_mul_fMetric_le hI hBs hpeak hfeas k₀ ht
    have hf_pos : 0 < I.fMetric (Bs[k₀.1]'k₀.2) :=
      I.fMetric_pos hI (hBs.nonempty (List.getElem_mem k₀.2))
    have hmul_le : (completedCount I sched R₀ t : ℝ) * I.fMetric (Bs[k₀.1]'k₀.2) ≤
        ((R₀.card : ℝ) / 2) * I.fMetric (Bs[k₀.1]'k₀.2) := by
      calc (completedCount I sched R₀ t : ℝ) * I.fMetric (Bs[k₀.1]'k₀.2)
          ≤ 5 * t := hq_mul
        _ ≤ 5 * ((R₀.card : ℝ) * I.fMetric (Bs[k₀.1]'k₀.2) / 10) := by linarith
        _ = ((R₀.card : ℝ) / 2) * I.fMetric (Bs[k₀.1]'k₀.2) := by ring
    have hq_half : (completedCount I sched R₀ t : ℝ) ≤ (R₀.card : ℝ) / 2 :=
      le_of_mul_le_mul_right hmul_le hf_pos
    have hpart_real : (R₀.card : ℝ) ≤
        (completedCount I sched R₀ t : ℝ) + (unfinishedCount I sched t : ℝ) := by
      exact_mod_cast card_le_completedCount_add_unfinishedCount I sched R₀ t
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    exact Nat.cast_nonneg _

private noncomputable def breakpointMid (pts : List ℝ) (m : Fin (pts.length - 1)) : ℝ :=
  (pts[m.1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.2)) +
    pts[m.1 + 1]'(Nat.add_lt_of_lt_sub m.2)) / 2

private noncomputable def breakpointWidth (pts : List ℝ) (m : Fin (pts.length - 1)) : ℝ :=
  pts[m.1 + 1]'(Nat.add_lt_of_lt_sub m.2) -
    pts[m.1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.2))

private lemma sorted_real_pairwise_lt (B : Finset ℝ) [DecidableRel (· ≤ · : ℝ → ℝ → Prop)] :
    (B.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hpw := Finset.pairwise_sort B (· ≤ ·)
  have hnd := Finset.sort_nodup B (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hpw ⊢
  intro a b ha hb hab
  have hle := hpw a b ha hb hab
  have hne : (B.sort (· ≤ ·))[a]'ha ≠ (B.sort (· ≤ ·))[b]'hb := fun h ↦ by
    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h
    have : a = b := congrArg Fin.val this
    omega
  exact lt_of_le_of_ne hle hne

private lemma sorted_real_head_eq_zero {B : Finset ℝ} [DecidableRel (· ≤ · : ℝ → ℝ → Prop)]
    (h0 : (0 : ℝ) ∈ B) (hnn : ∀ x ∈ B, (0 : ℝ) ≤ x) :
    ∃ hpos : 0 < (B.sort (· ≤ ·)).length, (B.sort (· ≤ ·))[0]'hpos = 0 := by
  have h0_mem : (0 : ℝ) ∈ B.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr h0
  have hpos : 0 < (B.sort (· ≤ ·)).length := List.length_pos_of_mem h0_mem
  refine ⟨hpos, ?_⟩
  obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem h0_mem
  have hge0 : (0 : ℝ) ≤ (B.sort (· ≤ ·))[0]'hpos :=
    hnn _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hpos))
  have hle0 : (B.sort (· ≤ ·))[0]'hpos ≤ (0 : ℝ) := by
    rcases Nat.eq_zero_or_pos idx with rfl | hidx_pos
    · exact hidx_eq.le
    · have hlt := List.pairwise_iff_getElem.mp (sorted_real_pairwise_lt B) 0 idx hpos hidx hidx_pos
      exact hlt.le.trans hidx_eq.le
  exact le_antisymm hle0 hge0

private lemma sum_midpoint_diff_eq_at {pts : List ℝ}
    [DecidableRel (· < · : ℝ → ℝ → Prop)] [DecidableRel (· ≤ · : ℝ → ℝ → Prop)]
    (hpw : pts.Pairwise (· < ·)) (hpos : 0 < pts.length) (hpts0 : pts[0]'hpos = 0)
    {idx : ℕ} (hidx : idx < pts.length) :
    (∑ m : Fin (pts.length - 1),
      if breakpointMid pts m < pts[idx]'hidx then breakpointWidth pts m else 0) =
      pts[idx]'hidx ∧
    (∑ m : Fin (pts.length - 1),
      if breakpointMid pts m ≤ pts[idx]'hidx then breakpointWidth pts m else 0) =
      pts[idx]'hidx := by
  have hlt_pw := List.pairwise_iff_getElem.mp hpw
  have ht_lt_iff : ∀ m : Fin (pts.length - 1),
      breakpointMid pts m < pts[idx]'hidx ↔ m.1 < idx := fun m ↦ by
    have hm0 : m.1 < pts.length := Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.2)
    have hm1 : m.1 + 1 < pts.length := Nat.add_lt_of_lt_sub m.2
    have hgap : pts[m.1]'hm0 < pts[m.1 + 1]'hm1 := hlt_pw m.1 (m.1 + 1) hm0 hm1 (by omega)
    dsimp only [breakpointMid]
    constructor
    · intro hlt
      by_contra hnot; push Not at hnot
      have hle : pts[idx]'hidx ≤ pts[m.1]'hm0 := by
        rcases eq_or_lt_of_le hnot with heq | hlt'
        · subst heq; exact le_rfl
        · exact (hlt_pw idx m.1 hidx hm0 hlt').le
      linarith
    · intro hlt
      have hle : pts[m.1 + 1]'hm1 ≤ pts[idx]'hidx := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
        · subst heq; exact le_rfl
        · exact (hlt_pw (m.1 + 1) idx hm1 hidx hlt').le
      linarith
  have ht_le_iff : ∀ m : Fin (pts.length - 1),
      breakpointMid pts m ≤ pts[idx]'hidx ↔ m.1 < idx := fun m ↦ by
    have hm0 : m.1 < pts.length := Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.2)
    have hm1 : m.1 + 1 < pts.length := Nat.add_lt_of_lt_sub m.2
    have hgap : pts[m.1]'hm0 < pts[m.1 + 1]'hm1 := hlt_pw m.1 (m.1 + 1) hm0 hm1 (by omega)
    constructor
    · intro hle
      by_contra hnot; push Not at hnot
      have hle' : pts[idx]'hidx ≤ pts[m.1]'hm0 := by
        rcases eq_or_lt_of_le hnot with heq | hlt'
        · subst heq; exact le_rfl
        · exact (hlt_pw idx m.1 hidx hm0 hlt').le
      dsimp only [breakpointMid] at hle
      linarith
    · intro hlt
      exact ((ht_lt_iff m).mpr hlt).le
  have htelesc : ∀ j (hj : j < pts.length),
      (∑ m : Fin (pts.length - 1), if m.1 < j then breakpointWidth pts m else 0) =
        pts[j]'hj - pts[0]'hpos := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ k ih =>
      intro hk1
      have hk : k < pts.length := Nat.lt_of_succ_lt hk1
      have hk_pred : k < pts.length - 1 := by omega
      let k₀ : Fin (pts.length - 1) := ⟨k, hk_pred⟩
      have hsplit : ∀ m : Fin (pts.length - 1),
          (if m.1 < k + 1 then breakpointWidth pts m else 0) =
            (if m.1 < k then breakpointWidth pts m else 0) +
            (if m = k₀ then breakpointWidth pts m else 0) := fun m ↦ by
        by_cases hm : m.1 < k
        · have hm1 : m.1 < k + 1 := by omega
          have hne : m ≠ k₀ := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp [k₀] at hv; omega
          simp only [hm, hm1, hne, ↓reduceIte, add_zero]
        · by_cases heq : m.1 = k
          · have hm1 : m.1 < k + 1 := by omega
            have hme : m = k₀ := Fin.ext heq
            simp only [hm, hm1, ↓reduceIte]
            simp only [hme, ↓reduceIte, zero_add]
          · have hm1 : ¬ m.1 < k + 1 := by omega
            have hne : m ≠ k₀ := fun h ↦ heq (congrArg Fin.val h)
            simp only [hm, hm1, hne, ↓reduceIte, add_zero]
      rw [Finset.sum_congr rfl fun m _ ↦ hsplit m, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [ih hk]
      dsimp only [k₀, breakpointWidth]
      ring
  have hfin := htelesc idx hidx
  rw [hpts0, sub_zero] at hfin
  refine ⟨?_, ?_⟩
  · suffices
        (∑ m : Fin (pts.length - 1),
          if breakpointMid pts m < pts[idx]'hidx then breakpointWidth pts m else 0) =
        ∑ m : Fin (pts.length - 1), if m.1 < idx then breakpointWidth pts m else 0 from
      this.trans hfin
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m.1 < idx
    · simp only [hm, (ht_lt_iff m).mpr hm, ↓reduceIte]
    · simp only [hm, mt (ht_lt_iff m).mp hm, ↓reduceIte]
  · suffices
        (∑ m : Fin (pts.length - 1),
          if breakpointMid pts m ≤ pts[idx]'hidx then breakpointWidth pts m else 0) =
        ∑ m : Fin (pts.length - 1), if m.1 < idx then breakpointWidth pts m else 0 from
      this.trans hfin
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m.1 < idx
    · simp only [hm, (ht_le_iff m).mpr hm, ↓reduceIte]
    · simp only [hm, mt (ht_le_iff m).mp hm, ↓reduceIte]

/-- Residual-set lower bound (`lemma:sf_lower_bound`, `proof.tex:90-106`, `proofappend.tex:119-173`)
for an arbitrary Phase 1 decomposition `Bs` whose candidate family contains all static peak-sum
feasible batches and any feasible schedule `sched`:
$q_k(t) f_k \le 5 t$ for all $k$ and $t \ge 0$,
  and $H / 20 \le \mathrm{TEL}(\Lambda; \mathcal{I})$. -/
theorem lemma_sf_lower_bound_of_decomp {I : Instance} (hI : I.IsValid)
    {P : Finset (Fin I.n) → Prop} {Bs : List (Finset (Fin I.n))}
    (hBs : I.IsPhase1Decomp P Bs)
    (hpeak : ∀ X, I.IsPeakSumFeasible X → P X)
    {sched : Schedule I} (hfeas : sched.IsFeasible) :
    (∀ (k : Fin Bs.length) (t : ℝ), 0 ≤ t →
      (completedCount I sched (batchSuffixUnion Bs k.1) t : ℝ) *
        I.fMetric (Bs[k.1]'k.2) ≤ 5 * t) ∧
    I.chargingH Bs / 20 ≤ (sched.tel : ℝ) := by
  classical
  refine ⟨fun k t ht ↦ completedCount_mul_fMetric_le hI hBs hpeak hfeas k ht, ?_⟩
  set w : Fin Bs.length → ℝ := fun k ↦
    (I.residualCardIn Bs k.1 : ℝ) * I.fMetric (Bs[k.1]'k.2) / 10
  set B : Finset ℝ := insert (0 : ℝ)
    ((Finset.univ.image fun i : Fin I.n ↦ (sched.completionTime i : ℝ)) ∪
      (Finset.univ.image w))
  have h0 : (0 : ℝ) ∈ B := Finset.mem_insert_self 0 _
  have hnn : ∀ x ∈ B, (0 : ℝ) ≤ x := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact le_rfl
    · rcases Finset.mem_union.mp hx' with hi | hk
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
        exact Nat.cast_nonneg _
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hk
        have hf : 0 ≤ I.fMetric (Bs[k.1]'k.2) :=
          (I.fMetric_pos hI (hBs.nonempty (List.getElem_mem k.2))).le
        have _hN : (0 : ℝ) ≤ I.residualCardIn Bs k.1 := Nat.cast_nonneg _
        positivity
  set pts := B.sort (· ≤ ·)
  have hpw_lt : pts.Pairwise (· < ·) := sorted_real_pairwise_lt B
  obtain ⟨hpos, hpts0⟩ := sorted_real_head_eq_zero h0 hnn
  have hm_nonneg : ∀ m : Fin (pts.length - 1),
      0 ≤ breakpointMid pts m ∧ 0 ≤ breakpointWidth pts m := fun m ↦ by
    have hm0 : m.1 < pts.length := Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub m.2)
    have hm1 : m.1 + 1 < pts.length := Nat.add_lt_of_lt_sub m.2
    have h0_le : (0 : ℝ) ≤ pts[m.1]'hm0 :=
      hnn _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hm0))
    have hlt : pts[m.1]'hm0 < pts[m.1 + 1]'hm1 :=
      List.pairwise_iff_getElem.mp hpw_lt m.1 (m.1 + 1) hm0 hm1 (by omega)
    dsimp only [breakpointMid, breakpointWidth]
    exact ⟨by linarith, by linarith⟩
  have hpointwise : ∑ m : Fin (pts.length - 1),
      (∑ k : Fin Bs.length,
        if breakpointMid pts m ≤ w k then ((Bs[k.1]'k.2).card : ℝ) / 2 else 0) *
        breakpointWidth pts m ≤
      ∑ m : Fin (pts.length - 1),
        (unfinishedCount I sched (breakpointMid pts m) : ℝ) * breakpointWidth pts m := by
    refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right ?_ (hm_nonneg m).2
    rw [← Finset.sum_filter]
    exact sum_half_card_le_unfinishedCount hI hBs hpeak hfeas (hm_nonneg m).1
      (Finset.univ.filter fun k ↦ breakpointMid pts m ≤ w k)
      fun k hk ↦ (Finset.mem_filter.mp hk).2
  have hlhs : (∑ m : Fin (pts.length - 1),
      (∑ k : Fin Bs.length,
        if breakpointMid pts m ≤ w k then ((Bs[k.1]'k.2).card : ℝ) / 2 else 0) *
        breakpointWidth pts m) = I.chargingH Bs / 20 := by
    have h1 : ∀ m : Fin (pts.length - 1),
        (∑ k : Fin Bs.length,
          if breakpointMid pts m ≤ w k then ((Bs[k.1]'k.2).card : ℝ) / 2 else 0) *
          breakpointWidth pts m =
        ∑ k : Fin Bs.length,
          ((Bs[k.1]'k.2).card : ℝ) / 2 *
            (if breakpointMid pts m ≤ w k then breakpointWidth pts m else 0) := fun m ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_comm, Instance.chargingH_def]
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← div_eq_mul_inv, ← Finset.mul_sum]
    have hwk_mem : w k ∈ B := Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩))
    obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hwk_mem)
    have htel := (sum_midpoint_diff_eq_at hpw_lt hpos hpts0 hidx).2
    rw [hidx_eq] at htel
    rw [htel]
    dsimp only [w]
    ring
  have hrhs : (∑ m : Fin (pts.length - 1),
      (unfinishedCount I sched (breakpointMid pts m) : ℝ) * breakpointWidth pts m) =
      (sched.tel : ℝ) := by
    have hunf_sum : ∀ m : Fin (pts.length - 1),
        (unfinishedCount I sched (breakpointMid pts m) : ℝ) * breakpointWidth pts m =
        ∑ i : Fin I.n,
          if breakpointMid pts m < (sched.completionTime i : ℝ) then
            breakpointWidth pts m
          else 0 := fun m ↦ by
      have hcard : unfinishedCount I sched (breakpointMid pts m) =
          ∑ i : Fin I.n,
            if breakpointMid pts m < (sched.completionTime i : ℝ) then 1 else 0 := by
        rw [unfinishedCount_def, Finset.card_filter]
      rw [hcard, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hunf_sum]
    rw [Finset.sum_comm, Schedule.tel_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hci_mem : (sched.completionTime i : ℝ) ∈ B := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hci_mem)
    have htel := (sum_midpoint_diff_eq_at hpw_lt hpos hpts0 hidx).1
    rw [hidx_eq] at htel
    exact htel
  linarith

/-- Residual-set lower bound (`lemma:sf_lower_bound`, `proof.tex:90-106`, `proofappend.tex:119-173`)
for dynamic `Sorted-F` and any optimal schedule `opt`. -/
theorem lemma_sf_lower_bound {I : Instance} (hI : I.IsValid)
    {opt : Schedule I} (hopt_feas : opt.IsFeasible) (hopt_tel : opt.tel = I.optTel) :
    (∀ (k : Fin I.sortedFPhase1.length) (t : ℝ), 0 ≤ t →
      (completedCount I opt (batchSuffixUnion I.sortedFPhase1 k.1) t : ℝ) *
        I.fMetric (I.sortedFPhase1[k.1]'k.2) ≤ 5 * t) ∧
    I.chargingH I.sortedFPhase1 / 20 ≤ (I.optTel : ℝ) := by
  have h := lemma_sf_lower_bound_of_decomp hI (I.sortedFPhase1_isPhase1Decomp hI)
    (fun _ hpk ↦ hpk.isBatchFeasible) hopt_feas
  rw [hopt_tel] at h
  exact h

/-- Residual-set lower bound (`lemma:sf_lower_bound`, `proof.tex:90-106`, `proofappend.tex:119-173`)
for static peak-sum `Sorted-F` and any optimal schedule `opt`. -/
theorem lemma_sf_lower_bound_static {I : Instance} (hI : I.IsValid)
    {opt : Schedule I} (hopt_feas : opt.IsFeasible) (hopt_tel : opt.tel = I.optTel) :
    (∀ (k : Fin I.sortedFStaticPhase1.length) (t : ℝ), 0 ≤ t →
      (completedCount I opt (batchSuffixUnion I.sortedFStaticPhase1 k.1) t : ℝ) *
        I.fMetric (I.sortedFStaticPhase1[k.1]'k.2) ≤ 5 * t) ∧
    I.chargingH I.sortedFStaticPhase1 / 20 ≤ (I.optTel : ℝ) := by
  have h := lemma_sf_lower_bound_of_decomp hI (I.sortedFStaticPhase1_isPhase1Decomp hI)
    (fun _ hpk ↦ hpk) hopt_feas
  rw [hopt_tel] at h
  exact h

/-- Generic $40$-approximation TEL bound (`thm:cr`) for any subset-closed feasible Phase 1
decomposition containing all static peak-sum feasible batches. -/
theorem thm_cr_tel_of_decomp {I : Instance} (hI : I.IsValid)
    {P : Finset (Fin I.n) → Prop} {Bs : List (Finset (Fin I.n))}
    (hBs : I.IsPhase1Decomp P Bs)
    (hfeas : ∀ X, P X → I.IsBatchFeasible X)
    (hsub : ∀ {A B : Finset (Fin I.n)}, P B → A.Nonempty → A ⊆ B → P A)
    (hpeak : ∀ X, I.IsPeakSumFeasible X → P X) :
    ((I.phase2BatchSchedule Bs).tel : ℝ) ≤ 40 * (I.optTel : ℝ) := by
  obtain ⟨_, hser1, hser2⟩ := lemma_sf_serial_of_decomp hI hBs hfeas hsub
  obtain ⟨opt, hopt_feas, hopt_tel⟩ := I.exists_optSchedule hI
  obtain ⟨_, hlb⟩ := lemma_sf_lower_bound_of_decomp hI hBs hpeak hopt_feas
  rw [hopt_tel] at hlb
  linarith

/-- Theorem `thm:cr` (`proof.tex:12-26`, dynamic Phase 1): for every valid instance,
$\mathrm{TEL}(\textup{Sorted-F}; \mathcal{I}) \le 40\,\mathrm{TEL}(\textup{OPT}; \mathcal{I})$. -/
theorem thm_cr_tel {I : Instance} (hI : I.IsValid) :
    (I.sortedFSchedule.tel : ℝ) ≤ 40 * (I.optTel : ℝ) := by
  rw [I.sortedFSchedule_eq_phase2BatchSchedule]
  exact thm_cr_tel_of_decomp hI (I.sortedFPhase1_isPhase1Decomp hI)
    (fun _ h ↦ h) (fun hB _ hAB ↦ hB.subset hAB) (fun _ h ↦ h.isBatchFeasible)

/-- Integer form of `thm_cr_tel` (`proof.tex:12-26`): for every valid instance,
`I.sortedFSchedule.tel ≤ 40 * I.optTel`. -/
theorem thm_cr_tel_nat {I : Instance} (hI : I.IsValid) :
    I.sortedFSchedule.tel ≤ 40 * I.optTel := by
  exact_mod_cast thm_cr_tel hI

/-- Theorem `thm:cr` (`proof.tex:12-26`, static peak-memory Phase 1): for every valid instance,
$\mathrm{TEL}(\textup{Sorted-F}_{\mathrm{static}}; \mathcal{I}) \le
40\,\mathrm{TEL}(\textup{OPT}; \mathcal{I})$. -/
theorem thm_cr_static_tel {I : Instance} (hI : I.IsValid) :
    (I.sortedFStaticSchedule.tel : ℝ) ≤ 40 * (I.optTel : ℝ) := by
  rw [I.sortedFStaticSchedule_eq_phase2BatchSchedule]
  exact thm_cr_tel_of_decomp hI (I.sortedFStaticPhase1_isPhase1Decomp hI)
    (fun _ h ↦ h.isBatchFeasible) (fun hB _ hAB ↦ hB.subset hAB) (fun _ h ↦ h)

/-- Integer form of `thm_cr_static_tel` (`proof.tex:12-26`): for every valid instance,
`I.sortedFStaticSchedule.tel ≤ 40 * I.optTel`. -/
theorem thm_cr_static_tel_nat {I : Instance} (hI : I.IsValid) :
    I.sortedFStaticSchedule.tel ≤ 40 * I.optTel := by
  exact_mod_cast thm_cr_static_tel hI

/-- Theorem `thm:cr` (`proof.tex:12-26`, dynamic Phase 1): the worst-case approximation ratio of
`Sorted-F` is at most $40$. -/
theorem thm_cr : approxRatio (fun I ↦ I.sortedFSchedule) ≤ 40 :=
  approxRatio_le_of_forall fun _ hI _ ↦ thm_cr_tel hI

/-- Theorem `thm:cr` (`proof.tex:12-26`, static peak-memory Phase 1): the worst-case approximation
ratio of static peak-sum `Sorted-F` is at most $40$. -/
theorem thm_cr_static : approxRatio (fun I ↦ I.sortedFStaticSchedule) ≤ 40 :=
  approxRatio_le_of_forall fun _ hI _ ↦ thm_cr_static_tel hI

/-- Combined Theorem `thm:cr` (`proof.tex:12-26`): both dynamic synchronous-feasibility and
static peak-memory `Sorted-F` achieve worst-case approximation ratio at most $40$. -/
theorem thm_cr_both :
    approxRatio (fun I ↦ I.sortedFSchedule) ≤ 40 ∧
    approxRatio (fun I ↦ I.sortedFStaticSchedule) ≤ 40 :=
  ⟨thm_cr, thm_cr_static⟩

end Papers.arxiv_2508_06133
