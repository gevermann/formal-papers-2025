module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Sievers, George Skretas, Georg
   Tennigkeit, "Temporal Graph Reconfiguration for Always-Connected Graphs", arXiv:2510.15593,
   https://arxiv.org/abs/2510.15593. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15593.HardnessGadget
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 4 Reverse Direction (`LCSR ⇒ VC` for `T = 2`)

Reverse direction (`main.tex:447-468`) of the combinatorial Section 4 gadget reduction of Sievers,
Skretas, and Tennigkeit, *Temporal Graph Reconfiguration for Always-Connected Graphs*
(`arXiv:2510.15593`).

Using Lemmas `lm:cut_edges` (`relabel_turns_bridge_to_nonBridge_iff`) and
`lm:reachability_partition_unchanged` (`isCrossingEdge_iff_of_validReconfSeq_isBridge`), we show
that any valid reconfiguration sequence from `G.gadgetGraph₁` to `G.gadgetGraph₂` of length at most
`2 k + 4 m` must flip:
- all `2 m` edge-gadget edges (`≥ 1` step each),
- at least one pairwise-disjoint prerequisite transition edge per original edge (`≥ 2` steps each),
- at least one activation edge per covered vertex (`≥ 2` steps each),

forcing the set of activated vertices to form a vertex cover of `G` of size at most `k`.

## Main results

* `NormalizedGraph.exists_vertexCover_of_validReconfSeq`: reverse direction (`LCSR ⇒ VC`),
  extracting a vertex cover of size at most `k` from any valid reconfiguration sequence of length
  at most `2 k + 4 m`.
* `NormalizedGraph.exists_vertexCover_iff_exists_reconfSeq_le`: exact equivalence between vertex
  covers of size at most `k` and valid reconfiguration sequences of length at most `2 k + 4 m`.
-/

public section

namespace Papers.arxiv_2510_15593

open TemporalGraph

/-! ### Step Counting, Parity, and First Bridge-Breaking Lemma for `T = 2` -/

private theorem relabelStep_edge_unique {V : Type*} {T : ℕ} {A B : TemporalGraph V T}
    {e₁ e₂ : Sym2 V} {t₁ t₂ s₁ s₂ : Fin T}
    (h1 : RelabelStep A B e₁ t₁ t₂) (h2 : RelabelStep A B e₂ s₁ s₂) :
    e₁ = e₂ := by
  have hmem : (e₁, t₂) ∈ B.edges := by rw [h1.edges_eq]; exact Set.mem_insert _ _
  rw [h2.edges_eq, Set.mem_insert_iff] at hmem
  rcases hmem with heq | ⟨hA, _⟩
  · exact (Prod.mk.inj heq).1
  · exact (h1.notMem_dst hA).elim

private theorem validReconfSeq_tail_cons {V : Type*} {T : ℕ} {G₁ G₂ A B : TemporalGraph V T}
    {rest : List (TemporalGraph V T)} (hseq : ValidReconfSeq G₁ G₂ (A :: B :: rest)) :
    A = G₁ ∧ ValidStep A B ∧ ValidReconfSeq B G₂ (B :: rest) := by
  have hA : A = G₁ := by
    have hh := hseq.head?_eq
    simp only [List.head?_cons, Option.some.injEq] at hh
    exact hh
  have hstep : ValidStep A B := by
    simpa only [Nat.zero_add, List.getElem_cons_zero, List.getElem_cons_succ] using
      hseq.step 0 (by simp)
  have htail : ValidReconfSeq B G₂ (B :: rest) := by
    have hrev := hseq.reverse
    have hlen_rev : (B :: rest).length - 1 < (A :: B :: rest).reverse.length := by simp
    have htake := hrev.take hlen_rev
    have htake_eq :
        (A :: B :: rest).reverse.take ((B :: rest).length - 1 + 1) = (B :: rest).reverse := by
      rw [List.reverse_cons, List.take_append_of_le_length (by simp)]
      simp
    have hidx_eq : (A :: B :: rest).reverse[(B :: rest).length - 1]'hlen_rev = B := by
      have hsub : (A :: B :: rest).length - 1 - ((B :: rest).length - 1) = 1 := by simp
      rw [List.getElem_reverse]
      simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [htake_eq, hidx_eq] at htake
    simpa only [List.reverse_reverse] using htake.reverse
  exact ⟨hA, hstep, htail⟩

private noncomputable def stepCount {V : Type*} (seq : List (TemporalGraph V 2))
    (e : Sym2 V) : ℕ :=
  match seq with
  | [] => 0
  | [_] => 0
  | A :: B :: rest =>
    (@ite _ (∃ t₁ t₂ : Fin 2, RelabelStep A B e t₁ t₂) (Classical.propDecidable _) 1 0) +
      stepCount (B :: rest) e

private theorem sum_stepCount_eq_seqLength {V : Type*} [Fintype V]
    {G₁ G₂ : TemporalGraph V 2} {seq : List (TemporalGraph V 2)}
    (hseq : ValidReconfSeq G₁ G₂ seq) :
    ∑ e : Sym2 V, stepCount seq e = seqLength seq := by
  classical
  induction seq generalizing G₁ with
  | nil => exact (Nat.not_lt_zero _ hseq.length_pos).elim
  | cons A tail ih =>
    cases tail with
    | nil => simp [stepCount, seqLength_singleton]
    | cons B rest =>
      obtain ⟨rfl, hstep, htail⟩ := validReconfSeq_tail_cons hseq
      obtain ⟨e₀, t₁, t₂, hr⟩ := hstep.exists_relabelStep
      have hterm : ∀ e : Sym2 V,
          stepCount (A :: B :: rest) e =
            (if e = e₀ then 1 else 0) + stepCount (B :: rest) e := by
        intro e
        simp only [stepCount]
        congr 1
        by_cases he : e = e₀
        · subst he
          have hex : ∃ s₁ s₂ : Fin 2, RelabelStep A B e s₁ s₂ := ⟨t₁, t₂, hr⟩
          simp only [hex, ↓reduceIte]
        · have hneg : ¬∃ s₁ s₂ : Fin 2, RelabelStep A B e s₁ s₂ := by
            rintro ⟨s₁, s₂, hr'⟩
            exact he (relabelStep_edge_unique hr' hr)
          simp only [he, hneg, ↓reduceIte]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ e₀, ih htail]
      simp only [Finset.mem_univ, ↓reduceIte, seqLength_eq, List.length_cons]
      omega

private theorem mem_zero_iff_iff_stepCount_even {V : Type*}
    {G₁ G₂ : TemporalGraph V 2} {seq : List (TemporalGraph V 2)}
    (hseq : ValidReconfSeq G₁ G₂ seq) (e : Sym2 V) :
    (((e, (0 : Fin 2)) ∈ G₁.edges) ↔ ((e, (0 : Fin 2)) ∈ G₂.edges)) ↔
      stepCount seq e % 2 = 0 := by
  classical
  induction seq generalizing G₁ with
  | nil => exact (Nat.not_lt_zero _ hseq.length_pos).elim
  | cons A tail ih =>
    cases tail with
    | nil =>
      have heq : G₁ = G₂ := hseq.eq_of_seqLength_zero (seqLength_singleton A)
      subst heq
      simp [stepCount]
    | cons B rest =>
      obtain ⟨rfl, hstep, htail⟩ := validReconfSeq_tail_cons hseq
      obtain ⟨e₀, t₁, t₂, hr⟩ := hstep.exists_relabelStep
      have hih := ih htail
      by_cases he : e = e₀
      · subst he
        have hex : ∃ s₁ s₂ : Fin 2, RelabelStep A B e s₁ s₂ := ⟨t₁, t₂, hr⟩
        have hind : stepCount (A :: B :: rest) e = 1 + stepCount (B :: rest) e := by
          simp only [stepCount, hex, ↓reduceIte]
        have hflip : ((e, (0 : Fin 2)) ∈ B.edges) ↔ ¬((e, (0 : Fin 2)) ∈ A.edges) := by
          have hne := hr.ne_time
          rw [hr.edges_eq]
          fin_cases t₁ <;> fin_cases t₂
          · exact (hne rfl).elim
          · simp only [Fin.zero_eta, Fin.mk_one, Set.mem_insert_iff, Set.mem_sdiff,
              Set.mem_singleton_iff, Prod.mk.injEq, Fin.zero_ne_one, and_false, false_or,
              not_true_eq_false, and_false, false_iff, not_not]
            exact hr.mem_src
          · simp only [Fin.mk_one, Fin.zero_eta, Set.mem_insert_iff, true_or, true_iff]
            exact hr.notMem_dst
          · exact (hne rfl).elim
        rw [hind]
        constructor
        · intro hiff
          have hnot : ¬(((e, (0 : Fin 2)) ∈ B.edges) ↔ ((e, (0 : Fin 2)) ∈ G₂.edges)) := by
            intro hB; exact (hflip.mp (hB.mpr (hiff.mp (by tauto)))) (by tauto)
          have hodd : stepCount (B :: rest) e % 2 ≠ 0 := mt hih.mpr hnot
          omega
        · intro hmod
          have hodd : stepCount (B :: rest) e % 2 ≠ 0 := by omega
          have hnot : ¬(((e, (0 : Fin 2)) ∈ B.edges) ↔ ((e, (0 : Fin 2)) ∈ G₂.edges)) :=
            mt hih.mp hodd
          tauto
      · have hind : stepCount (A :: B :: rest) e = stepCount (B :: rest) e := by
          simp only [stepCount]
          have hneg : ¬∃ s₁ s₂ : Fin 2, RelabelStep A B e s₁ s₂ := by
            rintro ⟨s₁, s₂, hr'⟩
            exact he (relabelStep_edge_unique hr' hr)
          simp only [hneg, ↓reduceIte, zero_add]
        have hsame : ((e, (0 : Fin 2)) ∈ B.edges) ↔ ((e, (0 : Fin 2)) ∈ A.edges) := by
          rw [hr.edges_eq]
          simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq,
            he, false_and, false_or, not_false_eq_true, and_true]
        rw [hind, ← hih, hsame]

private theorem stepCount_pos_of_relabel_getElem {V : Type*} {seq : List (TemporalGraph V 2)}
    {i : ℕ} (hi : i + 1 < seq.length) {e : Sym2 V} {t₁ t₂ : Fin 2}
    (hr : RelabelStep seq[i] seq[i + 1] e t₁ t₂) :
    0 < stepCount seq e := by
  classical
  induction seq generalizing i with
  | nil => simp at hi
  | cons A tail ih =>
    cases tail with
    | nil => simp at hi
    | cons B rest =>
      cases i with
      | zero =>
        simp only [Nat.zero_add, List.getElem_cons_zero, List.getElem_cons_succ] at hr
        have hex : ∃ s₁ s₂ : Fin 2, RelabelStep A B e s₁ s₂ := ⟨t₁, t₂, hr⟩
        simp only [stepCount, hex, ↓reduceIte]
        omega
      | succ k =>
        simp only [List.getElem_cons_succ] at hr
        have hlt : k + 1 < (B :: rest).length := by simp only [List.length_cons] at hi ⊢; omega
        have hrec := ih hlt hr
        simp only [stepCount]
        omega

private theorem mult_one_of_stepCount_pos {V : Type*}
    {G₁ G₂ : TemporalGraph V 2} {seq : List (TemporalGraph V 2)}
    (hseq : ValidReconfSeq G₁ G₂ seq) {e : Sym2 V} (hpos : 0 < stepCount seq e) :
    ((e, (0 : Fin 2)) ∈ G₁.edges) ↔ ((e, (1 : Fin 2)) ∉ G₁.edges) := by
  classical
  induction seq generalizing G₁ with
  | nil => exact (Nat.not_lt_zero _ hseq.length_pos).elim
  | cons A tail ih =>
    cases tail with
    | nil => simp [stepCount] at hpos
    | cons B rest =>
      obtain ⟨rfl, hstep, htail⟩ := validReconfSeq_tail_cons hseq
      obtain ⟨e₀, t₁, t₂, hr⟩ := hstep.exists_relabelStep
      by_cases he : e = e₀
      · subst he
        have hne := hr.ne_time
        fin_cases t₁ <;> fin_cases t₂
        · exact (hne rfl).elim
        · exact ⟨fun _ => hr.notMem_dst, fun _ => hr.mem_src⟩
        · exact ⟨fun h0 => (hr.notMem_dst h0).elim, fun h1 => (h1 hr.mem_src).elim⟩
        · exact (hne rfl).elim
      · have hneg : ¬∃ s₁ s₂ : Fin 2, RelabelStep A B e s₁ s₂ := by
          rintro ⟨s₁, s₂, hr'⟩; exact he (relabelStep_edge_unique hr' hr)
        simp only [stepCount, hneg, ↓reduceIte, zero_add] at hpos
        have hih := ih htail hpos
        have h0 : ((e, (0 : Fin 2)) ∈ B.edges) ↔ ((e, (0 : Fin 2)) ∈ A.edges) := by
          rw [hr.edges_eq]
          simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq,
            he, false_and, false_or, not_false_eq_true, and_true]
        have h1 : ((e, (1 : Fin 2)) ∈ B.edges) ↔ ((e, (1 : Fin 2)) ∈ A.edges) := by
          rw [hr.edges_eq]
          simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq,
            he, false_and, false_or, not_false_eq_true, and_true]
        rw [← h0, ← h1]
        exact hih

private theorem exists_not_isBridge_of_stepCount_pos {V : Type*}
    {G₁ G₂ : TemporalGraph V 2} {seq : List (TemporalGraph V 2)}
    (hseq : ValidReconfSeq G₁ G₂ seq) {e : Sym2 V} {t : Fin 2}
    (hmem : (e, t) ∈ G₁.edges) (hnot : (e, 1 - t) ∉ G₁.edges)
    (hpos : 0 < stepCount seq e) :
    ∃ i, ∃ hi : i < seq.length, ¬seq[i].IsBridge e t := by
  classical
  induction seq generalizing G₁ with
  | nil => exact (Nat.not_lt_zero _ hseq.length_pos).elim
  | cons A tail ih =>
    cases tail with
    | nil => simp [stepCount] at hpos
    | cons B rest =>
      obtain ⟨rfl, hstep, htail⟩ := validReconfSeq_tail_cons hseq
      obtain ⟨e₀, t₁, t₂, hr⟩ := hstep.exists_relabelStep
      by_cases he : e = e₀
      · subst he
        have ht1 : t₁ = t := by
          fin_cases t <;> fin_cases t₁
          · rfl
          · exact (hnot hr.mem_src).elim
          · exact (hnot hr.mem_src).elim
          · rfl
        subst ht1
        have hnb : A.IsNonBridge e t₁ :=
          (hr.alwaysConnected_iff_isNonBridge hstep.alwaysConnected_src).mp
            hstep.alwaysConnected_dst
        exact ⟨0, by simp, fun hbr => not_isBridge_and_isNonBridge ⟨hbr, hnb⟩⟩
      · have hneg : ¬∃ s₁ s₂ : Fin 2, RelabelStep A B e s₁ s₂ := by
          rintro ⟨s₁, s₂, hr'⟩; exact he (relabelStep_edge_unique hr' hr)
        simp only [stepCount, hneg, ↓reduceIte, zero_add] at hpos
        have hmemB : (e, t) ∈ B.edges := by
          rw [hr.edges_eq]
          exact Set.mem_insert_of_mem _ ⟨hmem, fun h => he (Prod.mk.inj h).1⟩
        have hnotB : (e, 1 - t) ∉ B.edges := by
          rw [hr.edges_eq]
          rintro (h | ⟨hA, _⟩)
          · exact he (Prod.mk.inj h).1
          · exact hnot hA
        obtain ⟨j, hj, hnb⟩ := ih htail hmemB hnotB hpos
        exact ⟨j + 1, by simp only [List.length_cons] at hj ⊢; omega, hnb⟩

private theorem isBridge_relabel_of_ne_dst {V : Type*} {T : ℕ} {A B : TemporalGraph V T}
    {e e' : Sym2 V} {t t₁ t₂ : Fin T}
    (hbr : A.IsBridge e t) (hr : RelabelStep A B e' t₁ t₂)
    (hne_pair : (e', t₁) ≠ (e, t)) (ht2 : t ≠ t₂) :
    B.IsBridge e t := by
  have hmemB : (e, t) ∈ B.edges := by
    rw [hr.edges_eq]
    exact Set.mem_insert_of_mem _ ⟨hbr.mem_edges, hne_pair.symm⟩
  refine isBridge_iff.mpr ⟨hmemB, ?_⟩
  obtain ⟨u, v⟩ := e
  rw [SimpleGraph.isBridge_iff]
  intro hreach
  have hle : (B.snapshot t).deleteEdges {s(u, v)} ≤ (A.snapshot t).deleteEdges {s(u, v)} := by
    by_cases ht1 : t = t₁
    · subst ht1
      rw [hr.eq_relabelEdge, snapshot_relabelEdge_src A e' hr.ne_time]
      exact SimpleGraph.deleteEdges_mono (SimpleGraph.deleteEdges_le _)
    · rw [hr.eq_relabelEdge, snapshot_relabelEdge_other A e' ht1 ht2]
  exact SimpleGraph.isBridge_iff.mp hbr.snapshot_isBridge (hreach.mono hle)

/-- Generic first bridge-breaking lemma for `T = 2`: if every `(e, t) ∈ S` is initially a bridge
in `G₁` and some element of `S` ceases to be a bridge during `seq`, then at the first index where
any `(s(u, v), t) ∈ S` stops being a bridge, the step just taken relabels an edge `e' ≠ s(u, v)`
from `1 - t` to `t` such that `(e', 1 - t) ∉ S`, `G₁.IsCrossingEdge u v t e'`,
`0 < stepCount seq e'`, and `e'` has multiplicity `1` in `G₁`. -/
private theorem first_nonBridge_step_in_set {V : Type*}
    {G₁ G₂ : TemporalGraph V 2} {seq : List (TemporalGraph V 2)}
    (hseq : ValidReconfSeq G₁ G₂ seq)
    (S : Set (Sym2 V × Fin 2))
    (hbr_init : ∀ e t, (e, t) ∈ S → G₁.IsBridge e t)
    (hex : ∃ e t, (e, t) ∈ S ∧ ∃ i, ∃ hi : i < seq.length, ¬seq[i].IsBridge e t) :
    ∃ u v : V, ∃ t : Fin 2, ∃ e' : Sym2 V,
      (s(u, v), t) ∈ S ∧ e' ≠ s(u, v) ∧ (e', 1 - t) ∉ S ∧
      G₁.IsCrossingEdge u v t e' ∧ 0 < stepCount seq e' ∧
      (((e', (0 : Fin 2)) ∈ G₁.edges) ↔ ((e', (1 : Fin 2)) ∉ G₁.edges)) := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ hk : k < seq.length, ∃ e t, (e, t) ∈ S ∧ ¬seq[k].IsBridge e t
  have hPex : ∃ k, P k := by
    rcases hex with ⟨e, t, hS, i, hi, hnb⟩
    exact ⟨i, hi, e, t, hS, hnb⟩
  let m := Nat.find hPex
  have hm_spec : P m := Nat.find_spec hPex
  have hm_min : ∀ k < m, ¬P k := fun k hk => Nat.find_min hPex hk
  have hm_ne_zero : m ≠ 0 := by
    intro hm0
    rcases hm_spec with ⟨hm_lt, e, t, hS, hnb⟩
    have h0 : seq[m]'hm_lt = G₁ := by simp only [hm0, hseq.getElem_zero]
    rw [h0] at hnb
    exact hnb (hbr_init e t hS)
  obtain ⟨r, hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne_zero
  rcases hm_spec with ⟨hm_lt, e, t, hS, hnb_m⟩
  have hr_lt : r + 1 < seq.length := by omega
  have hall_br : ∀ i (hi : i ≤ r), ∀ f s, (f, s) ∈ S → seq[i].IsBridge f s := by
    intro i hi f s hfS
    by_contra hnb
    exact hm_min i (by omega) ⟨by omega, f, s, hfS, hnb⟩
  have hstep : ValidStep seq[r] seq[r + 1] := hseq.step r hr_lt
  obtain ⟨e', t₁, t₂, hrel⟩ := hstep.exists_relabelStep
  have hnb_e' : seq[r].IsNonBridge e' t₁ :=
    (hrel.alwaysConnected_iff_isNonBridge hstep.alwaysConnected_src).mp hstep.alwaysConnected_dst
  have hnotS_e' : (e', t₁) ∉ S := fun hmemS =>
    not_isBridge_and_isNonBridge ⟨hall_br r (le_refl r) e' t₁ hmemS, hnb_e'⟩
  have hbr_r : seq[r].IsBridge e t := hall_br r (le_refl r) e t hS
  have hnb_r1 : ¬seq[r + 1].IsBridge e t := by
    have hidx : seq[r + 1]'hr_lt = seq[m]'hm_lt := by congr 1; exact hr_eq.symm
    rw [hidx]
    exact hnb_m
  have ht2_eq : t₂ = t := by
    by_contra hne
    have hpair_ne : (e', t₁) ≠ (e, t) := fun heq => hnotS_e' (heq ▸ hS)
    exact hnb_r1 (isBridge_relabel_of_ne_dst hbr_r hrel hpair_ne (Ne.symm hne))
  rw [ht2_eq] at hrel
  have ht1_eq : t₁ = 1 - t := by
    have hne := hrel.ne_time
    fin_cases t <;> fin_cases t₁
    · exact (hne rfl).elim
    · rfl
    · rfl
    · exact (hne rfl).elim
  rw [ht1_eq] at hrel hnotS_e'
  have hne_e : e' ≠ e := by
    intro heq
    subst heq
    exact hrel.notMem_dst hbr_r.mem_edges
  have hmem_r1 : (e, t) ∈ seq[r + 1].edges := by
    rw [hrel.edges_eq]
    exact Set.mem_insert_of_mem _ ⟨hbr_r.mem_edges, fun heq => hne_e (Prod.mk.inj heq).1.symm⟩
  have hnb_r1' : seq[r + 1].IsNonBridge e t := isNonBridge_iff.mpr ⟨hmem_r1, fun hb =>
    hnb_r1 (isBridge_iff.mpr ⟨hmem_r1, hb⟩)⟩
  obtain ⟨u, v⟩ := e
  have hcross_r : seq[r].IsCrossingEdge u v t e' :=
    (relabel_turns_bridge_to_nonBridge_iff hstep.alwaysConnected_src hbr_r hrel
      hstep.alwaysConnected_dst).mp hnb_r1'
  have hpref := hseq.take (k := r) (by omega)
  have hcross_init : G₁.IsCrossingEdge u v t e' := by
    refine (isCrossingEdge_iff_of_validReconfSeq_isBridge hpref ?_).mp hcross_r
    intro i hi
    simp only [List.length_take_of_le (by omega : r + 1 ≤ seq.length)] at hi
    simp only [List.getElem_take]
    exact hall_br i (by omega) s(u, v) t hS
  have hpos_e' : 0 < stepCount seq e' := stepCount_pos_of_relabel_getElem hr_lt hrel
  exact ⟨u, v, t, e', hS, hne_e, hnotS_e', hcross_init, hpos_e',
    mult_one_of_stepCount_pos hseq hpos_e'⟩

/-- Cut criterion yielding both `G.IsBridge s(u, v) t` and exact crossing characterization
`G.IsCrossingEdge u v t s(x, y) ↔ (x ∉ S ∧ y ∈ S) ∨ (x ∈ S ∧ y ∉ S)`. -/
private theorem isBridge_and_crossing_of_closed {V : Type*} {T : ℕ} {G : TemporalGraph V T}
    (hG : G.AlwaysConnected) {u v : V} {t : Fin T} (hmem : (s(u, v), t) ∈ G.edges)
    (S : Set V) (hv : v ∈ S) (hu : u ∉ S)
    (hclosed : ∀ x ∈ S, ∀ y, ((G.snapshot t).deleteEdges {s(u, v)}).Adj x y → y ∈ S)
    (hconn : ∀ x ∈ S, ((G.snapshot t).deleteEdges {s(u, v)}).Reachable v x) :
    G.IsBridge s(u, v) t ∧
      ∀ x y, G.IsCrossingEdge u v t s(x, y) ↔ (x ∉ S ∧ y ∈ S) ∨ (x ∈ S ∧ y ∉ S) := by
  have hreach : ∀ x, x ∈ G.reachComp v s(u, v) t ↔ x ∈ S := fun x =>
    mem_reachComp_iff.trans (reachable_iff_mem_of_closed hv hclosed hconn x)
  have hbr : G.IsBridge s(u, v) t :=
    isBridge_iff.mpr ⟨hmem, SimpleGraph.isBridge_iff.mpr fun hr =>
      hu ((hreach u).mp (mem_reachComp_iff.mpr hr.symm))⟩
  refine ⟨hbr, fun x y => ?_⟩
  rw [isCrossingEdge_mk_iff]
  have hx_u : x ∈ G.reachComp u s(u, v) t ↔ x ∉ S := by
    rw [← hreach x, ← not_mem_reachComp_iff hG hbr x, not_not]
  have hy_u : y ∈ G.reachComp u s(u, v) t ↔ y ∉ S := by
    rw [← hreach y, ← not_mem_reachComp_iff hG hbr y, not_not]
  rw [hx_u, hy_u, hreach x, hreach y]

namespace NormalizedGraph

variable (G : NormalizedGraph)

/-! ### Path Structure Helpers for `NormalizedGraph` -/

private theorem not_spine_left {x y : GadgetVertex G.n G.edges.length}
    (hsp : G.IsSpineEdge s(x, y)) (hx : (∀ v, x ≠ .v3 v) ∧ (∀ j, x ≠ .e0 j)) : False :=
  G.not_spine_of_not_v3_e0 hx hsp

private theorem not_spine_right {x y : GadgetVertex G.n G.edges.length}
    (hsp : G.IsSpineEdge s(x, y)) (hy : (∀ v, y ≠ .v3 v) ∧ (∀ j, y ≠ .e0 j)) : False :=
  G.not_spine_of_not_v3_e0 hy (by rwa [Sym2.eq_swap])

private theorem gadgetEdgePred_of_ep_or_ep' {x y : GadgetVertex G.n G.edges.length} {s : Fin 2}
    (hpred : G.gadgetEdgePred ∅ s(x, y) s)
    (hx : (∃ j b, x = .ep j b) ∨ (∃ j b, x = .ep' j b)) :
    (s = 0 ∧ ∃ v', G.IsTrans1Edge v' s(x, y)) ∨ (s = 1 ∧ ∃ v', G.IsTrans2Edge v' s(x, y)) := by
  rw [G.gadgetEdgePred_iff] at hpred
  rcases hpred with ⟨_, heq⟩ | ⟨_, _, hact⟩ | ⟨_, heq⟩ | ⟨_, heq, _⟩ | ⟨_, heq, _⟩ |
      ht1 | ht2 | hsp
  · rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at heq
  · rw [G.isActEdge_iff] at hact
    rcases hact with heq | heq <;> rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at heq
  · rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at heq
  · rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at heq
  · rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at heq
  · exact Or.inl ht1
  · exact Or.inr ht2
  · exfalso
    rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact G.not_spine_left hsp ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem mem_pathVerts_eq_v2_or_ep {v : Fin G.n}
    {x : GadgetVertex G.n G.edges.length} (hx : x ∈ G.pathVerts v) :
    x = .v1 v ∨ x = .v2 v ∨
      ∃ j b, G.endpoint j b = v ∧ (x = .ep j b ∨ x = .ep' j b) := by
  rw [G.pathVerts_eq] at hx
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | ⟨⟨j, b⟩, hinc, rfl | rfl⟩ | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨j, b, G.mem_incList_iff.mp hinc, Or.inl rfl⟩)
  · exact Or.inr (Or.inr ⟨j, b, G.mem_incList_iff.mp hinc, Or.inr rfl⟩)
  · exact Or.inr (Or.inl rfl)

private theorem trans1_vertex_of_ep {v : Fin G.n} {j : Fin G.edges.length} {b : Bool}
    {y : GadgetVertex G.n G.edges.length} (h : G.IsTrans1Edge v s(.ep j b, y)) :
    v = G.endpoint j b := by
  rw [G.isTrans1Edge_iff] at h
  rcases h with ⟨p, hp, heq⟩
  obtain ⟨i, hi, h1, h2⟩ := mem_consecPairs_iff.mp hp
  have hmem : GadgetVertex.ep j b ∈ G.pathVerts v := by
    rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
    · rw [ha, ← h1]; exact List.getElem_mem _
    · rw [ha, ← h2]; exact List.getElem_mem _
  rcases G.mem_pathVerts_eq_v2_or_ep hmem with h1 | h2 | ⟨j', b', hend, h3 | h4⟩
  · cases h1
  · cases h2
  · cases h3; exact hend.symm
  · cases h4

private theorem trans1_vertex_of_ep' {v : Fin G.n} {j : Fin G.edges.length} {b : Bool}
    {y : GadgetVertex G.n G.edges.length} (h : G.IsTrans1Edge v s(.ep' j b, y)) :
    v = G.endpoint j b := by
  rw [G.isTrans1Edge_iff] at h
  rcases h with ⟨p, hp, heq⟩
  obtain ⟨i, hi, h1, h2⟩ := mem_consecPairs_iff.mp hp
  have hmem : GadgetVertex.ep' j b ∈ G.pathVerts v := by
    rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
    · rw [ha, ← h1]; exact List.getElem_mem _
    · rw [ha, ← h2]; exact List.getElem_mem _
  rcases G.mem_pathVerts_eq_v2_or_ep hmem with h1 | h2 | ⟨j', b', hend, h3 | h4⟩
  · cases h1
  · cases h2
  · cases h3
  · cases h4; exact hend.symm

private theorem trans1_vertex_of_v2 {v w : Fin G.n}
    {y : GadgetVertex G.n G.edges.length} (h : G.IsTrans1Edge v s(.v2 w, y)) :
    v = w := by
  rw [G.isTrans1Edge_iff] at h
  rcases h with ⟨p, hp, heq⟩
  obtain ⟨i, hi, h1, h2⟩ := mem_consecPairs_iff.mp hp
  have hmem : GadgetVertex.v2 w ∈ G.pathVerts v := by
    rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
    · rw [ha, ← h1]; exact List.getElem_mem _
    · rw [ha, ← h2]; exact List.getElem_mem _
  rcases G.mem_pathVerts_eq_v2_or_ep hmem with h1 | h2 | ⟨j', b', _, h3 | h4⟩
  · cases h1
  · cases h2; rfl
  · cases h3
  · cases h4

private theorem not_both_ep'_of_mem_consecPairs_pathVerts (v : Fin G.n)
    {a b : GadgetVertex G.n G.edges.length} (h : (a, b) ∈ consecPairs (G.pathVerts v)) :
    ¬((∃ j₁ b₁, a = .ep' j₁ b₁) ∧ (∃ j₂ b₂, b = .ep' j₂ b₂)) := by
  have hmid : ∀ (l : List (Fin G.edges.length × Bool))
      (a b : GadgetVertex G.n G.edges.length),
      (a, b) ∈ consecPairs (l.flatMap (fun p => [.ep p.1 p.2, .ep' p.1 p.2]) ++ [.v2 v]) →
      ¬((∃ j₁ b₁, a = .ep' j₁ b₁) ∧ (∃ j₂ b₂, b = .ep' j₂ b₂)) := by
    intro l
    induction l with
    | nil =>
      intro a b hab
      simp at hab
    | cons p rest ih =>
      intro a b hab
      cases rest with
      | nil =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
          List.nil_append, consecPairs_cons_cons, consecPairs_singleton, List.mem_cons,
          List.not_mem_nil, or_false, Prod.mk.injEq] at hab
        rintro ⟨⟨j₁, b₁, ha⟩, ⟨j₂, b₂, hb⟩⟩
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at ha hb
      | cons q rest' =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, consecPairs_cons_cons,
          List.mem_cons, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | htail
        · rintro ⟨⟨_, _, ha⟩, _⟩; cases ha
        · rintro ⟨_, ⟨_, _, hb⟩⟩; cases hb
        · exact ih a b (by
            simpa only [List.flatMap_cons, List.cons_append, List.nil_append,
              consecPairs_cons_cons, List.mem_cons, Prod.mk.injEq] using htail)
  rw [G.pathVerts_eq] at h
  cases hinc : G.incList v with
  | nil =>
    rw [hinc] at h
    simp only [List.flatMap_nil, List.nil_append, consecPairs_cons_cons, consecPairs_singleton,
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rintro ⟨⟨_, _, ha⟩, _⟩
    rw [h.1] at ha
    cases ha
  | cons p rest =>
    rw [hinc] at h
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, consecPairs_cons_cons,
      List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | htail
    · rintro ⟨⟨_, _, ha⟩, _⟩; cases ha
    · exact hmid (p :: rest) a b (by
        simpa only [List.flatMap_cons, List.cons_append, List.nil_append,
          consecPairs_cons_cons, List.mem_cons, Prod.mk.injEq] using htail)

/-! ### Five Exact Reachability Partitions in `G.gadgetGraph₁` -/

private theorem bridge_crossing_edgeGadget1 (j : Fin G.edges.length) :
    G.gadgetGraph₁.IsBridge s(.e0 j, .e1 j) 0 ∧
      ∀ x y, G.gadgetGraph₁.IsCrossingEdge (.e0 j) (.e1 j) 0 s(x, y) ↔
        (x ∉ ({.e1 j, .e2 j} : Set (GadgetVertex G.n G.edges.length)) ∧
          y ∈ ({.e1 j, .e2 j} : Set _)) ∨
        (x ∈ ({.e1 j, .e2 j} : Set _) ∧ y ∉ ({.e1 j, .e2 j} : Set _)) := by
  let S : Set (GadgetVertex G.n G.edges.length) := {.e1 j, .e2 j}
  have hmem : (s(.e0 j, .e1 j), (0 : Fin 2)) ∈ G.gadgetGraph₁.edges :=
    G.mem_edges_gadgetGraph₁.mpr ((G.gadgetEdgePred_iff _ _ _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, by simp⟩)))))
  have hclosed : ∀ x ∈ S, ∀ y,
      ((G.gadgetGraph₁.snapshot 0).deleteEdges {s(.e0 j, .e1 j)}).Adj x y → y ∈ S := by
    intro x hx y hadj
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, G.adj_gadgetGraph₁,
      G.gadgetEdgePred_iff] at hadj
    rcases hadj with ⟨hpred, hne⟩
    have hx_e12 : x = .e1 j ∨ x = .e2 j := by simpa [S] using hx
    rcases hpred with ⟨v, heq⟩ | ⟨ht, _⟩ | ⟨j', heq⟩ | ⟨j', heq, _⟩ | ⟨j', heq, ht⟩ |
        ⟨_, v, ht1⟩ | ⟨ht, _⟩ | hsp
    · rcases hx_e12 with rfl | rfl <;> simp at heq
    · cases ht
    · rcases hx_e12 with rfl | rfl
      · rcases Sym2.eq_iff.mp heq with ⟨h1, rfl⟩ | ⟨h1, _⟩
        · cases h1; exact Or.inr rfl
        · cases h1
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, rfl⟩
        · cases h1
        · cases h1; exact Or.inl rfl
    · rcases hx_e12 with rfl | rfl
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, rfl⟩
        · cases h1
        · cases h1; exact (hne (by rw [Sym2.eq_swap])).elim
      · simp at heq
    · simp at ht
    · exfalso
      rcases hx_e12 with rfl | rfl
      · exact G.not_trans1_of_e0_or_e1_or_e2 v (Or.inr (Or.inl ⟨j, rfl⟩)) ht1
      · exact G.not_trans1_of_e0_or_e1_or_e2 v (Or.inr (Or.inr ⟨j, rfl⟩)) ht1
    · cases ht
    · exfalso
      rcases hx_e12 with rfl | rfl
      · exact G.not_spine_of_not_v3_e0 ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩ hsp
      · exact G.not_spine_of_not_v3_e0 ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩ hsp
  have hconn : ∀ x ∈ S,
      ((G.gadgetGraph₁.snapshot 0).deleteEdges {s(.e0 j, .e1 j)}).Reachable (.e1 j) x := by
    rintro x (rfl | rfl)
    · exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, G.adj_gadgetGraph₁,
        G.gadgetEdgePred_iff]
      exact ⟨Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)), by simp⟩
  exact isBridge_and_crossing_of_closed G.gadgetGraph₁_alwaysConnected hmem S (Or.inl rfl)
    (by simp [S]) hclosed hconn

private theorem bridge_crossing_edgeGadget2 (j : Fin G.edges.length) :
    G.gadgetGraph₁.IsBridge s(.e0 j, .e2 j) 1 ∧
      ∀ x y, G.gadgetGraph₁.IsCrossingEdge (.e0 j) (.e2 j) 1 s(x, y) ↔
        (x ∉ ({.e2 j, .e1 j, .ep' j false, .ep' j true} :
            Set (GadgetVertex G.n G.edges.length)) ∧
          y ∈ ({.e2 j, .e1 j, .ep' j false, .ep' j true} : Set _)) ∨
        (x ∈ ({.e2 j, .e1 j, .ep' j false, .ep' j true} : Set _) ∧
          y ∉ ({.e2 j, .e1 j, .ep' j false, .ep' j true} : Set _)) := by
  let S : Set (GadgetVertex G.n G.edges.length) := {.e2 j, .e1 j, .ep' j false, .ep' j true}
  have hmem : (s(.e0 j, .e2 j), (1 : Fin 2)) ∈ G.gadgetGraph₁.edges :=
    G.mem_edges_gadgetGraph₁.mpr ((G.gadgetEdgePred_iff _ _ _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, by simp⟩))))))
  have hclosed : ∀ x ∈ S, ∀ y,
      ((G.gadgetGraph₁.snapshot 1).deleteEdges {s(.e0 j, .e2 j)}).Adj x y → y ∈ S := by
    intro x hx y hadj
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, G.adj_gadgetGraph₁,
      G.gadgetEdgePred_iff] at hadj
    rcases hadj with ⟨hpred, hne⟩
    have hx_cases : x = .e2 j ∨ x = .e1 j ∨ x = .ep' j false ∨ x = .ep' j true := by
      simpa [S] using hx
    rcases hpred with ⟨v, heq⟩ | ⟨_, v, hact⟩ | ⟨j', heq⟩ | ⟨j', heq, ht⟩ | ⟨j', heq, _⟩ |
        ⟨ht, _⟩ | ⟨_, v, ht2⟩ | hsp
    · rcases hx_cases with rfl | rfl | rfl | rfl <;> simp at heq
    · rw [G.isActEdge_iff] at hact
      rcases hact with heq | heq <;>
        rcases hx_cases with rfl | rfl | rfl | rfl <;> simp at heq
    · rcases hx_cases with rfl | rfl | rfl | rfl
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, rfl⟩
        · cases h1
        · cases h1; exact Or.inr (Or.inl rfl)
      · rcases Sym2.eq_iff.mp heq with ⟨h1, rfl⟩ | ⟨h1, _⟩
        · cases h1; exact Or.inl rfl
        · cases h1
      · simp at heq
      · simp at heq
    · simp at ht
    · rcases hx_cases with rfl | rfl | rfl | rfl
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, rfl⟩
        · cases h1
        · cases h1; exact (hne (by rw [Sym2.eq_swap])).elim
      · simp at heq
      · simp at heq
      · simp at heq
    · cases ht
    · rw [G.isTrans2Edge_iff] at ht2
      rcases ht2 with ⟨j', b', _, heq | heq⟩
      · rcases hx_cases with rfl | rfl | rfl | rfl <;> simp at heq
      · rcases hx_cases with rfl | rfl | rfl | rfl
        · rcases Sym2.eq_iff.mp heq with ⟨h1, rfl⟩ | ⟨h1, _⟩
          · cases h1
            cases b'
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          · cases h1
        · simp at heq
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, rfl⟩
          · cases h1
          · cases h1; exact Or.inl rfl
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, rfl⟩
          · cases h1
          · cases h1; exact Or.inl rfl
    · exfalso
      rcases hx_cases with rfl | rfl | rfl | rfl <;>
        exact G.not_spine_of_not_v3_e0 ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩ hsp
  have hconn : ∀ x ∈ S,
      ((G.gadgetGraph₁.snapshot 1).deleteEdges {s(.e0 j, .e2 j)}).Reachable (.e2 j) x := by
    have hadj_ep' : ∀ b : Bool,
        ((G.gadgetGraph₁.snapshot 1).deleteEdges {s(.e0 j, .e2 j)}).Adj (.e2 j) (.ep' j b) := by
      intro b
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, G.adj_gadgetGraph₁,
        G.gadgetEdgePred_iff]
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, G.endpoint j b, (G.isTrans2Edge_iff _ _).mpr ⟨j, b, rfl, Or.inr rfl⟩⟩)))))),
        by simp⟩
    rintro x (rfl | rfl | rfl | rfl)
    · exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, G.adj_gadgetGraph₁,
        G.gadgetEdgePred_iff]
      exact ⟨Or.inr (Or.inr (Or.inl ⟨j, Sym2.eq_swap⟩)), by simp⟩
    · exact (hadj_ep' false).reachable
    · exact (hadj_ep' true).reachable
  exact isBridge_and_crossing_of_closed G.gadgetGraph₁_alwaysConnected hmem S (Or.inl rfl)
    (by simp [S]) hclosed hconn

private theorem bridge_crossing_trans2_ep (j : Fin G.edges.length) (b : Bool) :
    G.gadgetGraph₁.IsBridge s(.e0 j, .ep j b) 1 ∧
      ∀ x y, G.gadgetGraph₁.IsCrossingEdge (.e0 j) (.ep j b) 1 s(x, y) ↔
        (x ≠ .ep j b ∧ y = .ep j b) ∨ (x = .ep j b ∧ y ≠ .ep j b) := by
  let S : Set (GadgetVertex G.n G.edges.length) := {.ep j b}
  have hmem : (s(.e0 j, .ep j b), (1 : Fin 2)) ∈ G.gadgetGraph₁.edges :=
    G.mem_edges_gadgetGraph₁.mpr ((G.gadgetEdgePred_iff _ _ _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, G.endpoint j b,
          (G.isTrans2Edge_iff _ _).mpr ⟨j, b, rfl, Or.inl rfl⟩⟩))))))))
  have hclosed : ∀ x ∈ S, ∀ y,
      ((G.gadgetGraph₁.snapshot 1).deleteEdges {s(.e0 j, .ep j b)}).Adj x y → y ∈ S := by
    rintro x rfl y hadj
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, G.adj_gadgetGraph₁] at hadj
    rcases G.gadgetEdgePred_of_ep_or_ep' hadj.1 (Or.inl ⟨j, b, rfl⟩) with ⟨ht, _⟩ | ⟨_, _, ht2⟩
    · cases ht
    · rw [G.isTrans2Edge_iff] at ht2
      rcases ht2 with ⟨j', b', _, heq | heq⟩
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, rfl⟩
        · cases h1
        · cases h1; exact (hadj.2 (by rw [Sym2.eq_swap])).elim
      · simp at heq
  have hconn : ∀ x ∈ S,
      ((G.gadgetGraph₁.snapshot 1).deleteEdges {s(.e0 j, .ep j b)}).Reachable (.ep j b) x := by
    rintro x rfl
    exact SimpleGraph.Reachable.refl _
  simpa [S] using isBridge_and_crossing_of_closed G.gadgetGraph₁_alwaysConnected hmem S rfl
    (by simp [S]) hclosed hconn

private theorem bridge_crossing_trans2_ep' (j : Fin G.edges.length) (b : Bool) :
    G.gadgetGraph₁.IsBridge s(.e2 j, .ep' j b) 1 ∧
      ∀ x y, G.gadgetGraph₁.IsCrossingEdge (.e2 j) (.ep' j b) 1 s(x, y) ↔
        (x ≠ .ep' j b ∧ y = .ep' j b) ∨ (x = .ep' j b ∧ y ≠ .ep' j b) := by
  let S : Set (GadgetVertex G.n G.edges.length) := {.ep' j b}
  have hmem : (s(.e2 j, .ep' j b), (1 : Fin 2)) ∈ G.gadgetGraph₁.edges :=
    G.mem_edges_gadgetGraph₁.mpr ((G.gadgetEdgePred_iff _ _ _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, G.endpoint j b,
          (G.isTrans2Edge_iff _ _).mpr ⟨j, b, rfl, Or.inr rfl⟩⟩))))))))
  have hclosed : ∀ x ∈ S, ∀ y,
      ((G.gadgetGraph₁.snapshot 1).deleteEdges {s(.e2 j, .ep' j b)}).Adj x y → y ∈ S := by
    rintro x rfl y hadj
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, G.adj_gadgetGraph₁] at hadj
    rcases G.gadgetEdgePred_of_ep_or_ep' hadj.1 (Or.inr ⟨j, b, rfl⟩) with ⟨ht, _⟩ | ⟨_, _, ht2⟩
    · cases ht
    · rw [G.isTrans2Edge_iff] at ht2
      rcases ht2 with ⟨j', b', _, heq | heq⟩
      · simp at heq
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, rfl⟩
        · cases h1
        · cases h1; exact (hadj.2 (by rw [Sym2.eq_swap])).elim
  have hconn : ∀ x ∈ S,
      ((G.gadgetGraph₁.snapshot 1).deleteEdges {s(.e2 j, .ep' j b)}).Reachable (.ep' j b) x := by
    rintro x rfl
    exact SimpleGraph.Reachable.refl _
  simpa [S] using isBridge_and_crossing_of_closed G.gadgetGraph₁_alwaysConnected hmem S rfl
    (by simp [S]) hclosed hconn

private theorem bridge_crossing_trans1 (v : Fin G.n) {i : ℕ}
    (hi : i + 1 < (G.pathVerts v).length) :
    let u := (G.pathVerts v)[i]'(by omega)
    let w := (G.pathVerts v)[i + 1]'hi
    let R : Set (GadgetVertex G.n G.edges.length) :=
      {z | ∃ r, ∃ hr : r < (G.pathVerts v).length, i + 1 ≤ r ∧ (G.pathVerts v)[r]'hr = z}
    G.gadgetGraph₁.IsBridge s(u, w) 0 ∧
      ∀ x y, G.gadgetGraph₁.IsCrossingEdge u w 0 s(x, y) ↔
        (x ∉ R ∧ y ∈ R) ∨ (x ∈ R ∧ y ∉ R) := by
  intro u w R
  have hnd := G.nodup_pathVerts v
  have hv1_0 : (G.pathVerts v)[0]'(by omega) = .v1 v := G.pathVerts_getElem_zero v (by omega)
  have hR_ne_v1 : ∀ z ∈ R, z ≠ .v1 v := by
    rintro z ⟨r, hr, hge, rfl⟩ heq
    have h0 : r = 0 := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hv1_0.symm)
    omega
  have hR_shape : ∀ z ∈ R, z = .v2 v ∨ ∃ j b, G.endpoint j b = v ∧ (z = .ep j b ∨ z = .ep' j b) :=
    fun z ⟨r, hr, hge, hrz⟩ => by
      have hmem : z ∈ G.pathVerts v := hrz ▸ List.getElem_mem hr
      exact (G.mem_pathVerts_eq_v2_or_ep hmem).resolve_left (hR_ne_v1 z ⟨r, hr, hge, hrz⟩)
  have hmem : (s(u, w), (0 : Fin 2)) ∈ G.gadgetGraph₁.edges :=
    G.mem_edges_gadgetGraph₁.mpr ((G.gadgetEdgePred_iff _ _ _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl, v, (G.isTrans1Edge_iff _ _).mpr
          ⟨(u, w), mem_consecPairs_iff.mpr ⟨i, hi, rfl, rfl⟩, rfl⟩⟩)))))))
  have hw_R : w ∈ R := ⟨i + 1, hi, le_refl _, rfl⟩
  have hu_not_R : u ∉ R := by
    rintro ⟨r, hr, hge, hreq⟩
    have heq : r = i := (List.Nodup.getElem_inj_iff hnd).mp hreq
    omega
  have hclosed : ∀ x ∈ R, ∀ y,
      ((G.gadgetGraph₁.snapshot 0).deleteEdges {s(u, w)}).Adj x y → y ∈ R := by
    intro x hx y hadj
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, G.adj_gadgetGraph₁,
      G.gadgetEdgePred_iff] at hadj
    rcases hadj with ⟨hpred, hne⟩
    have hx_s := hR_shape x hx
    rcases hpred with ⟨v', heq⟩ | ⟨ht, _⟩ | ⟨j', heq⟩ | ⟨j', heq, _⟩ | ⟨j', heq, ht⟩ |
        ⟨_, v', ht1⟩ | ⟨ht, _⟩ | hsp
    · rcases hx_s with rfl | ⟨j, b, _, rfl | rfl⟩ <;> simp at heq
    · cases ht
    · rcases hx_s with rfl | ⟨j, b, _, rfl | rfl⟩ <;> simp at heq
    · rcases hx_s with rfl | ⟨j, b, _, rfl | rfl⟩ <;> simp at heq
    · simp at ht
    · have hv'_eq : v' = v := by
        rcases hx_s with rfl | ⟨j, b, hend, rfl | rfl⟩
        · exact G.trans1_vertex_of_v2 ht1
        · exact (G.trans1_vertex_of_ep ht1).trans hend
        · exact (G.trans1_vertex_of_ep' ht1).trans hend
      subst hv'_eq
      rw [G.isTrans1Edge_iff] at ht1
      rcases ht1 with ⟨p, hp, heq⟩
      obtain ⟨k, hk, h1, h2⟩ := mem_consecPairs_iff.mp hp
      rcases hx with ⟨r, hr, hge, hrx⟩
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hrk : r = k := (List.Nodup.getElem_inj_iff hnd).mp (hrx.trans (ha.trans h1.symm))
        exact ⟨k + 1, hk, by omega, h2.trans hb.symm⟩
      · have hrk : r = k + 1 := (List.Nodup.getElem_inj_iff hnd).mp (hrx.trans (ha.trans h2.symm))
        by_cases hki : k = i
        · exfalso
          subst hki
          apply hne
          rw [heq, ← h1, ← h2, Sym2.eq_swap]
        · exact ⟨k, by omega, by omega, h1.trans hb.symm⟩
    · cases ht
    · exfalso
      rcases hx_s with rfl | ⟨j, b, _, rfl | rfl⟩ <;>
        exact G.not_spine_of_not_v3_e0 ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩ hsp
  have hconn : ∀ x ∈ R,
      ((G.gadgetGraph₁.snapshot 0).deleteEdges {s(u, w)}).Reachable w x := by
    rintro x ⟨r, hr, hge, rfl⟩
    refine reachable_of_path_segment (H := (G.gadgetGraph₁.snapshot 0).deleteEdges {s(u, w)})
      (l := G.pathVerts v) hge hr fun k hk h1 _ => ?_
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, G.adj_gadgetGraph₁,
      G.gadgetEdgePred_iff]
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, v, (G.isTrans1Edge_iff _ _).mpr
        ⟨_, mem_consecPairs_iff.mpr ⟨k, hk, rfl, rfl⟩, rfl⟩⟩))))), ?_⟩
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, hb⟩
    · have := (List.Nodup.getElem_inj_iff hnd).mp ha; omega
    · have := (List.Nodup.getElem_inj_iff hnd).mp hb; omega
  exact isBridge_and_crossing_of_closed G.gadgetGraph₁_alwaysConnected hmem R hw_R hu_not_R
    hclosed hconn

/-! ### Prerequisite Edges and Two Dependency Lemmas -/

/-- Prerequisite edge of original edge `j` (`main.tex:449-456`): either `{e_{uv}², u_v'}` /
`{e_{uv}², v_u'}` or a 1-transition edge incident to `u_v'` or `v_u'`. -/
private def IsPrereqEdge (j : Fin G.edges.length)
    (e : Sym2 (GadgetVertex G.n G.edges.length)) : Prop :=
  (∃ b : Bool, e = s(.e2 j, .ep' j b)) ∨
    (∃ b : Bool, ∃ y, e = s(.ep' j b, y) ∧ G.IsTrans1Edge (G.endpoint j b) e)

private theorem prereq_unique_edge {j₁ j₂ : Fin G.edges.length}
    {e : Sym2 (GadgetVertex G.n G.edges.length)}
    (h1 : G.IsPrereqEdge j₁ e) (h2 : G.IsPrereqEdge j₂ e) : j₁ = j₂ := by
  rcases h1 with ⟨b₁, rfl⟩ | ⟨b₁, y₁, rfl, ht1⟩
  · rcases h2 with ⟨b₂, heq⟩ | ⟨b₂, y₂, heq, ht2⟩
    · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
      · cases h; rfl
      · cases h
    · exfalso
      exact G.not_trans1_of_e0_or_e1_or_e2 _ (Or.inr (Or.inr ⟨j₁, rfl⟩)) ht2
  · rcases h2 with ⟨b₂, heq⟩ | ⟨b₂, y₂, heq, _⟩
    · exfalso
      rw [heq] at ht1
      exact G.not_trans1_of_e0_or_e1_or_e2 _ (Or.inr (Or.inr ⟨j₂, rfl⟩)) ht1
    · rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, hb⟩
      · cases ha; rfl
      · exfalso
        rw [G.isTrans1Edge_iff] at ht1
        rcases ht1 with ⟨p, hp, hp_eq⟩
        have hnot := G.not_both_ep'_of_mem_consecPairs_pathVerts (G.endpoint j₁ b₁) hp
        rcases Sym2.eq_iff.mp hp_eq with ⟨hpa, hpb⟩ | ⟨hpa, hpb⟩
        · exact hnot ⟨⟨j₁, b₁, hpa.symm⟩, ⟨j₂, b₂, hpb.symm.trans hb⟩⟩
        · exact hnot ⟨⟨j₂, b₂, hpb.symm.trans hb⟩, ⟨j₁, b₁, hpa.symm⟩⟩

private theorem prereq_not_edgeGadget {j j' : Fin G.edges.length}
    {e : Sym2 (GadgetVertex G.n G.edges.length)}
    (hp : G.IsPrereqEdge j e) : ¬G.IsEdgeGadgetEdge j' e := by
  rw [G.isEdgeGadgetEdge_iff]
  rintro (rfl | rfl)
  · rcases hp with ⟨b, heq⟩ | ⟨b, y, heq, _⟩ <;> simp at heq
  · rcases hp with ⟨b, heq⟩ | ⟨b, y, heq, _⟩ <;> simp at heq

private theorem prereq_not_act {j : Fin G.edges.length} {v : Fin G.n}
    {e : Sym2 (GadgetVertex G.n G.edges.length)}
    (hp : G.IsPrereqEdge j e) : ¬G.IsActEdge v e := by
  rw [G.isActEdge_iff]
  rintro (rfl | rfl)
  · rcases hp with ⟨b, heq⟩ | ⟨b, y, heq, _⟩ <;> simp at heq
  · rcases hp with ⟨b, heq⟩ | ⟨b, y, heq, _⟩ <;> simp at heq

private theorem act_not_edgeGadget {v : Fin G.n} {j : Fin G.edges.length}
    {e : Sym2 (GadgetVertex G.n G.edges.length)}
    (ha : G.IsActEdge v e) : ¬G.IsEdgeGadgetEdge j e := by
  rw [G.isActEdge_iff] at ha
  rw [G.isEdgeGadgetEdge_iff]
  rintro (rfl | rfl) <;> rcases ha with heq | heq <;> simp at heq

private theorem gadgetGraph₁_eq_gadgetGraph₂_of_not_edgeGadget
    {e : Sym2 (GadgetVertex G.n G.edges.length)}
    (hnot : ∀ j, ¬G.IsEdgeGadgetEdge j e) :
    ((e, (0 : Fin 2)) ∈ G.gadgetGraph₁.edges) ↔ ((e, (0 : Fin 2)) ∈ G.gadgetGraph₂.edges) := by
  rw [G.mem_edges_gadgetGraph₁, G.mem_edges_gadgetGraph₂, G.gadgetEdgePred_iff,
    G.gadgetEdgePred_iff]
  constructor <;>
    (rintro (h | h | h | ⟨j, rfl, _⟩ | ⟨j, rfl, _⟩ | h | h | h)
     · exact Or.inl h
     · exact Or.inr (Or.inl h)
     · exact Or.inr (Or.inr (Or.inl h))
     · exact (hnot j ((G.isEdgeGadgetEdge_iff _ _).mpr (Or.inl rfl))).elim
     · exact (hnot j ((G.isEdgeGadgetEdge_iff _ _).mpr (Or.inr rfl))).elim
     · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
     · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
     · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

private theorem not_mem_gadgetGraphWithDone_e01 {Done : Finset (Fin G.edges.length)}
    (j : Fin G.edges.length) (t : Fin 2) (h : ¬(t = 0 ↔ j ∉ Done)) :
    (s(.e0 j, .e1 j), t) ∉ (G.gadgetGraphWithDone Done).edges := by
  rw [G.mem_edges_gadgetGraphWithDone, G.gadgetEdgePred_iff]
  rintro (⟨_, heq⟩ | ⟨_, _, hact⟩ | ⟨_, heq⟩ | ⟨j', heq, ht⟩ | ⟨_, heq, _⟩ |
      ⟨_, v, ht1⟩ | ⟨_, _, ht2⟩ | hsp)
  · simp at heq
  · rw [G.isActEdge_iff] at hact; rcases hact with heq | heq <;> simp at heq
  · simp at heq
  · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · cases h1; exact h ht
    · cases h1
  · simp at heq
  · exact G.not_trans1_of_e0_or_e1_or_e2 v (Or.inl ⟨j, rfl⟩) ht1
  · rw [G.isTrans2Edge_iff] at ht2; rcases ht2 with ⟨_, _, _, heq | heq⟩ <;> simp at heq
  · exact G.not_spine_right hsp ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

/-- Every edge-gadget `j` requires at least one prerequisite edge `e` (`IsPrereqEdge j e`) to be
relabeled in any valid reconfiguration sequence from `G.gadgetGraph₁` to `G.gadgetGraph₂`
(`main.tex:449-456`). -/
private theorem exists_prereq_flipped
    {seq : List (TemporalGraph (GadgetVertex G.n G.edges.length) 2)}
    (hseq : ValidReconfSeq G.gadgetGraph₁ G.gadgetGraph₂ seq)
    (j : Fin G.edges.length) :
    ∃ e, G.IsPrereqEdge j e ∧ 0 < stepCount seq e := by
  let S : Set (Sym2 (GadgetVertex G.n G.edges.length) × Fin 2) :=
    {(s(.e0 j, .e1 j), 0), (s(.e0 j, .e2 j), 1)}
  have h1 := G.bridge_crossing_edgeGadget1 j
  have h2 := G.bridge_crossing_edgeGadget2 j
  have hbr_init : ∀ e t, (e, t) ∈ S → G.gadgetGraph₁.IsBridge e t := by
    rintro e t (heq | heq)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h1.1
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h2.1
  have h01_in1 : (s(.e0 j, .e1 j), (0 : Fin 2)) ∈ G.gadgetGraph₁.edges :=
    G.mem_edges_gadgetGraph₁.mpr ((G.gadgetEdgePred_iff _ _ _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, by simp⟩)))))
  have h01_not1_1 : (s(.e0 j, .e1 j), (1 : Fin 2)) ∉ G.gadgetGraph₁.edges :=
    fun h => G.not_mem_gadgetGraphWithDone_e01 j 1 (by simp)
      (G.mem_edges_gadgetGraphWithDone.mpr (G.mem_edges_gadgetGraph₁.mp h))
  have h01_not2_0 : (s(.e0 j, .e1 j), (0 : Fin 2)) ∉ G.gadgetGraph₂.edges :=
    fun h => G.not_mem_gadgetGraphWithDone_e01 j 0 (by simp)
      (G.mem_edges_gadgetGraphWithDone.mpr (G.mem_edges_gadgetGraph₂.mp h))
  have hpos_01 : 0 < stepCount seq s(.e0 j, .e1 j) := by
    have hodd : stepCount seq s(.e0 j, .e1 j) % 2 ≠ 0 := by
      intro hev
      exact h01_not2_0 (((mem_zero_iff_iff_stepCount_even hseq _).mpr hev).mp h01_in1)
    omega
  have hex : ∃ e t, (e, t) ∈ S ∧ ∃ i, ∃ hi : i < seq.length, ¬seq[i].IsBridge e t := by
    obtain ⟨i, hi, hnb⟩ := exists_not_isBridge_of_stepCount_pos hseq h01_in1 h01_not1_1 hpos_01
    exact ⟨s(.e0 j, .e1 j), 0, Or.inl rfl, i, hi, hnb⟩
  obtain ⟨u, v, t, e', hS, hne_e, hnotS, hcross, hpos_e', hmult1⟩ :=
    first_nonBridge_step_in_set hseq S hbr_init hex
  have hedge_G1 : (e', (0 : Fin 2)) ∈ G.gadgetGraph₁.edges ∨
      (e', (1 : Fin 2)) ∈ G.gadgetGraph₁.edges := by tauto
  obtain ⟨x, y⟩ := e'
  change s(x, y) ≠ s(u, v) at hne_e
  change 0 < stepCount seq s(x, y) at hpos_e'
  refine ⟨s(x, y), ?_, hpos_e'⟩
  have hpred_G1 : ∃ s : Fin 2, G.gadgetEdgePred ∅ s(x, y) s := by
    rcases hedge_G1 with h0 | h1'
    · exact ⟨0, G.mem_edges_gadgetGraph₁.mp h0⟩
    · exact ⟨1, G.mem_edges_gadgetGraph₁.mp h1'⟩
  rcases hS with heq | heq
  · rcases Prod.mk.inj heq with ⟨he_eq, rfl⟩
    have hcr : G.gadgetGraph₁.IsCrossingEdge (.e0 j) (.e1 j) 0 s(x, y) := by
      rcases Sym2.eq_iff.mp he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcross
      · exact hcross.symm
    rw [h1.2] at hcr
    rcases hpred_G1 with ⟨s, hpred⟩
    rw [G.gadgetEdgePred_iff] at hpred
    rcases hpred with ⟨w, hxy⟩ | ⟨_, w, hact⟩ | ⟨j', hxy⟩ | ⟨j', hxy, _⟩ | ⟨j', hxy, _⟩ |
        ⟨_, w, ht1⟩ | ⟨_, w, ht2⟩ | hsp
    · exfalso; rcases hcr with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hx hy
    · exfalso; rw [G.isActEdge_iff] at hact
      rcases hact with hxy | hxy <;> rcases hcr with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hx hy
    · exfalso; rcases hcr with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hx hy <;> tauto
    · exfalso; rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hcr with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_false,
          GadgetVertex.e1.injEq] at hx hy
      · subst hy; exact hne_e he_eq.symm
      · subst hx; exact hne_e (Sym2.eq_swap.trans he_eq.symm)
    · exfalso; rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hcr with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_false, false_or,
          GadgetVertex.e2.injEq] at hx hy
      · subst hy; exact hnotS (Or.inr rfl)
      · subst hx; exact hnotS (Or.inr (Prod.mk.injEq .. |>.mpr ⟨Sym2.eq_swap, rfl⟩))
    · exfalso; rcases hcr with ⟨_, hy⟩ | ⟨hx, _⟩
      · rcases hy with rfl | rfl
        · exact G.not_trans1_of_e0_or_e1_or_e2 w (Or.inr (Or.inl ⟨j, rfl⟩)) (by rwa [Sym2.eq_swap])
        · exact G.not_trans1_of_e0_or_e1_or_e2 w (Or.inr (Or.inr ⟨j, rfl⟩)) (by rwa [Sym2.eq_swap])
      · rcases hx with rfl | rfl
        · exact G.not_trans1_of_e0_or_e1_or_e2 w (Or.inr (Or.inl ⟨j, rfl⟩)) ht1
        · exact G.not_trans1_of_e0_or_e1_or_e2 w (Or.inr (Or.inr ⟨j, rfl⟩)) ht1
    · rw [G.isTrans2Edge_iff] at ht2
      rcases ht2 with ⟨j', b', _, hxy | hxy⟩
      · exfalso; rcases hcr with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
          rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hx hy
      · rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hcr with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_false, false_or,
            GadgetVertex.e2.injEq] at hx hy
        · subst hx; exact Or.inl ⟨b', rfl⟩
        · subst hy; exact Or.inl ⟨b', Sym2.eq_swap⟩
    · exfalso; rcases hcr with ⟨_, hy⟩ | ⟨hx, _⟩
      · rcases hy with rfl | rfl <;>
          exact G.not_spine_right hsp ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      · rcases hx with rfl | rfl <;>
          exact G.not_spine_left hsp ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  · rcases Prod.mk.inj heq with ⟨he_eq, rfl⟩
    have hcr : G.gadgetGraph₁.IsCrossingEdge (.e0 j) (.e2 j) 1 s(x, y) := by
      rcases Sym2.eq_iff.mp he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcross
      · exact hcross.symm
    rw [h2.2] at hcr
    rcases hpred_G1 with ⟨s, hpred⟩
    rw [G.gadgetEdgePred_iff] at hpred
    rcases hpred with ⟨w, hxy⟩ | ⟨_, w, hact⟩ | ⟨j', hxy⟩ | ⟨j', hxy, _⟩ | ⟨j', hxy, _⟩ |
        ⟨_, w, ht1⟩ | ⟨_, w, ht2⟩ | hsp
    · exfalso; rcases hcr with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hx hy
    · exfalso; rw [G.isActEdge_iff] at hact
      rcases hact with hxy | hxy <;> rcases hcr with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hx hy
    · exfalso; rcases hcr with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hx hy <;> tauto
    · exfalso; rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hcr with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_false, false_or,
          GadgetVertex.e1.injEq] at hx hy
      · subst hy; exact hnotS (Or.inl rfl)
      · subst hx; exact hnotS (Or.inl (Prod.mk.injEq .. |>.mpr ⟨Sym2.eq_swap, rfl⟩))
    · exfalso; rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hcr with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_false,
          GadgetVertex.e2.injEq] at hx hy
      · subst hy; exact hne_e he_eq.symm
      · subst hx; exact hne_e (Sym2.eq_swap.trans he_eq.symm)
    · rcases hcr with ⟨_, hy⟩ | ⟨hx, _⟩
      · rcases hy with rfl | rfl | rfl | rfl
        · exact (G.not_trans1_of_e0_or_e1_or_e2 w (Or.inr (Or.inr ⟨j, rfl⟩))
            (by rwa [Sym2.eq_swap])).elim
        · exact (G.not_trans1_of_e0_or_e1_or_e2 w (Or.inr (Or.inl ⟨j, rfl⟩))
            (by rwa [Sym2.eq_swap])).elim
        · have hw : w = G.endpoint j false := G.trans1_vertex_of_ep' (by rwa [Sym2.eq_swap])
          subst hw; exact Or.inr ⟨false, x, Sym2.eq_swap, ht1⟩
        · have hw : w = G.endpoint j true := G.trans1_vertex_of_ep' (by rwa [Sym2.eq_swap])
          subst hw; exact Or.inr ⟨true, x, Sym2.eq_swap, ht1⟩
      · rcases hx with rfl | rfl | rfl | rfl
        · exact (G.not_trans1_of_e0_or_e1_or_e2 w (Or.inr (Or.inr ⟨j, rfl⟩)) ht1).elim
        · exact (G.not_trans1_of_e0_or_e1_or_e2 w (Or.inr (Or.inl ⟨j, rfl⟩)) ht1).elim
        · have hw : w = G.endpoint j false := G.trans1_vertex_of_ep' ht1
          subst hw; exact Or.inr ⟨false, y, rfl, ht1⟩
        · have hw : w = G.endpoint j true := G.trans1_vertex_of_ep' ht1
          subst hw; exact Or.inr ⟨true, y, rfl, ht1⟩
    · exfalso; rw [G.isTrans2Edge_iff] at ht2
      rcases ht2 with ⟨j', b', _, hxy | hxy⟩
      · rcases hcr with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
          rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hx hy
      · rcases hcr with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
          rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases b' <;> simp_all
    · exfalso; rcases hcr with ⟨_, hy⟩ | ⟨hx, _⟩
      · rcases hy with rfl | rfl | rfl | rfl <;>
          exact G.not_spine_right hsp ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      · rcases hx with rfl | rfl | rfl | rfl <;>
          exact G.not_spine_left hsp ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

/-- If any 1-transition or 2-transition edge of vertex `v` is relabeled in `seq`, then at least
one activation edge of `v` (`{v₁, v₂}` or `{v₂, v₃}`) must be relabeled in `seq`
(`main.tex:457-463`). -/
private theorem exists_act_flipped_of_trans_flipped
    {seq : List (TemporalGraph (GadgetVertex G.n G.edges.length) 2)}
    (hseq : ValidReconfSeq G.gadgetGraph₁ G.gadgetGraph₂ seq)
    (v : Fin G.n) {e₀ : Sym2 (GadgetVertex G.n G.edges.length)}
    (htrans : G.IsTrans1Edge v e₀ ∨ G.IsTrans2Edge v e₀)
    (hpos₀ : 0 < stepCount seq e₀) :
    0 < stepCount seq s(.v1 v, .v2 v) ∨ 0 < stepCount seq s(.v2 v, .v3 v) := by
  let S : Set (Sym2 (GadgetVertex G.n G.edges.length) × Fin 2) :=
    {p | (p.2 = 0 ∧ G.IsTrans1Edge v p.1) ∨ (p.2 = 1 ∧ G.IsTrans2Edge v p.1)}
  have hbr_init : ∀ e t, (e, t) ∈ S → G.gadgetGraph₁.IsBridge e t := by
    rintro e t (⟨rfl, ht1⟩ | ⟨rfl, ht2⟩)
    · rw [G.isTrans1Edge_iff] at ht1
      rcases ht1 with ⟨p, hp, rfl⟩
      obtain ⟨i, hi, h1, h2⟩ := mem_consecPairs_iff.mp hp
      rw [← h1, ← h2]
      exact (G.bridge_crossing_trans1 v hi).1
    · rw [G.isTrans2Edge_iff] at ht2
      rcases ht2 with ⟨j, b, _, rfl | rfl⟩
      · exact (G.bridge_crossing_trans2_ep j b).1
      · exact (G.bridge_crossing_trans2_ep' j b).1
  have hmult₀ := mult_one_of_stepCount_pos hseq hpos₀
  have hex : ∃ e t, (e, t) ∈ S ∧ ∃ i, ∃ hi : i < seq.length, ¬seq[i].IsBridge e t := by
    rcases htrans with ht1 | ht2
    · have hmem : (e₀, (0 : Fin 2)) ∈ G.gadgetGraph₁.edges :=
        G.mem_edges_gadgetGraph₁.mpr ((G.gadgetEdgePred_iff _ _ _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, v, ht1⟩)))))))
      have hnot : (e₀, (1 : Fin 2)) ∉ G.gadgetGraph₁.edges := hmult₀.mp hmem
      obtain ⟨i, hi, hnb⟩ := exists_not_isBridge_of_stepCount_pos hseq hmem hnot hpos₀
      exact ⟨e₀, 0, Or.inl ⟨rfl, ht1⟩, i, hi, hnb⟩
    · have hmem : (e₀, (1 : Fin 2)) ∈ G.gadgetGraph₁.edges :=
        G.mem_edges_gadgetGraph₁.mpr ((G.gadgetEdgePred_iff _ _ _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, v, ht2⟩))))))))
      have hnot : (e₀, (0 : Fin 2)) ∉ G.gadgetGraph₁.edges := fun h0 => hmult₀.mp h0 hmem
      obtain ⟨i, hi, hnb⟩ := exists_not_isBridge_of_stepCount_pos hseq hmem hnot hpos₀
      exact ⟨e₀, 1, Or.inr ⟨rfl, ht2⟩, i, hi, hnb⟩
  obtain ⟨u, w, t, e', hS, hne_e, hnotS, hcross, hpos_e', hmult1⟩ :=
    first_nonBridge_step_in_set hseq S hbr_init hex
  have hedge_G1 : (e', (0 : Fin 2)) ∈ G.gadgetGraph₁.edges ∨
      (e', (1 : Fin 2)) ∈ G.gadgetGraph₁.edges := by tauto
  obtain ⟨x, y⟩ := e'
  change s(x, y) ≠ s(u, w) at hne_e
  change 0 < stepCount seq s(x, y) at hpos_e'
  have hpred_G1 : ∃ s : Fin 2, G.gadgetEdgePred ∅ s(x, y) s := by
    rcases hedge_G1 with h0 | h1'
    · exact ⟨0, G.mem_edges_gadgetGraph₁.mp h0⟩
    · exact ⟨1, G.mem_edges_gadgetGraph₁.mp h1'⟩
  rcases hS with ⟨rfl, ht1_u⟩ | ⟨rfl, ht2_u⟩
  · rw [G.isTrans1Edge_iff] at ht1_u
    rcases ht1_u with ⟨p, hp, he_eq⟩
    obtain ⟨i, hi, h1, h2⟩ := mem_consecPairs_iff.mp hp
    have hcr : G.gadgetGraph₁.IsCrossingEdge
        ((G.pathVerts v)[i]'(by omega)) ((G.pathVerts v)[i + 1]'hi) 0 s(x, y) := by
      rw [h1, h2]
      rcases Sym2.eq_iff.mp he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcross
      · exact hcross.symm
    rw [(G.bridge_crossing_trans1 v hi).2] at hcr
    let R : Set (GadgetVertex G.n G.edges.length) :=
      {z | ∃ r, ∃ hr : r < (G.pathVerts v).length, i + 1 ≤ r ∧ (G.pathVerts v)[r]'hr = z}
    have hnd := G.nodup_pathVerts v
    have hv1_0 : (G.pathVerts v)[0]'(by omega) = .v1 v := G.pathVerts_getElem_zero v (by omega)
    have hR_shape : ∀ z ∈ R, z = .v2 v ∨
        ∃ j' b', G.endpoint j' b' = v ∧ (z = .ep j' b' ∨ z = .ep' j' b') := by
      rintro z ⟨r, hr, hge, rfl⟩
      have hne_v1 : (G.pathVerts v)[r]'hr ≠ .v1 v := fun heq => by
        have := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hv1_0.symm); omega
      exact (G.mem_pathVerts_eq_v2_or_ep (List.getElem_mem hr)).resolve_left hne_v1
    rcases hpred_G1 with ⟨s, hpred⟩
    rw [G.gadgetEdgePred_iff] at hpred
    rcases hpred with ⟨v', hxy⟩ | ⟨_, v', hact⟩ | ⟨j', hxy⟩ | ⟨j', hxy, _⟩ | ⟨j', hxy, _⟩ |
        ⟨_, v', ht1⟩ | ⟨_, v', ht2⟩ | hsp
    · exfalso; rcases hcr with ⟨_, hy⟩ | ⟨hx, _⟩
      · rcases hR_shape y hy with rfl | ⟨_, _, _, rfl | rfl⟩ <;> simp at hxy
      · rcases hR_shape x hx with rfl | ⟨_, _, _, rfl | rfl⟩ <;> simp at hxy
    · rw [G.isActEdge_iff] at hact
      have hv'_eq : v' = v := by
        rcases hact with hxy | hxy <;> rcases hcr with ⟨_, hy⟩ | ⟨hx, _⟩
        · rcases hR_shape y hy with rfl | ⟨_, _, _, rfl | rfl⟩ <;>
            rcases Sym2.eq_iff.mp hxy with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2; rfl
        · rcases hR_shape x hx with rfl | ⟨_, _, _, rfl | rfl⟩ <;>
            rcases Sym2.eq_iff.mp hxy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1; rfl
        · rcases hR_shape y hy with rfl | ⟨_, _, _, rfl | rfl⟩ <;>
            rcases Sym2.eq_iff.mp hxy with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2; rfl
        · rcases hR_shape x hx with rfl | ⟨_, _, _, rfl | rfl⟩ <;>
            rcases Sym2.eq_iff.mp hxy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1; rfl
      subst hv'_eq
      rcases hact with hxy | hxy <;> rw [hxy] at hpos_e'
      · exact Or.inl hpos_e'
      · exact Or.inr hpos_e'
    · exfalso; rcases hcr with ⟨_, hy⟩ | ⟨hx, _⟩
      · rcases hR_shape y hy with rfl | ⟨_, _, _, rfl | rfl⟩ <;> simp at hxy
      · rcases hR_shape x hx with rfl | ⟨_, _, _, rfl | rfl⟩ <;> simp at hxy
    · exfalso; rcases hcr with ⟨_, hy⟩ | ⟨hx, _⟩
      · rcases hR_shape y hy with rfl | ⟨_, _, _, rfl | rfl⟩ <;> simp at hxy
      · rcases hR_shape x hx with rfl | ⟨_, _, _, rfl | rfl⟩ <;> simp at hxy
    · exfalso; rcases hcr with ⟨_, hy⟩ | ⟨hx, _⟩
      · rcases hR_shape y hy with rfl | ⟨_, _, _, rfl | rfl⟩ <;> simp at hxy
      · rcases hR_shape x hx with rfl | ⟨_, _, _, rfl | rfl⟩ <;> simp at hxy
    · exfalso
      have hv'_eq : v' = v := by
        rcases hcr with ⟨_, hy⟩ | ⟨hx, _⟩
        · rcases hR_shape y hy with rfl | ⟨j', b', hend', rfl | rfl⟩
          · exact G.trans1_vertex_of_v2 (by rwa [Sym2.eq_swap])
          · exact (G.trans1_vertex_of_ep (by rwa [Sym2.eq_swap])).trans hend'
          · exact (G.trans1_vertex_of_ep' (by rwa [Sym2.eq_swap])).trans hend'
        · rcases hR_shape x hx with rfl | ⟨j', b', hend', rfl | rfl⟩
          · exact G.trans1_vertex_of_v2 ht1
          · exact (G.trans1_vertex_of_ep ht1).trans hend'
          · exact (G.trans1_vertex_of_ep' ht1).trans hend'
      subst hv'_eq
      rw [G.isTrans1Edge_iff] at ht1
      rcases ht1 with ⟨q, hq, hxy⟩
      obtain ⟨k, hk, hq1, hq2⟩ := mem_consecPairs_iff.mp hq
      rcases hcr with ⟨hx_not, hy_in⟩ | ⟨hx_in, hy_not⟩
      · rcases Sym2.eq_iff.mp hxy with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · have hk_lt : k < i + 1 := by
            by_contra hge; exact hx_not ⟨k, by omega, by omega, hq1.trans h1'.symm⟩
          rcases hy_in with ⟨r, hr, hge, hry⟩
          have hrk : r = k + 1 :=
            (List.Nodup.getElem_inj_iff hnd).mp (hry.trans (h2'.trans hq2.symm))
          have hki : k = i := by omega
          subst hki; exact hne_e (by rw [hxy, ← hq1, ← hq2, h1, h2]; exact he_eq.symm)
        · have hk_lt : k + 1 < i + 1 := by
            by_contra hge; exact hx_not ⟨k + 1, hk, by omega, hq2.trans h1'.symm⟩
          rcases hy_in with ⟨r, hr, hge, hry⟩
          have hrk : r = k := (List.Nodup.getElem_inj_iff hnd).mp (hry.trans (h2'.trans hq1.symm))
          omega
      · rcases Sym2.eq_iff.mp hxy with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · have hk_lt : k + 1 < i + 1 := by
            by_contra hge; exact hy_not ⟨k + 1, hk, by omega, hq2.trans h2'.symm⟩
          rcases hx_in with ⟨r, hr, hge, hrx⟩
          have hrk : r = k := (List.Nodup.getElem_inj_iff hnd).mp (hrx.trans (h1'.trans hq1.symm))
          omega
        · have hk_lt : k < i + 1 := by
            by_contra hge; exact hy_not ⟨k, by omega, by omega, hq1.trans h2'.symm⟩
          rcases hx_in with ⟨r, hr, hge, hrx⟩
          have hrk : r = k + 1 :=
            (List.Nodup.getElem_inj_iff hnd).mp (hrx.trans (h1'.trans hq2.symm))
          have hki : k = i := by omega
          subst hki; exact hne_e (by rw [hxy, ← hq1, ← hq2, h1, h2]; exact he_eq.symm)
    · exfalso; rw [G.isTrans2Edge_iff] at ht2
      rcases ht2 with ⟨j', b', hend', hxy | hxy⟩ <;>
      · have hv'_eq : v' = v := by
          rcases hcr with ⟨_, hy⟩ | ⟨hx, _⟩
          · rcases hR_shape y hy with rfl | ⟨j₂, b₂, hend₂, rfl | rfl⟩ <;>
              rcases Sym2.eq_iff.mp hxy with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
              cases h2; exact hend'.symm.trans hend₂
          · rcases hR_shape x hx with rfl | ⟨j₂, b₂, hend₂, rfl | rfl⟩ <;>
              rcases Sym2.eq_iff.mp hxy with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              cases h1; exact hend'.symm.trans hend₂
        subst hv'_eq
        exact hnotS (Or.inr ⟨rfl, (G.isTrans2Edge_iff _ _).mpr ⟨j', b', hend', by tauto⟩⟩)
    · exfalso; rcases hcr with ⟨_, hy⟩ | ⟨hx, _⟩
      · rcases hR_shape y hy with rfl | ⟨_, _, _, rfl | rfl⟩ <;>
          exact G.not_spine_right hsp ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      · rcases hR_shape x hx with rfl | ⟨_, _, _, rfl | rfl⟩ <;>
          exact G.not_spine_left hsp ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  · exfalso
    rw [G.isTrans2Edge_iff] at ht2_u
    rcases ht2_u with ⟨j, b, hend, he_eq | he_eq⟩
    · have hcr : G.gadgetGraph₁.IsCrossingEdge (.e0 j) (.ep j b) 1 s(x, y) := by
        rcases Sym2.eq_iff.mp he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcross
        · exact hcross.symm
      rw [(G.bridge_crossing_trans2_ep j b).2] at hcr
      rcases hpred_G1 with ⟨s, hpred⟩
      have hor : (∃ v', G.IsTrans1Edge v' s(x, y)) ∨ (∃ v', G.IsTrans2Edge v' s(x, y)) := by
        rcases hcr with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · rcases G.gadgetEdgePred_of_ep_or_ep' (by rwa [Sym2.eq_swap]) (Or.inl ⟨j, b, rfl⟩) with
            ⟨_, v', h⟩ | ⟨_, v', h⟩
          · exact Or.inl ⟨v', by rwa [Sym2.eq_swap]⟩
          · exact Or.inr ⟨v', by rwa [Sym2.eq_swap]⟩
        · rcases G.gadgetEdgePred_of_ep_or_ep' hpred (Or.inl ⟨j, b, rfl⟩) with
            ⟨_, v', h⟩ | ⟨_, v', h⟩
          · exact Or.inl ⟨v', h⟩
          · exact Or.inr ⟨v', h⟩
      rcases hor with ⟨v', ht1⟩ | ⟨_, ht2⟩
      · have hv'_eq : v' = v := by
          rcases hcr with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact (G.trans1_vertex_of_ep (by rwa [Sym2.eq_swap])).trans hend
          · exact (G.trans1_vertex_of_ep ht1).trans hend
        subst hv'_eq; exact hnotS (Or.inl ⟨rfl, ht1⟩)
      · rw [G.isTrans2Edge_iff] at ht2; rcases ht2 with ⟨j', b', _, hxy | hxy⟩
        · rcases hcr with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;>
            rcases Sym2.eq_iff.mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · cases h2; subst h1; exact hne_e he_eq.symm
          · cases h2
          · cases h1
          · cases h1; subst h2; exact hne_e (Sym2.eq_swap.trans he_eq.symm)
        · rcases hcr with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> simp at hxy
    · have hcr : G.gadgetGraph₁.IsCrossingEdge (.e2 j) (.ep' j b) 1 s(x, y) := by
        rcases Sym2.eq_iff.mp he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcross
        · exact hcross.symm
      rw [(G.bridge_crossing_trans2_ep' j b).2] at hcr
      rcases hpred_G1 with ⟨s, hpred⟩
      have hor : (∃ v', G.IsTrans1Edge v' s(x, y)) ∨ (∃ v', G.IsTrans2Edge v' s(x, y)) := by
        rcases hcr with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · rcases G.gadgetEdgePred_of_ep_or_ep' (by rwa [Sym2.eq_swap]) (Or.inr ⟨j, b, rfl⟩) with
            ⟨_, v', h⟩ | ⟨_, v', h⟩
          · exact Or.inl ⟨v', by rwa [Sym2.eq_swap]⟩
          · exact Or.inr ⟨v', by rwa [Sym2.eq_swap]⟩
        · rcases G.gadgetEdgePred_of_ep_or_ep' hpred (Or.inr ⟨j, b, rfl⟩) with
            ⟨_, v', h⟩ | ⟨_, v', h⟩
          · exact Or.inl ⟨v', h⟩
          · exact Or.inr ⟨v', h⟩
      rcases hor with ⟨v', ht1⟩ | ⟨_, ht2⟩
      · have hv'_eq : v' = v := by
          rcases hcr with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact (G.trans1_vertex_of_ep' (by rwa [Sym2.eq_swap])).trans hend
          · exact (G.trans1_vertex_of_ep' ht1).trans hend
        subst hv'_eq; exact hnotS (Or.inl ⟨rfl, ht1⟩)
      · rw [G.isTrans2Edge_iff] at ht2; rcases ht2 with ⟨j', b', _, hxy | hxy⟩
        · rcases hcr with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> simp at hxy
        · rcases hcr with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;>
            rcases Sym2.eq_iff.mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · cases h2; subst h1; exact hne_e he_eq.symm
          · cases h2
          · cases h1
          · cases h1; subst h2; exact hne_e (Sym2.eq_swap.trans he_eq.symm)

/-! ### Reverse Direction (`LCSR ⇒ VC`) and Combined Combinatorial Equivalence -/

/-- **Reverse direction (`LCSR ⇒ VC`, `main.tex:447-468`):**
any valid reconfiguration sequence from `G.gadgetGraph₁` to `G.gadgetGraph₂` of length at most
`2 * k + 4 * G.edges.length` yields a vertex cover `C : Finset (Fin G.n)` of `G` with
`C.card ≤ k`. -/
theorem exists_vertexCover_of_validReconfSeq {k : ℕ}
    {seq : List (TemporalGraph (GadgetVertex G.n G.edges.length) 2)}
    (hseq : ValidReconfSeq G.gadgetGraph₁ G.gadgetGraph₂ seq)
    (hlen : seqLength seq ≤ 2 * k + 4 * G.edges.length) :
    ∃ C : Finset (Fin G.n), C.card ≤ k ∧
      ∀ j : Fin G.edges.length, G.edges[j.val].1 ∈ C ∨ G.edges[j.val].2 ∈ C := by
  classical
  let C : Finset (Fin G.n) := Finset.univ.filter fun v =>
    0 < stepCount seq s(.v1 v, .v2 v) ∨ 0 < stepCount seq s(.v2 v, .v3 v)
  let p : Fin G.edges.length → Sym2 (GadgetVertex G.n G.edges.length) := fun j =>
    Classical.choose (G.exists_prereq_flipped hseq j)
  have hp_spec : ∀ j, G.IsPrereqEdge j (p j) ∧ 0 < stepCount seq (p j) := fun j =>
    Classical.choose_spec (G.exists_prereq_flipped hseq j)
  have hp_inj : Function.Injective p := fun j₁ j₂ h =>
    G.prereq_unique_edge (hp_spec j₁).1 (h ▸ (hp_spec j₂).1)
  let a : Fin G.n → Sym2 (GadgetVertex G.n G.edges.length) := fun v =>
    if 0 < stepCount seq s(.v1 v, .v2 v) then s(.v1 v, .v2 v) else s(.v2 v, .v3 v)
  have ha_isAct : ∀ v, G.IsActEdge v (a v) := fun v => by
    rw [G.isActEdge_iff]
    dsimp only [a]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have ha_inj : Function.Injective a := fun v₁ v₂ h => by
    rcases (G.isActEdge_iff _ _).mp (ha_isAct v₁) with h1 | h1 <;>
      rcases (G.isActEdge_iff _ _).mp (ha_isAct v₂) with h2 | h2 <;> rw [h1, h2] at h
    · simpa using h
    · simp at h
    · simp at h
    · simpa using h
  have hcover : ∀ j : Fin G.edges.length, G.edges[j.val].1 ∈ C ∨ G.edges[j.val].2 ∈ C := by
    intro j
    obtain ⟨hpr, hpos⟩ := hp_spec j
    have hact : ∃ b : Bool,
        0 < stepCount seq s(.v1 (G.endpoint j b), .v2 (G.endpoint j b)) ∨
        0 < stepCount seq s(.v2 (G.endpoint j b), .v3 (G.endpoint j b)) := by
      rcases hpr with ⟨b, heq⟩ | ⟨b, y, _, ht1⟩
      · exact ⟨b, G.exists_act_flipped_of_trans_flipped hseq (G.endpoint j b)
          (Or.inr ((G.isTrans2Edge_iff _ _).mpr ⟨j, b, rfl, Or.inr heq⟩)) hpos⟩
      · exact ⟨b, G.exists_act_flipped_of_trans_flipped hseq (G.endpoint j b)
          (Or.inl ht1) hpos⟩
    rcases hact with ⟨b, hb⟩
    cases b
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩)
  let E_EG1 : Finset (Sym2 (GadgetVertex G.n G.edges.length)) :=
    Finset.univ.image fun j : Fin G.edges.length => s(.e0 j, .e1 j)
  let E_EG2 : Finset (Sym2 (GadgetVertex G.n G.edges.length)) :=
    Finset.univ.image fun j : Fin G.edges.length => s(.e0 j, .e2 j)
  let E_EG := E_EG1 ∪ E_EG2
  let E_P := Finset.univ.image p
  let E_Act := C.image a
  have hdisj_EG12 : Disjoint E_EG1 E_EG2 := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j₂, _, h⟩
    simp at h
  have hcard_EG1 : E_EG1.card = G.edges.length := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
      Finset.card_univ, Fintype.card_fin]
  have hcard_EG2 : E_EG2.card = G.edges.length := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h),
      Finset.card_univ, Fintype.card_fin]
  have hcard_EG : E_EG.card = 2 * G.edges.length := by
    rw [Finset.card_union_of_disjoint hdisj_EG12, hcard_EG1, hcard_EG2]; omega
  have hcard_P : E_P.card = G.edges.length := by
    rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
  have hcard_Act : E_Act.card = C.card := Finset.card_image_of_injective _ ha_inj
  have hge1_EG : ∀ e ∈ E_EG, 1 ≤ stepCount seq e := by
    intro e he
    have hodd : stepCount seq e % 2 ≠ 0 := by
      intro hev
      have hiff := (mem_zero_iff_iff_stepCount_even hseq e).mpr hev
      rcases Finset.mem_union.mp he with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
        have hin1 : (s(.e0 j, .e1 j), (0 : Fin 2)) ∈ G.gadgetGraph₁.edges :=
          G.mem_edges_gadgetGraph₁.mpr ((G.gadgetEdgePred_iff _ _ _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, by simp⟩)))))
        exact G.not_mem_gadgetGraphWithDone_e01 j 0 (by simp)
          (G.mem_edges_gadgetGraphWithDone.mpr (G.mem_edges_gadgetGraph₂.mp (hiff.mp hin1)))
      · rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
        have hin2 : (s(.e0 j, .e2 j), (0 : Fin 2)) ∈ G.gadgetGraph₂.edges :=
          G.mem_edges_gadgetGraph₂.mpr ((G.gadgetEdgePred_iff _ _ _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, by simp⟩))))))
        have hin1 := hiff.mpr hin2
        rw [G.mem_edges_gadgetGraph₁, G.gadgetEdgePred_iff] at hin1
        rcases hin1 with ⟨_, h⟩ | ⟨ht, _⟩ | ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, _, ht⟩ |
            ⟨_, v, ht1⟩ | ⟨ht, _⟩ | hsp
        · simp at h
        · cases ht
        · simp at h
        · simp at h
        · simp at ht
        · exact G.not_trans1_of_e0_or_e1_or_e2 v (Or.inl ⟨j, rfl⟩) ht1
        · cases ht
        · exact G.not_spine_right hsp ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    omega
  have hge2_P : ∀ e ∈ E_P, 2 ≤ stepCount seq e := fun e he => by
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    have hpos := (hp_spec j).2
    have hev : stepCount seq (p j) % 2 = 0 :=
      (mem_zero_iff_iff_stepCount_even hseq (p j)).mp
        (G.gadgetGraph₁_eq_gadgetGraph₂_of_not_edgeGadget fun _ =>
          G.prereq_not_edgeGadget (hp_spec j).1)
    omega
  have hge2_Act : ∀ e ∈ E_Act, 2 ≤ stepCount seq e := fun e he => by
    rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
    have hv_or := (Finset.mem_filter.mp hv).2
    have hpos : 0 < stepCount seq (a v) := by
      dsimp only [a]; split_ifs with h
      · exact h
      · exact hv_or.resolve_left h
    have hev : stepCount seq (a v) % 2 = 0 :=
      (mem_zero_iff_iff_stepCount_even hseq (a v)).mp
        (G.gadgetGraph₁_eq_gadgetGraph₂_of_not_edgeGadget fun _ =>
          G.act_not_edgeGadget (ha_isAct v))
    omega
  have hdisj_EG_P : Disjoint E_EG E_P := Finset.disjoint_left.mpr fun e hEG hP => by
    rcases Finset.mem_image.mp hP with ⟨j, _, rfl⟩
    rcases Finset.mem_union.mp hEG with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩
      exact G.prereq_not_edgeGadget (hp_spec j).1
        ((G.isEdgeGadgetEdge_iff _ _).mpr (Or.inl heq.symm))
    · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
      exact G.prereq_not_edgeGadget (hp_spec j).1
        ((G.isEdgeGadgetEdge_iff _ _).mpr (Or.inr heq.symm))
  have hdisj_EG_Act : Disjoint E_EG E_Act := Finset.disjoint_left.mpr fun e hEG hAct => by
    rcases Finset.mem_image.mp hAct with ⟨v, _, rfl⟩
    rcases Finset.mem_union.mp hEG with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨_, _, heq⟩
      exact G.act_not_edgeGadget (ha_isAct v) ((G.isEdgeGadgetEdge_iff _ _).mpr (Or.inl heq.symm))
    · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
      exact G.act_not_edgeGadget (ha_isAct v) ((G.isEdgeGadgetEdge_iff _ _).mpr (Or.inr heq.symm))
  have hdisj_P_Act : Disjoint E_P E_Act := Finset.disjoint_left.mpr fun e hP hAct => by
    rcases Finset.mem_image.mp hP with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hAct with ⟨v, _, heq⟩
    exact G.prereq_not_act (hp_spec j).1 (heq ▸ ha_isAct v)
  have hsum_EG : 2 * G.edges.length ≤ ∑ e ∈ E_EG, stepCount seq e := by
    calc 2 * G.edges.length = ∑ _e ∈ E_EG, (1 : ℕ) := by simp [hcard_EG]
      _ ≤ ∑ e ∈ E_EG, stepCount seq e := Finset.sum_le_sum hge1_EG
  have hsum_P : 2 * G.edges.length ≤ ∑ e ∈ E_P, stepCount seq e := by
    calc 2 * G.edges.length = ∑ _e ∈ E_P, (2 : ℕ) := by simp [hcard_P, mul_comm]
      _ ≤ ∑ e ∈ E_P, stepCount seq e := Finset.sum_le_sum hge2_P
  have hsum_Act : 2 * C.card ≤ ∑ e ∈ E_Act, stepCount seq e := by
    calc 2 * C.card = ∑ _e ∈ E_Act, (2 : ℕ) := by simp [hcard_Act, mul_comm]
      _ ≤ ∑ e ∈ E_Act, stepCount seq e := Finset.sum_le_sum hge2_Act
  have hsum_total :
      ∑ e ∈ E_EG, stepCount seq e + ∑ e ∈ E_P, stepCount seq e +
        ∑ e ∈ E_Act, stepCount seq e ≤ seqLength seq := by
    rw [← Finset.sum_union hdisj_EG_P,
      ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_EG_Act, hdisj_P_Act⟩),
      ← sum_stepCount_eq_seqLength hseq]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  exact ⟨C, by omega, hcover⟩

/-- **Combinatorial Section 4 equivalence (`main.tex:405-468`):**
`G` has a vertex cover of size at most `k` if and only if `G.gadgetGraph₁` can be reconfigured
into `G.gadgetGraph₂` in at most `2 * k + 4 * G.edges.length` valid steps. -/
theorem exists_vertexCover_iff_exists_reconfSeq_le (k : ℕ) :
    (∃ C : Finset (Fin G.n), C.card ≤ k ∧
      ∀ j : Fin G.edges.length, G.edges[j.val].1 ∈ C ∨ G.edges[j.val].2 ∈ C) ↔
    (∃ seq, ValidReconfSeq G.gadgetGraph₁ G.gadgetGraph₂ seq ∧
      seqLength seq ≤ 2 * k + 4 * G.edges.length) := by
  constructor
  · rintro ⟨C, hcard, hcov⟩
    obtain ⟨seq, hseq, hlen⟩ := G.exists_validReconfSeq_of_vertexCover hcov
    exact ⟨seq, hseq, by omega⟩
  · rintro ⟨seq, hseq, hlen⟩
    exact G.exists_vertexCover_of_validReconfSeq hseq hlen

end NormalizedGraph

end Papers.arxiv_2510_15593
