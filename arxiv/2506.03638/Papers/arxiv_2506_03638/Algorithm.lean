module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, J B Krishnashree,
   Girija Limaye, Meghana Nasre, "Stability Notions for Hospital Residents with Sizes",
   arXiv:2506.03638, https://arxiv.org/abs/2506.03638. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03638.Defs
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Algorithm 1, Generalized Master Lists, Occupancy-Stability, and 3-Approximation

This module formalizes Section 2 (`sec:algorithmic_results`) and the algorithmic main theorems
(Theorems 1, 3, and 5) of Balasundaram, Krishnashree, Limaye, and Nasre, *Stability Notions for
Hospital Residents with Sizes* (`arXiv:2506.03638`).

## Main definitions

* `Papers.arxiv_2506_03638.hrDeferredAcceptance`, `hrRejectionCount`: direct resident-proposing
  deferred acceptance on `Cslib.Algorithms.Lean.StableMatching.ManyToOneInstance` terminating in
  at most `∑ r, (I.resPref r).length` rejection steps (avoiding seat-cloning blowup).
* `Papers.arxiv_2506_03638.algo1Iter`, `Papers.arxiv_2506_03638.algo1`,
  `Papers.arxiv_2506_03638.algo1TotalRejections`: Algorithm 1 (`algo:gener_ML`) running
  Gale–Shapley sequentially on the induced equal-size subgraphs `G_k` with residual capacities
  `q_k(h) = q(h) - O_{M^{(t_{k-1})}}(h)`.
* `Papers.arxiv_2506_03638.decreasingSizePartition`, `occStableMatching`: instantiation of
  Algorithm 1 with agents partitioned by strictly decreasing size.

## Main results

* `Papers.arxiv_2506_03638.prop_disjoint` (`prop:disjoint`): the subgraphs `G_k` are pairwise
  edge-disjoint, and their edge counts sum to `G.numEdges`.
* `Papers.arxiv_2506_03638.prop_match_a_h` (`prop:match_a_h`): `(a, h) ∈ M` iff `(a, h) ∈ M_k`
  for the unique class `k` containing `a`.
* `Papers.arxiv_2506_03638.prop_O_h_mono_incr` (`prop:O_h_mono_incr`): hospital occupancies
  monotonically increase across iterations of Algorithm 1.
* `Papers.arxiv_2506_03638.algo1TotalRejections_le`: Algorithm 1 performs at most `G.numEdges`
  total rejection steps across all phases.
* `Papers.arxiv_2506_03638.theorem_gen_master_list` (`thm:gen_master_list`): under a
  generalized master list on agents, Algorithm 1 computes a stable matching in at most
  `G.numEdges` rejection steps (plus the three bulleted special cases in Section 1.2).
* `Papers.arxiv_2506_03638.theorem_occ_stable_existence` (`thm:occ_stable_existence`): every
  HRS instance admits an occupancy-stable matching, computed by Algorithm 1 in at most
  `G.numEdges` rejection steps.
* `Papers.arxiv_2506_03638.theorem_occ_stable_approx` (`thm:occ_stable_approx`): Algorithm 1
  with decreasing sizes yields an occupancy-stable matching with total occupancy at least `1/3`
  of any feasible (in particular, any maximum-occupancy occupancy-stable) matching.
-/

public section

namespace Papers.arxiv_2506_03638

open Cslib.Algorithms.Lean.StableMatching

/-! ### Direct Hospital–Residents Deferred Acceptance with Linear Rejection Bound -/

section DirectHR

variable {m n : ℕ} (I : ManyToOneInstance m n)

/-- Hospital proposed to by resident `r` in rejection-count state `s`. -/
@[expose] def hrTarget (s : Fin m → ℕ) (r : Fin m) : Option (Fin n) :=
  (I.resPref r)[s r]?

/-- Residents currently proposing to `h` that `h` finds acceptable and strictly prefers over `r`. -/
@[expose] def hrBetterProposers (s : Fin m → ℕ) (h : Fin n) (r : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun q =>
    hrTarget I s q = some h ∧ q ∈ I.hospPref h ∧ I.hospRank h q < I.hospRank h r

/-- Hospital `h` turns resident `r` down in state `s` when `r` is unacceptable to `h` or at least
`I.quota h` strictly better acceptable residents currently propose to `h`. -/
@[expose] def HRTurnsDown (s : Fin m → ℕ) (h : Fin n) (r : Fin m) : Prop :=
  r ∉ I.hospPref h ∨ I.quota h ≤ (hrBetterProposers I s h r).card

instance instDecidableHRTurnsDown (s : Fin m → ℕ) (h : Fin n) (r : Fin m) :
    Decidable (HRTurnsDown I s h r) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Resident `r` is rejected in state `s` when its current proposal target turns it down. -/
@[expose] def HRRejected (s : Fin m → ℕ) (r : Fin m) : Prop :=
  ∃ h, hrTarget I s r = some h ∧ HRTurnsDown I s h r

instance instDecidableHRRejected (s : Fin m → ℕ) (r : Fin m) :
    Decidable (HRRejected I s r) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- One step of direct HR deferred acceptance: advance the first rejected resident to its next
choice; leave a state with no rejected residents fixed. -/
@[expose] def hrStep (s : Fin m → ℕ) : Fin m → ℕ :=
  match (List.finRange m).find? (fun r => decide (HRRejected I s r)) with
  | some r => Function.update s r (s r + 1)
  | none => s

/-- Total preference-list length `∑ r, (I.resPref r).length` of a `ManyToOneInstance`. -/
@[expose] def hrTotalLength : ℕ :=
  ∑ r : Fin m, (I.resPref r).length

/-- State after `k` steps of direct HR deferred acceptance. -/
@[expose] def hrRun (k : ℕ) : Fin m → ℕ :=
  (hrStep I)^[k] (fun _ => 0)

/-- Final rejection-count state after `hrTotalLength I` steps. -/
@[expose] def hrFinalState : Fin m → ℕ :=
  hrRun I (hrTotalLength I)

/-- Total number of rejections executed by direct HR deferred acceptance. -/
@[expose] def hrRejectionCount : ℕ :=
  ∑ r : Fin m, hrFinalState I r

/-- Output matching of direct resident-proposing HR deferred acceptance. -/
@[expose] def hrDeferredAcceptance : ManyToOneMatching m n :=
  ⟨fun r => hrTarget I (hrFinalState I) r⟩

private theorem hrStep_cases (s : Fin m → ℕ) :
    (hrStep I s = s ∧ ∀ r, ¬ HRRejected I s r) ∨
      ∃ r, HRRejected I s r ∧ hrStep I s = Function.update s r (s r + 1) := by
  unfold hrStep
  split
  next r hr =>
    exact Or.inr ⟨r, by simpa using List.find?_some hr, rfl⟩
  next hnone =>
    exact Or.inl ⟨rfl, fun r => by simpa using List.find?_eq_none.1 hnone r (List.mem_finRange r)⟩

private structure HRInv (s : Fin m → ℕ) : Prop where
  le_length : ∀ r, s r ≤ (I.resPref r).length
  passed_turnedDown : ∀ r j, j < s r →
    match (I.resPref r)[j]? with
    | some h => HRTurnsDown I s h r
    | none => True

private theorem hrInv_zero : HRInv I (fun _ => 0) :=
  ⟨fun _ => Nat.zero_le _, fun _ _ hj => nomatch hj⟩

private theorem hrTurnsDown_update {s : Fin m → ℕ} {p : Fin m} (hp : HRRejected I s p)
    {h : Fin n} {r : Fin m} (htd : HRTurnsDown I s h r) :
    HRTurnsDown I (Function.update s p (s p + 1)) h r := by
  rcases htd with hnot | hcard
  · exact Or.inl hnot
  · right
    rcases hp with ⟨h₀, hp_tgt, hp_td⟩
    let s' := Function.update s p (s p + 1)
    by_cases hp_mem : p ∈ hrBetterProposers I s h r
    · -- `p` was strictly better than `r` at `h`, so `h = h₀` and `p ∈ I.hospPref h₀`.
      simp only [hrBetterProposers, Finset.mem_filter, Finset.mem_univ, true_and] at hp_mem
      obtain ⟨hp_tgt_h, hp_acc, hp_lt⟩ := hp_mem
      have hh : h₀ = h := Option.some.inj (hp_tgt.symm.trans hp_tgt_h)
      subst hh
      rcases hp_td with hp_not | hp_card
      · exact absurd hp_acc hp_not
      · refine hp_card.trans (Finset.card_le_card ?_)
        intro q hq
        simp only [hrBetterProposers, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        have hqp : q ≠ p := fun hEq => lt_irrefl _ (hEq ▸ hq.2.2)
        refine ⟨?_, hq.2.1, lt_trans hq.2.2 hp_lt⟩
        simpa [hrTarget, s', Function.update_of_ne hqp] using hq.1
    · refine hcard.trans (Finset.card_le_card ?_)
      intro q hq
      have hqp : q ≠ p := fun hEq => hp_mem (hEq ▸ hq)
      simp only [hrBetterProposers, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨by simpa [hrTarget, s', Function.update_of_ne hqp] using hq.1, hq.2.1, hq.2.2⟩

private theorem hrInv_step {s : Fin m → ℕ} (hinv : HRInv I s) : HRInv I (hrStep I s) := by
  rcases hrStep_cases I s with ⟨heq, _⟩ | ⟨p, hp, heq⟩
  · rw [heq]; exact hinv
  · rw [heq]
    rcases hp with ⟨h₀, hp_tgt, hp_td⟩
    have hp_lt : s p < (I.resPref p).length := by
      unfold hrTarget at hp_tgt
      exact (List.getElem?_eq_some_iff.1 hp_tgt).1
    refine ⟨?_, ?_⟩
    · intro r
      by_cases hrp : r = p
      · subst hrp
        simp only [Function.update_self]
        omega
      · simp only [Function.update_of_ne hrp]
        exact hinv.le_length r
    · intro r j hj
      by_cases hrp : r = p
      · subst hrp
        simp only [Function.update_self] at hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | rfl
        · have hprev := hinv.passed_turnedDown r j hlt
          cases hopt : (I.resPref r)[j]? with
          | none => trivial
          | some h =>
            rw [hopt] at hprev
            exact hrTurnsDown_update I ⟨h₀, hp_tgt, hp_td⟩ hprev
        · change match hrTarget I s r with | some h => _ | none => True
          rw [hp_tgt]
          exact hrTurnsDown_update I ⟨h₀, hp_tgt, hp_td⟩ hp_td
      · simp only [Function.update_of_ne hrp] at hj
        have hprev := hinv.passed_turnedDown r j hj
        cases hopt : (I.resPref r)[j]? with
        | none => trivial
        | some h =>
          rw [hopt] at hprev
          exact hrTurnsDown_update I ⟨h₀, hp_tgt, hp_td⟩ hprev

private theorem hrRun_succ (k : ℕ) : hrRun I (k + 1) = hrStep I (hrRun I k) :=
  Function.iterate_succ_apply' (hrStep I) k (fun _ => 0)

private theorem hrInv_run (k : ℕ) : HRInv I (hrRun I k) := by
  induction k with
  | zero => exact hrInv_zero I
  | succ k ih =>
    rw [hrRun_succ]
    exact hrInv_step I ih

private theorem sum_hrRun_eq_or_fixed (k : ℕ) :
    (∀ r, ¬ HRRejected I (hrRun I k) r) ∨ ∑ r : Fin m, hrRun I k r = k := by
  induction k with
  | zero => exact Or.inr (by simp [hrRun])
  | succ k ih =>
    rcases ih with hno | hsum
    · left
      have hfix : hrStep I (hrRun I k) = hrRun I k := by
        rcases hrStep_cases I (hrRun I k) with ⟨heq, _⟩ | ⟨r, hr, _⟩
        · exact heq
        · exact absurd hr (hno r)
      rw [hrRun_succ, hfix]
      exact hno
    · rcases hrStep_cases I (hrRun I k) with ⟨heq, hno⟩ | ⟨p, _, heq⟩
      · left
        rw [hrRun_succ, heq]
        exact hno
      · right
        rw [hrRun_succ, heq]
        have hupd :
            ∑ r : Fin m, Function.update (hrRun I k) p (hrRun I k p + 1) r =
              (∑ r : Fin m, hrRun I k r) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
            ← Finset.add_sum_erase _ (hrRun I k) (Finset.mem_univ p)]
          simp only [Function.update_self]
          have hrest :
              ∑ r ∈ Finset.univ.erase p, Function.update (hrRun I k) p (hrRun I k p + 1) r =
                ∑ r ∈ Finset.univ.erase p, hrRun I k r := by
            refine Finset.sum_congr rfl fun r hr => ?_
            exact Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _
          rw [hrest]
          omega
        rw [hupd, hsum]

private theorem not_hrRejected_finalState (r : Fin m) :
    ¬ HRRejected I (hrFinalState I) r := by
  rcases sum_hrRun_eq_or_fixed I (hrTotalLength I) with hno | hsum
  · exact hno r
  · have hinv := hrInv_run I (hrTotalLength I)
    have hle : ∀ x : Fin m, hrFinalState I x ≤ (I.resPref x).length := hinv.le_length
    have hall : ∀ x : Fin m, hrFinalState I x = (I.resPref x).length := by
      intro x
      by_contra hne
      have hlt : hrFinalState I x < (I.resPref x).length := lt_of_le_of_ne (hle x) hne
      have hsumlt : ∑ y : Fin m, hrFinalState I y < hrTotalLength I :=
        Finset.sum_lt_sum (fun y _ => hle y) ⟨x, Finset.mem_univ x, hlt⟩
      exact (ne_of_lt hsumlt) hsum
    rintro ⟨h, htgt, _⟩
    unfold hrTarget at htgt
    rw [hall r] at htgt
    simp at htgt

/-- Direct HR deferred acceptance executes at most `∑ r, (I.resPref r).length` rejection steps. -/
theorem hrRejectionCount_le : hrRejectionCount I ≤ hrTotalLength I := by
  have hinv := hrInv_run I (hrTotalLength I)
  exact Finset.sum_le_sum fun r _ => hinv.le_length r

private theorem idxOf_getElem_le_self {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length), l.idxOf l[i] ≤ i
  | [], _, hi => nomatch hi
  | x :: xs, 0, _ => by simp
  | x :: xs, i + 1, hi => by
    have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
    simp only [List.getElem_cons_succ]
    by_cases h : x = xs[i]'hi'
    · rw [← h, List.idxOf_cons_self]
      exact Nat.zero_le _
    · rw [List.idxOf_cons_ne _ h]
      exact Nat.succ_le_succ (idxOf_getElem_le_self xs i hi')

/-- Direct HR deferred acceptance produces a stable matching. -/
theorem isStable_hrDeferredAcceptance :
    I.IsStable (hrDeferredAcceptance I) := by
  have hinv := hrInv_run I (hrTotalLength I)
  have hno := not_hrRejected_finalState I
  let M := hrDeferredAcceptance I
  have hIR : I.IsIndividuallyRational M := by
    intro r h heq
    have hmem_res : h ∈ I.resPref r := by
      have hget : (I.resPref r)[hrFinalState I r]? = some h := heq
      exact List.mem_of_getElem? hget
    have hmem_hosp : r ∈ I.hospPref h := by
      by_contra hnot
      exact hno r ⟨h, heq, Or.inl hnot⟩
    exact ⟨hmem_res, hmem_hosp⟩
  have hfeas : I.IsFeasible M := by
    intro h
    by_contra hgt
    push Not at hgt
    have hne : (M.residents h).Nonempty :=
      Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hgt)
    obtain ⟨rw, hrw_mem, hrw_max⟩ :=
      Finset.exists_max_image (M.residents h) (fun r => I.hospRank h r) hne
    have hsub : (M.residents h).erase rw ⊆ hrBetterProposers I (hrFinalState I) h rw := by
      intro q hq
      have hq_ne : q ≠ rw := Finset.ne_of_mem_erase hq
      have hq_res : q ∈ M.residents h := Finset.mem_of_mem_erase hq
      have hq_eq : hrTarget I (hrFinalState I) q = some h :=
        (ManyToOneMatching.mem_residents).1 hq_res
      have hq_acc : q ∈ I.hospPref h := (hIR q h hq_eq).2
      have hle_rank : I.hospRank h q ≤ I.hospRank h rw := hrw_max q hq_res
      have hne_rank : I.hospRank h q ≠ I.hospRank h rw := by
        intro heq_rank
        exact hq_ne ((List.idxOf_inj hq_acc).1 heq_rank)
      simp only [hrBetterProposers, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hq_eq, hq_acc, lt_of_le_of_ne hle_rank hne_rank⟩
    have hcard_le : I.quota h ≤ (hrBetterProposers I (hrFinalState I) h rw).card := by
      have h1 : I.quota h ≤ ((M.residents h).erase rw).card := by
        rw [Finset.card_erase_of_mem hrw_mem]
        omega
      exact h1.trans (Finset.card_le_card hsub)
    have hrw_eq : hrTarget I (hrFinalState I) rw = some h :=
      (ManyToOneMatching.mem_residents).1 hrw_mem
    exact hno rw ⟨h, hrw_eq, Or.inr hcard_le⟩
  refine ⟨hfeas, hIR, fun r h ⟨hpref, hacc, hcond⟩ => ?_⟩
  have hmem_res : h ∈ I.resPref r :=
    (I.resRank_some_lt_none_iff r h).1 (lt_of_lt_of_le hpref (I.resRank_le_resRank_none r _))
  have hj_lt : (I.resPref r).idxOf h < hrFinalState I r := by
    cases hopt : hrTarget I (hrFinalState I) r with
    | none =>
      have hge : (I.resPref r).length ≤ hrFinalState I r := by
        unfold hrTarget at hopt
        exact List.getElem?_eq_none_iff.1 hopt
      exact lt_of_lt_of_le (List.idxOf_lt_length_iff.2 hmem_res) hge
    | some h' =>
      have hlt_idx : (I.resPref r).idxOf h < (I.resPref r).idxOf h' := by
        simpa [M, hrDeferredAcceptance, hopt] using hpref
      have hidx_le : (I.resPref r).idxOf h' ≤ hrFinalState I r := by
        have hget : (I.resPref r)[hrFinalState I r]? = some h' := hopt
        obtain ⟨hlt_s, heq_elem⟩ := List.getElem?_eq_some_iff.1 hget
        rw [← heq_elem]
        exact idxOf_getElem_le_self (I.resPref r) (hrFinalState I r) hlt_s
      exact lt_of_lt_of_le hlt_idx hidx_le
  have htd := hinv.passed_turnedDown r ((I.resPref r).idxOf h) hj_lt
  have hget_h : (I.resPref r)[(I.resPref r).idxOf h]? = some h := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hmem_res)]
    simp [List.getElem_idxOf]
  rw [hget_h] at htd
  change HRTurnsDown I (hrFinalState I) h r at htd
  rcases htd with hnot | hcard
  · exact hnot hacc
  · have hbp_sub : hrBetterProposers I (hrFinalState I) h r ⊆ M.residents h := by
      intro q hq
      simp only [hrBetterProposers, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact (ManyToOneMatching.mem_residents).2 hq.1
    rcases hcond with hfree | ⟨r', hr', hlt_r⟩
    · have hle : I.quota h ≤ (M.residents h).card := hcard.trans (Finset.card_le_card hbp_sub)
      exact absurd hfree (not_lt.2 hle)
    · have hr'_not : r' ∉ hrBetterProposers I (hrFinalState I) h r := by
        simp only [hrBetterProposers, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro _ _ hlt_q
        exact lt_asymm hlt_r hlt_q
      have hsub_ins : insert r' (hrBetterProposers I (hrFinalState I) h r) ⊆ M.residents h :=
        Finset.insert_subset hr' hbp_sub
      have hcard_ins : I.quota h + 1 ≤ (M.residents h).card := by
        have h1 := Finset.card_le_card hsub_ins
        rw [Finset.card_insert_of_notMem hr'_not] at h1
        omega
      have hfeas_h : (M.residents h).card ≤ I.quota h := hfeas h
      omega

end DirectHR

/-! ### Algorithm 1 (`algo:gener_ML`) and Propositions 1–3 -/

section Algorithm1

variable {m n f : ℕ} (G : HRSInstance m n) (P : OrderedUniformPartition G f)

/-- Common positive size of all agents in partition class `k` (or `1` if the class is empty). -/
@[expose] def partSize (k : Fin f) : ℕ :=
  match (List.finRange m).find? (fun a => decide (P.part a = k)) with
  | some a => G.agentSize a
  | none => 1

/-- `partSize` is always strictly positive. -/
theorem partSize_pos (k : Fin f) : 0 < partSize G P k := by
  unfold partSize
  split
  next a _ => exact G.agentSize_pos a
  next => exact Nat.zero_lt_one

/-- For every agent `a`, `partSize G P (P.part a) = G.agentSize a`. -/
theorem partSize_eq_agentSize (a : Fin m) : partSize G P (P.part a) = G.agentSize a := by
  unfold partSize
  split
  next a' ha' =>
    have hpart : P.part a' = P.part a := by simpa using List.find?_some ha'
    exact P.uniform_size a' a hpart
  next hnone =>
    exfalso
    have := List.find?_eq_none.1 hnone a (List.mem_finRange a)
    simp at this

/-- Induced HR subgraph `G_k` on class `A_{t_k}` and all hospitals `H`, with integer unit-slot
quotas `⌊remCap h / s_k⌋` corresponding to residual hospital capacity `remCap h` (`main.tex:266`).
Agents outside `A_{t_k}` have empty preference lists so they remain unmatched in `G_k`. -/
@[expose] def algo1Subgraph (k : Fin f) (remCap : Fin n → ℕ) : ManyToOneInstance m n where
  resPref a := if P.part a = k then G.agentPref a else []
  hospPref h := (G.hospPref h).filter (fun a => decide (P.part a = k))
  quota h := remCap h / partSize G P k

/-- Hospital preference lists in `algo1Subgraph` have no duplicates. -/
theorem algo1Subgraph_hospPref_nodup (k : Fin f) (remCap : Fin n → ℕ) (h : Fin n) :
    ((algo1Subgraph G P k remCap).hospPref h).Nodup :=
  (G.hospPref_nodup h).filter _

/-- Edge set `E(G_k)` of subgraph `G_k` as a `Finset (Fin m × Fin n)`. -/
@[expose] def algo1SubgraphEdges (k : Fin f) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun e => P.part e.1 = k ∧ e.2 ∈ G.agentPref e.1

/-- **Proposition 1 (`prop:disjoint`, `main.tex:290`)**: The subgraphs `G_k` are pairwise
edge-disjoint. -/
theorem prop_disjoint {k₁ k₂ : Fin f} (hne : k₁ ≠ k₂) :
    Disjoint (algo1SubgraphEdges G P k₁) (algo1SubgraphEdges G P k₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  simp only [algo1SubgraphEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
  exact hne (he₁.1.symm.trans he₂.1)

/-- The edge count of `algo1Subgraph G P k remCap` equals `∑_{a ∈ A_{t_k}} |N(a)|`. -/
theorem hrTotalLength_algo1Subgraph (k : Fin f) (remCap : Fin n → ℕ) :
    hrTotalLength (algo1Subgraph G P k remCap) =
      ∑ a : Fin m, if P.part a = k then (G.agentPref a).length else 0 := by
  unfold hrTotalLength algo1Subgraph
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : P.part a = k <;> simp [h]

/-- Summing edge counts across all subgraphs `G_k` recovers the total edge count `m = |E(G)|`. -/
theorem sum_hrTotalLength_algo1Subgraph (remCap : Fin f → Fin n → ℕ) :
    ∑ k : Fin f, hrTotalLength (algo1Subgraph G P k (remCap k)) = G.numEdges := by
  simp_rw [hrTotalLength_algo1Subgraph]
  rw [Finset.sum_comm, G.numEdges_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

/-- Merge a matching `M_prev` (on classes `< k`) with a stage matching `M_k` (on class `k`). -/
@[expose] def mergeStageMatching (k : Fin f) (M_prev M_k : HRSMatching m n) : HRSMatching m n :=
  ⟨fun a => if P.part a = k then M_k.hospital a else M_prev.hospital a⟩

/-- Cumulative matching `M^{(t_r)}` after `r` iterations of Algorithm 1 (`algo:gener_ML`),
parametrized by any HR stable matching solver `solveHR`. -/
@[expose] def algo1IterWith (solveHR : ManyToOneInstance m n → ManyToOneMatching m n) :
    (r : ℕ) → r ≤ f → HRSMatching m n
  | 0, _ => HRSInstance.emptyMatching
  | r + 1, hr =>
    let M_prev := algo1IterWith solveHR r (Nat.le_of_succ_le hr)
    let k : Fin f := ⟨r, hr⟩
    let remCap : Fin n → ℕ := fun h => G.hospCap h - G.occupancy M_prev h
    let M_k := solveHR (algo1Subgraph G P k remCap)
    mergeStageMatching G P k M_prev M_k

/-- Residual capacity `q_k(h) = q(h) - O_{M^{(t_{k-1})}}(h)` entering stage `k` of Algorithm 1. -/
@[expose] def algo1RemCapWith (solveHR : ManyToOneInstance m n → ManyToOneMatching m n)
    (k : Fin f) (h : Fin n) : ℕ :=
  G.hospCap h - G.occupancy (algo1IterWith G P solveHR k.val (Nat.le_of_lt k.isLt)) h

/-- Stage matching `M_k` computed on `G_k` in iteration `k` of Algorithm 1. -/
@[expose] def algo1StageWith (solveHR : ManyToOneInstance m n → ManyToOneMatching m n)
    (k : Fin f) : HRSMatching m n :=
  solveHR (algo1Subgraph G P k (algo1RemCapWith G P solveHR k))

/-- Output matching `M = M^{(t_f)}` of Algorithm 1 (`algo:gener_ML`) using direct HR deferred
acceptance (`hrDeferredAcceptance`). -/
@[expose] def algo1 : HRSMatching m n :=
  algo1IterWith G P hrDeferredAcceptance f (le_refl f)

/-- Output matching of Algorithm 1 using upstream `ManyToOneInstance.deferredAcceptance`. -/
@[expose] def algo1Upstream : HRSMatching m n :=
  algo1IterWith G P ManyToOneInstance.deferredAcceptance f (le_refl f)

/-- Total number of Gale–Shapley rejection steps executed across all iterations of Algorithm 1. -/
@[expose] def algo1TotalRejections : ℕ :=
  ∑ k : Fin f,
    hrRejectionCount (algo1Subgraph G P k (algo1RemCapWith G P hrDeferredAcceptance k))

/-- Algorithm 1 executes at most `m = |E(G)|` total rejection steps across all phases
(`main.tex:302`). -/
theorem algo1TotalRejections_le : algo1TotalRejections G P ≤ G.numEdges := by
  calc algo1TotalRejections G P
      ≤ ∑ k : Fin f,
          hrTotalLength (algo1Subgraph G P k (algo1RemCapWith G P hrDeferredAcceptance k)) :=
        Finset.sum_le_sum fun k _ => hrRejectionCount_le _
    _ = G.numEdges := sum_hrTotalLength_algo1Subgraph G P _

/-- In `M^{(r)}`, any agent with class index `≥ r` is unmatched. -/
theorem algo1IterWith_eq_none_of_le (solveHR : ManyToOneInstance m n → ManyToOneMatching m n)
    (r : ℕ) (hr : r ≤ f) {a : Fin m} (ha : r ≤ (P.part a).val) :
    (algo1IterWith G P solveHR r hr).hospital a = none := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [algo1IterWith, mergeStageMatching]
    have hne : P.part a ≠ ⟨r, hr⟩ := fun heq => by
      have : (P.part a).val = r := congrArg Fin.val heq
      omega
    simp only [hne, ↓reduceIte]
    exact ih (Nat.le_of_succ_le hr) (Nat.le_of_succ_le ha)

/-- For any `r ≤ f` and agent `a` with `(P.part a).val < r`, `M^{(r)}(a) = M_{part a}(a)`. -/
theorem algo1IterWith_eq_stage_of_lt (solveHR : ManyToOneInstance m n → ManyToOneMatching m n)
    (r : ℕ) (hr : r ≤ f) {a : Fin m} (ha : (P.part a).val < r) :
    (algo1IterWith G P solveHR r hr).hospital a =
      (algo1StageWith G P solveHR (P.part a)).hospital a := by
  induction r with
  | zero => exact nomatch ha
  | succ r ih =>
    simp only [algo1IterWith, mergeStageMatching]
    by_cases heq : P.part a = ⟨r, hr⟩
    · simp only [heq, ↓reduceIte]
      rfl
    · simp only [heq, ↓reduceIte]
      have hne_val : (P.part a).val ≠ r := fun hv => heq (Fin.ext hv)
      exact ih (Nat.le_of_succ_le hr) (by omega)

/-- **Proposition 2 (`prop:match_a_h`, `main.tex:294`)**: In the output matching `M = M^{(t_f)}`,
an edge `(a, h)` lies in `M` iff `(a, h) ∈ M_k` where `a ∈ A_{t_k}`. -/
theorem prop_match_a_h (solveHR : ManyToOneInstance m n → ManyToOneMatching m n)
    (a : Fin m) (h : Fin n) :
    (algo1IterWith G P solveHR f (le_refl f)).hospital a = some h ↔
      (algo1StageWith G P solveHR (P.part a)).hospital a = some h := by
  rw [algo1IterWith_eq_stage_of_lt G P solveHR f (le_refl f) (P.part a).isLt]

/-- The residents assigned to `h` at iteration `r` are a subset of those assigned at iteration
`r' ≥ r`. -/
theorem algo1IterWith_residents_subset (solveHR : ManyToOneInstance m n → ManyToOneMatching m n)
    {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ f) (h : Fin n) :
    (algo1IterWith G P solveHR p (hpq.trans hq)).residents h ⊆
      (algo1IterWith G P solveHR q hq).residents h := by
  intro a ha
  rw [ManyToOneMatching.mem_residents] at ha ⊢
  by_cases hlt : (P.part a).val < p
  · rw [algo1IterWith_eq_stage_of_lt G P solveHR p (hpq.trans hq) hlt] at ha
    rw [algo1IterWith_eq_stage_of_lt G P solveHR q hq (lt_of_lt_of_le hlt hpq)]
    exact ha
  · have hnone := algo1IterWith_eq_none_of_le G P solveHR p (hpq.trans hq) (Nat.le_of_not_lt hlt)
    rw [hnone] at ha
    exact nomatch ha

/-- **Proposition 3 (`prop:O_h_mono_incr`, `main.tex:298`)**: For every hospital `h`, the
occupancy of `h` monotonically increases during the execution of Algorithm 1. -/
theorem prop_O_h_mono_incr (solveHR : ManyToOneInstance m n → ManyToOneMatching m n)
    {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ f) (h : Fin n) :
    G.occupancy (algo1IterWith G P solveHR p (hpq.trans hq)) h ≤
      G.occupancy (algo1IterWith G P solveHR q hq) h :=
  Finset.sum_le_sum_of_subset (algo1IterWith_residents_subset G P solveHR hpq hq h)

/-- Decomposition of residents of `h` after step `r + 1` into previous residents and stage-`r`
residents (disjoint union). -/
theorem algo1IterWith_residents_succ (solveHR : ManyToOneInstance m n → ManyToOneMatching m n)
    (hsolve : ∀ I : ManyToOneInstance m n, (∀ h, (I.hospPref h).Nodup) → I.IsStable (solveHR I))
    (r : ℕ) (hr : r < f) (h : Fin n) :
    (algo1IterWith G P solveHR (r + 1) hr).residents h =
      (algo1IterWith G P solveHR r (Nat.le_of_lt hr)).residents h ∪
        (algo1StageWith G P solveHR ⟨r, hr⟩).residents h := by
  have hst := hsolve _ (algo1Subgraph_hospPref_nodup G P ⟨r, hr⟩
    (algo1RemCapWith G P solveHR ⟨r, hr⟩))
  ext a
  simp only [ManyToOneMatching.mem_residents, Finset.mem_union]
  simp only [algo1IterWith, mergeStageMatching]
  by_cases heq : P.part a = ⟨r, hr⟩
  · simp only [heq, ↓reduceIte]
    have hprev_none : (algo1IterWith G P solveHR r (Nat.le_of_lt hr)).hospital a = none :=
      algo1IterWith_eq_none_of_le G P solveHR r (Nat.le_of_lt hr) (by rw [heq])
    rw [hprev_none]
    simp only [reduceCtorEq, false_or]
    rfl
  · simp only [heq, ↓reduceIte]
    have hstage_none : (algo1StageWith G P solveHR ⟨r, hr⟩).hospital a = none := by
      cases hopt : (algo1StageWith G P solveHR ⟨r, hr⟩).hospital a with
      | none => rfl
      | some h' =>
        have hmem := (hst.2.1 a h' hopt).1
        simp [algo1Subgraph, heq] at hmem
    rw [hstage_none]
    simp

/-- Previous-stage and current-stage resident sets of `h` are disjoint. -/
theorem algo1IterWith_residents_disjoint (solveHR : ManyToOneInstance m n → ManyToOneMatching m n)
    (hsolve : ∀ I : ManyToOneInstance m n, (∀ h, (I.hospPref h).Nodup) → I.IsStable (solveHR I))
    (r : ℕ) (hr : r < f) (h : Fin n) :
    Disjoint ((algo1IterWith G P solveHR r (Nat.le_of_lt hr)).residents h)
      ((algo1StageWith G P solveHR ⟨r, hr⟩).residents h) := by
  have hst := hsolve _ (algo1Subgraph_hospPref_nodup G P ⟨r, hr⟩
    (algo1RemCapWith G P solveHR ⟨r, hr⟩))
  rw [Finset.disjoint_left]
  intro a ha_prev ha_cur
  rw [ManyToOneMatching.mem_residents] at ha_prev ha_cur
  have hmem := (hst.2.1 a h ha_cur).1
  by_cases heq : P.part a = ⟨r, hr⟩
  · have hnone := algo1IterWith_eq_none_of_le G P solveHR r (Nat.le_of_lt hr) (by rw [heq])
    rw [hnone] at ha_prev
    exact nomatch ha_prev
  · simp [algo1Subgraph, heq] at hmem

/-- Occupancy update equation: `O_{M^{(r+1)}}(h) = O_{M^{(r)}}(h) + |M_r(h)| * s_r`. -/
theorem algo1IterWith_occupancy_succ (solveHR : ManyToOneInstance m n → ManyToOneMatching m n)
    (hsolve : ∀ I : ManyToOneInstance m n, (∀ h, (I.hospPref h).Nodup) → I.IsStable (solveHR I))
    (r : ℕ) (hr : r < f) (h : Fin n) :
    G.occupancy (algo1IterWith G P solveHR (r + 1) hr) h =
      G.occupancy (algo1IterWith G P solveHR r (Nat.le_of_lt hr)) h +
        ((algo1StageWith G P solveHR ⟨r, hr⟩).residents h).card * partSize G P ⟨r, hr⟩ := by
  have hst := hsolve _ (algo1Subgraph_hospPref_nodup G P ⟨r, hr⟩
    (algo1RemCapWith G P solveHR ⟨r, hr⟩))
  rw [G.occupancy_eq_sum_residents, G.occupancy_eq_sum_residents,
    algo1IterWith_residents_succ G P solveHR hsolve r hr h,
    Finset.sum_union (algo1IterWith_residents_disjoint G P solveHR hsolve r hr h)]
  congr 1
  have hconst : ∀ a ∈ (algo1StageWith G P solveHR ⟨r, hr⟩).residents h,
      G.agentSize a = partSize G P ⟨r, hr⟩ := by
    intro a ha
    rw [ManyToOneMatching.mem_residents] at ha
    have hmem := (hst.2.1 a h ha).1
    have hpart : P.part a = ⟨r, hr⟩ := by
      by_contra hne
      simp [algo1Subgraph, hne] at hmem
    rw [← hpart, partSize_eq_agentSize]
  exact Finset.sum_const_nat hconst

/-- Every intermediate matching `M^{(r)}` of Algorithm 1 is a valid HRS matching. -/
theorem algo1IterWith_isMatching (solveHR : ManyToOneInstance m n → ManyToOneMatching m n)
    (hsolve : ∀ I : ManyToOneInstance m n, (∀ h, (I.hospPref h).Nodup) → I.IsStable (solveHR I))
    (r : ℕ) (hr : r ≤ f) :
    G.IsMatching (algo1IterWith G P solveHR r hr) := by
  induction r with
  | zero => exact G.isMatching_emptyMatching
  | succ r ih =>
    have hprev := ih (Nat.le_of_succ_le hr)
    have hst := hsolve _ (algo1Subgraph_hospPref_nodup G P ⟨r, hr⟩
      (algo1RemCapWith G P solveHR ⟨r, hr⟩))
    refine ⟨?_, ?_⟩
    · intro a h ha
      simp only [algo1IterWith, mergeStageMatching] at ha
      split_ifs at ha with heq
      · have hmem := (hst.2.1 a h ha).1
        simpa [algo1Subgraph, heq] using hmem
      · exact hprev.1 a h ha
    · intro h
      rw [algo1IterWith_occupancy_succ G P solveHR hsolve r hr h]
      have hcard_le :
          ((algo1StageWith G P solveHR ⟨r, hr⟩).residents h).card ≤
            algo1RemCapWith G P solveHR ⟨r, hr⟩ h / partSize G P ⟨r, hr⟩ := hst.1 h
      have hmul :
          ((algo1StageWith G P solveHR ⟨r, hr⟩).residents h).card * partSize G P ⟨r, hr⟩ ≤
            algo1RemCapWith G P solveHR ⟨r, hr⟩ h :=
        (Nat.mul_le_mul_right _ hcard_le).trans (Nat.div_mul_le_self _ _)
      have hprev_le := hprev.2 h
      unfold algo1RemCapWith at hmul
      dsimp only at hmul
      omega

/-- Helper: filtering a list preserves relative index order (`idxOf`). -/
private theorem idxOf_filter_lt_of_idxOf_lt {α : Type*} [DecidableEq α] {p : α → Bool}
    {l : List α} {a b : α} (ha : a ∈ l) (hpa : p a = true) (hpb : p b = true)
    (hlt : l.idxOf a < l.idxOf b) :
    (l.filter p).idxOf a < (l.filter p).idxOf b := by
  induction l with
  | nil => exact nomatch ha
  | cons x xs ih =>
    by_cases hax : x = a
    · subst hax
      have hbx : b ≠ x := fun heq => by subst heq; exact lt_irrefl _ hlt
      simp only [List.filter_cons, hpa, ↓reduceIte, List.idxOf_cons_self]
      rw [List.idxOf_cons_ne _ (Ne.symm hbx)]
      exact Nat.zero_lt_succ _
    · have hbx : x ≠ b := by
        intro heq
        subst heq
        simp [List.idxOf_cons_self] at hlt
      rw [List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hbx] at hlt
      have ha_xs : a ∈ xs := (List.mem_cons.1 ha).resolve_left (Ne.symm hax)
      have hrec := ih ha_xs (Nat.lt_of_succ_lt_succ hlt)
      simp only [List.filter_cons]
      split_ifs
      · rw [List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hbx]
        exact Nat.succ_lt_succ hrec
      · exact hrec

/-- Key stability reduction lemma for Algorithm 1: if a pair `(a, h)` with `a ∈ A_{t_k}` satisfies
`h ≻_a M(a)` and has a replacement set `X ⊆ M(h)` of strictly lower-preferred agents of `h`
containing **no** agent from earlier stages `M^{(k)}(h)`, then `(a, h)` blocks `M_k` in `G_k` —
impossible since `M_k` is stable in `G_k`. -/
theorem algo1_no_block_of_disjoint_prev
    (solveHR : ManyToOneInstance m n → ManyToOneMatching m n)
    (hsolve : ∀ I : ManyToOneInstance m n, (∀ h, (I.hospPref h).Nodup) → I.IsStable (solveHR I))
    {a : Fin m} {h : Fin n} (hacc : h ∈ G.agentPref a)
    (hpref : G.AgentPrefers a h ((algo1IterWith G P solveHR f (le_refl f)).hospital a))
    {X : Finset (Fin m)}
    (hXsub : X ⊆ (algo1IterWith G P solveHR f (le_refl f)).residents h)
    (hXpref : ∀ a' ∈ X, G.HospPrefers h a a')
    (hcap : G.occupancy (algo1IterWith G P solveHR f (le_refl f)) h -
        (∑ a' ∈ X, G.agentSize a') + G.agentSize a ≤ G.hospCap h)
    (hXdisj : Disjoint X
      ((algo1IterWith G P solveHR (P.part a).val (Nat.le_of_lt (P.part a).isLt)).residents h)) :
    False := by
  let k := P.part a
  let M := algo1IterWith G P solveHR f (le_refl f)
  let M_prev := algo1IterWith G P solveHR k.val (Nat.le_of_lt k.isLt)
  let M_k := algo1StageWith G P solveHR k
  let G_k := algo1Subgraph G P k (algo1RemCapWith G P solveHR k)
  have hst : G_k.IsStable M_k :=
    hsolve G_k (algo1Subgraph_hospPref_nodup G P k (algo1RemCapWith G P solveHR k))
  have hM_prev_sub : M_prev.residents h ⊆ M.residents h :=
    algo1IterWith_residents_subset G P solveHR (Nat.le_of_lt k.isLt) (le_refl f) h
  have hM_k_sub : M_k.residents h ⊆ M.residents h := by
    have hsucc := algo1IterWith_residents_succ G P solveHR hsolve k.val k.isLt h
    have hsub_succ : M_k.residents h ⊆
        (algo1IterWith G P solveHR (k.val + 1) k.isLt).residents h := by
      rw [hsucc]
      exact Finset.subset_union_right
    exact hsub_succ.trans (algo1IterWith_residents_subset G P solveHR k.isLt (le_refl f) h)
  have hdisj_pk : Disjoint (M_prev.residents h) (M_k.residents h) :=
    algo1IterWith_residents_disjoint G P solveHR hsolve k.val k.isLt h
  -- Every agent in `M_prev(h)` and `M_k(h) \ X` lies in `M(h) \ X`.
  have hsub_sdiff : M_prev.residents h ∪ (M_k.residents h \ X) ⊆ M.residents h \ X := by
    intro b hb
    simp only [Finset.mem_union, Finset.mem_sdiff] at hb ⊢
    rcases hb with hb_prev | ⟨hb_k, hb_notX⟩
    · exact ⟨hM_prev_sub hb_prev, fun hbX => Finset.disjoint_left.1 hXdisj hbX hb_prev⟩
    · exact ⟨hM_k_sub hb_k, hb_notX⟩
  have hsum_sdiff :
      ∑ b ∈ M.residents h \ X, G.agentSize b =
        G.occupancy M h - ∑ b ∈ X, G.agentSize b := by
    have hadd := Finset.sum_sdiff hXsub (f := G.agentSize)
    change (∑ b ∈ M.residents h \ X, G.agentSize b) + ∑ b ∈ X, G.agentSize b =
      G.occupancy M h at hadd
    omega
  have hdisj_ps : Disjoint (M_prev.residents h) (M_k.residents h \ X) :=
    hdisj_pk.mono_right Finset.sdiff_subset
  have hsum_le :
      G.occupancy M_prev h + (∑ b ∈ M_k.residents h \ X, G.agentSize b) + G.agentSize a ≤
        G.hospCap h := by
    have h1 := Finset.sum_le_sum_of_subset (f := G.agentSize) hsub_sdiff
    rw [Finset.sum_union hdisj_ps, hsum_sdiff] at h1
    change G.occupancy M h - (∑ a' ∈ X, G.agentSize a') + G.agentSize a ≤ G.hospCap h at hcap
    change G.occupancy M_prev h + (∑ b ∈ M_k.residents h \ X, G.agentSize b) ≤
      G.occupancy M h - ∑ b ∈ X, G.agentSize b at h1
    omega
  -- Check whether `X` intersects `M_k(h)`.
  have hpref_Gk : G_k.resRank a (some h) < G_k.resRank a (M_k.hospital a) := by
    have ha_eq : M.hospital a = M_k.hospital a :=
      algo1IterWith_eq_stage_of_lt G P solveHR f (le_refl f) k.isLt
    rw [ha_eq, G.agentPrefers_iff] at hpref
    cases hMk : M_k.hospital a with
    | none =>
      simp only [G_k, algo1Subgraph, k, ManyToOneInstance.resRank, ↓reduceIte]
      exact List.idxOf_lt_length_iff.2 hpref.1
    | some h' =>
      rw [hMk] at hpref
      simpa only [G_k, algo1Subgraph, k, ManyToOneInstance.resRank, ↓reduceIte] using hpref.2
  have hacc_Gk : a ∈ G_k.hospPref h := by
    simp only [G_k, algo1Subgraph, List.mem_filter, decide_eq_true_eq]
    exact ⟨(G.mutual_accept a h).1 hacc, rfl⟩
  by_cases hXint : (M_k.residents h ∩ X).Nonempty
  · obtain ⟨a', ha'⟩ := hXint
    rw [Finset.mem_inter] at ha'
    refine hst.2.2 a h ⟨hpref_Gk, hacc_Gk, Or.inr ⟨a', ha'.1, ?_⟩⟩
    have ha'_mem : a' ∈ G_k.hospPref h :=
      (hst.2.1 a' h ((ManyToOneMatching.mem_residents).1 ha'.1)).2
    have ha'_part : P.part a' = k := by
      simp only [G_k, algo1Subgraph, List.mem_filter, decide_eq_true_eq] at ha'_mem
      exact ha'_mem.2
    have hlt := (hXpref a' ha'.2).2.2
    exact idxOf_filter_lt_of_idxOf_lt ((G.mutual_accept a h).1 hacc)
      (by simp [k]) (by simp [ha'_part]) hlt
  · have hdisj_kX : Disjoint (M_k.residents h) X :=
      Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 hXint)
    rw [Finset.sdiff_eq_self_of_disjoint hdisj_kX] at hsum_le
    have hconst : ∀ b ∈ M_k.residents h, G.agentSize b = G.agentSize a := by
      intro b hb
      have hmem := (hst.2.1 b h ((ManyToOneMatching.mem_residents).1 hb)).1
      have hpart : P.part b = k := by
        by_contra hne
        simp [G_k, algo1Subgraph, hne] at hmem
      exact P.uniform_size b a hpart
    rw [Finset.sum_const_nat hconst] at hsum_le
    have hs_pos : 0 < G.agentSize a := G.agentSize_pos a
    have hcard_lt : (M_k.residents h).card < G_k.quota h := by
      change (M_k.residents h).card < (G.hospCap h - G.occupancy M_prev h) / partSize G P k
      rw [partSize_eq_agentSize G P a]
      rw [Nat.lt_div_iff_mul_lt hs_pos]
      have hprev_le : G.occupancy M_prev h ≤ G.hospCap h :=
        (algo1IterWith_isMatching G P solveHR hsolve k.val (Nat.le_of_lt k.isLt)).2 h
      have hmul_le : ((M_k.residents h).card + 1) * G.agentSize a ≤
          G.hospCap h - G.occupancy M_prev h := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      omega
    exact hst.2.2 a h ⟨hpref_Gk, hacc_Gk, Or.inl hcard_lt⟩

/-! ### Theorem 1 (`thm:gen_master_list`) and Its Three Special Cases -/

/-- Under a generalized master list on agents, Algorithm 1 (with any HR stable solver) outputs a
stable matching. -/
theorem algo1IterWith_isStable_of_isGeneralizedMasterList
    (solveHR : ManyToOneInstance m n → ManyToOneMatching m n)
    (hsolve : ∀ I : ManyToOneInstance m n, (∀ h, (I.hospPref h).Nodup) → I.IsStable (solveHR I))
    (hML : G.IsGeneralizedMasterList P) :
    G.IsStable (algo1IterWith G P solveHR f (le_refl f)) := by
  refine ⟨algo1IterWith_isMatching G P solveHR hsolve f (le_refl f), fun a h hbp => ?_⟩
  rcases hbp with ⟨hacc, _, hpref, X, hXsub, hXpref, hcap⟩
  refine algo1_no_block_of_disjoint_prev G P solveHR hsolve hacc hpref hXsub hXpref hcap ?_
  rw [Finset.disjoint_left]
  intro b hbX hb_prev
  rw [ManyToOneMatching.mem_residents] at hb_prev
  have hb_lt : (P.part b).val < (P.part a).val := by
    by_contra hge
    have hnone := algo1IterWith_eq_none_of_le G P solveHR (P.part a).val
      (Nat.le_of_lt (P.part a).isLt) (Nat.le_of_not_lt hge)
    rw [hnone] at hb_prev
    exact nomatch hb_prev
  have hb_acc : b ∈ G.hospPref h :=
    G.mem_hospPref_of_isMatching
      (algo1IterWith_isMatching G P solveHR hsolve (P.part a).val (Nat.le_of_lt (P.part a).isLt))
      hb_prev
  have hba : G.HospPrefers h b a := hML h b a hb_acc ((G.mutual_accept a h).1 hacc) hb_lt
  exact G.hospPrefers_asymm hba (hXpref b hbX)

/-- **Theorem 1 (`thm:gen_master_list`, `main.tex:186`)**: Given an HRS instance with a
generalized master list on agents, Algorithm 1 computes a stable matching in at most `m = |E(G)|`
rejection steps. -/
theorem theorem_gen_master_list (hML : G.IsGeneralizedMasterList P) :
    G.IsStable (algo1 G P) ∧ algo1TotalRejections G P ≤ G.numEdges :=
  ⟨algo1IterWith_isStable_of_isGeneralizedMasterList G P hrDeferredAcceptance
    (fun I _ => isStable_hrDeferredAcceptance I) hML,
    algo1TotalRejections_le G P⟩

/-- Theorem 1 also holds when Algorithm 1 invokes upstream
`Cslib.Algorithms.Lean.StableMatching.ManyToOneInstance.deferredAcceptance`. -/
theorem theorem_gen_master_list_upstream (hML : G.IsGeneralizedMasterList P) :
    G.IsStable (algo1Upstream G P) :=
  algo1IterWith_isStable_of_isGeneralizedMasterList G P ManyToOneInstance.deferredAcceptance
    (fun I _ => I.isStable_deferredAcceptance) hML

end Algorithm1

/-! ### Three Bulleted Special Cases of Theorem 1 (`main.tex:190-203`) -/

section SpecialCases

variable {m n : ℕ} (G : HRSInstance m n)

/-- **Special case 1 of Theorem 1 (`main.tex:193`)**: Master list on agents — if there is a
common strict ordering `rank : Fin m ↪ Fin m` of all agents that every hospital's preference list
respects, then `G` admits a generalized master list (with singleton classes `A_{t_i} = {a'_i}`)
and hence a stable matching computed in at most `G.numEdges` rejection steps. -/
theorem theorem_master_list_on_agents (rank : Fin m ↪ Fin m)
    (hmaster : ∀ h a a', a ∈ G.hospPref h → a' ∈ G.hospPref h →
      rank a < rank a' → G.HospPrefers h a a') :
    let P : OrderedUniformPartition G m :=
      ⟨rank, fun _ _ heq => congrArg G.agentSize (rank.injective heq)⟩
    G.IsGeneralizedMasterList P ∧ G.IsStable (algo1 G P) ∧
      algo1TotalRejections G P ≤ G.numEdges := by
  let P : OrderedUniformPartition G m :=
    ⟨rank, fun _ _ heq => congrArg G.agentSize (rank.injective heq)⟩
  have hML : G.IsGeneralizedMasterList P := hmaster
  exact ⟨hML, theorem_gen_master_list G P hML⟩

/-- List of distinct agent sizes in `G`, sorted in strictly decreasing order. -/
@[expose] def decreasingSizes : List ℕ :=
  (((List.finRange m).map G.agentSize).dedup).mergeSort (· ≥ ·)

/-- List of distinct agent sizes in `G`, sorted in strictly increasing order. -/
@[expose] def increasingSizes : List ℕ :=
  (((List.finRange m).map G.agentSize).dedup).mergeSort (· ≤ ·)

private theorem nodup_decreasingSizes : (decreasingSizes G).Nodup := by
  unfold decreasingSizes
  exact (List.Perm.nodup_iff (List.mergeSort_perm _ _)).2 (List.nodup_dedup _)

private theorem nodup_increasingSizes : (increasingSizes G).Nodup := by
  unfold increasingSizes
  exact (List.Perm.nodup_iff (List.mergeSort_perm _ _)).2 (List.nodup_dedup _)

/-- Every agent's size appears in `decreasingSizes G`. -/
theorem mem_decreasingSizes (a : Fin m) : G.agentSize a ∈ decreasingSizes G := by
  unfold decreasingSizes
  rw [List.mem_mergeSort, List.mem_dedup]
  exact List.mem_map_of_mem (List.mem_finRange a)

/-- Every agent's size appears in `increasingSizes G`. -/
theorem mem_increasingSizes (a : Fin m) : G.agentSize a ∈ increasingSizes G := by
  unfold increasingSizes
  rw [List.mem_mergeSort, List.mem_dedup]
  exact List.mem_map_of_mem (List.mem_finRange a)

private theorem pairwise_gt_decreasingSizes : (decreasingSizes G).Pairwise (· > ·) := by
  have hge : (decreasingSizes G).Pairwise (fun a b => decide (a ≥ b) = true) :=
    List.pairwise_mergeSort
      (by intro a b c hab hbc; exact decide_eq_true (Nat.le_trans (of_decide_eq_true hbc)
        (of_decide_eq_true hab)))
      (by
        intro a b
        rw [Bool.or_eq_true]
        rcases le_total b a with h | h
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true h))
      (((List.finRange m).map G.agentSize).dedup)
  have hge' : (decreasingSizes G).Pairwise (· ≥ ·) :=
    hge.imp (fun {a b} h => of_decide_eq_true h)
  have hne : (decreasingSizes G).Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.1
    (nodup_decreasingSizes G)
  exact (hge'.and hne).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 (Ne.symm h2)

private theorem pairwise_lt_increasingSizes : (increasingSizes G).Pairwise (· < ·) := by
  have hle : (increasingSizes G).Pairwise (fun a b => decide (a ≤ b) = true) :=
    List.pairwise_mergeSort
      (by intro a b c hab hbc; exact decide_eq_true (Nat.le_trans (of_decide_eq_true hab)
        (of_decide_eq_true hbc)))
      (by
        intro a b
        rw [Bool.or_eq_true]
        rcases le_total a b with h | h
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true h))
      (((List.finRange m).map G.agentSize).dedup)
  have hle' : (increasingSizes G).Pairwise (· ≤ ·) :=
    hle.imp (fun {a b} h => of_decide_eq_true h)
  have hne : (increasingSizes G).Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.1
    (nodup_increasingSizes G)
  exact (hle'.and hne).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2

/-- Canonical ordered uniform partition grouping agents by size in strictly **decreasing** order
`⟨A_{s_max}, …, A_{s_1}⟩`. -/
@[expose] def decreasingSizePartition :
    OrderedUniformPartition G (decreasingSizes G).length where
  part a := ⟨(decreasingSizes G).idxOf (G.agentSize a),
    List.idxOf_lt_length_iff.2 (mem_decreasingSizes G a)⟩
  uniform_size a a' heq := by
    have hval : (decreasingSizes G).idxOf (G.agentSize a) =
        (decreasingSizes G).idxOf (G.agentSize a') := congrArg Fin.val heq
    exact (List.idxOf_inj (mem_decreasingSizes G a)).1 hval

/-- Canonical ordered uniform partition grouping agents by size in strictly **increasing** order
`⟨A_{s_1}, …, A_{s_max}⟩`. -/
@[expose] def increasingSizePartition :
    OrderedUniformPartition G (increasingSizes G).length where
  part a := ⟨(increasingSizes G).idxOf (G.agentSize a),
    List.idxOf_lt_length_iff.2 (mem_increasingSizes G a)⟩
  uniform_size a a' heq := by
    have hval : (increasingSizes G).idxOf (G.agentSize a) =
        (increasingSizes G).idxOf (G.agentSize a') := congrArg Fin.val heq
    exact (List.idxOf_inj (mem_increasingSizes G a)).1 hval

/-- In `decreasingSizePartition G`, earlier classes have strictly larger agent sizes. -/
theorem decreasingSizePartition_gt {a a' : Fin m}
    (hlt : (decreasingSizePartition G).part a < (decreasingSizePartition G).part a') :
    G.agentSize a' < G.agentSize a := by
  have hpw := List.pairwise_iff_getElem.1 (pairwise_gt_decreasingSizes G)
  have hi := List.idxOf_lt_length_iff.2 (mem_decreasingSizes G a)
  have hj := List.idxOf_lt_length_iff.2 (mem_decreasingSizes G a')
  have hrel := hpw ((decreasingSizes G).idxOf (G.agentSize a))
    ((decreasingSizes G).idxOf (G.agentSize a')) hi hj hlt
  simpa [List.getElem_idxOf] using hrel

/-- In `decreasingSizePartition G`, weakly earlier classes have weakly larger agent sizes. -/
theorem decreasingSizePartition_ge {a a' : Fin m}
    (hle : (decreasingSizePartition G).part a ≤ (decreasingSizePartition G).part a') :
    G.agentSize a' ≤ G.agentSize a := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact le_of_lt (decreasingSizePartition_gt G hlt)
  · exact le_of_eq ((decreasingSizePartition G).uniform_size a' a heq.symm)

/-- In `increasingSizePartition G`, earlier classes have strictly smaller agent sizes. -/
theorem increasingSizePartition_lt {a a' : Fin m}
    (hlt : (increasingSizePartition G).part a < (increasingSizePartition G).part a') :
    G.agentSize a < G.agentSize a' := by
  have hpw := List.pairwise_iff_getElem.1 (pairwise_lt_increasingSizes G)
  have hi := List.idxOf_lt_length_iff.2 (mem_increasingSizes G a)
  have hj := List.idxOf_lt_length_iff.2 (mem_increasingSizes G a')
  have hrel := hpw ((increasingSizes G).idxOf (G.agentSize a))
    ((increasingSizes G).idxOf (G.agentSize a')) hi hj hlt
  simpa [List.getElem_idxOf] using hrel

/-- **Special case 2 of Theorem 1 (`main.tex:200`)**: If every hospital prefers all larger-size
agents over all smaller-size agents, then `decreasingSizePartition G` is a generalized master list
and Algorithm 1 computes a stable matching in at most `G.numEdges` rejection steps. -/
theorem theorem_larger_size_preferred
    (hlarger : ∀ h a a', a ∈ G.hospPref h → a' ∈ G.hospPref h →
      G.agentSize a' < G.agentSize a → G.HospPrefers h a a') :
    G.IsGeneralizedMasterList (decreasingSizePartition G) ∧
      G.IsStable (algo1 G (decreasingSizePartition G)) ∧
      algo1TotalRejections G (decreasingSizePartition G) ≤ G.numEdges := by
  have hML : G.IsGeneralizedMasterList (decreasingSizePartition G) :=
    fun h a a' ha ha' hlt => hlarger h a a' ha ha' (decreasingSizePartition_gt G hlt)
  exact ⟨hML, theorem_gen_master_list G (decreasingSizePartition G) hML⟩

/-- **Special case 3 of Theorem 1 (`main.tex:202`)**: If every hospital prefers all smaller-size
agents over all larger-size agents, then `increasingSizePartition G` is a generalized master list
and Algorithm 1 computes a stable matching in at most `G.numEdges` rejection steps. -/
theorem theorem_smaller_size_preferred
    (hsmaller : ∀ h a a', a ∈ G.hospPref h → a' ∈ G.hospPref h →
      G.agentSize a < G.agentSize a' → G.HospPrefers h a a') :
    G.IsGeneralizedMasterList (increasingSizePartition G) ∧
      G.IsStable (algo1 G (increasingSizePartition G)) ∧
      algo1TotalRejections G (increasingSizePartition G) ≤ G.numEdges := by
  have hML : G.IsGeneralizedMasterList (increasingSizePartition G) :=
    fun h a a' ha ha' hlt => hsmaller h a a' ha ha' (increasingSizePartition_lt G hlt)
  exact ⟨hML, theorem_gen_master_list G (increasingSizePartition G) hML⟩

/-! ### Theorems 3 (`thm:occ_stable_existence`) and 5 (`thm:occ_stable_approx`) -/

/-- For any strictly size-decreasing ordered partition `P`, Algorithm 1 (with any HR stable solver)
outputs an occupancy-stable matching. -/
theorem algo1IterWith_isOccupancyStable_of_decreasingSize {f : ℕ}
    (P : OrderedUniformPartition G f)
    (hdec : ∀ a a', P.part a < P.part a' → G.agentSize a' < G.agentSize a)
    (solveHR : ManyToOneInstance m n → ManyToOneMatching m n)
    (hsolve : ∀ I : ManyToOneInstance m n, (∀ h, (I.hospPref h).Nodup) → I.IsStable (solveHR I)) :
    G.IsOccupancyStable (algo1IterWith G P solveHR f (le_refl f)) := by
  refine ⟨algo1IterWith_isMatching G P solveHR hsolve f (le_refl f), fun a h hbp => ?_⟩
  rcases hbp with ⟨hacc, _, hpref, X, hXsub, hXpref, hcap, hocc⟩
  refine algo1_no_block_of_disjoint_prev G P solveHR hsolve hacc hpref hXsub hXpref hcap ?_
  rw [Finset.disjoint_left]
  intro b hbX hb_prev
  rw [ManyToOneMatching.mem_residents] at hb_prev
  have hb_lt : (P.part b).val < (P.part a).val := by
    by_contra hge
    have hnone := algo1IterWith_eq_none_of_le G P solveHR (P.part a).val
      (Nat.le_of_lt (P.part a).isLt) (Nat.le_of_not_lt hge)
    rw [hnone] at hb_prev
    exact nomatch hb_prev
  have hsb : G.agentSize a < G.agentSize b := hdec b a hb_lt
  have hle : G.agentSize b ≤ ∑ x ∈ X, G.agentSize x :=
    Finset.single_le_sum (fun x _ => Nat.zero_le _) hbX
  omega

/-- The occupancy-stable matching computed by Algorithm 1 with agents partitioned by strictly
decreasing size. -/
@[expose] def occStableMatching : HRSMatching m n :=
  algo1 G (decreasingSizePartition G)

/-- Rejection step count of `occStableMatching G`. -/
@[expose] def occStableTotalRejections : ℕ :=
  algo1TotalRejections G (decreasingSizePartition G)

/-- **Theorem 3 (`thm:occ_stable_existence`, `main.tex:221`)**: Every HRS instance admits an
occupancy-stable matching, computed by Algorithm 1 in at most `m = |E(G)|` rejection steps. -/
theorem theorem_occ_stable_existence :
    G.IsOccupancyStable (occStableMatching G) ∧ occStableTotalRejections G ≤ G.numEdges :=
  ⟨algo1IterWith_isOccupancyStable_of_decreasingSize G (decreasingSizePartition G)
    (fun _ _ hlt => decreasingSizePartition_gt G hlt) hrDeferredAcceptance
    (fun I _ => isStable_hrDeferredAcceptance I),
    algo1TotalRejections_le G (decreasingSizePartition G)⟩

/-- Theorem 3 using upstream `ManyToOneInstance.deferredAcceptance`. -/
theorem theorem_occ_stable_existence_upstream :
    G.IsOccupancyStable (algo1Upstream G (decreasingSizePartition G)) :=
  algo1IterWith_isOccupancyStable_of_decreasingSize G (decreasingSizePartition G)
    (fun _ _ hlt => decreasingSizePartition_gt G hlt) ManyToOneInstance.deferredAcceptance
    (fun I _ => I.isStable_deferredAcceptance)

/-- **3-Approximation Guarantee (general solver version)**: For any strictly size-decreasing
partition `P` and any valid matching `M*` of `G` (in particular, any maximum-occupancy
occupancy-stable matching), `totalOccupancy M* ≤ 3 * totalOccupancy (algo1 G P)`. -/
theorem algo1IterWith_three_approx_of_decreasingSize {f : ℕ}
    (P : OrderedUniformPartition G f)
    (hdec : ∀ a a', P.part a < P.part a' → G.agentSize a' < G.agentSize a)
    (solveHR : ManyToOneInstance m n → ManyToOneMatching m n)
    (hsolve : ∀ I : ManyToOneInstance m n, (∀ h, (I.hospPref h).Nodup) → I.IsStable (solveHR I))
    {Mstar : HRSMatching m n} (hMstar : G.IsMatching Mstar) :
    G.totalOccupancy Mstar ≤ 3 * G.totalOccupancy (algo1IterWith G P solveHR f (le_refl f)) := by
  let M := algo1IterWith G P solveHR f (le_refl f)
  -- Key per-hospital bound: if some `a ∈ M*(h)` is unmatched in `M`, then `q(h) ≤ 2 * O_M(h)`.
  have hcap_bound : ∀ h : Fin n,
      (∃ a ∈ Mstar.residents h, M.hospital a = none) → G.hospCap h ≤ 2 * G.occupancy M h := by
    rintro h ⟨a, ha_star, ha_unmatched⟩
    let k := P.part a
    let M_prev := algo1IterWith G P solveHR k.val (Nat.le_of_lt k.isLt)
    let M_succ := algo1IterWith G P solveHR (k.val + 1) k.isLt
    let M_k := algo1StageWith G P solveHR k
    let G_k := algo1Subgraph G P k (algo1RemCapWith G P solveHR k)
    have hst : G_k.IsStable M_k :=
      hsolve G_k (algo1Subgraph_hospPref_nodup G P k (algo1RemCapWith G P solveHR k))
    have ha_star_eq : Mstar.hospital a = some h := (ManyToOneMatching.mem_residents).1 ha_star
    have hacc : h ∈ G.agentPref a := hMstar.1 a h ha_star_eq
    have ha_k_none : M_k.hospital a = none := by
      have heq := algo1IterWith_eq_stage_of_lt G P solveHR f (le_refl f) k.isLt
      exact heq.symm.trans ha_unmatched
    -- Since `a` is unmatched in `M_k` and `(a, h) ∈ E(G_k)`, `h` filled its integer quota in `M_k`.
    have hquota_full : G_k.quota h ≤ (M_k.residents h).card := by
      by_contra hlt
      push Not at hlt
      have hpref_Gk : G_k.resRank a (some h) < G_k.resRank a (M_k.hospital a) := by
        rw [ha_k_none]
        exact (G_k.resRank_some_lt_none_iff a h).2 (by simp [G_k, algo1Subgraph, k, hacc])
      have hacc_Gk : a ∈ G_k.hospPref h := by
        simp only [G_k, algo1Subgraph, List.mem_filter, decide_eq_true_eq]
        exact ⟨(G.mutual_accept a h).1 hacc, rfl⟩
      exact hst.2.2 a h ⟨hpref_Gk, hacc_Gk, Or.inl hlt⟩
    -- Hence `q(h) < O_{M_succ}(h) + s(a)`.
    have hocc_succ : G.occupancy M_succ h =
        G.occupancy M_prev h + (M_k.residents h).card * G.agentSize a := by
      have := algo1IterWith_occupancy_succ G P solveHR hsolve k.val k.isLt h
      rwa [partSize_eq_agentSize G P a] at this
    have hprev_le : G.occupancy M_prev h ≤ G.hospCap h :=
      (algo1IterWith_isMatching G P solveHR hsolve k.val (Nat.le_of_lt k.isLt)).2 h
    have hrem_lt : G.hospCap h < G.occupancy M_succ h + G.agentSize a := by
      have hdiv_lt : G.hospCap h - G.occupancy M_prev h <
          ((G.hospCap h - G.occupancy M_prev h) / G.agentSize a + 1) * G.agentSize a := by
        have hmod := Nat.div_add_mod (G.hospCap h - G.occupancy M_prev h) (G.agentSize a)
        have hlt_mod := Nat.mod_lt (G.hospCap h - G.occupancy M_prev h) (G.agentSize_pos a)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      have hq_eq : G_k.quota h = (G.hospCap h - G.occupancy M_prev h) / G.agentSize a := by
        change (G.hospCap h - G.occupancy M_prev h) / partSize G P k = _
        rw [partSize_eq_agentSize G P a]
      rw [hq_eq] at hquota_full
      have hmul_le : ((G.hospCap h - G.occupancy M_prev h) / G.agentSize a) * G.agentSize a ≤
          (M_k.residents h).card * G.agentSize a := Nat.mul_le_mul_right _ hquota_full
      rw [Nat.add_mul, Nat.one_mul] at hdiv_lt
      omega
    -- Since `a ∈ M*(h)`, `s(a) ≤ q(h)`, so `M_succ(h)` must be nonempty.
    have hsa_le_q : G.agentSize a ≤ G.hospCap h := by
      have h1 : G.agentSize a ≤ G.occupancy Mstar h :=
        Finset.single_le_sum (fun x _ => Nat.zero_le _) ha_star
      exact h1.trans (hMstar.2 h)
    have hsucc_pos : 0 < G.occupancy M_succ h := by omega
    have hsucc_ne : (M_succ.residents h).Nonempty := by
      by_contra hempty
      rw [G.occupancy_of_residents_empty (Finset.not_nonempty_iff_eq_empty.1 hempty)] at hsucc_pos
      exact Nat.lt_irrefl 0 hsucc_pos
    obtain ⟨b, hb_succ⟩ := hsucc_ne
    -- Every `b ∈ M_succ(h)` came from class `≤ k`, so `s(b) ≥ s(a)`, hence `O_{M_succ}(h) ≥ s(a)`.
    have hb_part_le : P.part b ≤ k := by
      by_contra hgt
      push Not at hgt
      have hnone := algo1IterWith_eq_none_of_le G P solveHR (k.val + 1) k.isLt hgt
      have hb_eq := (ManyToOneMatching.mem_residents).1 hb_succ
      rw [hnone] at hb_eq
      exact nomatch hb_eq
    have hsa_le_sb : G.agentSize a ≤ G.agentSize b := by
      rcases lt_or_eq_of_le hb_part_le with hlt | heq
      · exact le_of_lt (hdec b a hlt)
      · exact le_of_eq (P.uniform_size a b heq.symm)
    have hsa_le_occ : G.agentSize a ≤ G.occupancy M_succ h :=
      hsa_le_sb.trans (Finset.single_le_sum (fun x _ => Nat.zero_le _) hb_succ)
    -- By Proposition 3, `O_{M_succ}(h) ≤ O_M(h)`.
    have hmono : G.occupancy M_succ h ≤ G.occupancy M h :=
      prop_O_h_mono_incr G P solveHR k.isLt (le_refl f) h
    omega
  -- Partition `M*.matchedResidents` into agents matched in `M` (`A₁`) and unmatched in `M` (`A₂`).
  classical
  let A₁ : Finset (Fin m) := Mstar.matchedResidents.filter fun a => (M.hospital a).isSome
  let A₂ : Finset (Fin m) := Mstar.matchedResidents.filter fun a => !(M.hospital a).isSome
  have hsplit : G.totalOccupancy Mstar =
      (∑ a ∈ A₁, G.agentSize a) + ∑ a ∈ A₂, G.agentSize a := by
    rw [G.totalOccupancy_eq_sum_matched]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hA₁_le : ∑ a ∈ A₁, G.agentSize a ≤ G.totalOccupancy M := by
    rw [G.totalOccupancy_eq_sum_matched]
    refine Finset.sum_le_sum_of_subset ?_
    intro a ha
    simp only [A₁, Finset.mem_filter, ManyToOneMatching.mem_matchedResidents] at ha ⊢
    exact ha.2
  -- Bound `A₂` hospital by hospital: `∑_{a ∈ A₂(h)} s(a) ≤ 2 * O_M(h)`.
  have hA₂_eq : ∑ a ∈ A₂, G.agentSize a =
      ∑ h : Fin n, ∑ a ∈ (Mstar.residents h).filter (fun a => !(M.hospital a).isSome),
        G.agentSize a := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
        (fun h => (Mstar.residents h).filter (fun a => !(M.hospital a).isSome)) := by
      intro h₁ _ h₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      simp only [Finset.mem_filter, ManyToOneMatching.mem_residents] at ha₁ ha₂
      exact hne (Option.some.inj (ha₁.1.symm.trans ha₂.1))
    rw [← Finset.sum_biUnion hdisj]
    congr 1
    ext a
    simp only [A₂, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      ManyToOneMatching.mem_residents, ManyToOneMatching.mem_matchedResidents,
      Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨h, hh⟩, hunm⟩
      exact ⟨h, hh, hunm⟩
    · rintro ⟨h, hh, hunm⟩
      exact ⟨⟨h, hh⟩, hunm⟩
  have hA₂_le : ∑ a ∈ A₂, G.agentSize a ≤ 2 * G.totalOccupancy M := by
    rw [hA₂_eq, G.totalOccupancy_eq_sum_hosp, Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    by_cases hne : ((Mstar.residents h).filter (fun a => !(M.hospital a).isSome)).Nonempty
    · obtain ⟨a, ha⟩ := hne
      simp only [Finset.mem_filter, Bool.not_eq_true', Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at ha
      have h1 : ∑ x ∈ (Mstar.residents h).filter (fun x => !(M.hospital x).isSome),
          G.agentSize x ≤ G.occupancy Mstar h :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      exact (h1.trans (hMstar.2 h)).trans (hcap_bound h ⟨a, ha.1, ha.2⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      simp
  change G.totalOccupancy Mstar ≤ 3 * G.totalOccupancy M
  omega

/-- **Theorem 5 (`thm:occ_stable_approx`, `main.tex:232`)**: Algorithm 1 with decreasing sizes
computes an occupancy-stable matching `M` in at most `m = |E(G)|` rejection steps whose total
occupancy achieves an approximation guarantee of `3` against every valid matching `M*` (and in
particular against every maximum-size occupancy-stable matching). -/
theorem theorem_occ_stable_approx :
    G.IsOccupancyStable (occStableMatching G) ∧
      occStableTotalRejections G ≤ G.numEdges ∧
      ∀ Mstar : HRSMatching m n, G.IsMatching Mstar →
        G.totalOccupancy Mstar ≤ 3 * G.totalOccupancy (occStableMatching G) :=
  ⟨(theorem_occ_stable_existence G).1,
    (theorem_occ_stable_existence G).2,
    fun _ hMstar => algo1IterWith_three_approx_of_decreasingSize G (decreasingSizePartition G)
      (fun _ _ hlt => decreasingSizePartition_gt G hlt) hrDeferredAcceptance
      (fun I _ => isStable_hrDeferredAcceptance I) hMstar⟩

end SpecialCases

end Papers.arxiv_2506_03638
