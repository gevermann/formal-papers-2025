module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, "Marcello's completion of
   graphs", arXiv:2507.02015, https://arxiv.org/abs/2507.02015. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02015.ActiveDegrees
public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Claim 1 and Structural Claims 2--5 (with Claim 5 Counterexample and Repairs)

This module completes Section 2 of Johan Kok, *Marcello's completion of graphs*
(`arXiv:2507.02015`, `Rev5-Marcello_s_completion_of_Graph_Revised.tex`): Claim 1
(`\label{clm1}`, L69--79) via `P_2 ∪ 3K_1`, Claim 2 (`\label{clm2}`, L249--252), Claim 3
(`\label{clm3}`, L253--256), Claim 4 (`\label{clm4}`, L257--260), the `K_2 ∪ K_2`
counterexample refuting Claim 5 (`\label{clm5}`, L261--264), and repaired pendant-vertex
lower bounds.

## Main declarations

* `p2SumBot3`, `p2SumBot3K3`, `p2SumBot3P4`, `p2SumBot3_marcelloNumber`: `P_2 ∪ 3K_1`
  witnesses (`\varpi(P_2 ∪ 3K_1) = 3`).
* `claim1_sequence`, `claim1_nonunique`: Claim 1 (`\label{clm1}`, L69--79).
* `claim2_spanning_subgraph`: Claim 2 (`\label{clm2}`, L249--252).
* `claim3_deleteUniversalVerts`: Claim 3 (`\label{clm3}`, L253--256).
* `claim4_two_isolated`: Claim 4 (`\label{clm4}`, L257--260).
* `claim5_counterexample`: `K_2 ⊕g K_2` refuting Claim 5 (`\label{clm5}`, L261--264).
* `claim5_repaired_sharp`, `claim5_repaired_five_pendants`, `claim5_repaired_connected`:
  repaired pendant-vertex lower bounds.
-/

public section

namespace Papers.arxiv_2507_02015

open SimpleGraph
open scoped Papers.arxiv_2507_02015

section Claim1

/-- Part 1 of Claim 1 (`\label{clm1}`, L69--73): if `\varpi(G) = k`, there exists a Marcello
sequence `G_0 = G, G_1, ..., G_k = ⊤` with `\varpi(G_i) = k - i` for all `i`. -/
theorem claim1_sequence {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : marcelloNumber G = (k : ℕ∞)) :
    ∃ seq : Fin (k + 1) → SimpleGraph V, IsMarcelloSequence G seq ∧
      ∀ i : Fin (k + 1), marcelloNumber (seq i) = ((k - i.val : ℕ) : ℕ∞) := by
  induction k generalizing G with
  | zero =>
    rw [Nat.cast_zero, marcelloNumber_eq_zero_iff] at hk
    subst hk
    refine ⟨fun _ ↦ ⊤, ⟨rfl, fun i ↦ i.elim0, rfl⟩, fun i ↦ ?_⟩
    simp [Fin.eq_zero i]
  | succ k ih =>
    obtain ⟨G₁, hstep, hG₁⟩ := exists_globalStep_of_marcelloNumber_eq_succ hk
    obtain ⟨seq₁, ⟨hs0, hsstep, hslast⟩, hvarpi⟩ := ih hG₁
    refine ⟨Fin.cons G seq₁, ⟨rfl, ?_, hslast⟩, fun i ↦ ?_⟩
    · exact Fin.cases (by simpa [hs0] using hstep) (fun j ↦ by simpa using hsstep j)
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using hk
      · simpa [Nat.succ_sub_succ] using hvarpi j

/-- Graph `P_2 ∪ 3K_1` (`L492`), also witnessing Claim 1 non-uniqueness. -/
abbrev p2SumBot3 : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 3))

/-- First intermediate graph `K_3 ∪ 2K_1` reachable from `P_2 ∪ 3K_1` in one step. -/
abbrev p2SumBot3K3 : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  stepGraph (stepGraph p2SumBot3 (.inl 0) {.inr 0}) (.inl 1) {.inr 0}

/-- Second intermediate graph `P_4 ∪ K_1` reachable from `P_2 ∪ 3K_1` in one step. -/
abbrev p2SumBot3P4 : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  stepGraph (stepGraph p2SumBot3 (.inl 0) {.inr 0}) (.inl 1) {.inr 1}

/-- One global step from `P_2 ∪ 3K_1` yielding `K_3 ∪ 2K_1`. -/
theorem p2SumBot3_step_K3 : MarcelloGlobalStep p2SumBot3 p2SumBot3K3 := by
  have hX0 : activeVertices p2SumBot3 = ↑({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 3)) := by
    ext v
    rw [Finset.mem_coe, mem_activeVertices_iff_degree, degree_eq_card_filter_adj]
    rcases v with i | j <;> [fin_cases i; fin_cases j] <;> decide
  rw [marcelloGlobalStep_def, hX0]
  refine marcelloGlobalFrom_stepGraph (.inl 0) (by decide) (.inl 0) (.inr 0) (by decide)
    (by decide) (by decide) {.inr 0} (by decide)
    (by simp only [degree_eq_card_filter_adj]; decide) ?_
  refine marcelloGlobalFrom_stepGraph (.inl 1) (by decide) (.inl 1) (.inr 0) (by decide)
    (by decide) (by decide) {.inr 0} (by decide)
    (by simp only [degree_eq_card_filter_adj]; decide) ?_
  exact MarcelloGlobalFrom.done (Or.inr (Or.inl (by ext x; simp)))

/-- One global step from `P_2 ∪ 3K_1` yielding `P_4 ∪ K_1`. -/
theorem p2SumBot3_step_P4 : MarcelloGlobalStep p2SumBot3 p2SumBot3P4 := by
  have hX0 : activeVertices p2SumBot3 = ↑({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 3)) := by
    ext v
    rw [Finset.mem_coe, mem_activeVertices_iff_degree, degree_eq_card_filter_adj]
    rcases v with i | j <;> [fin_cases i; fin_cases j] <;> decide
  rw [marcelloGlobalStep_def, hX0]
  refine marcelloGlobalFrom_stepGraph (.inl 0) (by decide) (.inl 0) (.inr 0) (by decide)
    (by decide) (by decide) {.inr 0} (by decide)
    (by simp only [degree_eq_card_filter_adj]; decide) ?_
  refine marcelloGlobalFrom_stepGraph (.inl 1) (by decide) (.inl 1) (.inr 1) (by decide)
    (by decide) (by decide) {.inr 1} (by decide)
    (by simp only [degree_eq_card_filter_adj]; decide) ?_
  exact MarcelloGlobalFrom.done (Or.inr (Or.inl (by ext x; simp)))

private def k3SrcAdj (x y : Fin 2 ⊕ Fin 3) : Bool :=
  match x, y with
  | .inl 0, .inl 1 | .inl 1, .inl 0 => true
  | .inl 0, .inr 0 | .inr 0, .inl 0 => true
  | .inl 1, .inr 0 | .inr 0, .inl 1 => true
  | _, _ => false

private abbrev k3Src : SimpleGraph (Fin 2 ⊕ Fin 3) where
  Adj x y := k3SrcAdj x y = true
  symm.symm x y := by
    (rcases x with i | j <;> [fin_cases i; fin_cases j]) <;>
      (rcases y with i' | j' <;> [fin_cases i'; fin_cases j']) <;> decide
  loopless.irrefl x := by
    (rcases x with i | j <;> [fin_cases i; fin_cases j]) <;> decide

private def p4SrcAdj (x y : Fin 2 ⊕ Fin 3) : Bool :=
  match x, y with
  | .inl 0, .inl 1 | .inl 1, .inl 0 => true
  | .inl 0, .inr 0 | .inr 0, .inl 0 => true
  | .inl 1, .inr 1 | .inr 1, .inl 1 => true
  | _, _ => false

private abbrev p4Src : SimpleGraph (Fin 2 ⊕ Fin 3) where
  Adj x y := p4SrcAdj x y = true
  symm.symm x y := by
    (rcases x with i | j <;> [fin_cases i; fin_cases j]) <;>
      (rcases y with i' | j' <;> [fin_cases i'; fin_cases j']) <;> decide
  loopless.irrefl x := by
    (rcases x with i | j <;> [fin_cases i; fin_cases j]) <;> decide

private local instance instDecidableRelK3Src : DecidableRel k3Src.Adj :=
  fun x y ↦ inferInstanceAs <| Decidable (k3SrcAdj x y = true)

private local instance instDecidableRelP4Src : DecidableRel p4Src.Adj :=
  fun x y ↦ inferInstanceAs <| Decidable (p4SrcAdj x y = true)

private lemma p2SumBot3K3_eq_k3Src : p2SumBot3K3 = k3Src := by
  ext x y
  (rcases x with i | j <;> [fin_cases i; fin_cases j]) <;>
    (rcases y with i' | j' <;> [fin_cases i'; fin_cases j']) <;>
    simp [p2SumBot3K3, stepGraph_eq_addStarEdges, p2SumBot3, pathGraph_adj, k3SrcAdj]

private lemma p2SumBot3P4_eq_p4Src : p2SumBot3P4 = p4Src := by
  ext x y
  (rcases x with i | j <;> [fin_cases i; fin_cases j]) <;>
    (rcases y with i' | j' <;> [fin_cases i'; fin_cases j']) <;>
    simp [p2SumBot3P4, stepGraph_eq_addStarEdges, p2SumBot3, pathGraph_adj, p4SrcAdj]

private abbrev k3Plus2k1Target : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  (⊤ : SimpleGraph (Fin 2 ⊕ Fin 3)) \ SimpleGraph.edge (.inr 1) (.inr 2)

private abbrev k3Plus2k1AltTarget : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  (⊤ : SimpleGraph (Fin 2 ⊕ Fin 3)) \ SimpleGraph.edge (.inr 0) (.inr 1)

private local instance instDecidableRelSdiffAdj {V : Type*} (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G \ H).Adj :=
  fun x y ↦ inferInstanceAs <| Decidable (G.Adj x y ∧ ¬H.Adj x y)

private local instance instDecidableRelEdgeAdj {V : Type*} [DecidableEq V] (u v : V) :
    DecidableRel (SimpleGraph.edge u v).Adj :=
  fun x y ↦ inferInstanceAs <| Decidable (s(x, y) ∈ ({s(u, v)} : Set (Sym2 V)) ∧ x ≠ y)

/-- `K_3 ∪ 2K_1` completes to `⊤` in two Marcello steps (`K_3 + 2K_1 → K_5`). -/
theorem p2SumBot3K3_reachable_two : MarcelloReachable p2SumBot3K3 2 ⊤ := by
  rw [p2SumBot3K3_eq_k3Src]
  have h1 : MarcelloGlobalStep k3Src k3Plus2k1Target := by
    have hX : activeVertices k3Src =
        ↑({Sum.inl 0, Sum.inl 1, Sum.inr 0} : Finset (Fin 2 ⊕ Fin 3)) := by
      ext v
      rw [Finset.mem_coe, mem_activeVertices_iff_degree, degree_eq_card_filter_adj]
      rcases v with i | j <;> [fin_cases i; fin_cases j] <;> decide
    have heq : stepGraph (stepGraph (stepGraph k3Src (.inl 0) {.inr 1, .inr 2})
        (.inl 1) {.inr 1, .inr 2}) (.inr 0) {.inr 1, .inr 2} = k3Plus2k1Target := by
      ext x y
      (rcases x with i | j <;> [fin_cases i; fin_cases j]) <;>
        (rcases y with i' | j' <;> [fin_cases i'; fin_cases j']) <;>
        simp [k3Plus2k1Target, SimpleGraph.edge, stepGraph_eq_addStarEdges, k3SrcAdj]
    rw [marcelloGlobalStep_def, hX]
    refine marcelloGlobalFrom_stepGraph (.inl 0) (by decide) (.inl 0) (.inr 1) (by decide)
      (by decide) (by decide) {.inr 1, .inr 2} (by decide)
      (by simp only [degree_eq_card_filter_adj]; decide) ?_
    refine marcelloGlobalFrom_stepGraph (.inl 1) (by decide) (.inl 1) (.inr 1) (by decide)
      (by decide) (by decide) {.inr 1, .inr 2} (by decide)
      (by simp only [degree_eq_card_filter_adj]; decide) ?_
    refine marcelloGlobalFrom_stepGraph (.inr 0) (by decide) (.inr 0) (.inr 1) (by decide)
      (by decide) (by decide) {.inr 1, .inr 2} (by decide)
      (by simp only [degree_eq_card_filter_adj]; decide) ?_
    rw [heq]
    exact MarcelloGlobalFrom.done (Or.inr (Or.inl (by ext x; simp)))
  have h2 : MarcelloGlobalStep k3Plus2k1Target ⊤ := by
    refine marcelloGlobalStep_top_of_finsetMap
      (fun v ↦ match v with | .inr 1 => {.inr 2} | _ => ∅) ?_ ?_ ?_
    · rintro v ⟨w, hw⟩
      rcases v with i | j <;> [fin_cases i; fin_cases j] <;> simp at hw
      simp only [degree_eq_card_filter_adj]; decide
    · intro v
      simp only [degree_eq_card_filter_adj]
      rcases v with i | j <;> [fin_cases i; fin_cases j] <;> decide
    · intro x y hne
      (rcases x with i | j <;> [fin_cases i; fin_cases j]) <;>
        (rcases y with i' | j' <;> [fin_cases i'; fin_cases j']) <;>
        first | exact absurd rfl hne | decide
  exact MarcelloReachable.succ h1 (MarcelloReachable.succ h2 MarcelloReachable.zero)

/-- `P_4 ∪ K_1` completes to `⊤` in two Marcello steps (`K_3 + 2K_1 → K_5`). -/
theorem p2SumBot3P4_reachable_two : MarcelloReachable p2SumBot3P4 2 ⊤ := by
  rw [p2SumBot3P4_eq_p4Src]
  have h1 : MarcelloGlobalStep p4Src k3Plus2k1AltTarget := by
    have hX : activeVertices p4Src =
        ↑({Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1} : Finset (Fin 2 ⊕ Fin 3)) := by
      ext v
      rw [Finset.mem_coe, mem_activeVertices_iff_degree, degree_eq_card_filter_adj]
      rcases v with i | j <;> [fin_cases i; fin_cases j] <;> decide
    have heq : stepGraph (stepGraph (stepGraph (stepGraph p4Src (.inl 0) {.inr 1, .inr 2})
        (.inl 1) {.inr 0, .inr 2}) (.inr 0) {.inr 2}) (.inr 1) {.inr 2} =
        k3Plus2k1AltTarget := by
      ext x y
      (rcases x with i | j <;> [fin_cases i; fin_cases j]) <;>
        (rcases y with i' | j' <;> [fin_cases i'; fin_cases j']) <;>
        simp [k3Plus2k1AltTarget, SimpleGraph.edge, stepGraph_eq_addStarEdges, p4SrcAdj]
    rw [marcelloGlobalStep_def, hX]
    refine marcelloGlobalFrom_stepGraph (.inl 0) (by decide) (.inl 0) (.inr 1) (by decide)
      (by decide) (by decide) {.inr 1, .inr 2} (by decide)
      (by simp only [degree_eq_card_filter_adj]; decide) ?_
    refine marcelloGlobalFrom_stepGraph (.inl 1) (by decide) (.inl 1) (.inr 0) (by decide)
      (by decide) (by decide) {.inr 0, .inr 2} (by decide)
      (by simp only [degree_eq_card_filter_adj]; decide) ?_
    refine marcelloGlobalFrom_stepGraph (.inr 0) (by decide) (.inr 0) (.inr 2) (by decide)
      (by decide) (by decide) {.inr 2} (by decide)
      (by simp only [degree_eq_card_filter_adj]; decide) ?_
    refine marcelloGlobalFrom_stepGraph (.inr 1) (by decide) (.inr 1) (.inr 2) (by decide)
      (by decide) (by decide) {.inr 2} (by decide)
      (by simp only [degree_eq_card_filter_adj]; decide) ?_
    rw [heq]
    exact MarcelloGlobalFrom.done (Or.inr (Or.inl (by ext x; simp)))
  have h2 : MarcelloGlobalStep k3Plus2k1AltTarget ⊤ := by
    refine marcelloGlobalStep_top_of_finsetMap
      (fun v ↦ match v with | .inr 0 => {.inr 1} | _ => ∅) ?_ ?_ ?_
    · rintro v ⟨w, hw⟩
      rcases v with i | j <;> [fin_cases i; fin_cases j] <;> simp at hw
      simp only [degree_eq_card_filter_adj]; decide
    · intro v
      simp only [degree_eq_card_filter_adj]
      rcases v with i | j <;> [fin_cases i; fin_cases j] <;> decide
    · intro x y hne
      (rcases x with i | j <;> [fin_cases i; fin_cases j]) <;>
        (rcases y with i' | j' <;> [fin_cases i'; fin_cases j']) <;>
        first | exact absurd rfl hne | decide
  exact MarcelloReachable.succ h1 (MarcelloReachable.succ h2 MarcelloReachable.zero)

/-- `\varpi(P_2 ∪ 3K_1) = 3`. -/
theorem p2SumBot3_marcelloNumber : marcelloNumber p2SumBot3 = 3 := by
  refine le_antisymm ?_ ?_
  · exact marcelloNumber_le_natCast (MarcelloReachable.succ p2SumBot3_step_K3
      p2SumBot3K3_reachable_two)
  · have hE0 : p2SumBot3.edgeFinset.card = 1 := by
      have hs := p2SumBot3.sum_degrees_eq_twice_card_edges
      simp only [degree_eq_card_filter_adj] at hs
      have h2 : (∑ v : Fin 2 ⊕ Fin 3, (Finset.univ.filter (fun w ↦ p2SumBot3.Adj v w)).card) = 2 :=
        by decide
      omega
    have hdeg_sum0 : ∑ v ∈ Finset.univ.filter
        (fun v ↦ 0 < p2SumBot3.degree v ∧ p2SumBot3.degree v < Fintype.card (Fin 2 ⊕ Fin 3) - 1),
        p2SumBot3.degree v = 2 := by
      simp only [degree_eq_card_filter_adj]; decide
    rw [← Nat.cast_three, natCast_le_marcelloNumber_iff]
    intro j hj hr
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · rw [marcelloReachable_zero_iff] at hr
      have h : (⊤ : SimpleGraph (Fin 2 ⊕ Fin 3)).Adj (.inr 0) (.inr 1) := by decide
      rw [hr] at h
      exact absurd h (by decide)
    · cases hr with
      | succ hstep hrest =>
        rw [marcelloReachable_zero_iff] at hrest
        subst hrest
        classical
        have hle := edgeFinset_card_le_add_deg (G₁ := (⊤ : SimpleGraph (Fin 2 ⊕ Fin 3))) hstep
        have htop10 : (⊤ : SimpleGraph (Fin 2 ⊕ Fin 3)).edgeFinset.card = 10 := by
          rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
          decide
        have h10_le3 : (10 : ℕ) ≤ 2 + 1 := by
          rw [← htop10]
          refine hle.trans_eq ?_
          convert congrArg₂ (· + ·) hdeg_sum0 hE0
        omega
    · cases hr with
      | @succ _ _ G₁ _ hstep₁ hrest₁ =>
        classical
        have h1le := edgeFinset_card_le_add_deg hstep₁
        have hG₁_le3 : G₁.edgeFinset.card ≤ 3 := by
          refine h1le.trans_eq ?_
          convert congrArg₂ (· + ·) hdeg_sum0 hE0
        have hcor : 2 ≤ marcelloNumber G₁ := corollary1_two_le_of_lt (by
          have hnonuniv : ∀ v, G₁.degree v < Fintype.card (Fin 2 ⊕ Fin 3) - 1 := fun v ↦ by
            have hd := SimpleGraph.degree_le_card_edgeFinset (G := G₁) v
            have hc5 : Fintype.card (Fin 2 ⊕ Fin 3) = 5 := by decide
            omega
          rw [obs_three_times_edges hnonuniv]
          have hc : Fintype.card (Fin 2 ⊕ Fin 3) * (Fintype.card (Fin 2 ⊕ Fin 3) - 1) / 2 = 10 :=
            by decide
          omega)
        exact absurd (marcelloNumber_le_natCast hrest₁)
          (not_le_of_gt (lt_of_lt_of_le (by decide) hcor))

/-- Part 2 of Claim 1 (`\label{clm1}`, L74--78): a minimal Marcello sequence is not
necessarily unique up to isomorphism at intermediate steps (`P_2 ∪ 3K_1`). -/
theorem claim1_nonunique :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (k : ℕ)
      (seq₁ seq₂ : Fin (k + 1) → SimpleGraph V),
      marcelloNumber G = k ∧ IsMarcelloSequence G seq₁ ∧ IsMarcelloSequence G seq₂ ∧
      ∃ i : Fin (k + 1), ¬Nonempty (seq₁ i ≃g seq₂ i) := by
  obtain ⟨seq₁, hseq₁⟩ := exists_isMarcelloSequence_iff_reachable.mpr p2SumBot3K3_reachable_two
  obtain ⟨seq₂, hseq₂⟩ := exists_isMarcelloSequence_iff_reachable.mpr p2SumBot3P4_reachable_two
  refine ⟨Fin 2 ⊕ Fin 3, inferInstance, p2SumBot3, 3, Fin.cons p2SumBot3 seq₁,
    Fin.cons p2SumBot3 seq₂, p2SumBot3_marcelloNumber, ?_, ?_, 1, ?_⟩
  · exact ⟨rfl, Fin.cases (by simpa [hseq₁.1] using p2SumBot3_step_K3)
      (fun j ↦ by simpa using hseq₁.2.1 j), hseq₁.2.2⟩
  · exact ⟨rfl, Fin.cases (by simpa [hseq₂.1] using p2SumBot3_step_P4)
      (fun j ↦ by simpa using hseq₂.2.1 j), hseq₂.2.2⟩
  · rintro ⟨e⟩
    have e₀ : seq₁ 0 ≃g seq₂ 0 := e
    have e' : p2SumBot3K3 ≃g p2SumBot3P4 := by
      rw [← hseq₁.1, ← hseq₂.1]; exact e₀
    have hK3_iso : (Finset.univ.filter (fun v ↦ p2SumBot3K3.degree v = 0)).card = 2 := by
      simp only [degree_eq_card_filter_adj]; decide
    have hP4_iso : (Finset.univ.filter (fun v ↦ p2SumBot3P4.degree v = 0)).card = 1 := by
      simp only [degree_eq_card_filter_adj]; decide
    have hbij : (Finset.univ.filter (fun v ↦ p2SumBot3K3.degree v = 0)).card =
        (Finset.univ.filter (fun v ↦ p2SumBot3P4.degree v = 0)).card :=
      Finset.card_bij (fun v _ ↦ e' v)
        (fun v hv ↦ by
          rw [Finset.mem_filter] at hv ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hdeg : p2SumBot3P4.degree (e' v) = p2SumBot3K3.degree v := e'.degree_eq v
          simpa [hdeg] using hv.2)
        (fun _ _ _ _ h ↦ e'.injective h)
        (fun w hw ↦ ⟨e'.symm w, by
          rw [Finset.mem_filter] at hw ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hdeg : p2SumBot3P4.degree w = p2SumBot3K3.degree (e'.symm w) := by
            simp
          simpa [← hdeg] using hw.2, e'.apply_symm_apply w⟩)
    omega

end Claim1

section Claims2To5

/-- Claim 2 (`\label{clm2}`, L249--252): if `H ≤ G` and `\varpi(H) = k`, then `\varpi(G) ≤ k`. -/
theorem claim2_spanning_subgraph {V : Type*} [Finite V] {H G : SimpleGraph V} (hle : H ≤ G)
    {k : ℕ} (hk : marcelloNumber H = (k : ℕ∞)) : marcelloNumber G ≤ (k : ℕ∞) :=
  (marcelloNumber_mono hle).trans (le_of_eq hk)

/-- Claim 3 (`\label{clm3}`, L253--256): deleting the universal vertices `V*` yields an
induced subgraph `H = G[V \ V*]` satisfying `\varpi(G) ≤ \varpi(H)`. -/
theorem claim3_deleteUniversalVerts {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : marcelloNumber (G.induce G.universalVertsᶜ) = (k : ℕ∞)) :
    marcelloNumber G ≤ (k : ℕ∞) := by
  classical
  let Ucomp : Set V := G.universalVertsᶜ
  let H := G.induce Ucomp
  have hreach : MarcelloReachable H k ⊤ := marcelloNumber_le_natCast_iff.mp (hk ▸ le_rfl)
  suffices hgen : ∀ {H₀ H' : SimpleGraph Ucomp} {j : ℕ},
      MarcelloReachable H₀ j H' →
      ∀ (G₀ : SimpleGraph V), (∀ x y : Ucomp, H₀.Adj x y → G₀.Adj x.1 y.1) →
      ∃ G' : SimpleGraph V, MarcelloReachable G₀ j G' ∧
        ∀ x y : Ucomp, H'.Adj x y → G'.Adj x.1 y.1 by
    obtain ⟨G', hG', hcov⟩ := hgen hreach G (fun _ _ h ↦ h)
    have htop : G' = ⊤ := by
      ext x y
      rw [SimpleGraph.top_adj]
      refine ⟨G'.ne_of_adj, fun hxy ↦ ?_⟩
      by_cases hx : x ∈ G.universalVerts
      · exact hG'.le (hx hxy)
      · by_cases hy : y ∈ G.universalVerts
        · exact hG'.le (hy hxy.symm).symm
        · exact hcov ⟨x, hx⟩ ⟨y, hy⟩ (fun h ↦ hxy (congrArg Subtype.val h))
    subst htop
    exact marcelloNumber_le_natCast hG'
  intro H₀ H' j hr
  induction hr with
  | @zero H₀ =>
    intro G₀ hcov
    exact ⟨G₀, MarcelloReachable.zero, hcov⟩
  | @succ m H₀ H₁ H₂ hstep _ ih =>
    intro G₀ hcov
    obtain ⟨f, hf_mem, hf_card, _, hH₁⟩ := hstep.exists_edgeMap
    let g : V → Set V := fun v ↦
      if hv : v ∈ Ucomp then
        if G₀.IsUniversal v then ∅ else Subtype.val '' f ⟨v, hv⟩
      else ∅
    have hg_mem : ∀ v, (g v).Nonempty → v ∈ activeVertices G₀ := by
      intro v hv
      by_cases hvc : v ∈ Ucomp
      · by_cases huniv : G₀.IsUniversal v
        · simp [g, hvc, huniv] at hv
        · simp only [g, hvc, ↓reduceDIte, huniv, ↓reduceIte] at hv
          obtain ⟨z, ⟨w', hw', _⟩⟩ := hv
          have hv_act := hf_mem ⟨v, hvc⟩ ⟨w', hw'⟩
          rw [mem_activeVertices_iff_not_isIsolated_not_isUniversal] at hv_act ⊢
          refine ⟨fun hiso ↦ hv_act.1 fun u hu ↦ hiso u.1 (hcov ⟨v, hvc⟩ u hu), huniv⟩
      · simp [g, hvc] at hv
    have hg_card : ∀ v, (g v).ncard ≤ (G₀.neighborSet v).ncard := by
      intro v
      by_cases hvc : v ∈ Ucomp
      · by_cases huniv : G₀.IsUniversal v
        · simp [g, hvc, huniv]
        · simp only [g, hvc, ↓reduceDIte, huniv, ↓reduceIte]
          rw [Set.ncard_image_of_injective _ Subtype.val_injective]
          refine (hf_card ⟨v, hvc⟩).trans ?_
          rw [← Set.ncard_image_of_injective (H₀.neighborSet ⟨v, hvc⟩) Subtype.val_injective]
          refine Set.ncard_le_ncard (fun z hz ↦ ?_) (Set.toFinite _)
          rcases hz with ⟨u, hu, rfl⟩
          exact hcov ⟨v, hvc⟩ u hu
      · simp [g, hvc]
    obtain ⟨G₁, hG₁_step, hG₁_le⟩ := exists_marcelloGlobalStep_of_edgeMap G₀ g hg_mem hg_card
    have hcov₁ : ∀ x y : Ucomp, H₁.Adj x y → G₁.Adj x.1 y.1 := by
      intro x y hxy
      rw [hH₁, SimpleGraph.sup_adj, symmEdgesGraph_adj] at hxy
      rcases hxy with h0 | ⟨hne, hy | hx⟩
      · exact hG₁_step.le (hcov x y h0)
      · by_cases huniv : G₀.IsUniversal x.1
        · exact hG₁_step.le (huniv (Subtype.coe_ne_coe.mpr hne))
        · refine hG₁_le (Or.inr ⟨Subtype.coe_ne_coe.mpr hne, Or.inl ?_⟩)
          dsimp only [g]
          simp only [x.2, ↓reduceDIte, huniv, ↓reduceIte]
          exact ⟨y, hy, rfl⟩
      · by_cases huniv : G₀.IsUniversal y.1
        · exact hG₁_step.le (huniv (Subtype.coe_ne_coe.mpr hne.symm)).symm
        · refine hG₁_le (Or.inr ⟨Subtype.coe_ne_coe.mpr hne, Or.inr ?_⟩)
          dsimp only [g]
          simp only [y.2, ↓reduceDIte, huniv, ↓reduceIte]
          exact ⟨x, hx, rfl⟩
    obtain ⟨G', hG', hcov'⟩ := ih G₁ hcov₁
    exact ⟨G', MarcelloReachable.succ hG₁_step hG', hcov'⟩

/-- Claim 4 (`\label{clm4}`, L257--260): if `G` has two or more isolated vertices, then
`\varpi(G) ≥ 2`. -/
theorem claim4_two_isolated {V : Type*} [Finite V] {G : SimpleGraph V}
    (hiso : 2 ≤ {v : V | G.IsIsolated v}.ncard) : 2 ≤ marcelloNumber G := by
  classical
  obtain ⟨S, hS_sub, hS_card⟩ := Set.exists_subset_card_eq hiso
  have hne_empty : S.Nonempty := (Set.ncard_pos (Set.toFinite S)).mp (by omega)
  obtain ⟨u, hu⟩ := hne_empty
  have hS_er : (S \ {u}).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _), Set.ncard_sdiff_singleton_of_mem hu]
    omega
  obtain ⟨v, hv⟩ := hS_er
  have huv : u ≠ v := fun h ↦ hv.2 (by simp [h])
  have hu_iso : G.IsIsolated u := hS_sub hu
  have hv_iso : G.IsIsolated v := hS_sub hv.1
  rw [← Nat.cast_two, natCast_le_marcelloNumber_iff]
  intro j hj hr
  have hj_cases : j = 0 ∨ j = 1 := by omega
  rcases hj_cases with rfl | rfl
  · rw [marcelloReachable_zero_iff] at hr
    have hadj : (⊤ : SimpleGraph V).Adj u v := huv
    rw [hr] at hadj
    exact hu_iso v hadj
  · cases hr with
    | succ hstep hrest =>
      rw [marcelloReachable_zero_iff] at hrest
      subst hrest
      obtain ⟨f, hf_mem, _, _, heq⟩ := hstep.exists_edgeMap
      have hadj : (⊤ : SimpleGraph V).Adj u v := huv
      rw [heq, SimpleGraph.sup_adj, symmEdgesGraph_adj] at hadj
      rcases hadj with hG | ⟨_, hfv | hfu⟩
      · exact hu_iso v hG
      · exact ((mem_activeVertices_iff_not_isIsolated_not_isUniversal G u).mp
          (hf_mem u ⟨v, hfv⟩)).1 hu_iso
      · exact ((mem_activeVertices_iff_not_isIsolated_not_isUniversal G v).mp
          (hf_mem v ⟨u, hfu⟩)).1 hv_iso

/-- Erratum witness for Claim 5 (`\label{clm5}`, L261--263): `K_2 ⊕g K_2` has order `4`, is
non-complete and non-null, and has `4` pendant vertices, yet `\varpi(K_2 ⊕g K_2) = 1`. -/
theorem claim5_counterexample :
    let G : SimpleGraph (Fin 2 ⊕ Fin 2) := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
    Fintype.card (Fin 2 ⊕ Fin 2) = 4 ∧ G ≠ ⊤ ∧ G ≠ ⊥ ∧
      (∀ v, G.IsPendant v) ∧ {v : Fin 2 ⊕ Fin 2 | G.IsPendant v}.ncard = 4 ∧
      marcelloNumber G = 1 := by
  intro G
  have hp : ∀ v : Fin 2 ⊕ Fin 2, G.IsPendant v := fun v ↦ by
    rw [SimpleGraph.isPendant_iff, degree_eq_card_filter_adj]
    rcases v with i | i <;> fin_cases i <;> decide
  have hcard : {v : Fin 2 ⊕ Fin 2 | G.IsPendant v}.ncard = 4 := by
    have : {v : Fin 2 ⊕ Fin 2 | G.IsPendant v} = Set.univ :=
      Set.eq_univ_iff_forall.mpr hp
    rw [this, Set.ncard_univ, Nat.card_eq_fintype_card]; decide
  have hne_top : G ≠ ⊤ := fun h ↦ by
    have hadj : (⊤ : SimpleGraph (Fin 2 ⊕ Fin 2)).Adj (.inl 0) (.inr 0) := by decide
    rw [← h] at hadj
    exact SimpleGraph.not_adj_sum_inl_inr _ _ hadj
  have hne_bot : G ≠ ⊥ := fun h ↦ by
    have hadj : G.Adj (.inl 0) (.inl 1) := by decide
    rw [h] at hadj
    exact hadj
  refine ⟨by decide, hne_top, hne_bot, hp, hcard, ?_⟩
  refine le_antisymm ?_ (one_le_marcelloNumber_of_ne_top hne_top)
  have h1 : MarcelloGlobalStep G ⊤ := by
    refine marcelloGlobalStep_top_of_finsetMap
      (fun v ↦ match v with
        | .inl 0 => {.inr 0}
        | .inl 1 => {.inr 1}
        | .inr 0 => {.inl 1}
        | .inr 1 => {.inl 0}) ?_ ?_ ?_
    · rintro v ⟨w, _⟩
      simp only [degree_eq_card_filter_adj]
      rcases v with i | i <;> fin_cases i <;> decide
    · intro v
      simp only [degree_eq_card_filter_adj]
      rcases v with i | i <;> fin_cases i <;> decide
    · intro x y hne
      (rcases x with i | i <;> fin_cases i) <;>
        (rcases y with j | j <;> fin_cases j) <;>
        first | exact absurd rfl hne | decide
  exact marcelloNumber_le_natCast (MarcelloReachable.succ h1 MarcelloReachable.zero)

/-- Repaired sharp pendant-vertex obstruction: if the pendant vertices `P` satisfy
`|E(G[P])| + |P| < C(|P|, 2)`, then `\varpi(G) ≥ 2`. -/
theorem claim5_repaired_sharp {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpend : let P := Finset.univ.filter (fun v ↦ G.IsPendant v)
      (G.induce (↑P : Set V)).edgeFinset.card + P.card < P.card.choose 2) :
    2 ≤ marcelloNumber G := by
  let P : Finset V := Finset.univ.filter (fun v ↦ G.IsPendant v)
  change (G.induce (↑P : Set V)).edgeFinset.card + P.card < P.card.choose 2 at hpend
  classical
  have hcardP : Fintype.card (↑P : Set V) = P.card := by simp
  rw [← Nat.cast_two, natCast_le_marcelloNumber_iff]
  intro j hj hr
  have hj_cases : j = 0 ∨ j = 1 := by omega
  rcases hj_cases with rfl | rfl
  · rw [marcelloReachable_zero_iff] at hr
    have hind : (G.induce (↑P : Set V)) = ⊤ := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp [hr.symm]
    have hP0 : (G.induce (↑P : Set V)).edgeFinset.card = P.card.choose 2 := by
      have heq : (G.induce (↑P : Set V)).edgeFinset =
          (⊤ : SimpleGraph (↑P : Set V)).edgeFinset := by
        ext e; simp [SimpleGraph.mem_edgeFinset, hind]
      rw [heq, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hcardP]
    omega
  · cases hr with
    | succ hstep hrest =>
      rw [marcelloReachable_zero_iff] at hrest
      subst hrest
      obtain ⟨f, _, hf_card, _, heq⟩ := hstep.exists_edgeMap
      let E₀ : Finset (Sym2 (↑P : Set V)) := (G.induce (↑P : Set V)).edgeFinset
      let E_add : Finset (Sym2 (↑P : Set V)) :=
        P.attach.biUnion (fun v ↦
          (Finset.univ.filter (fun w : (↑P : Set V) ↦ w.1 ∈ f v.1)).image (fun w ↦ s(v, w)))
      have hsub : (⊤ : SimpleGraph (↑P : Set V)).edgeFinset ⊆ E₀ ∪ E_add := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
          have hxy : (⊤ : SimpleGraph V).Adj x.1 y.1 := Subtype.coe_ne_coe.mpr he
          rw [heq, SimpleGraph.sup_adj, symmEdgesGraph_adj] at hxy
          rw [Finset.mem_union]
          rcases hxy with hG | ⟨_, hy | hx⟩
          · exact Or.inl (SimpleGraph.mem_edgeFinset.mpr hG)
          · refine Or.inr (Finset.mem_biUnion.mpr ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, ?_⟩)
            exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
          · refine Or.inr (Finset.mem_biUnion.mpr ⟨⟨y.1, y.2⟩, Finset.mem_attach _ _, ?_⟩)
            exact Finset.mem_image.mpr
              ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, Sym2.eq_swap⟩
      have hcard_add : E_add.card ≤ P.card := by
        refine (Finset.card_biUnion_le).trans ?_
        have hsum : ∑ v ∈ P.attach,
            ((Finset.univ.filter (fun w : (↑P : Set V) ↦ w.1 ∈ f v.1)).image
              (fun w ↦ s(v, w))).card ≤ ∑ _ ∈ P.attach, 1 := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          refine (Finset.card_image_le).trans ?_
          have hinj : ((Finset.univ.filter (fun w : (↑P : Set V) ↦ w.1 ∈ f v.1)).image
              Subtype.val).card =
              (Finset.univ.filter (fun w : (↑P : Set V) ↦ w.1 ∈ f v.1)).card :=
            Finset.card_image_of_injective _ Subtype.val_injective
          rw [← hinj, ← Set.ncard_coe_finset]
          have hsub_f : (↑((Finset.univ.filter (fun w : (↑P : Set V) ↦ w.1 ∈ f v.1)).image
              Subtype.val) : Set V) ⊆ f v.1 := by
            intro z hz
            simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
              Set.mem_image, Set.mem_ofPred_eq] at hz
            rcases hz with ⟨w, hw, rfl⟩
            exact hw
          have hle_deg := (Set.ncard_le_ncard hsub_f (Set.toFinite _)).trans (hf_card v.1)
          rw [SimpleGraph.ncard_neighborSet] at hle_deg
          have hvP : G.IsPendant v.1 := (Finset.mem_filter.mp v.2).2
          rw [SimpleGraph.isPendant_iff] at hvP
          omega
        simpa using hsum
      have htop_card : (⊤ : SimpleGraph (↑P : Set V)).edgeFinset.card = P.card.choose 2 := by
        have h1 : (⊤ : SimpleGraph (↑P : Set V)).edgeFinset.card =
            (Fintype.card (↑P : Set V)).choose 2 :=
          SimpleGraph.card_edgeFinset_top_eq_card_choose_two
        rw [h1, hcardP]
      have hle := Finset.card_le_card hsub
      rw [htop_card] at hle
      have hu := Finset.card_union_le E₀ E_add
      dsimp only [E₀] at hle hu
      omega

/-- Repaired Claim 5 (unconditional): any finite graph with `5` or more pendant vertices has
`\varpi(G) ≥ 2`. -/
theorem claim5_repaired_five_pendants {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h5 : 5 ≤ {v : V | G.IsPendant v}.ncard) : 2 ≤ marcelloNumber G := by
  classical
  let P : Finset V := Finset.univ.filter (fun v ↦ G.IsPendant v)
  have hP_card : 5 ≤ P.card := by
    have hP_set : {v : V | G.IsPendant v} = ↑P := by ext v; simp [P]
    rwa [hP_set, Set.ncard_coe_finset] at h5
  refine claim5_repaired_sharp ?_
  dsimp only
  change (G.induce (↑P : Set V)).edgeFinset.card + P.card < P.card.choose 2
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (G := G.induce (↑P : Set V))
  have hdeg_le : ∑ v : (↑P : Set V), (G.induce (↑P : Set V)).degree v ≤ P.card := by
    have h1 : ∀ v : (↑P : Set V), (G.induce (↑P : Set V)).degree v ≤ 1 := fun v ↦ by
      have hvP : G.IsPendant v.1 := (Finset.mem_filter.mp v.2).2
      rw [SimpleGraph.isPendant_iff] at hvP
      rw [← hvP]
      have himg : ((G.induce (↑P : Set V)).neighborFinset v).image Subtype.val ⊆
          G.neighborFinset v.1 := fun w hw ↦ by
        simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset] at hw ⊢
        rcases hw with ⟨u, hu, rfl⟩
        exact hu
      have hci := Finset.card_image_of_injective
        ((G.induce (↑P : Set V)).neighborFinset v) Subtype.val_injective
      simpa [SimpleGraph.card_neighborFinset_eq_degree, hci] using Finset.card_le_card himg
    calc ∑ v : (↑P : Set V), (G.induce (↑P : Set V)).degree v
        ≤ ∑ _ : (↑P : Set V), 1 := Finset.sum_le_sum fun v _ ↦ h1 v
      _ = P.card := by simp
  have hp1 : 1 ≤ P.card := by omega
  have h2 : 2 * ((G.induce (↑P : Set V)).edgeFinset.card + P.card) + 1 <
      P.card * (P.card - 1) := by
    zify [hp1] at hP_card hhand hdeg_le ⊢
    nlinarith
  rw [Nat.choose_two_right]
  omega

/-- Repaired Claim 5 (connected graphs): any connected graph of order `n ≥ 3` with `4` or more
pendant vertices has `\varpi(G) ≥ 2`. -/
theorem claim5_repaired_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (h4 : 4 ≤ {v : V | G.IsPendant v}.ncard) : 2 ≤ marcelloNumber G := by
  classical
  let P : Finset V := Finset.univ.filter (fun v ↦ G.IsPendant v)
  have hP_card : 4 ≤ P.card := by
    have hP_set : {v : V | G.IsPendant v} = ↑P := by ext v; simp [P]
    rwa [hP_set, Set.ncard_coe_finset] at h4
  refine claim5_repaired_sharp ?_
  dsimp only
  change (G.induce (↑P : Set V)).edgeFinset.card + P.card < P.card.choose 2
  have hno_edge : (G.induce (↑P : Set V)).edgeFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset] at he
      have hx : G.IsPendant x.1 := (Finset.mem_filter.mp x.2).2
      have hy : G.IsPendant y.1 := (Finset.mem_filter.mp y.2).2
      have hreach_sub : ∀ (a z : V), G.Walk a z → (a = x.1 ∨ a = y.1) → z = x.1 ∨ z = y.1 := by
        intro a z w ha
        induction w with
        | nil => exact ha
        | @cons u v w' huv rest ih =>
          refine ih ?_
          rcases ha with rfl | rfl
          · have h1 := hx.neighborFinset_eq_singleton he
            have hv := (SimpleGraph.mem_neighborFinset G x.1 v).mpr huv
            rw [h1, Finset.mem_singleton] at hv
            exact Or.inr hv
          · have h1 := hy.neighborFinset_eq_singleton he.symm
            have hv := (SimpleGraph.mem_neighborFinset G y.1 v).mpr huv
            rw [h1, Finset.mem_singleton] at hv
            exact Or.inl hv
      have hcard_univ : Fintype.card V ≤ ({x.1, y.1} : Finset V).card := by
        refine Finset.card_le_card fun z _ ↦ ?_
        obtain ⟨w⟩ := hconn x.1 z
        rcases hreach_sub x.1 z w (Or.inl rfl) with rfl | rfl <;> simp
      have hcard2 : ({x.1, y.1} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
  have hp1 : 1 ≤ P.card := by omega
  have h2 : 2 * P.card + 1 < P.card * (P.card - 1) := by
    zify [hp1] at hP_card ⊢
    nlinarith
  rw [hno_edge, Finset.card_empty, zero_add, Nat.choose_two_right]
  omega

end Claims2To5

end Papers.arxiv_2507_02015
