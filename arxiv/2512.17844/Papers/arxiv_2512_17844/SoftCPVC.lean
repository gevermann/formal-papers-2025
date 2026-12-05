module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Samir Khuller, Emilie Rivkin,
   "Capacitated Partition Vertex Cover and Partition Edge Cover", arXiv:2512.17844,
   https://arxiv.org/abs/2512.17844. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17844.HardCPVC

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soft-Capacitated Weighted Partition Vertex Cover (`sec:sc-pvc`, `thm:CVC1`)

This module formalizes Section 2 of Dabas–Khuller–Rivkin (`arXiv:2512.17844`, `main.tex:226-386`):

## Main definitions

- `CPVCInstance.lpmOptLP`, `CPVCInstance.lpmOptInt`: fractional and integral optimal values of
  `LP-M` (`main.tex:244-253`) associated with a guessed top-`ω` vertex set `V_ω`.
- `lpsMTilde`, `lpsFTilde`, `lpsGamma`, `lpsRhoTilde`, `IsLPSFeasible`, `LPSRow`, `lpsMatrix`,
  `lpsRhs`, `lpsObj`: the sparse LP (`LP-S`, `main.tex:334-347`) and its matrix formulation.

## Main results

- `lem_op`: **Lemma `lem:op`** (`main.tex:276-278`), `OPT'_LP ≤ OPT'_I = OPT` for the top-`ω` guess.
- `lem_phi`: **Lemma `lem:phi`** (`main.tex:282-290`), single-endpoint responsibility concentration
  with `x̃_v = f · x'_v`, `ỹ_{e, φ(e)} = min(1, f · y'_{e, φ(e)})`, preserving `LP-M` feasibility
  and multiplying cost by at most `f`.
- `lem_sparse_opt`: **Lemma `lem:sparse-opt`** (`main.tex:349-351`), `LP-S` admits a feasible
  solution of objective value at least `ρ̃_1`.
- `lem_sparse_fractional_count`: **Lemma (`main.tex:362-364`)**, an optimal basic feasible vertex
  `α'` of `LP-S` has at most `ω` strictly fractional entries `0 < α'_v < 1`.
- `thm_CVC1`: **Theorem `thm:CVC1`** (`main.tex:188-191`), unconditional `(f + 1)`-approximation
  for weighted soft-capacitated C-PVC for all `1 ≤ I.rank` via top-`ω` vertex guessing
  (`≤ (|V| + 1)^ω` guesses) combined with the soft-capacitated iterative rounding driver
  (`ir_driver` with `isHard = false`, at most `|V| + |E|` iterations per guess) and Edmonds–Karp
  integral assignment recovery (`lem:flow`).

For compiling counterexamples to the `x̃_v` formula at `main.tex:302` and the `LP-S` rounding
step at `main.tex:360-384`, see `Papers.arxiv_2512_17844.SoftCPVCCounterexamples`.
-/

public section

namespace Papers.arxiv_2512_17844

open Finset Matrix

section SoftCPVC

variable {V : Type*} [Fintype V] [DecidableEq V] {ω : ℕ}

/-! ### Part 1: Top-`ω` Vertex Guessing and Lemma `lem:op` -/

omit [Fintype V] in
/-- Any finite vertex subset `S` of cardinality at least `k` contains a size-`k` subset `V_k` of
maximum-weight vertices: every `v ∈ S \ V_k` has weight at most every `u ∈ V_k`. -/
theorem exists_topWeight_subset (I : CPVCInstance V ω) :
    ∀ (S : Finset V) (k : ℕ), k ≤ S.card →
      ∃ Vk ⊆ S, Vk.card = k ∧ ∀ u ∈ Vk, ∀ v ∈ S \ Vk, I.weight v ≤ I.weight u := by
  intro S k
  induction k generalizing S with
  | zero =>
    intro _
    exact ⟨∅, Finset.empty_subset _, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | succ k ih =>
    intro hle
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨vMax, hvMax_mem, hvMax_max⟩ := Finset.exists_max_image S I.weight hSne
    have hcard_er : k ≤ (S.erase vMax).card := by
      rw [Finset.card_erase_of_mem hvMax_mem]; omega
    obtain ⟨V0, hV0_sub, hV0_card, hV0_top⟩ := ih (S.erase vMax) hcard_er
    have hvMax_not : vMax ∉ V0 := fun h ↦ (Finset.mem_erase.1 (hV0_sub h)).1 rfl
    refine ⟨insert vMax V0,
      Finset.insert_subset hvMax_mem (hV0_sub.trans (Finset.erase_subset _ _)),
      by rw [Finset.card_insert_of_notMem hvMax_not, hV0_card], ?_⟩
    intro u hu v hv
    have hv' := Finset.mem_sdiff.1 hv
    have hv_ne : v ≠ vMax := fun h ↦ hv'.2 (h ▸ Finset.mem_insert_self _ _)
    have hv_not0 : v ∉ V0 := fun h ↦ hv'.2 (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.1 hu with rfl | hu0
    · exact hvMax_max v hv'.1
    · exact hV0_top u hu0 v (Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hv_ne, hv'.1⟩, hv_not0⟩)

omit [Fintype V] [DecidableEq V] in
/-- Weight domination bound: if `|W| ≤ |V_ω|` and `W` avoids `I.forbidden V_ω`, then
`∑_{w ∈ W} w_w ≤ ∑_{v ∈ V_ω} w_v`. -/
theorem sum_weight_le_of_not_forbidden (I : CPVCInstance V ω) (W Vω : Finset V)
    (hcard : W.card ≤ Vω.card) (hnot : ∀ w ∈ W, w ∉ I.forbidden Vω) :
    ∑ w ∈ W, I.weight w ≤ ∑ v ∈ Vω, I.weight v := by
  classical
  have hW_eq : W = (W ∩ Vω) ∪ (W \ Vω) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hV_eq : Vω = (W ∩ Vω) ∪ (Vω \ W) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdW : Disjoint (W ∩ Vω) (W \ Vω) :=
    Finset.disjoint_left.2 fun x h1 h2 ↦ (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
  have hdV : Disjoint (W ∩ Vω) (Vω \ W) :=
    Finset.disjoint_left.2 fun x h1 h2 ↦ (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).1
  have hcard_diff : (W \ Vω).card ≤ (Vω \ W).card := by
    have h1 : W.card = (W ∩ Vω).card + (W \ Vω).card := by
      conv_lhs => rw [hW_eq]
      exact Finset.card_union_of_disjoint hdW
    have h2 : Vω.card = (W ∩ Vω).card + (Vω \ W).card := by
      conv_lhs => rw [hV_eq]
      exact Finset.card_union_of_disjoint hdV
    omega
  have hsumW : ∑ w ∈ W, I.weight w =
      (∑ x ∈ W ∩ Vω, I.weight x) + (∑ w ∈ W \ Vω, I.weight w) := by
    conv_lhs => rw [hW_eq]
    exact Finset.sum_union hdW
  have hsumV : ∑ v ∈ Vω, I.weight v =
      (∑ x ∈ W ∩ Vω, I.weight x) + (∑ v ∈ Vω \ W, I.weight v) := by
    conv_lhs => rw [hV_eq]
    exact Finset.sum_union hdV
  rw [hsumW, hsumV]
  have hdiff_le : ∑ w ∈ W \ Vω, I.weight w ≤ ∑ v ∈ Vω \ W, I.weight v := by
    by_cases hne : (W \ Vω).Nonempty
    · have hVne : (Vω \ W).Nonempty :=
        Finset.card_pos.1 (lt_of_lt_of_le (Finset.card_pos.2 hne) hcard_diff)
      obtain ⟨uMin, huMin_mem, huMin_min⟩ := Finset.exists_min_image (Vω \ W) I.weight hVne
      have huMin_Vω : uMin ∈ Vω := (Finset.mem_sdiff.1 huMin_mem).1
      have h1 : ∑ w ∈ W \ Vω, I.weight w ≤ ((W \ Vω).card : ℝ) * I.weight uMin := by
        calc ∑ w ∈ W \ Vω, I.weight w
            ≤ ∑ _w ∈ W \ Vω, I.weight uMin := by
              refine Finset.sum_le_sum fun w hw ↦ ?_
              have hw' := Finset.mem_sdiff.1 hw
              by_contra hlt
              push Not at hlt
              exact hnot w hw'.1 ⟨hw'.2, uMin, huMin_Vω, hlt⟩
          _ = ((W \ Vω).card : ℝ) * I.weight uMin := by simp [nsmul_eq_mul]
      have h2 : ((W \ Vω).card : ℝ) * I.weight uMin ≤ ((Vω \ W).card : ℝ) * I.weight uMin :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_diff) (I.weight_nonneg uMin)
      have h3 : ((Vω \ W).card : ℝ) * I.weight uMin ≤ ∑ v ∈ Vω \ W, I.weight v := by
        calc ((Vω \ W).card : ℝ) * I.weight uMin
            = ∑ _v ∈ Vω \ W, I.weight uMin := by simp [nsmul_eq_mul]
          _ ≤ ∑ v ∈ Vω \ W, I.weight v := Finset.sum_le_sum fun v hv ↦ huMin_min v hv
      exact (h1.trans h2).trans h3
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      exact Finset.sum_nonneg fun v _ ↦ I.weight_nonneg v
  linarith

namespace CPVCInstance

omit [DecidableEq V] in
/-- Fractional optimal value `OPT'_LP` of `LP-M(V_ω)` (`main.tex:244-253, 277`). -/
noncomputable def lpmOptLP (I : CPVCInstance V ω) (Vω : Finset V) : ℝ :=
  sInf {c : ℝ | ∃ x y, I.IsLPMFeasible Vω x y ∧ I.fracCost x = c}

omit [DecidableEq V] in
/-- Integral optimal value `OPT'_I` of `LP-M(V_ω)` (`main.tex:277`). -/
noncomputable def lpmOptInt (I : CPVCInstance V ω) (Vω : Finset V) : ℝ :=
  sInf {c : ℝ | ∃ sol, I.IsSoftFeasibleSol sol ∧
    (∀ v ∈ Vω, 1 ≤ sol.x v) ∧ (∀ v ∈ I.forbidden Vω, sol.x v = 0) ∧ I.cost sol.x = c}

end CPVCInstance

omit [DecidableEq V] in
/-- **Lemma `lem:op` (`main.tex:276-278`)**: For any optimal soft-capacitated solution `solOpt`
using at least `ω` distinct vertices, choosing `V_ω` to be the `ω` most expensive vertices in the
support of `solOpt` satisfies `OPT'_LP ≤ OPT'_I = OPT`. -/
theorem lem_op (I : CPVCInstance V ω) {solOpt : CPVCSolution V}
    (hOpt : I.IsSoftFeasibleSol solOpt) (hOptCost : I.cost solOpt.x = I.softOpt)
    (hSupp : ω ≤ (Finset.univ.filter fun v : V ↦ 0 < solOpt.x v).card) :
    ∃ Vω : Finset V,
      Vω.card = ω ∧
      (∀ v ∈ Vω, 1 ≤ solOpt.x v) ∧
      (∀ v ∈ I.forbidden Vω, solOpt.x v = 0) ∧
      I.lpmOptLP Vω ≤ I.lpmOptInt Vω ∧
      I.lpmOptInt Vω = I.softOpt := by
  classical
  let supp := Finset.univ.filter fun v : V ↦ 0 < solOpt.x v
  obtain ⟨Vω, hVω_sub, hVω_card, hVω_top⟩ := exists_topWeight_subset I supp ω hSupp
  have h1 : ∀ v ∈ Vω, 1 ≤ solOpt.x v := fun v hv ↦ (Finset.mem_filter.1 (hVω_sub hv)).2
  have hforb : ∀ v ∈ I.forbidden Vω, solOpt.x v = 0 := by
    intro v ⟨hvNot, u, huVω, hlt⟩
    by_contra hne
    have hvS : v ∈ supp := Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
    have hle := hVω_top u huVω v (Finset.mem_sdiff.2 ⟨hvS, hvNot⟩)
    linarith
  have hOpt_in_int : I.softOpt ∈ {c : ℝ | ∃ sol, I.IsSoftFeasibleSol sol ∧
      (∀ v ∈ Vω, 1 ≤ sol.x v) ∧ (∀ v ∈ I.forbidden Vω, sol.x v = 0) ∧ I.cost sol.x = c} :=
    ⟨solOpt, hOpt, h1, hforb, hOptCost⟩
  have hbdd_LP : BddBelow {c : ℝ | ∃ x y, I.IsLPMFeasible Vω x y ∧ I.fracCost x = c} :=
    ⟨0, by rintro _ ⟨x, _, hf, rfl⟩; exact I.fracCost_nonneg hf.frac.x_nonneg⟩
  have hbdd_int : BddBelow {c : ℝ | ∃ sol, I.IsSoftFeasibleSol sol ∧
      (∀ v ∈ Vω, 1 ≤ sol.x v) ∧ (∀ v ∈ I.forbidden Vω, sol.x v = 0) ∧ I.cost sol.x = c} :=
    ⟨0, by rintro _ ⟨sol, _, _, _, rfl⟩; exact I.cost_nonneg sol.x⟩
  have hsub : {c : ℝ | ∃ sol, I.IsSoftFeasibleSol sol ∧
      (∀ v ∈ Vω, 1 ≤ sol.x v) ∧ (∀ v ∈ I.forbidden Vω, sol.x v = 0) ∧ I.cost sol.x = c} ⊆
      {c : ℝ | ∃ x y, I.IsLPMFeasible Vω x y ∧ I.fracCost x = c} := by
    rintro c ⟨sol, hsol, hge1, hzero, rfl⟩
    have hyF := (I.isFracFeasible_of_softSol hsol).1
    refine ⟨fun v ↦ (sol.x v : ℝ), _, ⟨hyF, fun v hv ↦ by exact_mod_cast hge1 v hv,
      fun v hv ↦ by exact_mod_cast hzero v hv⟩, rfl⟩
  have hLP_le_int : I.lpmOptLP Vω ≤ I.lpmOptInt Vω :=
    csInf_le_csInf hbdd_LP ⟨I.softOpt, hOpt_in_int⟩ hsub
  have hint_eq : I.lpmOptInt Vω = I.softOpt := by
    refine le_antisymm (csInf_le hbdd_int hOpt_in_int) ?_
    refine le_csInf ⟨I.softOpt, hOpt_in_int⟩ ?_
    rintro c ⟨sol, hsol, _, _, rfl⟩
    exact I.softOpt_le_cost hsol
  exact ⟨Vω, hVω_card, h1, hforb, hLP_le_int, hint_eq⟩

/-! ### Part 2: Edge Responsibility Concentration (`lem:phi`) -/

omit [DecidableEq V] in
/-- **Lemma `lem:phi` (`main.tex:282-290`)**: Given any feasible `LP-M(V_ω)` solution `(x', y')`
and `1 ≤ I.rank`, concentrating each hyperedge's fractional coverage onto an endpoint
`φ(e) ∈ argmax_{v ∈ e} y'_{e, v}` with `ỹ_{e, φ(e)} = min(1, f · y'_{e, φ(e)})` and
`x̃_v = f · x'_v` yields a feasible `LP-M(V_ω)` solution `(x̃, ỹ)` with cost at most
`f · cost(x')`. -/
theorem lem_phi (I : CPVCInstance V ω) (Vω : Finset V) (hRank : 1 ≤ I.rank)
    {x' : V → ℝ} {y' : Set V → V → ℝ} (hfeas : I.IsLPMFeasible Vω x' y') :
    ∃ (xtilde : V → ℝ) (ytilde : Set V → V → ℝ) (phi : {e : Set V // e ∈ I.H.edgeSet} → V),
      I.fracCost xtilde ≤ (I.rank : ℝ) * I.fracCost x' ∧
      (∀ e : {e : Set V // e ∈ I.H.edgeSet}, phi e ∈ e.1) ∧
      I.IsLPMFeasible Vω xtilde ytilde ∧
      (∀ (e : Set V) (he : e ∈ I.H.edgeSet) (v : V), v ≠ phi ⟨e, he⟩ → ytilde e v = 0) ∧
      (∀ (e : Set V) (he : e ∈ I.H.edgeSet),
        ytilde e (phi ⟨e, he⟩) = min 1 ((I.rank : ℝ) * y' e (phi ⟨e, he⟩))) ∧
      xtilde = fun v ↦ (I.rank : ℝ) * x' v := by
  classical
  have hf_pos : (0 : ℝ) < (I.rank : ℝ) := by exact_mod_cast (by omega : 0 < I.rank)
  have hf_ge1 : (1 : ℝ) ≤ (I.rank : ℝ) := by exact_mod_cast hRank
  have hphi_ex (e : {e : Set V // e ∈ I.H.edgeSet}) :
      ∃ v ∈ Finset.univ.filter (· ∈ e.1),
        ∀ u ∈ Finset.univ.filter (· ∈ e.1), y' e.1 u ≤ y' e.1 v := by
    obtain ⟨v0, hv0⟩ := I.nonempty_edges e.1 e.2
    exact Finset.exists_max_image (Finset.univ.filter (· ∈ e.1)) (y' e.1)
      ⟨v0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv0⟩⟩
  let phi : {e : Set V // e ∈ I.H.edgeSet} → V := fun e ↦ (hphi_ex e).choose
  have hphi_mem (e : {e : Set V // e ∈ I.H.edgeSet}) : phi e ∈ e.1 :=
    (Finset.mem_filter.1 (hphi_ex e).choose_spec.1).2
  have hphi_max (e : {e : Set V // e ∈ I.H.edgeSet}) {u : V} (hu : u ∈ e.1) :
      y' e.1 u ≤ y' e.1 (phi e) :=
    (hphi_ex e).choose_spec.2 u (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩)
  let xtilde : V → ℝ := fun v ↦ (I.rank : ℝ) * x' v
  let ytilde : Set V → V → ℝ := fun e v ↦
    if he : e ∈ I.H.edgeSet then
      if v = phi ⟨e, he⟩ then min 1 ((I.rank : ℝ) * y' e v) else 0
    else 0
  have hytilde_le_fy (e : Set V) (v : V) : ytilde e v ≤ (I.rank : ℝ) * y' e v := by
    dsimp only [ytilde]
    split_ifs with he hv
    · exact min_le_right _ _
    · exact mul_nonneg hf_pos.le (hfeas.frac.y_nonneg e v)
    · exact mul_nonneg hf_pos.le (hfeas.frac.y_nonneg e v)
  have hcost : I.fracCost xtilde = (I.rank : ℝ) * I.fracCost x' :=
    I.fracCost_const_mul (I.rank : ℝ) x'
  have hLPM : I.IsLPMFeasible Vω xtilde ytilde := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro v; exact mul_nonneg hf_pos.le (hfeas.frac.x_nonneg v)
    · intro e v
      dsimp only [ytilde]
      split_ifs with he hv
      · exact le_min zero_le_one (mul_nonneg hf_pos.le (hfeas.frac.y_nonneg e v))
      · exact le_rfl
      · exact le_rfl
    · intro e v hor
      dsimp only [ytilde]
      rcases hor with he | hve
      · simp [he]
      · split_ifs with he hv
        · exact absurd (hv ▸ hphi_mem ⟨e, he⟩) hve
        · rfl
        · rfl
    · intro e he
      rw [Finset.sum_eq_single (phi ⟨e, he⟩)]
      · simp only [ytilde, he, ↓reduceDIte, ↓reduceIte]; exact min_le_left _ _
      · intro v _ hne; simp [ytilde, he, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro g
      refine (hfeas.frac.group_cov g).trans (Finset.sum_le_sum fun e he ↦ ?_)
      have heE : e ∈ I.H.edgeSet := (I.mem_groupEdges.1 he).1
      have hsum_yt : ∑ v : V, ytilde e v = min 1 ((I.rank : ℝ) * y' e (phi ⟨e, heE⟩)) := by
        rw [Finset.sum_eq_single (phi ⟨e, heE⟩)]
        · simp [ytilde, heE]
        · intro v _ hne; simp [ytilde, heE, hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hsum_yt]
      refine le_min (hfeas.frac.edge_sum_le e heE) ?_
      have hsum_e : ∑ v : V, y' e v = ∑ v ∈ Finset.univ.filter (· ∈ e), y' e v := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs with hve
        · rfl
        · exact hfeas.frac.y_zero e v (Or.inr hve)
      have hcard_le : (Finset.univ.filter (· ∈ e)).card ≤ I.rank := by
        have hcoe : ((Finset.univ.filter (· ∈ e) : Finset V) : Set V) = e := by
          ext v; simp
        calc (Finset.univ.filter (· ∈ e)).card
            = ((Finset.univ.filter (· ∈ e) : Finset V) : Set V).ncard :=
              (Set.ncard_coe_finset _).symm
          _ = e.ncard := by rw [hcoe]
          _ ≤ I.rank := I.card_le_rank heE
      calc ∑ v : V, y' e v
          = ∑ v ∈ Finset.univ.filter (· ∈ e), y' e v := hsum_e
        _ ≤ ∑ _v ∈ Finset.univ.filter (· ∈ e), y' e (phi ⟨e, heE⟩) :=
            Finset.sum_le_sum fun v hv ↦ hphi_max ⟨e, heE⟩ (Finset.mem_filter.1 hv).2
        _ = ((Finset.univ.filter (· ∈ e)).card : ℝ) * y' e (phi ⟨e, heE⟩) := by simp [nsmul_eq_mul]
        _ ≤ (I.rank : ℝ) * y' e (phi ⟨e, heE⟩) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le)
              (hfeas.frac.y_nonneg e (phi ⟨e, heE⟩))
    · intro v
      calc ∑ e ∈ I.edgeFinset, ytilde e v
          ≤ ∑ e ∈ I.edgeFinset, (I.rank : ℝ) * y' e v :=
            Finset.sum_le_sum fun e _ ↦ hytilde_le_fy e v
        _ = (I.rank : ℝ) * ∑ e ∈ I.edgeFinset, y' e v := (Finset.mul_sum _ _ _).symm
        _ ≤ (I.rank : ℝ) * ((I.cap v : ℝ) * x' v) :=
            mul_le_mul_of_nonneg_left (hfeas.frac.cap_le v) hf_pos.le
        _ = (I.cap v : ℝ) * xtilde v := by dsimp only [xtilde]; ring
    · intro e he v hve
      exact (hytilde_le_fy e v).trans
        (mul_le_mul_of_nonneg_left (hfeas.frac.y_le_x e he v hve) hf_pos.le)
    · intro v hv
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (I.rank : ℝ) * x' v :=
            mul_le_mul hf_ge1 (hfeas.one_le_guessed v hv) zero_le_one hf_pos.le
    · intro v hv; simp [xtilde, hfeas.zero_forbidden v hv]
  exact ⟨xtilde, ytilde, phi, hcost.le, hphi_mem, hLPM,
    fun e he v hne ↦ by simp [ytilde, he, hne],
    fun e he ↦ by simp [ytilde, he], rfl⟩

/-! ### Part 3: Sparse LP (`LP-S`), `lem:sparse-opt`, and Fractional-Variable Count -/

omit [Fintype V] [DecidableEq V] in
/-- Integral multiplicity `m̃_v = ⌊x̃_v⌋` (`main.tex:334`). -/
@[expose] noncomputable def lpsMTilde (xtilde : V → ℝ) (v : V) : ℕ :=
  Nat.floor (xtilde v)

omit [Fintype V] [DecidableEq V] in
theorem lpsMTilde_eq_floor (xtilde : V → ℝ) (v : V) :
    lpsMTilde xtilde v = Nat.floor (xtilde v) :=
  rfl

omit [Fintype V] [DecidableEq V] in
/-- Fractional multiplicity `f̃_v = x̃_v - m̃_v ∈ [0, 1)` (`main.tex:334`). -/
@[expose] noncomputable def lpsFTilde (xtilde : V → ℝ) (v : V) : ℝ :=
  xtilde v - (lpsMTilde xtilde v : ℝ)

omit [Fintype V] [DecidableEq V] in
theorem lpsFTilde_eq_sub (xtilde : V → ℝ) (v : V) :
    lpsFTilde xtilde v = xtilde v - (lpsMTilde xtilde v : ℝ) :=
  rfl

omit [DecidableEq V] in
/-- Promised coverage share `γ_{g, v} = c_{g, v} / (k_v x̃_v)` (`main.tex:336`). -/
@[expose] noncomputable def lpsGamma (I : CPVCInstance V ω)
    (xtilde : V → ℝ) (ytilde : Set V → V → ℝ) (g : Fin ω) (v : V) : ℝ :=
  (∑ e ∈ I.groupEdges g, ytilde e v) / ((I.cap v : ℝ) * xtilde v)

omit [DecidableEq V] in
/-- Remaining coverage requirement `ρ̃_g = ρ_g - ∑_{v ∈ V} k_v γ_{g, v} m̃_v` (`main.tex:338`). -/
@[expose] noncomputable def lpsRhoTilde (I : CPVCInstance V ω)
    (xtilde : V → ℝ) (ytilde : Set V → V → ℝ) (g : Fin ω) : ℝ :=
  (I.req g : ℝ) - ∑ v : V, (I.cap v : ℝ) * lpsGamma I xtilde ytilde g v * (lpsMTilde xtilde v : ℝ)

omit [DecidableEq V] in
/-- Feasibility for the sparse LP (`LP-S`, `main.tex:341-347`) with objective group `g0`. -/
structure IsLPSFeasible (I : CPVCInstance V ω) (Vω : Finset V)
    (xtilde : V → ℝ) (ytilde : Set V → V → ℝ) (g0 : Fin ω) (α : V → ℝ) : Prop where
  /-- Remaining group coverage constraints for `g ≠ g0`. -/
  group_cov : ∀ g : Fin ω, g ≠ g0 →
    lpsRhoTilde I xtilde ytilde g ≤ ∑ v : V, (I.cap v : ℝ) * lpsGamma I xtilde ytilde g v * α v
  /-- Budget constraint `∑_v w_v α_v ≤ ∑_v w_v f̃_v`. -/
  budget : ∑ v : V, I.weight v * α v ≤ ∑ v : V, I.weight v * lpsFTilde xtilde v
  /-- Lower bound `0 ≤ α_v`. -/
  alpha_nonneg : ∀ v : V, 0 ≤ α v
  /-- Upper bound `α_v ≤ 1`. -/
  alpha_le_one : ∀ v : V, α v ≤ 1
  /-- Forbidden vertices fixed to zero (`α_v = 0` for `v ∈ V_∞`). -/
  alpha_zero_forbidden : ∀ v ∈ I.forbidden Vω, α v = 0

omit [DecidableEq V] in
/-- Key identity: for any feasible `(x̃, ỹ)`, `k_v · γ_{g, v} · x̃_v = ∑_{e ∈ E_g} ỹ_{e, v}`. -/
theorem cap_mul_lpsGamma_mul_x (I : CPVCInstance V ω) {xtilde : V → ℝ} {ytilde : Set V → V → ℝ}
    (hF : I.IsFracFeasible xtilde ytilde) (g : Fin ω) (v : V) :
    (I.cap v : ℝ) * lpsGamma I xtilde ytilde g v * xtilde v =
      ∑ e ∈ I.groupEdges g, ytilde e v := by
  by_cases hx0 : xtilde v = 0
  · simp only [lpsGamma, hx0, mul_zero, div_zero]
    symm
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hcap := hF.cap_le v
    rw [hx0, mul_zero] at hcap
    have hsum0 : ∑ e' ∈ I.edgeFinset, ytilde e' v = 0 :=
      le_antisymm hcap (Finset.sum_nonneg fun e' _ ↦ hF.y_nonneg e' v)
    have hmem : e ∈ I.edgeFinset := I.mem_edgeFinset.2 (I.mem_groupEdges.1 he).1
    exact (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ hF.y_nonneg e' v).1 hsum0 e hmem
  · have hcap_pos : (0 : ℝ) < (I.cap v : ℝ) := by exact_mod_cast I.cap_pos v
    have hdenom : (I.cap v : ℝ) * xtilde v ≠ 0 := mul_ne_zero hcap_pos.ne' hx0
    dsimp only [lpsGamma]
    have : (I.cap v : ℝ) * ((∑ e ∈ I.groupEdges g, ytilde e v) / ((I.cap v : ℝ) * xtilde v)) *
        xtilde v =
        (∑ e ∈ I.groupEdges g, ytilde e v) * (((I.cap v : ℝ) * xtilde v) /
          ((I.cap v : ℝ) * xtilde v)) := by ring
    rw [this, div_self hdenom, mul_one]

omit [DecidableEq V] in
/-- **Lemma `lem:sparse-opt` (`main.tex:349-351`)**: Setting `α_v = f̃_v` gives a feasible solution
to `LP-S` whose objective value is at least `ρ̃_{g0}`. -/
theorem lem_sparse_opt (I : CPVCInstance V ω) (Vω : Finset V)
    {xtilde : V → ℝ} {ytilde : Set V → V → ℝ} (hfeas : I.IsLPMFeasible Vω xtilde ytilde)
    (g0 : Fin ω) :
    IsLPSFeasible I Vω xtilde ytilde g0 (lpsFTilde xtilde) ∧
      lpsRhoTilde I xtilde ytilde g0 ≤
        ∑ v : V, (I.cap v : ℝ) * lpsGamma I xtilde ytilde g0 v * lpsFTilde xtilde v := by
  have hgrp_all (g : Fin ω) :
      lpsRhoTilde I xtilde ytilde g ≤
        ∑ v : V, (I.cap v : ℝ) * lpsGamma I xtilde ytilde g v * lpsFTilde xtilde v := by
    have hsum_eq :
        (∑ v : V, (I.cap v : ℝ) * lpsGamma I xtilde ytilde g v * lpsFTilde xtilde v) +
        (∑ v : V, (I.cap v : ℝ) * lpsGamma I xtilde ytilde g v * (lpsMTilde xtilde v : ℝ)) =
        ∑ e ∈ I.groupEdges g, ∑ v : V, ytilde e v := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ v : V,
          (I.cap v : ℝ) * lpsGamma I xtilde ytilde g v * lpsFTilde xtilde v +
          (I.cap v : ℝ) * lpsGamma I xtilde ytilde g v * (lpsMTilde xtilde v : ℝ) =
          ∑ e ∈ I.groupEdges g, ytilde e v := fun v ↦ by
        rw [← mul_add, lpsFTilde, sub_add_cancel]
        exact cap_mul_lpsGamma_mul_x I hfeas.frac g v
      rw [Finset.sum_congr rfl fun v _ ↦ h1 v, Finset.sum_comm]
    have hcov := hfeas.frac.group_cov g
    dsimp only [lpsRhoTilde]
    linarith
  refine ⟨⟨fun g _ ↦ hgrp_all g, le_rfl, fun v ↦ ?_, fun v ↦ ?_, fun v hv ↦ ?_⟩, hgrp_all g0⟩
  · dsimp only [lpsFTilde, lpsMTilde]
    linarith [Nat.floor_le (hfeas.frac.x_nonneg v)]
  · dsimp only [lpsFTilde, lpsMTilde]
    linarith [Nat.lt_floor_add_one (xtilde v)]
  · simp [lpsFTilde, lpsMTilde, hfeas.zero_forbidden v hv]

/-- Constraint row index type for the matrix representation of `LP-S` (`main.tex:341-347`). -/
inductive LPSRow (V : Type*) (ω : ℕ) (g0 : Fin ω) where
  | grp (g : {g : Fin ω // g ≠ g0})
  | budget
  | lb (v : V)
  | ub (v : V)

/-- Equivalence witnessing finiteness of `LPSRow`. -/
def lpsRowEquiv (V : Type*) (ω : ℕ) (g0 : Fin ω) :
    LPSRow V ω g0 ≃ {g : Fin ω // g ≠ g0} ⊕ Unit ⊕ V ⊕ V where
  toFun
    | .grp g => Sum.inl g
    | .budget => Sum.inr (Sum.inl ())
    | .lb v => Sum.inr (Sum.inr (Sum.inl v))
    | .ub v => Sum.inr (Sum.inr (Sum.inr v))
  invFun
    | Sum.inl g => .grp g
    | Sum.inr (Sum.inl ()) => .budget
    | Sum.inr (Sum.inr (Sum.inl v)) => .lb v
    | Sum.inr (Sum.inr (Sum.inr v)) => .ub v
  left_inv r := by cases r <;> rfl
  right_inv s := by rcases s with g | (⟨⟩ | v | v) <;> rfl

omit [DecidableEq V] in
noncomputable instance instFintypeLPSRow {g0 : Fin ω} : Fintype (LPSRow V ω g0) :=
  Fintype.ofEquiv _ (lpsRowEquiv V ω g0).symm

/-- Constraint matrix of `LP-S` (`A *ᵥ α ≤ b`). -/
@[expose] noncomputable def lpsMatrix (I : CPVCInstance V ω)
    (xtilde : V → ℝ) (ytilde : Set V → V → ℝ) (g0 : Fin ω) :
    Matrix (LPSRow V ω g0) V ℝ
  | .grp g, v => -((I.cap v : ℝ) * lpsGamma I xtilde ytilde g.1 v)
  | .budget, v => I.weight v
  | .lb v, u => if u = v then -1 else 0
  | .ub v, u => if u = v then 1 else 0

omit [DecidableEq V] in
/-- Right-hand side vector of `LP-S` (`A *ᵥ α ≤ b`). -/
@[expose] noncomputable def lpsRhs (I : CPVCInstance V ω) (Vω : Finset V)
    (xtilde : V → ℝ) (ytilde : Set V → V → ℝ) (g0 : Fin ω) :
    LPSRow V ω g0 → ℝ := by
  classical
  exact fun
  | .grp g => -lpsRhoTilde I xtilde ytilde g.1
  | .budget => ∑ v : V, I.weight v * lpsFTilde xtilde v
  | .lb _ => 0
  | .ub v => if v ∈ I.forbidden Vω then 0 else 1

theorem lpsMatrix_mulVec_lb (I : CPVCInstance V ω)
    (xtilde : V → ℝ) (ytilde : Set V → V → ℝ) (g0 : Fin ω) (α : V → ℝ) (v : V) :
    (lpsMatrix I xtilde ytilde g0 *ᵥ α) (.lb v) = -α v := by
  simp only [lpsMatrix, mulVec, dotProduct, ite_mul, neg_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem lpsMatrix_mulVec_budget (I : CPVCInstance V ω)
    (xtilde : V → ℝ) (ytilde : Set V → V → ℝ) (g0 : Fin ω) (α : V → ℝ) :
    (lpsMatrix I xtilde ytilde g0 *ᵥ α) .budget = ∑ v : V, I.weight v * α v :=
  rfl

omit [DecidableEq V] in
theorem lpsRhs_lb (I : CPVCInstance V ω) (Vω : Finset V)
    (xtilde : V → ℝ) (ytilde : Set V → V → ℝ) (g0 : Fin ω) (v : V) :
    lpsRhs I Vω xtilde ytilde g0 (.lb v) = 0 := by
  classical rfl

omit [DecidableEq V] in
theorem lpsRhs_budget (I : CPVCInstance V ω) (Vω : Finset V)
    (xtilde : V → ℝ) (ytilde : Set V → V → ℝ) (g0 : Fin ω) :
    lpsRhs I Vω xtilde ytilde g0 .budget = ∑ v : V, I.weight v * lpsFTilde xtilde v := by
  classical rfl

omit [DecidableEq V] in
/-- Objective vector of `LP-S` (`max c ⬝ᵥ α`). -/
@[expose] noncomputable def lpsObj (I : CPVCInstance V ω)
    (xtilde : V → ℝ) (ytilde : Set V → V → ℝ) (g0 : Fin ω) (v : V) : ℝ :=
  (I.cap v : ℝ) * lpsGamma I xtilde ytilde g0 v

theorem lpsMatrix_mulVec_le_iff (I : CPVCInstance V ω) (Vω : Finset V)
    (xtilde : V → ℝ) (ytilde : Set V → V → ℝ) (g0 : Fin ω) (α : V → ℝ) :
    lpsMatrix I xtilde ytilde g0 *ᵥ α ≤ lpsRhs I Vω xtilde ytilde g0 ↔
      IsLPSFeasible I Vω xtilde ytilde g0 α := by
  classical
  constructor
  · intro hle
    have hlb (v : V) : 0 ≤ α v := by
      have h := hle (.lb v)
      simp only [lpsMatrix, lpsRhs, mulVec, dotProduct, ite_mul, neg_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      linarith
    refine ⟨fun g hg ↦ ?_, ?_, hlb, fun v ↦ ?_, fun v hv ↦ ?_⟩
    · have h := hle (.grp ⟨g, hg⟩)
      simp only [lpsMatrix, lpsRhs, mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib] at h
      linarith
    · simpa [lpsMatrix, lpsRhs, mulVec, dotProduct] using hle .budget
    · have h := hle (.ub v)
      simp only [lpsMatrix, lpsRhs, mulVec, dotProduct, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      split_ifs at h
      · linarith
      · exact h
    · have h := hle (.ub v)
      simp only [lpsMatrix, lpsRhs, mulVec, dotProduct, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv] at h
      linarith [hlb v]
  · intro hF r
    cases r with
    | grp g =>
      simp only [lpsMatrix, lpsRhs, mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
      linarith [hF.group_cov g.1 g.2]
    | budget =>
      simpa [lpsMatrix, lpsRhs, mulVec, dotProduct] using hF.budget
    | lb v =>
      simp only [lpsMatrix, lpsRhs, mulVec, dotProduct, ite_mul, neg_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith [hF.alpha_nonneg v]
    | ub v =>
      simp only [lpsMatrix, lpsRhs, mulVec, dotProduct, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      split_ifs with hv
      · exact (hF.alpha_zero_forbidden v hv).le
      · exact hF.alpha_le_one v

/-- **Sparse LP Fractional-Variable Bound (`main.tex:362-364`)**: Every feasible `LP-S` instance
attains its maximum at a basic feasible vertex `α'` having at most `ω` strictly fractional entries
`0 < α'_v < 1`. -/
theorem lem_sparse_fractional_count (I : CPVCInstance V ω) (Vω : Finset V)
    {xtilde : V → ℝ} {ytilde : Set V → V → ℝ} (hfeas : I.IsLPMFeasible Vω xtilde ytilde)
    (g0 : Fin ω) :
    ∃ α' : V → ℝ,
      Matrix.IsVertex (lpsMatrix I xtilde ytilde g0) (lpsRhs I Vω xtilde ytilde g0) α' ∧
      IsLPSFeasible I Vω xtilde ytilde g0 α' ∧
      (∀ α, IsLPSFeasible I Vω xtilde ytilde g0 α →
        lpsObj I xtilde ytilde g0 ⬝ᵥ α ≤ lpsObj I xtilde ytilde g0 ⬝ᵥ α') ∧
      lpsRhoTilde I xtilde ytilde g0 ≤ lpsObj I xtilde ytilde g0 ⬝ᵥ α' ∧
      (Finset.univ.filter fun v : V ↦ 0 < α' v ∧ α' v < 1).card ≤ ω := by
  classical
  let A := lpsMatrix I xtilde ytilde g0
  let b := lpsRhs I Vω xtilde ytilde g0
  let c := lpsObj I xtilde ytilde g0
  obtain ⟨hF0, hObj0⟩ := lem_sparse_opt I Vω hfeas g0
  have hP : ∃ α, A *ᵥ α ≤ b := ⟨lpsFTilde xtilde, (lpsMatrix_mulVec_le_iff _ _ _ _ _ _).2 hF0⟩
  have hbdd : BddAbove ((c ⬝ᵥ ·) '' {α | A *ᵥ α ≤ b}) := by
    refine ⟨∑ v : V, |c v|, ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    have hαF := (lpsMatrix_mulVec_le_iff _ _ _ _ _ _).1 hα
    exact Finset.sum_le_sum fun v _ ↦ by
      calc c v * α v ≤ |c v| * α v :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hαF.alpha_nonneg v)
        _ ≤ |c v| * 1 := mul_le_mul_of_nonneg_left (hαF.alpha_le_one v) (abs_nonneg _)
        _ = |c v| := mul_one _
  have hLine : ∀ d : V → ℝ, A *ᵥ d = 0 → d = 0 := by
    intro d hd
    funext v
    have hv := congrFun hd (.lb v)
    simp only [A, lpsMatrix, mulVec, dotProduct, ite_mul, neg_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply, neg_eq_zero] at hv
    exact hv
  obtain ⟨α', hvtx, _, hmax⟩ := exists_max_vertex_of_lineFree A b c hP hbdd hLine
  have hF' : IsLPSFeasible I Vω xtilde ytilde g0 α' :=
    (lpsMatrix_mulVec_le_iff _ _ _ _ _ _).1 (Matrix.isVertex_iff.1 hvtx).1
  have hopt : ∀ α, IsLPSFeasible I Vω xtilde ytilde g0 α → c ⬝ᵥ α ≤ c ⬝ᵥ α' :=
    fun α hα ↦ hmax α ((lpsMatrix_mulVec_le_iff _ _ _ _ _ _).2 hα)
  -- Spanning subset of tight rows: at most `(ω - 1) + 1 + (|V| - |F|)` rows!
  let F : Finset V := Finset.univ.filter fun v : V ↦ 0 < α' v ∧ α' v < 1
  let tight := Matrix.tightRows A b α'
  let S_grp : Finset (LPSRow V ω g0) := Finset.univ.image LPSRow.grp
  let S_int : Finset (LPSRow V ω g0) :=
    (Finset.univ \ F).image fun v ↦ if α' v = 0 then LPSRow.lb v else LPSRow.ub v
  let S : Finset (LPSRow V ω g0) := S_grp ∪ {LPSRow.budget} ∪ S_int
  have hspan : ∀ d : V → ℝ, (∀ r ∈ S, (A *ᵥ d) r = 0) → ∀ r ∈ tight, (A *ᵥ d) r = 0 := by
    intro d hd r hr
    have hrt := Matrix.mem_tightRows.1 hr
    cases r with
    | grp g =>
      exact hd (.grp g) (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨g, Finset.mem_univ _, rfl⟩)))
    | budget =>
      exact hd .budget (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
    | lb v =>
      have hv0 : α' v = 0 := by
        simp only [A, b, lpsMatrix, lpsRhs, mulVec, dotProduct, ite_mul, neg_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_eq_zero] at hrt
        exact hrt
      have hv_notF : v ∉ F := by simp [F, hv0]
      have hmem : LPSRow.lb v ∈ S := Finset.mem_union_right _ (Finset.mem_image.2
        ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv_notF⟩, by simp [hv0]⟩)
      exact hd (.lb v) hmem
    | ub v =>
      have hv_notF : v ∉ F := by
        intro hvF
        have hlt := (Finset.mem_filter.1 hvF).2
        simp only [A, b, lpsMatrix, lpsRhs, mulVec, dotProduct, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrt
        split_ifs at hrt with hforb
        · linarith
        · linarith
      by_cases hv0 : α' v = 0
      · have hmem : LPSRow.lb v ∈ S := Finset.mem_union_right _ (Finset.mem_image.2
          ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv_notF⟩, by simp [hv0]⟩)
        have hdv := hd (.lb v) hmem
        simp only [A, lpsMatrix, mulVec, dotProduct, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_eq_zero] at hdv
        simp [A, lpsMatrix, mulVec, dotProduct, hdv]
      · have hmem : LPSRow.ub v ∈ S := Finset.mem_union_right _ (Finset.mem_image.2
          ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv_notF⟩, by simp [hv0]⟩)
        exact hd (.ub v) hmem
  have hrank_le : Fintype.card V ≤ S.card := card_le_card_of_tightRows_orthogonal hvtx S hspan
  have hcard_grp : S_grp.card ≤ ω - 1 := by
    have h1 : S_grp.card ≤ Fintype.card {g : Fin ω // g ≠ g0} :=
      Finset.card_image_le.trans_eq Finset.card_univ
    have h2 : Fintype.card {g : Fin ω // g ≠ g0} = ω - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    omega
  have hcard_int : S_int.card ≤ Fintype.card V - F.card := by
    have h1 : S_int.card ≤ (Finset.univ \ F).card := Finset.card_image_le
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at h1
    exact h1
  have hS_le : S.card ≤ (ω - 1) + 1 + (Fintype.card V - F.card) := by
    have h1 : S.card ≤ (S_grp ∪ {LPSRow.budget}).card + S_int.card :=
      Finset.card_union_le (S_grp ∪ {LPSRow.budget}) S_int
    have h2 : (S_grp ∪ {LPSRow.budget}).card ≤ S_grp.card + ({LPSRow.budget} : Finset _).card :=
      Finset.card_union_le S_grp {LPSRow.budget}
    rw [Finset.card_singleton] at h2
    omega
  have hω_pos : 1 ≤ ω := Fin.pos g0
  have hF_le_V : F.card ≤ Fintype.card V := Finset.card_le_univ _
  have hF_le_ω : F.card ≤ ω := by omega
  exact ⟨α', hvtx, hF', hopt, hObj0.trans (hopt (lpsFTilde xtilde) hF0), hF_le_ω⟩

/-! ### Part 4: Unconditional `(f + 1)`-Approximation for Soft-Capacitated C-PVC (`thm:CVC1`) -/

omit [DecidableEq V] in
/-- **Theorem `thm:CVC1` (`main.tex:188-191`)**: For every feasible weighted soft-capacitated
Partition Vertex Cover instance `I` with `1 ≤ I.rank`, guessing subsets `S ⊆ V` of size at most
`ω` (at most `(|V| + 1)^ω` guesses) and running either small-support LP rounding (`|supp| < ω`)
or soft-capacitated dynamic iterative rounding (`ir_driver` with `isHard = false`, at most
`|V| + |E|` LP-IR iterations) together with Edmonds–Karp flow recovery (`lem:flow`) yields a
feasible soft-capacitated solution `sol` satisfying `I.cost sol.x ≤ (f + 1) · OPT`. -/
theorem thm_CVC1 (I : CPVCInstance V ω) (hRank : 1 ≤ I.rank) (hFeas : I.IsSoftFeasible) :
    (Finset.univ.filter fun S : Finset V ↦ S.card ≤ ω).card ≤ (Fintype.card V + 1) ^ ω ∧
    ∃ (iters : ℕ) (sol : CPVCSolution V),
      iters ≤ Fintype.card V + I.edgeFinset.card ∧
      I.IsSoftFeasibleSol sol ∧
      I.cost sol.x ≤ ((I.rank : ℝ) + 1) * I.softOpt := by
  classical
  refine ⟨card_subsets_le_pow ω, ?_⟩
  have hf_pos : (0 : ℝ) < (I.rank : ℝ) := by exact_mod_cast (by omega : 0 < I.rank)
  have hinv_pos : (0 : ℝ) < (I.rank : ℝ)⁻¹ := inv_pos.2 hf_pos
  have hinv_le_one : (I.rank : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hRank)
  obtain ⟨solOpt, hsolOpt_feas, hsolOpt_cost⟩ := I.exists_softOpt_attained hFeas
  have hopt_nn : 0 ≤ I.softOpt := hsolOpt_cost ▸ I.cost_nonneg solOpt.x
  have hyOpt_F := (I.isFracFeasible_of_softSol hsolOpt_feas).1
  let supp : Finset V := Finset.univ.filter fun v : V ↦ 0 < solOpt.x v
  by_cases hsmall : supp.card < ω
  · -- Case A (`|supp(solOpt.x)| < ω`): restrict the initial LP to `supp` and round up.
    let D₀ : Finset V := Finset.univ \ supp
    have hD0_opt : ∀ v ∈ D₀, (solOpt.x v : ℝ) = 0 := by
      intro v hv
      have hnot : v ∉ supp := (Finset.mem_sdiff.1 hv).2
      have hx0 : solOpt.x v = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
      simp [hx0]
    obtain ⟨xInit, yInit, hFinit, hD0_init, _, hOpt_init⟩ :=
      exists_opt_initialLP I D₀ false ⟨_, _, hyOpt_F, hD0_opt, fun h ↦ by cases h⟩
    have hInit_le_opt : I.fracCost xInit ≤ I.softOpt := by
      rw [← hsolOpt_cost, I.cost_eq_fracCost]
      exact hOpt_init _ _ hyOpt_F hD0_opt (fun h ↦ by cases h)
    let xBar : V → ℕ := fun v ↦ if v ∈ supp then Nat.ceil (xInit v) else 0
    have hx_le : ∀ v : V, xInit v ≤ (xBar v : ℝ) := by
      intro v
      dsimp only [xBar]
      split_ifs with hv
      · exact Nat.le_ceil (xInit v)
      · rw [hD0_init v (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv⟩)]; simp
    have hBar_frac : I.IsFracFeasible (fun v ↦ (xBar v : ℝ)) yInit :=
      ⟨fun v ↦ Nat.cast_nonneg _, hFinit.y_nonneg, hFinit.y_zero, hFinit.edge_sum_le,
        hFinit.group_cov,
        fun v ↦ (hFinit.cap_le v).trans (mul_le_mul_of_nonneg_left (hx_le v) (Nat.cast_nonneg _)),
        fun e he v hve ↦ (hFinit.y_le_x e he v hve).trans (hx_le v)⟩
    obtain ⟨sol, _, hsol_feas, hsol_x, _⟩ := lem_flow_integral_rounding I hBar_frac
    have hcost_le : I.cost sol.x ≤ I.fracCost xInit + I.cost solOpt.x := by
      rw [hsol_x, CPVCInstance.cost_eq_sum, CPVCInstance.fracCost_eq_sum, CPVCInstance.cost_eq_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      dsimp only [xBar]
      split_ifs with hv
      · have h1le : (1 : ℝ) ≤ (solOpt.x v : ℝ) := by
          exact_mod_cast (Finset.mem_filter.1 hv).2
        have hceil : (Nat.ceil (xInit v) : ℝ) ≤ xInit v + 1 :=
          (Nat.ceil_lt_add_one (hFinit.x_nonneg v)).le
        have hw := I.weight_nonneg v
        nlinarith
      · have h0 : 0 ≤ I.weight v * xInit v := mul_nonneg (I.weight_nonneg v) (hFinit.x_nonneg v)
        have h1 : 0 ≤ I.weight v * (solOpt.x v : ℝ) :=
          mul_nonneg (I.weight_nonneg v) (Nat.cast_nonneg _)
        simp only [Nat.cast_zero, mul_zero]; linarith
    have hf1 : (2 : ℝ) ≤ (I.rank : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ I.rank + 1)
    refine ⟨0, sol, Nat.zero_le _, hsol_feas, ?_⟩
    nlinarith
  · -- Case B (`ω ≤ |supp(solOpt.x)|`): guess top-`ω` subset `V_ω ⊆ supp` and run soft `ir_driver`.
    push Not at hsmall
    obtain ⟨Vω, hVω_sub, hVω_card, hVω_top⟩ := exists_topWeight_subset I supp ω hsmall
    have hforb_opt : ∀ v ∈ I.forbidden Vω, solOpt.x v = 0 := by
      intro v ⟨hvNot, u, huVω, hlt⟩
      by_contra hne
      have hvS : v ∈ supp := Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
      linarith [hVω_top u huVω v (Finset.mem_sdiff.2 ⟨hvS, hvNot⟩)]
    let D₀ : Finset V := Finset.univ.filter fun v : V ↦ v ∈ I.forbidden Vω
    have hD0_opt : ∀ v ∈ D₀, (solOpt.x v : ℝ) = 0 := fun v hv ↦ by
      simp [hforb_opt v (Finset.mem_filter.1 hv).2]
    obtain ⟨xInit, _, S_end, z_end, iters, sol, _, _, _, hOpt_init, hiters, hVend, _, hFend,
        hopt_end, hterm_end, hcost_end, hcount, hDsub, _, _, hsoft, _, hsolx⟩ :=
      ir_driver I D₀ false hRank ⟨_, _, hyOpt_F, hD0_opt, fun h ↦ by cases h⟩
    set x := decodeX S_end z_end
    set y := decodeY S_end z_end
    have hInit_le_opt : I.fracCost xInit ≤ I.softOpt := by
      rw [← hsolOpt_cost, I.cost_eq_fracCost]
      exact hOpt_init _ _ hyOpt_F hD0_opt (fun h ↦ by cases h)
    -- Split `I.cost sol.x` across `S_end.D`, `S_end.Uset`, and `S_end.Wset`.
    have hcost_split : I.cost sol.x =
        S_end.fixedCost +
        (∑ u ∈ S_end.Uset, I.weight u * (Nat.ceil (x u) : ℝ)) +
        (∑ w ∈ S_end.Wset, I.weight w) := by
      rw [CPVCInstance.cost_eq_sum, hsolx]
      have hunion1 : S_end.D ∪ S_end.undecided = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hdisj1 : Disjoint S_end.D S_end.undecided := Finset.disjoint_sdiff
      rw [← hunion1, Finset.sum_union hdisj1,
        ← IRState.undecided_eq_union hVend.Uset_sub, Finset.sum_union S_end.disjoint_Uset_Wset]
      have hD_sum : ∑ v ∈ S_end.D, I.weight v * (irFinalX S_end x v : ℝ) = S_end.fixedCost := by
        rw [IRState.fixedCost_eq_sum]
        exact Finset.sum_congr rfl fun v hv ↦ by rw [irFinalX_of_mem_D _ _ hv]
      have hU_sum : ∑ u ∈ S_end.Uset, I.weight u * (irFinalX S_end x u : ℝ) =
          ∑ u ∈ S_end.Uset, I.weight u * (Nat.ceil (x u) : ℝ) :=
        Finset.sum_congr rfl fun u hu ↦ by
          have hnotD : u ∉ S_end.D := (Finset.mem_sdiff.1 (hVend.Uset_sub hu)).2
          rw [irFinalX_of_notMem_D _ _ hnotD]
      have hW_sum : ∑ w ∈ S_end.Wset, I.weight w * (irFinalX S_end x w : ℝ) =
          ∑ w ∈ S_end.Wset, I.weight w :=
        Finset.sum_congr rfl fun w hw ↦ by
          have hw_und : w ∈ S_end.undecided := (Finset.mem_sdiff.1 hw).1
          have hnotD : w ∉ S_end.D := (Finset.mem_sdiff.1 hw_und).2
          have hpos : 0 < x w := lt_of_le_of_ne (hFend.x_nonneg w hw_und)
            (Ne.symm (hterm_end.no_zero w hw_und))
          have hle1 : x w ≤ 1 := (hFend.x_ub_W rfl w hw).trans hinv_le_one
          have hceil1 : Nat.ceil (x w) = 1 :=
            le_antisymm (Nat.ceil_le.2 (by simpa using hle1)) (Nat.ceil_pos.2 hpos)
          rw [irFinalX_of_notMem_D _ _ hnotD, hceil1]; simp
      rw [hD_sum, hU_sum, hW_sum, add_assoc]
    -- Bound the `U_>` term by `f · S_end.fracObj x` (handles both `f ≥ 2` and `f = 1`).
    have hU_le : ∑ u ∈ S_end.Uset, I.weight u * (Nat.ceil (x u) : ℝ) ≤
        (I.rank : ℝ) * S_end.fracObj x := by
      have hsub_sum : ∑ u ∈ S_end.Uset, I.weight u * x u ≤ S_end.fracObj x :=
        Finset.sum_le_sum_of_subset_of_nonneg hVend.Uset_sub fun v hv _ ↦
          mul_nonneg (I.weight_nonneg v) (hFend.x_nonneg v hv)
      have hpt : ∑ u ∈ S_end.Uset, I.weight u * (Nat.ceil (x u) : ℝ) ≤
          (I.rank : ℝ) * ∑ u ∈ S_end.Uset, I.weight u * x u := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have hu_und : u ∈ S_end.undecided := hVend.Uset_sub hu
        have hgt : (I.rank : ℝ)⁻¹ < x u := lt_of_le_of_ne (hFend.x_lb_U rfl u hu)
          (Ne.symm (hterm_end.no_boundary u hu_und))
        by_cases hf1 : I.rank = 1
        · -- When `f = 1`, `x u > 1`, and setting `x u` to `1` preserves `LP-IR(S_end)` feasibility,
          -- so optimality forces `I.weight u = 0`!
          have hxu_gt1 : 1 < x u := by rw [hf1] at hgt; norm_num at hgt; exact hgt
          let x' : V → ℝ := fun v ↦ if v = u then 1 else x v
          have hF' : S_end.IsLPIRFeasible I false x' y := by
            refine ⟨hFend.edge_cov, hFend.group_cov, ?_, ?_, ?_, ?_, ?_,
              (fun h ↦ Bool.noConfusion h), hFend.y_nonneg⟩
            · intro e he v hv hve
              dsimp only [x']
              split_ifs with hvu
              · subst hvu
                have hcov := hFend.edge_cov e he
                have hy_le_sum : y e v ≤ ∑ v' ∈ S_end.incUndec e, y e v' :=
                  Finset.single_le_sum
                    (fun v' hv' ↦ hFend.y_nonneg e he v' (IRState.mem_incUndec.1 hv').1
                      (IRState.mem_incUndec.1 hv').2)
                    (IRState.mem_incUndec.2 ⟨hv, hve⟩)
                have hyBar_nn : 0 ≤ ∑ v' ∈ S_end.incDec e, S_end.yBar e v' :=
                  Finset.sum_nonneg fun v' _ ↦ hVend.yBar_nonneg e v'
                linarith
              · exact hFend.coupling e he v hv hve
            · intro v hv
              dsimp only [x']
              split_ifs with hvu
              · subst hvu
                have hsing (e : Set V) (heE : e ∈ I.H.edgeSet) (hve : v ∈ e) : e = {v} := by
                  have hcard1 : e.ncard = 1 := le_antisymm
                    ((I.card_le_rank heE).trans_eq hf1)
                    ((Set.ncard_pos (Set.toFinite e)).2 ⟨v, hve⟩)
                  obtain ⟨w, hw⟩ := Set.ncard_eq_one.1 hcard1
                  rw [hw] at hve ⊢
                  rw [Set.mem_singleton_iff.1 hve]
                by_cases hrem0 : S_end.remInc v = ∅
                · rw [hrem0, Finset.sum_empty]; positivity
                · obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.2 hrem0
                  have he0' := IRState.mem_remInc.1 he0
                  have he0_eq : e0 = {v} :=
                    hsing e0 (I.mem_edgeFinset.1 (Finset.mem_sdiff.1 he0'.1).1) he0'.2
                  have hrem_eq : S_end.remInc v = {{v}} := by
                    ext e; rw [IRState.mem_remInc, Finset.mem_singleton]
                    constructor
                    · intro ⟨heRem, hve⟩
                      exact hsing e (I.mem_edgeFinset.1 (Finset.mem_sdiff.1 heRem).1) hve
                    · rintro rfl; exact he0_eq ▸ he0'
                  have hown_eq : S_end.ownedBy v = ∅ := by
                    ext e; simp only [IRState.mem_ownedBy, Finset.notMem_empty,
                      iff_false, not_and]
                    intro heT hown
                    obtain ⟨w, hwe, hown'⟩ := hVend.owner_mem e heT
                    rw [hown] at hown'; injection hown' with hvw
                    have he_eq : e = {v} := hsing e (I.mem_edgeFinset.1 (hVend.T_sub heT))
                      (hvw ▸ hwe)
                    exact (Finset.mem_sdiff.1 he0'.1).2 (he0_eq ▸ he_eq ▸ heT)
                  rw [hrem_eq, Finset.sum_singleton, hown_eq, Finset.card_empty, Nat.sub_zero,
                    mul_one]
                  have he_rem : ({v} : Set V) ∈ S_end.remEdges := he0_eq ▸ he0'.1
                  have hcov := hFend.edge_cov {v} he_rem
                  have hy_le : y {v} v ≤ ∑ v' ∈ S_end.incUndec {v}, y {v} v' :=
                    Finset.single_le_sum
                      (fun v' hv' ↦ hFend.y_nonneg {v} he_rem v' (IRState.mem_incUndec.1 hv').1
                        (IRState.mem_incUndec.1 hv').2)
                      (IRState.mem_incUndec.2 ⟨hv, Set.mem_singleton v⟩)
                  have hyBar_nn : 0 ≤ ∑ v' ∈ S_end.incDec {v}, S_end.yBar {v} v' :=
                    Finset.sum_nonneg fun v' _ ↦ hVend.yBar_nonneg {v} v'
                  have hcap1 : (1 : ℝ) ≤ (I.cap v : ℝ) := by exact_mod_cast I.cap_pos v
                  linarith
              · exact hFend.cap v hv
            · intro v hv; dsimp only [x']
              split_ifs
              · exact zero_le_one
              · exact hFend.x_nonneg v hv
            · intro _ u' hu'; dsimp only [x']; split_ifs
              · rw [hf1]; norm_num
              · exact hFend.x_lb_U rfl u' hu'
            · intro _ w hw
              have hne : w ≠ u := fun h ↦ (Finset.mem_sdiff.1 hw).2 (h ▸ hu)
              simp only [x', ite_eq_right hne]
              exact hFend.x_ub_W rfl w hw
          have hopt_le := hopt_end x' y hF'
          have hdiff : S_end.fracObj x' - S_end.fracObj x = I.weight u * (1 - x u) := by
            simp only [IRState.fracObj_eq_sum, ← Finset.sum_sub_distrib]
            rw [Finset.sum_eq_single u]
            · simp only [x', ↓reduceIte]; ring
            · intro v _ hne; simp [x', hne]
            · intro hnot; exact absurd hu_und hnot
          have hw0 : I.weight u = 0 := by
            have hge0 : 0 ≤ I.weight u * (1 - x u) := by linarith
            have hnn := I.weight_nonneg u
            nlinarith
          simp [hw0]
        · -- When `f ≥ 2`, `⌈x u⌉₊ ≤ f · x u` for all `x u > 1/f`!
          have hf2 : (2 : ℝ) ≤ (I.rank : ℝ) := by exact_mod_cast (by omega : 2 ≤ I.rank)
          have hceil_le : (Nat.ceil (x u) : ℝ) ≤ (I.rank : ℝ) * x u := by
            by_cases hle1 : x u ≤ 1
            · have hceil1 : Nat.ceil (x u) = 1 :=
                le_antisymm (Nat.ceil_le.2 (by simpa using hle1))
                  (Nat.ceil_pos.2 (hinv_pos.trans hgt))
              rw [hceil1, Nat.cast_one]
              have hmul := mul_le_mul_of_nonneg_left hgt.le hf_pos.le
              rwa [mul_inv_cancel₀ hf_pos.ne'] at hmul
            · push Not at hle1
              have hlt : (Nat.ceil (x u) : ℝ) < x u + 1 :=
                Nat.ceil_lt_add_one (hinv_pos.trans hgt).le
              nlinarith
          have hw := I.weight_nonneg u
          nlinarith
      exact hpt.trans (mul_le_mul_of_nonneg_left hsub_sum hf_pos.le)
    -- Bound the `W` term by `∑_{v ∈ V_ω} w_v ≤ I.softOpt` using `|W| ≤ ω` and `D₀ ⊆ S_end.D`.
    have hW_le : ∑ w ∈ S_end.Wset, I.weight w ≤ I.softOpt := by
      have hW_card : S_end.Wset.card ≤ Vω.card := by
        rw [hVω_card]; simpa using hcount
      have hW_not_forb : ∀ w ∈ S_end.Wset, w ∉ I.forbidden Vω := by
        intro w hw hforb
        have hwD0 : w ∈ D₀ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hforb⟩
        exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hw).1).2 (hDsub hwD0)
      have h1 := sum_weight_le_of_not_forbidden I S_end.Wset Vω hW_card hW_not_forb
      have h2 : ∑ v ∈ Vω, I.weight v ≤ I.cost solOpt.x := by
        calc ∑ v ∈ Vω, I.weight v
            ≤ ∑ v ∈ Vω, I.weight v * (solOpt.x v : ℝ) := Finset.sum_le_sum fun v hv ↦ by
              have h1le : (1 : ℝ) ≤ (solOpt.x v : ℝ) := by
                exact_mod_cast (Finset.mem_filter.1 (hVω_sub hv)).2
              exact le_mul_of_one_le_right (I.weight_nonneg v) h1le
          _ ≤ ∑ v : V, I.weight v * (solOpt.x v : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun v ↦
                mul_nonneg (I.weight_nonneg v) (Nat.cast_nonneg _)
      exact h1.trans (h2.trans_eq hsolOpt_cost)
    have hmul_init : (I.rank : ℝ) * I.fracCost xInit ≤ (I.rank : ℝ) * I.softOpt :=
      mul_le_mul_of_nonneg_left hInit_le_opt hf_pos.le
    refine ⟨iters, sol, hiters, hsoft, ?_⟩
    linarith

end SoftCPVC

end Papers.arxiv_2512_17844
