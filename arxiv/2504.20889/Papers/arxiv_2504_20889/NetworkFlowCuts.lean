module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Casassus, Margarita Castro,
   Gustavo Angulo, "A Decision Diagram Approach for the Parallel Machine Scheduling Problem with
   Chance Constraints", arXiv:2504.20889v1, https://arxiv.org/abs/2504.20889v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20889.Formulation
public import Papers.arxiv_2504_20889.CapacitatedDD
public import Papers.arxiv_2504_20889.BDDCap
public import Papers.arxiv_2504_20889.MDDCap
public import PaperLib.Optimization.Scheduling.Sequencing
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Capacitated DD Network Flows, Chance-Constrained Benders Cuts, and Metric Setups

Formalization of the primal and dual network flow subproblems on capacitated decision diagrams,
zero-integrality-gap flow-to-path equivalence, forced-arc precomputation lower bounds, the
three-level chance-constrained Benders threshold cut hierarchy (derived from Lozano and Smith's
epigraph cuts via `CapacitatedDD`) for the Chance-Constrained Parallel Machine Scheduling Problem
(CC-PMSP), and metric-space setup time generation under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Zero-integrality-gap flow-to-path & scheduling equivalences**:
  `exists_isCapCompatiblePath_le_ddFlowCost`, `exists_isUnitDDNetworkFlow_le_iff`,
  `bddCap_networkFlow_iff_seqFeasible`, `bddCap_networkFlow_iff_scfScheduleFeasible`,
  `mddCap_networkFlow_iff_seqFeasible`, `mddCap_networkFlow_iff_scfScheduleFeasible`.
- **Literal vs. complete dual network flow & terminal-zero normalization**:
  `IsLiteralDualDDNetworkFlow`, `isLiteralDualDDNetworkFlow_mddCapDD_iff`,
  `literalDualDDNetworkFlow_bddCapDD_counterexample`, `normalizePotentials`,
  `isSchedulingDualFlow_normalizePotentials`, `schedulingDualObj_normalizePotentials`,
  `basicDDBendersCutLHS_normalizePotentials`, `strategy1DDBendersCutLHS_normalizePotentials`,
  `strategy2DDBendersCutLHS_normalizePotentials`, `schedulingDualObj_of_terminal_zero`,
  `basicDDBendersCutLHS_of_terminal_zero`, `strategy1DDBendersCutLHS_of_terminal_zero`,
  `strategy2DDBendersCutLHS_of_terminal_zero`.
- **Forced-arc precomputation & master CC-PMSP Benders cuts**:
  `IsForcedArcFlowFeasible`, `ddAssignFlowCost`, `ddAssignFlowCost_le_ddFlowCost`,
  `IsValidCapBForcedArcLB`, `isForcedArcFlowFeasible_pathUnitFlow`,
  `isValidCapBForcedArcLB_of_ddFlowCost_lb`, `isValidCapBForcedArcLB_of_ddAssignFlowCost_lb`,
  `forcedArcCompatiblePairs`, `optimalForcedArcPathLB`,
  `isValidCapBForcedArcLB_optimalForcedArcPathLB`,
  `bddCap_masterBendersCut_dominance_and_validity`,
  `bddCap_masterBendersCut_dominance_and_validity_scf`,
  `mddCap_masterBendersCut_dominance_and_validity`,
  `mddCap_masterBendersCut_dominance_and_validity_scf`,
  `mddCap_bendersCut_nonvacuity_witness`.
- **Metric-space setup generation**:
  `metricSetupTime`, `metricSetupTime_nonneg`, `metricSetupTime_self_eq_zero`,
  `isTriangleSubadditive_metricSetupTime`, `metricSetupTime_return_dominance`.

## Source correspondence

Corresponds to `arXiv:2504.20889v1`:
- `sections-body.tex`: Section 5 (§5.2.3) and Section 7 (§7.1, metric-space setup time generation).
- `sections-appendix.tex`: Appendix F.2 (`\label{Asub:NetworkFlowCuts}`, primal
  `\label{FlujoEnRedes}`, dual `\label{FlujoEnRedesDual}`, basic Benders cut
  `\label{FlujoRedes:Corte}`) and Appendix F.2.1 (`\label{Asubsub:NetworkFlowCutImprovements}`,
  Strategy 1 `\label{FlujoRedes:CorteEstrategia1}`, forced-arc precomputation
  `\label{NetworkFlowConstr2}`, Strategy 2 `\label{FlujoRedes:CorteEstrategia2}`).

## Formalization Notes

See `README.md#formalization-notes` for `\label{FlujoEnRedesDual}` omitting the dual
reduced-cost constraint `π_n - π_{n'} ≤ c(a, ω)` on uncapacitated skip arcs `a ∉ A_1 ∪ A_0`:
harmless on `mddCapDD J` (`isLiteralDualDDNetworkFlow_mddCapDD_iff`), but refuted on `bddCapDD 2`
under all standing CC-PMSP assumptions (`literalDualDDNetworkFlow_bddCapDD_counterexample`).
-/

public section

namespace Papers.arxiv_2504_20889

open Optimization (IsBinary isBinary_zero isBinary_one isBinary_iff IsBinaryVec isBinaryVec_iff
  IsUnitIntervalVec isUnitIntervalVec_iff)
open Optimization.DecisionDiagram (ArcLayeredDD IsLayeredDD pathCost pathCost_cons pathCost_nil
  pathCost_singleton ddFlowCost ddFlowCost_def pathUnitFlow pathUnitFlow_eq_one minArcDualCoeff
  liftedArcDualCoeff)

/-! ### 1. Zero-Integrality-Gap Flow-to-Path Equivalence -/

section FlowToPath

private def IsArcCompat {N A V I : Type*} {k : ℕ}
    (C : SchedulingCapDD N A V I k) (x : I → ℝ) (a : A) : Prop :=
  (a ∈ C.assignArcs → ∀ q ∈ C.reqSet a, x q = 1) ∧
    (a ∈ C.nonAssignArcs → ∀ q ∈ C.reqSet a, x q = 0)

private lemma isCapCompatiblePath_iff_forall_isArcCompat {N A V I : Type*} {k : ℕ}
    (C : SchedulingCapDD N A V I k) {x : I → ℝ} {p : List A} :
    C.IsCapCompatiblePath x p ↔
      C.toArcLayeredDD.IsRootTerminalPath p ∧ ∀ a ∈ p, IsArcCompat C x a := by
  rw [SchedulingCapDD.isCapCompatiblePath_iff]
  exact ⟨fun ⟨hp, h1, h0⟩ ↦ ⟨hp, fun a ha ↦ ⟨h1 a ha, h0 a ha⟩⟩,
    fun ⟨hp, h⟩ ↦ ⟨hp, fun a ha ↦ (h a ha).1, fun a ha ↦ (h a ha).2⟩⟩

private lemma isArcCompat_of_pos_flow {N A V I : Type*} {k : ℕ} [Fintype A]
    {C : SchedulingCapDD N A V I k} {x : I → ℝ} (hx : IsBinaryVec x) {v : A → ℝ}
    (hv : IsSchedulingUnitFlow C x v) {a : A} (hpos : 0 < v a) :
    IsArcCompat C x a := by
  refine ⟨fun ha q hq ↦ ?_, fun ha q hq ↦ ?_⟩
  · have hle := hv.assign_cap a ha q hq
    exact (isBinaryVec_iff.mp hx q).eq_one_of_ne_zero (by linarith)
  · have hle := hv.nonAssign_cap a ha q hq
    exact (isBinaryVec_iff.mp hx q).eq_zero_of_ne_one (by linarith)

private lemma exists_pos_of_sum_pos {α : Type*} {s : Finset α} {f : α → ℝ}
    (hsum : 0 < ∑ a ∈ s, f a) : ∃ a ∈ s, 0 < f a := by
  by_contra! hle
  linarith [Finset.sum_nonpos hle]

private lemma exists_pos_outArc {N A V I : Type*} {k : ℕ} [Fintype A]
    {C : SchedulingCapDD N A V I k} {x : I → ℝ} {v : A → ℝ}
    (hv : IsSchedulingUnitFlow C x v) {n : N} (hnt : n ≠ C.terminal)
    (hreach : n = C.root ∨ ∃ b ∈ C.toArcLayeredDD.inArcs n, 0 < v b) :
    ∃ a ∈ C.toArcLayeredDD.outArcs n, 0 < v a := by
  apply exists_pos_of_sum_pos
  by_cases hnr : n = C.root
  · subst hnr
    have hin : 0 ≤ ∑ a ∈ C.toArcLayeredDD.inArcs C.root, v a :=
      Finset.sum_nonneg fun a _ ↦ hv.nonneg a
    linarith [hv.root_balance]
  · rcases hreach with rfl | ⟨b, hb_mem, hb_pos⟩
    · exact absurd rfl hnr
    · have hbal := hv.mid_balance n hnr hnt
      have hin : v b ≤ ∑ a ∈ C.toArcLayeredDD.inArcs n, v a :=
        Finset.single_le_sum (fun a _ ↦ hv.nonneg a) hb_mem
      linarith

private lemma layer_val_lt_of_ne_terminal {N A V : Type*} {k : ℕ}
    (D : ArcLayeredDD N A V k) [IsLayeredDD D] {n : N} (hnt : n ≠ D.terminal) :
    (D.layer n).val < k := by
  have hlt := (D.layer n).isLt
  by_contra hge
  have heq : D.layer n = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
  exact hnt (IsLayeredDD.eq_terminal_of_layer_last n heq)

private lemma exists_compat_path_aux {N A V I : Type*} {k : ℕ} [Fintype A]
    {C : SchedulingCapDD N A V I k} [IsSchedulingCapLayeredDD C] {x : I → ℝ}
    (hx : IsBinaryVec x) {v : A → ℝ} (hv : IsSchedulingUnitFlow C x v) :
    ∀ (rem : ℕ) (n : N), k - (C.layer n).val ≤ rem →
      (n = C.terminal ∨ n = C.root ∨ ∃ b ∈ C.toArcLayeredDD.inArcs n, 0 < v b) →
      ∃ p, C.toArcLayeredDD.IsArcPath n C.terminal p ∧ ∀ a ∈ p, IsArcCompat C x a := by
  intro rem
  induction rem with
  | zero =>
    intro n hrem _
    by_cases hnt : n = C.terminal
    · subst hnt; exact ⟨[], rfl, fun _ h ↦ (nomatch h)⟩
    · exfalso; have := layer_val_lt_of_ne_terminal C.toArcLayeredDD hnt; omega
  | succ rem' ih =>
    intro n hrem hcond
    by_cases hnt : n = C.terminal
    · subst hnt; exact ⟨[], rfl, fun _ h ↦ (nomatch h)⟩
    · have hreach : n = C.root ∨ ∃ b ∈ C.toArcLayeredDD.inArcs n, 0 < v b :=
        hcond.resolve_left hnt
      obtain ⟨a, ha_out, ha_pos⟩ := exists_pos_outArc hv hnt hreach
      have hout : C.arcOut a = n := C.toArcLayeredDD.mem_outArcs_iff.mp ha_out
      have hlt_lay : (C.layer n).val < (C.layer (C.arcIn a)).val := by
        rw [← hout]; exact IsLayeredDD.layer_arcOut_lt_arcIn (D := C.toArcLayeredDD) a
      have hin : a ∈ C.toArcLayeredDD.inArcs (C.arcIn a) :=
        C.toArcLayeredDD.mem_inArcs_iff.mpr rfl
      obtain ⟨q, hq_path, hq_comp⟩ := ih (C.arcIn a) (by omega) (Or.inr (Or.inr ⟨a, hin, ha_pos⟩))
      refine ⟨a :: q, C.toArcLayeredDD.isArcPath_cons_iff.mpr ⟨hout, hq_path⟩, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hbq
      · exact isArcCompat_of_pos_flow hx hv ha_pos
      · exact hq_comp b hbq

private noncomputable def compatOutArcs {N A V I : Type*} {k : ℕ} [Fintype A]
    (C : SchedulingCapDD N A V I k) (x : I → ℝ) (n : N) : Finset A :=
  @Finset.filter A (fun a ↦ IsArcCompat C x a) (Classical.decPred _)
    (C.toArcLayeredDD.outArcs n)

private lemma mem_compatOutArcs_iff {N A V I : Type*} {k : ℕ} [Fintype A]
    {C : SchedulingCapDD N A V I k} {x : I → ℝ} {n : N} {a : A} :
    a ∈ compatOutArcs C x n ↔ C.arcOut a = n ∧ IsArcCompat C x a := by
  rw [compatOutArcs, @Finset.mem_filter A _ (Classical.decPred _),
    C.toArcLayeredDD.mem_outArcs_iff]

private noncomputable def compatDistAux {N A V I : Type*} {k : ℕ} [Fintype A]
    (C : SchedulingCapDD N A V I k) (c : A → ℝ) (x : I → ℝ) : ℕ → N → WithTop ℝ
  | 0, n => @ite (WithTop ℝ) (n = C.terminal) (Classical.propDecidable _) 0 ⊤
  | rem + 1, n =>
    @ite (WithTop ℝ) (n = C.terminal) (Classical.propDecidable _) 0
      ((compatOutArcs C x n).inf fun a ↦
        (c a : WithTop ℝ) + compatDistAux C c x rem (C.arcIn a))

private lemma compatDistAux_terminal {N A V I : Type*} {k : ℕ} [Fintype A]
    (C : SchedulingCapDD N A V I k) (c : A → ℝ) (x : I → ℝ) (rem : ℕ) :
    compatDistAux C c x rem C.terminal = 0 := by
  cases rem <;> simp [compatDistAux]

private lemma compatDistAux_congr {N A V I : Type*} {k : ℕ} [Fintype A]
    (C : SchedulingCapDD N A V I k) [IsSchedulingCapLayeredDD C] (c : A → ℝ) (x : I → ℝ) :
    ∀ (rem₁ rem₂ : ℕ) (n : N),
      k - (C.layer n).val ≤ rem₁ → k - (C.layer n).val ≤ rem₂ →
      compatDistAux C c x rem₁ n = compatDistAux C c x rem₂ n := by
  intro rem₁
  induction rem₁ with
  | zero =>
    intro rem₂ n h1 _
    by_cases hnt : n = C.terminal
    · subst hnt; simp [compatDistAux_terminal]
    · exfalso; have := layer_val_lt_of_ne_terminal C.toArcLayeredDD hnt; omega
  | succ r₁ ih =>
    intro rem₂ n h1 h2
    by_cases hnt : n = C.terminal
    · subst hnt; simp [compatDistAux_terminal]
    · cases rem₂ with
      | zero => exfalso; have := layer_val_lt_of_ne_terminal C.toArcLayeredDD hnt; omega
      | succ r₂ =>
        simp only [compatDistAux, hnt, ↓reduceIte]
        refine Finset.inf_congr rfl fun a ha ↦ ?_
        have hout := (mem_compatOutArcs_iff.mp ha).1
        have hlt : (C.layer n).val < (C.layer (C.arcIn a)).val := by
          rw [← hout]; exact IsLayeredDD.layer_arcOut_lt_arcIn (D := C.toArcLayeredDD) a
        rw [ih r₂ (C.arcIn a) (by omega) (by omega)]

private noncomputable def compatDistToTerm {N A V I : Type*} {k : ℕ} [Fintype A]
    (C : SchedulingCapDD N A V I k) (c : A → ℝ) (x : I → ℝ) (n : N) : WithTop ℝ :=
  compatDistAux C c x (k - (C.layer n).val) n

private lemma compatDistToTerm_terminal {N A V I : Type*} {k : ℕ} [Fintype A]
    (C : SchedulingCapDD N A V I k) (c : A → ℝ) (x : I → ℝ) :
    compatDistToTerm C c x C.terminal = 0 :=
  compatDistAux_terminal C c x _

private lemma compatDistToTerm_of_ne_terminal {N A V I : Type*} {k : ℕ} [Fintype A]
    (C : SchedulingCapDD N A V I k) [IsSchedulingCapLayeredDD C] (c : A → ℝ) (x : I → ℝ)
    {n : N} (hnt : n ≠ C.terminal) :
    compatDistToTerm C c x n =
      (compatOutArcs C x n).inf fun a ↦
        (c a : WithTop ℝ) + compatDistToTerm C c x (C.arcIn a) := by
  have hlt_k := layer_val_lt_of_ne_terminal C.toArcLayeredDD hnt
  have hrem : k - (C.layer n).val = (k - (C.layer n).val - 1) + 1 := by omega
  rw [compatDistToTerm, hrem]
  simp only [compatDistAux, hnt, ↓reduceIte]
  refine Finset.inf_congr rfl fun a ha ↦ ?_
  have hout := (mem_compatOutArcs_iff.mp ha).1
  have hlt_arc : (C.layer n).val < (C.layer (C.arcIn a)).val := by
    rw [← hout]; exact IsLayeredDD.layer_arcOut_lt_arcIn (D := C.toArcLayeredDD) a
  rw [compatDistToTerm,
    compatDistAux_congr C c x (k - (C.layer n).val - 1) (k - (C.layer (C.arcIn a)).val)
      (C.arcIn a) (by omega) le_rfl]

private lemma compatDistToTerm_le_add {N A V I : Type*} {k : ℕ} [Fintype A]
    (C : SchedulingCapDD N A V I k) [IsSchedulingCapLayeredDD C] (c : A → ℝ) {x : I → ℝ}
    {a : A} (hcomp : IsArcCompat C x a) :
    compatDistToTerm C c x (C.arcOut a) ≤
      (c a : WithTop ℝ) + compatDistToTerm C c x (C.arcIn a) := by
  rw [compatDistToTerm_of_ne_terminal C c x (C.toArcLayeredDD.arcOut_ne_terminal a)]
  exact Finset.inf_le (mem_compatOutArcs_iff.mpr ⟨rfl, hcomp⟩)

private lemma compatDistToTerm_le_pathCost {N A V I : Type*} {k : ℕ} [Fintype A]
    (C : SchedulingCapDD N A V I k) [IsSchedulingCapLayeredDD C] (c : A → ℝ) {x : I → ℝ}
    {n : N} {p : List A} (hp : C.toArcLayeredDD.IsArcPath n C.terminal p)
    (hcomp : ∀ a ∈ p, IsArcCompat C x a) :
    compatDistToTerm C c x n ≤ (pathCost c p : WithTop ℝ) := by
  induction p generalizing n with
  | nil =>
    rw [C.toArcLayeredDD.isArcPath_nil_iff] at hp
    subst hp; simp [compatDistToTerm_terminal]
  | cons a q ih =>
    obtain ⟨hout, hq⟩ := C.toArcLayeredDD.isArcPath_cons_iff.mp hp
    rw [← hout, pathCost_cons, WithTop.coe_add]
    exact (compatDistToTerm_le_add C c (hcomp a List.mem_cons_self)).trans
      (add_le_add le_rfl (ih hq fun b hb ↦ hcomp b (List.mem_cons_of_mem _ hb)))

private lemma exists_compat_path_of_compatDistToTerm_eq_coe {N A V I : Type*} {k : ℕ}
    [Fintype A] (C : SchedulingCapDD N A V I k) [IsSchedulingCapLayeredDD C]
    (c : A → ℝ) (x : I → ℝ) :
    ∀ (rem : ℕ) (n : N) (r : ℝ), k - (C.layer n).val = rem →
      compatDistToTerm C c x n = (r : WithTop ℝ) →
      ∃ p, C.toArcLayeredDD.IsArcPath n C.terminal p ∧
        (∀ a ∈ p, IsArcCompat C x a) ∧ pathCost c p = r := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro n r hrem hr
    by_cases hnt : n = C.terminal
    · subst hnt
      rw [compatDistToTerm_terminal] at hr
      have hr0 : r = 0 := by exact_mod_cast hr.symm
      exact ⟨[], rfl, fun _ h ↦ (nomatch h), by simp [hr0]⟩
    · rw [compatDistToTerm_of_ne_terminal C c x hnt] at hr
      have hne : (compatOutArcs C x n).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.inf_empty] at hr
        exact WithTop.top_ne_coe hr
      obtain ⟨a, ha_mem, ha_eq⟩ := Finset.exists_mem_eq_inf (compatOutArcs C x n) hne
        (fun a ↦ (c a : WithTop ℝ) + compatDistToTerm C c x (C.arcIn a))
      rw [ha_eq] at hr
      obtain ⟨hout, hacomp⟩ := mem_compatOutArcs_iff.mp ha_mem
      have hne_top : compatDistToTerm C c x (C.arcIn a) ≠ ⊤ := by
        intro htop; rw [htop, WithTop.add_top] at hr; exact WithTop.top_ne_coe hr
      obtain ⟨r', hr'⟩ := WithTop.ne_top_iff_exists.mp hne_top
      have hsum : c a + r' = r := by
        rw [← hr', ← WithTop.coe_add, WithTop.coe_inj] at hr; exact hr
      have hlt_arc : (C.layer n).val < (C.layer (C.arcIn a)).val := by
        rw [← hout]; exact IsLayeredDD.layer_arcOut_lt_arcIn (D := C.toArcLayeredDD) a
      have hlt_k := layer_val_lt_of_ne_terminal C.toArcLayeredDD hnt
      obtain ⟨q, hq_path, hq_comp, hq_cost⟩ := ih (k - (C.layer (C.arcIn a)).val)
        (by omega) (C.arcIn a) r' rfl hr'.symm
      refine ⟨a :: q, C.toArcLayeredDD.isArcPath_cons_iff.mpr ⟨hout, hq_path⟩, ?_, ?_⟩
      · intro b hb; rcases List.mem_cons.mp hb with rfl | hbq
        · exact hacomp
        · exact hq_comp b hbq
      · simp [pathCost_cons, hq_cost, hsum]

private lemma sum_pi_inc_eq {N A : Type*} [Fintype A]
    (SN : Finset N) (inc : A → N) (incSet : N → Finset A)
    (hmem_inc : ∀ n a, a ∈ incSet n ↔ inc a = n) (hSN : ∀ a, inc a ∈ SN)
    (π : N → ℝ) (v : A → ℝ) :
    ∑ n ∈ SN, π n * (∑ a ∈ incSet n, v a) = ∑ a : A, π (inc a) * v a := by
  classical
  have hexp : ∀ n : N, π n * (∑ a ∈ incSet n, v a) =
      ∑ a : A, if inc a = n then π n * v a else 0 := fun n ↦ by
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext a; simp [hmem_inc]
  simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_ite_eq SN (inc a) (fun n ↦ π n * v a)]; simp [hSN a]

private lemma flow_balance_telescope {N A V I : Type*} {k : ℕ} [Fintype A]
    {C : SchedulingCapDD N A V I k} [IsSchedulingCapLayeredDD C] {x : I → ℝ} {v : A → ℝ}
    (hv : IsSchedulingUnitFlow C x v) (π : N → ℝ) :
    π C.root - π C.terminal = ∑ a : A, (π (C.arcOut a) - π (C.arcIn a)) * v a := by
  classical
  let SN : Finset N :=
    insert C.root (insert C.terminal (Finset.univ.image C.arcOut ∪ Finset.univ.image C.arcIn))
  have hout_mem : ∀ a : A, C.arcOut a ∈ SN := fun a ↦ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ a))))
  have hin_mem : ∀ a : A, C.arcIn a ∈ SN := fun a ↦ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ a))))
  have hbal_node : ∀ n : N, π n * ((∑ a ∈ C.toArcLayeredDD.outArcs n, v a) -
      (∑ a ∈ C.toArcLayeredDD.inArcs n, v a)) =
      (if n = C.root then π C.root else 0) - (if n = C.terminal then π C.terminal else 0) := by
    intro n; by_cases hnr : n = C.root
    · subst hnr; rw [hv.root_balance]; simp [C.toArcLayeredDD.root_ne_terminal]
    · by_cases hnt : n = C.terminal
      · subst hnt; rw [hv.terminal_balance]; simp [hnr]
      · rw [hv.mid_balance n hnr hnt]; simp [hnr, hnt]
  have hsum_bal : ∑ n ∈ SN, π n * ((∑ a ∈ C.toArcLayeredDD.outArcs n, v a) -
      (∑ a ∈ C.toArcLayeredDD.inArcs n, v a)) = π C.root - π C.terminal := by
    simp_rw [hbal_node]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' SN C.root (fun _ ↦ π C.root),
      Finset.sum_ite_eq' SN C.terminal (fun _ ↦ π C.terminal)]
    simp [SN]
  rw [← hsum_bal]
  simp_rw [mul_sub, Finset.sum_sub_distrib,
    sum_pi_inc_eq SN C.arcOut C.toArcLayeredDD.outArcs
      (fun _ _ ↦ ArcLayeredDD.mem_outArcs_iff _) hout_mem π v,
    sum_pi_inc_eq SN C.arcIn C.toArcLayeredDD.inArcs
      (fun _ _ ↦ ArcLayeredDD.mem_inArcs_iff _) hin_mem π v,
    ← Finset.sum_sub_distrib, sub_mul]

/-- **Zero-Integrality-Gap Flow-to-Path Theorem**: for any finite-arc capacitated layered decision
diagram `C`, arc cost vector `c : A → ℝ`, binary master vector `x : I → ℝ`, and feasible primal
unit network flow `v`, there exists an `x`-compatible root-to-terminal path `p` in `C` whose path
cost is at most `ddFlowCost c v`. -/
theorem exists_isCapCompatiblePath_le_ddFlowCost {N A V I : Type*} {k : ℕ}
    [Fintype A] (C : SchedulingCapDD N A V I k) [IsSchedulingCapLayeredDD C]
    (c : A → ℝ) {x : I → ℝ} (hx : IsBinaryVec x) {v : A → ℝ}
    (hv : IsSchedulingUnitFlow C x v) :
    ∃ p, C.IsCapCompatiblePath x p ∧ pathCost c p ≤ ddFlowCost c v := by
  let π : N → ℝ := fun n ↦ (compatDistToTerm C c x n).untopD 0
  have hπ_term : π C.terminal = 0 := by simp [π, compatDistToTerm_terminal]
  have hcoe_of_path : ∀ u : N,
      (∃ p, C.toArcLayeredDD.IsArcPath u C.terminal p ∧ ∀ b ∈ p, IsArcCompat C x b) →
      compatDistToTerm C c x u = (π u : WithTop ℝ) := by
    rintro u ⟨p, hp, hcomp⟩
    have hle := compatDistToTerm_le_pathCost C c hp hcomp
    have hne_top : compatDistToTerm C c x u ≠ ⊤ := fun htop ↦ by
      rw [htop] at hle; exact WithTop.coe_ne_top (top_le_iff.mp hle)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne_top
    simp [π, ← hr]
  have harc_le : ∀ a : A, (π (C.arcOut a) - π (C.arcIn a)) * v a ≤ c a * v a := by
    intro a
    rcases eq_or_lt_of_le (hv.nonneg a) with h0 | hpos
    · rw [← h0]; simp
    · have hacomp := isArcCompat_of_pos_flow hx hv hpos
      have hin : a ∈ C.toArcLayeredDD.inArcs (C.arcIn a) :=
        C.toArcLayeredDD.mem_inArcs_iff.mpr rfl
      obtain ⟨q, hq_path, hq_comp⟩ := exists_compat_path_aux hx hv
        (k - (C.layer (C.arcIn a)).val) (C.arcIn a) le_rfl (Or.inr (Or.inr ⟨a, hin, hpos⟩))
      have hin_coe := hcoe_of_path (C.arcIn a) ⟨q, hq_path, hq_comp⟩
      have hout_coe := hcoe_of_path (C.arcOut a)
        ⟨a :: q, C.toArcLayeredDD.isArcPath_cons_iff.mpr ⟨rfl, hq_path⟩,
          fun b hb ↦ (List.mem_cons.mp hb).elim (fun h ↦ h ▸ hacomp) (hq_comp b)⟩
      have hbell := compatDistToTerm_le_add C c hacomp
      rw [hout_coe, hin_coe, ← WithTop.coe_add, WithTop.coe_le_coe] at hbell
      exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
  have hπ_root_le : π C.root ≤ ddFlowCost c v := by
    have htele := flow_balance_telescope hv π
    rw [hπ_term, sub_zero] at htele
    rw [htele, ddFlowCost_def]
    exact Finset.sum_le_sum fun a _ ↦ harc_le a
  have hroot_path := exists_compat_path_aux hx hv (k - (C.layer C.root).val) C.root le_rfl
    (Or.inr (Or.inl rfl))
  have hroot_coe := hcoe_of_path C.root hroot_path
  obtain ⟨p, hp_path, hp_comp, hp_cost⟩ := exists_compat_path_of_compatDistToTerm_eq_coe C c x
    (k - (C.layer C.root).val) C.root (π C.root) rfl hroot_coe
  refine ⟨p, (isCapCompatiblePath_iff_forall_isArcCompat C).mpr
    ⟨C.toArcLayeredDD.isRootTerminalPath_iff.mpr hp_path, hp_comp⟩, ?_⟩
  linarith

/-- Exact subproblem threshold equivalence between primal unit network flows and master-compatible
paths on any finite-arc capacitated layered decision diagram `C` at a binary master vector `x`. -/
theorem exists_isUnitDDNetworkFlow_le_iff {N A V I : Type*} {k : ℕ}
    [Fintype A] (C : SchedulingCapDD N A V I k) [IsSchedulingCapLayeredDD C]
    (c : A → ℝ) (T : ℝ) {x : I → ℝ} (hx : IsBinaryVec x) :
    (∃ v, IsSchedulingUnitFlow C x v ∧ ddFlowCost c v ≤ T) ↔
      ∃ p, C.IsCapCompatiblePath x p ∧ pathCost c p ≤ T := by
  constructor
  · rintro ⟨v, hv, hle⟩
    obtain ⟨p, hp, hp_le⟩ := exists_isCapCompatiblePath_le_ddFlowCost C c hx hv
    exact ⟨p, hp, hp_le.trans hle⟩
  · rintro ⟨p, hp, hp_le⟩
    exact ⟨pathUnitFlow p, isSchedulingUnitFlow_pathUnitFlow hx hp,
      (hp.ddFlowCost_pathUnitFlow c).trans_le hp_le⟩

/-! ### 2. Exact Scheduling Equivalences on `bddCapDD` and `mddCapDD` -/

/-- Exact equivalence between primal unit network flow feasibility on `bddCapDD n` within time
budget `P.avail` and duplicate-free sequence scheduling feasibility `P.IsMachineSeqFeasible` for a
binary machine column `x · m`. -/
theorem bddCap_networkFlow_iff_seqFeasible {n : ℕ} [NeZero n] {M Ω : Type*}
    (P : MachineSchedulingProblem (Fin n) M Ω) (ω : Ω) {x : Fin n → M → ℝ} {m : M}
    (hx : ∀ j : Fin n, IsBinary (x j m)) :
    (∃ v, IsSchedulingUnitFlow (bddCapDD n) (fun q ↦ x q m) v ∧
      ddFlowCost (bddCapArcCost (P.execTime ω) (P.setupTime ω)) v ≤ P.avail) ↔
      P.IsMachineSeqFeasible ω x m := by
  have hx_vec : IsBinaryVec (fun q ↦ x q m) := isBinaryVec_iff.mpr hx
  rw [exists_isUnitDDNetworkFlow_le_iff (bddCapDD n) _ P.avail hx_vec,
    MachineSchedulingProblem.isMachineSeqFeasible_iff]
  constructor
  · rintro ⟨p, hp, hcost⟩
    obtain ⟨hnodup, hmem, heq⟩ := bddCap_pathCost_eq_seqTime (P.execTime ω) (P.setupTime ω) hp
    exact ⟨bddCapPathToSeq p, hnodup, hmem, heq ▸ hcost⟩
  · rintro ⟨L, hnodup, hmem, hseq⟩
    obtain ⟨hp, hdec⟩ := isCapCompatiblePath_seqToBDDCapPath hx_vec hnodup hmem
    refine ⟨seqToBDDCapPath L hnodup, hp, ?_⟩
    rw [(bddCap_pathCost_eq_seqTime (P.execTime ω) (P.setupTime ω) hp).2.2, hdec]
    exact hseq

/-- Exact equivalence between primal unit network flow feasibility on `bddCapDD n` within time
budget `P.avail` and SCF subproblem schedule feasibility `P.IsMachineSCFScheduleFeasible` under
nonnegative timing parameters and positive task-to-task step durations. -/
theorem bddCap_networkFlow_iff_scfScheduleFeasible {n : ℕ} [NeZero n] {M Ω : Type*}
    (P : MachineSchedulingProblem (Fin n) M Ω) (ω : Ω) {x : Fin n → M → ℝ} {m : M}
    (hx : ∀ j : Fin n, IsBinary (x j m)) (hT : 0 ≤ P.avail)
    (ht : ∀ j : Fin n, 0 ≤ P.execTime ω j)
    (hd : ∀ (j : Fin n) (k : Option (Fin n)), 0 ≤ P.setupTime ω j k)
    (hpos : ∀ j k : Fin n, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k)) :
    (∃ v, IsSchedulingUnitFlow (bddCapDD n) (fun q ↦ x q m) v ∧
      ddFlowCost (bddCapArcCost (P.execTime ω) (P.setupTime ω)) v ≤ P.avail) ↔
      P.IsMachineSCFScheduleFeasible ω x m :=
  (bddCap_networkFlow_iff_seqFeasible P ω hx).trans
    (isMachineSCFScheduleFeasible_iff_seq hx hT ht hd hpos).symm

/-- Exact equivalence between primal unit network flow feasibility on `mddCapDD J` within time
budget `P.avail` and duplicate-free sequence scheduling feasibility `P.IsMachineSeqFeasible` for a
binary machine column `x · m`. -/
theorem mddCap_networkFlow_iff_seqFeasible {J M Ω : Type*}
    [Fintype J] [DecidableEq J] [Nonempty J]
    (P : MachineSchedulingProblem J M Ω) (ω : Ω) {x : J → M → ℝ} {m : M}
    (hx : ∀ j : J, IsBinary (x j m)) :
    (∃ v, IsSchedulingUnitFlow (mddCapDD J) (fun q ↦ x q m) v ∧
      ddFlowCost (mddCapArcCost (P.execTime ω) (P.setupTime ω)) v ≤ P.avail) ↔
      P.IsMachineSeqFeasible ω x m := by
  have hx_vec : IsBinaryVec (fun q ↦ x q m) := isBinaryVec_iff.mpr hx
  rw [exists_isUnitDDNetworkFlow_le_iff (mddCapDD J) _ P.avail hx_vec,
    MachineSchedulingProblem.isMachineSeqFeasible_iff]
  constructor
  · rintro ⟨p, hp, hcost⟩
    obtain ⟨hnodup, hmem, heq⟩ := mddCap_pathCost_eq_seqTime (P.execTime ω) (P.setupTime ω) hp
    exact ⟨mddCapPathToSeq p, hnodup, hmem, heq ▸ hcost⟩
  · rintro ⟨L, hnodup, hmem, hseq⟩
    obtain ⟨hp, _⟩ := isCapCompatiblePath_seqToMDDCapPath hx_vec hnodup hmem
    refine ⟨seqToMDDCapPath L hnodup, hp, ?_⟩
    rw [pathCost_seqToMDDCapPath (P.execTime ω) (P.setupTime ω) hx_vec hnodup hmem]
    exact hseq

/-- Exact equivalence between primal unit network flow feasibility on `mddCapDD J` within time
budget `P.avail` and SCF subproblem schedule feasibility `P.IsMachineSCFScheduleFeasible` under
nonnegative timing parameters and positive task-to-task step durations. -/
theorem mddCap_networkFlow_iff_scfScheduleFeasible {J M Ω : Type*}
    [Fintype J] [DecidableEq J] [Nonempty J]
    (P : MachineSchedulingProblem J M Ω) (ω : Ω) {x : J → M → ℝ} {m : M}
    (hx : ∀ j : J, IsBinary (x j m)) (hT : 0 ≤ P.avail)
    (ht : ∀ j : J, 0 ≤ P.execTime ω j)
    (hd : ∀ (j : J) (k : Option J), 0 ≤ P.setupTime ω j k)
    (hpos : ∀ j k : J, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k)) :
    (∃ v, IsSchedulingUnitFlow (mddCapDD J) (fun q ↦ x q m) v ∧
      ddFlowCost (mddCapArcCost (P.execTime ω) (P.setupTime ω)) v ≤ P.avail) ↔
      P.IsMachineSCFScheduleFeasible ω x m :=
  (mddCap_networkFlow_iff_seqFeasible P ω hx).trans
    (isMachineSCFScheduleFeasible_iff_seq hx hT ht hd hpos).symm

end FlowToPath

/-! ### 3. Literal vs. Complete Dual Network Flow and Terminal-Zero Normalization -/

section DualAndNormalization

/-- Literal dual network flow constraints imposing sign bounds on `α, β` and reduced-cost bounds on
`assignArcs` and `nonAssignArcs` while omitting reduced-cost bounds on uncapacitated arcs outside
`assignArcs ∪ nonAssignArcs`. -/
def IsLiteralDualDDNetworkFlow {N A V I : Type*} {k : ℕ}
    (C : SchedulingCapDD N A V I k) (c : A → ℝ) (π : N → ℝ) (α β : A → I → ℝ) : Prop :=
  (∀ a q, α a q ≤ 0) ∧
  (∀ a q, β a q ≤ 0) ∧
  (∀ a ∈ C.assignArcs,
    π (C.arcOut a) - π (C.arcIn a) + (∑ q ∈ C.reqSet a, α a q) ≤ c a) ∧
  (∀ a ∈ C.nonAssignArcs,
    π (C.arcOut a) - π (C.arcIn a) + (∑ q ∈ C.reqSet a, β a q) ≤ c a)

/-- Definitional equation for `IsLiteralDualDDNetworkFlow`. -/
lemma isLiteralDualDDNetworkFlow_def {N A V I : Type*} {k : ℕ}
    (C : SchedulingCapDD N A V I k) (c : A → ℝ) (π : N → ℝ) (α β : A → I → ℝ) :
    IsLiteralDualDDNetworkFlow C c π α β =
      ((∀ a q, α a q ≤ 0) ∧
        (∀ a q, β a q ≤ 0) ∧
        (∀ a ∈ C.assignArcs,
          π (C.arcOut a) - π (C.arcIn a) + (∑ q ∈ C.reqSet a, α a q) ≤ c a) ∧
        (∀ a ∈ C.nonAssignArcs,
          π (C.arcOut a) - π (C.arcIn a) + (∑ q ∈ C.reqSet a, β a q) ≤ c a)) := by rfl

/-- Unfolding equivalence for `IsLiteralDualDDNetworkFlow`. -/
@[simp, grind =]
theorem isLiteralDualDDNetworkFlow_iff {N A V I : Type*} {k : ℕ}
    {C : SchedulingCapDD N A V I k} {c : A → ℝ} {π : N → ℝ} {α β : A → I → ℝ} :
    IsLiteralDualDDNetworkFlow C c π α β ↔
      (∀ a q, α a q ≤ 0) ∧
        (∀ a q, β a q ≤ 0) ∧
        (∀ a ∈ C.assignArcs,
          π (C.arcOut a) - π (C.arcIn a) + (∑ q ∈ C.reqSet a, α a q) ≤ c a) ∧
        (∀ a ∈ C.nonAssignArcs,
          π (C.arcOut a) - π (C.arcIn a) + (∑ q ∈ C.reqSet a, β a q) ≤ c a) := by rfl

/-- On `mddCapDD J`, `IsLiteralDualDDNetworkFlow` is equivalent to `IsSchedulingDualFlow`
because every arc of `mddCapDD J` belongs to `assignArcs ∪ nonAssignArcs`. -/
theorem isLiteralDualDDNetworkFlow_mddCapDD_iff {J : Type*} [Fintype J] [DecidableEq J]
    {c : MDDCapArc J → ℝ} {π : MDDCapNode J → ℝ} {α β : MDDCapArc J → J → ℝ} :
    IsLiteralDualDDNetworkFlow (mddCapDD J) c π α β ↔
      IsSchedulingDualFlow (mddCapDD J) c π α β := by
  rw [isLiteralDualDDNetworkFlow_iff, isSchedulingDualFlow_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4,
    fun _ ha1 ha0 ↦ (not_notMem_mddCapDD_assignArcs_and_nonAssignArcs ha1 ha0).elim⟩,
    fun ⟨h1, h2, h3, h4, _⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

private lemma bddCapArcCost_nonneg {n : ℕ} {exec : Fin n → ℝ}
    {setup : Fin n → Option (Fin n) → ℝ} (hexec : ∀ j, 0 ≤ exec j)
    (hsetup : ∀ j k, 0 ≤ setup j k) (a : BDDCapArc n) :
    0 ≤ bddCapArcCost exec setup a := by
  cases a with
  | stopArc src _ _ _ =>
    rw [bddCapArcCost_stopArc]
    cases src.lastJob with | none => exact le_rfl | some prev => exact hsetup prev none
  | assignStep src hsrc _ _ =>
    rw [bddCapArcCost_assignStep]
    have h1 : 0 ≤ match src.lastJob with
        | none => (0 : ℝ)
        | some prev => setup prev (some ⟨src.layerVal % n,
          Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩) := by
      cases src.lastJob with | none => exact le_rfl | some prev => exact hsetup prev _
    have h2 : 0 ≤ if src.layerVal / n + 1 = n then
        setup ⟨src.layerVal % n, Nat.mod_lt _ (bddCap_pos_of_lt_mul hsrc)⟩ none else 0 := by
      split_ifs <;> [exact hsetup _ none; exact le_rfl]
    exact add_nonneg (add_nonneg h1 (hexec _)) h2
  | skipArc _ _ _ => rw [bddCapArcCost_skipArc]

/-- Concrete two-job counterexample on `bddCapDD 2` under all standing CC-PMSP assumptions:
because `IsLiteralDualDDNetworkFlow` omits `π_n - π_{n'} ≤ c(a)` on uncapacitated skip arcs
`a ∉ assignArcs ∪ nonAssignArcs`, setting `π .root = 10` (with `π = 0` elsewhere and
`α(assignStep .root, ·) = -10`) satisfies `IsLiteralDualDDNetworkFlow`, strictly violates weak
duality against the optimal primal flow for the master/SCF-feasible schedule `x · 0 = ![0, 1]`,
`z 0 = 1`, and strictly cuts off `(x, z)` via `basicDDBendersCutLHS > P.avail`. -/
theorem literalDualDDNetworkFlow_bddCapDD_counterexample :
    let P : MachineSchedulingProblem (Fin 2) (Fin 1) (Fin 1) :=
      { utility := fun _ ↦ 1, execTime := fun _ _ ↦ 1, setupTime := fun _ _ _ ↦ 1,
        avail := 2, capB := 2, risk := 1 / 2, prob := fun _ ↦ 1, bigM := 10 }
    let c : BDDCapArc 2 → ℝ := bddCapArcCost (P.execTime 0) (P.setupTime 0)
    let x : Fin 2 → Fin 1 → ℝ := fun j _ ↦ ![0, 1] j
    let z : Fin 1 → ℝ := fun _ ↦ 1
    let π : BDDCapNode 2 → ℝ := fun u ↦ if u = .root then 10 else 0
    let α : BDDCapArc 2 → Fin 2 → ℝ := fun a _ ↦ if a.src = .root then -10 else 0
    let β : BDDCapArc 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    (∀ ω j, 0 < P.execTime ω j) ∧
    (∀ ω j k, 0 ≤ P.setupTime ω j k) ∧
    (∀ ω, Scheduling.IsTriangleSubadditive (P.execTime ω) (fun a b ↦ P.setupTime ω a (some b))) ∧
    (∀ ω a b, P.setupTime ω a none ≤
      P.setupTime ω a (some b) + P.execTime ω b + P.setupTime ω b none) ∧
    0 < P.avail ∧ (0 < P.risk ∧ P.risk < 1) ∧ P.capB = 2 ∧
    P.IsMasterPairFeasible x z ∧
    P.IsMachineSCFScheduleFeasible 0 x 0 ∧
    P.IsWeightedCCPFeasible x ∧
    π .terminal = 0 ∧
    IsLiteralDualDDNetworkFlow (bddCapDD 2) c π α β ∧
    ∃ v_opt : BDDCapArc 2 → ℝ,
      IsSchedulingUnitFlow (bddCapDD 2) (fun q ↦ x q 0) v_opt ∧
      (∀ v, IsSchedulingUnitFlow (bddCapDD 2) (fun q ↦ x q 0) v →
        ddFlowCost c v_opt ≤ ddFlowCost c v) ∧
      ddFlowCost c v_opt ≤ P.avail ∧
      ddFlowCost c v_opt < schedulingDualObj (bddCapDD 2) (fun q ↦ x q 0) π α β ∧
      P.avail < basicDDBendersCutLHS (bddCapDD 2) P.bigM π α β (fun q ↦ x q 0) (z 0) := by
  intro P c x z π α β
  have hx_bin : ∀ j : Fin 2, IsBinary (x j 0) := fun j ↦ by
    fin_cases j <;> [exact isBinary_zero; exact isBinary_one]
  have hx_vec : IsBinaryVec (fun q ↦ x q 0) := isBinaryVec_iff.mpr hx_bin
  have hmast : P.IsMasterPairFeasible x z := by
    refine ⟨⟨fun j m ↦ ?_, fun j ↦ ?_, fun m ↦ ?_⟩, fun _ ↦ isBinary_one, ?_⟩
    · fin_cases m; exact hx_bin j
    · fin_cases j <;> simp [x]
    · fin_cases m; simp [x, Fin.sum_univ_two, P]
    · simp [P, z]
  have hmem_one : ∀ j : Fin 2, j ∈ ([1] : List (Fin 2)) ↔ x j 0 = 1 := fun j ↦ by
    fin_cases j <;> simp [x]
  have hseq_feas : P.IsMachineSeqFeasible 0 x 0 :=
    ⟨[1], by simp, hmem_one, by simp only [seqTime_singleton, P]; norm_num⟩
  have hscf_feas : P.IsMachineSCFScheduleFeasible 0 x 0 :=
    (isMachineSCFScheduleFeasible_iff_seq hx_bin (by norm_num [P]) (fun _ ↦ by norm_num [P])
      (fun _ _ ↦ by norm_num [P]) (fun _ _ _ ↦ by norm_num [P])).mpr hseq_feas
  have hw_feas : P.IsWeightedCCPFeasible x :=
    (MachineSchedulingProblem.isWeightedCCPFeasible_iff_exists_masterPair
      (fun _ ↦ by norm_num [P])).mpr
      ⟨z, hmast, fun ω _ m ↦ by fin_cases ω; fin_cases m; exact hscf_feas⟩
  have hroot_eq : (bddCapDD 2).root = .root := rfl
  have hterm_eq : (bddCapDD 2).terminal = .terminal := rfl
  have hrt : (.root : BDDCapNode 2) ≠ .terminal :=
    (bddCapDD 2).toArcLayeredDD.root_ne_terminal
  have hdual_lit : IsLiteralDualDDNetworkFlow (bddCapDD 2) c π α β := by
    refine ⟨fun a _ ↦ ?_, fun _ _ ↦ le_rfl, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · dsimp [α]; split_ifs <;> norm_num
    · have hc0 : 0 ≤ c a := bddCapArcCost_nonneg (fun _ ↦ by norm_num [P])
        (fun _ _ ↦ by norm_num [P]) a
      have hin_ne : (bddCapDD 2).arcIn a ≠ .root := (bddCapDD 2).toArcLayeredDD.arcIn_ne_root a
      rw [mem_bddCapDD_assignArcs_iff] at ha
      cases a with
      | assignStep src hsrc hpos hj =>
        have hπ_in : π ((bddCapDD 2).arcIn (.assignStep src hsrc hpos hj)) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hin_ne
        have hout_src : (bddCapDD 2).arcOut (.assignStep src hsrc hpos hj) = src := rfl
        have hsrc_eq : (BDDCapArc.assignStep src hsrc hpos hj).src = src := rfl
        rw [hπ_in, hout_src]
        by_cases hsr : src = .root
        · subst hsr
          have hreq0 : (bddCapDD 2).reqSet (.assignStep .root hsrc hpos hj) = {0} := rfl
          rw [hreq0]
          simp only [π, α, hsrc_eq, ↓reduceIte, Finset.sum_singleton]
          linarith
        · simp only [π, α, hsrc_eq, hsr, ↓reduceIte, Finset.sum_const_zero]
          linarith
      | stopArc _ _ _ _ | skipArc _ _ _ => exact Bool.noConfusion ha
    · have hc0 : 0 ≤ c a := bddCapArcCost_nonneg (fun _ ↦ by norm_num [P])
        (fun _ _ ↦ by norm_num [P]) a
      rw [mem_bddCapDD_nonAssignArcs_iff] at ha
      cases a with
      | stopArc src hsrc hpos hlast =>
        have hsr : src ≠ .root := fun h ↦ by subst h; simp at hlast
        have hout_src : (bddCapDD 2).arcOut (.stopArc src hsrc hpos hlast) = src := rfl
        have hin_term : (bddCapDD 2).arcIn (.stopArc src hsrc hpos hlast) = .terminal := rfl
        rw [hout_src, hin_term]
        simp only [π, β, hsr, hrt.symm, ↓reduceIte, Finset.sum_const_zero]
        linarith
      | assignStep _ _ _ _ | skipArc _ _ _ => exact Bool.noConfusion ha
  have hdual_val : schedulingDualObj (bddCapDD 2) (fun q ↦ x q 0) π α β = 10 := by
    rw [schedulingDualObj_def]
    have hsum1 : ∑ a ∈ (bddCapDD 2).assignArcs,
        ∑ q ∈ (bddCapDD 2).reqSet a, x q 0 * α a q = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      rw [mem_bddCapDD_assignArcs_iff] at ha
      cases a with
      | assignStep src hsrc hpos hj =>
        have hsrc_eq : (BDDCapArc.assignStep src hsrc hpos hj).src = src := rfl
        by_cases hsr : src = .root
        · subst hsr
          have hreq0 : (bddCapDD 2).reqSet (.assignStep .root hsrc hpos hj) = {0} := rfl
          rw [hreq0]; simp [x]
        · simp [α, hsrc_eq, hsr]
      | stopArc _ _ _ _ | skipArc _ _ _ => exact Bool.noConfusion ha
    have hsum0 : ∑ a ∈ (bddCapDD 2).nonAssignArcs,
        ∑ q ∈ (bddCapDD 2).reqSet a, (1 - x q 0) * β a q = 0 := by simp [β]
    rw [hsum1, hsum0, hroot_eq, hterm_eq]
    simp only [π, hrt.symm, ↓reduceIte]
    norm_num
  obtain ⟨hp_opt, hdec_opt⟩ := isCapCompatiblePath_seqToBDDCapPath hx_vec
    (by simp : ([1] : List (Fin 2)).Nodup) hmem_one
  let p_opt := seqToBDDCapPath ([1] : List (Fin 2)) (by simp)
  let v_opt := pathUnitFlow p_opt
  have hv_opt : IsSchedulingUnitFlow (bddCapDD 2) (fun q ↦ x q 0) v_opt :=
    isSchedulingUnitFlow_pathUnitFlow hx_vec hp_opt
  have hv_opt_cost : ddFlowCost c v_opt = 2 := by
    rw [hp_opt.ddFlowCost_pathUnitFlow c,
      (bddCap_pathCost_eq_seqTime (P.execTime 0) (P.setupTime 0) hp_opt).2.2, hdec_opt]
    simp only [seqTime_singleton, P]; norm_num
  have hv_min : ∀ v, IsSchedulingUnitFlow (bddCapDD 2) (fun q ↦ x q 0) v →
      ddFlowCost c v_opt ≤ ddFlowCost c v := by
    intro v hv
    obtain ⟨p, hp, hp_le⟩ := exists_isCapCompatiblePath_le_ddFlowCost (bddCapDD 2) c hx_vec hv
    obtain ⟨hnodup, hmem_p, hcost_p⟩ :=
      bddCap_pathCost_eq_seqTime (P.execTime 0) (P.setupTime 0) hp
    have hL_eq : bddCapPathToSeq p = [1] := by
      cases hL : bddCapPathToSeq p with
      | nil =>
        have h1 := (hmem_p 1).mpr (by simp [x])
        rw [hL] at h1; simp at h1
      | cons j js =>
        have hj1 : j = 1 := by
          have hjx : x j 0 = 1 := (hmem_p j).mp (hL ▸ List.mem_cons_self)
          fin_cases j <;> simp [x] at hjx ⊢
        subst hj1
        cases js with
        | nil => rfl
        | cons k ks =>
          have hkx : x k 0 = 1 := (hmem_p k).mp (hL ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          have hk1 : k = 1 := by fin_cases k <;> simp [x] at hkx ⊢
          subst hk1
          rw [hL] at hnodup; simp at hnodup
    have hp_val : pathCost c p = 2 := by
      rw [hcost_p, hL_eq]; simp only [seqTime_singleton, P]; norm_num
    linarith
  refine ⟨fun _ _ ↦ by norm_num [P], fun _ _ _ ↦ by norm_num [P],
    fun _ _ _ _ ↦ by norm_num [P], fun _ _ _ ↦ by norm_num [P],
    by norm_num [P], ⟨by norm_num [P], by norm_num [P]⟩, rfl,
    hmast, hscf_feas, hw_feas, ite_eq_right_iff.mpr fun h ↦ absurd h hrt.symm, hdual_lit,
    v_opt, hv_opt, hv_min, by linarith [show P.avail = 2 from rfl], by linarith, ?_⟩
  have hcut : basicDDBendersCutLHS (bddCapDD 2) P.bigM π α β (fun q ↦ x q 0) (z 0) = 10 := by
    dsimp [z]; rw [basicDDBendersCutLHS_one, hdual_val]
  linarith [show P.avail = 2 from rfl]

/-- Terminal-zero shifted node potential vector `π n - π C.terminal`. -/
def normalizePotentials {N A V I : Type*} {k : ℕ}
    (C : SchedulingCapDD N A V I k) (π : N → ℝ) (n : N) : ℝ :=
  π n - π C.terminal

/-- Definitional equation for `normalizePotentials`. -/
lemma normalizePotentials_def {N A V I : Type*} {k : ℕ}
    (C : SchedulingCapDD N A V I k) (π : N → ℝ) :
    normalizePotentials C π = fun n ↦ π n - π C.terminal := by rfl

/-- Pointwise evaluation of `normalizePotentials`. -/
@[simp, grind =]
theorem normalizePotentials_apply {N A V I : Type*} {k : ℕ}
    (C : SchedulingCapDD N A V I k) (π : N → ℝ) (n : N) :
    normalizePotentials C π n = π n - π C.terminal := by rfl

/-- Terminal-zero normalization preserves dual network flow feasibility and satisfies
`normalizePotentials C π C.terminal = 0`. -/
theorem isSchedulingDualFlow_normalizePotentials {N A V I : Type*} {k : ℕ}
    {C : SchedulingCapDD N A V I k} {c : A → ℝ} {π : N → ℝ} {α β : A → I → ℝ}
    (hdual : IsSchedulingDualFlow C c π α β) :
    IsSchedulingDualFlow C c (normalizePotentials C π) α β ∧
      normalizePotentials C π C.terminal = 0 :=
  ⟨hdual.sub_const (π C.terminal), sub_self _⟩

/-- `schedulingDualObj` is invariant under `normalizePotentials`. -/
@[simp]
theorem schedulingDualObj_normalizePotentials {N A V I : Type*} {k : ℕ}
    (C : SchedulingCapDD N A V I k) (x : I → ℝ) (π : N → ℝ) (α β : A → I → ℝ) :
    schedulingDualObj C x (normalizePotentials C π) α β = schedulingDualObj C x π α β := by
  simp [schedulingDualObj_def]

/-- `basicDDBendersCutLHS` is invariant under `normalizePotentials`. -/
@[simp]
theorem basicDDBendersCutLHS_normalizePotentials {N A V I : Type*} {k : ℕ}
    (C : SchedulingCapDD N A V I k) (bigM : ℝ) (π : N → ℝ)
    (α β : A → I → ℝ) (x : I → ℝ) (z : ℝ) :
    basicDDBendersCutLHS C bigM (normalizePotentials C π) α β x z =
      basicDDBendersCutLHS C bigM π α β x z := by
  simp [basicDDBendersCutLHS_def]

/-- `strategy1DDBendersCutLHS` is invariant under `normalizePotentials`. -/
@[simp]
theorem strategy1DDBendersCutLHS_normalizePotentials {N A V I D_idx : Type*} {k : ℕ}
    [Fintype I] [Fintype D_idx] (C : SchedulingCapDD N A V I k) (Γ : D_idx → Finset A)
    (bigM : ℝ) (π : N → ℝ) (α β : A → I → ℝ) (x : I → ℝ) (z : ℝ) :
    strategy1DDBendersCutLHS C Γ bigM (normalizePotentials C π) α β x z =
      strategy1DDBendersCutLHS C Γ bigM π α β x z := by
  simp [strategy1DDBendersCutLHS_def]

/-- `strategy2DDBendersCutLHS` is invariant under `normalizePotentials`. -/
@[simp]
theorem strategy2DDBendersCutLHS_normalizePotentials {N A V I D_idx : Type*} {k : ℕ}
    [Fintype I] [Fintype D_idx] (C : SchedulingCapDD N A V I k) (Γ : D_idx → Finset A)
    (bigM : ℝ) (π : N → ℝ) (α β : A → I → ℝ) (l : A → ℝ) (x : I → ℝ) (z : ℝ) :
    strategy2DDBendersCutLHS C Γ bigM (normalizePotentials C π) α β l x z =
      strategy2DDBendersCutLHS C Γ bigM π α β l x z := by
  simp [strategy2DDBendersCutLHS_def]

/-- Under terminal-zero normalization `π C.terminal = 0`, `schedulingDualObj` simplifies to the
root-potential form `π C.root + ∑_{A_1} ... + ∑_{A_0} ...`. -/
@[scoped simp]
theorem schedulingDualObj_of_terminal_zero {N A V I : Type*} {k : ℕ}
    (C : SchedulingCapDD N A V I k) (x : I → ℝ) {π : N → ℝ} (hπ : π C.terminal = 0)
    (α β : A → I → ℝ) :
    schedulingDualObj C x π α β =
      π C.root + (∑ a ∈ C.assignArcs, ∑ q ∈ C.reqSet a, x q * α a q) +
        (∑ a ∈ C.nonAssignArcs, ∑ q ∈ C.reqSet a, (1 - x q) * β a q) := by
  rw [schedulingDualObj_def, hπ, sub_zero]

/-- Under terminal-zero normalization `π C.terminal = 0`, `basicDDBendersCutLHS` simplifies to the
printed basic Benders cut left-hand side with `π C.root`. -/
theorem basicDDBendersCutLHS_of_terminal_zero {N A V I : Type*} {k : ℕ}
    (C : SchedulingCapDD N A V I k) (bigM : ℝ) {π : N → ℝ} (hπ : π C.terminal = 0)
    (α β : A → I → ℝ) (x : I → ℝ) (z : ℝ) :
    basicDDBendersCutLHS C bigM π α β x z =
      bigM * (z - 1) + π C.root +
        (∑ a ∈ C.assignArcs, ∑ q ∈ C.reqSet a, α a q * x q) +
        (∑ a ∈ C.nonAssignArcs, ∑ q ∈ C.reqSet a, β a q * (1 - x q)) := by
  rw [basicDDBendersCutLHS_def, hπ, sub_zero]

/-- Under terminal-zero normalization `π C.terminal = 0`, `strategy1DDBendersCutLHS` simplifies to
the Strategy 1 Benders cut left-hand side with `π C.root`. -/
@[scoped simp]
theorem strategy1DDBendersCutLHS_of_terminal_zero {N A V I D_idx : Type*} {k : ℕ}
    [Fintype I] [Fintype D_idx] (C : SchedulingCapDD N A V I k) (Γ : D_idx → Finset A)
    (bigM : ℝ) {π : N → ℝ} (hπ : π C.terminal = 0) (α β : A → I → ℝ) (x : I → ℝ) (z : ℝ) :
    strategy1DDBendersCutLHS C Γ bigM π α β x z =
      bigM * (z - 1) + π C.root +
        (∑ q : I, ∑ d : D_idx, minArcDualCoeff (Γ d) C.reqSet α q * x q) +
        (∑ q : I, minArcDualCoeff C.nonAssignArcs C.reqSet β q * (1 - x q)) := by
  rw [strategy1DDBendersCutLHS_def, hπ, sub_zero]

/-- Under terminal-zero normalization `π C.terminal = 0`, `strategy2DDBendersCutLHS` simplifies to
the Strategy 2 Benders cut left-hand side with `π C.root` and `liftedArcDualCoeff (π C.root)`. -/
@[scoped simp]
theorem strategy2DDBendersCutLHS_of_terminal_zero {N A V I D_idx : Type*} {k : ℕ}
    [Fintype I] [Fintype D_idx] (C : SchedulingCapDD N A V I k) (Γ : D_idx → Finset A)
    (bigM : ℝ) {π : N → ℝ} (hπ : π C.terminal = 0) (α β : A → I → ℝ) (l : A → ℝ)
    (x : I → ℝ) (z : ℝ) :
    strategy2DDBendersCutLHS C Γ bigM π α β l x z =
      bigM * (z - 1) + π C.root +
        (∑ q : I, ∑ d : D_idx, minArcDualCoeff (Γ d) C.reqSet
          (liftedArcDualCoeff (π C.root) l α) q * x q) +
        (∑ q : I, minArcDualCoeff C.nonAssignArcs C.reqSet
          (liftedArcDualCoeff (π C.root) l β) q * (1 - x q)) := by
  rw [strategy2DDBendersCutLHS_def, hπ, sub_zero]

end DualAndNormalization

/-! ### 4. Forced-Arc Precomputation LP and Lozano–Smith Master Benders Cuts -/

section ForcedArcAndMasterCuts

/-- Feasibility of `(x, v)` in the cardinality-bounded forced-arc precomputation problem at arc
`ahat`: binary `x` with `∑ i, x i ≤ capB`, feasible unit network flow `v` for `x`, and forced unit
flow `v ahat = 1`. -/
def IsForcedArcFlowFeasible {N A V I : Type*} {k : ℕ} [Fintype I] [Fintype A]
    (C : SchedulingCapDD N A V I k) (capB : ℕ) (ahat : A) (x : I → ℝ) (v : A → ℝ) : Prop :=
  IsBinaryVec x ∧
  (∑ i : I, x i ≤ (capB : ℝ)) ∧
  IsSchedulingUnitFlow C x v ∧
  v ahat = 1

/-- Definitional equation for `IsForcedArcFlowFeasible`. -/
lemma isForcedArcFlowFeasible_def {N A V I : Type*} {k : ℕ} [Fintype I] [Fintype A]
    (C : SchedulingCapDD N A V I k) (capB : ℕ) (ahat : A) (x : I → ℝ) (v : A → ℝ) :
    IsForcedArcFlowFeasible C capB ahat x v =
      (IsBinaryVec x ∧
        (∑ i : I, x i ≤ (capB : ℝ)) ∧
        IsSchedulingUnitFlow C x v ∧
        v ahat = 1) := by rfl

/-- Unfolding equivalence for `IsForcedArcFlowFeasible`. -/
@[simp, grind =]
theorem isForcedArcFlowFeasible_iff {N A V I : Type*} {k : ℕ} [Fintype I] [Fintype A]
    {C : SchedulingCapDD N A V I k} {capB : ℕ} {ahat : A} {x : I → ℝ} {v : A → ℝ} :
    IsForcedArcFlowFeasible C capB ahat x v ↔
      IsBinaryVec x ∧
        (∑ i : I, x i ≤ (capB : ℝ)) ∧
        IsSchedulingUnitFlow C x v ∧
        v ahat = 1 := by rfl

/-- Assignment-arc-restricted linear flow objective `∑ a ∈ C.assignArcs, c a * v a`. -/
def ddAssignFlowCost {N A V I : Type*} {k : ℕ}
    (C : SchedulingCapDD N A V I k) (c : A → ℝ) (v : A → ℝ) : ℝ :=
  ∑ a ∈ C.assignArcs, c a * v a

/-- Definitional equation for `ddAssignFlowCost`. -/
lemma ddAssignFlowCost_def {N A V I : Type*} {k : ℕ}
    (C : SchedulingCapDD N A V I k) (c : A → ℝ) :
    ddAssignFlowCost C c = fun v ↦ ∑ a ∈ C.assignArcs, c a * v a := by rfl

/-- Pointwise evaluation of `ddAssignFlowCost`. -/
@[simp, grind =]
theorem ddAssignFlowCost_apply {N A V I : Type*} {k : ℕ}
    (C : SchedulingCapDD N A V I k) (c : A → ℝ) (v : A → ℝ) :
    ddAssignFlowCost C c v = ∑ a ∈ C.assignArcs, c a * v a := by rfl

/-- When arc costs outside `C.assignArcs` and arc flows `v` are nonnegative, the
`assignArcs`-restricted objective `ddAssignFlowCost` is bounded above by the full `ddFlowCost`. -/
theorem ddAssignFlowCost_le_ddFlowCost {N A V I : Type*} {k : ℕ} [Fintype A]
    (C : SchedulingCapDD N A V I k) {c v : A → ℝ}
    (hc : ∀ a, a ∉ C.assignArcs → 0 ≤ c a) (hv : ∀ a, 0 ≤ v a) :
    ddAssignFlowCost C c v ≤ ddFlowCost c v := by
  classical
  rw [ddAssignFlowCost_apply, ddFlowCost_def,
    ← Finset.sum_sdiff (Finset.subset_univ C.assignArcs)]
  have hnonneg : 0 ≤ ∑ a ∈ Finset.univ \ C.assignArcs, c a * v a :=
    Finset.sum_nonneg fun a ha ↦ mul_nonneg (hc a (Finset.mem_sdiff.mp ha).2) (hv a)
  linarith

/-- Validity of a forced-arc path lower-bound vector `l : A → ℝ` across all binary master vectors
`x` of cardinality at most `capB`: along every `x`-compatible path `p` and every capacitated arc
`a ∈ p` with nonempty requirement set, `l a ≤ pathCost c p`. -/
def IsValidCapBForcedArcLB {N A V I : Type*} {k : ℕ} [Fintype I]
    (C : SchedulingCapDD N A V I k) (capB : ℕ) (c : A → ℝ) (l : A → ℝ) : Prop :=
  ∀ x : I → ℝ, IsBinaryVec x → (∑ i : I, x i ≤ (capB : ℝ)) →
    ∀ p : List A, C.IsCapCompatiblePath x p →
      ∀ a ∈ p, a ∈ C.assignArcs ∨ a ∈ C.nonAssignArcs →
        (C.reqSet a).Nonempty → l a ≤ pathCost c p

/-- Definitional equation for `IsValidCapBForcedArcLB`. -/
lemma isValidCapBForcedArcLB_def {N A V I : Type*} {k : ℕ} [Fintype I]
    (C : SchedulingCapDD N A V I k) (capB : ℕ) (c : A → ℝ) (l : A → ℝ) :
    IsValidCapBForcedArcLB C capB c l =
      (∀ x : I → ℝ, IsBinaryVec x → (∑ i : I, x i ≤ (capB : ℝ)) →
        ∀ p : List A, C.IsCapCompatiblePath x p →
          ∀ a ∈ p, a ∈ C.assignArcs ∨ a ∈ C.nonAssignArcs →
            (C.reqSet a).Nonempty → l a ≤ pathCost c p) := by rfl

/-- Unfolding equivalence for `IsValidCapBForcedArcLB`. -/
@[simp, grind =]
theorem isValidCapBForcedArcLB_iff {N A V I : Type*} {k : ℕ} [Fintype I]
    {C : SchedulingCapDD N A V I k} {capB : ℕ} {c : A → ℝ} {l : A → ℝ} :
    IsValidCapBForcedArcLB C capB c l ↔
      ∀ x : I → ℝ, IsBinaryVec x → (∑ i : I, x i ≤ (capB : ℝ)) →
        ∀ p : List A, C.IsCapCompatiblePath x p →
          ∀ a ∈ p, a ∈ C.assignArcs ∨ a ∈ C.nonAssignArcs →
            (C.reqSet a).Nonempty → l a ≤ pathCost c p := by rfl

/-- Every `x`-compatible path `p` containing `a` (for binary `x` with `∑ i, x i ≤ capB`) induces a
feasible solution `(x, pathUnitFlow p)` of `IsForcedArcFlowFeasible C capB a`. -/
theorem isForcedArcFlowFeasible_pathUnitFlow {N A V I : Type*} {k : ℕ}
    [Fintype I] [Fintype A] {C : SchedulingCapDD N A V I k} [IsSchedulingCapLayeredDD C]
    {capB : ℕ} {a : A} {x : I → ℝ} (hx : IsBinaryVec x) (hcap : ∑ i : I, x i ≤ (capB : ℝ))
    {p : List A} (hp : C.IsCapCompatiblePath x p) (ha : a ∈ p) :
    IsForcedArcFlowFeasible C capB a x (pathUnitFlow p) :=
  ⟨hx, hcap, isSchedulingUnitFlow_pathUnitFlow hx hp, pathUnitFlow_eq_one ha⟩

/-- Any lower bound `l a` on `ddFlowCost c v` across feasible forced-arc flows `(x, v)` (taking an
arbitrary real value such as `π C.root - π C.terminal` whenever `IsForcedArcFlowFeasible C capB a`
is infeasible) satisfies `IsValidCapBForcedArcLB C capB c l`. -/
theorem isValidCapBForcedArcLB_of_ddFlowCost_lb {N A V I : Type*} {k : ℕ}
    [Fintype I] [Fintype A] (C : SchedulingCapDD N A V I k) [IsSchedulingCapLayeredDD C]
    (capB : ℕ) (c l : A → ℝ)
    (hlb : ∀ a : A, a ∈ C.assignArcs ∨ a ∈ C.nonAssignArcs → (C.reqSet a).Nonempty →
      (∃ x v, IsForcedArcFlowFeasible C capB a x v) →
      ∀ x v, IsForcedArcFlowFeasible C capB a x v → l a ≤ ddFlowCost c v) :
    IsValidCapBForcedArcLB C capB c l := by
  intro x hx hcap p hp a hap hcap_arc hne
  have hfeas := isForcedArcFlowFeasible_pathUnitFlow hx hcap hp hap
  exact (hlb a hcap_arc hne ⟨x, pathUnitFlow p, hfeas⟩ x (pathUnitFlow p) hfeas).trans_eq
    (hp.ddFlowCost_pathUnitFlow c)

/-- Any lower bound `l a` on the `assignArcs`-restricted objective `ddAssignFlowCost C c v` across
feasible forced-arc flows `(x, v)` satisfies `IsValidCapBForcedArcLB C capB c l` whenever arc costs
outside `C.assignArcs` are nonnegative. -/
theorem isValidCapBForcedArcLB_of_ddAssignFlowCost_lb {N A V I : Type*} {k : ℕ}
    [Fintype I] [Fintype A] (C : SchedulingCapDD N A V I k) [IsSchedulingCapLayeredDD C]
    (capB : ℕ) {c l : A → ℝ} (hc : ∀ b, b ∉ C.assignArcs → 0 ≤ c b)
    (hlb : ∀ a : A, a ∈ C.assignArcs ∨ a ∈ C.nonAssignArcs → (C.reqSet a).Nonempty →
      (∃ x v, IsForcedArcFlowFeasible C capB a x v) →
      ∀ x v, IsForcedArcFlowFeasible C capB a x v → l a ≤ ddAssignFlowCost C c v) :
    IsValidCapBForcedArcLB C capB c l :=
  isValidCapBForcedArcLB_of_ddFlowCost_lb C capB c l fun a hcap_arc hne hex x v hfeas ↦
    (hlb a hcap_arc hne hex x v hfeas).trans
      (ddAssignFlowCost_le_ddFlowCost C hc hfeas.2.2.1.nonneg)

private noncomputable def finsetIndVec {I : Type*} (S : Finset I) (i : I) : ℝ :=
  @ite ℝ (i ∈ S) (Classical.propDecidable _) 1 0

private lemma finite_isBinaryVec (I : Type*) [Finite I] :
    Set.Finite {x : I → ℝ | IsBinaryVec x} := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  refine (((Finset.univ : Finset I).powerset.image finsetIndVec).finite_toSet).subset ?_
  intro x hx
  rw [Finset.coe_image, Set.mem_image]
  refine ⟨Finset.univ.filter (fun i ↦ x i = 1), Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
  funext i
  simp only [finsetIndVec, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases isBinaryVec_iff.mp hx i with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma finite_forcedArcCompatiblePairs {N A V I : Type*} {k : ℕ}
    [Fintype I] [Finite A] (C : SchedulingCapDD N A V I k) [IsSchedulingCapLayeredDD C]
    (capB : ℕ) (a : A) :
    Set.Finite {xp : (I → ℝ) × List A |
      IsBinaryVec xp.1 ∧ (∑ i : I, xp.1 i ≤ (capB : ℝ)) ∧
        C.IsCapCompatiblePath xp.1 xp.2 ∧ a ∈ xp.2} :=
  ((finite_isBinaryVec I).prod C.toArcLayeredDD.finite_isRootTerminalPath).subset
    fun _ h ↦ ⟨h.1, h.2.2.1.isRootTerminalPath⟩

/-- Finite set of master-path pairs `(x, p)` such that `x` is binary with `∑ i, x i ≤ capB`, `p` is
an `x`-compatible path in `C`, and `a ∈ p`. -/
noncomputable def forcedArcCompatiblePairs {N A V I : Type*} {k : ℕ}
    [Fintype I] [Finite A] (C : SchedulingCapDD N A V I k) [IsSchedulingCapLayeredDD C]
    (capB : ℕ) (a : A) : Finset ((I → ℝ) × List A) :=
  (finite_forcedArcCompatiblePairs C capB a).toFinset

/-- Membership characterization for `forcedArcCompatiblePairs`. -/
@[simp, grind =]
theorem mem_forcedArcCompatiblePairs_iff {N A V I : Type*} {k : ℕ}
    [Fintype I] [Finite A] {C : SchedulingCapDD N A V I k} [IsSchedulingCapLayeredDD C]
    {capB : ℕ} {a : A} {xp : (I → ℝ) × List A} :
    xp ∈ forcedArcCompatiblePairs C capB a ↔
      IsBinaryVec xp.1 ∧ (∑ i : I, xp.1 i ≤ (capB : ℝ)) ∧
        C.IsCapCompatiblePath xp.1 xp.2 ∧ a ∈ xp.2 := by
  rw [forcedArcCompatiblePairs, Set.Finite.mem_toFinset]; rfl

/-- Exact optimal path-level forced-arc lower bound taking the minimum of `pathCost c p` over
`forcedArcCompatiblePairs C capB a`, defaulting to `πRootTerm` when empty. -/
noncomputable def optimalForcedArcPathLB {N A V I : Type*} {k : ℕ}
    [Fintype I] [Finite A] (C : SchedulingCapDD N A V I k) [IsSchedulingCapLayeredDD C]
    (capB : ℕ) (c : A → ℝ) (πRootTerm : ℝ) (a : A) : ℝ :=
  if h : (forcedArcCompatiblePairs C capB a).Nonempty then
    (forcedArcCompatiblePairs C capB a).inf' h (fun xp ↦ pathCost c xp.2)
  else πRootTerm

/-- Definitional equation for `optimalForcedArcPathLB`. -/
lemma optimalForcedArcPathLB_def {N A V I : Type*} {k : ℕ}
    [Fintype I] [Finite A] (C : SchedulingCapDD N A V I k) [IsSchedulingCapLayeredDD C]
    (capB : ℕ) (c : A → ℝ) (πRootTerm : ℝ) :
    optimalForcedArcPathLB C capB c πRootTerm = fun a ↦
      if h : (forcedArcCompatiblePairs C capB a).Nonempty then
        (forcedArcCompatiblePairs C capB a).inf' h (fun xp ↦ pathCost c xp.2)
      else πRootTerm := by rfl

/-- Pointwise evaluation of `optimalForcedArcPathLB`. -/
@[simp, grind =]
theorem optimalForcedArcPathLB_apply {N A V I : Type*} {k : ℕ}
    [Fintype I] [Finite A] (C : SchedulingCapDD N A V I k) [IsSchedulingCapLayeredDD C]
    (capB : ℕ) (c : A → ℝ) (πRootTerm : ℝ) (a : A) :
    optimalForcedArcPathLB C capB c πRootTerm a =
      if h : (forcedArcCompatiblePairs C capB a).Nonempty then
        (forcedArcCompatiblePairs C capB a).inf' h (fun xp ↦ pathCost c xp.2)
      else πRootTerm := by rfl

/-- For every `C`, `capB`, `c`, and default `πRootTerm`, `optimalForcedArcPathLB` is a valid
cardinality-bounded forced-arc lower bound (`IsValidCapBForcedArcLB`). -/
theorem isValidCapBForcedArcLB_optimalForcedArcPathLB {N A V I : Type*} {k : ℕ}
    [Fintype I] [Finite A] (C : SchedulingCapDD N A V I k) [IsSchedulingCapLayeredDD C]
    (capB : ℕ) (c : A → ℝ) (πRootTerm : ℝ) :
    IsValidCapBForcedArcLB C capB c (optimalForcedArcPathLB C capB c πRootTerm) := by
  intro x hx hcap p hp a hap _ _
  have hmem : (x, p) ∈ forcedArcCompatiblePairs C capB a :=
    mem_forcedArcCompatiblePairs_iff.mpr ⟨hx, hcap, hp, hap⟩
  rw [optimalForcedArcPathLB_apply]
  split_ifs with hne
  · exact Finset.inf'_le _ hmem
  · exact absurd ⟨(x, p), hmem⟩ hne

/-- **Master CC-PMSP Benders Cut Dominance and Validity on `bddCapDD`**: for any master-feasible
pair `(x, z)` whose active scenario `z ω = 1` admits a feasible sequence schedule on machine `m`,
any dual-feasible `(π, α, β)`, valid Big-`M` bound when `z ω = 0`, and valid forced-arc lower bound
`l`, the three Lozano–Smith Benders cuts satisfy
`basicDDBendersCutLHS ≤ strategy1DDBendersCutLHS ≤ strategy2DDBendersCutLHS ≤ P.avail`. -/
theorem bddCap_masterBendersCut_dominance_and_validity {n : ℕ} [NeZero n] {M Ω : Type*}
    [Fintype M] [Fintype Ω] (P : MachineSchedulingProblem (Fin n) M Ω) (ω : Ω) (m : M)
    {x : Fin n → M → ℝ} {z : Ω → ℝ} {π : BDDCapNode n → ℝ}
    {α β : BDDCapArc n → Fin n → ℝ} {l : BDDCapArc n → ℝ}
    (hmast : P.IsMasterPairFeasible x z)
    (hsub : z ω = 1 → P.IsMachineSeqFeasible ω x m)
    (hdual : IsSchedulingDualFlow (bddCapDD n)
      (bddCapArcCost (P.execTime ω) (P.setupTime ω)) π α β)
    (hM : z ω = 0 → π (bddCapDD n).root - π (bddCapDD n).terminal - P.avail ≤ P.bigM)
    (hl : IsValidCapBForcedArcLB (bddCapDD n) P.capB
      (bddCapArcCost (P.execTime ω) (P.setupTime ω)) l) :
    basicDDBendersCutLHS (bddCapDD n) P.bigM π α β (fun q ↦ x q m) (z ω) ≤
      strategy1DDBendersCutLHS (bddCapDD n) (bddCapDD n).outLayerAssignArcs P.bigM π α β
        (fun q ↦ x q m) (z ω) ∧
    strategy1DDBendersCutLHS (bddCapDD n) (bddCapDD n).outLayerAssignArcs P.bigM π α β
        (fun q ↦ x q m) (z ω) ≤
      strategy2DDBendersCutLHS (bddCapDD n) (bddCapDD n).outLayerAssignArcs P.bigM π α β l
        (fun q ↦ x q m) (z ω) ∧
    strategy2DDBendersCutLHS (bddCapDD n) (bddCapDD n).outLayerAssignArcs P.bigM π α β l
        (fun q ↦ x q m) (z ω) ≤ P.avail := by
  have hx_bin : IsBinaryVec (fun q ↦ x q m) := isBinaryVec_iff.mpr fun j ↦ hmast.1.1 j m
  have hx_cap : ∑ j : Fin n, x j m ≤ (P.capB : ℝ) := hmast.1.2.2 m
  have hz_bin : IsBinary (z ω) := hmast.2.1 ω
  have hpart := isPathDisjointArcPartition_bddCapDD n
  obtain ⟨hdom1, hdom2⟩ := ddBendersCut_dominance l hx_bin.isUnitIntervalVec hpart hdual (z ω)
  refine ⟨hdom1, hdom2, strategy2DDBendersCutLHS_le hx_bin hz_bin hpart hdual hM
    (hl (fun q ↦ x q m) hx_bin hx_cap) fun hz1 ↦ ?_⟩
  obtain ⟨L, hnodup, hmem, hseq⟩ := hsub hz1
  obtain ⟨hp, hdec⟩ := isCapCompatiblePath_seqToBDDCapPath hx_bin hnodup hmem
  refine ⟨seqToBDDCapPath L hnodup, hp, ?_⟩
  rw [(bddCap_pathCost_eq_seqTime (P.execTime ω) (P.setupTime ω) hp).2.2, hdec]
  exact hseq

/-- SCF-subproblem corollary of `bddCap_masterBendersCut_dominance_and_validity`. -/
theorem bddCap_masterBendersCut_dominance_and_validity_scf {n : ℕ} [NeZero n] {M Ω : Type*}
    [Fintype M] [Fintype Ω] (P : MachineSchedulingProblem (Fin n) M Ω) (ω : Ω) (m : M)
    {x : Fin n → M → ℝ} {z : Ω → ℝ} {π : BDDCapNode n → ℝ}
    {α β : BDDCapArc n → Fin n → ℝ} {l : BDDCapArc n → ℝ}
    (hT : 0 ≤ P.avail) (ht : ∀ j : Fin n, 0 ≤ P.execTime ω j)
    (hd : ∀ (j : Fin n) (k : Option (Fin n)), 0 ≤ P.setupTime ω j k)
    (hpos : ∀ j k : Fin n, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k))
    (hmast : P.IsMasterPairFeasible x z)
    (hsub : z ω = 1 → P.IsMachineSCFScheduleFeasible ω x m)
    (hdual : IsSchedulingDualFlow (bddCapDD n)
      (bddCapArcCost (P.execTime ω) (P.setupTime ω)) π α β)
    (hM : z ω = 0 → π (bddCapDD n).root - π (bddCapDD n).terminal - P.avail ≤ P.bigM)
    (hl : IsValidCapBForcedArcLB (bddCapDD n) P.capB
      (bddCapArcCost (P.execTime ω) (P.setupTime ω)) l) :
    basicDDBendersCutLHS (bddCapDD n) P.bigM π α β (fun q ↦ x q m) (z ω) ≤
      strategy1DDBendersCutLHS (bddCapDD n) (bddCapDD n).outLayerAssignArcs P.bigM π α β
        (fun q ↦ x q m) (z ω) ∧
    strategy1DDBendersCutLHS (bddCapDD n) (bddCapDD n).outLayerAssignArcs P.bigM π α β
        (fun q ↦ x q m) (z ω) ≤
      strategy2DDBendersCutLHS (bddCapDD n) (bddCapDD n).outLayerAssignArcs P.bigM π α β l
        (fun q ↦ x q m) (z ω) ∧
    strategy2DDBendersCutLHS (bddCapDD n) (bddCapDD n).outLayerAssignArcs P.bigM π α β l
        (fun q ↦ x q m) (z ω) ≤ P.avail :=
  bddCap_masterBendersCut_dominance_and_validity P ω m hmast
    (fun hz1 ↦ (isMachineSCFScheduleFeasible_iff_seq (fun j ↦ hmast.1.1 j m) hT ht hd hpos).mp
      (hsub hz1))
    hdual hM hl

/-- **Master CC-PMSP Benders Cut Dominance and Validity on `mddCapDD`**: for any master-feasible
pair `(x, z)` whose active scenario `z ω = 1` admits a feasible sequence schedule on machine `m`,
any dual-feasible `(π, α, β)`, valid Big-`M` bound when `z ω = 0`, and valid forced-arc lower bound
`l`, the three Lozano–Smith Benders cuts satisfy
`basicDDBendersCutLHS ≤ strategy1DDBendersCutLHS ≤ strategy2DDBendersCutLHS ≤ P.avail`. -/
theorem mddCap_masterBendersCut_dominance_and_validity {J M Ω : Type*}
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype M] [Fintype Ω]
    (P : MachineSchedulingProblem J M Ω) (ω : Ω) (m : M)
    {x : J → M → ℝ} {z : Ω → ℝ} {π : MDDCapNode J → ℝ}
    {α β : MDDCapArc J → J → ℝ} {l : MDDCapArc J → ℝ}
    (hmast : P.IsMasterPairFeasible x z)
    (hsub : z ω = 1 → P.IsMachineSeqFeasible ω x m)
    (hdual : IsSchedulingDualFlow (mddCapDD J)
      (mddCapArcCost (P.execTime ω) (P.setupTime ω)) π α β)
    (hM : z ω = 0 → π (mddCapDD J).root - π (mddCapDD J).terminal - P.avail ≤ P.bigM)
    (hl : IsValidCapBForcedArcLB (mddCapDD J) P.capB
      (mddCapArcCost (P.execTime ω) (P.setupTime ω)) l) :
    basicDDBendersCutLHS (mddCapDD J) P.bigM π α β (fun q ↦ x q m) (z ω) ≤
      strategy1DDBendersCutLHS (mddCapDD J) (mddCapDD J).outLayerAssignArcs P.bigM π α β
        (fun q ↦ x q m) (z ω) ∧
    strategy1DDBendersCutLHS (mddCapDD J) (mddCapDD J).outLayerAssignArcs P.bigM π α β
        (fun q ↦ x q m) (z ω) ≤
      strategy2DDBendersCutLHS (mddCapDD J) (mddCapDD J).outLayerAssignArcs P.bigM π α β l
        (fun q ↦ x q m) (z ω) ∧
    strategy2DDBendersCutLHS (mddCapDD J) (mddCapDD J).outLayerAssignArcs P.bigM π α β l
        (fun q ↦ x q m) (z ω) ≤ P.avail := by
  have hx_bin : IsBinaryVec (fun q ↦ x q m) := isBinaryVec_iff.mpr fun j ↦ hmast.1.1 j m
  have hx_cap : ∑ j : J, x j m ≤ (P.capB : ℝ) := hmast.1.2.2 m
  have hz_bin : IsBinary (z ω) := hmast.2.1 ω
  have hpart := isPathDisjointArcPartition_mddCapDD (J := J)
  obtain ⟨hdom1, hdom2⟩ := ddBendersCut_dominance l hx_bin.isUnitIntervalVec hpart hdual (z ω)
  refine ⟨hdom1, hdom2, strategy2DDBendersCutLHS_le hx_bin hz_bin hpart hdual hM
    (hl (fun q ↦ x q m) hx_bin hx_cap) fun hz1 ↦ ?_⟩
  obtain ⟨L, hnodup, hmem, hseq⟩ := hsub hz1
  obtain ⟨hp, _⟩ := isCapCompatiblePath_seqToMDDCapPath hx_bin hnodup hmem
  refine ⟨seqToMDDCapPath L hnodup, hp, ?_⟩
  rw [pathCost_seqToMDDCapPath (P.execTime ω) (P.setupTime ω) hx_bin hnodup hmem]
  exact hseq

/-- SCF-subproblem corollary of `mddCap_masterBendersCut_dominance_and_validity`. -/
theorem mddCap_masterBendersCut_dominance_and_validity_scf {J M Ω : Type*}
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype M] [Fintype Ω]
    (P : MachineSchedulingProblem J M Ω) (ω : Ω) (m : M)
    {x : J → M → ℝ} {z : Ω → ℝ} {π : MDDCapNode J → ℝ}
    {α β : MDDCapArc J → J → ℝ} {l : MDDCapArc J → ℝ}
    (hT : 0 ≤ P.avail) (ht : ∀ j : J, 0 ≤ P.execTime ω j)
    (hd : ∀ (j : J) (k : Option J), 0 ≤ P.setupTime ω j k)
    (hpos : ∀ j k : J, j ≠ k → 0 < P.execTime ω j + P.setupTime ω j (some k))
    (hmast : P.IsMasterPairFeasible x z)
    (hsub : z ω = 1 → P.IsMachineSCFScheduleFeasible ω x m)
    (hdual : IsSchedulingDualFlow (mddCapDD J)
      (mddCapArcCost (P.execTime ω) (P.setupTime ω)) π α β)
    (hM : z ω = 0 → π (mddCapDD J).root - π (mddCapDD J).terminal - P.avail ≤ P.bigM)
    (hl : IsValidCapBForcedArcLB (mddCapDD J) P.capB
      (mddCapArcCost (P.execTime ω) (P.setupTime ω)) l) :
    basicDDBendersCutLHS (mddCapDD J) P.bigM π α β (fun q ↦ x q m) (z ω) ≤
      strategy1DDBendersCutLHS (mddCapDD J) (mddCapDD J).outLayerAssignArcs P.bigM π α β
        (fun q ↦ x q m) (z ω) ∧
    strategy1DDBendersCutLHS (mddCapDD J) (mddCapDD J).outLayerAssignArcs P.bigM π α β
        (fun q ↦ x q m) (z ω) ≤
      strategy2DDBendersCutLHS (mddCapDD J) (mddCapDD J).outLayerAssignArcs P.bigM π α β l
        (fun q ↦ x q m) (z ω) ∧
    strategy2DDBendersCutLHS (mddCapDD J) (mddCapDD J).outLayerAssignArcs P.bigM π α β l
        (fun q ↦ x q m) (z ω) ≤ P.avail :=
  mddCap_masterBendersCut_dominance_and_validity P ω m hmast
    (fun hz1 ↦ (isMachineSCFScheduleFeasible_iff_seq (fun j ↦ hmast.1.1 j m) hT ht hd hpos).mp
      (hsub hz1))
    hdual hM hl

end ForcedArcAndMasterCuts

/-! ### 5. Metric-Space Setup Time Generation and Concrete `mddCapDD` Non-Vacuity Witness -/

section MetricSetupsAndWitness

/-- Setup time `d_{jk}` induced by distances `dist (pts (some j)) (pts k)` between job/dummy points
`pts : Option J → X` in a pseudometric space `X`. -/
def metricSetupTime {J X : Type*} [PseudoMetricSpace X] (pts : Option J → X)
    (j : J) (k : Option J) : ℝ :=
  dist (pts (some j)) (pts k)

/-- Definitional equation for `metricSetupTime`. -/
lemma metricSetupTime_def {J X : Type*} [PseudoMetricSpace X] (pts : Option J → X) :
    metricSetupTime pts = fun j k ↦ dist (pts (some j)) (pts k) := by rfl

/-- Pointwise evaluation of `metricSetupTime`. -/
@[simp, grind =]
theorem metricSetupTime_apply {J X : Type*} [PseudoMetricSpace X] (pts : Option J → X)
    (j : J) (k : Option J) :
    metricSetupTime pts j k = dist (pts (some j)) (pts k) := by rfl

/-- Setup times generated by `metricSetupTime` are nonnegative. -/
theorem metricSetupTime_nonneg {J X : Type*} [PseudoMetricSpace X] (pts : Option J → X)
    (j : J) (k : Option J) :
    0 ≤ metricSetupTime pts j k := dist_nonneg

/-- Self-transition setup time `metricSetupTime pts j (some j)` equals `0`. -/
theorem metricSetupTime_self_eq_zero {J X : Type*} [PseudoMetricSpace X] (pts : Option J → X)
    (j : J) :
    metricSetupTime pts j (some j) = 0 := dist_self _

/-- For nonnegative execution times `exec`, job-to-job setup times generated by `metricSetupTime`
satisfy `Scheduling.IsTriangleSubadditive`. -/
theorem isTriangleSubadditive_metricSetupTime {J X : Type*} [PseudoMetricSpace X]
    (pts : Option J → X) {exec : J → ℝ} (hexec : ∀ j : J, 0 ≤ exec j) :
    Scheduling.IsTriangleSubadditive exec (fun a b ↦ metricSetupTime pts a (some b)) :=
  Scheduling.isTriangleSubadditive_of_triangle_of_nonneg hexec
    fun a b c ↦ dist_triangle (pts (some a)) (pts (some b)) (pts (some c))

/-- For nonnegative execution times `exec`, return-to-dummy setup times generated by
`metricSetupTime` satisfy return-setup dominance
`metricSetupTime pts a none ≤ metricSetupTime pts a (some b) + exec b + metricSetupTime pts b none`.
-/
theorem metricSetupTime_return_dominance {J X : Type*} [PseudoMetricSpace X]
    (pts : Option J → X) {exec : J → ℝ} (hexec : ∀ j : J, 0 ≤ exec j) (a b : J) :
    metricSetupTime pts a none ≤
      metricSetupTime pts a (some b) + exec b + metricSetupTime pts b none := by
  simp only [metricSetupTime_apply]
  linarith [dist_triangle (pts (some a)) (pts (some b)) (pts none), hexec b]

/-- Concrete two-job non-vacuity witness on `mddCapDD (Fin 2)` with metric-generated setup times
satisfying all standing CC-PMSP assumptions: exhibits explicit dual-feasible `(π, α, β)` with
`π .terminal = 0` and forced-arc bounds `optimalForcedArcPathLB` that strictly cut off the
subproblem-infeasible master candidate `(xhat, 1)` (`xhat · 0 = ![1, 1]`) across all three Benders
cut levels while remaining valid and ordered on the feasible schedule `(x_feas, 1)`
(`x_feas · 0 = ![1, 0]`). -/
theorem mddCap_bendersCut_nonvacuity_witness :
    let pts : Option (Fin 2) → ℝ := fun o ↦ match o with | none => 0 | some _ => 1
    let P : MachineSchedulingProblem (Fin 2) (Fin 1) (Fin 1) :=
      { utility := fun _ ↦ 1, execTime := fun _ _ ↦ 3, setupTime := fun _ ↦ metricSetupTime pts,
        avail := 5, capB := 2, risk := 1 / 2, prob := fun _ ↦ 1, bigM := 10 }
    let c : MDDCapArc (Fin 2) → ℝ := mddCapArcCost (P.execTime 0) (P.setupTime 0)
    let π : MDDCapNode (Fin 2) → ℝ := fun u ↦
      match u with | .root => 7 | .mid _ _ _ _ _ _ => 4 | .terminal => 0
    let α : MDDCapArc (Fin 2) → Fin 2 → ℝ := fun _ _ ↦ 0
    let β : MDDCapArc (Fin 2) → Fin 2 → ℝ := fun a _ ↦
      match a with
      | .assignStep _ _ _ _ => 0
      | .stopArc src _ => match src with | .root => -4 | _ => -3
    let l : MDDCapArc (Fin 2) → ℝ :=
      optimalForcedArcPathLB (mddCapDD (Fin 2)) P.capB c (π .root - π .terminal)
    let xhat : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    let x_feas : Fin 2 → Fin 1 → ℝ := fun j _ ↦ ![1, 0] j
    let z : Fin 1 → ℝ := fun _ ↦ 1
    (∀ ω j, 0 < P.execTime ω j) ∧
    (∀ ω j k, 0 ≤ P.setupTime ω j k) ∧
    (∀ ω, Scheduling.IsTriangleSubadditive (P.execTime ω) (fun a b ↦ P.setupTime ω a (some b))) ∧
    (∀ ω a b, P.setupTime ω a none ≤
      P.setupTime ω a (some b) + P.execTime ω b + P.setupTime ω b none) ∧
    0 < P.avail ∧ (0 < P.risk ∧ P.risk < 1) ∧ P.capB = 2 ∧
    π .terminal = 0 ∧
    IsSchedulingDualFlow (mddCapDD (Fin 2)) c π α β ∧
    IsValidCapBForcedArcLB (mddCapDD (Fin 2)) P.capB c l ∧
    P.IsMasterPairFeasible xhat z ∧
    ¬ P.IsMachineSCFScheduleFeasible 0 xhat 0 ∧
    P.avail < basicDDBendersCutLHS (mddCapDD (Fin 2)) P.bigM π α β (fun q ↦ xhat q 0) (z 0) ∧
    P.avail < strategy2DDBendersCutLHS (mddCapDD (Fin 2)) (mddCapDD (Fin 2)).outLayerAssignArcs
      P.bigM π α β l (fun q ↦ xhat q 0) (z 0) ∧
    P.IsMasterPairFeasible x_feas z ∧
    P.IsMachineSCFScheduleFeasible 0 x_feas 0 ∧
    P.IsWeightedCCPFeasible x_feas ∧
    basicDDBendersCutLHS (mddCapDD (Fin 2)) P.bigM π α β (fun q ↦ x_feas q 0) (z 0) ≤
      strategy1DDBendersCutLHS (mddCapDD (Fin 2)) (mddCapDD (Fin 2)).outLayerAssignArcs
        P.bigM π α β (fun q ↦ x_feas q 0) (z 0) ∧
    strategy1DDBendersCutLHS (mddCapDD (Fin 2)) (mddCapDD (Fin 2)).outLayerAssignArcs
        P.bigM π α β (fun q ↦ x_feas q 0) (z 0) ≤
      strategy2DDBendersCutLHS (mddCapDD (Fin 2)) (mddCapDD (Fin 2)).outLayerAssignArcs
        P.bigM π α β l (fun q ↦ x_feas q 0) (z 0) ∧
    strategy2DDBendersCutLHS (mddCapDD (Fin 2)) (mddCapDD (Fin 2)).outLayerAssignArcs
        P.bigM π α β l (fun q ↦ x_feas q 0) (z 0) ≤ P.avail := by
  intro pts P c π α β l xhat x_feas z
  have hsetup_self : ∀ j k : Fin 2, P.setupTime 0 j (some k) = 0 := fun j k ↦ by
    simp [P, metricSetupTime_apply, pts]
  have hsetup_none : ∀ j : Fin 2, P.setupTime 0 j none = 1 := fun j ↦ by
    simp [P, metricSetupTime_apply, pts]
  have hdual : IsSchedulingDualFlow (mddCapDD (Fin 2)) c π α β := by
    rw [← isLiteralDualDDNetworkFlow_mddCapDD_iff, isLiteralDualDDNetworkFlow_iff]
    refine ⟨fun _ _ ↦ le_rfl, fun a _ ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · cases a with
      | assignStep _ _ _ _ => norm_num [β]
      | stopArc src _ => cases src <;> norm_num [β]
    · rw [mem_mddCapDD_assignArcs_iff] at ha
      cases a with
      | stopArc _ _ => simp at ha
      | assignStep src hsrc j hj =>
        cases src with
        | root =>
          have hlt : (MDDCapNode.root : MDDCapNode (Fin 2)).layerVal + 1 <
              Fintype.card (Fin 2) := by decide
          have htarg := MDDCapArc.target_assignStep_of_lt hsrc hj hlt
          have hout : (mddCapDD (Fin 2)).arcOut (.assignStep .root hsrc j hj) = .root := rfl
          have hin : (mddCapDD (Fin 2)).arcIn (.assignStep .root hsrc j hj) =
              (MDDCapArc.assignStep .root hsrc j hj).target := rfl
          have hc_val : c (.assignStep .root hsrc j hj) = 3 := by
            rw [show c (.assignStep .root hsrc j hj) =
              mddCapArcCost (P.execTime 0) (P.setupTime 0) (.assignStep .root hsrc j hj) from rfl,
              mddCapArcCost_assignStep]
            have hlast0 : (MDDCapNode.root : MDDCapNode (Fin 2)).lastJob = none := rfl
            have hlay0 : (MDDCapNode.root : MDDCapNode (Fin 2)).layerVal = 0 := rfl
            rw [hlast0, hlay0]; norm_num [P]
          rw [hout, hin, htarg, hc_val]
          simp only [π, α, Finset.sum_const_zero]; norm_num
        | mid lv hl S last hcard hmem =>
          have hl1 : lv.val = 1 := by have := lv.isLt; simp at this; omega
          have hnlt : ¬ (MDDCapNode.mid lv hl S last hcard hmem).layerVal + 1 <
              Fintype.card (Fin 2) := by
            have hlay : (MDDCapNode.mid lv hl S last hcard hmem).layerVal = lv.val := rfl
            rw [hlay, hl1]; decide
          have htarg := MDDCapArc.target_assignStep_of_not_lt hsrc hj hnlt
          have hout : (mddCapDD (Fin 2)).arcOut
              (.assignStep (.mid lv hl S last hcard hmem) hsrc j hj) =
              .mid lv hl S last hcard hmem := rfl
          have hin : (mddCapDD (Fin 2)).arcIn
              (.assignStep (.mid lv hl S last hcard hmem) hsrc j hj) =
              (MDDCapArc.assignStep (.mid lv hl S last hcard hmem) hsrc j hj).target := rfl
          have hc_val : c (.assignStep (.mid lv hl S last hcard hmem) hsrc j hj) = 4 := by
            rw [show c (.assignStep (.mid lv hl S last hcard hmem) hsrc j hj) =
              mddCapArcCost (P.execTime 0) (P.setupTime 0)
                (.assignStep (.mid lv hl S last hcard hmem) hsrc j hj) from rfl,
              mddCapArcCost_assignStep]
            have hlast_m : (MDDCapNode.mid lv hl S last hcard hmem).lastJob = some last := rfl
            have hlay_m : (MDDCapNode.mid lv hl S last hcard hmem).layerVal = lv.val := rfl
            rw [hlast_m, hlay_m, hl1, Fintype.card_fin]
            dsimp only
            rw [hsetup_self, hsetup_none]; norm_num [P]
          rw [hout, hin, htarg, hc_val]
          simp only [π, α, Finset.sum_const_zero]; norm_num
        | terminal => exfalso; exact absurd hsrc (by decide)
    · rw [mem_mddCapDD_nonAssignArcs_iff] at ha
      cases a with
      | assignStep _ _ _ _ => simp at ha
      | stopArc src hsrc =>
        have hout : (mddCapDD (Fin 2)).arcOut (.stopArc src hsrc) = src := rfl
        have hin : (mddCapDD (Fin 2)).arcIn (.stopArc src hsrc) = .terminal := rfl
        rw [hout, hin, mddCapDD_reqSet, MDDCapArc.reqSet_stopArc]
        cases src with
        | root =>
          have hjob0 : (MDDCapNode.root : MDDCapNode (Fin 2)).jobSet = ∅ := rfl
          have hc_val : c (.stopArc .root hsrc) = 0 := rfl
          rw [hjob0, hc_val]
          simp only [Finset.sdiff_empty, π, β, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin]; norm_num
        | mid lv hl S last hcard hmem =>
          have hl1 : lv.val = 1 := by have := lv.isLt; simp at this; omega
          have hjob_m : (MDDCapNode.mid lv hl S last hcard hmem).jobSet = S := rfl
          have hScard : (Finset.univ \ S).card = 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
              Fintype.card_fin, hcard, hl1]
          have hc_val : c (.stopArc (.mid lv hl S last hcard hmem) hsrc) = 1 := by
            rw [show c (.stopArc (.mid lv hl S last hcard hmem) hsrc) =
              mddCapArcCost (P.execTime 0) (P.setupTime 0)
                (.stopArc (.mid lv hl S last hcard hmem) hsrc) from rfl,
              mddCapArcCost_stopArc]
            have hlast_m : (MDDCapNode.mid lv hl S last hcard hmem).lastJob = some last := rfl
            rw [hlast_m]; dsimp only; rw [hsetup_none]
          rw [hjob_m, hc_val]
          simp only [π, β, Finset.sum_const, hScard]; norm_num
        | terminal => exfalso; exact absurd hsrc (by decide)
  have hl_valid : IsValidCapBForcedArcLB (mddCapDD (Fin 2)) P.capB c l :=
    isValidCapBForcedArcLB_optimalForcedArcPathLB (mddCapDD (Fin 2)) P.capB c _
  have hmast_hat : P.IsMasterPairFeasible xhat z := by
    refine ⟨⟨fun _ _ ↦ isBinary_one, fun _ ↦ ?_, fun m ↦ ?_⟩, fun _ ↦ isBinary_one, ?_⟩
    · simp [xhat]
    · fin_cases m; simp [xhat, P]
    · simp [P, z]
  have hn_scf_hat : ¬ P.IsMachineSCFScheduleFeasible 0 xhat 0 := by
    rw [isMachineSCFScheduleFeasible_iff_seq (P := P) (ω := 0) (x := xhat) (m := 0)
      (fun _ ↦ isBinary_one) (by norm_num [P]) (fun _ ↦ by norm_num [P])
      (fun j k ↦ metricSetupTime_nonneg pts j k)
      (fun j k _ ↦ by linarith [show P.execTime 0 j = 3 from rfl,
        show 0 ≤ P.setupTime 0 j (some k) from metricSetupTime_nonneg pts j (some k)])]
    rintro ⟨L, hnodup, hmem, hseq⟩
    have h0L : (0 : Fin 2) ∈ L := (hmem 0).mpr rfl
    have h1L : (1 : Fin 2) ∈ L := (hmem 1).mpr rfl
    have hlen : L.length = 2 := by
      have hcard := List.toFinset_card_of_nodup hnodup
      have huniv : L.toFinset = Finset.univ := by
        ext j; fin_cases j <;> simp [h0L, h1L]
      rw [← hcard, huniv, Finset.card_univ, Fintype.card_fin]
    rcases L with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
    have htime : seqTime (P.execTime 0) (P.setupTime 0) [a, b] = 7 := by
      rw [seqTime_cons_cons, seqTime_singleton, hsetup_self, hsetup_none]; norm_num [P]
    linarith [show P.avail = 5 from rfl]
  have hcut_hat : basicDDBendersCutLHS (mddCapDD (Fin 2)) P.bigM π α β
      (fun q ↦ xhat q 0) (z 0) = 7 := by
    dsimp [z]
    rw [basicDDBendersCutLHS_one, schedulingDualObj_def, mddCapDD_root, mddCapDD_terminal]
    simp [π, α, xhat]
  have hx_hat_unit : IsUnitIntervalVec (fun q ↦ xhat q 0) :=
    (isBinaryVec_iff.mpr fun _ ↦ isBinary_one).isUnitIntervalVec
  obtain ⟨hdom_hat1, hdom_hat2⟩ := ddBendersCut_dominance l hx_hat_unit
    (isPathDisjointArcPartition_mddCapDD (J := Fin 2)) hdual (z 0)
  have hx_feas_bin : ∀ j : Fin 2, IsBinary (x_feas j 0) := fun j ↦ by
    fin_cases j <;> [exact isBinary_one; exact isBinary_zero]
  have hmast_feas : P.IsMasterPairFeasible x_feas z := by
    refine ⟨⟨fun j m ↦ ?_, fun j ↦ ?_, fun m ↦ ?_⟩, fun _ ↦ isBinary_one, ?_⟩
    · fin_cases m; exact hx_feas_bin j
    · fin_cases j <;> simp [x_feas]
    · fin_cases m; simp [x_feas, Fin.sum_univ_two, P]
    · simp [P, z]
  have hseq_feas : P.IsMachineSeqFeasible 0 x_feas 0 := by
    refine ⟨[0], by simp, fun j ↦ ?_, ?_⟩
    · fin_cases j <;> simp [x_feas]
    · rw [seqTime_singleton, hsetup_none]; norm_num [P]
  have hscf_feas : P.IsMachineSCFScheduleFeasible 0 x_feas 0 :=
    (isMachineSCFScheduleFeasible_iff_seq (P := P) (ω := 0) (x := x_feas) (m := 0)
      hx_feas_bin (by norm_num [P]) (fun _ ↦ by norm_num [P])
      (fun j k ↦ metricSetupTime_nonneg pts j k)
      (fun j k _ ↦ by linarith [show P.execTime 0 j = 3 from rfl,
        show 0 ≤ P.setupTime 0 j (some k) from metricSetupTime_nonneg pts j (some k)])).mpr
      hseq_feas
  have hw_feas : P.IsWeightedCCPFeasible x_feas :=
    (MachineSchedulingProblem.isWeightedCCPFeasible_iff_exists_masterPair
      (fun _ ↦ by norm_num [P])).mpr
      ⟨z, hmast_feas, fun ω _ m ↦ by fin_cases ω; fin_cases m; exact hscf_feas⟩
  obtain ⟨hdom_f1, hdom_f2, hval_f⟩ := mddCap_masterBendersCut_dominance_and_validity P 0 0
    hmast_feas (fun _ ↦ hseq_feas) hdual (fun hz0 ↦ by simp [z] at hz0) hl_valid
  exact ⟨fun _ _ ↦ by norm_num [P], fun _ j k ↦ metricSetupTime_nonneg pts j k,
    fun ω ↦ isTriangleSubadditive_metricSetupTime pts (exec := P.execTime ω)
      (fun _ ↦ by norm_num [P]),
    fun ω a b ↦ metricSetupTime_return_dominance pts (exec := P.execTime ω)
      (fun _ ↦ by norm_num [P]) a b,
    by norm_num [P], ⟨by norm_num [P], by norm_num [P]⟩, rfl, rfl,
    hdual, hl_valid, hmast_hat, hn_scf_hat,
    by linarith [show P.avail = 5 from rfl],
    by linarith [show P.avail = 5 from rfl],
    hmast_feas, hscf_feas, hw_feas, hdom_f1, hdom_f2, hval_f⟩

end MetricSetupsAndWitness

end Papers.arxiv_2504_20889
