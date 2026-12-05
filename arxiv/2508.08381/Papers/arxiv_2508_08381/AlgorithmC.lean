module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Benjamin Moseley, Kirk
   Pruhs, Marc Uetz, "Competitive Online Transportation Simplified", arXiv:2508.08381,
   https://arxiv.org/abs/2508.08381. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2508_08381.AlgorithmB
public import Papers.arxiv_2508_08381.AlgorithmBLift
public import Papers.arxiv_2508_08381.Defs
public import Papers.arxiv_2508_08381.TreeMetric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Algorithm C for the Online Transportation Problem (Section 3, Theorem 6)

Formalizes Algorithm `C` and **Theorem 6** (`thm:otp_main`, `main.tex:535-561`) of Arndt,
Moseley, Pruhs, and Uetz, *Competitive Online Transportation Simplified* (`arXiv:2508.08381`),
together with a non-degenerate intended-domain joint non-vacuity witness on `ℝ`. The Section 3
non-MPFS separation example (Figure 1) is proved in `NotMPFS.lean`.

## Main definitions

* `Papers.arxiv_2508_08381.algorithmCOfInjective`: Algorithm `C` on distinct-garage
  configurations, parameterized by any valid Eulerian tour family on `roundedTree`.
* `Papers.arxiv_2508_08381.algorithmC`: general deterministic online transportation algorithm
  `C` on arbitrary metric spaces `X` and arbitrary garage configurations `cfg : GarageConfig X m`
  (`0 < m`).

## Main results

* `Papers.arxiv_2508_08381.algorithmC_unique_occupancy_increase`, `algorithmC_occupancy_eq`,
  `algorithmC_cost_le`, `algorithmC_isCompetitive`: **Theorem 6** (`thm:otp_main`,
  `main.tex:535-561`), establishing well-definedness, the residual-capacity invariant, cost
  dominance `C(I) ≤ B(I)`, and `(8m - 7)`-competitiveness for the Online Transportation Problem.
* `Papers.arxiv_2508_08381.witness_general_metric`: non-degenerate intended-domain joint
  non-vacuity witness on `ℝ` with `m = 3` garages, non-unit capacities `![2, 1, 2]`, and strictly
  positive `optCost`.
-/

public section

namespace Papers.arxiv_2508_08381

universe u

/-! ### Generic Reduction from Itinerant Car Algorithms to Online Transportation -/

private lemma OnlineTransportationAlg.occupancy_concat {X : Type u} {m : ℕ}
    {cfg : GarageConfig X m} (alg : OnlineTransportationAlg cfg)
    (prev : List X) (cur : X) (g : Fin m) :
    alg.occupancy (prev ++ [cur]) g =
      alg.occupancy prev g + if alg.choose prev cur = g then 1 else 0 := by
  classical
  rw [OnlineTransportationAlg.occupancy_eq, OnlineTransportationAlg.occupancy_eq,
    assignedCount_eq_card_filter, assignedCount_eq_card_filter]
  let e : Fin (prev ++ [cur]).length ≃ Fin (prev.length + 1) := finCongr (by simp)
  have hcard1 :
      (Finset.univ.filter (fun t : Fin (prev ++ [cur]).length ↦
        alg.run (prev ++ [cur]) t = g)).card =
      (Finset.univ.filter (fun u : Fin (prev.length + 1) ↦
        alg.run (prev ++ [cur]) (e.symm u) = g)).card := by
    refine Finset.card_bij (fun t _ ↦ e t) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      simpa using ht
    · intro t₁ _ t₂ _ h; exact e.injective h
    · intro u hu
      refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu
  rw [hcard1]
  have hpart :
      Finset.univ.filter (fun u : Fin (prev.length + 1) ↦
        alg.run (prev ++ [cur]) (e.symm u) = g) =
      (Finset.univ.filter (fun s : Fin prev.length ↦
        alg.run prev s = g)).map ⟨Fin.castSucc, Fin.castSucc_injective _⟩ ∪
      (if alg.choose prev cur = g then {Fin.last prev.length} else ∅) := by
    ext u
    refine Fin.lastCases ?_ ?_ u
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk, Fin.castSucc_ne_last, and_false, exists_false, false_or]
      have hrun :
          alg.run (prev ++ [cur]) (e.symm (Fin.last prev.length)) = alg.choose prev cur := by
        rw [OnlineTransportationAlg.run_apply]
        have hval : (e.symm (Fin.last prev.length)).val = prev.length := rfl
        have htake : (prev ++ [cur]).take (e.symm (Fin.last prev.length)).val = prev := by
          rw [hval]; simp
        have hget : (prev ++ [cur]).get (e.symm (Fin.last prev.length)) = cur := by
          simp [e, List.get_eq_getElem]
        rw [htake, hget]
      rw [hrun]
      split_ifs with hg
      · simp [hg]
      · simp [hg]
    · intro s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      have hrun : alg.run (prev ++ [cur]) (e.symm (Fin.castSucc s)) = alg.run prev s := by
        rw [OnlineTransportationAlg.run_apply, OnlineTransportationAlg.run_apply]
        have hval : (e.symm (Fin.castSucc s)).val = s.val := rfl
        have htake : (prev ++ [cur]).take (e.symm (Fin.castSucc s)).val = prev.take s.val := by
          rw [hval]
          exact List.take_append_of_le_length (Nat.le_of_lt s.isLt)
        have hget : (prev ++ [cur]).get (e.symm (Fin.castSucc s)) = prev.get s := by
          simp [e, List.get_eq_getElem]
        rw [htake, hget]
      rw [hrun]
      constructor
      · intro h; left; exact ⟨s, h, rfl⟩
      · rintro (⟨s', hs', heq⟩ | hlast)
        · have : s' = s := Fin.castSucc_injective _ heq
          rwa [← this]
        · split_ifs at hlast with hg
          · simp only [Finset.mem_singleton] at hlast
            exact absurd hlast (Fin.castSucc_ne_last s)
          · simp at hlast
  rw [hpart, Finset.card_union_of_disjoint, Finset.card_map]
  · split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hu₁
    obtain ⟨s, _, rfl⟩ := hu₁
    split_ifs at hu₂ with hg
    · simp only [Finset.mem_singleton] at hu₂
      exact Fin.castSucc_ne_last s hu₂
    · simp at hu₂

private lemma OnlineTransportationAlg.cost_concat {X : Type u} [MetricSpace X] {m : ℕ}
    {cfg : GarageConfig X m} (alg : OnlineTransportationAlg cfg)
    (prev : List X) (cur : X) :
    alg.cost (prev ++ [cur]) = alg.cost prev + dist cur (cfg.garage (alg.choose prev cur)) := by
  rw [OnlineTransportationAlg.cost_eq, OnlineTransportationAlg.cost_eq,
    assignmentCost_eq_sum, assignmentCost_eq_sum]
  let e : Fin (prev ++ [cur]).length ≃ Fin (prev.length + 1) := finCongr (by simp)
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro s _
    have hval : (e.symm (Fin.castSucc s)).val = s.val := rfl
    have htake : (prev ++ [cur]).take (e.symm (Fin.castSucc s)).val = prev.take s.val := by
      rw [hval]
      exact List.take_append_of_le_length (Nat.le_of_lt s.isLt)
    have hget : (prev ++ [cur]).get (e.symm (Fin.castSucc s)) = prev.get s := by
      simp [e, List.get_eq_getElem]
    rw [OnlineTransportationAlg.run_apply, OnlineTransportationAlg.run_apply, htake, hget]
  · have hval : (e.symm (Fin.last prev.length)).val = prev.length := rfl
    have htake : (prev ++ [cur]).take (e.symm (Fin.last prev.length)).val = prev := by
      rw [hval]; simp
    have hget : (prev ++ [cur]).get (e.symm (Fin.last prev.length)) = cur := by
      simp [e, List.get_eq_getElem]
    rw [OnlineTransportationAlg.run_apply, htake, hget]

private lemma otp_of_icp_occupancy_eq {X : Type u} {m : ℕ}
    {cfg : GarageConfig X m} (algB : ItinerantCarAlg cfg)
    (stepGar : List X → X → Fin m)
    (hdelta : ∀ (prev : List X) (cur : X), prev.length + 1 ≤ cfg.totalCap →
      assignedCount (algB.finalAssign prev) (stepGar prev cur) < cfg.cap (stepGar prev cur) ∧
      assignedCount (algB.finalAssign (prev ++ [cur])) (stepGar prev cur) =
        assignedCount (algB.finalAssign prev) (stepGar prev cur) + 1 ∧
      ∀ h : Fin m, h ≠ stepGar prev cur →
        assignedCount (algB.finalAssign (prev ++ [cur])) h =
          assignedCount (algB.finalAssign prev) h)
    (arr : List X) (hlen : arr.length ≤ cfg.totalCap) (g : Fin m) :
    (OnlineTransportationAlg.mk (cfg := cfg) stepGar).occupancy arr g =
      assignedCount (algB.finalAssign arr) g := by
  induction arr using List.reverseRecOn with
  | nil =>
    simp [OnlineTransportationAlg.occupancy_eq, assignedCount_eq_card_filter]
  | append_singleton prev cur ih =>
    have hlen_prev : prev.length ≤ cfg.totalCap := by
      simp only [List.length_append, List.length_singleton] at hlen; omega
    have hlen_step : prev.length + 1 ≤ cfg.totalCap := by simpa using hlen
    have hd := hdelta prev cur hlen_step
    rw [OnlineTransportationAlg.occupancy_concat, ih hlen_prev]
    by_cases hg : stepGar prev cur = g
    · subst hg
      simp only [ite_true]
      exact hd.2.1.symm
    · simp only [hg, ite_false, add_zero]
      exact (hd.2.2 g (Ne.symm hg)).symm

private lemma otp_of_icp_cost_le {X : Type u} [MetricSpace X] {m : ℕ}
    {cfg : GarageConfig X m} (algB : ItinerantCarAlg cfg)
    (stepGar : List X → X → Fin m)
    (htri : ∀ (prev : List X) (cur : X), prev.length + 1 ≤ cfg.totalCap →
      dist cur (cfg.garage (stepGar prev cur)) ≤ algB.stepCost prev cur)
    (arr : List X) (hlen : arr.length ≤ cfg.totalCap) :
    (OnlineTransportationAlg.mk (cfg := cfg) stepGar).cost arr ≤ algB.cost arr := by
  induction arr using List.reverseRecOn with
  | nil =>
    rw [OnlineTransportationAlg.cost_eq, ItinerantCarAlg.cost_nil, assignmentCost_eq_sum]
    simp
  | append_singleton prev cur ih =>
    have hlen_prev : prev.length ≤ cfg.totalCap := by
      simp only [List.length_append, List.length_singleton] at hlen; omega
    have hlen_step : prev.length + 1 ≤ cfg.totalCap := by simpa using hlen
    rw [OnlineTransportationAlg.cost_concat, ItinerantCarAlg.cost_concat]
    exact add_le_add (ih hlen_prev) (htri prev cur hlen_step)

private lemma otp_of_icp_isCompetitive {X : Type u} [MetricSpace X] {m : ℕ}
    {cfg : GarageConfig X m} (algB : ItinerantCarAlg cfg)
    (stepGar : List X → X → Fin m) {α : ℝ}
    (hcompB : algB.IsCompetitive α)
    (hdelta : ∀ (prev : List X) (cur : X), prev.length + 1 ≤ cfg.totalCap →
      assignedCount (algB.finalAssign prev) (stepGar prev cur) < cfg.cap (stepGar prev cur) ∧
      assignedCount (algB.finalAssign (prev ++ [cur])) (stepGar prev cur) =
        assignedCount (algB.finalAssign prev) (stepGar prev cur) + 1 ∧
      ∀ h : Fin m, h ≠ stepGar prev cur →
        assignedCount (algB.finalAssign (prev ++ [cur])) h =
          assignedCount (algB.finalAssign prev) h)
    (htri : ∀ (prev : List X) (cur : X), prev.length + 1 ≤ cfg.totalCap →
      dist cur (cfg.garage (stepGar prev cur)) ≤ algB.stepCost prev cur) :
    (OnlineTransportationAlg.mk (cfg := cfg) stepGar).IsCompetitive α := by
  rw [OnlineTransportationAlg.isCompetitive_iff]
  rw [ItinerantCarAlg.isCompetitive_iff] at hcompB
  refine ⟨(OnlineTransportationAlg.isFeasible_iff _).mpr fun arr hlen ↦ ?_,
    fun arr hlen ↦ (otp_of_icp_cost_le algB stepGar htri arr hlen).trans (hcompB.2 arr hlen)⟩
  rw [isFeasibleAssignment_iff]
  intro g
  have hocc := otp_of_icp_occupancy_eq algB stepGar hdelta arr hlen g
  rw [OnlineTransportationAlg.occupancy_eq] at hocc
  rw [hocc]
  cases arr using List.reverseRecOn with
  | nil => simp [assignedCount_eq_card_filter]
  | append_singleton prev cur =>
    have hlen_step : prev.length + 1 ≤ cfg.totalCap := by simpa using hlen
    have hfeasB := ((ItinerantCarAlg.isValid_iff algB).mp hcompB.1 prev cur hlen_step).2
    have hcnt : assignedCount (algB.finalAssign (prev ++ [cur])) g =
        assignedCount (algB.pos prev cur) g := by
      have hc := assignedCount_comp_cast (by simp : (prev ++ [cur]).length = prev.length + 1)
        (algB.pos prev cur) g
      rw [← hc]
      congr 1
      funext t
      exact ItinerantCarAlg.finalAssign_concat algB prev cur t
    rw [hcnt]
    exact (isCapFeasible_iff cfg.cap _).mp hfeasB g

/-! ### Algorithm C and Theorem 6 (`thm:otp_main`) -/

/-- **Algorithm `C`** (`main.tex`, Section 3) on a distinct-garage configuration `cfg`,
parameterized by an Eulerian tour family `tours` on `roundedTree cfg hm hinj`: simulates
`algorithmBOfInjective` and assigns each arriving car to the unique garage whose occupancy
increases by `1`. -/
noncomputable def algorithmCOfInjective {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    (tours : TourFamily (roundedTree cfg hm hinj)) : OnlineTransportationAlg cfg where
  choose := algorithmBOfInjectiveStepGar cfg hm hinj tours

lemma algorithmCOfInjective_choose {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    (tours : TourFamily (roundedTree cfg hm hinj)) (prev : List X) (cur : X) :
    (algorithmCOfInjective cfg hm hinj tours).choose prev cur =
      algorithmBOfInjectiveStepGar cfg hm hinj tours prev cur := by
  rfl

/-- Residual-capacity invariant for `algorithmCOfInjective` (`main.tex`, Section 3). -/
theorem algorithmCOfInjective_occupancy_eq {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    (tours : TourFamily (roundedTree cfg hm hinj))
    (arr : List X) (hlen : arr.length ≤ cfg.totalCap) (g : Fin m) :
    (algorithmCOfInjective cfg hm hinj tours).occupancy arr g =
      assignedCount ((algorithmBOfInjective cfg hm hinj tours).finalAssign arr) g :=
  otp_of_icp_occupancy_eq (algorithmBOfInjective cfg hm hinj tours)
    (algorithmBOfInjectiveStepGar cfg hm hinj tours)
    (algorithmBOfInjective_step_occupancy_delta cfg hm hinj tours) arr hlen g

/-- Cost dominance `C(I) ≤ B(I)` for `algorithmCOfInjective` (`main.tex`, Section 3). -/
theorem algorithmCOfInjective_cost_le {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    (tours : TourFamily (roundedTree cfg hm hinj))
    (arr : List X) (hlen : arr.length ≤ cfg.totalCap) :
    (algorithmCOfInjective cfg hm hinj tours).cost arr ≤
      (algorithmBOfInjective cfg hm hinj tours).cost arr :=
  otp_of_icp_cost_le (algorithmBOfInjective cfg hm hinj tours)
    (algorithmBOfInjectiveStepGar cfg hm hinj tours)
    (fun prev cur h ↦ (algorithmBOfInjective_step_props cfg hm hinj tours prev cur h).2.2.2)
    arr hlen

/-- **Theorem 6** (`thm:otp_main`, distinct-garage form, `main.tex:535-561`):
`algorithmCOfInjective` is `(8m - 7)`-competitive for the Online Transportation Problem for every
distinct-garage configuration and every Eulerian tour family `tours`. -/
theorem algorithmCOfInjective_isCompetitive {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (hinj : Function.Injective cfg.garage)
    (tours : TourFamily (roundedTree cfg hm hinj)) :
    (algorithmCOfInjective cfg hm hinj tours).IsCompetitive (8 * (m : ℝ) - 7) :=
  otp_of_icp_isCompetitive (algorithmBOfInjective cfg hm hinj tours)
    (algorithmBOfInjectiveStepGar cfg hm hinj tours)
    (algorithmBOfInjective_isCompetitive cfg hm hinj tours)
    (algorithmBOfInjective_step_occupancy_delta cfg hm hinj tours)
    (fun prev cur h ↦ (algorithmBOfInjective_step_props cfg hm hinj tours prev cur h).2.2.2)

/-- **Algorithm `C`** (`main.tex`, Section 3) for arbitrary metric spaces `X` and arbitrary garage
configurations `cfg : GarageConfig X m` (`0 < m`): assigns each arriving car to the unique
previously unfull garage whose occupancy increases by `1` in Algorithm `B`. -/
noncomputable def algorithmC {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) : OnlineTransportationAlg cfg where
  choose := algorithmBStepGar cfg hm

/-- Well-definedness of **Algorithm `C`** (`thm:otp_main`, `main.tex:535-550`): on every valid
arrival `cur` after prefix `prev`, there exists a unique garage `g` whose occupancy in
Algorithm `B` increases by `1`, and `(algorithmC cfg hm).choose prev cur` selects that unique
previously unfull garage. -/
theorem algorithmC_unique_occupancy_increase {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (prev : List X) (cur : X)
    (hlen : prev.length + 1 ≤ cfg.totalCap) :
    (∃! g : Fin m,
      assignedCount ((algorithmB cfg hm).finalAssign (prev ++ [cur])) g =
        assignedCount ((algorithmB cfg hm).finalAssign prev) g + 1) ∧
    assignedCount ((algorithmB cfg hm).finalAssign prev) ((algorithmC cfg hm).choose prev cur) <
      cfg.cap ((algorithmC cfg hm).choose prev cur) ∧
    assignedCount ((algorithmB cfg hm).finalAssign (prev ++ [cur]))
      ((algorithmC cfg hm).choose prev cur) =
      assignedCount ((algorithmB cfg hm).finalAssign prev)
        ((algorithmC cfg hm).choose prev cur) + 1 := by
  have hd := algorithmB_step_occupancy_delta cfg hm prev cur hlen
  dsimp only at hd
  refine ⟨⟨algorithmBStepGar cfg hm prev cur, hd.2.1, fun g hg ↦ ?_⟩, hd.1, hd.2.1⟩
  by_contra hne
  have hsame := hd.2.2 g hne
  omega

/-- Residual-capacity invariant of **Algorithm `C`** (`thm:otp_main`, `main.tex:541-552`):
after every valid arrival prefix, Algorithm `C` and Algorithm `B` have the exact same occupancy at
every garage `g`. -/
theorem algorithmC_occupancy_eq {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m)
    (arr : List X) (hlen : arr.length ≤ cfg.totalCap) (g : Fin m) :
    (algorithmC cfg hm).occupancy arr g =
      assignedCount ((algorithmB cfg hm).finalAssign arr) g :=
  otp_of_icp_occupancy_eq (algorithmB cfg hm) (algorithmBStepGar cfg hm)
    (algorithmB_step_occupancy_delta cfg hm) arr hlen g

/-- Cost dominance `C(I) ≤ B(I)` of **Algorithm `C`** (`thm:otp_main`, `main.tex:553-560`). -/
theorem algorithmC_cost_le {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m)
    (arr : List X) (hlen : arr.length ≤ cfg.totalCap) :
    (algorithmC cfg hm).cost arr ≤ (algorithmB cfg hm).cost arr :=
  otp_of_icp_cost_le (algorithmB cfg hm) (algorithmBStepGar cfg hm)
    (algorithmB_step_triangle cfg hm) arr hlen

/-- **Theorem 6** (`thm:otp_main`, `main.tex:535-538`): Algorithm `C` is a well-defined,
deterministic, `(8m - 7)`-competitive algorithm for the Online Transportation Problem on every
metric space `X` and every garage configuration with `m > 0` garages. -/
theorem algorithmC_isCompetitive {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) :
    (algorithmC cfg hm).IsCompetitive (8 * (m : ℝ) - 7) :=
  otp_of_icp_isCompetitive (algorithmB cfg hm) (algorithmBStepGar cfg hm)
    (algorithmB_isCompetitive cfg hm)
    (algorithmB_step_occupancy_delta cfg hm)
    (algorithmB_step_triangle cfg hm)

/-! ### Non-Degenerate Intended-Domain Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness on the real line `ℝ` with `m = 3` distinct garages `![0, 1, 4]`,
non-unit capacities `![2, 1, 2]` (total capacity `5`), and full arrival sequence
`[0.2, 0.1, 3.8, 0.5, 4.1]`: simultaneously inhabits all hypotheses of `algorithmB_isCompetitive`
and `algorithmC_isCompetitive` with strictly positive offline optimal cost `0 < optCost`. -/
theorem witness_general_metric :
    ∃ (cfg : GarageConfig ℝ 3) (hm : 0 < 3) (arr : List ℝ),
      Function.Injective cfg.garage ∧
      arr.length = cfg.totalCap ∧
      0 < optCost cfg arr ∧
      (algorithmB cfg hm).IsCompetitive (8 * (3 : ℝ) - 7) ∧
      (algorithmC cfg hm).IsCompetitive (8 * (3 : ℝ) - 7) := by
  let cfg : GarageConfig ℝ 3 := {
    garage := ![0, 1, 4]
    cap := ![2, 1, 2]
    cap_pos := fun i ↦ by fin_cases i <;> decide
  }
  let arr : List ℝ := [1 / 5, 1 / 10, 19 / 5, 1 / 2, 41 / 10]
  have hinj : Function.Injective cfg.garage := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [cfg] at h ⊢
  have hlen : arr.length = cfg.totalCap := by
    simp [arr, cfg, GarageConfig.totalCap_eq_sum, Fin.sum_univ_three]
  have hopt_pos : 0 < optCost cfg arr := by
    obtain ⟨optAsg, _, hopt_eq⟩ := exists_optAssignment cfg arr (le_of_eq hlen)
    rw [← hopt_eq, assignmentCost_eq_sum]
    have h0_le : dist (arr.get ⟨0, by simp [arr]⟩) (cfg.garage (optAsg ⟨0, by simp [arr]⟩)) ≤
        ∑ t : Fin arr.length, dist (arr.get t) (cfg.garage (optAsg t)) :=
      Finset.single_le_sum
        (f := fun t : Fin arr.length ↦ dist (arr.get t) (cfg.garage (optAsg t)))
        (fun _ _ ↦ dist_nonneg) (Finset.mem_univ (⟨0, by simp [arr]⟩ : Fin arr.length))
    have h0_pos : (0 : ℝ) <
        dist (arr.get ⟨0, by simp [arr]⟩) (cfg.garage (optAsg ⟨0, by simp [arr]⟩)) := by
      have hgar : arr.get ⟨0, by simp [arr]⟩ = (1 / 5 : ℝ) := rfl
      rw [hgar, Real.dist_eq]
      generalize optAsg ⟨0, by simp [arr]⟩ = g
      fin_cases g <;> simp [cfg] <;> norm_num
    linarith
  exact ⟨cfg, by omega, arr, hinj, hlen, hopt_pos,
    algorithmB_isCompetitive cfg (by omega), algorithmC_isCompetitive cfg (by omega)⟩

end Papers.arxiv_2508_08381
