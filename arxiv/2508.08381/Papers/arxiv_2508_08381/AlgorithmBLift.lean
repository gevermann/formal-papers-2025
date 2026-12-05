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
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2508_08381.AlgorithmB
public import Papers.arxiv_2508_08381.Defs
public import Papers.arxiv_2508_08381.TreeMetric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# General Metric Algorithm B via Co-Located Garage Deduplication (Theorem 5)

Lifts `algorithmBOfInjective` from distinct-garage configurations to completely arbitrary metric
garage configurations `cfg : GarageConfig X m` (`0 < m`, allowing co-located garages and arbitrary
distance scales), proving **Theorem 5** (`thm:icp_B`, `main.tex:500-513`) of Arndt, Moseley,
Pruhs, and Uetz, *Competitive Online Transportation Simplified* (`arXiv:2508.08381`) in full
generality.

## Main definitions

* `Papers.arxiv_2508_08381.dedupConfig`: deduplicated garage configuration collapsing co-located
  garages into distinct locations with summed capacities.
* `Papers.arxiv_2508_08381.algorithmB`, `algorithmBStepGar`: general Algorithm `B` on arbitrary
  metric garage configurations and its unique newly-filled original garage at each arrival.

## Main results

* `Papers.arxiv_2508_08381.algorithmB_step_occupancy_delta`: unique `+1` occupancy-delta
  property on original garage indices.
* `Papers.arxiv_2508_08381.algorithmB_step_triangle`: direct-distance triangle inequality
  `dist cur (cfg.garage g) ≤ (algorithmB cfg hm).stepCost prev cur`.
* `Papers.arxiv_2508_08381.algorithmB_isCompetitive`: **Theorem 5** (`thm:icp_B`,
  `main.tex:500-513`), proving that Algorithm `B` is `(8m - 7)`-competitive for the Itinerant Car
  Problem on every metric space `X` and every garage configuration with `m > 0` garages.
-/

public section

namespace Papers.arxiv_2508_08381

universe u

/-! ### Co-Located Garage Deduplication -/

/-- Number of distinct garage locations in `cfg`. -/
noncomputable def dedupCount {X : Type u} {m : ℕ}
    (cfg : GarageConfig X m) : ℕ := by
  classical
  exact (Finset.univ.image cfg.garage).card

lemma dedupCount_pos {X : Type u} {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) :
    0 < dedupCount cfg := by
  classical
  unfold dedupCount
  exact Finset.card_pos.mpr ⟨cfg.garage ⟨0, hm⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

lemma dedupCount_le {X : Type u} {m : ℕ}
    (cfg : GarageConfig X m) :
    dedupCount cfg ≤ m := by
  classical
  unfold dedupCount
  exact Finset.card_image_le.trans (by simp)

/-- Canonical enumeration of distinct garage locations in `cfg`. -/
noncomputable def dedupEquiv {X : Type u} {m : ℕ}
    (cfg : GarageConfig X m) :
    Fin (dedupCount cfg) ≃ { x : X // x ∈ @Finset.image (Fin m) X (Classical.decEq X)
      cfg.garage Finset.univ } := by
  classical
  exact (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

/-- Projection sending each original garage index to its deduplicated location index. -/
noncomputable def toDedup {X : Type u} {m : ℕ}
    (cfg : GarageConfig X m) (i : Fin m) : Fin (dedupCount cfg) := by
  classical
  exact (dedupEquiv cfg).symm ⟨cfg.garage i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

/-- Deduplicated garage configuration with distinct locations and summed capacities per location. -/
noncomputable def dedupConfig {X : Type u} {m : ℕ}
    (cfg : GarageConfig X m) : GarageConfig X (dedupCount cfg) where
  garage k := (dedupEquiv cfg k).val
  cap k := by
    classical
    exact ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ toDedup cfg i = k), cfg.cap i
  cap_pos k := by
    classical
    have hmem := (dedupEquiv cfg k).property
    rw [Finset.mem_image] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    have htd : toDedup cfg i = k := by
      unfold toDedup
      apply (dedupEquiv cfg).symm_apply_eq.mpr
      exact Subtype.ext hi
    calc
      0 < cfg.cap i := cfg.cap_pos i
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ toDedup cfg j = k), cfg.cap j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, htd⟩)

lemma dedupConfig_garage_injective {X : Type u} {m : ℕ}
    (cfg : GarageConfig X m) :
    Function.Injective (dedupConfig cfg).garage :=
  Subtype.val_injective.comp (dedupEquiv cfg).injective

lemma dedupConfig_garage_toDedup {X : Type u} {m : ℕ}
    (cfg : GarageConfig X m) (i : Fin m) :
    (dedupConfig cfg).garage (toDedup cfg i) = cfg.garage i := by
  classical
  change (dedupEquiv cfg ((dedupEquiv cfg).symm _)).val = cfg.garage i
  rw [Equiv.apply_symm_apply]

lemma dedupConfig_cap_eq {X : Type u} {m : ℕ}
    (cfg : GarageConfig X m) (k : Fin (dedupCount cfg)) :
    (dedupConfig cfg).cap k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ toDedup cfg i = k), cfg.cap i := by
  classical
  rfl

lemma dedupConfig_totalCap {X : Type u} {m : ℕ}
    (cfg : GarageConfig X m) :
    (dedupConfig cfg).totalCap = cfg.totalCap := by
  classical
  simp only [GarageConfig.totalCap_eq_sum, dedupConfig_cap_eq]
  rw [← Finset.sum_fiberwise_of_maps_to (g := toDedup cfg)
    (fun _ _ ↦ Finset.mem_univ _)]

lemma optCost_dedupConfig_le {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (arr : List X) (hlen : arr.length ≤ cfg.totalCap) :
    optCost (dedupConfig cfg) arr ≤ optCost cfg arr := by
  classical
  obtain ⟨optAsg, hfeas, hopt⟩ := exists_optAssignment cfg arr hlen
  let assign' : Fin arr.length → Fin (dedupCount cfg) := toDedup cfg ∘ optAsg
  have hfeas' : IsFeasibleAssignment (dedupConfig cfg) arr assign' := by
    rw [isFeasibleAssignment_iff]
    intro k
    rw [assignedCount_eq_card_filter, dedupConfig_cap_eq]
    have hbi :
        Finset.univ.filter (fun t : Fin arr.length ↦ assign' t = k) =
        (Finset.univ.filter (fun i : Fin m ↦ toDedup cfg i = k)).biUnion
          (fun i ↦ Finset.univ.filter (fun t : Fin arr.length ↦ optAsg t = i)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, assign',
        Function.comp_apply]
      constructor
      · intro ht; exact ⟨optAsg t, ht, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact hi
    rw [hbi, Finset.card_biUnion]
    · apply Finset.sum_le_sum
      intro i _
      rw [← assignedCount_eq_card_filter]
      exact (isFeasibleAssignment_iff cfg arr optAsg).mp hfeas i
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      exact hne (ht₁.symm.trans ht₂)
  have hcost : assignmentCost (dedupConfig cfg) arr assign' = assignmentCost cfg arr optAsg := by
    rw [assignmentCost_eq_sum, assignmentCost_eq_sum]
    apply Finset.sum_congr rfl
    intro t _
    simp only [assign', Function.comp_apply, dedupConfig_garage_toDedup]
  calc
    optCost (dedupConfig cfg) arr ≤ assignmentCost (dedupConfig cfg) arr assign' :=
      optCost_le (dedupConfig cfg) arr hfeas'
    _ = assignmentCost cfg arr optAsg := hcost
    _ = optCost cfg arr := hopt

/-- Canonical representative original garage in fiber `k`. -/
noncomputable def dedupRep {X : Type u} {m : ℕ}
    (cfg : GarageConfig X m) (k : Fin (dedupCount cfg)) : Fin m := by
  classical
  have hne : (Finset.univ.filter (fun i : Fin m ↦ toDedup cfg i = k)).Nonempty := by
    have hmem := (dedupEquiv cfg k).property
    rw [Finset.mem_image] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
    unfold toDedup
    exact (dedupEquiv cfg).symm_apply_eq.mpr (Subtype.ext hi)
  exact (Finset.univ.filter (fun i : Fin m ↦ toDedup cfg i = k)).min' hne

lemma toDedup_dedupRep {X : Type u} {m : ℕ}
    (cfg : GarageConfig X m) (k : Fin (dedupCount cfg)) :
    toDedup cfg (dedupRep cfg k) = k := by
  classical
  unfold dedupRep
  exact (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter (fun i : Fin m ↦ toDedup cfg i = k)) _)).2

lemma garage_dedupRep {X : Type u} {m : ℕ}
    (cfg : GarageConfig X m) (k : Fin (dedupCount cfg)) :
    cfg.garage (dedupRep cfg k) = (dedupConfig cfg).garage k := by
  rw [← dedupConfig_garage_toDedup cfg (dedupRep cfg k), toDedup_dedupRep]

/-- Fixed Eulerian tour family on the rounded MST of `dedupConfig cfg`. -/
noncomputable def dedupTourFamily {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) :
    TourFamily (roundedTree (dedupConfig cfg) (dedupCount_pos cfg hm)
      (dedupConfig_garage_injective cfg)) :=
  Classical.choice (exists_tourFamily _)

/-! ### Sequential Fiber-Lifting Assignment -/

/-- Sequential prefix fiber-lifting helper: maps each arrival `0, ..., n - 1` of `arr` to the
smallest currently unfull original garage in the deduplicated garage fiber chosen by
`algorithmBOfInjectiveStepGar`. -/
noncomputable def dedupLiftPrefix {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (arr : List X) :
    (n : ℕ) → n ≤ arr.length → Fin n → Fin m
  | 0, _, t => Fin.elim0 t
  | n + 1, hn, t => by
    classical
    let prev := arr.take n
    let cur := arr[n]'(Nat.lt_of_succ_le hn)
    let prevRun := dedupLiftPrefix cfg hm arr n (Nat.le_of_succ_le hn)
    let k := algorithmBOfInjectiveStepGar (dedupConfig cfg) (dedupCount_pos cfg hm)
      (dedupConfig_garage_injective cfg) (dedupTourFamily cfg hm) prev cur
    let unfull := Finset.univ.filter (fun i : Fin m ↦
      toDedup cfg i = k ∧ assignedCount prevRun i < cfg.cap i)
    let chosen : Fin m := if h : unfull.Nonempty then unfull.min' h else dedupRep cfg k
    exact if ht : t.val < n then prevRun ⟨t.val, ht⟩ else chosen

/-- Full sequential fiber-lifting assignment for arrival sequence `arr`. -/
noncomputable def dedupLiftRun {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (arr : List X) : Fin arr.length → Fin m :=
  dedupLiftPrefix cfg hm arr arr.length le_rfl

/-- Step-by-step original-garage choice lifting `algorithmBOfInjectiveStepGar` from
`dedupConfig cfg` back to `cfg` (shared by both general Algorithm `B` and general Algorithm `C`). -/
noncomputable def algorithmBStepGar {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (prev : List X) (cur : X) : Fin m := by
  classical
  let k := algorithmBOfInjectiveStepGar (dedupConfig cfg) (dedupCount_pos cfg hm)
    (dedupConfig_garage_injective cfg) (dedupTourFamily cfg hm) prev cur
  let prevRun := dedupLiftRun cfg hm prev
  let unfull := Finset.univ.filter (fun i : Fin m ↦
    toDedup cfg i = k ∧ assignedCount prevRun i < cfg.cap i)
  exact if h : unfull.Nonempty then unfull.min' h else dedupRep cfg k

private lemma dedupLiftPrefix_congr {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) {arr₁ arr₂ : List X} (n : ℕ)
    (h₁ : n ≤ arr₁.length) (h₂ : n ≤ arr₂.length)
    (heq : ∀ i (hi : i < n), arr₁[i]'(lt_of_lt_of_le hi h₁) = arr₂[i]'(lt_of_lt_of_le hi h₂)) :
    dedupLiftPrefix cfg hm arr₁ n h₁ = dedupLiftPrefix cfg hm arr₂ n h₂ := by
  induction n with
  | zero => funext t; exact Fin.elim0 t
  | succ n ih =>
    have hprev := ih (Nat.le_of_succ_le h₁) (Nat.le_of_succ_le h₂)
      (fun i hi ↦ heq i (Nat.lt_succ_of_lt hi))
    have htake : arr₁.take n = arr₂.take n := by
      apply List.ext_getElem
      · simp [Nat.le_of_succ_le h₁, Nat.le_of_succ_le h₂]
      · intro i hi₁ _
        have hi : i < n := by
          rw [List.length_take, Nat.min_eq_left (Nat.le_of_succ_le h₁)] at hi₁
          exact hi₁
        simpa [List.getElem_take] using heq i (Nat.lt_succ_of_lt hi)
    have hcur : arr₁[n]'(Nat.lt_of_succ_le h₁) = arr₂[n]'(Nat.lt_of_succ_le h₂) :=
      heq n (Nat.lt_succ_self n)
    funext t
    simp only [dedupLiftPrefix, hprev, htake, hcur]

lemma dedupLiftRun_concat {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (prev : List X) (cur : X)
    (t : Fin (prev ++ [cur]).length) :
    dedupLiftRun cfg hm (prev ++ [cur]) t =
      if ht : t.val < prev.length then
        dedupLiftRun cfg hm prev ⟨t.val, ht⟩
      else
        algorithmBStepGar cfg hm prev cur := by
  classical
  have hlen : (prev ++ [cur]).length = prev.length + 1 := by simp
  have hcast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (h₁ : n₁ ≤ (prev ++ [cur]).length)
      (h₂ : n₂ ≤ (prev ++ [cur]).length) (z : Fin n₁),
      dedupLiftPrefix cfg hm (prev ++ [cur]) n₁ h₁ z =
      dedupLiftPrefix cfg hm (prev ++ [cur]) n₂ h₂ (Fin.cast hn z) := by
    rintro _ _ rfl _ _ _; rfl
  unfold dedupLiftRun
  rw [hcast (prev ++ [cur]).length (prev.length + 1) hlen le_rfl (by omega) t]
  have hpref : dedupLiftPrefix cfg hm (prev ++ [cur]) prev.length (by omega) =
      dedupLiftPrefix cfg hm prev prev.length le_rfl := by
    apply dedupLiftPrefix_congr
    intro i hi
    exact List.getElem_append_left hi
  have htake : (prev ++ [cur]).take prev.length = prev := by simp
  have hcur : (prev ++ [cur])[prev.length]'(by omega) = cur := by simp
  simp only [dedupLiftPrefix, hpref, htake, hcur]
  rfl

lemma toDedup_algorithmBStepGar {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (prev : List X) (cur : X) :
    toDedup cfg (algorithmBStepGar cfg hm prev cur) =
      algorithmBOfInjectiveStepGar (dedupConfig cfg) (dedupCount_pos cfg hm)
        (dedupConfig_garage_injective cfg) (dedupTourFamily cfg hm) prev cur := by
  classical
  unfold algorithmBStepGar
  dsimp only
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2.1
  · exact toDedup_dedupRep cfg _

private lemma assignedCount_dedupLiftRun_concat {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (prev : List X) (cur : X) (g : Fin m) :
    assignedCount (dedupLiftRun cfg hm (prev ++ [cur])) g =
      assignedCount (dedupLiftRun cfg hm prev) g +
        if algorithmBStepGar cfg hm prev cur = g then 1 else 0 := by
  classical
  rw [assignedCount_eq_card_filter, assignedCount_eq_card_filter]
  let e : Fin (prev ++ [cur]).length ≃ Fin (prev.length + 1) := finCongr (by simp)
  have hcard1 :
      (Finset.univ.filter (fun t : Fin (prev ++ [cur]).length ↦
        dedupLiftRun cfg hm (prev ++ [cur]) t = g)).card =
      (Finset.univ.filter (fun u : Fin (prev.length + 1) ↦
        dedupLiftRun cfg hm (prev ++ [cur]) (e.symm u) = g)).card := by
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
        dedupLiftRun cfg hm (prev ++ [cur]) (e.symm u) = g) =
      (Finset.univ.filter (fun s : Fin prev.length ↦
        dedupLiftRun cfg hm prev s = g)).map ⟨Fin.castSucc, Fin.castSucc_injective _⟩ ∪
      (if algorithmBStepGar cfg hm prev cur = g then {Fin.last prev.length} else ∅) := by
    ext u
    refine Fin.lastCases ?_ ?_ u
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk, Fin.castSucc_ne_last, and_false, exists_false, false_or]
      have hlast : (e.symm (Fin.last prev.length)).val = prev.length := rfl
      rw [dedupLiftRun_concat, dite_eq_right (by omega)]
      split_ifs with hg
      · simp [hg]
      · simp [hg]
    · intro s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      have hs_val : (e.symm (Fin.castSucc s)).val = s.val := rfl
      have hs_lt : (e.symm (Fin.castSucc s)).val < prev.length := by omega
      rw [dedupLiftRun_concat, dite_eq_left hs_lt]
      have hs_eq : (⟨(e.symm (Fin.castSucc s)).val, hs_lt⟩ : Fin prev.length) = s := by
        ext; exact hs_val
      rw [hs_eq]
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

/-- Exact specification of `dedupLiftRun`: capacity feasibility on `cfg` and exact fiber-sum
matching with `algorithmBOfInjective (dedupConfig cfg)` on every valid arrival prefix. -/
theorem dedupLiftRun_spec {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (arr : List X) (hlen : arr.length ≤ cfg.totalCap) :
    IsCapFeasible cfg.cap (dedupLiftRun cfg hm arr) ∧
    ∀ k : Fin (dedupCount cfg),
      assignedCount
        ((algorithmBOfInjective (dedupConfig cfg) (dedupCount_pos cfg hm)
          (dedupConfig_garage_injective cfg) (dedupTourFamily cfg hm)).finalAssign arr) k =
        assignedCount (toDedup cfg ∘ dedupLiftRun cfg hm arr) k := by
  classical
  let cfg' := dedupConfig cfg
  let hm' := dedupCount_pos cfg hm
  let hinj' := dedupConfig_garage_injective cfg
  let tours' := dedupTourFamily cfg hm
  let algB' := algorithmBOfInjective cfg' hm' hinj' tours'
  have hfiber_sum : ∀ (l : List X) (k : Fin (dedupCount cfg)),
      assignedCount (toDedup cfg ∘ dedupLiftRun cfg hm l) k =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ toDedup cfg i = k),
          assignedCount (dedupLiftRun cfg hm l) i := by
    intro l k
    rw [assignedCount_eq_card_filter]
    have hbi :
        Finset.univ.filter (fun t : Fin l.length ↦ (toDedup cfg ∘ dedupLiftRun cfg hm l) t = k) =
        (Finset.univ.filter (fun i : Fin m ↦ toDedup cfg i = k)).biUnion
          (fun i ↦ Finset.univ.filter (fun t : Fin l.length ↦ dedupLiftRun cfg hm l t = i)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Function.comp_apply]
      constructor
      · intro ht; exact ⟨dedupLiftRun cfg hm l t, ht, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact hi
    rw [hbi, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro i _
      rw [assignedCount_eq_card_filter]
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      exact hne (ht₁.symm.trans ht₂)
  induction arr using List.reverseRecOn with
  | nil =>
    refine ⟨(isCapFeasible_iff cfg.cap _).mpr fun g ↦ by rw [assignedCount_eq_card_filter]; simp,
      fun k ↦ by simp [assignedCount_eq_card_filter]⟩
  | append_singleton prev cur ih =>
    have hlen_prev : prev.length ≤ cfg.totalCap := by
      simp only [List.length_append, List.length_singleton] at hlen; omega
    have hlen_step : prev.length + 1 ≤ cfg'.totalCap := by
      rw [dedupConfig_totalCap]; simpa using hlen
    obtain ⟨hfeas_prev, hmatch_prev⟩ := ih hlen_prev
    have hdelta := algorithmBOfInjective_step_occupancy_delta cfg' hm' hinj' tours'
      prev cur hlen_step
    dsimp only at hdelta
    let k₀ := algorithmBOfInjectiveStepGar cfg' hm' hinj' tours' prev cur
    let unfull := Finset.univ.filter (fun i : Fin m ↦
      toDedup cfg i = k₀ ∧ assignedCount (dedupLiftRun cfg hm prev) i < cfg.cap i)
    have hunfull_ne : unfull.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hge : ∀ i ∈ Finset.univ.filter (fun i : Fin m ↦ toDedup cfg i = k₀),
          cfg.cap i ≤ assignedCount (dedupLiftRun cfg hm prev) i := by
        intro i hi
        by_contra hlt
        push Not at hlt
        have hmem : i ∈ unfull :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2, hlt⟩
        rw [hempty] at hmem
        simp at hmem
      have hsum_ge : cfg'.cap k₀ ≤ assignedCount (algB'.finalAssign prev) k₀ := by
        rw [dedupConfig_cap_eq, hmatch_prev k₀, hfiber_sum prev k₀]
        exact Finset.sum_le_sum hge
      have hlt : assignedCount (algB'.finalAssign prev) k₀ < cfg'.cap k₀ := hdelta.1
      omega
    have hg_lt : assignedCount (dedupLiftRun cfg hm prev) (algorithmBStepGar cfg hm prev cur) <
        cfg.cap (algorithmBStepGar cfg hm prev cur) := by
      have hmin : algorithmBStepGar cfg hm prev cur = unfull.min' hunfull_ne := by
        unfold algorithmBStepGar
        exact dite_eq_left hunfull_ne
      rw [hmin]
      exact (Finset.mem_filter.mp (Finset.min'_mem unfull hunfull_ne)).2.2
    have hg_td : toDedup cfg (algorithmBStepGar cfg hm prev cur) = k₀ :=
      toDedup_algorithmBStepGar cfg hm prev cur
    constructor
    · rw [isCapFeasible_iff]
      intro g
      rw [assignedCount_dedupLiftRun_concat]
      split_ifs with hg
      · rw [← hg]; omega
      · rw [add_zero]
        exact (isCapFeasible_iff cfg.cap _).mp hfeas_prev g
    · intro k
      rw [hfiber_sum (prev ++ [cur]) k]
      have hsum_concat :
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ toDedup cfg i = k),
            assignedCount (dedupLiftRun cfg hm (prev ++ [cur])) i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ toDedup cfg i = k),
            assignedCount (dedupLiftRun cfg hm prev) i) +
            if k = k₀ then 1 else 0 := by
        have hterm : ∀ i : Fin m,
            assignedCount (dedupLiftRun cfg hm (prev ++ [cur])) i =
              assignedCount (dedupLiftRun cfg hm prev) i +
                if algorithmBStepGar cfg hm prev cur = i then 1 else 0 :=
          fun i ↦ assignedCount_dedupLiftRun_concat cfg hm prev cur i
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hg_td]
        by_cases hk : k = k₀
        · subst hk; simp
        · simp [hk, Ne.symm hk]
      rw [hsum_concat, ← hfiber_sum prev k, ← hmatch_prev k]
      by_cases hk : k = k₀
      · subst hk
        simp only [ite_true]
        exact hdelta.2.1
      · simp only [hk, ite_false, add_zero]
        exact hdelta.2.2 k hk

/-- Occupancy delta for `dedupLiftRun`: `algorithmBStepGar cfg hm prev cur` is strictly below
capacity before the arrival and is the unique garage gaining `+1` car. -/
lemma algorithmBStepGar_lt_cap {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (prev : List X) (cur : X)
    (hlen : prev.length + 1 ≤ cfg.totalCap) :
    assignedCount (dedupLiftRun cfg hm prev) (algorithmBStepGar cfg hm prev cur) <
      cfg.cap (algorithmBStepGar cfg hm prev cur) := by
  classical
  have hspec := dedupLiftRun_spec cfg hm (prev ++ [cur]) (by simpa using hlen)
  have hfeas := (isCapFeasible_iff cfg.cap _).mp hspec.1 (algorithmBStepGar cfg hm prev cur)
  rw [assignedCount_dedupLiftRun_concat] at hfeas
  simp only [ite_true] at hfeas
  omega

/-- Fiber-preserving lift of a deduplicated garage assignment `pos'` to original garage indices
matching the exact per-garage occupancies of `ref`. -/
noncomputable def liftFiberPos {X : Type u} {m n : ℕ}
    (cfg : GarageConfig X m) (pos' : Fin n → Fin (dedupCount cfg)) (ref : Fin n → Fin m)
    (u : Fin n) : Fin m := by
  classical
  let k := pos' u
  let S₁ := Finset.univ.filter (fun w : Fin n ↦ pos' w = k)
  let S₂ := Finset.univ.filter (fun w : Fin n ↦ toDedup cfg (ref w) = k)
  exact if h : S₁.card = S₂.card then
    let φ : S₁ ≃ S₂ := Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact h)
    ref (φ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩).val
  else
    dedupRep cfg k

private lemma toDedup_liftFiberPos {X : Type u} {m n : ℕ}
    (cfg : GarageConfig X m) (pos' : Fin n → Fin (dedupCount cfg)) (ref : Fin n → Fin m)
    (u : Fin n) :
    toDedup cfg (liftFiberPos cfg pos' ref u) = pos' u := by
  classical
  unfold liftFiberPos
  dsimp only
  split_ifs with h
  · let S₁ := Finset.univ.filter (fun w : Fin n ↦ pos' w = pos' u)
    let S₂ := Finset.univ.filter (fun w : Fin n ↦ toDedup cfg (ref w) = pos' u)
    let φ : S₁ ≃ S₂ := Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact h)
    exact (Finset.mem_filter.mp (φ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩).property).2
  · exact toDedup_dedupRep cfg (pos' u)

private lemma liftFiberPos_eq_of_eq {X : Type u} {m n : ℕ}
    (cfg : GarageConfig X m) (pos' : Fin n → Fin (dedupCount cfg)) (ref : Fin n → Fin m)
    {k : Fin (dedupCount cfg)}
    (hcard : (Finset.univ.filter (fun w : Fin n ↦ pos' w = k)).card =
      (Finset.univ.filter (fun w : Fin n ↦ toDedup cfg (ref w) = k)).card)
    (u : Fin n) (hu : pos' u = k) :
    let S₁ := Finset.univ.filter (fun w : Fin n ↦ pos' w = k)
    let S₂ := Finset.univ.filter (fun w : Fin n ↦ toDedup cfg (ref w) = k)
    let φ : S₁ ≃ S₂ := Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard)
    liftFiberPos cfg pos' ref u =
      ref (φ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩).val := by
  classical
  subst hu
  intro S₁ S₂ φ
  unfold liftFiberPos
  dsimp only
  rw [dite_eq_left hcard]

private lemma assignedCount_liftFiberPos {X : Type u} {m n : ℕ}
    (cfg : GarageConfig X m) (pos' : Fin n → Fin (dedupCount cfg)) (ref : Fin n → Fin m)
    (hmatch : ∀ k : Fin (dedupCount cfg),
      assignedCount pos' k = assignedCount (toDedup cfg ∘ ref) k)
    (g : Fin m) :
    assignedCount (liftFiberPos cfg pos' ref) g = assignedCount ref g := by
  classical
  let k := toDedup cfg g
  let S₁ := Finset.univ.filter (fun w : Fin n ↦ pos' w = k)
  let S₂ := Finset.univ.filter (fun w : Fin n ↦ toDedup cfg (ref w) = k)
  have hcard : S₁.card = S₂.card := by
    simpa [S₁, S₂, assignedCount_eq_card_filter, Function.comp_apply] using hmatch k
  let φ : S₁ ≃ S₂ := Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard)
  rw [assignedCount_eq_card_filter, assignedCount_eq_card_filter]
  refine Finset.card_bij
    (fun u hu ↦
      have huk : pos' u = k := by
        have hgu : liftFiberPos cfg pos' ref u = g := (Finset.mem_filter.mp hu).2
        rw [← toDedup_liftFiberPos cfg pos' ref u, hgu]
      (φ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huk⟩⟩).val) ?_ ?_ ?_
  · intro u hu
    have hgu : liftFiberPos cfg pos' ref u = g := (Finset.mem_filter.mp hu).2
    have huk : pos' u = k := by rw [← toDedup_liftFiberPos cfg pos' ref u, hgu]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← liftFiberPos_eq_of_eq cfg pos' ref hcard u huk, hgu]
  · intro u₁ hu₁ u₂ hu₂ heq
    have hgu₁ : liftFiberPos cfg pos' ref u₁ = g := (Finset.mem_filter.mp hu₁).2
    have hgu₂ : liftFiberPos cfg pos' ref u₂ = g := (Finset.mem_filter.mp hu₂).2
    have huk₁ : pos' u₁ = k := by rw [← toDedup_liftFiberPos cfg pos' ref u₁, hgu₁]
    have huk₂ : pos' u₂ = k := by rw [← toDedup_liftFiberPos cfg pos' ref u₂, hgu₂]
    have hsub : φ ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, huk₁⟩⟩ =
        φ ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, huk₂⟩⟩ := Subtype.ext heq
    exact congrArg Subtype.val (φ.injective hsub)
  · intro w hw
    have hgw : ref w = g := (Finset.mem_filter.mp hw).2
    have hwS₂ : w ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by simp [k, hgw]⟩
    let uSub : S₁ := φ.symm ⟨w, hwS₂⟩
    have huk : pos' uSub.val = k := (Finset.mem_filter.mp uSub.property).2
    refine ⟨uSub.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [liftFiberPos_eq_of_eq cfg pos' ref hcard uSub.val huk]
      have hphi : φ ⟨uSub.val, Finset.mem_filter.mpr ⟨Finset.mem_univ uSub.val, huk⟩⟩ =
          ⟨w, hwS₂⟩ := φ.apply_symm_apply ⟨w, hwS₂⟩
      change ref (φ ⟨uSub.val, Finset.mem_filter.mpr ⟨Finset.mem_univ uSub.val, huk⟩⟩).val = g
      rw [hphi]
      exact hgw
    · have hphi : φ ⟨uSub.val, Finset.mem_filter.mpr ⟨Finset.mem_univ uSub.val, huk⟩⟩ =
          ⟨w, hwS₂⟩ := φ.apply_symm_apply ⟨w, hwS₂⟩
      exact congrArg Subtype.val hphi

/-! ### General Algorithm B (`thm:icp_B`) -/

/-- **Algorithm `B`** (`main.tex`, Section 2.3) for arbitrary metric spaces `X` and arbitrary
garage configurations `cfg : GarageConfig X m` (`0 < m`), without distinct-location or
minimum-distance scaling restrictions. -/
noncomputable def algorithmB {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) : ItinerantCarAlg cfg where
  moves prev cur :=
    let algB' := algorithmBOfInjective (dedupConfig cfg) (dedupCount_pos cfg hm)
      (dedupConfig_garage_injective cfg) (dedupTourFamily cfg hm)
    (algB'.moves prev cur).map (fun p ↦ (p.1, dedupRep cfg p.2))
  pos prev cur :=
    let algB' := algorithmBOfInjective (dedupConfig cfg) (dedupCount_pos cfg hm)
      (dedupConfig_garage_injective cfg) (dedupTourFamily cfg hm)
    liftFiberPos cfg (algB'.pos prev cur)
      (dedupLiftRun cfg hm (prev ++ [cur]) ∘ Fin.cast (by simp))

private lemma applyMoves_map_dedupRep {X : Type u} [MetricSpace X] {m t : ℕ}
    (cfg : GarageConfig X m) (loc : Fin t → X) (ms : List (Fin t × Fin (dedupCount cfg))) :
    applyMoves cfg loc (ms.map (fun p ↦ (p.1, dedupRep cfg p.2))) =
      applyMoves (dedupConfig cfg) loc ms := by
  induction ms generalizing loc with
  | nil => simp [applyMoves_nil]
  | cons p tl ih =>
    rcases p with ⟨u, k⟩
    simp only [List.map_cons, applyMoves_cons, garage_dedupRep, ih]

lemma toDedup_algorithmB_finalAssign {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (arr : List X) (t : Fin arr.length) :
    toDedup cfg ((algorithmB cfg hm).finalAssign arr t) =
      (algorithmBOfInjective (dedupConfig cfg) (dedupCount_pos cfg hm)
        (dedupConfig_garage_injective cfg) (dedupTourFamily cfg hm)).finalAssign arr t := by
  cases arr using List.reverseRecOn with
  | nil => exact Fin.elim0 t
  | append_singleton prev cur =>
    rw [ItinerantCarAlg.finalAssign_concat, ItinerantCarAlg.finalAssign_concat]
    exact toDedup_liftFiberPos cfg _ _ _

lemma algorithmB_startLoc_eq_dedup {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (prev : List X) (cur : X) :
    (algorithmB cfg hm).startLoc prev cur =
      (algorithmBOfInjective (dedupConfig cfg) (dedupCount_pos cfg hm)
        (dedupConfig_garage_injective cfg) (dedupTourFamily cfg hm)).startLoc prev cur := by
  funext u
  refine Fin.lastCases ?_ ?_ u
  · rw [ItinerantCarAlg.startLoc_last, ItinerantCarAlg.startLoc_last]
  · intro s
    rw [ItinerantCarAlg.startLoc_castSucc, ItinerantCarAlg.startLoc_castSucc,
      ← dedupConfig_garage_toDedup, toDedup_algorithmB_finalAssign]

lemma algorithmB_stepCost_eq_dedup {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (prev : List X) (cur : X) :
    (algorithmB cfg hm).stepCost prev cur =
      (algorithmBOfInjective (dedupConfig cfg) (dedupCount_pos cfg hm)
        (dedupConfig_garage_injective cfg) (dedupTourFamily cfg hm)).stepCost prev cur := by
  rw [ItinerantCarAlg.stepCost_eq, ItinerantCarAlg.stepCost_eq, algorithmB_startLoc_eq_dedup]
  exact congrArg Prod.snd (applyMoves_map_dedupRep cfg _ _)

lemma algorithmB_cost_eq_dedup {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (arr : List X) :
    (algorithmB cfg hm).cost arr =
      (algorithmBOfInjective (dedupConfig cfg) (dedupCount_pos cfg hm)
        (dedupConfig_garage_injective cfg) (dedupTourFamily cfg hm)).cost arr := by
  induction arr using List.reverseRecOn with
  | nil => rw [ItinerantCarAlg.cost_nil, ItinerantCarAlg.cost_nil]
  | append_singleton prev cur ih =>
    rw [ItinerantCarAlg.cost_concat, ItinerantCarAlg.cost_concat, ih, algorithmB_stepCost_eq_dedup]

private noncomputable def dedupAlgB {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) : ItinerantCarAlg (dedupConfig cfg) :=
  algorithmBOfInjective (dedupConfig cfg) (dedupCount_pos cfg hm)
    (dedupConfig_garage_injective cfg) (dedupTourFamily cfg hm)

private lemma dedupAlgB_isCompetitive {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) :
    (dedupAlgB cfg hm).IsCompetitive (8 * (dedupCount cfg : ℝ) - 7) :=
  algorithmBOfInjective_isCompetitive (dedupConfig cfg) (dedupCount_pos cfg hm)
    (dedupConfig_garage_injective cfg) (dedupTourFamily cfg hm)

lemma algorithmB_assignedCount_eq_dedupLiftRun {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (arr : List X) (hlen : arr.length ≤ cfg.totalCap)
    (g : Fin m) :
    assignedCount ((algorithmB cfg hm).finalAssign arr) g =
      assignedCount (dedupLiftRun cfg hm arr) g := by
  let algB' := dedupAlgB cfg hm
  cases arr using List.reverseRecOn with
  | nil => simp [assignedCount_eq_card_filter]
  | append_singleton prev cur =>
    have hspec := dedupLiftRun_spec cfg hm (prev ++ [cur]) hlen
    have hmatch : ∀ k : Fin (dedupCount cfg),
        assignedCount (algB'.pos prev cur) k =
          assignedCount
            (toDedup cfg ∘
              (dedupLiftRun cfg hm (prev ++ [cur]) ∘
                Fin.cast (by simp : prev.length + 1 = (prev ++ [cur]).length)))
            k := by
      intro k
      have h1 : assignedCount (algB'.pos prev cur) k =
          assignedCount (algB'.finalAssign (prev ++ [cur])) k := by
        have hc := assignedCount_comp_cast (by simp : (prev ++ [cur]).length = prev.length + 1)
          (algB'.pos prev cur) k
        rw [← hc]
        congr 1
        funext t
        exact (ItinerantCarAlg.finalAssign_concat algB' prev cur t).symm
      have h2 : assignedCount (toDedup cfg ∘
            (dedupLiftRun cfg hm (prev ++ [cur]) ∘
              Fin.cast (by simp : prev.length + 1 = (prev ++ [cur]).length))) k =
          assignedCount (toDedup cfg ∘ dedupLiftRun cfg hm (prev ++ [cur])) k :=
        assignedCount_comp_cast (by simp : prev.length + 1 = (prev ++ [cur]).length)
          (toDedup cfg ∘ dedupLiftRun cfg hm (prev ++ [cur])) k
      rw [h1, h2]
      exact hspec.2 k
    have hfa : assignedCount ((algorithmB cfg hm).finalAssign (prev ++ [cur])) g =
        assignedCount ((algorithmB cfg hm).pos prev cur) g := by
      have hc := assignedCount_comp_cast (by simp : (prev ++ [cur]).length = prev.length + 1)
        ((algorithmB cfg hm).pos prev cur) g
      rw [← hc]
      congr 1
      funext t
      exact ItinerantCarAlg.finalAssign_concat (algorithmB cfg hm) prev cur t
    rw [hfa]
    change assignedCount (liftFiberPos cfg (algB'.pos prev cur)
      (dedupLiftRun cfg hm (prev ++ [cur]) ∘ Fin.cast (by simp))) g = _
    rw [assignedCount_liftFiberPos cfg _ _ hmatch g]
    exact assignedCount_comp_cast (by simp : prev.length + 1 = (prev ++ [cur]).length)
      (dedupLiftRun cfg hm (prev ++ [cur])) g

/-- Step-level occupancy delta for general `algorithmB`: `algorithmBStepGar cfg hm prev cur` is
the unique garage whose occupancy increases by `1` upon arrival of `cur` after `prev`. -/
theorem algorithmB_step_occupancy_delta {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (prev : List X) (cur : X)
    (hlen : prev.length + 1 ≤ cfg.totalCap) :
    let algB := algorithmB cfg hm
    let g := algorithmBStepGar cfg hm prev cur
    assignedCount (algB.finalAssign prev) g < cfg.cap g ∧
    assignedCount (algB.finalAssign (prev ++ [cur])) g =
      assignedCount (algB.finalAssign prev) g + 1 ∧
    ∀ h : Fin m, h ≠ g →
      assignedCount (algB.finalAssign (prev ++ [cur])) h =
        assignedCount (algB.finalAssign prev) h := by
  intro algB g
  have hlen_prev : prev.length ≤ cfg.totalCap := by omega
  have hlen_next : (prev ++ [cur]).length ≤ cfg.totalCap := by simpa using hlen
  rw [algorithmB_assignedCount_eq_dedupLiftRun cfg hm prev hlen_prev,
    algorithmB_assignedCount_eq_dedupLiftRun cfg hm (prev ++ [cur]) hlen_next]
  refine ⟨algorithmBStepGar_lt_cap cfg hm prev cur hlen, ?_, fun h hh ↦ ?_⟩
  · rw [assignedCount_dedupLiftRun_concat]
    dsimp only [g]
    simp only [ite_true]
  · rw [algorithmB_assignedCount_eq_dedupLiftRun cfg hm prev hlen_prev,
      algorithmB_assignedCount_eq_dedupLiftRun cfg hm (prev ++ [cur]) hlen_next,
      assignedCount_dedupLiftRun_concat]
    dsimp only [g] at hh
    simp only [Ne.symm hh, ite_false, add_zero]

/-- Step-level triangle inequality for general `algorithmB`: the direct distance from `cur` to the
newly filled garage `algorithmBStepGar cfg hm prev cur` is at most `stepCost prev cur`. -/
theorem algorithmB_step_triangle {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) (prev : List X) (cur : X)
    (hlen : prev.length + 1 ≤ cfg.totalCap) :
    dist cur (cfg.garage (algorithmBStepGar cfg hm prev cur)) ≤
      (algorithmB cfg hm).stepCost prev cur := by
  rw [algorithmB_stepCost_eq_dedup, ← dedupConfig_garage_toDedup, toDedup_algorithmBStepGar]
  have hlen' : prev.length + 1 ≤ (dedupConfig cfg).totalCap := by
    rw [dedupConfig_totalCap]; exact hlen
  exact (algorithmBOfInjective_step_props (dedupConfig cfg) (dedupCount_pos cfg hm)
    (dedupConfig_garage_injective cfg) (dedupTourFamily cfg hm) prev cur hlen').2.2.2

/-- **Theorem 5** (`thm:icp_B`, `main.tex:500-513`): Algorithm `B` is a valid, deterministic,
`(8m - 7)`-competitive algorithm for the Itinerant Car Problem on every metric space `X` and
every garage configuration with `m > 0` garages. -/
theorem algorithmB_isCompetitive {X : Type u} [MetricSpace X] {m : ℕ}
    (cfg : GarageConfig X m) (hm : 0 < m) :
    (algorithmB cfg hm).IsCompetitive (8 * (m : ℝ) - 7) := by
  rw [ItinerantCarAlg.isCompetitive_iff]
  let algB' := dedupAlgB cfg hm
  have hcomp' := (ItinerantCarAlg.isCompetitive_iff algB' _).mp (dedupAlgB_isCompetitive cfg hm)
  have hval : (algorithmB cfg hm).IsValid := by
    rw [ItinerantCarAlg.isValid_iff]
    intro prev cur hlen
    have hlen' : prev.length + 1 ≤ (dedupConfig cfg).totalCap := by
      rw [dedupConfig_totalCap]; exact hlen
    obtain ⟨hloc', _⟩ := (ItinerantCarAlg.isValid_iff algB').mp hcomp'.1 prev cur hlen'
    constructor
    · rw [algorithmB_startLoc_eq_dedup]
      change (applyMoves cfg (algB'.startLoc prev cur)
        ((algB'.moves prev cur).map (fun p ↦ (p.1, dedupRep cfg p.2)))).1 = _
      rw [applyMoves_map_dedupRep, hloc']
      funext u
      symm
      rw [← dedupConfig_garage_toDedup]
      change (dedupConfig cfg).garage (toDedup cfg (liftFiberPos cfg (algB'.pos prev cur) _ u)) = _
      rw [toDedup_liftFiberPos]
    · rw [isCapFeasible_iff]
      intro g
      have hspec := dedupLiftRun_spec cfg hm (prev ++ [cur]) (by simpa using hlen)
      have hcnt : assignedCount ((algorithmB cfg hm).pos prev cur) g =
          assignedCount ((algorithmB cfg hm).finalAssign (prev ++ [cur])) g := by
        have hc := assignedCount_comp_cast (by simp : (prev ++ [cur]).length = prev.length + 1)
          ((algorithmB cfg hm).pos prev cur) g
        rw [← hc]
        congr 1
        funext t
        exact (ItinerantCarAlg.finalAssign_concat (algorithmB cfg hm) prev cur t).symm
      rw [hcnt,
        algorithmB_assignedCount_eq_dedupLiftRun cfg hm (prev ++ [cur]) (by simpa using hlen)]
      exact (isCapFeasible_iff cfg.cap _).mp hspec.1 g
  refine ⟨hval, fun arr hlen ↦ ?_⟩
  have hlen' : arr.length ≤ (dedupConfig cfg).totalCap := by rw [dedupConfig_totalCap]; exact hlen
  have hcost' := hcomp'.2 arr hlen'
  have hopt_le := optCost_dedupConfig_le cfg arr hlen
  have hopt_nonneg : 0 ≤ optCost (dedupConfig cfg) arr := optCost_nonneg (dedupConfig cfg) arr
  have hm'_le : (dedupCount cfg : ℝ) ≤ (m : ℝ) := by exact_mod_cast dedupCount_le cfg
  have hm'_pos : (1 : ℝ) ≤ (dedupCount cfg : ℝ) := by exact_mod_cast dedupCount_pos cfg hm
  have hcoeff_nonneg : (0 : ℝ) ≤ 8 * (dedupCount cfg : ℝ) - 7 := by linarith
  have hcoeff_le : 8 * (dedupCount cfg : ℝ) - 7 ≤ 8 * (m : ℝ) - 7 := by linarith
  calc
    (algorithmB cfg hm).cost arr = algB'.cost arr := algorithmB_cost_eq_dedup cfg hm arr
    _ ≤ (8 * (dedupCount cfg : ℝ) - 7) * optCost (dedupConfig cfg) arr := hcost'
    _ ≤ (8 * (m : ℝ) - 7) * optCost (dedupConfig cfg) arr :=
        mul_le_mul_of_nonneg_right hcoeff_le hopt_nonneg
    _ ≤ (8 * (m : ℝ) - 7) * optCost cfg arr :=
        mul_le_mul_of_nonneg_left hopt_le (by linarith)

end Papers.arxiv_2508_08381
