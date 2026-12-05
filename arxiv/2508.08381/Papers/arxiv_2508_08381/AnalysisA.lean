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
public import Papers.arxiv_2508_08381.AlgorithmA
public import Papers.arxiv_2508_08381.CarRoute
public import Papers.arxiv_2508_08381.Defs
public import Papers.arxiv_2508_08381.TreeMetric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis of Algorithm A on Power-of-Two Tree Metrics (Section 2.2)

Formalizes Section 2.2 (`subsec:analysis_A`) of Arndt, Moseley, Pruhs, and Uetz,
*Competitive Online Transportation Simplified* (`arXiv:2508.08381`):

## Main results

* `Papers.arxiv_2508_08381.observation_inc_active`, `observation_inc`: **Observation 1**
  (`obs:inc`, `main.tex:421-423`).
* `Papers.arxiv_2508_08381.card_level_ge_eq_and_le_feasible`: per-component excess counting
  for each level `j` (`main.tex:432-442`).
* `Papers.arxiv_2508_08381.sum_two_pow_level_eq_bottleOpt`: **Lemma 2** (`lemma:inc_count`,
  sharply repaired with the `ℓ(t) ≥ 1` guard), proving
  `∑_{t : ℓ(t) ≥ 1} 2^(ℓ(t) - 1) = BottleOpt(J, T)`.
* `Papers.arxiv_2508_08381.sum_zpow_level_sub_one_eq_bottleOpt_add` and
  `lemma_inc_count_literal_counterexample`: exact real discrepancy identity and concrete
  2-garage counterexample for the unguarded literal statement of `lemma:inc_count`
  (`main.tex:426-428`).
* `Papers.arxiv_2508_08381.algorithmA_cost_le`: **Theorem 3** (`thm:icp_A`, `main.tex:445-469`),
  proving `A(J) ≤ (2m - 2) * BottleOpt(J, T)`.
* `Papers.arxiv_2508_08381.algorithmA`, `algorithmA_valid_and_cost`: packaging Algorithm `A`
  as a valid deterministic `ItinerantCarAlg` on `TreeMetricPoint T`.
-/

public section

namespace Papers.arxiv_2508_08381

variable {m : ℕ} (T : PowerOfTwoTree m) (tours : TourFamily T)

/-! ### Observation 1 (`obs:inc`) -/

/-- **Observation 1** (`obs:inc`, active micro-step form): whenever car `u` arriving at `i = a u`
has reached walk level `ℓ ≥ 1` at an active micro-step satisfying `InvActive`, every garage `h`
in `T_{ℓ - 1}(i)` is currently full and every car parked in `h` is on a walk of level at most
`ℓ - 1`. -/
theorem observation_inc_active (cap : Fin m → ℕ) {n : ℕ} {a : Fin n → Fin m}
    {pos : Fin n → ℕ} {act : Fin n} (hinv : InvActive T tours cap a pos act)
    (u : Fin n) {ℓ : ℕ} (hℓ_pos : 1 ≤ ℓ) (hℓ : ℓ ≤ carLvl T tours a pos u)
    {h : Fin m} (hreach : (T.levelGraph (ℓ - 1)).Reachable (a u) h) :
    FullAtMostActive T tours cap a pos act h (ℓ - 1) := by
  have hp : pos u < (carRoute T tours (a u)).length := hinv.pos_lt u
  have hlt : ℓ - 1 < ((carRoute T tours (a u))[pos u]'hp).1 := by
    have hlvl_eq : carLvl T tours a pos u = ((carRoute T tours (a u))[pos u]'hp).1 := by
      rw [carLvl_eq_fst, carEntry_of_lt T tours a pos u hp]
    omega
  obtain ⟨q, hqp, hq, hstep⟩ := carRoute_exists_lt_of_level_lt T tours (a u) hp hlt hreach
  have hfull := hinv.visited_full u q hqp
  simpa [hstep] using hfull

/-- **Observation 1** (`obs:inc`, final / between-arrival form, `main.tex:421-423`): if car `t`
arriving at `i = arr.get t` has reached walk level `ℓ ≥ 1` in Algorithm `A`, then every garage `h`
in `T_{ℓ - 1}(i)` is full and every car parked in `h` has walk level at most `ℓ - 1`. -/
theorem observation_inc (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) (arr : List (Fin m))
    (hlen : arr.length ≤ ∑ g : Fin m, cap g) (t : Fin arr.length)
    {ℓ : ℕ} (hℓ_pos : 1 ≤ ℓ) (hℓ : ℓ ≤ algALevel T tours cap hcap arr t)
    {h : Fin m} (hreach : (T.levelGraph (ℓ - 1)).Reachable (arr.get t) h) :
    FullAtMostDone T tours cap arr.get (runAlgA T tours cap hcap arr) h (ℓ - 1) := by
  have hinv := runAlgA_invDone T tours cap hcap arr hlen
  have hp : runAlgA T tours cap hcap arr t < (carRoute T tours (arr.get t)).length :=
    hinv.pos_lt t
  have hlt : ℓ - 1 < ((carRoute T tours (arr.get t))[runAlgA T tours cap hcap arr t]'hp).1 := by
    have hlvl_eq : algALevel T tours cap hcap arr t =
        ((carRoute T tours (arr.get t))[runAlgA T tours cap hcap arr t]'hp).1 := by
      rw [algALevel_eq, carLvl_eq_fst, carEntry_of_lt T tours arr.get _ t hp]
    omega
  obtain ⟨q, hqp, hq, hstep⟩ := carRoute_exists_lt_of_level_lt T tours (arr.get t) hp hlt hreach
  have hfull := hinv.visited_full t q hqp
  dsimp only at hfull
  rw [hstep] at hfull
  exact hfull

/-! ### Lemma 2 (`lemma:inc_count`) -/

/-- Key per-component counting step of **Lemma 2** (`lemma:inc_count`, `main.tex:432-442`):
for every level `j : ℕ`, the number of cars with `j + 1 ≤ ℓ(t)` equals the number of cars with
bottleneck distance `≥ 2^j` in Algorithm `A`'s final assignment, and is a lower bound on the
corresponding count for every capacity-feasible assignment. -/
theorem card_level_ge_eq_and_le_feasible (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i)
    (arr : List (Fin m)) (hlen : arr.length ≤ ∑ g : Fin m, cap g) (j : ℕ) :
    (Finset.univ.filter (fun t : Fin arr.length ↦ j + 1 ≤ algALevel T tours cap hcap arr t)).card =
      (Finset.univ.filter (fun t : Fin arr.length ↦
        (2 : ℝ) ^ j ≤ T.toWeightedTree.bottleDist (arr.get t)
          (algAAssign T tours cap hcap arr t))).card ∧
    ∀ assign : Fin arr.length → Fin m, IsCapFeasible cap assign →
      (Finset.univ.filter (fun t : Fin arr.length ↦
        j + 1 ≤ algALevel T tours cap hcap arr t)).card ≤
      (Finset.univ.filter (fun t : Fin arr.length ↦
        (2 : ℝ) ^ j ≤ T.toWeightedTree.bottleDist (arr.get t) (assign t))).card := by
  classical
  have hinv := runAlgA_invDone T tours cap hcap arr hlen
  let lvl := algALevel T tours cap hcap arr
  let asgA := algAAssign T tours cap hcap arr
  have hasg_eq : asgA = carGar T tours arr.get (runAlgA T tours cap hcap arr) :=
    funext (algAAssign_eq T tours cap hcap arr)
  have hlvl_eq_fn : lvl = carLvl T tours arr.get (runAlgA T tours cap hcap arr) :=
    funext (algALevel_eq T tours cap hcap arr)
  let compOf (v : Fin m) : (T.levelGraph j).ConnectedComponent :=
    (T.levelGraph j).connectedComponentMk v
  have hsub_A : ∀ t : Fin arr.length,
      (2 : ℝ) ^ j ≤ T.toWeightedTree.bottleDist (arr.get t) (asgA t) → j + 1 ≤ lvl t := by
    intro t hb
    rw [T.two_pow_le_bottleDist_iff] at hb
    by_contra hle
    have hlvl_le : lvl t ≤ j := by omega
    have hp := hinv.pos_lt t
    have hreach := carRoute_reachable T tours (arr.get t) hp
    have hent := carEntry_of_lt T tours arr.get (runAlgA T tours cap hcap arr) t hp
    have hlvl_eq :
        lvl t = ((carRoute T tours (arr.get t))[runAlgA T tours cap hcap arr t]'hp).1 := by
      rw [hlvl_eq_fn, carLvl_eq_fst, hent]
    have hgar_eq :
        asgA t = ((carRoute T tours (arr.get t))[runAlgA T tours cap hcap arr t]'hp).2 := by
      rw [hasg_eq, carGar_eq_snd, hent]
    have hreach' : (T.levelGraph (lvl t)).Reachable (arr.get t) (asgA t) := by
      rw [hlvl_eq, hgar_eq]
      exact hreach
    exact hb (T.levelGraph_reachable_of_le hlvl_le hreach')
  have hper_comp : ∀ C : (T.levelGraph j).ConnectedComponent,
      let arrC := Finset.univ.filter (fun t : Fin arr.length ↦ compOf (arr.get t) = C)
      let capC := ∑ g ∈ Finset.univ.filter (fun g : Fin m ↦ compOf g = C), cap g
      (arrC.filter (fun t ↦ j + 1 ≤ lvl t)).card ≤ arrC.card - capC ∧
      ∀ assign : Fin arr.length → Fin m, IsCapFeasible cap assign →
        arrC.card - capC ≤
          (arrC.filter (fun t ↦
            (2 : ℝ) ^ j ≤ T.toWeightedTree.bottleDist (arr.get t) (assign t))).card := by
    intro C arrC capC
    constructor
    · by_cases hex : (arrC.filter (fun t ↦ j + 1 ≤ lvl t)).Nonempty
      · obtain ⟨t₀, ht₀⟩ := hex
        rw [Finset.mem_filter] at ht₀
        have ht₀_C : compOf (arr.get t₀) = C := (Finset.mem_filter.mp ht₀.1).2
        have ht₀_lvl : j + 1 ≤ lvl t₀ := ht₀.2
        have hfull_C : ∀ g : Fin m, compOf g = C →
            assignedCount asgA g = cap g ∧ ∀ w : Fin arr.length, asgA w = g → lvl w ≤ j := by
          intro g hg
          have hreach : (T.levelGraph j).Reachable (arr.get t₀) g :=
            SimpleGraph.ConnectedComponent.exact (ht₀_C.trans hg.symm)
          have hobs := observation_inc T tours cap hcap arr hlen t₀ (ℓ := j + 1)
            (Nat.succ_pos j) ht₀_lvl (by simpa using hreach)
          rw [fullAtMostDone_iff] at hobs
          rw [hasg_eq, hlvl_eq_fn]
          exact hobs
        have hstay_ge : capC ≤ (arrC.filter (fun t ↦ lvl t ≤ j)).card := by
          have hsub_stay :
              (Finset.univ.filter (fun g : Fin m ↦ compOf g = C)).biUnion
                (fun g ↦ Finset.univ.filter (fun w : Fin arr.length ↦ asgA w = g)) ⊆
              arrC.filter (fun t ↦ lvl t ≤ j) := by
            intro w hw
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            obtain ⟨g, hgC, hwg⟩ := hw
            have hwlvl : lvl w ≤ j := (hfull_C g hgC).2 w hwg
            have hp := hinv.pos_lt w
            have hent := carEntry_of_lt T tours arr.get (runAlgA T tours cap hcap arr) w hp
            have hlvl_w : lvl w =
                ((carRoute T tours (arr.get w))[runAlgA T tours cap hcap arr w]'hp).1 := by
              rw [hlvl_eq_fn, carLvl_eq_fst, hent]
            have hgar_w : asgA w =
                ((carRoute T tours (arr.get w))[runAlgA T tours cap hcap arr w]'hp).2 := by
              rw [hasg_eq, carGar_eq_snd, hent]
            have hreach_w : (T.levelGraph j).Reachable (arr.get w) g := by
              have hr := carRoute_reachable T tours (arr.get w) hp
              have hr' : (T.levelGraph (lvl w)).Reachable (arr.get w) g := by
                rw [← hwg, hlvl_w, hgar_w]
                exact hr
              exact T.levelGraph_reachable_of_le hwlvl hr'
            have hcomp_w : compOf (arr.get w) = C :=
              (SimpleGraph.ConnectedComponent.sound hreach_w).trans hgC
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp_w⟩, hwlvl⟩
          have hcard_bi :
              ((Finset.univ.filter (fun g : Fin m ↦ compOf g = C)).biUnion
                (fun g ↦ Finset.univ.filter (fun w : Fin arr.length ↦ asgA w = g))).card =
                capC := by
            rw [Finset.card_biUnion]
            · apply Finset.sum_congr rfl
              intro g hg
              rw [← assignedCount_eq_card_filter]
              exact (hfull_C g (Finset.mem_filter.mp hg).2).1
            · intro g₁ _ g₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro w hw₁ hw₂
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
              exact hne (hw₁.symm.trans hw₂)
          rw [← hcard_bi]
          exact Finset.card_le_card hsub_stay
        have hpart : (arrC.filter (fun t ↦ lvl t ≤ j)).card +
            (arrC.filter (fun t ↦ j + 1 ≤ lvl t)).card = arrC.card := by
          have heq : arrC.filter (fun t ↦ j + 1 ≤ lvl t) = arrC.filter (fun t ↦ ¬ lvl t ≤ j) := by
            ext t
            simp only [Finset.mem_filter, not_le, Nat.lt_iff_add_one_le]
          rw [heq, Finset.card_filter_add_card_filter_not]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hex, Finset.card_empty]
        exact Nat.zero_le _
    · intro assign hfeas
      have hstay_le :
          (arrC.filter (fun t ↦
            ¬ (2 : ℝ) ^ j ≤ T.toWeightedTree.bottleDist (arr.get t) (assign t))).card ≤ capC := by
        have hsub :
            arrC.filter (fun t ↦
              ¬ (2 : ℝ) ^ j ≤ T.toWeightedTree.bottleDist (arr.get t) (assign t)) ⊆
            (Finset.univ.filter (fun g : Fin m ↦ compOf g = C)).biUnion
              (fun g ↦ Finset.univ.filter (fun w : Fin arr.length ↦ assign w = g)) := by
          intro t ht
          simp only [Finset.mem_filter, T.two_pow_le_bottleDist_iff, not_not] at ht
          have htC : compOf (arr.get t) = C := (Finset.mem_filter.mp ht.1).2
          have hcomp_asg : compOf (assign t) = C :=
            (SimpleGraph.ConnectedComponent.sound ht.2).symm.trans htC
          exact Finset.mem_biUnion.mpr
            ⟨assign t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp_asg⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        calc
          (arrC.filter (fun t ↦
              ¬ (2 : ℝ) ^ j ≤ T.toWeightedTree.bottleDist (arr.get t) (assign t))).card
              ≤ ((Finset.univ.filter (fun g : Fin m ↦ compOf g = C)).biUnion
                  (fun g ↦ Finset.univ.filter (fun w : Fin arr.length ↦ assign w = g))).card :=
                Finset.card_le_card hsub
          _ = ∑ g ∈ Finset.univ.filter (fun g : Fin m ↦ compOf g = C),
                assignedCount assign g := by
                rw [Finset.card_biUnion]
                · apply Finset.sum_congr rfl
                  intro g _
                  rw [assignedCount_eq_card_filter]
                · intro g₁ _ g₂ _ hne
                  change Disjoint _ _
                  rw [Finset.disjoint_left]
                  intro w hw₁ hw₂
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
                  exact hne (hw₁.symm.trans hw₂)
          _ ≤ capC := Finset.sum_le_sum fun g _ ↦ (isCapFeasible_iff cap assign).mp hfeas g
      have hpart := Finset.card_filter_add_card_filter_not (s := arrC)
        (p := fun t ↦ (2 : ℝ) ^ j ≤ T.toWeightedTree.bottleDist (arr.get t) (assign t))
      omega
  let comps : Finset (T.levelGraph j).ConnectedComponent := Finset.univ.image compOf
  have hsum_filter : ∀ (p : Fin arr.length → Prop) [DecidablePred p],
      (Finset.univ.filter p).card =
      ∑ C ∈ comps,
        ((Finset.univ.filter (fun t : Fin arr.length ↦ compOf (arr.get t) = C)).filter p).card := by
    intro p _
    rw [← Finset.card_biUnion]
    · congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, comps,
        Finset.mem_image]
      constructor
      · intro hp
        exact ⟨compOf (arr.get t), ⟨arr.get t, rfl⟩, rfl, hp⟩
      · rintro ⟨_, _, _, hp⟩
        exact hp
    · intro C₁ _ C₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      exact hne (ht₁.1.symm.trans ht₂.1)
  have hle_any : ∀ assign : Fin arr.length → Fin m, IsCapFeasible cap assign →
      (Finset.univ.filter (fun t : Fin arr.length ↦ j + 1 ≤ lvl t)).card ≤
      (Finset.univ.filter (fun t : Fin arr.length ↦
        (2 : ℝ) ^ j ≤ T.toWeightedTree.bottleDist (arr.get t) (assign t))).card := by
    intro assign hfeas
    rw [hsum_filter (fun t ↦ j + 1 ≤ lvl t),
      hsum_filter (fun t ↦ (2 : ℝ) ^ j ≤ T.toWeightedTree.bottleDist (arr.get t) (assign t))]
    apply Finset.sum_le_sum
    intro C _
    exact (hper_comp C).1.trans ((hper_comp C).2 assign hfeas)
  have hge_A :
      (Finset.univ.filter (fun t : Fin arr.length ↦
        (2 : ℝ) ^ j ≤ T.toWeightedTree.bottleDist (arr.get t) (asgA t))).card ≤
      (Finset.univ.filter (fun t : Fin arr.length ↦ j + 1 ≤ lvl t)).card :=
    Finset.card_le_card fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact hsub_A t ht
  exact ⟨le_antisymm (hle_any asgA (hasg_eq ▸ hinv.cap_le)) hge_A, hle_any⟩

/-- **Lemma 2** (`lemma:inc_count`, sharply repaired with the `ℓ(t) ≥ 1` guard):
`∑_{t : ℓ(t) ≥ 1} 2^(ℓ(t) - 1) = BottleOpt(J, T)`. -/
theorem sum_two_pow_level_eq_bottleOpt (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i)
    (arr : List (Fin m)) (hlen : arr.length ≤ ∑ g : Fin m, cap g) :
    ∑ t : Fin arr.length,
        (if algALevel T tours cap hcap arr t = 0 then (0 : ℝ)
         else (2 : ℝ) ^ (algALevel T tours cap hcap arr t - 1)) =
      T.toWeightedTree.bottleOpt cap arr := by
  classical
  have hinv := runAlgA_invDone T tours cap hcap arr hlen
  let lvl := algALevel T tours cap hcap arr
  let asgA := algAAssign T tours cap hcap arr
  have hasg_eq : asgA = carGar T tours arr.get (runAlgA T tours cap hcap arr) :=
    funext (algAAssign_eq T tours cap hcap arr)
  have hlvl_eq_fn : lvl = carLvl T tours arr.get (runAlgA T tours cap hcap arr) :=
    funext (algALevel_eq T tours cap hcap arr)
  have hlhs :
      ∑ t : Fin arr.length,
        (if lvl t = 0 then (0 : ℝ) else (2 : ℝ) ^ (lvl t - 1)) =
      ∑ j ∈ Finset.range T.maxLevel,
        PowerOfTwoTree.levelWeight j *
          ((Finset.univ.filter (fun t : Fin arr.length ↦ j + 1 ≤ lvl t)).card : ℝ) := by
    have hcar : ∀ t : Fin arr.length,
        (if lvl t = 0 then (0 : ℝ) else (2 : ℝ) ^ (lvl t - 1)) =
        ∑ j ∈ Finset.range T.maxLevel,
          if j + 1 ≤ lvl t then PowerOfTwoTree.levelWeight j else 0 := by
      intro t
      have hp := hinv.pos_lt t
      have hlvl_le : lvl t ≤ T.maxLevel := by
        have hent := carEntry_of_lt T tours arr.get (runAlgA T tours cap hcap arr) t hp
        have h := carRoute_fst_le_maxLevel T tours (arr.get t) hp
        rw [hlvl_eq_fn, carLvl_eq_fst, hent]
        exact h
      exact (PowerOfTwoTree.sum_levelWeight_ite_le hlvl_le).symm
    simp_rw [hcar]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcost_eq : ∀ assign : Fin arr.length → Fin m,
      T.toWeightedTree.bottleCost arr assign =
      ∑ j ∈ Finset.range T.maxLevel,
        PowerOfTwoTree.levelWeight j *
          ((Finset.univ.filter (fun t : Fin arr.length ↦
            (2 : ℝ) ^ j ≤ T.toWeightedTree.bottleDist (arr.get t) (assign t))).card : ℝ) := by
    intro assign
    rw [WeightedTree.bottleCost_eq_sum]
    have hbd : ∀ t : Fin arr.length,
        T.toWeightedTree.bottleDist (arr.get t) (assign t) =
        ∑ j ∈ Finset.range T.maxLevel,
          if (2 : ℝ) ^ j ≤ T.toWeightedTree.bottleDist (arr.get t) (assign t) then
            PowerOfTwoTree.levelWeight j
          else 0 := fun t ↦ T.bottleDist_eq_sum_levelWeight (arr.get t) (assign t)
    rw [Finset.sum_congr rfl fun t _ ↦ hbd t]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hA_eq :
      ∑ t : Fin arr.length,
        (if lvl t = 0 then (0 : ℝ) else (2 : ℝ) ^ (lvl t - 1)) =
      T.toWeightedTree.bottleCost arr asgA := by
    rw [hlhs, hcost_eq asgA]
    apply Finset.sum_congr rfl
    intro j _
    rw [(card_level_ge_eq_and_le_feasible T tours cap hcap arr hlen j).1]
  have hA_le_all : ∀ assign : Fin arr.length → Fin m, IsCapFeasible cap assign →
      T.toWeightedTree.bottleCost arr asgA ≤ T.toWeightedTree.bottleCost arr assign := by
    intro assign hfeas
    rw [← hA_eq, hlhs, hcost_eq assign]
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (PowerOfTwoTree.levelWeight_pos j))
    exact_mod_cast (card_level_ge_eq_and_le_feasible T tours cap hcap arr hlen j).2 assign hfeas
  obtain ⟨optAsg, hopt_feas, hopt_eq⟩ :=
    T.toWeightedTree.exists_optBottleAssignment cap arr hlen
  rw [hA_eq]
  exact le_antisymm
    (hopt_eq ▸ hA_le_all optAsg hopt_feas)
    (T.toWeightedTree.bottleOpt_le cap arr (hasg_eq ▸ hinv.cap_le))

/-- Exact real-valued identity for the unguarded literal sum in `lemma:inc_count`:
every car with `ℓ(t) = 0` contributes `2^(-1) = 1/2` to the unguarded sum while contributing `0`
to `BottleOpt(J, T)`. -/
theorem sum_zpow_level_sub_one_eq_bottleOpt_add (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i)
    (arr : List (Fin m)) (hlen : arr.length ≤ ∑ g : Fin m, cap g) :
    ∑ t : Fin arr.length, (2 : ℝ) ^ ((algALevel T tours cap hcap arr t : ℤ) - 1) =
      T.toWeightedTree.bottleOpt cap arr +
      (1 / 2 : ℝ) *
        ((Finset.univ.filter (fun t : Fin arr.length ↦
          algALevel T tours cap hcap arr t = 0)).card : ℝ) := by
  classical
  rw [← sum_two_pow_level_eq_bottleOpt T tours cap hcap arr hlen]
  have hterm : ∀ t : Fin arr.length,
      (2 : ℝ) ^ ((algALevel T tours cap hcap arr t : ℤ) - 1) =
        (if algALevel T tours cap hcap arr t = 0 then (0 : ℝ)
         else (2 : ℝ) ^ (algALevel T tours cap hcap arr t - 1)) +
        (if algALevel T tours cap hcap arr t = 0 then (1 / 2 : ℝ) else 0) := by
    intro t
    cases h : algALevel T tours cap hcap arr t with
    | zero => norm_num
    | succ r =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, add_zero]
      have hexp : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
      rw [hexp, zpow_natCast]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Case-1 counterexample for the unguarded literal statement of Lemma 2** (`lemma:inc_count`,
`main.tex:426-428`, `arXiv:2508.08381`): on the 2-garage unit-edge power-of-two tree with unit
capacities `c = ![1, 1]` and `k = 2 = ∑ c_i` cars arriving at garages `0` and `1`, every standing
and local hypothesis holds, yet `∑ t, (2 : ℝ) ^ ((ℓ(t) : ℤ) - 1) ≠ BottleOpt(J, T)`. -/
theorem lemma_inc_count_literal_counterexample :
    ∃ (T : PowerOfTwoTree 2) (tours : TourFamily T) (cap : Fin 2 → ℕ)
      (hcap : ∀ i, 0 < cap i) (arr : List (Fin 2)),
      arr.length = ∑ i : Fin 2, cap i ∧
      ∑ t : Fin arr.length, (2 : ℝ) ^ ((algALevel T tours cap hcap arr t : ℤ) - 1) ≠
        T.toWeightedTree.bottleOpt cap arr := by
  let G : SimpleGraph (Fin 2) := ⊤
  have htree : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨SimpleGraph.connected_top, ?_⟩
    have hcard : Nat.card G.edgeSet = 1 := by
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
      decide
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin]
  let T : PowerOfTwoTree 2 := ⟨G, htree, fun _ ↦ 0⟩
  obtain ⟨tours⟩ := exists_tourFamily T
  let cap : Fin 2 → ℕ := fun _ ↦ 1
  have hcap : ∀ i : Fin 2, 0 < cap i := fun _ ↦ Nat.one_pos
  let arr : List (Fin 2) := [0, 1]
  have hlen : arr.length = ∑ i : Fin 2, cap i := by simp [arr, cap]
  refine ⟨T, tours, cap, hcap, arr, hlen, ?_⟩
  rw [sum_zpow_level_sub_one_eq_bottleOpt_add T tours cap hcap arr (le_of_eq hlen)]
  have h0_lvl : algALevel T tours cap hcap arr ⟨0, by simp [arr]⟩ = 0 := by
    have hopt0 : T.toWeightedTree.bottleOpt cap arr = 0 := by
      refine le_antisymm ?_ (T.toWeightedTree.bottleOpt_nonneg cap arr)
      have hfeas : IsCapFeasible cap arr.get := by
        rw [isCapFeasible_iff]
        intro g
        rw [assignedCount_eq_card_filter]
        fin_cases g <;> decide
      have hcost0 : T.toWeightedTree.bottleCost arr arr.get = 0 := by
        rw [WeightedTree.bottleCost_eq_sum]
        simp [WeightedTree.bottleDist_self]
      rw [← hcost0]
      exact T.toWeightedTree.bottleOpt_le cap arr hfeas
    have hsum0 := sum_two_pow_level_eq_bottleOpt T tours cap hcap arr (le_of_eq hlen)
    rw [hopt0] at hsum0
    have hnonneg : ∀ t ∈ (Finset.univ : Finset (Fin arr.length)),
        0 ≤ (if algALevel T tours cap hcap arr t = 0 then (0 : ℝ)
             else (2 : ℝ) ^ (algALevel T tours cap hcap arr t - 1)) := by
      intro t _
      split_ifs <;> positivity
    have ht0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0
      ⟨0, by simp [arr]⟩ (Finset.mem_univ _)
    by_contra hne
    rw [ite_eq_right (fun hc ↦ absurd hc hne)] at ht0
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (algALevel T tours cap hcap arr ⟨0, by simp [arr]⟩ - 1) := by
      positivity
    linarith
  have hcard_pos : 0 < (Finset.univ.filter (fun t : Fin arr.length ↦
      algALevel T tours cap hcap arr t = 0)).card :=
    Finset.card_pos.mpr ⟨⟨0, by simp [arr]⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_lvl⟩⟩
  have hcard_real : (0 : ℝ) < ((Finset.univ.filter (fun t : Fin arr.length ↦
      algALevel T tours cap hcap arr t = 0)).card : ℝ) := by
    exact_mod_cast hcard_pos
  linarith

/-! ### Theorem 3 (`thm:icp_A`) -/

/-- **Theorem 3** (`thm:icp_A`, `main.tex:445-469`): Algorithm `A` incurs total movement cost
at most `(2m - 2) * BottleOpt(J, T)` on every power-of-two tree metric `T` and every valid
arrival sequence `J`. -/
theorem algorithmA_cost_le (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i)
    (arr : List (Fin m)) (hlen : arr.length ≤ ∑ g : Fin m, cap g) :
    algACost T tours cap hcap arr ≤
      (2 * (m : ℝ) - 2) * T.toWeightedTree.bottleOpt cap arr := by
  have hinv := runAlgA_invDone T tours cap hcap arr hlen
  rw [algACost_eq_sum, ← sum_two_pow_level_eq_bottleOpt T tours cap hcap arr hlen, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  have hp := hinv.pos_lt t
  have hent := carEntry_of_lt T tours arr.get (runAlgA T tours cap hcap arr) t hp
  have hlvl : algALevel T tours cap hcap arr t =
      ((carRoute T tours (arr.get t))[runAlgA T tours cap hcap arr t]'hp).1 := by
    rw [algALevel_eq, carLvl_eq_fst, hent]
  rw [hlvl]
  exact routePrefixCost_le_two_mul_pred_mul_level T tours (arr.get t) hp

/-! ### Packaging Algorithm A as an `ItinerantCarAlg` on `TreeMetricPoint` -/

/-- Positive-weight proof for a `PowerOfTwoTree`. -/
lemma PowerOfTwoTree.toWeightedTree_weight_pos (e : Sym2 (Fin m))
    (_he : e ∈ T.toWeightedTree.graph.edgeSet) : 0 < T.toWeightedTree.weight e :=
  T.edgeWeight_pos e

/-- Garage configuration placing garage `i` at vertex `i` of `TreeMetricPoint T`. -/
def treeGarageConfig (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) :
    GarageConfig (TreeMetricPoint T.toWeightedTree T.toWeightedTree_weight_pos) m where
  garage i := ⟨i⟩
  cap := cap
  cap_pos := hcap

lemma treeGarageConfig_garage (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) (i : Fin m) :
    (treeGarageConfig T cap hcap).garage i = ⟨i⟩ := by
  rfl

lemma treeGarageConfig_cap (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) (i : Fin m) :
    (treeGarageConfig T cap hcap).cap i = cap i := by
  rfl

/-- Algorithm `A` packaged as a deterministic causal `ItinerantCarAlg` on the tree metric space
`TreeMetricPoint T`. -/
def algorithmA (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) :
    ItinerantCarAlg (treeGarageConfig T cap hcap) where
  moves prev cur :=
    let a : Fin (prev.length + 1) → Fin m :=
      Fin.snoc (α := fun _ ↦ Fin m) (fun t ↦ (prev.get t).val) cur.val
    let prevPos := runAlgA T tours cap hcap (prev.map TreeMetricPoint.val)
    let prevPos' : Fin prev.length → ℕ := prevPos ∘ Fin.cast (by simp)
    (Fin.last prev.length, cur.val) :: (stepCar T tours cap hcap a prevPos').moves
  pos prev cur :=
    let a : Fin (prev.length + 1) → Fin m :=
      Fin.snoc (α := fun _ ↦ Fin m) (fun t ↦ (prev.get t).val) cur.val
    let prevPos := runAlgA T tours cap hcap (prev.map TreeMetricPoint.val)
    let prevPos' : Fin prev.length → ℕ := prevPos ∘ Fin.cast (by simp)
    carGar T tours a (stepCar T tours cap hcap a prevPos').pos

private lemma stepCar_cast_pos (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (a₁ : Fin (k₁ + 1) → Fin m) (p₁ : Fin k₁ → ℕ) (x : Fin (k₁ + 1)) :
    (stepCar T tours cap hcap a₁ p₁).pos x =
    (stepCar T tours cap hcap (a₁ ∘ Fin.cast (by rw [hk])) (p₁ ∘ Fin.cast hk.symm)).pos
      (Fin.cast (by rw [hk]) x) := by
  subst hk
  rfl

private lemma stepCar_tree_pos_concat (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i)
    (prev : List (TreeMetricPoint T.toWeightedTree T.toWeightedTree_weight_pos))
    (cur : TreeMetricPoint T.toWeightedTree T.toWeightedTree_weight_pos)
    (u : Fin (prev.length + 1)) :
    let a : Fin (prev.length + 1) → Fin m :=
      Fin.snoc (α := fun _ ↦ Fin m) (fun s ↦ (prev.get s).val) cur.val
    let prevPos' : Fin prev.length → ℕ :=
      runAlgA T tours cap hcap (prev.map TreeMetricPoint.val) ∘ Fin.cast (by simp)
    (stepCar T tours cap hcap a prevPos').pos u =
      runAlgA T tours cap hcap ((prev ++ [cur]).map TreeMetricPoint.val)
        (Fin.cast (by simp) u) := by
  intro a prevPos'
  have hstep := runAlgA_concat_eq_stepCar T tours cap hcap
    (prev.map TreeMetricPoint.val) cur.val
  have h1 := stepCar_cast_pos T tours cap hcap
    (by simp : prev.length = (prev.map TreeMetricPoint.val).length) a prevPos' u
  have h2 : a ∘ Fin.cast (by simp : (prev.map TreeMetricPoint.val).length + 1 = prev.length + 1) =
      Fin.snoc (α := fun _ ↦ Fin m) (prev.map TreeMetricPoint.val).get cur.val := by
    funext x
    refine Fin.lastCases ?_ ?_ x
    · simp [a]
    · intro s; simp [a, List.get_eq_getElem]
  have h3 : prevPos' ∘ Fin.cast (by simp : (prev.map TreeMetricPoint.val).length = prev.length) =
      runAlgA T tours cap hcap (prev.map TreeMetricPoint.val) := by
    funext x; simp [prevPos']
  rw [h1, h2, h3]
  have h4 := congrFun hstep (Fin.cast (by simp) u)
  have hmap : (prev ++ [cur]).map TreeMetricPoint.val = prev.map TreeMetricPoint.val ++ [cur.val] :=
    by simp
  have hcast_run : ∀ {l₁ l₂ : List (Fin m)} (hl : l₁ = l₂) (idx : Fin l₁.length),
      runAlgA T tours cap hcap l₁ idx =
      runAlgA T tours cap hcap l₂ (Fin.cast (congrArg List.length hl) idx) := by
    rintro _ _ rfl _; rfl
  rw [hcast_run hmap]
  simpa [Function.comp_apply] using h4.symm

private lemma algorithmA_finalAssign (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i)
    (arr : List (TreeMetricPoint T.toWeightedTree T.toWeightedTree_weight_pos)) :
    (algorithmA T tours cap hcap).finalAssign arr =
      algAAssign T tours cap hcap (arr.map TreeMetricPoint.val) ∘ Fin.cast (by simp) := by
  cases arr using List.reverseRecOn with
  | nil => funext t; exact Fin.elim0 t
  | append_singleton prev cur =>
    funext t
    rw [ItinerantCarAlg.finalAssign_concat]
    simp only [algorithmA, Function.comp_apply, algAAssign_eq]
    have hpos := stepCar_tree_pos_concat T tours cap hcap prev cur (Fin.cast (by simp) t)
    have hgar :
        Fin.snoc (α := fun _ ↦ Fin m) (fun s : Fin prev.length ↦ (prev.get s).val) cur.val
          (Fin.cast (by simp) t) =
        ((prev ++ [cur]).map TreeMetricPoint.val).get (Fin.cast (by simp) t) := by
      let u : Fin (prev.length + 1) := Fin.cast (by simp) t
      change Fin.snoc (α := fun _ ↦ Fin m) (fun s : Fin prev.length ↦ (prev.get s).val) cur.val u =
        ((prev ++ [cur]).map TreeMetricPoint.val).get (Fin.cast (by simp) u)
      refine Fin.lastCases ?_ ?_ u
      · simp [List.get_eq_getElem]
      · intro s; simp [List.get_eq_getElem]
    exact carGar_congr T tours hgar hpos

/-- Algorithm `A` is a valid itinerant car algorithm on `TreeMetricPoint T`, with exact cost
equal to `algACost` and competitive bound `≤ (2m - 2) * BottleOpt(J, T)` (`thm:icp_A`). -/
theorem algorithmA_valid_and_cost (cap : Fin m → ℕ) (hcap : ∀ i, 0 < cap i) :
    (algorithmA T tours cap hcap).IsValid ∧
    ∀ arr : List (TreeMetricPoint T.toWeightedTree T.toWeightedTree_weight_pos),
      arr.length ≤ (treeGarageConfig T cap hcap).totalCap →
      (algorithmA T tours cap hcap).cost arr =
        algACost T tours cap hcap (arr.map TreeMetricPoint.val) ∧
      (algorithmA T tours cap hcap).cost arr ≤
        (2 * (m : ℝ) - 2) * T.toWeightedTree.bottleOpt cap (arr.map TreeMetricPoint.val) := by
  have hstep_props : ∀ (prev : List (TreeMetricPoint T.toWeightedTree T.toWeightedTree_weight_pos))
      (cur : TreeMetricPoint T.toWeightedTree T.toWeightedTree_weight_pos),
      prev.length + 1 ≤ (treeGarageConfig T cap hcap).totalCap →
      (applyMoves (treeGarageConfig T cap hcap)
        ((algorithmA T tours cap hcap).startLoc prev cur)
        ((algorithmA T tours cap hcap).moves prev cur)).1 =
          (fun u ↦ (treeGarageConfig T cap hcap).garage
            ((algorithmA T tours cap hcap).pos prev cur u)) ∧
      IsCapFeasible cap ((algorithmA T tours cap hcap).pos prev cur) ∧
      (algorithmA T tours cap hcap).stepCost prev cur =
        algACost T tours cap hcap ((prev ++ [cur]).map TreeMetricPoint.val) -
        algACost T tours cap hcap (prev.map TreeMetricPoint.val) := by
    intro prev cur hlen
    have hlen' : prev.length + 1 ≤ ∑ i : Fin m, cap i := by
      simpa [GarageConfig.totalCap_eq_sum, treeGarageConfig] using hlen
    let a : Fin (prev.length + 1) → Fin m :=
      Fin.snoc (α := fun _ ↦ Fin m) (fun t ↦ (prev.get t).val) cur.val
    let prevPos : Fin prev.length → ℕ :=
      runAlgA T tours cap hcap (prev.map TreeMetricPoint.val) ∘
        Fin.cast (by simp : prev.length = (prev.map TreeMetricPoint.val).length)
    have hprev_done :
        InvDone T tours cap (fun u : Fin prev.length ↦ a (Fin.castSucc u)) prevPos := by
      have hd := runAlgA_invDone T tours cap hcap (prev.map TreeMetricPoint.val) (by
        simp only [List.length_map]; omega)
      have hget : (fun u : Fin prev.length ↦ a (Fin.castSucc u)) =
          (prev.map TreeMetricPoint.val).get ∘
            Fin.cast (by simp : prev.length = (prev.map TreeMetricPoint.val).length) := by
        funext u; simp [a, List.get_eq_getElem]
      have hgar_comp :
          carGar T tours (fun u : Fin prev.length ↦ a (Fin.castSucc u)) prevPos =
          fun t : Fin prev.length ↦ carGar T tours (prev.map TreeMetricPoint.val).get
            (runAlgA T tours cap hcap (prev.map TreeMetricPoint.val))
            (Fin.cast (by simp : prev.length = (prev.map TreeMetricPoint.val).length) t) := by
        funext t
        exact carGar_congr T tours (congrFun hget t) rfl
      refine ⟨fun u ↦ ?_, (isCapFeasible_iff cap _).mpr fun g ↦ ?_, fun u q hq ↦ ?_⟩
      · have hlt := hd.pos_lt
          (Fin.cast (by simp : prev.length = (prev.map TreeMetricPoint.val).length) u)
        have hau : (prev.map TreeMetricPoint.val).get
            (Fin.cast (by simp : prev.length = (prev.map TreeMetricPoint.val).length) u) =
            a (Fin.castSucc u) := (congrFun hget u).symm
        rw [hau] at hlt
        exact hlt
      · rw [hgar_comp, assignedCount_comp_cast
          (by simp : prev.length = (prev.map TreeMetricPoint.val).length)]
        exact (isCapFeasible_iff cap _).mp hd.cap_le g
      · have hfd := hd.visited_full (Fin.cast (by simp) u) q (by simpa [prevPos] using hq)
        have hau : (prev.map TreeMetricPoint.val).get
            (Fin.cast (by simp : prev.length = (prev.map TreeMetricPoint.val).length) u) =
            a (Fin.castSucc u) := (congrFun hget u).symm
        dsimp only at hfd ⊢
        rw [fullAtMostDone_iff] at hfd ⊢
        let u' : Fin (prev.map TreeMetricPoint.val).length :=
          Fin.cast (by simp : prev.length = (prev.map TreeMetricPoint.val).length) u
        have hstep_eq :
            (carRoute T tours ((prev.map TreeMetricPoint.val).get u'))[q]'(lt_trans
              (by simpa [prevPos] using hq) (hd.pos_lt u')) =
            (carRoute T tours (a (Fin.castSucc u)))[q]'(by
              have hlt := hd.pos_lt u'
              rw [hau] at hlt
              exact lt_trans hq hlt) := by
          congr 1; rw [hau]
        rw [hstep_eq] at hfd
        refine ⟨?_, fun w hw ↦ ?_⟩
        · rw [hgar_comp, assignedCount_comp_cast
            (by simp : prev.length = (prev.map TreeMetricPoint.val).length)]
          exact hfd.1
        · have hwl := hfd.2 (Fin.cast (by simp) w) (by
            have hgw := congrFun hgar_comp w
            exact hgw.symm.trans hw)
          have hcongr := carLvl_congr T tours
            (a₁ := fun u : Fin prev.length ↦ a (Fin.castSucc u)) (pos₁ := prevPos) (u₁ := w)
            (a₂ := (prev.map TreeMetricPoint.val).get)
            (pos₂ := runAlgA T tours cap hcap (prev.map TreeMetricPoint.val))
            (u₂ := Fin.cast (by simp : prev.length = (prev.map TreeMetricPoint.val).length) w)
            (congrFun hget w) rfl
          rw [hcongr]
          exact hwl
    let initPos : Fin (prev.length + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) prevPos 0
    have hspec := stepCar_spec T tours cap hcap (by omega) a prevPos hprev_done
    have hmet := stepCar_metricSpec T tours (treeGarageConfig T cap hcap)
      (by simpa [treeGarageConfig] using (by omega : prev.length < ∑ i : Fin m, cap i))
      a prevPos hprev_done
    let loc0 := Function.update ((algorithmA T tours cap hcap).startLoc prev cur)
      (Fin.last prev.length) ((treeGarageConfig T cap hcap).garage cur.val)
    have hloc0 :
        ∀ u, loc0 u = (treeGarageConfig T cap hcap).garage (carGar T tours a initPos u) := by
      intro u
      refine Fin.lastCases ?_ ?_ u
      · simp only [loc0, Function.update_self]
        have hent0 := carEntry_zero T tours a initPos (Fin.last prev.length) (by simp [initPos])
        rw [carGar_eq_snd, hent0]
        simp [a]
      · intro s
        dsimp only [loc0]
        rw [Function.update_of_ne (Fin.castSucc_ne_last s), ItinerantCarAlg.startLoc_castSucc,
          algorithmA_finalAssign]
        simp only [Function.comp_apply, algAAssign_eq]
        congr 1
        exact (carGar_congr T tours (by simp [a, List.get_eq_getElem])
          (by simp [initPos, prevPos])).symm
    have hdist0 : dist ((algorithmA T tours cap hcap).startLoc prev cur (Fin.last prev.length))
        ((treeGarageConfig T cap hcap).garage cur.val) = 0 := by
      rw [ItinerantCarAlg.startLoc_last]
      exact dist_self _
    have htree_eq : ∀ u v : Fin m,
        dist ((treeGarageConfig T cap hcap).garage u) ((treeGarageConfig T cap hcap).garage v) =
          T.toWeightedTree.treeDist u v := fun _ _ ↦ rfl
    have hmoves : (algorithmA T tours cap hcap).moves prev cur =
        (Fin.last prev.length, cur.val) :: (stepCar T tours cap hcap a prevPos).moves := rfl
    refine ⟨?_, hspec.invDone.cap_le, ?_⟩
    · rw [hmoves, applyMoves_cons]
      exact hmet.apply_loc loc0 hloc0
    · have hsc : (algorithmA T tours cap hcap).stepCost prev cur =
          ∑ u : Fin (prev.length + 1),
            (routePrefixCost T tours (a u) ((stepCar T tours cap hcap a prevPos).pos u) -
              routePrefixCost T tours (a u) (initPos u)) := by
        rw [ItinerantCarAlg.stepCost_eq, hmoves, applyMoves_cons, hdist0]
        dsimp only
        rw [zero_add]
        exact hmet.apply_cost_tree_eq loc0 hloc0 htree_eq
      rw [hsc, Finset.sum_sub_distrib]
      have hsum1 :
          ∑ u : Fin (prev.length + 1),
            routePrefixCost T tours (a u) ((stepCar T tours cap hcap a prevPos).pos u) =
          algACost T tours cap hcap ((prev ++ [cur]).map TreeMetricPoint.val) := by
        rw [algACost_eq_sum]
        let e : Fin (prev.length + 1) ≃ Fin ((prev ++ [cur]).map TreeMetricPoint.val).length :=
          finCongr (by simp)
        rw [← Equiv.sum_comp e]
        apply Finset.sum_congr rfl
        intro u _
        have ha_u : a u = ((prev ++ [cur]).map TreeMetricPoint.val).get (e u) := by
          refine Fin.lastCases ?_ ?_ u
          · simp [a, e, List.get_eq_getElem]
          · intro s; simp [a, e, List.get_eq_getElem]
        rw [stepCar_tree_pos_concat T tours cap hcap prev cur u, ha_u]
        rfl
      have hsum2 :
          ∑ u : Fin (prev.length + 1), routePrefixCost T tours (a u) (initPos u) =
          algACost T tours cap hcap (prev.map TreeMetricPoint.val) := by
        rw [Fin.sum_univ_castSucc, algACost_eq_sum]
        simp only [initPos, Fin.snoc_last, routePrefixCost_zero, add_zero, Fin.snoc_castSucc]
        let e : Fin prev.length ≃ Fin (prev.map TreeMetricPoint.val).length := finCongr (by simp)
        rw [← Equiv.sum_comp e]
        apply Finset.sum_congr rfl
        intro s _
        have ha_s : a (Fin.castSucc s) = (prev.map TreeMetricPoint.val).get (e s) := by
          simp [a, e, List.get_eq_getElem]
        rw [ha_s]
        rfl
      rw [hsum1, hsum2]
  refine ⟨(ItinerantCarAlg.isValid_iff _).mpr fun prev cur hlen ↦
    ⟨(hstep_props prev cur hlen).1, (hstep_props prev cur hlen).2.1⟩, ?_⟩
  intro arr hlen
  have hcost_eq : (algorithmA T tours cap hcap).cost arr =
      algACost T tours cap hcap (arr.map TreeMetricPoint.val) := by
    induction arr using List.reverseRecOn with
    | nil => rw [ItinerantCarAlg.cost_nil, List.map_nil, algACost_nil]
    | append_singleton prev cur ih =>
      have hlen_prev : prev.length ≤ (treeGarageConfig T cap hcap).totalCap := by
        simp only [List.length_append, List.length_singleton] at hlen; omega
      have hlen_step : prev.length + 1 ≤ (treeGarageConfig T cap hcap).totalCap := by
        simpa using hlen
      rw [ItinerantCarAlg.cost_concat, ih hlen_prev, (hstep_props prev cur hlen_step).2.2]
      ring
  refine ⟨hcost_eq, hcost_eq ▸ algorithmA_cost_le T tours cap hcap (arr.map TreeMetricPoint.val) ?_⟩
  simpa [treeGarageConfig, GarageConfig.totalCap_eq_sum] using hlen

end Papers.arxiv_2508_08381
