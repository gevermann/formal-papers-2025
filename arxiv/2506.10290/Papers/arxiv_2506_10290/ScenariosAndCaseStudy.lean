module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiankuo Zhang, Jingze Li, and Benoit
   Montreuil, "Dynamic Less-Than-Truckload Transportation Planning in Hyperconnected Hub
   Networks with Multi-Carrier Operations", arXiv:2506.10290, https://arxiv.org/abs/2506.10290.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10290.MultiCarrierModel

/-!
# Operational Scenarios and Case Study Comparison (Section 4, Table 1)

Formalizes the three operational scenarios from Section 4 of Tiankuo Zhang, Jingze Li, and Benoit
Montreuil, *Dynamic Less-Than-Truckload Transportation Planning in Hyperconnected Hub Networks with
Multi-Carrier Operations* (`paper__1_.tex`, lines 76–126, Table 1),
together with structural dominance hierarchy theorems, concrete separation witnesses, and exact
rational arithmetic verification of the Table 1 experimental comparison results.

## Main declarations

- **Operational scenario feasibility predicates**:
  - `HyperconnectedLTL.IsCarrierRestrictedArc`,
    `HyperconnectedLTL.IsGatewayCrossRegionalArc`,
    `HyperconnectedLTL.IsDirectOriginRelaySchedule`,
    `HyperconnectedLTL.IsScenario1Feasible`,
    `HyperconnectedLTL.IsScenario2Feasible`,
    `HyperconnectedLTL.IsScenario3Feasible`,
    `HyperconnectedLTL.IsOptimalScenario1Schedule`,
    `HyperconnectedLTL.IsOptimalScenario2Schedule`,
    `HyperconnectedLTL.IsOptimalScenario3Schedule`.
- **Scenario hierarchy and cost dominance theorems**:
  - `HyperconnectedLTL.IsScenario1Feasible.isFeasibleSchedule`,
    `HyperconnectedLTL.IsScenario2Feasible.isFeasibleSchedule`,
    `HyperconnectedLTL.IsScenario3Feasible.isFeasibleSchedule`,
    `HyperconnectedLTL.isScenario2Feasible_of_isScenario1Feasible`,
    `HyperconnectedLTL.isScenario3Feasible_of_isScenario2Feasible`,
    `HyperconnectedLTL.totalCost_le_of_isOptimalScenario2Schedule_of_isScenario1Feasible`,
    `HyperconnectedLTL.totalCost_le_of_isOptimalScenario3Schedule_of_isScenario2Feasible`,
    `HyperconnectedLTL.totalCost_le_of_isOptimalSchedule_of_isScenario3Feasible`,
    `HyperconnectedLTL.hoS_roundTrip_lt_eleven`,
    `HyperconnectedLTL.hoS_roundTrip_le_of_maxLeg`,
    `HyperconnectedLTL.not_exists_isScenario1Feasible_of_no_direct_arc`,
    `HyperconnectedLTL.not_exists_isScenario2Feasible_of_separated_region`.
- **Concrete separation witnesses (S1 ⊊ S2 ⊊ S3)**:
  - `HyperconnectedLTL.s1VsS2Problem`, `HyperconnectedLTL.s1VsS2RelaySchedule`,
    `HyperconnectedLTL.exists_scenario2_not_scenario1_fin3`,
    `HyperconnectedLTL.s2VsS3Problem`, `HyperconnectedLTL.s2VsS3CollabSchedule`,
    `HyperconnectedLTL.exists_scenario3_not_scenario2_fin4`.
- **Table 1 KPI and percentage verification**:
  - `HyperconnectedLTL.CaseStudyScenario`, `HyperconnectedLTL.CaseStudyCarrier`,
    `HyperconnectedLTL.table1Cost`, `HyperconnectedLTL.table1Hours`,
    `HyperconnectedLTL.table1Trips`, `HyperconnectedLTL.table1AvgTripHour`,
    `HyperconnectedLTL.table1Emission`,
    `HyperconnectedLTL.table1_totals_and_avg_check`,
    `HyperconnectedLTL.table1_percentage_summary`,
    `HyperconnectedLTL.table1_carrier_monotonicity`.

## Source correspondence

- `paper__1_.tex`, Section 4 (`lines 76–126`) and Table 1.

## Formalization Notes

None in Section 4 / Table 1: every Table 1 row ratio `Total Hours / Total Trips` rounds to the
reported `Average Trip Hour` within `0.0036 < 0.005`, and every cited aggregate percentage
matches exact rational arithmetic (note that `411 / 581` is `70.74%`, i.e., a `29.26%` reduction
rather than `30%`, and `406.17 / 430.77` is `94.29%`, i.e., a `5.71%` reduction rounded to
whole-percent prose `5%` in line 97; exact rational intervals are proved in
`table1_percentage_summary`).
-/

@[expose] public section

namespace HyperconnectedLTL

open Finset

/-! ### Scenario 1, Scenario 2, and Scenario 3 feasibility definitions -/

section Scenarios

section ArcPredicates

variable {H K S : Type*}

/-- An arc `a` is *carrier-restricted* for `P`: whenever `a` moves between distinct hubs, some
single carrier `s ∈ P.carriers` owns both endpoints (`a.1.1 ∈ P.serviceRegion s` and
`a.2.1 ∈ P.serviceRegion s`). -/
def IsCarrierRestrictedArc (P : LTLProblem H K S) (a : (H × ℕ) × (H × ℕ)) : Prop :=
  a.1.1 = a.2.1 ∨ ∃ s ∈ P.carriers, a.1.1 ∈ P.serviceRegion s ∧ a.2.1 ∈ P.serviceRegion s

lemma isCarrierRestrictedArc_def (P : LTLProblem H K S) (a : (H × ℕ) × (H × ℕ)) :
    IsCarrierRestrictedArc P a =
      (a.1.1 = a.2.1 ∨
        ∃ s ∈ P.carriers, a.1.1 ∈ P.serviceRegion s ∧ a.2.1 ∈ P.serviceRegion s) := rfl

@[simp, grind =]
lemma isCarrierRestrictedArc_iff (P : LTLProblem H K S) (a : (H × ℕ) × (H × ℕ)) :
    IsCarrierRestrictedArc P a ↔
      a.1.1 = a.2.1 ∨
        ∃ s ∈ P.carriers, a.1.1 ∈ P.serviceRegion s ∧ a.2.1 ∈ P.serviceRegion s :=
  Iff.rfl

/-- An arc `a` satisfies the Scenario 3 *gateway cross-regional* restriction relative to
gateway hub set `gateways`: either one carrier owns both endpoints (`IsCarrierRestrictedArc`),
or its departure hub `a.1.1` belongs to `gateways` (`paper__1_.tex`, L85). -/
def IsGatewayCrossRegionalArc (P : LTLProblem H K S) (gateways : Finset H)
    (a : (H × ℕ) × (H × ℕ)) : Prop :=
  IsCarrierRestrictedArc P a ∨ a.1.1 ∈ gateways

lemma isGatewayCrossRegionalArc_def (P : LTLProblem H K S) (gateways : Finset H)
    (a : (H × ℕ) × (H × ℕ)) :
    IsGatewayCrossRegionalArc P gateways a =
      (IsCarrierRestrictedArc P a ∨ a.1.1 ∈ gateways) := rfl

@[simp, grind =]
lemma isGatewayCrossRegionalArc_iff (P : LTLProblem H K S) (gateways : Finset H)
    (a : (H × ℕ) × (H × ℕ)) :
    IsGatewayCrossRegionalArc P gateways a ↔ IsCarrierRestrictedArc P a ∨ a.1.1 ∈ gateways :=
  Iff.rfl

/-- Every `IsCarrierRestrictedArc` satisfies `IsGatewayCrossRegionalArc` for any `gateways`. -/
theorem isGatewayCrossRegionalArc_of_isCarrierRestrictedArc {P : LTLProblem H K S}
    {gateways : Finset H} {a : (H × ℕ) × (H × ℕ)} (ha : IsCarrierRestrictedArc P a) :
    IsGatewayCrossRegionalArc P gateways a := Or.inl ha

end ArcPredicates

variable {H K S : Type*} [DecidableEq H]

/-- **End-to-end commodity routing** (`Scenario 1`, `paper__1_.tex`, L85): every active moving arc
of commodity `k` travels directly from `P.origin k` to `P.dest k` (`w.x k a = 0` on intermediate
moving arcs), reflecting consolidation opportunities only at commodity origins. -/
def IsDirectOriginRelaySchedule (P : LTLProblem H K S) (w : LTLSchedule H K S) : Prop :=
  ∀ k ∈ P.commodities, ∀ a ∈ movingArcs P.network,
    w.x k a ≠ 0 → a.1.1 = P.origin k ∧ a.2.1 = P.dest k

lemma isDirectOriginRelaySchedule_def (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsDirectOriginRelaySchedule P w =
      (∀ k ∈ P.commodities, ∀ a ∈ movingArcs P.network,
        w.x k a ≠ 0 → a.1.1 = P.origin k ∧ a.2.1 = P.dest k) := rfl

@[simp, grind =]
lemma isDirectOriginRelaySchedule_iff (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsDirectOriginRelaySchedule P w ↔
      ∀ k ∈ P.commodities, ∀ a ∈ movingArcs P.network,
        w.x k a ≠ 0 → a.1.1 = P.origin k ∧ a.2.1 = P.dest k := Iff.rfl

/-- **Scenario 1 feasibility** (`paper__1_.tex`, L85): independent single-carrier operations with
end-to-end transportation. Each commodity travels directly from `P.origin k` to `P.dest k`
(`IsDirectOriginRelaySchedule`), and each carrier allocates trucks only on moving arcs with both
endpoints in `P.serviceRegion s`. -/
def IsScenario1Feasible (P : LTLProblem H K S) (w : LTLSchedule H K S) : Prop :=
  IsFeasibleSchedule P w ∧
    IsDirectOriginRelaySchedule P w ∧
    (∀ s ∈ P.carriers, ∀ a ∈ movingArcs P.network, w.y s a ≠ 0 →
      a.1.1 ∈ P.serviceRegion s ∧ a.2.1 ∈ P.serviceRegion s)

lemma isScenario1Feasible_def (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsScenario1Feasible P w =
      (IsFeasibleSchedule P w ∧ IsDirectOriginRelaySchedule P w ∧
        ∀ s ∈ P.carriers, ∀ a ∈ movingArcs P.network, w.y s a ≠ 0 →
          a.1.1 ∈ P.serviceRegion s ∧ a.2.1 ∈ P.serviceRegion s) := rfl

@[simp, grind =]
lemma isScenario1Feasible_iff (P : LTLProblem H K S) (w : LTLSchedule H K S) :
    IsScenario1Feasible P w ↔
      IsFeasibleSchedule P w ∧ IsDirectOriginRelaySchedule P w ∧
        (∀ s ∈ P.carriers, ∀ a ∈ movingArcs P.network, w.y s a ≠ 0 →
          a.1.1 ∈ P.serviceRegion s ∧ a.2.1 ∈ P.serviceRegion s) := Iff.rfl

/-- **Scenario 2 feasibility** (`paper__1_.tex`, L85): independent carriers with in-region relay
transportation subject to single-leg duration bound `maxLeg` (`τ(e) ≤ maxLeg`, modeling `< 5.5`
hours so round trips complete within the `11`-hour federal HoS limit). Multi-stop consolidation is
permitted within each carrier's service region, while cross-carrier arcs remain forbidden. -/
def IsScenario2Feasible (P : LTLProblem H K S) (maxLeg : ℕ) (w : LTLSchedule H K S) : Prop :=
  IsFeasibleSchedule P w ∧
    (∀ s ∈ P.carriers, ∀ a ∈ movingArcs P.network, w.y s a ≠ 0 →
      a.1.1 ∈ P.serviceRegion s ∧ a.2.1 ∈ P.serviceRegion s ∧
      P.network.transitTime (a.1.1, a.2.1) ≤ maxLeg) ∧
    (∀ k ∈ P.commodities, ∀ a ∈ movingArcs P.network, w.x k a ≠ 0 →
      IsCarrierRestrictedArc P a ∧ P.network.transitTime (a.1.1, a.2.1) ≤ maxLeg)

lemma isScenario2Feasible_def (P : LTLProblem H K S) (maxLeg : ℕ) (w : LTLSchedule H K S) :
    IsScenario2Feasible P maxLeg w =
      (IsFeasibleSchedule P w ∧
        (∀ s ∈ P.carriers, ∀ a ∈ movingArcs P.network, w.y s a ≠ 0 →
          a.1.1 ∈ P.serviceRegion s ∧ a.2.1 ∈ P.serviceRegion s ∧
          P.network.transitTime (a.1.1, a.2.1) ≤ maxLeg) ∧
        (∀ k ∈ P.commodities, ∀ a ∈ movingArcs P.network, w.x k a ≠ 0 →
          IsCarrierRestrictedArc P a ∧ P.network.transitTime (a.1.1, a.2.1) ≤ maxLeg)) := rfl

@[simp, grind =]
lemma isScenario2Feasible_iff (P : LTLProblem H K S) (maxLeg : ℕ) (w : LTLSchedule H K S) :
    IsScenario2Feasible P maxLeg w ↔
      IsFeasibleSchedule P w ∧
        (∀ s ∈ P.carriers, ∀ a ∈ movingArcs P.network, w.y s a ≠ 0 →
          a.1.1 ∈ P.serviceRegion s ∧ a.2.1 ∈ P.serviceRegion s ∧
          P.network.transitTime (a.1.1, a.2.1) ≤ maxLeg) ∧
        (∀ k ∈ P.commodities, ∀ a ∈ movingArcs P.network, w.x k a ≠ 0 →
          IsCarrierRestrictedArc P a ∧ P.network.transitTime (a.1.1, a.2.1) ≤ maxLeg) := Iff.rfl

/-- **Scenario 3 feasibility** (`paper__1_.tex`, L85): collaborative hyperconnected relay
network. Commodities may be consolidated across all hubs and handed over between carriers, while
any cross-regional moving arc must depart from a gateway hub in `gateways`
(`IsGatewayCrossRegionalArc`), and all active legs satisfy `τ(e) ≤ maxLeg`. -/
def IsScenario3Feasible (P : LTLProblem H K S) (gateways : Finset H) (maxLeg : ℕ)
    (w : LTLSchedule H K S) : Prop :=
  IsFeasibleSchedule P w ∧
    (∀ s ∈ P.carriers, ∀ a ∈ movingArcs P.network, w.y s a ≠ 0 →
      (a.1.1 ∈ P.serviceRegion s ∨ a.1.1 ∈ gateways) ∧
      P.network.transitTime (a.1.1, a.2.1) ≤ maxLeg) ∧
    (∀ k ∈ P.commodities, ∀ a ∈ movingArcs P.network, w.x k a ≠ 0 →
      IsGatewayCrossRegionalArc P gateways a ∧
      P.network.transitTime (a.1.1, a.2.1) ≤ maxLeg)

lemma isScenario3Feasible_def (P : LTLProblem H K S) (gateways : Finset H) (maxLeg : ℕ)
    (w : LTLSchedule H K S) :
    IsScenario3Feasible P gateways maxLeg w =
      (IsFeasibleSchedule P w ∧
        (∀ s ∈ P.carriers, ∀ a ∈ movingArcs P.network, w.y s a ≠ 0 →
          (a.1.1 ∈ P.serviceRegion s ∨ a.1.1 ∈ gateways) ∧
          P.network.transitTime (a.1.1, a.2.1) ≤ maxLeg) ∧
        (∀ k ∈ P.commodities, ∀ a ∈ movingArcs P.network, w.x k a ≠ 0 →
          IsGatewayCrossRegionalArc P gateways a ∧
          P.network.transitTime (a.1.1, a.2.1) ≤ maxLeg)) := rfl

@[simp, grind =]
lemma isScenario3Feasible_iff (P : LTLProblem H K S) (gateways : Finset H) (maxLeg : ℕ)
    (w : LTLSchedule H K S) :
    IsScenario3Feasible P gateways maxLeg w ↔
      IsFeasibleSchedule P w ∧
        (∀ s ∈ P.carriers, ∀ a ∈ movingArcs P.network, w.y s a ≠ 0 →
          (a.1.1 ∈ P.serviceRegion s ∨ a.1.1 ∈ gateways) ∧
          P.network.transitTime (a.1.1, a.2.1) ≤ maxLeg) ∧
        (∀ k ∈ P.commodities, ∀ a ∈ movingArcs P.network, w.x k a ≠ 0 →
          IsGatewayCrossRegionalArc P gateways a ∧
          P.network.transitTime (a.1.1, a.2.1) ≤ maxLeg) := Iff.rfl

/-- Optimal schedule under Scenario 1 (`IsScenario1Feasible`). -/
def IsOptimalScenario1Schedule (P : LTLProblem H K S) (w : LTLSchedule H K S) : Prop :=
  IsScenario1Feasible P w ∧ ∀ w', IsScenario1Feasible P w' → totalCost P w ≤ totalCost P w'

/-- Optimal schedule under Scenario 2 (`IsScenario2Feasible P maxLeg`). -/
def IsOptimalScenario2Schedule (P : LTLProblem H K S) (maxLeg : ℕ)
    (w : LTLSchedule H K S) : Prop :=
  IsScenario2Feasible P maxLeg w ∧
    ∀ w', IsScenario2Feasible P maxLeg w' → totalCost P w ≤ totalCost P w'

/-- Optimal schedule under Scenario 3 (`IsScenario3Feasible P gateways maxLeg`). -/
def IsOptimalScenario3Schedule (P : LTLProblem H K S) (gateways : Finset H) (maxLeg : ℕ)
    (w : LTLSchedule H K S) : Prop :=
  IsScenario3Feasible P gateways maxLeg w ∧
    ∀ w', IsScenario3Feasible P gateways maxLeg w' → totalCost P w ≤ totalCost P w'

end Scenarios

/-! ### Scenario inclusion hierarchy, cost dominance, and HoS round-trip theorems -/

section ScenarioHierarchy

variable {H K S : Type*} [DecidableEq H]

/-- Every Scenario 1 feasible schedule is feasible in the base multi-carrier model. -/
theorem IsScenario1Feasible.isFeasibleSchedule {P : LTLProblem H K S} {w : LTLSchedule H K S}
    (hw : IsScenario1Feasible P w) : IsFeasibleSchedule P w := hw.1

/-- Every Scenario 2 feasible schedule is feasible in the base multi-carrier model. -/
theorem IsScenario2Feasible.isFeasibleSchedule {P : LTLProblem H K S} {maxLeg : ℕ}
    {w : LTLSchedule H K S} (hw : IsScenario2Feasible P maxLeg w) : IsFeasibleSchedule P w := hw.1

/-- Every Scenario 3 feasible schedule is feasible in the base multi-carrier model. -/
theorem IsScenario3Feasible.isFeasibleSchedule {P : LTLProblem H K S} {gateways : Finset H}
    {maxLeg : ℕ} {w : LTLSchedule H K S} (hw : IsScenario3Feasible P gateways maxLeg w) :
    IsFeasibleSchedule P w := hw.1

/-- **Scenario 1 → Scenario 2 relaxation**: whenever all moving arcs satisfy `τ(e) ≤ maxLeg`, any
Scenario 1 feasible schedule for an admissible problem `P` is also Scenario 2 feasible. -/
theorem isScenario2Feasible_of_isScenario1Feasible {P : LTLProblem H K S} {maxLeg : ℕ}
    {w : LTLSchedule H K S} (hP : IsAdmissibleLTLProblem P) (hw : IsScenario1Feasible P w)
    (hleg : ∀ a ∈ movingArcs P.network, P.network.transitTime (a.1.1, a.2.1) ≤ maxLeg) :
    IsScenario2Feasible P maxLeg w := by
  rcases hw with ⟨hfeas, _, hy⟩
  refine ⟨hfeas, fun s hs a ha hne ↦ ⟨(hy s hs a ha hne).1, (hy s hs a ha hne).2, hleg a ha⟩,
    fun k hk a ha hkx ↦ ⟨Or.inr ?_, hleg a ha⟩⟩
  have hcap := hfeas.2.1 a ha
  have hint := hfeas.2.2.2.2.2
  have haT : a ∈ timedArcs P.network := (mem_timedArcs_iff P.network a).mpr (Or.inl ha)
  have hterm_pos : 0 < P.volume k * (w.x k a : ℝ) := by
    have hx01 := hint.1 k hk a haT
    have hx1 : w.x k a = 1 := hx01.elim (fun h0 ↦ False.elim (hkx h0)) id
    rw [hx1, Int.cast_one, mul_one]
    exact hP.volume_pos hk
  have hlhs_pos : 0 < ∑ k' ∈ P.commodities, P.volume k' * (w.x k' a : ℝ) := by
    have hrest : ∀ k' ∈ P.commodities, 0 ≤ P.volume k' * (w.x k' a : ℝ) := fun k' hk' ↦ by
      have hv := (hP.volume_pos hk').le
      rcases hint.1 k' hk' a haT with h0 | h1
      · simp [h0]
      · simp [h1, hv]
    exact Finset.sum_pos' hrest ⟨k, hk, hterm_pos⟩
  have hrhs_pos : 0 < ∑ s ∈ P.carriers, P.truckMaxVolume * (w.y s a : ℝ) :=
    lt_of_lt_of_le hlhs_pos hcap
  have ⟨s, hs, hys_ne⟩ : ∃ s ∈ P.carriers, w.y s a ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ s ∈ P.carriers, P.truckMaxVolume * (w.y s a : ℝ) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by simp [hnone s hs]
    linarith
  exact ⟨s, hs, hy s hs a ha hys_ne⟩

/-- **Scenario 2 → Scenario 3 relaxation**: every Scenario 2 feasible schedule is automatically
Scenario 3 feasible for any choice of gateway hubs `gateways`. -/
theorem isScenario3Feasible_of_isScenario2Feasible {P : LTLProblem H K S}
    {gateways : Finset H} {maxLeg : ℕ} {w : LTLSchedule H K S}
    (hw : IsScenario2Feasible P maxLeg w) :
    IsScenario3Feasible P gateways maxLeg w := by
  rcases hw with ⟨hfeas, hy, hx⟩
  refine ⟨hfeas, fun s hs a ha hne ↦ ⟨Or.inl (hy s hs a ha hne).1, (hy s hs a ha hne).2.2⟩,
    fun k hk a ha hne ↦ ⟨Or.inl (hx k hk a ha hne).1, (hx k hk a ha hne).2⟩⟩

/-- **Cost dominance (Scenario 2 ≤ Scenario 1)**: under `τ(e) ≤ maxLeg`, any Scenario 2 optimal
schedule has total cost at most that of any Scenario 1 feasible schedule. -/
theorem totalCost_le_of_isOptimalScenario2Schedule_of_isScenario1Feasible
    {P : LTLProblem H K S} {maxLeg : ℕ} {w₁ w₂ : LTLSchedule H K S}
    (hP : IsAdmissibleLTLProblem P)
    (hw₂ : IsOptimalScenario2Schedule P maxLeg w₂) (hw₁ : IsScenario1Feasible P w₁)
    (hleg : ∀ a ∈ movingArcs P.network, P.network.transitTime (a.1.1, a.2.1) ≤ maxLeg) :
    totalCost P w₂ ≤ totalCost P w₁ :=
  hw₂.2 w₁ (isScenario2Feasible_of_isScenario1Feasible hP hw₁ hleg)

/-- **Cost dominance (Scenario 3 ≤ Scenario 2)**: for any gateway set `gateways`, any Scenario 3
optimal schedule has total cost at most that of any Scenario 2 feasible schedule. -/
theorem totalCost_le_of_isOptimalScenario3Schedule_of_isScenario2Feasible
    {P : LTLProblem H K S} {gateways : Finset H} {maxLeg : ℕ} {w₂ w₃ : LTLSchedule H K S}
    (hw₃ : IsOptimalScenario3Schedule P gateways maxLeg w₃)
    (hw₂ : IsScenario2Feasible P maxLeg w₂) :
    totalCost P w₃ ≤ totalCost P w₂ :=
  hw₃.2 w₂ (isScenario3Feasible_of_isScenario2Feasible hw₂)

/-- **Cost dominance (Unconstrained ≤ Scenario 3)**: any globally optimal schedule has total cost
at most that of any Scenario 3 feasible schedule. -/
theorem totalCost_le_of_isOptimalSchedule_of_isScenario3Feasible
    {P : LTLProblem H K S} {gateways : Finset H} {maxLeg : ℕ} {w₃ wOpt : LTLSchedule H K S}
    (hwOpt : IsOptimalSchedule P wOpt) (hw₃ : IsScenario3Feasible P gateways maxLeg w₃) :
    totalCost P wOpt ≤ totalCost P w₃ :=
  hwOpt.2 w₃ hw₃.isFeasibleSchedule

/-- **Federal Hours-of-Service round-trip bound (`paper__1_.tex`, L85)**: if both outbound and
return legs have duration strictly less than `5.5 = 11 / 2` hours, their round trip takes strictly
less than `11` hours. -/
theorem hoS_roundTrip_lt_eleven {τ₁ τ₂ : ℝ} (h₁ : τ₁ < 11 / 2) (h₂ : τ₂ < 11 / 2) :
    τ₁ + τ₂ < 11 := by
  linarith

/-- Discrete-period version of the HoS round-trip guarantee (`τ₁ + τ₂ ≤ hosLimit` whenever
`τ₁, τ₂ ≤ maxLeg` and `2 * maxLeg ≤ hosLimit`). -/
theorem hoS_roundTrip_le_of_maxLeg {τ₁ τ₂ maxLeg hosLimit : ℕ}
    (h₁ : τ₁ ≤ maxLeg) (h₂ : τ₂ ≤ maxLeg) (hlim : 2 * maxLeg ≤ hosLimit) :
    τ₁ + τ₂ ≤ hosLimit := by
  omega

/-- **Scenario 1 direct-link impossibility**: if commodity `k ∈ P.commodities` has distinct origin
and destination (`P.origin k ≠ P.dest k`) while `(P.origin k, P.dest k)` has no moving arc in
`P.network`, then no Scenario 1 schedule is feasible (proved by cut balance on the spatial cut
`S = {i ∈ timedNodes P.network | i.1 = P.origin k}`). -/
theorem not_exists_isScenario1Feasible_of_no_direct_arc {P : LTLProblem H K S} {k : K}
    (hP : IsAdmissibleLTLProblem P) (hk : k ∈ P.commodities) (hne : P.origin k ≠ P.dest k)
    (hnodir : ∀ a ∈ movingArcs P.network, ¬ (a.1.1 = P.origin k ∧ a.2.1 = P.dest k)) :
    ¬ ∃ w, IsScenario1Feasible P w := by
  rintro ⟨w, hfeas, hdir, _⟩
  let S₀ : Finset (H × ℕ) := (timedNodes P.network).filter fun i ↦ i.1 = P.origin k
  have hbal := sum_timedDivergence_subset_eq (timedArcs P.network) (timedNodes P.network)
    (fun _ ha ↦ endpoints_mem_timedNodes_of_mem_timedArcs ha) (w.x k) S₀
    (Finset.filter_subset _ _)
  have hdiv := (isCommodityFlowConserved_iff_timedDivergence P w).mp hfeas.1 k hk
  have ho_S₀ : (P.origin k, P.releaseTime k) ∈ S₀ :=
    Finset.mem_filter.mpr ⟨hP.origin_mem_timedNodes hk, rfl⟩
  have hlhs : ∑ i ∈ S₀, timedDivergence (timedArcs P.network) (w.x k) i = 1 := by
    calc ∑ i ∈ S₀, timedDivergence (timedArcs P.network) (w.x k) i
        = ∑ i ∈ S₀, commodityRhs P k i :=
            Finset.sum_congr rfl fun i hi ↦ hdiv i (Finset.filter_subset _ _ hi)
      _ = ∑ i ∈ S₀, if i = (P.origin k, P.releaseTime k) then (1 : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi0 : i.1 = P.origin k := (Finset.mem_filter.mp hi).2
            have hne_dest : i ≠ (P.dest k, P.deadline k) := fun h ↦
              hne (hi0.symm.trans (congrArg Prod.fst h))
            rw [commodityRhs_def]
            by_cases h0 : i = (P.origin k, P.releaseTime k) <;> simp [h0, hne_dest]
      _ = 1 := by simp [ho_S₀]
  have hout0 :
      ∑ a ∈ (timedArcs P.network).filter (fun a ↦ a.1 ∈ S₀ ∧ a.2 ∉ S₀), w.x k a = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Finset.mem_filter] at ha
    rcases (mem_timedArcs_iff P.network a).mp ha.1 with hm | hh
    · by_contra hne0
      exact hnodir a hm (hdir k hk a hm hne0)
    · have hh_eq : a.1.1 = a.2.1 := ((mem_holdingArcs_iff P.network a).mp hh).2.2.1
      have ha1_hub : a.1.1 = P.origin k := (Finset.mem_filter.mp ha.2.1).2
      have ha2_node := (endpoints_mem_timedNodes_of_mem_timedArcs ha.1).2
      exact False.elim (ha.2.2 (Finset.mem_filter.mpr ⟨ha2_node, hh_eq.symm.trans ha1_hub⟩))
  have hin0 :
      ∑ a ∈ (timedArcs P.network).filter (fun a ↦ a.1 ∉ S₀ ∧ a.2 ∈ S₀), w.x k a = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Finset.mem_filter] at ha
    rcases (mem_timedArcs_iff P.network a).mp ha.1 with hm | hh
    · by_contra hne0
      have h1 := (hdir k hk a hm hne0).1
      have ha1_node := (endpoints_mem_timedNodes_of_mem_timedArcs ha.1).1
      exact ha.2.1 (Finset.mem_filter.mpr ⟨ha1_node, h1⟩)
    · have hh_eq : a.1.1 = a.2.1 := ((mem_holdingArcs_iff P.network a).mp hh).2.2.1
      have ha2_hub : a.2.1 = P.origin k := (Finset.mem_filter.mp ha.2.2).2
      have ha1_node := (endpoints_mem_timedNodes_of_mem_timedArcs ha.1).1
      exact False.elim (ha.2.1 (Finset.mem_filter.mpr ⟨ha1_node, hh_eq.trans ha2_hub⟩))
  rw [hlhs, hout0, hin0, sub_zero] at hbal
  omega

/-- **Scenario 2 cross-regional infeasibility**: if commodity `k ∈ P.commodities` originates in a
closed hub subset `R` containing `P.origin k` (`P.dest k ∉ R`) such that no single carrier serves
an arc crossing from `R` to `Rᶜ`, then no Scenario 2 schedule is feasible. -/
theorem not_exists_isScenario2Feasible_of_separated_region {P : LTLProblem H K S} {maxLeg : ℕ}
    {k : K} (hP : IsAdmissibleLTLProblem P) (hk : k ∈ P.commodities) (R : Finset H)
    (hoR : P.origin k ∈ R) (hdR : P.dest k ∉ R)
    (hsep : ∀ s ∈ P.carriers, ∀ e ∈ P.network.arcs,
      e.1 ∈ R → e.2 ∉ R → ¬ (e.1 ∈ P.serviceRegion s ∧ e.2 ∈ P.serviceRegion s)) :
    ¬ ∃ w, IsScenario2Feasible P maxLeg w := by
  rintro ⟨w, hfeas, _, hx_res⟩
  let S_R : Finset (H × ℕ) := (timedNodes P.network).filter fun i ↦ i.1 ∈ R
  have hbal := sum_timedDivergence_subset_eq (timedArcs P.network) (timedNodes P.network)
    (fun _ ha ↦ endpoints_mem_timedNodes_of_mem_timedArcs ha) (w.x k) S_R
    (Finset.filter_subset _ _)
  have hdiv := (isCommodityFlowConserved_iff_timedDivergence P w).mp hfeas.1 k hk
  have ho_S : (P.origin k, P.releaseTime k) ∈ S_R :=
    Finset.mem_filter.mpr ⟨hP.origin_mem_timedNodes hk, hoR⟩
  have hlhs : ∑ i ∈ S_R, timedDivergence (timedArcs P.network) (w.x k) i = 1 := by
    calc ∑ i ∈ S_R, timedDivergence (timedArcs P.network) (w.x k) i
        = ∑ i ∈ S_R, commodityRhs P k i :=
            Finset.sum_congr rfl fun i hi ↦ hdiv i (Finset.filter_subset _ _ hi)
      _ = ∑ i ∈ S_R, if i = (P.origin k, P.releaseTime k) then (1 : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hiR : i.1 ∈ R := (Finset.mem_filter.mp hi).2
            have hne_dest : i ≠ (P.dest k, P.deadline k) := fun h ↦ by
              have hfst : i.1 = P.dest k := congrArg Prod.fst h
              exact hdR (hfst ▸ hiR)
            rw [commodityRhs_def]
            by_cases h0 : i = (P.origin k, P.releaseTime k) <;> simp [h0, hne_dest]
      _ = 1 := by simp [ho_S]
  have hout0 :
      ∑ a ∈ (timedArcs P.network).filter (fun a ↦ a.1 ∈ S_R ∧ a.2 ∉ S_R), w.x k a = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Finset.mem_filter] at ha
    have ha1R : a.1.1 ∈ R := (Finset.mem_filter.mp ha.2.1).2
    have ha2_node := (endpoints_mem_timedNodes_of_mem_timedArcs ha.1).2
    have ha2R : a.2.1 ∉ R := fun h2 ↦ ha.2.2 (Finset.mem_filter.mpr ⟨ha2_node, h2⟩)
    rcases (mem_timedArcs_iff P.network a).mp ha.1 with hm | hh
    · by_contra hne0
      have hcar := (hx_res k hk a hm hne0).1
      rcases hcar with heq | ⟨s, hs, h1s, h2s⟩
      · exact ha2R (heq ▸ ha1R)
      · exact hsep s hs (a.1.1, a.2.1) ((mem_movingArcs_iff P.network a).mp hm).2.2.1
          ha1R ha2R ⟨h1s, h2s⟩
    · have hh_eq : a.1.1 = a.2.1 := ((mem_holdingArcs_iff P.network a).mp hh).2.2.1
      exact False.elim (ha2R (hh_eq ▸ ha1R))
  have hin_nonneg :
      0 ≤ ∑ a ∈ (timedArcs P.network).filter (fun a ↦ a.1 ∉ S_R ∧ a.2 ∈ S_R), w.x k a := by
    refine Finset.sum_nonneg fun a ha ↦ ?_
    have haT : a ∈ timedArcs P.network := (Finset.mem_filter.mp ha).1
    rcases hfeas.2.2.2.2.2.1 k hk a haT with h0 | h1 <;> omega
  rw [hlhs, hout0] at hbal
  omega

end ScenarioHierarchy

/-! ### Strict separation witnesses (`S1 ⊊ S2` and `S2 ⊊ S3`) -/

section SeparationWitnesses

/-- 3-hub line network `0 → 1 → 2` (with no direct `0 → 2` arc), all served by carrier `0` with
unit leg times `1`. -/
def s1VsS2Problem : LTLProblem (Fin 3) (Fin 1) (Fin 1) where
  network :=
    { hubs := Finset.univ
      arcs := {(0, 1), (1, 2)}
      transitTime := fun _ ↦ 1
      horizon := 2 }
  commodities := {0}
  origin := fun _ ↦ 0
  dest := fun _ ↦ 2
  releaseTime := fun _ ↦ 0
  deadline := fun _ ↦ 2
  volume := fun _ ↦ 1
  varCost := fun _ _ ↦ 1
  carriers := {0}
  serviceRegion := fun _ ↦ Finset.univ
  initTrucks := fun _ n ↦ if n = 0 then 1 else 0
  minFinalTrucks := fun _ n ↦ if n = 2 then 1 else 0
  fixedCost := fun _ ↦ 1
  truckMaxVolume := 1

/-- In-region 2-hop relay schedule `0 → 1 → 2` for `s1VsS2Problem`. -/
def s1VsS2RelaySchedule : LTLSchedule (Fin 3) (Fin 1) (Fin 1) where
  x := fun _ a ↦ if a = ((0, 0), (1, 1)) ∨ a = ((1, 1), (2, 2)) then 1 else 0
  y := fun _ a ↦ if a = ((0, 0), (1, 1)) ∨ a = ((1, 1), (2, 2)) then 1 else 0

/-- **Scenario 2 strictly improves over Scenario 1 (`S1 ⊊ S2`)**: on `s1VsS2Problem` (no direct
`0 → 2` arc, unit-hour relay legs `(0, 1)` and `(1, 2)`), no Scenario 1 end-to-end schedule is
feasible, whereas `s1VsS2RelaySchedule` is Scenario 2 feasible (and optimal). -/
theorem exists_scenario2_not_scenario1_fin3 :
    IsAdmissibleLTLProblem s1VsS2Problem ∧
      (∀ w : LTLSchedule (Fin 3) (Fin 1) (Fin 1), ¬ IsScenario1Feasible s1VsS2Problem w) ∧
      IsScenario2Feasible s1VsS2Problem 1 s1VsS2RelaySchedule := by
  have hWF : IsWellFormedPhysicalNetwork s1VsS2Problem.network := by
    intro e he
    simp only [s1VsS2Problem, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [s1VsS2Problem]
  have hadm : IsAdmissibleLTLProblem s1VsS2Problem := by
    refine ⟨hWF, fun k hk ↦ ?_, fun _ _ _ _ ↦ by simp [s1VsS2Problem],
      fun _ _ ↦ by simp [s1VsS2Problem], by norm_num [s1VsS2Problem],
      fun _ _ ↦ by simp [s1VsS2Problem]⟩
    simp only [s1VsS2Problem, Finset.mem_singleton] at hk; subst hk
    simp [s1VsS2Problem, mem_timedNodes_iff]
  have hnoS1 : ∀ w, ¬ IsScenario1Feasible s1VsS2Problem w := fun w hw ↦
    not_exists_isScenario1Feasible_of_no_direct_arc hadm (Finset.mem_singleton_self 0)
      (by simp [s1VsS2Problem])
      (fun a ha hpair ↦ by
        have harc := ((mem_movingArcs_iff _ a).mp ha).2.2.1
        simp only [s1VsS2Problem, Finset.mem_insert, Finset.mem_singleton] at harc
        rcases harc with h | h <;> rcases Prod.mk.inj h with ⟨h1, h2⟩ <;>
          simp only [s1VsS2Problem] at hpair <;> omega)
      ⟨w, hw⟩
  have hS2 : IsScenario2Feasible s1VsS2Problem 1 s1VsS2RelaySchedule := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro k hk i hi
      simp only [s1VsS2Problem, Finset.mem_singleton] at hk; subst hk
      rcases i with ⟨n, t⟩
      have ht : t ≤ 2 := (mem_timedNodes_iff _ _).mp hi |>.2
      fin_cases n <;> interval_cases t <;> decide
    · intro a ha
      have hmarcs : movingArcs s1VsS2Problem.network =
          {((0, 0), (1, 1)), ((0, 1), (1, 2)), ((1, 0), (2, 1)), ((1, 1), (2, 2))} := by decide
      rw [hmarcs] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> simp [s1VsS2Problem, s1VsS2RelaySchedule]
    · intro s hs n _
      simp only [s1VsS2Problem, Finset.mem_singleton] at hs; subst hs
      fin_cases n <;> decide
    · intro s hs n _
      simp only [s1VsS2Problem, Finset.mem_singleton] at hs; subst hs
      fin_cases n <;> decide
    · intro s hs n _ t ht _ ht2
      simp only [s1VsS2Problem, Finset.mem_singleton] at hs; subst hs
      have ht' : t ≤ 2 := (mem_timeInstances_iff _ _).mp ht
      change t ≠ 2 at ht2
      have ht1 : t = 1 := by omega
      subst ht1; fin_cases n <;> decide
    · refine ⟨fun _ _ _ _ ↦ by simp only [s1VsS2RelaySchedule]; split_ifs <;> simp,
        fun _ _ _ _ ↦ by simp only [s1VsS2RelaySchedule]; split_ifs <;> norm_num⟩
    · intro s hs a ha _
      simp only [s1VsS2Problem, Finset.mem_singleton] at hs; subst hs
      have htau : s1VsS2Problem.network.transitTime (a.1.1, a.2.1) = 1 := rfl
      simp [s1VsS2Problem]
    · intro k hk a ha _
      simp only [s1VsS2Problem, Finset.mem_singleton] at hk; subst hk
      have htau : s1VsS2Problem.network.transitTime (a.1.1, a.2.1) = 1 := rfl
      refine ⟨Or.inr ⟨0, Finset.mem_singleton_self 0, by simp [s1VsS2Problem],
        by simp [s1VsS2Problem]⟩, by simp [htau]⟩
  exact ⟨hadm, hnoS1, hS2⟩

/-- 4-hub, 2-carrier hyperconnected relay instance: carrier `0` covers `{0, 1}`, carrier `1`
covers `{2, 3}`, gateway hub `1` connects to out-of-region hub `2`, and commodity `0` travels
`0 → 1 → 2 → 3`. -/
def s2VsS3Problem : LTLProblem (Fin 4) (Fin 1) (Fin 2) where
  network :=
    { hubs := Finset.univ
      arcs := {(0, 1), (1, 2), (2, 3)}
      transitTime := fun _ ↦ 1
      horizon := 3 }
  commodities := {0}
  origin := fun _ ↦ 0
  dest := fun _ ↦ 3
  releaseTime := fun _ ↦ 0
  deadline := fun _ ↦ 3
  volume := fun _ ↦ 1
  varCost := fun _ _ ↦ 1
  carriers := Finset.univ
  serviceRegion := fun s ↦ if s = 0 then {0, 1} else {2, 3}
  initTrucks := fun s n ↦ if (s = 0 ∧ n = 0) ∨ (s = 1 ∧ n = 2) then 1 else 0
  minFinalTrucks := fun s n ↦ if (s = 0 ∧ n = 2) ∨ (s = 1 ∧ n = 3) then 1 else 0
  fixedCost := fun _ ↦ 1
  truckMaxVolume := 1

/-- Collaborative multi-carrier schedule on `s2VsS3Problem` with gateway cross-regional leg
`((1, 1), (2, 2))` handed off at `2` to carrier `1`. -/
def s2VsS3CollabSchedule : LTLSchedule (Fin 4) (Fin 1) (Fin 2) where
  x := fun _ a ↦
    if a = ((0, 0), (1, 1)) ∨ a = ((1, 1), (2, 2)) ∨ a = ((2, 2), (3, 3)) then 1 else 0
  y := fun s a ↦
    if s = 0 then
      if a = ((0, 0), (1, 1)) ∨ a = ((1, 1), (2, 2)) ∨ a = ((2, 2), (2, 3)) then 1 else 0
    else
      if a = ((2, 0), (2, 1)) ∨ a = ((2, 1), (2, 2)) ∨ a = ((2, 2), (3, 3)) then 1 else 0

/-- **Scenario 3 strictly improves over Scenario 2 (`S2 ⊊ S3`)**: on the 4-hub, 2-carrier network
`s2VsS3Problem`, carrier `0` owns `{0, 1}` and carrier `1` owns `{2, 3}`, so no Scenario 2
in-region schedule can deliver commodity `0` from `0` to `3`; with gateway hub `1`,
`s2VsS3CollabSchedule` is Scenario 3 feasible. -/
theorem exists_scenario3_not_scenario2_fin4 :
    IsAdmissibleLTLProblem s2VsS3Problem ∧
      (∀ (maxLeg : ℕ) (w : LTLSchedule (Fin 4) (Fin 1) (Fin 2)),
        ¬ IsScenario2Feasible s2VsS3Problem maxLeg w) ∧
      IsScenario3Feasible s2VsS3Problem {1} 1 s2VsS3CollabSchedule := by
  have hWF : IsWellFormedPhysicalNetwork s2VsS3Problem.network := by
    intro e he
    simp only [s2VsS3Problem, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [s2VsS3Problem]
  have hadm : IsAdmissibleLTLProblem s2VsS3Problem := by
    refine ⟨hWF, fun k hk ↦ ?_, fun _ _ _ _ ↦ by simp [s2VsS3Problem],
      fun _ _ ↦ by simp [s2VsS3Problem], by norm_num [s2VsS3Problem],
      fun s _ ↦ by fin_cases s <;> simp [s2VsS3Problem]⟩
    simp only [s2VsS3Problem, Finset.mem_singleton] at hk; subst hk
    simp [s2VsS3Problem, mem_timedNodes_iff]
  have hnoS2 : ∀ maxLeg w, ¬ IsScenario2Feasible s2VsS3Problem maxLeg w := fun maxLeg w hw ↦
    not_exists_isScenario2Feasible_of_separated_region hadm (Finset.mem_singleton_self 0) {0, 1}
      (by simp [s2VsS3Problem]) (by simp [s2VsS3Problem])
      (fun s _ e he he1 he2 ⟨hs1, hs2⟩ ↦ by
        simp only [s2VsS3Problem, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> fin_cases s <;>
          simp [s2VsS3Problem] at he1 he2 hs1 hs2)
      ⟨w, hw⟩
  have hS3 : IsScenario3Feasible s2VsS3Problem {1} 1 s2VsS3CollabSchedule := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro k hk i hi
      simp only [s2VsS3Problem, Finset.mem_singleton] at hk; subst hk
      rcases i with ⟨n, t⟩
      have ht : t ≤ 3 := (mem_timedNodes_iff _ _).mp hi |>.2
      fin_cases n <;> interval_cases t <;> decide
    · intro a ha
      have hmarcs : movingArcs s2VsS3Problem.network =
          {((0, 0), (1, 1)), ((0, 1), (1, 2)), ((0, 2), (1, 3)),
           ((1, 0), (2, 1)), ((1, 1), (2, 2)), ((1, 2), (2, 3)),
           ((2, 0), (3, 1)), ((2, 1), (3, 2)), ((2, 2), (3, 3))} := by decide
      rw [hmarcs] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [s2VsS3Problem, s2VsS3CollabSchedule]
    · intro s _ n _; fin_cases s <;> fin_cases n <;> decide
    · intro s _ n _; fin_cases s <;> fin_cases n <;> decide
    · intro s _ n _ t ht _ ht3
      have ht' : t ≤ 3 := (mem_timeInstances_iff _ _).mp ht
      change t ≠ 3 at ht3; have ht12 : t = 1 ∨ t = 2 := by omega
      rcases ht12 with rfl | rfl <;> fin_cases s <;> fin_cases n <;> decide
    · refine ⟨fun _ _ _ _ ↦ by simp only [s2VsS3CollabSchedule]; split_ifs <;> simp,
        fun s _ _ _ ↦ by
          fin_cases s <;> simp only [s2VsS3CollabSchedule] <;> split_ifs <;> norm_num⟩
    · intro s _ a ha hne
      have htau : s2VsS3Problem.network.transitTime (a.1.1, a.2.1) = 1 := rfl
      refine ⟨?_, by simp [htau]⟩
      fin_cases s
      · by_cases h0 : a = ((0, 0), (1, 1)) ∨ a = ((1, 1), (2, 2)) ∨ a = ((2, 2), (2, 3))
        · rcases h0 with rfl | rfl | rfl
          · simp [s2VsS3Problem]
          · simp [s2VsS3Problem]
          · exfalso; revert ha; decide
        · exfalso; apply hne; simp [s2VsS3CollabSchedule, h0]
      · by_cases h1 : a = ((2, 0), (2, 1)) ∨ a = ((2, 1), (2, 2)) ∨ a = ((2, 2), (3, 3))
        · rcases h1 with rfl | rfl | rfl
          · exfalso; revert ha; decide
          · exfalso; revert ha; decide
          · simp [s2VsS3Problem]
        · exfalso; apply hne; simp [s2VsS3CollabSchedule, h1]
    · intro k hk a ha _
      simp only [s2VsS3Problem, Finset.mem_singleton] at hk; subst hk
      have htau : s2VsS3Problem.network.transitTime (a.1.1, a.2.1) = 1 := rfl
      refine ⟨?_, by simp [htau]⟩
      have harc := ((mem_movingArcs_iff _ a).mp ha).2.2.1
      simp only [s2VsS3Problem, Finset.mem_insert, Finset.mem_singleton] at harc
      rcases harc with h | h | h <;> rcases Prod.mk.inj h with ⟨h1, h2⟩
      · left; right; exact ⟨0, Finset.mem_univ 0, by simp [s2VsS3Problem, h1, h2]⟩
      · right; simp [h1]
      · left; right; exact ⟨1, Finset.mem_univ 1, by simp [s2VsS3Problem, h1, h2]⟩
  exact ⟨hadm, hnoS2, hS3⟩

end SeparationWitnesses

/-! ### Exact Table 1 experimental KPIs and Section 4 comparison checks -/

section CaseStudyTable1

/-- Three experimental scenarios reported in Section 4 (`paper__1_.tex`, L85, Table 1). -/
inductive CaseStudyScenario : Type
  | scenario1
  | scenario2
  | scenario3
  deriving DecidableEq, Repr

/-- Three eastern U.S. participating LTL carriers (`A`, `B`, `C`) in Table 1. -/
inductive CaseStudyCarrier : Type
  | carrierA
  | carrierB
  | carrierC
  deriving DecidableEq, Repr

instance : Fintype CaseStudyScenario where
  elems := {.scenario1, .scenario2, .scenario3}
  complete := fun x ↦ by cases x <;> simp

instance : Fintype CaseStudyCarrier where
  elems := {.carrierA, .carrierB, .carrierC}
  complete := fun x ↦ by cases x <;> simp

private lemma sum_caseStudyCarrier {α : Type*} [AddCommMonoid α] (f : CaseStudyCarrier → α) :
    ∑ c : CaseStudyCarrier, f c = f .carrierA + f .carrierB + f .carrierC := by
  change ∑ c ∈ ({.carrierA, .carrierB, .carrierC} : Finset CaseStudyCarrier), f c = _
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

/-- Reported Cost (`$`) in Table 1 (`paper__1_.tex`, L107). -/
def table1Cost : CaseStudyScenario → CaseStudyCarrier → ℕ
  | .scenario1, .carrierA => 28670
  | .scenario1, .carrierB => 57473
  | .scenario1, .carrierC => 36834
  | .scenario2, .carrierA => 23276
  | .scenario2, .carrierB => 42434
  | .scenario2, .carrierC => 25176
  | .scenario3, .carrierA => 14073
  | .scenario3, .carrierB => 31311
  | .scenario3, .carrierC => 20277

/-- Reported Total Hours in Table 1 (`paper__1_.tex`, L109). -/
def table1Hours : CaseStudyScenario → CaseStudyCarrier → ℕ
  | .scenario1, .carrierA => 131
  | .scenario1, .carrierB => 260
  | .scenario1, .carrierC => 190
  | .scenario2, .carrierA => 105
  | .scenario2, .carrierB => 181
  | .scenario2, .carrierC => 125
  | .scenario3, .carrierA => 87
  | .scenario3, .carrierB => 97
  | .scenario3, .carrierC => 75

/-- Reported Total Trips in Table 1 (`paper__1_.tex`, L111). -/
def table1Trips : CaseStudyScenario → CaseStudyCarrier → ℕ
  | .scenario1, .carrierA => 29
  | .scenario1, .carrierB => 42
  | .scenario1, .carrierC => 29
  | .scenario2, .carrierA => 30
  | .scenario2, .carrierB => 38
  | .scenario2, .carrierC => 34
  | .scenario3, .carrierA => 30
  | .scenario3, .carrierB => 31
  | .scenario3, .carrierC => 25

/-- Reported Average Trip Hour (`ℚ`) in Table 1 (`paper__1_.tex`, L113). -/
def table1AvgTripHour : CaseStudyScenario → CaseStudyCarrier → ℚ
  | .scenario1, .carrierA => 452 / 100
  | .scenario1, .carrierB => 619 / 100
  | .scenario1, .carrierC => 655 / 100
  | .scenario2, .carrierA => 35 / 10
  | .scenario2, .carrierB => 476 / 100
  | .scenario2, .carrierC => 368 / 100
  | .scenario3, .carrierA => 29 / 10
  | .scenario3, .carrierB => 313 / 100
  | .scenario3, .carrierC => 3

/-- Reported Emission (metric-ton, exact decimal `ℚ`) in Table 1 (`paper__1_.tex`, L115). -/
def table1Emission : CaseStudyScenario → CaseStudyCarrier → ℚ
  | .scenario1, .carrierA => 9502 / 100
  | .scenario1, .carrierB => 20334 / 100
  | .scenario1, .carrierC => 13241 / 100
  | .scenario2, .carrierA => 9137 / 100
  | .scenario2, .carrierB => 19202 / 100
  | .scenario2, .carrierC => 12278 / 100
  | .scenario3, .carrierA => 8586 / 100
  | .scenario3, .carrierB => 18233 / 100
  | .scenario3, .carrierC => 11634 / 100

/-- Aggregate scenario sums and 2-decimal rounding consistency for all 9 `Average Trip Hour`
entries in Table 1 (`|(table1Hours s c : ℚ) / (table1Trips s c : ℚ) - table1AvgTripHour s c| <
1 / 200`). -/
theorem table1_totals_and_avg_check :
    (∑ c : CaseStudyCarrier, table1Cost .scenario1 c = 122977) ∧
    (∑ c : CaseStudyCarrier, table1Cost .scenario2 c = 90886) ∧
    (∑ c : CaseStudyCarrier, table1Cost .scenario3 c = 65661) ∧
    (∑ c : CaseStudyCarrier, table1Hours .scenario1 c = 581) ∧
    (∑ c : CaseStudyCarrier, table1Hours .scenario2 c = 411) ∧
    (∑ c : CaseStudyCarrier, table1Hours .scenario3 c = 259) ∧
    (∑ c : CaseStudyCarrier, table1Trips .scenario1 c = 100) ∧
    (∑ c : CaseStudyCarrier, table1Trips .scenario2 c = 102) ∧
    (∑ c : CaseStudyCarrier, table1Trips .scenario3 c = 86) ∧
    (∑ c : CaseStudyCarrier, table1Emission .scenario1 c = 43077 / 100) ∧
    (∑ c : CaseStudyCarrier, table1Emission .scenario2 c = 40617 / 100) ∧
    (∑ c : CaseStudyCarrier, table1Emission .scenario3 c = 38453 / 100) ∧
    (∀ s : CaseStudyScenario, ∀ c : CaseStudyCarrier,
      |(table1Hours s c : ℚ) / (table1Trips s c : ℚ) - table1AvgTripHour s c| < 1 / 200) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide,
    by rw [sum_caseStudyCarrier]; norm_num [table1Emission],
    by rw [sum_caseStudyCarrier]; norm_num [table1Emission],
    by rw [sum_caseStudyCarrier]; norm_num [table1Emission],
    fun s c ↦ ?_⟩
  cases s <;> cases c <;>
    simp [table1Hours, table1Trips, table1AvgTripHour] <;> norm_num

/-- Exact rational verification of the Section 4 (`paper__1_.tex`, L97) relative comparisons
between Scenarios 1, 2, and 3. -/
theorem table1_percentage_summary :
    let c1 : ℚ := ∑ c : CaseStudyCarrier, table1Cost .scenario1 c
    let c2 : ℚ := ∑ c : CaseStudyCarrier, table1Cost .scenario2 c
    let c3 : ℚ := ∑ c : CaseStudyCarrier, table1Cost .scenario3 c
    let h1 : ℚ := ∑ c : CaseStudyCarrier, table1Hours .scenario1 c
    let h2 : ℚ := ∑ c : CaseStudyCarrier, table1Hours .scenario2 c
    let h3 : ℚ := ∑ c : CaseStudyCarrier, table1Hours .scenario3 c
    let e1 : ℚ := ∑ c : CaseStudyCarrier, table1Emission .scenario1 c
    let e2 : ℚ := ∑ c : CaseStudyCarrier, table1Emission .scenario2 c
    let e3 : ℚ := ∑ c : CaseStudyCarrier, table1Emission .scenario3 c
    (|(1 - c2 / c1) - 26 / 100| < 1 / 100) ∧
    (|(1 - h2 / h1) - 30 / 100| < 1 / 100) ∧
    (|(1 - e2 / e1) - 5 / 100| < 1 / 100) ∧
    (|c3 / c1 - 53 / 100| < 1 / 100) ∧
    (|c3 / c2 - 72 / 100| < 1 / 100) ∧
    (|h3 / h1 - 44 / 100| < 1 / 100) ∧
    (|h3 / h2 - 63 / 100| < 1 / 100) ∧
    (|e3 / e1 - 89 / 100| < 1 / 100) := by
  dsimp only
  simp only [sum_caseStudyCarrier, table1Cost, table1Hours, table1Emission]
  norm_num

/-- Every participating carrier (`A`, `B`, `C`) strictly reduces Cost, Total Hours, and
Emissions along `Scenario 1 → Scenario 2 → Scenario 3`, and under Scenario 3 Carrier A performs
one more trip (`30` vs `29`) than in Scenario 1 while every average trip hour is strictly less
than `5.5` (`paper__1_.tex`, L97, Table 1). -/
theorem table1_carrier_monotonicity :
    (∀ c : CaseStudyCarrier,
      table1Cost .scenario3 c < table1Cost .scenario2 c ∧
      table1Cost .scenario2 c < table1Cost .scenario1 c ∧
      table1Hours .scenario3 c < table1Hours .scenario2 c ∧
      table1Hours .scenario2 c < table1Hours .scenario1 c ∧
      table1Emission .scenario3 c < table1Emission .scenario2 c ∧
      table1Emission .scenario2 c < table1Emission .scenario1 c) ∧
    table1Trips .scenario3 .carrierA = table1Trips .scenario1 .carrierA + 1 ∧
    (∀ c : CaseStudyCarrier, table1AvgTripHour .scenario3 c < 11 / 2) := by
  refine ⟨fun c ↦ ?_, by decide, fun c ↦ ?_⟩
  · cases c <;> norm_num [table1Cost, table1Hours, table1Emission]
  · cases c <;> norm_num [table1AvgTripHour]

end CaseStudyTable1

end HyperconnectedLTL
