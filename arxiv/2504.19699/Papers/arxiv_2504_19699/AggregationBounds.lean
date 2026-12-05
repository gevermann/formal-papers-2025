module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Santosuosso, Sonja Wogrin, "Optimal
   Virtual Power Plant Investment Planning via Time Series Aggregation with Bounded Error",
   arXiv:2504.19699, https://arxiv.org/abs/2504.19699. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19699.Defs

import Papers.arxiv_2504_19699.FullScale
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Aggregation Bounds and Refinement Hierarchy for the VPP MILP Models

Formalization of Proposition 1, the optimal aggregated lower bound
`\hat{J}(\hat{z}^\star) \leq J(z^\star)`, cluster-refinement monotonicity along `P ≤ Q` with
extremal `⊥` and `⊤` bounds, `0 ≤ d^{ns}` counterparts, and exactness of the unconstrained-`d^{ns}`
relaxation under nonnegative capacity factors.

## Main declarations

- **Partition & clustering helpers**: `finpartition_sum_parts_eq_univ`,
  `finpartition_card_part_pos`, `finpartitionOfClusterMap`, `finpartitionOfClusterMap_def`,
  `finpartitionOfClusterMap_parts_eq`, `mem_finpartitionOfClusterMap_parts_iff`,
  `finpartitionOfClusterMapEquiv`, `mem_finpartitionOfClusterMapEquiv_iff`.
- **Proposition 1**: `proposition_one_feasible`, `aggObj_aggregateSchedule`, `proposition_one`.
- **Optimal lower bound**: `aggOptVal_le_fullScaleObj`, `aggObj_le_fullScaleObj_of_isMinOn`,
  `aggOptVal_le_fullScaleOptVal`.
- **Refinement hierarchy and extremal partitions**: `refineAggSchedule`, `refineAggSchedule_def`,
  `refineAggSchedule_cap`, `refineAggSchedule_built`, `refineAggSchedule_power`,
  `refineAggSchedule_unserved`, `refineAggSchedule_isAggFeasible`, `aggObj_refineAggSchedule`,
  `aggOptVal_le_of_le`, `aggOptVal_top_le`, `liftBotAggSchedule`, `liftBotAggSchedule_def`,
  `liftBotAggSchedule_cap`, `liftBotAggSchedule_built`, `liftBotAggSchedule_power`,
  `liftBotAggSchedule_unserved`, `liftBotAggSchedule_isFullScaleFeasible`,
  `fullScaleObj_liftBotAggSchedule`, `aggOptVal_bot_eq_fullScaleOptVal`.
- **Nonnegative unserved-demand variants**: `proposition_one_nonnegNs_feasible`,
  `proposition_one_nonnegNs`, `aggNonnegNsOptVal_le_fullScaleNonnegNsObj`,
  `aggNonnegNsOptVal_le_fullScaleNonnegNsOptVal`, `refineAggSchedule_isAggNonnegNsFeasible`,
  `aggNonnegNsOptVal_le_of_le`, `aggNonnegNsOptVal_top_le`,
  `aggNonnegNsOptVal_bot_eq_fullScaleNonnegNsOptVal`.
- **Unconstrained-`d^{ns}` exactness**: `aggOptVal_eq_fullScaleOptVal_of_nonneg`.

## Source correspondence

- Section 2.2–2.3, Proposition 1, Equations `(3a)`–`(3d)` and
  `(4)`–`(5c)`: `proposition_one_feasible`, `aggObj_aggregateSchedule`, `proposition_one`,
  `aggOptVal_le_fullScaleObj`, `aggObj_le_fullScaleObj_of_isMinOn`,
  `aggOptVal_le_fullScaleOptVal`, partition-refinement bounds (`aggOptVal_le_of_le`,
  `aggOptVal_top_le`, `aggOptVal_bot_eq_fullScaleOptVal`), and exactness of the
  unconstrained-`d^{ns}` model under `∀ g t, 0 ≤ F_{g,t}`
  (`aggOptVal_eq_fullScaleOptVal_of_nonneg`).
- Nonnegative unserved-demand extension (`0 ≤ d^{ns}`): under `∀ t, 0 ≤ D_t` (ensuring
  nonemptiness via zero dispatch), `aggNonnegNsOptVal_le_fullScaleNonnegNsOptVal` and
  `aggNonnegNsOptVal_le_of_le` preserve the full-scale lower bound and refinement hierarchy.

## Formalization Notes

None.
-/

@[expose] public section

namespace VppPlanning

/-! ### 1. Partition and clustering helpers -/

section PartitionHelpers

variable {T : Type*}

/-- Summing a function over the parts of a `Finpartition` of `Finset.univ` recovers the full sum
over `T`. -/
lemma finpartition_sum_parts_eq_univ [Fintype T] [DecidableEq T] {M : Type*} [AddCommMonoid M]
    (P : Finpartition (Finset.univ : Finset T)) (f : T → M) :
    (∑ k : P.parts, ∑ t ∈ k.1, f t) = ∑ t : T, f t := by
  rw [Finset.sum_coe_sort P.parts (fun k ↦ ∑ t ∈ k, f t)]
  have hBi : ∑ t ∈ P.parts.biUnion id, f t = ∑ k ∈ P.parts, ∑ t ∈ k, f t :=
    Finset.sum_biUnion P.disjoint
  rw [← hBi, P.biUnion_parts]

/-- Every cluster part of a `Finpartition` of `Finset.univ` has strictly positive real
cardinality. -/
lemma finpartition_card_part_pos [Fintype T] [DecidableEq T]
    (P : Finpartition (Finset.univ : Finset T)) (k : P.parts) :
    (0 : ℝ) < (k.1.card : ℝ) :=
  Nat.cast_pos.mpr (P.nonempty_of_mem_parts k.2).card_pos

/-- Constructs the `Finpartition` of `Finset.univ : Finset T` induced by the fibers of a
cluster-assignment map `cls : T → K`. -/
noncomputable def finpartitionOfClusterMap [Fintype T] [DecidableEq T] {K : Type*} (cls : T → K) :
    Finpartition (Finset.univ : Finset T) :=
  @Finpartition.ofSetoid T _ _ (Setoid.ker cls) (Classical.decRel _)

/-- Definitional characterization of `finpartitionOfClusterMap`. -/
lemma finpartitionOfClusterMap_def [Fintype T] [DecidableEq T] {K : Type*} (cls : T → K) :
    finpartitionOfClusterMap cls =
      @Finpartition.ofSetoid T _ _ (Setoid.ker cls) (Classical.decRel _) :=
  rfl

/-- Explicit description of the cluster parts of `finpartitionOfClusterMap cls` as nonempty
equality fibers. -/
lemma finpartitionOfClusterMap_parts_eq [Fintype T] [DecidableEq T] {K : Type*} [DecidableEq K]
    (cls : T → K) :
    (finpartitionOfClusterMap cls).parts =
      Finset.univ.image (fun a : T ↦ Finset.univ.filter fun b : T ↦ cls a = cls b) := by
  classical
  ext p
  simp only [finpartitionOfClusterMap_def, Finpartition.ofSetoid]
  rw [Finpartition.ofSetSetoid_parts]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    ext b
    simp
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    ext b
    simp

/-- Membership characterization for parts of `finpartitionOfClusterMap cls` without requiring
`DecidableEq K`. -/
lemma mem_finpartitionOfClusterMap_parts_iff [Fintype T] [DecidableEq T] {K : Type*}
    (cls : T → K) (p : Finset T) :
    p ∈ (finpartitionOfClusterMap cls).parts ↔ ∃ a : T, ∀ b : T, b ∈ p ↔ cls a = cls b := by
  classical
  rw [finpartitionOfClusterMap_parts_eq]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, fun b ↦ by simp⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    ext b
    simpa using (ha b).symm

/-- Canonical equivalence between cluster labels `K` and parts of `finpartitionOfClusterMap cls`
when `cls : T → K` is surjective. -/
noncomputable def finpartitionOfClusterMapEquiv [Fintype T] [DecidableEq T] {K : Type*}
    (cls : T → K) (hSurj : Function.Surjective cls) :
    K ≃ (finpartitionOfClusterMap cls).parts where
  toFun k :=
    ⟨(finpartitionOfClusterMap cls).part (Classical.choose (hSurj k)),
      (Finpartition.part_mem (finpartitionOfClusterMap cls)).2 (Finset.mem_univ _)⟩
  invFun p :=
    cls (Classical.choose ((finpartitionOfClusterMap cls).nonempty_of_mem_parts p.2))
  left_inv k := by
    let t₀ := Classical.choose (hSurj k)
    have ht₀ : cls t₀ = k := Classical.choose_spec (hSurj k)
    let p₀ : (finpartitionOfClusterMap cls).parts :=
      ⟨(finpartitionOfClusterMap cls).part t₀,
        (Finpartition.part_mem (finpartitionOfClusterMap cls)).2 (Finset.mem_univ _)⟩
    have hMem :
        Classical.choose ((finpartitionOfClusterMap cls).nonempty_of_mem_parts p₀.2) ∈ p₀.1 :=
      Classical.choose_spec ((finpartitionOfClusterMap cls).nonempty_of_mem_parts p₀.2)
    have hRel : (Setoid.ker cls) t₀
        (Classical.choose ((finpartitionOfClusterMap cls).nonempty_of_mem_parts p₀.2)) := by
      have hPart : Classical.choose ((finpartitionOfClusterMap cls).nonempty_of_mem_parts p₀.2) ∈
          (@Finpartition.ofSetoid T _ _ (Setoid.ker cls) (Classical.decRel _)).part t₀ :=
        hMem
      exact (@Finpartition.mem_part_ofSetoid_iff_rel T _ t₀ _ (Setoid.ker cls)
        (Classical.decRel _) _).mp hPart
    change cls (Classical.choose ((finpartitionOfClusterMap cls).nonempty_of_mem_parts p₀.2)) = k
    rw [← ht₀]
    exact hRel.symm
  right_inv p := by
    let t₁ := Classical.choose ((finpartitionOfClusterMap cls).nonempty_of_mem_parts p.2)
    have ht₁ : t₁ ∈ p.1 :=
      Classical.choose_spec ((finpartitionOfClusterMap cls).nonempty_of_mem_parts p.2)
    let t₀ := Classical.choose (hSurj (cls t₁))
    have ht₀ : cls t₀ = cls t₁ := Classical.choose_spec (hSurj (cls t₁))
    ext1
    change (finpartitionOfClusterMap cls).part t₀ = p.1
    have hMem : t₁ ∈ (finpartitionOfClusterMap cls).part t₀ := by
      rw [finpartitionOfClusterMap_def]
      exact (@Finpartition.mem_part_ofSetoid_iff_rel T _ t₀ _ (Setoid.ker cls)
        (Classical.decRel _) t₁).mpr ht₀
    exact (finpartitionOfClusterMap cls).eq_of_mem_parts
      ((Finpartition.part_mem (finpartitionOfClusterMap cls)).2 (Finset.mem_univ _)) p.2 hMem ht₁

/-- Under `finpartitionOfClusterMapEquiv cls hSurj`, the cluster part indexed by `k : K` consists
precisely of the periods `t` with `cls t = k`. -/
lemma mem_finpartitionOfClusterMapEquiv_iff [Fintype T] [DecidableEq T] {K : Type*}
    (cls : T → K) (hSurj : Function.Surjective cls) (k : K) (t : T) :
    t ∈ (finpartitionOfClusterMapEquiv cls hSurj k).1 ↔ cls t = k := by
  let t₀ := Classical.choose (hSurj k)
  have ht₀ : cls t₀ = k := Classical.choose_spec (hSurj k)
  change t ∈ (finpartitionOfClusterMap cls).part t₀ ↔ cls t = k
  rw [finpartitionOfClusterMap_def]
  have hRel : t ∈ (@Finpartition.ofSetoid T _ _ (Setoid.ker cls) (Classical.decRel _)).part t₀ ↔
      cls t₀ = cls t :=
    @Finpartition.mem_part_ofSetoid_iff_rel T _ t₀ _ (Setoid.ker cls) (Classical.decRel _) t
  rw [hRel, ht₀, eq_comm]

end PartitionHelpers

/-! ### 2. Proposition 1 and optimal lower bound -/

section PropositionOne

variable {G T : Type*} [Fintype G] [Fintype T] [DecidableEq T]

/-- Proposition 1 (feasibility): cluster-averaging `(3a)`–`(3d)` maps every feasible full-scale
schedule `z` to a feasible aggregated schedule `aggregateSchedule (P := P) z`, with no extra
assumptions. -/
theorem proposition_one_feasible (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) {z : VppSchedule G T}
    (hz : IsFullScaleFeasible inst z) :
    IsAggFeasible inst P (aggregateSchedule (P := P) z) := by
  obtain ⟨hBal, hPow, hInv⟩ := (isFullScaleFeasible_iff).mp hz
  rw [isAggFeasible_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro k
    simp only [aggregateSchedule_power, aggregateSchedule_unserved, aggDemand_apply]
    have hGen : (∑ g : G, (∑ t ∈ k.1, z.power g t) / (k.1.card : ℝ) * inst.delta) =
        (∑ t ∈ k.1, ∑ g : G, z.power g t * inst.delta) / (k.1.card : ℝ) := by
      have hTerm : ∀ g : G,
          (∑ t ∈ k.1, z.power g t) / (k.1.card : ℝ) * inst.delta =
            (∑ t ∈ k.1, z.power g t * inst.delta) / (k.1.card : ℝ) := by
        intro g
        rw [div_mul_eq_mul_div, Finset.sum_mul]
      simp_rw [hTerm, ← Finset.sum_div]
      rw [Finset.sum_comm]
    rw [hGen, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ hBal t
  · intro g k
    simp only [aggregateSchedule_power, aggregateSchedule_cap, aggCapFactor_apply]
    refine ⟨div_nonneg (Finset.sum_nonneg fun t _ ↦ (hPow g t).1) (Nat.cast_nonneg _), ?_⟩
    rw [mul_div_assoc', Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ ↦ ?_) (Nat.cast_nonneg _)
    rw [mul_comm]
    exact (hPow g t).2
  · simpa only [isInvFeasible_iff, FirstStageInv.ofSchedule_cap, FirstStageInv.ofSchedule_built,
      aggregateSchedule_cap, aggregateSchedule_built] using hInv

/-- Proposition 1 (objective invariance): for every schedule `z : VppSchedule G T`,
`\hat{J}(\hat{z}) = J(z)`. -/
theorem aggObj_aggregateSchedule (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) (z : VppSchedule G T) :
    aggObj inst P (aggregateSchedule (P := P) z) = fullScaleObj inst z := by
  rw [aggObj_apply, fullScaleObj_apply, aggregateSchedule_cap]
  congr 1
  have hPart : ∀ k : P.parts,
      (k.1.card : ℝ) *
          ((∑ g : G, inst.opCost g * (aggregateSchedule (P := P) z).power g k * inst.delta) +
            inst.nsCost * (aggregateSchedule (P := P) z).unserved k) =
        ∑ t ∈ k.1, ((∑ g : G, inst.opCost g * z.power g t * inst.delta) +
          inst.nsCost * z.unserved t) := by
    intro k
    have hkNe : (k.1.card : ℝ) ≠ 0 := (finpartition_card_part_pos P k).ne'
    simp only [aggregateSchedule_power, aggregateSchedule_unserved]
    have hGen : (k.1.card : ℝ) *
        (∑ g : G, inst.opCost g * ((∑ t ∈ k.1, z.power g t) / (k.1.card : ℝ)) * inst.delta) =
        ∑ t ∈ k.1, ∑ g : G, inst.opCost g * z.power g t * inst.delta := by
      rw [Finset.mul_sum]
      have hTerm : ∀ g : G,
          (k.1.card : ℝ) *
              (inst.opCost g * ((∑ t ∈ k.1, z.power g t) / (k.1.card : ℝ)) * inst.delta) =
            ∑ t ∈ k.1, inst.opCost g * z.power g t * inst.delta := by
        intro g
        have hCancel : (k.1.card : ℝ) *
            (inst.opCost g * ((∑ t ∈ k.1, z.power g t) / (k.1.card : ℝ)) * inst.delta) =
            inst.opCost g * (∑ t ∈ k.1, z.power g t) * inst.delta := by
          field_simp [hkNe]
        rw [hCancel, Finset.mul_sum, Finset.sum_mul]
      simp_rw [hTerm]
      rw [Finset.sum_comm]
    have hNs : (k.1.card : ℝ) * (inst.nsCost * ((∑ t ∈ k.1, z.unserved t) / (k.1.card : ℝ))) =
        ∑ t ∈ k.1, inst.nsCost * z.unserved t := by
      have hCancel : (k.1.card : ℝ) *
          (inst.nsCost * ((∑ t ∈ k.1, z.unserved t) / (k.1.card : ℝ))) =
          inst.nsCost * ∑ t ∈ k.1, z.unserved t := by
        field_simp [hkNe]
      rw [hCancel, Finset.mul_sum]
    rw [mul_add, hGen, hNs, ← Finset.sum_add_distrib]
  simp_rw [hPart]
  exact finpartition_sum_parts_eq_univ P _

/-- Proposition 1: for any feasible full-scale schedule `z`, its
cluster-aggregated schedule `\hat{z} = aggregateSchedule z` is feasible in `(5)` and achieves the
exact same objective `\hat{J}(\hat{z}) = J(z)`. -/
theorem proposition_one (inst : VppInstance G T) (P : Finpartition (Finset.univ : Finset T))
    {z : VppSchedule G T} (hz : IsFullScaleFeasible inst z) :
    IsAggFeasible inst P (aggregateSchedule (P := P) z) ∧
      aggObj inst P (aggregateSchedule (P := P) z) = fullScaleObj inst z :=
  ⟨proposition_one_feasible inst P hz, aggObj_aggregateSchedule inst P z⟩

/-- The aggregated optimal value bounds every feasible full-scale objective value from below. -/
theorem aggOptVal_le_fullScaleObj (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) {z : VppSchedule G T}
    (hz : z ∈ fullScaleFeasibleSet inst) :
    aggOptVal inst P ≤ fullScaleObj inst z := by
  rw [mem_fullScaleFeasibleSet_iff] at hz
  rw [← aggObj_aggregateSchedule inst P z]
  exact aggOptVal_le inst P (proposition_one_feasible inst P hz)

/-- Any global minimizer `\hat{z}^\star` of the aggregated model `(5)` satisfies
`\hat{J}(\hat{z}^\star) \leq J(z)` for every feasible full-scale schedule `z`. -/
theorem aggObj_le_fullScaleObj_of_isMinOn (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) {zHatStar : VppSchedule G P.parts}
    (hMin : IsMinOn (aggObj inst P) (aggFeasibleSet inst P) zHatStar)
    {z : VppSchedule G T} (hz : z ∈ fullScaleFeasibleSet inst) :
    aggObj inst P zHatStar ≤ fullScaleObj inst z := by
  rw [mem_fullScaleFeasibleSet_iff] at hz
  have hAggMem : aggregateSchedule (P := P) z ∈ aggFeasibleSet inst P :=
    proposition_one_feasible inst P hz
  calc
    aggObj inst P zHatStar ≤ aggObj inst P (aggregateSchedule (P := P) z) := hMin hAggMem
    _ = fullScaleObj inst z := aggObj_aggregateSchedule inst P z

/-- Unconditional lower-bound inequality `\hat{J}^* \leq J^*` between the aggregated and
full-scale optimal objective values. -/
theorem aggOptVal_le_fullScaleOptVal (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) :
    aggOptVal inst P ≤ fullScaleOptVal inst :=
  le_fullScaleOptVal inst fun _ hz ↦ aggOptVal_le_fullScaleObj inst P hz

end PropositionOne

/-! ### 3. Refinement hierarchy (`P ≤ Q`) and extremal partitions (`⊥`, `⊤`) -/

section RefinementHierarchy

variable {G T : Type*} [Fintype T] [DecidableEq T]

/-- Coarsens an aggregated schedule `zHat` over `P.parts` to an aggregated schedule over `Q.parts`
by cardinality-weighted averaging over all sub-clusters `p ∈ P.parts` with `p ⊆ q`. -/
noncomputable def refineAggSchedule (P Q : Finpartition (Finset.univ : Finset T))
    (zHat : VppSchedule G P.parts) : VppSchedule G Q.parts where
  cap := zHat.cap
  built := zHat.built
  power g q :=
    (∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
      (p.1.card : ℝ) * zHat.power g p) / (q.1.card : ℝ)
  unserved q :=
    (∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
      (p.1.card : ℝ) * zHat.unserved p) / (q.1.card : ℝ)

lemma refineAggSchedule_def (P Q : Finpartition (Finset.univ : Finset T))
    (zHat : VppSchedule G P.parts) :
    refineAggSchedule P Q zHat =
      ⟨zHat.cap, zHat.built,
        fun g q ↦
          (∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
            (p.1.card : ℝ) * zHat.power g p) / (q.1.card : ℝ),
        fun q ↦
          (∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
            (p.1.card : ℝ) * zHat.unserved p) / (q.1.card : ℝ)⟩ :=
  rfl

@[simp, grind =] lemma refineAggSchedule_cap (P Q : Finpartition (Finset.univ : Finset T))
    (zHat : VppSchedule G P.parts) : (refineAggSchedule P Q zHat).cap = zHat.cap := rfl

@[simp, grind =] lemma refineAggSchedule_built (P Q : Finpartition (Finset.univ : Finset T))
    (zHat : VppSchedule G P.parts) : (refineAggSchedule P Q zHat).built = zHat.built := rfl

@[simp, grind =] lemma refineAggSchedule_power (P Q : Finpartition (Finset.univ : Finset T))
    (zHat : VppSchedule G P.parts) (g : G) (q : Q.parts) :
    (refineAggSchedule P Q zHat).power g q =
      (∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
        (p.1.card : ℝ) * zHat.power g p) / (q.1.card : ℝ) := rfl

@[simp, grind =] lemma refineAggSchedule_unserved (P Q : Finpartition (Finset.univ : Finset T))
    (zHat : VppSchedule G P.parts) (q : Q.parts) :
    (refineAggSchedule P Q zHat).unserved q =
      (∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
        (p.1.card : ℝ) * zHat.unserved p) / (q.1.card : ℝ) := rfl

private lemma subParts_disjoint (P Q : Finpartition (Finset.univ : Finset T)) :
    ∀ q₁ ∈ (Finset.univ : Finset Q.parts), ∀ q₂ ∈ (Finset.univ : Finset Q.parts), q₁ ≠ q₂ →
      Disjoint (P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q₁.1))
        (P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q₂.1)) := by
  intro q₁ _ q₂ _ hne
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hp₁ hp₂
  obtain ⟨t, ht⟩ := P.nonempty_of_mem_parts p.2
  have hq : q₁.1 = q₂.1 := Q.eq_of_mem_parts q₁.2 q₂.2 (hp₁ ht) (hp₂ ht)
  exact hne (Subtype.ext hq)

private lemma subParts_biUnion (P Q : Finpartition (Finset.univ : Finset T)) (hPQ : P ≤ Q) :
    (Finset.univ : Finset Q.parts).biUnion
      (fun q : Q.parts ↦ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1)) =
      P.parts.attach := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, Finset.mem_attach,
    true_and, iff_true]
  obtain ⟨q, hq, hpq⟩ := hPQ p.2
  exact ⟨⟨q, hq⟩, hpq⟩

private lemma sum_subParts_eq_sum_parts {M : Type*} [AddCommMonoid M]
    (P Q : Finpartition (Finset.univ : Finset T)) (hPQ : P ≤ Q) (f : P.parts → M) :
    (∑ q : Q.parts, ∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1), f p) =
      ∑ p : P.parts, f p := by
  have hBi : ∑ p ∈ (Finset.univ : Finset Q.parts).biUnion
      (fun q : Q.parts ↦ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1)), f p =
      ∑ q : Q.parts, ∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1), f p :=
    Finset.sum_biUnion (subParts_disjoint P Q)
  rw [← hBi, subParts_biUnion P Q hPQ, ← Finset.univ_eq_attach]

private lemma subParts_biUnion_part (P Q : Finpartition (Finset.univ : Finset T)) (hPQ : P ≤ Q)
    (q : Q.parts) :
    (P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1)).biUnion Subtype.val = q.1 := by
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨p, _, hpq, htp⟩
    exact hpq htp
  · intro htq
    obtain ⟨p, hp, htp⟩ := P.exists_mem (Finset.mem_univ t)
    obtain ⟨q', hq', hpq'⟩ := hPQ hp
    have hEq : q' = q.1 := Q.eq_of_mem_parts hq' q.2 (hpq' htp) htq
    exact ⟨p, hp, hEq ▸ hpq', htp⟩

private lemma sum_subParts_sum_eq {M : Type*} [AddCommMonoid M]
    (P Q : Finpartition (Finset.univ : Finset T)) (hPQ : P ≤ Q)
    (q : Q.parts) (f : T → M) :
    (∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1), ∑ t ∈ p.1, f t) =
      ∑ t ∈ q.1, f t := by
  have hDisj : ∀ p₁ ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
      ∀ p₂ ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
      p₁ ≠ p₂ → Disjoint p₁.1 p₂.1 := by
    intro p₁ _ p₂ _ hne
    exact P.disjoint p₁.2 p₂.2 (fun h ↦ hne (Subtype.ext h))
  have hBi : ∑ t ∈ (P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1)).biUnion Subtype.val, f t =
      ∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1), ∑ t ∈ p.1, f t :=
    Finset.sum_biUnion hDisj
  rw [← hBi, subParts_biUnion_part P Q hPQ q]

/-- If `P ≤ Q`, then `refineAggSchedule P Q` preserves aggregated feasibility `(5)`. -/
theorem refineAggSchedule_isAggFeasible [Fintype G] (inst : VppInstance G T)
    {P Q : Finpartition (Finset.univ : Finset T)} (hPQ : P ≤ Q)
    {zHat : VppSchedule G P.parts} (hz : IsAggFeasible inst P zHat) :
    IsAggFeasible inst Q (refineAggSchedule P Q zHat) := by
  obtain ⟨hBal, hPow, hInv⟩ := (isAggFeasible_iff).mp hz
  rw [isAggFeasible_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro q
    simp only [refineAggSchedule_power, refineAggSchedule_unserved, aggDemand_apply]
    have hGen : (∑ g : G, (∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
        (p.1.card : ℝ) * zHat.power g p) / (q.1.card : ℝ) * inst.delta) =
        (∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
          (p.1.card : ℝ) * ∑ g : G, zHat.power g p * inst.delta) / (q.1.card : ℝ) := by
      have hTerm : ∀ g : G,
          (∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
              (p.1.card : ℝ) * zHat.power g p) / (q.1.card : ℝ) * inst.delta =
            (∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
              (p.1.card : ℝ) * (zHat.power g p * inst.delta)) / (q.1.card : ℝ) := by
        intro g
        rw [div_mul_eq_mul_div, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        ring
      simp_rw [hTerm, ← Finset.sum_div]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hGen, ← add_div, ← Finset.sum_add_distrib]
    congr 1
    have hPart : ∀ p : P.parts,
        (p.1.card : ℝ) * (∑ g : G, zHat.power g p * inst.delta) + (p.1.card : ℝ) * zHat.unserved p =
          ∑ t ∈ p.1, inst.demand t := by
      intro p
      have hpNe : (p.1.card : ℝ) ≠ 0 := (finpartition_card_part_pos P p).ne'
      rw [← mul_add, hBal p, aggDemand_apply, mul_div_cancel₀ _ hpNe]
    rw [Finset.sum_congr rfl fun p _ ↦ hPart p]
    exact sum_subParts_sum_eq P Q hPQ q inst.demand
  · intro g q
    simp only [refineAggSchedule_power, refineAggSchedule_cap, aggCapFactor_apply]
    refine ⟨div_nonneg (Finset.sum_nonneg fun p _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hPow g p).1) (Nat.cast_nonneg _), ?_⟩
    rw [mul_div_assoc', Finset.mul_sum]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hLe : ∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
        (p.1.card : ℝ) * zHat.power g p ≤
        ∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
          (p.1.card : ℝ) * (zHat.cap g * aggCapFactor inst g p.1) :=
      Finset.sum_le_sum fun p _ ↦
        mul_le_mul_of_nonneg_left (hPow g p).2 (Nat.cast_nonneg _)
    refine hLe.trans_eq ?_
    have hTerm : ∀ p : P.parts,
        (p.1.card : ℝ) * (zHat.cap g * aggCapFactor inst g p.1) =
          zHat.cap g * ∑ t ∈ p.1, inst.capFactor g t := by
      intro p
      have hpNe : (p.1.card : ℝ) ≠ 0 := (finpartition_card_part_pos P p).ne'
      rw [aggCapFactor_apply, mul_left_comm, mul_div_cancel₀ _ hpNe]
    simp_rw [hTerm, ← Finset.mul_sum]
    congr 1
    exact sum_subParts_sum_eq P Q hPQ q (inst.capFactor g)
  · simpa only [isInvFeasible_iff, FirstStageInv.ofSchedule_cap, FirstStageInv.ofSchedule_built,
      refineAggSchedule_cap, refineAggSchedule_built] using hInv

/-- If `P ≤ Q`, then `refineAggSchedule P Q` preserves the aggregated objective value. -/
theorem aggObj_refineAggSchedule [Fintype G] (inst : VppInstance G T)
    {P Q : Finpartition (Finset.univ : Finset T)} (hPQ : P ≤ Q)
    (zHat : VppSchedule G P.parts) :
    aggObj inst Q (refineAggSchedule P Q zHat) = aggObj inst P zHat := by
  rw [aggObj_apply, aggObj_apply, refineAggSchedule_cap]
  congr 1
  have hQ : ∀ q : Q.parts,
      (q.1.card : ℝ) *
          ((∑ g : G, inst.opCost g * (refineAggSchedule P Q zHat).power g q * inst.delta) +
            inst.nsCost * (refineAggSchedule P Q zHat).unserved q) =
        ∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
          (p.1.card : ℝ) *
            ((∑ g : G, inst.opCost g * zHat.power g p * inst.delta) +
              inst.nsCost * zHat.unserved p) := by
    intro q
    have hqNe : (q.1.card : ℝ) ≠ 0 := (finpartition_card_part_pos Q q).ne'
    simp only [refineAggSchedule_power, refineAggSchedule_unserved]
    have hGen : (q.1.card : ℝ) *
        (∑ g : G, inst.opCost g *
            ((∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
              (p.1.card : ℝ) * zHat.power g p) / (q.1.card : ℝ)) * inst.delta) =
        ∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
          (p.1.card : ℝ) * ∑ g : G, inst.opCost g * zHat.power g p * inst.delta := by
      rw [Finset.mul_sum]
      have hTerm : ∀ g : G,
          (q.1.card : ℝ) * (inst.opCost g *
              ((∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
                (p.1.card : ℝ) * zHat.power g p) / (q.1.card : ℝ)) * inst.delta) =
            ∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
              (p.1.card : ℝ) * (inst.opCost g * zHat.power g p * inst.delta) := by
        intro g
        have hCancel : (q.1.card : ℝ) * (inst.opCost g *
              ((∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
                (p.1.card : ℝ) * zHat.power g p) / (q.1.card : ℝ)) * inst.delta) =
            inst.opCost g *
              (∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
                (p.1.card : ℝ) * zHat.power g p) * inst.delta := by
          field_simp [hqNe]
        rw [hCancel, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        ring
      simp_rw [hTerm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
    have hNs : (q.1.card : ℝ) * (inst.nsCost *
          ((∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
            (p.1.card : ℝ) * zHat.unserved p) / (q.1.card : ℝ))) =
        ∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
          (p.1.card : ℝ) * (inst.nsCost * zHat.unserved p) := by
      have hCancel : (q.1.card : ℝ) * (inst.nsCost *
            ((∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
              (p.1.card : ℝ) * zHat.unserved p) / (q.1.card : ℝ))) =
          inst.nsCost *
            ∑ p ∈ P.parts.attach.filter (fun p : P.parts ↦ p.1 ⊆ q.1),
              (p.1.card : ℝ) * zHat.unserved p := by
        field_simp [hqNe]
      rw [hCancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [mul_add, hGen, hNs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  simp_rw [hQ]
  exact sum_subParts_eq_sum_parts P Q hPQ _

/-- Partition refinement monotonicity: if `P ≤ Q` (`P` refines `Q`), then
`aggOptVal inst Q ≤ aggOptVal inst P`. -/
theorem aggOptVal_le_of_le [Fintype G] (inst : VppInstance G T)
    {P Q : Finpartition (Finset.univ : Finset T)} (hPQ : P ≤ Q) :
    aggOptVal inst Q ≤ aggOptVal inst P := by
  refine le_aggOptVal inst P fun zHat hz ↦ ?_
  rw [mem_aggFeasibleSet_iff] at hz
  rw [← aggObj_refineAggSchedule inst hPQ zHat]
  exact aggOptVal_le inst Q (refineAggSchedule_isAggFeasible inst hPQ hz)

/-- The coarsest single-cluster partition `⊤` bounds every partition's aggregated optimal value
from below. -/
theorem aggOptVal_top_le [Fintype G] (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) :
    aggOptVal inst ⊤ ≤ aggOptVal inst P :=
  aggOptVal_le_of_le inst le_top

/-- Lifts a schedule over the discrete singleton partition `⊥` to a full-scale schedule over `T`
by evaluating at each singleton part `{t}`. -/
noncomputable def liftBotAggSchedule
    (zHat : VppSchedule G (⊥ : Finpartition (Finset.univ : Finset T)).parts) :
    VppSchedule G T where
  cap := zHat.cap
  built := zHat.built
  power g t := zHat.power g ⟨{t}, Finpartition.mem_bot_iff.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩
  unserved t := zHat.unserved ⟨{t}, Finpartition.mem_bot_iff.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩

lemma liftBotAggSchedule_def
    (zHat : VppSchedule G (⊥ : Finpartition (Finset.univ : Finset T)).parts) :
    liftBotAggSchedule zHat =
      ⟨zHat.cap, zHat.built,
        fun g t ↦ zHat.power g ⟨{t}, Finpartition.mem_bot_iff.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩,
        fun t ↦ zHat.unserved ⟨{t}, Finpartition.mem_bot_iff.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩⟩ :=
  rfl

@[simp, grind =] lemma liftBotAggSchedule_cap
    (zHat : VppSchedule G (⊥ : Finpartition (Finset.univ : Finset T)).parts) :
    (liftBotAggSchedule zHat).cap = zHat.cap := rfl

@[simp, grind =] lemma liftBotAggSchedule_built
    (zHat : VppSchedule G (⊥ : Finpartition (Finset.univ : Finset T)).parts) :
    (liftBotAggSchedule zHat).built = zHat.built := rfl

@[simp, grind =] lemma liftBotAggSchedule_power
    (zHat : VppSchedule G (⊥ : Finpartition (Finset.univ : Finset T)).parts) (g : G) (t : T) :
    (liftBotAggSchedule zHat).power g t =
      zHat.power g ⟨{t}, Finpartition.mem_bot_iff.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩ := rfl

@[simp, grind =] lemma liftBotAggSchedule_unserved
    (zHat : VppSchedule G (⊥ : Finpartition (Finset.univ : Finset T)).parts) (t : T) :
    (liftBotAggSchedule zHat).unserved t =
      zHat.unserved ⟨{t}, Finpartition.mem_bot_iff.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩ := rfl

private noncomputable def botPartEquiv :
    T ≃ (⊥ : Finpartition (Finset.univ : Finset T)).parts where
  toFun t := ⟨{t}, Finpartition.mem_bot_iff.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩
  invFun k := Classical.choose (Finpartition.mem_bot_iff.mp k.2)
  left_inv t := by
    let k : (⊥ : Finpartition (Finset.univ : Finset T)).parts :=
      ⟨{t}, Finpartition.mem_bot_iff.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩
    exact Finset.singleton_injective (Classical.choose_spec (Finpartition.mem_bot_iff.mp k.2)).2
  right_inv k := by
    ext1
    exact (Classical.choose_spec (Finpartition.mem_bot_iff.mp k.2)).2

/-- Lifting a `⊥`-aggregated feasible schedule recovers full-scale feasibility `(2)`. -/
theorem liftBotAggSchedule_isFullScaleFeasible [Fintype G] (inst : VppInstance G T)
    {zHat : VppSchedule G (⊥ : Finpartition (Finset.univ : Finset T)).parts}
    (hz : IsAggFeasible inst ⊥ zHat) :
    IsFullScaleFeasible inst (liftBotAggSchedule zHat) := by
  obtain ⟨hBal, hPow, hInv⟩ := (isAggFeasible_iff).mp hz
  rw [isFullScaleFeasible_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have hBalT := hBal ⟨{t}, Finpartition.mem_bot_iff.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩
    simpa [aggDemand_apply] using hBalT
  · intro g t
    have hPowT := hPow g ⟨{t}, Finpartition.mem_bot_iff.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩
    simpa [aggCapFactor_apply, mul_comm] using hPowT
  · simpa only [isInvFeasible_iff, FirstStageInv.ofSchedule_cap, FirstStageInv.ofSchedule_built,
      liftBotAggSchedule_cap, liftBotAggSchedule_built] using hInv

/-- Lifting a `⊥`-aggregated schedule preserves the objective value exactly. -/
theorem fullScaleObj_liftBotAggSchedule [Fintype G] (inst : VppInstance G T)
    (zHat : VppSchedule G (⊥ : Finpartition (Finset.univ : Finset T)).parts) :
    fullScaleObj inst (liftBotAggSchedule zHat) = aggObj inst ⊥ zHat := by
  rw [fullScaleObj_apply, aggObj_apply, liftBotAggSchedule_cap]
  congr 1
  refine Fintype.sum_equiv (botPartEquiv (T := T)) _ _ fun t ↦ ?_
  change (∑ g : G, inst.opCost g * (liftBotAggSchedule zHat).power g t * inst.delta) +
      inst.nsCost * (liftBotAggSchedule zHat).unserved t =
    (({t} : Finset T).card : ℝ) *
      ((∑ g : G, inst.opCost g * zHat.power g (botPartEquiv t) * inst.delta) +
        inst.nsCost * zHat.unserved (botPartEquiv t))
  simp [botPartEquiv]

/-- The finest singleton partition `⊥` achieves exact equality with the full-scale optimal
objective value: `aggOptVal inst ⊥ = fullScaleOptVal inst`. -/
theorem aggOptVal_bot_eq_fullScaleOptVal [Fintype G] (inst : VppInstance G T) :
    aggOptVal inst ⊥ = fullScaleOptVal inst := by
  refine le_antisymm (aggOptVal_le_fullScaleOptVal inst ⊥) ?_
  refine le_aggOptVal inst ⊥ fun zHat hz ↦ ?_
  rw [mem_aggFeasibleSet_iff] at hz
  rw [← fullScaleObj_liftBotAggSchedule inst zHat]
  exact fullScaleOptVal_le inst (liftBotAggSchedule_isFullScaleFeasible inst hz)

end RefinementHierarchy

/-! ### 4. Nonnegative unserved-demand (`0 ≤ d^{ns}`) variants -/

section NonnegNsBounds

variable {G T : Type*} [Fintype G] [Fintype T] [DecidableEq T]

private lemma bddBelow_aggNonnegNsObj_image_uncond (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) :
    BddBelow (aggObj inst P '' aggNonnegNsFeasibleSet inst P) :=
  (bddBelow_aggObj_image inst P).mono (Set.image_mono fun _ hz ↦ hz.1)

omit [DecidableEq T] in
private lemma bddBelow_fullScaleNonnegNsObj_image_uncond (inst : VppInstance G T) :
    BddBelow (fullScaleObj inst '' fullScaleNonnegNsFeasibleSet inst) :=
  (bddBelow_fullScaleObj_image inst).mono (Set.image_mono fun _ hz ↦ hz.1)

/-- Proposition 1 (feasibility) with `0 ≤ d^{ns}`: cluster-averaging preserves
`IsFullScaleNonnegNsFeasible`. -/
theorem proposition_one_nonnegNs_feasible (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) {z : VppSchedule G T}
    (hz : IsFullScaleNonnegNsFeasible inst z) :
    IsAggNonnegNsFeasible inst P (aggregateSchedule (P := P) z) := by
  obtain ⟨hzFeas, hzNs⟩ := (isFullScaleNonnegNsFeasible_iff).mp hz
  rw [isAggNonnegNsFeasible_iff]
  refine ⟨proposition_one_feasible inst P hzFeas, fun k ↦ ?_⟩
  rw [aggregateSchedule_unserved]
  exact div_nonneg (Finset.sum_nonneg fun t _ ↦ hzNs t) (Nat.cast_nonneg _)

/-- Proposition 1 with `0 ≤ d^{ns}`: cluster-averaging maps every `0 ≤ d^{ns}`-feasible
full-scale schedule to a `0 ≤ \hat{d}^{ns}`-feasible aggregated schedule of identical cost. -/
theorem proposition_one_nonnegNs (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) {z : VppSchedule G T}
    (hz : IsFullScaleNonnegNsFeasible inst z) :
    IsAggNonnegNsFeasible inst P (aggregateSchedule (P := P) z) ∧
      aggObj inst P (aggregateSchedule (P := P) z) = fullScaleObj inst z :=
  ⟨proposition_one_nonnegNs_feasible inst P hz, aggObj_aggregateSchedule inst P z⟩

/-- Under `0 ≤ d^{ns}`, the aggregated optimal value bounds every feasible full-scale objective
from below. -/
theorem aggNonnegNsOptVal_le_fullScaleNonnegNsObj (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) {z : VppSchedule G T}
    (hz : z ∈ fullScaleNonnegNsFeasibleSet inst) :
    aggNonnegNsOptVal inst P ≤ fullScaleObj inst z := by
  rw [mem_fullScaleNonnegNsFeasibleSet_iff] at hz
  rw [← aggObj_aggregateSchedule inst P z, aggNonnegNsOptVal_apply]
  exact csInf_le (bddBelow_aggNonnegNsObj_image_uncond inst P)
    ⟨aggregateSchedule (P := P) z, proposition_one_nonnegNs_feasible inst P hz, rfl⟩

/-- Under nonnegative demand `∀ t, 0 ≤ D_t`, the `0 ≤ d^{ns}` aggregated optimal value bounds the
`0 ≤ d^{ns}` full-scale optimal value from below. -/
theorem aggNonnegNsOptVal_le_fullScaleNonnegNsOptVal (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) (hDem : ∀ t : T, 0 ≤ inst.demand t) :
    aggNonnegNsOptVal inst P ≤ fullScaleNonnegNsOptVal inst := by
  rw [fullScaleNonnegNsOptVal_apply]
  exact le_csInf ((fullScaleNonnegNsFeasibleSet_nonempty inst hDem).image _)
    (by rintro _ ⟨z, hz, rfl⟩; exact aggNonnegNsOptVal_le_fullScaleNonnegNsObj inst P hz)

/-- If `P ≤ Q`, then `refineAggSchedule P Q` preserves `0 ≤ \hat{d}^{ns}`-feasibility. -/
theorem refineAggSchedule_isAggNonnegNsFeasible (inst : VppInstance G T)
    {P Q : Finpartition (Finset.univ : Finset T)} (hPQ : P ≤ Q)
    {zHat : VppSchedule G P.parts} (hz : IsAggNonnegNsFeasible inst P zHat) :
    IsAggNonnegNsFeasible inst Q (refineAggSchedule P Q zHat) := by
  obtain ⟨hzFeas, hzNs⟩ := (isAggNonnegNsFeasible_iff).mp hz
  rw [isAggNonnegNsFeasible_iff]
  refine ⟨refineAggSchedule_isAggFeasible inst hPQ hzFeas, fun q ↦ ?_⟩
  rw [refineAggSchedule_unserved]
  exact div_nonneg (Finset.sum_nonneg fun p _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hzNs p)) (Nat.cast_nonneg _)

/-- Under nonnegative demand `∀ t, 0 ≤ D_t`, the `0 ≤ d^{ns}` aggregated optimal value is
antitone with respect to partition refinement `P ≤ Q`. -/
theorem aggNonnegNsOptVal_le_of_le (inst : VppInstance G T)
    {P Q : Finpartition (Finset.univ : Finset T)} (hPQ : P ≤ Q)
    (hDem : ∀ t : T, 0 ≤ inst.demand t) :
    aggNonnegNsOptVal inst Q ≤ aggNonnegNsOptVal inst P := by
  rw [aggNonnegNsOptVal_apply]
  refine le_csInf ((aggNonnegNsFeasibleSet_nonempty inst P hDem).image _) ?_
  rintro _ ⟨zHat, hz, rfl⟩
  rw [mem_aggNonnegNsFeasibleSet_iff] at hz
  rw [← aggObj_refineAggSchedule inst hPQ zHat]
  exact aggNonnegNsOptVal_le inst Q hDem (refineAggSchedule_isAggNonnegNsFeasible inst hPQ hz)

/-- Under nonnegative demand `∀ t, 0 ≤ D_t`, the coarsest partition `⊤` bounds every
partition's `0 ≤ d^{ns}` aggregated optimal value from below. -/
theorem aggNonnegNsOptVal_top_le (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) (hDem : ∀ t : T, 0 ≤ inst.demand t) :
    aggNonnegNsOptVal inst ⊤ ≤ aggNonnegNsOptVal inst P :=
  aggNonnegNsOptVal_le_of_le inst le_top hDem

/-- Under `0 ≤ d^{ns}`, the finest singleton partition `⊥` achieves exact equality with the
`0 ≤ d^{ns}` full-scale optimal value. -/
theorem aggNonnegNsOptVal_bot_eq_fullScaleNonnegNsOptVal (inst : VppInstance G T) :
    aggNonnegNsOptVal inst ⊥ = fullScaleNonnegNsOptVal inst := by
  have hImgEq : aggObj inst ⊥ '' aggNonnegNsFeasibleSet inst ⊥ =
      fullScaleObj inst '' fullScaleNonnegNsFeasibleSet inst := by
    ext y
    constructor
    · rintro ⟨zHat, hz, rfl⟩
      rw [mem_aggNonnegNsFeasibleSet_iff, isAggNonnegNsFeasible_iff] at hz
      refine ⟨liftBotAggSchedule zHat, ?_, fullScaleObj_liftBotAggSchedule inst zHat⟩
      rw [mem_fullScaleNonnegNsFeasibleSet_iff, isFullScaleNonnegNsFeasible_iff]
      refine ⟨liftBotAggSchedule_isFullScaleFeasible inst hz.1, fun t ↦ ?_⟩
      rw [liftBotAggSchedule_unserved]
      exact hz.2 _
    · rintro ⟨z, hz, rfl⟩
      rw [mem_fullScaleNonnegNsFeasibleSet_iff] at hz
      exact ⟨aggregateSchedule (P := ⊥) z,
        proposition_one_nonnegNs_feasible inst ⊥ hz,
        aggObj_aggregateSchedule inst ⊥ z⟩
  rw [aggNonnegNsOptVal_apply, fullScaleNonnegNsOptVal_apply, hImgEq]

end NonnegNsBounds

/-! ### 5. Exactness of the literal unconstrained-`d^{ns}` model -/

section UnconstrainedExactness

variable {G T : Type*} [Fintype G] [Fintype T] [DecidableEq T]

private noncomputable def disaggUnconstrainedSchedule (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) (zHat : VppSchedule G P.parts) :
    VppSchedule G T where
  cap := zHat.cap
  built := zHat.built
  power g t :=
    let k : P.parts := ⟨P.part t, (Finpartition.part_mem P).2 (Finset.mem_univ t)⟩
    ((k.1.card : ℝ) * zHat.power g k / ∑ s ∈ k.1, inst.capFactor g s) * inst.capFactor g t
  unserved t :=
    let k : P.parts := ⟨P.part t, (Finpartition.part_mem P).2 (Finset.mem_univ t)⟩
    let p : G → ℝ := fun g ↦
      ((k.1.card : ℝ) * zHat.power g k / ∑ s ∈ k.1, inst.capFactor g s) * inst.capFactor g t
    inst.demand t - ∑ g : G, p g * inst.delta

private lemma disaggUnconstrainedSchedule_isFullScaleFeasible (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) (hF : ∀ g t, 0 ≤ inst.capFactor g t)
    {zHat : VppSchedule G P.parts} (hz : IsAggFeasible inst P zHat) :
    IsFullScaleFeasible inst (disaggUnconstrainedSchedule inst P zHat) := by
  obtain ⟨_, hPow, hInv⟩ := (isAggFeasible_iff).mp hz
  rw [isFullScaleFeasible_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro t
    dsimp [disaggUnconstrainedSchedule]
    ring
  · intro g t
    let k : P.parts := ⟨P.part t, (Finpartition.part_mem P).2 (Finset.mem_univ t)⟩
    have hPowK := hPow g k
    have hkPos : (0 : ℝ) < (k.1.card : ℝ) := finpartition_card_part_pos P k
    have hSumNonneg : 0 ≤ ∑ s ∈ k.1, inst.capFactor g s :=
      Finset.sum_nonneg fun s _ ↦ hF g s
    have hNonneg : 0 ≤ (disaggUnconstrainedSchedule inst P zHat).power g t := by
      dsimp [disaggUnconstrainedSchedule]
      exact mul_nonneg (div_nonneg (mul_nonneg hkPos.le hPowK.1) hSumNonneg) (hF g t)
    refine ⟨hNonneg, ?_⟩
    rcases eq_or_lt_of_le hSumNonneg with hZero | hPos
    · have hFtZero : inst.capFactor g t = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hF g s).mp hZero.symm t
          (P.mem_part (Finset.mem_univ t))
      dsimp [disaggUnconstrainedSchedule]
      rw [hFtZero, mul_zero, zero_mul]
    · have hLeCap :
          (k.1.card : ℝ) * zHat.power g k / ∑ s ∈ k.1, inst.capFactor g s ≤ zHat.cap g := by
        rw [div_le_iff₀ hPos]
        have hUb := mul_le_mul_of_nonneg_left hPowK.2 hkPos.le
        rw [aggCapFactor_apply] at hUb
        have hMul : (k.1.card : ℝ) *
            (zHat.cap g * ((∑ s ∈ k.1, inst.capFactor g s) / (k.1.card : ℝ))) =
            zHat.cap g * ∑ s ∈ k.1, inst.capFactor g s := by
          field_simp [hkPos.ne']
        linarith
      dsimp [disaggUnconstrainedSchedule]
      rw [mul_comm (inst.capFactor g t)]
      exact mul_le_mul_of_nonneg_right hLeCap (hF g t)
  · dsimp [disaggUnconstrainedSchedule]
    simpa only [isInvFeasible_iff, FirstStageInv.ofSchedule_cap, FirstStageInv.ofSchedule_built]
      using hInv

private lemma aggregateSchedule_disaggUnconstrainedSchedule (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) (hF : ∀ g t, 0 ≤ inst.capFactor g t)
    {zHat : VppSchedule G P.parts} (hz : IsAggFeasible inst P zHat) :
    aggregateSchedule (P := P) (disaggUnconstrainedSchedule inst P zHat) = zHat := by
  have hFeas : IsFullScaleFeasible inst (disaggUnconstrainedSchedule inst P zHat) :=
    disaggUnconstrainedSchedule_isFullScaleFeasible inst P hF hz
  have hAggFeas : IsAggFeasible inst P
      (aggregateSchedule (P := P) (disaggUnconstrainedSchedule inst P zHat)) :=
    proposition_one_feasible inst P hFeas
  have hBalAgg := (isAggFeasible_iff.mp hAggFeas).1
  have hBalHat := (isAggFeasible_iff.mp hz).1
  have hPowHat := (isAggFeasible_iff.mp hz).2.1
  have hPowEq : ∀ g : G, ∀ k : P.parts,
      (aggregateSchedule (P := P) (disaggUnconstrainedSchedule inst P zHat)).power g k =
        zHat.power g k := by
    intro g k
    rw [aggregateSchedule_power]
    have hkPos : (0 : ℝ) < (k.1.card : ℝ) := finpartition_card_part_pos P k
    have hEqPart : ∀ t ∈ k.1,
        (disaggUnconstrainedSchedule inst P zHat).power g t =
          ((k.1.card : ℝ) * zHat.power g k / ∑ s ∈ k.1, inst.capFactor g s) *
            inst.capFactor g t := by
      intro t ht
      have hPartVal : P.part t = k.1 := P.part_eq_of_mem k.2 ht
      have hPart : (⟨P.part t, (Finpartition.part_mem P).2 (Finset.mem_univ t)⟩ : P.parts) = k :=
        Subtype.ext hPartVal
      dsimp [disaggUnconstrainedSchedule]
      rw [hPart]
      simp_rw [hPartVal]
    rw [Finset.sum_congr rfl hEqPart, ← Finset.mul_sum]
    have hSumNonneg : 0 ≤ ∑ s ∈ k.1, inst.capFactor g s := Finset.sum_nonneg fun s _ ↦ hF g s
    rcases eq_or_lt_of_le hSumNonneg with hZero | hPos
    · have hAggZero : aggCapFactor inst g k.1 = 0 := by
        rw [aggCapFactor_apply, ← hZero, zero_div]
      have hPowZero : zHat.power g k = 0 := by
        have hUb := (hPowHat g k).2
        rw [hAggZero, mul_zero] at hUb
        exact le_antisymm hUb (hPowHat g k).1
      rw [← hZero, hPowZero]
      simp
    · rw [div_mul_cancel₀ _ hPos.ne', mul_div_cancel_left₀ _ hkPos.ne']
  apply VppSchedule.ext
  · rfl
  · rfl
  · funext g k
    exact hPowEq g k
  · funext k
    have h1 := hBalAgg k
    have h2 := hBalHat k
    simp_rw [hPowEq] at h1
    linarith

/-- Exactness of the unconstrained-`d^{ns}` aggregated model `(5)` relative to `(2)`: whenever
all capacity factors `F_{g,t}` are nonnegative, `aggOptVal inst P = fullScaleOptVal inst` holds
for every partition `P` of `Finset.univ`. -/
theorem aggOptVal_eq_fullScaleOptVal_of_nonneg (inst : VppInstance G T)
    (P : Finpartition (Finset.univ : Finset T)) (hF : ∀ g t, 0 ≤ inst.capFactor g t) :
    aggOptVal inst P = fullScaleOptVal inst := by
  refine le_antisymm (aggOptVal_le_fullScaleOptVal inst P) ?_
  refine le_aggOptVal inst P fun zHat hz ↦ ?_
  rw [mem_aggFeasibleSet_iff] at hz
  have hFeas := disaggUnconstrainedSchedule_isFullScaleFeasible inst P hF hz
  have hObj : fullScaleObj inst (disaggUnconstrainedSchedule inst P zHat) = aggObj inst P zHat := by
    rw [← aggObj_aggregateSchedule inst P (disaggUnconstrainedSchedule inst P zHat),
      aggregateSchedule_disaggUnconstrainedSchedule inst P hF hz]
  rw [← hObj]
  exact fullScaleOptVal_le inst hFeas

end UnconstrainedExactness

end VppPlanning
