/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugo Rosolia, Marc Bataillou Almagro, George
   Iosifidis, Martin Gross, Georgios Paschos, "Speed-Aware Network Design: A Parametric
   Optimization Approach", arXiv:2506.20216, https://arxiv.org/abs/2506.20216v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_20216/README.md.
-/

public import Papers.arxiv_2506_20216.ParametricMILP
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Origin Ranking, Algorithm 1 (`Z̃_d`), Approximate Coverage, and Approximate MILP

Formalization of Section 4.3 (`\label{sec:app}`, Algorithm 1 `\label{algo:unique_item_app}`,
`\eqref{eq:interpGV_app}`) and Section 5.1–5.2 of Rosolia et al.
(`arXiv:2506.20216v1`):
1. **Origin ranking**: `originSetVec`, `individualCoverage`, `IsOriginRanking`, `originRanking`,
   and `topOrigins` (`\mathcal{T}_d(m)`).
2. **Algorithm 1**: `heuristicH0`, `heuristicH1`, `heuristicH2`, `heuristicH3`, `approxVertexSet`
   (`\tilde{\mathcal{Z}}_d`), `sum_card_heuristics`, `card_approxVertexSet_le`,
   `heuristicH1_inter_heuristicH3`, `card_approxVertexSet_eq_sub_one`, and
   `approxVertexSet_eq_hypercubeVertexSet_of_ge`.
3. **Approximate coverage and MILP**: `approxBoolSet`, `approxParamCoverage`
   (`\eqref{eq:interpGV_app}`), `IsFeasibleApproxMILP`, `objApproxMILP`, `optValApproxMILP`,
   `IsOptimalApproxMILP`, equivalence with `Z̃_d`-restricted `P₂`, optimal-value bounds and subset
   monotonicity, and global optimum attainment (`exists_isOptimalApproxMILP_of_allHaveLongPath`).
4. **Section 4.3 witnesses**: `exists_topOrigins_suboptimal_joint_coverage` and
   `algo1_illustrative_example_fin5_kappa2`.

## Formalization Notes
In Section 4.3 (`sec4-solution.tex`, lines 118, 127, 137), `2^κ + 3(n_O - κ)` equals the sum
`|H_0| + |H_1| + |H_2| + |H_3|` (`sum_card_heuristics`) and upper-bounds `|Z̃_d|`
(`card_approxVertexSet_le`), whereas for `1 ≤ κ < n_O` the vector `1_{T_d(κ + 1)}` lies in
`H_1 ∩ H_3` (`heuristicH1_inter_heuristicH3`), so `|Z̃_d| = 2^κ + 3(n_O - κ) - 1`
(`card_approxVertexSet_eq_sub_one`, `algo1_illustrative_example_fin5_kappa2`).
-/

@[expose] public section

open BigOperators Finset TauCeti
open Optimization.ConcaveClosure PaperLib.Optimization.PseudoBoolean

namespace Papers.arxiv_2506_20216

/-! ### 1. Origin Set Indicator and Individual Coverage Ranking -/

/-- Binary indicator vector `1_S ∈ {0, 1}^O` of a finite subset `S : Finset O`. -/
def originSetVec {O : Type*} [DecidableEq O] (S : Finset O) : O → ℝ :=
  hypercubeVertex (fun o ↦ decide (o ∈ S))
lemma originSetVec_def {O : Type*} [DecidableEq O] (S : Finset O) :
    originSetVec S = hypercubeVertex (fun o ↦ decide (o ∈ S)) := rfl
@[simp, grind =] lemma originSetVec_apply {O : Type*} [DecidableEq O] (S : Finset O) (o : O) :
    originSetVec S o = if o ∈ S then 1 else 0 := by
  rw [originSetVec_def, hypercubeVertex_apply]; simp
/-- Distinct finite subsets determine distinct binary indicator vectors. -/
theorem originSetVec_injective {O : Type*} [DecidableEq O] :
    Function.Injective (originSetVec (O := O)) := by
  intro S₁ S₂ h; ext o; have ho := congrFun h o
  by_cases h1 : o ∈ S₁ <;> by_cases h2 : o ∈ S₂ <;> simp_all
/-- The indicator vector of the empty subset is `0`. -/
@[simp] theorem originSetVec_empty {O : Type*} [DecidableEq O] : originSetVec (∅ : Finset O) = 0 :=
  by ext o; simp
private lemma originSetVec_univ {O : Type*} [Fintype O] [DecidableEq O] :
    originSetVec (Finset.univ : Finset O) = fun _ ↦ (1 : ℝ) := by ext o; simp
/-- Every subset indicator vector `originSetVec S` belongs to `hypercubeVertexSet O`. -/
theorem originSetVec_mem_hypercubeVertexSet {O : Type*} [Fintype O] [DecidableEq O]
    (S : Finset O) : originSetVec S ∈ hypercubeVertexSet O :=
  (mem_hypercubeVertexSet_iff O _).mpr ⟨fun o ↦ decide (o ∈ S), rfl⟩

section TopOrigins
variable {O : Type*} [Fintype O] (σ : Fin (Fintype.card O) ≃ O)

/-- Set `T_d(m) ⊆ O` of the top `m` origins under an origin ranking `σ : Fin n_O ≃ O`. -/
def topOrigins (m : ℕ) : Finset O :=
  (Finset.univ.filter fun j : Fin (Fintype.card O) ↦ j.1 < m).map σ.toEmbedding
/-- Membership in `topOrigins σ m` holds iff the rank `(σ.symm o).1` is strictly below `m`. -/
@[simp, grind =] theorem mem_topOrigins_iff (m : ℕ) (o : O) :
    o ∈ topOrigins σ m ↔ (σ.symm o).1 < m := by
  rw [topOrigins, Finset.mem_map]
  exact ⟨by rintro ⟨j, hj, rfl⟩; simpa using (Finset.mem_filter.mp hj).2,
    fun ho ↦ ⟨σ.symm o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, σ.apply_symm_apply o⟩⟩
/-- For `m ≤ |O|`, `topOrigins σ m` has cardinality `m`. -/
theorem card_topOrigins {m : ℕ} (hm : m ≤ Fintype.card O) : (topOrigins σ m).card = m := by
  rw [topOrigins, Finset.card_map]
  exact (Finset.card_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) fun k _ ↦
    ⟨⟨k.1, k.2.trans_le hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩).trans
    (Finset.card_fin m)
/-- At `m = 0`, `topOrigins σ 0` is empty. -/
@[simp] theorem topOrigins_zero : topOrigins σ 0 = ∅ := by ext o; simp
/-- Whenever `|O| ≤ m`, `topOrigins σ m` contains all origins `Finset.univ`. -/
theorem topOrigins_of_card_le {m : ℕ} (hm : Fintype.card O ≤ m) : topOrigins σ m = Finset.univ := by
  ext o; simp [(σ.symm o).2.trans_le hm]
/-- Prefix monotonicity of `topOrigins`: `m₁ ≤ m₂ → topOrigins σ m₁ ⊆ topOrigins σ m₂`. -/
theorem topOrigins_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : topOrigins σ m₁ ⊆ topOrigins σ m₂ :=
  fun o ho ↦ by rw [mem_topOrigins_iff] at ho ⊢; exact ho.trans_le h
/-- The `j`-th ranked origin `σ j` does not belong to `topOrigins σ j.1`. -/
theorem apply_notMem_topOrigins (j : Fin (Fintype.card O)) : σ j ∉ topOrigins σ j.1 := by
  rw [mem_topOrigins_iff, Equiv.symm_apply_apply]; exact Nat.lt_irrefl j.1
/-- Extending `topOrigins σ j.1` to `j.1 + 1` inserts `σ j`. -/
theorem topOrigins_succ [DecidableEq O] (j : Fin (Fintype.card O)) :
    topOrigins σ (j.1 + 1) = insert (σ j) (topOrigins σ j.1) := by
  ext o; simp only [mem_topOrigins_iff, Finset.mem_insert, Nat.lt_succ_iff, le_iff_lt_or_eq]
  exact ⟨fun h ↦ h.elim Or.inr fun heq ↦
      Or.inl ((σ.apply_symm_apply o).symm.trans (congrArg σ (Fin.ext heq))),
    fun h ↦ h.elim (fun heq ↦ heq ▸ Or.inr (congrArg Fin.val (σ.symm_apply_apply j))) Or.inl⟩
end TopOrigins

section NetworkRanking
variable {V : Type*} {Hom : V → V → Type*}
  [Fintype V] [DecidableEq V] [∀ u v, Fintype (Hom u v)] [∀ u v, DecidableEq (Hom u v)]
  {N : TransportNetwork V Hom} {K : Type*} [Fintype K] [DecidableEq K]
  {Item : Type*} [Fintype Item] [DecidableEq Item]

/-- On `↥N.origins`, `originSetVec {o}` agrees with `originUnitVec o`. -/
@[simp] theorem originSetVec_singleton (o : ↥N.origins) :
    originSetVec ({o} : Finset ↥N.origins) = originUnitVec o := by ext o'; simp
/-- Evaluating `coverageFun D inv d` at `originSetVec S` yields `|⋃_{o ∈ O_d ∩ S} U_o|`. -/
theorem coverageFun_originSetVec (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (d : V) (S : Finset ↥N.origins) :
    coverageFun D inv d (originSetVec S) = (uniqueItemCount inv (originsFor D d ∩ S) : ℝ) := by
  rw [originSetVec_def, coverageFun_hypercubeVertex, coverageBool_def]
  apply congrArg Nat.cast; apply congrArg (uniqueItemCount inv); ext o; simp
/-- Individual coverage `I_d(1_o)` at destination `d` when only origin `o` uses a short path. -/
noncomputable def individualCoverage (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (d : V) (o : ↥N.origins) : ℝ := coverageFun D inv d (originUnitVec o)
lemma individualCoverage_def (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (d : V) (o : ↥N.origins) :
    individualCoverage D inv d o = coverageFun D inv d (originUnitVec o) := rfl
/-- Explicit evaluation of `individualCoverage`: `|U_o|` if `o ∈ originsFor D d` and `0` else. -/
@[simp] theorem individualCoverage_eq (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (d : V) (o : ↥N.origins) : individualCoverage D inv d o =
      if o ∈ originsFor D d then ((inv.stock o).card : ℝ) else 0 :=
  coverageFun_singleton D inv d o
/-- Predicate that `σ` ranks origins in nonincreasing order of `individualCoverage D inv d`. -/
def IsOriginRanking (D : CommodityDemand N K) (inv : OriginInventory N Item) (d : V)
    (σ : Fin (Fintype.card ↥N.origins) ≃ ↥N.origins) : Prop :=
  Antitone (fun j ↦ individualCoverage D inv d (σ j))
@[simp, grind =] lemma isOriginRanking_iff (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (d : V) (σ : Fin (Fintype.card ↥N.origins) ≃ ↥N.origins) :
    IsOriginRanking D inv d σ ↔ Antitone (fun j ↦ individualCoverage D inv d (σ j)) := Iff.rfl
/-- Canonical origin ranking sorting origins in nonincreasing order of `individualCoverage`. -/
noncomputable def originRanking (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (d : V) : Fin (Fintype.card ↥N.origins) ≃ ↥N.origins :=
  let e := (Fintype.equivFin ↥N.origins).symm
  (Tuple.sortDesc fun j ↦ individualCoverage D inv d (e j)).trans e
/-- The canonical `originRanking` satisfies `IsOriginRanking`. -/
theorem isOriginRanking_originRanking (D : CommodityDemand N K) (inv : OriginInventory N Item)
    (d : V) : IsOriginRanking D inv d (originRanking D inv d) :=
  Tuple.antitone_sortDesc (fun j ↦ individualCoverage D inv d ((Fintype.equivFin _).symm j))
/-- Under `IsOriginRanking`, origins in `topOrigins σ κ` dominate those outside it. -/
theorem individualCoverage_le_of_mem_topOrigins {D : CommodityDemand N K}
    {inv : OriginInventory N Item} {d : V} {σ : Fin (Fintype.card ↥N.origins) ≃ ↥N.origins}
    (hσ : IsOriginRanking D inv d σ) {κ : ℕ} {o o' : ↥N.origins}
    (ho : o ∈ topOrigins σ κ) (ho' : o' ∉ topOrigins σ κ) :
    individualCoverage D inv d o' ≤ individualCoverage D inv d o := by
  rw [mem_topOrigins_iff] at ho ho'
  exact by simpa using hσ (Fin.le_def.mpr (by omega) : σ.symm o ≤ σ.symm o')
end NetworkRanking

/-! ### 2. Algorithm 1: Sets `H_0, H_1, H_2, H_3` and `Z̃_d` -/

section Algorithm1
variable {O : Type*} [Fintype O] [DecidableEq O]

/-- Family `H_0` of all `2^{|T|}` binary short/long combinations supported on `T`. -/
noncomputable def heuristicH0 (T : Finset O) : Finset (O → ℝ) := T.powerset.image originSetVec
/-- Family `H_1` setting all origins in `T` short and one remaining origin `o' ∉ T` short. -/
noncomputable def heuristicH1 (T : Finset O) : Finset (O → ℝ) :=
  Tᶜ.image fun o' ↦ originSetVec (insert o' T)
/-- Family `H_2` setting all origins in `T` long and one remaining origin `o' ∉ T` short. -/
noncomputable def heuristicH2 (T : Finset O) : Finset (O → ℝ) :=
  Tᶜ.image fun o' ↦ originSetVec {o'}

variable (σ : Fin (Fintype.card O) ≃ O)

/-- Family `H_3` of prefix indicator vectors `1_{T_d(i)}` for `i = κ + 1, ..., |O|`. -/
noncomputable def heuristicH3 (κ : ℕ) : Finset (O → ℝ) :=
  (Finset.Icc (κ + 1) (Fintype.card O)).image fun i ↦ originSetVec (topOrigins σ i)
/-- Combined subset `Z̃_d = H_0 ∪ H_1 ∪ H_2 ∪ H_3 ⊆ {0, 1}^O` of speed-variable assignments. -/
noncomputable def approxVertexSet (κ : ℕ) : Finset (O → ℝ) :=
  heuristicH0 (topOrigins σ κ) ∪ heuristicH1 (topOrigins σ κ) ∪
    heuristicH2 (topOrigins σ κ) ∪ heuristicH3 σ κ

/-- Cardinality of `heuristicH0 (topOrigins σ κ)` is `2 ^ κ` when `κ ≤ |O|`. -/
theorem card_heuristicH0 {κ : ℕ} (hκ : κ ≤ Fintype.card O) :
    (heuristicH0 (topOrigins σ κ)).card = 2 ^ κ := by
  rw [heuristicH0, Finset.card_image_of_injective _ originSetVec_injective,
    Finset.card_powerset, card_topOrigins σ hκ]
/-- Cardinality of `heuristicH1 (topOrigins σ κ)` is `|O| - κ` when `κ ≤ |O|`. -/
theorem card_heuristicH1 {κ : ℕ} (hκ : κ ≤ Fintype.card O) :
    (heuristicH1 (topOrigins σ κ)).card = Fintype.card O - κ := by
  rw [heuristicH1, Finset.card_image_of_injOn, Finset.card_compl, card_topOrigins σ hκ]
  exact fun o₁ ho₁ _ _ heq ↦ (Finset.mem_insert.mp ((originSetVec_injective heq) ▸
    Finset.mem_insert_self o₁ _)).resolve_right (Finset.mem_compl.mp ho₁)
/-- Cardinality of `heuristicH2 (topOrigins σ κ)` is `|O| - κ` when `κ ≤ |O|`. -/
theorem card_heuristicH2 {κ : ℕ} (hκ : κ ≤ Fintype.card O) :
    (heuristicH2 (topOrigins σ κ)).card = Fintype.card O - κ := by
  rw [heuristicH2, Finset.card_image_of_injective _
    (fun _ _ h ↦ Finset.singleton_injective (originSetVec_injective h)),
    Finset.card_compl, card_topOrigins σ hκ]
/-- Cardinality of `heuristicH3 σ κ` is `|O| - κ` when `κ ≤ |O|`. -/
theorem card_heuristicH3 {κ : ℕ} (hκ : κ ≤ Fintype.card O) :
    (heuristicH3 σ κ).card = Fintype.card O - κ := by
  rw [heuristicH3, Finset.card_image_of_injOn]
  · rw [Nat.card_Icc]; have := Nat.add_le_add_right hκ 1; omega
  · intro i₁ hi₁ i₂ hi₂ heq; have hcard := congrArg Finset.card (originSetVec_injective heq)
    rwa [card_topOrigins σ (Finset.mem_Icc.mp hi₁).2,
      card_topOrigins σ (Finset.mem_Icc.mp hi₂).2] at hcard
/-- The sum of the four heuristic family cardinalities equals `2 ^ κ + 3 * (|O| - κ)`. -/
theorem sum_card_heuristics {κ : ℕ} (hκ : κ ≤ Fintype.card O) :
    (heuristicH0 (topOrigins σ κ)).card + (heuristicH1 (topOrigins σ κ)).card +
      (heuristicH2 (topOrigins σ κ)).card + (heuristicH3 σ κ).card =
      2 ^ κ + 3 * (Fintype.card O - κ) := by
  rw [card_heuristicH0 σ hκ, card_heuristicH1 σ hκ, card_heuristicH2 σ hκ, card_heuristicH3 σ hκ]
  ring
/-- For `κ ≤ |O|`, `(approxVertexSet σ κ).card` is bounded above by `2 ^ κ + 3 * (|O| - κ)`. -/
theorem card_approxVertexSet_le {κ : ℕ} (hκ : κ ≤ Fintype.card O) :
    (approxVertexSet σ κ).card ≤ 2 ^ κ + 3 * (Fintype.card O - κ) := by
  rw [approxVertexSet, ← sum_card_heuristics σ hκ]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
/-- For `κ < |O|`, `H_1 ∩ H_3 = {originSetVec (topOrigins σ (κ + 1))}`. -/
theorem heuristicH1_inter_heuristicH3 {κ : ℕ} (hκ : κ < Fintype.card O) :
    heuristicH1 (topOrigins σ κ) ∩ heuristicH3 σ κ = {originSetVec (topOrigins σ (κ + 1))} := by
  ext z; simp only [Finset.mem_inter, heuristicH1, heuristicH3, Finset.mem_image,
    Finset.mem_compl, Finset.mem_Icc, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ h ▸ ⟨⟨σ ⟨κ, hκ⟩, apply_notMem_topOrigins σ ⟨κ, hκ⟩,
    congrArg originSetVec (topOrigins_succ σ ⟨κ, hκ⟩).symm⟩, ⟨κ + 1, ⟨le_rfl, hκ⟩, rfl⟩⟩⟩
  rintro ⟨⟨o', ho', rfl⟩, ⟨i, ⟨_, hi_hi⟩, hi_eq⟩⟩
  have hcard := congrArg Finset.card (originSetVec_injective hi_eq)
  rw [card_topOrigins σ hi_hi, Finset.card_insert_of_notMem ho',
    card_topOrigins σ hκ.le] at hcard
  subst hcard; exact hi_eq.symm
/-- For `1 ≤ κ < |O|`, `(approxVertexSet σ κ).card = 2 ^ κ + 3 * (|O| - κ) - 1`. -/
theorem card_approxVertexSet_eq_sub_one {κ : ℕ} (h1 : 1 ≤ κ) (hκ : κ < Fintype.card O) :
    (approxVertexSet σ κ).card = 2 ^ κ + 3 * (Fintype.card O - κ) - 1 := by
  have hTcard : (topOrigins σ κ).card = κ := card_topOrigins σ hκ.le
  have hrearr : approxVertexSet σ κ = heuristicH0 (topOrigins σ κ) ∪
      (heuristicH2 (topOrigins σ κ) ∪ (heuristicH1 (topOrigins σ κ) ∪ heuristicH3 σ κ)) := by
    ext z; simp only [approxVertexSet, Finset.mem_union]; tauto
  have h0_disj : Disjoint (heuristicH0 (topOrigins σ κ))
      (heuristicH2 (topOrigins σ κ) ∪ (heuristicH1 (topOrigins σ κ) ∪ heuristicH3 σ κ)) :=
    Finset.disjoint_left.mpr fun _ hz0 hz ↦ by
      obtain ⟨S, hST, rfl⟩ := by simpa [heuristicH0] using hz0
      simp only [Finset.mem_union, heuristicH1, heuristicH2, heuristicH3, Finset.mem_image,
        Finset.mem_compl, Finset.mem_Icc] at hz
      rcases hz with ⟨o', ho', h⟩ | ⟨o', ho', h⟩ | ⟨i, ⟨hi_lo, hi_hi⟩, h⟩
      · exact ho' (hST ((originSetVec_injective h) ▸ Finset.mem_singleton_self o'))
      · exact ho' (hST ((originSetVec_injective h) ▸ Finset.mem_insert_self o' _))
      · have hc := congrArg Finset.card (originSetVec_injective h)
        have hSle : S.card ≤ κ := hTcard ▸ Finset.card_le_card hST
        rw [card_topOrigins σ hi_hi] at hc; omega
  have h2_disj : Disjoint (heuristicH2 (topOrigins σ κ))
      (heuristicH1 (topOrigins σ κ) ∪ heuristicH3 σ κ) :=
    Finset.disjoint_left.mpr fun _ hz2 hz ↦ by
      obtain ⟨o₂, _, rfl⟩ := by simpa [heuristicH2] using hz2
      simp only [Finset.mem_union, heuristicH1, heuristicH3, Finset.mem_image, Finset.mem_compl,
        Finset.mem_Icc] at hz
      rcases hz with ⟨o₁, ho₁, h⟩ | ⟨i, ⟨hi_lo, hi_hi⟩, h⟩ <;>
        have hc := congrArg Finset.card (originSetVec_injective h)
      · rw [Finset.card_insert_of_notMem ho₁, hTcard, Finset.card_singleton] at hc; omega
      · rw [card_topOrigins σ hi_hi, Finset.card_singleton] at hc; omega
  have h13 := Finset.card_union_add_card_inter (heuristicH1 (topOrigins σ κ)) (heuristicH3 σ κ)
  rw [heuristicH1_inter_heuristicH3 σ hκ, Finset.card_singleton] at h13
  rw [hrearr, Finset.card_union_of_disjoint h0_disj, Finset.card_union_of_disjoint h2_disj]
  have hsum := sum_card_heuristics σ hκ.le; omega
/-- Every point in `approxVertexSet σ κ` is a binary hypercube vertex in `hypercubeVertexSet O`. -/
theorem approxVertexSet_subset_hypercubeVertexSet (κ : ℕ) :
    approxVertexSet σ κ ⊆ hypercubeVertexSet O := fun z hz ↦ by
  simp only [approxVertexSet, Finset.mem_union, heuristicH0, heuristicH1, heuristicH2,
    heuristicH3, Finset.mem_image] at hz
  rcases hz with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
    exact originSetVec_mem_hypercubeVertexSet _
/-- Every subset `S ⊆ topOrigins σ κ` has `originSetVec S ∈ approxVertexSet σ κ`. -/
theorem originSetVec_mem_approxVertexSet_of_subset (κ : ℕ) {S : Finset O}
    (hS : S ⊆ topOrigins σ κ) : originSetVec S ∈ approxVertexSet σ κ :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr hS, rfl⟩)))
/-- When `|O| ≤ κ`, `approxVertexSet σ κ` equals `hypercubeVertexSet O`. -/
theorem approxVertexSet_eq_hypercubeVertexSet_of_ge {κ : ℕ} (hκ : Fintype.card O ≤ κ) :
    approxVertexSet σ κ = hypercubeVertexSet O := by
  refine Subset.antisymm (approxVertexSet_subset_hypercubeVertexSet σ κ) fun z hz ↦ ?_
  obtain ⟨b, rfl⟩ := (mem_hypercubeVertexSet_iff O z).mp hz
  have hS : originSetVec (Finset.univ.filter fun o ↦ b o = true) = hypercubeVertex b := by
    ext o; rw [originSetVec_apply, hypercubeVertex_apply]; cases hbo : b o <;> simp [hbo]
  rw [← hS]; refine originSetVec_mem_approxVertexSet_of_subset σ κ ?_
  rw [topOrigins_of_card_le σ hκ]; exact Finset.subset_univ _
/-- The all-zeros vector `0` always belongs to `approxVertexSet σ κ`. -/
theorem zero_mem_approxVertexSet (κ : ℕ) : (0 : O → ℝ) ∈ approxVertexSet σ κ := by
  rw [← originSetVec_empty]; exact originSetVec_mem_approxVertexSet_of_subset σ κ (empty_subset _)
/-- The all-ones vector `fun _ ↦ 1` always belongs to `approxVertexSet σ κ`. -/
theorem one_mem_approxVertexSet (κ : ℕ) : (fun _ : O ↦ (1 : ℝ)) ∈ approxVertexSet σ κ := by
  rw [← originSetVec_univ]; by_cases hκ : Fintype.card O ≤ κ
  · rw [approxVertexSet_eq_hypercubeVertexSet_of_ge σ hκ]
    exact originSetVec_mem_hypercubeVertexSet Finset.univ
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Fintype.card O,
      Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
      congrArg originSetVec (topOrigins_of_card_le σ le_rfl)⟩)
/-- Every singleton indicator vector `originSetVec {o}` belongs to `approxVertexSet σ κ`. -/
theorem originSetVec_singleton_mem_approxVertexSet (κ : ℕ) (o : O) :
    originSetVec {o} ∈ approxVertexSet σ κ :=
  if ho : o ∈ topOrigins σ κ then
    originSetVec_mem_approxVertexSet_of_subset σ κ (Finset.singleton_subset_iff.mpr ho)
  else Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨o, Finset.mem_compl.mpr ho, rfl⟩))
end Algorithm1

/-! ### 3. Approximate Parametric Coverage (`\eqref{eq:interpGV_app}`) and Approximate MILP -/

section ApproxMILP

/-- Finite set of Boolean hypercube indices `b : O → Bool` with `hypercubeVertex b ∈ Z`. -/
noncomputable def approxBoolSet {O : Type*} [Fintype O] [DecidableEq O] (Z : Finset (O → ℝ)) :
    Finset (O → Bool) := Finset.univ.filter fun b ↦ hypercubeVertex b ∈ Z
@[simp, grind =] lemma mem_approxBoolSet_iff {O : Type*} [Fintype O] [DecidableEq O]
    {Z : Finset (O → ℝ)} {b : O → Bool} :
    b ∈ approxBoolSet Z ↔ hypercubeVertex b ∈ Z := by simp [approxBoolSet]

private lemma image_hypercubeVertex_approxBoolSet {O : Type*} [Fintype O] [DecidableEq O]
    {Z : Finset (O → ℝ)} (hZ : Z ⊆ hypercubeVertexSet O) :
    (hypercubeVertex (O := O)) '' (approxBoolSet Z : Set (O → Bool)) = (Z : Set (O → ℝ)) := by
  ext z; simp only [Set.mem_image, Finset.mem_coe, mem_approxBoolSet_iff]
  exact ⟨by rintro ⟨_, hb, rfl⟩; exact hb, fun hz ↦
    let ⟨b, hb⟩ := (mem_hypercubeVertexSet_iff O z).mp (hZ hz); ⟨b, hb ▸ hz, hb⟩⟩

private lemma concaveClosure_subtype_univ {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    {S : Finset ι} (hS : ∀ i, i ∈ S) (v : ι → E) (u : ι → ℝ) (z : E) :
    concaveClosure (fun x : ↥S ↦ v x.1) (fun x : ↥S ↦ u x.1) z = concaveClosure v u z := by
  let e : ↥S ≃ ι := ⟨Subtype.val, fun i ↦ ⟨i, hS i⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [concaveClosure_def, concaveClosure_def]; congr 1; ext val; constructor
  · rintro ⟨α, ⟨h0, h1, hz⟩, rfl⟩
    exact ⟨α ∘ e.symm, ⟨fun i ↦ h0 (e.symm i),
      (Fintype.sum_equiv e.symm _ α fun _ ↦ rfl).trans h1,
      (Fintype.sum_equiv e.symm (fun i ↦ α (e.symm i) • v i)
        (fun x : ↥S ↦ α x • v x.1) fun _ ↦ rfl).trans hz⟩,
      Fintype.sum_equiv e.symm (fun i ↦ α (e.symm i) * u i)
        (fun x : ↥S ↦ α x * u x.1) fun _ ↦ rfl⟩
  · rintro ⟨β, ⟨h0, h1, hz⟩, rfl⟩
    exact ⟨β ∘ e, ⟨fun x ↦ h0 x.1,
      (Fintype.sum_equiv e (fun x : ↥S ↦ β x.1) β fun _ ↦ rfl).trans h1,
      (Fintype.sum_equiv e (fun x : ↥S ↦ β x.1 • v x.1)
        (fun i ↦ β i • v i) fun _ ↦ rfl).trans hz⟩,
      Fintype.sum_equiv e (fun x : ↥S ↦ β x.1 * u x.1) (fun i ↦ β i * u i) fun _ ↦ rfl⟩

private lemma binary_simplexCombSet_approxBoolSet {O : Type*} [Fintype O] [DecidableEq O]
    {W : Finset (O → ℝ)} {w : O → ℝ} (hw : ∀ o, w o = 0 ∨ w o = 1) (α : ↥(approxBoolSet W) → ℝ) :
    α ∈ simplexCombSet (fun b : ↥(approxBoolSet W) ↦ hypercubeVertex b.1) w ↔
      ∃ hb : boolOfBinaryVec w ∈ approxBoolSet W, α = Pi.single ⟨boolOfBinaryVec w, hb⟩ 1 := by
  have hwv := hypercubeVertex_boolOfBinaryVec hw
  have hsing : ∀ j : ↥(approxBoolSet W),
      simplexCombSet (fun b : ↥(approxBoolSet W) ↦ hypercubeVertex b.1) (hypercubeVertex j.1) =
        {Pi.single j 1} := fun j ↦
    simplexCombSet_eq_singleton_of_notMem_convexHull _ j fun hmem ↦
      hypercubeVertex_notMem_convexHull_ne j.1
        (convexHull_mono (by rintro _ ⟨b', hne, rfl⟩; exact ⟨b'.1, mt Subtype.ext hne, rfl⟩) hmem)
  constructor
  · intro hα; have hch := (nonempty_simplexCombSet_iff _ w).mp ⟨α, hα⟩
    have himg : Set.range (fun b : ↥(approxBoolSet W) ↦ hypercubeVertex b.1) =
        (hypercubeVertex (O := O)) '' (approxBoolSet W : Set _) := by ext; simp
    rw [← hwv, himg, hypercubeVertex_mem_convexHull_image_iff] at hch
    let j : ↥(approxBoolSet W) := ⟨boolOfBinaryVec w, hch⟩
    have hmem : α ∈ simplexCombSet (fun b : ↥(approxBoolSet W) ↦ hypercubeVertex b.1)
        (hypercubeVertex j.1) := hwv.symm ▸ hα
    exact ⟨hch, by rwa [hsing j, Set.mem_singleton_iff] at hmem⟩
  · rintro ⟨hb, rfl⟩; let j : ↥(approxBoolSet W) := ⟨boolOfBinaryVec w, hb⟩
    have hmem : Pi.single j (1 : ℝ) ∈
        simplexCombSet (fun b : ↥(approxBoolSet W) ↦ hypercubeVertex b.1)
          (hypercubeVertex j.1) := by rw [hsing j, Set.mem_singleton_iff]
    rwa [show hypercubeVertex j.1 = w from hwv] at hmem

variable {V : Type*} {Hom : V → V → Type*}
  [Fintype V] [DecidableEq V] [∀ u v, Fintype (Hom u v)] [∀ u v, DecidableEq (Hom u v)]
  {N : TransportNetwork V Hom} {K : Type*} [Fintype K] [DecidableEq K]
  {Item : Type*} [Fintype Item] [DecidableEq Item]

section ApproxCoverage
variable (D : CommodityDemand N K) (inv : OriginInventory N Item) (d : V)

/-- Approximate parametric LP coverage function interpolating `coverageBool D inv d` over `Z`. -/
noncomputable def approxParamCoverage (Z : Finset (↥N.origins → ℝ)) (z : ↥N.origins → ℝ) : ℝ :=
  subsetHypercubeConcaveClosure (approxBoolSet Z) (coverageBool D inv d) z
/-- Concavity of `approxParamCoverage` on `convexHull ℝ Z` for `Z ⊆ hypercubeVertexSet`. -/
theorem concaveOn_approxParamCoverage {Z : Finset (↥N.origins → ℝ)}
    (hZ : Z ⊆ hypercubeVertexSet ↥N.origins) :
    ConcaveOn ℝ (convexHull ℝ (Z : Set (↥N.origins → ℝ))) (approxParamCoverage D inv d Z) := by
  rw [← image_hypercubeVertex_approxBoolSet hZ]
  exact concaveOn_subsetHypercubeConcaveClosure (approxBoolSet Z) (coverageBool D inv d)
/-- Exactness on sampled points `z ∈ Z` for `Z ⊆ hypercubeVertexSet ↥N.origins`. -/
theorem approxParamCoverage_exact_of_mem {Z : Finset (↥N.origins → ℝ)}
    (hZ : Z ⊆ hypercubeVertexSet ↥N.origins) {z : ↥N.origins → ℝ} (hz : z ∈ Z) :
    approxParamCoverage D inv d Z z = coverageFun D inv d z := by
  obtain ⟨b, rfl⟩ := (mem_hypercubeVertexSet_iff ↥N.origins z).mp (hZ hz)
  rw [approxParamCoverage, subsetHypercubeConcaveClosure_vertex (coverageBool D inv d)
    (mem_approxBoolSet_iff.mpr hz), coverageFun_hypercubeVertex]
/-- Exactness on all `2 ^ κ` combinations of the top `κ` origins `S ⊆ topOrigins σ κ`. -/
theorem approxParamCoverage_exact_of_subset_topOrigins
    (σ : Fin (Fintype.card ↥N.origins) ≃ ↥N.origins) (κ : ℕ)
    {S : Finset ↥N.origins} (hS : S ⊆ topOrigins σ κ) :
    approxParamCoverage D inv d (approxVertexSet σ κ) (originSetVec S) =
      coverageFun D inv d (originSetVec S) :=
  approxParamCoverage_exact_of_mem D inv d (approxVertexSet_subset_hypercubeVertexSet σ κ)
    (originSetVec_mem_approxVertexSet_of_subset σ κ hS)
/-- On `convexHull ℝ Z`, `approxParamCoverage D inv d Z` never exceeds `paramCoverage D inv d`. -/
theorem approxParamCoverage_le_paramCoverage {Z : Finset (↥N.origins → ℝ)}
    (hZ : Z ⊆ hypercubeVertexSet ↥N.origins) {z : ↥N.origins → ℝ}
    (hz : z ∈ convexHull ℝ (Z : Set (↥N.origins → ℝ))) :
    approxParamCoverage D inv d Z z ≤ paramCoverage D inv d z := by
  rw [approxParamCoverage, paramCoverage_def]; rw [← image_hypercubeVertex_approxBoolSet hZ] at hz
  exact subsetHypercubeConcaveClosure_le_hypercubeConcaveClosure _ (coverageBool D inv d) hz
/-- Enlarging `Z₁ ⊆ Z₂` inside `hypercubeVertexSet ↥N.origins` increases `approxParamCoverage`. -/
theorem approxParamCoverage_mono_subset {Z₁ Z₂ : Finset (↥N.origins → ℝ)}
    (hsub : Z₁ ⊆ Z₂) (hZ₂ : Z₂ ⊆ hypercubeVertexSet ↥N.origins) {z : ↥N.origins → ℝ}
    (hz : z ∈ convexHull ℝ (Z₁ : Set (↥N.origins → ℝ))) :
    approxParamCoverage D inv d Z₁ z ≤ approxParamCoverage D inv d Z₂ z := by
  rw [approxParamCoverage, approxParamCoverage, subsetHypercubeConcaveClosure_def,
    subsetHypercubeConcaveClosure_def]
  have hrange : Set.range (fun b : ↥(approxBoolSet Z₁) ↦ hypercubeVertex b.1) =
      (Z₁ : Set (↥N.origins → ℝ)) := by
    rw [← image_hypercubeVertex_approxBoolSet (hsub.trans hZ₂)]; ext x; simp
  rw [← hrange] at hz
  exact concaveClosure_mono_sub (fun b : ↥(approxBoolSet Z₁) ↦ hypercubeVertex b.1)
    (fun b : ↥(approxBoolSet Z₂) ↦ hypercubeVertex b.1)
    (fun b : ↥(approxBoolSet Z₁) ↦ coverageBool D inv d b.1)
    (fun b : ↥(approxBoolSet Z₂) ↦ coverageBool D inv d b.1)
    (fun b ↦ ⟨b.1, mem_approxBoolSet_iff.mpr (hsub (mem_approxBoolSet_iff.mp b.2))⟩)
    (fun _ ↦ rfl) (fun _ ↦ le_rfl) hz
/-- When `|O| ≤ κ`, `approxParamCoverage` on `approxVertexSet σ κ` equals `paramCoverage`. -/
theorem approxParamCoverage_eq_paramCoverage_of_ge
    (σ : Fin (Fintype.card ↥N.origins) ≃ ↥N.origins) {κ : ℕ}
    (hκ : Fintype.card ↥N.origins ≤ κ) (z : ↥N.origins → ℝ) :
    approxParamCoverage D inv d (approxVertexSet σ κ) z = paramCoverage D inv d z := by
  rw [approxVertexSet_eq_hypercubeVertexSet_of_ge σ hκ, approxParamCoverage, paramCoverage_def,
    subsetHypercubeConcaveClosure_def, hypercubeConcaveClosure_def]
  exact concaveClosure_subtype_univ
    (fun b ↦ mem_approxBoolSet_iff.mpr ((mem_hypercubeVertexSet_iff _ _).mpr ⟨b, rfl⟩)) _ _ z
end ApproxCoverage

/-- Feasibility predicate for the subset-restricted approximate MILP over `Z`. -/
def IsFeasibleApproxMILP (D : CommodityDemand N K) (Z : V → Finset (↥N.origins → ℝ))
    (x : ∀ k, D.PathId k → ℝ) (y : TauCeti.Assignment Hom ℕ) (z : V → ↥N.origins → ℝ)
    (α : ∀ d : V, ↥(approxBoolSet (Z d)) → ℝ) : Prop :=
  IsFeasibleP2 D x y z ∧ ∀ d ∈ N.destinations,
    α d ∈ simplexCombSet (fun b : ↥(approxBoolSet (Z d)) ↦ hypercubeVertex b.1) (z d)
@[simp, grind =] lemma isFeasibleApproxMILP_iff (D : CommodityDemand N K)
    (Z : V → Finset (↥N.origins → ℝ)) (x : ∀ k, D.PathId k → ℝ) (y : TauCeti.Assignment Hom ℕ)
    (z : V → ↥N.origins → ℝ) (α : ∀ d : V, ↥(approxBoolSet (Z d)) → ℝ) :
    IsFeasibleApproxMILP D Z x y z α ↔ IsFeasibleP2 D x y z ∧ ∀ d ∈ N.destinations,
      α d ∈ simplexCombSet (fun b : ↥(approxBoolSet (Z d)) ↦ hypercubeVertex b.1) (z d) := Iff.rfl

/-- Exact feasibility characterization: `(x, y, z)` extends to `IsFeasibleApproxMILP D Z x y z α`
iff `IsFeasibleP2 D x y z` and `z d ∈ Z d` for every destination `d ∈ N.destinations`. -/
theorem exists_isFeasibleApproxMILP_iff (D : CommodityDemand N K)
    (Z : V → Finset (↥N.origins → ℝ))
    (x : ∀ k, D.PathId k → ℝ) (y : TauCeti.Assignment Hom ℕ) (z : V → ↥N.origins → ℝ) :
    (∃ α, IsFeasibleApproxMILP D Z x y z α) ↔
      IsFeasibleP2 D x y z ∧ ∀ d ∈ N.destinations, z d ∈ Z d := by
  constructor
  · rintro ⟨α, hP2, hα⟩; refine ⟨hP2, fun d hd ↦ ?_⟩
    obtain ⟨hb, _⟩ := (binary_simplexCombSet_approxBoolSet (hP2.2.2.1 d hd) (α d)).mp (hα d hd)
    exact (hypercubeVertex_boolOfBinaryVec (hP2.2.2.1 d hd)) ▸ mem_approxBoolSet_iff.mp hb
  · rintro ⟨hP2, hz_mem⟩
    have hb : ∀ d ∈ N.destinations, boolOfBinaryVec (z d) ∈ approxBoolSet (Z d) := fun d hd ↦
      mem_approxBoolSet_iff.mpr ((hypercubeVertex_boolOfBinaryVec (hP2.2.2.1 d hd)).symm ▸
        hz_mem d hd)
    refine ⟨fun d ↦ if hd : d ∈ N.destinations then Pi.single ⟨boolOfBinaryVec (z d), hb d hd⟩ 1
      else 0, hP2, fun d hd ↦ ?_⟩
    dsimp only; simp only [hd, ↓reduceDIte, binary_simplexCombSet_approxBoolSet (hP2.2.2.1 d hd)]
    exact ⟨hb d hd, trivial⟩

section ApproxMILPProgram
variable (D : CommodityDemand N K) (inv : OriginInventory N Item)

/-- Objective function of the approximate MILP over sampled vertex subsets `Z`. -/
noncomputable def objApproxMILP (Z : V → Finset (↥N.origins → ℝ)) (γ : ℝ)
    (y : TauCeti.Assignment Hom ℕ) (α : ∀ d : V, ↥(approxBoolSet (Z d)) → ℝ) : ℝ :=
  truckDeploymentCost N y - γ * ∑ d ∈ N.destinations,
    ∑ b : ↥(approxBoolSet (Z d)), α d b * coverageFun D inv d (hypercubeVertex b.1)
/-- Optimal objective value of the approximate MILP over `Z`. -/
noncomputable def optValApproxMILP (Z : V → Finset (↥N.origins → ℝ)) (γ : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ x y z α, IsFeasibleApproxMILP D Z x y z α ∧ objApproxMILP D inv Z γ y α = val}
/-- Global optimality predicate for `(x, y, z, α)` in the approximate MILP over `Z`. -/
def IsOptimalApproxMILP (Z : V → Finset (↥N.origins → ℝ)) (γ : ℝ)
    (x : ∀ k, D.PathId k → ℝ) (y : TauCeti.Assignment Hom ℕ) (z : V → ↥N.origins → ℝ)
    (α : ∀ d : V, ↥(approxBoolSet (Z d)) → ℝ) : Prop :=
  IsFeasibleApproxMILP D Z x y z α ∧ ∀ x' y' z' α', IsFeasibleApproxMILP D Z x' y' z' α' →
    objApproxMILP D inv Z γ y α ≤ objApproxMILP D inv Z γ y' α'
@[simp, grind =] lemma isOptimalApproxMILP_iff (Z : V → Finset (↥N.origins → ℝ)) (γ : ℝ)
    (x : ∀ k, D.PathId k → ℝ) (y : TauCeti.Assignment Hom ℕ) (z : V → ↥N.origins → ℝ)
    (α : ∀ d : V, ↥(approxBoolSet (Z d)) → ℝ) :
    IsOptimalApproxMILP D inv Z γ x y z α ↔ IsFeasibleApproxMILP D Z x y z α ∧
      ∀ x' y' z' α', IsFeasibleApproxMILP D Z x' y' z' α' →
        objApproxMILP D inv Z γ y α ≤ objApproxMILP D inv Z γ y' α' := Iff.rfl

/-- Any feasible solution `(x, y, z, α)` of the approximate MILP satisfies `IsFeasibleP2`,
restricts `z d ∈ Z d` on destinations, has unique simplex weights, and matches `objP2`. -/
theorem isFeasibleP2_of_isFeasibleApproxMILP (Z : V → Finset (↥N.origins → ℝ)) (γ : ℝ)
    {x : ∀ k, D.PathId k → ℝ} {y : TauCeti.Assignment Hom ℕ}
    {z : V → ↥N.origins → ℝ} {α : ∀ d : V, ↥(approxBoolSet (Z d)) → ℝ}
    (h : IsFeasibleApproxMILP D Z x y z α) :
    IsFeasibleP2 D x y z ∧ (∀ d ∈ N.destinations, z d ∈ Z d) ∧
      (∀ d ∈ N.destinations, ∀ (hb : boolOfBinaryVec (z d) ∈ approxBoolSet (Z d)),
        α d = Pi.single ⟨boolOfBinaryVec (z d), hb⟩ 1) ∧
      objApproxMILP D inv Z γ y α = objP2 D inv γ y z := by
  have hz_mem := (exists_isFeasibleApproxMILP_iff D Z x y z).mp ⟨α, h⟩
  have hα_eq : ∀ d ∈ N.destinations, ∀ (hb : boolOfBinaryVec (z d) ∈ approxBoolSet (Z d)),
      α d = Pi.single ⟨boolOfBinaryVec (z d), hb⟩ 1 := fun d hd _ ↦
    ((binary_simplexCombSet_approxBoolSet (h.1.2.2.1 d hd) (α d)).mp (h.2 d hd)).choose_spec
  refine ⟨h.1, hz_mem.2, hα_eq, ?_⟩
  rw [objApproxMILP, objP2_def, totalCoverage_def]; congr 2
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨hb, heq⟩ := (binary_simplexCombSet_approxBoolSet (h.1.2.2.1 d hd) (α d)).mp (h.2 d hd)
  rw [heq, Finset.sum_eq_single ⟨boolOfBinaryVec (z d), hb⟩]
  · simp [hypercubeVertex_boolOfBinaryVec (h.1.2.2.1 d hd)]
  · intro b _ hbne; rw [Pi.single_eq_of_ne hbne, zero_mul]
  · intro hj; exact False.elim (hj (Finset.mem_univ _))

private lemma approxFeasibleObjSet_eq (Z : V → Finset (↥N.origins → ℝ)) (γ : ℝ) :
    {val : ℝ | ∃ x y z α, IsFeasibleApproxMILP D Z x y z α ∧ objApproxMILP D inv Z γ y α = val} =
      {val : ℝ | ∃ x y z, (IsFeasibleP2 D x y z ∧ ∀ d ∈ N.destinations, z d ∈ Z d) ∧
        objP2 D inv γ y z = val} := by
  ext val; constructor
  · rintro ⟨x, y, z, α, h, rfl⟩; have hp := isFeasibleP2_of_isFeasibleApproxMILP D inv Z γ h
    exact ⟨x, y, z, ⟨hp.1, hp.2.1⟩, hp.2.2.2.symm⟩
  · rintro ⟨x, y, z, h, rfl⟩; obtain ⟨α, hα⟩ := (exists_isFeasibleApproxMILP_iff D Z x y z).mpr h
    exact ⟨x, y, z, α, hα, (isFeasibleP2_of_isFeasibleApproxMILP D inv Z γ hα).2.2.2⟩

private lemma bddBelow_feasibleObjSetP2 (γ : ℝ) (hcost : ∀ u v (e : Hom u v), 0 ≤ N.truckCost e) :
    BddBelow {val : ℝ | ∃ x y z, IsFeasibleP2 D x y z ∧ objP2 D inv γ y z = val} := by
  refine ⟨-|γ| * ((N.destinations.card : ℝ) * (Fintype.card Item : ℝ)), ?_⟩
  rintro _ ⟨x, y, z, ⟨_, _, hzbin, _⟩, rfl⟩
  have htruck : 0 ≤ truckDeploymentCost N y :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦
      mul_nonneg (hcost u v e) (Nat.cast_nonneg _)
  have hcov0 : 0 ≤ totalCoverage D inv z := by
    rw [totalCoverage_def]; refine Finset.sum_nonneg fun d hd ↦ ?_
    rw [coverageFun_binary D inv d (hzbin d hd)]; exact Nat.cast_nonneg _
  have hcov_le : totalCoverage D inv z ≤ (N.destinations.card : ℝ) * (Fintype.card Item : ℝ) := by
    rw [totalCoverage_def]
    refine (Finset.sum_le_sum (g := fun _ ↦ (Fintype.card Item : ℝ)) fun d hd ↦ ?_).trans ?_
    · rw [coverageFun_binary D inv d (hzbin d hd), uniqueItemCount_def]
      exact_mod_cast Finset.card_le_univ _
    · rw [Finset.sum_const, nsmul_eq_mul]
  have hmul := (mul_le_mul_of_nonneg_right (le_abs_self γ) hcov0).trans
    (mul_le_mul_of_nonneg_left hcov_le (abs_nonneg γ))
  rw [objP2_def]; linarith

/-- Under nonnegative truck costs and feasibility, `optValP2` lower-bounds `optValApproxMILP`. -/
theorem optValP2_le_optValApproxMILP (Z : V → Finset (↥N.origins → ℝ)) (γ : ℝ)
    (hcost : ∀ u v (e : Hom u v), 0 ≤ N.truckCost e)
    (hfeas : ∃ x y z α, IsFeasibleApproxMILP D Z x y z α) :
    optValP2 D inv γ ≤ optValApproxMILP D inv Z γ := by
  rw [optValP2_def, optValApproxMILP]; obtain ⟨x₀, y₀, z₀, α₀, h₀⟩ := hfeas
  refine csInf_le_csInf (bddBelow_feasibleObjSetP2 D inv γ hcost) ⟨_, x₀, y₀, z₀, α₀, h₀, rfl⟩ ?_
  rw [approxFeasibleObjSet_eq]; rintro _ ⟨x, y, z, ⟨hP2, _⟩, rfl⟩; exact ⟨x, y, z, hP2, rfl⟩
/-- Enlarging `Z₁ d ⊆ Z₂ d` across destinations monotonically decreases `optValApproxMILP`. -/
theorem optValApproxMILP_mono {Z₁ Z₂ : V → Finset (↥N.origins → ℝ)} (γ : ℝ)
    (hcost : ∀ u v (e : Hom u v), 0 ≤ N.truckCost e)
    (hsub : ∀ d ∈ N.destinations, Z₁ d ⊆ Z₂ d)
    (hfeas : ∃ x y z α, IsFeasibleApproxMILP D Z₁ x y z α) :
    optValApproxMILP D inv Z₂ γ ≤ optValApproxMILP D inv Z₁ γ := by
  obtain ⟨x₀, y₀, z₀, α₀, h₀⟩ := hfeas
  have hne : {val : ℝ | ∃ x y z α, IsFeasibleApproxMILP D Z₁ x y z α ∧
      objApproxMILP D inv Z₁ γ y α = val}.Nonempty := ⟨_, x₀, y₀, z₀, α₀, h₀, rfl⟩
  rw [optValApproxMILP, optValApproxMILP, approxFeasibleObjSet_eq, approxFeasibleObjSet_eq]
  rw [approxFeasibleObjSet_eq] at hne
  refine csInf_le_csInf ((bddBelow_feasibleObjSetP2 D inv γ hcost).mono ?_) hne ?_
  · rintro _ ⟨x, y, z, ⟨hP2, _⟩, h⟩; exact ⟨x, y, z, hP2, h⟩
  · rintro _ ⟨x, y, z, ⟨hP2, hz⟩, h⟩; exact ⟨x, y, z, ⟨hP2, fun d hd ↦ hsub d hd (hz d hd)⟩, h⟩
/-- When `|O| ≤ κ`, `optValApproxMILP` on `approxVertexSet (σ d) κ` equals `optValP2`. -/
theorem optValApproxMILP_eq_optValP2_of_ge
    (σ : V → (Fin (Fintype.card ↥N.origins) ≃ ↥N.origins)) {κ : ℕ}
    (hκ : Fintype.card ↥N.origins ≤ κ) (γ : ℝ) :
    optValApproxMILP D inv (fun d ↦ approxVertexSet (σ d) κ) γ = optValP2 D inv γ := by
  rw [optValApproxMILP, approxFeasibleObjSet_eq, optValP2_def]; congr 1; ext val
  exact ⟨fun ⟨x, y, z, ⟨hP2, _⟩, h⟩ ↦ ⟨x, y, z, hP2, h⟩, fun ⟨x, y, z, hP2, h⟩ ↦
    ⟨x, y, z, ⟨hP2, fun d hd ↦ (approxVertexSet_eq_hypercubeVertexSet_of_ge (σ d) hκ).symm ▸
      (mem_hypercubeVertexSet_iff_binary _ _).mpr (hP2.2.2.1 d hd)⟩, h⟩⟩

/-- Whenever every commodity `k` admits at least one active non-short path, `0 ∈ approxVertexSet`
guarantees feasibility and global optimum attainment of the approximate MILP for every `κ : ℕ`. -/
theorem exists_isOptimalApproxMILP_of_allHaveLongPath
    (σ : V → (Fin (Fintype.card ↥N.origins) ≃ ↥N.origins)) (κ : ℕ) (γ : ℝ)
    (hcost : ∀ u v (e : Hom u v), 0 ≤ N.truckCost e)
    (hcap : ∀ u v (e : Hom u v), 0 < N.truckCapacity e)
    (hlong : ∀ k : K, ∃ p : D.PathId k, ¬IsShortWalk N (D.pathWalk k p)) :
    ∃ x y z α, IsOptimalApproxMILP D inv (fun d ↦ approxVertexSet (σ d) κ) γ x y z α := by
  classical
  set Z : V → Finset (↥N.origins → ℝ) := fun d ↦ approxVertexSet (σ d) κ
  let xOf : (∀ k : K, D.PathId k) → ∀ k, D.PathId k → ℝ := pathSelOfChoice D
  let yOf := fun c : ∀ k : K, D.PathId k ↦ minTrucksForFlow N (arcFlow D (xOf c))
  let zOf : (V → ↥N.origins → Bool) → V → ↥N.origins → ℝ := fun b d ↦ hypercubeVertex (b d)
  let valid : Finset ((∀ k : K, D.PathId k) × (V → ↥N.origins → Bool)) :=
    Finset.univ.filter fun cb ↦
      (∀ k : K, zOf cb.2 (D.dest k) ⟨D.origin k, D.origin_mem k⟩ =
        ∑ p : D.PathId k, pathShortWeight D k p * xOf cb.1 k p) ∧
      (∀ d ∈ N.destinations, zOf cb.2 d ∈ Z d)
  let cLong : ∀ k : K, D.PathId k := fun k ↦ Classical.choose (hlong k)
  have hvalid_ne : valid.Nonempty := by
    refine ⟨(cLong, fun _ _ ↦ false), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun k ↦ ?_, fun d _ ↦ zero_mem_approxVertexSet (σ d) κ⟩⟩
    rw [show zOf (fun _ _ ↦ false) (D.dest k) ⟨D.origin k, D.origin_mem k⟩ = 0 from rfl,
      Finset.sum_eq_single (cLong k)]
    · rw [pathShortWeight_def,
        (shortWalkWeight_eq_zero_iff N _).mpr (Classical.choose_spec (hlong k)), zero_mul]
    · intro p _ hp; simp [xOf, pathSelOfChoice_def, hp]
    · intro hc; exact False.elim (hc (Finset.mem_univ _))
  obtain ⟨cb₀, hcb₀_mem, hcb₀_min⟩ := Finset.exists_min_image valid
    (fun cb ↦ objP2 D inv γ (yOf cb.1) (zOf cb.2)) hvalid_ne
  obtain ⟨hcb₀_speed, hcb₀_Z⟩ := (Finset.mem_filter.mp hcb₀_mem).2
  obtain ⟨α₀, hfeas₀⟩ :=
    (exists_isFeasibleApproxMILP_iff D Z (xOf cb₀.1) (yOf cb₀.1) (zOf cb₀.2)).mpr
      ⟨⟨isBinaryPathSel_pathSelOfChoice D cb₀.1,
        fun u v e ↦ flow_le_truckCapacity_mul_minTrucks N hcap _ e,
        fun d _ o ↦ by dsimp only [zOf]; cases cb₀.2 d o <;> simp, hcb₀_speed⟩, hcb₀_Z⟩
  have hobj₀ := (isFeasibleP2_of_isFeasibleApproxMILP D inv Z γ hfeas₀).2.2.2
  refine ⟨xOf cb₀.1, yOf cb₀.1, zOf cb₀.2, α₀, hfeas₀, fun x' y' z' α' hfeas' ↦ ?_⟩
  obtain ⟨⟨hx', hcap', hz'bin, hz'speed⟩, hz'_Z, _, hobj'⟩ :=
    isFeasibleP2_of_isFeasibleApproxMILP D inv Z γ hfeas'
  let c' : ∀ k : K, D.PathId k := activePath D hx'
  let b' : V → ↥N.origins → Bool := fun d ↦ boolOfBinaryVec (z' d)
  have hx'_eq : x' = xOf c' := eq_pathSelOfChoice_of_isBinaryPathSel D hx'
  have hz'_eq : ∀ d ∈ N.destinations, zOf b' d = z' d := fun d hd ↦
    hypercubeVertex_boolOfBinaryVec (hz'bin d hd)
  have hcb'_mem : (c', b') ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun k ↦ by rw [hz'_eq (D.dest k) (D.dest_mem k), hz'speed k, hx'_eq],
    fun d hd ↦ by rw [hz'_eq d hd]; exact hz'_Z d hd⟩
  have hcost_le : truckDeploymentCost N (yOf c') ≤ truckDeploymentCost N y' :=
    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun e _ ↦
      mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (minTrucksForFlow_le N hcap (fun a b e' ↦ hx'_eq ▸ hcap' a b e') e))
        (hcost u v e)
  have hcov_eq : totalCoverage D inv (zOf b') = totalCoverage D inv z' := by
    rw [totalCoverage_def, totalCoverage_def]
    exact Finset.sum_congr rfl fun d hd ↦ by rw [hz'_eq d hd]
  have hobj_le : objP2 D inv γ (yOf c') (zOf b') ≤ objP2 D inv γ y' z' := by
    rw [objP2_def, objP2_def, hcov_eq]; linarith
  linarith [hcb₀_min (c', b') hcb'_mem]
end ApproxMILPProgram
end ApproxMILP

/-! ### 4. Concrete Section 4.3 Witnesses and Illustrative Example -/

section Witnesses

private def overlapNet : TransportNetwork (Fin 4) (fun _ _ ↦ Unit) where
  origins := {0, 1, 2}; destinations := {3}; hubs := ∅
  origins_disjoint_destinations := by decide
  origins_disjoint_hubs := by simp
  destinations_disjoint_hubs := by simp
  univ_eq_union := by decide
  truckCost := fun _ _ _ ↦ 1; truckCapacity := fun _ _ _ ↦ 1
  truckCapacity_nonneg := fun _ ↦ by norm_num
  transitTime := fun _ _ _ ↦ 0; transitTime_nonneg := fun _ ↦ le_rfl
  maxTransitTime := 1; maxTransitTime_nonneg := by norm_num

private def overlapDemand : CommodityDemand overlapNet (Fin 3) where
  origin k := k.castSucc; dest _ := 3
  origin_mem k := by fin_cases k <;> decide
  dest_mem _ := by decide
  pair_injective := fun _ _ h ↦ Fin.castSucc_injective 3 (congrArg Prod.fst h)
  volume _ := 1; volume_nonneg _ := by norm_num
  PathId _ := PUnit; pathId_fintype _ := inferInstance; pathId_decidableEq _ := inferInstance
  pathWalk k _ := (ArrowWalk.nil k.castSucc).cons ()
  pathWalk_isPath k _ := by
    rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil]
    fin_cases k <;> decide
  pathWalk_injective _ _ _ _ := Subsingleton.elim _ _; pathId_nonempty _ := ⟨PUnit.unit⟩

private def overlapInventory : OriginInventory overlapNet (Fin 7) where
  stock o := if o.1 = 0 then {0, 1, 2, 3} else if o.1 = 1 then {0, 1, 2, 4} else {4, 5, 6}

/-- Concrete 3-origin network, demand catalog, and overlapping inventory where every origin
ranking `σ` selects `topOrigins σ 2` with strictly smaller joint coverage (`5`) than `{o₀, o₂}`
(`7`). -/
theorem exists_topOrigins_suboptimal_joint_coverage :
    ∃ (N : TransportNetwork (Fin 4) (fun _ _ ↦ Unit))
      (D : CommodityDemand N (Fin 3)) (inv : OriginInventory N (Fin 7)) (d : Fin 4),
      d ∈ N.destinations ∧ Fintype.card ↥N.origins = 3 ∧
      ∀ σ : Fin (Fintype.card ↥N.origins) ≃ ↥N.origins, IsOriginRanking D inv d σ →
        ∃ S : Finset ↥N.origins, S.card = 2 ∧
          coverageFun D inv d (originSetVec (topOrigins σ 2)) <
            coverageFun D inv d (originSetVec S) := by
  have hcard : Fintype.card ↥overlapNet.origins = 3 := by decide
  let o₀ : ↥overlapNet.origins := ⟨0, by decide⟩
  let o₁ : ↥overlapNet.origins := ⟨1, by decide⟩
  let o₂ : ↥overlapNet.origins := ⟨2, by decide⟩
  have hnot3 : (3 : Fin 4) ∉ overlapNet.origins := by decide
  have hOd : originsFor overlapDemand 3 = Finset.univ := by
    ext ⟨v, hv⟩; simp only [mem_originsFor_iff, Finset.mem_univ, iff_true]
    fin_cases v
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
    · exact False.elim (hnot3 hv)
  have hstock : ∀ o' : ↥overlapNet.origins, o' ≠ o₂ →
      (overlapInventory.stock o₂).card < (overlapInventory.stock o').card := by decide
  have huniq2 : ∀ T : Finset ↥overlapNet.origins, T.card = 2 → o₂ ∉ T → T = {o₀, o₁} := by decide
  refine ⟨overlapNet, overlapDemand, overlapInventory, 3, by decide, hcard, fun σ hσ ↦ ?_⟩
  have hcT : (topOrigins σ 2).card = 2 := card_topOrigins σ (by omega)
  have ho₂_not : o₂ ∉ topOrigins σ 2 := fun ho₂_in ↦ by
    obtain ⟨o', _, ho'_out⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (topOrigins σ 2).card < (Finset.univ : Finset ↥overlapNet.origins).card by
        rw [hcT, Finset.card_univ, hcard]; norm_num)
    have hle := individualCoverage_le_of_mem_topOrigins hσ ho₂_in ho'_out
    rw [individualCoverage_eq, individualCoverage_eq, ite_eq_left (hOd ▸ Finset.mem_univ o'),
      ite_eq_left (hOd ▸ Finset.mem_univ o₂), Nat.cast_le] at hle
    exact Nat.not_lt.mpr hle (hstock o' fun h ↦ ho'_out (h ▸ ho₂_in))
  refine ⟨{o₀, o₂}, by decide, ?_⟩
  rw [huniq2 (topOrigins σ 2) hcT ho₂_not, coverageFun_originSetVec, coverageFun_originSetVec,
    hOd, Finset.univ_inter, Finset.univ_inter]
  have hc₁ : uniqueItemCount overlapInventory {o₀, o₁} = 5 := by decide
  have hc₂ : uniqueItemCount overlapInventory {o₀, o₂} = 7 := by decide
  rw [hc₁, hc₂]; norm_num

/-- Illustrative example on `O = Fin 5` with identity ranking and `κ = 2`: the four families
have cardinalities `4, 3, 3, 3` summing to `13`, `![1, 1, 1, 0, 0]` belongs to both `H_1` and
`H_3`, and `approxVertexSet σ 2` has exact cardinality `12`. -/
theorem algo1_illustrative_example_fin5_kappa2 :
    let σ : Fin (Fintype.card (Fin 5)) ≃ Fin 5 := (Fin.castOrderIso (Fintype.card_fin 5)).toEquiv
    (heuristicH0 (topOrigins σ 2)).card = 4 ∧ (heuristicH1 (topOrigins σ 2)).card = 3 ∧
      (heuristicH2 (topOrigins σ 2)).card = 3 ∧ (heuristicH3 σ 2).card = 3 ∧
      (heuristicH0 (topOrigins σ 2)).card + (heuristicH1 (topOrigins σ 2)).card +
        (heuristicH2 (topOrigins σ 2)).card + (heuristicH3 σ 2).card = 13 ∧
      (![1, 1, 1, 0, 0] : Fin 5 → ℝ) ∈ heuristicH1 (topOrigins σ 2) ∩ heuristicH3 σ 2 ∧
      (approxVertexSet σ 2).card = 12 ∧
      (approxVertexSet σ 2).card ≠ 2 ^ 2 + 3 * (Fintype.card (Fin 5) - 2) := by
  intro σ; have h5 : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  have h2le : 2 ≤ Fintype.card (Fin 5) := by omega
  have h2lt : 2 < Fintype.card (Fin 5) := by omega
  have hvec : originSetVec (topOrigins σ 3) = (![1, 1, 1, 0, 0] : Fin 5 → ℝ) := by
    ext i; fin_cases i <;> simp [σ, originSetVec_apply, mem_topOrigins_iff]
  have hcard12 : (approxVertexSet σ 2).card = 12 := by
    rw [card_approxVertexSet_eq_sub_one σ (by norm_num) h2lt, h5]; norm_num
  refine ⟨by rw [card_heuristicH0 σ h2le]; norm_num, by rw [card_heuristicH1 σ h2le, h5],
    by rw [card_heuristicH2 σ h2le, h5], by rw [card_heuristicH3 σ h2le, h5], ?_,
    by rw [heuristicH1_inter_heuristicH3 σ h2lt, Finset.mem_singleton, ← hvec], hcard12,
    by rw [hcard12, h5]; norm_num⟩
  rw [card_heuristicH0 σ h2le, card_heuristicH1 σ h2le, card_heuristicH2 σ h2le,
    card_heuristicH3 σ h2le, h5]; norm_num
end Witnesses

end Papers.arxiv_2506_20216
