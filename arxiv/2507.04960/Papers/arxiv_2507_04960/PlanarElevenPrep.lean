module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marthe Bonamy, Cyril Gavoille, Timothé
   Picavet, Alexandra Wesolek, "Distributed Approximation Algorithms for Minimum Dominating Set
   in Locally Nice Graphs", arXiv:2507.04960, https://arxiv.org/abs/2507.04960. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04960.CoveringLP
public import Papers.arxiv_2507_04960.PlanarSimple
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Planar Preprocessing and Bounded-Degree Covering Reduction

This module establishes the planar preprocessing hierarchy (`isHeavyEdge`, `isLightUncov`,
`isBigLight`, `isBigHeavy`, `isPreDom`, `isRemLight`, `isCanonVar`, `isLPVar`) reducing planar MDS
outside `D_pre` to a covering hypergraph `planarLPMem` of strictly constant column degree `Δ_col`
and row size `Δ_row`, together with the cardinality bounds `card_heavyUncov_le`,
`card_bigHeavy_le`, and `card_bigLight_sdiff_le` used in `PlanarEleven.lean`.
-/

namespace Papers.arxiv_2507_04960

open SimpleGraph

public section

/-! ### 1. Planar Preprocessing Hierarchy and Bounded-Degree Covering Hypergraph -/

/-- Heavy-pair relation: `a ≠ b`, both outside `D₁(c)`, sharing at least `M` common neighbors in
`U₁(c)`. -/
@[expose] def isHeavyEdge {V : Type*} [Fintype V] (G : SimpleGraph V) (c M : ℕ) (a b : V) : Prop :=
  let _ := Classical.propDecidable
  a ≠ b ∧ ¬ isPhase1Dom G c a ∧ ¬ isPhase1Dom G c b ∧
    M ≤ (Finset.univ.filter fun u : V => G.Adj a u ∧ G.Adj b u ∧ isUncov1 G c u).card

/-- Endpoints of heavy edges. -/
@[expose] def inHeavyVert {V : Type*} [Fintype V] (G : SimpleGraph V) (c M : ℕ) (a : V) : Prop :=
  ∃ b : V, isHeavyEdge G c M a b

/-- Light uncovered vertices: vertices in `U₁(c)` not covered as a common neighbor of any heavy
edge. -/
@[expose] def isLightUncov {V : Type*} [Fintype V] (G : SimpleGraph V) (c M : ℕ) (u : V) : Prop :=
  isUncov1 G c u ∧ ¬ ∃ a b : V, isHeavyEdge G c M a b ∧ G.Adj a u ∧ G.Adj b u

/-- Light two-hop neighborhood `S(u)`: vertices `z ∈ U_light \ {u}` sharing a candidate dominator
`v ∈ N(u) \ D₁(c)` with `u`. -/
@[expose] noncomputable def lightTwoHop {V : Type*} [Fintype V] (G : SimpleGraph V) (c M : ℕ)
    (u : V) : Finset V :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun z : V =>
    z ≠ u ∧ isLightUncov G c M z ∧
      ∃ v : V, G.Adj u v ∧ ¬ isPhase1Dom G c v ∧ (z = v ∨ G.Adj v z)

/-- High-two-hop light vertices added to `D_pre`. -/
@[expose] def isBigLight {V : Type*} [Fintype V] (G : SimpleGraph V) (c M K_S : ℕ) (u : V) : Prop :=
  isLightUncov G c M u ∧ K_S ≤ (lightTwoHop G c M u).card

/-- Light vertices with at least `K_H` neighbors in `V_H` added to `D_pre`. -/
@[expose] def isBigHeavy {V : Type*} [Fintype V] (G : SimpleGraph V) (c M K_H : ℕ) (u : V) : Prop :=
  let _ := Classical.propDecidable
  isLightUncov G c M u ∧ K_H ≤ (Finset.univ.filter fun a : V =>
    G.Adj u a ∧ inHeavyVert G c M a).card

/-- Combined pre-selected dominating set `D_pre = D₁ ∪ D_big ∪ D_big_heavy`. -/
@[expose] def isPreDom {V : Type*} [Fintype V] (G : SimpleGraph V) (c M K_S K_H : ℕ)
    (v : V) : Prop :=
  isPhase1Dom G c v ∨ isBigLight G c M K_S v ∨ isBigHeavy G c M K_H v

/-- Remaining light uncovered vertices `U_rem = U_light \ N[D_pre]`. -/
@[expose] def isRemLight {V : Type*} [Fintype V] (G : SimpleGraph V) (c M K_S K_H : ℕ)
    (u : V) : Prop :=
  isLightUncov G c M u ∧ ¬ isPreDom G c M K_S K_H u ∧
    ∀ w : V, G.Adj u w → ¬ isPreDom G c M K_S K_H w

/-- Remaining heavy edges with neither endpoint in `D_pre`. -/
@[expose] def isRemHeavyEdge {V : Type*} [Fintype V] (G : SimpleGraph V) (c M K_S K_H : ℕ)
    (a b : V) : Prop :=
  isHeavyEdge G c M a b ∧ ¬ isPreDom G c M K_S K_H a ∧ ¬ isPreDom G c M K_S K_H b

/-- Endpoints of remaining heavy edges. -/
@[expose] def inRemHeavyVert {V : Type*} [Fintype V] (G : SimpleGraph V) (c M K_S K_H : ℕ)
    (a : V) : Prop :=
  ∃ b : V, isRemHeavyEdge G c M K_S K_H a b

/-- Canonical deduplicated representatives `V_canon ⊆ V \ D_pre` (smallest ID for each nonempty
`U_rem`-neighborhood profile). -/
@[expose] def isCanonVar {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (c M K_S K_H : ℕ) (v : V) : Prop :=
  ¬ isPreDom G c M K_S K_H v ∧
    (∃ u : V, (u = v ∨ G.Adj v u) ∧ isRemLight G c M K_S K_H u) ∧
    ∀ v' : V, ¬ isPreDom G c M K_S K_H v' →
      (∀ u : V, isRemLight G c M K_S K_H u →
        ((u = v' ∨ G.Adj v' u) ↔ (u = v ∨ G.Adj v u))) → id v ≤ id v'

/-- Active LP variables `V_LP = V_canon ∪ V(H'_heavy)`. -/
@[expose] def isLPVar {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (c M K_S K_H : ℕ) (v : V) : Prop :=
  isCanonVar G id c M K_S K_H v ∨ inRemHeavyVert G c M K_S K_H v

/-- Incidence relation of the bounded-degree planar covering LP on variables `V` and constraints
`V ⊕ Sym2 V` (light uncovered vertices `Sum.inl u` and remaining heavy edges `Sum.inr e`). -/
@[expose] def planarLPMem {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (c M K_S K_H : ℕ) (v : V) (e : V ⊕ Sym2 V) : Prop :=
  isLPVar G id c M K_S K_H v ∧
    match e with
    | Sum.inl u => isRemLight G c M K_S K_H u ∧ (u = v ∨ G.Adj v u)
    | Sum.inr pair => ∃ a b : V, isRemHeavyEdge G c M K_S K_H a b ∧ pair = s(a, b) ∧
        (v = a ∨ v = b)

/-- Characterization of `isHeavyEdge`. -/
theorem isHeavyEdge_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (c M : ℕ) (a b : V) :
    isHeavyEdge G c M a b ↔
      a ≠ b ∧ ¬ isPhase1Dom G c a ∧ ¬ isPhase1Dom G c b ∧
        M ≤ (let _ := Classical.propDecidable
          (Finset.univ.filter fun u : V => G.Adj a u ∧ G.Adj b u ∧ isUncov1 G c u).card) := by
  rfl

/-- Characterization of `isLightUncov`. -/
theorem isLightUncov_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (c M : ℕ) (u : V) :
    isLightUncov G c M u ↔
      isUncov1 G c u ∧ ¬ ∃ a b : V, isHeavyEdge G c M a b ∧ G.Adj a u ∧ G.Adj b u := by
  rfl

/-- Membership characterization of `lightTwoHop`. -/
theorem mem_lightTwoHop_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (c M : ℕ) (u z : V) :
    z ∈ lightTwoHop G c M u ↔
      z ≠ u ∧ isLightUncov G c M z ∧
        ∃ v : V, G.Adj u v ∧ ¬ isPhase1Dom G c v ∧ (z = v ∨ G.Adj v z) := by
  classical
  simp [lightTwoHop]

/-- Characterization of `isBigLight`. -/
theorem isBigLight_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (c M K_S : ℕ) (u : V) :
    isBigLight G c M K_S u ↔ isLightUncov G c M u ∧ K_S ≤ (lightTwoHop G c M u).card := by
  rfl

/-- Characterization of `isBigHeavy`. -/
theorem isBigHeavy_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (c M K_H : ℕ) (u : V) :
    isBigHeavy G c M K_H u ↔
      isLightUncov G c M u ∧ K_H ≤ (let _ := Classical.propDecidable
        (Finset.univ.filter fun a : V => G.Adj u a ∧ inHeavyVert G c M a).card) := by
  rfl

/-- Characterization of `isPreDom`. -/
theorem isPreDom_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (c M K_S K_H : ℕ) (v : V) :
    isPreDom G c M K_S K_H v ↔
      isPhase1Dom G c v ∨ isBigLight G c M K_S v ∨ isBigHeavy G c M K_H v := by
  rfl

/-- Characterization of `isRemLight`. -/
theorem isRemLight_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (c M K_S K_H : ℕ) (u : V) :
    isRemLight G c M K_S K_H u ↔
      isLightUncov G c M u ∧ ¬ isPreDom G c M K_S K_H u ∧
        ∀ w : V, G.Adj u w → ¬ isPreDom G c M K_S K_H w := by
  rfl

/-- Characterization of `isRemHeavyEdge`. -/
theorem isRemHeavyEdge_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (c M K_S K_H : ℕ)
    (a b : V) :
    isRemHeavyEdge G c M K_S K_H a b ↔
      isHeavyEdge G c M a b ∧ ¬ isPreDom G c M K_S K_H a ∧ ¬ isPreDom G c M K_S K_H b := by
  rfl

/-- Characterization of `isLPVar`. -/
theorem isLPVar_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (c M K_S K_H : ℕ) (v : V) :
    isLPVar G id c M K_S K_H v ↔
      isCanonVar G id c M K_S K_H v ∨ inRemHeavyVert G c M K_S K_H v := by
  rfl

/-- Characterization of `planarLPMem` on light-vertex constraints `Sum.inl u`. -/
theorem planarLPMem_inl_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (c M K_S K_H : ℕ) (v u : V) :
    planarLPMem G id c M K_S K_H v (Sum.inl u) ↔
      isLPVar G id c M K_S K_H v ∧ isRemLight G c M K_S K_H u ∧ (u = v ∨ G.Adj v u) := by
  rfl

/-- Characterization of `planarLPMem` on heavy-edge constraints `Sum.inr pair`. -/
theorem planarLPMem_inr_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (c M K_S K_H : ℕ) (v : V) (pair : Sym2 V) :
    planarLPMem G id c M K_S K_H v (Sum.inr pair) ↔
      isLPVar G id c M K_S K_H v ∧
        ∃ a b : V, isRemHeavyEdge G c M K_S K_H a b ∧ pair = s(a, b) ∧ (v = a ∨ v = b) := by
  rfl

/-! ### 3. Degree and Cardinality Bounds for the Preprocessing Hierarchy -/

/-- Every `v ∉ D₁(c)` dominates at most `c * M + 1` vertices of `U_light`. -/
theorem card_lightUncov_closedNbhd_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasEulerGenusLe G 0) {c M : ℕ} (hM : 1 ≤ M) {v : V} (hv : ¬ isPhase1Dom G c v) :
    (let _ := Classical.propDecidable;
      (Finset.univ.filter fun u : V => (u = v ∨ G.Adj v u) ∧ isLightUncov G c M u).card) ≤
      c * M + 1 := by
  classical
  obtain ⟨Y, hvY, hYcard, hYdom, _⟩ := planar_heavy_common_neighbors_mem_dom hG hv
  let S : Finset V := Finset.univ.filter fun u : V => (u = v ∨ G.Adj v u) ∧ isLightUncov G c M u
  have hsub2 : S ⊆ insert v (Y ∪ Y.biUnion fun y =>
      (Finset.univ.filter fun u : V => G.Adj v u ∧ G.Adj y u ∧ isLightUncov G c M u)) := by
    intro u hu
    obtain ⟨heq | hvu, huL⟩ := (Finset.mem_filter.mp hu).2
    · exact Finset.mem_insert.mpr (Or.inl heq)
    · apply Finset.mem_insert_of_mem
      rcases hYdom u hvu with huY | ⟨y, hyY, hyu⟩
      · exact Finset.mem_union_left _ huY
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hyY,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu, hyu, huL⟩⟩)
  have hY_term2 : ∀ y ∈ Y,
      (Finset.univ.filter fun u : V => G.Adj v u ∧ G.Adj y u ∧ isLightUncov G c M u).card ≤
        M - 1 := by
    intro y hy
    by_cases hne : (Finset.univ.filter fun u : V =>
        G.Adj v u ∧ G.Adj y u ∧ isLightUncov G c M u).Nonempty
    · obtain ⟨u₀, hu₀⟩ := hne
      obtain ⟨hvu0, hyu0, hu0L⟩ := (Finset.mem_filter.mp hu₀).2
      have hyp1 : ¬ isPhase1Dom G c y := hu0L.1.2 y hyu0.symm
      have hvy : v ≠ y := fun h => hvY (h ▸ hy)
      have hnotH : ¬ isHeavyEdge G c M v y := fun h => hu0L.2 ⟨v, y, h, hvu0, hyu0⟩
      have hltM : ¬ M ≤ (Finset.univ.filter fun u : V =>
          G.Adj v u ∧ G.Adj y u ∧ isUncov1 G c u).card := fun h =>
        hnotH ⟨hvy, hv, hyp1, by convert h⟩
      have hle : (Finset.univ.filter fun u : V =>
          G.Adj v u ∧ G.Adj y u ∧ isLightUncov G c M u).card ≤
          (Finset.univ.filter fun u : V => G.Adj v u ∧ G.Adj y u ∧ isUncov1 G c u).card :=
        Finset.card_le_card fun u hu => by
          obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3.1⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  have hcard_le : S.card ≤ c * M + 1 := by
    calc
      S.card ≤ (insert v (Y ∪ Y.biUnion fun y =>
          Finset.univ.filter fun u : V => G.Adj v u ∧ G.Adj y u ∧ isLightUncov G c M u)).card :=
        Finset.card_le_card hsub2
      _ ≤ 1 + (Y ∪ Y.biUnion fun y =>
          Finset.univ.filter fun u : V => G.Adj v u ∧ G.Adj y u ∧ isLightUncov G c M u).card := by
        have := Finset.card_insert_le v (Y ∪ Y.biUnion fun y =>
          Finset.univ.filter fun u : V => G.Adj v u ∧ G.Adj y u ∧ isLightUncov G c M u); omega
      _ ≤ 1 + (Y.card + (Y.biUnion fun y =>
          Finset.univ.filter fun u : V => G.Adj v u ∧ G.Adj y u ∧ isLightUncov G c M u).card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) 1
      _ ≤ 1 + (Y.card + ∑ y ∈ Y,
          (Finset.univ.filter fun u : V => G.Adj v u ∧ G.Adj y u ∧ isLightUncov G c M u).card) :=
        Nat.add_le_add_left (Nat.add_le_add_left Finset.card_biUnion_le _) 1
      _ ≤ 1 + (Y.card + ∑ _y ∈ Y, (M - 1)) :=
        Nat.add_le_add_left (Nat.add_le_add_left (Finset.sum_le_sum hY_term2) _) 1
      _ = 1 + (Y.card + Y.card * (M - 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ = Y.card * M + 1 := by
        have : Y.card + Y.card * (M - 1) = Y.card * M := by
          have h1 : Y.card * (1 + (M - 1)) = Y.card * 1 + Y.card * (M - 1) :=
            Nat.mul_add Y.card 1 (M - 1)
          have h2 : 1 + (M - 1) = M := by omega
          rw [h2, mul_one] at h1
          exact h1.symm
        omega
      _ ≤ c * M + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right M hYcard) 1
  convert hcard_le

/-- Column-degree bound for `planarLPMem`: every `v : V` belongs to at most `c * M + c + 1`
constraints. -/
theorem planarLPMem_col_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasEulerGenusLe G 0) (id : V → ℕ) {c M K_S K_H : ℕ} (hM : 3 * c + 1 ≤ M) (v : V) :
    (let _ := Classical.propDecidable;
      (Finset.univ.filter fun e : V ⊕ Sym2 V => planarLPMem G id c M K_S K_H v e).card) ≤
      c * M + c + 1 := by
  classical
  by_cases hv : isLPVar G id c M K_S K_H v
  · have hnp1 : ¬ isPhase1Dom G c v := by
      rcases hv with h1 | ⟨b, h2⟩
      · exact fun h => h1.1 (Or.inl h)
      · exact h2.1.2.1
    let EL : Finset (V ⊕ Sym2 V) :=
      (Finset.univ.filter fun u : V => (u = v ∨ G.Adj v u) ∧ isLightUncov G c M u).map
        ⟨Sum.inl, Sum.inl_injective⟩
    let ER : Finset (V ⊕ Sym2 V) :=
      (Finset.univ.filter fun b : V =>
        b ≠ v ∧ 3 * c + 1 ≤ (G.neighborFinset b ∩ G.neighborFinset v).card).image
          (fun b => Sum.inr s(v, b))
    have hsub : (Finset.univ.filter fun e : V ⊕ Sym2 V => planarLPMem G id c M K_S K_H v e) ⊆
        EL ∪ ER := by
      intro e he
      have hmem := (Finset.mem_filter.mp he).2.2
      cases e with
      | inl u =>
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hmem.2, hmem.1.1⟩, rfl⟩)
      | inr p =>
        obtain ⟨a, b, hab, rfl, rfl | rfl⟩ := hmem
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hab.1.1.symm, ?_⟩, rfl⟩)
          have hsub_n : (Finset.univ.filter fun u : V => G.Adj v u ∧ G.Adj b u ∧ isUncov1 G c u) ⊆
              G.neighborFinset b ∩ G.neighborFinset v := fun u hu => by
            obtain ⟨h1, h2, _⟩ := (Finset.mem_filter.mp hu).2
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h2,
              (G.mem_neighborFinset _ _).mpr h1⟩
          have h1 : M ≤ (Finset.univ.filter fun u : V =>
              G.Adj v u ∧ G.Adj b u ∧ isUncov1 G c u).card := by convert hab.1.2.2.2
          exact hM.trans (h1.trans (Finset.card_le_card hsub_n))
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hab.1.1, ?_⟩, by rw [Sym2.eq_swap]⟩)
          have hsub_n : (Finset.univ.filter fun u : V => G.Adj a u ∧ G.Adj v u ∧ isUncov1 G c u) ⊆
              G.neighborFinset a ∩ G.neighborFinset v := fun u hu => by
            obtain ⟨h1, h2, _⟩ := (Finset.mem_filter.mp hu).2
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h1,
              (G.mem_neighborFinset _ _).mpr h2⟩
          have h1 : M ≤ (Finset.univ.filter fun u : V =>
              G.Adj a u ∧ G.Adj v u ∧ isUncov1 G c u).card := by convert hab.1.2.2.2
          exact hM.trans (h1.trans (Finset.card_le_card hsub_n))
    have hEL : EL.card ≤ c * M + 1 := by
      rw [Finset.card_map]
      have h := card_lightUncov_closedNbhd_le hG (M := M) (by omega) hnp1
      convert h
    have hER : ER.card ≤ c :=
      Finset.card_image_le.trans (planar_card_heavy_partners_le hG hnp1)
    have hcard : (Finset.univ.filter fun e : V ⊕ Sym2 V =>
        planarLPMem G id c M K_S K_H v e).card ≤ c * M + c + 1 := by
      calc
        _ ≤ (EL ∪ ER).card := Finset.card_le_card hsub
        _ ≤ EL.card + ER.card := Finset.card_union_le _ _
        _ ≤ c * M + c + 1 := by omega
    convert hcard
  · have hemp : (Finset.univ.filter fun e : V ⊕ Sym2 V => planarLPMem G id c M K_S K_H v e) =
    ∅ := by
      ext e; simp [planarLPMem, hv]
    have h0 : (Finset.univ.filter fun e : V ⊕ Sym2 V =>
        planarLPMem G id c M K_S K_H v e).card ≤ c * M + c + 1 := by rw [hemp]; simp
    convert h0

/-- Row-size bound for `planarLPMem`: every constraint `e` contains at most
`max 2 (2 ^ (K_S + 1) + K_H)` variables. -/
theorem planarLPMem_row_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    {id : V → ℕ} (hid : Function.Injective id) {c M K_S K_H : ℕ} (e : V ⊕ Sym2 V) :
    (let _ := Classical.propDecidable;
      (Finset.univ.filter fun v : V => planarLPMem G id c M K_S K_H v e).card) ≤
      max 2 (2 ^ (K_S + 1) + K_H) := by
  classical
  cases e with
  | inr pair =>
    by_cases hex : ∃ a b : V, isRemHeavyEdge G c M K_S K_H a b ∧ pair = s(a, b)
    · obtain ⟨a, b, _, rfl⟩ := hex
      have hsub : (Finset.univ.filter fun v : V => planarLPMem G id c M K_S K_H v (Sum.inr s(a,
        b))) ⊆
          ({a, b} : Finset V) := by
        intro v hv
        obtain ⟨a', b', _, hpair, rfl | rfl⟩ := (Finset.mem_filter.mp hv).2.2
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hle : (Finset.univ.filter fun v : V =>
          planarLPMem G id c M K_S K_H v (Sum.inr s(a, b))).card ≤ max 2 (2 ^ (K_S + 1) + K_H) := by
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_le_two)
        omega
      convert hle
    · have hemp : (Finset.univ.filter fun v : V => planarLPMem G id c M K_S K_H v (Sum.inr pair)) =
          ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv => ?_
        obtain ⟨_, a, b, hab, hp, _⟩ := (Finset.mem_filter.mp hv).2
        exact hex ⟨a, b, hab, hp⟩
      have h0 : (Finset.univ.filter fun v : V =>
          planarLPMem G id c M K_S K_H v (Sum.inr pair)).card ≤ max 2 (2 ^ (K_S + 1) + K_H) := by
        rw [hemp]; simp
      convert h0
  | inl u =>
    by_cases hu : isRemLight G c M K_S K_H u
    · let VC : Finset V := Finset.univ.filter fun v : V =>
        isCanonVar G id c M K_S K_H v ∧ (u = v ∨ G.Adj v u)
      let VH : Finset V := Finset.univ.filter fun v : V =>
        inRemHeavyVert G c M K_S K_H v ∧ (u = v ∨ G.Adj v u)
      have hsub : (Finset.univ.filter fun v : V => planarLPMem G id c M K_S K_H v (Sum.inl u)) ⊆
          VC ∪ VH := by
        intro v hv
        obtain ⟨h1 | h2, _, huv⟩ := (Finset.mem_filter.mp hv).2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, huv⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, huv⟩)
      -- Bound `VC.card ≤ 2 ^ (K_S + 1)` by injectivity of `v ↦ N[v] ∩ U_rem` on `VC`!
      let base : Finset V := insert u (lightTwoHop G c M u)
      let prof (v : V) : Finset V := Finset.univ.filter fun z : V =>
        isRemLight G c M K_S K_H z ∧ (z = v ∨ G.Adj v z)
      have hprof_sub : ∀ v ∈ VC, prof v ⊆ base := by
        intro v hv z hz
        obtain ⟨hvC, huv⟩ := (Finset.mem_filter.mp hv).2
        obtain ⟨hzR, hzv⟩ := (Finset.mem_filter.mp hz).2
        by_cases hzu : z = u
        · exact Finset.mem_insert.mpr (Or.inl hzu)
        · apply Finset.mem_insert_of_mem
          refine (mem_lightTwoHop_iff G c M u z).mpr ⟨hzu, hzR.1, ?_⟩
          rcases huv with rfl | hvu
          · rcases hzv with rfl | huz
            · exact absurd rfl hzu
            · exact ⟨z, huz, fun h => hzR.2.1 (Or.inl h), Or.inl rfl⟩
          · exact ⟨v, hvu.symm, fun h => hvC.1 (Or.inl h), hzv⟩
      have hprof_inj : Set.InjOn prof (VC : Set V) := by
        intro v₁ hv1 v₂ hv2 heq
        have h1 := (Finset.mem_filter.mp hv1).2.1
        have h2 := (Finset.mem_filter.mp hv2).2.1
        have hiff : ∀ z : V, isRemLight G c M K_S K_H z →
            ((z = v₁ ∨ G.Adj v₁ z) ↔ (z = v₂ ∨ G.Adj v₂ z)) := by
          intro z hz
          have := Finset.ext_iff.mp heq z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hz, prof] at this
          exact this
        have hle12 : id v₁ ≤ id v₂ := h1.2.2 v₂ h2.1 (fun z hz => (hiff z hz).symm)
        have hle21 : id v₂ ≤ id v₁ := h2.2.2 v₁ h1.1 hiff
        exact hid (le_antisymm hle12 hle21)
      have hVC_le : VC.card ≤ 2 ^ (K_S + 1) := by
        have hnotBig : ¬ isBigLight G c M K_S u := fun h => hu.2.1 (Or.inr (Or.inl h))
        have hS_lt : (lightTwoHop G c M u).card ≤ K_S := by
          by_contra hgt
          exact hnotBig ⟨hu.1, by omega⟩
        have hbase_le : base.card ≤ K_S + 1 :=
          (Finset.card_insert_le u _).trans (by omega)
        calc
          VC.card = (VC.image prof).card := (Finset.card_image_of_injOn hprof_inj).symm
          _ ≤ base.powerset.card := Finset.card_le_card fun s hs => by
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
            exact Finset.mem_powerset.mpr (hprof_sub v hv)
          _ = 2 ^ base.card := Finset.card_powerset base
          _ ≤ 2 ^ (K_S + 1) := Nat.pow_le_pow_right (by decide) hbase_le
      have hVH_le : VH.card ≤ K_H := by
        have hnotBH : ¬ isBigHeavy G c M K_H u := fun h => hu.2.1 (Or.inr (Or.inr h))
        have hlt : ¬ K_H ≤ (Finset.univ.filter fun a : V =>
            G.Adj u a ∧ inHeavyVert G c M a).card := fun h => hnotBH ⟨hu.1, by convert h⟩
        have hsubH : VH ⊆ insert u (Finset.univ.filter fun a : V =>
            G.Adj u a ∧ inHeavyVert G c M a) := by
          intro v hv
          obtain ⟨⟨b, hvb⟩, rfl | hvu⟩ := (Finset.mem_filter.mp hv).2
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hvu.symm, b, hvb.1⟩)
        have h1 := (Finset.card_le_card hsubH).trans (Finset.card_insert_le u _)
        omega
      have hle : (Finset.univ.filter fun v : V => planarLPMem G id c M K_S K_H v (Sum.inl u)).card ≤
          max 2 (2 ^ (K_S + 1) + K_H) := by
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le VC VH)
        omega
      convert hle
    · have hemp : (Finset.univ.filter fun v : V => planarLPMem G id c M K_S K_H v (Sum.inl u)) =
          ∅ := by
        ext v; simp [planarLPMem, hu]
      have h0 : (Finset.univ.filter fun v : V =>
          planarLPMem G id c M K_S K_H v (Sum.inl u)).card ≤ max 2 (2 ^ (K_S + 1) + K_H) := by
        rw [hemp]; simp
      convert h0

/-- Bound on uncovered heavy endpoints `A_heavy(W)`:
`(M - 6) * |{a ∈ N[W] \ Dstar | ∃ b ∉ Dstar, isHeavyEdge G c M a b}| ≤ 36 * |Dstar|`. -/
theorem card_heavyUncov_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasEulerGenusLe G 0) {c M : ℕ} (hM : 7 ≤ M)
    (W : Set V) (Dstar : Finset V) (hDdom : Dominates G (Dstar : Set V) (closedBallSet G 2 W)) :
    (M - 6) * (let _ := Classical.propDecidable;
      (Finset.univ.filter fun a : V =>
        a ∈ closedNbhdSet G W ∧ a ∉ Dstar ∧ ∃ b : V, b ∉ Dstar ∧ isHeavyEdge G c M a b).card) ≤
      36 * Dstar.card := by
  classical
  let A : Finset V := Finset.univ.filter fun a : V =>
    a ∈ closedNbhdSet G W ∧ a ∉ Dstar ∧ ∃ b : V, b ∉ Dstar ∧ isHeavyEdge G c M a b
  obtain ⟨col⟩ := planar_colorable_six hG
  let Ai (i : Fin 6) : Finset V := A.filter fun a => col a = i
  have hA_eq : A.card = ∑ i : Fin 6, (Ai i).card := by
    have hbi : A = Finset.univ.biUnion Ai := by ext v; simp [Ai]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6)) Ai := by
      intro i _ j _ hij; simp only [Function.onFun]; rw [Finset.disjoint_left]
      intro v h1 h2; exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    conv_lhs => rw [hbi, Finset.card_biUnion hdisj]
  have hpart : ∀ i : Fin 6, (M - 6) * (Ai i).card ≤ 6 * Dstar.card := by
    intro i
    set I := Ai i
    have hdisj : Disjoint I Dstar := by
      rw [Finset.disjoint_left]; intro v hv
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2.1
    have hind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := fun a ha b hb hab =>
      col.valid hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hp_ex : ∀ u : V, (∃ a ∈ I, G.Adj a u) → u ∉ Dstar → ∃ d ∈ Dstar, G.Adj u d := by
      intro u ⟨a, ha, hau⟩ huD
      have haNW : a ∈ closedNbhdSet G W := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1
      have hu2 : u ∈ closedBallSet G 2 W := by
        rw [closedNbhdSet_eq] at haNW
        obtain ⟨w, hwW, hwa⟩ := mem_closedBallSet_iff.mp haNW
        refine mem_closedBallSet_iff.mpr ⟨w, hwW, ?_⟩
        calc
          G.edist w u ≤ G.edist w a + G.edist a u := G.edist_triangle
          _ ≤ 1 + 1 := add_le_add hwa (by rw [edist_eq_one_iff_adj.mpr hau])
          _ = (2 : ℕ∞) := by norm_num
      rcases mem_closedNbhdSet_iff.mp ((dominates_iff G).mp hDdom hu2) with huIn | ⟨d, hd, hdu⟩
      · exact absurd huIn huD
      · exact ⟨d, hd, hdu.symm⟩
    let p : V → V := fun u =>
      if h : (∃ a ∈ I, G.Adj a u) ∧ u ∉ Dstar then Classical.choose (hp_ex u h.1 h.2) else u
    have hp_mem : ∀ u, u ∉ I → u ∉ Dstar → (∃ a ∈ I, G.Adj a u) → p u ∈ Dstar := by
      intro u _ huD hex; simp only [p, hex, huD]
      exact (Classical.choose_spec (hp_ex u hex huD)).1
    have hp_adj : ∀ u, u ∉ I → u ∉ Dstar → (∃ a ∈ I, G.Adj a u) → G.Adj u (p u) := by
      intro u _ huD hex; simp only [p, hex, huD]
      exact (Classical.choose_spec (hp_ex u hex huD)).2
    let rel (a : I) (d : Dstar) : Prop :=
      G.Adj a.1 d.1 ∨ ∃ u : V, u ∉ I ∧ u ∉ Dstar ∧ G.Adj a.1 u ∧ p u = d.1
    let B : SimpleGraph (I ⊕ Dstar) :=
      { Adj x y :=
          match x, y with
          | Sum.inl a, Sum.inr d => rel a d
          | Sum.inr d, Sum.inl a => rel a d
          | _, _ => False
        symm := ⟨by rintro (a | d) (a' | d') h <;> exact h⟩
        loopless := ⟨by rintro (a | d) h <;> exact h⟩ }
    have hB_bip : ∀ x y, B.Adj x y → (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft) := by
      rintro (a | d) (a' | d') h
      · exact h.elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact h.elim
    have hB_edge := planar_bipartite_contraction_edge_bound hG I Dstar hdisj p hp_adj
      B hB_bip (fun a d h => h)
    have hB_eq := bipartite_edgeFinset_card_eq_sum_left B hB_bip
    have hdeg_ge : ∀ a : I, M ≤ 3 * B.degree (Sum.inl a) := by
      intro a
      obtain ⟨_, haD, b, hbD, hab⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).2
      let Uab : Finset V := Finset.univ.filter fun u : V => G.Adj a.1 u ∧ G.Adj b u ∧ isUncov1 G c u
      have hUab_card : M ≤ Uab.card := by convert hab.2.2.2
      let Nd : Finset Dstar := Finset.univ.filter fun d : Dstar => rel a d
      have hNd_card : Nd.card = B.degree (Sum.inl a) := by
        rw [← B.card_neighborFinset_eq_degree]
        have hmap : B.neighborFinset (Sum.inl a) = Nd.map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Nd]
          cases x <;> simp [B]
        rw [hmap, Finset.card_map]
      have hsub : Uab ⊆ Nd.biUnion fun d =>
          insert d.1 (G.neighborFinset a.1 ∩ G.neighborFinset b ∩ G.neighborFinset d.1) := by
        intro u hu
        obtain ⟨hau, hbu, _⟩ := (Finset.mem_filter.mp hu).2
        by_cases huD : u ∈ Dstar
        · exact Finset.mem_biUnion.mpr ⟨⟨u, huD⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hau⟩, Finset.mem_insert_self _ _⟩
        · have huI : u ∉ I := fun huI => hind a.1 a.2 u huI hau
          have hex : ∃ a' ∈ I, G.Adj a' u := ⟨a.1, a.2, hau⟩
          have hpD : p u ∈ Dstar := hp_mem u huI huD hex
          have hpadj : G.Adj u (p u) := hp_adj u huI huD hex
          refine Finset.mem_biUnion.mpr ⟨⟨p u, hpD⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨u, huI, huD, hau, rfl⟩⟩,
            Finset.mem_insert_of_mem ?_⟩
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
          exact ⟨⟨hau, hbu⟩, hpadj.symm⟩
      have hUab_le : Uab.card ≤ 3 * Nd.card := by
        calc
          Uab.card ≤ (Nd.biUnion fun d =>
              insert d.1 (G.neighborFinset a.1 ∩ G.neighborFinset b ∩ G.neighborFinset d.1)).card :=
            Finset.card_le_card hsub
          _ ≤ ∑ d ∈ Nd,
              (insert d.1
                (G.neighborFinset a.1 ∩ G.neighborFinset b ∩ G.neighborFinset d.1)).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _d ∈ Nd, 3 := by
            refine Finset.sum_le_sum fun d _ => ?_
            have had : a.1 ≠ d.1 := fun h => haD (h ▸ d.2)
            have hbd : b ≠ d.1 := fun h => hbD (h ▸ d.2)
            have h2 := planar_common_neighbors_three_le_two hG hab.1 had hbd
            have h1 := Finset.card_insert_le d.1
              (G.neighborFinset a.1 ∩ G.neighborFinset b ∩ G.neighborFinset d.1)
            omega
          _ = 3 * Nd.card := by simp [mul_comm]
      rw [← hNd_card]; omega
    have hsum_ge : M * I.card ≤ 3 * B.edgeFinset.card := by
      rw [hB_eq, Finset.mul_sum]
      calc
        M * I.card = ∑ _a : I, M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
        _ ≤ ∑ a : I, 3 * B.degree (Sum.inl a) := Finset.sum_le_sum fun a _ => hdeg_ge a
    have hmul_sub : (M - 6) * I.card + 6 * I.card = M * I.card := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hfinal : (M - 6) * A.card ≤ 36 * Dstar.card := by
    rw [hA_eq, Finset.mul_sum]
    calc
      ∑ i : Fin 6, (M - 6) * (Ai i).card ≤ ∑ _i : Fin 6, (6 * Dstar.card) :=
        Finset.sum_le_sum fun i _ => hpart i
      _ = 36 * Dstar.card := by simp; omega
  convert hfinal

/-- Bound on `D_big_heavy ∩ W`: `(K_H - 6) * |D_big_heavy ∩ W| ≤ 6 * |V_H ∩ N[W]|`, and
`|V_H ∩ N[W]| ≤ (c + 1) * |Dstar| + |A_heavy(W)|`. -/
theorem card_bigHeavy_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasEulerGenusLe G 0) {c M K_H : ℕ} (hM : 3 * c + 1 ≤ M)
    (W : Set V) (Dstar : Finset V) :
    let VH : Finset V := let _ := Classical.propDecidable
      Finset.univ.filter fun a : V => a ∈ closedNbhdSet G W ∧ inHeavyVert G c M a
    let AH : Finset V := let _ := Classical.propDecidable
      Finset.univ.filter fun a : V =>
        a ∈ closedNbhdSet G W ∧ a ∉ Dstar ∧ ∃ b : V, b ∉ Dstar ∧ isHeavyEdge G c M a b
    let BH : Finset V := let _ := Classical.propDecidable
      Finset.univ.filter fun u : V => isBigHeavy G c M K_H u ∧ u ∈ W
    VH.card ≤ (c + 1) * Dstar.card + AH.card ∧ (K_H - 6) * BH.card ≤ 6 * VH.card := by
  classical
  intro VH AH BH
  constructor
  · have hsub : VH ⊆ Dstar ∪ AH ∪ (Dstar.filter fun d => ¬ isPhase1Dom G c d).biUnion fun d =>
        Finset.univ.filter fun a => a ≠ d ∧
          3 * c + 1 ≤ (G.neighborFinset a ∩ G.neighborFinset d).card := by
      intro a ha
      obtain ⟨haNW, b, hab⟩ : a ∈ closedNbhdSet G W ∧ inHeavyVert G c M a := by simpa [VH] using ha
      by_cases haD : a ∈ Dstar
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ haD)
      · by_cases hbD : b ∈ Dstar
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,
            Finset.mem_filter.mpr ⟨hbD, hab.2.2.1⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hab.1, ?_⟩⟩)
          have hsub_n : (Finset.univ.filter fun u : V => G.Adj a u ∧ G.Adj b u ∧ isUncov1 G c u) ⊆
              G.neighborFinset a ∩ G.neighborFinset b := fun u hu => by
            obtain ⟨h1, h2, _⟩ := (Finset.mem_filter.mp hu).2
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h1,
              (G.mem_neighborFinset _ _).mpr h2⟩
          have h1 : M ≤ (Finset.univ.filter fun u : V =>
              G.Adj a u ∧ G.Adj b u ∧ isUncov1 G c u).card := by convert hab.2.2.2
          exact hM.trans (h1.trans (Finset.card_le_card hsub_n))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (by simpa [AH] using ⟨haNW, haD, b, hbD, hab⟩))
    have hbi_le : ((Dstar.filter fun d => ¬ isPhase1Dom G c d).biUnion fun d =>
        Finset.univ.filter fun a =>
          a ≠ d ∧ 3 * c + 1 ≤ (G.neighborFinset a ∩ G.neighborFinset d).card).card ≤
        c * Dstar.card := by
      calc
        _ ≤ ∑ d ∈ Dstar.filter (fun d => ¬ isPhase1Dom G c d),
            (Finset.univ.filter fun a =>
              a ≠ d ∧ 3 * c + 1 ≤ (G.neighborFinset a ∩ G.neighborFinset d).card).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _d ∈ Dstar.filter (fun d => ¬ isPhase1Dom G c d), c :=
          Finset.sum_le_sum fun d hd =>
            planar_card_heavy_partners_le hG (Finset.mem_filter.mp hd).2
        _ = (Dstar.filter fun d => ¬ isPhase1Dom G c d).card * c := by simp
        _ ≤ Dstar.card * c := Nat.mul_le_mul_right c (Finset.card_filter_le _ _)
        _ = c * Dstar.card := mul_comm _ _
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le Dstar AH
    have hmul : (c + 1) * Dstar.card = c * Dstar.card + Dstar.card := by ring
    omega
  · let S : Finset V := BH ∪ VH
    let GS := G.induce (S : Set V)
    have hGS : HasEulerGenusLe GS 0 := hG.induce (S : Set V)
    have hE := hasEulerGenusLe_edge_bound_le hGS
    have h2E := GS.sum_degrees_eq_twice_card_edges
    have hdeg_ge : ∀ u : S, u.1 ∈ BH → K_H ≤ GS.degree u := by
      intro u huBH
      obtain ⟨huBH_prop, huW⟩ : isBigHeavy G c M K_H u.1 ∧ u.1 ∈ W := by simpa [BH] using huBH
      have hKH : K_H ≤ (Finset.univ.filter fun a : V => G.Adj u.1 a ∧
        inHeavyVert G c M a).card := by
        convert huBH_prop.2
      rw [← GS.card_neighborFinset_eq_degree]
      have hsub_n : (Finset.univ.filter fun a : V => G.Adj u.1 a ∧ inHeavyVert G c M a) ⊆
          (GS.neighborFinset u).image Subtype.val := by
        intro a ha
        obtain ⟨hua, haH⟩ := (Finset.mem_filter.mp ha).2
        have haS : a ∈ S := Finset.mem_union_right _ (by
          simpa [VH] using ⟨mem_closedNbhdSet_iff.mpr (Or.inr ⟨u.1, huW, hua⟩), haH⟩)
        exact Finset.mem_image.mpr ⟨⟨a, haS⟩, (GS.mem_neighborFinset u ⟨a, haS⟩).mpr hua, rfl⟩
      exact hKH.trans ((Finset.card_le_card hsub_n).trans Finset.card_image_le)
    have hsum_ge : K_H * BH.card ≤ 2 * GS.edgeFinset.card := by
      rw [← h2E]
      have hsub_BH : (Finset.univ.filter fun u : S => u.1 ∈ BH).card = BH.card := by
        have himg : (Finset.univ.filter fun u : S => u.1 ∈ BH).image Subtype.val = BH := by
          ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Finset.mem_union_left _ h, h⟩⟩
        calc
          (Finset.univ.filter fun u : S => u.1 ∈ BH).card
              = ((Finset.univ.filter fun u : S => u.1 ∈ BH).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ = BH.card := congrArg Finset.card himg
      calc
        K_H * BH.card = ∑ _u ∈ Finset.univ.filter (fun u : S => u.1 ∈ BH), K_H := by
          rw [Finset.sum_const, hsub_BH, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ Finset.univ.filter (fun u : S => u.1 ∈ BH), GS.degree u :=
          Finset.sum_le_sum fun u hu => hdeg_ge u (Finset.mem_filter.mp hu).2
        _ ≤ ∑ u : S, GS.degree u :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hE' : GS.edgeFinset.card ≤ 3 * Fintype.card S := by simpa using hE
    have hScard : Fintype.card S ≤ BH.card + VH.card := by
      rw [Fintype.card_coe]; exact Finset.card_union_le BH VH
    by_cases hKH6 : 6 ≤ K_H
    · have hmul_sub : (K_H - 6) * BH.card + 6 * BH.card = K_H * BH.card := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    · have : K_H - 6 = 0 := by omega
      rw [this, zero_mul]; exact Nat.zero_le _

/-- Abstract degree-sum reduction for `card_bigLight_indep_le` (keeps `J₁`, `J₂` opaque to
`whnf`). -/
private theorem card_bigLight_degree_sum {V : Type*} [DecidableEq V]
    (I Dstar : Finset V) {Δc K_S : ℕ}
    (hK : Δc ^ 2 + 6 * Δc * (Δc + 1) ≤ K_S)
    (J₁ J₂ : SimpleGraph (I ∪ Dstar : Finset V))
    [DecidableRel J₁.Adj] [DecidableRel J₂.Adj]
    (hJ₁_edge : J₁.edgeFinset.card ≤ 3 * Fintype.card (I ∪ Dstar : Finset V))
    (hJ₂_edge : J₂.edgeFinset.card ≤ 3 * Δc * Fintype.card (I ∪ Dstar : Finset V))
    (hdeg_J : ∀ u : (I ∪ Dstar : Finset V), u.1 ∈ I →
      K_S ≤ Δc ^ 2 + Δc * (J₁.degree u + J₂.degree u)) :
    (K_S - Δc ^ 2 - 6 * Δc * (Δc + 1)) * I.card ≤ 6 * Δc * (Δc + 1) * Dstar.card := by
  let Aset : Finset V := I ∪ Dstar
  have hI_sub_A : (Finset.univ.filter fun u : Aset => u.1 ∈ I).card = I.card := by
    have himg : (Finset.univ.filter fun u : Aset => u.1 ∈ I).image Subtype.val = I := by
      ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Finset.mem_union_left _ h, h⟩⟩
    calc
      (Finset.univ.filter fun u : Aset => u.1 ∈ I).card
          = ((Finset.univ.filter fun u : Aset => u.1 ∈ I).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ = I.card := congrArg Finset.card himg
  have hsum_deg : ∑ u ∈ Finset.univ.filter (fun u : Aset => u.1 ∈ I),
      (J₁.degree u + J₂.degree u) ≤ 6 * (Δc + 1) * (I.card + Dstar.card) := by
    have hA_card : Fintype.card Aset ≤ I.card + Dstar.card := by
      rw [Fintype.card_coe]; exact Finset.card_union_le I Dstar
    have h1 : ∑ u ∈ Finset.univ.filter (fun u : Aset => u.1 ∈ I), J₁.degree u ≤
        2 * J₁.edgeFinset.card := by
      rw [← J₁.sum_degrees_eq_twice_card_edges]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h2 : ∑ u ∈ Finset.univ.filter (fun u : Aset => u.1 ∈ I), J₂.degree u ≤
        2 * J₂.edgeFinset.card := by
      rw [← J₂.sum_degrees_eq_twice_card_edges]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h12 : 2 * J₁.edgeFinset.card + 2 * J₂.edgeFinset.card ≤
        6 * (Δc + 1) * (I.card + Dstar.card) := by
      calc
        2 * J₁.edgeFinset.card + 2 * J₂.edgeFinset.card
            ≤ 2 * (3 * Fintype.card Aset) + 2 * (3 * Δc * Fintype.card Aset) :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 hJ₁_edge) (Nat.mul_le_mul_left 2 hJ₂_edge)
        _ = 6 * (Δc + 1) * Fintype.card Aset := by ring
        _ ≤ 6 * (Δc + 1) * (I.card + Dstar.card) := Nat.mul_le_mul_left _ hA_card
    rw [Finset.sum_add_distrib]
    exact (Nat.add_le_add h1 h2).trans h12
  have hsum_KS : K_S * I.card ≤
      Δc ^ 2 * I.card + 6 * Δc * (Δc + 1) * (I.card + Dstar.card) := by
    calc
      K_S * I.card = ∑ _u ∈ Finset.univ.filter (fun u : Aset => u.1 ∈ I), K_S := by
        rw [Finset.sum_const, hI_sub_A, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ Finset.univ.filter (fun u : Aset => u.1 ∈ I),
            (Δc ^ 2 + Δc * (J₁.degree u + J₂.degree u)) :=
        Finset.sum_le_sum fun u hu => hdeg_J u (Finset.mem_filter.mp hu).2
      _ = Δc ^ 2 * I.card +
            Δc * ∑ u ∈ Finset.univ.filter (fun u : Aset => u.1 ∈ I),
              (J₁.degree u + J₂.degree u) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hI_sub_A, smul_eq_mul, mul_comm I.card,
          ← Finset.mul_sum]
      _ ≤ Δc ^ 2 * I.card + Δc * (6 * (Δc + 1) * (I.card + Dstar.card)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left Δc hsum_deg) _
      _ = Δc ^ 2 * I.card + 6 * Δc * (Δc + 1) * (I.card + Dstar.card) := by ring
  have hmul_eq : (K_S - Δc ^ 2 - 6 * Δc * (Δc + 1)) * I.card +
      (Δc ^ 2 + 6 * Δc * (Δc + 1)) * I.card = K_S * I.card := by
    rw [← Nat.add_mul]; congr 1; omega
  have hRHS : Δc ^ 2 * I.card + 6 * Δc * (Δc + 1) * (I.card + Dstar.card) =
      (Δc ^ 2 + 6 * Δc * (Δc + 1)) * I.card + 6 * Δc * (Δc + 1) * Dstar.card := by ring
  omega

/-- Independent-set core for `card_bigLight_sdiff_le`. -/
private theorem card_bigLight_indep_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasEulerGenusLe G 0) {c M K_S : ℕ} (hM : 1 ≤ M)
    (W : Set V) (Dstar I : Finset V)
    (hDdom : Dominates G (Dstar : Set V) (closedBallSet G 2 W))
    (hK : (c * M + 1) ^ 2 + 6 * (c * M + 1) * ((c * M + 1) + 1) ≤ K_S)
    (hI_sub : ∀ u ∈ I, isBigLight G c M K_S u ∧ u ∈ W ∧ u ∉ Dstar)
    (hind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) :
    let Δc := c * M + 1
    (K_S - Δc ^ 2 - 6 * Δc * (Δc + 1)) * I.card ≤ 6 * Δc * (Δc + 1) * Dstar.card := by
  classical
  intro Δc
  have hdisj : Disjoint I Dstar := by
    rw [Finset.disjoint_left]; intro v hv; exact (hI_sub v hv).2.2
  have hd_ex : ∀ z : V, isLightUncov G c M z → z ∈ closedBallSet G 2 W → z ∉ Dstar →
      ∃ d ∈ Dstar, ¬ isPhase1Dom G c d ∧ G.Adj z d := by
    intro z hzL hz2 hzD
    rcases mem_closedNbhdSet_iff.mp ((dominates_iff G).mp hDdom hz2) with hzIn | ⟨d, hd, hdz⟩
    · exact absurd hzIn hzD
    · exact ⟨d, hd, hzL.1.2 d hdz.symm, hdz.symm⟩
  let Ucon : Finset V := Finset.univ.filter fun z : V =>
    isLightUncov G c M z ∧ z ∈ closedBallSet G 2 W ∧ z ∉ I ∧ z ∉ Dstar
  let dOf : V → V := fun z =>
    if h : isLightUncov G c M z ∧ z ∈ closedBallSet G 2 W ∧ z ∉ Dstar then
      Classical.choose (hd_ex z h.1 h.2.1 h.2.2)
    else z
  have hdOf_spec : ∀ z ∈ Ucon, dOf z ∈ Dstar ∧ ¬ isPhase1Dom G c (dOf z) ∧ G.Adj z (dOf z) := by
    intro z hz
    obtain ⟨hz1, hz2, _, hzD⟩ := (Finset.mem_filter.mp hz).2
    have hd_eq : dOf z = Classical.choose (hd_ex z hz1 hz2 hzD) := by
      simp [dOf, hz1, hz2, hzD]
    rw [hd_eq]
    exact Classical.choose_spec (hd_ex z hz1 hz2 hzD)
  let Aset : Finset V := I ∪ Dstar
  let φ (z : V) : V := if z ∈ Aset then z else dOf z
  let Mset : Finset V := Finset.univ.filter fun v : V =>
    ¬ isPhase1Dom G c v ∧ v ∉ Aset ∧ v ∉ Ucon ∧
      ∃ a ∈ Aset, (G.Adj a v ∨ ∃ z ∈ Ucon, dOf z = a ∧ G.Adj v z)
  let branchH : (Aset ⊕ Mset) → Finset V
    | Sum.inl a => if a.1 ∈ Dstar then insert a.1 (Ucon.filter fun z => dOf z = a.1) else {a.1}
    | Sum.inr v => {v.1}
  let adjAM (a : Aset) (v : Mset) : Prop :=
    (a.1 ∈ I ∧ G.Adj a.1 v.1) ∨
    (a.1 ∈ Dstar ∧ (G.Adj a.1 v.1 ∨ ∃ z ∈ Ucon, dOf z = a.1 ∧ G.Adj v.1 z))
  let adjAA (a₁ a₂ : Aset) : Prop :=
    a₁ ≠ a₂ ∧ (G.Adj a₁.1 a₂.1 ∨
      (a₂.1 ∈ Dstar ∧ ∃ z ∈ Ucon, dOf z = a₂.1 ∧ G.Adj a₁.1 z) ∨
      (a₁.1 ∈ Dstar ∧ ∃ z ∈ Ucon, dOf z = a₁.1 ∧ G.Adj a₂.1 z))
  let H : SimpleGraph (Aset ⊕ Mset) :=
    { Adj := fun x y =>
        match x, y with
        | Sum.inl a₁, Sum.inl a₂ => adjAA a₁ a₂
        | Sum.inl a, Sum.inr v => adjAM a v
        | Sum.inr v, Sum.inl a => adjAM a v
        | Sum.inr _, Sum.inr _ => False
      symm := ⟨by
        rintro (a₁ | v₁) (a₂ | v₂) h
        · rcases h with ⟨hne, h1 | h2 | h3⟩
          · exact ⟨hne.symm, Or.inl h1.symm⟩
          · exact ⟨hne.symm, Or.inr (Or.inr h2)⟩
          · exact ⟨hne.symm, Or.inr (Or.inl h3)⟩
        · exact h
        · exact h
        · exact h⟩
      loopless := ⟨by
        rintro (a | v) h
        · exact h.1 rfl
        · exact h⟩ }
  have hH_minor : IsMinorOf H G := by
    refine isMinorOf_iff.mpr ⟨branchH, ?_, ?_, ?_⟩
    · rintro (a | v)
      · by_cases haD : a.1 ∈ Dstar
        · have ha_mem : a.1 ∈ branchH (Sum.inl a) := by simp [branchH, haD]
          refine ⟨⟨a.1, ha_mem⟩, @Connected.mk _ _ (fun x y => ?_) ⟨⟨a.1, ha_mem⟩⟩⟩
          have hto : ∀ z : (branchH (Sum.inl a) : Set V),
              (G.induce (branchH (Sum.inl a) : Set V)).Reachable z ⟨a.1, ha_mem⟩ := by
            intro z
            have hz2 := z.2; simp only [branchH, haD, ↓reduceIte] at hz2
            rcases Finset.mem_insert.mp hz2 with hz | hz
            · have hz' : z = ⟨a.1, ha_mem⟩ := Subtype.ext hz; exact hz' ▸ Reachable.refl _
            · obtain ⟨hzU, hzd⟩ := Finset.mem_filter.mp hz
              have hadj : G.Adj z.1 a.1 := by rw [← hzd]; exact (hdOf_spec z.1 hzU).2.2
              exact Adj.reachable hadj
          exact (hto x).trans (hto y).symm
        · have ha_mem : a.1 ∈ branchH (Sum.inl a) := by simp [branchH, haD]
          refine ⟨⟨a.1, ha_mem⟩, @Connected.mk _ _ (fun x y => ?_) ⟨⟨a.1, ha_mem⟩⟩⟩
          have hx : x.1 = a.1 := by simpa [branchH, haD] using x.2
          have hy : y.1 = a.1 := by simpa [branchH, haD] using y.2
          exact (Subtype.ext (hx.trans hy.symm)) ▸ Reachable.refl _
      · have hv_mem : v.1 ∈ branchH (Sum.inr v) := Finset.mem_singleton_self v.1
        refine ⟨⟨v.1, hv_mem⟩, @Connected.mk _ _ (fun x y => ?_) ⟨⟨v.1, hv_mem⟩⟩⟩
        have hx : x.1 = v.1 := Finset.mem_singleton.mp x.2
        have hy : y.1 = v.1 := Finset.mem_singleton.mp y.2
        exact (Subtype.ext (hx.trans hy.symm)) ▸ Reachable.refl _
    · intro x y hne
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hmem_inl : ∀ (a : Aset) (w : V), w ∈ branchH (Sum.inl a) →
          w = a.1 ∨ (a.1 ∈ Dstar ∧ w ∈ Ucon ∧ dOf w = a.1) := by
        intro a w hw
        dsimp only [branchH] at hw; split_ifs at hw with haD
        · rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Or.inl rfl
          · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hw'; exact Or.inr ⟨haD, h1, h2⟩
        · exact Or.inl (Finset.mem_singleton.mp hw)
      rcases x with a₁ | v₁ <;> rcases y with a₂ | v₂
      · rcases hmem_inl a₁ z hz1 with hz1eq | ⟨_, hzU1, hd1⟩ <;>
          rcases hmem_inl a₂ z hz2 with hz2eq | ⟨_, hzU2, hd2⟩
        · exact hne (congrArg Sum.inl (Subtype.ext (hz1eq.symm.trans hz2eq)))
        · have hzA : z ∈ Aset := hz1eq ▸ a₁.2
          have hnotI : z ∉ I := (Finset.mem_filter.mp hzU2).2.2.2.1
          have hnotD : z ∉ Dstar := (Finset.mem_filter.mp hzU2).2.2.2.2
          rcases Finset.mem_union.mp hzA with h | h <;> [exact hnotI h; exact hnotD h]
        · have hzA : z ∈ Aset := hz2eq ▸ a₂.2
          have hnotI : z ∉ I := (Finset.mem_filter.mp hzU1).2.2.2.1
          have hnotD : z ∉ Dstar := (Finset.mem_filter.mp hzU1).2.2.2.2
          rcases Finset.mem_union.mp hzA with h | h <;> [exact hnotI h; exact hnotD h]
        · exact hne (congrArg Sum.inl (Subtype.ext (hd1.symm.trans hd2)))
      · have hv : z = v₂.1 := Finset.mem_singleton.mp hz2
        have hv_prop := (Finset.mem_filter.mp v₂.2).2
        rcases hmem_inl a₁ z hz1 with h1 | ⟨_, hzU, _⟩
        · exact hv_prop.2.1 ((hv.symm.trans h1) ▸ a₁.2)
        · exact hv_prop.2.2.1 (hv ▸ hzU)
      · have hv : z = v₁.1 := Finset.mem_singleton.mp hz1
        have hv_prop := (Finset.mem_filter.mp v₁.2).2
        rcases hmem_inl a₂ z hz2 with h2 | ⟨_, hzU, _⟩
        · exact hv_prop.2.1 ((hv.symm.trans h2) ▸ a₂.2)
        · exact hv_prop.2.2.1 (hv ▸ hzU)
      · have h1 : z = v₁.1 := Finset.mem_singleton.mp hz1
        have h2 : z = v₂.1 := Finset.mem_singleton.mp hz2
        exact hne (congrArg Sum.inr (Subtype.ext (h1.symm.trans h2)))
    · have ha_self : ∀ a : Aset, a.1 ∈ branchH (Sum.inl a) := fun a => by
        dsimp only [branchH]; split_ifs <;> simp
      rintro (a₁ | v₁) (a₂ | v₂) hxy
      · rcases hxy with ⟨_, h1 | ⟨hD2, z, hzU, hzd, ha1z⟩ | ⟨hD1, z, hzU, hzd, ha2z⟩⟩
        · exact ⟨a₁.1, ha_self a₁, a₂.1, ha_self a₂, h1⟩
        · refine ⟨a₁.1, ha_self a₁, z, ?_, ha1z⟩
          simp [branchH, hD2, hzU, hzd]
        · refine ⟨z, ?_, a₂.1, ha_self a₂, ha2z.symm⟩
          simp [branchH, hD1, hzU, hzd]
      · rcases hxy with ⟨_, ha1v⟩ | ⟨hD1, ha1v | ⟨z, hzU, hzd, hvz⟩⟩
        · exact ⟨a₁.1, ha_self a₁, v₂.1, Finset.mem_singleton_self _, ha1v⟩
        · exact ⟨a₁.1, ha_self a₁, v₂.1, Finset.mem_singleton_self _, ha1v⟩
        · refine ⟨z, ?_, v₂.1, Finset.mem_singleton_self _, hvz.symm⟩
          simp [branchH, hD1, hzU, hzd]
      · rcases hxy with ⟨_, ha2v⟩ | ⟨hD2, ha2v | ⟨z, hzU, hzd, hvz⟩⟩
        · exact ⟨v₁.1, Finset.mem_singleton_self _, a₂.1, ha_self a₂, ha2v.symm⟩
        · exact ⟨v₁.1, Finset.mem_singleton_self _, a₂.1, ha_self a₂, ha2v.symm⟩
        · refine ⟨v₁.1, Finset.mem_singleton_self _, z, ?_, hvz⟩
          simp [branchH, hD2, hzU, hzd]
      · exact hxy.elim
  have hH_planar : HasEulerGenusLe H 0 := hG.of_minor hH_minor
  let adjAM' (a : Aset) (v : Mset) : Prop :=
    (a.1 ∈ I ∧ G.Adj a.1 v.1) ∨
    (a.1 ∈ Dstar ∧ ((isLightUncov G c M a.1 ∧ G.Adj a.1 v.1) ∨
      ∃ z ∈ Ucon, dOf z = a.1 ∧ G.Adj v.1 z))
  let Mset' : Finset V := Mset.filter fun v => ∃ a : Aset,
    (a.1 ∈ I ∧ G.Adj a.1 v) ∨
    (a.1 ∈ Dstar ∧ ((isLightUncov G c M a.1 ∧ G.Adj a.1 v) ∨
      ∃ z ∈ Ucon, dOf z = a.1 ∧ G.Adj v z))
  let H' : SimpleGraph (Aset ⊕ Mset') :=
    { Adj := fun x y =>
        match x, y with
        | Sum.inl a, Sum.inr v => adjAM' a ⟨v.1, (Finset.mem_filter.mp v.2).1⟩
        | Sum.inr v, Sum.inl a => adjAM' a ⟨v.1, (Finset.mem_filter.mp v.2).1⟩
        | _, _ => False
      symm := ⟨by rintro (a | v) (a' | v') h <;> exact h⟩
      loopless := ⟨by rintro (a | v) h <;> exact h⟩ }
  have hH'_planar : HasEulerGenusLe H' 0 := by
    let emb : Aset ⊕ Mset' ↪ Aset ⊕ Mset :=
      ⟨fun x => match x with
        | Sum.inl a => Sum.inl a
        | Sum.inr v => Sum.inr ⟨v.1, (Finset.mem_filter.mp v.2).1⟩,
      by rintro (a₁ | v₁) (a₂ | v₂) h
         · exact congrArg Sum.inl (Sum.inl.inj h)
         · cases h
         · cases h
         · dsimp only at h
           have hv : (⟨v₁.1, (Finset.mem_filter.mp v₁.2).1⟩ : Mset) =
               ⟨v₂.1, (Finset.mem_filter.mp v₂.2).1⟩ := Sum.inr.inj h
           exact congrArg Sum.inr (Subtype.ext (congrArg (fun x : Mset => x.1) hv))⟩
    have hle : H' ≤ H.comap emb := by
      rintro (a₁ | v₁) (a₂ | v₂) h
      · exact h.elim
      · rcases h with ⟨hI, hadj⟩ | ⟨hD, ⟨_, hadj⟩ | hz⟩
        · exact Or.inl ⟨hI, hadj⟩
        · exact Or.inr ⟨hD, Or.inl hadj⟩
        · exact Or.inr ⟨hD, Or.inr hz⟩
      · rcases h with ⟨hI, hadj⟩ | ⟨hD, ⟨_, hadj⟩ | hz⟩
        · exact Or.inl ⟨hI, hadj⟩
        · exact Or.inr ⟨hD, Or.inl hadj⟩
        · exact Or.inr ⟨hD, Or.inr hz⟩
      · exact h.elim
    let iso : H.induce (Set.range emb) ≃g H.comap emb :=
      { toEquiv := (Equiv.ofInjective emb emb.injective).symm
        map_rel_iff' := by
          intro x y
          have hx : emb ((Equiv.ofInjective emb emb.injective).symm x) = x.1 :=
            congrArg Subtype.val ((Equiv.ofInjective emb emb.injective).apply_symm_apply x)
          have hy : emb ((Equiv.ofInjective emb emb.injective).symm y) = y.1 :=
            congrArg Subtype.val ((Equiv.ofInjective emb emb.injective).apply_symm_apply y)
          change H.Adj (emb _) (emb _) ↔ H.Adj x.1 y.1; rw [hx, hy] }
    exact ((hH_planar.induce (Set.range emb)).of_iso iso).mono_graph hle
  have hM'_ne : ∀ v : Mset', ∃ a : Aset, H'.Adj (Sum.inl a) (Sum.inr v) := fun v =>
    (Finset.mem_filter.mp v.2).2
  have hM'_le : ∀ v : Mset',
      (Finset.univ.filter fun a : Aset => H'.Adj (Sum.inl a) (Sum.inr v)).card ≤ Δc := by
    intro v
    have hv_np1 : ¬ isPhase1Dom G c v.1 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp v.2).1).2.1
    let Lv : Finset V := Finset.univ.filter fun u : V =>
      (u = v.1 ∨ G.Adj v.1 u) ∧ isLightUncov G c M u
    have hLv_le : Lv.card ≤ Δc := by
      have h := card_lightUncov_closedNbhd_le hG hM hv_np1; convert h
    have hsub : (Finset.univ.filter fun a : Aset => H'.Adj (Sum.inl a) (Sum.inr v)).image
        Subtype.val ⊆ Lv.image φ := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      have hadj := (Finset.mem_filter.mp ha).2
      rcases hadj with ⟨haI, hav⟩ | ⟨haD, ⟨haL, hav⟩ | ⟨z, hzU, hzd, hvz⟩⟩
      · have haL : isLightUncov G c M a.1 := (hI_sub a.1 haI).1.1
        exact Finset.mem_image.mpr ⟨a.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inr hav.symm, haL⟩, by simp [φ, a.2]⟩
      · exact Finset.mem_image.mpr ⟨a.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inr hav.symm, haL⟩, by simp [φ, a.2]⟩
      · have hz_notA : z ∉ Aset := by
          have h1 := (Finset.mem_filter.mp hzU).2.2.2
          simp only [Finset.mem_union, Aset, not_or]; exact h1
        have hzL : isLightUncov G c M z := (Finset.mem_filter.mp hzU).2.1
        exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inr hvz, hzL⟩, by simp [φ, hz_notA, hzd]⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hLv_le
  let J₁ : SimpleGraph Aset :=
    { Adj := fun a₁ a₂ => adjAA a₁ a₂
      symm := ⟨by
        intro _ _ h
        rcases h with ⟨hne, h1 | h2 | h3⟩
        · exact ⟨hne.symm, Or.inl h1.symm⟩
        · exact ⟨hne.symm, Or.inr (Or.inr h2)⟩
        · exact ⟨hne.symm, Or.inr (Or.inl h3)⟩⟩
      loopless := ⟨by intro _ h; exact h.1 rfl⟩ }
  let J₂ : SimpleGraph Aset :=
    { Adj := fun a₁ a₂ => a₁ ≠ a₂ ∧ ∃ v : Mset', H'.Adj (Sum.inl a₁) (Sum.inr v) ∧
        H'.Adj (Sum.inl a₂) (Sum.inr v)
      symm := ⟨by
        intro _ _ h
        exact ⟨h.1.symm, h.2.choose, h.2.choose_spec.2, h.2.choose_spec.1⟩⟩
      loopless := ⟨by intro _ h; exact h.1 rfl⟩ }
  have hJ₁_planar : HasEulerGenusLe J₁ 0 := by
    let emb : Aset ↪ Aset ⊕ Mset := ⟨Sum.inl, Sum.inl_injective⟩
    let iso : H.induce (Set.range emb) ≃g J₁ :=
      { toEquiv := (Equiv.ofInjective emb emb.injective).symm
        map_rel_iff' := by
          intro x y
          have hx : Sum.inl ((Equiv.ofInjective emb emb.injective).symm x) = x.1 :=
            congrArg Subtype.val ((Equiv.ofInjective emb emb.injective).apply_symm_apply x)
          have hy : Sum.inl ((Equiv.ofInjective emb emb.injective).symm y) = y.1 :=
            congrArg Subtype.val ((Equiv.ofInjective emb emb.injective).apply_symm_apply y)
          change H.Adj (Sum.inl _) (Sum.inl _) ↔ H.Adj x.1 y.1; rw [hx, hy] }
    exact (hH_planar.induce (Set.range emb)).of_iso iso
  have hJ₁_edge : J₁.edgeFinset.card ≤ 3 * Fintype.card Aset :=
    hasEulerGenusLe_edge_bound_le hJ₁_planar
  have hJ₂_edge : J₂.edgeFinset.card ≤ 3 * Δc * Fintype.card Aset :=
    planar_bounded_deg_two_hop_edge_bound hH'_planar hM'_ne
      (fun v => by convert hM'_le v) J₂ (fun _ _ h => h.2)
  have hdeg_J : ∀ u : Aset, u.1 ∈ I →
      K_S ≤ Δc ^ 2 + Δc * (J₁.degree u + J₂.degree u) := by
    intro u huI
    have huBL := hI_sub u.1 huI
    have hu_np1 : ¬ isPhase1Dom G c u.1 := huBL.1.1.1.1
    have hS_ge : K_S ≤ (lightTwoHop G c M u.1).card := huBL.1.2
    let S_UL : Finset V :=
      (Finset.univ.filter fun v : V => (v = u.1 ∨ G.Adj u.1 v) ∧ isLightUncov G c M v).biUnion
        fun v => Finset.univ.filter fun z : V => (z = v ∨ G.Adj v z) ∧ isLightUncov G c M z
    have hS_UL_le : S_UL.card ≤ Δc ^ 2 := by
      have h1 : (Finset.univ.filter fun v : V =>
          (v = u.1 ∨ G.Adj u.1 v) ∧ isLightUncov G c M v).card ≤ Δc := by
        have := card_lightUncov_closedNbhd_le hG hM hu_np1; convert this
      calc
        S_UL.card ≤ ∑ v ∈ Finset.univ.filter (fun v : V =>
            (v = u.1 ∨ G.Adj u.1 v) ∧ isLightUncov G c M v),
            (Finset.univ.filter fun z : V =>
              (z = v ∨ G.Adj v z) ∧ isLightUncov G c M z).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ Finset.univ.filter (fun v : V =>
            (v = u.1 ∨ G.Adj u.1 v) ∧ isLightUncov G c M v), Δc := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hv_np1 : ¬ isPhase1Dom G c v := (Finset.mem_filter.mp hv).2.2.1.1
          have := card_lightUncov_closedNbhd_le hG hM hv_np1; convert this
        _ = (Finset.univ.filter fun v : V =>
            (v = u.1 ∨ G.Adj u.1 v) ∧ isLightUncov G c M v).card * Δc := by simp
        _ ≤ Δc * Δc := Nat.mul_le_mul_right Δc h1
        _ = Δc ^ 2 := (sq Δc).symm
    let S_J1 : Finset V := (J₁.neighborFinset u).biUnion fun a =>
      if ¬ isPhase1Dom G c a.1 then
        Finset.univ.filter fun z : V => (z = a.1 ∨ G.Adj a.1 z) ∧ isLightUncov G c M z
      else ∅
    have hS_J1_le : S_J1.card ≤ Δc * J₁.degree u := by
      rw [← J₁.card_neighborFinset_eq_degree]
      calc
        S_J1.card ≤ ∑ a ∈ J₁.neighborFinset u,
            (if ¬ isPhase1Dom G c a.1 then
              Finset.univ.filter fun z : V => (z = a.1 ∨ G.Adj a.1 z) ∧ isLightUncov G c M z
            else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ J₁.neighborFinset u, Δc := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases hap : isPhase1Dom G c a.1
          · simp [hap]
          · simp only [hap, not_false_eq_true, ↓reduceIte]
            have := card_lightUncov_closedNbhd_le hG hM hap; convert this
        _ = Δc * (J₁.neighborFinset u).card := by simp [mul_comm]
    let S_J2 : Finset V := (J₂.neighborFinset u).biUnion fun a =>
      if a.1 ∈ I then {a.1}
      else if ¬ isPhase1Dom G c a.1 then
        Finset.univ.filter fun z : V => (z = a.1 ∨ G.Adj a.1 z) ∧ isLightUncov G c M z
      else ∅
    have hS_J2_le : S_J2.card ≤ Δc * J₂.degree u := by
      rw [← J₂.card_neighborFinset_eq_degree]
      calc
        S_J2.card ≤ ∑ a ∈ J₂.neighborFinset u,
            (if a.1 ∈ I then ({a.1} : Finset V)
            else if ¬ isPhase1Dom G c a.1 then
              Finset.univ.filter fun z : V => (z = a.1 ∨ G.Adj a.1 z) ∧ isLightUncov G c M z
            else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ J₂.neighborFinset u, Δc := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases haI : a.1 ∈ I
          · simp only [haI, ↓reduceIte, Finset.card_singleton]; dsimp only [Δc]; omega
          · by_cases hap : isPhase1Dom G c a.1
            · simp [haI, hap]
            · simp only [haI, hap, not_false_eq_true, ↓reduceIte]
              have := card_lightUncov_closedNbhd_le hG hM hap; convert this
        _ = Δc * (J₂.neighborFinset u).card := by simp [mul_comm]
    have hS_sub : lightTwoHop G c M u.1 ⊆ S_UL ∪ S_J1 ∪ S_J2 := by
      intro z hz
      obtain ⟨hzu, hzL, v, huv, hv_np1, hzv⟩ := (mem_lightTwoHop_iff G c M u.1 z).mp hz
      by_cases hvL : isLightUncov G c M v
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Or.inr huv, hvL⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv, hzL⟩⟩))
      · by_cases hvD : v ∈ Dstar
        · have hvA : v ∈ Aset := Finset.mem_union_right _ hvD
          have huv_ne : u ≠ ⟨v, hvA⟩ := fun h => huBL.2.2 (congrArg Subtype.val h ▸ hvD)
          have hadj1 : J₁.Adj u ⟨v, hvA⟩ := ⟨huv_ne, Or.inl huv⟩
          refine Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨⟨v, hvA⟩, (J₁.mem_neighborFinset _ _).mpr hadj1, ?_⟩))
          simp only [hv_np1, not_false_eq_true, ↓reduceIte, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact ⟨hzv, hzL⟩
        · have hvNotI : v ∉ I := fun hvI => hind u.1 huI v hvI huv
          have hvNotA : v ∉ Aset := by
            simp only [Finset.mem_union, Aset, not_or]; exact ⟨hvNotI, hvD⟩
          have hvNotU : v ∉ Ucon := fun h => hvL (Finset.mem_filter.mp h).2.1
          have hvM : v ∈ Mset := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hv_np1, hvNotA, hvNotU, u.1, u.2, Or.inl huv⟩
          have hvM' : v ∈ Mset' := Finset.mem_filter.mpr
            ⟨hvM, u, Or.inl ⟨huI, huv⟩⟩
          have hzv_adj : G.Adj v z := hzv.resolve_left (fun h => hvL (h ▸ hzL))
          have hz2 : z ∈ closedBallSet G 2 W := by
            refine mem_closedBallSet_iff.mpr ⟨u.1, huBL.2.1, ?_⟩
            calc
              G.edist u.1 z ≤ G.edist u.1 v + G.edist v z := G.edist_triangle
              _ ≤ 1 + 1 := add_le_add (by rw [edist_eq_one_iff_adj.mpr huv])
                  (by rw [edist_eq_one_iff_adj.mpr hzv_adj])
              _ = (2 : ℕ∞) := by norm_num
          by_cases hzI : z ∈ I
          · have hzA : z ∈ Aset := Finset.mem_union_left _ hzI
            have huz_ne : u ≠ ⟨z, hzA⟩ := fun h => hzu (congrArg Subtype.val h).symm
            have hadj2 : J₂.Adj u ⟨z, hzA⟩ := ⟨huz_ne, ⟨v, hvM'⟩,
              Or.inl ⟨huI, huv⟩, Or.inl ⟨hzI, hzv_adj.symm⟩⟩
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨⟨z, hzA⟩, (J₂.mem_neighborFinset _ _).mpr hadj2, by simp [hzI]⟩)
          · by_cases hzD : z ∈ Dstar
            · have hzA : z ∈ Aset := Finset.mem_union_right _ hzD
              have huz_ne : u ≠ ⟨z, hzA⟩ := fun h => hzu (congrArg Subtype.val h).symm
              have hadj2 : J₂.Adj u ⟨z, hzA⟩ := ⟨huz_ne, ⟨v, hvM'⟩,
                Or.inl ⟨huI, huv⟩, Or.inr ⟨hzD, Or.inl ⟨hzL, hzv_adj.symm⟩⟩⟩
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨⟨z, hzA⟩, (J₂.mem_neighborFinset _ _).mpr hadj2, ?_⟩)
              simp [hzI, hzL.1.1, hzL]
            · have hzU : z ∈ Ucon := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hzL, hz2, hzI, hzD⟩
              obtain ⟨hdD, hd_np1, hzd_adj⟩ := hdOf_spec z hzU
              have hdA : dOf z ∈ Aset := Finset.mem_union_right _ hdD
              have hdNotI : dOf z ∉ I := Finset.disjoint_right.mp hdisj hdD
              have hud_ne : u ≠ ⟨dOf z, hdA⟩ := fun h => huBL.2.2 (congrArg Subtype.val h ▸ hdD)
              have hadj2 : J₂.Adj u ⟨dOf z, hdA⟩ := ⟨hud_ne, ⟨v, hvM'⟩,
                Or.inl ⟨huI, huv⟩, Or.inr ⟨hdD, Or.inr ⟨z, hzU, rfl, hzv_adj⟩⟩⟩
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨⟨dOf z, hdA⟩, (J₂.mem_neighborFinset _ _).mpr hadj2, ?_⟩)
              simp only [hdNotI, ↓reduceIte, hd_np1, not_false_eq_true, Finset.mem_filter,
                Finset.mem_univ, true_and]
              exact ⟨Or.inr hzd_adj.symm, hzL⟩
    have h1 := (Finset.card_le_card hS_sub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le S_UL S_J1
    have hdist : Δc * (J₁.degree u + J₂.degree u) = Δc * J₁.degree u + Δc * J₂.degree u :=
      Nat.mul_add _ _ _
    omega
  exact card_bigLight_degree_sum I Dstar hK J₁ J₂ hJ₁_edge hJ₂_edge
    (fun u hu => by convert hdeg_J u hu)

/-- Bound on `(D_big ∩ W) \ Dstar` using `planar_bounded_deg_two_hop_edge_bound`. -/
theorem card_bigLight_sdiff_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasEulerGenusLe G 0) {c M K_S : ℕ} (hM : 1 ≤ M)
    (W : Set V) (Dstar : Finset V) (hDdom : Dominates G (Dstar : Set V) (closedBallSet G 2 W)) :
    let Δc := c * M + 1
    let BL : Finset V := let _ := Classical.propDecidable
      Finset.univ.filter fun u : V => isBigLight G c M K_S u ∧ u ∈ W ∧ u ∉ Dstar
    (K_S - Δc ^ 2 - 6 * Δc * (Δc + 1)) * BL.card ≤ 36 * Δc * (Δc + 1) * Dstar.card := by
  classical
  intro Δc BL
  by_cases hK : Δc ^ 2 + 6 * Δc * (Δc + 1) ≤ K_S
  · obtain ⟨col⟩ := planar_colorable_six hG
    let Bi (i : Fin 6) : Finset V := BL.filter fun u => col u = i
    have hBL_eq : BL.card = ∑ i : Fin 6, (Bi i).card := by
      have hbi : BL = Finset.univ.biUnion Bi := by ext v; simp [Bi]
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6)) Bi := by
        intro i _ j _ hij; simp only [Function.onFun]; rw [Finset.disjoint_left]
        intro v h1 h2
        exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      conv_lhs => rw [hbi, Finset.card_biUnion hdisj]
    rw [hBL_eq, Finset.mul_sum]
    calc
      ∑ i : Fin 6, (K_S - Δc ^ 2 - 6 * Δc * (Δc + 1)) * (Bi i).card
          ≤ ∑ _i : Fin 6, (6 * Δc * (Δc + 1) * Dstar.card) :=
        Finset.sum_le_sum fun i _ =>
          card_bigLight_indep_le hG hM W Dstar (Bi i) hDdom hK
            (fun u hu => by simpa [BL] using (Finset.mem_filter.mp hu).1)
            (fun a ha b hb hab =>
              col.valid hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
      _ = 36 * Δc * (Δc + 1) * Dstar.card := by simp; ring
  · have hz : K_S - Δc ^ 2 - 6 * Δc * (Δc + 1) = 0 := by omega
    rw [hz, zero_mul]; exact Nat.zero_le _

/-! ### 4. Parameter Choice for `PlanarEleven` -/

/-- Parameter bundle `(c, M, K_S, K_H, Δ_col, Δ_row)` for `δ > 0`. -/
noncomputable def p11C (δ : ℝ) : ℕ := Nat.ceil (12 / δ) + 2
/-- Heavy-edge common-neighbor threshold `M(δ)`. -/
noncomputable def p11M (δ : ℝ) : ℕ := max (3 * p11C δ + 1) (Nat.ceil (36 / δ) + 7)
/-- Light closed-neighborhood bound `Δ_c(δ) = c * M + 1`. -/
noncomputable def p11Dc (δ : ℝ) : ℕ := p11C δ * p11M δ + 1
/-- Two-hop light threshold `K_S(δ)`. -/
noncomputable def p11KS (δ : ℝ) : ℕ :=
  let dc := p11Dc δ
  dc ^ 2 + 6 * dc * (dc + 1) + 6 * dc * (dc + 1) * (Nat.ceil (6 / δ) + 1)
/-- Heavy-neighbor threshold `K_H(δ)`. -/
noncomputable def p11KH (δ : ℝ) : ℕ := 6 * (p11C δ + 2) * (Nat.ceil (1 / δ) + 1) + 7
/-- LP column degree bound `Δ_col(δ)`. -/
noncomputable def p11Dcol (δ : ℝ) : ℕ := p11C δ * p11M δ + p11C δ + 1
/-- LP row size bound `Δ_row(δ)`. -/
noncomputable def p11Drow (δ : ℝ) : ℕ := max 2 (2 ^ (p11KS δ + 1) + p11KH δ)

/-- Lower bound `2 ≤ p11C δ`. -/
theorem p11C_ge_two (δ : ℝ) : 2 ≤ p11C δ := by dsimp only [p11C]; omega
/-- Bound `12 / δ ≤ p11C δ - 1` for `δ > 0`. -/
theorem p11C_sub_one_ge {δ : ℝ} : 12 / δ ≤ ((p11C δ - 1 : ℕ) : ℝ) := by
  have hceil : 12 / δ ≤ (Nat.ceil (12 / δ) : ℝ) := Nat.le_ceil _
  have hnat : Nat.ceil (12 / δ) ≤ p11C δ - 1 := by dsimp only [p11C]; omega
  exact hceil.trans (by exact_mod_cast hnat)
/-- Lower bound `3 * p11C δ + 1 ≤ p11M δ`. -/
theorem p11M_ge_three_c (δ : ℝ) : 3 * p11C δ + 1 ≤ p11M δ := by
  dsimp only [p11M]; exact le_max_left _ _
/-- Bound `36 / δ ≤ p11M δ - 6`. -/
theorem p11M_sub_six_ge {δ : ℝ} : 36 / δ ≤ ((p11M δ - 6 : ℕ) : ℝ) := by
  have hceil : 36 / δ ≤ (Nat.ceil (36 / δ) : ℝ) := Nat.le_ceil _
  have hnat : Nat.ceil (36 / δ) ≤ p11M δ - 6 := by
    have := le_max_right (3 * p11C δ + 1) (Nat.ceil (36 / δ) + 7)
    dsimp only [p11M]; omega
  exact hceil.trans (by exact_mod_cast hnat)
/-- Equation for `p11Dc`. -/
theorem p11Dc_eq (δ : ℝ) : p11Dc δ = p11C δ * p11M δ + 1 := by rfl
/-- Real scaling consequence of `p11KS`. -/
theorem p11KS_bound {δ : ℝ} (hδ0 : 0 < δ) {a b : ℕ}
    (h : let dc := p11Dc δ
      (p11KS δ - dc ^ 2 - 6 * dc * (dc + 1)) * a ≤ 36 * dc * (dc + 1) * b) :
    (a : ℝ) ≤ δ * (b : ℝ) := by
  set dc := p11Dc δ
  dsimp only at h
  have hdiff : p11KS δ - dc ^ 2 - 6 * dc * (dc + 1) =
      6 * dc * (dc + 1) * (Nat.ceil (6 / δ) + 1) := by dsimp only [p11KS, dc]; omega
  rw [hdiff] at h
  have hdc_pos : 0 < 6 * dc * (dc + 1) := by dsimp only [dc, p11Dc]; positivity
  have h3 : (Nat.ceil (6 / δ) + 1) * a ≤ 6 * b := by
    have hmul : 6 * dc * (dc + 1) * ((Nat.ceil (6 / δ) + 1) * a) ≤
        6 * dc * (dc + 1) * (6 * b) := by linarith
    exact Nat.le_of_mul_le_mul_left hmul hdc_pos
  have h3r : ((Nat.ceil (6 / δ) + 1 : ℕ) : ℝ) * (a : ℝ) ≤ 6 * (b : ℝ) := by exact_mod_cast h3
  have hceil : 6 / δ ≤ ((Nat.ceil (6 / δ) + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil (6 / δ); push_cast; linarith
  have hmul : 6 ≤ ((Nat.ceil (6 / δ) + 1 : ℕ) : ℝ) * δ := (div_le_iff₀ hδ0).mp hceil
  nlinarith
/-- Real scaling consequence of `p11KH`. -/
theorem p11KH_bound {δ : ℝ} (hδ0 : 0 < δ) {a b : ℕ}
    (h : (p11KH δ - 6) * a ≤ 6 * ((p11C δ + 2) * b)) :
    (a : ℝ) ≤ δ * (b : ℝ) := by
  have hKH_diff : p11KH δ - 6 = 6 * (p11C δ + 2) * (Nat.ceil (1 / δ) + 1) + 1 := by
    dsimp only [p11KH]; omega
  rw [hKH_diff] at h
  have hc2_pos : 0 < 6 * (p11C δ + 2) := by omega
  have h2 : (Nat.ceil (1 / δ) + 1) * a ≤ b := by
    have hmul : 6 * (p11C δ + 2) * ((Nat.ceil (1 / δ) + 1) * a) ≤
        6 * (p11C δ + 2) * b := by nlinarith
    exact Nat.le_of_mul_le_mul_left hmul hc2_pos
  have h2r : ((Nat.ceil (1 / δ) + 1 : ℕ) : ℝ) * (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h2
  have hceil : 1 / δ ≤ ((Nat.ceil (1 / δ) + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil (1 / δ); push_cast; linarith
  have hmul : 1 ≤ ((Nat.ceil (1 / δ) + 1 : ℕ) : ℝ) * δ := (div_le_iff₀ hδ0).mp hceil
  nlinarith
/-- Equation for `p11Dcol`. -/
theorem p11Dcol_eq (δ : ℝ) : p11Dcol δ = p11C δ * p11M δ + p11C δ + 1 := by rfl
/-- Equation for `p11Drow`. -/
theorem p11Drow_eq (δ : ℝ) : p11Drow δ = max 2 (2 ^ (p11KS δ + 1) + p11KH δ) := by rfl

end

end Papers.arxiv_2507_04960
