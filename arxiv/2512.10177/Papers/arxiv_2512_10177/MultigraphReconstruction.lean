module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, "Bell coloring graphs: realizability and reconstruction", arXiv:2512.10177 (v1),
   https://arxiv.org/abs/2512.10177. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.SimpleGraph.LineGraph.Whitney
public import PaperLib.Combinatorics.SimpleGraph.LineGraph.Krausz
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Papers.arxiv_2512_10177.Defs
public import Papers.arxiv_2512_10177.CliqueTheorem
public import Papers.arxiv_2512_10177.MultigraphReconstructionDefs
import Papers.arxiv_2512_10177.DoubleEdgesAndExamples
import Papers.arxiv_2512_10177.CliqueClassification
import Mathlib.Tactic.FinCases

/-!
# Bell Multigraph Reconstruction up to Universal Vertices

This module formalizes Sections 6.2 and 6.3 (`bell-graph.tex:237-239, 1764-1935`) of
`arXiv:2512.10177v1`:
- `pairSingletonPartition` and `neighborSingletonIsoLineGraph` (`prop:NQ-is-linegraph`): the
  neighborhood of `singletonPartition G` in `bellGraph G n` is isomorphic to `Gᶜ.lineGraph`;
- `exists_common_neighbor_ne_singletonPartition_of_triangle` and
  `eq_singletonPartition_of_common_neighbor_claw` (`lem:distinguish-triangles`): `K₃` and
  `K_{1,3}` components of `Gᶜ` are distinguished by whether their corresponding triangle in
  `N(Q)` has a common neighbor distinct from `Q`;
- `bellMultigraph_iso_universalCore`, `universalCore_iso_of_bellMultigraph_iso`, and
  `bellMultigraph_iso_iff_universalCoreIso` (`thm:general-reconstruction-multigraph:intro` and
  Intro Theorem D): two finite graphs have isomorphic Bell `n`-coloring multigraphs if and only
  if their universal-free cores are isomorphic.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_10177

open SimpleGraph PaperLib.SimpleGraph

/-! ### Internal Multiset and Partition Builders -/

private noncomputable def complSingletons {V : Type*} [Fintype V] (s : Set V) :
    Multiset (Set V) :=
  (@Multiset.filter V (fun z : V ↦ z ∉ s) (fun _ ↦ Classical.propDecidable _)
    Finset.univ.val).map fun z : V ↦ ({z} : Set V)

private theorem complSingletons_eq {V : Type*} [Fintype V] (s : Set V)
    [inst : DecidablePred fun z : V ↦ z ∉ s] :
    complSingletons s =
      (Finset.univ.val.filter fun z : V ↦ z ∉ s).map fun z : V ↦ ({z} : Set V) :=
  congr_arg (Multiset.map fun z : V ↦ ({z} : Set V))
    (@Multiset.filter_congr V _ _ (fun _ ↦ Classical.propDecidable _) inst
      Finset.univ.val fun _ _ ↦ Iff.rfl)

private theorem mem_complSingletons_iff {V : Type*} [Fintype V] {s t : Set V} :
    t ∈ complSingletons s ↔ ∃ z : V, z ∉ s ∧ t = {z} := by
  classical
  rw [complSingletons_eq, Multiset.mem_map]
  exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, (Multiset.mem_filter.mp hz).2, h.symm⟩,
    fun ⟨z, hz, h⟩ ↦ ⟨z, Multiset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩, h.symm⟩⟩

private theorem card_complSingletons_add {V : Type*} [Fintype V] (s : Set V) (t : Finset V)
    (ht : ∀ z : V, z ∈ s ↔ z ∈ t) : (complSingletons s).card + t.card = Fintype.card V := by
  classical
  have heq : Finset.univ.filter (fun z : V ↦ z ∉ s) = tᶜ := by ext z; simp [Finset.mem_filter, ht z]
  have hc : (Finset.univ.val.filter fun z : V ↦ z ∉ s).card = tᶜ.card := by
    change (Finset.univ.filter fun z : V ↦ z ∉ s).val.card = tᶜ.val.card; rw [heq]
  rw [complSingletons_eq, Multiset.card_map, hc, Finset.card_compl]
  have hle := t.card_le_univ; omega

private theorem pairwise_disjoint_cons_of {α : Type*} [GeneralizedBooleanAlgebra α]
    {a : α} {m : Multiset α} (hm : m.Pairwise Disjoint) (ha : ∀ b ∈ m, Disjoint a b) :
    (a ::ₘ m).Pairwise Disjoint :=
  let ⟨l, hl, hp⟩ := hm
  ⟨a :: l, hl ▸ rfl, List.pairwise_cons.mpr ⟨fun b hb ↦ ha b (hl ▸ Multiset.mem_coe.mpr hb), hp⟩⟩

private noncomputable def singleSetWithEmpties {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : Set V) (hs : G.IsIndepSet s) (es : Multiset (Set V)) (hes : ∀ e ∈ es, e = ∅)
    (hcard : 1 + es.card + (complSingletons s).card = Fintype.card V) :
    StablePartition G (Fintype.card V) where
  parts := s ::ₘ (es + complSingletons s)
  card_parts := by rw [Multiset.card_cons, Multiset.card_add]; omega
  pairwise_disjoint := by
    clear hcard
    refine pairwise_disjoint_cons_of ?_ fun t ht ↦ ?_
    · induction es using Multiset.induction_on with
      | empty =>
        classical
        rw [Multiset.zero_add, complSingletons_eq]
        obtain ⟨l, hl, hnd⟩ :=
          Multiset.nodup_iff_pairwise.mp (Finset.univ.nodup.filter fun z ↦ z ∉ s)
        exact ⟨l.map fun z : V ↦ ({z} : Set V), by rw [← Multiset.map_coe, hl],
          hnd.map _ fun _ _ h ↦ Set.disjoint_singleton.mpr h⟩
      | cons e es' ih =>
        rw [Multiset.cons_add]
        exact pairwise_disjoint_cons_of (ih fun _ h ↦ hes _ (Multiset.mem_cons_of_mem h))
          fun _ _ ↦ (hes e (Multiset.mem_cons_self _ _)) ▸ disjoint_bot_left
    · rcases Multiset.mem_add.mp ht with ht | ht
      · exact (hes t ht) ▸ disjoint_bot_right
      · obtain ⟨z, hz, rfl⟩ := mem_complSingletons_iff.mp ht
        exact Set.disjoint_singleton_right.mpr hz
  exists_mem z := by
    by_cases hz : z ∈ s
    · exact ⟨s, Multiset.mem_cons_self _ _, hz⟩
    · exact ⟨{z}, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
        (mem_complSingletons_iff.mpr ⟨z, hz, rfl⟩))), Set.mem_singleton z⟩
  isIndepSet_of_mem t ht := by
    rcases Multiset.mem_cons.mp ht with rfl | ht
    · exact hs
    · rcases Multiset.mem_add.mp ht with ht | ht
      · rw [hes t ht]; exact fun _ h ↦ False.elim h
      · obtain ⟨_, _, rfl⟩ := mem_complSingletons_iff.mp ht
        exact fun _ hx _ hy hne ↦ False.elim (hne (hx.trans hy.symm))

/-! ### Neighborhood of the Singleton Partition (`prop:NQ-is-linegraph`) -/

/-- The stable `n`-partition `Q_{uv}` associated with a nonedge `e = s(u, v) ∈ E(Gᶜ)`, having one
pair part `{u, v}`, one empty part `∅`, and singleton parts `{z}` for all `z ∉ e`. -/
noncomputable def pairSingletonPartition {V : Type*} [Fintype V] (G : SimpleGraph V)
    (e : Gᶜ.edgeSet) : StablePartition G (Fintype.card V) :=
  singleSetWithEmpties G (e.1 : Set V)
    (by
      rcases e with ⟨e_val, he⟩
      induction e_val using Sym2.ind with
      | _ u v =>
        have hadj := ((G.compl_adj u v).mp (Gᶜ.mem_edgeSet.mp he)).2
        intro x hx y hy hxy; simp only [SetLike.mem_coe, Sym2.mem_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        exacts [absurd rfl hxy, hadj, fun h ↦ hadj h.symm, absurd rfl hxy])
    ({∅} : Multiset (Set V)) (fun _ h ↦ Multiset.mem_singleton.mp h)
    (by
      classical
      rcases e with ⟨e_val, he⟩
      induction e_val using Sym2.ind with
      | _ u v =>
        have hc := card_complSingletons_add (s(u, v) : Set V) ({u, v} : Finset V) fun _ ↦ by simp
        have hc2 : ({u, v} : Finset V).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp [(Gᶜ.mem_edgeSet.mp he).ne]),
            Finset.card_singleton]
        dsimp only; rw [Multiset.card_singleton, ← hc, hc2]; omega)

/-- Underlying multiset of parts of `pairSingletonPartition G e`. -/
@[simp]
theorem parts_pairSingletonPartition {V : Type*} [Fintype V] (G : SimpleGraph V)
    (e : Gᶜ.edgeSet) [inst : DecidablePred fun z : V ↦ z ∉ e.1] :
    (pairSingletonPartition G e).parts = (e.1 : Set V) ::ₘ (∅ : Set V) ::ₘ
      ((Finset.univ.val.filter fun z : V ↦ z ∉ e.1).map fun z : V ↦ ({z} : Set V)) := by
  change (e.1 : Set V) ::ₘ (({∅} : Multiset (Set V)) + complSingletons (e.1 : Set V)) = _
  rw [Multiset.singleton_add, @complSingletons_eq _ _ (e.1 : Set V)
    (fun _ ↦ Classical.propDecidable _)]
  congr 3; exact @Multiset.filter_congr V _ _ (fun _ ↦ Classical.propDecidable _) inst _
    fun _ _ ↦ Iff.rfl

/-- Membership characterization for parts of `pairSingletonPartition G e`. -/
theorem mem_parts_pairSingletonPartition_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {e : Gᶜ.edgeSet} {s : Set V} :
    s ∈ (pairSingletonPartition G e).parts ↔
      s = (e.1 : Set V) ∨ s = ∅ ∨ ∃ z : V, z ∉ e.1 ∧ s = {z} := by
  classical
  rw [parts_pairSingletonPartition]
  simp only [Multiset.mem_cons, Multiset.mem_map, Multiset.mem_filter, Finset.mem_val,
    Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.elim Or.inl fun h ↦ h.elim (Or.inr ∘ Or.inl) fun ⟨z, hz, h⟩ ↦
      Or.inr (Or.inr ⟨z, hz, h.symm⟩),
    fun h ↦ h.elim Or.inl fun h ↦ h.elim (Or.inr ∘ Or.inl) fun ⟨z, hz, h⟩ ↦
      Or.inr (Or.inr ⟨z, hz, h.symm⟩)⟩

/-- For a vertex `z ∈ e`, its part in `pairSingletonPartition G e` is `(e : Set V)`. -/
@[simp]
theorem partOf_pairSingletonPartition_of_mem {V : Type*} [Fintype V] {G : SimpleGraph V}
    (e : Gᶜ.edgeSet) {z : V} (hz : z ∈ e.1) :
    (pairSingletonPartition G e).partOf z = (e.1 : Set V) :=
  StablePartition.partOf_eq_of_mem _ (mem_parts_pairSingletonPartition_iff.mpr (Or.inl rfl)) hz

/-- For a vertex `z ∉ e`, its part in `pairSingletonPartition G e` is the singleton `{z}`. -/
@[simp]
theorem partOf_pairSingletonPartition_of_notMem {V : Type*} [Fintype V] {G : SimpleGraph V}
    (e : Gᶜ.edgeSet) {z : V} (hz : z ∉ e.1) :
    (pairSingletonPartition G e).partOf z = {z} :=
  StablePartition.partOf_eq_of_mem _
    (mem_parts_pairSingletonPartition_iff.mpr (Or.inr (Or.inr ⟨z, hz, rfl⟩)))
    (Set.mem_singleton z)

/-- Left-endpoint `partOf` formula for `pairSingletonPartition` on `s(u, v)`. -/
theorem partOf_pairSingletonPartition_left {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} (h : s(u, v) ∈ Gᶜ.edgeSet) :
    (pairSingletonPartition G ⟨s(u, v), h⟩).partOf u = {u, v} := by
  rw [partOf_pairSingletonPartition_of_mem _ (Sym2.mem_mk_left u v), Sym2.coe_mk]

/-- Right-endpoint `partOf` formula for `pairSingletonPartition` on `s(u, v)`. -/
theorem partOf_pairSingletonPartition_right {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} (h : s(u, v) ∈ Gᶜ.edgeSet) :
    (pairSingletonPartition G ⟨s(u, v), h⟩).partOf v = {u, v} := by
  rw [partOf_pairSingletonPartition_of_mem _ (Sym2.mem_mk_right u v), Sym2.coe_mk]

/-- Injectivity of `pairSingletonPartition G`. -/
theorem pairSingletonPartition_injective {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Function.Injective (pairSingletonPartition G) := by
  intro ⟨e₁, he₁⟩ e₂ h
  induction e₁ using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := (Gᶜ.mem_edgeSet.mp he₁).ne
    have hpart : (pairSingletonPartition G ⟨s(u, v), he₁⟩).partOf u =
        (pairSingletonPartition G e₂).partOf u := congr_arg (·.partOf u) h
    rw [partOf_pairSingletonPartition_left] at hpart
    have hu2 : u ∈ e₂.1 := by
      by_contra hnot; rw [partOf_pairSingletonPartition_of_notMem _ hnot] at hpart
      exact huv (Set.mem_singleton_iff.mp (hpart ▸ Set.mem_insert_of_mem u rfl)).symm
    rw [partOf_pairSingletonPartition_of_mem _ hu2] at hpart
    exact Subtype.ext ((Sym2.mem_and_mem_iff huv).mp
      ⟨hu2, SetLike.mem_coe.mp (hpart ▸ Set.mem_insert_of_mem u rfl)⟩).symm

/-- `pairSingletonPartition G e₁ = pairSingletonPartition G e₂` if and only if `e₁ = e₂`. -/
@[simp]
theorem pairSingletonPartition_inj {V : Type*} [Fintype V] {G : SimpleGraph V}
    {e₁ e₂ : Gᶜ.edgeSet} : pairSingletonPartition G e₁ = pairSingletonPartition G e₂ ↔ e₁ = e₂ :=
  (pairSingletonPartition_injective G).eq_iff

/-- Every vertex `z ∈ e` witnesses `AdjAt` between `singletonPartition G` and
`pairSingletonPartition G e`. -/
theorem adjAt_singletonPartition_pairSingletonPartition_of_mem {V : Type*} [Fintype V]
    {G : SimpleGraph V} (e : Gᶜ.edgeSet) {z : V} (hz : z ∈ e.1) :
    AdjAt G (Fintype.card V) z (singletonPartition G) (pairSingletonPartition G e) := by
  classical
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := (Gᶜ.mem_edgeSet.mp he).ne
    let R : Multiset (Set V) :=
      (Finset.univ.val.filter fun w : V ↦ w ∉ s(u, v)).map fun w : V ↦ ({w} : Set V)
    have hfilt : u ::ₘ v ::ₘ Finset.univ.val.filter (fun w : V ↦ w ∉ s(u, v)) = Finset.univ.val :=
      (Multiset.Nodup.ext (Multiset.nodup_cons.mpr ⟨by simp [huv],
        Multiset.nodup_cons.mpr ⟨by simp, Finset.univ.nodup.filter _⟩⟩) Finset.univ.nodup).mpr
        fun w ↦ by simp [Sym2.mem_iff]; tauto
    have hQ : (singletonPartition G).parts = ({u} : Set V) ::ₘ ({v} : Set V) ::ₘ R := by
      rw [parts_singletonPartition, ← hfilt, Multiset.map_cons, Multiset.map_cons]
    have hP : (pairSingletonPartition G ⟨s(u, v), he⟩).parts = ({u, v} : Set V) ::ₘ ∅ ::ₘ R := by
      rw [parts_pairSingletonPartition, Sym2.coe_mk]
    have hpair := (adjAt_and_adjAt_iff_decomp huv).mpr ⟨R, Or.inr ⟨hP, hQ⟩⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl; exacts [hpair.1, hpair.2]

/-- Every `pairSingletonPartition G e` is adjacent to `singletonPartition G` in `bellGraph G n`. -/
theorem adj_singletonPartition_pairSingletonPartition {V : Type*} [Fintype V]
    {G : SimpleGraph V} (e : Gᶜ.edgeSet) :
    (bellGraph G (Fintype.card V)).Adj (singletonPartition G) (pairSingletonPartition G e) := by
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with
  | _ u v =>
    exact (adjAt_singletonPartition_pairSingletonPartition_of_mem ⟨s(u, v), he⟩
      (Sym2.mem_mk_left u v)).adj

/-- Every `pairSingletonPartition G e` lies in `(bellGraph G n).neighborSet (singletonPartition G)`.
-/
theorem pairSingletonPartition_mem_neighborSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    (e : Gᶜ.edgeSet) :
    pairSingletonPartition G e ∈
      (bellGraph G (Fintype.card V)).neighborSet (singletonPartition G) :=
  adj_singletonPartition_pairSingletonPartition e

/-- A partition `P` is a neighbor of `singletonPartition G` in `bellGraph G n` if and only if
`P = pairSingletonPartition G e` for some nonedge `e : Gᶜ.edgeSet`. -/
theorem mem_neighborSet_singletonPartition_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : StablePartition G (Fintype.card V)} :
    P ∈ (bellGraph G (Fintype.card V)).neighborSet (singletonPartition G) ↔
      ∃ e : Gᶜ.edgeSet, P = pairSingletonPartition G e := by
  refine ⟨fun hP ↦ ?_, fun ⟨e, he⟩ ↦ he ▸ pairSingletonPartition_mem_neighborSet e⟩
  obtain ⟨u, v, huv, hset⟩ := Set.encard_eq_two.mp (encard_adjAt_singletonPartition G hP)
  obtain ⟨hnotadj, _, R, _, _, _, hdecomp⟩ := adjAt_double_edge_decomp
    (hset.symm.subset (Set.mem_insert u {v})) (hset.symm.subset (Set.mem_insert_of_mem u rfl)) huv
  refine ⟨⟨s(u, v), Gᶜ.mem_edgeSet.mpr ((G.compl_adj u v).mpr ⟨huv, hnotadj⟩)⟩,
    StablePartition.eq_of_forall_partOf_eq fun z ↦ ?_⟩
  rcases hdecomp with ⟨hQ, _⟩ | ⟨hP', hQ⟩
  · obtain ⟨w, hw⟩ := mem_parts_singletonPartition_iff.mp (hQ ▸ Multiset.mem_cons_self _ _)
    exact absurd ((Set.mem_singleton_iff.mp (hw ▸ Set.mem_insert u {v})).trans
      (Set.mem_singleton_iff.mp (hw ▸ Set.mem_insert_of_mem u rfl)).symm) huv
  · by_cases hzu : z = u
    · subst hzu; rw [partOf_pairSingletonPartition_left]
      exact P.partOf_eq_of_mem (hP' ▸ Multiset.mem_cons_self _ _) (Set.mem_insert z {v})
    · by_cases hzv : z = v
      · subst hzv; rw [partOf_pairSingletonPartition_right]
        exact P.partOf_eq_of_mem (hP' ▸ Multiset.mem_cons_self _ _) (Set.mem_insert_of_mem u rfl)
      · rw [partOf_pairSingletonPartition_of_notMem _ (by simp [hzu, hzv])]
        have hmemQ := (mem_parts_singletonPartition_iff (G := G)).mpr ⟨z, rfl⟩
        rw [hQ, Multiset.mem_cons, Multiset.mem_cons] at hmemQ
        rcases hmemQ with hzu' | hzv' | hzR
        · exact absurd (Set.mem_singleton_iff.mp (hzu' ▸ Set.mem_singleton z)) hzu
        · exact absurd (Set.mem_singleton_iff.mp (hzv' ▸ Set.mem_singleton z)) hzv
        · exact P.partOf_eq_of_mem
            (hP' ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hzR)) (Set.mem_singleton z)

private theorem eraseVertex_pairSingletonPartition_of_mem {V : Type*} [Fintype V]
    {G : SimpleGraph V} {e : Gᶜ.edgeSet} {v : V} (hv : v ∈ e.1)
    [inst : DecidablePred fun z : V ↦ z ≠ v] :
    (pairSingletonPartition G e).eraseVertex v = (∅ : Set V) ::ₘ
      ((Finset.univ.val.filter fun z : V ↦ z ≠ v).map fun z : V ↦ ({z} : Set V)) := by
  classical
  have hsplit : ∀ {x y : V} (he : s(x, y) ∈ Gᶜ.edgeSet) [DecidablePred fun z : V ↦ z ≠ x],
      (pairSingletonPartition G ⟨s(x, y), he⟩).eraseVertex x = (∅ : Set V) ::ₘ
        ((Finset.univ.val.filter fun z : V ↦ z ≠ x).map fun z : V ↦ ({z} : Set V)) := by
    intro x y he _; have hxy : x ≠ y := (Gᶜ.mem_edgeSet.mp he).ne
    have hmap : ((Finset.univ.val.filter fun z : V ↦ z ∉ s(x, y)).map
        ((· \ {x}) ∘ fun z : V ↦ ({z} : Set V))) =
        (Finset.univ.val.filter fun z : V ↦ z ∉ s(x, y)).map fun z : V ↦ ({z} : Set V) :=
      Multiset.map_congr rfl fun z hz ↦ sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr
        (Set.mem_singleton_iff.not.mpr fun h ↦
          (Multiset.mem_filter.mp hz).2 (h.symm ▸ Sym2.mem_mk_left x y)))
    rw [StablePartition.eraseVertex_def, parts_pairSingletonPartition, Sym2.coe_mk,
      Multiset.map_cons, Multiset.map_cons, Set.insert_sdiff_self_of_notMem (by simp [hxy]),
      Set.empty_sdiff, Multiset.map_map, hmap, Multiset.cons_swap, ← Multiset.map_cons]
    congr 2
    refine (Multiset.Nodup.ext (Multiset.nodup_cons.mpr ⟨by simp, Finset.univ.nodup.filter _⟩)
      (Finset.univ.nodup.filter _)).mpr fun z ↦ by
      simp only [Multiset.mem_cons, Multiset.mem_filter, Finset.mem_val, Finset.mem_univ,
        true_and, Sym2.mem_iff, not_or]
      exact ⟨fun h ↦ h.elim (· ▸ hxy.symm) (·.1),
        fun h ↦ if hzy : z = y then Or.inl hzy else Or.inr ⟨h, hzy⟩⟩
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact @hsplit _ _ he inst
    · have he' : s(v, a) ∈ Gᶜ.edgeSet := by simpa [Sym2.eq_swap] using he
      rw [← show (⟨s(v, a), he'⟩ : Gᶜ.edgeSet) = ⟨s(a, v), he⟩ from Subtype.ext Sym2.eq_swap]
      exact @hsplit _ _ he' inst

/-- Two neighbors `pairSingletonPartition G e₁` and `pairSingletonPartition G e₂` are adjacent in
`bellGraph G n` if and only if `e₁` and `e₂` are adjacent in `Gᶜ.lineGraph`. -/
theorem pairSingletonPartition_adj_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {e₁ e₂ : Gᶜ.edgeSet} :
    (bellGraph G (Fintype.card V)).Adj
        (pairSingletonPartition G e₁) (pairSingletonPartition G e₂) ↔
      Gᶜ.lineGraph.Adj e₁ e₂ := by
  classical
  rw [bellGraph_adj, lineGraph_adj_iff_exists]
  have hmem_of : ∀ {v : V} {a₁ a₂ : Gᶜ.edgeSet},
      AdjAt G (Fintype.card V) v (pairSingletonPartition G a₁) (pairSingletonPartition G a₂) →
      v ∉ a₁.1 → a₁ = a₂ := by
    intro v ⟨e_val, he⟩ a₂ hadj hnot
    induction e_val using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := (Gᶜ.mem_edgeSet.mp he).ne
      have hav : a ≠ v := fun h ↦ hnot (h ▸ Sym2.mem_mk_left a b)
      have hbv : b ≠ v := fun h ↦ hnot (h ▸ Sym2.mem_mk_right a b)
      have her := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq
        hadj.eraseVertex_eq hav
      rw [partOf_pairSingletonPartition_left, sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr
        (by simp [hav.symm, hbv.symm]))] at her
      have hbv2 : b ∈ (pairSingletonPartition G a₂).partOf a :=
        (her ▸ (Set.mem_insert_of_mem a rfl : b ∈ ({a, b} : Set V))).1
      have ha2 : a ∈ a₂.1 := by
        by_contra hna; rw [partOf_pairSingletonPartition_of_notMem _ hna] at hbv2
        exact hab (Set.mem_singleton_iff.mp hbv2).symm
      rw [partOf_pairSingletonPartition_of_mem _ ha2] at hbv2
      exact Subtype.ext ((Sym2.mem_and_mem_iff hab).mp ⟨ha2, hbv2⟩).symm
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨fun heq ↦ hv.ne (congr_arg _ heq), v,
      by_contra fun hnot ↦ hv.ne (congr_arg _ (hmem_of hv hnot)),
      by_contra fun hnot ↦ hv.ne.symm (congr_arg _ (hmem_of hv.symm hnot))⟩,
    fun ⟨hne, v, hv₁, hv₂⟩ ↦ ⟨v, adjAt_iff.mpr ⟨pairSingletonPartition_inj.not.mpr hne, ?_⟩⟩⟩
  rw [eraseVertex_pairSingletonPartition_of_mem hv₁, eraseVertex_pairSingletonPartition_of_mem hv₂]

/-- Proposition `prop:NQ-is-linegraph`: the subgraph of `bellGraph G (Fintype.card V)` induced by
the neighborhood of `singletonPartition G` is isomorphic to `Gᶜ.lineGraph`. -/
noncomputable def neighborSingletonIsoLineGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (bellGraph G (Fintype.card V)).induce
      ((bellGraph G (Fintype.card V)).neighborSet (singletonPartition G)) ≃g Gᶜ.lineGraph :=
  let toNbr : Gᶜ.edgeSet →
      (bellGraph G (Fintype.card V)).neighborSet (singletonPartition G) :=
    fun e ↦ ⟨pairSingletonPartition G e, pairSingletonPartition_mem_neighborSet e⟩
  let hbij : Function.Bijective toNbr :=
    ⟨fun _ _ h ↦ pairSingletonPartition_inj.mp (congrArg Subtype.val h), fun ⟨_, hP⟩ ↦
      let ⟨e, he⟩ := mem_neighborSet_singletonPartition_iff.mp hP; ⟨e, Subtype.ext he.symm⟩⟩
  ({ toEquiv := Equiv.ofBijective toNbr hbij, map_rel_iff' := pairSingletonPartition_adj_iff } :
    Gᶜ.lineGraph ≃g _).symm

/-- Inverse action of `neighborSingletonIsoLineGraph G`. -/
@[simp]
theorem neighborSingletonIsoLineGraph_symm_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (e : Gᶜ.edgeSet) :
    (neighborSingletonIsoLineGraph G).symm e =
      ⟨pairSingletonPartition G e, pairSingletonPartition_mem_neighborSet e⟩ := by rfl

/-- Applying `neighborSingletonIsoLineGraph G` to `pairSingletonPartition G e` recovers `e`. -/
@[simp]
theorem neighborSingletonIsoLineGraph_apply_pairSingletonPartition {V : Type*} [Fintype V]
    (G : SimpleGraph V) (e : Gᶜ.edgeSet) :
    neighborSingletonIsoLineGraph G
        ⟨pairSingletonPartition G e, pairSingletonPartition_mem_neighborSet e⟩ = e := by
  rw [← neighborSingletonIsoLineGraph_symm_apply]
  exact (neighborSingletonIsoLineGraph G).apply_symm_apply e

/-- Reconstructing the partition from `neighborSingletonIsoLineGraph G`. -/
@[simp]
theorem pairSingletonPartition_neighborSingletonIsoLineGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (P : (bellGraph G (Fintype.card V)).neighborSet (singletonPartition G)) :
    pairSingletonPartition G (neighborSingletonIsoLineGraph G P) = P.1 :=
  congrArg Subtype.val ((neighborSingletonIsoLineGraph G).symm_apply_apply P)

/-! ### Distinguishing `K₃` and `K_{1,3}` (`lem:distinguish-triangles`) -/

private noncomputable def tripleSingletonPartition {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u v w : V} (huv : Gᶜ.Adj u v) (huw : Gᶜ.Adj u w) (hvw : Gᶜ.Adj v w) :
    StablePartition G (Fintype.card V) :=
  singleSetWithEmpties G ({u, v, w} : Set V)
    (by
      have h12 := ((G.compl_adj u v).mp huv).2; have h13 := ((G.compl_adj u w).mp huw).2
      have h23 := ((G.compl_adj v w).mp hvw).2
      intro x hx y hy hxy; rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      exacts [absurd rfl hxy, h12, h13, fun h ↦ h12 h.symm, absurd rfl hxy, h23,
        fun h ↦ h13 h.symm, fun h ↦ h23 h.symm, absurd rfl hxy])
    ((∅ : Set V) ::ₘ ({∅} : Multiset (Set V)))
    (fun _ h ↦ (Multiset.mem_cons.mp h).elim id Multiset.mem_singleton.mp)
    (by
      classical
      have hc := card_complSingletons_add ({u, v, w} : Set V) ({u, v, w} : Finset V) fun _ ↦ by simp
      have hcard3 : ({u, v, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv.ne, huw.ne]),
          Finset.card_insert_of_notMem (by simp [hvw.ne]), Finset.card_singleton]
      rw [Multiset.card_cons, Multiset.card_singleton, ← hc, hcard3]; omega)

private theorem parts_tripleSingletonPartition {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u v w : V} (huv : Gᶜ.Adj u v) (huw : Gᶜ.Adj u w) (hvw : Gᶜ.Adj v w) :
    (tripleSingletonPartition G huv huw hvw).parts =
      ({u, v, w} : Set V) ::ₘ (∅ : Set V) ::ₘ (∅ : Set V) ::ₘ
        complSingletons ({u, v, w} : Set V) := by
  change ({u, v, w} : Set V) ::ₘ
      (((∅ : Set V) ::ₘ ({∅} : Multiset (Set V))) + complSingletons ({u, v, w} : Set V)) = _
  rw [Multiset.cons_add, Multiset.singleton_add]

private theorem adj_tripleSingletonPartition_pair {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a b c : V} (hab : Gᶜ.Adj a b) (hac : Gᶜ.Adj a c) (hbc : Gᶜ.Adj b c) :
    (bellGraph G (Fintype.card V)).Adj (tripleSingletonPartition G hab hac hbc)
      (pairSingletonPartition G ⟨s(a, b), hab⟩) := by
  classical
  let R : Multiset (Set V) := (∅ : Set V) ::ₘ complSingletons ({a, b, c} : Set V)
  have hT : (tripleSingletonPartition G hab hac hbc).parts =
      insert c ({a, b} : Set V) ::ₘ (∅ : Set V) ::ₘ R := by
    rw [parts_tripleSingletonPartition]
    exact congr_arg₂ (· ::ₘ ·) (by ext x; simp [or_comm, or_left_comm]) rfl
  have hfilt : Finset.univ.val.filter (fun z : V ↦ z ∉ s(a, b)) =
      c ::ₘ Finset.univ.val.filter (fun z : V ↦ z ∉ ({a, b, c} : Set V)) :=
    (Multiset.Nodup.ext (Finset.univ.nodup.filter _)
      (Multiset.nodup_cons.mpr ⟨by simp, Finset.univ.nodup.filter _⟩)).mpr fun z ↦ by
      simp only [Multiset.mem_filter, Finset.mem_val, Finset.mem_univ, true_and, Sym2.mem_iff,
        Multiset.mem_cons, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun ⟨h1, h2⟩ ↦ if hzc : z = c then Or.inl hzc else Or.inr ⟨h1, h2, hzc⟩,
        fun h ↦ h.elim (fun h ↦ h ▸ ⟨hac.ne.symm, hbc.ne.symm⟩) fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
  have hP : (pairSingletonPartition G ⟨s(a, b), hab⟩).parts =
      ({a, b} : Set V) ::ₘ insert c (∅ : Set V) ::ₘ R := by
    rw [parts_pairSingletonPartition, Sym2.coe_mk, hfilt, Multiset.map_cons,
      ← complSingletons_eq ({a, b, c} : Set V), show insert c (∅ : Set V) = {c} from by ext; simp]
    exact congr_arg (({a, b} : Set V) ::ₘ ·) (Multiset.cons_swap _ _ _)
  refine (adjAt_iff_exists_parts.mpr ⟨{a, b}, ∅, R, ?_, ?_, Set.notMem_empty c, hT, hP⟩).adj
  · exact fun h ↦ (h ▸ (by simp : a ∈ ({a, b} : Set V)) : a ∈ (∅ : Set V))
  · simp [hac.ne.symm, hbc.ne.symm]

/-- Lemma `lem:distinguish-triangles` (Part 1): if `u, v, w` form a triangle in `Gᶜ`, then
`{Q_{uv}, Q_{uw}, Q_{vw}}` has a common neighbor `Q_{uvw} ≠ singletonPartition G` in
`bellGraph G (Fintype.card V)`. -/
theorem exists_common_neighbor_ne_singletonPartition_of_triangle {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v w : V} (huv : Gᶜ.Adj u v) (huw : Gᶜ.Adj u w) (hvw : Gᶜ.Adj v w) :
    ∃ R : StablePartition G (Fintype.card V),
      R ≠ singletonPartition G ∧
      (bellGraph G (Fintype.card V)).Adj R (pairSingletonPartition G ⟨s(u, v), huv⟩) ∧
      (bellGraph G (Fintype.card V)).Adj R (pairSingletonPartition G ⟨s(u, w), huw⟩) ∧
      (bellGraph G (Fintype.card V)).Adj R (pairSingletonPartition G ⟨s(v, w), hvw⟩) := by
  classical
  let R := tripleSingletonPartition G huv huw hvw
  have hne : R ≠ singletonPartition G := fun heq ↦ by
    have hp := congr_arg (·.partOf u) heq
    have huR := R.partOf_eq_of_mem
      (by rw [parts_tripleSingletonPartition]; exact Multiset.mem_cons_self ({u, v, w} : Set V) _)
      (Set.mem_insert u {v, w})
    rw [huR, partOf_singletonPartition] at hp
    exact huv.ne (Set.mem_singleton_iff.mp (hp ▸ (by simp : v ∈ ({u, v, w} : Set V)))).symm
  have hR_eq : ∀ {a b c : V} (hab : Gᶜ.Adj a b) (hac : Gᶜ.Adj a c) (hbc : Gᶜ.Adj b c),
      ({a, b, c} : Set V) = {u, v, w} → tripleSingletonPartition G hab hac hbc = R :=
    fun hab hac hbc hset ↦ StablePartition.ext (by
      rw [parts_tripleSingletonPartition, parts_tripleSingletonPartition, hset])
  refine ⟨R, hne, adj_tripleSingletonPartition_pair huv huw hvw, ?_, ?_⟩
  · have h := adj_tripleSingletonPartition_pair huw huv hvw.symm
    rwa [hR_eq huw huv hvw.symm (by ext x; simp [or_comm])] at h
  · have h := adj_tripleSingletonPartition_pair hvw huv.symm huw.symm
    rwa [hR_eq hvw huv.symm huw.symm (by ext x; simp [or_comm, or_left_comm])] at h

private theorem adjAt_pairSingletonPartition_pair_eq_singleton {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a b x : V} (hab : a ≠ b) (hax : Gᶜ.Adj a x) (hbx : Gᶜ.Adj b x) :
    {z : V | AdjAt G (Fintype.card V) z
      (pairSingletonPartition G ⟨s(a, x), hax⟩)
      (pairSingletonPartition G ⟨s(b, x), hbx⟩)} = {x} := by
  classical
  let Qax := pairSingletonPartition G ⟨s(a, x), hax⟩
  let Qbx := pairSingletonPartition G ⟨s(b, x), hbx⟩
  have hne_Q : Qax ≠ Qbx := fun heq ↦ by
    rcases Sym2.eq_iff.mp (congr_arg Subtype.val (pairSingletonPartition_inj.mp heq)) with
      ⟨h1, _⟩ | ⟨_, h2⟩
    exacts [hab h1, hbx.ne h2.symm]
  have hx_adj : AdjAt G (Fintype.card V) x Qax Qbx := adjAt_iff.mpr ⟨hne_Q, by
    rw [eraseVertex_pairSingletonPartition_of_mem (Sym2.mem_mk_right a x),
      eraseVertex_pairSingletonPartition_of_mem (Sym2.mem_mk_right b x)]⟩
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hz ↦ by_contra fun hzx ↦ ?_, fun h ↦ by rw [h]; exact hx_adj⟩
  have her := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq hz.eraseVertex_eq
    (fun h ↦ hzx h.symm)
  rw [partOf_pairSingletonPartition_right (Gᶜ.mem_edgeSet.mpr hax),
    partOf_pairSingletonPartition_right (Gᶜ.mem_edgeSet.mpr hbx)] at her
  have ha_in : a ∈ ({b, x} : Set V) \ {z} := by
    rw [← her]; refine ⟨Set.mem_insert a {x}, fun h ↦ hbx.ne ?_⟩
    have her_b := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq hz.eraseVertex_eq
      (fun h' ↦ hab ((Set.mem_singleton_iff.mp h).trans h'.symm))
    rw [partOf_pairSingletonPartition_of_notMem _ (by simp [hab.symm, hbx.ne]),
      partOf_pairSingletonPartition_left (Gᶜ.mem_edgeSet.mpr hbx)] at her_b
    exact (Set.mem_singleton_iff.mp ((her_b ▸ ⟨Set.mem_insert_of_mem b rfl,
      fun h' ↦ hzx h'.symm⟩ : x ∈ ({b} : Set V) \ {z}).1)).symm
  rcases Set.mem_insert_iff.mp ha_in.1 with rfl | hax_eq
  exacts [hab rfl, hax.ne (Set.mem_singleton_iff.mp hax_eq)]

private theorem pairSingletonPartition_pair_ne {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a b x : V} (hab : a ≠ b) (hbx : b ≠ x) (hax : Gᶜ.Adj a x) (hbx' : Gᶜ.Adj b x) :
    pairSingletonPartition G ⟨s(a, x), hax⟩ ≠ pairSingletonPartition G ⟨s(b, x), hbx'⟩ := by
  intro heq
  rcases Sym2.eq_iff.mp (congr_arg Subtype.val (pairSingletonPartition_inj.mp heq)) with
    ⟨h1, _⟩ | ⟨_, h2⟩
  exacts [hab h1, hbx h2.symm]

private theorem realizers_of_cyclic_or_radial {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {A B C : StablePartition G k} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (h : IsCyclicTTriangle ({A, B, C} : Set (StablePartition G k)) ∨
      IsRadialTTriangle ({A, B, C} : Set (StablePartition G k))) :
    ∃ z₁ z₂ z₃ : V, z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧
      AdjAt G k z₁ A B ∧ AdjAt G k z₂ B C ∧ AdjAt G k z₃ C A ∧
      G.IsIndepSet ({z₁, z₂, z₃} : Set V) := by
  have hcore : ∀ (P₁ P₂ P₃ : StablePartition G k) (v₁ v₂ v₃ : V),
      ({A, B, C} : Set (StablePartition G k)) = {P₁, P₂, P₃} →
      v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
      AdjAt G k v₃ P₁ P₂ → AdjAt G k v₁ P₂ P₃ → AdjAt G k v₂ P₃ P₁ →
      G.IsIndepSet ({v₁, v₂, v₃} : Set V) →
      ∃ z₁ z₂ z₃ : V, z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧
        AdjAt G k z₁ A B ∧ AdjAt G k z₂ B C ∧ AdjAt G k z₃ C A ∧
        G.IsIndepSet ({z₁, z₂, z₃} : Set V) := by
    intro P₁ P₂ P₃ v₁ v₂ v₃ hEq hv12 hv13 hv23 hv₃ hv₁ hv₂ hind
    have hA : A ∈ ({P₁, P₂, P₃} : Set _) := hEq ▸ by simp
    have hB : B ∈ ({P₁, P₂, P₃} : Set _) := hEq ▸ by simp
    have hC : C ∈ ({P₁, P₂, P₃} : Set _) := hEq ▸ by simp
    have hp : ∀ {x y z : V}, ({x, y, z} : Set V) = {v₁, v₂, v₃} →
        G.IsIndepSet ({x, y, z} : Set V) := (· ▸ hind)
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      rcases hC with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hAB | exact absurd rfl hAC | exact absurd rfl hBC
        | exact ⟨v₃, v₁, v₂, hv13.symm, hv23.symm, hv12, hv₃, hv₁, hv₂,
            hp (by ext; simp [or_comm, or_left_comm])⟩
        | exact ⟨v₂, v₁, v₃, hv12.symm, hv23, hv13, hv₂.symm, hv₁.symm, hv₃.symm,
            hp (by ext; simp [or_left_comm])⟩
        | exact ⟨v₃, v₂, v₁, hv23.symm, hv13.symm, hv12.symm, hv₃.symm, hv₂.symm, hv₁.symm,
            hp (by ext; simp [or_comm, or_left_comm])⟩
        | exact ⟨v₁, v₂, v₃, hv12, hv13, hv23, hv₁, hv₂, hv₃, hp rfl⟩
        | exact ⟨v₂, v₃, v₁, hv23, hv12.symm, hv13.symm, hv₂, hv₃, hv₁,
            hp (by ext; simp [or_comm, or_left_comm])⟩
        | exact ⟨v₁, v₃, v₂, hv13, hv12, hv23.symm, hv₁.symm, hv₃.symm, hv₂.symm,
            hp (by ext; simp [or_comm])⟩
  rw [isCyclicTTriangle_iff, isRadialTTriangle_iff] at h
  rcases h with ⟨hT, P₁, P₂, P₃, v₁, v₂, v₃, hEq, _, _, _, hv12, hv13, hv23, hv₃, hv₁, hv₂, _⟩ |
      ⟨_, P₁, P₂, P₃, v₁, v₂, v₃, hEq, _, _, _, hv12, hv13, hv23, hv₃, hv₁, hv₂, htrip⟩
  · exact hcore P₁ P₂ P₃ v₁ v₂ v₃ hEq hv12 hv13 hv23 hv₃ hv₁ hv₂
      (indep_realizers_of_isTTriangle (hEq ▸ (isTTriangle_iff.mp hT).1) hv12 hv13 hv23 hv₃ hv₁ hv₂)
  · exact hcore P₁ P₂ P₃ v₁ v₂ v₃ hEq hv12 hv13 hv23 hv₃ hv₁ hv₂ (P₁.isIndepSet_of_mem htrip)

private theorem not_isTTriangle_pairSingletonPartition_pair {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a b x : V} (hab : G.Adj a b) (hax : Gᶜ.Adj a x) (hbx : Gᶜ.Adj b x)
    {R : StablePartition G (Fintype.card V)} (hRa : R ≠ pairSingletonPartition G ⟨s(a, x), hax⟩)
    (hRb : R ≠ pairSingletonPartition G ⟨s(b, x), hbx⟩) :
    ¬ IsTTriangle ({pairSingletonPartition G ⟨s(a, x), hax⟩,
      pairSingletonPartition G ⟨s(b, x), hbx⟩, R} : Set (StablePartition G (Fintype.card V))) := by
  intro hT
  obtain ⟨z₁, z₂, z₃, hz12, hz13, _, hadj1, hadj2, hadj3, hind⟩ :=
    realizers_of_cyclic_or_radial (pairSingletonPartition_pair_ne hab.ne hbx.ne hax hbx)
      hRa.symm hRb.symm (triple_vertex hT)
  have hz1x : z₁ = x := Set.mem_singleton_iff.mp
    ((adjAt_pairSingletonPartition_pair_eq_singleton hab.ne hax hbx).subset hadj1)
  have hmem_pair : ∀ {y y' z' z'' : V} (hyx : Gᶜ.Adj y x) (hy'x : Gᶜ.Adj y' x),
      y ≠ y' → x ≠ z' → x ≠ z'' →
      AdjAt G (Fintype.card V) z' R (pairSingletonPartition G ⟨s(y, x), hyx⟩) →
      AdjAt G (Fintype.card V) z'' R (pairSingletonPartition G ⟨s(y', x), hy'x⟩) →
      y = z' ∨ y = z'' := by
    intro y y' z' z'' hyx hy'x hyy' hxz' hxz'' hR1 hR2
    by_contra hnot; rw [not_or] at hnot
    have h1 := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq hR1.eraseVertex_eq hnot.1
    have h2 := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq hR2.eraseVertex_eq hnot.2
    have hdx : ({y, x} : Set V) \ {z'} = {y, x} := sdiff_eq_left.mpr
      (Set.disjoint_singleton_right.mpr (by simp [Ne.symm hnot.1, hxz'.symm]))
    rw [partOf_pairSingletonPartition_left (Gᶜ.mem_edgeSet.mpr hyx), hdx] at h1
    have hx_in : x ∈ (pairSingletonPartition G ⟨s(y', x), hy'x⟩).partOf y \ {z''} := by
      rw [← h2]; exact ⟨(h1.symm.subset (Set.mem_insert_of_mem y rfl)).1, hxz''⟩
    rw [partOf_pairSingletonPartition_of_notMem _ (by simp [hyy', hyx.ne])] at hx_in
    exact hyx.ne (Set.mem_singleton_iff.mp hx_in.1).symm
  have ha_mem := hmem_pair hax hbx hab.ne (hz1x ▸ hz13) (hz1x ▸ hz12) hadj3 hadj2.symm
  have hb_mem := hmem_pair hbx hax hab.ne' (hz1x ▸ hz12) (hz1x ▸ hz13) hadj2.symm hadj3
  exact hind (by rcases ha_mem with rfl | rfl <;> simp)
    (by rcases hb_mem with rfl | rfl <;> simp) hab.ne hab

/-- Lemma `lem:distinguish-triangles` (Part 2): if `{u, v, w, x}` induces a `K_{1,3}` component
in `Gᶜ` centered at `x`, then `singletonPartition G` is the unique common neighbor of
`{Q_{ux}, Q_{vx}, Q_{wx}}` in `bellGraph G (Fintype.card V)`. -/
theorem eq_singletonPartition_of_common_neighbor_claw {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v w x : V}
    (hux : Gᶜ.Adj u x) (hvx : Gᶜ.Adj v x) (hwx : Gᶜ.Adj w x)
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
    (hcomp : ∀ z : V, z ≠ u → z ≠ v → z ≠ w → z ≠ x → ¬ Gᶜ.Adj x z)
    {R : StablePartition G (Fintype.card V)}
    (hRu : (bellGraph G (Fintype.card V)).Adj R (pairSingletonPartition G ⟨s(u, x), hux⟩))
    (hRv : (bellGraph G (Fintype.card V)).Adj R (pairSingletonPartition G ⟨s(v, x), hvx⟩))
    (hRw : (bellGraph G (Fintype.card V)).Adj R (pairSingletonPartition G ⟨s(w, x), hwx⟩)) :
    R = singletonPartition G := by
  classical
  let Qux := pairSingletonPartition G ⟨s(u, x), hux⟩
  let Qvx := pairSingletonPartition G ⟨s(v, x), hvx⟩
  let Qwx := pairSingletonPartition G ⟨s(w, x), hwx⟩
  let K : Set (StablePartition G (Fintype.card V)) := {Qux, Qvx, Qwx, R}
  have hQ12 := pairSingletonPartition_pair_ne huv.ne hvx.ne hux hvx
  have hQ13 := pairSingletonPartition_pair_ne huw.ne hwx.ne hux hwx
  have hQ23 := pairSingletonPartition_pair_ne hvw.ne hwx.ne hvx hwx
  have hRu' : R ≠ Qux := hRu.ne; have hRv' : R ≠ Qvx := hRv.ne; have hRw' : R ≠ Qwx := hRw.ne
  have hx12 : AdjAt G (Fintype.card V) x Qux Qvx :=
    (adjAt_pairSingletonPartition_pair_eq_singleton huv.ne hux hvx).symm.subset rfl
  have hx13 : AdjAt G (Fintype.card V) x Qux Qwx :=
    (adjAt_pairSingletonPartition_pair_eq_singleton huw.ne hux hwx).symm.subset rfl
  have hx23 : AdjAt G (Fintype.card V) x Qvx Qwx :=
    (adjAt_pairSingletonPartition_pair_eq_singleton hvw.ne hvx hwx).symm.subset rfl
  have hK_cl : (bellGraph G (Fintype.card V)).IsClique K := fun A hA B hB hAB ↦ by
    rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hAB | exact hx12.adj | exact hx12.adj.symm |
        exact hx13.adj | exact hx13.adj.symm | exact hx23.adj | exact hx23.adj.symm |
        exact hRu | exact hRu.symm | exact hRv | exact hRv.symm | exact hRw | exact hRw.symm
  have hK3 : ({Qux, Qvx, Qwx} : Set (StablePartition G (Fintype.card V))).encard = 3 :=
    Set.encard_eq_three.mpr ⟨Qux, Qvx, Qwx, hQ12, hQ13, hQ23, rfl⟩
  have hdiff : ∀ {A B C D : StablePartition G (Fintype.card V)},
      (∀ P, P ∈ K ↔ P = A ∨ P = B ∨ P = C ∨ P = D) →
      A ≠ B → A ≠ C → A ≠ D → K \ {A} = {B, C, D} := fun hmem h1 h2 h3 ↦ by
    ext P; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, hmem P]
    exact ⟨fun ⟨h, hne⟩ ↦ by rcases h with rfl | h; exacts [absurd rfl hne, h],
      fun h ↦ ⟨Or.inr h, by rcases h with rfl | rfl | rfl; exacts [h1.symm, h2.symm, h3.symm]⟩⟩
  have hKR : K \ {R} = {Qux, Qvx, Qwx} := hdiff (fun _ ↦ by simp [K]; tauto) hRu' hRv' hRw'
  have hK4 : K.encard = 4 := by
    have hKeq : K = insert R {Qux, Qvx, Qwx} := by ext P; simp [K]; tauto
    rw [hKeq, Set.encard_insert_of_notMem (by simp [hRu', hRv', hRw']), hK3]; rfl
  have hkillT : ∀ P₀ ∈ K, IsTTriangle (K \ {P₀}) → False := fun P₀ hP₀ hT ↦ by
    rcases hP₀ with rfl | rfl | rfl | hEq
    · exact not_isTTriangle_pairSingletonPartition_pair hvw hvx hwx hRv' hRw'
        ((hdiff (fun _ ↦ by simp [K]; tauto) hQ12 hQ13 hRu'.symm) ▸ hT)
    · exact not_isTTriangle_pairSingletonPartition_pair huw hux hwx hRu' hRw'
        ((hdiff (fun _ ↦ by simp [K]; tauto) hQ12.symm hQ23 hRv'.symm) ▸ hT)
    · exact not_isTTriangle_pairSingletonPartition_pair huv hux hvx hRu' hRv'
        ((hdiff (fun _ ↦ by simp [K]; tauto) hQ13.symm hQ23.symm hRw'.symm) ▸ hT)
    · rw [Set.mem_singleton_iff.mp hEq, hKR] at hT
      exact (isTTriangle_iff.mp hT).1.not_isSClique
        (isSClique_iff_forall.mpr ⟨x, fun A hA B hB hAB ↦
          by rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
            first | exact absurd rfl hAB | exact hx12 | exact hx12.symm |
              exact hx13 | exact hx13.symm | exact hx23 | exact hx23.symm⟩)
  have hS : IsSClique K := by
    rcases @clique_classification_cases V ⟨x⟩ G (Fintype.card V) K hK_cl ⟨R, by simp [K]⟩ with
      hC | hRad | hSp | hFu | hS
    · exfalso; have h3 := (isTTriangle_iff.mp hC.isTTriangle).2; rw [hK4] at h3; contradiction
    · exfalso; have h3 := (isTTriangle_iff.mp hRad.isTTriangle).2; rw [hK4] at h3; contradiction
    · exfalso; obtain ⟨_, _, P₀, hP₀, hT, _⟩ := isSplitTTetrahedron_iff.mp hSp
      exact hkillT P₀ hP₀ hT
    · exfalso; obtain ⟨_, _, hT⟩ := isFusedTTetrahedron_iff.mp hFu
      exact hkillT R (by simp [K]) (hT (K \ {R}) Set.sdiff_subset (by rw [hKR, hK3]))
    · exact hS
  obtain ⟨_, a, ha⟩ := isSClique_iff.mp hS
  have hax_eq : x = a := anchor_uniqueness_triple hQ23 hx12 hx13
    (ha (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) hQ12)
    (ha (Set.mem_insert _ _) (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) hQ13)
  have hadjR : AdjAt G (Fintype.card V) x R Qux := hax_eq ▸
    ha (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
      (Set.mem_insert _ _) hRu'
  have hRsdiff : ∀ z : V, z ≠ x → R.partOf z \ {x} = {z} := fun z hzx ↦ by
    have her := StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq hadjR.eraseVertex_eq hzx
    by_cases hzu : z = u
    · subst hzu; rw [her, partOf_pairSingletonPartition_left (Gᶜ.mem_edgeSet.mpr hux),
        Set.pair_comm, Set.insert_sdiff_self_of_notMem (by simp [hzx.symm])]
    · rw [her, partOf_pairSingletonPartition_of_notMem _ (by simp [hzu, hzx]),
        sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr
          (Set.mem_singleton_iff.not.mpr hzx.symm))]
  have hRx_sub : R.partOf x ⊆ {u, v, w, x} := fun z hz ↦ by
    by_cases hzx : z = x
    · exact hzx ▸ by simp
    · by_contra hnot; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      exact hcomp z hnot.1 hnot.2.1 hnot.2.2.1 hzx ((G.compl_adj x z).mpr
        ⟨Ne.symm hzx, R.not_adj_of_mem_same_part (R.partOf_mem x) (R.mem_partOf_self x) hz⟩)
  have hnot_part : ∀ {y y₁ y₂ : V} (hyx : Gᶜ.Adj y x),
      R ≠ pairSingletonPartition G ⟨s(y, x), hyx⟩ → G.Adj y y₁ → G.Adj y y₂ →
      ({y, y₁, y₂} : Set V) = {u, v, w} → y ∉ R.partOf x := by
    intro y y₁ y₂ hyx hRy hy1 hy2 hset hyR
    have hpart : R.partOf x = {y, x} := Set.Subset.antisymm
      (fun z hz ↦ by
        have hmem : z ∈ ({u, v, w} : Set V) ∨ z = x := by
          simpa [Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc] using hRx_sub hz
        rw [← hset] at hmem
        rcases hmem with (rfl | rfl | rfl) | rfl
        exacts [Set.mem_insert _ _, absurd hz (fun h ↦ R.not_adj_of_mem_same_part
            (R.partOf_mem x) hyR h hy1),
          absurd hz (fun h ↦ R.not_adj_of_mem_same_part (R.partOf_mem x) hyR h hy2),
          Set.mem_insert_of_mem _ rfl])
      (fun z hz ↦ (Set.mem_insert_iff.mp hz).elim (fun h ↦ h ▸ hyR)
        fun h ↦ (Set.mem_singleton_iff.mp h) ▸ R.mem_partOf_self x)
    refine hRy (StablePartition.eq_of_forall_partOf_eq fun z ↦ ?_)
    by_cases hzx : z = x
    · subst hzx; rw [hpart, partOf_pairSingletonPartition_right (Gᶜ.mem_edgeSet.mpr hyx)]
    · by_cases hzy : z = y
      · subst hzy; rw [R.partOf_eq_of_mem (R.partOf_mem x) hyR, hpart,
          partOf_pairSingletonPartition_left (Gᶜ.mem_edgeSet.mpr hyx)]
      · have hx_not : x ∉ R.partOf z := fun hxR ↦
          (Set.mem_insert_iff.mp (hpart ▸ R.mem_partOf_iff.mpr
            (R.mem_partOf_iff.mp hxR).symm)).elim hzy fun h ↦ hzx (Set.mem_singleton_iff.mp h)
        rw [← sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hx_not), hRsdiff z hzx,
          partOf_pairSingletonPartition_of_notMem _ (by simp [hzy, hzx])]
  have huR := hnot_part hux hRu' huv huw rfl
  have hvR := hnot_part hvx hRv' huv.symm hvw (by ext; simp; tauto)
  have hwR := hnot_part hwx hRw' huw.symm hvw.symm (by ext; simp; tauto)
  have hpart_x : R.partOf x = {x} := Set.Subset.antisymm
    (fun z hz ↦ by
      rcases hRx_sub hz with rfl | rfl | rfl | rfl
      exacts [absurd hz huR, absurd hz hvR, absurd hz hwR, rfl])
    (Set.singleton_subset_iff.mpr (R.mem_partOf_self x))
  symm; refine singletonPartition_eq_of_forall_partOf_singleton fun z ↦ ?_
  by_cases hzx : z = x
  · exact hzx ▸ hpart_x
  · have hx_not : x ∉ R.partOf z := fun hxR ↦ hzx
      (Set.mem_singleton_iff.mp (hpart_x ▸ R.mem_partOf_iff.mpr (R.mem_partOf_iff.mp hxR).symm))
    rw [← sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hx_not), hRsdiff z hzx]

/-! ### Universal-Free Core and Reconstruction (`thm:general-reconstruction-multigraph:intro`) -/

private theorem isUniversal_induce_compl_iff {V : Type*} {G : SimpleGraph V} {w : V}
    (hw : G.IsUniversal w) (u : ({w}ᶜ : Set V)) :
    (G.induce ({w}ᶜ : Set V)).IsUniversal u ↔ G.IsUniversal u.1 :=
  ⟨fun hu v huv ↦ by
      classical
      exact if hvw : v = w then hvw ▸ (hw (Ne.symm u.2)).symm
        else hu (w := ⟨v, hvw⟩) fun heq ↦ huv (congr_arg Subtype.val heq),
    fun hu v huv ↦ hu fun heq ↦ huv (Subtype.ext heq)⟩

private def universalCoreInduceComplIso {V : Type*} {G : SimpleGraph V} {w : V}
    (hw : G.IsUniversal w) : universalCore (G.induce ({w}ᶜ : Set V)) ≃g universalCore G where
  toEquiv :=
    { toFun := fun u ↦ ⟨u.1.1, fun hu ↦ u.2 ((isUniversal_induce_compl_iff hw u.1).mpr hu)⟩
      invFun := fun v ↦
        have hvw : v.1 ≠ w := fun h ↦ v.2 (h ▸ hw)
        ⟨⟨v.1, hvw⟩, fun hv ↦ v.2 ((isUniversal_induce_compl_iff hw ⟨v.1, hvw⟩).mp hv)⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  map_rel_iff' := Iff.rfl

private noncomputable def bellMultigraphIsoCast {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {k₁ k₂ k₁' k₂' : ℕ} (h₁ : k₁ = k₁') (h₂ : k₂ = k₂')
    (Φ : (bellMultigraph G₁ k₁).Iso (bellMultigraph G₂ k₂)) :
    (bellMultigraph G₁ k₁').Iso (bellMultigraph G₂ k₂') := by subst h₁ h₂; exact Φ

private theorem bellMultigraph_iso_universalCore_aux.{u} (n : ℕ) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
      [Fintype {v : V // v ∈ G.universalVertsᶜ}], Fintype.card V = n →
      Nonempty ((bellMultigraph G (Fintype.card V)).Iso
        (bellMultigraph (universalCore G)
          (Fintype.card {v : V // v ∈ G.universalVertsᶜ}))) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ hn; classical
    by_cases hex : ∃ w : V, G.IsUniversal w
    · obtain ⟨w, hw⟩ := hex
      let V' := ({w}ᶜ : Set V); let G' : SimpleGraph V' := G.induce ({w}ᶜ : Set V)
      have hcard' : Fintype.card V' + 1 = Fintype.card V := by
        have h1 : Fintype.card {v : V // v = w} = 1 := Fintype.card_unique
        have hcompl := Fintype.card_subtype_compl (fun v : V ↦ v = w)
        change Fintype.card {v : V // ¬ v = w} = Fintype.card V - Fintype.card {v : V // v = w}
          at hcompl
        rw [h1] at hcompl; have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
        change Fintype.card {v : V // ¬ v = w} + 1 = Fintype.card V; omega
      obtain ⟨Φ₂⟩ := ih (Fintype.card V') (by omega) G' rfl
      let Φ₁ := bellMultigraphIsoCast hcard' rfl (bellMultigraphUniversalIso hw (Fintype.card V'))
      let eCore := universalCoreInduceComplIso hw
      exact ⟨(Φ₁.trans Φ₂).trans (bellMultigraphIsoCast rfl (Fintype.card_congr eCore.toEquiv)
        (bellMultigraphCongr eCore (Fintype.card {v : V' // v ∈ G'.universalVertsᶜ})))⟩
    · have huniv : G.universalVertsᶜ = Set.univ := by
        ext v; simp only [Set.mem_compl_iff, Set.mem_univ, iff_true, universalVerts,
          Set.mem_ofPred_eq]; exact fun hv ↦ hex ⟨v, hv⟩
      let eCore : G ≃g universalCore G :=
        { toEquiv := { toFun := fun v ↦ ⟨v, huniv ▸ Set.mem_univ v⟩, invFun := fun v ↦ v.1
                       left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Subtype.ext rfl }
          map_rel_iff' := Iff.rfl }
      exact ⟨bellMultigraphIsoCast rfl (Fintype.card_congr eCore.toEquiv)
        (bellMultigraphCongr eCore (Fintype.card V))⟩

/-- Peeling all universal vertices yields a Bell multigraph isomorphism between
`bellMultigraph G (Fintype.card V)` and the Bell multigraph of `universalCore G`. -/
theorem bellMultigraph_iso_universalCore {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype {v : V // v ∈ G.universalVertsᶜ}] :
    Nonempty ((bellMultigraph G (Fintype.card V)).Iso
      (bellMultigraph (universalCore G) (Fintype.card {v : V // v ∈ G.universalVertsᶜ}))) :=
  bellMultigraph_iso_universalCore_aux (Fintype.card V) G rfl

private theorem universalCore_compl_neighborSet_nonempty {V : Type*} (G : SimpleGraph V)
    (u : {v : V // v ∈ G.universalVertsᶜ}) : (((universalCore G)ᶜ).neighborSet u).Nonempty := by
  have hnu : ¬ G.IsUniversal u.1 := u.2; simp only [IsUniversal, not_forall] at hnu
  obtain ⟨w, huw, hnotadj⟩ := hnu
  exact ⟨⟨w, fun hwu ↦ hnotadj (hwu huw.symm).symm⟩, fun h ↦ huw (congr_arg Subtype.val h), hnotadj⟩

private theorem mem_universalVerts_compl_of_compl_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : Gᶜ.Adj u v) : u ∈ G.universalVertsᶜ := fun hu ↦
  ((G.compl_adj u v).mp h).2 (hu ((G.compl_adj u v).mp h).1)

private noncomputable def coreComplLineGraphIso {V : Type*} (G : SimpleGraph V) :
    (universalCore G)ᶜ.lineGraph ≃g Gᶜ.lineGraph :=
  let toEdge : (universalCore G)ᶜ.edgeSet → Gᶜ.edgeSet := fun e ↦
    ⟨e.1.map Subtype.val, by
      rcases e with ⟨e_val, he⟩
      induction e_val using Sym2.ind with
      | _ u v =>
        have he' := ((universalCore G).compl_adj u v).mp ((universalCore G)ᶜ.mem_edgeSet.mp he)
        exact Gᶜ.mem_edgeSet.mpr
          ((G.compl_adj u.1 v.1).mpr ⟨fun h ↦ he'.1 (Subtype.ext h), he'.2⟩)⟩
  have hbij : Function.Bijective toEdge :=
    ⟨fun _ _ h ↦ Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)),
     fun e ↦ by
      rcases e with ⟨e_val, he⟩
      induction e_val using Sym2.ind with
      | _ u v =>
        have hadj : Gᶜ.Adj u v := Gᶜ.mem_edgeSet.mp he
        exact ⟨⟨s(⟨u, mem_universalVerts_compl_of_compl_adj hadj⟩,
          ⟨v, mem_universalVerts_compl_of_compl_adj hadj.symm⟩),
          ((universalCore G).compl_adj _ _).mpr
            ⟨fun h ↦ hadj.ne (congrArg Subtype.val h), ((G.compl_adj u v).mp hadj).2⟩⟩,
          Subtype.ext rfl⟩⟩
  { toEquiv := Equiv.ofBijective toEdge hbij
    map_rel_iff' := fun {e₁ e₂} ↦ by
      rw [lineGraph_adj_iff_exists, lineGraph_adj_iff_exists]
      refine ⟨fun ⟨hne, v, hv₁, hv₂⟩ ↦ ?_, fun ⟨hne, u, hu₁, hu₂⟩ ↦
        ⟨fun h ↦ hne (hbij.1 h), u.1, Sym2.mem_map.mpr ⟨u, hu₁, rfl⟩,
          Sym2.mem_map.mpr ⟨u, hu₂, rfl⟩⟩⟩
      obtain ⟨u₁, hu1_mem, hu1_eq⟩ := Sym2.mem_map.mp (hv₁ : v ∈ e₁.1.map Subtype.val)
      obtain ⟨u₂, hu2_mem, hu2_eq⟩ := Sym2.mem_map.mp (hv₂ : v ∈ e₂.1.map Subtype.val)
      exact ⟨fun h ↦ hne (congrArg toEdge h), u₁, hu1_mem,
        (Subtype.ext (hu1_eq.trans hu2_eq.symm)) ▸ hu2_mem⟩ }

private theorem coreComplLineGraphIso_apply_val {V : Type*} (G : SimpleGraph V)
    (e : (universalCore G)ᶜ.edgeSet) :
    (coreComplLineGraphIso G e).1 = e.1.map Subtype.val := by rfl

private theorem exists_bellMultigraph_iso_singletonPartition {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (Φ : (bellMultigraph G₁ (Fintype.card V₁)).Iso (bellMultigraph G₂ (Fintype.card V₂))) :
    ∃ ψ₀ : bellGraph G₁ (Fintype.card V₁) ≃g bellGraph G₂ (Fintype.card V₂),
      ψ₀ (singletonPartition G₁) = singletonPartition G₂ := by
  classical
  cases nonempty_fintype (StablePartition G₁ (Fintype.card V₁))
  cases nonempty_fintype (StablePartition G₂ (Fintype.card V₂))
  let φ := bellMultigraphIsoToBellGraphIso Φ; let P₂ := φ (singletonPartition G₁)
  have hP₂ : IsTotallyDoubled G₂ (Fintype.card V₂) P₂ :=
    (isTotallyDoubled_bellMultigraphIso_iff Φ (singletonPartition G₁)).mp
      (singletonPartition_isTotallyDoubled G₁)
  have hdeg_iso : ∀ Q₁, (bellGraph G₁ (Fintype.card V₁)).degree Q₁ =
      (bellGraph G₂ (Fintype.card V₂)).degree (φ Q₁) := fun Q₁ ↦ by
    simp only [← SimpleGraph.card_neighborSet_eq_degree]
    exact Fintype.card_congr (φ.mapNeighborSet Q₁)
  have hmax : ∀ Q₂, IsTotallyDoubled G₂ (Fintype.card V₂) Q₂ →
      (bellGraph G₂ (Fintype.card V₂)).degree Q₂ ≤ (bellGraph G₂ (Fintype.card V₂)).degree P₂ := by
    intro Q₂ hQ₂; let Q₁ := φ.symm Q₂
    have hQ₁ : IsTotallyDoubled G₁ (Fintype.card V₁) Q₁ :=
      (isTotallyDoubled_bellMultigraphIso_iff Φ Q₁).mpr (by simpa [Q₁, φ] using hQ₂)
    have h1 : (bellGraph G₁ (Fintype.card V₁)).degree Q₁ ≤
        (bellGraph G₁ (Fintype.card V₁)).degree (singletonPartition G₁) := by
      rw [degree_eq_ncard_totallyDoubledEdgeSet hQ₁, ← SimpleGraph.ncard_neighborSet,
        ncard_neighborSet_singletonPartition]
      exact Set.ncard_le_ncard (totallyDoubledEdgeSet_subset_compl_edgeSet G₁ Q₁) (Set.toFinite _)
    have h2 := hdeg_iso Q₁; dsimp only [Q₁] at h2; rw [φ.apply_symm_apply] at h2
    change (bellGraph G₁ (Fintype.card V₁)).degree Q₁ =
      (bellGraph G₂ (Fintype.card V₂)).degree Q₂ at h2
    rw [← h2, ← hdeg_iso (singletonPartition G₁)]; exact h1
  obtain ⟨Θ, hΘ⟩ := exists_bellMultigraph_aut_apply_eq_singletonPartition hP₂ hmax
  exact ⟨φ.trans (bellMultigraphIsoToBellGraphIso Θ),
    by simpa [φ, P₂] using congrArg Subtype.val hΘ⟩

private noncomputable def inducedLineGraphIso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (ψ₀ : bellGraph G₁ (Fintype.card V₁) ≃g bellGraph G₂ (Fintype.card V₂))
    (hψ₀ : ψ₀ (singletonPartition G₁) = singletonPartition G₂) :
    G₁ᶜ.lineGraph ≃g G₂ᶜ.lineGraph :=
  ((neighborSingletonIsoLineGraph G₁).symm.trans (ψ₀.induce (Set.BijOn.mk
    (fun _ hP ↦ hψ₀ ▸ (ψ₀.apply_mem_neighborSet_iff).mpr hP) (Set.injOn_of_injective ψ₀.injective)
    (fun Q hQ ↦ ⟨ψ₀.symm Q, (ψ₀.apply_mem_neighborSet_iff).mp (by simpa [hψ₀] using hQ),
      ψ₀.apply_symm_apply Q⟩)))).trans (neighborSingletonIsoLineGraph G₂)

private theorem starGraph_fin4_edge_cases (e : (starGraph (0 : Fin 4)).edgeSet) :
    e = ⟨s(0, 1), by simp⟩ ∨ e = ⟨s(0, 2), by simp⟩ ∨ e = ⟨s(0, 3), by simp⟩ := by
  rcases e with ⟨e_val, he⟩
  induction e_val using Sym2.ind with
  | _ i j => rw [mem_edgeSet, starGraph_adj] at he; fin_cases i <;> fin_cases j <;>
    simp_all [Subtype.ext_iff, Sym2.eq_swap]

private theorem not_k3_and_k13_components {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (ψ₀ : bellGraph G₁ (Fintype.card V₁) ≃g bellGraph G₂ (Fintype.card V₂))
    (hψ₀ : ψ₀ (singletonPartition G₁) = singletonPartition G₂)
    (c : (universalCore G₁)ᶜ.ConnectedComponent) (d : (universalCore G₂)ᶜ.ConnectedComponent)
    (hcomp : SimpleGraph.Iso.connectedComponentEquiv
        ((((coreComplLineGraphIso G₁).trans (inducedLineGraphIso ψ₀ hψ₀)).trans
          (coreComplLineGraphIso G₂).symm) :
          (universalCore G₁)ᶜ.lineGraph ≃g (universalCore G₂)ᶜ.lineGraph)
        (ConnectedComponent.lineGraphEquiv (universalCore G₁)ᶜ
          (universalCore_compl_neighborSet_nonempty G₁) c) =
      ConnectedComponent.lineGraphEquiv (universalCore G₂)ᶜ
        (universalCore_compl_neighborSet_nonempty G₂) d)
    (gK3 : c.toSimpleGraph ≃g completeGraph (Fin 3))
    (gK13 : d.toSimpleGraph ≃g starGraph (0 : Fin 4)) : False := by
  classical
  let φL := inducedLineGraphIso ψ₀ hψ₀
  let φH : (universalCore G₁)ᶜ.lineGraph ≃g (universalCore G₂)ᶜ.lineGraph :=
    ((coreComplLineGraphIso G₁).trans φL).trans (coreComplLineGraphIso G₂).symm
  let hH₁ := universalCore_compl_neighborSet_nonempty G₁
  let hH₂ := universalCore_compl_neighborSet_nonempty G₂
  let u₀ := gK3.symm 0; let v₀ := gK3.symm 1; let w₀ := gK3.symm 2
  have huv_c : (universalCore G₁)ᶜ.Adj u₀.1 v₀.1 := gK3.symm.map_adj_iff.mpr (by decide)
  have huw_c : (universalCore G₁)ᶜ.Adj u₀.1 w₀.1 := gK3.symm.map_adj_iff.mpr (by decide)
  have hvw_c : (universalCore G₁)ᶜ.Adj v₀.1 w₀.1 := gK3.symm.map_adj_iff.mpr (by decide)
  have to_c : ∀ {a b : {v : V₁ // v ∈ G₁.universalVertsᶜ}},
      (universalCore G₁)ᶜ.Adj a b → G₁ᶜ.Adj a.1 b.1 := fun hab_c ↦
    (G₁.compl_adj _ _).mpr ⟨fun h ↦ hab_c.ne (Subtype.ext h),
      ((universalCore G₁).compl_adj _ _).mp hab_c |>.2⟩
  have huv := to_c huv_c; have huw := to_c huw_c; have hvw := to_c hvw_c
  obtain ⟨R, hR_ne, hR1, hR2, hR3⟩ :=
    exists_common_neighbor_ne_singletonPartition_of_triangle huv huw hvw
  let e₁ : G₁ᶜ.edgeSet := ⟨s(u₀.1.1, v₀.1.1), huv⟩
  let e₂ : G₁ᶜ.edgeSet := ⟨s(u₀.1.1, w₀.1.1), huw⟩
  let e₃ : G₁ᶜ.edgeSet := ⟨s(v₀.1.1, w₀.1.1), hvw⟩
  have he12 : e₁ ≠ e₂ := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h1⟩ | ⟨h1, _⟩
    exacts [hvw.ne h1, huw.ne h1]
  have he13 : e₁ ≠ e₃ := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
    exacts [huv.ne h1, huw.ne h1]
  have he23 : e₂ ≠ e₃ := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨_, h1⟩
    exacts [huv.ne h1, hvw.ne.symm h1]
  let ι : Fin 4 → V₂ := fun i ↦ (gK13.symm i).1.1
  have hι_inj : Function.Injective ι :=
    Subtype.val_injective.comp (Subtype.val_injective.comp gK13.symm.injective)
  have hι_adj : ∀ i j : Fin 4, (starGraph (0 : Fin 4)).Adj i j ↔ G₂ᶜ.Adj (ι i) (ι j) := fun i j ↦ by
    rw [← gK13.symm.map_adj_iff]
    have h1 : (universalCore G₂).Adj (gK13.symm i).1 (gK13.symm j).1 ↔ G₂.Adj (ι i) (ι j) :=
      Iff.rfl
    change (universalCore G₂)ᶜ.Adj (gK13.symm i).1 (gK13.symm j).1 ↔ G₂ᶜ.Adj (ι i) (ι j)
    simp only [compl_adj, ne_eq, ι, Subtype.ext_iff, h1]
  have hf_to_star : ∀ {a b : c.supp} (hab_c : (universalCore G₁)ᶜ.Adj a.1 b.1)
      (hab : G₁ᶜ.Adj a.1.1 b.1.1),
      ∃ s : (starGraph (0 : Fin 4)).edgeSet, (φL ⟨s(a.1.1, b.1.1), hab⟩).1 = s.1.map ι := by
    intro a b hab_c hab
    let e' : (universalCore G₁)ᶜ.edgeSet := ⟨s(a.1, b.1), hab_c⟩
    have hcomp_e' : (universalCore G₁)ᶜ.lineGraph.connectedComponentMk e' =
        ConnectedComponent.lineGraphEquiv (universalCore G₁)ᶜ hH₁ c := by
      apply (ConnectedComponent.lineGraphEquiv (universalCore G₁)ᶜ hH₁).symm.injective
      rw [Equiv.symm_apply_apply, ConnectedComponent.lineGraphEquiv_symm_mk _ hH₁ hab_c]
      exact (ConnectedComponent.mem_supp_iff c a.1).mp a.2
    have hcomp_d : (universalCore G₂)ᶜ.lineGraph.connectedComponentMk
        ((coreComplLineGraphIso G₂).symm (φL ⟨s(a.1.1, b.1.1), hab⟩)) =
        ConnectedComponent.lineGraphEquiv (universalCore G₂)ᶜ hH₂ d := by
      have h1 : φH e' = (coreComplLineGraphIso G₂).symm (φL ⟨s(a.1.1, b.1.1), hab⟩) :=
        congrArg ((coreComplLineGraphIso G₂).symm ∘ φL) (Subtype.ext rfl)
      have h2 : φH.connectedComponentEquiv ((universalCore G₁)ᶜ.lineGraph.connectedComponentMk e') =
          (universalCore G₂)ᶜ.lineGraph.connectedComponentMk (φH e') := by
        rw [SimpleGraph.Iso.connectedComponentEquiv_apply]; rfl
      rw [← h1, ← h2, hcomp_e']; exact hcomp
    rcases h_e₂ : (coreComplLineGraphIso G₂).symm (φL ⟨s(a.1.1, b.1.1), hab⟩) with ⟨e₂_val, he₂⟩
    have he₂_map : e₂_val.map Subtype.val = (φL ⟨s(a.1.1, b.1.1), hab⟩).1 := by
      simpa [coreComplLineGraphIso_apply_val] using
        (congrArg (fun x ↦ (coreComplLineGraphIso G₂ x).1) h_e₂).symm
    rw [h_e₂] at hcomp_d
    induction e₂_val using Sym2.ind with
    | _ p q =>
      have hadj : (universalCore G₂)ᶜ.Adj p q := (universalCore G₂)ᶜ.mem_edgeSet.mp he₂
      have hp_comp : (universalCore G₂)ᶜ.connectedComponentMk p = d := by
        have h1 := congrArg (ConnectedComponent.lineGraphEquiv (universalCore G₂)ᶜ hH₂).symm hcomp_d
        rwa [ConnectedComponent.lineGraphEquiv_symm_mk _ hH₂ hadj, Equiv.symm_apply_apply] at h1
      refine ⟨⟨s(gK13 ⟨p, (ConnectedComponent.mem_supp_iff d p).mpr hp_comp⟩,
        gK13 ⟨q, (ConnectedComponent.mem_supp_iff d q).mpr
          ((ConnectedComponent.connectedComponentMk_eq_of_adj hadj.symm).trans hp_comp)⟩),
        gK13.map_adj_iff.mpr hadj⟩, ?_⟩
      rw [← he₂_map]; simp [ι, gK13.symm_apply_apply]
  obtain ⟨s₁, hs₁⟩ := hf_to_star huv_c huv
  obtain ⟨s₂, hs₂⟩ := hf_to_star huw_c huw
  obtain ⟨s₃, hs₃⟩ := hf_to_star hvw_c hvw
  have h12_s : s₁ ≠ s₂ := fun h ↦ he12 (φL.injective (Subtype.ext (by rw [hs₁, hs₂, h])))
  have h13_s : s₁ ≠ s₃ := fun h ↦ he13 (φL.injective (Subtype.ext (by rw [hs₁, hs₃, h])))
  have h23_s : s₂ ≠ s₃ := fun h ↦ he23 (φL.injective (Subtype.ext (by rw [hs₂, hs₃, h])))
  let k₁ : (starGraph (0 : Fin 4)).edgeSet := ⟨s(0, 1), by simp⟩
  let k₂ : (starGraph (0 : Fin 4)).edgeSet := ⟨s(0, 2), by simp⟩
  let k₃ : (starGraph (0 : Fin 4)).edgeSet := ⟨s(0, 3), by simp⟩
  have hset_eq : ({s₁, s₂, s₃} : Finset _) = {k₁, k₂, k₃} := by
    refine Finset.eq_of_subset_of_card_le (fun s hs ↦ ?_) ?_
    · rcases (by simpa using hs : s = s₁ ∨ s = s₂ ∨ s = s₃) with rfl | rfl | rfl <;>
        rcases starGraph_fin4_edge_cases s with h | h | h <;> simp [h, k₁, k₂, k₃]
    · have hcs : ({s₁, s₂, s₃} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12_s, h13_s]),
          Finset.card_insert_of_notMem (by simp [h23_s]), Finset.card_singleton]
      have hc1 := Finset.card_insert_le k₁ {k₂, k₃}; have hc2 := Finset.card_insert_le k₂ {k₃}
      simp only [Finset.card_singleton] at hc2; omega
  have hadj_R : ∀ e : G₁ᶜ.edgeSet, (bellGraph G₁ (Fintype.card V₁)).Adj R
      (pairSingletonPartition G₁ e) → (bellGraph G₂ (Fintype.card V₂)).Adj (ψ₀ R)
      (pairSingletonPartition G₂ (φL e)) := fun e hRe ↦ by
    have h1 : pairSingletonPartition G₂ (φL e) = ψ₀ (pairSingletonPartition G₁ e) :=
      pairSingletonPartition_neighborSingletonIsoLineGraph G₂ ⟨ψ₀ (pairSingletonPartition G₁ e),
        hψ₀ ▸ (ψ₀.apply_mem_neighborSet_iff).mpr (pairSingletonPartition_mem_neighborSet e)⟩
    rw [h1]; exact ψ₀.map_adj_iff.mpr hRe
  have hadj_star : ∀ {i : Fin 4} (hi : (starGraph (0 : Fin 4)).Adj 0 i),
      (bellGraph G₂ (Fintype.card V₂)).Adj (ψ₀ R)
        (pairSingletonPartition G₂ ⟨s(ι i, ι 0), (hι_adj 0 i).mp hi |>.symm⟩) := fun {i} hi ↦ by
    let k : (starGraph (0 : Fin 4)).edgeSet := ⟨s(0, i), hi⟩
    have hk_mem : k ∈ ({s₁, s₂, s₃} : Finset _) := by
      rw [hset_eq]; rw [starGraph_adj] at hi; fin_cases i
      · exact absurd rfl hi.1
      all_goals simp [k, k₁, k₂, k₃]
    have hpair_eq : ∀ {e : G₁ᶜ.edgeSet} {s : (starGraph (0 : Fin 4)).edgeSet},
        (φL e).1 = s.1.map ι → s = k → φL e = ⟨s(ι i, ι 0), ((hι_adj 0 i).mp hi).symm⟩ :=
      fun hs heq ↦ Subtype.ext (by
        rw [hs, heq]; dsimp only [k]; rw [Sym2.map_mk]; exact Sym2.eq_swap)
    rcases (by simpa using hk_mem : k = s₁ ∨ k = s₂ ∨ k = s₃) with hk | hk | hk
    exacts [hpair_eq hs₁ hk.symm ▸ hadj_R e₁ hR1, hpair_eq hs₂ hk.symm ▸ hadj_R e₂ hR2,
      hpair_eq hs₃ hk.symm ▸ hadj_R e₃ hR3]
  have hadj_leaf : ∀ {i j : Fin 4}, i ≠ 0 → j ≠ 0 → i ≠ j → G₂.Adj (ι i) (ι j) :=
    fun hi hj hij ↦ by_contra fun hnot ↦
      absurd ((hι_adj _ _).mpr ((G₂.compl_adj _ _).mpr ⟨hι_inj.ne hij, hnot⟩))
        (by simp [starGraph_adj, hi, hj])
  have hcomp_z : ∀ z : V₂, z ≠ ι 1 → z ≠ ι 2 → z ≠ ι 3 → z ≠ ι 0 → ¬ G₂ᶜ.Adj (ι 0) z := by
    intro z h1 h2 h3 h0 hadj_z
    have hz_u := mem_universalVerts_compl_of_compl_adj hadj_z.symm
    have hz_c : (universalCore G₂)ᶜ.Adj (gK13.symm 0).1 ⟨z, hz_u⟩ :=
      ((universalCore G₂).compl_adj _ _).mpr
        ⟨fun h ↦ h0 (congrArg Subtype.val h).symm, ((G₂.compl_adj _ _).mp hadj_z).2⟩
    have hj : ι (gK13 ⟨⟨z, hz_u⟩, (d.mem_supp_congr_adj hz_c).mp (gK13.symm 0).2⟩) = z :=
      congrArg (Subtype.val ∘ Subtype.val) (gK13.symm_apply_apply _)
    generalize gK13 ⟨⟨z, hz_u⟩, (d.mem_supp_congr_adj hz_c).mp (gK13.symm 0).2⟩ = j at hj
    fin_cases j <;> simp_all
  have hR_eq : ψ₀ R = singletonPartition G₂ :=
    eq_singletonPartition_of_common_neighbor_claw
      ((hι_adj 0 1).mp (by simp) |>.symm) ((hι_adj 0 2).mp (by simp) |>.symm)
      ((hι_adj 0 3).mp (by simp) |>.symm) (hadj_leaf (by decide) (by decide) (by decide))
      (hadj_leaf (by decide) (by decide) (by decide))
      (hadj_leaf (by decide) (by decide) (by decide)) hcomp_z
      (hadj_star (by simp)) (hadj_star (by simp)) (hadj_star (by simp))
  exact hR_ne (ψ₀.injective (hR_eq.trans hψ₀.symm))

private noncomputable def isoOfComponentEquiv {U₁ U₂ : Type*} {H₁ : SimpleGraph U₁}
    {H₂ : SimpleGraph U₂} (ψ : H₁.ConnectedComponent ≃ H₂.ConnectedComponent)
    (g : ∀ c : H₁.ConnectedComponent, c.toSimpleGraph ≃g (ψ c).toSimpleGraph) :
    H₁ ≃g H₂ :=
  let toFun : U₁ → U₂ := fun x ↦ (g (H₁.connectedComponentMk x) ⟨x, rfl⟩).1
  let invFun : U₂ → U₁ := fun y ↦ ((g (ψ.symm (H₂.connectedComponentMk y))).symm
    ⟨y, (ψ.apply_symm_apply (H₂.connectedComponentMk y)).symm⟩).1
  have hto : ∀ {c₁ c₂ : H₁.ConnectedComponent}, c₁ = c₂ → ∀ {x} h₁ h₂,
      (g c₁ ⟨x, h₁⟩).1 = (g c₂ ⟨x, h₂⟩).1 := by rintro c₁ c₂ rfl _ _ _; rfl
  have hsymm : ∀ {c₁ c₂ : H₁.ConnectedComponent}, c₁ = c₂ → ∀ {y} h₁ h₂,
      ((g c₁).symm ⟨y, h₁⟩).1 = ((g c₂).symm ⟨y, h₂⟩).1 := by rintro c₁ c₂ rfl _ _ _; rfl
  have hcomp_to : ∀ x, H₂.connectedComponentMk (toFun x) = ψ (H₁.connectedComponentMk x) :=
    fun x ↦ (g (H₁.connectedComponentMk x) ⟨x, rfl⟩).2
  { toEquiv :=
      { toFun := toFun, invFun := invFun
        left_inv := fun x ↦ (hsymm (by rw [hcomp_to x, ψ.symm_apply_apply]) _ _).trans
          (congrArg Subtype.val ((g (H₁.connectedComponentMk x)).symm_apply_apply ⟨x, rfl⟩))
        right_inv := fun y ↦ by
          let c := ψ.symm (H₂.connectedComponentMk y)
          let x₀ := (g c).symm ⟨y, (ψ.apply_symm_apply _).symm⟩
          exact (hto x₀.2 _ _).trans (congrArg Subtype.val ((g c).apply_symm_apply _)) }
    map_rel_iff' := fun {a b} ↦ ⟨fun hadj ↦ by
        change H₂.Adj (toFun a) (toFun b) at hadj
        have hc2 := ConnectedComponent.connectedComponentMk_eq_of_adj hadj
        rw [hcomp_to a, hcomp_to b] at hc2; have hc := ψ.injective hc2
        have hadj' : (ψ (H₁.connectedComponentMk a)).toSimpleGraph.Adj
            (g (H₁.connectedComponentMk a) ⟨a, rfl⟩)
            (g (H₁.connectedComponentMk a) ⟨b, hc.symm⟩) := by
          change H₂.Adj (toFun a) (g (H₁.connectedComponentMk a) ⟨b, hc.symm⟩).1
          rw [← hto hc.symm rfl hc.symm]; exact hadj
        exact (g (H₁.connectedComponentMk a)).map_adj_iff.mp hadj',
      fun hadj ↦ by
        change H₂.Adj (toFun a) (toFun b)
        have hc := ConnectedComponent.connectedComponentMk_eq_of_adj hadj
        have hadj' : H₂.Adj (toFun a) (g (H₁.connectedComponentMk a) ⟨b, hc.symm⟩).1 :=
          (g (H₁.connectedComponentMk a)).map_adj_iff.mpr hadj
        rwa [← hto hc.symm rfl hc.symm] at hadj'⟩ }

/-- Theorem `thm:general-reconstruction-multigraph:intro`: if `G₁` and `G₂` have isomorphic Bell
`n`-coloring multigraphs, then their universal-free cores are isomorphic (`UniversalCoreIso`). -/
theorem universalCore_iso_of_bellMultigraph_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h : Nonempty ((bellMultigraph G₁ (Fintype.card V₁)).Iso
      (bellMultigraph G₂ (Fintype.card V₂)))) :
    UniversalCoreIso G₁ G₂ := by
  classical
  obtain ⟨Φ⟩ := h
  obtain ⟨ψ₀, hψ₀⟩ := exists_bellMultigraph_iso_singletonPartition Φ
  let φL := inducedLineGraphIso ψ₀ hψ₀
  let H₁ := (universalCore G₁)ᶜ; let H₂ := (universalCore G₂)ᶜ
  have hH₁ := universalCore_compl_neighborSet_nonempty G₁
  have hH₂ := universalCore_compl_neighborSet_nonempty G₂
  let φH : H₁.lineGraph ≃g H₂.lineGraph :=
    ((coreComplLineGraphIso G₁).trans φL).trans (coreComplLineGraphIso G₂).symm
  let e₁ := ConnectedComponent.lineGraphEquiv H₁ hH₁
  let e₂ := ConnectedComponent.lineGraphEquiv H₂ hH₂
  let ψ : H₁.ConnectedComponent ≃ H₂.ConnectedComponent :=
    (e₁.trans (SimpleGraph.Iso.connectedComponentEquiv φH)).trans e₂.symm
  have hcomp_iso : ∀ c : H₁.ConnectedComponent,
      Nonempty (c.toSimpleGraph ≃g (ψ c).toSimpleGraph) := fun c ↦ by
    let d₁ := e₁ c; let d₂ := SimpleGraph.Iso.connectedComponentEquiv φH d₁
    have hd₂ : e₂ (ψ c) = d₂ := e₂.apply_symm_apply _
    let mid : d₁.toSimpleGraph ≃g d₂.toSimpleGraph :=
      { toEquiv := ConnectedComponent.isoEquivSupp φH d₁, map_rel_iff' := φH.map_rel_iff }
    have hL : Nonempty ((c.toSimpleGraph).lineGraph ≃g ((ψ c).toSimpleGraph).lineGraph) :=
      ⟨((ConnectedComponent.lineGraphIso H₁ hH₁ c).trans mid).trans
        (hd₂ ▸ (ConnectedComponent.lineGraphIso H₂ hH₂ (ψ c)).symm)⟩
    have hci : ∀ x : c.supp, (c.toSimpleGraph.neighborSet x).Nonempty := fun ⟨x, hx⟩ ↦
      let ⟨y, hy⟩ := hH₁ x; ⟨⟨y, (c.mem_supp_congr_adj hy).mp hx⟩, hy⟩
    have hdi : ∀ y : (ψ c).supp, ((ψ c).toSimpleGraph.neighborSet y).Nonempty := fun ⟨y, hy⟩ ↦
      let ⟨z, hz⟩ := hH₂ y; ⟨⟨z, ((ψ c).mem_supp_congr_adj hz).mp hy⟩, hz⟩
    rcases (lineGraph_iso_iff c.connected_toSimpleGraph (ψ c).connected_toSimpleGraph
        hci hdi).mp hL with hIso | ⟨⟨g3⟩, ⟨g13⟩⟩ | ⟨⟨g13⟩, ⟨g3⟩⟩
    · exact hIso
    · refine False.elim (not_k3_and_k13_components ψ₀ hψ₀ c (ψ c) ?_ g3 g13)
      dsimp only [ψ]; exact (e₂.apply_symm_apply _).symm
    · have hψ₀_symm : ψ₀.symm (singletonPartition G₂) = singletonPartition G₁ := by
        rw [← hψ₀, ψ₀.symm_apply_apply]
      have hL_symm : inducedLineGraphIso ψ₀.symm hψ₀_symm = φL.symm :=
        RelIso.ext fun _ ↦ congrArg (neighborSingletonIsoLineGraph G₁) (Subtype.ext rfl)
      have hcomp_symm : SimpleGraph.Iso.connectedComponentEquiv
          ((((coreComplLineGraphIso G₂).trans (inducedLineGraphIso ψ₀.symm hψ₀_symm)).trans
            (coreComplLineGraphIso G₁).symm) : H₂.lineGraph ≃g H₁.lineGraph)
          (e₂ (ψ c)) = e₁ c := by
        have heq : (((coreComplLineGraphIso G₂).trans
            (inducedLineGraphIso ψ₀.symm hψ₀_symm)).trans (coreComplLineGraphIso G₁).symm :
            H₂.lineGraph ≃g H₁.lineGraph) = φH.symm := by
          rw [hL_symm]; exact RelIso.ext fun _ ↦ rfl
        have hψ : e₂ (ψ c) = φH.connectedComponentEquiv (e₁ c) := e₂.apply_symm_apply _
        rw [heq, SimpleGraph.Iso.connectedComponentEquiv_symm, hψ,
          φH.connectedComponentEquiv.symm_apply_apply]
      exact False.elim (not_k3_and_k13_components ψ₀.symm hψ₀_symm (ψ c) c hcomp_symm g3 g13)
  let eH : H₁ ≃g H₂ := isoOfComponentEquiv ψ fun c ↦ (hcomp_iso c).some
  have hadj₁ : ∀ x y, (universalCore G₁).Adj x y ↔ x ≠ y ∧ ¬ (universalCore G₁)ᶜ.Adj x y :=
    fun x y ↦ ⟨fun hadj ↦ ⟨hadj.ne, fun hc ↦ ((universalCore G₁).compl_adj x y).mp hc |>.2 hadj⟩,
      fun ⟨hne, hnc⟩ ↦ by_contra fun hn ↦ hnc (((universalCore G₁).compl_adj x y).mpr ⟨hne, hn⟩)⟩
  have hadj₂ : ∀ x y, (universalCore G₂).Adj x y ↔ x ≠ y ∧ ¬ (universalCore G₂)ᶜ.Adj x y :=
    fun x y ↦ ⟨fun hadj ↦ ⟨hadj.ne, fun hc ↦ ((universalCore G₂).compl_adj x y).mp hc |>.2 hadj⟩,
      fun ⟨hne, hnc⟩ ↦ by_contra fun hn ↦ hnc (((universalCore G₂).compl_adj x y).mpr ⟨hne, hn⟩)⟩
  refine universalCoreIso_iff.mpr
    ⟨{ toEquiv := eH.toEquiv, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  have heH_adj : (universalCore G₂)ᶜ.Adj (eH a) (eH b) ↔ (universalCore G₁)ᶜ.Adj a b :=
    eH.map_adj_iff
  change (universalCore G₂).Adj (eH a) (eH b) ↔ (universalCore G₁).Adj a b
  rw [hadj₂ (eH a) (eH b), hadj₁ a b, eH.injective.ne_iff, heH_adj]

/-- Theorem `thm:general-reconstruction-multigraph:intro` and Intro Theorem D: two finite simple
graphs have isomorphic Bell `n`-coloring multigraphs if and only if their universal-free cores
are isomorphic (`UniversalCoreIso`). -/
theorem bellMultigraph_iso_iff_universalCoreIso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    Nonempty ((bellMultigraph G₁ (Fintype.card V₁)).Iso
        (bellMultigraph G₂ (Fintype.card V₂))) ↔ UniversalCoreIso G₁ G₂ := by
  classical
  refine ⟨universalCore_iso_of_bellMultigraph_iso, fun hIso ↦ ?_⟩
  obtain ⟨eCore⟩ := universalCoreIso_iff.mp hIso
  obtain ⟨Φ₁⟩ := bellMultigraph_iso_universalCore G₁
  obtain ⟨Φ₂⟩ := bellMultigraph_iso_universalCore G₂
  let Φmid := bellMultigraphIsoCast rfl (Fintype.card_congr eCore.toEquiv)
    (bellMultigraphCongr eCore (Fintype.card {v : V₁ // v ∈ G₁.universalVertsᶜ}))
  exact ⟨(Φ₁.trans Φmid).trans Φ₂.symm⟩

end Papers.arxiv_2512_10177
