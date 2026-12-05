module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bruchhold, Mathias Weller,
   "Exploiting Low Scanwidth to Resolve Soft Polytomies", arXiv:2511.20771,
   https://arxiv.org/abs/2511.20771, DOI: https://doi.org/10.1007/978-3-032-17801-5_25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20771.DAGBasics

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Tree Extensions and Canonical Tree Extensions

Properties of tree extensions, `GW`/`HW` cut sets, and self-contained proofs under standard Lean
axioms of the canonical tree extension properties cited in Preliminaries (`main.tex:462-467`):
* `IsCanonicalTreeExtension.leaves_eq`: `L(Γ) = L(D)` ([BSW20]).
* `IsCanonicalTreeExtension.outDeg_le`: `deg⁺_Γ(v) ≤ deg⁺_D(v)` ([BSW20]).
* `exists_canonicalTreeExtension_le`: every tree extension `Γ` of a rooted DAG `D` admits a
  canonical tree extension `Γ'` with `GW^D_t(Γ') ⊆ GW^D_t(Γ)` and `sw_D(Γ') ≤ sw_D(Γ)` ([Hol23]).
* `FinDigraph.IsDAG.exists_isTreeExtension`: every finite DAG admits a tree extension.
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

section TreeExtensionLemmas

variable {V : Type*} [DecidableEq V]

/-- Reachability in `D` implies reachability in any tree extension `Γ` of `D`. -/
theorem IsTreeExtension.reaches_of_reaches {D Γ : FinDigraph V} (hΓ : IsTreeExtension D Γ)
    {u v : V} (h : D.Reaches u v) : Γ.Reaches u v := by
  refine ⟨hΓ.verts_eq.symm ▸ h.src_mem, hΓ.verts_eq.symm ▸ h.tgt_mem, ?_⟩
  have hp := h.path
  clear h
  induction hp with
  | refl => exact .refl
  | tail _ hab ih => exact ih.trans (hΓ.arc_strictReaches _ hab).reaches.path

/-- Strict reachability in `D` implies strict reachability in any tree extension `Γ` of `D`. -/
theorem IsTreeExtension.strictReaches_of_strictReaches {D Γ : FinDigraph V}
    (hΓ : IsTreeExtension D Γ) {u v : V} (h : D.StrictReaches u v) : Γ.StrictReaches u v :=
  ⟨hΓ.reaches_of_reaches h.reaches, h.ne⟩

/-- In a tree extension `Γ` of a rooted DAG `D`, `root(Γ) = root(D)`. -/
theorem IsTreeExtension.root_eq {D Γ : FinDigraph V} (hD : D.IsDAG) (hR : D.IsRooted)
    (hΓ : IsTreeExtension D Γ) : Γ.root hΓ.isOutTree.isRooted = D.root hR := by
  have h1 : Γ.Reaches (D.root hR) (Γ.root hΓ.isOutTree.isRooted) :=
    hΓ.reaches_of_reaches (hD.root_reaches hR
      (hΓ.verts_eq ▸ Γ.root_mem_verts hΓ.isOutTree.isRooted))
  have h2 : Γ.Reaches (Γ.root hΓ.isOutTree.isRooted) (D.root hR) :=
    hΓ.isOutTree.isDAG.root_reaches hΓ.isOutTree.isRooted (hΓ.verts_eq.symm ▸ D.root_mem_verts hR)
  exact (hΓ.isOutTree.isDAG.antisymm_reaches h1 h2).symm

/-- Every leaf of a tree extension `Γ` of `D` is a leaf of `D`. -/
theorem IsTreeExtension.leaves_subset {D Γ : FinDigraph V} (hΓ : IsTreeExtension D Γ) :
    Γ.leaves ⊆ D.leaves := by
  intro v hv
  rw [mem_leaves] at hv ⊢
  refine ⟨hΓ.verts_eq ▸ hv.1, outDeg_eq_zero_iff.mpr fun w hvw => ?_⟩
  have hst := hΓ.arc_strictReaches (v, w) hvw
  obtain ⟨q, hvq, _⟩ := (strictReaches_iff_exists_arc_reaches hΓ.isOutTree.isDAG).mp hst
  exact (outDeg_eq_zero_iff.mp hv.2) q hvq

/-- For a canonical tree extension `Γ` of `D`, every child `q` of `v` in `Γ` has an arc `(v, w)`
in `D` with `q ≥_Γ w`. -/
theorem IsCanonicalTreeExtension.exists_arc_into_child_subtree {D Γ : FinDigraph V}
    (hC : IsCanonicalTreeExtension D Γ) {v q : V} (hvq : (v, q) ∈ Γ.arcs) :
    ∃ w, (v, w) ∈ D.arcs ∧ Γ.Reaches q w := by
  classical
  have hT := hC.isTreeExtension
  set U := Γ.verts.filter fun w => Γ.Reaches v w
  have hvU : v ∈ (D.induce U).verts := by
    simp [induce, U, hT.verts_eq.symm, Γ.fst_mem_verts hvq, reaches_refl (Γ.fst_mem_verts hvq)]
  have hqU : q ∈ (D.induce U).verts := by
    simp [induce, U, hT.verts_eq.symm, Γ.snd_mem_verts hvq, reaches_of_arc hvq]
  have hwc := hC.subtree_weaklyConnected v (Γ.fst_mem_verts hvq)
  have hpath := hwc.connected q hqU v hvU
  have hq_not_v : ¬ Γ.Reaches q v :=
    hT.isOutTree.isDAG.not_reaches_of_strictReaches (strictReaches_of_arc hvq)
  have hstep : ∀ {a b : V},
      Relation.ReflTransGen (fun x y => (x, y) ∈ (D.induce U).arcs ∨ (y, x) ∈ (D.induce U).arcs)
        a b →
      Γ.Reaches q a → ¬ Γ.Reaches q b →
      ∃ x y, Γ.Reaches q x ∧ ¬ Γ.Reaches q y ∧
        ((x, y) ∈ (D.induce U).arcs ∨ (y, x) ∈ (D.induce U).arcs) := by
    intro a b hab
    induction hab with
    | refl => intro h1 h2; exact absurd h1 h2
    | @tail c d _ hcd ih =>
      intro hqa hqd
      by_cases hqc : Γ.Reaches q c
      · exact ⟨c, d, hqc, hqd, hcd⟩
      · exact ih hqa hqc
  obtain ⟨x, y, hqx, hqy, hxy⟩ := hstep hpath (reaches_refl (Γ.snd_mem_verts hvq)) hq_not_v
  have hyU : y ∈ U := by
    rcases hxy with h1 | h2
    · exact (Finset.mem_filter.mp h1).2.2
    · exact (Finset.mem_filter.mp h2).2.1
  have hvy : Γ.Reaches v y := (Finset.mem_filter.mp hyU).2
  rcases hxy with h1 | h2
  · have hDxy : (x, y) ∈ D.arcs := (Finset.mem_filter.mp h1).1
    have hΓxy : Γ.StrictReaches x y := hT.arc_strictReaches _ hDxy
    exact absurd (reaches_trans hqx hΓxy.reaches) hqy
  · have hDyx : (y, x) ∈ D.arcs := (Finset.mem_filter.mp h2).1
    have hΓyx : Γ.StrictReaches y x := hT.arc_strictReaches _ hDyx
    rcases hT.isOutTree.ancestors_linear hΓyx.reaches hqx with hyq | hqy'
    · have hq_ne_r : q ≠ Γ.root hT.isOutTree.isRooted := fun hr =>
        (inDeg_eq_zero_iff.mp (Γ.inDeg_root hT.isOutTree.isRooted)) v (hr ▸ hvq)
      have hy_ne_q : y ≠ q := fun heq => by
        subst heq; exact hqy (reaches_refl (Γ.snd_mem_verts hvq))
      have hyp := (hT.isOutTree.strictReaches_iff_reaches_parent (Γ.snd_mem_verts hvq) hq_ne_r).mp
        ⟨hyq, hy_ne_q⟩
      rw [← hT.isOutTree.eq_parent (Γ.snd_mem_verts hvq) hq_ne_r hvq] at hyp
      have hyeqv : y = v := hT.isOutTree.isDAG.antisymm_reaches hyp hvy
      subst hyeqv
      exact ⟨x, hDyx, hqx⟩
    · exact absurd hqy' hqy

/-- Canonical tree extensions satisfy `deg⁺_Γ(v) ≤ deg⁺_D(v)` for all `v ∈ V(D)` ([BSW20]). -/
theorem IsCanonicalTreeExtension.outDeg_le {D Γ : FinDigraph V}
    (hC : IsCanonicalTreeExtension D Γ) {v : V} : Γ.outDeg v ≤ D.outDeg v := by
  classical
  let f : V → V := fun q =>
    if h : (v, q) ∈ Γ.arcs then (hC.exists_arc_into_child_subtree h).choose else q
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro q hq
    have hvq : (v, q) ∈ Γ.arcs := mem_outNeighbors.mp hq
    simp only [Finset.mem_coe, f, hvq, ↓reduceDIte]
    exact mem_outNeighbors.mpr (hC.exists_arc_into_child_subtree hvq).choose_spec.1
  · intro q₁ hq₁ q₂ hq₂ hfeq
    have hvq₁ : (v, q₁) ∈ Γ.arcs := mem_outNeighbors.mp hq₁
    have hvq₂ : (v, q₂) ∈ Γ.arcs := mem_outNeighbors.mp hq₂
    simp only [f, hvq₁, hvq₂, ↓reduceDIte] at hfeq
    by_contra hne
    have hr₁ := (hC.exists_arc_into_child_subtree hvq₁).choose_spec.2
    have hr₂ := (hC.exists_arc_into_child_subtree hvq₂).choose_spec.2
    rw [← hfeq] at hr₂
    exact hC.isTreeExtension.isOutTree.disjoint_reaches_of_ne_children hvq₁ hvq₂ hne hr₁ hr₂

/-- Canonical tree extensions preserve the leaf set: `L(Γ) = L(D)` ([BSW20]). -/
theorem IsCanonicalTreeExtension.leaves_eq {D Γ : FinDigraph V}
    (hC : IsCanonicalTreeExtension D Γ) : Γ.leaves = D.leaves := by
  refine Finset.Subset.antisymm hC.isTreeExtension.leaves_subset fun v hv => ?_
  rw [mem_leaves] at hv ⊢
  refine ⟨hC.isTreeExtension.verts_eq.symm ▸ hv.1, ?_⟩
  have := hC.outDeg_le (v := v)
  omega

/-- For any tree extension `Γ` of a rooted DAG `D` with `L(Γ) = L(D)`, the leaves of `D` reachable
from `GW^D_t(Γ)` are precisely `L(Γ_t)` for every non-root `t ∈ V(Γ)`. -/
theorem IsTreeExtension.leavesReachableFrom_gwSet {D Γ : FinDigraph V} (hD : D.IsDAG)
    (hR : D.IsRooted) (hΓ : IsTreeExtension D Γ) (hL : Γ.leaves = D.leaves)
    {t : V} (ht : t ∈ Γ.verts) (hne : t ≠ Γ.root hΓ.isOutTree.isRooted) :
    leavesReachableFrom D (gwSet D Γ t) = (Γ.subtree t).leaves := by
  ext ℓ
  rw [mem_leavesReachableFrom, mem_subtree_leaves, hL]
  constructor
  · rintro ⟨hℓ, a, ha, haℓ⟩
    have hta : Γ.Reaches t a.2 := (mem_gwSet.mp ha).2.2
    exact ⟨hℓ, reaches_trans hta (hΓ.reaches_of_reaches haℓ)⟩
  · rintro ⟨hℓ, htℓ⟩
    refine ⟨hℓ, ?_⟩
    have hr : D.Reaches (D.root hR) ℓ := hD.root_reaches hR (mem_leaves.mp hℓ).1
    have hnot : ¬ Γ.Reaches t (D.root hR) := by
      rw [← hΓ.root_eq hD hR]
      exact fun h => hne (hΓ.isOutTree.isDAG.antisymm_reaches h
        (hΓ.isOutTree.isDAG.root_reaches hΓ.isOutTree.isRooted ht))
    have hcross : ∀ {u w : V}, Relation.ReflTransGen D.toDigraph.Adj u w →
        u ∈ D.verts → ¬ Γ.Reaches t u → Γ.Reaches t w →
        ∃ a ∈ gwSet D Γ t, D.Reaches a.2 w := by
      intro u w huw
      induction huw with
      | refl => intro _ h1 h2; exact absurd h2 h1
      | @tail x y _ hxy ih =>
        intro hu hnu hty
        by_cases htx : Γ.Reaches t x
        · exact ih hu hnu htx |>.imp fun a ⟨ha, hax⟩ =>
            ⟨ha, reaches_trans hax (reaches_of_arc hxy)⟩
        · have hΓxy : Γ.StrictReaches x y := hΓ.arc_strictReaches (x, y) hxy
          have hxt : Γ.StrictReaches x t := by
            rcases hΓ.isOutTree.ancestors_linear hΓxy.reaches hty with hxt | htx'
            · refine ⟨hxt, fun heq => ?_⟩
              subst heq
              exact htx (reaches_refl ht)
            · exact absurd htx' htx
          exact ⟨(x, y), mem_gwSet.mpr ⟨hxy, hxt, hty⟩, reaches_refl (D.snd_mem_verts hxy)⟩
    exact hcross hr.path hr.src_mem hnot htℓ

/-- `HW^D_v(Γ)` is the disjoint union of `GW^D_q(Γ)` over all children `q ∈ V⁺_Γ(v)`. -/
theorem IsTreeExtension.hwSet_eq_biUnion_gwSet {D Γ : FinDigraph V} (hΓ : IsTreeExtension D Γ)
    {v : V} : hwSet D Γ v = (Γ.outNeighbors v).biUnion (gwSet D Γ) := by
  ext e
  rw [mem_hwSet, Finset.mem_biUnion]
  constructor
  · rintro ⟨he, he1, hv2⟩
    obtain ⟨q, hvq, hq2⟩ := (strictReaches_iff_exists_arc_reaches hΓ.isOutTree.isDAG).mp hv2
    refine ⟨q, mem_outNeighbors.mpr hvq, mem_gwSet.mpr ⟨he, ?_, hq2⟩⟩
    exact hΓ.isOutTree.isDAG.strictReaches_of_reaches_strict he1 (strictReaches_of_arc hvq)
  · rintro ⟨q, hq, heq⟩
    have hvq : (v, q) ∈ Γ.arcs := mem_outNeighbors.mp hq
    obtain ⟨he, he1q, hq2⟩ := mem_gwSet.mp heq
    have hq_ne : q ≠ Γ.root hΓ.isOutTree.isRooted := fun hr =>
      (inDeg_eq_zero_iff.mp (Γ.inDeg_root hΓ.isOutTree.isRooted)) v (hr ▸ hvq)
    have he1v := (hΓ.isOutTree.strictReaches_iff_reaches_parent (Γ.snd_mem_verts hvq) hq_ne).mp he1q
    rw [← hΓ.isOutTree.eq_parent (Γ.snd_mem_verts hvq) hq_ne hvq] at he1v
    exact ⟨he, he1v, hΓ.isOutTree.isDAG.strictReaches_of_strict_reaches (strictReaches_of_arc hvq)
      hq2⟩

/-- `GW^D_{q₁}(Γ)` and `GW^D_{q₂}(Γ)` are disjoint for distinct children `q₁ ≠ q₂` of `v`. -/
theorem IsTreeExtension.disjoint_gwSet_children {D Γ : FinDigraph V} (hΓ : IsTreeExtension D Γ)
    {v q₁ q₂ : V} (hq₁ : (v, q₁) ∈ Γ.arcs) (hq₂ : (v, q₂) ∈ Γ.arcs) (hne : q₁ ≠ q₂) :
    Disjoint (gwSet D Γ q₁) (gwSet D Γ q₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  exact hΓ.isOutTree.disjoint_reaches_of_ne_children hq₁ hq₂ hne (mem_gwSet.mp he₁).2.2
    (mem_gwSet.mp he₂).2.2

/-- Partition of `GW^D_v(Γ)` into incoming arcs `A⁻_D(v)` and arcs passing strictly over `v`. -/
theorem IsTreeExtension.gwSet_eq_inArcs_union_inter {D Γ : FinDigraph V} (hΓ : IsTreeExtension D Γ)
    {v : V} : gwSet D Γ v = D.inArcs v ∪ (gwSet D Γ v ∩ hwSet D Γ v) := by
  ext ⟨a, b⟩
  simp only [mem_gwSet, Finset.mem_union, mem_inArcs, Finset.mem_inter, mem_hwSet]
  constructor
  · rintro ⟨he, h1, h2⟩
    by_cases hbv : b = v
    · exact Or.inl ⟨he, hbv⟩
    · exact Or.inr ⟨⟨he, h1, h2⟩, ⟨he, h1.reaches, h2, Ne.symm hbv⟩⟩
  · rintro (⟨he, rfl⟩ | ⟨h, _⟩)
    · have hst := hΓ.arc_strictReaches (a, b) he
      exact ⟨he, hst, reaches_refl hst.reaches.tgt_mem⟩
    · exact h

/-- Partition of `HW^D_v(Γ)` into outgoing arcs `A⁺_D(v)` and arcs passing strictly over `v`. -/
theorem IsTreeExtension.hwSet_eq_outArcs_union_inter {D Γ : FinDigraph V} (hΓ : IsTreeExtension D Γ)
    {v : V} : hwSet D Γ v = D.outArcs v ∪ (gwSet D Γ v ∩ hwSet D Γ v) := by
  ext ⟨a, b⟩
  simp only [mem_hwSet, Finset.mem_union, mem_outArcs, Finset.mem_inter, mem_gwSet]
  constructor
  · rintro ⟨he, h1, h2⟩
    by_cases hav : a = v
    · exact Or.inl ⟨he, hav⟩
    · exact Or.inr ⟨⟨he, ⟨h1, hav⟩, h2.reaches⟩, ⟨he, h1, h2⟩⟩
  · rintro (⟨he, rfl⟩ | ⟨_, h⟩)
    · have hst := hΓ.arc_strictReaches (a, b) he
      exact ⟨he, reaches_refl hst.reaches.src_mem, hst⟩
    · exact h

/-- `A⁻_D(v)` is disjoint from `HW^D_v(Γ)`. -/
theorem IsTreeExtension.disjoint_inArcs_hwSet {D Γ : FinDigraph V} (_hΓ : IsTreeExtension D Γ)
    {v : V} : Disjoint (D.inArcs v) (hwSet D Γ v) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  have hev := (mem_inArcs.mp h1).2
  have hst := (mem_hwSet.mp h2).2.2
  rw [hev] at hst
  exact hst.ne rfl

/-- `A⁺_D(v)` is disjoint from `GW^D_v(Γ)`. -/
theorem IsTreeExtension.disjoint_outArcs_gwSet {D Γ : FinDigraph V} (_hΓ : IsTreeExtension D Γ)
    {v : V} : Disjoint (D.outArcs v) (gwSet D Γ v) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  have hev := (mem_outArcs.mp h1).2
  have hst := (mem_gwSet.mp h2).2.1
  rw [hev] at hst
  exact hst.ne rfl

/-- In a `BinNetSetup`, `|HW_v(Γ)| ≤ |GW_v(Γ)| + 1 ≤ sw(Γ) + 1` for every non-root vertex `v`. -/
theorem BinNetSetup.card_hwSet_le (setup : BinNetSetup V) {v : V}
    (hv : v ∈ setup.Gamma.verts) (hne : v ≠ setup.rhoN) :
    (hwSet setup.N setup.Gamma v).card ≤ (gwSet setup.N setup.Gamma v).card + 1 ∧
    (gwSet setup.N setup.Gamma v).card + 1 ≤ scanwidthOf setup.N setup.Gamma + 1 := by
  have hΓ : IsTreeExtension setup.N setup.Gamma := setup.Gamma_canon.isTreeExtension
  have hvN : v ∈ setup.N.verts := hΓ.verts_eq ▸ hv
  have hgw := hΓ.gwSet_eq_inArcs_union_inter (v := v)
  have hhw := hΓ.hwSet_eq_outArcs_union_inter (v := v)
  have hd1 : Disjoint (setup.N.inArcs v)
      (gwSet setup.N setup.Gamma v ∩ hwSet setup.N setup.Gamma v) :=
    hΓ.disjoint_inArcs_hwSet.mono_right Finset.inter_subset_right
  have hd2 : Disjoint (setup.N.outArcs v)
      (gwSet setup.N setup.Gamma v ∩ hwSet setup.N setup.Gamma v) :=
    hΓ.disjoint_outArcs_gwSet.mono_right Finset.inter_subset_left
  have hcgw : (gwSet setup.N setup.Gamma v).card =
      setup.N.inDeg v + (gwSet setup.N setup.Gamma v ∩ hwSet setup.N setup.Gamma v).card := by
    calc (gwSet setup.N setup.Gamma v).card
        = (setup.N.inArcs v ∪ (gwSet setup.N setup.Gamma v ∩ hwSet setup.N setup.Gamma v)).card :=
            congrArg Finset.card hgw
      _ = setup.N.inDeg v + (gwSet setup.N setup.Gamma v ∩ hwSet setup.N setup.Gamma v).card := by
            rw [Finset.card_union_of_disjoint hd1, card_inArcs_eq_inDeg]
  have hchw : (hwSet setup.N setup.Gamma v).card =
      setup.N.outDeg v + (gwSet setup.N setup.Gamma v ∩ hwSet setup.N setup.Gamma v).card := by
    calc (hwSet setup.N setup.Gamma v).card
        = (setup.N.outArcs v ∪ (gwSet setup.N setup.Gamma v ∩ hwSet setup.N setup.Gamma v)).card :=
            congrArg Finset.card hhw
      _ = setup.N.outDeg v + (gwSet setup.N setup.Gamma v ∩ hwSet setup.N setup.Gamma v).card := by
            rw [Finset.card_union_of_disjoint hd2, card_outArcs_eq_outDeg]
  have hbin := setup.N_nonroot_binary hvN hne
  refine ⟨?_, Nat.add_le_add_right (card_gwSet_le_scanwidthOf hv) 1⟩
  rcases hbin with ⟨h1, h0 | h2⟩ | ⟨h2, h1⟩ <;> omega

/-! ### Canonicalization of Tree Extensions ([Hol23]) -/

/-- Undirected reachability inside `D[V(Γ_t)]`. -/
private def WeaklyConnInSubtree (D Γ : FinDigraph V) (t u v : V) : Prop :=
  let U := @Finset.filter _ (fun w => Γ.Reaches t w) (Classical.decPred _) Γ.verts
  Relation.ReflTransGen (fun x y => (x, y) ∈ (D.induce U).arcs ∨ (y, x) ∈ (D.induce U).arcs) u v

private theorem weaklyConnInSubtree_mono {D Γ : FinDigraph V} {t₁ t₂ u v : V}
    (ht : Γ.Reaches t₁ t₂) (h : WeaklyConnInSubtree D Γ t₂ u v) :
    WeaklyConnInSubtree D Γ t₁ u v := by
  classical
  refine Relation.ReflTransGen.mono (fun x y hxy => ?_) _ _ h
  have hsub : (D.induce (Γ.verts.filter fun w => Γ.Reaches t₂ w)).arcs ⊆
      (D.induce (Γ.verts.filter fun w => Γ.Reaches t₁ w)).arcs := by
    intro e he
    simp only [induce, Finset.mem_filter] at he ⊢
    exact ⟨he.1, ⟨he.2.1.1, reaches_trans ht he.2.1.2⟩, ⟨he.2.2.1, reaches_trans ht he.2.2.2⟩⟩
  exact hxy.imp (fun h1 => hsub h1) (fun h2 => hsub h2)

omit [DecidableEq V] in
private theorem reflTransGen_symm {R : V → V → Prop} (hR : ∀ {x y}, R x y → R y x)
    {a b : V} (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (hR hstep) ih

/-- Every finite rooted DAG `D` with a tree extension `Γ` admits a canonical tree extension `Γ'`
with `GW^D_t(Γ') ⊆ GW^D_t(Γ)` for all `t`, hence `sw_D(Γ') ≤ sw_D(Γ)` ([Hol23]). -/
theorem exists_canonicalTreeExtension_le {D Γ : FinDigraph V} (hD : D.IsDAG) (hR : D.IsRooted)
    (hΓ : IsTreeExtension D Γ) :
    ∃ Γ' : FinDigraph V, IsCanonicalTreeExtension D Γ' ∧
      (∀ t, gwSet D Γ' t ⊆ gwSet D Γ t) ∧ scanwidthOf D Γ' ≤ scanwidthOf D Γ := by
  classical
  let r := D.root hR
  have hrΓ : Γ.root hΓ.isOutTree.isRooted = r := hΓ.root_eq hD hR
  let S : V → Finset V := fun u =>
    Γ.verts.filter fun t => Γ.StrictReaches t u ∧ WeaklyConnInSubtree D Γ t t u
  have hS_nonempty : ∀ u ∈ Γ.verts, u ≠ r → (S u).Nonempty := by
    intro u hu hne
    refine ⟨r, Finset.mem_filter.mpr ⟨hrΓ ▸ Γ.root_mem_verts hΓ.isOutTree.isRooted, ?_, ?_⟩⟩
    · exact ⟨hrΓ ▸ hΓ.isOutTree.isDAG.root_reaches hΓ.isOutTree.isRooted hu, Ne.symm hne⟩
    · have hU : (Γ.verts.filter fun w => Γ.Reaches r w) = Γ.verts := by
        ext w; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hw; exact hrΓ ▸ hΓ.isOutTree.isDAG.root_reaches hΓ.isOutTree.isRooted hw
      have hind : D.induce (Γ.verts.filter fun w => Γ.Reaches r w) = D := by
        rw [hU]; ext x
        · simp [induce, hΓ.verts_eq]
        · simp only [induce, Finset.mem_filter, and_iff_left_iff_imp]
          intro hx
          exact ⟨hΓ.verts_eq.symm ▸ D.fst_mem_verts hx, hΓ.verts_eq.symm ▸ D.snd_mem_verts hx⟩
      have hwc := hD.isWeaklyConnected_of_isRooted hR
      simpa only [WeaklyConnInSubtree, hind] using
        hwc.connected r (D.root_mem_verts hR) u (hΓ.verts_eq ▸ hu)
  have exists_lowest : ∀ u ∈ Γ.verts, u ≠ r →
      ∃ p ∈ S u, ∀ t ∈ S u, Γ.Reaches t p := by
    intro u hu hne
    have hneS := hS_nonempty u hu hne
    obtain ⟨p, hpS, hpmax⟩ := Finset.exists_max_image (S u)
      (fun t => (Γ.verts.filter fun w => Γ.StrictReaches w t).card) hneS
    refine ⟨p, hpS, fun t htS => ?_⟩
    have hpu : Γ.Reaches p u := (Finset.mem_filter.mp hpS).2.1.reaches
    have htu : Γ.Reaches t u := (Finset.mem_filter.mp htS).2.1.reaches
    rcases hΓ.isOutTree.ancestors_linear htu hpu with htp | hpt
    · exact htp
    · by_cases heq : p = t
      · exact heq ▸ reaches_refl (Finset.mem_filter.mp hpS).1
      · have hlt := hΓ.isOutTree.isDAG.card_ancestors_lt ⟨hpt, heq⟩
        have hle := hpmax t htS
        omega
  let pFun : V → V := fun u =>
    if h : u ∈ Γ.verts ∧ u ≠ r then (exists_lowest u h.1 h.2).choose else u
  have hp_mem : ∀ {u}, u ∈ Γ.verts → u ≠ r → pFun u ∈ S u := by
    intro u hu hne
    dsimp only [pFun]
    split_ifs with hc
    · exact (exists_lowest u hc.1 hc.2).choose_spec.1
    · exact absurd ⟨hu, hne⟩ hc
  have hp_low : ∀ {u}, u ∈ Γ.verts → u ≠ r → ∀ t ∈ S u, Γ.Reaches t (pFun u) := by
    intro u hu hne
    dsimp only [pFun]
    split_ifs with hc
    · exact (exists_lowest u hc.1 hc.2).choose_spec.2
    · exact absurd ⟨hu, hne⟩ hc
  have hp_strict : ∀ {u}, u ∈ Γ.verts → u ≠ r → Γ.StrictReaches (pFun u) u := fun hu hne =>
    (Finset.mem_filter.mp (hp_mem hu hne)).2.1
  have hp_wc : ∀ {u}, u ∈ Γ.verts → u ≠ r → WeaklyConnInSubtree D Γ (pFun u) (pFun u) u :=
    fun hu hne => (Finset.mem_filter.mp (hp_mem hu hne)).2.2
  let arcs' : Finset (V × V) := (Γ.verts.erase r).image fun u => (pFun u, u)
  let Γ' : FinDigraph V :=
    { verts := Γ.verts
      arcs := arcs'
      fst_mem_verts := by
        intro a b hab
        obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp hab
        have ⟨hne, huΓ⟩ := Finset.mem_erase.mp hu
        cases hEq
        exact (hp_strict huΓ hne).reaches.src_mem
      snd_mem_verts := by
        intro a b hab
        obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp hab
        cases hEq
        exact (Finset.mem_erase.mp hu).2
      loopless := by
        intro a b hab
        obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp hab
        have ⟨hne, huΓ⟩ := Finset.mem_erase.mp hu
        cases hEq
        exact (hp_strict huΓ hne).ne }
  have harc' : ∀ {a b}, (a, b) ∈ Γ'.arcs ↔ b ∈ Γ.verts ∧ b ≠ r ∧ a = pFun b := by
    intro a b
    simp only [Γ', arcs', Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
    constructor
    · rintro ⟨u, ⟨hne, hu⟩, rfl, rfl⟩; exact ⟨hu, hne, rfl⟩
    · rintro ⟨hb, hne, rfl⟩; exact ⟨b, ⟨hne, hb⟩, rfl, rfl⟩
  have hΓ'_path_sub : ∀ {a b}, Relation.ReflTransGen Γ'.toDigraph.Adj a b →
      Relation.ReflTransGen Γ.toDigraph.Adj a b := by
    intro a b hp
    induction hp with
    | refl => exact .refl
    | tail _ hxy ih =>
      obtain ⟨hy, hne, rfl⟩ := harc'.mp hxy
      exact ih.trans (hp_strict hy hne).reaches.path
  have hΓ'_trans_sub : ∀ {a b}, Relation.TransGen Γ'.toDigraph.Adj a b →
      Relation.TransGen Γ.toDigraph.Adj a b := by
    intro a b ht
    induction ht with
    | single h =>
      obtain ⟨hy, hne, rfl⟩ := harc'.mp h
      exact hΓ.isOutTree.isDAG.strictReaches_iff_transGen.mp (hp_strict hy hne)
    | tail _ h ih =>
      obtain ⟨hy, hne, rfl⟩ := harc'.mp h
      exact ih.trans (hΓ.isOutTree.isDAG.strictReaches_iff_transGen.mp (hp_strict hy hne))
  have hΓ'_sub_Γ : ∀ {a b}, Γ'.StrictReaches a b → Γ.StrictReaches a b := fun hab =>
    ⟨⟨hab.reaches.src_mem, hab.reaches.tgt_mem, hΓ'_path_sub hab.reaches.path⟩, hab.ne⟩
  have hΓ'_reaches_Γ : ∀ {a b}, Γ'.Reaches a b → Γ.Reaches a b := fun hab =>
    ⟨hab.src_mem, hab.tgt_mem, hΓ'_path_sub hab.path⟩
  have hΓ'_dag : Γ'.IsDAG :=
    ⟨hΓ.isOutTree.isDAG.verts_nonempty, fun v hv => hΓ.isOutTree.isDAG.acyclic v (hΓ'_trans_sub hv)⟩
  have hΓ'_outTree : Γ'.IsOutTree := by
    refine ⟨hΓ'_dag, ⟨r, ⟨hrΓ ▸ Γ.root_mem_verts hΓ.isOutTree.isRooted, ?_⟩,
        fun u ⟨hu, hin⟩ => ?_⟩, fun u hu => ?_⟩
    · rw [inDeg_eq_zero_iff]; intro a ha; exact (harc'.mp ha).2.1 rfl
    · by_contra hne
      exact (inDeg_eq_zero_iff.mp hin) (pFun u) (harc'.mpr ⟨hu, hne, rfl⟩)
    · by_cases hur : u = r
      · subst hur
        have : Γ'.inDeg r = 0 := by
          rw [inDeg_eq_zero_iff]; intro a ha; exact (harc'.mp ha).2.1 rfl
        omega
      · have hne : Γ'.inNeighbors u = {pFun u} := by
          ext a
          rw [mem_inNeighbors, harc', Finset.mem_singleton]
          exact ⟨fun h => h.2.2, fun h => ⟨hu, hur, h⟩⟩
        rw [inDeg, hne, Finset.card_singleton]
  have hΓ'_wc : ∀ {t u}, Γ'.Reaches t u → WeaklyConnInSubtree D Γ t t u := by
    intro t u htu
    have htu_aux : ∀ {a b}, Relation.ReflTransGen Γ'.toDigraph.Adj a b →
        a ∈ Γ.verts → WeaklyConnInSubtree D Γ a a b := by
      intro a b hab
      induction hab with
      | refl => intro _; exact .refl
      | @tail x y hax hxy ih =>
        intro ha
        obtain ⟨hy, hne, rfl⟩ := harc'.mp hxy
        have h1 := ih ha
        have h2 := hp_wc hy hne
        have hax_Γ : Γ.Reaches a (pFun y) :=
          hΓ'_reaches_Γ ⟨ha, (hp_strict hy hne).reaches.src_mem, hax⟩
        exact h1.trans (weaklyConnInSubtree_mono hax_Γ h2)
    exact htu_aux htu.path htu.src_mem
  have hA_sub : ∀ e ∈ D.arcs, Γ'.StrictReaches e.1 e.2 := by
    intro ⟨x, y⟩ hxy
    have hΓxy : Γ.StrictReaches x y := hΓ.arc_strictReaches (x, y) hxy
    have hwalk : ∀ w ∈ Γ.verts, Γ'.Reaches w y → Γ.Reaches x w → Γ'.Reaches x w := by
      intro w hw hwy hxw
      induction w using hΓ.isOutTree.isDAG.wf_strictReaches.induction with
      | h w ih =>
        by_cases hxw_eq : x = w
        · subst hxw_eq; exact reaches_refl hw
        have hw_ne_r : w ≠ r := fun hwr =>
          hΓ.isOutTree.isDAG.not_reaches_of_strictReaches ⟨hxw, hxw_eq⟩
            (hwr ▸ hrΓ ▸ hΓ.isOutTree.isDAG.root_reaches hΓ.isOutTree.isRooted hxw.src_mem)
        have hxSw : x ∈ S w := by
          refine Finset.mem_filter.mpr ⟨hxw.src_mem, ⟨hxw, hxw_eq⟩, ?_⟩
          have hwy_wc : WeaklyConnInSubtree D Γ w w y := hΓ'_wc hwy
          have hwy_x : WeaklyConnInSubtree D Γ x w y := weaklyConnInSubtree_mono hxw hwy_wc
          have hxy_edge : (x, y) ∈ (D.induce (Γ.verts.filter fun z => Γ.Reaches x z)).arcs := by
            simp only [induce, Finset.mem_filter]
            exact ⟨hxy, ⟨hxw.src_mem, reaches_refl hxw.src_mem⟩,
              ⟨hΓxy.reaches.tgt_mem, hΓxy.reaches⟩⟩
          have hyw_x : WeaklyConnInSubtree D Γ x y w :=
            reflTransGen_symm (fun h => h.symm) hwy_x
          exact Relation.ReflTransGen.head (Or.inl hxy_edge) hyw_x
        have hx_le_pw : Γ.Reaches x (pFun w) := hp_low hw hw_ne_r x hxSw
        have hpw_arc : (pFun w, w) ∈ Γ'.arcs := harc'.mpr ⟨hw, hw_ne_r, rfl⟩
        have hpw_y : Γ'.Reaches (pFun w) y := reaches_trans (reaches_of_arc hpw_arc) hwy
        have hxp : Γ'.Reaches x (pFun w) :=
          ih (pFun w) (hp_strict hw hw_ne_r) (hp_strict hw hw_ne_r).reaches.src_mem hpw_y hx_le_pw
        exact reaches_trans hxp (reaches_of_arc hpw_arc)
    exact ⟨hwalk y hΓxy.reaches.tgt_mem (reaches_refl hΓxy.reaches.tgt_mem) hΓxy.reaches, hΓxy.ne⟩
  have hcomp_sub : ∀ {t z}, t ∈ Γ.verts → WeaklyConnInSubtree D Γ t t z → Γ'.Reaches t z := by
    intro t z ht htz
    induction htz with
    | refl => exact reaches_refl ht
    | @tail z₁ z₂ _ hstep ih =>
      rcases hstep with h1 | h2
      · have hD12 : (z₁, z₂) ∈ D.arcs := (Finset.mem_filter.mp h1).1
        exact reaches_trans ih (hA_sub _ hD12).reaches
      · have hD21 : (z₂, z₁) ∈ D.arcs := (Finset.mem_filter.mp h2).1
        have hΓ'21 : Γ'.StrictReaches z₂ z₁ := hA_sub _ hD21
        have hz2U : Γ.Reaches t z₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2.1).2
        rcases hΓ'_outTree.ancestors_linear ih hΓ'21.reaches with ht2 | h2t
        · exact ht2
        · by_cases heq : z₂ = t
          · subst heq; exact reaches_refl ht
          · exact absurd hz2U
              (hΓ.isOutTree.isDAG.not_reaches_of_strictReaches (hΓ'_sub_Γ ⟨h2t, heq⟩))
  have hcanon : IsCanonicalTreeExtension D Γ' := by
    refine ⟨⟨hΓ'_outTree, hΓ.verts_eq, hA_sub⟩, fun t ht => ?_⟩
    have htΓ : t ∈ Γ.verts := ht
    refine ⟨⟨t, ?_⟩, ?_⟩
    · simp only [induce, Finset.mem_inter, Finset.mem_filter]
      exact ⟨hΓ.verts_eq ▸ htΓ, ht, reaches_refl ht⟩
    let U' := Γ'.verts.filter fun w => Γ'.Reaches t w
    have hto_t : ∀ u, Γ'.Reaches t u →
        Relation.ReflTransGen
          (fun x y => (x, y) ∈ (D.induce U').arcs ∨ (y, x) ∈ (D.induce U').arcs) t u := by
      intro u htu
      have hwc := hΓ'_wc htu
      have hlift : ∀ {w}, WeaklyConnInSubtree D Γ t t w →
          Relation.ReflTransGen
            (fun x y => (x, y) ∈ (D.induce U').arcs ∨ (y, x) ∈ (D.induce U').arcs) t w := by
        intro w htw
        induction htw with
        | refl => exact .refl
        | @tail a b hta hab ih =>
          have hta' : Γ'.Reaches t a := hcomp_sub htΓ hta
          have htb' : Γ'.Reaches t b := hcomp_sub htΓ (hta.tail hab)
          refine ih.tail ?_
          rcases hab with h1 | h2
          · left
            simp only [induce, U', Finset.mem_filter] at h1 ⊢
            exact ⟨h1.1, ⟨hta'.tgt_mem, hta'⟩, ⟨htb'.tgt_mem, htb'⟩⟩
          · right
            simp only [induce, U', Finset.mem_filter] at h2 ⊢
            exact ⟨h2.1, ⟨htb'.tgt_mem, htb'⟩, ⟨hta'.tgt_mem, hta'⟩⟩
      exact hlift hwc
    intro u hu v hv
    have htu : Γ'.Reaches t u := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
    have htv : Γ'.Reaches t v := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
    have h1 := hto_t u htu
    have h2 := hto_t v htv
    exact (reflTransGen_symm (fun h => h.symm) h1).trans h2
  have hgw_sub : ∀ t, gwSet D Γ' t ⊆ gwSet D Γ t := by
    intro t e he
    obtain ⟨hD_e, h1, h2⟩ := mem_gwSet.mp he
    exact mem_gwSet.mpr ⟨hD_e, hΓ'_sub_Γ h1, hΓ'_reaches_Γ h2⟩
  refine ⟨Γ', hcanon, hgw_sub, ?_⟩
  rw [scanwidthOf_le_iff]
  intro t ht
  exact (Finset.card_le_card (hgw_sub t)).trans (card_gwSet_le_scanwidthOf ht)

/-- Every finite DAG admits at least one tree extension (via a linear topological order). -/
theorem FinDigraph.IsDAG.exists_isTreeExtension {D : FinDigraph V} (hD : D.IsDAG) :
    ∃ Γ : FinDigraph V, IsTreeExtension D Γ := by
  classical
  suffices h : ∀ (n : ℕ) (S : Finset V), S.card = n → S ⊆ D.verts →
      (∀ u ∈ D.verts, ∀ v ∈ S, (u, v) ∈ D.arcs → u ∈ S) →
      ∃ L : List V, L.Nodup ∧ L.toFinset = S ∧
        ∀ i j (hi : i < L.length) (hj : j < L.length), (L[i], L[j]) ∈ D.arcs → i < j by
    obtain ⟨L, hnd, hfin, hord⟩ := h D.verts.card D.verts rfl (Finset.Subset.refl _)
      (fun u hu _ _ _ => hu)
    have hlen : 0 < L.length := by
      have hne : L.toFinset.Nonempty := hfin.symm ▸ hD.verts_nonempty
      rcases hne with ⟨x, hx⟩
      exact List.length_pos_of_mem (List.mem_toFinset.mp hx)
    let chainArcs : Finset (V × V) := (L.zip L.tail).toFinset
    have hchain_mem : ∀ {a b}, (a, b) ∈ chainArcs ↔
        ∃ (i : ℕ) (hi : i + 1 < L.length), L[i] = a ∧ L[i + 1] = b := by
      intro a b
      rw [List.mem_toFinset]
      constructor
      · intro hm
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hm
        simp only [List.length_zip, List.length_tail, Nat.min_eq_right (Nat.sub_le _ _)] at hk
        simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at hget
        exact ⟨k, by omega, hget.1, hget.2⟩
      · rintro ⟨i, hi, rfl, rfl⟩
        refine List.mem_iff_getElem.mpr ⟨i, ?_, ?_⟩
        · simp; omega
        · simp
    let Γ : FinDigraph V :=
      { verts := D.verts
        arcs := chainArcs
        fst_mem_verts := by
          intro a b hab
          obtain ⟨i, hi, rfl, rfl⟩ := hchain_mem.mp hab
          exact hfin ▸ List.mem_toFinset.mpr (List.getElem_mem (by omega))
        snd_mem_verts := by
          intro a b hab
          obtain ⟨i, hi, rfl, rfl⟩ := hchain_mem.mp hab
          exact hfin ▸ List.mem_toFinset.mpr (List.getElem_mem hi)
        loopless := by
          intro a b hab heq
          obtain ⟨i, hi, rfl, rfl⟩ := hchain_mem.mp hab
          have := (List.Nodup.getElem_inj_iff hnd).mp heq
          omega }
    have hreach_le : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
        i ≤ j → Γ.Reaches L[i] L[j] := by
      intro i j hi hj hij
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      induction k with
      | zero => exact reaches_refl (hfin ▸ List.mem_toFinset.mpr (List.getElem_mem hi))
      | succ k ih =>
        have hstep : (L[i + k]'(by omega), L[i + k + 1]'hj) ∈ Γ.arcs :=
          hchain_mem.mpr ⟨i + k, hj, rfl, rfl⟩
        exact reaches_trans (ih (by omega) (by omega)) (reaches_of_arc hstep)
    have hreach_dir : ∀ {a b}, Relation.TransGen Γ.toDigraph.Adj a b →
        ∃ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), L[i] = a ∧ L[j] = b ∧ i < j := by
      intro a b hab
      induction hab with
      | single h =>
        obtain ⟨i, hi, rfl, rfl⟩ := hchain_mem.mp h
        exact ⟨i, i + 1, by omega, hi, rfl, rfl, Nat.lt_succ_self i⟩
      | tail _ h ih =>
        obtain ⟨i, j, hi, hj, rfl, hjb, hij⟩ := ih
        obtain ⟨k, hk, hka, rfl⟩ := hchain_mem.mp h
        have hjk : j = k := (List.Nodup.getElem_inj_iff hnd).mp (hjb.trans hka.symm)
        subst hjk
        exact ⟨i, j + 1, hi, hk, rfl, rfl, by omega⟩
    have hΓ_dag : Γ.IsDAG := ⟨hD.verts_nonempty, fun v hv => by
      obtain ⟨i, j, hi, hj, h1, h2, hij⟩ := hreach_dir hv
      have := (List.Nodup.getElem_inj_iff hnd).mp (h1.trans h2.symm)
      omega⟩
    have hΓ_root : Γ.IsRooted := by
      refine ⟨L[0]'hlen, ⟨hfin ▸ List.mem_toFinset.mpr (List.getElem_mem hlen), ?_⟩,
        fun v ⟨hv, hin⟩ => ?_⟩
      · rw [inDeg_eq_zero_iff]; intro a ha
        obtain ⟨i, hi, rfl, hEq⟩ := hchain_mem.mp ha
        have := (List.Nodup.getElem_inj_iff hnd).mp hEq
        omega
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hfin.symm ▸ hv))
        cases j with
        | zero => rfl
        | succ k =>
          exfalso
          exact (inDeg_eq_zero_iff.mp hin) L[k] (hchain_mem.mpr ⟨k, hj, rfl, rfl⟩)
    have hΓ_inDeg : ∀ v ∈ Γ.verts, Γ.inDeg v ≤ 1 := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hfin.symm ▸ hv))
      cases j with
      | zero =>
        have : Γ.inDeg L[0] = 0 := by
          rw [inDeg_eq_zero_iff]; intro a ha
          obtain ⟨i, hi, rfl, hEq⟩ := hchain_mem.mp ha
          have := (List.Nodup.getElem_inj_iff hnd).mp hEq
          omega
        omega
      | succ k =>
        have hne : Γ.inNeighbors L[k + 1] = {L[k]} := by
          ext a
          rw [mem_inNeighbors, hchain_mem, Finset.mem_singleton]
          constructor
          · rintro ⟨i, hi, rfl, hEq⟩
            have hik : i = k := by
              have := (List.Nodup.getElem_inj_iff hnd).mp hEq
              omega
            subst hik; rfl
          · rintro rfl; exact ⟨k, hj, rfl, rfl⟩
        rw [inDeg, hne, Finset.card_singleton]
    refine ⟨Γ, ⟨hΓ_dag, hΓ_root, hΓ_inDeg⟩, rfl, fun ⟨u, v⟩ huv => ?_⟩
    obtain ⟨i, hi, hiu⟩ := List.mem_iff_getElem.mp
      (List.mem_toFinset.mp (hfin.symm ▸ D.fst_mem_verts huv))
    obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp
      (List.mem_toFinset.mp (hfin.symm ▸ D.snd_mem_verts huv))
    have hij : i < j := hord i j hi hj (by rwa [hiu, hjv])
    exact ⟨hiu ▸ hjv ▸ hreach_le hi hj (Nat.le_of_lt hij), D.loopless huv⟩
  intro n
  induction n with
  | zero =>
    intro S hcard _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    exact ⟨[], List.nodup_nil, by simp, fun _ _ hi => by simp at hi⟩
  | succ n ih =>
    intro S hcard hsub hclosed
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hwS, hwmax⟩ := Finset.exists_max_image S
      (fun v => (D.verts.filter fun u => D.StrictReaches u v).card) hSne
    have hw_no_out : ∀ v ∈ S, (w, v) ∉ D.arcs := by
      intro v hvS hwv
      have hlt := hD.card_ancestors_lt (strictReaches_of_arc hwv)
      have hle := hwmax v hvS
      omega
    have hcard' : (S.erase w).card = n := by
      rw [Finset.card_erase_of_mem hwS]; omega
    have hsub' : S.erase w ⊆ D.verts := (Finset.erase_subset w S).trans hsub
    have hclosed' : ∀ u ∈ D.verts, ∀ v ∈ S.erase w, (u, v) ∈ D.arcs → u ∈ S.erase w := by
      intro u hu v hv huv
      have hvS := (Finset.mem_erase.mp hv).2
      have huS := hclosed u hu v hvS huv
      exact Finset.mem_erase.mpr ⟨fun huw => hw_no_out v hvS (huw ▸ huv), huS⟩
    obtain ⟨L', hnd', hfin', hord'⟩ := ih (S.erase w) hcard' hsub' hclosed'
    have hw_not_L' : w ∉ L' := by
      intro hm
      have : w ∈ S.erase w := hfin' ▸ List.mem_toFinset.mpr hm
      exact (Finset.mem_erase.mp this).1 rfl
    refine ⟨L' ++ [w], ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      exact ⟨hnd', List.nodup_singleton w, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]; exact fun h => hw_not_L' (h ▸ ha)⟩
    · ext x
      simp only [List.toFinset_append, Finset.mem_union, hfin', Finset.mem_erase,
        List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
      constructor
      · rintro (⟨_, hx⟩ | rfl)
        · exact hx
        · exact hwS
      · intro hx
        by_cases hxw : x = w
        · exact Or.inr hxw
        · exact Or.inl ⟨hxw, hx⟩
    · intro i j hi hj harc
      rw [List.length_append, List.length_singleton] at hi hj
      by_cases hi' : i < L'.length
      · by_cases hj' : j < L'.length
        · rw [List.getElem_append_left hi', List.getElem_append_left hj'] at harc
          exact hord' i j hi' hj' harc
        · omega
      · have hieq : i = L'.length := by omega
        subst hieq
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
          at harc
        by_cases hj' : j < L'.length
        · rw [List.getElem_append_left hj'] at harc
          have hmem : L'[j] ∈ S :=
            (Finset.mem_erase.mp (hfin' ▸ List.mem_toFinset.mpr (List.getElem_mem hj'))).2
          exact absurd harc (hw_no_out _ hmem)
        · have hjeq : j = L'.length := by omega
          subst hjeq
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
            at harc
          exact absurd rfl (D.loopless harc)

end TreeExtensionLemmas

end Papers.arxiv_2511_20771
