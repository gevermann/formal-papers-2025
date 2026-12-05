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


public import Papers.arxiv_2511_20771.SignatureLemmas

import Mathlib.Tactic.Linarith

/-!
# GW Signature Characterization (Lemma 5)

This file formalizes **Lemma 5 (`lem:vsigGW`, `main.tex:891-921`)**: characterization of valid
`GW_v(Γ)` signatures in terms of valid `HW_v(Γ)` signatures for non-root, non-leaf `v ∈ V(Γ)`.
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

/-! ### Lemma 5 (`lem:vsigGW`, `main.tex:891-921`) -/

section Lemma5

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
private theorem DirPath.head?_eq_some_first {D : FinDigraph V} (P : DirPath D) :
    P.verts.head? = some P.first := by
  rcases h : P.verts with _ | ⟨x, t⟩
  · have := P.two_le_length; simp [h] at this
  · simp [DirPath.first_eq_getElem, h]

/-- Every arc `e ∈ (φ a).arcSet` of a witness `φ` for a valid signature `[HW_v(Γ), S, ψ']`
satisfies `Γ.StrictReaches v e.2` (in particular, `e ∉ N.inArcs v`). -/
private theorem spe_hw_strictReaches_snd {N T Γ : FinDigraph V} (hΓ : IsTreeExtension N Γ)
    {v : V} {S : Finset (V × V)} (hS : S ⊆ T.arcs)
    {ψ' : S → hwSet N Γ v} {φ' : (forestBelow T S).arcs → DirPath N}
    (hφ' : IsSoftPseudoEmbedding N T (forestBelow T S) φ')
    (hfa : ∀ (a : S) (ha : a.1 ∈ (forestBelow T S).arcs), (φ' ⟨a.1, ha⟩).firstArc = (ψ' a).1)
    (a : (forestBelow T S).arcs) {e : V × V} (he : e ∈ (φ' a).arcSet) :
    Γ.StrictReaches v e.2 := by
  obtain ⟨_, haS | ⟨a₀, ha₀, ha₀a⟩⟩ := mem_forestBelow_arcs.mp a.2
  · have h1 := (spe_reaches_from_topArc hS hφ' haS a (Or.inl rfl)).2.1 e he
    rw [hfa ⟨a.1, haS⟩] at h1
    exact hΓ.isOutTree.isDAG.strictReaches_of_strict_reaches
      (mem_hwSet.mp (ψ' ⟨a.1, haS⟩).2).2.2 (hΓ.reaches_of_reaches h1)
  · have h1 := (spe_reaches_from_topArc hS hφ' ha₀ a (Or.inr ha₀a)).2.1 e he
    rw [hfa ⟨a₀, ha₀⟩] at h1
    exact hΓ.isOutTree.isDAG.strictReaches_of_strict_reaches
      (mem_hwSet.mp (ψ' ⟨a₀, ha₀⟩).2).2.2 (hΓ.reaches_of_reaches h1)

/-- Removing `a = (x, y)` from a top-arc set `S` and inserting `T.outArcs y` (when `y ∉ L(T)`)
yields a top-arc set `S_{x,y}` for the same leaf set, with `forestBelow` losing only `a`. -/
theorem expand_topArcSet {T : FinDigraph V} (hT : T.IsOutTree)
    {S₀ : Finset (V × V)} {L : Finset V} (hS : IsTopArcSetFor T S₀ L) {a : V × V} (ha : a ∈ S₀)
    (hnl : a.2 ∉ T.leaves) :
    let S' := S₀.erase a ∪ T.outArcs a.2
    IsTopArcSetFor T S' L ∧
    Disjoint (S₀.erase a) (T.outArcs a.2) ∧
    (forestBelow T S₀).arcs = insert a (forestBelow T S').arcs ∧
    a ∉ (forestBelow T S').arcs := by
  classical
  dsimp only
  set S' := S₀.erase a ∪ T.outArcs a.2
  obtain ⟨hsub, hanti, hL⟩ := (isTopArcSetFor_iff hT).mp hS
  have hdisj : Disjoint (S₀.erase a) (T.outArcs a.2) := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    have hbS := (Finset.mem_erase.mp hb1).2
    have hb_eq : b.1 = a.2 := (mem_outArcs.mp hb2).2
    exact hanti a ha b hbS (by rw [hb_eq]; exact reaches_refl (T.snd_mem_verts (hsub ha)))
  have hsub' : S' ⊆ T.arcs := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · exact hsub (Finset.mem_erase.mp h1).2
    · exact (mem_outArcs.mp h2).1
  have hanti' : ∀ b ∈ S', ∀ c ∈ S', ¬ T.Reaches b.2 c.1 := by
    intro b hb c hc hbc
    rcases Finset.mem_union.mp hb with hb1 | hb2 <;> rcases Finset.mem_union.mp hc with hc1 | hc2
    · exact hanti b (Finset.mem_erase.mp hb1).2 c (Finset.mem_erase.mp hc1).2 hbc
    · have hc_eq : c.1 = a.2 := (mem_outArcs.mp hc2).2
      rw [hc_eq] at hbc
      by_cases heq : b.2 = a.2
      · have hne_r : a.2 ≠ T.root hT.isRooted := fun hr =>
          (inDeg_eq_zero_iff.mp (T.inDeg_root hT.isRooted)) a.1 (hr ▸ hsub ha)
        have hpa := hT.eq_parent (T.snd_mem_verts (hsub ha)) hne_r (hsub ha)
        have hb' : (b.1, a.2) ∈ T.arcs := by rw [← heq]; exact hsub (Finset.mem_erase.mp hb1).2
        have hpb := hT.eq_parent (T.snd_mem_verts (hsub ha)) hne_r hb'
        exact (Finset.mem_erase.mp hb1).1 (Prod.ext (hpb.trans hpa.symm) heq)
      · have hne_r : a.2 ≠ T.root hT.isRooted := fun hr =>
          (inDeg_eq_zero_iff.mp (T.inDeg_root hT.isRooted)) a.1 (hr ▸ hsub ha)
        have h1 := (hT.strictReaches_iff_reaches_parent (T.snd_mem_verts (hsub ha)) hne_r).mp
          ⟨hbc, heq⟩
        rw [← hT.eq_parent (T.snd_mem_verts (hsub ha)) hne_r (hsub ha)] at h1
        exact hanti b (Finset.mem_erase.mp hb1).2 a ha h1
    · have hb_arc : (a.2, b.2) ∈ T.arcs := (mem_outArcs.mp hb2).2 ▸ (mem_outArcs.mp hb2).1
      exact hanti a ha c (Finset.mem_erase.mp hc1).2 (reaches_trans (reaches_of_arc hb_arc) hbc)
    · have hb_arc : (a.2, b.2) ∈ T.arcs := (mem_outArcs.mp hb2).2 ▸ (mem_outArcs.mp hb2).1
      have hc_eq : c.1 = a.2 := (mem_outArcs.mp hc2).2
      rw [hc_eq] at hbc
      exact hT.isDAG.acyclic a.2 (hT.isDAG.strictReaches_iff_transGen.mp
        (hT.isDAG.strictReaches_of_strict_reaches (strictReaches_of_arc hb_arc) hbc))
  have hleaves_out : (T.outArcs a.2).biUnion (fun e => (T.subtree e.2).leaves) =
      (T.subtree a.2).leaves := by
    ext ℓ
    simp only [Finset.mem_biUnion, mem_outArcs, mem_subtree_leaves]
    constructor
    · rintro ⟨e, ⟨heT, he1⟩, hℓT, heℓ⟩
      exact ⟨hℓT, reaches_trans (he1 ▸ reaches_of_arc heT) heℓ⟩
    · rintro ⟨hℓT, haℓ⟩
      have hne : a.2 ≠ ℓ := fun h => hnl (h ▸ hℓT)
      obtain ⟨c, hac, hcℓ⟩ := (strictReaches_iff_exists_arc_reaches hT.isDAG).mp ⟨haℓ, hne⟩
      exact ⟨(a.2, c), ⟨hac, rfl⟩, hℓT, hcℓ⟩
  have hL' : S'.biUnion (fun e => (T.subtree e.2).leaves) = L := by
    rw [← hL]
    conv_rhs => rw [← Finset.insert_erase ha, Finset.biUnion_insert]
    rw [Finset.union_biUnion, hleaves_out, Finset.union_comm]
  have ha_not_F' : a ∉ (forestBelow T S').arcs := by
    intro hmem
    obtain ⟨_, h1 | ⟨b, hbS', hba⟩⟩ := mem_forestBelow_arcs.mp hmem
    · rcases Finset.mem_union.mp h1 with h1' | h2'
      · exact (Finset.mem_erase.mp h1').1 rfl
      · exact T.loopless (hsub ha) (mem_outArcs.mp h2').2
    · rcases Finset.mem_union.mp hbS' with hb1 | hb2
      · exact hanti b (Finset.mem_erase.mp hb1).2 a ha hba
      · have hb_arc : (a.2, b.2) ∈ T.arcs := (mem_outArcs.mp hb2).2 ▸ (mem_outArcs.mp hb2).1
        exact hT.isDAG.acyclic a.2 (hT.isDAG.strictReaches_iff_transGen.mp
          (hT.isDAG.strictReaches_of_strict_reaches (strictReaches_of_arc hb_arc)
            (reaches_trans hba (reaches_of_arc (hsub ha)))))
  have hFarcs : (forestBelow T S₀).arcs = insert a (forestBelow T S').arcs := by
    ext e
    simp only [Finset.mem_insert, mem_forestBelow_arcs]
    constructor
    · rintro ⟨heT, heS | ⟨b, hbS, hbe⟩⟩
      · by_cases hea : e = a
        · exact Or.inl hea
        · exact Or.inr ⟨heT, Or.inl (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hea, heS⟩))⟩
      · by_cases hba : b = a
        · subst hba
          by_cases h1 : b.2 = e.1
          · exact Or.inr ⟨heT, Or.inl (Finset.mem_union_right _ (mem_outArcs.mpr ⟨heT, h1.symm⟩))⟩
          · obtain ⟨c, hbc, hce⟩ := (strictReaches_iff_exists_arc_reaches hT.isDAG).mp ⟨hbe, h1⟩
            exact Or.inr ⟨heT, Or.inr ⟨(b.2, c),
              Finset.mem_union_right _ (mem_outArcs.mpr ⟨hbc, rfl⟩), hce⟩⟩
        · exact Or.inr ⟨heT, Or.inr ⟨b, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hba, hbS⟩),
            hbe⟩⟩
    · rintro (rfl | ⟨heT, heS' | ⟨b, hbS', hbe⟩⟩)
      · exact ⟨hsub ha, Or.inl ha⟩
      · rcases Finset.mem_union.mp heS' with h1 | h2
        · exact ⟨heT, Or.inl (Finset.mem_erase.mp h1).2⟩
        · exact ⟨heT, Or.inr ⟨a, ha, by
            rw [(mem_outArcs.mp h2).2]; exact reaches_refl (T.snd_mem_verts (hsub ha))⟩⟩
      · rcases Finset.mem_union.mp hbS' with hb1 | hb2
        · exact ⟨heT, Or.inr ⟨b, (Finset.mem_erase.mp hb1).2, hbe⟩⟩
        · have hb_arc : (a.2, b.2) ∈ T.arcs := (mem_outArcs.mp hb2).2 ▸ (mem_outArcs.mp hb2).1
          exact ⟨heT, Or.inr ⟨a, ha, reaches_trans (reaches_of_arc hb_arc) hbe⟩⟩
  exact ⟨(isTopArcSetFor_iff hT).mpr ⟨hsub', hanti', hL'⟩, hdisj, hFarcs, ha_not_F'⟩

/-- **Lemma 5 (`lem:vsigGW`, `main.tex:891-921`)**: Let `v ∈ (V(Γ) \ {root(Γ)}) \ L(Γ)` and let
`[GW_v(Γ), S, ψ]` be a signature. Then `[GW_v(Γ), S, ψ]` is valid if and only if at least one of
conditions (1), (2), or (3) holds. -/
theorem isValidSignature_GW_iff (setup : BinNetSetup V) {v : V}
    (hv : v ∈ setup.Gamma.verts)
    (hne : v ≠ setup.Gamma.root setup.Gamma_canon.isTreeExtension.isOutTree.isRooted)
    (hnl : v ∉ setup.Gamma.leaves)
    {S : Finset (V × V)} {ψ : S → gwSet setup.N setup.Gamma v}
    (hsig : IsSignature setup.N setup.T (gwSet setup.N setup.Gamma v) S ψ) :
    IsValidSignature setup.N setup.T (gwSet setup.N setup.Gamma v) S ψ ↔
      -- Condition (1): no arc of `S` maps into `A⁻_N(v)`, and `[HW_v(Γ), S, ψ]` is valid.
      (∃ h1 : ∀ a : S, (ψ a).1 ∈ hwSet setup.N setup.Gamma v,
        (∀ a : S, (ψ a).1 ∉ setup.N.inArcs v) ∧
        IsValidSignature setup.N setup.T (hwSet setup.N setup.Gamma v) S
          (fun a => ⟨(ψ a).1, h1 a⟩)) ∨
      -- Condition (2): `(u, v) ∈ ψ(S)` for a unique `u ∈ V⁻_N(v)`, `X = ψ⁻¹(u, v) ⊆ A⁺_T(x)`,
      -- and some `ψ' : S → HW_v(Γ)` agrees with `ψ` outside `X` and maps `X` into `A⁺_N(v)`.
      (∃ u ∈ setup.N.inNeighbors v,
        (∃ a : S, (ψ a).1 = (u, v)) ∧
        (∀ u' ∈ setup.N.inNeighbors v, (∃ a : S, (ψ a).1 = (u', v)) → u' = u) ∧
        (∃ x ∈ setup.T.verts, ∀ a : S, (ψ a).1 = (u, v) → a.1 ∈ setup.T.outArcs x) ∧
        (∃ ψ' : S → hwSet setup.N setup.Gamma v,
          (∀ a : S, (ψ a).1 = (u, v) → (ψ' a).1 ∈ setup.N.outArcs v) ∧
          (∀ a : S, (ψ a).1 ≠ (u, v) → (ψ' a).1 = (ψ a).1) ∧
          IsValidSignature setup.N setup.T (hwSet setup.N setup.Gamma v) S ψ')) ∨
      -- Condition (3): `ψ(a) ∈ A⁻_N(v)` for a unique `a = (x, y) ∈ S`, `y ∉ L(T)`, and
      -- `[HW_v(Γ), (S \ {a}) ∪ A⁺_T(y), ψ']` is valid for some `ψ'` matching `ψ` outside `a`.
      (∃ a : S,
        (ψ a).1 ∈ setup.N.inArcs v ∧
        (∀ a' : S, (ψ a').1 ∈ setup.N.inArcs v → a' = a) ∧
        a.1.2 ∉ setup.T.leaves ∧
        ∃ ψ' : (S.erase a.1 ∪ setup.T.outArcs a.1.2 : Finset (V × V)) →
            hwSet setup.N setup.Gamma v,
          (∀ b : (S.erase a.1 ∪ setup.T.outArcs a.1.2 : Finset (V × V)),
            b.1 ∈ setup.T.outArcs a.1.2 → (ψ' b).1 ∈ setup.N.outArcs v) ∧
          (∀ (b : (S.erase a.1 ∪ setup.T.outArcs a.1.2 : Finset (V × V)))
              (hb : b.1 ∈ S), b.1 ≠ a.1 → (ψ' b).1 = (ψ ⟨b.1, hb⟩).1) ∧
          IsValidSignature setup.N setup.T (hwSet setup.N setup.Gamma v)
            (S.erase a.1 ∪ setup.T.outArcs a.1.2) ψ') := by
  classical
  have hΓ : IsTreeExtension setup.N setup.Gamma := setup.Gamma_canon.isTreeExtension
  have hT_ot : setup.T.IsOutTree :=
    setup.TStar.addRoot_isOutTree setup.TStar_tree.isOutTree setup.rhoT setup.rhoT_notMem
  have hN_dag : setup.N.IsDAG := setup.NStar.addRoot_isDAG setup.NStar_net.isDAG setup.rhoN
    setup.rhoN_notMem setup.NStar_net.isRooted
  have hN_root : setup.N.IsRooted := setup.NStar.addRoot_isRooted setup.rhoN setup.rhoN_notMem
    setup.NStar_net.isRooted
  have hΓ_leaves : setup.Gamma.leaves = setup.N.leaves := setup.Gamma_canon.leaves_eq
  have hTL_NL : setup.T.leaves = setup.N.leaves := by
    rw [BinNetSetup.T_eq_addRoot, BinNetSetup.N_eq_addRoot,
        setup.TStar.addRoot_leaves setup.rhoT setup.rhoT_notMem setup.TStar_tree.isNetwork.isRooted,
        setup.NStar.addRoot_leaves setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted,
        setup.leaves_eq]
  have hrΓ : setup.Gamma.root hΓ.isOutTree.isRooted = setup.rhoN :=
    (hΓ.root_eq hN_dag hN_root).trans
      (setup.NStar.addRoot_root_eq setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted)
  have hv_ne_rhoN : v ≠ setup.rhoN := hrΓ ▸ hne
  have hL_eq : leavesReachableFrom setup.N (hwSet setup.N setup.Gamma v) =
      leavesReachableFrom setup.N (gwSet setup.N setup.Gamma v) :=
    (hΓ.leavesReachableFrom_hwSet hN_dag hN_root hΓ_leaves hv hne hnl).2
  have hgw_part := hΓ.gwSet_eq_inArcs_union_inter (v := v)
  have hhw_part := hΓ.hwSet_eq_outArcs_union_inter (v := v)
  have hgw_not_in : ∀ {e}, e ∈ gwSet setup.N setup.Gamma v → e ∉ setup.N.inArcs v →
      e ∈ hwSet setup.N setup.Gamma v := by
    intro e he hni
    rw [hgw_part, Finset.mem_union] at he
    exact (Finset.mem_inter.mp (he.resolve_left hni)).2
  have hhw_not_out : ∀ {e}, e ∈ hwSet setup.N setup.Gamma v → e ∉ setup.N.outArcs v →
      e ∈ gwSet setup.N setup.Gamma v := by
    intro e he hno
    rw [hhw_part, Finset.mem_union] at he
    exact (Finset.mem_inter.mp (he.resolve_left hno)).1
  have hv_not_NL : v ∉ setup.N.leaves := hΓ_leaves ▸ hnl
  have hv_not_TL : v ∉ setup.T.leaves := hTL_NL.symm ▸ hv_not_NL
  obtain ⟨hS_sub, hS_anti, _⟩ := (isTopArcSetFor_iff hT_ot).mp hsig.topArcSet
  constructor
  · -- Forward direction: `[GW_v(Γ), S, ψ]` valid ⇒ (1) ∨ (2) ∨ (3).
    intro hval
    obtain ⟨φ, hφ, hφ_fa⟩ := hval.exists_witness
    by_cases hnone : ∀ a : S, (ψ a).1 ∉ setup.N.inArcs v
    · -- Case (a) → Condition (1)
      left
      have h1 : ∀ a : S, (ψ a).1 ∈ hwSet setup.N setup.Gamma v :=
        fun a => hgw_not_in (ψ a).2 (hnone a)
      refine ⟨h1, hnone, ⟨⟨fun e he => (mem_hwSet.mp he).1, hL_eq.symm ▸ hsig.topArcSet⟩,
        φ, hφ, hφ_fa⟩⟩
    · -- Some arc `a ∈ S` has `(ψ a).1 ∈ N.inArcs v`.
      push Not at hnone
      obtain ⟨a₀, ha₀_in⟩ := hnone
      -- First prove: EVERY `a₁, a₂ : S` with `(ψ a₁).1 ∈ N.inArcs v` and `(ψ a₂).1 ∈ N.inArcs v`
      -- MUST map to the SAME incoming arc `(ψ a₁).1 = (ψ a₂).1`!
      have huniq_inArc : ∀ a₁ a₂ : S, (ψ a₁).1 ∈ setup.N.inArcs v →
          (ψ a₂).1 ∈ setup.N.inArcs v → (ψ a₁).1 = (ψ a₂).1 := by
        intro a₁ a₂ h1 h2
        by_contra hne_arc
        have h1snd : (ψ a₁).1.2 = v := (mem_inArcs.mp h1).2
        have h2snd : (ψ a₂).1.2 = v := (mem_inArcs.mp h2).2
        have h1fst_ne : (ψ a₁).1.1 ≠ (ψ a₂).1.1 := fun hf =>
          hne_arc (Prod.ext hf (h1snd.trans h2snd.symm))
        -- Since `v` has ≥ 2 distinct incoming arcs in `N`, `N` is binary ⇒ `N.outDeg v = 1`!
        have hNin2 : 2 ≤ setup.N.inDeg v := by
          have hsub : ({(ψ a₁).1.1, (ψ a₂).1.1} : Finset V) ⊆ setup.N.inNeighbors v := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · have hm := (mem_inArcs.mp h1).1
              have hmk : ((ψ a₁).1.1, v) = (ψ a₁).1 := Prod.ext rfl h1snd.symm
              exact mem_inNeighbors.mpr (hmk.symm ▸ hm)
            · have hm := (mem_inArcs.mp h2).1
              have hmk : ((ψ a₂).1.1, v) = (ψ a₂).1 := Prod.ext rfl h2snd.symm
              exact mem_inNeighbors.mpr (hmk.symm ▸ hm)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair h1fst_ne] at hc; exact hc
        have hNout1 : setup.N.outDeg v = 1 := by
          rcases setup.N_nonroot_binary (hΓ.verts_eq ▸ hv) hv_ne_rhoN with
            ⟨hi, _ | _⟩ | ⟨_, ho⟩ <;> omega
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hNout1
        -- Both `a₁` and `a₂` must leave `v` via the unique outgoing arc `(v, w)`.
        have hex_vw : ∀ (a : S), (ψ a).1 ∈ setup.N.inArcs v →
            ∃ b : (forestBelow setup.T S).arcs, (v, w) ∈ (φ b).arcSet ∧
              (b.1 = a.1 ∨ b.1.1 = a.1.2) := by
          intro a ha_in
          have haF : a.1 ∈ (forestBelow setup.T S).arcs :=
            mem_forestBelow_arcs.mpr ⟨hS_sub a.2, Or.inl a.2⟩
          have hfa := hφ_fa a haF
          have hsnd : (φ ⟨a.1, haF⟩).firstArc.2 = v := hfa ▸ (mem_inArcs.mp ha_in).2
          by_cases hlast : (φ ⟨a.1, haF⟩).last = v
          · have ha2_nl : a.1.2 ∉ setup.T.leaves := fun hℓ =>
              hv_not_TL (hlast ▸ (hφ.leaf_last ⟨a.1, haF⟩ hℓ) ▸ hℓ)
            have hout_ne : (setup.T.outNeighbors a.1.2).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro he
              exact ha2_nl (mem_leaves.mpr ⟨setup.T.snd_mem_verts (hS_sub a.2),
                by simp [outDeg, he]⟩)
            obtain ⟨z, hz⟩ := hout_ne
            have haz : (a.1.2, z) ∈ setup.T.arcs := mem_outNeighbors.mp hz
            have hbF : (a.1.2, z) ∈ (forestBelow setup.T S).arcs :=
              mem_forestBelow_arcs.mpr ⟨haz, Or.inr ⟨a.1, a.2,
                reaches_refl (setup.T.snd_mem_verts (hS_sub a.2))⟩⟩
            have hbf : (φ ⟨(a.1.2, z), hbF⟩).first = v :=
              (hφ.last_eq_first ⟨a.1, haF⟩ ⟨(a.1.2, z), hbF⟩ rfl).symm.trans hlast
            have hfa_b := (φ ⟨(a.1.2, z), hbF⟩).firstArc_mem_arcs
            have hfa_b1 : (φ ⟨(a.1.2, z), hbF⟩).firstArc.1 = v := hbf
            have hfa_b2 : (φ ⟨(a.1.2, z), hbF⟩).firstArc.2 = w := by
              have hm : (φ ⟨(a.1.2, z), hbF⟩).firstArc.2 ∈ setup.N.outNeighbors v :=
                mem_outNeighbors.mpr (hfa_b1 ▸ hfa_b)
              rwa [hw_eq, Finset.mem_singleton] at hm
            have hfa_eq : (φ ⟨(a.1.2, z), hbF⟩).firstArc = (v, w) := Prod.ext hfa_b1 hfa_b2
            exact ⟨⟨(a.1.2, z), hbF⟩, hfa_eq ▸ (φ ⟨(a.1.2, z), hbF⟩).firstArc_mem_arcSet,
              Or.inr rfl⟩
          · have hlen3 := (φ ⟨a.1, haF⟩).three_le_length_of_last_ne (hsnd.symm ▸ hlast)
            have hmem12 : ((φ ⟨a.1, haF⟩).verts[1]'(by omega),
                (φ ⟨a.1, haF⟩).verts[2]'(by omega)) ∈ (φ ⟨a.1, haF⟩).arcSet := by
              rw [DirPath.arcSet_eq_toFinset, List.mem_toFinset, DirPath.arcList_eq_zip_tail,
                List.mem_iff_getElem]
              exact ⟨1, by simp; omega, by simp⟩
            have hv1 : (φ ⟨a.1, haF⟩).verts[1]'(by omega) = v := hsnd
            have hmemN := (φ ⟨a.1, haF⟩).mem_arcs_of_mem_arcSet hmem12
            have hv2 : (φ ⟨a.1, haF⟩).verts[2]'(by omega) = w := by
              have hm : (φ ⟨a.1, haF⟩).verts[2]'(by omega) ∈ setup.N.outNeighbors v :=
                mem_outNeighbors.mpr (hv1 ▸ hmemN)
              rwa [hw_eq, Finset.mem_singleton] at hm
            exact ⟨⟨a.1, haF⟩, hv1 ▸ hv2 ▸ hmem12, Or.inl rfl⟩
        obtain ⟨b₁, hb₁_vw, hb₁_case⟩ := hex_vw a₁ h1
        obtain ⟨b₂, hb₂_vw, hb₂_case⟩ := hex_vw a₂ h2
        rcases hb₁_case with h1eq | h1tail <;> rcases hb₂_case with h2eq | h2tail
        · -- Both `b₁ = a₁`, `b₂ = a₂`
          have hf1 : (φ b₁).first = (ψ a₁).1.1 := by
            have := hφ_fa a₁ (h1eq ▸ b₁.2)
            have hb1' : b₁ = ⟨a₁.1, h1eq ▸ b₁.2⟩ := Subtype.ext h1eq
            rw [hb1']; exact congrArg Prod.fst this
          have hf2 : (φ b₂).first = (ψ a₂).1.1 := by
            have := hφ_fa a₂ (h2eq ▸ b₂.2)
            have hb2' : b₂ = ⟨a₂.1, h2eq ▸ b₂.2⟩ := Subtype.ext h2eq
            rw [hb2']; exact congrArg Prod.fst this
          by_cases ht : b₁.1.1 = b₂.1.1
          · have hne2 : b₁.1.2 ≠ b₂.1.2 := fun h => hne_arc (by
              have : a₁ = a₂ := Subtype.ext (h1eq.symm.trans ((Prod.ext ht h).trans h2eq))
              rw [this])
            have hd := EventuallyArcDisjointList.disjoint_of_head_ne
              (hφ.eventuallyArcDisjoint b₁ b₂ ht hne2)
              (by rw [DirPath.head?_eq_some_first, DirPath.head?_eq_some_first, hf1, hf2]
                  simpa using h1fst_ne)
            exact Finset.disjoint_left.mp hd hb₁_vw hb₂_vw
          · exact Finset.disjoint_left.mp (hφ.arcDisjoint b₁ b₂ ht) hb₁_vw hb₂_vw
        · have ht : b₁.1.1 ≠ b₂.1.1 := fun heq => by
            rw [h1eq, h2tail] at heq
            exact hS_anti a₂.1 a₂.2 a₁.1 a₁.2
              (by rw [heq]; exact reaches_refl (setup.T.snd_mem_verts (hS_sub a₂.2)))
          exact Finset.disjoint_left.mp (hφ.arcDisjoint b₁ b₂ ht) hb₁_vw hb₂_vw
        · have ht : b₁.1.1 ≠ b₂.1.1 := fun heq => by
            rw [h1tail, h2eq] at heq
            exact hS_anti a₁.1 a₁.2 a₂.1 a₂.2
              (by rw [← heq]; exact reaches_refl (setup.T.snd_mem_verts (hS_sub a₁.2)))
          exact Finset.disjoint_left.mp (hφ.arcDisjoint b₁ b₂ ht) hb₁_vw hb₂_vw
        · have ht : b₁.1.1 ≠ b₂.1.1 := fun heq => by
            rw [h1tail, h2tail] at heq
            have hne_r : a₁.1.2 ≠ setup.T.root hT_ot.isRooted := fun hr =>
              (inDeg_eq_zero_iff.mp (setup.T.inDeg_root hT_ot.isRooted)) a₁.1.1
                (hr ▸ hS_sub a₁.2)
            have hp1 := hT_ot.eq_parent (setup.T.snd_mem_verts (hS_sub a₁.2)) hne_r (hS_sub a₁.2)
            have ha2' : (a₂.1.1, a₁.1.2) ∈ setup.T.arcs := by rw [heq]; exact hS_sub a₂.2
            have hp2 := hT_ot.eq_parent (setup.T.snd_mem_verts (hS_sub a₁.2)) hne_r ha2'
            have : a₁ = a₂ := Subtype.ext (Prod.ext (hp1.trans hp2.symm) heq)
            exact hne_arc (by rw [this])
          exact Finset.disjoint_left.mp (hφ.arcDisjoint b₁ b₂ ht) hb₁_vw hb₂_vw
      -- Also: if some `a ∈ S` has `(ψ a).1 ∈ N.inArcs v` AND `(φ a).last = v`, then `a` is the
      -- UNIQUE element of `S` with `(ψ a').1 ∈ N.inArcs v`!
      have huniq_if_last : ∀ (a : S), (ψ a).1 ∈ setup.N.inArcs v →
          (φ ⟨a.1, mem_forestBelow_arcs.mpr ⟨hS_sub a.2, Or.inl a.2⟩⟩).last = v →
          ∀ a' : S, (ψ a').1 ∈ setup.N.inArcs v → a' = a := by
        intro a ha_in hlast a' ha'_in
        by_contra hne_a
        have hψeq : (ψ a').1 = (ψ a).1 := huniq_inArc a' a ha'_in ha_in
        have haF : a.1 ∈ (forestBelow setup.T S).arcs :=
          mem_forestBelow_arcs.mpr ⟨hS_sub a.2, Or.inl a.2⟩
        have ha'F : a'.1 ∈ (forestBelow setup.T S).arcs :=
          mem_forestBelow_arcs.mpr ⟨hS_sub a'.2, Or.inl a'.2⟩
        have hfa : (φ ⟨a.1, haF⟩).firstArc = (ψ a).1 := hφ_fa a haF
        have hfa' : (φ ⟨a'.1, ha'F⟩).firstArc = (ψ a).1 := (hφ_fa a' ha'F).trans hψeq
        have hsame_tail : a'.1.1 = a.1.1 := by
          by_contra hnt
          exact Finset.disjoint_left.mp (hφ.arcDisjoint ⟨a'.1, ha'F⟩ ⟨a.1, haF⟩ hnt)
            (hfa' ▸ (φ ⟨a'.1, ha'F⟩).firstArc_mem_arcSet)
            (hfa ▸ (φ ⟨a.1, haF⟩).firstArc_mem_arcSet)
        have hne_head : a'.1.2 ≠ a.1.2 := fun h => hne_a (Subtype.ext (Prod.ext hsame_tail h))
        have hevd := hφ.eventuallyArcDisjoint ⟨a'.1, ha'F⟩ ⟨a.1, haF⟩ hsame_tail hne_head
        have hlen2 : (φ ⟨a.1, haF⟩).verts.length = 2 :=
          (φ ⟨a.1, haF⟩).length_eq_two_of_last_eq hN_dag
            (hlast.trans (hfa ▸ (mem_inArcs.mp ha_in).2).symm)
        have hverts_a : (φ ⟨a.1, haF⟩).verts = [(ψ a).1.1, v] := by
          rcases hlist : (φ ⟨a.1, haF⟩).verts with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩
          · simp [hlist] at hlen2
          · simp [hlist] at hlen2
          · have h0 : x0 = (ψ a).1.1 := by
              simpa [DirPath.firstArc_eq_pair, hlist] using congrArg Prod.fst hfa
            have h1 : x1 = v := by
              have h' : x1 = (ψ a).1.2 := by
                simpa [DirPath.firstArc_eq_pair, hlist] using congrArg Prod.snd hfa
              exact h'.trans (mem_inArcs.mp ha_in).2
            rw [h0, h1]
          · simp [hlist] at hlen2
        have hlen' := (φ ⟨a'.1, ha'F⟩).two_le_length
        rcases hlist' : (φ ⟨a'.1, ha'F⟩).verts with _ | ⟨y0, _ | ⟨y1, rest'⟩⟩
        · simp [hlist'] at hlen'
        · simp [hlist'] at hlen'
        · have hy0 : y0 = (ψ a).1.1 := by
            simpa [DirPath.firstArc_eq_pair, hlist'] using congrArg Prod.fst hfa'
          have hy1 : y1 = v := by
            have h' : y1 = (ψ a).1.2 := by
              simpa [DirPath.firstArc_eq_pair, hlist'] using congrArg Prod.snd hfa'
            exact h'.trans (mem_inArcs.mp ha_in).2
          rw [eventuallyArcDisjoint_iff_list, hverts_a, hlist', hy0, hy1] at hevd
          cases hevd with
          | disjoint _ _ _ hd =>
            exact (Finset.disjoint_left.mp hd) (a := ((ψ a).1.1, v)) (by simp) (by simp)
          | cons hsub => exact absurd hsub.length_and_ne.2.1 (by simp)
      -- Now split on whether `(φ a₀).last = v` (Case (c) → (3)) or `(φ a₀).last ≠ v` (Case (b) →
      -- (2)).
      have ha₀F : a₀.1 ∈ (forestBelow setup.T S).arcs :=
        mem_forestBelow_arcs.mpr ⟨hS_sub a₀.2, Or.inl a₀.2⟩
      by_cases hlast₀ : (φ ⟨a₀.1, ha₀F⟩).last = v
      · -- Case (c) → Condition (3)
        right; right
        have huniq := huniq_if_last a₀ ha₀_in hlast₀
        have ha₀_nl : a₀.1.2 ∉ setup.T.leaves := fun hℓ =>
          hv_not_TL (hlast₀ ▸ (hφ.leaf_last ⟨a₀.1, ha₀F⟩ hℓ) ▸ hℓ)
        obtain ⟨hS'_top, hS'_disj, hFarcs_eq, ha₀_not_F'⟩ :=
          expand_topArcSet (S₀ := S) (L :=
            leavesReachableFrom setup.N (gwSet setup.N setup.Gamma v))
            hT_ot hsig.topArcSet a₀.2 ha₀_nl
        set S' := S.erase a₀.1 ∪ setup.T.outArcs a₀.1.2
        have hF'_sub : (forestBelow setup.T S').arcs ⊆ (forestBelow setup.T S).arcs := by
          rw [hFarcs_eq]; exact Finset.subset_insert _ _
        have hS'_sub : S' ⊆ setup.T.arcs := ((isTopArcSetFor_iff hT_ot).mp hS'_top).1
        -- Define `ψ'(b) = (φ b).firstArc` for `b ∈ S'`.
        have hψ'_mem : ∀ b : S', (φ ⟨b.1, hF'_sub (mem_forestBelow_arcs.mpr ⟨hS'_sub b.2,
          Or.inl b.2⟩)⟩).firstArc ∈
            hwSet setup.N setup.Gamma v := by
          intro b
          have hbF := hF'_sub (mem_forestBelow_arcs.mpr ⟨hS'_sub b.2, Or.inl b.2⟩)
          rcases Finset.mem_union.mp b.2 with h1 | h2
          · obtain ⟨hne_a, hbS⟩ := Finset.mem_erase.mp h1
            have hfa := hφ_fa ⟨b.1, hbS⟩ hbF
            rw [hfa]
            exact hgw_not_in (ψ ⟨b.1, hbS⟩).2 fun hin => hne_a (congrArg Subtype.val (huniq ⟨b.1,
              hbS⟩ hin))
          · have hbfirst : (φ ⟨b.1, hbF⟩).first = v :=
              (hφ.last_eq_first ⟨a₀.1, ha₀F⟩ ⟨b.1,
                hbF⟩ (mem_outArcs.mp h2).2.symm).symm.trans hlast₀
            have harc := (φ ⟨b.1, hbF⟩).firstArc_mem_arcs
            have hst := hΓ.arc_strictReaches _ harc
            have hbf1 : (φ ⟨b.1, hbF⟩).firstArc.1 = v := hbfirst
            exact mem_hwSet.mpr ⟨harc, by rw [hbf1]; exact reaches_refl hv,
              by rw [← hbf1]; exact hst⟩
        let ψ' : S' → hwSet setup.N setup.Gamma v := fun b =>
          ⟨(φ ⟨b.1, hF'_sub (mem_forestBelow_arcs.mpr ⟨hS'_sub b.2, Or.inl b.2⟩)⟩).firstArc,
            hψ'_mem b⟩
        refine ⟨a₀, ha₀_in, huniq, ha₀_nl, ψ', ?_, ?_, ?_⟩
        · intro b hb_out
          have hbF := hF'_sub (mem_forestBelow_arcs.mpr ⟨hS'_sub b.2, Or.inl b.2⟩)
          have hbfirst : (φ ⟨b.1, hbF⟩).first = v :=
            (hφ.last_eq_first ⟨a₀.1, ha₀F⟩ ⟨b.1,
              hbF⟩ (mem_outArcs.mp hb_out).2.symm).symm.trans hlast₀
          exact mem_outArcs.mpr ⟨(φ ⟨b.1, hbF⟩).firstArc_mem_arcs, hbfirst⟩
        · intro b hbS hne_a
          have hbF := hF'_sub (mem_forestBelow_arcs.mpr ⟨hS'_sub b.2, Or.inl b.2⟩)
          exact hφ_fa ⟨b.1, hbS⟩ hbF
        · refine ⟨⟨fun e he => (mem_hwSet.mp he).1, hL_eq.symm ▸ hS'_top⟩,
            fun b => φ ⟨b.1, hF'_sub b.2⟩,
            ⟨fun b1 b2 h => hφ.last_eq_first _ _ h,
             fun b1 b2 h => hφ.arcDisjoint _ _ h,
             fun b1 b2 h1 h2 => hφ.eventuallyArcDisjoint _ _ h1 h2,
             fun b h => hφ.leaf_last _ h⟩,
            fun b hb => rfl⟩
      · -- Case (b) → Condition (2)
        right; left
        set u := (ψ a₀).1.1
        have huv : (ψ a₀).1 = (u, v) := Prod.ext rfl (mem_inArcs.mp ha₀_in).2
        have hu_in : u ∈ setup.N.inNeighbors v :=
          mem_inNeighbors.mpr (huv ▸ (mem_inArcs.mp ha₀_in).1)
        have hX_all_ne_last : ∀ a : S, (ψ a).1 = (u, v) →
            (φ ⟨a.1, mem_forestBelow_arcs.mpr ⟨hS_sub a.2, Or.inl a.2⟩⟩).last ≠ v := by
          intro a ha heq
          have ha_in : (ψ a).1 ∈ setup.N.inArcs v := ha.symm ▸ huv ▸ ha₀_in
          have := huniq_if_last a ha_in heq a₀ ha₀_in
          exact hlast₀ (by subst this; exact heq)
        have hX_same_tail : ∀ a : S, (ψ a).1 = (u, v) → a.1.1 = a₀.1.1 := by
          intro a ha
          by_contra hnt
          have haF : a.1 ∈ (forestBelow setup.T S).arcs :=
            mem_forestBelow_arcs.mpr ⟨hS_sub a.2, Or.inl a.2⟩
          exact Finset.disjoint_left.mp (hφ.arcDisjoint ⟨a.1, haF⟩ ⟨a₀.1, ha₀F⟩ hnt)
            ((hφ_fa a haF).trans ha ▸ (φ ⟨a.1, haF⟩).firstArc_mem_arcSet)
            ((hφ_fa a₀ ha₀F).trans huv ▸ (φ ⟨a₀.1, ha₀F⟩).firstArc_mem_arcSet)
        have hlen3_X : ∀ (a : (forestBelow setup.T S).arcs) (haS : a.1 ∈ S),
            (ψ ⟨a.1, haS⟩).1 = (u, v) → 3 ≤ (φ a).verts.length := by
          intro a haS hψa
          have hfa : (φ a).firstArc = (u, v) := (hφ_fa ⟨a.1, haS⟩ a.2).trans hψa
          have hne_l := hX_all_ne_last ⟨a.1, haS⟩ hψa
          exact (φ a).three_le_length_of_last_ne (by rw [hfa]; exact hne_l)
        -- Define `φ'` by stripping `u` from `φ(a)` for `a ∈ X`, keeping all other `φ(a)`.
        let φ' : (forestBelow setup.T S).arcs → DirPath setup.N := fun a =>
          if h : ∃ haS : a.1 ∈ S, (ψ ⟨a.1, haS⟩).1 = (u, v) then
            (φ a).tailPath (hlen3_X a h.1 h.2)
          else φ a
        have hφ'_first_X : ∀ (a : (forestBelow setup.T S).arcs) (haS : a.1 ∈ S)
            (hψa : (ψ ⟨a.1, haS⟩).1 = (u, v)), (φ' a).first = v := by
          intro a haS hψa
          have h : ∃ haS : a.1 ∈ S, (ψ ⟨a.1, haS⟩).1 = (u, v) := ⟨haS, hψa⟩
          simp only [φ', h, ↓reduceDIte, DirPath.first_tailPath]
          exact congrArg Prod.snd ((hφ_fa ⟨a.1, haS⟩ a.2).trans hψa)
        have hφ'_last : ∀ a, (φ' a).last = (φ a).last := fun a => by
          by_cases h : ∃ haS : a.1 ∈ S, (ψ ⟨a.1, haS⟩).1 = (u, v)
          · simp only [φ', h, ↓reduceDIte, DirPath.last_tailPath]
          · simp only [φ', h, ↓reduceDIte]
        have hφ'_arcSet_sub : ∀ a, (φ' a).arcSet ⊆ (φ a).arcSet := by
          intro a e he
          by_cases h : ∃ haS : a.1 ∈ S, (ψ ⟨a.1, haS⟩).1 = (u, v)
          · simp only [φ', h, ↓reduceDIte] at he
            have h3 := hlen3_X a h.1 h.2
            rcases hlist : (φ a).verts with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
            · simp [hlist] at h3
            · simp [hlist] at h3
            · simp only [DirPath.arcSet_eq_toFinset, DirPath.arcList_eq_zip_tail,
                DirPath.tailPath_verts, hlist, List.tail_cons,
                List.zip_cons_cons, List.mem_toFinset] at he ⊢
              exact List.mem_cons_of_mem _ he
          · simp only [φ', h, ↓reduceDIte] at he; exact he
        have hψ'_mem : ∀ a : S,
            (φ' ⟨a.1, mem_forestBelow_arcs.mpr ⟨hS_sub a.2, Or.inl a.2⟩⟩).firstArc ∈
              hwSet setup.N setup.Gamma v := by
          intro a
          have haF := mem_forestBelow_arcs.mpr ⟨hS_sub a.2, Or.inl a.2⟩
          by_cases hψa : (ψ a).1 = (u, v)
          · have hf : (φ' ⟨a.1, haF⟩).firstArc.1 = v := hφ'_first_X ⟨a.1, haF⟩ a.2 hψa
            have harc := (φ' ⟨a.1, haF⟩).firstArc_mem_arcs
            exact mem_hwSet.mpr ⟨harc, by rw [hf]; exact reaches_refl hv,
              by rw [← hf]; exact hΓ.arc_strictReaches _ harc⟩
          · have hnot : ¬ ∃ haS : a.1 ∈ S, (ψ ⟨a.1, haS⟩).1 = (u, v) := fun ⟨_, h⟩ => hψa h
            simp only [φ', hnot, ↓reduceDIte]
            rw [hφ_fa a haF]
            exact hgw_not_in (ψ a).2 fun hin => hψa ((huniq_inArc a a₀ hin ha₀_in).trans huv)
        let ψ' : S → hwSet setup.N setup.Gamma v := fun a =>
          ⟨(φ' ⟨a.1, mem_forestBelow_arcs.mpr ⟨hS_sub a.2, Or.inl a.2⟩⟩).firstArc, hψ'_mem a⟩
        refine ⟨u, hu_in, ⟨a₀, huv⟩, fun u' hu' ⟨a', ha'⟩ => ?_,
          ⟨a₀.1.1, setup.T.fst_mem_verts (hS_sub a₀.2), fun a ha =>
            mem_outArcs.mpr ⟨hS_sub a.2, hX_same_tail a ha⟩⟩,
          ψ', ?_, ?_, ?_⟩
        · have ha'_in : (ψ a').1 ∈ setup.N.inArcs v :=
            mem_inArcs.mpr ⟨ha' ▸ mem_inNeighbors.mp hu', congrArg Prod.snd ha'⟩
          exact congrArg Prod.fst (ha'.symm.trans ((huniq_inArc a' a₀ ha'_in ha₀_in).trans huv))
        · intro a hψa
          have haF := mem_forestBelow_arcs.mpr ⟨hS_sub a.2, Or.inl a.2⟩
          exact mem_outArcs.mpr ⟨(φ' ⟨a.1, haF⟩).firstArc_mem_arcs,
            hφ'_first_X ⟨a.1, haF⟩ a.2 hψa⟩
        · intro a hψa
          have haF := mem_forestBelow_arcs.mpr ⟨hS_sub a.2, Or.inl a.2⟩
          have hnot : ¬ ∃ haS : a.1 ∈ S, (ψ ⟨a.1, haS⟩).1 = (u, v) := fun ⟨_, h⟩ => hψa h
          simp only [ψ', φ', hnot, ↓reduceDIte]
          exact hφ_fa a haF
        · refine ⟨⟨fun e he => (mem_hwSet.mp he).1, hL_eq.symm ▸ hsig.topArcSet⟩, φ',
            ⟨?_, ?_, ?_, ?_⟩, fun a ha => rfl⟩
          · -- (SPE1) for `φ'`
            intro a b hab
            have hb_not_S : b.1 ∉ S := fun hbS =>
              by
                obtain ⟨_, haS | ⟨a₁, ha₁, ha₁a⟩⟩ := mem_forestBelow_arcs.mp a.2
                · exact hS_anti a.1 haS b.1 hbS
                    (hab ▸ reaches_refl (setup.T.snd_mem_verts (hS_sub haS)))
                · exact hS_anti a₁ ha₁ b.1 hbS
                    (reaches_trans ha₁a (hab ▸ reaches_of_arc (mem_forestBelow_arcs.mp a.2).1))
            have hnotb : ¬ ∃ haS : b.1 ∈ S, (ψ ⟨b.1, haS⟩).1 = (u, v) := fun ⟨h, _⟩ => hb_not_S h
            rw [hφ'_last a]
            simp only [φ', hnotb, ↓reduceDIte]
            exact hφ.last_eq_first a b hab
          · -- (SPE2) for `φ'`
            intro a b hne
            exact (hφ.arcDisjoint a b hne).mono (hφ'_arcSet_sub a) (hφ'_arcSet_sub b)
          · -- (SPE3) for `φ'`
            intro a b h1 h2
            have hevd := hφ.eventuallyArcDisjoint a b h1 h2
            by_cases ha : ∃ haS : a.1 ∈ S, (ψ ⟨a.1, haS⟩).1 = (u, v) <;>
              by_cases hb : ∃ hbS : b.1 ∈ S, (ψ ⟨b.1, hbS⟩).1 = (u, v)
            · simp only [φ', ha, hb, ↓reduceDIte]
              have hfa : (φ a).firstArc = (u, v) := (hφ_fa ⟨a.1, ha.1⟩ a.2).trans ha.2
              have hfb : (φ b).firstArc = (u, v) := (hφ_fa ⟨b.1, hb.1⟩ b.2).trans hb.2
              have h3a := hlen3_X a ha.1 ha.2
              have h3b := hlen3_X b hb.1 hb.2
              rcases hla : (φ a).verts with _ | ⟨x0, _ | ⟨x1, ra⟩⟩
              · simp [hla] at h3a
              · simp [hla] at h3a
              · rcases hlb : (φ b).verts with _ | ⟨y0, _ | ⟨y1, rb⟩⟩
                · simp [hlb] at h3b
                · simp [hlb] at h3b
                · have hx0 : x0 = u := by
                    simpa [DirPath.firstArc_eq_pair, hla] using congrArg Prod.fst hfa
                  have hy0 : y0 = u := by
                    simpa [DirPath.firstArc_eq_pair, hlb] using congrArg Prod.fst hfb
                  have hx1 : x1 = v := by
                    simpa [DirPath.firstArc_eq_pair, hla] using congrArg Prod.snd hfa
                  have hy1 : y1 = v := by
                    simpa [DirPath.firstArc_eq_pair, hlb] using congrArg Prod.snd hfb
                  rw [eventuallyArcDisjoint_iff_list, hla, hlb, hx0, hy0, hx1, hy1] at hevd
                  cases hevd with
                  | disjoint _ _ _ hd =>
                    exact absurd (by simp) ((Finset.disjoint_left.mp hd) (a := (u, v)) (by simp))
                  | cons htail =>
                    simpa only [eventuallyArcDisjoint_iff_list, DirPath.tailPath_verts, hla, hlb,
                      List.tail_cons,
                      hx1, hy1] using htail
            · -- `a ∈ X`, `b ∉ X`: `φ(a)` starts with `(u, v)`, `φ(b)` starts with `ψ(b) ≠ (u, v)`,
              -- so `φ(a)` and `φ(b)` are ALREADY arc-disjoint!
              have hdisj_ab : ArcDisjoint (φ a) (φ b) := by
                have hbS : b.1 ∈ S := by
                  obtain ⟨_, hb1 | ⟨c, hcS, hcb⟩⟩ := mem_forestBelow_arcs.mp b.2
                  · exact hb1
                  · exfalso; exact hS_anti c hcS a.1 ha.1 (h1 ▸ hcb)
                have hfb : (φ b).firstArc = (ψ ⟨b.1, hbS⟩).1 := hφ_fa ⟨b.1, hbS⟩ b.2
                have hfa : (φ a).firstArc = (u, v) := (hφ_fa ⟨a.1, ha.1⟩ a.2).trans ha.2
                have hne_fa : (φ a).firstArc ≠ (φ b).firstArc := fun heq =>
                  hb ⟨hbS, hfb.symm.trans (heq.symm.trans hfa)⟩
                -- If `first` differs, `disjoint_of_head_ne`; if `first` equals `u`, second differs
                -- (`v ≠ (ψ b).2`), so stripping `u` still forces `disjoint_of_head_ne` →
                -- arc-disjoint!
                have h3a := hlen3_X a ha.1 ha.2
                have h2b := (φ b).two_le_length
                rcases hla : (φ a).verts with _ | ⟨x0, _ | ⟨x1, ra⟩⟩
                · simp [hla] at h3a
                · simp [hla] at h3a
                · rcases hlb : (φ b).verts with _ | ⟨y0, _ | ⟨y1, rb⟩⟩
                  · simp [hlb] at h2b
                  · simp [hlb] at h2b
                  · by_cases hxy0 : x0 = y0
                    · subst hxy0
                      rw [eventuallyArcDisjoint_iff_list, hla, hlb] at hevd
                      have hne1 : x1 ≠ y1 := fun h => hne_fa (by
                        simp [DirPath.firstArc_eq_pair, hla, hlb, h])
                      cases hevd with
                      | disjoint _ _ _ hd => simpa [arcDisjoint_iff_disjoint,
                          DirPath.arcSet_eq_toFinset, DirPath.arcList_eq_zip_tail,
                          hla, hlb] using hd
                      | cons hsub_evd =>
                        have hd' := EventuallyArcDisjointList.disjoint_of_head_ne hsub_evd
                          (by simpa using hne1)
                        rw [arcDisjoint_iff_disjoint, DirPath.arcSet_eq_toFinset,
                          DirPath.arcSet_eq_toFinset, DirPath.arcList_eq_zip_tail,
                          DirPath.arcList_eq_zip_tail, hla, hlb]
                        simp only [List.tail_cons, List.zip_cons_cons, List.toFinset_cons,
                          Finset.disjoint_insert_left, Finset.disjoint_insert_right,
                          Finset.mem_insert, Prod.mk.injEq, true_and, not_or]
                        have hnot_in_b : (x0, x1) ∉ (y1 :: rb).zip rb := fun hm => by
                          have h1 := (List.of_mem_zip hm).1
                          have hnd := (φ b).nodup_of_isDAG hN_dag
                          rw [hlb, List.nodup_cons] at hnd
                          exact hnd.1 h1
                        have hnot_in_a : (x0, y1) ∉ (x1 :: ra).zip ra := fun hm => by
                          have h1 := (List.of_mem_zip hm).1
                          have hnd := (φ a).nodup_of_isDAG hN_dag
                          rw [hla, List.nodup_cons] at hnd
                          exact hnd.1 h1
                        exact ⟨⟨hne1.symm, by simpa using hnot_in_a⟩,
                          ⟨by simpa using hnot_in_b, hd'⟩⟩
                    · rw [eventuallyArcDisjoint_iff_list, hla, hlb] at hevd
                      have hd := EventuallyArcDisjointList.disjoint_of_head_ne hevd
                        (by simpa using hxy0)
                      simpa [arcDisjoint_iff_disjoint, DirPath.arcSet_eq_toFinset,
                        DirPath.arcList_eq_zip_tail, hla, hlb] using hd
              have hdisj' : ArcDisjoint (φ' a) (φ' b) :=
                hdisj_ab.mono (hφ'_arcSet_sub a) (hφ'_arcSet_sub b)
              refine EventuallyArcDisjointList.disjoint (φ' a).two_le_length (φ' b).two_le_length
                (fun heq => Finset.disjoint_left.mp hdisj' (φ' a).firstArc_mem_arcSet
                  (by rw [DirPath.arcSet_eq_toFinset, DirPath.arcList_eq_zip_tail]; rw [← heq]
                      exact (φ' a).firstArc_mem_arcSet))
                hdisj'
            · -- Symmetric: `a ∉ X`, `b ∈ X`
              have hdisj_ba : ArcDisjoint (φ b) (φ a) := by
                have haS : a.1 ∈ S := by
                  obtain ⟨_, ha1 | ⟨c, hcS, hca⟩⟩ := mem_forestBelow_arcs.mp a.2
                  · exact ha1
                  · exfalso; exact hS_anti c hcS b.1 hb.1 (h1.symm ▸ hca)
                have hfa : (φ a).firstArc = (ψ ⟨a.1, haS⟩).1 := hφ_fa ⟨a.1, haS⟩ a.2
                have hfb : (φ b).firstArc = (u, v) := (hφ_fa ⟨b.1, hb.1⟩ b.2).trans hb.2
                have hne_fa : (φ b).firstArc ≠ (φ a).firstArc := fun heq =>
                  ha ⟨haS, hfa.symm.trans (heq.symm.trans hfb)⟩
                have hevd_sym := hevd.symm
                have h3b := hlen3_X b hb.1 hb.2
                have h2a := (φ a).two_le_length
                rcases hlb : (φ b).verts with _ | ⟨x0, _ | ⟨x1, rb⟩⟩
                · simp [hlb] at h3b
                · simp [hlb] at h3b
                · rcases hla : (φ a).verts with _ | ⟨y0, _ | ⟨y1, ra⟩⟩
                  · simp [hla] at h2a
                  · simp [hla] at h2a
                  · by_cases hxy0 : x0 = y0
                    · subst hxy0
                      rw [hlb, hla] at hevd_sym
                      have hne1 : x1 ≠ y1 := fun h => hne_fa (by
                        simp [DirPath.firstArc_eq_pair, hlb, hla, h])
                      cases hevd_sym with
                      | disjoint _ _ _ hd => simpa [arcDisjoint_iff_disjoint,
                          DirPath.arcSet_eq_toFinset, DirPath.arcList_eq_zip_tail,
                          hlb, hla] using hd
                      | cons hsub_evd =>
                        have hd' := EventuallyArcDisjointList.disjoint_of_head_ne hsub_evd
                          (by simpa using hne1)
                        rw [arcDisjoint_iff_disjoint, DirPath.arcSet_eq_toFinset,
                          DirPath.arcSet_eq_toFinset, DirPath.arcList_eq_zip_tail,
                          DirPath.arcList_eq_zip_tail, hlb, hla]
                        simp only [List.tail_cons, List.zip_cons_cons, List.toFinset_cons,
                          Finset.disjoint_insert_left, Finset.disjoint_insert_right,
                          Finset.mem_insert, Prod.mk.injEq, true_and, not_or]
                        have hnot_in_a : (x0, x1) ∉ (y1 :: ra).zip ra := fun hm => by
                          have h1 := (List.of_mem_zip hm).1
                          have hnd := (φ a).nodup_of_isDAG hN_dag
                          rw [hla, List.nodup_cons] at hnd
                          exact hnd.1 h1
                        have hnot_in_b : (x0, y1) ∉ (x1 :: rb).zip rb := fun hm => by
                          have h1 := (List.of_mem_zip hm).1
                          have hnd := (φ b).nodup_of_isDAG hN_dag
                          rw [hlb, List.nodup_cons] at hnd
                          exact hnd.1 h1
                        exact ⟨⟨hne1.symm, by simpa using hnot_in_b⟩,
                          ⟨by simpa using hnot_in_a, hd'⟩⟩
                    · rw [hlb, hla] at hevd_sym
                      have hd := EventuallyArcDisjointList.disjoint_of_head_ne hevd_sym
                        (by simpa using hxy0)
                      simpa [arcDisjoint_iff_disjoint, DirPath.arcSet_eq_toFinset,
                        DirPath.arcList_eq_zip_tail, hlb, hla] using hd
              have hdisj' : ArcDisjoint (φ' a) (φ' b) :=
                hdisj_ba.symm.mono (hφ'_arcSet_sub a) (hφ'_arcSet_sub b)
              refine EventuallyArcDisjointList.disjoint (φ' a).two_le_length (φ' b).two_le_length
                (fun heq => Finset.disjoint_left.mp hdisj' (φ' a).firstArc_mem_arcSet
                  (by rw [DirPath.arcSet_eq_toFinset, DirPath.arcList_eq_zip_tail]; rw [← heq]
                      exact (φ' a).firstArc_mem_arcSet))
                hdisj'
            · simp only [φ', ha, hb, ↓reduceDIte]; exact hevd
          · -- (SPE4) for `φ'`
            intro a hℓ; rw [hφ'_last a]; exact hφ.leaf_last a hℓ
  · -- Backward direction: (1) ∨ (2) ∨ (3) ⇒ `[GW_v(Γ), S, ψ]` valid.
    rintro (⟨h1, _, hval1⟩ | ⟨u, hu_in, _, huniq_u, ⟨x, _, hx_sub⟩, ψ', hψ'_X, hψ'_rest, hval2⟩ |
            ⟨a₀, ha₀_in, huniq_a, ha₀_nl, ψ', hψ'_out, hψ'_rest, hval3⟩)
    · -- Condition (1)
      obtain ⟨φ', hφ', hfa'⟩ := hval1.exists_witness
      exact ⟨hsig, φ', hφ', hfa'⟩
    · -- Condition (2): prepend `(u, v)` to `φ'(a)` for `a ∈ X`.
      obtain ⟨φ', hφ', hfa'⟩ := hval2.exists_witness
      have huv_arc : (u, v) ∈ setup.N.arcs := mem_inNeighbors.mp hu_in
      have hfirst_X : ∀ (a : (forestBelow setup.T S).arcs) (haS : a.1 ∈ S),
          (ψ ⟨a.1, haS⟩).1 = (u, v) → (φ' a).first = v := fun a haS hψa => by
        have h1 := hfa' ⟨a.1, haS⟩ a.2
        have h2 := hψ'_X ⟨a.1, haS⟩ hψa
        exact (congrArg Prod.fst h1).trans (mem_outArcs.mp h2).2
      let φ : (forestBelow setup.T S).arcs → DirPath setup.N := fun a =>
        if h : ∃ haS : a.1 ∈ S, (ψ ⟨a.1, haS⟩).1 = (u, v) then
          (φ' a).cons u (hfirst_X a h.1 h.2 ▸ huv_arc)
        else φ' a
      have huv_not_φ' : ∀ a : (forestBelow setup.T S).arcs, (u, v) ∉ (φ' a).arcSet := fun a h =>
        (spe_hw_strictReaches_snd hΓ hS_sub hφ' hfa' a h).ne rfl
      have hφ_last : ∀ a, (φ a).last = (φ' a).last := fun a => by
        by_cases h : ∃ haS : a.1 ∈ S, (ψ ⟨a.1, haS⟩).1 = (u, v)
        · simp only [φ, h, ↓reduceDIte, DirPath.last_cons]
        · simp only [φ, h, ↓reduceDIte]
      have hcons_arcSet : ∀ (P : DirPath setup.N) (hu : (u, P.first) ∈ setup.N.arcs),
          (P.cons u hu).arcSet = insert (u, P.first) P.arcSet := by
        intro P hu
        rcases P with ⟨vs, hlen, hch⟩
        rcases vs with _ | ⟨x0, rest⟩
        · simp at hlen
        · simp [DirPath.cons_verts, DirPath.first_eq_getElem, DirPath.arcSet_eq_toFinset,
            DirPath.arcList_eq_zip_tail]
      refine ⟨hsig, φ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · -- (SPE1)
        intro a b hab
        have hb_not_S : b.1 ∉ S := fun hbS => by
          obtain ⟨_, haS | ⟨a₁, ha₁, ha₁a⟩⟩ := mem_forestBelow_arcs.mp a.2
          · exact hS_anti a.1 haS b.1 hbS
              (hab ▸ reaches_refl (setup.T.snd_mem_verts (hS_sub haS)))
          · exact hS_anti a₁ ha₁ b.1 hbS
              (reaches_trans ha₁a (hab ▸ reaches_of_arc (mem_forestBelow_arcs.mp a.2).1))
        have hnotb : ¬ ∃ hbS : b.1 ∈ S, (ψ ⟨b.1, hbS⟩).1 = (u, v) := fun ⟨h, _⟩ => hb_not_S h
        rw [hφ_last a]; simp only [φ, hnotb, ↓reduceDIte]
        exact hφ'.last_eq_first a b hab
      · -- (SPE2)
        intro a b hne
        by_cases ha : ∃ haS : a.1 ∈ S, (ψ ⟨a.1, haS⟩).1 = (u, v) <;>
          by_cases hb : ∃ hbS : b.1 ∈ S, (ψ ⟨b.1, hbS⟩).1 = (u, v)
        · exfalso
          exact hne ((mem_outArcs.mp (hx_sub ⟨a.1, ha.1⟩ ha.2)).2.trans
            (mem_outArcs.mp (hx_sub ⟨b.1, hb.1⟩ hb.2)).2.symm)
        · simp only [φ, ha, hb, ↓reduceDIte]
          rw [arcDisjoint_iff_disjoint, hcons_arcSet, Finset.disjoint_insert_left,
            hfirst_X a ha.1 ha.2]
          exact ⟨huv_not_φ' b, hφ'.arcDisjoint a b hne⟩
        · simp only [φ, ha, hb, ↓reduceDIte]
          rw [arcDisjoint_iff_disjoint, hcons_arcSet, Finset.disjoint_insert_right,
            hfirst_X b hb.1 hb.2]
          exact ⟨huv_not_φ' a, hφ'.arcDisjoint a b hne⟩
        · simp only [φ, ha, hb, ↓reduceDIte]; exact hφ'.arcDisjoint a b hne
      · -- (SPE3)
        intro a b h1 h2
        have hevd' := hφ'.eventuallyArcDisjoint a b h1 h2
        by_cases ha : ∃ haS : a.1 ∈ S, (ψ ⟨a.1, haS⟩).1 = (u, v) <;>
          by_cases hb : ∃ hbS : b.1 ∈ S, (ψ ⟨b.1, hbS⟩).1 = (u, v)
        · simp only [φ, ha, hb, ↓reduceDIte, eventuallyArcDisjoint_iff_list, DirPath.cons_verts]
          exact EventuallyArcDisjointList.cons hevd'
        · -- `a ∈ X`, `b ∉ X`: `φ'(a).first = v`, while `φ'(b).first ≠ v` (since `b ∈ S \ X`
          -- has `ψ'(b) = ψ(b) ∈ GW_v(Γ)` ⇒ `Γ.StrictReaches (ψ b).1 v`), so `φ'(a)` & `φ'(b)` are
          -- arc-disjoint, and `(u, v) ∉ (φ' b).arcSet` ⇒ `φ(a)` & `φ(b)` are arc-disjoint!
          have hbS : b.1 ∈ S := by
            obtain ⟨_, hb1 | ⟨c, hcS, hcb⟩⟩ := mem_forestBelow_arcs.mp b.2
            · exact hb1
            · exfalso; exact hS_anti c hcS a.1 ha.1 (h1 ▸ hcb)
          have hfb_ne_v : (φ' b).first ≠ v := by
            have hfb : (φ' b).firstArc = (ψ ⟨b.1, hbS⟩).1 :=
              (hfa' ⟨b.1, hbS⟩ b.2).trans (hψ'_rest ⟨b.1, hbS⟩ fun h => hb ⟨hbS, h⟩)
            have hst := (mem_gwSet.mp (ψ ⟨b.1, hbS⟩).2).2.1
            rw [← congrArg Prod.fst hfb] at hst
            exact hst.ne
          have hdisj' : Disjoint (φ' a).arcSet (φ' b).arcSet :=
            EventuallyArcDisjointList.disjoint_of_head_ne hevd'
              (by rw [DirPath.head?_eq_some_first, DirPath.head?_eq_some_first,
                hfirst_X a ha.1 ha.2]
                  simpa using hfb_ne_v.symm)
          have hdisj : Disjoint (φ a).arcSet (φ b).arcSet := by
            simp only [φ, ha, hb, ↓reduceDIte]
            rw [hcons_arcSet, Finset.disjoint_insert_left, hfirst_X a ha.1 ha.2]
            exact ⟨huv_not_φ' b, hdisj'⟩
          refine EventuallyArcDisjointList.disjoint (φ a).two_le_length (φ b).two_le_length
            (fun heq => Finset.disjoint_left.mp hdisj (φ a).firstArc_mem_arcSet
              (by rw [DirPath.arcSet_eq_toFinset, DirPath.arcList_eq_zip_tail]; rw [← heq]
                  exact (φ a).firstArc_mem_arcSet))
            hdisj
        · have haS : a.1 ∈ S := by
            obtain ⟨_, ha1 | ⟨c, hcS, hca⟩⟩ := mem_forestBelow_arcs.mp a.2
            · exact ha1
            · exfalso; exact hS_anti c hcS b.1 hb.1 (h1.symm ▸ hca)
          have hfa_ne_v : (φ' a).first ≠ v := by
            have hfa : (φ' a).firstArc = (ψ ⟨a.1, haS⟩).1 :=
              (hfa' ⟨a.1, haS⟩ a.2).trans (hψ'_rest ⟨a.1, haS⟩ fun h => ha ⟨haS, h⟩)
            have hst := (mem_gwSet.mp (ψ ⟨a.1, haS⟩).2).2.1
            rw [← congrArg Prod.fst hfa] at hst
            exact hst.ne
          have hdisj' : Disjoint (φ' a).arcSet (φ' b).arcSet :=
            EventuallyArcDisjointList.disjoint_of_head_ne hevd'
              (by rw [DirPath.head?_eq_some_first, DirPath.head?_eq_some_first,
                hfirst_X b hb.1 hb.2]
                  simpa using hfa_ne_v)
          have hdisj : Disjoint (φ a).arcSet (φ b).arcSet := by
            simp only [φ, ha, hb, ↓reduceDIte]
            rw [hcons_arcSet, Finset.disjoint_insert_right, hfirst_X b hb.1 hb.2]
            exact ⟨huv_not_φ' a, hdisj'⟩
          refine EventuallyArcDisjointList.disjoint (φ a).two_le_length (φ b).two_le_length
            (fun heq => Finset.disjoint_left.mp hdisj (φ a).firstArc_mem_arcSet
              (by rw [DirPath.arcSet_eq_toFinset, DirPath.arcList_eq_zip_tail]; rw [← heq]
                  exact (φ a).firstArc_mem_arcSet))
            hdisj
        · simp only [φ, ha, hb, ↓reduceDIte]; exact hevd'
      · -- (SPE4)
        intro a hℓ; rw [hφ_last a]; exact hφ'.leaf_last a hℓ
      · -- First arcs on `S`
        intro a ha
        by_cases hψa : (ψ a).1 = (u, v)
        · have h : ∃ haS : a.1 ∈ S, (ψ ⟨a.1, haS⟩).1 = (u, v) := ⟨a.2, hψa⟩
          simp only [φ, h, ↓reduceDIte, DirPath.firstArc_cons]
          rw [hfirst_X ⟨a.1, ha⟩ a.2 hψa, hψa]
        · have h : ¬ ∃ haS : a.1 ∈ S, (ψ ⟨a.1, haS⟩).1 = (u, v) := fun ⟨_, h'⟩ => hψa h'
          simp only [φ, h, ↓reduceDIte]
          exact (hfa' a ha).trans (hψ'_rest a hψa)
    · -- Condition (3): map `a₀` to the length-1 path `(ψ a₀).1`, keep `φ'` on `forestBelow T S'`.
      obtain ⟨hS'_top, _, hFarcs_eq, ha₀_not_F'⟩ :=
        expand_topArcSet (S₀ := S) (L := leavesReachableFrom setup.N (gwSet setup.N setup.Gamma v))
          hT_ot hsig.topArcSet a₀.2 ha₀_nl
      set S' := S.erase a₀.1 ∪ setup.T.outArcs a₀.1.2
      have hS'_sub : S' ⊆ setup.T.arcs := ((isTopArcSetFor_iff hT_ot).mp hS'_top).1
      obtain ⟨φ', hφ', hfa'⟩ := hval3.exists_witness
      have ha₀_arc : (ψ a₀).1 ∈ setup.N.arcs := (mem_inArcs.mp ha₀_in).1
      have ha₀_snd : (ψ a₀).1.2 = v := (mem_inArcs.mp ha₀_in).2
      have ha₀_not_φ' : ∀ b : (forestBelow setup.T S').arcs, (ψ a₀).1 ∉ (φ' b).arcSet :=
        fun b h => (spe_hw_strictReaches_snd hΓ hS'_sub hφ' hfa' b h).ne ha₀_snd.symm
      have hmem_F' : ∀ b : (forestBelow setup.T S).arcs, b.1 ≠ a₀.1 →
          b.1 ∈ (forestBelow setup.T S').arcs := fun b hne =>
        (Finset.mem_insert.mp (hFarcs_eq ▸ b.2)).resolve_left hne
      let φ : (forestBelow setup.T S).arcs → DirPath setup.N := fun b =>
        if h : b.1 = a₀.1 then DirPath.single ha₀_arc
        else φ' ⟨b.1, hmem_F' b h⟩
      have hdisj_a₀ : ∀ b : (forestBelow setup.T S').arcs,
          ArcDisjoint (DirPath.single ha₀_arc) (φ' b) := fun b => by
        rw [arcDisjoint_iff_disjoint]
        have hsing : (DirPath.single ha₀_arc).arcSet = {(ψ a₀).1} := by
          simp [DirPath.single_verts, DirPath.arcSet_eq_toFinset, DirPath.arcList_eq_zip_tail]
        rw [hsing, Finset.disjoint_singleton_left]
        exact ha₀_not_φ' b
      have hevd_of_disj : ∀ {P Q : DirPath setup.N}, ArcDisjoint P Q →
          EventuallyArcDisjoint P Q := fun {P Q} hd =>
        EventuallyArcDisjointList.disjoint P.two_le_length Q.two_le_length
          (fun heq => Finset.disjoint_left.mp hd P.firstArc_mem_arcSet
            (by
              rw [DirPath.arcSet_eq_toFinset, DirPath.arcList_eq_zip_tail, ← heq]
              exact P.firstArc_mem_arcSet))
          hd
      refine ⟨hsig, φ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · -- (SPE1)
        intro b c hbc
        have hc_ne : c.1 ≠ a₀.1 := fun h => by
          rw [h] at hbc
          obtain ⟨_, hbS | ⟨d, hdS, hdb⟩⟩ := mem_forestBelow_arcs.mp b.2
          · exact hS_anti b.1 hbS a₀.1 a₀.2
              (hbc ▸ reaches_refl (setup.T.snd_mem_verts (hS_sub hbS)))
          · exact hS_anti d hdS a₀.1 a₀.2
              (reaches_trans hdb (hbc ▸ reaches_of_arc (mem_forestBelow_arcs.mp b.2).1))
        by_cases hb : b.1 = a₀.1
        · simp only [φ, hb, hc_ne, ↓reduceDIte, DirPath.last_single]
          have hc_out : c.1 ∈ setup.T.outArcs a₀.1.2 :=
            mem_outArcs.mpr ⟨(mem_forestBelow_arcs.mp c.2).1, hbc.symm.trans (congrArg Prod.snd hb)⟩
          have hcS' : c.1 ∈ S' := Finset.mem_union_right _ hc_out
          have hfa := hfa' ⟨c.1, hcS'⟩ (hmem_F' c hc_ne)
          have hcout := hψ'_out ⟨c.1, hcS'⟩ hc_out
          exact ha₀_snd.trans ((congrArg Prod.fst hfa).trans (mem_outArcs.mp hcout).2).symm
        · simp only [φ, hb, hc_ne, ↓reduceDIte]
          exact hφ'.last_eq_first _ _ hbc
      · -- (SPE2)
        intro b c hne
        by_cases hb : b.1 = a₀.1 <;> by_cases hc : c.1 = a₀.1
        · exact absurd (congrArg Prod.fst (hb.trans hc.symm)) hne
        · simp only [φ, hb, hc, ↓reduceDIte]; exact hdisj_a₀ _
        · simp only [φ, hb, hc, ↓reduceDIte]; exact (hdisj_a₀ _).symm
        · simp only [φ, hb, hc, ↓reduceDIte]; exact hφ'.arcDisjoint _ _ hne
      · -- (SPE3)
        intro b c h1 h2
        by_cases hb : b.1 = a₀.1 <;> by_cases hc : c.1 = a₀.1
        · exact absurd (congrArg Prod.snd (hb.trans hc.symm)) h2
        · simp only [φ, hb, hc, ↓reduceDIte]; exact hevd_of_disj (hdisj_a₀ _)
        · simp only [φ, hb, hc, ↓reduceDIte]; exact hevd_of_disj (hdisj_a₀ _).symm
        · simp only [φ, hb, hc, ↓reduceDIte]; exact hφ'.eventuallyArcDisjoint _ _ h1 h2
      · -- (SPE4)
        intro b hℓ
        by_cases hb : b.1 = a₀.1
        · exact absurd (hb ▸ hℓ) ha₀_nl
        · simp only [φ, hb, ↓reduceDIte]; exact hφ'.leaf_last _ hℓ
      · -- First arcs on `S`
        intro b hb
        by_cases hbe : b.1 = a₀.1
        · have : b = a₀ := Subtype.ext hbe
          subst this
          simp only [φ, ↓reduceDIte, DirPath.firstArc_single]
        · simp only [φ, hbe, ↓reduceDIte]
          have hbS' : b.1 ∈ S' := Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hbe, b.2⟩)
          exact (hfa' ⟨b.1, hbS'⟩ (hmem_F' ⟨b.1, hb⟩ hbe)).trans (hψ'_rest ⟨b.1, hbS'⟩ b.2 hbe)

end Lemma5


end Papers.arxiv_2511_20771
