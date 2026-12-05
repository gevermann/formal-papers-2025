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


public import Papers.arxiv_2511_20771.SignatureGW
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.Linarith

/-!
# Algorithm 1 and Proposition 1 (`alg:stc`, `prop:stc`)

Computable bottom-up dynamic programming algorithm (`populateGWS`, `combineHWS`, `computeGWS`,
`computeHWS`, `solveSTC`) for Soft Tree Containment on binary networks, together with
**Proposition 1 (`prop:stc`, `main.tex:938-959`)**: correctness (`solveSTC_eq_true_iff`) and
table-size bound (`card_dp_tables_le`).
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

/-! ### Algorithm 1 (`alg:stc`, `main.tex:817-880`) and Proposition 1 (`prop:stc`,
  `main.tex:938-959`) -/

section Algorithm1

variable {V : Type*} [DecidableEq V]

/-- Graph representation of a signature `(S, ψ)` as a finite set of `(T-arc, N-arc)` pairs. -/
abbrev SigGraph (V : Type*) := Finset ((V × V) × (V × V))

/-- A `SigGraph` represents a valid signature for arc bag `B ⊆ A(N)` if it is the graph of some
valid signature `[B, S, ψ]`. -/
@[expose] def IsValidSigGraph (N T : FinDigraph V) (B : Finset (V × V)) (σ : SigGraph V) : Prop :=
  ∃ (S : Finset (V × V)) (ψ : S → B),
    IsValidSignature N T B S ψ ∧
    σ = S.attach.image fun a => (a.1, (ψ a).1)

/-- Computable `PopulateGWS` step (Algorithm 1, `main.tex:854-878`): given a `HWS_v` table of
signature graphs, produces the corresponding `GWS_v` table. -/
@[expose] def populateGWS (N T : FinDigraph V) (v : V) (hws : Finset (SigGraph V)) :
    Finset (SigGraph V) :=
  hws.biUnion fun σ =>
    let X := σ.filter fun p => p.2 ∈ N.outArcs v
    let rest := σ.filter fun p => p.2 ∉ N.outArcs v
    let Xarcs := X.image Prod.fst
    if X = ∅ then {σ}
    else
      -- Elongation branch (`main.tex:859-866`)
      let elong :=
        (T.verts.filter fun x => Xarcs ⊆ T.outArcs x).biUnion fun _ =>
          (N.inArcs v).image fun e => rest ∪ Xarcs.image fun a => (a, e)
      -- Enlargement branch (`main.tex:867-875`)
      let enlarg :=
        (T.arcs.filter fun xy => Xarcs = T.outArcs xy.2).biUnion fun xy =>
          (N.inArcs v).image fun e => insert (xy, e) rest
      elong ∪ enlarg

/-- Computable `HWS_v` combination step (Algorithm 1, `main.tex:832-840`). -/
@[expose] def combineHWS (Γ : FinDigraph V) (v : V) (childGWS : V → Finset (SigGraph V)) :
    Finset (SigGraph V) :=
  let ch := Γ.outNeighbors v
  if ch.card = 1 then ch.biUnion childGWS
  else
    ((ch ×ˢ ch).filter fun p => p.1 ≠ p.2).biUnion fun p =>
      (childGWS p.1 ×ˢ childGWS p.2).image fun q => q.1 ∪ q.2

/-- Computable bottom-up DP computing `GWS_v` (with recursion depth `fuel`, instantiated at
`Γ.verts.card` in `solveSTC`). -/
@[expose] def computeGWS (N T Γ : FinDigraph V) : ℕ → V → Finset (SigGraph V)
  | 0, _ => ∅
  | fuel + 1, v =>
    if Γ.outNeighbors v = ∅ then
      {T.inArcs v ×ˢ N.inArcs v}
    else
      populateGWS N T v (combineHWS Γ v (computeGWS N T Γ fuel))

/-- Computable `HWS_v` table for a non-leaf vertex `v` at recursion depth `fuel`. -/
@[expose] def computeHWS (N T Γ : FinDigraph V) (fuel : ℕ) (v : V) : Finset (SigGraph V) :=
  combineHWS Γ v (computeGWS N T Γ fuel)

/-- **Algorithm 1 (`alg:stc`, `main.tex:823-852`)**: Decides whether `N*` softly displays `T*`
given `(N, T, Γ)` satisfying `BinNetSetup`. -/
@[expose] def solveSTC (N T Γ : FinDigraph V) : Bool :=
  let topVertsN := (N.arcs.filter fun e => N.inDeg e.1 = 0).image Prod.snd
  let topArcsT := T.arcs.filter fun a => T.inDeg a.1 = 0
  decide (∃ v ∈ topVertsN, ∃ σ ∈ computeGWS N T Γ Γ.verts.card v, σ.image Prod.fst = topArcsT)

/-- Expansion of `populateGWS` as a `Finset.biUnion` over `hws`. -/
theorem populateGWS_eq_biUnion (N T : FinDigraph V) (v : V) (hws : Finset (SigGraph V)) :
    populateGWS N T v hws =
      hws.biUnion fun σ =>
        let X := σ.filter fun p => p.2 ∈ N.outArcs v
        let rest := σ.filter fun p => p.2 ∉ N.outArcs v
        let Xarcs := X.image Prod.fst
        if X = ∅ then {σ}
        else
          let elong :=
            (T.verts.filter fun x => Xarcs ⊆ T.outArcs x).biUnion fun _ =>
              (N.inArcs v).image fun e => rest ∪ Xarcs.image fun a => (a, e)
          let enlarg :=
            (T.arcs.filter fun xy => Xarcs = T.outArcs xy.2).biUnion fun xy =>
              (N.inArcs v).image fun e => insert (xy, e) rest
          elong ∪ enlarg :=
  rfl

/-- Expansion of `combineHWS` by child-count case split. -/
theorem combineHWS_eq_ite (Γ : FinDigraph V) (v : V) (childGWS : V → Finset (SigGraph V)) :
    combineHWS Γ v childGWS =
      let ch := Γ.outNeighbors v
      if ch.card = 1 then ch.biUnion childGWS
      else
        ((ch ×ˢ ch).filter fun p => p.1 ≠ p.2).biUnion fun p =>
          (childGWS p.1 ×ˢ childGWS p.2).image fun q => q.1 ∪ q.2 :=
  rfl

/-- Step equation for `computeGWS` at positive fuel. -/
theorem computeGWS_succ (N T Γ : FinDigraph V) (fuel : ℕ) (v : V) :
    computeGWS N T Γ (fuel + 1) v =
      if Γ.outNeighbors v = ∅ then
        {T.inArcs v ×ˢ N.inArcs v}
      else
        populateGWS N T v (combineHWS Γ v (computeGWS N T Γ fuel)) :=
  rfl

/-- Characterization of `solveSTC` via `decide`. -/
theorem solveSTC_eq_decide (N T Γ : FinDigraph V) :
    solveSTC N T Γ =
      let topVertsN := (N.arcs.filter fun e => N.inDeg e.1 = 0).image Prod.snd
      let topArcsT := T.arcs.filter fun a => T.inDeg a.1 = 0
      decide (∃ v ∈ topVertsN, ∃ σ ∈ computeGWS N T Γ Γ.verts.card v,
        σ.image Prod.fst = topArcsT) :=
  rfl

/-- Helper: extracting domain and value from a `SigGraph` image. -/
private theorem sigGraph_fst_eq {S B : Finset (V × V)} (ψ : S → B) :
    (S.attach.image fun a => (a.1, (ψ a).1)).image Prod.fst = S := by
  ext a
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨_, ⟨x, hx, h⟩, h2⟩ => by rw [← h2, ← h]; exact hx,
    fun ha => ⟨(a, (ψ ⟨a, ha⟩).1), ⟨a, ha, rfl⟩, rfl⟩⟩

private theorem sigGraph_mem_iff {S B : Finset (V × V)} (ψ : S → B) {p : (V × V) × (V × V)} :
    p ∈ (S.attach.image fun a => (a.1, (ψ a).1)) ↔
      ∃ ha : p.1 ∈ S, p.2 = (ψ ⟨p.1, ha⟩).1 := by
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨a, ha, hEq⟩
    have h1 : a = p.1 := congrArg Prod.fst hEq
    subst h1
    exact ⟨ha, (congrArg Prod.snd hEq).symm⟩
  · rintro ⟨ha, h2⟩
    exact ⟨p.1, ha, Prod.ext rfl h2.symm⟩

private theorem setup_dp_props (setup : BinNetSetup V) :
    IsTreeExtension setup.N setup.Gamma ∧ setup.T.IsOutTree ∧ setup.N.IsDAG ∧ setup.N.IsRooted ∧
      setup.Gamma.leaves = setup.N.leaves :=
  ⟨setup.Gamma_canon.isTreeExtension,
    setup.TStar.addRoot_isOutTree setup.TStar_tree.isOutTree setup.rhoT setup.rhoT_notMem,
    setup.NStar.addRoot_isDAG setup.NStar_net.isDAG setup.rhoN setup.rhoN_notMem
      setup.NStar_net.isRooted,
    setup.NStar.addRoot_isRooted setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted,
    setup.Gamma_canon.leaves_eq⟩

/-- `populateGWS` produces precisely the valid `GW_v(Γ)` signature graphs from the valid
`HW_v(Γ)` signature graphs. -/
theorem mem_populateGWS_iff (setup : BinNetSetup V) {v : V}
    (hv : v ∈ setup.Gamma.verts)
    (hne : v ≠ setup.Gamma.root setup.Gamma_canon.isTreeExtension.isOutTree.isRooted)
    (hnl : v ∉ setup.Gamma.leaves)
    {hws : Finset (SigGraph V)}
    (hhws : ∀ σ, σ ∈ hws ↔ IsValidSigGraph setup.N setup.T (hwSet setup.N setup.Gamma v) σ)
    (τ : SigGraph V) :
    τ ∈ populateGWS setup.N setup.T v hws ↔
      IsValidSigGraph setup.N setup.T (gwSet setup.N setup.Gamma v) τ := by
  classical
  obtain ⟨hΓ, hT_ot, hN_dag, hN_root, hΓ_leaves⟩ := setup_dp_props setup
  have hL_eq : leavesReachableFrom setup.N (hwSet setup.N setup.Gamma v) =
      leavesReachableFrom setup.N (gwSet setup.N setup.Gamma v) :=
    (hΓ.leavesReachableFrom_hwSet hN_dag hN_root hΓ_leaves hv hne hnl).2
  have hgw_part := hΓ.gwSet_eq_inArcs_union_inter (v := v)
  have hhw_part := hΓ.hwSet_eq_outArcs_union_inter (v := v)
  have hhw_not_out : ∀ {e}, e ∈ hwSet setup.N setup.Gamma v → e ∉ setup.N.outArcs v →
      e ∈ gwSet setup.N setup.Gamma v := fun he hno =>
    (Finset.mem_inter.mp ((hhw_part ▸ he |> Finset.mem_union.mp).resolve_left hno)).1
  have hgw_not_in : ∀ {e}, e ∈ gwSet setup.N setup.Gamma v → e ∉ setup.N.inArcs v →
      e ∈ hwSet setup.N setup.Gamma v := fun he hni =>
    (Finset.mem_inter.mp ((hgw_part ▸ he |> Finset.mem_union.mp).resolve_left hni)).2
  have hin_gw : ∀ {e}, e ∈ setup.N.inArcs v → e ∈ gwSet setup.N setup.Gamma v := fun he =>
    hgw_part.symm ▸ Finset.mem_union_left _ he
  constructor
  · -- Soundness: every `τ ∈ populateGWS ...` is a valid `GW_v(Γ)` signature graph.
    intro hmem
    unfold populateGWS at hmem
    obtain ⟨σ, hσ_hws, hτ_mem⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨S, ψ', hval', rfl⟩ := (hhws σ).mp hσ_hws
    set σ₀ := S.attach.image fun a => (a.1, (ψ' a).1)
    set X := σ₀.filter fun p => p.2 ∈ setup.N.outArcs v
    set rest := σ₀.filter fun p => p.2 ∉ setup.N.outArcs v
    set Xarcs := X.image Prod.fst
    have hXarcs_iff : ∀ a, a ∈ Xarcs ↔ ∃ ha : a ∈ S, (ψ' ⟨a, ha⟩).1 ∈ setup.N.outArcs v := by
      intro a
      simp only [Xarcs, X, Finset.mem_image, Finset.mem_filter]
      simp only [σ₀, sigGraph_mem_iff]
      constructor
      · rintro ⟨⟨a', b'⟩, ⟨⟨ha, hEq⟩, hb⟩, rfl⟩; exact ⟨ha, hEq ▸ hb⟩
      · rintro ⟨ha, hb⟩; exact ⟨(a, (ψ' ⟨a, ha⟩).1), ⟨⟨ha, rfl⟩, hb⟩, rfl⟩
    by_cases hX0 : X = ∅
    · simp only [hX0, ↓reduceIte, Finset.mem_singleton] at hτ_mem
      subst hτ_mem
      have hno_out : ∀ a : S, (ψ' a).1 ∉ setup.N.outArcs v := fun a hout => by
        have : (a.1, (ψ' a).1) ∈ X := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩, hout⟩
        rw [hX0] at this; exact Finset.notMem_empty _ this
      have hgw_mem : ∀ a : S, (ψ' a).1 ∈ gwSet setup.N setup.Gamma v :=
        fun a => hhw_not_out (ψ' a).2 (hno_out a)
      let ψ : S → gwSet setup.N setup.Gamma v := fun a => ⟨(ψ' a).1, hgw_mem a⟩
      have hsig : IsSignature setup.N setup.T (gwSet setup.N setup.Gamma v) S ψ :=
        ⟨fun e he => (mem_gwSet.mp he).1, hL_eq ▸ hval'.isSignature.topArcSet⟩
      refine ⟨S, ψ, (isValidSignature_GW_iff setup hv hne hnl hsig).mpr (Or.inl ?_), rfl⟩
      refine ⟨fun a => (ψ' a).2, fun a hin =>
        Finset.disjoint_left.mp hΓ.disjoint_inArcs_hwSet hin (ψ' a).2, hval'⟩
    · simp only [hX0, ↓reduceIte, Finset.mem_union] at hτ_mem
      have hX_ne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX0
      obtain ⟨p₀, hp₀X⟩ := hX_ne
      obtain ⟨hp₀σ, hp₀_out⟩ := Finset.mem_filter.mp hp₀X
      obtain ⟨hp₀S, hp₀_eq⟩ := (sigGraph_mem_iff ψ').mp hp₀σ
      rcases hτ_mem with helong | henlarg
      · -- Elongation branch → Condition (2)
        obtain ⟨x, hx, hτ_in⟩ := Finset.mem_biUnion.mp helong
        obtain ⟨hxV, hXsub_x⟩ := Finset.mem_filter.mp hx
        obtain ⟨e, he_in, rfl⟩ := Finset.mem_image.mp hτ_in
        have he_gw : e ∈ gwSet setup.N setup.Gamma v := hin_gw he_in
        let ψ : S → gwSet setup.N setup.Gamma v := fun a =>
          if h : (ψ' a).1 ∈ setup.N.outArcs v then ⟨e, he_gw⟩
          else ⟨(ψ' a).1, hhw_not_out (ψ' a).2 h⟩
        have hsig : IsSignature setup.N setup.T (gwSet setup.N setup.Gamma v) S ψ :=
          ⟨fun b hb => (mem_gwSet.mp hb).1, hL_eq ▸ hval'.isSignature.topArcSet⟩
        have hτ_eq : rest ∪ Xarcs.image (fun a => (a, e)) =
            S.attach.image fun a => (a.1, (ψ a).1) := by
          ext ⟨a, b⟩
          rw [sigGraph_mem_iff ψ]
          simp only [Finset.mem_union, Finset.mem_image, rest, Finset.mem_filter,
            Prod.mk.injEq, hXarcs_iff]
          simp only [σ₀, sigGraph_mem_iff]
          constructor
          · rintro (⟨⟨ha, hEq⟩, hno⟩ | ⟨a', ⟨ha', hout⟩, rfl, rfl⟩)
            · have hno' : (ψ' ⟨a, ha⟩).1 ∉ setup.N.outArcs v := hEq ▸ hno
              exact ⟨ha, by simp only [ψ, hno', ↓reduceDIte]; exact hEq⟩
            · exact ⟨ha', by simp only [ψ, hout, ↓reduceDIte]⟩
          · rintro ⟨ha, hEq⟩
            by_cases hout : (ψ' ⟨a, ha⟩).1 ∈ setup.N.outArcs v
            · simp only [ψ, hout, ↓reduceDIte] at hEq
              exact Or.inr ⟨a, ⟨ha, hout⟩, rfl, hEq.symm⟩
            · simp only [ψ, hout, ↓reduceDIte] at hEq
              exact Or.inl ⟨⟨ha, hEq⟩, hEq.symm ▸ hout⟩
        have he_snd : e.2 = v := (mem_inArcs.mp he_in).2
        have he_eq_pair : e = (e.1, v) := Prod.ext rfl he_snd
        have hψ_eq_e : ∀ a : S, (ψ a).1 = (e.1, v) ↔ (ψ' a).1 ∈ setup.N.outArcs v := by
          intro a
          by_cases hout : (ψ' a).1 ∈ setup.N.outArcs v
          · simp only [ψ, hout, ↓reduceDIte, iff_true]; exact he_eq_pair
          · simp only [ψ, hout, ↓reduceDIte, iff_false]
            intro heq
            exact Finset.disjoint_left.mp hΓ.disjoint_inArcs_hwSet (heq.symm ▸ he_eq_pair ▸ he_in)
              (ψ' a).2
        refine ⟨S, ψ, (isValidSignature_GW_iff setup hv hne hnl hsig).mpr (Or.inr (Or.inl ?_)),
          hτ_eq⟩
        refine ⟨e.1, mem_inNeighbors.mpr (he_snd ▸ (mem_inArcs.mp he_in).1),
          ⟨⟨p₀.1, hp₀S⟩, (hψ_eq_e ⟨p₀.1, hp₀S⟩).mpr (hp₀_eq ▸ hp₀_out)⟩,
          fun u' hu' ⟨a, ha⟩ => ?_,
          ⟨x, hxV, fun a ha => hXsub_x ((hXarcs_iff a.1).mpr ⟨a.2, (hψ_eq_e a).mp ha⟩)⟩,
          ψ', fun a ha => (hψ_eq_e a).mp ha, fun a hne_e => ?_, hval'⟩
        · by_cases hout : (ψ' a).1 ∈ setup.N.outArcs v
          · simp only [ψ, hout, ↓reduceDIte] at ha
            exact (congrArg Prod.fst ha).symm
          · simp only [ψ, hout, ↓reduceDIte] at ha
            exact absurd (ha.symm ▸ mem_inArcs.mpr ⟨mem_inNeighbors.mp hu', rfl⟩)
              (fun hin => Finset.disjoint_left.mp hΓ.disjoint_inArcs_hwSet hin (ψ' a).2)
        · have hno : (ψ' a).1 ∉ setup.N.outArcs v := fun h => hne_e ((hψ_eq_e a).mpr h)
          simp only [ψ, hno, ↓reduceDIte]
      · -- Enlargement branch → Condition (3)
        obtain ⟨xy, hxy, hτ_in⟩ := Finset.mem_biUnion.mp henlarg
        obtain ⟨hxy_arc, hXeq_out⟩ := Finset.mem_filter.mp hxy
        obtain ⟨e, he_in, rfl⟩ := Finset.mem_image.mp hτ_in
        have he_gw : e ∈ gwSet setup.N setup.Gamma v := hin_gw he_in
        obtain ⟨hS_sub, hS_anti, hS_L⟩ := (isTopArcSetFor_iff hT_ot).mp hval'.isSignature.topArcSet
        have hxy2_nl : xy.2 ∉ setup.T.leaves := fun hℓ => by
          have hp₀_in : p₀.1 ∈ setup.T.outArcs xy.2 :=
            hXeq_out ▸ (hXarcs_iff p₀.1).mpr ⟨hp₀S, hp₀_eq ▸ hp₀_out⟩
          exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hℓ).2) p₀.1.2
            ((mem_outArcs.mp hp₀_in).2 ▸ (mem_outArcs.mp hp₀_in).1)
        set S' := insert xy (S \ Xarcs)
        have hxy_not_S : xy ∉ S := fun hxyS => by
          have hp₀_in : p₀.1 ∈ setup.T.outArcs xy.2 :=
            hXeq_out ▸ (hXarcs_iff p₀.1).mpr ⟨hp₀S, hp₀_eq ▸ hp₀_out⟩
          exact hS_anti xy hxyS p₀.1 hp₀S
            (by rw [(mem_outArcs.mp hp₀_in).2]; exact reaches_refl (setup.T.snd_mem_verts hxy_arc))
        have hS'_top : IsTopArcSetFor setup.T S' (leavesReachableFrom setup.N
            (gwSet setup.N setup.Gamma v)) := by
          refine (isTopArcSetFor_iff hT_ot).mpr ⟨?_, ?_, ?_⟩
          · intro b hb
            rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact hxy_arc
            · exact hS_sub (Finset.mem_sdiff.mp hb').1
          · intro b hb c hc hbc
            rcases Finset.mem_insert.mp hb with hbx | hb' <;>
              rcases Finset.mem_insert.mp hc with hcx | hc'
            · rw [hbx, hcx] at hbc
              have := hT_ot.isDAG.strictReaches_of_strict_reaches (strictReaches_of_arc hxy_arc) hbc
              exact this.ne rfl
            · rw [hbx] at hbc
              by_cases heq : xy.2 = c.1
              · have hcX : c ∈ Xarcs := by
                  change c ∈ X.image Prod.fst
                  rw [hXeq_out]
                  exact mem_outArcs.mpr ⟨hS_sub (Finset.mem_sdiff.mp hc').1, heq.symm⟩
                exact (Finset.mem_sdiff.mp hc').2 hcX
              · obtain ⟨z, hxz, hzc⟩ := (strictReaches_iff_exists_arc_reaches hT_ot.isDAG).mp
                  ⟨hbc, heq⟩
                have hzX : (xy.2, z) ∈ Xarcs := by
                  change (xy.2, z) ∈ X.image Prod.fst
                  rw [hXeq_out]
                  exact mem_outArcs.mpr ⟨hxz, rfl⟩
                have hzS := ((hXarcs_iff _).mp hzX).1
                exact hS_anti (xy.2, z) hzS c (Finset.mem_sdiff.mp hc').1 hzc
            · rw [hcx] at hbc
              have hp₀_in : p₀.1 ∈ setup.T.outArcs xy.2 :=
                hXeq_out ▸ (hXarcs_iff p₀.1).mpr ⟨hp₀S, hp₀_eq ▸ hp₀_out⟩
              exact hS_anti b (Finset.mem_sdiff.mp hb').1 p₀.1 hp₀S
                (reaches_trans hbc (by
                  rw [(mem_outArcs.mp hp₀_in).2]; exact reaches_of_arc hxy_arc))
            · exact hS_anti b (Finset.mem_sdiff.mp hb').1 c (Finset.mem_sdiff.mp hc').1 hbc
          · dsimp only [S']
            rw [← hL_eq, ← hS_L, Finset.biUnion_insert]
            have hX_sub_S : Xarcs ⊆ S := fun a ha => ((hXarcs_iff a).mp ha).1
            have hleaves_out : Xarcs.biUnion (fun a => (setup.T.subtree a.2).leaves) =
                (setup.T.subtree xy.2).leaves := by
              change (X.image Prod.fst).biUnion _ = _
              rw [hXeq_out]
              ext ℓ
              simp only [Finset.mem_biUnion, mem_outArcs, mem_subtree_leaves]
              constructor
              · rintro ⟨a, ⟨haT, ha1⟩, hℓT, haℓ⟩
                exact ⟨hℓT, reaches_trans (ha1 ▸ reaches_of_arc haT) haℓ⟩
              · rintro ⟨hℓT, hxyℓ⟩
                have hne_l : xy.2 ≠ ℓ := fun h => hxy2_nl (h ▸ hℓT)
                obtain ⟨z, hxz, hzℓ⟩ := (strictReaches_iff_exists_arc_reaches hT_ot.isDAG).mp
                  ⟨hxyℓ, hne_l⟩
                exact ⟨(xy.2, z), ⟨hxz, rfl⟩, hℓT, hzℓ⟩
            rw [← hleaves_out, ← Finset.union_biUnion, Finset.union_sdiff_of_subset hX_sub_S]
        have hS'_expand : S'.erase xy ∪ setup.T.outArcs xy.2 = S := by
          rw [Finset.erase_insert (fun h => hxy_not_S (Finset.mem_sdiff.mp h).1), ← hXeq_out,
            Finset.sdiff_union_of_subset (fun a ha => ((hXarcs_iff a).mp ha).1)]
        let ψ : S' → gwSet setup.N setup.Gamma v := fun a =>
          if h : a.1 = xy then ⟨e, he_gw⟩
          else
            have haS : a.1 ∈ S :=
              (Finset.mem_sdiff.mp ((Finset.mem_insert.mp a.2).resolve_left h)).1
            have hno : (ψ' ⟨a.1, haS⟩).1 ∉ setup.N.outArcs v := fun hout =>
              (Finset.mem_sdiff.mp ((Finset.mem_insert.mp a.2).resolve_left h)).2
                ((hXarcs_iff a.1).mpr ⟨haS, hout⟩)
            ⟨(ψ' ⟨a.1, haS⟩).1, hhw_not_out (ψ' ⟨a.1, haS⟩).2 hno⟩
        have hsig : IsSignature setup.N setup.T (gwSet setup.N setup.Gamma v) S' ψ :=
          ⟨fun b hb => (mem_gwSet.mp hb).1, hS'_top⟩
        have hτ_eq : insert (xy, e) rest = S'.attach.image fun a => (a.1, (ψ a).1) := by
          ext ⟨a, b⟩
          rw [sigGraph_mem_iff ψ]
          simp only [Finset.mem_insert, rest, Finset.mem_filter, Prod.mk.injEq]
          simp only [σ₀, sigGraph_mem_iff]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨⟨haS, hEq⟩, hno⟩)
            · exact ⟨Finset.mem_insert_self _ _, by simp [ψ]⟩
            · have ha_ne : a ≠ xy := fun h => hxy_not_S (h ▸ haS)
              have hno' : (ψ' ⟨a, haS⟩).1 ∉ setup.N.outArcs v := hEq ▸ hno
              have ha_notX : a ∉ Xarcs := fun hx => hno' ((hXarcs_iff a).mp hx).2
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨haS, ha_notX⟩),
                by simp only [ψ, ha_ne, ↓reduceDIte]; exact hEq⟩
          · rintro ⟨haS', hEq⟩
            by_cases hax : a = xy
            · subst hax; simp only [ψ, ↓reduceDIte] at hEq; exact Or.inl ⟨rfl, hEq⟩
            · simp only [ψ, hax, ↓reduceDIte] at hEq
              have ha_sd := Finset.mem_sdiff.mp ((Finset.mem_insert.mp haS').resolve_left hax)
              have hno : (ψ' ⟨a, ha_sd.1⟩).1 ∉ setup.N.outArcs v :=
                fun hout => ha_sd.2 ((hXarcs_iff a).mpr ⟨ha_sd.1, hout⟩)
              exact Or.inr ⟨⟨ha_sd.1, hEq⟩, hEq.symm ▸ hno⟩
        refine ⟨S', ψ, (isValidSignature_GW_iff setup hv hne hnl hsig).mpr (Or.inr (Or.inr ?_)),
          hτ_eq⟩
        refine ⟨⟨xy, Finset.mem_insert_self _ _⟩, by simpa [ψ] using he_in,
          fun a' ha'_in => Subtype.ext ?_, hxy2_nl,
          fun b => ψ' ⟨b.1, (Finset.ext_iff.mp hS'_expand b.1).mp b.2⟩,
          fun b hb_out => ((hXarcs_iff b.1).mp ((Finset.ext_iff.mp hXeq_out b.1).mpr hb_out)).2,
          fun b hbS' hne_xy => by simp only [ψ, hne_xy, ↓reduceDIte], ?_⟩
        · by_contra hne_xy
          simp only [ψ, hne_xy, ↓reduceDIte] at ha'_in
          exact Finset.disjoint_left.mp hΓ.disjoint_inArcs_hwSet ha'_in (ψ' _).2
        · -- Transport `hval'` along `hS'_expand : S'.erase xy ∪ T.outArcs xy.2 = S`.
          have hval_tr : ∀ (Tset : Finset (V × V)) (heq : Tset = S),
              IsValidSignature setup.N setup.T (hwSet setup.N setup.Gamma v) Tset
                (fun b => ψ' ⟨b.1, (Finset.ext_iff.mp heq b.1).mp b.2⟩) := by
            rintro Tset rfl; exact hval'
          exact hval_tr _ hS'_expand
  · -- Completeness: every valid `GW_v(Γ)` signature graph `τ` belongs to `populateGWS ...`.
    rintro ⟨S, ψ, hval, rfl⟩
    have hcond := (isValidSignature_GW_iff setup hv hne hnl hval.isSignature).mp hval
    unfold populateGWS
    rw [Finset.mem_biUnion]
    rcases hcond with ⟨h1, hno_in, hval1⟩ |
      ⟨u, hu_in, ⟨a₀, ha₀_eq⟩, huniq_u, ⟨x, hxV, hx_sub⟩, ψ', hψ'_X, hψ'_rest, hval2⟩ |
      ⟨a₀, ha₀_in, huniq_a, ha₀_nl, ψ', hψ'_out, hψ'_rest, hval3⟩
    · -- Branch 1
      let σ := S.attach.image fun a => (a.1, (ψ a).1)
      refine ⟨σ, (hhws σ).mpr ⟨S, fun a => ⟨(ψ a).1, h1 a⟩, hval1, rfl⟩, ?_⟩
      have hX0 : σ.filter (fun p => p.2 ∈ setup.N.outArcs v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hout
        obtain ⟨haS, hEq⟩ := (sigGraph_mem_iff ψ).mp hp
        rw [hEq] at hout
        exact Finset.disjoint_left.mp hΓ.disjoint_outArcs_gwSet hout (ψ ⟨p.1, haS⟩).2
      simp only [hX0, ↓reduceIte, Finset.mem_singleton]
      rfl
    · -- Branch 2
      let σ := S.attach.image fun a => (a.1, (ψ' a).1)
      refine ⟨σ, (hhws σ).mpr ⟨S, ψ', hval2, rfl⟩, ?_⟩
      have hX_iff : ∀ a : S, (ψ' a).1 ∈ setup.N.outArcs v ↔ (ψ a).1 = (u, v) := by
        intro a
        refine ⟨fun hout => ?_, hψ'_X a⟩
        by_contra hne_uv
        rw [hψ'_rest a hne_uv] at hout
        exact Finset.disjoint_left.mp hΓ.disjoint_outArcs_gwSet hout (ψ a).2
      have hX_ne : σ.filter (fun p => p.2 ∈ setup.N.outArcs v) ≠ ∅ := by
        intro h0
        have hm : (a₀.1, (ψ' a₀).1) ∈ σ.filter (fun p => p.2 ∈ setup.N.outArcs v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a₀, Finset.mem_attach _ _, rfl⟩,
            hψ'_X a₀ ha₀_eq⟩
        rw [h0] at hm; exact Finset.notMem_empty _ hm
      simp only [hX_ne, ↓reduceIte, Finset.mem_union]
      left
      rw [Finset.mem_biUnion]
      refine ⟨x, Finset.mem_filter.mpr ⟨hxV, ?_⟩, ?_⟩
      · intro a ha
        obtain ⟨⟨a', b'⟩, hp, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hpσ, hout⟩ := Finset.mem_filter.mp hp
        obtain ⟨haS, hEq⟩ := (sigGraph_mem_iff ψ').mp hpσ
        exact hx_sub ⟨a', haS⟩ ((hX_iff ⟨a', haS⟩).mp (hEq ▸ hout))
      · rw [Finset.mem_image]
        refine ⟨(u, v), mem_inArcs.mpr ⟨mem_inNeighbors.mp hu_in, rfl⟩, ?_⟩
        ext ⟨a, b⟩
        rw [sigGraph_mem_iff ψ]
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
        simp only [σ, sigGraph_mem_iff]
        constructor
        · rintro (⟨⟨haS, hEq⟩, hno⟩ | ⟨a', ⟨⟨a'', b''⟩, ⟨⟨haS, hEq⟩, hout⟩, rfl⟩, rfl, rfl⟩)
          · have hne_uv : (ψ ⟨a, haS⟩).1 ≠ (u, v) := fun h => hno (hEq ▸ (hX_iff ⟨a, haS⟩).mpr h)
            exact ⟨haS, hEq.trans (hψ'_rest ⟨a, haS⟩ hne_uv)⟩
          · exact ⟨haS, ((hX_iff ⟨a'', haS⟩).mp (hEq ▸ hout)).symm⟩
        · rintro ⟨haS, hEq⟩
          by_cases huv : (ψ ⟨a, haS⟩).1 = (u, v)
          · exact Or.inr ⟨a, ⟨(a, (ψ' ⟨a, haS⟩).1), ⟨⟨haS, rfl⟩, (hX_iff ⟨a, haS⟩).mpr huv⟩, rfl⟩,
              rfl, (hEq.trans huv).symm⟩
          · have hno : (ψ' ⟨a, haS⟩).1 ∉ setup.N.outArcs v :=
              fun h => huv ((hX_iff ⟨a, haS⟩).mp h)
            have hEq' : b = (ψ' ⟨a, haS⟩).1 := hEq.trans (hψ'_rest ⟨a, haS⟩ huv).symm
            exact Or.inl ⟨⟨haS, hEq'⟩, hEq'.symm ▸ hno⟩
    · -- Branch 3
      let S' := S.erase a₀.1 ∪ setup.T.outArcs a₀.1.2
      obtain ⟨hS'_top, hS'_disj, _, _⟩ :=
        expand_topArcSet (S₀ := S) (L := leavesReachableFrom setup.N (gwSet setup.N setup.Gamma v))
          hT_ot hval.isSignature.topArcSet a₀.2 ha₀_nl
      obtain ⟨hS_sub, _, _⟩ := (isTopArcSetFor_iff hT_ot).mp hval.isSignature.topArcSet
      let σ := S'.attach.image fun b => (b.1, (ψ' b).1)
      refine ⟨σ, (hhws σ).mpr ⟨S', ψ', hval3, rfl⟩, ?_⟩
      have hX_iff : ∀ b : S', (ψ' b).1 ∈ setup.N.outArcs v ↔ b.1 ∈ setup.T.outArcs a₀.1.2 := by
        intro b
        refine ⟨fun hout => ?_, hψ'_out b⟩
        rcases Finset.mem_union.mp b.2 with h1 | h2
        · exfalso
          obtain ⟨hne_a, hbS⟩ := Finset.mem_erase.mp h1
          have hEq := hψ'_rest b hbS hne_a
          exact Finset.disjoint_left.mp hΓ.disjoint_outArcs_gwSet (hEq ▸ hout) (ψ ⟨b.1, hbS⟩).2
        · exact h2
      have hX_ne : σ.filter (fun p => p.2 ∈ setup.N.outArcs v) ≠ ∅ := by
        intro h0
        have hout_ne : (setup.T.outArcs a₀.1.2).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro he
          exact ha₀_nl (mem_leaves.mpr ⟨setup.T.snd_mem_verts (hS_sub a₀.2), by
            rw [← card_outArcs_eq_outDeg, he]; rfl⟩)
        obtain ⟨b, hb⟩ := hout_ne
        have hbS' : b ∈ S' := Finset.mem_union_right _ hb
        have hm : (b, (ψ' ⟨b, hbS'⟩).1) ∈ σ.filter (fun p => p.2 ∈ setup.N.outArcs v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨b, hbS'⟩, Finset.mem_attach _ _, rfl⟩,
            hψ'_out ⟨b, hbS'⟩ hb⟩
        rw [h0] at hm; exact Finset.notMem_empty _ hm
      simp only [hX_ne, ↓reduceIte, Finset.mem_union]
      right
      rw [Finset.mem_biUnion]
      refine ⟨a₀.1, Finset.mem_filter.mpr ⟨hS_sub a₀.2, ?_⟩, ?_⟩
      · ext b
        simp only [Finset.mem_image, Finset.mem_filter]
        simp only [σ, S', sigGraph_mem_iff ψ']
        constructor
        · rintro ⟨⟨b', c'⟩, ⟨⟨hbS', hEq⟩, hout⟩, rfl⟩
          exact (hX_iff ⟨b', hbS'⟩).mp (hEq ▸ hout)
        · intro hb_out
          have hbS' : b ∈ S' := Finset.mem_union_right _ hb_out
          exact ⟨(b, (ψ' ⟨b, hbS'⟩).1), ⟨⟨hbS', rfl⟩, hψ'_out ⟨b, hbS'⟩ hb_out⟩, rfl⟩
      · rw [Finset.mem_image]
        refine ⟨(ψ a₀).1, ha₀_in, ?_⟩
        ext ⟨a, b⟩
        rw [sigGraph_mem_iff ψ]
        simp only [Finset.mem_insert, Finset.mem_filter, Prod.mk.injEq]
        simp only [σ, S', sigGraph_mem_iff ψ']
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨⟨haS', hEq⟩, hno⟩)
          · exact ⟨a₀.2, rfl⟩
          · have ha_not_out : a ∉ setup.T.outArcs a₀.1.2 :=
              fun h => hno (hEq ▸ hψ'_out ⟨a, haS'⟩ h)
            have ha_er := (Finset.mem_union.mp haS').resolve_right ha_not_out
            obtain ⟨hne_a, haS⟩ := Finset.mem_erase.mp ha_er
            exact ⟨haS, hEq.trans (hψ'_rest ⟨a, haS'⟩ haS hne_a)⟩
        · rintro ⟨haS, hEq⟩
          by_cases hax : a = a₀.1
          · subst hax; exact Or.inl ⟨rfl, hEq⟩
          · have haS' : a ∈ S' := Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hax, haS⟩)
            have hno : (ψ' ⟨a, haS'⟩).1 ∉ setup.N.outArcs v := fun hout =>
              Finset.disjoint_left.mp hS'_disj (Finset.mem_erase.mpr ⟨hax, haS⟩)
                ((hX_iff ⟨a, haS'⟩).mp hout)
            have hEq' : b = (ψ' ⟨a, haS'⟩).1 := hEq.trans (hψ'_rest ⟨a, haS'⟩ haS hax).symm
            exact Or.inr ⟨⟨haS', hEq'⟩, hEq'.symm ▸ hno⟩

/-- `combineHWS` produces precisely the valid `HW_v(Γ)` signature graphs from the valid
`GW_{qᵢ}(Γ)` signature graphs of `v`'s children in `Γ`. -/
theorem mem_combineHWS_iff (setup : BinNetSetup V) {v : V}
    (hv : v ∈ setup.Gamma.verts)
    (hne : v ≠ setup.Gamma.root setup.Gamma_canon.isTreeExtension.isOutTree.isRooted)
    (hnl : v ∉ setup.Gamma.leaves)
    {childGWS : V → Finset (SigGraph V)}
    (hchild : ∀ q ∈ setup.Gamma.outNeighbors v, ∀ σ,
      σ ∈ childGWS q ↔ IsValidSigGraph setup.N setup.T (gwSet setup.N setup.Gamma q) σ)
    (σ : SigGraph V) :
    σ ∈ combineHWS setup.Gamma v childGWS ↔
      IsValidSigGraph setup.N setup.T (hwSet setup.N setup.Gamma v) σ := by
  classical
  obtain ⟨hΓ, hT_ot, hN_dag, hN_root, hΓ_leaves⟩ := setup_dp_props setup
  obtain ⟨q₁, q₂, hch⟩ := setup.exists_children_pair hv hne hnl
  have hvq₁ : (v, q₁) ∈ setup.Gamma.arcs := mem_outNeighbors.mp (by rw [hch]; simp)
  have hvq₂ : (v, q₂) ∈ setup.Gamma.arcs := mem_outNeighbors.mp (by rw [hch]; simp)
  have hq₁_ne : q₁ ≠ setup.Gamma.root hΓ.isOutTree.isRooted := fun hr =>
    (inDeg_eq_zero_iff.mp (setup.Gamma.inDeg_root hΓ.isOutTree.isRooted)) v (hr ▸ hvq₁)
  have hq₂_ne : q₂ ≠ setup.Gamma.root hΓ.isOutTree.isRooted := fun hr =>
    (inDeg_eq_zero_iff.mp (setup.Gamma.inDeg_root hΓ.isOutTree.isRooted)) v (hr ▸ hvq₂)
  have hL_q₁ := hΓ.leavesReachableFrom_gwSet hN_dag hN_root hΓ_leaves
    (setup.Gamma.snd_mem_verts hvq₁) hq₁_ne
  have hL_q₂ := hΓ.leavesReachableFrom_gwSet hN_dag hN_root hΓ_leaves
    (setup.Gamma.snd_mem_verts hvq₂) hq₂_ne
  have hL_hw := (hΓ.leavesReachableFrom_hwSet hN_dag hN_root hΓ_leaves hv hne hnl).1
  have hhw_union : hwSet setup.N setup.Gamma v =
      gwSet setup.N setup.Gamma q₁ ∪ gwSet setup.N setup.Gamma q₂ := by
    rw [hΓ.hwSet_eq_biUnion_gwSet, hch]; simp
  by_cases hqeq : q₁ = q₂
  · subst hqeq
    have hch1 : setup.Gamma.outNeighbors v = {q₁} := by simpa using hch
    have hhw1 : hwSet setup.N setup.Gamma v = gwSet setup.N setup.Gamma q₁ := by
      simpa using hhw_union
    unfold combineHWS
    simp only [hch1, Finset.card_singleton, ↓reduceIte, Finset.singleton_biUnion, hhw1]
    exact hchild q₁ (by rw [hch1]; simp) σ
  · have hcard2 : (setup.Gamma.outNeighbors v).card = 2 := by rw [hch, Finset.card_pair hqeq]
    have hne1 : (setup.Gamma.outNeighbors v).card ≠ 1 := by omega
    unfold combineHWS
    simp only [hne1, ↓reduceIte]
    -- Helper: combining valid `(S₁, ψ₁)` at `q₁` and `(S₂, ψ₂)` at `q₂` gives valid `HW_v(Γ)`.
    have hcomb : ∀ σ₁ σ₂,
        IsValidSigGraph setup.N setup.T (gwSet setup.N setup.Gamma q₁) σ₁ →
        IsValidSigGraph setup.N setup.T (gwSet setup.N setup.Gamma q₂) σ₂ →
        IsValidSigGraph setup.N setup.T (hwSet setup.N setup.Gamma v) (σ₁ ∪ σ₂) := by
      rintro σ₁ σ₂ ⟨S₁, ψ₁, hval₁, rfl⟩ ⟨S₂, ψ₂, hval₂, rfl⟩
      obtain ⟨hsub₁, hanti₁, hL₁⟩ := (isTopArcSetFor_iff hT_ot).mp hval₁.isSignature.topArcSet
      obtain ⟨hsub₂, hanti₂, hL₂⟩ := (isTopArcSetFor_iff hT_ot).mp hval₂.isSignature.topArcSet
      rw [hL_q₁] at hL₁; rw [hL_q₂] at hL₂
      have hdisj_L : Disjoint (setup.Gamma.subtree q₁).leaves (setup.Gamma.subtree q₂).leaves :=
        Finset.disjoint_left.mpr fun ℓ h1 h2 =>
          hΓ.isOutTree.disjoint_reaches_of_ne_children hvq₁ hvq₂ hqeq
            (mem_subtree_leaves.mp h1).2 (mem_subtree_leaves.mp h2).2
      have hdisj_S : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun a h1 h2 => by
        obtain ⟨ℓ, hℓ⟩ := hT_ot.isDAG.subtree_leaves_nonempty (setup.T.snd_mem_verts (hsub₁ h1))
        exact Finset.disjoint_left.mp hdisj_L
          (hL₁ ▸ Finset.mem_biUnion.mpr ⟨a, h1, hℓ⟩) (hL₂ ▸ Finset.mem_biUnion.mpr ⟨a, h2, hℓ⟩)
      have hsub_L₁ : ∀ a ∈ S₁, (setup.T.subtree a.2).leaves ⊆ (setup.Gamma.subtree q₁).leaves :=
        fun a ha ℓ hℓ => hL₁ ▸ Finset.mem_biUnion.mpr ⟨a, ha, hℓ⟩
      have hsub_L₂ : ∀ a ∈ S₂, (setup.T.subtree a.2).leaves ⊆ (setup.Gamma.subtree q₂).leaves :=
        fun a ha ℓ hℓ => hL₂ ▸ Finset.mem_biUnion.mpr ⟨a, ha, hℓ⟩
      have hL_v : (setup.Gamma.subtree q₁).leaves ∪ (setup.Gamma.subtree q₂).leaves =
          (setup.Gamma.subtree v).leaves := by
        ext ℓ
        simp only [Finset.mem_union, mem_subtree_leaves]
        constructor
        · rintro (⟨h, hr⟩ | ⟨h, hr⟩)
          · exact ⟨h, reaches_trans (reaches_of_arc hvq₁) hr⟩
          · exact ⟨h, reaches_trans (reaches_of_arc hvq₂) hr⟩
        · rintro ⟨h, hr⟩
          have hne_l : v ≠ ℓ := fun heq => hnl (heq ▸ h)
          obtain ⟨q, hvq, hqℓ⟩ := (strictReaches_iff_exists_arc_reaches hΓ.isOutTree.isDAG).mp
            ⟨hr, hne_l⟩
          have hqm : q ∈ setup.Gamma.outNeighbors v := mem_outNeighbors.mpr hvq
          rw [hch, Finset.mem_insert, Finset.mem_singleton] at hqm
          rcases hqm with rfl | rfl
          · exact Or.inl ⟨h, hqℓ⟩
          · exact Or.inr ⟨h, hqℓ⟩
      have htop : IsTopArcSetFor setup.T (S₁ ∪ S₂)
          (leavesReachableFrom setup.N (hwSet setup.N setup.Gamma v)) := by
        refine (isTopArcSetFor_iff hT_ot).mpr ⟨Finset.union_subset hsub₁ hsub₂, ?_, ?_⟩
        · intro a ha b hb hr
          rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
            rcases Finset.mem_union.mp hb with hb1 | hb2
          · exact hanti₁ a ha1 b hb1 hr
          · obtain ⟨ℓ, hℓ⟩ :=
            hT_ot.isDAG.subtree_leaves_nonempty (setup.T.snd_mem_verts (hsub₂ hb2))
            have hℓ1 : ℓ ∈ (setup.T.subtree a.2).leaves := mem_subtree_leaves.mpr
              ⟨(mem_subtree_leaves.mp hℓ).1,
                reaches_trans hr (reaches_trans (reaches_of_arc (hsub₂ hb2))
                  (mem_subtree_leaves.mp hℓ).2)⟩
            exact Finset.disjoint_left.mp hdisj_L (hsub_L₁ a ha1 hℓ1) (hsub_L₂ b hb2 hℓ)
          · obtain ⟨ℓ, hℓ⟩ :=
            hT_ot.isDAG.subtree_leaves_nonempty (setup.T.snd_mem_verts (hsub₁ hb1))
            have hℓ2 : ℓ ∈ (setup.T.subtree a.2).leaves := mem_subtree_leaves.mpr
              ⟨(mem_subtree_leaves.mp hℓ).1,
                reaches_trans hr (reaches_trans (reaches_of_arc (hsub₁ hb1))
                  (mem_subtree_leaves.mp hℓ).2)⟩
            exact Finset.disjoint_left.mp hdisj_L (hsub_L₁ b hb1 hℓ) (hsub_L₂ a ha2 hℓ2)
          · exact hanti₂ a ha2 b hb2 hr
        · rw [Finset.union_biUnion, hL₁, hL₂, hL_v, hL_hw]
      let ψ : (S₁ ∪ S₂ : Finset (V × V)) → hwSet setup.N setup.Gamma v := fun a =>
        if h1 : a.1 ∈ S₁ then ⟨(ψ₁ ⟨a.1, h1⟩).1, hhw_union.symm ▸ Finset.mem_union_left _ (ψ₁ _).2⟩
        else ⟨(ψ₂ ⟨a.1, (Finset.mem_union.mp a.2).resolve_left h1⟩).1,
          hhw_union.symm ▸ Finset.mem_union_right _ (ψ₂ _).2⟩
      have hsig : IsSignature setup.N setup.T (hwSet setup.N setup.Gamma v) (S₁ ∪ S₂) ψ :=
        ⟨fun e he => (mem_hwSet.mp he).1, htop⟩
      have hf1 : (S₁ ∪ S₂).filter (fun a => (setup.T.subtree a.2).leaves ⊆
          (setup.Gamma.subtree q₁).leaves) = S₁ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_union]
        refine ⟨fun ⟨h, hsub⟩ => h.resolve_right fun h2 => ?_,
          fun h1 => ⟨Or.inl h1, hsub_L₁ a h1⟩⟩
        obtain ⟨ℓ, hℓ⟩ := hT_ot.isDAG.subtree_leaves_nonempty (setup.T.snd_mem_verts (hsub₂ h2))
        exact Finset.disjoint_left.mp hdisj_L (hsub hℓ) (hsub_L₂ a h2 hℓ)
      have hf2 : (S₁ ∪ S₂).filter (fun a => (setup.T.subtree a.2).leaves ⊆
          (setup.Gamma.subtree q₂).leaves) = S₂ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_union]
        refine ⟨fun ⟨h, hsub⟩ => h.resolve_left fun h1 => ?_,
          fun h2 => ⟨Or.inr h2, hsub_L₂ a h2⟩⟩
        obtain ⟨ℓ, hℓ⟩ := hT_ot.isDAG.subtree_leaves_nonempty (setup.T.snd_mem_verts (hsub₁ h1))
        exact Finset.disjoint_left.mp hdisj_L (hsub_L₁ a h1 hℓ) (hsub hℓ)
      have hval : IsValidSignature setup.N setup.T (hwSet setup.N setup.Gamma v) (S₁ ∪ S₂) ψ := by
        refine (isValidSignature_HW_iff setup hv hne hnl hch hsig).mpr ⟨by rw [hf1, hf2], ?_, ?_⟩
        · have htr : ∀ (Tset : Finset (V × V)) (heq : Tset = S₁) (hsub : Tset ⊆ S₁ ∪ S₂),
              ∃ h₁ : ∀ a : Tset, (ψ ⟨a.1, hsub a.2⟩).1 ∈ gwSet setup.N setup.Gamma q₁,
                IsValidSignature setup.N setup.T (gwSet setup.N setup.Gamma q₁) Tset
                  (fun a => ⟨(ψ ⟨a.1, hsub a.2⟩).1, h₁ a⟩) := by
            rintro Tset rfl hsub
            refine ⟨fun a => by simp only [ψ, a.2, ↓reduceDIte]; exact (ψ₁ a).2, ?_⟩
            have hfun : (fun a : Tset => (⟨(ψ ⟨a.1, hsub a.2⟩).1,
                by simp only [ψ, a.2, ↓reduceDIte]; exact (ψ₁ a).2⟩ :
                  gwSet setup.N setup.Gamma q₁)) = ψ₁ := by
              funext a; apply Subtype.ext; simp only [ψ, a.2, ↓reduceDIte]
            rw [hfun]; exact hval₁
          exact htr _ hf1 (Finset.filter_subset _ _)
        · have htr : ∀ (Tset : Finset (V × V)) (heq : Tset = S₂) (hsub : Tset ⊆ S₁ ∪ S₂),
              ∃ h₂ : ∀ a : Tset, (ψ ⟨a.1, hsub a.2⟩).1 ∈ gwSet setup.N setup.Gamma q₂,
                IsValidSignature setup.N setup.T (gwSet setup.N setup.Gamma q₂) Tset
                  (fun a => ⟨(ψ ⟨a.1, hsub a.2⟩).1, h₂ a⟩) := by
            rintro Tset rfl hsub
            refine ⟨fun a => by
              have hna : a.1 ∉ S₁ := fun h => Finset.disjoint_left.mp hdisj_S h a.2
              simp only [ψ, hna, ↓reduceDIte]; exact (ψ₂ a).2, ?_⟩
            have hfun : (fun a : Tset => (⟨(ψ ⟨a.1, hsub a.2⟩).1, by
                have hna : a.1 ∉ S₁ := fun h => Finset.disjoint_left.mp hdisj_S h a.2
                simp only [ψ, hna, ↓reduceDIte]; exact (ψ₂ a).2⟩ :
                  gwSet setup.N setup.Gamma q₂)) = ψ₂ := by
              funext a; apply Subtype.ext
              have hna : a.1 ∉ S₁ := fun h => Finset.disjoint_left.mp hdisj_S h a.2
              simp only [ψ, hna, ↓reduceDIte]
            rw [hfun]; exact hval₂
          exact htr _ hf2 (Finset.filter_subset _ _)
      refine ⟨S₁ ∪ S₂, ψ, hval, ?_⟩
      ext ⟨a, b⟩
      simp only [Finset.mem_union, sigGraph_mem_iff]
      constructor
      · rintro (⟨h1, hEq⟩ | ⟨h2, hEq⟩)
        · exact ⟨Or.inl h1, by simp only [ψ, h1, ↓reduceDIte]; exact hEq⟩
        · have hna : a ∉ S₁ := fun h => Finset.disjoint_left.mp hdisj_S h h2
          exact ⟨Or.inr h2, by simp only [ψ, hna, ↓reduceDIte]; exact hEq⟩
      · rintro ⟨ha, hEq⟩
        by_cases h1 : a ∈ S₁
        · simp only [ψ, h1, ↓reduceDIte] at hEq; exact Or.inl ⟨h1, hEq⟩
        · simp only [ψ, h1, ↓reduceDIte] at hEq
          have h2 : a ∈ S₂ := ha.resolve_left h1
          exact Or.inr ⟨h2, hEq⟩
    constructor
    · intro hmem
      obtain ⟨⟨p1, p2⟩, hp, hqmem⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨hp_prod, hp_ne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
      obtain ⟨⟨σ1, σ2⟩, hσ_prod, rfl⟩ := Finset.mem_image.mp hqmem
      obtain ⟨hσ1, hσ2⟩ := Finset.mem_product.mp hσ_prod
      have hv1 := (hchild p1 hp1 σ1).mp hσ1
      have hv2 := (hchild p2 hp2 σ2).mp hσ2
      rw [hch, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hp_ne
      · exact hcomb σ1 σ2 (h1 ▸ hv1) (h2 ▸ hv2)
      · rw [Finset.union_comm]; exact hcomb σ2 σ1 (h2 ▸ hv2) (h1 ▸ hv1)
      · exact absurd (h1.trans h2.symm) hp_ne
    · rintro ⟨S, ψ, hval, rfl⟩
      obtain ⟨hS_eq, ⟨h₁, hval₁⟩, ⟨h₂, hval₂⟩⟩ :=
        (isValidSignature_HW_iff setup hv hne hnl hch hval.isSignature).mp hval
      set S₁ := S.filter fun a => (setup.T.subtree a.2).leaves ⊆ (setup.Gamma.subtree q₁).leaves
      set S₂ := S.filter fun a => (setup.T.subtree a.2).leaves ⊆ (setup.Gamma.subtree q₂).leaves
      let σ₁ := S₁.attach.image fun a => (a.1, (ψ ⟨a.1, (Finset.mem_filter.mp a.2).1⟩).1)
      let σ₂ := S₂.attach.image fun a => (a.1, (ψ ⟨a.1, (Finset.mem_filter.mp a.2).1⟩).1)
      rw [Finset.mem_biUnion]
      refine ⟨(q₁, q₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨by rw [hch]; simp, by rw [hch]; simp⟩, hqeq⟩, Finset.mem_image.mpr
        ⟨(σ₁, σ₂), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩⟩
      · exact (hchild q₁ (by rw [hch]; simp) σ₁).mpr ⟨S₁, _, hval₁, rfl⟩
      · exact (hchild q₂ (by rw [hch]; simp) σ₂).mpr ⟨S₂, _, hval₂, rfl⟩
      · ext ⟨a, b⟩
        simp only [Finset.mem_union, σ₁, σ₂, sigGraph_mem_iff]
        constructor
        · rintro (⟨h1, hEq⟩ | ⟨h2, hEq⟩)
          · exact ⟨(Finset.mem_filter.mp h1).1, hEq⟩
          · exact ⟨(Finset.mem_filter.mp h2).1, hEq⟩
        · rintro ⟨haS, hEq⟩
          rcases Finset.mem_union.mp (hS_eq ▸ haS) with h1 | h2
          · exact Or.inl ⟨h1, hEq⟩
          · exact Or.inr ⟨h2, hEq⟩

/-- **DP Invariant for `computeGWS`**: For every non-root `v ∈ V(Γ)` with
`|(Γ.subtree v).verts| ≤ fuel`, `computeGWS N T Γ fuel v` equals the exact set of valid
`GW_v(Γ)` signature graphs. -/
theorem mem_computeGWS_iff (setup : BinNetSetup V) :
    ∀ (fuel : ℕ) (v : V), v ∈ setup.Gamma.verts →
      v ≠ setup.Gamma.root setup.Gamma_canon.isTreeExtension.isOutTree.isRooted →
      (setup.Gamma.subtree v).verts.card ≤ fuel →
      ∀ σ, σ ∈ computeGWS setup.N setup.T setup.Gamma fuel v ↔
        IsValidSigGraph setup.N setup.T (gwSet setup.N setup.Gamma v) σ := by
  intro fuel
  induction fuel with
  | zero =>
    intro v hv _ hle
    have hpos : 0 < (setup.Gamma.subtree v).verts.card :=
      Finset.card_pos.mpr ⟨v, mem_subtree_verts.mpr (reaches_refl hv)⟩
    omega
  | succ fuel ih =>
    intro v hv hne hle σ
    unfold computeGWS
    by_cases hleaf : setup.Gamma.outNeighbors v = ∅
    · simp only [hleaf, ↓reduceIte, Finset.mem_singleton]
      have hv_leaf : v ∈ setup.Gamma.leaves := mem_leaves.mpr ⟨hv, by simp [outDeg, hleaf]⟩
      have hΓ : IsTreeExtension setup.N setup.Gamma := setup.Gamma_canon.isTreeExtension
      have hgw_eq : gwSet setup.N setup.Gamma v = setup.N.inArcs v := by
        ext ⟨a, b⟩
        simp only [mem_gwSet, mem_inArcs]
        constructor
        · rintro ⟨hab, _, hvb⟩
          refine ⟨hab, ?_⟩
          by_contra hne'
          obtain ⟨c, hvc, _⟩ := (strictReaches_iff_exists_arc_reaches hΓ.isOutTree.isDAG).mp
            ⟨hvb, Ne.symm hne'⟩
          exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hv_leaf).2) c hvc
        · rintro ⟨hab, rfl⟩
          exact ⟨hab, hΓ.arc_strictReaches (a, b) hab, reaches_refl hv⟩
      obtain ⟨⟨S₀, ψ₀⟩, hval₀, huniq₀⟩ := existsUnique_validSignature_leaf setup hv_leaf
      obtain ⟨hS₀, hψ₀⟩ := (isValidSignature_leaf_iff setup hv_leaf).mp hval₀
      dsimp only at hS₀ hψ₀
      have hΓ_leaves : setup.Gamma.leaves = setup.N.leaves := setup.Gamma_canon.leaves_eq
      have hvN_leaf : v ∈ setup.N.leaves := hΓ_leaves ▸ hv_leaf
      have hN_dag : setup.N.IsDAG := setup.NStar.addRoot_isDAG setup.NStar_net.isDAG setup.rhoN
        setup.rhoN_notMem setup.NStar_net.isRooted
      have hN_root : setup.N.IsRooted := setup.NStar.addRoot_isRooted setup.rhoN setup.rhoN_notMem
        setup.NStar_net.isRooted
      have hrΓ : setup.Gamma.root hΓ.isOutTree.isRooted = setup.rhoN :=
        (hΓ.root_eq hN_dag hN_root).trans
          (setup.NStar.addRoot_root_eq setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted)
      have hNin1 : (setup.N.inArcs v).card = 1 := by
        rw [card_inArcs_eq_inDeg]
        rcases setup.N_nonroot_binary (mem_leaves.mp hvN_leaf).1 (hrΓ ▸ hne) with
          ⟨h1, _ | _⟩ | ⟨_, h1'⟩
        · exact h1
        · exact h1
        · have := (mem_leaves.mp hvN_leaf).2; omega
      have hprod_eq : setup.T.inArcs v ×ˢ setup.N.inArcs v =
          S₀.attach.image fun a => (a.1, (ψ₀ a).1) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_product, sigGraph_mem_iff]
        constructor
        · rintro ⟨ha, hb⟩
          have ha₀ : a ∈ S₀ := by rw [hS₀]; exact ha
          refine ⟨ha₀, ?_⟩
          obtain ⟨e, he⟩ := Finset.card_eq_one.mp hNin1
          have h1 : b = e := Finset.mem_singleton.mp (he ▸ hb)
          have h2 : (ψ₀ ⟨a, ha₀⟩).1 = e := Finset.mem_singleton.mp (he ▸ hψ₀ ⟨a, ha₀⟩)
          exact h1.trans h2.symm
        · rintro ⟨ha, hEq⟩
          exact ⟨hS₀ ▸ ha, hEq ▸ hψ₀ ⟨a, ha⟩⟩
      constructor
      · rintro rfl; exact ⟨S₀, ψ₀, hval₀, hprod_eq⟩
      · rintro ⟨S, ψ, hval, rfl⟩
        have heq := huniq₀ ⟨S, ψ⟩ hval
        cases heq
        exact hprod_eq.symm
    · simp only [hleaf, ↓reduceIte]
      have hnl : v ∉ setup.Gamma.leaves := fun h => by
        have := (mem_leaves.mp h).2
        exact hleaf (Finset.card_eq_zero.mp this)
      have hΓ := setup.Gamma_canon.isTreeExtension
      have hchild : ∀ q ∈ setup.Gamma.outNeighbors v, ∀ τ,
          τ ∈ computeGWS setup.N setup.T setup.Gamma fuel q ↔
            IsValidSigGraph setup.N setup.T (gwSet setup.N setup.Gamma q) τ := by
        intro q hq
        have hvq : (v, q) ∈ setup.Gamma.arcs := mem_outNeighbors.mp hq
        have hq_ne : q ≠ setup.Gamma.root hΓ.isOutTree.isRooted := fun hr =>
          (inDeg_eq_zero_iff.mp (setup.Gamma.inDeg_root hΓ.isOutTree.isRooted)) v (hr ▸ hvq)
        have hlt : (setup.Gamma.subtree q).verts.card < (setup.Gamma.subtree v).verts.card := by
          refine Finset.card_lt_card ⟨fun w hw =>
            mem_subtree_verts.mpr (reaches_trans (reaches_of_arc hvq) (mem_subtree_verts.mp hw)),
              ?_⟩
          intro hsub
          have hv_in_q : setup.Gamma.Reaches q v :=
            mem_subtree_verts.mp (hsub (mem_subtree_verts.mpr (reaches_refl hv)))
          exact hΓ.isOutTree.isDAG.not_reaches_of_strictReaches (strictReaches_of_arc hvq) hv_in_q
        exact ih q (setup.Gamma.snd_mem_verts hvq) hq_ne (by omega)
      exact mem_populateGWS_iff setup hv hne hnl (mem_combineHWS_iff setup hv hne hnl hchild) σ

/-- **Proposition 1 — Correctness (`prop:stc`, `main.tex:938-949`)**: Given `(N, T, Γ)` satisfying
`BinNetSetup`, Algorithm 1 (`solveSTC`) returns `true` if and only if `N*` softly displays `T*`. -/
theorem solveSTC_eq_true_iff (setup : BinNetSetup V) :
    solveSTC setup.N setup.T setup.Gamma = true ↔ SoftlyDisplays setup.NStar setup.TStar := by
  classical
  obtain ⟨hΓ, hT_ot, hN_dag, hN_root, _⟩ := setup_dp_props setup
  set v := setup.NStar.root setup.NStar_net.isRooted
  set a := (setup.rhoT, setup.TStar.root setup.TStar_tree.isNetwork.isRooted)
  have hT_root_eq : setup.T.root hT_ot.isRooted = setup.rhoT :=
    setup.TStar.addRoot_root_eq setup.rhoT setup.rhoT_notMem setup.TStar_tree.isNetwork.isRooted
  have hN_root_eq : setup.N.root hN_root = setup.rhoN :=
    setup.NStar.addRoot_root_eq setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted
  have htopN : (setup.N.arcs.filter fun e => setup.N.inDeg e.1 = 0).image Prod.snd = {v} := by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨e, ⟨heN, hin0⟩, rfl⟩
      have he1 : e.1 = setup.rhoN :=
        (setup.N.eq_root_of_isRoot hN_root ⟨setup.N.fst_mem_verts heN, hin0⟩).trans hN_root_eq
      simp only [BinNetSetup.N_eq_addRoot, addRoot_arcs, Finset.mem_insert] at heN
      rcases heN with h | h
      · exact congrArg Prod.snd h
      · exact absurd (he1 ▸ setup.NStar.fst_mem_verts h) setup.rhoN_notMem
    · rintro rfl
      refine ⟨(setup.rhoN, v), ⟨?_, ?_⟩, rfl⟩
      · rw [BinNetSetup.N_eq_addRoot, addRoot_arcs]; exact Finset.mem_insert_self _ _
      · change setup.N.inDeg setup.rhoN = 0
        rw [← hN_root_eq]; exact setup.N.inDeg_root hN_root
  have htopT : setup.T.arcs.filter (fun e => setup.T.inDeg e.1 = 0) = {a} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨heT, hin0⟩
      have he1 : e.1 = setup.rhoT :=
        (setup.T.eq_root_of_isRoot hT_ot.isRooted
          ⟨setup.T.fst_mem_verts heT, hin0⟩).trans hT_root_eq
      simp only [BinNetSetup.T_eq_addRoot, addRoot_arcs, Finset.mem_insert] at heT
      exact heT.resolve_right fun h => setup.rhoT_notMem (he1 ▸ setup.TStar.fst_mem_verts h)
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rw [BinNetSetup.T_eq_addRoot, addRoot_arcs]; exact Finset.mem_insert_self _ _
      · change setup.T.inDeg setup.rhoT = 0
        rw [← hT_root_eq]; exact setup.T.inDeg_root hT_ot.isRooted
  have hv_mem_Γ : v ∈ setup.Gamma.verts := by
    rw [hΓ.verts_eq, BinNetSetup.N_eq_addRoot, addRoot_verts]
    exact Finset.mem_insert_of_mem (setup.NStar.root_mem_verts _)
  have hv_ne_rΓ : v ≠ setup.Gamma.root hΓ.isOutTree.isRooted := by
    rw [hΓ.root_eq hN_dag hN_root, hN_root_eq]
    exact fun h => setup.rhoN_notMem (h ▸ setup.NStar.root_mem_verts _)
  have hsub_card : (setup.Gamma.subtree v).verts.card ≤ setup.Gamma.verts.card :=
    Finset.card_le_card fun _ hw => (mem_subtree_verts.mp hw).tgt_mem
  unfold solveSTC
  rw [htopN, htopT, decide_eq_true_iff]
  simp only [Finset.mem_singleton, exists_eq_left]
  have hL6 := softlyDisplays_iff_exists_validSignature_topArc setup
  dsimp only at hL6
  rw [hL6]
  constructor
  · rintro ⟨σ, hσ, hfst⟩
    obtain ⟨S, ψ, hval, rfl⟩ := (mem_computeGWS_iff setup setup.Gamma.verts.card v hv_mem_Γ hv_ne_rΓ
      hsub_card σ).mp hσ
    rw [sigGraph_fst_eq] at hfst
    subst hfst
    exact ⟨ψ, hval⟩
  · rintro ⟨ψ, hval⟩
    let σ := ({a} : Finset (V × V)).attach.image fun e => (e.1, (ψ e).1)
    exact ⟨σ, (mem_computeGWS_iff setup setup.Gamma.verts.card v hv_mem_Γ hv_ne_rΓ hsub_card σ).mpr
      ⟨{a}, ψ, hval, rfl⟩, sigGraph_fst_eq ψ⟩

/-- Any Finset of valid signature graphs for bag `B` has cardinality at most
`(4 * |B|) ^ (Δ⁺(T) * |B|)`. -/
theorem card_validSigGraphs_le (setup : BinNetSetup V) (B : Finset (V × V))
    (tab : Finset (SigGraph V))
    (htab : ∀ σ ∈ tab, IsValidSigGraph setup.N setup.T B σ) :
    tab.card ≤ (4 * B.card) ^ (setup.T.maxOutDeg * B.card) := by
  classical
  have hbound := card_validSignatures_le setup B
  let f : tab → { p : Σ S : Finset (V × V), (S → B) //
      IsValidSignature setup.N setup.T B p.1 p.2 } := fun ⟨σ, hσ⟩ =>
    let h := htab σ hσ
    ⟨⟨h.choose, h.choose_spec.choose⟩, h.choose_spec.choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ hEq
    apply Subtype.ext
    change σ₁ = σ₂
    have hspec1 := (htab σ₁ h₁).choose_spec.choose_spec.2
    have hspec2 := (htab σ₂ h₂).choose_spec.choose_spec.2
    have hS : (htab σ₁ h₁).choose = (htab σ₂ h₂).choose :=
      congrArg (fun x => x.1.1) hEq
    have hψ : HEq (htab σ₁ h₁).choose_spec.choose (htab σ₂ h₂).choose_spec.choose :=
      (Sigma.mk.inj_iff.mp (congrArg Subtype.val hEq)).2
    rw [hspec1, hspec2]
    have htr : ∀ (S₁ S₂ : Finset (V × V)) (ψ₁ : S₁ → B) (ψ₂ : S₂ → B),
        S₁ = S₂ → HEq ψ₁ ψ₂ →
        (S₁.attach.image fun a => (a.1, (ψ₁ a).1)) =
          (S₂.attach.image fun a => (a.1, (ψ₂ a).1)) := by
      rintro S₁ _ ψ₁ ψ₂ rfl h; cases eq_of_heq h; rfl
    exact htr _ _ _ _ hS hψ
  have hT_ot : setup.T.IsOutTree :=
    setup.TStar.addRoot_isOutTree setup.TStar_tree.isOutTree setup.rhoT setup.rhoT_notMem
  have : Finite { p : Σ S : Finset (V × V), (S → B) //
      IsValidSignature setup.N setup.T B p.1 p.2 } := by
    let g : { p : Σ S : Finset (V × V), (S → B) // IsValidSignature setup.N setup.T B p.1 p.2 } →
        (Σ S : setup.T.arcs.powerset, (S.1 → B)) := fun ⟨⟨S, ψ⟩, hv⟩ =>
      ⟨⟨S, Finset.mem_powerset.mpr ((isTopArcSetFor_iff hT_ot).mp hv.isSignature.topArcSet).1⟩, ψ⟩
    refine Finite.of_injective g ?_
    rintro ⟨⟨S1, ψ1⟩, _⟩ ⟨⟨S2, ψ2⟩, _⟩ hEq
    have hS : S1 = S2 := congrArg (fun x => x.1.1) hEq
    subst hS
    have hψ : ψ1 = ψ2 := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
    subst hψ; rfl
  have h1 : tab.card ≤ Nat.card { p : Σ S : Finset (V × V), (S → B) //
      IsValidSignature setup.N setup.T B p.1 p.2 } := by
    have := Nat.card_le_card_of_injective f hf_inj
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at this
  exact h1.trans hbound

/-- **Proposition 1 — Table Size Bound (`prop:stc`, `main.tex:950-958`)**: Every `GWS_v` and
`HWS_v` table computed by Algorithm 1 has cardinality at most
`(4 * (sw(Γ) + 1)) ^ (Δ⁺(T) * (sw(Γ) + 1))`, which equals
`2 ^ (Δ⁺(T) * (sw(Γ) + 1) * log₂(4 * sw(Γ) + 4))`. -/
theorem card_dp_tables_le (setup : BinNetSetup V) {v : V}
    (hv : v ∈ setup.Gamma.verts)
    (hne : v ≠ setup.Gamma.root setup.Gamma_canon.isTreeExtension.isOutTree.isRooted) :
    let sw := scanwidthOf setup.N setup.Gamma
    (computeGWS setup.N setup.T setup.Gamma setup.Gamma.verts.card v).card ≤
      (4 * (sw + 1)) ^ (setup.T.maxOutDeg * (sw + 1)) ∧
    (v ∉ setup.Gamma.leaves →
      (computeHWS setup.N setup.T setup.Gamma setup.Gamma.verts.card v).card ≤
        (4 * (sw + 1)) ^ (setup.T.maxOutDeg * (sw + 1))) ∧
    (((4 * (sw + 1)) ^ (setup.T.maxOutDeg * (sw + 1)) : ℕ) : ℝ) =
      (2 : ℝ) ^ ((setup.T.maxOutDeg : ℝ) * ((sw : ℝ) + 1) *
        Real.logb 2 (4 * (sw : ℝ) + 4)) := by
  dsimp only
  set sw := scanwidthOf setup.N setup.Gamma
  have hΓ : IsTreeExtension setup.N setup.Gamma := setup.Gamma_canon.isTreeExtension
  have hN_dag : setup.N.IsDAG := setup.NStar.addRoot_isDAG setup.NStar_net.isDAG setup.rhoN
    setup.rhoN_notMem setup.NStar_net.isRooted
  have hN_root : setup.N.IsRooted := setup.NStar.addRoot_isRooted setup.rhoN setup.rhoN_notMem
    setup.NStar_net.isRooted
  have hrΓ : setup.Gamma.root hΓ.isOutTree.isRooted = setup.rhoN :=
    (hΓ.root_eq hN_dag hN_root).trans
      (setup.NStar.addRoot_root_eq setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted)
  have hcard_hw := setup.card_hwSet_le hv (hrΓ ▸ hne)
  have hsub_card : (setup.Gamma.subtree v).verts.card ≤ setup.Gamma.verts.card :=
    Finset.card_le_card fun _ hw => (mem_subtree_verts.mp hw).tgt_mem
  have hmono : ∀ a b : ℕ, a ≤ b →
      (4 * a) ^ (setup.T.maxOutDeg * a) ≤ (4 * b) ^ (setup.T.maxOutDeg * b) := by
    intro a b hab
    by_cases ha0 : a = 0
    · subst ha0
      rcases b with _ | b'
      · simp
      · simp only [Nat.mul_zero, pow_zero]
        exact Nat.one_le_pow _ _ (by omega)
    · calc (4 * a) ^ (setup.T.maxOutDeg * a)
          ≤ (4 * b) ^ (setup.T.maxOutDeg * a) :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hab) _
        _ ≤ (4 * b) ^ (setup.T.maxOutDeg * b) :=
            Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hab)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := card_validSigGraphs_le setup (gwSet setup.N setup.Gamma v)
      (computeGWS setup.N setup.T setup.Gamma setup.Gamma.verts.card v)
      (fun σ hσ => (mem_computeGWS_iff setup setup.Gamma.verts.card v hv hne hsub_card σ).mp hσ)
    exact h1.trans (hmono _ _ (by omega))
  · intro hnl
    have hchild : ∀ q ∈ setup.Gamma.outNeighbors v, ∀ τ,
        τ ∈ computeGWS setup.N setup.T setup.Gamma setup.Gamma.verts.card q ↔
          IsValidSigGraph setup.N setup.T (gwSet setup.N setup.Gamma q) τ := fun q hq => by
      have hvq := mem_outNeighbors.mp hq
      have hq_ne : q ≠ setup.Gamma.root hΓ.isOutTree.isRooted := fun hr =>
        (inDeg_eq_zero_iff.mp (setup.Gamma.inDeg_root hΓ.isOutTree.isRooted)) v (hr ▸ hvq)
      exact mem_computeGWS_iff setup setup.Gamma.verts.card q (setup.Gamma.snd_mem_verts hvq)
        hq_ne (Finset.card_le_card fun _ hw => (mem_subtree_verts.mp hw).tgt_mem)
    have h1 := card_validSigGraphs_le setup (hwSet setup.N setup.Gamma v)
      (computeHWS setup.N setup.T setup.Gamma setup.Gamma.verts.card v)
      (fun σ hσ => (mem_combineHWS_iff setup hv hne hnl hchild σ).mp hσ)
    exact h1.trans (hmono _ _ (hcard_hw.1.trans hcard_hw.2))
  · have hpos : (0 : ℝ) < 4 * (sw : ℝ) + 4 := by positivity
    have h4 : ((4 * (sw + 1) : ℕ) : ℝ) = 4 * (sw : ℝ) + 4 := by push_cast; ring
    have hpow : (2 : ℝ) ^ Real.logb 2 (4 * (sw : ℝ) + 4) = 4 * (sw : ℝ) + 4 :=
      Real.rpow_logb (by norm_num) (by norm_num) hpos
    rw [Nat.cast_pow, h4, ← Real.rpow_natCast]
    push_cast
    conv_lhs => rw [← hpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring

end Algorithm1

end Papers.arxiv_2511_20771
