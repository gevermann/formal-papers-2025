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

public import Papers.arxiv_2511_20771.ListDP

import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Papers.arxiv_2511_20771.DAGBasics

/-!
# Correctness and Multi-Tape TM Complexity for Proposition 1 (`prop:stc`)

This module proves that the padded list-based Algorithm 1 decider `solveSTCPad` (`ListDP.lean`)
decides `BinNetSoftTreeContainment` at unary padding `2 ^ binNetParam inst`, yielding the
multi-tape Turing-machine complexity theorems for **Proposition 1 (`prop:stc`,
`main.tex:938-959`)**:

* `solveSTCPad_eq_true_iff`: exact equivalence with `BinNetSoftTreeContainment`.
* `BinNetSoftTreeContainment_decidableInExpTime`: `DecidableInExpTime` in `binNetParam`.
* `BinNetSoftTreeContainment_mem_FPT`: membership in `FPT encBinNetInstance binNetParam`.
-/

public section

namespace Papers.arxiv_2511_20771

open Cslib.Complexity FinDigraph

/-! ### Mathematical Equivalence of `solveSTCPad` and `BinNetSoftTreeContainment` -/

private theorem isValidSigGraph_func {N T : FinDigraph ℕ} {B : Finset (ℕ × ℕ)} {σ : SigGraph ℕ}
    (hT : T.IsOutTree) (h : IsValidSigGraph N T B σ) :
    (∀ p ∈ σ, p.1 ∈ T.arcs ∧ p.2 ∈ N.arcs) ∧
    (∀ a b₁ b₂, (a, b₁) ∈ σ → (a, b₂) ∈ σ → b₁ = b₂) := by
  obtain ⟨S, ψ, hval, rfl⟩ := h
  have hSsub := ((isTopArcSetFor_iff hT).mp hval.isSignature.topArcSet).1
  have hBsub := hval.isSignature.bag_subset
  refine ⟨fun p hp => ?_, fun a b₁ b₂ h1 h2 => ?_⟩
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hSsub a.2, hBsub (ψ a).2⟩
  · obtain ⟨x₁, _, heq1⟩ := Finset.mem_image.mp h1
    obtain ⟨x₂, _, heq2⟩ := Finset.mem_image.mp h2
    have hx1 : x₁.1 = a := congrArg Prod.fst heq1
    have hx2 : x₂.1 = a := congrArg Prod.fst heq2
    have hxx : x₁ = x₂ := Subtype.ext (hx1.trans hx2.symm)
    subst hxx
    exact (congrArg Prod.snd heq1).symm.trans (congrArg Prod.snd heq2)

private theorem take_eq_self_of_canon_subset_valid {inst : BinNetInstance} (setup : BinNetSetup ℕ)
    {B : Finset (ℕ × ℕ)} {pad : ℕ} {l : List ListSig}
    (hnd : l.Nodup)
    (hcan : ∀ σ ∈ l, canonSig inst.tree inst.net σ = σ)
    (hval : ∀ σ ∈ l, IsValidSigGraph setup.N setup.T B σ.toFinset)
    (hB : (4 * B.card) ^ (setup.T.maxOutDeg * B.card) ≤ pad) :
    l.take pad = l := by
  apply List.take_of_length_le
  have hcard_le : (l.map List.toFinset).toFinset.card ≤ pad :=
    (card_validSigGraphs_le setup B (l.map List.toFinset).toFinset (fun s hs => by
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
      exact hval σ hσ)).trans hB
  have hinj : ∀ σ₁ ∈ l, ∀ σ₂ ∈ l, σ₁.toFinset = σ₂.toFinset → σ₁ = σ₂ := fun σ₁ h1 σ₂ h2 heq =>
    canonSig_eq_of_canon_toFinset_eq (hcan σ₁ h1) (hcan σ₂ h2) heq
  have hlen : l.length = (l.map List.toFinset).toFinset.card := by
    rw [List.toFinset_card_of_nodup (List.Nodup.map_on hinj hnd), List.length_map]
  omega

private theorem lookupGWS_of_mem_nodup {tbl : List (ℕ × List ListSig)}
    (hnd : (tbl.map Prod.fst).Nodup) {v : ℕ} {gws : List ListSig} (hmem : (v, gws) ∈ tbl) :
    lookupGWS tbl v = gws := by
  rw [lookupGWS_eq_elim]
  cases hf : tbl.find? (fun kv => kv.1 == v) with
  | none =>
    exact absurd (beq_self_eq_true v) (List.find?_eq_none.mp hf (v, gws) hmem)
  | some kv =>
    have hkv := List.mem_of_find?_eq_some hf
    have hkv1 : kv.1 = v := by simpa only [beq_iff_eq] using List.find?_some hf
    have heq : kv = (v, gws) := by
      have huniq : ∀ {l : List (ℕ × List ListSig)}, (l.map Prod.fst).Nodup →
          ∀ {a b : ℕ × List ListSig}, a ∈ l → b ∈ l → a.1 = b.1 → a = b := by
        intro l
        induction l with
        | nil => intro _ _ _ h; simp at h
        | cons x xs ih =>
          intro hnd' a b ha hb hab
          rw [List.map_cons, List.nodup_cons] at hnd'
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exact absurd (hab ▸ List.mem_map_of_mem hb') hnd'.1
          · exact absurd (hab.symm ▸ List.mem_map_of_mem ha') hnd'.1
          · exact ih hnd'.2 ha' hb' hab
      exact huniq hnd hkv hmem hkv1
    simp [heq]

private theorem hasKey_iff_mem_fst (tbl : List (ℕ × List ListSig)) (v : ℕ) :
    hasKey tbl v = true ↔ v ∈ tbl.map Prod.fst := by
  simp only [hasKey_eq_any, List.any_eq_true, beq_iff_eq, List.mem_map]

private theorem dp_round_correct (inst : BinNetInstance) (setup : BinNetSetup ℕ)
    (hN : setup.N = graphToFinDigraph inst.net) (hT : setup.T = graphToFinDigraph inst.tree)
    (hG : setup.Gamma = graphToFinDigraph inst.treeExt)
    {pad : ℕ}
    (hpad : (4 * (scanwidthOf setup.N setup.Gamma + 1)) ^
      (setup.T.maxOutDeg * (scanwidthOf setup.N setup.Gamma + 1)) ≤ pad) :
    let hΓ := setup.Gamma_canon.isTreeExtension
    let rΓ := setup.Gamma.root hΓ.isOutTree.isRooted
    ∀ k,
      (∀ v gws, (v, gws) ∈ (dpRound inst pad)^[k] [] →
        v ∈ setup.Gamma.verts ∧ v ≠ rΓ ∧
        (∀ σ : SigGraph ℕ, (∃ l ∈ gws, l.toFinset = σ) ↔
          IsValidSigGraph setup.N setup.T (gwSet setup.N setup.Gamma v) σ)) ∧
      (∀ v ∈ setup.Gamma.verts, v ≠ rΓ → (setup.Gamma.subtree v).verts.card ≤ k →
        hasKey ((dpRound inst pad)^[k] []) v = true) := by
  intro hΓ rΓ
  have hT_ot : setup.T.IsOutTree :=
    setup.TStar.addRoot_isOutTree setup.TStar_tree.isOutTree setup.rhoT setup.rhoT_notMem
  have hN_dag : setup.N.IsDAG := setup.NStar.addRoot_isDAG setup.NStar_net.isDAG setup.rhoN
    setup.rhoN_notMem setup.NStar_net.isRooted
  have hN_root : setup.N.IsRooted := setup.NStar.addRoot_isRooted setup.rhoN setup.rhoN_notMem
    setup.NStar_net.isRooted
  have hrΓ_eq : rootList inst.treeExt = rΓ := by
    rw [rootList_eq_root (hG ▸ hΓ.isOutTree.isRooted)]
    exact ((graphToFinDigraph inst.treeExt).eq_root_of_isRoot (hG ▸ hΓ.isOutTree.isRooted)
      (by rw [← hG]; exact ⟨setup.Gamma.root_mem_verts _, setup.Gamma.inDeg_root _⟩)).symm
  have hmono_bound : ∀ a b : ℕ, a ≤ b →
      (4 * a) ^ (setup.T.maxOutDeg * a) ≤ (4 * b) ^ (setup.T.maxOutDeg * b) := by
    intro a b hab
    by_cases ha0 : a = 0
    · subst ha0
      rcases b with _ | b'
      · simp
      · simp only [Nat.mul_zero, pow_zero]; exact Nat.one_le_pow _ _ (by omega)
    · calc (4 * a) ^ (setup.T.maxOutDeg * a)
          ≤ (4 * b) ^ (setup.T.maxOutDeg * a) :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hab) _
        _ ≤ (4 * b) ^ (setup.T.maxOutDeg * b) :=
            Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hab)
  have hpad_pos : 1 ≤ pad :=
    (Nat.one_le_pow _ _ (by omega)).trans hpad
  intro k
  induction k with
  | zero =>
    refine ⟨by simp, fun v hv _ hle => ?_⟩
    have hpos : 0 < (setup.Gamma.subtree v).verts.card :=
      Finset.card_pos.mpr ⟨v, mem_subtree_verts.mpr (reaches_refl hv)⟩
    omega
  | succ k ih =>
    obtain ⟨ih_sound, ih_prog⟩ := ih
    have hvalid_tbl : ValidDPState inst pad ((dpRound inst pad)^[k] []) := by
      clear ih_sound ih_prog
      induction k with
      | zero => exact validDPState_nil inst pad
      | succ j ihj => rw [Function.iterate_succ_apply']; exact validDPState_dpRound ihj
    set tbl := (dpRound inst pad)^[k] []
    rw [Function.iterate_succ_apply']
    have hlookup_sound : ∀ v, hasKey tbl v = true →
        v ∈ setup.Gamma.verts ∧ v ≠ rΓ ∧
        (∀ σ : SigGraph ℕ, (∃ l ∈ lookupGWS tbl v, l.toFinset = σ) ↔
          IsValidSigGraph setup.N setup.T (gwSet setup.N setup.Gamma v) σ) := by
      intro v hv
      obtain ⟨⟨v', gws⟩, hmem, hv'⟩ := List.mem_map.mp ((hasKey_iff_mem_fst tbl v).mp hv)
      dsimp only at hv'
      subst v'
      rw [lookupGWS_of_mem_nodup hvalid_tbl.nodup_keys hmem]
      exact ih_sound v gws hmem
    constructor
    · intro v gws hmem
      change (v, gws) ∈ dpRound inst pad tbl at hmem
      rw [dpRound_eq_append] at hmem
      dsimp only at hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact ih_sound v gws h1
      · obtain ⟨v', hv'_ready, hpair⟩ := List.mem_map.mp h2
        obtain ⟨hv_eq, rfl⟩ := Prod.mk.inj hpair
        subst v'
        rw [List.mem_filter, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          Bool.not_eq_true', beq_eq_false_iff_ne, List.all_eq_true] at hv'_ready
        have hvΓ : v ∈ setup.Gamma.verts :=
          hG ▸ mem_graphToFinDigraph_verts.mpr (Graph.mem_distinctVertices.mp hv'_ready.1)
        have hv_ne : v ≠ rΓ := hrΓ_eq ▸ hv'_ready.2.1.1
        have hch_in : ∀ q ∈ setup.Gamma.outNeighbors v, hasKey tbl q = true := fun q hq =>
          hv'_ready.2.2 q (mem_outNeighborsList.mpr (hG ▸ hq))
        refine ⟨hvΓ, hv_ne, fun σ => ?_⟩
        by_cases hleaf : (outNeighborsList inst.treeExt v).isEmpty = true
        · simp only [hleaf, ↓reduceIte, leafGWSList_eq_take]
          have hout0 : setup.Gamma.outNeighbors v = ∅ := by
            ext q; rw [hG, ← mem_outNeighborsList, List.isEmpty_iff.mp hleaf]; simp
          have hsub_le : (setup.Gamma.subtree v).verts.card ≤ 1 := by
            have hsub : (setup.Gamma.subtree v).verts ⊆ {v} := by
              intro w hw
              have hvw := mem_subtree_verts.mp hw
              rcases Relation.ReflTransGen.cases_head hvw.path with rfl | ⟨c, hvc, _⟩
              · exact Finset.mem_singleton_self _
              · have hc : c ∈ setup.Gamma.outNeighbors v := mem_outNeighbors.mpr hvc
                rw [hout0] at hc; exact absurd hc (Finset.notMem_empty _)
            exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
          have h1 := mem_computeGWS_iff setup 1 v hvΓ hv_ne hsub_le
          have hcomp : computeGWS setup.N setup.T setup.Gamma 1 v =
              {setup.T.inArcs v ×ˢ setup.N.inArcs v} := by
            simp [computeGWS_succ, hout0]
          set rawL := (inArcsList inst.tree v).flatMap fun a =>
            (inArcsList inst.net v).map fun e => (a, e)
          have hraw_fin : rawL.toFinset = setup.T.inArcs v ×ˢ setup.N.inArcs v := by
            ext ⟨a, e⟩
            simp only [rawL, List.mem_toFinset, List.mem_flatMap, List.mem_map, Prod.mk.injEq,
              Finset.mem_product, hT, hN, mem_inArcsList]
            exact ⟨fun ⟨a', ha', e', he', h1, h2⟩ => ⟨h1 ▸ ha', h2 ▸ he'⟩,
              fun ⟨ha, he⟩ => ⟨a, ha, e, he, rfl, rfl⟩⟩
          have hval0 : IsValidSigGraph setup.N setup.T (gwSet setup.N setup.Gamma v)
              (setup.T.inArcs v ×ˢ setup.N.inArcs v) :=
            (h1 _).mp (hcomp ▸ Finset.mem_singleton_self _)
          obtain ⟨hsub0, hfunc0⟩ := isValidSigGraph_func hT_ot hval0
          have hcan_fin : (canonSig inst.tree inst.net rawL).toFinset =
              setup.T.inArcs v ×ˢ setup.N.inArcs v := by
            rw [← hraw_fin]
            exact canonSig_toFinset_of_func
              (fun p hp => by
                have hp' := hsub0 p (hraw_fin ▸ List.mem_toFinset.mpr hp)
                exact ⟨mem_distinctArcs.mpr (hT ▸ hp'.1), mem_distinctArcs.mpr (hN ▸ hp'.2)⟩)
              (fun a b₁ b₂ h1' h2' => hfunc0 a b₁ b₂
                (hraw_fin ▸ List.mem_toFinset.mpr h1') (hraw_fin ▸ List.mem_toFinset.mpr h2'))
          rw [List.take_of_length_le (by simp; omega)]
          simp only [List.mem_singleton, exists_eq_left, hcan_fin]
          rw [← h1 σ, hcomp, Finset.mem_singleton, eq_comm]
        · have hleaf_f : (outNeighborsList inst.treeExt v).isEmpty = false :=
            Bool.eq_false_iff.mpr hleaf
          simp only [hleaf_f, Bool.false_eq_true, ↓reduceIte]
          have hnl : v ∉ setup.Gamma.leaves := fun hvL => by
            have h0 : (outNeighborsList inst.treeExt v).length = 0 := by
              rw [length_outNeighborsList, ← hG]; exact (mem_leaves.mp hvL).2
            exact hleaf (List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp h0))
          have hchild_fin : ∀ q ∈ setup.Gamma.outNeighbors v, ∀ τ,
              τ ∈ (lookupGWS tbl q).map List.toFinset ↔
                IsValidSigGraph setup.N setup.T (gwSet setup.N setup.Gamma q) τ := by
            intro q hq τ
            rw [List.mem_map]
            exact (hlookup_sound q (hch_in q hq)).2.2 τ
          let childGWS : ℕ → Finset (SigGraph ℕ) := fun q =>
            ((lookupGWS tbl q).map List.toFinset).toFinset
          have hchild_fs : ∀ q ∈ setup.Gamma.outNeighbors v, ∀ τ,
              τ ∈ childGWS q ↔ IsValidSigGraph setup.N setup.T (gwSet setup.N setup.Gamma q) τ := by
            intro q hq τ; rw [List.mem_toFinset]; exact hchild_fin q hq τ
          have hcomb_eq := mem_combineHWS_iff setup hvΓ hv_ne hnl hchild_fs
          set ch := outNeighborsList inst.treeExt v
          set rawH := if ch.length == 1 then ch.flatMap fun q => lookupGWS tbl q
            else ch.flatMap fun q₁ =>
              (ch.filter fun q₂ => !(q₁ == q₂)).flatMap fun q₂ =>
                (lookupGWS tbl q₁).flatMap fun σ₁ =>
                  (lookupGWS tbl q₂).map fun σ₂ => canonSig inst.tree inst.net (σ₁ ++ σ₂)
          have hrawH_canon : ∀ l ∈ rawH, canonSig inst.tree inst.net l = l := by
            intro l hl
            dsimp only [rawH] at hl
            split_ifs at hl
            · obtain ⟨q, hq, hlq⟩ := List.mem_flatMap.mp hl
              have hq_in : hasKey tbl q = true := hch_in q (hG ▸ mem_outNeighborsList.mp hq)
              obtain ⟨⟨q', gws'⟩, hkv, rfl⟩ := List.mem_map.mp ((hasKey_iff_mem_fst tbl q).mp hq_in)
              rw [lookupGWS_of_mem_nodup hvalid_tbl.nodup_keys hkv] at hlq
              exact hvalid_tbl.all_canon (q', gws') hkv l hlq
            · obtain ⟨q₁, _, h1⟩ := List.mem_flatMap.mp hl
              obtain ⟨q₂, _, h2⟩ := List.mem_flatMap.mp h1
              obtain ⟨σ₁, _, h3⟩ := List.mem_flatMap.mp h2
              obtain ⟨σ₂, _, rfl⟩ := List.mem_map.mp h3
              exact canonSig_idem _ _ _
          have hrawH_mem : ∀ τ : SigGraph ℕ, (∃ l ∈ rawH, l.toFinset = τ) ↔
              τ ∈ combineHWS setup.Gamma v childGWS := by
            intro τ
            rw [combineHWS_eq_ite]
            have hch_card : ch.length = (setup.Gamma.outNeighbors v).card := by
              rw [hG, length_outNeighborsList]; rfl
            by_cases h1 : ch.length = 1
            · have h1' : (setup.Gamma.outNeighbors v).card = 1 := hch_card ▸ h1
              simp only [rawH, h1, beq_self_eq_true, ↓reduceIte, h1', Finset.mem_biUnion,
                List.mem_flatMap, childGWS, List.mem_toFinset, List.mem_map]
              constructor
              · rintro ⟨l, ⟨q, hq, hl⟩, rfl⟩
                exact ⟨q, hG ▸ mem_outNeighborsList.mp hq, l, hl, rfl⟩
              · rintro ⟨q, hq, l, hl, rfl⟩
                exact ⟨l, ⟨q, mem_outNeighborsList.mpr (hG ▸ hq), hl⟩, rfl⟩
            · have h1' : (setup.Gamma.outNeighbors v).card ≠ 1 := hch_card ▸ h1
              simp only [rawH, beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte, h1',
                Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
                List.mem_flatMap, List.mem_filter, List.mem_map, Bool.not_eq_true',
                beq_eq_false_iff_ne]
              constructor
              · rintro ⟨l, ⟨q₁, hq₁, q₂, ⟨hq₂, hne12⟩, σ₁, hσ₁, σ₂, hσ₂, rfl⟩, rfl⟩
                have hq₁' : q₁ ∈ setup.Gamma.outNeighbors v := hG ▸ mem_outNeighborsList.mp hq₁
                have hq₂' : q₂ ∈ setup.Gamma.outNeighbors v := hG ▸ mem_outNeighborsList.mp hq₂
                have hu_mem : σ₁.toFinset ∪ σ₂.toFinset ∈
                    combineHWS setup.Gamma v childGWS := by
                  rw [combineHWS_eq_ite]; simp only [h1', ↓reduceIte, Finset.mem_biUnion,
                    Finset.mem_filter, Finset.mem_product, Finset.mem_image]
                  exact ⟨(q₁, q₂), ⟨⟨hq₁', hq₂'⟩, hne12⟩, (σ₁.toFinset, σ₂.toFinset),
                    ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hσ₁),
                     List.mem_toFinset.mpr (List.mem_map_of_mem hσ₂)⟩, rfl⟩
                have hval_u := (hcomb_eq _).mp hu_mem
                obtain ⟨hsub_u, hfunc_u⟩ := isValidSigGraph_func hT_ot hval_u
                have hcan_eq : (canonSig inst.tree inst.net (σ₁ ++ σ₂)).toFinset =
                    σ₁.toFinset ∪ σ₂.toFinset := by
                  rw [← List.toFinset_append]
                  exact canonSig_toFinset_of_func
                    (fun p hp => by
                      have hp' := hsub_u p
                        (by rw [← List.toFinset_append]; exact List.mem_toFinset.mpr hp)
                      exact ⟨mem_distinctArcs.mpr (hT ▸ hp'.1), mem_distinctArcs.mpr (hN ▸ hp'.2)⟩)
                    (fun a b₁ b₂ ha1 ha2 => hfunc_u a b₁ b₂
                      (by rw [← List.toFinset_append]; exact List.mem_toFinset.mpr ha1)
                      (by rw [← List.toFinset_append]; exact List.mem_toFinset.mpr ha2))
                rw [hcan_eq]
                exact ⟨(q₁, q₂), ⟨⟨hq₁', hq₂'⟩, hne12⟩, (σ₁.toFinset, σ₂.toFinset),
                  ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hσ₁),
                   List.mem_toFinset.mpr (List.mem_map_of_mem hσ₂)⟩, rfl⟩
              · rintro ⟨⟨q₁, q₂⟩, ⟨⟨hq₁, hq₂⟩, hne12⟩, ⟨s₁, s₂⟩, ⟨hs₁, hs₂⟩, rfl⟩
                obtain ⟨σ₁, hσ₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs₁)
                obtain ⟨σ₂, hσ₂, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs₂)
                have hu_mem : σ₁.toFinset ∪ σ₂.toFinset ∈
                    combineHWS setup.Gamma v childGWS := by
                  rw [combineHWS_eq_ite]; simp only [h1', ↓reduceIte, Finset.mem_biUnion,
                    Finset.mem_filter, Finset.mem_product, Finset.mem_image]
                  exact ⟨(q₁, q₂), ⟨⟨hq₁, hq₂⟩, hne12⟩, (σ₁.toFinset, σ₂.toFinset),
                    ⟨hs₁, hs₂⟩, rfl⟩
                obtain ⟨hsub_u, hfunc_u⟩ := isValidSigGraph_func hT_ot ((hcomb_eq _).mp hu_mem)
                have hcan_eq : (canonSig inst.tree inst.net (σ₁ ++ σ₂)).toFinset =
                    σ₁.toFinset ∪ σ₂.toFinset := by
                  rw [← List.toFinset_append]
                  exact canonSig_toFinset_of_func
                    (fun p hp => by
                      have hp' := hsub_u p
                        (by rw [← List.toFinset_append]; exact List.mem_toFinset.mpr hp)
                      exact ⟨mem_distinctArcs.mpr (hT ▸ hp'.1), mem_distinctArcs.mpr (hN ▸ hp'.2)⟩)
                    (fun a b₁ b₂ ha1 ha2 => hfunc_u a b₁ b₂
                      (by rw [← List.toFinset_append]; exact List.mem_toFinset.mpr ha1)
                      (by rw [← List.toFinset_append]; exact List.mem_toFinset.mpr ha2))
                exact ⟨canonSig inst.tree inst.net (σ₁ ++ σ₂),
                  ⟨q₁, mem_outNeighborsList.mpr (hG ▸ hq₁), q₂,
                    ⟨mem_outNeighborsList.mpr (hG ▸ hq₂), hne12⟩, σ₁, hσ₁, σ₂, hσ₂, rfl⟩,
                  hcan_eq⟩
          have hrΓ_rho : setup.Gamma.root hΓ.isOutTree.isRooted = setup.rhoN :=
            (hΓ.root_eq hN_dag hN_root).trans
              (setup.NStar.addRoot_root_eq setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted)
          have hhw_le : (hwSet setup.N setup.Gamma v).card ≤ scanwidthOf setup.N setup.Gamma + 1 :=
            let h := setup.card_hwSet_le hvΓ (hrΓ_rho ▸ hv_ne)
            h.1.trans h.2
          have hcomb_eq_raw : combineHWSList inst.net inst.tree inst.treeExt pad tbl v =
              rawH.eraseDupsBy fun a b => decide (a = b) := by
            rw [combineHWSList_eq_take]
            exact take_eq_self_of_canon_subset_valid setup
              (List.nodup_eraseDupsBy_eq _)
              (fun l hl => hrawH_canon l (List.mem_eraseDupsBy_eq.mp hl))
              (fun l hl => (hcomb_eq l.toFinset).mp
                ((hrawH_mem l.toFinset).mp ⟨l, List.mem_eraseDupsBy_eq.mp hl, rfl⟩))
              ((hmono_bound _ _ hhw_le).trans hpad)
          set hwsL := combineHWSList inst.net inst.tree inst.treeExt pad tbl v
          have hhwsL_mem : ∀ τ : SigGraph ℕ, (∃ l ∈ hwsL, l.toFinset = τ) ↔
              IsValidSigGraph setup.N setup.T (hwSet setup.N setup.Gamma v) τ := fun τ => by
            rw [← hcomb_eq τ, ← hrawH_mem τ, hcomb_eq_raw]
            simp only [List.mem_eraseDupsBy_eq]
          set hwsFS : Finset (SigGraph ℕ) := (hwsL.map List.toFinset).toFinset
          have hhwsFS : ∀ τ, τ ∈ hwsFS ↔
              IsValidSigGraph setup.N setup.T (hwSet setup.N setup.Gamma v) τ := fun τ => by
            simp only [hwsFS, List.mem_toFinset, List.mem_map]; exact hhwsL_mem τ
          have hpop_iff := mem_populateGWS_iff setup hvΓ hv_ne hnl hhwsFS
          set rawP := hwsL.flatMap fun s => populateOneList inst.net inst.tree v s
          have hrawP_canon : ∀ l ∈ rawP, canonSig inst.tree inst.net l = l := by
            intro l hl
            obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp hl
            rw [populateOneList_eq_ite] at hs; dsimp only at hs
            split_ifs at hs
            · rw [List.mem_singleton] at hs; rw [hs]; exact canonSig_idem _ _ _
            · rcases List.mem_append.mp hs with hel | hen
              · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hel; exact canonSig_idem _ _ _
              · obtain ⟨xy, _, h2⟩ := List.mem_flatMap.mp hen
                obtain ⟨e, _, rfl⟩ := List.mem_map.mp h2; exact canonSig_idem _ _ _
            · rcases List.mem_append.mp hs with hel | hen
              · simp at hel
              · obtain ⟨xy, _, h2⟩ := List.mem_flatMap.mp hen
                obtain ⟨e, _, rfl⟩ := List.mem_map.mp h2; exact canonSig_idem _ _ _
          have hrawP_mem : ∀ τ : SigGraph ℕ, (∃ l ∈ rawP, l.toFinset = τ) ↔
              τ ∈ populateGWS setup.N setup.T v hwsFS := by
            intro τ
            have hone : ∀ s ∈ hwsL, ∀ τ',
                (∃ l ∈ populateOneList inst.net inst.tree v s, l.toFinset = τ') ↔
                (let σs := s.toFinset
                 let X := σs.filter fun p => p.2 ∈ setup.N.outArcs v
                 let rest := σs.filter fun p => p.2 ∉ setup.N.outArcs v
                 let Xarcs := X.image Prod.fst
                 τ' ∈ if X = ∅ then {σs}
                   else
                     ((setup.T.verts.filter fun x => Xarcs ⊆ setup.T.outArcs x).biUnion fun _ =>
                       (setup.N.inArcs v).image fun e => rest ∪ Xarcs.image fun a => (a, e)) ∪
                     ((setup.T.arcs.filter fun xy => Xarcs = setup.T.outArcs xy.2).biUnion fun xy =>
                       (setup.N.inArcs v).image fun e => insert (xy, e) rest)) := by
              intro s hs τ'
              have hpop_of : ∀ τ₀,
                  (let σs := s.toFinset
                   let X := σs.filter fun p => p.2 ∈ setup.N.outArcs v
                   let rest := σs.filter fun p => p.2 ∉ setup.N.outArcs v
                   let Xarcs := X.image Prod.fst
                   τ₀ ∈ if X = ∅ then {σs}
                     else
                       ((setup.T.verts.filter fun x => Xarcs ⊆ setup.T.outArcs x).biUnion fun _ =>
                         (setup.N.inArcs v).image fun e => rest ∪ Xarcs.image fun a => (a, e)) ∪
                       ((setup.T.arcs.filter fun xy => Xarcs = setup.T.outArcs xy.2).biUnion
                         fun xy => (setup.N.inArcs v).image fun e => insert (xy, e) rest)) →
                  IsValidSigGraph setup.N setup.T (gwSet setup.N setup.Gamma v) τ₀ := by
                intro τ₀ hτ₀
                apply (hpop_iff τ₀).mp
                rw [populateGWS_eq_biUnion]
                exact Finset.mem_biUnion.mpr
                  ⟨s.toFinset, List.mem_toFinset.mpr (List.mem_map_of_mem hs), hτ₀⟩
              set Xl := s.filter fun p => (outArcsList inst.net v).contains p.2
              set restL := s.filter fun p => !(outArcsList inst.net v).contains p.2
              set XarcsL := Xl.map Prod.fst
              have hXl_fin : Xl.toFinset = s.toFinset.filter fun p => p.2 ∈ setup.N.outArcs v := by
                ext p; simp only [Xl, List.mem_toFinset, List.mem_filter, Finset.mem_filter,
                  List.contains_iff_mem, mem_outArcsList, hN]
              have hrestL_fin : restL.toFinset =
                  s.toFinset.filter fun p => p.2 ∉ setup.N.outArcs v := by
                ext p
                simp only [restL, List.mem_toFinset, List.mem_filter, Finset.mem_filter,
                  Bool.not_eq_true', hN, Bool.eq_false_iff, ne_eq, List.contains_iff_mem,
                  mem_outArcsList]
              have hXarcsL_fin : XarcsL.toFinset =
                  (s.toFinset.filter fun p => p.2 ∈ setup.N.outArcs v).image Prod.fst := by
                ext a; simp only [XarcsL, ← hXl_fin, List.mem_toFinset, List.mem_map,
                  Finset.mem_image]
              have hXempty : Xl.isEmpty = true ↔
                  (s.toFinset.filter fun p => p.2 ∈ setup.N.outArcs v) = ∅ := by
                rw [← hXl_fin, List.isEmpty_iff, List.toFinset_eq_empty_iff]
              have hcan_of_valid : ∀ raw : ListSig,
                  IsValidSigGraph setup.N setup.T (gwSet setup.N setup.Gamma v) raw.toFinset →
                  (canonSig inst.tree inst.net raw).toFinset = raw.toFinset := fun raw hvr => by
                obtain ⟨hs1, hf1⟩ := isValidSigGraph_func hT_ot hvr
                exact canonSig_toFinset_of_func
                  (fun p hp => by
                    have hp' := hs1 p (List.mem_toFinset.mpr hp)
                    exact ⟨mem_distinctArcs.mpr (hT ▸ hp'.1), mem_distinctArcs.mpr (hN ▸ hp'.2)⟩)
                  (fun a b₁ b₂ ha1 ha2 => hf1 a b₁ b₂
                    (List.mem_toFinset.mpr ha1) (List.mem_toFinset.mpr ha2))
              rw [populateOneList_eq_ite]
              dsimp only
              change (∃ l ∈ if Xl.isEmpty = true then [canonSig inst.tree inst.net s] else
                (if inst.tree.distinctVertices.any fun x =>
                    XarcsL.all fun a => (outArcsList inst.tree x).contains a
                  then (inArcsList inst.net v).map fun e =>
                    canonSig inst.tree inst.net (restL ++ XarcsL.map fun a => (a, e))
                  else []) ++
                ((distinctArcs inst.tree).filter fun xy =>
                  (XarcsL.all fun a => (outArcsList inst.tree xy.2).contains a) &&
                    ((outArcsList inst.tree xy.2).all fun a => XarcsL.contains a)).flatMap
                  fun xy => (inArcsList inst.net v).map fun e =>
                    canonSig inst.tree inst.net ((xy, e) :: restL), l.toFinset = τ') ↔ _
              by_cases hXe : Xl.isEmpty = true
              · have hXe' := hXempty.mp hXe
                simp only [hXe, ↓reduceIte, hXe', List.mem_singleton, exists_eq_left,
                  Finset.mem_singleton]
                have hv0 :
                    IsValidSigGraph setup.N setup.T (gwSet setup.N setup.Gamma v) s.toFinset :=
                  hpop_of s.toFinset (by dsimp only; simp only [hXe', ↓reduceIte,
                    Finset.mem_singleton])
                rw [hcan_of_valid s hv0, eq_comm]
              · have hXe' : (s.toFinset.filter fun p => p.2 ∈ setup.N.outArcs v) ≠ ∅ :=
                  fun h => hXe (hXempty.mpr h)
                simp only [hXe, ↓reduceIte, hXe', Finset.mem_union]
                have helong_cond : (inst.tree.distinctVertices.any fun x =>
                    XarcsL.all fun a => (outArcsList inst.tree x).contains a) = true ↔
                    (setup.T.verts.filter fun x =>
                      (s.toFinset.filter fun p => p.2 ∈ setup.N.outArcs v).image Prod.fst ⊆
                        setup.T.outArcs x).Nonempty := by
                  simp only [List.any_eq_true, List.all_eq_true, List.contains_iff_mem,
                    Graph.mem_distinctVertices, ← mem_graphToFinDigraph_verts, ← hT,
                    mem_outArcsList, Finset.Nonempty, Finset.mem_filter, Finset.subset_iff,
                    ← hXarcsL_fin, List.mem_toFinset]
                have hen_cond : ∀ xy : ℕ × ℕ,
                    ((XarcsL.all fun a => (outArcsList inst.tree xy.2).contains a) &&
                      ((outArcsList inst.tree xy.2).all fun a => XarcsL.contains a)) = true ↔
                    (s.toFinset.filter fun p => p.2 ∈ setup.N.outArcs v).image Prod.fst =
                      setup.T.outArcs xy.2 := fun xy => by
                  rw [← hXarcsL_fin, Bool.and_eq_true, List.all_eq_true, List.all_eq_true,
                    Finset.ext_iff]
                  simp only [List.contains_iff_mem, mem_outArcsList, ← hT, List.mem_toFinset]
                  exact ⟨fun ⟨h1, h2⟩ a => ⟨h1 a, h2 a⟩, fun h => ⟨fun a ha => (h a).mp ha,
                    fun a ha => (h a).mpr ha⟩⟩
                have hraw_el_fin : ∀ e, (restL ++ XarcsL.map fun a => (a, e)).toFinset =
                    (s.toFinset.filter fun p => p.2 ∉ setup.N.outArcs v) ∪
                      ((s.toFinset.filter fun p => p.2 ∈ setup.N.outArcs v).image Prod.fst).image
                        fun a => (a, e) := fun e => by
                  rw [List.toFinset_append, hrestL_fin, ← hXarcsL_fin]
                  congr 1; ext p; simp [List.mem_map, Finset.mem_image]
                have hraw_en_fin : ∀ xy e, ((xy, e) :: restL).toFinset =
                    insert (xy, e) (s.toFinset.filter fun p => p.2 ∉ setup.N.outArcs v) :=
                  fun xy e => by rw [List.toFinset_cons, hrestL_fin]
                constructor
                · rintro ⟨l, hl, rfl⟩
                  rcases List.mem_append.mp hl with hel | hen
                  · by_cases hc : (inst.tree.distinctVertices.any fun x =>
                        XarcsL.all fun a => (outArcsList inst.tree x).contains a) = true
                    · simp only [hc, ↓reduceIte] at hel
                      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hel
                      obtain ⟨x, hx⟩ := helong_cond.mp hc
                      have hmem0 : (restL ++ XarcsL.map fun a => (a, e)).toFinset ∈
                          (setup.T.verts.filter fun x =>
                            ((s.toFinset.filter fun p => p.2 ∈ setup.N.outArcs v).image Prod.fst) ⊆
                              setup.T.outArcs x).biUnion fun _ =>
                            (setup.N.inArcs v).image fun e' =>
                              (s.toFinset.filter fun p => p.2 ∉ setup.N.outArcs v) ∪
                                ((s.toFinset.filter fun p => p.2 ∈ setup.N.outArcs v).image
                                  Prod.fst).image fun a => (a, e') := by
                        rw [Finset.mem_biUnion]
                        exact ⟨x, hx, Finset.mem_image.mpr
                          ⟨e, hN ▸ mem_inArcsList.mp he, (hraw_el_fin e).symm⟩⟩
                      have hv0 := hpop_of (restL ++ XarcsL.map fun a => (a, e)).toFinset (by
                        dsimp only; simp only [hXe', ↓reduceIte, Finset.mem_union]
                        exact Or.inl hmem0)
                      rw [hcan_of_valid _ hv0]; exact Or.inl hmem0
                    · simp only [hc] at hel; simp at hel
                  · obtain ⟨xy, hxy, hl2⟩ := List.mem_flatMap.mp hen
                    obtain ⟨hxyT, hxyC⟩ := List.mem_filter.mp hxy
                    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl2
                    have hmem0 : ((xy, e) :: restL).toFinset ∈
                        (setup.T.arcs.filter fun xy' =>
                          ((s.toFinset.filter fun p => p.2 ∈ setup.N.outArcs v).image Prod.fst) =
                            setup.T.outArcs xy'.2).biUnion fun xy' =>
                          (setup.N.inArcs v).image fun e' =>
                            insert (xy', e')
                              (s.toFinset.filter fun p => p.2 ∉ setup.N.outArcs v) :=
                      Finset.mem_biUnion.mpr ⟨xy, Finset.mem_filter.mpr
                        ⟨hT ▸ mem_distinctArcs.mp hxyT, (hen_cond xy).mp hxyC⟩,
                        Finset.mem_image.mpr
                          ⟨e, hN ▸ mem_inArcsList.mp he, (hraw_en_fin xy e).symm⟩⟩
                    have hv0 := hpop_of ((xy, e) :: restL).toFinset (by
                      dsimp only; simp only [hXe', ↓reduceIte, Finset.mem_union]
                      exact Or.inr hmem0)
                    rw [hcan_of_valid _ hv0]; exact Or.inr hmem0
                · rintro (hel | hen)
                  · obtain ⟨x, hx, h2⟩ := Finset.mem_biUnion.mp hel
                    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
                    have hc := helong_cond.mpr ⟨x, hx⟩
                    have hv0 := hpop_of _ (by
                      dsimp only; simp only [hXe', ↓reduceIte, Finset.mem_union]
                      exact Or.inl hel)
                    rw [← hraw_el_fin e] at hv0 ⊢
                    refine ⟨canonSig inst.tree inst.net (restL ++ XarcsL.map fun a => (a, e)),
                      List.mem_append_left _ ?_, hcan_of_valid _ hv0⟩
                    simp only [hc, ↓reduceIte]
                    exact List.mem_map.mpr ⟨e, mem_inArcsList.mpr (hN ▸ he), rfl⟩
                  · obtain ⟨xy, hxy, h2⟩ := Finset.mem_biUnion.mp hen
                    obtain ⟨hxyT, hxyEq⟩ := Finset.mem_filter.mp hxy
                    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
                    have hv0 := hpop_of _ (by
                      dsimp only; simp only [hXe', ↓reduceIte, Finset.mem_union]
                      exact Or.inr hen)
                    rw [← hraw_en_fin xy e] at hv0 ⊢
                    refine ⟨canonSig inst.tree inst.net ((xy, e) :: restL),
                      List.mem_append_right _ ?_, hcan_of_valid _ hv0⟩
                    refine List.mem_flatMap.mpr ⟨xy, List.mem_filter.mpr
                      ⟨mem_distinctArcs.mpr (hT ▸ hxyT), (hen_cond xy).mpr hxyEq⟩,
                      List.mem_map.mpr ⟨e, mem_inArcsList.mpr (hN ▸ he), rfl⟩⟩
            rw [populateGWS_eq_biUnion]
            rw [Finset.mem_biUnion]
            constructor
            · rintro ⟨l, hl, rfl⟩
              obtain ⟨s, hs, hl1⟩ := List.mem_flatMap.mp hl
              exact ⟨s.toFinset, List.mem_toFinset.mpr (List.mem_map_of_mem hs),
                (hone s hs l.toFinset).mp ⟨l, hl1, rfl⟩⟩
            · rintro ⟨σs, hσs, hτ⟩
              obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hσs)
              obtain ⟨l, hl1, rfl⟩ := (hone s hs τ).mpr hτ
              exact ⟨l, List.mem_flatMap.mpr ⟨s, hs, hl1⟩, rfl⟩
          have hgw_le : (gwSet setup.N setup.Gamma v).card ≤ scanwidthOf setup.N setup.Gamma + 1 :=
            (card_gwSet_le_scanwidthOf hvΓ).trans (Nat.le_succ _)
          have hpop_eq_raw : populateGWSList inst.net inst.tree pad v hwsL =
              rawP.eraseDupsBy fun a b => decide (a = b) := by
            rw [populateGWSList_eq_take]
            exact take_eq_self_of_canon_subset_valid setup
              (List.nodup_eraseDupsBy_eq _)
              (fun l hl => hrawP_canon l (List.mem_eraseDupsBy_eq.mp hl))
              (fun l hl => (hpop_iff l.toFinset).mp
                ((hrawP_mem l.toFinset).mp ⟨l, List.mem_eraseDupsBy_eq.mp hl, rfl⟩))
              ((hmono_bound _ _ hgw_le).trans hpad)
          rw [hpop_eq_raw]
          rw [← hpop_iff σ, ← hrawP_mem σ]
          simp only [List.mem_eraseDupsBy_eq]
    · -- Completeness / progress by subtree size.
      intro v hvΓ hv_ne hsub_le
      by_cases halready : hasKey tbl v = true
      · rw [hasKey_iff_mem_fst] at halready ⊢
        change v ∈ (dpRound inst pad tbl).map Prod.fst
        rw [dpRound_eq_append]; dsimp only; rw [List.map_append]
        exact List.mem_append_left _ halready
      · have hnot : hasKey tbl v = false := Bool.eq_false_iff.mpr halready
        have hch_all : ∀ q ∈ outNeighborsList inst.treeExt v, hasKey tbl q = true := by
          intro q hq
          have hvq : (v, q) ∈ setup.Gamma.arcs :=
            mem_outNeighbors.mp (hG ▸ mem_outNeighborsList.mp hq)
          have hr0 : setup.Gamma.inDeg rΓ = 0 := setup.Gamma.inDeg_root hΓ.isOutTree.isRooted
          have hq_ne : q ≠ rΓ := fun hr => (inDeg_eq_zero_iff.mp hr0) v (hr ▸ hvq)
          have hlt : (setup.Gamma.subtree q).verts.card < (setup.Gamma.subtree v).verts.card := by
            refine Finset.card_lt_card ⟨fun w hw =>
              mem_subtree_verts.mpr (reaches_trans (reaches_of_arc hvq) (mem_subtree_verts.mp hw)),
              ?_⟩
            intro hsub
            have hv_in_q : setup.Gamma.Reaches q v :=
              mem_subtree_verts.mp (hsub (mem_subtree_verts.mpr (reaches_refl hvΓ)))
            exact hΓ.isOutTree.isDAG.not_reaches_of_strictReaches (strictReaches_of_arc hvq) hv_in_q
          exact ih_prog q (setup.Gamma.snd_mem_verts hvq) hq_ne (by omega)
        rw [hasKey_iff_mem_fst]
        change v ∈ (dpRound inst pad tbl).map Prod.fst
        rw [dpRound_eq_append]; dsimp only; rw [List.map_append]
        refine List.mem_append_right _
          (List.mem_map.mpr ⟨(v, _), List.mem_map.mpr ⟨v, ?_, rfl⟩, rfl⟩)
        rw [List.mem_filter, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          Bool.not_eq_true', beq_eq_false_iff_ne, List.all_eq_true]
        exact ⟨Graph.mem_distinctVertices.mpr (mem_graphToFinDigraph_verts.mp (hG ▸ hvΓ)),
          ⟨hrΓ_eq.symm ▸ hv_ne, hnot⟩, hch_all⟩

theorem solveSTCPad_eq_true_iff (inst : BinNetInstance) :
    inst ∈ BinNetSoftTreeContainment ↔ solveSTCPad (inst, 2 ^ binNetParam inst) = true := by
  rw [solveSTCPad_eq_and]
  dsimp only
  rw [Bool.and_eq_true, checkAssumption1Bool_eq_true_iff]
  constructor
  · rintro ⟨hVN, hVT, hVG, setup, hN, hT, hG, hsd⟩
    refine ⟨⟨hVN, hVT, hVG, setup, hN, hT, hG⟩, ?_⟩
    have hpad : (4 * (scanwidthOf setup.N setup.Gamma + 1)) ^
        (setup.T.maxOutDeg * (scanwidthOf setup.N setup.Gamma + 1)) ≤ 2 ^ binNetParam inst := by
      rw [binNetParam_eq_mul, ← hN, ← hT, ← hG]
      exact dp_table_bound_le_two_pow_param _ _
    have hsol := (solveSTC_eq_true_iff setup).mpr hsd
    rw [solveSTC_eq_decide] at hsol
    rw [decide_eq_true_iff] at hsol
    obtain ⟨v, hv_top, σ, hσ_mem, hσ_fst⟩ := hsol
    have hΓ := setup.Gamma_canon.isTreeExtension
    obtain ⟨e, he_top, rfl⟩ := Finset.mem_image.mp hv_top
    obtain ⟨heN, he1_in0⟩ := Finset.mem_filter.mp he_top
    have hvΓ : e.2 ∈ setup.Gamma.verts := hΓ.verts_eq ▸ setup.N.snd_mem_verts heN
    have hv_ne : e.2 ≠ setup.Gamma.root hΓ.isOutTree.isRooted := fun hr => by
      have hst := hΓ.arc_strictReaches e heN
      rw [hr] at hst
      exact hΓ.isOutTree.isDAG.not_reaches_of_strictReaches hst
        (hΓ.isOutTree.isDAG.root_reaches hΓ.isOutTree.isRooted hst.reaches.src_mem)
    have hlen_eq : inst.treeExt.distinctVertices.length = setup.Gamma.verts.card := by
      rw [← List.toFinset_card_of_nodup inst.treeExt.nodup_distinctVertices, hG]
      congr 1; ext u
      rw [List.mem_toFinset, Graph.mem_distinctVertices, mem_graphToFinDigraph_verts]
    have hsub_le : (setup.Gamma.subtree e.2).verts.card ≤ inst.treeExt.distinctVertices.length := by
      rw [hlen_eq]
      exact Finset.card_le_card fun _ hw => (mem_subtree_verts.mp hw).tgt_mem
    obtain ⟨hsound, hprog⟩ :=
      dp_round_correct inst setup hN hT hG hpad inst.treeExt.distinctVertices.length
    have hvalid_tbl : ValidDPState inst (2 ^ binNetParam inst)
        (dpTable inst (2 ^ binNetParam inst)) := by
      rw [dpTable_eq_iterate]
      induction inst.treeExt.distinctVertices.length with
      | zero => exact validDPState_nil _ _
      | succ j ih => rw [Function.iterate_succ_apply']; exact validDPState_dpRound ih
    have hk := hprog e.2 hvΓ hv_ne hsub_le
    obtain ⟨⟨v', gws⟩, hmem_kv, hv'⟩ := List.mem_map.mp ((hasKey_iff_mem_fst _ e.2).mp hk)
    dsimp only at hv'
    subst v'
    have hval_σ := (mem_computeGWS_iff setup setup.Gamma.verts.card e.2 hvΓ hv_ne
      (hlen_eq ▸ hsub_le) σ).mp hσ_mem
    obtain ⟨l, hl_mem, hl_fin⟩ := (hsound e.2 gws hmem_kv).2.2 σ |>.mpr hval_σ
    rw [List.any_eq_true]
    refine ⟨e.2, List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨mem_distinctArcs.mpr (hN ▸ heN),
      List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp
        (by rw [length_inNeighborsList, ← hN]; exact he1_in0))⟩, rfl⟩, ?_⟩
    rw [lookupGWS_of_mem_nodup hvalid_tbl.nodup_keys hmem_kv, List.any_eq_true]
    refine ⟨l, hl_mem, ?_⟩
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    have hdom : ∀ a, a ∈ l.map Prod.fst ↔ a ∈ setup.T.arcs.filter fun b => setup.T.inDeg b.1 = 0 :=
      fun a => by
        rw [← hσ_fst, ← hl_fin, Finset.mem_image, List.mem_map]
        simp only [List.mem_toFinset]
    have htopT : ∀ a, a ∈ (distinctArcs inst.tree).filter
        (fun b => (inNeighborsList inst.tree b.1).isEmpty) ↔
        a ∈ setup.T.arcs.filter fun b => setup.T.inDeg b.1 = 0 := fun a => by
      simp only [List.mem_filter, mem_distinctArcs, ← hT, List.isEmpty_iff,
        ← List.length_eq_zero_iff, length_inNeighborsList, Finset.mem_filter]
    exact ⟨fun a ha => List.contains_iff_mem.mpr ((htopT a).mpr ((hdom a).mp ha)),
      fun a ha => List.contains_iff_mem.mpr ((hdom a).mpr ((htopT a).mp ha))⟩
  · rintro ⟨⟨hVN, hVT, hVG, setup, hN, hT, hG⟩, hany⟩
    refine ⟨hVN, hVT, hVG, setup, hN, hT, hG, ?_⟩
    rw [← solveSTC_eq_true_iff setup]
    rw [solveSTC_eq_decide]
    rw [decide_eq_true_iff]
    rw [List.any_eq_true] at hany
    obtain ⟨v, hv_top, hany2⟩ := hany
    obtain ⟨e, he_f, rfl⟩ := List.mem_map.mp hv_top
    obtain ⟨heN, hin0⟩ := List.mem_filter.mp he_f
    rw [List.any_eq_true] at hany2
    obtain ⟨l, hl_mem, hmatch⟩ := hany2
    have hpad : (4 * (scanwidthOf setup.N setup.Gamma + 1)) ^
        (setup.T.maxOutDeg * (scanwidthOf setup.N setup.Gamma + 1)) ≤ 2 ^ binNetParam inst := by
      rw [binNetParam_eq_mul, ← hN, ← hT, ← hG]
      exact dp_table_bound_le_two_pow_param _ _
    obtain ⟨hsound, _⟩ :=
      dp_round_correct inst setup hN hT hG hpad inst.treeExt.distinctVertices.length
    have hvalid_tbl : ValidDPState inst (2 ^ binNetParam inst)
        (dpTable inst (2 ^ binNetParam inst)) := by
      rw [dpTable_eq_iterate]
      induction inst.treeExt.distinctVertices.length with
      | zero => exact validDPState_nil _ _
      | succ j ih => rw [Function.iterate_succ_apply']; exact validDPState_dpRound ih
    have hv_in : e.2 ∈ (dpTable inst (2 ^ binNetParam inst)).map Prod.fst := by
      by_contra hno
      have hnone : (dpTable inst (2 ^ binNetParam inst)).find? (fun kv => kv.1 == e.2) = none :=
        List.find?_eq_none.mpr fun kv hkv heq =>
          hno (List.mem_map.mpr ⟨kv, hkv, beq_iff_eq.mp heq⟩)
      simp [lookupGWS_eq_elim, hnone] at hl_mem
    obtain ⟨⟨v', gws⟩, hmem_kv, hv'⟩ := List.mem_map.mp hv_in
    dsimp only at hv'
    subst v'
    rw [lookupGWS_of_mem_nodup hvalid_tbl.nodup_keys hmem_kv] at hl_mem
    obtain ⟨hvΓ, hv_ne, hiff⟩ := hsound e.2 gws hmem_kv
    have hval_l := (hiff l.toFinset).mp ⟨l, hl_mem, rfl⟩
    have hsub_le : (setup.Gamma.subtree e.2).verts.card ≤ setup.Gamma.verts.card :=
      Finset.card_le_card fun _ hw => (mem_subtree_verts.mp hw).tgt_mem
    refine ⟨e.2, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨hN ▸ mem_distinctArcs.mp heN, ?_⟩,
        rfl⟩, l.toFinset,
      (mem_computeGWS_iff setup setup.Gamma.verts.card e.2 hvΓ hv_ne hsub_le l.toFinset).mpr hval_l,
      ?_⟩
    · rw [hN, ← length_inNeighborsList, List.length_eq_zero_iff, ← List.isEmpty_iff]; exact hin0
    · rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hmatch
      ext a
      simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_filter]
      have htopT : ∀ b, b ∈ (distinctArcs inst.tree).filter
          (fun c => (inNeighborsList inst.tree c.1).isEmpty) ↔
          b ∈ setup.T.arcs ∧ setup.T.inDeg b.1 = 0 := fun b => by
        simp only [List.mem_filter, mem_distinctArcs, ← hT, List.isEmpty_iff,
          ← List.length_eq_zero_iff, length_inNeighborsList]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact (htopT p.1).mp (List.contains_iff_mem.mp (hmatch.1 p.1 (List.mem_map_of_mem hp)))
      · intro ha
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp
          (List.contains_iff_mem.mp (hmatch.2 a ((htopT a).mpr ha)))
        exact ⟨p, hp, rfl⟩

/-! ### Proposition 1 (`prop:stc`, `main.tex:938-942`) on Multi-Tape Turing Machines -/

/-- **Proposition 1 (`prop:stc`, `main.tex:938-942`) — Exponential-Time Bound**:
On multi-tape Turing machines, `BinNetSoftTreeContainment` is decidable in time
`2 ^ (δ * Δ⁺(T) * (sw(Γ) + 1) * (⌊log₂(4 * sw(Γ) + 4)⌋ + 1))` times a polynomial in the encoded
instance length, for a universal constant `δ`. -/
theorem BinNetSoftTreeContainment_decidableInExpTime :
    ∃ δ : ℝ, DecidableInExpTime BinNetSoftTreeContainment encBinNetInstance binNetParam δ :=
  DecidableInExpTime.of_computableInPolyTime_pad
    computableInPolyTime_solveSTCPad
    computableInPolyTime_binNetParam
    (fun _ => le_rfl)
    solveSTCPad_eq_true_iff

/-- **Proposition 1 (`prop:stc`, `main.tex:938-942`) — Fixed-Parameter Tractability**:
`BinNetSoftTreeContainment` is fixed-parameter tractable in `binNetParam`. -/
theorem BinNetSoftTreeContainment_mem_FPT :
    BinNetSoftTreeContainment ∈ FPT encBinNetInstance binNetParam :=
  BinNetSoftTreeContainment_decidableInExpTime.elim fun _ => DecidableInExpTime.mem_FPT

end Papers.arxiv_2511_20771
