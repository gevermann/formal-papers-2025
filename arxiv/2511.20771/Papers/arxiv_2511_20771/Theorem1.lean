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

public import Papers.arxiv_2511_20771.ListDPCorrect
public import Papers.arxiv_2511_20771.PolyReducePrune

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Tactic.Linarith

/-!
# Problem 1 and Theorem 1 (`prob:stc`, `thm:stc`) on Multi-Tape Turing Machines

This module completes the formalization of **Problem 1 (`prob:stc`, `main.tex:299-303`)** and
**Theorem 1 (`thm:stc`, `main.tex:1076-1101`)**:

* **Stage 4 (`addRootGraph`)** and **Stage 5 (`canonicalizeGraph`)**: executable root attachment
  and canonicalization of a tree extension in polynomial time.
* `STCInstance`, `encSTCInstance`, `SoftTreeContainment`, `stcParam`: encoded instances of
  **Problem 1 (`prob:stc`)** and the exponent parameter
  `Δ⁺(T) * (k + 1) * (⌊log₂(k + 2)⌋ + 1)` with `k = sw_N(Γ) + Δ⁺(N)`.
* `reduceSTC`: end-to-end 5-stage polynomial-time reduction from `STCInstance` to
  `BinNetInstance`, preserving membership and satisfying
  `binNetParam (reduceSTC inst) ≤ 8 * stcParam inst`.
* `SoftTreeContainment_decidableInExpTime` and `SoftTreeContainment_mem_FPT`: multi-tape
  Turing-machine exponential-time and FPT bounds for **Theorem 1 (`thm:stc`)**.
* `theorem_1_stc`: abstract `FinDigraph V` summary theorem combining `exists_binNetSetup_of_network`
  with the DP table bound.
-/

public section

namespace Papers.arxiv_2511_20771

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime FinDigraph

/-! ### Stage 4: Executable Root Attachment (`addRootGraph`) -/

/-- Attach a fresh root `ρ` above `rootList G` in `G` (matching `FinDigraph.addRoot`). -/
def addRootGraph (G : Graph) (ρ : ℕ) : Graph :=
  { vertices := ρ :: G.distinctVertices
    edges := (ρ, rootList G) :: distinctArcs G }

private theorem computableInPolyTime_addRootGraph :
    ComputableInPolyTime (fun p : Graph × ℕ => addRootGraph p.1 p.2)
      (encPair encGraph encNat) encGraph := by
  unfold addRootGraph
  let encP := encPair encGraph encNat
  let encArc := encPair encNat encNat
  have hG : ComputableInPolyTime (fun p : Graph × ℕ => p.1) encP encGraph := fst _ _
  have hρ : ComputableInPolyTime (fun p : Graph × ℕ => p.2) encP encNat := snd _ _
  have hv : ComputableInPolyTime (fun p : Graph × ℕ => p.2 :: p.1.distinctVertices)
      encP (encList encNat) := by
    simpa only [Function.comp_def] using
      (cons encNat).comp (hρ.prod (Graph.computableInPolyTime_distinctVertices.comp hG))
  have he : ComputableInPolyTime (fun p : Graph × ℕ => (p.2, rootList p.1) :: distinctArcs p.1)
      encP (encList encArc) := by
    simpa only [Function.comp_def] using
      (cons encArc).comp ((hρ.prod (computableInPolyTime_rootList.comp hG)).prod
        (computableInPolyTime_distinctArcs.comp hG))
  exact encGraph_mk_polyTime hv he

theorem addRootGraph_spec {G : Graph} (hR : (graphToFinDigraph G).IsRooted) {ρ : ℕ}
    (hρ : ρ ∉ (graphToFinDigraph G).verts) :
    IsValidDigraph (addRootGraph G ρ) ∧
    graphToFinDigraph (addRootGraph G ρ) = (graphToFinDigraph G).addRoot ρ hρ hR := by
  set D := graphToFinDigraph G
  have hr : rootList G = D.root hR := rootList_eq_root hR
  have hval : IsValidDigraph (addRootGraph G ρ) := by
    intro e he
    simp only [addRootGraph, hr, List.mem_cons] at he ⊢
    rcases he with rfl | heA
    · exact ⟨Or.inl rfl,
        Or.inr (Graph.mem_distinctVertices.mpr
          (mem_graphToFinDigraph_verts.mp (D.root_mem_verts hR))),
        fun h => hρ (by dsimp only at h; exact h ▸ D.root_mem_verts hR)⟩
    · have hA := mem_distinctArcs.mp heA
      exact ⟨Or.inr (Graph.mem_distinctVertices.mpr
          (mem_graphToFinDigraph_verts.mp (D.fst_mem_verts hA))),
        Or.inr (Graph.mem_distinctVertices.mpr
          (mem_graphToFinDigraph_verts.mp (D.snd_mem_verts hA))),
        D.loopless hA⟩
  refine ⟨hval, FinDigraph.ext ?_ ?_⟩
  · ext z
    rw [mem_graphToFinDigraph_verts, addRoot_verts]
    simp only [addRootGraph, List.mem_cons, Graph.mem_distinctVertices,
      ← mem_graphToFinDigraph_verts, Finset.mem_insert]
  · ext e
    rw [mem_graphToFinDigraph_arcs_of_valid hval, addRoot_arcs]
    simp only [addRootGraph, D, hr, List.mem_cons, mem_distinctArcs, Finset.mem_insert]

/-! ### Stage 5: Executable Tree-Extension Canonicalization (`canonicalizeGraph`) -/

/-- Lowest strict ancestor `u` of `w` in `Γ` weakly connected to `w` in `N[V(Γ_u)]`. -/
def canonParent (N Γ : Graph) (w : ℕ) : ℕ :=
  let S := Γ.distinctVertices.filter fun u =>
    reachesBool Γ u w && !(u == w) && (undirReachList N (reachList Γ u) u).contains w
  (S.find? fun u => !(S.any fun v => reachesBool Γ u v && !(u == v))).getD 0

/-- Stage 5: canonicalize tree extension `Γ` of rooted DAG `N` in polynomial time. -/
def canonicalizeGraph (N Γ : Graph) : Graph :=
  let r := rootList Γ
  { vertices := Γ.distinctVertices
    edges := (Γ.distinctVertices.filter fun w => !(w == r)).map fun w => (canonParent N Γ w, w) }

private theorem computableInPolyTime_canonParent :
    ComputableInPolyTime (fun p : (Graph × Graph) × ℕ => canonParent p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encGraph) encNat) encNat := by
  unfold canonParent
  let encP := encPair (encPair encGraph encGraph) encNat
  let encQ := encPair encP encNat
  let encR := encPair encQ encNat
  have hN : ComputableInPolyTime (fun p : (Graph × Graph) × ℕ => p.1.1) encP encGraph :=
    (fst _ _).comp (fst _ _)
  have hΓ : ComputableInPolyTime (fun p : (Graph × Graph) × ℕ => p.1.2) encP encGraph :=
    (snd _ _).comp (fst _ _)
  have hw : ComputableInPolyTime (fun p : (Graph × Graph) × ℕ => p.2) encP encNat := snd _ _
  have hS : ComputableInPolyTime (fun p : (Graph × Graph) × ℕ =>
      p.1.2.distinctVertices.filter fun u =>
        reachesBool p.1.2 u p.2 && !(u == p.2) &&
          (undirReachList p.1.1 (reachList p.1.2 u) u).contains p.2) encP (encList encNat) := by
    refine filterWithInput (Graph.computableInPolyTime_distinctVertices.comp hΓ) ?_
    have hNq : ComputableInPolyTime (fun q : ((Graph × Graph) × ℕ) × ℕ => q.1.1.1) encQ encGraph :=
      hN.comp (fst encP encNat)
    have hΓq : ComputableInPolyTime (fun q : ((Graph × Graph) × ℕ) × ℕ => q.1.1.2) encQ encGraph :=
      hΓ.comp (fst encP encNat)
    have hwq : ComputableInPolyTime (fun q : ((Graph × Graph) × ℕ) × ℕ => q.1.2) encQ encNat :=
      hw.comp (fst encP encNat)
    have huq : ComputableInPolyTime (fun q : ((Graph × Graph) × ℕ) × ℕ => q.2) encQ encNat :=
      snd _ _
    exact bool_and'
      (bool_and' (computableInPolyTime_reachesBool_comp hΓq huq hwq)
        (bool_not.comp (beq huq hwq)))
      (contains (computableInPolyTime_undirReachList_comp hNq
        (computableInPolyTime_reachList_comp hΓq huq) huq) hwq)
  have hfind : ComputableInPolyTime (fun p : (Graph × Graph) × ℕ =>
      let S := p.1.2.distinctVertices.filter fun u =>
        reachesBool p.1.2 u p.2 && !(u == p.2) &&
          (undirReachList p.1.1 (reachList p.1.2 u) u).contains p.2
      S.find? fun u => !(S.any fun v => reachesBool p.1.2 u v && !(u == v)))
      encP (encOption encNat) := by
    refine findWithInput hS ?_
    have hSq := hS.comp (fst encP encNat)
    have hΓr := (hΓ.comp (fst encP encNat)).comp (fst encQ encNat)
    have hur : ComputableInPolyTime (fun r : (((Graph × Graph) × ℕ) × ℕ) × ℕ => r.1.2)
        encR encNat := (snd _ _).comp (fst _ _)
    have hvr : ComputableInPolyTime (fun r : (((Graph × Graph) × ℕ) × ℕ) × ℕ => r.2) encR encNat :=
      snd _ _
    exact bool_not.comp (anyWithInput hSq
      (bool_and' (computableInPolyTime_reachesBool_comp hΓr hur hvr)
        (bool_not.comp (beq hur hvr))))
  exact optionGetDWithInput hfind (const 0)

theorem computableInPolyTime_canonicalizeGraph :
    ComputableInPolyTime (fun p : Graph × Graph => canonicalizeGraph p.1 p.2)
      (encPair encGraph encGraph) encGraph := by
  unfold canonicalizeGraph
  let encP := encPair encGraph encGraph
  let encQ := encPair encP encNat
  have hΓ : ComputableInPolyTime (fun p : Graph × Graph => p.2) encP encGraph := snd _ _
  have hr : ComputableInPolyTime (fun p : Graph × Graph => rootList p.2) encP encNat :=
    computableInPolyTime_rootList.comp hΓ
  have hnonr : ComputableInPolyTime (fun p : Graph × Graph =>
      p.2.distinctVertices.filter fun w => !(w == rootList p.2)) encP (encList encNat) :=
    filterWithInput (Graph.computableInPolyTime_distinctVertices.comp hΓ)
      (bool_not.comp (beq (snd _ _) (hr.comp (fst _ _))))
  have hedges : ComputableInPolyTime (fun p : Graph × Graph =>
      (p.2.distinctVertices.filter fun w => !(w == rootList p.2)).map fun w =>
        (canonParent p.1 p.2 w, w)) encP (encList (encPair encNat encNat)) :=
    mapWithInput hnonr (computableInPolyTime_canonParent.prod (snd _ _))
  exact encGraph_mk_polyTime (Graph.computableInPolyTime_distinctVertices.comp hΓ) hedges

private def WeaklyConnSub (D Γ : FinDigraph ℕ) (t u v : ℕ) : Prop :=
  let U := @Finset.filter _ (fun w => Γ.Reaches t w) (Classical.decPred _) Γ.verts
  Relation.ReflTransGen (fun x y => (x, y) ∈ (D.induce U).arcs ∨ (y, x) ∈ (D.induce U).arcs) u v

private theorem weaklyConnSub_mono {D Γ : FinDigraph ℕ} {t₁ t₂ u v : ℕ}
    (ht : Γ.Reaches t₁ t₂) (h : WeaklyConnSub D Γ t₂ u v) : WeaklyConnSub D Γ t₁ u v := by
  classical
  refine Relation.ReflTransGen.mono (fun x y hxy => ?_) _ _ h
  have hsub : (D.induce (Γ.verts.filter fun w => Γ.Reaches t₂ w)).arcs ⊆
      (D.induce (Γ.verts.filter fun w => Γ.Reaches t₁ w)).arcs := by
    intro e he
    simp only [induce, Finset.mem_filter] at he ⊢
    exact ⟨he.1, ⟨he.2.1.1, reaches_trans ht he.2.1.2⟩, ⟨he.2.2.1, reaches_trans ht he.2.2.2⟩⟩
  exact hxy.imp (fun h1 => hsub h1) (fun h2 => hsub h2)

private theorem reflTransGen_symm_nat {R : ℕ → ℕ → Prop} (hR : ∀ {x y}, R x y → R y x)
    {a b : ℕ} (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (hR hstep) ih

theorem canonicalizeGraph_spec {N Γ : Graph}
    (hD : (graphToFinDigraph N).IsDAG) (hR : (graphToFinDigraph N).IsRooted)
    (hTE : IsTreeExtension (graphToFinDigraph N) (graphToFinDigraph Γ)) :
    let Γ' := canonicalizeGraph N Γ
    IsValidDigraph Γ' ∧
    IsCanonicalTreeExtension (graphToFinDigraph N) (graphToFinDigraph Γ') ∧
    scanwidthOf (graphToFinDigraph N) (graphToFinDigraph Γ') ≤
      scanwidthOf (graphToFinDigraph N) (graphToFinDigraph Γ) := by
  classical
  dsimp only
  set D := graphToFinDigraph N
  set G := graphToFinDigraph Γ
  set r := D.root hR
  have hrG : G.root hTE.isOutTree.isRooted = r := hTE.root_eq hD hR
  have hrL : rootList Γ = r := (rootList_eq_root hTE.isOutTree.isRooted).trans hrG
  let S : ℕ → Finset ℕ := fun w =>
    G.verts.filter fun u => G.StrictReaches u w ∧ WeaklyConnSub D G u u w
  have hS_list : ∀ w ∈ G.verts, ∀ u,
      u ∈ (Γ.distinctVertices.filter fun u =>
        reachesBool Γ u w && !(u == w) && (undirReachList N (reachList Γ u) u).contains w) ↔
      u ∈ S w := by
    intro w hw u
    have hreach_fin : (reachList Γ u).toFinset = G.verts.filter fun z => G.Reaches u z := by
      ext z
      simp only [List.mem_toFinset, mem_reachList, Finset.mem_filter]
      exact ⟨fun h => ⟨h.tgt_mem, h⟩, fun h => h.2⟩
    dsimp only [S]
    rw [Finset.mem_filter]
    simp only [List.mem_filter, Graph.mem_distinctVertices, ← mem_graphToFinDigraph_verts,
      Bool.and_eq_true, reachesBool_eq_true_iff, Bool.not_eq_true', beq_eq_false_iff_ne,
      List.contains_iff_mem, mem_undirReachList, hreach_fin, WeaklyConnSub]
    constructor
    · rintro ⟨hu, ⟨h1, h2⟩, _, _, hwc⟩; exact ⟨hu, ⟨h1, h2⟩, hwc⟩
    · rintro ⟨hu, ⟨h1, h2⟩, hwc⟩
      refine ⟨hu, ⟨h1, h2⟩, ?_, ?_, hwc⟩
      · simp only [induce, Finset.mem_inter, Finset.mem_filter]
        exact ⟨hTE.verts_eq ▸ hu, hu, reaches_refl hu⟩
      · simp only [induce, Finset.mem_inter, Finset.mem_filter]
        exact ⟨hTE.verts_eq ▸ hw, hw, h1⟩
  have hS_nonempty : ∀ w ∈ G.verts, w ≠ r → (S w).Nonempty := by
    intro w hw hne
    refine ⟨r, Finset.mem_filter.mpr ⟨hrG ▸ G.root_mem_verts hTE.isOutTree.isRooted, ?_, ?_⟩⟩
    · exact ⟨hrG ▸ hTE.isOutTree.isDAG.root_reaches hTE.isOutTree.isRooted hw, Ne.symm hne⟩
    · have hU : (G.verts.filter fun z => G.Reaches r z) = G.verts := by
        ext z; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hz; exact hrG ▸ hTE.isOutTree.isDAG.root_reaches hTE.isOutTree.isRooted hz
      have hind : D.induce (G.verts.filter fun z => G.Reaches r z) = D := by
        rw [hU]; ext x
        · simp [induce, hTE.verts_eq]
        · simp only [induce, Finset.mem_filter, and_iff_left_iff_imp]
          intro hx
          exact ⟨hTE.verts_eq.symm ▸ D.fst_mem_verts hx, hTE.verts_eq.symm ▸ D.snd_mem_verts hx⟩
      have hwc := hD.isWeaklyConnected_of_isRooted hR
      simpa only [WeaklyConnSub, hind] using
        hwc.connected r (D.root_mem_verts hR) w (hTE.verts_eq ▸ hw)
  have hp_spec : ∀ {w}, w ∈ G.verts → w ≠ r →
      canonParent N Γ w ∈ S w ∧ ∀ t ∈ S w, G.Reaches t (canonParent N Γ w) := by
    intro w hw hne
    obtain ⟨p, hpS, hpmax⟩ := Finset.exists_max_image (S w)
      (fun t => (G.verts.filter fun z => G.StrictReaches z t).card) (hS_nonempty w hw hne)
    have hp_low : ∀ t ∈ S w, G.Reaches t p := by
      intro t htS
      have hpw := (Finset.mem_filter.mp hpS).2.1.reaches
      have htw := (Finset.mem_filter.mp htS).2.1.reaches
      rcases hTE.isOutTree.ancestors_linear htw hpw with htp | hpt
      · exact htp
      · by_cases heq : p = t
        · exact heq ▸ reaches_refl (Finset.mem_filter.mp hpS).1
        · have hlt := hTE.isOutTree.isDAG.card_ancestors_lt ⟨hpt, heq⟩
          have hle := hpmax t htS
          omega
    set SL := Γ.distinctVertices.filter fun u =>
      reachesBool Γ u w && !(u == w) && (undirReachList N (reachList Γ u) u).contains w
    have hSL_iff : ∀ u, u ∈ SL ↔ u ∈ S w := hS_list w hw
    unfold canonParent; dsimp only
    cases hf : SL.find? fun u => !(SL.any fun v => reachesBool Γ u v && !(u == v)) with
    | none =>
      exfalso
      have hfalse := List.find?_eq_none.mp hf p ((hSL_iff p).mpr hpS)
      simp only [Bool.not_eq_true', Bool.eq_false_iff, not_not, List.any_eq_true, Bool.and_eq_true,
        reachesBool_eq_true_iff] at hfalse
      obtain ⟨v, hvSL, hpv, hpv_ne⟩ := hfalse
      have hpv_ne' : p ≠ v := by simpa only [ne_eq, beq_iff_eq] using hpv_ne
      exact hTE.isOutTree.isDAG.not_reaches_of_strictReaches ⟨hpv, hpv_ne'⟩
        (hp_low v ((hSL_iff v).mp hvSL))
    | some p' =>
      simp only [Option.getD_some]
      have hp'S : p' ∈ S w := (hSL_iff p').mp (List.mem_of_find?_eq_some hf)
      have hp'_ok := List.find?_some hf
      rw [Bool.not_eq_true', List.any_eq_false] at hp'_ok
      have hpp' : G.Reaches p' p := hp_low p' hp'S
      have hp'_eq : p' = p := by
        by_contra hne'
        have hbad := hp'_ok p ((hSL_iff p).mpr hpS)
        simp only [Bool.and_eq_true, reachesBool_eq_true_iff, Bool.not_eq_true',
          beq_eq_false_iff_ne] at hbad
        exact hbad ⟨hpp', hne'⟩
      subst hp'_eq
      exact ⟨hpS, hp_low⟩
  have hp_strict : ∀ {w}, w ∈ G.verts → w ≠ r → G.StrictReaches (canonParent N Γ w) w :=
    fun hw hne => (Finset.mem_filter.mp (hp_spec hw hne).1).2.1
  have hp_wc : ∀ {w}, w ∈ G.verts → w ≠ r →
    WeaklyConnSub D G (canonParent N Γ w) (canonParent N Γ w) w :=
    fun hw hne => (Finset.mem_filter.mp (hp_spec hw hne).1).2.2
  have hval : IsValidDigraph (canonicalizeGraph N Γ) := by
    intro e he
    simp only [canonicalizeGraph, hrL, List.mem_map, List.mem_filter, Graph.mem_distinctVertices,
      Bool.not_eq_true', beq_eq_false_iff_ne] at he
    obtain ⟨w, ⟨hw, hne⟩, rfl⟩ := he
    have hwG : w ∈ G.verts := mem_graphToFinDigraph_verts.mpr hw
    have hst := hp_strict hwG hne
    exact ⟨Graph.mem_distinctVertices.mpr (mem_graphToFinDigraph_verts.mp hst.reaches.src_mem),
      Graph.mem_distinctVertices.mpr hw, hst.ne⟩
  set G' := graphToFinDigraph (canonicalizeGraph N Γ)
  have hG'_verts : G'.verts = G.verts := by
    ext z; simp [G', G, canonicalizeGraph, mem_graphToFinDigraph_verts, Graph.mem_distinctVertices]
  have harc' : ∀ {a b}, (a, b) ∈ G'.arcs ↔ b ∈ G.verts ∧ b ≠ r ∧ a = canonParent N Γ b := by
    intro a b
    rw [mem_graphToFinDigraph_arcs_of_valid hval]
    simp only [canonicalizeGraph, hrL, List.mem_map, List.mem_filter, Graph.mem_distinctVertices,
      ← mem_graphToFinDigraph_verts, Bool.not_eq_true', beq_eq_false_iff_ne, Prod.mk.injEq]
    constructor
    · rintro ⟨w, ⟨hw, hne⟩, rfl, rfl⟩; exact ⟨hw, hne, rfl⟩
    · rintro ⟨hb, hne, rfl⟩; exact ⟨b, ⟨hb, hne⟩, rfl, rfl⟩
  have hG'_path_sub : ∀ {a b}, Relation.ReflTransGen G'.toDigraph.Adj a b →
      Relation.ReflTransGen G.toDigraph.Adj a b := by
    intro a b hp
    induction hp with
    | refl => exact .refl
    | tail _ hxy ih =>
      obtain ⟨hy, hne, rfl⟩ := harc'.mp hxy
      exact ih.trans (hp_strict hy hne).reaches.path
  have hG'_trans_sub : ∀ {a b}, Relation.TransGen G'.toDigraph.Adj a b →
      Relation.TransGen G.toDigraph.Adj a b := by
    intro a b ht
    induction ht with
    | single h =>
      obtain ⟨hy, hne, rfl⟩ := harc'.mp h
      exact hTE.isOutTree.isDAG.strictReaches_iff_transGen.mp (hp_strict hy hne)
    | tail _ h ih =>
      obtain ⟨hy, hne, rfl⟩ := harc'.mp h
      exact ih.trans (hTE.isOutTree.isDAG.strictReaches_iff_transGen.mp (hp_strict hy hne))
  have hG'_sub_G : ∀ {a b}, G'.StrictReaches a b → G.StrictReaches a b := fun hab =>
    ⟨⟨hG'_verts ▸ hab.reaches.src_mem, hG'_verts ▸ hab.reaches.tgt_mem,
      hG'_path_sub hab.reaches.path⟩, hab.ne⟩
  have hG'_reaches_G : ∀ {a b}, G'.Reaches a b → G.Reaches a b := fun hab =>
    ⟨hG'_verts ▸ hab.src_mem, hG'_verts ▸ hab.tgt_mem, hG'_path_sub hab.path⟩
  have hG'_dag : G'.IsDAG :=
    ⟨hG'_verts ▸ hTE.isOutTree.isDAG.verts_nonempty,
      fun v hv => hTE.isOutTree.isDAG.acyclic v (hG'_trans_sub hv)⟩
  have hG'_outTree : G'.IsOutTree := by
    refine ⟨hG'_dag, ⟨r, ⟨hG'_verts ▸ hrG ▸ G.root_mem_verts hTE.isOutTree.isRooted, ?_⟩,
        fun u ⟨hu, hin⟩ => ?_⟩, fun u hu => ?_⟩
    · rw [inDeg_eq_zero_iff]; intro a ha; exact (harc'.mp ha).2.1 rfl
    · by_contra hne
      exact (inDeg_eq_zero_iff.mp hin) (canonParent N Γ u) (harc'.mpr ⟨hG'_verts ▸ hu, hne, rfl⟩)
    · by_cases hur : u = r
      · subst hur
        have : G'.inDeg r = 0 := by
          rw [inDeg_eq_zero_iff]; intro a ha; exact (harc'.mp ha).2.1 rfl
        omega
      · have hne : G'.inNeighbors u = {canonParent N Γ u} := by
          ext a
          rw [mem_inNeighbors, harc', Finset.mem_singleton]
          exact ⟨fun h => h.2.2, fun h => ⟨hG'_verts ▸ hu, hur, h⟩⟩
        rw [inDeg, hne, Finset.card_singleton]
  have hG'_wc : ∀ {t u}, G'.Reaches t u → WeaklyConnSub D G t t u := by
    intro t u htu
    have htu_aux : ∀ {a b}, Relation.ReflTransGen G'.toDigraph.Adj a b →
        a ∈ G.verts → WeaklyConnSub D G a a b := by
      intro a b hab
      induction hab with
      | refl => intro _; exact .refl
      | @tail x y hax hxy ih =>
        intro ha
        obtain ⟨hy, hne, rfl⟩ := harc'.mp hxy
        have h1 := ih ha
        have h2 := hp_wc hy hne
        have hax_G : G.Reaches a (canonParent N Γ y) :=
          hG'_reaches_G ⟨hG'_verts ▸ ha, hG'_verts ▸ (hp_strict hy hne).reaches.src_mem, hax⟩
        exact h1.trans (weaklyConnSub_mono hax_G h2)
    exact htu_aux htu.path (hG'_verts ▸ htu.src_mem)
  have hA_sub : ∀ e ∈ D.arcs, G'.StrictReaches e.1 e.2 := by
    intro ⟨x, y⟩ hxy
    have hGxy : G.StrictReaches x y := hTE.arc_strictReaches (x, y) hxy
    have hwalk : ∀ w ∈ G.verts, G'.Reaches w y → G.Reaches x w → G'.Reaches x w := by
      intro w hw hwy hxw
      induction w using hTE.isOutTree.isDAG.wf_strictReaches.induction with
      | h w ih =>
        by_cases hxw_eq : x = w
        · subst hxw_eq; exact reaches_refl (hG'_verts ▸ hw)
        have hw_ne_r : w ≠ r := fun hwr =>
          hTE.isOutTree.isDAG.not_reaches_of_strictReaches ⟨hxw, hxw_eq⟩
            (hwr ▸ hrG ▸ hTE.isOutTree.isDAG.root_reaches hTE.isOutTree.isRooted hxw.src_mem)
        have hxSw : x ∈ S w := by
          refine Finset.mem_filter.mpr ⟨hxw.src_mem, ⟨hxw, hxw_eq⟩, ?_⟩
          have hwy_wc : WeaklyConnSub D G w w y := hG'_wc hwy
          have hwy_x : WeaklyConnSub D G x w y := weaklyConnSub_mono hxw hwy_wc
          have hxy_edge : (x, y) ∈ (D.induce (G.verts.filter fun z => G.Reaches x z)).arcs := by
            simp only [induce, Finset.mem_filter]
            exact ⟨hxy, ⟨hxw.src_mem, reaches_refl hxw.src_mem⟩,
              ⟨hGxy.reaches.tgt_mem, hGxy.reaches⟩⟩
          have hyw_x : WeaklyConnSub D G x y w := reflTransGen_symm_nat (fun h => h.symm) hwy_x
          exact Relation.ReflTransGen.head (Or.inl hxy_edge) hyw_x
        have hx_le_pw : G.Reaches x (canonParent N Γ w) := (hp_spec hw hw_ne_r).2 x hxSw
        have hpw_arc : (canonParent N Γ w, w) ∈ G'.arcs := harc'.mpr ⟨hw, hw_ne_r, rfl⟩
        have hpw_y : G'.Reaches (canonParent N Γ w) y := reaches_trans (reaches_of_arc hpw_arc) hwy
        have hxp : G'.Reaches x (canonParent N Γ w) :=
          ih (canonParent N Γ w) (hp_strict hw hw_ne_r) (hp_strict hw hw_ne_r).reaches.src_mem
            hpw_y hx_le_pw
        exact reaches_trans hxp (reaches_of_arc hpw_arc)
    exact ⟨hwalk y hGxy.reaches.tgt_mem (reaches_refl (hG'_verts ▸ hGxy.reaches.tgt_mem))
      hGxy.reaches, hGxy.ne⟩
  have hcomp_sub : ∀ {t z}, t ∈ G.verts → WeaklyConnSub D G t t z → G'.Reaches t z := by
    intro t z ht htz
    induction htz with
    | refl => exact reaches_refl (hG'_verts ▸ ht)
    | @tail z₁ z₂ _ hstep ih =>
      rcases hstep with h1 | h2
      · have hD12 : (z₁, z₂) ∈ D.arcs := (Finset.mem_filter.mp h1).1
        exact reaches_trans ih (hA_sub _ hD12).reaches
      · have hD21 : (z₂, z₁) ∈ D.arcs := (Finset.mem_filter.mp h2).1
        have hG'21 : G'.StrictReaches z₂ z₁ := hA_sub _ hD21
        have hz2U : G.Reaches t z₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2.1).2
        rcases hG'_outTree.ancestors_linear ih hG'21.reaches with ht2 | h2t
        · exact ht2
        · by_cases heq : z₂ = t
          · subst heq; exact reaches_refl (hG'_verts ▸ ht)
          · exact absurd hz2U
              (hTE.isOutTree.isDAG.not_reaches_of_strictReaches (hG'_sub_G ⟨h2t, heq⟩))
  have hcanon : IsCanonicalTreeExtension D G' := by
    refine ⟨⟨hG'_outTree, hG'_verts.trans hTE.verts_eq, hA_sub⟩, fun t ht => ?_⟩
    have htG : t ∈ G.verts := hG'_verts ▸ ht
    refine ⟨⟨t, ?_⟩, ?_⟩
    · simp only [induce, Finset.mem_inter, Finset.mem_filter]
      exact ⟨hTE.verts_eq ▸ htG, ht, reaches_refl ht⟩
    let U' := G'.verts.filter fun w => G'.Reaches t w
    have hto_t : ∀ u, G'.Reaches t u →
        Relation.ReflTransGen
          (fun x y => (x, y) ∈ (D.induce U').arcs ∨ (y, x) ∈ (D.induce U').arcs) t u := by
      intro u htu
      have hwc := hG'_wc htu
      have hlift : ∀ {w}, WeaklyConnSub D G t t w →
          Relation.ReflTransGen
            (fun x y => (x, y) ∈ (D.induce U').arcs ∨ (y, x) ∈ (D.induce U').arcs) t w := by
        intro w htw
        induction htw with
        | refl => exact .refl
        | @tail a b hta hab ih =>
          have hta' : G'.Reaches t a := hcomp_sub htG hta
          have htb' : G'.Reaches t b := hcomp_sub htG (hta.tail hab)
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
    have htu : G'.Reaches t u := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
    have htv : G'.Reaches t v := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
    exact (reflTransGen_symm_nat (fun h => h.symm) (hto_t u htu)).trans (hto_t v htv)
  have hgw_sub : ∀ t, gwSet D G' t ⊆ gwSet D G t := by
    intro t e he
    obtain ⟨hD_e, h1, h2⟩ := mem_gwSet.mp he
    exact mem_gwSet.mpr ⟨hD_e, hG'_sub_G h1, hG'_reaches_G h2⟩
  refine ⟨hval, hcanon, ?_⟩
  rw [scanwidthOf_le_iff]
  intro t ht
  exact (Finset.card_le_card (hgw_sub t)).trans (card_gwSet_le_scanwidthOf (hG'_verts ▸ ht))

/-! ### Problem 1 (`prob:stc`, `main.tex:299-303`) and Polynomial-Time Reduction -/

/-- Encoded input `(N, T, Γ)` for **Problem 1 (`prob:stc`, `main.tex:299-303`)**. -/
@[ext]
structure STCInstance where
  /-- Encoded phylogenetic network `N`. -/
  net : Graph
  /-- Encoded phylogenetic tree `T` with `L(T) ⊆ L(N)`. -/
  tree : Graph
  /-- Encoded tree extension `Γ` of `N`. -/
  treeExt : Graph
  deriving DecidableEq, Repr

/-- Binary encoding of `STCInstance` as `(net, (tree, treeExt))`. -/
enc_structure encSTCInstance : STCInstance where
  net : encGraph, tree : encGraph, treeExt : encGraph

/-- **Problem 1 (`prob:stc`, `main.tex:299-303`)**: Soft Tree Containment given a phylogenetic
network `N`, phylogenetic tree `T` with `L(T) ⊆ L(N)`, and tree extension `Γ` of `N`. -/
@[expose] def SoftTreeContainment : Set STCInstance :=
  { inst |
    IsValidDigraph inst.net ∧ IsValidDigraph inst.tree ∧ IsValidDigraph inst.treeExt ∧
    (graphToFinDigraph inst.net).IsNetwork ∧
    (graphToFinDigraph inst.tree).IsTree ∧
    (graphToFinDigraph inst.tree).leaves ⊆ (graphToFinDigraph inst.net).leaves ∧
    IsTreeExtension (graphToFinDigraph inst.net) (graphToFinDigraph inst.treeExt) ∧
    SoftlyDisplays (graphToFinDigraph inst.net) (graphToFinDigraph inst.tree) }

/-- Exponent parameter `Δ⁺(T) * (k + 1) * (⌊log₂(k + 2)⌋ + 1)` with `k = sw_N(Γ) + Δ⁺(N)` for
**Theorem 1 (`thm:stc`, `main.tex:1076-1081`)**. -/
@[expose] noncomputable def stcParam (inst : STCInstance) : ℕ :=
  let k := scanwidthOf (graphToFinDigraph inst.net) (graphToFinDigraph inst.treeExt) +
    (graphToFinDigraph inst.net).maxOutDeg
  (graphToFinDigraph inst.tree).maxOutDeg * (k + 1) * (Nat.log 2 (k + 2) + 1)

private theorem computableInPolyTime_stcNet :
    ComputableInPolyTime STCInstance.net encSTCInstance encGraph :=
  encSTCInstance_net_polyTime id'

private theorem computableInPolyTime_stcTree :
    ComputableInPolyTime STCInstance.tree encSTCInstance encGraph :=
  encSTCInstance_tree_polyTime id'

private theorem computableInPolyTime_stcTreeExt :
    ComputableInPolyTime STCInstance.treeExt encSTCInstance encGraph :=
  encSTCInstance_treeExt_polyTime id'

theorem computableInPolyTime_stcParam :
    ComputableInPolyTime stcParam encSTCInstance encUnary := by
  have heq : stcParam = fun inst =>
      let k := scanwidthList inst.net inst.treeExt + maxOutDegList inst.net
      maxOutDegList inst.tree * (k + 1) * (Nat.log 2 (k + 2) + 1) := by
    funext inst
    simp only [stcParam, scanwidthList_eq_scanwidthOf, maxOutDegList_eq_maxOutDeg]
  rw [heq]
  have hk := unary_add'
    (computableInPolyTime_scanwidthList_comp computableInPolyTime_stcNet
      computableInPolyTime_stcTreeExt)
    (computableInPolyTime_maxOutDegList.comp computableInPolyTime_stcNet)
  have hdT := computableInPolyTime_maxOutDegList.comp computableInPolyTime_stcTree
  have hlog := unary_add' (unary_log_two.comp (unary_add' hk (const 2))) (const 1)
  exact unary_mul' (unary_mul' hdT (unary_add' hk (const 1))) hlog

/-- Executable validity check for `STCInstance` (well-formed `N, T, Γ`, `N.IsNetwork`, `T.IsTree`,
`L(T) ⊆ L(N)`, `IsTreeExtension N Γ`). -/
def checkSTCInputBool (inst : STCInstance) : Bool :=
  isValidDigraphBool inst.net && isValidDigraphBool inst.tree && isValidDigraphBool inst.treeExt &&
  isNetworkBool inst.net && isTreeBool inst.tree &&
  (leavesList inst.tree).all (fun ℓ => (leavesList inst.net).contains ℓ) &&
  isTreeExtensionBool inst.net inst.treeExt

private theorem checkSTCInputBool_eq_true_iff (inst : STCInstance) :
    checkSTCInputBool inst = true ↔
      IsValidDigraph inst.net ∧ IsValidDigraph inst.tree ∧ IsValidDigraph inst.treeExt ∧
      (graphToFinDigraph inst.net).IsNetwork ∧
      (graphToFinDigraph inst.tree).IsTree ∧
      (graphToFinDigraph inst.tree).leaves ⊆ (graphToFinDigraph inst.net).leaves ∧
      IsTreeExtension (graphToFinDigraph inst.net) (graphToFinDigraph inst.treeExt) := by
  unfold checkSTCInputBool
  simp only [Bool.and_eq_true, isValidDigraphBool_eq_true_iff, isNetworkBool_eq_true_iff,
    isTreeBool_eq_true_iff, List.all_eq_true, List.contains_iff_mem, mem_leavesList,
    isTreeExtensionBool_eq_true_iff, Finset.subset_iff, and_assoc]

private theorem computableInPolyTime_checkSTCInputBool :
    ComputableInPolyTime checkSTCInputBool encSTCInstance encBool := by
  unfold checkSTCInputBool
  have hLsub : ComputableInPolyTime
      (fun inst => (leavesList inst.tree).all fun ℓ => (leavesList inst.net).contains ℓ)
      encSTCInstance encBool :=
    poly_allWithInput (computableInPolyTime_leavesList.comp computableInPolyTime_stcTree)
      (contains (computableInPolyTime_leavesList.comp
        (computableInPolyTime_stcNet.comp (fst _ _))) (snd _ _))
  exact bool_and'
    (bool_and'
      (bool_and'
        (bool_and'
          (bool_and'
            (bool_and' (computableInPolyTime_isValidDigraphBool.comp computableInPolyTime_stcNet)
              (computableInPolyTime_isValidDigraphBool.comp computableInPolyTime_stcTree))
            (computableInPolyTime_isValidDigraphBool.comp computableInPolyTime_stcTreeExt))
          (computableInPolyTime_isNetworkBool.comp computableInPolyTime_stcNet))
        (computableInPolyTime_isTreeBool.comp computableInPolyTime_stcTree))
      hLsub)
    (computableInPolyTime_isTreeExtensionBool_comp computableInPolyTime_stcNet
      computableInPolyTime_stcTreeExt)

/-- Fixed rejecting `BinNetInstance` emitted when input validation fails. -/
def dummyRejectBinNet : BinNetInstance :=
  ⟨⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩⟩

/-- Complete 5-stage polynomial-time reduction from **Problem 1 (`STCInstance`)** to
**Assumption 1 (`BinNetInstance`)** (`main.tex:1082-1101`). -/
def reduceSTC (inst : STCInstance) : BinNetInstance :=
  if checkSTCInputBool inst then
    let p1 := stretchAllPair inst.net inst.treeExt
    let p2 := inSplitAllPair p1.1 p1.2
    let p3 := pruneAllPair p2.1 inst.tree p2.2
    let ρN := freshVert p3.1
    let ρT := freshVert inst.tree
    let N_add := addRootGraph p3.1 ρN
    let T_add := addRootGraph inst.tree ρT
    let Γ_add := addRootGraph p3.2 ρN
    let Γ_can := canonicalizeGraph N_add Γ_add
    ⟨N_add, T_add, Γ_can⟩
  else dummyRejectBinNet

theorem computableInPolyTime_reduceSTC :
    ComputableInPolyTime reduceSTC encSTCInstance encBinNetInstance := by
  unfold reduceSTC
  have hN := computableInPolyTime_stcNet
  have hT := computableInPolyTime_stcTree
  have hG := computableInPolyTime_stcTreeExt
  have hp1 : ComputableInPolyTime (fun inst => stretchAllPair inst.net inst.treeExt)
      encSTCInstance (encPair encGraph encGraph) := by
    simpa only [Function.comp_def] using computableInPolyTime_stretchAllPair.comp (hN.prod hG)
  have hp2 : ComputableInPolyTime (fun inst =>
      let p1 := stretchAllPair inst.net inst.treeExt
      inSplitAllPair p1.1 p1.2) encSTCInstance (encPair encGraph encGraph) := by
    simpa only [Function.comp_def] using computableInPolyTime_inSplitAllPair.comp hp1
  have hp3 : ComputableInPolyTime (fun inst =>
      let p1 := stretchAllPair inst.net inst.treeExt
      let p2 := inSplitAllPair p1.1 p1.2
      pruneAllPair p2.1 inst.tree p2.2) encSTCInstance (encPair encGraph encGraph) := by
    have harg :=
      (((fst encGraph encGraph).comp hp2).prod hT).prod ((snd encGraph encGraph).comp hp2)
    simpa only [Function.comp_def] using computableInPolyTime_pruneAllPair.comp harg
  have hp3_1 := (fst encGraph encGraph).comp hp3
  have hp3_2 := (snd encGraph encGraph).comp hp3
  have hρN := computableInPolyTime_freshVert.comp hp3_1
  have hρT := computableInPolyTime_freshVert.comp hT
  have hNadd : ComputableInPolyTime (fun inst =>
      let p1 := stretchAllPair inst.net inst.treeExt
      let p2 := inSplitAllPair p1.1 p1.2
      let p3 := pruneAllPair p2.1 inst.tree p2.2
      addRootGraph p3.1 (freshVert p3.1)) encSTCInstance encGraph := by
    simpa only [Function.comp_def] using computableInPolyTime_addRootGraph.comp (hp3_1.prod hρN)
  have hTadd : ComputableInPolyTime (fun inst => addRootGraph inst.tree (freshVert inst.tree))
      encSTCInstance encGraph := by
    simpa only [Function.comp_def] using computableInPolyTime_addRootGraph.comp (hT.prod hρT)
  have hΓadd : ComputableInPolyTime (fun inst =>
      let p1 := stretchAllPair inst.net inst.treeExt
      let p2 := inSplitAllPair p1.1 p1.2
      let p3 := pruneAllPair p2.1 inst.tree p2.2
      addRootGraph p3.2 (freshVert p3.1)) encSTCInstance encGraph := by
    simpa only [Function.comp_def] using computableInPolyTime_addRootGraph.comp (hp3_2.prod hρN)
  have hΓcan : ComputableInPolyTime (fun inst =>
      let p1 := stretchAllPair inst.net inst.treeExt
      let p2 := inSplitAllPair p1.1 p1.2
      let p3 := pruneAllPair p2.1 inst.tree p2.2
      canonicalizeGraph (addRootGraph p3.1 (freshVert p3.1)) (addRootGraph p3.2 (freshVert p3.1)))
      encSTCInstance encGraph := by
    simpa only [Function.comp_def] using
      computableInPolyTime_canonicalizeGraph.comp (hNadd.prod hΓadd)
  exact computableInPolyTime_checkSTCInputBool.ite
    (encBinNetInstance_mk_polyTime hNadd hTadd hΓcan)
    (const dummyRejectBinNet)

private theorem dummyRejectBinNet_notMem : dummyRejectBinNet ∉ BinNetSoftTreeContainment := by
  rintro ⟨_, _, _, setup, hN, _, _, _⟩
  have hne := setup.NStar_net.isDAG.verts_nonempty
  obtain ⟨x, hx⟩ := hne
  have hmem : x ∈ setup.N.verts := by
    rw [BinNetSetup.N_eq_addRoot, addRoot_verts]; exact Finset.mem_insert_of_mem hx
  rw [hN] at hmem
  simp [dummyRejectBinNet, mem_graphToFinDigraph_verts] at hmem

private theorem addRoot_maxOutDeg_eq_of_isTree {T : FinDigraph ℕ} (hT : T.IsTree) {ρ : ℕ}
    (hρ : ρ ∉ T.verts) : (T.addRoot ρ hρ hT.isOutTree.isRooted).maxOutDeg = T.maxOutDeg := by
  set T' := T.addRoot ρ hρ hT.isOutTree.isRooted
  have hT'v : T'.verts = insert ρ T.verts := addRoot_verts ..
  have hT'a : T'.arcs = insert (ρ, T.root hT.isOutTree.isRooted) T.arcs := addRoot_arcs ..
  have hout_rho : T'.outDeg ρ = 1 := by
    have hs : T'.outNeighbors ρ = {T.root hT.isOutTree.isRooted} := by
      ext b; simp only [mem_outNeighbors, hT'a, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro (⟨_, rfl⟩ | hT_a)
        · rfl
        · exact absurd (T.fst_mem_verts hT_a) hρ
      · rintro rfl; exact Or.inl ⟨trivial, rfl⟩
    rw [outDeg, hs, Finset.card_singleton]
  have hout_old : ∀ v ∈ T.verts, T'.outDeg v = T.outDeg v := by
    intro v hv
    have hs : T'.outNeighbors v = T.outNeighbors v := by
      ext b; simp only [mem_outNeighbors, hT'a, Finset.mem_insert, Prod.mk.injEq]
      constructor
      · rintro (⟨h1, _⟩ | hT_a)
        · exact absurd (h1 ▸ hv) hρ
        · exact hT_a
      · intro hT_a; exact Or.inr hT_a
    rw [outDeg, hs]; rfl
  have h2_le : 2 ≤ T.maxOutDeg :=
    hT.isNetwork.root_outDeg.trans (outDeg_le_maxOutDeg (T.root_mem_verts _))
  apply le_antisymm
  · refine Finset.sup_le fun v hv => ?_
    rw [hT'v] at hv
    rcases Finset.mem_insert.mp hv with rfl | hvT
    · omega
    · rw [hout_old v hvT]; exact outDeg_le_maxOutDeg hvT
  · refine Finset.sup_le fun v hv => ?_
    rw [← hout_old v hv]
    exact outDeg_le_maxOutDeg (hT'v ▸ Finset.mem_insert_of_mem hv)

theorem reduceSTC_spec (inst : STCInstance) :
    (inst ∈ SoftTreeContainment ↔ reduceSTC inst ∈ BinNetSoftTreeContainment) ∧
    binNetParam (reduceSTC inst) ≤ 8 * stcParam inst := by
  by_cases hchk : checkSTCInputBool inst = true
  · have hcond := (checkSTCInputBool_eq_true_iff inst).mp hchk
    obtain ⟨hNv, hTv, hGv, hNet, hTree, hLsub, hTE⟩ := hcond
    have hred : reduceSTC inst =
        let p1 := stretchAllPair inst.net inst.treeExt
        let p2 := inSplitAllPair p1.1 p1.2
        let p3 := pruneAllPair p2.1 inst.tree p2.2
        let ρN := freshVert p3.1
        let ρT := freshVert inst.tree
        let N_add := addRootGraph p3.1 ρN
        let T_add := addRootGraph inst.tree ρT
        let Γ_add := addRootGraph p3.2 ρN
        let Γ_can := canonicalizeGraph N_add Γ_add
        ⟨N_add, T_add, Γ_can⟩ := by
      unfold reduceSTC; simp only [hchk, ↓reduceIte]
    rw [hred]
    dsimp only
    set p1 := stretchAllPair inst.net inst.treeExt
    set p2 := inSplitAllPair p1.1 p1.2
    set p3 := pruneAllPair p2.1 inst.tree p2.2
    obtain ⟨h1v1, h1v2, hstr, hTE1, hsw1⟩ := stretchAllPair_spec hNv hGv hTE
    obtain ⟨hN1_net, hN1_L, hN1_maxOut⟩ := hstr.isNetwork hNet
    have hsd1 := softlyDisplays_iff_of_isStretched hNet hstr hTree
    obtain ⟨h2v1, h2v2, hin2, hTE2, hsw2⟩ := inSplitAllPair_spec h1v1 h1v2 hTE1
    obtain ⟨hN2_net, hN2_L, hN2_maxOut⟩ := hin2.isNetwork hN1_net
    have hN2_bin : (graphToFinDigraph p2.1).IsBinary := ⟨hin2.maxInDeg_le, hN2_maxOut ▸ hN1_maxOut⟩
    have hsd2 := softlyDisplays_iff_of_binaryInResolution hN1_net hN1_maxOut hTree hin2
    have hL2 : (graphToFinDigraph inst.tree).leaves ⊆ (graphToFinDigraph p2.1).leaves := by
      rw [hN2_L, hN1_L]; exact hLsub
    obtain ⟨h3v1, h3v2, hN3_net, hN3_bin, hN3_L, hTE3, hsw3, hsd3⟩ :=
      pruneAllPair_spec h2v2 hN2_net hN2_bin hTree hL2 hTE2
    set ρN := freshVert p3.1
    set ρT := freshVert inst.tree
    have hρN : ρN ∉ (graphToFinDigraph p3.1).verts :=
      fun h => freshVert_notMem p3.1 (mem_graphToFinDigraph_verts.mp h)
    have hρT : ρT ∉ (graphToFinDigraph inst.tree).verts :=
      fun h => freshVert_notMem inst.tree (mem_graphToFinDigraph_verts.mp h)
    have hρN_G : ρN ∉ (graphToFinDigraph p3.2).verts := hTE3.verts_eq ▸ hρN
    obtain ⟨hNadd_val, hNadd_eq⟩ := addRootGraph_spec hN3_net.isRooted hρN
    obtain ⟨hTadd_val, hTadd_eq⟩ := addRootGraph_spec hTree.isOutTree.isRooted hρT
    obtain ⟨hGadd_val, hGadd_eq⟩ := addRootGraph_spec hTE3.isOutTree.isRooted hρN_G
    obtain ⟨hTE_add, hsw_add⟩ := addRoot_treeExt hN3_net.isDAG hN3_net.isRooted hTE3 ρN hρN
    have hNadd_dag := (graphToFinDigraph p3.1).addRoot_isDAG hN3_net.isDAG ρN hρN hN3_net.isRooted
    have hNadd_root := (graphToFinDigraph p3.1).addRoot_isRooted ρN hρN hN3_net.isRooted
    rw [← hNadd_eq] at hNadd_dag hNadd_root
    rw [← hNadd_eq, ← hGadd_eq] at hTE_add hsw_add
    obtain ⟨hGcan_val, hGcan_canon, hsw_can⟩ :=
      canonicalizeGraph_spec hNadd_dag hNadd_root hTE_add
    let setup : BinNetSetup ℕ :=
      { NStar := graphToFinDigraph p3.1
        TStar := graphToFinDigraph inst.tree
        NStar_net := hN3_net
        NStar_bin := hN3_bin
        TStar_tree := hTree
        leaves_eq := hN3_L.symm
        rhoN := ρN
        rhoN_notMem := hρN
        rhoT := ρT
        rhoT_notMem := hρT
        Gamma := graphToFinDigraph (canonicalizeGraph (addRootGraph p3.1 ρN) (addRootGraph p3.2 ρN))
        Gamma_canon := hNadd_eq ▸ hGcan_canon }
    have hsd_iff : SoftlyDisplays (graphToFinDigraph inst.net) (graphToFinDigraph inst.tree) ↔
        SoftlyDisplays setup.NStar setup.TStar := hsd1.trans (hsd2.trans hsd3.symm)
    constructor
    · constructor
      · intro hmem
        refine ⟨hNadd_val, hTadd_val, hGcan_val, setup, hNadd_eq.symm, hTadd_eq.symm, rfl,
          hsd_iff.mp hmem.2.2.2.2.2.2.2⟩
      · rintro ⟨_, _, _, setup', hN', hT', _, hsd'⟩
        have hdel_addRoot : ∀ (D : FinDigraph ℕ) (hR : D.IsRooted) (ρ : ℕ) (hρ : ρ ∉ D.verts),
            (D.addRoot ρ hρ hR).deleteVert ρ = D := by
          intro D hR ρ hρ
          apply FinDigraph.ext
          · ext z
            simp only [deleteVert, deleteVerts, addRoot_verts, Finset.mem_sdiff, Finset.mem_insert,
              Finset.mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2, fun hz => ⟨Or.inr hz, fun h => hρ (h ▸ hz)⟩⟩
          · ext e
            simp only [deleteVert, deleteVerts, addRoot_arcs, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | he, h1, _⟩
              · exact absurd rfl h1
              · exact he
            · intro he
              exact ⟨Or.inr he, fun h => hρ (h ▸ D.fst_mem_verts he),
                fun h => hρ (h ▸ D.snd_mem_verts he)⟩
        have hNStar_eq : setup'.NStar = setup.NStar := by
          have h1 : setup'.N = setup.N := hN'.trans hNadd_eq
          have hr_eq : setup'.rhoN = setup.rhoN := by
            have hR1 := setup'.NStar.addRoot_isRooted setup'.rhoN setup'.rhoN_notMem
              setup'.NStar_net.isRooted
            have hR2 := setup.NStar.addRoot_isRooted setup.rhoN setup.rhoN_notMem
              setup.NStar_net.isRooted
            have hr1 := setup'.NStar.addRoot_root_eq setup'.rhoN setup'.rhoN_notMem
              setup'.NStar_net.isRooted
            have hr2 := setup.NStar.addRoot_root_eq setup.rhoN setup.rhoN_notMem
              setup.NStar_net.isRooted
            change setup'.N.root hR1 = setup'.rhoN at hr1
            change setup.N.root hR2 = setup.rhoN at hr2
            rw [← hr1, ← hr2]; simp only [h1]
          have hdel1 := hdel_addRoot setup'.NStar setup'.NStar_net.isRooted
            setup'.rhoN setup'.rhoN_notMem
          have hdel2 := hdel_addRoot setup.NStar setup.NStar_net.isRooted
            setup.rhoN setup.rhoN_notMem
          change setup'.N.deleteVert setup'.rhoN = setup'.NStar at hdel1
          change setup.N.deleteVert setup.rhoN = setup.NStar at hdel2
          rw [← hdel1, ← hdel2, h1, hr_eq]
        have hTStar_eq : setup'.TStar = setup.TStar := by
          have h1 : setup'.T = setup.T := hT'.trans hTadd_eq
          have hr_eq : setup'.rhoT = setup.rhoT := by
            have hR1 := setup'.TStar.addRoot_isRooted setup'.rhoT setup'.rhoT_notMem
              setup'.TStar_tree.isOutTree.isRooted
            have hR2 := setup.TStar.addRoot_isRooted setup.rhoT setup.rhoT_notMem
              setup.TStar_tree.isOutTree.isRooted
            have hr1 := setup'.TStar.addRoot_root_eq setup'.rhoT setup'.rhoT_notMem
              setup'.TStar_tree.isOutTree.isRooted
            have hr2 := setup.TStar.addRoot_root_eq setup.rhoT setup.rhoT_notMem
              setup.TStar_tree.isOutTree.isRooted
            change setup'.T.root hR1 = setup'.rhoT at hr1
            change setup.T.root hR2 = setup.rhoT at hr2
            rw [← hr1, ← hr2]; simp only [h1]
          have hdel1 := hdel_addRoot setup'.TStar setup'.TStar_tree.isOutTree.isRooted
            setup'.rhoT setup'.rhoT_notMem
          have hdel2 := hdel_addRoot setup.TStar setup.TStar_tree.isOutTree.isRooted
            setup.rhoT setup.rhoT_notMem
          change setup'.T.deleteVert setup'.rhoT = setup'.TStar at hdel1
          change setup.T.deleteVert setup.rhoT = setup.TStar at hdel2
          rw [← hdel1, ← hdel2, h1, hr_eq]
        rw [hNStar_eq, hTStar_eq] at hsd'
        exact ⟨hNv, hTv, hGv, hNet, hTree, hLsub, hTE, hsd_iff.mpr hsd'⟩
    · have hsw_pos : 1 ≤ scanwidthOf (graphToFinDigraph p3.1) (graphToFinDigraph p3.2) := by
        obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp
          (by have := two_le_card_leaves_of_isTree hTree; rw [hN3_L]; omega :
            0 < (graphToFinDigraph p3.1).leaves.card)
        have hℓN := (mem_leaves.mp hℓ).1
        have hℓ_nr : ℓ ≠ (graphToFinDigraph p3.1).root hN3_net.isRooted := fun hr => by
          have h0 := (mem_leaves.mp hℓ).2
          rw [hr] at h0
          have hr2 : 2 ≤ (graphToFinDigraph p3.1).outDeg
              ((graphToFinDigraph p3.1).root hN3_net.isRooted) := hN3_net.root_outDeg
          omega
        have hℓ_in_pos : 0 < (graphToFinDigraph p3.1).inDeg ℓ := by
          by_contra h0
          exact hℓ_nr ((graphToFinDigraph p3.1).eq_root_of_isRoot hN3_net.isRooted ⟨hℓN, by omega⟩)
        obtain ⟨q, hq⟩ := Finset.card_pos.mp hℓ_in_pos
        have hqℓ : (q, ℓ) ∈ (graphToFinDigraph p3.1).arcs := mem_inNeighbors.mp hq
        have hmem : (q, ℓ) ∈ gwSet (graphToFinDigraph p3.1) (graphToFinDigraph p3.2) ℓ :=
          mem_gwSet.mpr ⟨hqℓ, hTE3.arc_strictReaches (q, ℓ) hqℓ,
            reaches_refl (hTE3.verts_eq ▸ hℓN)⟩
        exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨(q, ℓ), hmem⟩)).trans
          (card_gwSet_le_scanwidthOf (hTE3.verts_eq ▸ hℓN))
      set sw' := scanwidthOf (graphToFinDigraph (addRootGraph p3.1 ρN))
        (graphToFinDigraph (canonicalizeGraph (addRootGraph p3.1 ρN) (addRootGraph p3.2 ρN)))
      set k := scanwidthOf (graphToFinDigraph inst.net) (graphToFinDigraph inst.treeExt) +
        (graphToFinDigraph inst.net).maxOutDeg
      have hsw'_le : sw' ≤ 2 * k := by
        have hmax : max 1 (scanwidthOf (graphToFinDigraph p3.1) (graphToFinDigraph p3.2)) =
            scanwidthOf (graphToFinDigraph p3.1) (graphToFinDigraph p3.2) := max_eq_right hsw_pos
        have hle1 : sw' ≤ scanwidthOf (graphToFinDigraph p3.1) (graphToFinDigraph p3.2) :=
          hsw_can.trans (hmax ▸ hsw_add)
        have hle2 : scanwidthOf (graphToFinDigraph p3.1) (graphToFinDigraph p3.2) ≤
            scanwidthOf (graphToFinDigraph inst.net) (graphToFinDigraph inst.treeExt) +
              2 * (graphToFinDigraph inst.net).maxOutDeg :=
          hsw3.trans (hsw2.trans hsw1)
        have hle3 : sw' ≤
            scanwidthOf (graphToFinDigraph inst.net) (graphToFinDigraph inst.treeExt) +
              2 * (graphToFinDigraph inst.net).maxOutDeg := hle1.trans hle2
        dsimp only [k]; omega
      have hTdeg : (graphToFinDigraph (addRootGraph inst.tree ρT)).maxOutDeg =
          (graphToFinDigraph inst.tree).maxOutDeg := by
        rw [hTadd_eq]; exact addRoot_maxOutDeg_eq_of_isTree hTree hρT
      have hlog_le : Nat.log 2 (4 * sw' + 4) + 1 ≤ 4 * (Nat.log 2 (k + 2) + 1) := by
        have hle_arg : 4 * sw' + 4 ≤ (k + 2) * 2 * 2 * 2 := by omega
        have hlog1 : Nat.log 2 (4 * sw' + 4) ≤ Nat.log 2 ((k + 2) * 2 * 2 * 2) :=
          Nat.log_mono_right hle_arg
        have hlog2 : Nat.log 2 ((k + 2) * 2 * 2 * 2) = Nat.log 2 (k + 2) + 3 := by
          rw [Nat.log_mul_base (by omega) (by omega), Nat.log_mul_base (by omega) (by omega),
            Nat.log_mul_base (by omega) (by omega)]
        omega
      rw [binNetParam_eq_mul]; unfold stcParam
      dsimp only
      rw [hTdeg]
      have h1 : sw' + 1 ≤ 2 * (k + 1) := by omega
      have hmul : (graphToFinDigraph inst.tree).maxOutDeg * (sw' + 1) *
          (Nat.log 2 (4 * sw' + 4) + 1) ≤
          (graphToFinDigraph inst.tree).maxOutDeg * (2 * (k + 1)) *
          (4 * (Nat.log 2 (k + 2) + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hlog_le
      have hring : (graphToFinDigraph inst.tree).maxOutDeg * (2 * (k + 1)) *
          (4 * (Nat.log 2 (k + 2) + 1)) =
          8 * ((graphToFinDigraph inst.tree).maxOutDeg * (k + 1) * (Nat.log 2 (k + 2) + 1)) := by
        ring
      change (graphToFinDigraph inst.tree).maxOutDeg * (sw' + 1) * (Nat.log 2 (4 * sw' + 4) + 1) ≤
        8 * ((graphToFinDigraph inst.tree).maxOutDeg * (k + 1) * (Nat.log 2 (k + 2) + 1))
      linarith [hmul, hring]
  · have hred : reduceSTC inst = dummyRejectBinNet := by
      unfold reduceSTC
      have hfalse : checkSTCInputBool inst = false := Bool.eq_false_iff.mpr hchk
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    rw [hred]
    constructor
    · refine iff_of_false ?_ dummyRejectBinNet_notMem
      intro hmem
      exact hchk ((checkSTCInputBool_eq_true_iff inst).mpr
        ⟨hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, hmem.2.2.2.2.1, hmem.2.2.2.2.2.1,
          hmem.2.2.2.2.2.2.1⟩)
    · have h0 : binNetParam dummyRejectBinNet = 0 := by
        rw [binNetParam_eq_mul]; unfold dummyRejectBinNet
        have hT0 : (graphToFinDigraph ⟨[], []⟩).maxOutDeg = 0 := by
          simp [maxOutDeg, graphToFinDigraph_verts]
        simp [hT0]
      omega

/-! ### Theorem 1 (`thm:stc`, `main.tex:1076-1081`) on Multi-Tape Turing Machines -/

/-- Padded multi-tape decider for general Soft Tree Containment (`prob:stc`), reducing to
Algorithm 1 (`solveSTCPad`). -/
def solveGeneralSTCPad (p : STCInstance × ℕ) : Bool :=
  solveSTCPad (reduceSTC p.1, p.2)

private theorem computableInPolyTime_solveGeneralSTCPad :
    ComputableInPolyTime solveGeneralSTCPad (encPair encSTCInstance encUnary) encBool := by
  unfold solveGeneralSTCPad
  simpa only [Function.comp_def] using
    computableInPolyTime_solveSTCPad.comp
      ((computableInPolyTime_reduceSTC.comp (fst encSTCInstance encUnary)).prod
        (snd encSTCInstance encUnary))

/-- **Theorem 1 (`thm:stc`, `main.tex:1076-1081`) — Exponential-Time Bound**:
On multi-tape Turing machines, `SoftTreeContainment` (`prob:stc`) is decidable in time
`2 ^ (δ * Δ⁺(T) * (k + 1) * (⌊log₂(k + 2)⌋ + 1))` (with `k = sw_N(Γ) + Δ⁺(N)`) times a polynomial
in the encoded instance length, for a universal constant `δ`. -/
theorem SoftTreeContainment_decidableInExpTime :
    ∃ δ : ℝ, DecidableInExpTime SoftTreeContainment encSTCInstance stcParam δ := by
  have h8 : ∃ δ : ℝ, DecidableInExpTime SoftTreeContainment encSTCInstance
      (fun inst => 8 * stcParam inst) δ :=
    DecidableInExpTime.of_computableInPolyTime_pad
      (ν := fun inst => binNetParam (reduceSTC inst))
      computableInPolyTime_solveGeneralSTCPad
      (computableInPolyTime_binNetParam.comp computableInPolyTime_reduceSTC)
      (fun inst => (reduceSTC_spec inst).2)
      (fun inst => (reduceSTC_spec inst).1.trans (solveSTCPad_eq_true_iff (reduceSTC inst)))
  obtain ⟨δ, e, hdec⟩ := h8
  refine ⟨8 * δ, e, ?_⟩
  convert hdec using 2
  dsimp only
  push_cast
  ring_nf

/-- **Theorem 1 (`thm:stc`, `main.tex:1076-1081`) — Fixed-Parameter Tractability**:
`SoftTreeContainment` (`prob:stc`) is fixed-parameter tractable in `stcParam`. -/
theorem SoftTreeContainment_mem_FPT :
    SoftTreeContainment ∈ FPT encSTCInstance stcParam :=
  SoftTreeContainment_decidableInExpTime.elim fun _ => DecidableInExpTime.mem_FPT

/-- **Theorem 1 (`thm:stc`, `main.tex:1076-1081`) — Abstract Graph-Theoretic Summary**:
Given any phylogenetic network `N`, phylogenetic tree `T` with `L(T) ⊆ L(N)`, and tree extension
`Γ` of `N` on an infinite vertex type `V`, there exists a `BinNetSetup V` with `setup.TStar = T`
such that Algorithm 1 (`solveSTC`) decides `SoftlyDisplays N T`, its scanwidth obeys
`sw(setup.Gamma) ≤ sw_N(Γ) + 2 * Δ⁺(N)`, and every DP table has size at most
`(4 * (sw(setup.Gamma) + 1)) ^ (Δ⁺(T) * (sw(setup.Gamma) + 1))`. -/
theorem theorem_1_stc {V : Type*} [DecidableEq V] [Infinite V] {N T Γ : FinDigraph V}
    (hN : N.IsNetwork) (hT : T.IsTree) (hL : T.leaves ⊆ N.leaves) (hΓ : IsTreeExtension N Γ) :
    ∃ setup : BinNetSetup V,
      setup.TStar = T ∧
      (SoftlyDisplays N T ↔ solveSTC setup.N setup.T setup.Gamma = true) ∧
      scanwidthOf setup.N setup.Gamma ≤ scanwidthOf N Γ + 2 * N.maxOutDeg ∧
      (∀ v ∈ setup.Gamma.verts, v ≠ setup.rhoN →
        (computeGWS setup.N setup.T setup.Gamma setup.Gamma.verts.card v).card ≤
          (4 * (scanwidthOf setup.N setup.Gamma + 1)) ^
            (setup.T.maxOutDeg * (scanwidthOf setup.N setup.Gamma + 1))) := by
  obtain ⟨setup, hT_eq, _, hsolve, hsw⟩ := exists_binNetSetup_of_network hN hT hL hΓ
  refine ⟨setup, hT_eq, hsolve, hsw, fun v hv hne => ?_⟩
  have hΓ' := setup.Gamma_canon.isTreeExtension
  have hrΓ : setup.Gamma.root hΓ'.isOutTree.isRooted = setup.rhoN :=
    (hΓ'.root_eq
      (setup.NStar.addRoot_isDAG setup.NStar_net.isDAG setup.rhoN setup.rhoN_notMem
        setup.NStar_net.isRooted)
      (setup.NStar.addRoot_isRooted setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted)).trans
      (setup.NStar.addRoot_root_eq setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted)
  exact (card_dp_tables_le setup hv (hrΓ.symm ▸ hne)).1

end Papers.arxiv_2511_20771
