module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrin E. Ruth, Maria K. Cameron, "Theory
   and algorithms for clusters of cycles in graphs for material networks", arXiv:2511.09732,
   https://arxiv.org/abs/2511.09732v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09732.VismaraFamilies
public import Papers.arxiv_2511_09732.ShortLoopInterchangeability
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm for Computing Modified V'-Families, Cardinality Bounds, and Representative Matrix `R₀`

Formalizes Sections 4.1.2 and 4.1.3 (Algorithm `alg:vis_fam`, BFS shortest-path DAG `D_j`,
ancestor/validity pruning, cycle-counting formulas, `ν ≤ #V'-families ≤ ν²` bounds, fundamental
cycle basis coordinate isomorphism, and length-sorted representative matrix `R₀`) together with
uniform random DAG backtracking (`fig:rand_fam_backtrack`) of Ruth and Cameron
(`arXiv:2511.09732v1`).
-/

public section

namespace Papers.arxiv_2511_09732

open SimpleGraph Finset

section LocalWalkVecHelpers

private lemma zmod2_six_cancel (a0 a1 a2 r1 r2 q0 : ZMod 2) :
    a0 + r2 + r1 + (a1 + r1 + q0 + (a2 + r2 + q0)) = a1 + (a2 + a0) := by decide +revert

variable {V : Type*} {G : SimpleGraph V}

private lemma getVert_edge_mem_edges {u v : V} (W : G.Walk u v) {i : ℕ} (hi : i < W.length) :
    s(W.getVert i, W.getVert (i + 1)) ∈ W.edges := by
  induction W generalizing i with
  | nil => simp at hi
  | cons _ q ih => cases i with
    | zero => simp
    | succ k => exact List.mem_cons_of_mem _ (ih (by simp at hi; omega))

private lemma adj_fromEdgeSet_iff {s : Set (Sym2 V)} {u v : V} :
    (fromEdgeSet s).Adj u v ↔ s(u, v) ∈ s ∧ u ≠ v := by rw [fromEdgeSet_adj]

private lemma mem_S_of_walk_edges {H : SimpleGraph V} {S : Set V}
    (hE : ∀ {a b : V}, H.Adj a b → a ∈ S ∧ b ∈ S) {u v : V} (p : H.Walk u v)
    (hp : ¬ p.Nil) {z : V} (hz : z ∈ p.support) : z ∈ S := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hp
  | @cons _ _ _ hadj q ih =>
    rcases List.mem_cons.mp hz with rfl | hzq
    · exact (hE hadj).1
    · cases q with
      | nil => exact (List.mem_singleton.mp hzq) ▸ (hE hadj).2
      | cons _ _ => exact ih (by simp) hzq

private lemma exists_two_neighbors_of_isCycle {H : SimpleGraph V} {w₀ w : V}
    {c : H.Walk w₀ w₀} (hc : c.IsCycle) (hw : w ∈ c.support) :
    ∃ a b : V, a ≠ b ∧ a ∈ c.support ∧ b ∈ c.support ∧ H.Adj w a ∧ H.Adj w b := by
  classical
  let c₁ := c.rotate w hw; have hc₁ : c₁.IsCycle := hc.rotate hw
  have h3 : 3 ≤ c₁.length := hc₁.three_le_length
  cases hc1_eq : c₁ with
  | nil => rw [hc1_eq] at h3; simp at h3
  | @cons _ a _ hadj₁ q =>
    rw [hc1_eq] at hc₁ h3; rcases (Walk.cons_isCycle_iff q hadj₁).mp hc₁ with ⟨_, hnot_mem⟩
    have hqr_len : 2 ≤ q.reverse.length := by simp at h3 ⊢; omega
    cases hqr : q.reverse with
    | nil => rw [hqr] at hqr_len; simp at hqr_len
    | @cons _ b _ hadj₂ rest =>
      have hb_edge : s(w, b) ∈ q.edges := by
        have hmem_rev : s(w, b) ∈ q.reverse.edges := by simp [hqr]
        rwa [Walk.edges_reverse, List.mem_reverse] at hmem_rev
      have ha_supp : a ∈ c.support := (Walk.mem_support_rotate_iff c w hw).mp
        (by change a ∈ c₁.support; rw [hc1_eq]; exact List.mem_cons_of_mem w q.start_mem_support)
      have hb_supp : b ∈ c.support := (Walk.mem_support_rotate_iff c w hw).mp (by
        change b ∈ c₁.support; rw [hc1_eq]; refine List.mem_cons_of_mem w ?_
        rw [← List.mem_reverse, ← Walk.support_reverse, hqr]
        exact List.mem_cons_of_mem w rest.start_mem_support)
      exact ⟨a, b, fun heq ↦ hnot_mem (heq ▸ hb_edge), ha_supp, hb_supp, hadj₁, hadj₂⟩

variable [DecidableEq V] [Fintype G.edgeSet]

private noncomputable def walkModTwoVecVA : ∀ {a b : V}, G.Walk a b → (G.edgeFinset → ZMod 2)
  | _, _, .nil => 0
  | a, _, .cons (v := b) h q => Pi.single ⟨s(a, b), G.mem_edgeFinset.mpr h⟩ 1 + walkModTwoVecVA q
private lemma walkModTwoVecVA_append {a b c : V} (p : G.Walk a b) (q : G.Walk b c) :
    walkModTwoVecVA (p.append q) = walkModTwoVecVA p + walkModTwoVecVA q := by
  induction p with
  | nil => simp [walkModTwoVecVA]
  | cons _ _ ih => simp [walkModTwoVecVA, ih, add_assoc]
private lemma walkModTwoVecVA_reverse {a b : V} (p : G.Walk a b) :
    walkModTwoVecVA p.reverse = walkModTwoVecVA p := by
  induction p with
  | nil => rfl
  | @cons x y _ h q ih =>
    rw [Walk.reverse_cons, walkModTwoVecVA_append, ih]; dsimp only [walkModTwoVecVA]
    rw [show (⟨s(y, x), G.mem_edgeFinset.mpr h.symm⟩ : G.edgeFinset) =
      ⟨s(x, y), G.mem_edgeFinset.mpr h⟩ from Subtype.ext Sym2.eq_swap, add_zero, add_comm]
private lemma modTwoBoundary_walkModTwoVecVA {a b : V} (p : G.Walk a b) :
    G.modTwoBoundary (walkModTwoVecVA p) = Pi.single a (1 : ZMod 2) + Pi.single b 1 := by
  induction p with
  | nil =>
    ext v; simp only [walkModTwoVecVA, map_zero, Pi.zero_apply, Pi.add_apply, Pi.single_apply]
    split_ifs <;> simp [CharTwo.add_self_eq_zero]
  | @cons x y _ h q ih =>
    simp only [walkModTwoVecVA, map_add, ih]
    have hsingle : G.modTwoBoundary (Pi.single ⟨s(x, y), G.mem_edgeFinset.mpr h⟩ 1) =
        Pi.single x (1 : ZMod 2) + Pi.single y 1 := by
      ext v; simp only [modTwoBoundary_apply, Pi.add_apply, Pi.single_apply]
      rw [Finset.sum_eq_single ⟨s(x, y), G.mem_edgeFinset.mpr h⟩
        (fun e _ hne ↦ by simp [hne]) (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      by_cases hvx : v = x <;> by_cases hvy : v = y <;>
        simp [hvx, hvy, h.ne, h.ne.symm, Sym2.mem_iff]
    rw [hsingle]; ext v; simp only [Pi.add_apply, Pi.single_apply]; by_cases hvy : v = y
    · subst hvy; simp only [↓reduceIte]; rw [add_assoc (if v = x then (1 : ZMod 2) else 0) 1 _,
        ← add_assoc (1 : ZMod 2) 1 _, CharTwo.add_self_eq_zero, zero_add]
    · simp [hvy]
private lemma walkModTwoVecVA_eq_zero_of_notMem {a b : V} {p : G.Walk a b} {e : G.edgeFinset}
    (he : e.1 ∉ p.edges) : walkModTwoVecVA p e = 0 := by
  induction p with
  | nil => rfl
  | @cons x y _ h q ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at he
    simp [walkModTwoVecVA, ih he.2, show e ≠ ⟨s(x, y), G.mem_edgeFinset.mpr h⟩ from
      fun h' ↦ he.1 (congrArg Subtype.val h')]
private lemma toCycleSpace_ofWalk_coe_va {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    ((SimpleCycle.ofWalk c hc).toCycleSpace : G.edgeFinset → ZMod 2) = walkModTwoVecVA c := by
  have htr : ∀ {a b : V} {p : G.Walk a b}, p.IsTrail → ∀ e : G.edgeFinset,
      walkModTwoVecVA p e = if e.1 ∈ p.edges then 1 else 0 := fun {a b p} hp e ↦ by
    induction p with
    | nil => simp [walkModTwoVecVA]
    | @cons x y _ h q ih =>
      rcases (Walk.isTrail_cons h q).mp hp with ⟨hq, hnot⟩
      simp only [walkModTwoVecVA, Pi.add_apply, ih hq, Pi.single_apply, Walk.edges_cons,
        List.mem_cons]
      by_cases he : e = ⟨s(x, y), G.mem_edgeFinset.mpr h⟩
      · subst he; simp [hnot]
      · simp [he, show e.1 ≠ s(x, y) from fun hv ↦ he (Subtype.ext hv)]
  ext e; simp [SimpleCycle.toCycleSpace_apply, SimpleCycle.mem_edges_ofWalk_iff, htr hc.isTrail]
private noncomputable def cycleOfThreeWalks {a b c : V}
    (W₁ : G.Walk a b) (W₂ : G.Walk a c) (W₃ : G.Walk c b) : G.cycleSpace :=
  ⟨walkModTwoVecVA W₁ + walkModTwoVecVA W₂ + walkModTwoVecVA W₃, by
    rw [mem_cycleSpace_iff_modTwoBoundary, map_add, map_add, modTwoBoundary_walkModTwoVecVA W₁,
      modTwoBoundary_walkModTwoVecVA W₂, modTwoBoundary_walkModTwoVecVA W₃]
    ext x; simp only [Pi.add_apply, Pi.zero_apply, Pi.single_apply]
    generalize (if x = a then (1 : ZMod 2) else 0) = va
    generalize (if x = b then (1 : ZMod 2) else 0) = vb
    generalize (if x = c then (1 : ZMod 2) else 0) = vc; decide +revert⟩
private lemma cycleOfThreeWalks_coe {a b c : V}
    (W₁ : G.Walk a b) (W₂ : G.Walk a c) (W₃ : G.Walk c b) :
    (cycleOfThreeWalks W₁ W₂ W₃ : G.edgeFinset → ZMod 2) =
      walkModTwoVecVA W₁ + walkModTwoVecVA W₂ + walkModTwoVecVA W₃ := rfl
private lemma cycleLength_cycleOfThreeWalks_le {a b c : V}
    (W₁ : G.Walk a b) (W₂ : G.Walk a c) (W₃ : G.Walk c b) :
    cycleLength (cycleOfThreeWalks W₁ W₂ W₃) ≤ W₁.length + W₂.length + W₃.length := by
  have hsub : cycleEdges (cycleOfThreeWalks W₁ W₂ W₃) ⊆
      W₁.edges.toFinset ∪ (W₂.edges.toFinset ∪ W₃.edges.toFinset) := fun e he ↦ by
    obtain ⟨heG, h1⟩ := mem_cycleEdges_iff.mp he
    change walkModTwoVecVA W₁ ⟨e, heG⟩ + walkModTwoVecVA W₂ ⟨e, heG⟩ +
      walkModTwoVecVA W₃ ⟨e, heG⟩ = 1 at h1
    simp only [Finset.mem_union, List.mem_toFinset]; by_contra hnone; push Not at hnone
    rw [walkModTwoVecVA_eq_zero_of_notMem hnone.1, walkModTwoVecVA_eq_zero_of_notMem hnone.2.1,
      walkModTwoVecVA_eq_zero_of_notMem hnone.2.2] at h1; exact zero_ne_one h1
  have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc2 := Finset.card_union_le W₂.edges.toFinset W₃.edges.toFinset
  have hw {x y : V} (W : G.Walk x y) : W.edges.toFinset.card ≤ W.length := by
    simpa [Walk.length_edges] using List.toFinset_card_le W.edges
  have := hw W₁; have := hw W₂; have := hw W₃; rw [cycleLength_def]; omega
omit [DecidableEq V] in
private lemma exists_nonforest_edges_eq_cyclomaticNumber [Fintype V]
    (S : Finset V) (Tj : Finset (Sym2 V)) (u : V) (hTj_sub : (Tj : Set (Sym2 V)) ⊆ G.edgeSet)
    (hH_acyc : (fromEdgeSet (Tj : Set (Sym2 V))).IsAcyclic)
    (hH_reach : ∀ x ∈ S, (fromEdgeSet (Tj : Set (Sym2 V))).Reachable u x) :
    ∃ E_rem : Finset (Sym2 V), E_rem.card = G.cyclomaticNumber ∧
      ∀ {a b : V}, G.Adj a b → a ∈ S → b ∈ S → s(a, b) ∉ Tj → s(a, b) ∈ E_rem := by
  classical
  obtain ⟨B, hB, hTjB⟩ :=
    ((G.graphicMatroid_indep_iff).mpr ⟨hTj_sub, hH_acyc⟩).exists_isBase_superset
  have hF_sf_set : G.IsSpanningForest B := (G.graphicMatroid_isBase_iff_isSpanningForest).mp hB
  have hBfin : B.Finite := Set.Finite.subset G.edgeFinset.finite_toSet
    (fun e he ↦ G.mem_edgeFinset.mpr (hF_sf_set.1 he))
  let F : Finset (Sym2 V) := hBfin.toFinset
  have hF_coe : (F : Set (Sym2 V)) = B := hBfin.coe_toFinset
  have hF : G.IsSpanningForest (F : Set (Sym2 V)) := hF_coe ▸ hF_sf_set
  have hTj_sub_F : (Tj : Set (Sym2 V)) ⊆ (F : Set (Sym2 V)) := hF_coe.symm ▸ hTjB
  refine ⟨G.edgeFinset \ F, ?_, fun {a b} hab haS hbS hnotTj ↦ ?_⟩
  · have hsub : F ⊆ G.edgeFinset := fun e he ↦ G.mem_edgeFinset.mpr (hF.1 he)
    have hcardF : F.card + Nat.card G.ConnectedComponent = Fintype.card V := by
      rw [card_add_card_connectedComponent_of_graphicMatroid_isBase (hF_coe ▸ hB),
        Nat.card_eq_fintype_card]
    have := G.cyclomaticNumber_add_card_verts; rw [Finset.card_sdiff_of_subset hsub]; omega
  · refine Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr hab, fun hmemF ↦ ?_⟩
    let pH := ((hH_reach a haS).symm.trans (hH_reach b hbS)).some.toPath
    let pF := pH.1.mapLe (fromEdgeSet_mono hTj_sub_F)
    have hpF : pF.IsPath := pH.2.mapLe (fromEdgeSet_mono hTj_sub_F)
    have hba_not_pF : s(b, a) ∉ pF.edges := fun hmem ↦ by
      have hes := pH.1.edges_subset_edgeSet (by simpa [pF, Walk.edges_mapLe_eq_edges] using hmem)
      rw [edgeSet_fromEdgeSet, Sym2.eq_swap] at hes; exact hnotTj hes.1
    have hadj_ba_F : (fromEdgeSet (F : Set (Sym2 V))).Adj b a :=
      adj_fromEdgeSet_iff.mpr ⟨by rw [Sym2.eq_swap]; exact hmemF, hab.ne.symm⟩
    exact hF.2.1 (Walk.cons hadj_ba_F pF)
      ⟨⟨hpF.isTrail.cons hadj_ba_F hba_not_pF, by simp⟩, by simpa using hpF.support_nodup⟩
end LocalWalkVecHelpers

section AlgorithmVisFamDAGDefs

variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Sym2 V)}

/-- Child-to-parent edge relation in the BFS DAG $D_j$ of Algorithm `alg:vis_fam`. -/
def vpDagAdj (G : SimpleGraph V) [Fintype G.edgeSet]
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (j : Fin G.cyclomaticNumber)
    (q p : V) : Prop :=
  G.Adj q p ∧ edgeDist G (chordU ι j) (chordV ι j) q = edgeDist G (chordU ι j) (chordV ι j) p + 1 ∧
    ¬ IsForbiddenChord ι j s(p, q)
/-- Finset of DAG parents of `q` in $D_j$: `{p : V | vpDagAdj G ι j q p}`. -/
noncomputable def vpDagParents (G : SimpleGraph V) [Fintype G.edgeSet]
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (j : Fin G.cyclomaticNumber) (q : V) :
    Finset V := by classical exact Finset.univ.filter (vpDagAdj G ι j q)
/-- Ancestor classification (`L2260`) relative to root edge `e_j = (u_j, v_j)`. -/
inductive VPAncestor : Type | none | onlyU | onlyV | both deriving DecidableEq
/-- Ancestor classification of a vertex `x` relative to the root edge `(u_j, v_j)`. -/
noncomputable def vpAncestor (G : SimpleGraph V) [Fintype G.edgeSet]
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (j : Fin G.cyclomaticNumber) (x : V) :
    VPAncestor := by
  classical exact if ¬ G.Reachable (chordU ι j) x then .none
    else if G.dist x (chordU ι j) < G.dist x (chordV ι j) then .onlyU
    else if G.dist x (chordV ι j) < G.dist x (chordU ι j) then .onlyV else .both
/-- `vpValid G ι j p` (`L2268`): `p` has no strict shortest-path `.both` ancestor. -/
def vpValid (G : SimpleGraph V) [Fintype G.edgeSet]
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (j : Fin G.cyclomaticNumber)
    (p : V) : Prop :=
  ¬ ∃ z : V, z ≠ p ∧ vpAncestor G ι j z = .both ∧ G.Reachable z p ∧
    edgeDist G (chordU ι j) (chordV ι j) z + G.dist z p = edgeDist G (chordU ι j) (chordV ι j) p
private noncomputable def numValidShortestPathsAux (G : SimpleGraph V) [Fintype G.edgeSet]
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (j : Fin G.cyclomaticNumber) : ℕ → V → ℕ
  | 0, x => by classical exact if G.Reachable (chordU ι j) x then 1 else 0
  | d + 1, x => by classical exact if ¬ G.Reachable (chordU ι j) x then 0
      else ∑ y ∈ vpDagParents G ι j x, numValidShortestPathsAux G ι j d y
/-- Recursive number of valid shortest paths from `x` to `{u_j, v_j}` in `G` (`alg:vis_fam`). -/
noncomputable def numValidShortestPaths (G : SimpleGraph V) [Fintype G.edgeSet]
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (j : Fin G.cyclomaticNumber) (x : V) : ℕ :=
  numValidShortestPathsAux G ι j (edgeDist G (chordU ι j) (chordV ι j) x) x
/-- Predicate for `l : List V` to represent a valid shortest walk avoiding chords `e_k` (`k > j`).
-/
def IsValidShortestWalk (G : SimpleGraph V) [Fintype G.edgeSet]
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (j : Fin G.cyclomaticNumber)
    (x : V) (l : List V) : Prop :=
  G.Reachable (chordU ι j) x ∧ l.length = edgeDist G (chordU ι j) (chordV ι j) x + 1 ∧
  l.head? = some x ∧ (l.getLast? = some (chordU ι j) ∨ l.getLast? = some (chordV ι j)) ∧
  ∀ (i : ℕ) (hi : i + 1 < l.length),
    G.Adj l[i] l[i + 1] ∧ ¬ IsForbiddenChord ι j s(l[i], l[i + 1])
/-- Finite set of valid shortest walks from `x` to `{u_j, v_j}` avoiding chords `e_k` (`k > j`). -/
noncomputable def validShortestWalks (G : SimpleGraph V) [Fintype G.edgeSet]
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (j : Fin G.cyclomaticNumber) (x : V) :
    Finset (List V) := by
  classical exact ((Finset.univ : Finset (Fin (edgeDist G (chordU ι j) (chordV ι j) x + 1) →
    V)).image List.ofFn).filter (IsValidShortestWalk G ι j x)
/-- Valid shortest walks from `x` ending specifically at `u_j = chordU ι j`. -/
noncomputable def validShortestWalksU (G : SimpleGraph V) [Fintype G.edgeSet]
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (j : Fin G.cyclomaticNumber) (x : V) :
    Finset (List V) := (validShortestWalks G ι j x).filter fun l ↦ l.getLast? = some (chordU ι j)
/-- Valid shortest walks from `x` ending specifically at `v_j = chordV ι j`. -/
noncomputable def validShortestWalksV (G : SimpleGraph V) [Fintype G.edgeSet]
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (j : Fin G.cyclomaticNumber) (x : V) :
    Finset (List V) := (validShortestWalks G ι j x).filter fun l ↦ l.getLast? = some (chordV ι j)
/-- Count `n₁` of valid shortest paths from `p` to `u_j` in `alg:vis_fam` (L2105). -/
noncomputable def numValidShortestPathsFromU (G : SimpleGraph V) [Fintype G.edgeSet]
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (j : Fin G.cyclomaticNumber) (p : V) : ℕ :=
  ∑ y ∈ (vpDagParents G ι j p).filter (fun y ↦ vpAncestor G ι j y = .onlyU),
    numValidShortestPaths G ι j y
/-- Count `n₂` of valid shortest paths from `p` to `v_j` in `alg:vis_fam` (L2106). -/
noncomputable def numValidShortestPathsFromV (G : SimpleGraph V) [Fintype G.edgeSet]
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (j : Fin G.cyclomaticNumber) (p : V) : ℕ :=
  ∑ y ∈ (vpDagParents G ι j p).filter (fun y ↦ vpAncestor G ι j y = .onlyV),
    numValidShortestPaths G ι j y
/-- Single-step backtracking transition probability `num_paths[nxt] / num_paths[cur]` in $D_j$. -/
noncomputable def dagStepProb (G : SimpleGraph V) [Fintype G.edgeSet]
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (j : Fin G.cyclomaticNumber)
    (cur nxt : V) : ℝ := by
  classical exact if vpDagAdj G ι j cur nxt ∧ 0 < numValidShortestPaths G ι j cur then
    (numValidShortestPaths G ι j nxt : ℝ) / (numValidShortestPaths G ι j cur : ℝ) else 0
/-- Random DAG backtracking path probability (`fig:rand_fam_backtrack`, L2957–2958). -/
noncomputable def dagBacktrackProb (G : SimpleGraph V) [Fintype G.edgeSet]
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (j : Fin G.cyclomaticNumber) : List V → ℝ
  | [] => 1 | [_] => 1
  | cur :: nxt :: rest => dagStepProb G ι j cur nxt * dagBacktrackProb G ι j (nxt :: rest)
end AlgorithmVisFamDAGDefs

section AlgorithmVisFamDAGTheorems

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {T : Finset (Sym2 V)}

@[simp] lemma mem_vpDagParents_iff {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {q p : V} :
    p ∈ vpDagParents G ι j q ↔ vpDagAdj G ι j q p := by classical simp [vpDagParents]
lemma vpDagAdj_edgeDist_lt {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {q p : V} (h : vpDagAdj G ι j q p) :
    edgeDist G (chordU ι j) (chordV ι j) p < edgeDist G (chordU ι j) (chordV ι j) q := by
  have := h.2.1; omega

/-- Acyclicity of `vpDagAdj G ι j`: `vpDagAdj` admits no directed cycles. -/
theorem vpDagAdj_acyclic (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (j : Fin G.cyclomaticNumber) : ∀ x : V, ¬ Relation.TransGen (vpDagAdj G ι j) x x := by
  have hlt : ∀ {a b : V}, Relation.TransGen (vpDagAdj G ι j) a b →
      edgeDist G (chordU ι j) (chordV ι j) b < edgeDist G (chordU ι j) (chordV ι j) a := by
    intro a b hab; induction hab with
    | single h => exact vpDagAdj_edgeDist_lt h
    | tail _ hbc ih => exact (vpDagAdj_edgeDist_lt hbc).trans ih
  exact fun x hxx ↦ lt_irrefl _ (hlt hxx)

lemma vpAncestor_chordU (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (j : Fin G.cyclomaticNumber) : vpAncestor G ι j (chordU ι j) = .onlyU := by
  classical dsimp only [vpAncestor]
  simp [(chordU_adj_chordV ι j).reachable.pos_dist_of_ne (chordU_ne_chordV ι j)]
lemma vpAncestor_chordV (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (j : Fin G.cyclomaticNumber) : vpAncestor G ι j (chordV ι j) = .onlyV := by
  classical have hr := (chordU_adj_chordV ι j).reachable
  dsimp only [vpAncestor]; simp [hr, hr.symm.pos_dist_of_ne (chordU_ne_chordV ι j).symm]
lemma vpAncestor_ne_none_of_reachable {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {x : V} (hr : G.Reachable (chordU ι j) x) :
    vpAncestor G ι j x ≠ .none := by classical dsimp only [vpAncestor]; split_ifs <;> simp_all
lemma vpAncestor_eq_onlyU_iff {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {x : V} : vpAncestor G ι j x = .onlyU ↔
      G.Reachable (chordU ι j) x ∧ G.dist x (chordU ι j) < G.dist x (chordV ι j) := by
  classical dsimp only [vpAncestor]; split_ifs <;> simp_all
lemma vpAncestor_eq_onlyV_iff {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {x : V} : vpAncestor G ι j x = .onlyV ↔
      G.Reachable (chordU ι j) x ∧ G.dist x (chordV ι j) < G.dist x (chordU ι j) := by
  classical dsimp only [vpAncestor]
  by_cases hr : G.Reachable (chordU ι j) x; swap; · simp [hr]
  by_cases h2 : G.dist x (chordU ι j) < G.dist x (chordV ι j)
  · simp only [hr, not_true_eq_false, ↓reduceIte, h2, reduceCtorEq, true_and, false_iff]; omega
  · by_cases h3 : G.dist x (chordV ι j) < G.dist x (chordU ι j) <;> simp [hr, h2, h3]
lemma vpAncestor_eq_both_iff {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {x : V} : vpAncestor G ι j x = .both ↔
      G.Reachable (chordU ι j) x ∧ G.dist x (chordU ι j) = G.dist x (chordV ι j) := by
  classical dsimp only [vpAncestor]
  by_cases hr : G.Reachable (chordU ι j) x; swap; · simp [hr]
  by_cases h2 : G.dist x (chordU ι j) < G.dist x (chordV ι j)
  · simp only [hr, not_true_eq_false, ↓reduceIte, h2, reduceCtorEq, true_and, false_iff]; omega
  · by_cases h3 : G.dist x (chordV ι j) < G.dist x (chordU ι j)
    · simp only [hr, not_true_eq_false, ↓reduceIte, h2, h3, reduceCtorEq, true_and, false_iff]
      omega
    · simp only [hr, not_true_eq_false, ↓reduceIte, h2, h3, true_and, true_iff]; omega

lemma vpValid_of_vpAncestor_ne_both {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {p : V} (hp : vpAncestor G ι j p ≠ .both) : vpValid G ι j p := by
  intro ⟨z, _, hzboth, hzp, hadd⟩; obtain ⟨huz, hzd⟩ := vpAncestor_eq_both_iff.mp hzboth
  have hdz : edgeDist G (chordU ι j) (chordV ι j) z = G.dist z (chordU ι j) := by
    simp [edgeDist_def, hzd]
  have h1 := hzp.symm.dist_triangle_left (chordU ι j)
  have h2 := hzp.symm.dist_triangle_left (chordV ι j)
  rw [SimpleGraph.dist_comm (G := G) (u := p) (v := z)] at h1 h2
  have hdp : edgeDist G (chordU ι j) (chordV ι j) p =
      min (G.dist p (chordU ι j)) (G.dist p (chordV ι j)) := rfl
  exact hp (vpAncestor_eq_both_iff.mpr ⟨huz.trans hzp, by omega⟩)
lemma vpValid_of_transGen_adj {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {p z : V} (hp : vpValid G ι j p)
    (hpz : Relation.TransGen (vpDagAdj G ι j) p z) : vpAncestor G ι j z ≠ .both := by
  have hsub : ∀ {a b : V}, Relation.TransGen (vpDagAdj G ι j) a b → a ≠ b ∧ G.Reachable b a ∧
      edgeDist G (chordU ι j) (chordV ι j) b + G.dist b a =
        edgeDist G (chordU ι j) (chordV ι j) a := by
    intro a b hab; induction hab with
    | @single b h =>
      exact ⟨h.1.ne, h.1.symm.reachable, by rw [dist_eq_one_iff_adj.mpr h.1.symm, h.2.1]⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨_, hba, hba_dist⟩
      have hcb_dist : G.dist c b = 1 := dist_eq_one_iff_adj.mpr hbc.1.symm
      have htri : G.dist c a ≤ G.dist c b + G.dist b a := hbc.1.symm.reachable.dist_triangle_left a
      have hca_reach : G.Reachable c a := hbc.1.symm.reachable.trans hba
      have hed_tri := edgeDist_triangle G (u := chordU ι j) (v := chordV ι j) hca_reach
      have hed_bc := hbc.2.1
      exact ⟨fun heq ↦ by subst heq; have := vpDagAdj_edgeDist_lt hbc; omega, hca_reach, by omega⟩
  exact fun hzboth ↦ let ⟨hpz_ne, hzp_reach, hdist⟩ := hsub hpz
    hp ⟨z, hpz_ne.symm, hzboth, hzp_reach, hdist⟩

lemma numValidShortestPaths_of_not_reachable {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {x : V} (hx : ¬ G.Reachable (chordU ι j) x) :
    numValidShortestPaths G ι j x = 0 := by
  dsimp only [numValidShortestPaths]
  cases edgeDist G (chordU ι j) (chordV ι j) x <;> simp [numValidShortestPathsAux, hx]
@[simp] lemma numValidShortestPaths_chordU (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (j : Fin G.cyclomaticNumber) : numValidShortestPaths G ι j (chordU ι j) = 1 := by
  simp [numValidShortestPaths, numValidShortestPathsAux]
@[simp] lemma numValidShortestPaths_chordV (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (j : Fin G.cyclomaticNumber) : numValidShortestPaths G ι j (chordV ι j) = 1 := by
  simp [numValidShortestPaths, numValidShortestPathsAux, (chordU_adj_chordV ι j).reachable]

/-- Recursive DAG path-counting identity (`alg:vis_fam`, L2282). -/
theorem numValidShortestPaths_eq_sum {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {x : V} (hr : G.Reachable (chordU ι j) x)
    (hnu : x ≠ chordU ι j) (hnv : x ≠ chordV ι j) :
    numValidShortestPaths G ι j x = ∑ y ∈ vpDagParents G ι j x, numValidShortestPaths G ι j y := by
  have hd_pos : 0 < edgeDist G (chordU ι j) (chordV ι j) x := by
    by_contra h0; have hz0 : edgeDist G (chordU ι j) (chordV ι j) x = 0 := by omega
    simp only [edgeDist_def, Nat.min_eq_zero_iff] at hz0
    exact hz0.elim (fun hdu ↦ hnu ((hr.symm.dist_eq_zero_iff).mp hdu))
      (fun hdv ↦ hnv (((hr.symm.trans (chordU_adj_chordV ι j).reachable).dist_eq_zero_iff).mp hdv))
  obtain ⟨d, hd⟩ : ∃ d, edgeDist G (chordU ι j) (chordV ι j) x = d + 1 :=
    ⟨edgeDist G (chordU ι j) (chordV ι j) x - 1, by omega⟩
  rw [numValidShortestPaths, hd]; simp only [numValidShortestPathsAux, hr, not_true_eq_false,
    ↓reduceIte]
  refine Finset.sum_congr rfl fun y hy ↦ ?_; have := (mem_vpDagParents_iff.mp hy).2.1
  rw [numValidShortestPaths, show edgeDist G (chordU ι j) (chordV ι j) y = d by omega]

lemma mem_validShortestWalks_iff {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {x : V} {l : List V} :
    l ∈ validShortestWalks G ι j x ↔ IsValidShortestWalk G ι j x l := by
  classical simp only [validShortestWalks, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and, and_iff_right_iff_imp]
  exact fun hl ↦ ⟨fun i ↦ l[i.1]'(by have := hl.2.1; omega),
    List.ext_getElem (by simp [hl.2.1]) fun _ _ _ ↦ List.getElem_ofFn _⟩
private lemma isValidShortestWalk_dist_le {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {x : V} {l : List V}
    (hl : IsValidShortestWalk G ι j x l) (k m : ℕ) (hkm : k + m + 1 = l.length) :
    G.dist (l[k]'(by omega)) (l[k + m]'(by omega)) ≤ m := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have hadj := (hl.2.2.2.2 k (by omega)).1
    have htri := hadj.reachable.dist_triangle_left (l[k + (m + 1)]'(by omega))
    rw [dist_eq_one_iff_adj.mpr hadj] at htri; have hih := ih (k + 1) (by omega)
    rw [show l[k + 1 + m]'(by omega) = l[k + (m + 1)]'(by omega) by congr 1; omega] at hih; omega
private lemma isValidShortestWalk_cons_inv {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {z y : V} {t : List V} {d : ℕ}
    (hz : edgeDist G (chordU ι j) (chordV ι j) z = d + 1)
    (hvl : IsValidShortestWalk G ι j z (z :: y :: t)) :
    vpDagAdj G ι j z y ∧ IsValidShortestWalk G ι j y (y :: t) := by
  have hrz := hvl.1; have hlen : (z :: y :: t).length = d + 2 := by rw [hvl.2.1, hz]
  have hadj0 : G.Adj z y ∧ ¬ IsForbiddenChord ι j s(z, y) := hvl.2.2.2.2 0 (by simp)
  have hed_y : edgeDist G (chordU ι j) (chordV ι j) y = d := by
    have hle := isValidShortestWalk_dist_le hvl 1 d (by simp [hlen]; omega)
    have hgl := hvl.2.2.2.1; rw [List.getLast?_eq_some_getLast (by simp)] at hgl
    have hidx : (z :: y :: t).getLast (by simp) =
        (z :: y :: t)[1 + d]'(by simp [hlen]; omega) := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    have hy_le : edgeDist G (chordU ι j) (chordV ι j) y ≤ d := by
      rcases hgl with hu | hv <;> [have he := hidx ▸ Option.some.inj hu;
        have he := hidx ▸ Option.some.inj hv] <;> rw [he] at hle
      · exact (edgeDist_le_left G _ _ y).trans hle
      · exact (edgeDist_le_right G _ _ y).trans hle
    have hy_ge := edgeDist_adj_le G (u := chordU ι j) (v := chordV ι j) hadj0.1.symm
      (hrz.trans hadj0.1.reachable)
    rw [hz] at hy_ge; omega
  exact ⟨⟨hadj0.1, by rw [hz, hed_y], by simpa [Sym2.eq_swap] using hadj0.2⟩,
    hrz.trans hadj0.1.reachable, by simp only [List.length_cons] at hlen ⊢; rw [hed_y]; omega,
    rfl, by simpa using hvl.2.2.2.1, fun i hi ↦ hvl.2.2.2.2 (i + 1) (by simp at hi ⊢; omega)⟩

private lemma validShortestWalks_eq_biUnion_cons {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {z : V} {d : ℕ}
    (hz : edgeDist G (chordU ι j) (chordV ι j) z = d + 1) (hrz : G.Reachable (chordU ι j) z) :
    validShortestWalks G ι j z =
      (vpDagParents G ι j z).biUnion fun y ↦ (validShortestWalks G ι j y).image (List.cons z) := by
  ext l; simp only [Finset.mem_biUnion, mem_vpDagParents_iff, Finset.mem_image]
  refine ⟨fun hl ↦ ?_, fun ⟨y, hdag, l', hl', heq⟩ ↦ ?_⟩
  · have hvl := mem_validShortestWalks_iff.mp hl
    have hlen : l.length = d + 2 := by rw [hvl.2.1, hz]
    rcases l with _ | ⟨a, _ | ⟨y, t⟩⟩; · simp at hlen
    · simp at hlen
    · have ha : a = z := by simpa using hvl.2.2.1
      subst ha; obtain ⟨hdag, hv_tail⟩ := isValidShortestWalk_cons_inv hz hvl
      exact ⟨y, hdag, y :: t, mem_validShortestWalks_iff.mpr hv_tail, rfl⟩
  · subst heq; have hvl' := mem_validShortestWalks_iff.mp hl'
    have hy_ed : edgeDist G (chordU ι j) (chordV ι j) y = d := by have := hdag.2.1; omega
    have hl'_len : l'.length = d + 1 := by rw [hvl'.2.1, hy_ed]
    rcases l' with _ | ⟨y', t⟩; · simp at hl'_len
    have hy' : y' = y := by simpa using hvl'.2.2.1
    subst hy'
    refine mem_validShortestWalks_iff.mpr ⟨hrz,
      by simp only [List.length_cons] at hl'_len ⊢; omega,
      rfl, by simpa using hvl'.2.2.2.1, fun i hi ↦ ?_⟩
    cases i with
    | zero => exact ⟨hdag.1, fun hf ↦ hdag.2.2 (by simpa [Sym2.eq_swap] using hf)⟩
    | succ k => exact hvl'.2.2.2.2 k (by simp only [List.length_cons] at hi ⊢; omega)

private lemma pairwiseDisjoint_image_cons_validShortestWalks
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (j : Fin G.cyclomaticNumber) (z : V)
    (P : List V → Prop) [DecidablePred P] (S : Finset V) :
    (S : Set V).PairwiseDisjoint fun y ↦
      ((validShortestWalks G ι j y).filter P).image (List.cons z) := by
  intro y₁ _ y₂ _ hne; refine Finset.disjoint_left.mpr fun l hl1 hl2 ↦ ?_
  obtain ⟨l₁, hl₁, rfl⟩ := Finset.mem_image.mp hl1
  obtain ⟨l₂, hl₂, heq⟩ := Finset.mem_image.mp hl2
  rcases List.cons.inj heq with ⟨_, rfl⟩
  have hh1 := (mem_validShortestWalks_iff.mp (Finset.mem_filter.mp hl₁).1).2.2.1
  have hh2 := (mem_validShortestWalks_iff.mp (Finset.mem_filter.mp hl₂).1).2.2.1
  exact hne (Option.some.inj (hh1.symm.trans hh2))

/-- Exact combinatorial correctness of `numValidShortestPaths`. -/
theorem numValidShortestPaths_eq_card_validShortestWalks
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (j : Fin G.cyclomaticNumber) (x : V) :
    numValidShortestPaths G ι j x = (validShortestWalks G ι j x).card := by
  classical
  have hmain : ∀ d : ℕ, ∀ z : V, edgeDist G (chordU ι j) (chordV ι j) z = d →
      numValidShortestPathsAux G ι j d z = (validShortestWalks G ι j z).card := fun d ↦ by
    induction d with
    | zero =>
      intro z hz; by_cases hrz : G.Reachable (chordU ι j) z
      · have hzu_or_v : z = chordU ι j ∨ z = chordV ι j := by
          simp only [edgeDist_def, Nat.min_eq_zero_iff] at hz
          exact hz.elim (fun hdu ↦ Or.inl ((hrz.symm.dist_eq_zero_iff).mp hdu))
            (fun hdv ↦ Or.inr
              (((hrz.symm.trans (chordU_adj_chordV ι j).reachable).dist_eq_zero_iff).mp hdv))
        have hset : validShortestWalks G ι j z = {([z] : List V)} := by
          ext l; rw [mem_validShortestWalks_iff, Finset.mem_singleton]
          refine ⟨fun hl ↦ ?_, fun h ↦ ?_⟩
          · have hlen : l.length = 1 := by rw [hl.2.1, hz]
            rcases l with _ | ⟨a, _ | ⟨_, _⟩⟩; · simp at hlen
            · exact congrArg (· :: []) (by simpa using hl.2.2.1)
            · simp at hlen
          · subst h; refine ⟨hrz, by simp [hz], by simp, ?_, fun i hi ↦ by simp at hi⟩
            rcases hzu_or_v with rfl | rfl <;> simp
        rw [hset, Finset.card_singleton]; simp only [numValidShortestPathsAux, hrz, ↓reduceIte]
      · rw [Finset.eq_empty_iff_forall_notMem.mpr fun _ hl ↦
          hrz (mem_validShortestWalks_iff.mp hl).1]
        simp only [Finset.card_empty, numValidShortestPathsAux, hrz, ↓reduceIte]
    | succ d ih =>
      intro z hz; by_cases hrz : G.Reachable (chordU ι j) z
      · simp only [numValidShortestPathsAux, hrz, not_true_eq_false, ↓reduceIte]
        rw [validShortestWalks_eq_biUnion_cons hz hrz]
        have htr : ∀ y, (validShortestWalks G ι j y).filter (fun _ ↦ True) =
            validShortestWalks G ι j y := fun y ↦ Finset.filter_true_of_mem fun _ _ ↦ trivial
        have hdisj : ((vpDagParents G ι j z : Set V).PairwiseDisjoint fun y ↦
            (validShortestWalks G ι j y).image (List.cons z)) := by
          simpa only [htr] using pairwiseDisjoint_image_cons_validShortestWalks ι j z
            (fun _ ↦ True) (vpDagParents G ι j z)
        rw [Finset.card_biUnion hdisj]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2)]
        exact ih y (by have := (mem_vpDagParents_iff.mp hy).2.1; omega)
      · rw [Finset.eq_empty_iff_forall_notMem.mpr fun _ hl ↦
          hrz (mem_validShortestWalks_iff.mp hl).1]
        simp only [Finset.card_empty, numValidShortestPathsAux, hrz, not_false_eq_true, ↓reduceIte]
  exact hmain _ x rfl

private lemma not_getLast_eq_of_edgeDist_lt_dist {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {x r : V}
    (hlt : edgeDist G (chordU ι j) (chordV ι j) x < G.dist x r)
    {l : List V} (hl : l ∈ validShortestWalks G ι j x) : l.getLast? ≠ some r := by
  intro hgl; have hvl := mem_validShortestWalks_iff.mp hl; have hlen := hvl.2.1
  have hne_nil : l ≠ [] := fun h ↦ by simp [h] at hlen
  have hd := isValidShortestWalk_dist_le hvl 0 (edgeDist G (chordU ι j) (chordV ι j) x) (by omega)
  have h0 : l[0]'(by omega) = x := by
    cases l with | nil => contradiction | cons a _ => simpa using hvl.2.2.1
  have hlast : l[0 + edgeDist G (chordU ι j) (chordV ι j) x]'(by omega) = r := by
    rw [List.getLast?_eq_some_getLast hne_nil] at hgl
    have hidx : l.getLast hne_nil = l[0 + edgeDist G (chordU ι j) (chordV ι j) x]'(by omega) := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    exact hidx ▸ Option.some.inj hgl
  rw [h0, hlast] at hd; omega
/-- When `vpAncestor G ι j x = .onlyU`, every valid shortest walk from `x` ends at `u_j`. -/
theorem validShortestWalksU_of_onlyU {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {x : V} (hx : vpAncestor G ι j x = .onlyU) :
    validShortestWalksU G ι j x = validShortestWalks G ι j x := by
  obtain ⟨_, hlt⟩ := vpAncestor_eq_onlyU_iff.mp hx
  have hed : edgeDist G (chordU ι j) (chordV ι j) x < G.dist x (chordV ι j) := by
    simp only [edgeDist_def]; omega
  ext l; simp only [validShortestWalksU, Finset.mem_filter, and_iff_left_iff_imp]
  exact fun hl ↦ (mem_validShortestWalks_iff.mp hl).2.2.2.1.resolve_right
    (not_getLast_eq_of_edgeDist_lt_dist hed hl)
/-- When `vpAncestor G ι j x = .onlyV`, every valid shortest walk from `x` ends at `v_j`. -/
theorem validShortestWalksV_of_onlyV {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {x : V} (hx : vpAncestor G ι j x = .onlyV) :
    validShortestWalksV G ι j x = validShortestWalks G ι j x := by
  obtain ⟨_, hlt⟩ := vpAncestor_eq_onlyV_iff.mp hx
  have hed : edgeDist G (chordU ι j) (chordV ι j) x < G.dist x (chordU ι j) := by
    simp only [edgeDist_def]; omega
  ext l; simp only [validShortestWalksV, Finset.mem_filter, and_iff_left_iff_imp]
  exact fun hl ↦ (mem_validShortestWalks_iff.mp hl).2.2.2.1.resolve_left
    (not_getLast_eq_of_edgeDist_lt_dist hed hl)
lemma card_validShortestWalksU_of_onlyU {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {x : V} (hx : vpAncestor G ι j x = .onlyU) :
    (validShortestWalksU G ι j x).card = numValidShortestPaths G ι j x := by
  rw [validShortestWalksU_of_onlyU hx, numValidShortestPaths_eq_card_validShortestWalks]
lemma card_validShortestWalksV_of_onlyV {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {x : V} (hx : vpAncestor G ι j x = .onlyV) :
    (validShortestWalksV G ι j x).card = numValidShortestPaths G ι j x := by
  rw [validShortestWalksV_of_onlyV hx, numValidShortestPaths_eq_card_validShortestWalks]
private lemma card_validShortestWalks_filter_of_both
    {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)} {j : Fin G.cyclomaticNumber} {p : V}
    (r : V) (anc : VPAncestor) (hboth : vpAncestor G ι j p = .both)
    (hmatch : ∀ {y : V}, vpDagAdj G ι j p y →
      (vpAncestor G ι j y = anc →
        ((validShortestWalks G ι j y).filter fun l ↦ l.getLast? = some r).card =
          numValidShortestPaths G ι j y) ∧
      (vpAncestor G ι j y ≠ anc →
        (validShortestWalks G ι j y).filter (fun l ↦ l.getLast? = some r) = ∅)) :
    ((validShortestWalks G ι j p).filter fun l ↦ l.getLast? = some r).card =
      ∑ y ∈ (vpDagParents G ι j p).filter (fun y ↦ vpAncestor G ι j y = anc),
        numValidShortestPaths G ι j y := by
  obtain ⟨hrp, hdist⟩ := vpAncestor_eq_both_iff.mp hboth
  have hp_ne_u : p ≠ chordU ι j := fun h ↦ by
    rw [h, vpAncestor_chordU] at hboth; exact VPAncestor.noConfusion hboth
  have hed_pos : 0 < edgeDist G (chordU ι j) (chordV ι j) p := by
    rw [edgeDist_def, ← hdist, min_self]; exact hrp.symm.pos_dist_of_ne hp_ne_u
  obtain ⟨d, hd⟩ : ∃ d, edgeDist G (chordU ι j) (chordV ι j) p = d + 1 :=
    ⟨edgeDist G (chordU ι j) (chordV ι j) p - 1, by omega⟩
  have hfilt : (validShortestWalks G ι j p).filter (fun l ↦ l.getLast? = some r) =
      (vpDagParents G ι j p).biUnion fun y ↦
        ((validShortestWalks G ι j y).filter fun l ↦ l.getLast? = some r).image (List.cons p) := by
    rw [validShortestWalks_eq_biUnion_cons hd hrp, Finset.filter_biUnion]
    refine Finset.biUnion_congr rfl fun y _ ↦ ?_; ext l; simp only [Finset.mem_filter, mem_image]
    refine ⟨fun ⟨⟨l', hl', heq⟩, hgl⟩ ↦ ?_, fun ⟨l', ⟨hl', hgl⟩, heq⟩ ↦ ?_⟩ <;>
      (subst heq; have hne : l' ≠ [] := fun h ↦ by
        have := (mem_validShortestWalks_iff.mp hl').2.1; simp [h] at this)
    · exact ⟨l', ⟨hl', by simpa [List.getLast?_cons_of_ne_nil hne] using hgl⟩, rfl⟩
    · exact ⟨⟨l', hl', rfl⟩, by simpa [List.getLast?_cons_of_ne_nil hne] using hgl⟩
  rw [hfilt, Finset.card_biUnion (pairwiseDisjoint_image_cons_validShortestWalks ι j p _ _),
    ← Finset.sum_filter_add_sum_filter_not (vpDagParents G ι j p)
      (fun y ↦ vpAncestor G ι j y = anc)]
  have hzero : ∑ y ∈ (vpDagParents G ι j p).filter (fun y ↦ ¬ vpAncestor G ι j y = anc),
      (((validShortestWalks G ι j y).filter fun l ↦ l.getLast? = some r).image
        (List.cons p)).card = 0 := Finset.sum_eq_zero fun y hy ↦ by
    rcases Finset.mem_filter.mp hy with ⟨hy_dag, hne_anc⟩
    rw [(hmatch (mem_vpDagParents_iff.mp hy_dag)).2 hne_anc, Finset.image_empty, Finset.card_empty]
  rw [hzero, add_zero]; refine Finset.sum_congr rfl fun y hy ↦ ?_
  rcases Finset.mem_filter.mp hy with ⟨hy_dag, heq_anc⟩
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
    (hmatch (mem_vpDagParents_iff.mp hy_dag)).1 heq_anc]
/-- Path-count formula `n₁` for valid equidistant nodes (`alg:vis_fam`, L2105). -/
theorem card_validShortestWalksU_of_both {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {p : V}
    (hval : vpValid G ι j p) (hboth : vpAncestor G ι j p = .both) :
    (validShortestWalksU G ι j p).card = numValidShortestPathsFromU G ι j p := by
  obtain ⟨hrp, _⟩ := vpAncestor_eq_both_iff.mp hboth
  refine card_validShortestWalks_filter_of_both (chordU ι j) .onlyU hboth fun {y} hdag ↦
    ⟨fun hU ↦ card_validShortestWalksU_of_onlyU hU, fun hnU ↦ ?_⟩
  have hnb := vpValid_of_transGen_adj hval (.single hdag)
  have hnn := vpAncestor_ne_none_of_reachable (j := j) (hrp.trans hdag.1.reachable)
  have hV : vpAncestor G ι j y = .onlyV := by cases h : vpAncestor G ι j y <;> simp_all
  rw [Finset.filter_eq_empty_iff]; intro l hl hglU
  have hlV : l ∈ validShortestWalksV G ι j y := (validShortestWalksV_of_onlyV hV).symm ▸ hl
  exact chordU_ne_chordV ι j (Option.some.inj (hglU.symm.trans (Finset.mem_filter.mp hlV).2))
/-- Path-count formula `n₂` for valid equidistant nodes (`alg:vis_fam`, L2106). -/
theorem card_validShortestWalksV_of_both {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {p : V}
    (hval : vpValid G ι j p) (hboth : vpAncestor G ι j p = .both) :
    (validShortestWalksV G ι j p).card = numValidShortestPathsFromV G ι j p := by
  obtain ⟨hrp, _⟩ := vpAncestor_eq_both_iff.mp hboth
  refine card_validShortestWalks_filter_of_both (chordV ι j) .onlyV hboth fun {y} hdag ↦
    ⟨fun hV ↦ card_validShortestWalksV_of_onlyV hV, fun hnV ↦ ?_⟩
  have hnb := vpValid_of_transGen_adj hval (.single hdag)
  have hnn := vpAncestor_ne_none_of_reachable (j := j) (hrp.trans hdag.1.reachable)
  have hU : vpAncestor G ι j y = .onlyU := by cases h : vpAncestor G ι j y <;> simp_all
  rw [Finset.filter_eq_empty_iff]; intro l hl hglV
  have hlU : l ∈ validShortestWalksU G ι j y := (validShortestWalksU_of_onlyU hU).symm ▸ hl
  exact chordU_ne_chordV ι j (Option.some.inj ((Finset.mem_filter.mp hlU).2.symm.trans hglV))
/-- Product expression for `dagBacktrackProb` over consecutive transitions of `l`. -/
theorem dagBacktrackProb_eq_prod (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (j : Fin G.cyclomaticNumber) (l : List V) :
    dagBacktrackProb G ι j l = ∏ i : Fin (l.length - 1),
      dagStepProb G ι j (l[i.1]'(by omega)) (l[i.1 + 1]'(by omega)) := by
  induction l with
  | nil => simp [dagBacktrackProb]
  | cons a rest ih => cases rest with
    | nil => simp [dagBacktrackProb]
    | cons b tail =>
      simp only [dagBacktrackProb, List.length_cons, Nat.add_one_sub_one]
      rw [Fin.prod_univ_succ, ih]; rfl
/-- **Uniformity of DAG random backtracking (`fig:rand_fam_backtrack`, L2957–2958)**. -/
theorem dagBacktrackProb_eq_inv_numValidShortestPaths
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (j : Fin G.cyclomaticNumber) {x : V} {l : List V} (hl : l ∈ validShortestWalks G ι j x) :
    dagBacktrackProb G ι j l = 1 / (numValidShortestPaths G ι j x : ℝ) := by
  classical
  have hmain : ∀ d : ℕ, ∀ z : V, ∀ w : List V,
      edgeDist G (chordU ι j) (chordV ι j) z = d → w ∈ validShortestWalks G ι j z →
      dagBacktrackProb G ι j w = 1 / (numValidShortestPaths G ι j z : ℝ) := fun d ↦ by
    induction d with
    | zero =>
      intro z w hz hw; have hvw := mem_validShortestWalks_iff.mp hw
      have hlen : w.length = 1 := by rw [hvw.2.1, hz]
      have hcard : numValidShortestPaths G ι j z = 1 := by
        rw [numValidShortestPaths, hz]; simp only [numValidShortestPathsAux, hvw.1, ↓reduceIte]
      rcases w with _ | ⟨_, _ | _⟩ <;> simp [dagBacktrackProb, hcard] at hlen ⊢
    | succ d ih =>
      intro z w hz hw; have hvw := mem_validShortestWalks_iff.mp hw
      have hlen : w.length = d + 2 := by rw [hvw.2.1, hz]
      rcases w with _ | ⟨a, _ | ⟨y, t⟩⟩; · simp at hlen
      · simp at hlen
      · have ha : a = z := by simpa using hvw.2.2.1
        subst ha; obtain ⟨hdag, hv_tail⟩ := isValidShortestWalk_cons_inv hz hvw
        have hy_ed : edgeDist G (chordU ι j) (chordV ι j) y = d := by have := hdag.2.1; omega
        have htail_mem : y :: t ∈ validShortestWalks G ι j y :=
          mem_validShortestWalks_iff.mpr hv_tail
        have hz_pos : 0 < numValidShortestPaths G ι j a := by
          rw [numValidShortestPaths_eq_card_validShortestWalks]
          exact Finset.card_pos.mpr ⟨a :: y :: t, hw⟩
        have hy_pos : 0 < numValidShortestPaths G ι j y := by
          rw [numValidShortestPaths_eq_card_validShortestWalks]
          exact Finset.card_pos.mpr ⟨y :: t, htail_mem⟩
        simp only [dagBacktrackProb, dagStepProb, hdag, hz_pos, and_self, ↓reduceIte,
          ih y _ hy_ed htail_mem]
        have : (numValidShortestPaths G ι j y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy_pos.ne'
        have : (numValidShortestPaths G ι j a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz_pos.ne'
        field_simp
  exact hmain _ x l rfl hl
/-- Total probability mass of `dagBacktrackProb` over `validShortestWalks G ι j x` is `1`. -/
theorem sum_dagBacktrackProb_validShortestWalks
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (j : Fin G.cyclomaticNumber) {x : V} (hx : 0 < numValidShortestPaths G ι j x) :
    ∑ l ∈ validShortestWalks G ι j x, dagBacktrackProb G ι j l = 1 := by
  rw [Finset.sum_congr rfl fun _ hl ↦ dagBacktrackProb_eq_inv_numValidShortestPaths ι j hl,
    Finset.sum_const, nsmul_eq_mul, ← numValidShortestPaths_eq_card_validShortestWalks ι j x]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hx.ne')
/-- **Invalid descendants produce only non-relevant cycles** (`Fig. ModVisFamInfo`(b), L2164). -/
theorem not_mem_relevantCycles_of_not_vpValid
    {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {j : Fin G.cyclomaticNumber} {p : V} {C : G.cycleSpace}
    (hC : C ∈ OddVpFamily G ι j p) (hinv : ¬ vpValid G ι j p) : C ∉ RelevantCycles G := by
  have hlenC := oddVpFamily_length_eq hC
  rcases hC with ⟨hdist_p, P₁, P₂, hc, hP1_len, hP2_len, _, _, rfl⟩
  dsimp only [vpValid] at hinv; push Not at hinv
  rcases hinv with ⟨p₁, hp1_ne, hp1_both, hp1_reach, hadd_ed⟩
  obtain ⟨hp1_ru, hp1_dist⟩ := vpAncestor_eq_both_iff.mp hp1_both
  have hed1 : edgeDist G (chordU ι j) (chordV ι j) p₁ = G.dist p₁ (chordU ι j) := by
    simp [edgeDist_def, hp1_dist]
  have hed2 : edgeDist G (chordU ι j) (chordV ι j) p = G.dist p (chordU ι j) := by
    simp [edgeDist_def, hdist_p]
  obtain ⟨R₁, hR1⟩ := hp1_ru.exists_walk_length_eq_dist
  obtain ⟨R₂, hR2⟩ :=
    ((chordU_adj_chordV ι j).symm.reachable.trans hp1_ru).exists_walk_length_eq_dist
  obtain ⟨Q, hQ⟩ := hp1_reach.exists_walk_length_eq_dist
  have hR1_len : R₁.length = G.dist p₁ (chordU ι j) := hR1.trans SimpleGraph.dist_comm
  have hR2_len : R₂.length = G.dist p₁ (chordU ι j) :=
    (hR2.trans SimpleGraph.dist_comm).trans hp1_dist.symm
  have hQ_pos : 0 < Q.length := hQ ▸ (hp1_reach.pos_dist_of_ne hp1_ne)
  have hadd_u : G.dist p₁ (chordU ι j) + Q.length = G.dist p (chordU ι j) := by
    rw [hQ, ← hed1, ← hed2]; exact hadd_ed
  let hej := (chordU_adj_chordV ι j).symm
  let C₀ := cycleOfThreeWalks (Walk.cons hej Walk.nil) R₂ R₁.reverse
  let C₁ := cycleOfThreeWalks P₁ R₁ Q; let C₂ := cycleOfThreeWalks P₂ R₂ Q
  let cycC := (SimpleCycle.ofWalk (P₁.append (P₂.reverse.append (Walk.cons hej Walk.nil)))
    hc).toCycleSpace
  have hcyc_len : cycleLength cycC = 2 * G.dist p (chordU ι j) + 1 := hlenC
  have hC0_len : cycleLength C₀ < cycleLength cycC := by
    have hle := cycleLength_cycleOfThreeWalks_le (Walk.cons hej Walk.nil) R₂ R₁.reverse
    rw [Walk.length_cons, Walk.length_nil, Walk.length_reverse, hR1_len, hR2_len] at hle
    rw [hcyc_len]; dsimp only [C₀]; omega
  have hC1_len : cycleLength C₁ < cycleLength cycC := by
    have hle := cycleLength_cycleOfThreeWalks_le P₁ R₁ Q
    rw [hP1_len, hR1_len] at hle; rw [hcyc_len]; dsimp only [C₁]; omega
  have hC2_len : cycleLength C₂ < cycleLength cycC := by
    have hle := cycleLength_cycleOfThreeWalks_le P₂ R₂ Q
    rw [hP2_len, ← hdist_p, hR2_len] at hle; rw [hcyc_len]; dsimp only [C₂]; omega
  let S : Finset G.cycleSpace := symmDiff ({C₀} : Finset G.cycleSpace) (symmDiff {C₁} {C₂})
  have hS_sum : (∑ x ∈ S, x) = cycC := by
    rw [sum_symmDiff_zmod2, sum_symmDiff_zmod2, sum_singleton, sum_singleton, sum_singleton]
    apply Subtype.ext; ext e; simp only [Submodule.coe_add, Pi.add_apply]
    dsimp only [C₀, C₁, C₂, cycC]
    rw [cycleOfThreeWalks_coe, cycleOfThreeWalks_coe, cycleOfThreeWalks_coe,
      toCycleSpace_ofWalk_coe_va, walkModTwoVecVA_append, walkModTwoVecVA_append,
      walkModTwoVecVA_reverse, walkModTwoVecVA_reverse]
    simp only [walkModTwoVecVA, add_zero, Pi.add_apply]; exact zmod2_six_cancel _ _ _ _ _ _
  have hS_lt : ∀ x ∈ S, cycleLength x < cycleLength cycC := fun x hx ↦ by
    rcases mem_symmDiff.mp hx with ⟨h0, _⟩ | ⟨h12, _⟩
    · exact Finset.mem_singleton.mp h0 ▸ hC0_len
    · exact (mem_symmDiff.mp h12).elim (fun ⟨h1, _⟩ ↦ Finset.mem_singleton.mp h1 ▸ hC1_len)
        (fun ⟨h2, _⟩ ↦ Finset.mem_singleton.mp h2 ▸ hC2_len)
  exact fun hrel ↦ (mem_relevantCycles_iff_isIrreduciblyRelevant _).mp hrel ⟨S, hS_lt, hS_sum⟩
end AlgorithmVisFamDAGTheorems

section VpFamilyDefs
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Sym2 V)}
/-- Descriptor identifying an odd `(j, p)` or even `(j, p, q)` modified V'-family. -/
inductive VpFamilyId (V : Type*) (ν : ℕ) : Type _
  | odd (j : Fin ν) (p : V) | even (j : Fin ν) (p q : V) deriving DecidableEq
/-- Root chord index of a `VpFamilyId`. -/
def VpFamilyId.root {ν : ℕ} : VpFamilyId V ν → Fin ν | .odd j _ => j | .even j _ _ => j
/-- Canonical decomposition equivalence of `VpFamilyId V ν`. -/
def vpFamilyIdEquiv (V : Type*) (ν : ℕ) : VpFamilyId V ν ≃ (Fin ν × V) ⊕ (Fin ν × V × V) where
  toFun | .odd j p => Sum.inl (j, p) | .even j p q => Sum.inr (j, p, q)
  invFun | Sum.inl (j, p) => .odd j p | Sum.inr (j, p, q) => .even j p q
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl
instance instFintypeVpFamilyId {ν : ℕ} : Fintype (VpFamilyId V ν) :=
  Fintype.ofEquiv _ (vpFamilyIdEquiv V ν).symm
/-- Set of cycles in `G.cycleSpace` belonging to V'-family `f`. -/
def vpFamilySet (G : SimpleGraph V) [Fintype G.edgeSet]
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (f : VpFamilyId V G.cyclomaticNumber) : Set G.cycleSpace :=
  match f with | .odd j p => OddVpFamily G ι j p | .even j p q => EvenVpFamily G ι j p q
/-- Validity predicate for V'-family `f` (`L2268`). -/
def vpFamilyIsValid (G : SimpleGraph V) [Fintype G.edgeSet]
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (f : VpFamilyId V G.cyclomaticNumber) : Prop :=
  match f with | .odd j p => vpValid G ι j p | .even j p q => vpValid G ι j p ∧ vpValid G ι j q
/-- Finite set of all nonempty valid V'-families of `(G, ι)`. -/
noncomputable def validNonemptyVpFamilies (G : SimpleGraph V) [Fintype G.edgeSet]
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) :
    Finset (VpFamilyId V G.cyclomaticNumber) := by
  classical exact Finset.univ.filter fun f ↦ vpFamilyIsValid G ι f ∧ (vpFamilySet G ι f).Nonempty
end VpFamilyDefs

section VpFamilyCardinalityAndR0
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {T : Finset (Sym2 V)}
lemma mem_validNonemptyVpFamilies_iff {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {f : VpFamilyId V G.cyclomaticNumber} :
    f ∈ validNonemptyVpFamilies G ι ↔
      vpFamilyIsValid G ι f ∧ (vpFamilySet G ι f).Nonempty := by
  classical simp [validNonemptyVpFamilies]
lemma vpFamilySet_ne_zero {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {f : VpFamilyId V G.cyclomaticNumber} {C : G.cycleSpace} (hC : C ∈ vpFamilySet G ι f) :
    C ≠ 0 := fun h0 ↦ by
  have h0len : cycleLength C = 0 := by rw [h0, cycleLength_def, cycleEdges_zero, Finset.card_empty]
  cases f <;> [have := oddVpFamily_length_eq hC; have := evenVpFamily_length_eq hC] <;> omega
lemma vpFamilySet_eq_length {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {f : VpFamilyId V G.cyclomaticNumber} {C₁ C₂ : G.cycleSpace}
    (h1 : C₁ ∈ vpFamilySet G ι f) (h2 : C₂ ∈ vpFamilySet G ι f) :
    cycleLength C₁ = cycleLength C₂ := by
  cases f <;> [exact oddVpFamily_eq_length h1 h2; exact evenVpFamily_eq_length h1 h2]

lemma vpFamilySet_diff_shorter {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {f : VpFamilyId V G.cyclomaticNumber} {C₁ C₂ : G.cycleSpace}
    (h1 : C₁ ∈ vpFamilySet G ι f) (h2 : C₂ ∈ vpFamilySet G ι f) :
    ∃ S : Finset G.cycleSpace,
      S.card ≤ 2 ∧ (∀ y ∈ S, cycleLength y < cycleLength C₁) ∧ C₁ = C₂ + ∑ y ∈ S, y := by
  cases f <;> [exact oddVpFamily_diff_shorter h1 h2; exact evenVpFamily_diff_shorter h1 h2]

lemma vpFamilySet_mem_relevantCycles_iff {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {f : VpFamilyId V G.cyclomaticNumber} {C₁ C₂ : G.cycleSpace}
    (h1 : C₁ ∈ vpFamilySet G ι f) (h2 : C₂ ∈ vpFamilySet G ι f) :
    C₁ ∈ RelevantCycles G ↔ C₂ ∈ RelevantCycles G := by
  cases f <;> [exact oddVpFamily_mem_relevantCycles_iff h1 h2;
    exact evenVpFamily_mem_relevantCycles_iff h1 h2]

/-- Every relevant cycle belongs to a nonempty valid V'-family. -/
theorem mem_relevantCycles_exists_validNonemptyVpFamily
    (hT : G.IsSpanningForest (T : Set (Sym2 V))) (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    {C : G.cycleSpace} (hC : C ∈ RelevantCycles G) :
    ∃ f ∈ validNonemptyVpFamilies G ι, C ∈ vpFamilySet G ι f := by
  rcases mem_relevantCycles_exists_vpFamily hT ι hC with ⟨j, p, hp⟩ | ⟨j, p, q, hpq⟩
  · refine ⟨.odd j p, mem_validNonemptyVpFamilies_iff.mpr ⟨?_, ⟨C, hp⟩⟩, hp⟩
    by_contra hinv; exact not_mem_relevantCycles_of_not_vpValid hp hinv hC
  · have hpu : vpAncestor G ι j p ≠ .both := fun heq ↦ by
      have := hpq.1; have := (vpAncestor_eq_both_iff.mp heq).2; omega
    have hqv : vpAncestor G ι j q ≠ .both := fun heq ↦ by
      have := hpq.2.1; have := (vpAncestor_eq_both_iff.mp heq).2; omega
    exact ⟨.even j p q, mem_validNonemptyVpFamilies_iff.mpr
      ⟨⟨vpValid_of_vpAncestor_ne_both hpu, vpValid_of_vpAncestor_ne_both hqv⟩, ⟨C, hpq⟩⟩, hpq⟩
private lemma not_same_vpFamily_of_mcb {M : Finset G.cycleSpace} (hM : IsMCB G M)
    {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)}
    {f : VpFamilyId V G.cyclomaticNumber} {B₁ B₂ : G.cycleSpace}
    (h1 : B₁ ∈ M) (h2 : B₂ ∈ M) (hf1 : B₁ ∈ vpFamilySet G ι f) (hf2 : B₂ ∈ vpFamilySet G ι f) :
    B₁ = B₂ := by
  have hlen12 := vpFamilySet_eq_length hf1 hf2
  obtain ⟨S, _, hSlt, hEq⟩ := vpFamilySet_diff_shorter hf1 hf2
  have hnot : B₂ ∉ expand M (∑ y ∈ S, y) := fun hmem ↦ by
    obtain ⟨y, hyS, hB2y⟩ := Finset.mem_biUnion.mp (mem_expand_sum_mem_biUnion hM.1 S id hmem)
    have := (relevant_mcb_test hM y).1 B₂ hB2y; have := hSlt y hyS; omega
  have hB2_in : B₂ ∈ expand M B₁ := by
    rw [hEq, expand_add hM.1, expand_mem hM.1 h2, mem_symmDiff]
    exact Or.inl ⟨Finset.mem_singleton_self B₂, hnot⟩
  rw [expand_mem hM.1 h1, Finset.mem_singleton] at hB2_in; exact hB2_in.symm
/-- **V'-family cardinality lower bound (`L2330`)**: `ν ≤ (validNonemptyVpFamilies G ι).card`. -/
theorem cyclomaticNumber_le_card_validNonemptyVpFamilies
    (hT : G.IsSpanningForest (T : Set (Sym2 V)))
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) :
    G.cyclomaticNumber ≤ (validNonemptyVpFamilies G ι).card := by
  classical obtain ⟨M, hM⟩ := exists_isMCB G
  have hcard : M.card = G.cyclomaticNumber := hM.1.card_eq_cyclomaticNumber
  by_cases hne : M.Nonempty; swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : G.cyclomaticNumber = 0 := by rw [← hcard, hne, Finset.card_empty]
    omega
  obtain ⟨B₀, hB₀⟩ := hne
  choose fam hfam_mem hfam_in using fun B : ↥M ↦
    mem_relevantCycles_exists_validNonemptyVpFamily hT ι (mem_relevantCycles_iff.mpr ⟨M, hM, B.2⟩)
  refine hcard.symm.le.trans (Finset.card_le_card_of_injOn
    (fun B ↦ if h : B ∈ M then fam ⟨B, h⟩ else fam ⟨B₀, hB₀⟩)
    (fun B hB ↦ ?_) (fun B₁ hB₁ B₂ hB₂ heq ↦ ?_))
  · simp only [Finset.mem_coe] at hB ⊢; simp only [hB, ↓reduceDIte]; exact hfam_mem ⟨B, hB⟩
  · simp only [Finset.mem_coe] at hB₁ hB₂; simp only [hB₁, hB₂, ↓reduceDIte] at heq
    exact not_same_vpFamily_of_mcb hM hB₁ hB₂ (hfam_in ⟨B₁, hB₁⟩) (heq ▸ hfam_in ⟨B₂, hB₂⟩)
private lemma pos_numValidShortestPaths_of_walk
    {ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)} {j : Fin G.cyclomaticNumber} {x r : V}
    (hr : r = chordU ι j ∨ r = chordV ι j) (hreach : G.Reachable (chordU ι j) x)
    (W : G.Walk x r) (hlen : W.length = edgeDist G (chordU ι j) (chordV ι j) x)
    (hforb : ∀ e ∈ W.edges, ¬ IsForbiddenChord ι j e) : 0 < numValidShortestPaths G ι j x := by
  rw [numValidShortestPaths_eq_card_validShortestWalks]
  refine Finset.card_pos.mpr ⟨W.support, mem_validShortestWalks_iff.mpr
    ⟨hreach, by rw [Walk.length_support, hlen], by cases W <;> rfl, ?_, fun i hi ↦ ?_⟩⟩
  · rw [List.getLast?_eq_some_getLast W.support_ne_nil, Walk.getLast_support]
    rcases hr with rfl | rfl <;> simp
  · rw [Walk.length_support] at hi; have hi_lt : i < W.length := by omega
    rw [← Walk.getVert_eq_support_getElem W (by omega),
      ← Walk.getVert_eq_support_getElem W (by omega)]
    exact ⟨W.adj_getVert_succ hi_lt, hforb _ (getVert_edge_mem_edges W hi_lt)⟩
omit [DecidableEq V] [Fintype V] [Fintype G.edgeSet] in
private lemma isAcyclic_and_reachable_bfsTree (u v : V) (hadj_uv : G.Adj u v)
    (S S' : Finset V) (huS : u ∈ S) (hvS : v ∈ S)
    (hS' : ∀ x : V, x ∈ S' ↔ x ∈ S ∧ x ≠ u ∧ x ≠ v) (hS_reach : ∀ x ∈ S, G.Reachable u x)
    (par : ↥S' → V) (hparS : ∀ x : ↥S', par x ∈ S) (hparAdj : ∀ x : ↥S', G.Adj x.1 (par x))
    (hparDist : ∀ x : ↥S', edgeDist G u v x.1 = edgeDist G u v (par x) + 1)
    (Tj : Finset (Sym2 V)) (hTj : ∀ e, e ∈ Tj ↔ e = s(u, v) ∨ ∃ x : ↥S', e = s(x.1, par x)) :
    (Tj : Set (Sym2 V)) ⊆ G.edgeSet ∧ (fromEdgeSet (Tj : Set (Sym2 V))).IsAcyclic ∧
      ∀ x ∈ S, (fromEdgeSet (Tj : Set (Sym2 V))).Reachable u x := by
  classical
  have hTj_sub : (Tj : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦
    ((hTj e).mp (Finset.mem_coe.mp he)).elim (fun h ↦ h ▸ hadj_uv) fun ⟨x, h⟩ ↦ h ▸ hparAdj x
  have hTj_S : ∀ {a b : V}, (fromEdgeSet (Tj : Set (Sym2 V))).Adj a b →
      a ∈ (S : Set V) ∧ b ∈ (S : Set V) := fun {a b} hadj ↦ by
    rcases (hTj _).mp (adj_fromEdgeSet_iff.mp hadj).1 with heq | ⟨x, heq⟩
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›⟩
    · have hxS : x.1 ∈ S := ((hS' x.1).mp x.2).1; have hpS := hparS x
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›⟩
  refine ⟨hTj_sub, fun w₀ c hc ↦ ?_, ?_⟩
  · have hc_in_S : ∀ z ∈ c.support, z ∈ S := fun z hz ↦ mem_S_of_walk_edges hTj_S c hc.not_nil hz
    obtain ⟨w, hw_mem, hw_max⟩ := c.support.toFinset.exists_max_image (edgeDist G u v)
      ⟨w₀, List.mem_toFinset.mpr c.start_mem_support⟩
    have hw_supp : w ∈ c.support := List.mem_toFinset.mp hw_mem
    have hed_w_pos : 0 < edgeDist G u v w := by
      by_contra h0
      have hsub_uv : c.support.tail.toFinset ⊆ ({u, v} : Finset V) := fun z hz ↦ by
        have hz_supp : z ∈ c.support := List.mem_of_mem_tail (List.mem_toFinset.mp hz)
        have hz_ed : edgeDist G u v z = 0 := by
          have := hw_max z (List.mem_toFinset.mpr hz_supp); omega
        have hz_r := hS_reach z (hc_in_S z hz_supp)
        simp only [edgeDist_def, Nat.min_eq_zero_iff] at hz_ed
        rw [Finset.mem_insert, Finset.mem_singleton]
        exact hz_ed.elim (fun h ↦ Or.inl ((hz_r.symm.dist_eq_zero_iff).mp h))
          (fun h ↦ Or.inr (((hz_r.symm.trans hadj_uv.reachable).dist_eq_zero_iff).mp h))
      have hnodup_card : c.support.tail.toFinset.card = c.length := by
        rw [List.toFinset_card_of_nodup hc.support_nodup]
        have := c.length_support; cases hs : c.support <;> simp [hs] at this ⊢; omega
      have := (Finset.card_le_card hsub_uv).trans Finset.card_le_two
      have := hc.three_le_length; omega
    have hw_ne_u : w ≠ u := fun h ↦ by subst h; simp at hed_w_pos
    have hw_ne_v : w ≠ v := fun h ↦ by subst h; simp at hed_w_pos
    have hw_S' : w ∈ S' := (hS' w).mpr ⟨hc_in_S w hw_supp, hw_ne_u, hw_ne_v⟩
    have huniq_nb : ∀ z ∈ c.support, (fromEdgeSet (Tj : Set (Sym2 V))).Adj w z →
        z = par ⟨w, hw_S'⟩ := fun z hz hadj ↦ by
      have hle_z : edgeDist G u v z ≤ edgeDist G u v w := hw_max z (List.mem_toFinset.mpr hz)
      rcases (hTj _).mp (adj_fromEdgeSet_iff.mp hadj).1 with heq_uv | ⟨x, heq_x⟩
      · rcases Sym2.eq_iff.mp heq_uv with ⟨hwu, _⟩ | ⟨hwv, _⟩ <;>
          [exact absurd hwu hw_ne_u; exact absurd hwv hw_ne_v]
      · have hdag_x := hparDist x
        rcases Sym2.eq_iff.mp heq_x with ⟨hwx, hzp⟩ | ⟨hwp, hzx⟩
        · exact hzp.trans (congrArg par (Subtype.ext hwx.symm))
        · rw [← hwp, ← hzx] at hdag_x; omega
    obtain ⟨a, b, hab_ne, ha_s, hb_s, hadj_a, hadj_b⟩ := exists_two_neighbors_of_isCycle hc hw_supp
    exact hab_ne ((huniq_nb a ha_s hadj_a).trans (huniq_nb b hb_s hadj_b).symm)
  · have haux : ∀ d : ℕ, ∀ x ∈ S, edgeDist G u v x = d →
        (fromEdgeSet (Tj : Set (Sym2 V))).Reachable u x := fun d ↦ by
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro x hxS hdx; by_cases hx_uv : x = u ∨ x = v
        · exact hx_uv.elim (fun h ↦ h ▸ Reachable.refl _) fun h ↦
            h ▸ (adj_fromEdgeSet_iff.mpr ⟨(hTj _).mpr (Or.inl rfl), hadj_uv.ne⟩).reachable
        · rw [not_or] at hx_uv; have hx' : x ∈ S' := (hS' x).mpr ⟨hxS, hx_uv⟩
          have hdy : edgeDist G u v (par ⟨x, hx'⟩) < d := by
            have hdpar := hparDist ⟨x, hx'⟩; change edgeDist G u v x = _ at hdpar; omega
          exact (ih _ hdy _ (hparS ⟨x, hx'⟩) rfl).trans (adj_fromEdgeSet_iff.mpr
            ⟨(hTj _).mpr (Or.inr ⟨⟨x, hx'⟩, rfl⟩), (hparAdj ⟨x, hx'⟩).ne⟩).symm.reachable
    exact fun x hxS ↦ haux _ x hxS rfl

/-- **Upper bound on valid nonempty V'-families per root chord (`L2336–2345`)**. -/
theorem card_validNonemptyVpFamilies_root_le
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (j : Fin G.cyclomaticNumber) :
    ((validNonemptyVpFamilies G ι).filter (fun f ↦ f.root = j)).card ≤ G.cyclomaticNumber := by
  classical
  have hadj_uv : G.Adj (chordU ι j) (chordV ι j) := chordU_adj_chordV ι j
  let S : Finset V := Finset.univ.filter fun x ↦ 0 < numValidShortestPaths G ι j x
  have huS : chordU ι j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  have hvS : chordV ι j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  have hS_reach : ∀ x ∈ S, G.Reachable (chordU ι j) x := fun x hx ↦ by
    by_contra hnr; have := numValidShortestPaths_of_not_reachable (j := j) hnr
    have := (Finset.mem_filter.mp hx).2; omega
  have hmemS_rev : ∀ {x r : V} (hr : r = chordU ι j ∨ r = chordV ι j)
      (hrx : G.Reachable (chordU ι j) x) (P : G.Walk r x)
      (_ : P.length = edgeDist G (chordU ι j) (chordV ι j) x)
      (_ : ∀ e ∈ P.edges, ¬ IsForbiddenChord ι j e), x ∈ S := fun hr hrx P hPl hPf ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, pos_numValidShortestPaths_of_walk hr hrx P.reverse
      (by rw [Walk.length_reverse, hPl])
      (fun e he ↦ hPf e (by rwa [Walk.edges_reverse, List.mem_reverse] at he))⟩
  let S' : Finset V := S.filter fun x ↦ x ≠ chordU ι j ∧ x ≠ chordV ι j
  have hex_par : ∀ x : ↥S', ∃ y ∈ S, vpDagAdj G ι j x.1 y := fun ⟨x, hx'⟩ ↦ by
    rcases Finset.mem_filter.mp hx' with ⟨hxS, hnu, hnv⟩
    have hpos := (Finset.mem_filter.mp hxS).2
    rw [numValidShortestPaths_eq_sum (hS_reach x hxS) hnu hnv] at hpos
    by_contra hnone; push Not at hnone
    have hzero : ∑ y ∈ vpDagParents G ι j x, numValidShortestPaths G ι j y = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        by_contra hne0; exact hnone y
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne0⟩)
          (mem_vpDagParents_iff.mp hy)
    omega
  choose par hparS hparDag using hex_par
  let Tj : Finset (Sym2 V) :=
    insert s(chordU ι j, chordV ι j) (Finset.univ.image fun x : ↥S' ↦ s(x.1, par x))
  have hTj_iff : ∀ e, e ∈ Tj ↔
      e = s(chordU ι j, chordV ι j) ∨ ∃ x : ↥S', e = s(x.1, par x) := fun e ↦ by simp [Tj, eq_comm]
  obtain ⟨hTj_sub, hH_acyc, hH_reach⟩ :=
    isAcyclic_and_reachable_bfsTree (chordU ι j) (chordV ι j) hadj_uv S S' huS hvS
      (fun _ ↦ Finset.mem_filter) hS_reach par hparS (fun x ↦ (hparDag x).1)
      (fun x ↦ (hparDag x).2.1) Tj hTj_iff
  obtain ⟨E_rem, hcard_rem, hnot_in_F⟩ :=
    exists_nonforest_edges_eq_cyclomaticNumber S Tj (chordU ι j) hTj_sub hH_acyc hH_reach
  let Dom := (validNonemptyVpFamilies G ι).filter fun f ↦ f.root = j
  have hex_edge : ∀ f : ↥Dom, ∃ e ∈ E_rem,
      match f.1 with
      | .even _ p q =>
          e = s(p, q) ∧ edgeDist G (chordU ι j) (chordV ι j) p =
              edgeDist G (chordU ι j) (chordV ι j) q ∧
            1 ≤ edgeDist G (chordU ι j) (chordV ι j) p ∧
            vpAncestor G ι j p = .onlyU ∧ vpAncestor G ι j q = .onlyV
      | .odd _ p => ∃ y : V, e = s(p, y) ∧
          edgeDist G (chordU ι j) (chordV ι j) p = edgeDist G (chordU ι j) (chordV ι j) y + 1 := by
    intro ⟨f, hfD⟩; rcases Finset.mem_filter.mp hfD with ⟨hfV, hroot⟩
    rcases mem_validNonemptyVpFamilies_iff.mp hfV with ⟨hval, ⟨C, hC⟩⟩
    cases f with
    | even j' p q =>
      dsimp only [VpFamilyId.root] at hroot; subst j'
      rcases hC with ⟨hp_lt, hq_lt, hdist_eq, hpq, _, P₁, P₂, hc, hP1, hP2, hforb1, hforb2, _⟩
      have hrp : G.Reachable (chordU ι j) p := P₁.reachable
      have hrq : G.Reachable (chordU ι j) q := hadj_uv.reachable.trans P₂.reachable
      have hedp : edgeDist G (chordU ι j) (chordV ι j) p = G.dist p (chordU ι j) := by
        simp only [edgeDist_def]; omega
      have hedq : edgeDist G (chordU ι j) (chordV ι j) q = G.dist q (chordV ι j) := by
        simp only [edgeDist_def]; omega
      have hpS := hmemS_rev (Or.inl rfl) hrp P₁ (hP1.trans hedp.symm) hforb1
      have hqS := hmemS_rev (Or.inr rfl) hrq P₂ (hP2.trans hedq.symm) hforb2
      have hedp_pos : 1 ≤ edgeDist G (chordU ι j) (chordV ι j) p := by
        by_contra h0; have hpu0 : G.dist p (chordU ι j) = 0 := by rw [hedp] at h0; omega
        have hqv0 : G.dist q (chordV ι j) = 0 := hdist_eq.symm.trans hpu0
        have h3 := hc.three_le_length
        rw [Walk.length_append, Walk.length_cons, Walk.length_append, Walk.length_reverse,
          Walk.length_cons, Walk.length_nil, hP1, hP2, hpu0, hqv0] at h3; omega
      have hpq_not_Tj : s(p, q) ∉ Tj := fun hmem ↦ by
        rcases (hTj_iff _).mp hmem with heq_uv | ⟨x, heq_x⟩
        · rcases Sym2.eq_iff.mp heq_uv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hedp_pos
        · have hdx := (hparDag x).2.1
          rcases Sym2.eq_iff.mp heq_x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rw [← h1, ← h2] at hdx <;> omega
      exact ⟨s(p, q), hnot_in_F hpq hpS hqS hpq_not_Tj, rfl, by rw [hedp, hedq, hdist_eq],
        hedp_pos, vpAncestor_eq_onlyU_iff.mpr ⟨hrp, hp_lt⟩,
        vpAncestor_eq_onlyV_iff.mpr ⟨hrq, hq_lt⟩⟩
    | odd j' p =>
      dsimp only [VpFamilyId.root] at hroot; subst j'; dsimp only [vpFamilyIsValid] at hval
      rcases hC with ⟨hdist_eq, P₁, P₂, _, hP1, hP2, hforb1, hforb2, _⟩
      have hrp : G.Reachable (chordU ι j) p := P₁.reachable
      have hedp : edgeDist G (chordU ι j) (chordV ι j) p = G.dist p (chordU ι j) := by
        simp [edgeDist_def, hdist_eq]
      have hedp_pos : 1 ≤ edgeDist G (chordU ι j) (chordV ι j) p := by
        by_contra h0; have hpeq : p = chordU ι j := (hrp.symm.dist_eq_zero_iff).mp (by omega)
        have hpos_uv := hadj_uv.reachable.pos_dist_of_ne (chordU_ne_chordV ι j)
        have hduv := hdist_eq; rw [hpeq, SimpleGraph.dist_self] at hduv; omega
      have hpS := hmemS_rev (Or.inl rfl) hrp P₁ (hP1.trans hedp.symm) hforb1
      have hpS' : p ∈ S' := Finset.mem_filter.mpr ⟨hpS,
        fun h ↦ by subst h; simp at hedp_pos, fun h ↦ by subst h; simp at hedp_pos⟩
      obtain ⟨d, hd⟩ : ∃ d, edgeDist G (chordU ι j) (chordV ι j) p = d + 1 :=
        ⟨edgeDist G (chordU ι j) (chordV ι j) p - 1, by omega⟩
      have hstep : ∀ (r : V) (hr_uv : r = chordU ι j ∨ r = chordV ι j) (W : G.Walk p r),
          W.length = d + 1 → (∀ e ∈ W.edges, ¬ IsForbiddenChord ι j e) →
          ∃ y ∈ S, vpDagAdj G ι j p y ∧ G.dist y r = d := fun r hr_uv W hWlen hWforb ↦ by
        cases W with
        | nil => simp at hWlen
        | @cons _ y _ hadj_py Q =>
          have hQlen : Q.length = d := by simp at hWlen; omega
          have hry : G.Reachable (chordU ι j) y := hrp.trans hadj_py.reachable
          have hdy_r : G.dist y r ≤ d := hQlen ▸ G.dist_le Q
          have hedy_le : edgeDist G (chordU ι j) (chordV ι j) y ≤ d := by
            rcases hr_uv with rfl | rfl <;>
              [exact (edgeDist_le_left G _ _ y).trans hdy_r;
               exact (edgeDist_le_right G _ _ y).trans hdy_r]
          have hedy_ge := edgeDist_adj_le G (u := chordU ι j) (v := chordV ι j) hadj_py.symm hry
          have hedy : edgeDist G (chordU ι j) (chordV ι j) y = d := by omega
          have hdist_yr : G.dist y r = d := by
            rcases hr_uv with rfl | rfl <;>
              [have := edgeDist_le_left G (chordU ι j) (chordV ι j) y;
               have := edgeDist_le_right G (chordU ι j) (chordV ι j) y] <;> omega
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pos_numValidShortestPaths_of_walk
            hr_uv hry Q (hQlen.trans hedy.symm)
            (fun e he ↦ hWforb e (List.mem_cons_of_mem _ he))⟩, ⟨hadj_py, by rw [hd, hedy],
            by rw [Sym2.eq_swap]; exact hWforb _ (List.mem_cons_self ..)⟩, hdist_yr⟩
      obtain ⟨y₁, hy1S, hdag1, hdy1_u⟩ := hstep (chordU ι j) (Or.inl rfl) P₁.reverse
        (by rw [Walk.length_reverse, hP1, ← hedp, hd])
        (fun e he ↦ hforb1 e (by rwa [Walk.edges_reverse, List.mem_reverse] at he))
      obtain ⟨y₂, _, hdag2, hdy2_v⟩ := hstep (chordV ι j) (Or.inr rfl) P₂.reverse
        (by rw [Walk.length_reverse, hP2, ← hdist_eq, ← hedp, hd])
        (fun e he ↦ hforb2 e (by rwa [Walk.edges_reverse, List.mem_reverse] at he))
      have hy1_ne_y2 : y₁ ≠ y₂ := fun heq ↦ by
        subst heq; exact vpValid_of_transGen_adj hval (.single hdag1)
          (vpAncestor_eq_both_iff.mpr ⟨hS_reach y₁ hy1S, hdy1_u.trans hdy2_v.symm⟩)
      let ystar := if y₁ = par ⟨p, hpS'⟩ then y₂ else y₁
      have hystar_ne_par : ystar ≠ par ⟨p, hpS'⟩ := by
        dsimp only [ystar]; split_ifs with heq
        · exact fun h ↦ hy1_ne_y2 (heq.trans h.symm)
        · exact heq
      have hystar_S : ystar ∈ S := by dsimp only [ystar]; split_ifs <;> assumption
      have hystar_dag : vpDagAdj G ι j p ystar := by dsimp only [ystar]; split_ifs <;> assumption
      have hpystar_not_Tj : s(p, ystar) ∉ Tj := fun hmem ↦ by
        rcases (hTj_iff _).mp hmem with heq_uv | ⟨x, heq_x⟩
        · rcases Sym2.eq_iff.mp heq_uv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hedp_pos
        · have hdx := (hparDag x).2.1; have hdy := hystar_dag.2.1
          rcases Sym2.eq_iff.mp heq_x with ⟨hpx, hyp⟩ | ⟨hpp, hyx⟩
          · exact hystar_ne_par (hyp.trans (congrArg par (Subtype.ext hpx.symm)))
          · rw [← hpp, ← hyx] at hdx; omega
      exact ⟨s(p, ystar), hnot_in_F hystar_dag.1 hpS hystar_S hpystar_not_Tj,
        ystar, rfl, hystar_dag.2.1⟩
  choose φ hφ_mem hφ_spec using hex_edge
  refine (Finset.card_attach (s := Dom)).symm.le.trans
    ((Finset.card_le_card_of_injOn φ (fun f _ ↦ hφ_mem f) ?_).trans hcard_rem.le)
  intro ⟨f₁, hf₁⟩ _ ⟨f₂, hf₂⟩ _ heq; apply Subtype.ext
  have hr1 : f₁.root = j := (Finset.mem_filter.mp hf₁).2
  have hr2 : f₂.root = j := (Finset.mem_filter.mp hf₂).2
  have hs1 := hφ_spec ⟨f₁, hf₁⟩; have hs2 := hφ_spec ⟨f₂, hf₂⟩
  cases f₁ with
  | even j₁ p₁ q₁ =>
    dsimp only [VpFamilyId.root] at hr1; subst j₁; rcases hs1 with ⟨he1, hed_eq1, _, _, hq1_anc⟩
    cases f₂ with
    | even j₂ p₂ q₂ =>
      dsimp only [VpFamilyId.root] at hr2; subst j₂; rcases hs2 with ⟨he2, _, _, hp2_anc, _⟩
      rw [he1, he2] at heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [hp2_anc] at hq1_anc; exact VPAncestor.noConfusion hq1_anc
    | odd j₂ p₂ =>
      rcases hs2 with ⟨y₂, he2, hed2⟩; rw [he1, he2] at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hed_eq1 <;> omega
  | odd j₁ p₁ =>
    dsimp only [VpFamilyId.root] at hr1; subst j₁; rcases hs1 with ⟨y₁, he1, hed1⟩
    cases f₂ with
    | even j₂ p₂ q₂ =>
      rcases hs2 with ⟨he2, hed_eq2, _, _, _⟩; rw [he1, he2] at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2] at hed_eq2 <;> omega
    | odd j₂ p₂ =>
      dsimp only [VpFamilyId.root] at hr2; subst j₂; rcases hs2 with ⟨y₂, he2, hed2⟩
      rw [he1, he2] at heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
      · rfl
      · rw [h1, h2] at hed1; omega

/-- **Quadratic V'-family upper bound (`L2330`)**: `(validNonemptyVpFamilies G ι).card ≤ ν²`. -/
theorem card_validNonemptyVpFamilies_le_sq (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) :
    (validNonemptyVpFamilies G ι).card ≤ G.cyclomaticNumber ^ 2 := by
  classical
  have hbi : validNonemptyVpFamilies G ι = Finset.univ.biUnion (fun j : Fin G.cyclomaticNumber ↦
      (validNonemptyVpFamilies G ι).filter fun f ↦ f.root = j) := by
    ext f; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun hf ↦ ⟨f.root, hf, rfl⟩, fun ⟨_, hf, _⟩ ↦ hf⟩
  refine ((by (conv_lhs => rw [hbi]); exact Finset.card_biUnion_le : _ ≤ _).trans
    (Finset.sum_le_sum fun j _ ↦ card_validNonemptyVpFamilies_root_le ι j)).trans_eq ?_
  simp [Finset.sum_const, sq]

/-- Coordinate vector of `C : G.cycleSpace` with respect to the FCB indexed by `ι` (`eq:R0_def`). -/
@[expose] def fcbVector (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (C : G.cycleSpace) :
    Fin G.cyclomaticNumber → ZMod 2 := fun k ↦ C.1 ⟨(ι k).1, Finset.sdiff_subset (ι k).2⟩
@[simp] lemma fcbVector_zero (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) :
    fcbVector ι (0 : G.cycleSpace) = 0 := rfl
@[simp] lemma fcbVector_add (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (C₁ C₂ : G.cycleSpace) : fcbVector ι (C₁ + C₂) = fcbVector ι C₁ + fcbVector ι C₂ := rfl
@[simp] lemma fcbVector_smul (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (a : ZMod 2) (C : G.cycleSpace) : fcbVector ι (a • C) = a • fcbVector ι C := rfl

lemma fcbVector_sum {α : Type*} (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (s : Finset α) (f : α → G.cycleSpace) :
    fcbVector ι (∑ x ∈ s, f x) = ∑ x ∈ s, fcbVector ι (f x) := by
  classical induction s using Finset.induction_on with
  | empty => rfl
  | @insert x s hx ih => rw [Finset.sum_insert hx, fcbVector_add, ih, Finset.sum_insert hx]

lemma fcbVector_apply_eq_one_iff (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (C : G.cycleSpace) (k : Fin G.cyclomaticNumber) :
    fcbVector ι C k = 1 ↔ (ι k).1 ∈ cycleEdges C := by
  rw [mem_cycleEdges_iff]; exact ⟨fun h ↦ ⟨Finset.sdiff_subset (ι k).2, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- The `k`-th fundamental cycle basis element associated with chord `ι k`. -/
noncomputable def fcbBasisCycle (hT : G.IsSpanningForest (T : Set (Sym2 V)))
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (k : Fin G.cyclomaticNumber) :
    G.cycleSpace :=
  (fcbCycle G (T : Set (Sym2 V)) hT (G.mem_edgeFinset.mp (Finset.mem_sdiff.mp (ι k).2).1)
    (by simpa using (Finset.mem_sdiff.mp (ι k).2).2)).toCycleSpace

@[simp] lemma fcbVector_fcbBasisCycle (hT : G.IsSpanningForest (T : Set (Sym2 V)))
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (k : Fin G.cyclomaticNumber) :
    fcbVector ι (fcbBasisCycle hT ι k) = Pi.single k 1 := by
  ext m; by_cases hmk : m = k
  · subst hmk; simp only [Pi.single_eq_same]
    rw [fcbVector_apply_eq_one_iff, fcbBasisCycle, cycleEdges_simpleCycle]
    exact mem_fcbCycle_edges_self (T : Set (Sym2 V)) hT _ _
  · simp only [Pi.single_eq_of_ne hmk]
    have hnot : (ι m).1 ∉ cycleEdges (fcbBasisCycle hT ι k) := fun hmem ↦ by
      rw [fcbBasisCycle, cycleEdges_simpleCycle] at hmem
      exact (mem_fcbCycle_edges_iff (T : Set (Sym2 V)) hT _ _ hmem).elim
        (fun heq ↦ hmk (ι.injective (Subtype.ext heq)))
        (fun hinT ↦ (Finset.mem_sdiff.mp (ι m).2).2 (by simpa using hinT))
    exact ((by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) _).resolve_right
      (mt (fcbVector_apply_eq_one_iff ι _ m).mp hnot)

private lemma fcbVector_sum_fcbBasisCycle (hT : G.IsSpanningForest (T : Set (Sym2 V)))
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (v : Fin G.cyclomaticNumber → ZMod 2) :
    fcbVector ι (∑ k : Fin G.cyclomaticNumber, v k • fcbBasisCycle hT ι k) = v := by
  rw [fcbVector_sum]; ext m; simp only [Finset.sum_apply, fcbVector_smul, fcbVector_fcbBasisCycle,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single m (fun k _ hkm ↦ by simp [Ne.symm hkm])
    (fun hnot ↦ absurd (Finset.mem_univ m) hnot)]; simp

/-- Linear equivalence `G.cycleSpace ≃ₗ[ZMod 2] (Fin G.cyclomaticNumber → ZMod 2)` induced by
expanding cycles in the fundamental cycle basis indexed by `ι`. -/
noncomputable def fcbVector_linearEquiv (hT : G.IsSpanningForest (T : Set (Sym2 V)))
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) :
    G.cycleSpace ≃ₗ[ZMod 2] (Fin G.cyclomaticNumber → ZMod 2) where
  toFun := fcbVector ι
  map_add' := fcbVector_add ι
  map_smul' := fcbVector_smul ι
  invFun v := ∑ k : Fin G.cyclomaticNumber, v k • fcbBasisCycle hT ι k
  right_inv := fcbVector_sum_fcbBasisCycle hT ι
  left_inv C := by
    let D : G.cycleSpace := C + ∑ k : Fin G.cyclomaticNumber, fcbVector ι C k • fcbBasisCycle hT ι k
    have hD_vec : fcbVector ι D = 0 := by
      rw [fcbVector_add, fcbVector_sum_fcbBasisCycle]; ext; exact CharTwo.add_self_eq_zero _
    have hD_sub_T : (cycleEdges D : Set (Sym2 V)) ⊆ (T : Set (Sym2 V)) := fun e he ↦ by
      have heG : e ∈ G.edgeFinset := cycleEdges_subset_edgeFinset D he; by_contra heT
      let k := ι.symm ⟨e, Finset.mem_sdiff.mpr ⟨heG, by simpa using heT⟩⟩
      have h1 : fcbVector ι D k = 1 := (fcbVector_apply_eq_one_iff ι D k).mpr
        ((congrArg Subtype.val (ι.apply_symm_apply _)).symm ▸ he)
      rw [hD_vec] at h1; exact zero_ne_one h1
    have hD_zero : D = 0 := by
      by_contra hne; obtain ⟨Γ, hdj, hsum, _⟩ := exists_finset_simpleCycle_sum_eq D
      obtain ⟨γ, hγΓ⟩ : Γ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
        hne (by subst hemp; simpa using hsum.symm)
      have hγ_sub : (γ.edges : Set (Sym2 V)) ⊆ (cycleEdges D : Set (Sym2 V)) := fun e he ↦ by
        have he' : e ∈ γ.edges := Finset.mem_coe.mp he; rw [← hsum]
        have h1 : (∑ δ ∈ Γ, δ.toCycleSpace : G.cycleSpace).1
            ⟨e, G.mem_edgeFinset.mpr (γ.edges_subset_edgeSet he')⟩ = 1 := by
          rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single γ
            (fun δ hδ hne_δ ↦ by simp [SimpleCycle.toCycleSpace_apply,
              Finset.disjoint_left.mp (hdj γ hγΓ δ hδ hne_δ.symm) he'])
            (fun hnot ↦ absurd hγΓ hnot)]
          simp [SimpleCycle.toCycleSpace_apply, he']
        exact mem_cycleEdges_iff.mpr ⟨G.mem_edgeFinset.mpr (γ.edges_subset_edgeSet he'), h1⟩
      obtain ⟨_, w, hw, hwe⟩ := γ.isSimpleCycleEdgeSet
      have hwT : ∀ e ∈ w.edges, e ∈ (fromEdgeSet (T : Set (Sym2 V))).edgeSet := fun e he ↦ by
        rw [edgeSet_fromEdgeSet]; exact ⟨hD_sub_T (hγ_sub ((hwe e).mpr he)),
          γ.not_isDiag_of_mem_edges ((hwe e).mpr he)⟩
      exact hT.2.1 (w.transfer _ hwT) (hw.transfer hwT)
    have hself : C + C = 0 := Subtype.ext (funext fun _ ↦ CharTwo.add_self_eq_zero _)
    calc (∑ k : Fin G.cyclomaticNumber, fcbVector ι C k • fcbBasisCycle hT ι k)
        = (C + C) + ∑ k : Fin G.cyclomaticNumber, fcbVector ι C k • fcbBasisCycle hT ι k := by
            rw [hself, zero_add]
      _ = C + D := add_assoc _ _ _
      _ = C := by rw [hD_zero, add_zero]

@[simp] lemma fcbVector_linearEquiv_apply (hT : G.IsSpanningForest (T : Set (Sym2 V)))
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) (C : G.cycleSpace) :
    fcbVector_linearEquiv hT ι C = fcbVector ι C := by rfl

/-- Chosen representative cycle from each valid nonempty V'-family (`L2304`). -/
noncomputable def vpFamilyRep (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (f : ↥(validNonemptyVpFamilies G ι)) : G.cycleSpace :=
  (mem_validNonemptyVpFamilies_iff.mp f.2).2.some
lemma vpFamilyRep_mem (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (f : ↥(validNonemptyVpFamilies G ι)) : vpFamilyRep ι f ∈ vpFamilySet G ι f.1 :=
  (mem_validNonemptyVpFamilies_iff.mp f.2).2.some_mem

/-- Ordering of `validNonemptyVpFamilies G ι` by nondecreasing representative `cycleLength`. -/
noncomputable def r0FamilyOrder (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) :
    Fin (validNonemptyVpFamilies G ι).card ≃ ↥(validNonemptyVpFamilies G ι) :=
  let e₀ := (validNonemptyVpFamilies G ι).equivFin.symm
  (Tuple.sort (fun i ↦ cycleLength (vpFamilyRep ι (e₀ i)))).trans e₀

/-- The `i`-th length-sorted V'-family representative cycle (`L2304`, `eq:R0_def`). -/
noncomputable def r0Rep (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (i : Fin (validNonemptyVpFamilies G ι).card) : G.cycleSpace := vpFamilyRep ι (r0FamilyOrder ι i)
lemma r0Rep_mem (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (i : Fin (validNonemptyVpFamilies G ι).card) :
    r0Rep ι i ∈ vpFamilySet G ι (r0FamilyOrder ι i).1 := vpFamilyRep_mem ι (r0FamilyOrder ι i)
lemma r0Rep_ne_zero (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (i : Fin (validNonemptyVpFamilies G ι).card) : r0Rep ι i ≠ 0 :=
  vpFamilySet_ne_zero (r0Rep_mem ι i)

/-- Representative cycles `r0Rep` are ordered by nondecreasing `cycleLength` (`L2304`). -/
theorem r0Rep_mono_cycleLength (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) :
    Monotone (fun i ↦ cycleLength (r0Rep ι i)) :=
  Tuple.monotone_sort
    (fun i ↦ cycleLength (vpFamilyRep ι ((validNonemptyVpFamilies G ι).equivFin.symm i)))

/-- Representative matrix `R₀` (`eq:R0_def`) whose `i`-th row is `fcbVector ι (r0Rep ι i)`. -/
@[expose] noncomputable def r0Matrix (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) :
    Matrix (Fin (validNonemptyVpFamilies G ι).card) (Fin G.cyclomaticNumber) (ZMod 2) :=
  fun i k ↦ fcbVector ι (r0Rep ι i) k

lemma r0Matrix_apply_eq_one_iff (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T))
    (i : Fin (validNonemptyVpFamilies G ι).card) (k : Fin G.cyclomaticNumber) :
    r0Matrix ι i k = 1 ↔ (ι k).1 ∈ cycleEdges (r0Rep ι i) :=
  fcbVector_apply_eq_one_iff ι (r0Rep ι i) k

/-- **Existence of an MCB among the rows of `R₀` (`L2325`)**: `Set.range (r0Rep ι)` contains at
least one minimum cycle basis of `G`. -/
theorem exists_isMCB_subset_range_r0Rep (hT : G.IsSpanningForest (T : Set (Sym2 V)))
    (ι : Fin G.cyclomaticNumber ≃ ↥(G.edgeFinset \ T)) :
    ∃ M : Finset G.cycleSpace, IsMCB G M ∧ (M : Set G.cycleSpace) ⊆ Set.range (r0Rep ι) := by
  classical
  let Rset : Finset G.cycleSpace := Finset.univ.image (r0Rep ι)
  have haux : ∀ n : ℕ, ∀ M : Finset G.cycleSpace, IsMCB G M → (M \ Rset).card ≤ n →
      ∃ M' : Finset G.cycleSpace, IsMCB G M' ∧ M' ⊆ Rset := fun n ↦ by
    induction n with
    | zero => exact fun M hM hcard ↦ ⟨M, hM, Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard))⟩
    | succ n ih =>
      intro M hM hcard; by_cases hemp : M \ Rset = ∅
      · exact ⟨M, hM, Finset.sdiff_eq_empty_iff_subset.mp hemp⟩
      · obtain ⟨B, hBsdiff⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hBM := (Finset.mem_sdiff.mp hBsdiff).1
        have hBrel : B ∈ RelevantCycles G := mem_relevantCycles_iff.mpr ⟨M, hM, hBM⟩
        obtain ⟨f, hfV, hBf⟩ := mem_relevantCycles_exists_validNonemptyVpFamily hT ι hBrel
        let idx := (r0FamilyOrder ι).symm ⟨f, hfV⟩; let B' := r0Rep ι idx
        have hB'_f : B' ∈ vpFamilySet G ι f := by
          dsimp only [B', r0Rep, idx]; rw [(r0FamilyOrder ι).apply_symm_apply]
          exact vpFamilyRep_mem ι ⟨f, hfV⟩
        obtain ⟨S, _, hSlt, hEq⟩ := vpFamilySet_diff_shorter hBf hB'_f
        have hsli : ShortLoopInterchangeable G B B' := (shortLoopInterchangeable_def B B').mpr
          ⟨hBrel, (vpFamilySet_mem_relevantCycles_iff hBf hB'_f).mp hBrel,
            vpFamilySet_eq_length hBf hB'_f, S, hSlt, hEq⟩
        let M₁ := insert B' (M.erase B)
        have hsdiff_sub : M₁ \ Rset ⊆ (M \ Rset).erase B := fun x hx ↦ by
          rcases Finset.mem_sdiff.mp hx with ⟨hxM₁, hxnotR⟩
          rcases Finset.mem_insert.mp hxM₁ with rfl | hx_er
          · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ idx)) hxnotR
          · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx_er).1,
              Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hx_er).2, hxnotR⟩⟩
        have h1 := Finset.card_le_card hsdiff_sub
        rw [Finset.card_erase_of_mem hBsdiff] at h1
        exact ih M₁ (hsli.mcb_exchange hM hBM) (by omega)
  obtain ⟨M₀, hM₀⟩ := exists_isMCB G
  obtain ⟨M, hM, hMR⟩ := haux (M₀ \ Rset).card M₀ hM₀ le_rfl
  exact ⟨M, hM, fun x hx ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp (hMR hx); ⟨i, hi⟩⟩

end VpFamilyCardinalityAndR0

end Papers.arxiv_2511_09732
