module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Tomohiro Koana, "Graph
   Coloring Below Guarantees via Co-Triangle Packing", arXiv:2509.12347,
   https://arxiv.org/abs/2509.12347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12347.GraphGuarantees
public import Papers.arxiv_2509_12347.ModulatorVerifier

import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Greedy Maximal Triangle Packing and Vertex Deletion

This module implements the polynomial-time greedy maximal triangle-packing algorithm and vertex
deletion gadget powering Section 5 (`main.tex:757-880`) of Shyan Akmal and Tomohiro Koana,
"Graph Coloring Below Guarantees via Co-Triangle Packing" (`arXiv:2509.12347`):

* `greedyTrianglePacking` and `computableInPolyTime_greedyTrianglePacking`: greedily extracts a
  maximal collection of vertex-disjoint triangles in polynomial time.
* `greedyTrianglePacking_take_spec` and `greedyTrianglePacking_maximal`: every prefix yields a
  valid triangle packing `IsTrianglePacking`, and the full packing is maximal (so its vertex union
  is a `K₃`-free modulator).
* `deleteVertices`, `computableInPolyTime_deleteVertices`, `deleteVerticesIso`,
  `matchingNum_congr`, and `length_maximumMatching_deleteVertices`: polynomial-time vertex
  deletion preserving the maximum matching cardinality.
-/

public section

namespace Papers.arxiv_2509_12347

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SimpleGraph

/-! ### 1. Polynomial-Time Greedy Maximal Triangle Packing -/

/-- Encoding for vertex triples representing triangles. -/
abbrev encTri : (ℕ × ℕ × ℕ) ↪ List Bool := encPair encNat (encPair encNat encNat)

/-- Find a vertex `w ∈ rem` adjacent in `G` to both `u` and `v`. -/
def findTriThird (G : Graph) (rem : List ℕ) (u v : ℕ) : Option ℕ :=
  rem.find? fun w => G.adjBool u v && G.adjBool v w && G.adjBool u w

/-- Find a pair `(v, w)` in `rem` forming a triangle with `u` in `G`. -/
def findTriPair (G : Graph) (rem : List ℕ) (u : ℕ) : Option (ℕ × ℕ) :=
  (rem.find? fun v => (findTriThird G rem u v).isSome).elim none fun v =>
    (findTriThird G rem u v).map fun w => (v, w)

/-- Find a triangle `(u, v, w)` in `G` with all three vertices in `rem`. -/
def findTriangle (G : Graph) (rem : List ℕ) : Option (ℕ × ℕ × ℕ) :=
  (rem.find? fun u => (findTriPair G rem u).isSome).elim none fun u =>
    (findTriPair G rem u).map fun vw => (u, vw)

/-- Flatten a list of vertex triples into its `3 * T.length` vertex list. -/
def flatTriVerts (T : List (ℕ × ℕ × ℕ)) : List ℕ :=
  T.flatMap fun t => [t.1, t.2.1, t.2.2]

/-- Test whether vertex `x` is disjoint from all three vertices of triangle `t`. -/
def notInTri (t : ℕ × ℕ × ℕ) (x : ℕ) : Bool :=
  decide (x ≠ t.1) && decide (x ≠ t.2.1) && decide (x ≠ t.2.2)

/-- Remove the three vertices of triangle `t` from `rem`. -/
def removeTriVerts (rem : List ℕ) (t : ℕ × ℕ × ℕ) : List ℕ :=
  rem.filter fun x => notInTri t x

/-- One greedy triangle-packing step: if `findTriangle G rem` returns a triangle `(u, v, w)`,
remove `{u, v, w}` from `rem` and prepend `(u, v, w)` to `acc`. -/
def greedyTriStep (G : Graph) (st : List ℕ × List (ℕ × ℕ × ℕ)) :
    List ℕ × List (ℕ × ℕ × ℕ) :=
  (findTriangle G st.1).elim st fun t => (removeTriVerts st.1 t, t :: st.2)

/-- Greedy maximal triangle packing of `G`, iterating `greedyTriStep` `|V(G)|` times. -/
def greedyTrianglePacking (G : Graph) : List (ℕ × ℕ × ℕ) :=
  ((greedyTriStep G)^[G.distinctVertices.length] (G.distinctVertices, [])).2

private lemma findTriThird_some {G : Graph} {rem : List ℕ} {u v w : ℕ}
    (h : findTriThird G rem u v = some w) :
    w ∈ rem ∧ G.toSimpleGraph.Adj u v ∧ G.toSimpleGraph.Adj v w ∧ G.toSimpleGraph.Adj u w := by
  have hmem := List.mem_of_find?_eq_some h
  have hsat := List.find?_some h
  simp only [Bool.and_eq_true, Graph.adjBool_eq_true_iff] at hsat
  exact ⟨hmem, hsat.1.1, hsat.1.2, hsat.2⟩

private lemma findTriThird_none {G : Graph} {rem : List ℕ} {u v : ℕ}
    (h : findTriThird G rem u v = none) :
    ∀ w ∈ rem, ¬(G.toSimpleGraph.Adj u v ∧ G.toSimpleGraph.Adj v w ∧ G.toSimpleGraph.Adj u w) := by
  intro w hw htri
  have hfalse := List.find?_eq_none.mp h w hw
  simp only [Bool.and_eq_true, Graph.adjBool_eq_true_iff, not_and] at hfalse
  exact hfalse ⟨htri.1, htri.2.1⟩ htri.2.2

private lemma findTriPair_some {G : Graph} {rem : List ℕ} {u v w : ℕ}
    (h : findTriPair G rem u = some (v, w)) :
    v ∈ rem ∧ w ∈ rem ∧ G.toSimpleGraph.Adj u v ∧ G.toSimpleGraph.Adj v w ∧
      G.toSimpleGraph.Adj u w := by
  unfold findTriPair at h
  cases hf : rem.find? (fun v => (findTriThird G rem u v).isSome) with
  | none => rw [hf] at h; simp at h
  | some v' =>
    rw [hf] at h
    simp only [Option.elim_some, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨w', hw', rfl, rfl⟩ := h
    have hv : v' ∈ rem := List.mem_of_find?_eq_some hf
    obtain ⟨hw, huv, hvw, huw⟩ := findTriThird_some hw'
    exact ⟨hv, hw, huv, hvw, huw⟩

private lemma findTriPair_none {G : Graph} {rem : List ℕ} {u : ℕ}
    (h : findTriPair G rem u = none) :
    ∀ v ∈ rem, ∀ w ∈ rem,
      ¬(G.toSimpleGraph.Adj u v ∧ G.toSimpleGraph.Adj v w ∧ G.toSimpleGraph.Adj u w) := by
  unfold findTriPair at h
  cases hf : rem.find? (fun v => (findTriThird G rem u v).isSome) with
  | none =>
    intro v hv w hw htri
    have hnot := List.find?_eq_none.mp hf v hv
    have hnone : findTriThird G rem u v = none := by
      cases h3 : findTriThird G rem u v with
      | none => rfl
      | some _ => exfalso; exact hnot (by simp [h3])
    exact findTriThird_none hnone w hw htri
  | some v' =>
    have hsat := List.find?_some hf
    rw [hf] at h
    simp only [Option.elim_some, Option.map_eq_none_iff] at h
    rw [h] at hsat
    simp at hsat

lemma findTriangle_some {G : Graph} {rem : List ℕ} {u v w : ℕ}
    (h : findTriangle G rem = some (u, v, w)) :
    u ∈ rem ∧ v ∈ rem ∧ w ∈ rem ∧ G.toSimpleGraph.Adj u v ∧ G.toSimpleGraph.Adj v w ∧
      G.toSimpleGraph.Adj u w := by
  unfold findTriangle at h
  cases hf : rem.find? (fun u => (findTriPair G rem u).isSome) with
  | none => rw [hf] at h; simp at h
  | some u' =>
    rw [hf] at h
    simp only [Option.elim_some, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨v', w'⟩, hvw', rfl, rfl, rfl⟩ := h
    have hu : u' ∈ rem := List.mem_of_find?_eq_some hf
    obtain ⟨hv, hw, huv, hvw, huw⟩ := findTriPair_some hvw'
    exact ⟨hu, hv, hw, huv, hvw, huw⟩

lemma findTriangle_none {G : Graph} {rem : List ℕ} (h : findTriangle G rem = none) :
    ∀ u ∈ rem, ∀ v ∈ rem, ∀ w ∈ rem,
      ¬(G.toSimpleGraph.Adj u v ∧ G.toSimpleGraph.Adj v w ∧ G.toSimpleGraph.Adj u w) := by
  unfold findTriangle at h
  cases hf : rem.find? (fun u => (findTriPair G rem u).isSome) with
  | none =>
    intro u hu v hv w hw htri
    have hnot := List.find?_eq_none.mp hf u hu
    have hnone : findTriPair G rem u = none := by
      cases h2 : findTriPair G rem u with
      | none => rfl
      | some _ => exfalso; exact hnot (by simp [h2])
    exact findTriPair_none hnone v hv w hw htri
  | some u' =>
    have hsat := List.find?_some hf
    rw [hf] at h
    simp only [Option.elim_some, Option.map_eq_none_iff] at h
    rw [h] at hsat
    simp at hsat

lemma length_flatTriVerts (T : List (ℕ × ℕ × ℕ)) :
    (flatTriVerts T).length = 3 * T.length := by
  induction T with
  | nil => simp [flatTriVerts]
  | cons t ts ih => simp [flatTriVerts] at ih ⊢; omega

lemma mem_flatTriVerts_iff {T : List (ℕ × ℕ × ℕ)} {x : ℕ} :
    x ∈ flatTriVerts T ↔ ∃ t ∈ T, x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
  simp [flatTriVerts]

private theorem computableInPolyTime_findTriThird :
    ComputableInPolyTime (fun p : ((Graph × List ℕ) × ℕ) × ℕ =>
        findTriThird p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) (encOption encNat) := by
  unfold findTriThird
  apply findWithInput (by fun_prop)
  have hG : ComputableInPolyTime (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1)
      (encPair (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)
      encGraph := by fun_prop
  have hu : ComputableInPolyTime (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2)
      (encPair (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)
      encNat := by fun_prop
  have hv : ComputableInPolyTime (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => p.1.2)
      (encPair (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)
      encNat := by fun_prop
  have hw : ComputableInPolyTime (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => p.2)
      (encPair (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)
      encNat := by fun_prop
  have h1 : ComputableInPolyTime
      (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1.adjBool p.1.1.2 p.1.2)
      (encPair (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)
      encBool :=
    Graph.computableInPolyTime_adjBool.comp ((hG.prod hu).prod hv)
  have h2 : ComputableInPolyTime
      (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1.adjBool p.1.2 p.2)
      (encPair (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)
      encBool :=
    Graph.computableInPolyTime_adjBool.comp ((hG.prod hv).prod hw)
  have h3 : ComputableInPolyTime
      (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1.adjBool p.1.1.2 p.2)
      (encPair (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)
      encBool :=
    Graph.computableInPolyTime_adjBool.comp ((hG.prod hu).prod hw)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)

private theorem computableInPolyTime_findTriPair :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => findTriPair p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encOption (encPair encNat encNat)) := by
  unfold findTriPair
  have hfind : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        p.1.2.find? fun v => (findTriThird p.1.1 p.1.2 p.2 v).isSome)
      (encPair (encPair encGraph (encList encNat)) encNat) (encOption encNat) :=
    findWithInput (by fun_prop) (optionIsSome computableInPolyTime_findTriThird)
  refine optionElimWithInput hfind (const none) ?_
  exact optionMapWithInput computableInPolyTime_findTriThird
    (ComputableInPolyTime.prod (by fun_prop) (by fun_prop))

private theorem computableInPolyTime_findTriangle :
    ComputableInPolyTime (fun p : Graph × List ℕ => findTriangle p.1 p.2)
      (encPair encGraph (encList encNat)) (encOption encTri) := by
  unfold findTriangle
  have hfind : ComputableInPolyTime
      (fun p : Graph × List ℕ => p.2.find? fun u => (findTriPair p.1 p.2 u).isSome)
      (encPair encGraph (encList encNat)) (encOption encNat) :=
    findWithInput (by fun_prop) (optionIsSome computableInPolyTime_findTriPair)
  refine optionElimWithInput hfind (const none) ?_
  exact optionMapWithInput computableInPolyTime_findTriPair
    (ComputableInPolyTime.prod (by fun_prop) (by fun_prop))

private theorem computableInPolyTime_notInTri :
    ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ => notInTri p.1 p.2)
      (encPair encTri encNat) encBool := by
  unfold notInTri
  have hx : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ => p.2)
      (encPair encTri encNat) encNat := snd _ _
  have hu : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.1)
      (encPair encTri encNat) encNat := fst' (fst _ _)
  have hv : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.2.1)
      (encPair encTri encNat) encNat := fst' (snd' (fst _ _))
  have hw : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.2.2)
      (encPair encTri encNat) encNat := snd' (snd' (fst _ _))
  have hneq : ∀ (f g : (ℕ × ℕ × ℕ) × ℕ → ℕ),
      ComputableInPolyTime f (encPair encTri encNat) encNat →
      ComputableInPolyTime g (encPair encTri encNat) encNat →
      ComputableInPolyTime (fun r => decide (f r ≠ g r)) (encPair encTri encNat) encBool :=
    fun f g hf hg => by
      have heq := ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.binary_le' hf hg).prod (ComputableInPolyTime.binary_le' hg hf))
      have h := ComputableInPolyTime.bool_not.comp heq
      convert h using 1
      funext r
      simp only [Function.comp_apply, Bool.not_and]
      by_cases hfg : f r = g r
      · simp [hfg]
      · simp only [ne_eq, hfg, not_false_eq_true, decide_true]
        rcases lt_or_gt_of_ne hfg with hlt | hgt
        · simp [Nat.not_le.mpr hlt]
        · simp [Nat.not_le.mpr hgt]
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp ((hneq _ _ hx hu).prod (hneq _ _ hx hv))).prod
      (hneq _ _ hx hw))

private theorem computableInPolyTime_removeTriVerts :
    ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ × ℕ) => removeTriVerts p.1 p.2)
      (encPair (encList encNat) encTri) (encList encNat) := by
  unfold removeTriVerts
  apply filterWithInput (fst _ _)
  have ht : ComputableInPolyTime (fun p : (List ℕ × (ℕ × ℕ × ℕ)) × ℕ => p.1.2)
      (encPair (encPair (encList encNat) encTri) encNat) encTri := snd' (fst _ _)
  have hx : ComputableInPolyTime (fun p : (List ℕ × (ℕ × ℕ × ℕ)) × ℕ => p.2)
      (encPair (encPair (encList encNat) encTri) encNat) encNat := snd _ _
  exact computableInPolyTime_notInTri.comp (ht.prod hx)

private theorem computableInPolyTime_greedyTriStep :
    ComputableInPolyTime (fun p : Graph × (List ℕ × List (ℕ × ℕ × ℕ)) => greedyTriStep p.1 p.2)
      (encPair encGraph (encPair (encList encNat) (encList encTri)))
      (encPair (encList encNat) (encList encTri)) := by
  unfold greedyTriStep
  have hG : ComputableInPolyTime (fun p : Graph × (List ℕ × List (ℕ × ℕ × ℕ)) => p.1)
      (encPair encGraph (encPair (encList encNat) (encList encTri))) encGraph := fst _ _
  have hrem : ComputableInPolyTime (fun p : Graph × (List ℕ × List (ℕ × ℕ × ℕ)) => p.2.1)
      (encPair encGraph (encPair (encList encNat) (encList encTri))) (encList encNat) :=
    fst' (snd _ _)
  have hft : ComputableInPolyTime
      (fun p : Graph × (List ℕ × List (ℕ × ℕ × ℕ)) => findTriangle p.1 p.2.1)
      (encPair encGraph (encPair (encList encNat) (encList encTri))) (encOption encTri) := by
    simpa only [Function.comp_def] using computableInPolyTime_findTriangle.comp (hG.prod hrem)
  refine optionElimWithInput hft (snd _ _) ?_
  have hremQ : ComputableInPolyTime
      (fun q : (Graph × (List ℕ × List (ℕ × ℕ × ℕ))) × (ℕ × ℕ × ℕ) => q.1.2.1)
      (encPair (encPair encGraph (encPair (encList encNat) (encList encTri))) encTri)
      (encList encNat) := fst' (snd' (fst _ _))
  have htQ : ComputableInPolyTime
      (fun q : (Graph × (List ℕ × List (ℕ × ℕ × ℕ))) × (ℕ × ℕ × ℕ) => q.2)
      (encPair (encPair encGraph (encPair (encList encNat) (encList encTri))) encTri) encTri :=
    snd _ _
  have haccQ : ComputableInPolyTime
      (fun q : (Graph × (List ℕ × List (ℕ × ℕ × ℕ))) × (ℕ × ℕ × ℕ) => q.1.2.2)
      (encPair (encPair encGraph (encPair (encList encNat) (encList encTri))) encTri)
      (encList encTri) := snd' (snd' (fst _ _))
  have hfilt : ComputableInPolyTime
      (fun q : (Graph × (List ℕ × List (ℕ × ℕ × ℕ))) × (ℕ × ℕ × ℕ) => removeTriVerts q.1.2.1 q.2)
      (encPair (encPair encGraph (encPair (encList encNat) (encList encTri))) encTri)
      (encList encNat) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_removeTriVerts.comp (hremQ.prod htQ)
  have hcons : ComputableInPolyTime
      (fun q : (Graph × (List ℕ × List (ℕ × ℕ × ℕ))) × (ℕ × ℕ × ℕ) => q.2 :: q.1.2.2)
      (encPair (encPair encGraph (encPair (encList encNat) (encList encTri))) encTri)
      (encList encTri) := by
    simpa only [Function.comp_def] using (ComputableInPolyTime.cons encTri).comp (htQ.prod haccQ)
  exact hfilt.prod hcons

/-- Loop invariant for `greedyTrianglePacking`: `rem` is a sublist of `G.distinctVertices`,
`acc` is a list of vertex-disjoint triangles in `G` whose flattened vertices partition
`G.distinctVertices` together with `rem`, and either at least `i` triangles have been found or no
triangle remains in `rem`. -/
private def GreedyInv (G : Graph) (i : ℕ) (st : List ℕ × List (ℕ × ℕ × ℕ)) : Prop :=
  List.Sublist st.1 G.distinctVertices ∧
  (∀ t ∈ st.2, t.1 ∈ G.vertices ∧ t.2.1 ∈ G.vertices ∧ t.2.2 ∈ G.vertices ∧
    G.toSimpleGraph.Adj t.1 t.2.1 ∧ G.toSimpleGraph.Adj t.2.1 t.2.2 ∧
    G.toSimpleGraph.Adj t.1 t.2.2) ∧
  (flatTriVerts st.2).Nodup ∧
  (∀ v ∈ st.1, v ∉ flatTriVerts st.2) ∧
  (∀ v ∈ G.vertices, v ∈ st.1 ∨ v ∈ flatTriVerts st.2) ∧
  st.1.length + 3 * st.2.length = G.distinctVertices.length ∧
  (i ≤ st.2.length ∨ findTriangle G st.1 = none)

private lemma greedyInv_base (G : Graph) : GreedyInv G 0 (G.distinctVertices, []) := by
  refine ⟨List.Sublist.refl _, fun _ h => by simp at h, by simp [flatTriVerts],
    fun _ _ => by simp [flatTriVerts], fun v hv => Or.inl (Graph.mem_distinctVertices.mpr hv),
    by simp, Or.inl (Nat.zero_le _)⟩

private lemma greedyInv_step {G : Graph} {i : ℕ} {st : List ℕ × List (ℕ × ℕ × ℕ)}
    (hinv : GreedyInv G i st) : GreedyInv G (i + 1) (greedyTriStep G st) := by
  rcases st with ⟨rem, acc⟩
  rcases hinv with ⟨hsub, htri, hnodup, hdisj, hpart, hlen, hterm⟩
  dsimp only at hsub htri hnodup hdisj hpart hlen hterm
  unfold greedyTriStep
  cases hft : findTriangle G rem with
  | none =>
    simp only [Option.elim_none]
    exact ⟨hsub, htri, hnodup, hdisj, hpart, hlen, Or.inr hft⟩
  | some t =>
    rcases t with ⟨u, v, w⟩
    simp only [Option.elim_some, removeTriVerts]
    obtain ⟨hu, hv, hw, huv, hvw, huw⟩ := findTriangle_some hft
    have huv_ne : u ≠ v := G.toSimpleGraph.ne_of_adj huv
    have hvw_ne : v ≠ w := G.toSimpleGraph.ne_of_adj hvw
    have huw_ne : u ≠ w := G.toSimpleGraph.ne_of_adj huw
    have huV : u ∈ G.vertices := Graph.mem_distinctVertices.mp (hsub.subset hu)
    have hvV : v ∈ G.vertices := Graph.mem_distinctVertices.mp (hsub.subset hv)
    have hwV : w ∈ G.vertices := Graph.mem_distinctVertices.mp (hsub.subset hw)
    have hp_iff : ∀ x, notInTri (u, v, w) x = true ↔ x ≠ u ∧ x ≠ v ∧ x ≠ w := fun x => by
      simp [notInTri, and_assoc]
    have hrem_nodup : rem.Nodup := G.nodup_distinctVertices.sublist hsub
    have hsub' : List.Sublist (rem.filter fun x => notInTri (u, v, w) x) G.distinctVertices :=
      (List.filter_sublist).trans hsub
    have htri' : ∀ t' ∈ (u, v, w) :: acc,
        t'.1 ∈ G.vertices ∧ t'.2.1 ∈ G.vertices ∧ t'.2.2 ∈ G.vertices ∧
        G.toSimpleGraph.Adj t'.1 t'.2.1 ∧ G.toSimpleGraph.Adj t'.2.1 t'.2.2 ∧
        G.toSimpleGraph.Adj t'.1 t'.2.2 := by
      intro t' ht'
      rcases List.mem_cons.mp ht' with rfl | ht'
      · exact ⟨huV, hvV, hwV, huv, hvw, huw⟩
      · exact htri t' ht'
    have hnodup' : (flatTriVerts ((u, v, w) :: acc)).Nodup := by
      simp only [flatTriVerts, List.flatMap_cons, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨huv_ne, huw_ne, hdisj u hu⟩, ⟨hvw_ne, hdisj v hv⟩, hdisj w hw, hnodup⟩
    have hdisj' : ∀ x ∈ rem.filter fun x => notInTri (u, v, w) x,
        x ∉ flatTriVerts ((u, v, w) :: acc) := by
      intro x hx hmem
      have hx' := List.mem_filter.mp hx
      have hne := (hp_iff x).mp hx'.2
      simp only [flatTriVerts, List.flatMap_cons, List.cons_append, List.nil_append,
        List.mem_cons] at hmem
      rcases hmem with rfl | rfl | rfl | hmem
      · exact hne.1 rfl
      · exact hne.2.1 rfl
      · exact hne.2.2 rfl
      · exact hdisj x hx'.1 hmem
    have hpart' : ∀ x ∈ G.vertices,
        x ∈ (rem.filter fun x => notInTri (u, v, w) x) ∨
          x ∈ flatTriVerts ((u, v, w) :: acc) := by
      intro x hx
      by_cases hx3 : x = u ∨ x = v ∨ x = w
      · right
        simp only [flatTriVerts, List.flatMap_cons, List.cons_append, List.nil_append,
          List.mem_cons]
        rcases hx3 with rfl | rfl | rfl <;> simp
      · push Not at hx3
        rcases hpart x hx with hxr | hxa
        · exact Or.inl (List.mem_filter.mpr ⟨hxr, (hp_iff x).mpr hx3⟩)
        · right
          simp only [flatTriVerts, List.flatMap_cons, List.cons_append, List.nil_append,
            List.mem_cons]
          exact Or.inr (Or.inr (Or.inr hxa))
    have hlen_filt : (rem.filter fun x => notInTri (u, v, w) x).length + 3 = rem.length := by
      have hfin : (rem.filter fun x => notInTri (u, v, w) x).toFinset =
          rem.toFinset \ {u, v, w} := by
        ext x
        simp only [List.mem_toFinset, List.mem_filter, hp_iff, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, not_or]
      have hsub3 : ({u, v, w} : Finset ℕ) ⊆ rem.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [List.mem_toFinset]
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({u, v, w} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv_ne, huw_ne]),
          Finset.card_insert_of_notMem (by simp [hvw_ne]), Finset.card_singleton]
      have hcf := congrArg Finset.card hfin
      rw [List.toFinset_card_of_nodup (hrem_nodup.filter _), Finset.card_sdiff_of_subset hsub3,
        List.toFinset_card_of_nodup hrem_nodup, hcard3] at hcf
      have h3le : 3 ≤ rem.length := by
        have := Finset.card_le_card hsub3
        rw [hcard3, List.toFinset_card_of_nodup hrem_nodup] at this
        exact this
      omega
    have hlen' : (rem.filter fun x => notInTri (u, v, w) x).length +
        3 * ((u, v, w) :: acc).length = G.distinctVertices.length := by
      simp only [List.length_cons]; omega
    have hterm' : i + 1 ≤ ((u, v, w) :: acc).length ∨
        findTriangle G (rem.filter fun x => notInTri (u, v, w) x) = none := by
      rcases hterm with hi | hnone
      · exact Or.inl (by simp only [List.length_cons]; omega)
      · rw [hnone] at hft; exact absurd hft (by simp)
    exact ⟨hsub', htri', hnodup', hdisj', hpart', hlen', hterm'⟩

private lemma length_encNat_of_mem_list {v : ℕ} {L : List ℕ} (hv : v ∈ L) :
    (encNat v).length ≤ (encList encNat L).length := by
  induction L with
  | nil => cases hv
  | cons a t ih =>
    simp only [encList_cons, List.length_append, Turing.MultiTapeTM.length_frame]
    rcases List.mem_cons.mp hv with rfl | ht
    · omega
    · have := ih ht; omega

private lemma length_encNat_of_mem_vertices {G : Graph} {v : ℕ} (hv : v ∈ G.vertices) :
    (encNat v).length ≤ (encGraph G).length := by
  have h1 : (encNat v).length ≤ (encList encNat G.vertices).length :=
    length_encNat_of_mem_list hv
  have h2 : (encList encNat G.vertices).length ≤ (encGraph G).length := by
    rw [encGraph_apply, length_encPair]; dsimp only; omega
  omega

private lemma length_distinctVertices_le_vertices (G : Graph) :
    G.distinctVertices.length ≤ G.vertices.length := by
  rw [← List.toFinset_card_of_nodup G.nodup_distinctVertices]
  exact (Finset.card_le_card fun v hv =>
    List.mem_toFinset.mpr (Graph.mem_distinctVertices.mp (List.mem_toFinset.mp hv))).trans
      (List.toFinset_card_le _)

private lemma greedyInv_enc_bound {G : Graph} {i : ℕ} {st : List ℕ × List (ℕ × ℕ × ℕ)}
    (hinv : GreedyInv G i st) :
    (encPair (encList encNat) (encList encTri) st).length ≤
      32 * ((encGraph G).length + 1) ^ 2 := by
  rcases st with ⟨rem, acc⟩
  rcases hinv with ⟨hsub, htri, _, _, _, hlen, _⟩
  dsimp only at hsub htri hlen
  set L : ℕ := (encGraph G).length
  have hn_le : G.distinctVertices.length ≤ L :=
    (length_distinctVertices_le_vertices G).trans G.length_vertices_le_encGraph
  have hrem_len : rem.length ≤ L := hsub.length_le.trans hn_le
  have hacc_len : acc.length ≤ L := by omega
  have hrem_enc : (encList encNat rem).length ≤ (2 * L + 1) * L := by
    have h := length_encList_le encNat rem (b := L) fun v hv =>
      length_encNat_of_mem_vertices (Graph.mem_distinctVertices.mp (hsub.subset hv))
    calc (encList encNat rem).length ≤ rem.length * (2 * L + 1) := h
      _ ≤ L * (2 * L + 1) := Nat.mul_le_mul_right _ hrem_len
      _ = (2 * L + 1) * L := Nat.mul_comm _ _
  have hacc_enc : (encList encTri acc).length ≤ (12 * L + 9) * L := by
    have h := length_encList_le encTri acc (b := 6 * L + 4) fun t ht => by
      obtain ⟨h1, h2, h3, -, -, -⟩ := htri t ht
      have e1 := length_encNat_of_mem_vertices h1
      have e2 := length_encNat_of_mem_vertices h2
      have e3 := length_encNat_of_mem_vertices h3
      simp only [encTri, length_encPair]
      omega
    calc (encList encTri acc).length ≤ acc.length * (2 * (6 * L + 4) + 1) := h
      _ ≤ L * (2 * (6 * L + 4) + 1) := Nat.mul_le_mul_right _ hacc_len
      _ = (12 * L + 9) * L := (fun l : ℕ => by ring : ∀ l : ℕ, l * (2 * (6 * l + 4) + 1) =
          (12 * l + 9) * l) L
  rw [length_encPair]
  have hsq : L * L + 2 * L + 1 = (L + 1) ^ 2 :=
    (fun l : ℕ => by ring : ∀ l : ℕ, l * l + 2 * l + 1 = (l + 1) ^ 2) L
  nlinarith

private lemma greedyTrianglePacking_full :
    ComputableInPolyTime greedyTrianglePacking encGraph (encList encTri) ∧
      ∀ G : Graph, GreedyInv G G.distinctVertices.length
        ((greedyTriStep G)^[G.distinctVertices.length] (G.distinctVertices, [])) := by
  have hspec := iterateWith_spec
    (encPar := encGraph) (encState := encPair (encList encNat) (encList encTri))
    (par := id) (count := fun G : Graph => G.distinctVertices.length)
    (init := fun G : Graph => (G.distinctVertices, ([] : List (ℕ × ℕ × ℕ))))
    (step := greedyTriStep)
    id'
    ((ComputableInPolyTime.length_list encNat).comp Graph.computableInPolyTime_distinctVertices)
    (Graph.computableInPolyTime_distinctVertices.prod (const []))
    computableInPolyTime_greedyTriStep
    GreedyInv
    greedyInv_base
    (fun _ _ _ _ hinv => greedyInv_step hinv)
    (size := fun G : Graph => 32 * ((encGraph G).length + 1) ^ 2)
    (by
      have h1 : PolyBounded (fun G : Graph => (encGraph G).length)
          (fun G : Graph => (encGraph G).length + 1) := PolyBounded.self.add (.const 1)
      exact (PolyBounded.const 32).mul (h1.mul h1) |> fun h => by
        simpa only [sq] using h)
    (fun _ _ _ _ hinv => greedyInv_enc_bound hinv)
  exact ⟨(ComputableInPolyTime.snd (encList encNat) (encList encTri)).comp hspec.1, hspec.2⟩

theorem computableInPolyTime_greedyTrianglePacking :
    ComputableInPolyTime greedyTrianglePacking encGraph (encList encTri) :=
  greedyTrianglePacking_full.1

theorem computableInPolyTime_flatTriVerts :
    ComputableInPolyTime flatTriVerts (encList encTri) (encList encNat) := by
  unfold flatTriVerts
  apply flatMapWithInput id'
  have h1 : ComputableInPolyTime (fun p : List (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.1)
      (encPair (encList encTri) encTri) encNat := by fun_prop
  have h2 : ComputableInPolyTime (fun p : List (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.2.1)
      (encPair (encList encTri) encTri) encNat := by fun_prop
  have h3 : ComputableInPolyTime (fun p : List (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.2.2)
      (encPair (encList encTri) encTri) encNat := by fun_prop
  exact (ComputableInPolyTime.cons encNat).comp
    (h1.prod ((ComputableInPolyTime.cons encNat).comp
      (h2.prod ((ComputableInPolyTime.cons encNat).comp (h3.prod (const []))))))

/-- Convert a list of disjoint valid triangles in `G` into a `Finset (Finset {v // v ∈ G.vertices})`
for `IsTrianglePacking`. -/
noncomputable def triListToFinset (G : Graph) (T : List (ℕ × ℕ × ℕ)) :
    Finset (Finset {v // v ∈ G.vertices}) :=
  T.toFinset.image fun t =>
    Finset.univ.filter fun v : {x // x ∈ G.vertices} =>
      v.1 = t.1 ∨ v.1 = t.2.1 ∨ v.1 = t.2.2

private lemma nodup_of_flatTriVerts_nodup :
    ∀ {L : List (ℕ × ℕ × ℕ)}, (flatTriVerts L).Nodup → L.Nodup
  | [], _ => List.nodup_nil
  | t :: ts, h => by
    simp only [flatTriVerts, List.flatMap_cons, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, not_or] at h
    refine List.nodup_cons.mpr ⟨fun ht => ?_, nodup_of_flatTriVerts_nodup h.2.2.2⟩
    exact h.1.2.2 (mem_flatTriVerts_iff.mpr ⟨t, ht, Or.inl rfl⟩)

private lemma disjoint_tri_of_flatTriVerts_nodup :
    ∀ {L : List (ℕ × ℕ × ℕ)}, (flatTriVerts L).Nodup →
      ∀ t₁ ∈ L, ∀ t₂ ∈ L, t₁ ≠ t₂ →
        t₁.1 ≠ t₂.1 ∧ t₁.1 ≠ t₂.2.1 ∧ t₁.1 ≠ t₂.2.2 ∧
        t₁.2.1 ≠ t₂.1 ∧ t₁.2.1 ≠ t₂.2.1 ∧ t₁.2.1 ≠ t₂.2.2 ∧
        t₁.2.2 ≠ t₂.1 ∧ t₁.2.2 ≠ t₂.2.1 ∧ t₁.2.2 ≠ t₂.2.2
  | [], _, _, h, _, _, _ => by cases h
  | a :: l, h, t₁, ht₁, t₂, ht₂, hne => by
    simp only [flatTriVerts, List.flatMap_cons, List.cons_append, List.nil_append,
      List.nodup_cons, List.mem_cons, not_or] at h
    have h1 : a.1 ∉ flatTriVerts l := h.1.2.2
    have h2 : a.2.1 ∉ flatTriVerts l := h.2.1.2
    have h3 : a.2.2 ∉ flatTriVerts l := h.2.2.1
    rcases List.mem_cons.mp ht₁ with rfl | ht₁' <;> rcases List.mem_cons.mp ht₂ with rfl | ht₂'
    · exact absurd rfl hne
    · exact ⟨fun e => h1 (mem_flatTriVerts_iff.mpr ⟨t₂, ht₂', Or.inl e⟩),
        fun e => h1 (mem_flatTriVerts_iff.mpr ⟨t₂, ht₂', Or.inr (Or.inl e)⟩),
        fun e => h1 (mem_flatTriVerts_iff.mpr ⟨t₂, ht₂', Or.inr (Or.inr e)⟩),
        fun e => h2 (mem_flatTriVerts_iff.mpr ⟨t₂, ht₂', Or.inl e⟩),
        fun e => h2 (mem_flatTriVerts_iff.mpr ⟨t₂, ht₂', Or.inr (Or.inl e)⟩),
        fun e => h2 (mem_flatTriVerts_iff.mpr ⟨t₂, ht₂', Or.inr (Or.inr e)⟩),
        fun e => h3 (mem_flatTriVerts_iff.mpr ⟨t₂, ht₂', Or.inl e⟩),
        fun e => h3 (mem_flatTriVerts_iff.mpr ⟨t₂, ht₂', Or.inr (Or.inl e)⟩),
        fun e => h3 (mem_flatTriVerts_iff.mpr ⟨t₂, ht₂', Or.inr (Or.inr e)⟩)⟩
    · exact ⟨fun e => h1 (mem_flatTriVerts_iff.mpr ⟨t₁, ht₁', Or.inl e.symm⟩),
        fun e => h2 (mem_flatTriVerts_iff.mpr ⟨t₁, ht₁', Or.inl e.symm⟩),
        fun e => h3 (mem_flatTriVerts_iff.mpr ⟨t₁, ht₁', Or.inl e.symm⟩),
        fun e => h1 (mem_flatTriVerts_iff.mpr ⟨t₁, ht₁', Or.inr (Or.inl e.symm)⟩),
        fun e => h2 (mem_flatTriVerts_iff.mpr ⟨t₁, ht₁', Or.inr (Or.inl e.symm)⟩),
        fun e => h3 (mem_flatTriVerts_iff.mpr ⟨t₁, ht₁', Or.inr (Or.inl e.symm)⟩),
        fun e => h1 (mem_flatTriVerts_iff.mpr ⟨t₁, ht₁', Or.inr (Or.inr e.symm)⟩),
        fun e => h2 (mem_flatTriVerts_iff.mpr ⟨t₁, ht₁', Or.inr (Or.inr e.symm)⟩),
        fun e => h3 (mem_flatTriVerts_iff.mpr ⟨t₁, ht₁', Or.inr (Or.inr e.symm)⟩)⟩
    · exact disjoint_tri_of_flatTriVerts_nodup h.2.2.2 t₁ ht₁' t₂ ht₂' hne

/-- Every prefix `T.take s` (`s ≤ T.length`) of `T = greedyTrianglePacking G` yields a valid
`IsTrianglePacking G.induced` of cardinality `s` whose vertex union equals
`modFinset G (flatTriVerts (T.take s))`. -/
theorem greedyTrianglePacking_take_spec (G : Graph) {s : ℕ}
    (hs : s ≤ (greedyTrianglePacking G).length) :
    let T_s := (greedyTrianglePacking G).take s
    let P := triListToFinset G T_s
    IsTrianglePacking G.induced P ∧ P.card = s ∧
      P.biUnion id = modFinset G (flatTriVerts T_s) := by
  intro T_s P
  have hinv := greedyTrianglePacking_full.2 G
  rcases hinv with ⟨hsub, htri_all, hnodup_all, hdisj_all, hpart_all, hlen_all, hterm_all⟩
  have hTs_sub : List.Sublist T_s (greedyTrianglePacking G) := List.take_sublist s _
  have hTs_len : T_s.length = s := List.length_take_of_le hs
  have htri : ∀ t ∈ T_s, t.1 ∈ G.vertices ∧ t.2.1 ∈ G.vertices ∧ t.2.2 ∈ G.vertices ∧
      G.toSimpleGraph.Adj t.1 t.2.1 ∧ G.toSimpleGraph.Adj t.2.1 t.2.2 ∧
      G.toSimpleGraph.Adj t.1 t.2.2 := fun t ht => htri_all t (hTs_sub.subset ht)
  have hflat_sub : List.Sublist (flatTriVerts T_s) (flatTriVerts (greedyTrianglePacking G)) :=
    hTs_sub.flatMap _
  have hnodup_flat : (flatTriVerts T_s).Nodup := hnodup_all.sublist hflat_sub
  have hnodup_Ts : T_s.Nodup := nodup_of_flatTriVerts_nodup hnodup_flat
  let mkTri : (ℕ × ℕ × ℕ) → Finset {v // v ∈ G.vertices} := fun t =>
    Finset.univ.filter fun v : {x // x ∈ G.vertices} =>
      v.1 = t.1 ∨ v.1 = t.2.1 ∨ v.1 = t.2.2
  have hdisj_T : ∀ t₁ ∈ T_s, ∀ t₂ ∈ T_s, t₁ ≠ t₂ → Disjoint (mkTri t₁) (mkTri t₂) := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [mkTri, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    have hrel := disjoint_tri_of_flatTriVerts_nodup hnodup_flat t₁ ht₁ t₂ ht₂ hne
    rcases hv₁ with h1 | h1 | h1 <;> rcases hv₂ with h2 | h2 | h2
    · exact hrel.1 (h1.symm.trans h2)
    · exact hrel.2.1 (h1.symm.trans h2)
    · exact hrel.2.2.1 (h1.symm.trans h2)
    · exact hrel.2.2.2.1 (h1.symm.trans h2)
    · exact hrel.2.2.2.2.1 (h1.symm.trans h2)
    · exact hrel.2.2.2.2.2.1 (h1.symm.trans h2)
    · exact hrel.2.2.2.2.2.2.1 (h1.symm.trans h2)
    · exact hrel.2.2.2.2.2.2.2.1 (h1.symm.trans h2)
    · exact hrel.2.2.2.2.2.2.2.2 (h1.symm.trans h2)
  have hmk_nclique : ∀ t ∈ T_s, G.induced.IsNClique 3 (mkTri t) := by
    intro t ht
    obtain ⟨h1, h2, h3, h12, h23, h13⟩ := htri t ht
    have hne12 : (⟨t.1, h1⟩ : {v // v ∈ G.vertices}) ≠ ⟨t.2.1, h2⟩ :=
      fun h => G.toSimpleGraph.ne_of_adj h12 (congrArg Subtype.val h)
    have hne23 : (⟨t.2.1, h2⟩ : {v // v ∈ G.vertices}) ≠ ⟨t.2.2, h3⟩ :=
      fun h => G.toSimpleGraph.ne_of_adj h23 (congrArg Subtype.val h)
    have hne13 : (⟨t.1, h1⟩ : {v // v ∈ G.vertices}) ≠ ⟨t.2.2, h3⟩ :=
      fun h => G.toSimpleGraph.ne_of_adj h13 (congrArg Subtype.val h)
    have heq : mkTri t = {⟨t.1, h1⟩, ⟨t.2.1, h2⟩, ⟨t.2.2, h3⟩} := by
      ext v
      simp only [mkTri, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff]
    rw [SimpleGraph.isNClique_iff, heq]
    refine ⟨?_, ?_⟩
    · intro a ha b hb hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact h12
      · exact h13
      · exact h12.symm
      · exact absurd rfl hne
      · exact h23
      · exact h13.symm
      · exact h23.symm
      · exact absurd rfl hne
    · rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
        Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
  have hmk_inj : Set.InjOn mkTri (T_s.toFinset : Set (ℕ × ℕ × ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_contra hne
    have hd := hdisj_T t₁ (List.mem_toFinset.mp ht₁) t₂ (List.mem_toFinset.mp ht₂) hne
    rw [heq, disjoint_self] at hd
    have hc := (hmk_nclique t₂ (List.mem_toFinset.mp ht₂)).card_eq
    rw [hd, Finset.bot_eq_empty, Finset.card_empty] at hc
    omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro C hC
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hC
    exact hmk_nclique t (List.mem_toFinset.mp ht)
  · intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hC₂
    exact hdisj_T t₁ (List.mem_toFinset.mp ht₁) t₂ (List.mem_toFinset.mp ht₂)
      (fun h => hne (congrArg mkTri h))
  · dsimp only [P, triListToFinset]
    rw [Finset.card_image_of_injOn hmk_inj, List.toFinset_card_of_nodup hnodup_Ts, hTs_len]
  · ext v
    simp only [P, triListToFinset, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, id_eq,
      mem_modFinset_iff, mem_flatTriVerts_iff]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨t, ht, hv⟩
    · rintro ⟨t, ht, hv⟩
      exact ⟨mkTri t, ⟨t, ht, rfl⟩, by simpa [mkTri] using hv⟩

/-- The full `greedyTrianglePacking G` is a **maximal** triangle packing of `G.induced`; in
particular `flatTriVerts (greedyTrianglePacking G)` is a `K₃`-free modulator of `G.induced`. -/
theorem greedyTrianglePacking_maximal (G : Graph) :
    IsMaximalTrianglePacking G.induced (triListToFinset G (greedyTrianglePacking G)) ∧
      IsK3FreeModulator G.induced {v : {x // x ∈ G.vertices} |
        v.1 ∈ flatTriVerts (greedyTrianglePacking G)} := by
  have htake := greedyTrianglePacking_take_spec G le_rfl
  rw [List.take_length] at htake
  have hinv := greedyTrianglePacking_full.2 G
  rcases hinv with ⟨hsub, _, _, hdisj, hpart, hlen, hterm⟩
  set rem := ((greedyTriStep G)^[G.distinctVertices.length] (G.distinctVertices, [])).1
  have hnone : findTriangle G rem = none := by
    rcases hterm with hge | hnone
    · cases h0 : G.distinctVertices.length with
      | zero =>
        have hrem0 : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hrem0]; simp [findTriangle]
      | succ m => omega
    · exact hnone
  have hfree : (G.induced.induce
      ((triListToFinset G (greedyTrianglePacking G)).biUnion id :
        Set {x // x ∈ G.vertices})ᶜ).CliqueFree 3 := by
    rw [htake.2.2]
    intro C hC
    rw [SimpleGraph.isNClique_iff] at hC
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hC.2
    have hu_rem : u.1.1 ∈ rem := by
      have hnot : u.1.1 ∉ flatTriVerts (greedyTrianglePacking G) :=
        mt mem_modFinset_iff.mpr u.2
      exact (hpart u.1.1 u.1.2).resolve_right hnot
    have hv_rem : v.1.1 ∈ rem := by
      have hnot : v.1.1 ∉ flatTriVerts (greedyTrianglePacking G) :=
        mt mem_modFinset_iff.mpr v.2
      exact (hpart v.1.1 v.1.2).resolve_right hnot
    have hw_rem : w.1.1 ∈ rem := by
      have hnot : w.1.1 ∉ flatTriVerts (greedyTrianglePacking G) :=
        mt mem_modFinset_iff.mpr w.2
      exact (hpart w.1.1 w.1.2).resolve_right hnot
    have hadj_uv : G.toSimpleGraph.Adj u.1.1 v.1.1 :=
      hC.1 (by simp) (by simp) huv
    have hadj_vw : G.toSimpleGraph.Adj v.1.1 w.1.1 :=
      hC.1 (by simp) (by simp) hvw
    have hadj_uw : G.toSimpleGraph.Adj u.1.1 w.1.1 :=
      hC.1 (by simp) (by simp) huw
    exact findTriangle_none hnone _ hu_rem _ hv_rem _ hw_rem ⟨hadj_uv, hadj_vw, hadj_uw⟩
  have hset_eq : ((triListToFinset G (greedyTrianglePacking G)).biUnion id :
      Set {x // x ∈ G.vertices}) = {v | v.1 ∈ flatTriVerts (greedyTrianglePacking G)} := by
    rw [htake.2.2]; ext v; simp [mem_modFinset_iff]
  refine ⟨⟨htake.1, hfree⟩, ?_⟩
  exact hset_eq ▸ hfree

/-! ### 2. Vertex Deletion and Matching-Number Preservation -/

/-- Delete a list of vertices `S` from `G`, keeping `G.distinctVertices \ S` and incident edges. -/
def deleteVertices (G : Graph) (S : List ℕ) : Graph :=
  ⟨G.distinctVertices.filter fun v => !memNatList S v,
    G.edges.filter fun e => !memNatList S e.1 && !memNatList S e.2⟩

theorem computableInPolyTime_deleteVertices :
    ComputableInPolyTime (fun p : Graph × List ℕ => deleteVertices p.1 p.2)
      (encPair encGraph (encList encNat)) encGraph := by
  unfold deleteVertices
  refine encGraph_mk_polyTime ?_ ?_
  · apply filterWithInput (Graph.computableInPolyTime_distinctVertices.comp (fst _ _))
    have hS : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2)
        (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := snd' (fst _ _)
    have hv : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.2)
        (encPair (encPair encGraph (encList encNat)) encNat) encNat := snd _ _
    exact ComputableInPolyTime.bool_not.comp (polyTime_memNatList.comp (hS.prod hv))
  · apply filterWithInput (encGraph_edges_polyTime (fst _ _))
    have hS : ComputableInPolyTime (fun p : (Graph × List ℕ) × (ℕ × ℕ) => p.1.2)
        (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) (encList encNat) :=
      snd' (fst _ _)
    have he1 : ComputableInPolyTime (fun p : (Graph × List ℕ) × (ℕ × ℕ) => p.2.1)
        (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) encNat :=
      fst' (snd _ _)
    have he2 : ComputableInPolyTime (fun p : (Graph × List ℕ) × (ℕ × ℕ) => p.2.2)
        (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) encNat :=
      snd' (snd _ _)
    have h1 : ComputableInPolyTime (fun p : (Graph × List ℕ) × (ℕ × ℕ) => !memNatList p.1.2 p.2.1)
        (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) encBool :=
      ComputableInPolyTime.bool_not.comp (polyTime_memNatList.comp (hS.prod he1))
    have h2 : ComputableInPolyTime (fun p : (Graph × List ℕ) × (ℕ × ℕ) => !memNatList p.1.2 p.2.2)
        (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) encBool :=
      ComputableInPolyTime.bool_not.comp (polyTime_memNatList.comp (hS.prod he2))
    exact ComputableInPolyTime.bool_and.comp (h1.prod h2)

lemma mem_deleteVertices_vertices (G : Graph) (S : List ℕ) (v : ℕ) :
    v ∈ (deleteVertices G S).vertices ↔ v ∈ G.vertices ∧ v ∉ S := by
  simp only [deleteVertices, List.mem_filter, Graph.mem_distinctVertices, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, memNatList_eq_true_iff]

/-- Graph isomorphism `(deleteVertices G S).induced ≃g G.induced.induce {v | v.1 ∉ S}`. -/
def deleteVerticesIso (G : Graph) (S : List ℕ) :
    (deleteVertices G S).induced ≃g
      G.induced.induce {v : {x // x ∈ G.vertices} | v.1 ∉ S} where
  toFun v := ⟨⟨v.1, ((mem_deleteVertices_vertices G S v.1).mp v.2).1⟩,
    ((mem_deleteVertices_vertices G S v.1).mp v.2).2⟩
  invFun v := ⟨v.1.1, (mem_deleteVertices_vertices G S v.1.1).mpr ⟨v.1.2, v.2⟩⟩
  left_inv v := Subtype.ext rfl
  right_inv v := Subtype.ext (Subtype.ext rfl)
  map_rel_iff' := by
    intro u v
    have hu := (mem_deleteVertices_vertices G S u.1).mp u.2
    have hv := (mem_deleteVertices_vertices G S v.1).mp v.2
    have huB : (!memNatList S u.1) = true := by
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro h; exact hu.2 ((memNatList_eq_true_iff S u.1).mp h)
    have hvB : (!memNatList S v.1) = true := by
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro h; exact hv.2 ((memNatList_eq_true_iff S v.1).mp h)
    change G.toSimpleGraph.Adj u.1 v.1 ↔ (deleteVertices G S).toSimpleGraph.Adj u.1 v.1
    simp only [Graph.toSimpleGraph_adj, deleteVertices, List.mem_filter, Bool.and_eq_true, huB, hvB,
      and_true]

private lemma matchingNum_le_of_iso {V W : Type*} [Finite V] [Finite W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    matchingNum G₁ ≤ matchingNum G₂ := by
  obtain ⟨f, g, hf, hg, hfg, hadj⟩ := exists_max_matching_pairs G₁
  exact le_matchingNum_iff_exists_pairs.mpr ⟨e ∘ f, e ∘ g, e.injective.comp hf,
    e.injective.comp hg, fun i j h => hfg i j (e.injective h),
    fun i => e.map_adj_iff.mpr (hadj i)⟩

/-- Matching number is invariant under graph isomorphism on finite vertex sets. -/
lemma matchingNum_congr {V W : Type*} [Finite V] [Finite W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    matchingNum G₁ = matchingNum G₂ :=
  le_antisymm (matchingNum_le_of_iso e) (matchingNum_le_of_iso e.symm)

/-- The polynomial-time maximum matching of `deleteVertices G S` has cardinality equal to
`matchingNum (G.induced.induce {v | v.1 ∉ S})`. -/
lemma length_maximumMatching_deleteVertices (G : Graph) (S : List ℕ) :
    (deleteVertices G S).maximumMatching.length =
      matchingNum (G.induced.induce {v : {x // x ∈ G.vertices} | v.1 ∉ S}) := by
  rw [length_maximumMatching_eq_matchingNum, matchingNum_congr (deleteVerticesIso G S)]

end Papers.arxiv_2509_12347
