module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Z. Q. Chen, S. Kitaev, X. Lang, A.
   Pyatkin, R. Tang, "Efficient k-mer Dataset Compression Using Eulerian Covers of de Bruijn
   Graphs and BWT", arXiv:2510.22404, https://arxiv.org/abs/2510.22404v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22404.KmerRepresentation
public import Papers.arxiv_2510_22404.MultigraphEulerian

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# De Bruijn Multigraphs, Walk Spelling, and Optimal Local Eulerization

This module formalizes Section 2.4 (`dBG(M)` and `\spell(T)`), Section 3.2 (Algorithm 2 and
Lemma 1 `thm:local_Euler`), and Section 3.6 (`|E'| ≤ |E|` and Algorithm 2 complexity bounds):

1. **De Bruijn multigraph `dBG(M)`**: vertex set `DBGVertex M` of active `(k - 1)`-mers and arrow
   family `DBGArrow M` with one directed edge per `k`-mer occurrence in `M`, having `|E| = |M|` and
   no isolated vertices.
2. **Walk spelling (`\spell(T)`)**: `spellDBGWalk` reconstructs a string from a directed walk in
   `dBG(M)` (`1 ≤ k`) whose contiguous `k`-mer multiset `puff` equals the multiset of traversed
   `k`-mer arrows, lifting any Eulerian cover of `dBG(M)` to a lossless text representation of `M`.
3. **Local Eulerization (Algorithm 2 & Lemma 1)**: `excessInList` (`S⁺`), `excessOutList` (`S⁻`),
   `addedEdgeList` (`E'`), and `EulerizedArrow Q`. We prove `EulerizedArrow Q` is balanced and local
   Eulerian, `2 * |E'| = ∑ v, |δ(v)|`, `|E'|` is minimum among all local-Eulerian extensions,
   `|E'| ≤ |E|`, and `S⁺ ∩ S⁻ = ∅`.
4. **Running example and Algorithm 2 source discrepancy**: verification on the 7-kmer `k = 4`
   example of Equation (1) / Figure 1 (`|V| = 9`, `|E| = 7`, `|E'| = 3`), with a counterexample
   showing that reversing the edge direction to `(s_i^-, s_i^+)` as printed in Algorithm 2 line 12
   fails to balance `dBG(M)`.

## Main declarations

- `Papers.arxiv_2510_22404.dbgVertices`, `Papers.arxiv_2510_22404.DBGVertex`,
  `Papers.arxiv_2510_22404.DBGArrow`, `Papers.arxiv_2510_22404.arcCount_dbgArrow`,
  `Papers.arxiv_2510_22404.inDegree_dbgArrow_eq_card`,
  `Papers.arxiv_2510_22404.outDegree_dbgArrow_eq_card`,
  `Papers.arxiv_2510_22404.activeComponentCount_dbgArrow`
- `Papers.arxiv_2510_22404.spellDBGWalk`, `Papers.arxiv_2510_22404.puffWord_spellDBGWalk`,
  `Papers.arxiv_2510_22404.puffMultiset_spellEulerianCover`
- `Papers.arxiv_2510_22404.excessInList`, `Papers.arxiv_2510_22404.excessOutList`,
  `Papers.arxiv_2510_22404.addedEdgeList`, `Papers.arxiv_2510_22404.EulerizedArrow`
- `Papers.arxiv_2510_22404.isBalanced_eulerizedArrow`,
  `Papers.arxiv_2510_22404.isLocalEulerian_eulerizedArrow`,
  `Papers.arxiv_2510_22404.two_mul_length_addedEdgeList`,
  `Papers.arxiv_2510_22404.le_arcCount_of_isLocalEulerian_sum`,
  `Papers.arxiv_2510_22404.le_sub_arcCount_of_isLocalEulerian_embedding`,
  `Papers.arxiv_2510_22404.length_addedEdgeList_le_arcCount`
- `Papers.arxiv_2510_22404.fig1Multiset`, `Papers.arxiv_2510_22404.fig1_dbg_counts`,
  `Papers.arxiv_2510_22404.fig1_stage4_witness`,
  `Papers.arxiv_2510_22404.localEulerian_iff_isBalanced_witness`,
  `Papers.arxiv_2510_22404.lemma1_optimality_witness`,
  `Papers.arxiv_2510_22404.buggyAlgorithm2_not_balanced_on_fig1`

## Source correspondence

- `compression-final.tex` (`arXiv:2510.22404`):
  - Section 2.4 (`dBG(M)` and `\spell(T)`): `dbgVertices`, `DBGVertex`, `DBGArrow`,
    `arcCount_dbgArrow`, `inDegree_dbgArrow_eq_card`, `outDegree_dbgArrow_eq_card`,
    `spellDBGWalk`, `puffWord_spellDBGWalk`.
  - Section 3, Eq. (1) & Figure 1: `fig1Kmers`, `fig1Multiset`,
    `fig1_dbg_counts`, `fig1_stage4_witness`.
  - Section 3.2, Algorithm 2 & Lemma 1: `excessInList`, `excessOutList`, `addedEdgeList`,
    `EulerizedArrow`, `isBalanced_eulerizedArrow`, `isLocalEulerian_eulerizedArrow`,
    `two_mul_length_addedEdgeList`, `le_arcCount_of_isLocalEulerian_sum`,
    `le_sub_arcCount_of_isLocalEulerian_embedding`,
    `localEulerian_iff_isBalanced_witness`, `lemma1_optimality_witness`,
    `buggyAlgorithm2_not_balanced_on_fig1`.
  - Section 3.6: `length_addedEdgeList_le_arcCount`.

## Source notes

- Algorithm 2 (, line 12) prints
  `Add the edge (s_i^-, s_i^+) to E'`, which doubles vertex imbalances instead of cancelling
  them; Lemma 1's proof and Figure 1 both add `(s_i^+, s_i^-)`. Formalized via `addedEdgeList`
  and disproved for `(s_i^-, s_i^+)` in `buggyAlgorithm2_not_balanced_on_fig1`.
- Algorithm 2's `Require` clause writes "A de Bruijn graph $G = (V, E)$"; the construction applies
  verbatim to any finite directed multigraph `Q` (with $|E'| \le |E|$ holding for all `Q`).
-/

@[expose] public section

namespace Papers.arxiv_2510_22404

open Finset TauCeti

section DeBruijnMultigraph

variable {α : Type*} [DecidableEq α] {k : ℕ}

/-- Active `(k - 1)`-mer vertices of `dBG(M)`: all `(k - 1)`-prefixes and `(k - 1)`-suffixes of
`k`-mers in `M`. -/
def dbgVertices (M : Multiset (DeBruijnVertex α k)) : Finset (DeBruijnVertex α (k - 1)) :=
  M.toFinset.biUnion fun w ↦ {kmerPrefix w, kmerSuffix w}

lemma dbgVertices_def (M : Multiset (DeBruijnVertex α k)) :
    dbgVertices M = M.toFinset.biUnion fun w ↦ {kmerPrefix w, kmerSuffix w} := rfl

lemma mem_dbgVertices_iff {M : Multiset (DeBruijnVertex α k)}
    {u : DeBruijnVertex α (k - 1)} :
    u ∈ dbgVertices M ↔ ∃ w ∈ M, u = kmerPrefix w ∨ u = kmerSuffix w := by
  simp [dbgVertices]

/-- Vertex subtype of `dBG(M)`. -/
abbrev DBGVertex (M : Multiset (DeBruijnVertex α k)) : Type _ :=
  ↥(dbgVertices M)

/-- Canonical list enumeration of the `k`-mer multiset `M` used to index parallel arrows in
`dBG(M)`. -/
noncomputable def dbgList (M : Multiset (DeBruijnVertex α k)) : List (DeBruijnVertex α k) :=
  M.toList

omit [DecidableEq α] in
lemma dbgList_def (M : Multiset (DeBruijnVertex α k)) : dbgList M = M.toList := rfl

omit [DecidableEq α] in
@[simp] lemma coe_dbgList (M : Multiset (DeBruijnVertex α k)) :
    (dbgList M : Multiset (DeBruijnVertex α k)) = M :=
  Multiset.coe_toList M

omit [DecidableEq α] in
@[simp] lemma length_dbgList (M : Multiset (DeBruijnVertex α k)) :
    (dbgList M).length = M.card :=
  Multiset.length_toList M

/-- Directed arrows of `dBG(M)` from `u` to `v`, indexed by occurrences in `dbgList M` whose
`(k - 1)`-prefix is `u` and `(k - 1)`-suffix is `v`. -/
def DBGArrow (M : Multiset (DeBruijnVertex α k)) (u v : DBGVertex M) : Type _ :=
  { i : Fin (dbgList M).length //
    kmerPrefix (dbgList M)[i] = u.1 ∧ kmerSuffix (dbgList M)[i] = v.1 }

noncomputable instance instFintypeDBGArrow (M : Multiset (DeBruijnVertex α k))
    (u v : DBGVertex M) : Fintype (DBGArrow M u v) :=
  Subtype.fintype _

/-- The `k`-mer labeling an arrow `e : DBGArrow M u v`. -/
noncomputable def dbgArrowKmer {M : Multiset (DeBruijnVertex α k)} {u v : DBGVertex M}
    (e : DBGArrow M u v) : DeBruijnVertex α k :=
  (dbgList M)[e.1]

/-- Bijection between all directed arrows of `dBG(M)` and indices `Fin (dbgList M).length`. -/
noncomputable def dbgArrowEquivFin (M : Multiset (DeBruijnVertex α k)) :
    (Σ u v, DBGArrow M u v) ≃ Fin (dbgList M).length where
  toFun a := a.2.2.1
  invFun i :=
    have hmem : (dbgList M)[i] ∈ M :=
      Multiset.mem_toList.mp (List.getElem_mem i.2)
    let u : DBGVertex M :=
      ⟨kmerPrefix (dbgList M)[i], mem_dbgVertices_iff.mpr ⟨_, hmem, Or.inl rfl⟩⟩
    let v : DBGVertex M :=
      ⟨kmerSuffix (dbgList M)[i], mem_dbgVertices_iff.mpr ⟨_, hmem, Or.inr rfl⟩⟩
    ⟨u, v, ⟨i, rfl, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨i, hpre, hsuf⟩⟩
    dsimp only at hpre hsuf
    subst hpre; subst hsuf
    rfl
  right_inv _ := rfl

@[simp] lemma dbgArrowEquivFin_apply (M : Multiset (DeBruijnVertex α k))
    (a : Σ u v, DBGArrow M u v) :
    dbgArrowEquivFin M a = a.2.2.1 := rfl

@[simp] lemma dbgArrowKmer_symm_apply (M : Multiset (DeBruijnVertex α k))
    (i : Fin (dbgList M).length) :
    dbgArrowKmer ((dbgArrowEquivFin M).symm i).2.2 = (dbgList M)[i] := rfl

/-- The number of directed edges in `dBG(M)` equals `|M|`. -/
@[simp] theorem arcCount_dbgArrow (M : Multiset (DeBruijnVertex α k)) :
    arcCount (DBGArrow M) = M.card := by
  rw [arcCount_def, Fintype.card_congr (dbgArrowEquivFin M), Fintype.card_fin, length_dbgList]

/-- The in-degree of `v` in `dBG(M)` equals the number of `k`-mers in `M` whose `(k - 1)`-suffix
equals `v`. -/
theorem inDegree_dbgArrow_eq_card (M : Multiset (DeBruijnVertex α k)) (v : DBGVertex M) :
    inDegree (DBGArrow M) v = (M.filter fun w ↦ kmerSuffix w = v.1).card := by
  classical
  rw [inDegree_def, ← Fintype.card_sigma]
  have hbij : Fintype.card (Σ u : DBGVertex M, DBGArrow M u v) =
      #{i : Fin (dbgList M).length | kmerSuffix (dbgList M)[i] = v.1} := by
    refine Finset.card_bij (fun a _ ↦ a.2.1) ?_ ?_ ?_
    · intro a _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2.2.2⟩
    · rintro ⟨u₁, ⟨i₁, h₁, _⟩⟩ _ ⟨u₂, ⟨i₂, h₂, _⟩⟩ _ hi
      dsimp only at hi h₁ h₂
      subst hi
      rw [h₁] at h₂
      obtain rfl := Subtype.ext h₂
      rfl
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hmem : (dbgList M)[i] ∈ M := Multiset.mem_toList.mp (List.getElem_mem i.2)
      exact ⟨⟨⟨kmerPrefix (dbgList M)[i], mem_dbgVertices_iff.mpr ⟨_, hmem, Or.inl rfl⟩⟩,
        ⟨i, rfl, hi⟩⟩, Finset.mem_univ _, rfl⟩
  rw [hbij]
  have hofn : List.ofFn (fun i : Fin (dbgList M).length ↦ (dbgList M)[i]) = dbgList M :=
    List.ofFn_getElem (xs := dbgList M)
  have hcnt : #{i : Fin (dbgList M).length | kmerSuffix (dbgList M)[i] = v.1} =
      ((dbgList M).filter fun w ↦ decide (kmerSuffix w = v.1)).length := by
    conv_rhs => rw [← List.countP_eq_length_filter, ← hofn, List.countP_ofFn]
    congr 1
  rw [hcnt, ← Multiset.coe_card, ← Multiset.filter_coe, coe_dbgList]

/-- The out-degree of `v` in `dBG(M)` equals the number of `k`-mers in `M` whose `(k - 1)`-prefix
equals `v`. -/
theorem outDegree_dbgArrow_eq_card (M : Multiset (DeBruijnVertex α k)) (v : DBGVertex M) :
    outDegree (DBGArrow M) v = (M.filter fun w ↦ kmerPrefix w = v.1).card := by
  classical
  rw [outDegree_def, ← Fintype.card_sigma]
  have hbij : Fintype.card (Σ u : DBGVertex M, DBGArrow M v u) =
      #{i : Fin (dbgList M).length | kmerPrefix (dbgList M)[i] = v.1} := by
    refine Finset.card_bij (fun a _ ↦ a.2.1) ?_ ?_ ?_
    · intro a _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2.2.1⟩
    · rintro ⟨u₁, ⟨i₁, _, h₁⟩⟩ _ ⟨u₂, ⟨i₂, _, h₂⟩⟩ _ hi
      dsimp only at hi h₁ h₂
      subst hi
      rw [h₁] at h₂
      obtain rfl := Subtype.ext h₂
      rfl
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hmem : (dbgList M)[i] ∈ M := Multiset.mem_toList.mp (List.getElem_mem i.2)
      exact ⟨⟨⟨kmerSuffix (dbgList M)[i], mem_dbgVertices_iff.mpr ⟨_, hmem, Or.inr rfl⟩⟩,
        ⟨i, hi, rfl⟩⟩, Finset.mem_univ _, rfl⟩
  rw [hbij]
  have hofn : List.ofFn (fun i : Fin (dbgList M).length ↦ (dbgList M)[i]) = dbgList M :=
    List.ofFn_getElem (xs := dbgList M)
  have hcnt : #{i : Fin (dbgList M).length | kmerPrefix (dbgList M)[i] = v.1} =
      ((dbgList M).filter fun w ↦ decide (kmerPrefix w = v.1)).length := by
    conv_rhs => rw [← List.countP_eq_length_filter, ← hofn, List.countP_ofFn]
    congr 1
  rw [hcnt, ← Multiset.coe_card, ← Multiset.filter_coe, coe_dbgList]

/-- Every vertex of `dBG(M)` is incident to at least one directed arrow (no isolated vertices). -/
theorem dbgArrow_no_isolated (M : Multiset (DeBruijnVertex α k)) (u : DBGVertex M) :
    ∃ v : DBGVertex M, Nonempty (DBGArrow M u v) ∨ Nonempty (DBGArrow M v u) := by
  obtain ⟨w, hwM, hpre | hsuf⟩ := mem_dbgVertices_iff.mp u.2
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Multiset.mem_toList.mpr hwM)
    let v : DBGVertex M :=
      ⟨kmerSuffix (dbgList M)[i], mem_dbgVertices_iff.mpr ⟨_, hwM, Or.inr rfl⟩⟩
    refine ⟨v, Or.inl ⟨⟨⟨i, hi⟩, ?_, rfl⟩⟩⟩
    exact Subtype.ext (by simp [dbgList, hpre])
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Multiset.mem_toList.mpr hwM)
    let v : DBGVertex M :=
      ⟨kmerPrefix (dbgList M)[i], mem_dbgVertices_iff.mpr ⟨_, hwM, Or.inl rfl⟩⟩
    refine ⟨v, Or.inr ⟨⟨⟨i, hi⟩, rfl, ?_⟩⟩⟩
    exact Subtype.ext (by simp [dbgList, hsuf])

/-- Every weakly connected component of `dBG(M)` is active. -/
theorem isActiveComponent_dbgArrow (M : Multiset (DeBruijnVertex α k))
    (C : @Quiver.WeaklyConnectedComponent (DBGVertex M) ⟨DBGArrow M⟩) :
    IsActiveComponent (DBGArrow M) C := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep C
  obtain ⟨v, ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩⟩ := dbgArrow_no_isolated M u
  · exact ⟨⟨⟨u, rfl⟩, ⟨v, (TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom e).symm⟩, e⟩⟩
  · exact ⟨⟨⟨v, TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom e⟩, ⟨u, rfl⟩, e⟩⟩

/-- The active component count of `dBG(M)` equals the total number of weakly connected
components. -/
theorem activeComponentCount_dbgArrow (M : Multiset (DeBruijnVertex α k)) :
    activeComponentCount (DBGArrow M) =
      Nat.card (@Quiver.WeaklyConnectedComponent (DBGVertex M) ⟨DBGArrow M⟩) := by
  rw [activeComponentCount_def]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv (isActiveComponent_dbgArrow M))

/-- **Section 3.6 vertex bound**: `dBG(M)` has at most `2 * |M|` active `(k - 1)`-mer vertices. -/
theorem card_dbgVertices_le_two_mul (M : Multiset (DeBruijnVertex α k)) :
    (dbgVertices M).card ≤ 2 * M.card := by
  have h1 : (dbgVertices M).card ≤
    ∑ w ∈ M.toFinset, ({kmerPrefix w, kmerSuffix w} : Finset _).card :=
    Finset.card_biUnion_le
  have h2 : ∑ w ∈ M.toFinset, ({kmerPrefix w, kmerSuffix w} : Finset _).card ≤
      ∑ _w ∈ M.toFinset, 2 :=
    Finset.sum_le_sum fun w _ ↦ Finset.card_le_two
  have h3 := Multiset.toFinset_card_le M
  simp only [Finset.sum_const, smul_eq_mul] at h2
  omega

end DeBruijnMultigraph

section WalkSpelling

variable {α : Type*} [DecidableEq α] {k : ℕ}

/-- Readout sequence `\spell(T)` of a directed walk `p` in `dBG(M)` (`1 ≤ k`): starts with the
initial `(k - 1)`-mer and appends the final character of each traversed `k`-mer edge. -/
noncomputable def spellDBGWalk {M : Multiset (DeBruijnVertex α k)} (_hk : 1 ≤ k)
    {s t : DBGVertex M} (p : TauCeti.ArrowWalk (DBGArrow M) s t) : List α :=
  s.1.val ++ (p.arrows.map fun a ↦ (dbgArrowKmer a.2.2).val.drop (k - 1)).flatten

@[simp] lemma spellDBGWalk_nil {M : Multiset (DeBruijnVertex α k)} (hk : 1 ≤ k)
    (s : DBGVertex M) :
    spellDBGWalk hk (@Quiver.Path.nil _ ⟨DBGArrow M⟩ s) = s.1.val := by
  simp [spellDBGWalk]

lemma spellDBGWalk_cons {M : Multiset (DeBruijnVertex α k)} (hk : 1 ≤ k)
    {s u v : DBGVertex M} (q : TauCeti.ArrowWalk (DBGArrow M) s u) (e : DBGArrow M u v) :
    spellDBGWalk hk (q.cons e) =
      spellDBGWalk hk q ++ (dbgArrowKmer e).val.drop (k - 1) := by
  simp [spellDBGWalk, TauCeti.ArrowWalk.arrows_cons]

/-- Length and trailing `(k - 1)`-mer invariant along `spellDBGWalk`: `spellDBGWalk hk p` has
length `(k - 1) + p.arrows.length` and its suffix after `p.arrows.length` characters equals
`t.1.val`. -/
lemma length_and_drop_spellDBGWalk {M : Multiset (DeBruijnVertex α k)} (hk : 1 ≤ k) :
    ∀ {s t : DBGVertex M} (p : TauCeti.ArrowWalk (DBGArrow M) s t),
      (spellDBGWalk hk p).length = (k - 1) + p.arrows.length ∧
        (spellDBGWalk hk p).drop p.arrows.length = t.1.val
  | s, _, .nil _ => by
    simp [spellDBGWalk, s.1.length_val]
  | s, t, @Quiver.Path.cons _ ⟨DBGArrow M⟩ _ u _ q e => by
    obtain ⟨hlen, hdrop⟩ := length_and_drop_spellDBGWalk hk q
    let w := dbgArrowKmer e
    set qa := TauCeti.ArrowWalk.arrows q
    set qcons : TauCeti.ArrowWalk (DBGArrow M) s t := @Quiver.Path.cons _ ⟨DBGArrow M⟩ _ u _ q e
    have hw_pre : w.val.take (k - 1) = u.1.val := congrArg DeBruijnVertex.val e.2.1
    have hw_suf : w.val.drop 1 = t.1.val := congrArg DeBruijnVertex.val e.2.2
    have hsplit_q : spellDBGWalk hk q = (spellDBGWalk hk q).take qa.length ++ u.1.val := by
      rw [← hdrop, List.take_append_drop]
    have htake_len : ((spellDBGWalk hk q).take qa.length).length = qa.length :=
      List.length_take_of_le (by omega)
    have hw_eq : u.1.val ++ w.val.drop (k - 1) = w.val := by
      rw [← hw_pre]
      exact (kmer_eq_prefix_append_drop hk w).symm
    have hstep : spellDBGWalk hk qcons = (spellDBGWalk hk q).take qa.length ++ w.val := by
      conv_lhs => rw [spellDBGWalk_cons, hsplit_q]
      rw [List.append_assoc, hw_eq]
    have hlen_cons : qcons.arrows.length = qa.length + 1 := by
      dsimp only [qcons]
      rw [TauCeti.ArrowWalk.arrows_cons, List.length_append, List.length_singleton]
    refine ⟨?_, ?_⟩
    · rw [hstep, List.length_append, htake_len, w.length_val, hlen_cons]
      omega
    · rw [hstep, hlen_cons, ← List.drop_drop, List.drop_left' htake_len, List.drop_one]
      rw [List.drop_one] at hw_suf
      exact hw_suf

omit [DecidableEq α] in
private lemma puffWord_append_kmer_of_suffix {w_prev : List α} {w : DeBruijnVertex α k}
    (hk : 1 ≤ k) (hlen_prev : k - 1 ≤ w_prev.length)
    (hpre : kmerPrefix w = DeBruijnVertex.mk (w_prev.drop (w_prev.length - (k - 1)))
      (by simp only [List.length_drop]; omega)) :
    puffWord k (w_prev ++ w.val.drop (k - 1)) = puffWord k w_prev + {w} := by
  have hw_eq : w_prev.drop (w_prev.length - (k - 1)) ++ w.val.drop (k - 1) = w.val := by
    have h1 : w_prev.drop (w_prev.length - (k - 1)) = (kmerPrefix w).val :=
      (congrArg DeBruijnVertex.val hpre).symm
    rw [h1]
    exact (kmer_eq_prefix_append_drop hk w).symm
  have hcat_eq : w_prev ++ w.val.drop (k - 1) =
      w_prev.take (w_prev.length - (k - 1)) ++ w.val := by
    conv_lhs => rw [← List.take_append_drop (w_prev.length - (k - 1)) w_prev, List.append_assoc,
      hw_eq]
  have htake_len : (w_prev.take (w_prev.length - (k - 1))).length = w_prev.length - (k - 1) :=
    List.length_take_of_le (Nat.sub_le _ _)
  have htot_len : (w_prev ++ w.val.drop (k - 1)).length = w_prev.length + 1 := by
    rw [hcat_eq, List.length_append, htake_len, w.length_val]; omega
  by_cases hlt : w_prev.length < k
  · have hlen_eq : w_prev.length = k - 1 := by omega
    have hwhole : w_prev ++ w.val.drop (k - 1) = w.val := by
      have h0 : w_prev.length - (k - 1) = 0 := by omega
      rw [hcat_eq, h0, List.take_zero, List.nil_append]
    rw [puffWord_of_lt hlt, zero_add, hwhole, puffWord_def, dite_eq_left (by rw [w.length_val])]
    have hr : w.val.length - k + 1 = 1 := by rw [w.length_val]; omega
    have hlen1 : (List.range (w.val.length - k + 1)).attach.length = 1 := by simp
    obtain ⟨⟨i, hi⟩, hatt⟩ := List.length_eq_one_iff.mp hlen1
    have hi0 : i = 0 := by have := List.mem_range.mp hi; omega
    subst hi0
    rw [hatt]
    simp [List.take_of_length_le (by rw [w.length_val])]
  · push Not at hlt
    have hk_tot : k ≤ (w_prev ++ w.val.drop (k - 1)).length := by omega
    have hr_tot : (w_prev ++ w.val.drop (k - 1)).length - k + 1 =
        (w_prev.length - k + 1) + 1 := by omega
    rw [puffWord_def, dite_eq_left hk_tot, puffWord_def, dite_eq_left hlt]
    conv_rhs => rw [← Multiset.coe_singleton, Multiset.coe_add]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_map, List.length_attach, List.length_range, List.length_append,
        List.length_singleton]
      rw [← List.length_append]
      exact hr_tot
    · intro j hj1 hj2
      ext1
      simp only [List.getElem_map, List.getElem_attach, List.getElem_range, DeBruijnVertex.val_mk]
      rw [List.length_map, List.length_attach, List.length_range, hr_tot] at hj1
      by_cases hj_last : j = w_prev.length - k + 1
      · subst hj_last
        rw [List.getElem_append_right (by simp)]
        simp only [List.getElem_singleton]
        have hdrop_idx : w_prev.length - k + 1 = w_prev.length - (k - 1) := by omega
        rw [hcat_eq, hdrop_idx, List.drop_left' htake_len,
          List.take_of_length_le (by rw [w.length_val])]
      · have hj_lt : j < w_prev.length - k + 1 := by omega
        rw [List.getElem_append_left (by simp [hj_lt])]
        simp only [List.getElem_map, List.getElem_attach, List.getElem_range, DeBruijnVertex.val_mk]
        have hpref_take : ((w_prev ++ w.val.drop (k - 1)).drop j).take k =
            (w_prev.drop j).take k := by
          rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by
            rw [List.length_drop]; omega)]
        exact hpref_take

/-- **Fundamental `puff`–`spell` identity**: for `1 ≤ k`, the multiset of contiguous `k`-mers of
`spellDBGWalk hk p` equals the multiset of `k`-mers labeling the arrows of `p`. -/
theorem puffWord_spellDBGWalk {M : Multiset (DeBruijnVertex α k)} (hk : 1 ≤ k) :
    ∀ {s t : DBGVertex M} (p : TauCeti.ArrowWalk (DBGArrow M) s t),
      puffWord k (spellDBGWalk hk p) =
        Multiset.ofList (p.arrows.map fun a ↦ dbgArrowKmer a.2.2)
  | s, _, .nil _ => by
    have hlt : (spellDBGWalk hk (@Quiver.Path.nil _ ⟨DBGArrow M⟩ s)).length < k := by
      simp [spellDBGWalk, s.1.length_val]; omega
    rw [spellDBGWalk_nil, puffWord_of_lt (by simpa [spellDBGWalk] using hlt)]
    simp
  | s, _, @Quiver.Path.cons _ ⟨DBGArrow M⟩ _ u _ q e => by
    have ih := puffWord_spellDBGWalk hk q
    obtain ⟨hlen, hdrop⟩ := length_and_drop_spellDBGWalk hk q
    have hsub : (spellDBGWalk hk q).length - (k - 1) = (TauCeti.ArrowWalk.arrows q).length := by
      omega
    have hpre : kmerPrefix (dbgArrowKmer e) =
        DeBruijnVertex.mk ((spellDBGWalk hk q).drop ((spellDBGWalk hk q).length - (k - 1)))
          (by simp only [List.length_drop]; omega) := by
      ext1
      simp only [hsub, hdrop, DeBruijnVertex.val_mk]
      exact congrArg DeBruijnVertex.val e.2.1
    rw [spellDBGWalk_cons, puffWord_append_kmer_of_suffix hk (by omega) hpre, ih,
      TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton,
      ← Multiset.coe_singleton, Multiset.coe_add]

/-- Spelling out every trail in an Eulerian cover `T` of `dBG(M)` produces a multiset `W` of
`|T|` words of length `≥ k` satisfying `puff(W) = M`. -/
theorem puffMultiset_spellEulerianCover {M : Multiset (DeBruijnVertex α k)} (hk : 1 ≤ k)
    {T : List (DirectedTrail (DBGArrow M))} (hT : IsEulerianCover (DBGArrow M) T) :
    let W : Multiset (List α) := Multiset.ofList (T.map fun t ↦ spellDBGWalk hk t.walk)
    puffMultiset k W = M ∧ W.card = T.length ∧ ∀ w ∈ W, k ≤ w.length := by
  intro W
  refine ⟨?_, by simp [W], ?_⟩
  · have hsum : puffMultiset k W =
        Multiset.ofList ((T.flatMap fun t ↦ t.walk.arrows).map fun a ↦ dbgArrowKmer a.2.2) := by
      simp only [W, puffMultiset_def, Multiset.map_coe, List.map_map, Function.comp_def,
        puffWord_spellDBGWalk hk]
      clear hT
      induction T with
      | nil => simp
      | cons t T ih =>
        rw [List.map_cons]
        change (Multiset.ofList (t.walk.arrows.map fun a ↦ dbgArrowKmer a.2.2) ::ₘ
          Multiset.ofList (T.map fun x ↦
            Multiset.ofList (x.walk.arrows.map fun a ↦ dbgArrowKmer a.2.2))).sum = _
        rw [Multiset.sum_cons, ih, List.flatMap_cons, List.map_append, ← Multiset.coe_add]
    have harrows : (T.flatMap fun t ↦ t.walk.arrows : Multiset (Σ u v, DBGArrow M u v)) =
        (Finset.univ : Finset (Σ u v, DBGArrow M u v)).val := by
      refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr hT.2.1) (Finset.nodup _)).mpr fun a ↦ ?_
      simp [hT.2.2 a]
    have huniv_fin :
        ((Finset.univ : Finset (Σ u v, DBGArrow M u v)).val.map (dbgArrowEquivFin M)) =
          (Finset.univ : Finset (Fin (dbgList M).length)).val := by
      refine (Multiset.Nodup.ext ((Finset.nodup _).map (dbgArrowEquivFin M).injective)
        (Finset.nodup _)).mpr fun i ↦ ?_
      simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, iff_true]
      exact ⟨(dbgArrowEquivFin M).symm i, (dbgArrowEquivFin M).apply_symm_apply i⟩
    have hfin_list :
        ((Finset.univ : Finset (Fin (dbgList M).length)).val.map fun i ↦ (dbgList M)[i]) = M := by
      have hfinRange : (Finset.univ : Finset (Fin (dbgList M).length)).val =
          Multiset.ofList (List.finRange (dbgList M).length) := by
        refine (Multiset.Nodup.ext (Finset.nodup _)
          (Multiset.coe_nodup.mpr (List.nodup_finRange _))).mpr fun i ↦ ?_
        simp
      have hofn : List.ofFn (fun i : Fin (dbgList M).length ↦ (dbgList M)[i]) = dbgList M :=
        List.ofFn_getElem (xs := dbgList M)
      rw [hfinRange, Multiset.map_coe, ← List.ofFn_eq_map, hofn, coe_dbgList]
    have hfn : (fun a : Σ u v, DBGArrow M u v ↦ dbgArrowKmer a.2.2) =
        (fun i : Fin (dbgList M).length ↦ (dbgList M)[i]) ∘ (dbgArrowEquivFin M) := rfl
    rw [hsum, ← Multiset.map_coe, harrows, hfn, ← Multiset.map_map, huniv_fin, hfin_list]
  · intro w hw
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hw)
    have hpos : 0 < t.walk.arrows.length := by
      rw [TauCeti.ArrowWalk.length_arrows]
      exact hT.1 t ht
    have hlen := (length_and_drop_spellDBGWalk hk t.walk).1
    omega

end WalkSpelling

section LocalEulerization

variable {V : Type*} [Fintype V] (Q : V → V → Type*) [∀ x y, Fintype (Q x y)]

/-- Sequence `S⁺` of Algorithm 2: each vertex `v` repeated `max(δ(v), 0)` times where
`δ(v) = d⁻(v) - d⁺(v)`. -/
noncomputable def excessInList : List V :=
  (Finset.univ : Finset V).toList.flatMap fun v ↦
    List.replicate (imbalance Q v).toNat v

lemma excessInList_def :
    excessInList Q =
      (Finset.univ : Finset V).toList.flatMap fun v ↦ List.replicate (imbalance Q v).toNat v :=
  rfl

/-- Sequence `S⁻` of Algorithm 2: each vertex `v` repeated `max(-δ(v), 0)` times. -/
noncomputable def excessOutList : List V :=
  (Finset.univ : Finset V).toList.flatMap fun v ↦
    List.replicate (-imbalance Q v).toNat v

lemma excessOutList_def :
    excessOutList Q =
      (Finset.univ : Finset V).toList.flatMap fun v ↦ List.replicate (-imbalance Q v).toNat v :=
  rfl

/-- Multiplicity of `v` in `excessInList Q` (`S⁺`) equals `(imbalance Q v).toNat`. -/
@[simp] theorem count_excessInList [DecidableEq V] (v : V) :
    (excessInList Q).count v = (imbalance Q v).toNat := by
  rw [excessInList, List.count_flatMap]
  simp only [Function.comp_def]
  have hfn : (fun x : V ↦ (List.replicate (imbalance Q x).toNat x).count v) =
      fun x : V ↦ if x = v then (imbalance Q v).toNat else 0 := by
    funext x
    by_cases hxv : x = v
    · subst hxv; simp
    · simp [List.count_replicate, hxv]
  rw [hfn, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  simp [Finset.sum_ite_eq']

/-- Multiplicity of `v` in `excessOutList Q` (`S⁻`) equals `(-imbalance Q v).toNat`. -/
@[simp] theorem count_excessOutList [DecidableEq V] (v : V) :
    (excessOutList Q).count v = (-imbalance Q v).toNat := by
  rw [excessOutList, List.count_flatMap]
  simp only [Function.comp_def]
  have hfn : (fun x : V ↦ (List.replicate (-imbalance Q x).toNat x).count v) =
      fun x : V ↦ if x = v then (-imbalance Q v).toNat else 0 := by
    funext x
    by_cases hxv : x = v
    · subst hxv; simp
    · simp [List.count_replicate, hxv]
  rw [hfn, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  simp [Finset.sum_ite_eq']

/-- `S⁺` and `S⁻` are vertex-disjoint (`S⁺ ∩ S⁻ = ∅`): no vertex has both positive and negative
imbalance. -/
theorem disjoint_excessIn_excessOut (v : V) :
    ¬ (v ∈ excessInList Q ∧ v ∈ excessOutList Q) := by
  classical
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_excessInList, count_excessOutList]
  omega

/-- Total positive imbalance equals total negative imbalance, so `|S⁺| = |S⁻|`. -/
theorem length_excessInList_eq_length_excessOutList :
    (excessInList Q).length = (excessOutList Q).length := by
  have hlen_in : (excessInList Q).length = ∑ v : V, (imbalance Q v).toNat := by
    rw [excessInList, List.length_flatMap]
    simp only [List.length_replicate]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  have hlen_out : (excessOutList Q).length = ∑ v : V, (-imbalance Q v).toNat := by
    rw [excessOutList, List.length_flatMap]
    simp only [List.length_replicate]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  have hdiff : ((∑ v : V, (imbalance Q v).toNat : ℕ) : ℤ) -
      ((∑ v : V, (-imbalance Q v).toNat : ℕ) : ℤ) = ∑ v : V, imbalance Q v := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    omega
  rw [sum_imbalance_eq_zero] at hdiff
  rw [hlen_in, hlen_out]
  omega

/-- Added edge pairs `E'` produced by Algorithm 2: pairing `(s_i^+, s_i^-)` from `S⁺` and `S⁻` to
form directed edges `s_i^+ → s_i^-`. -/
noncomputable def addedEdgeList : List (V × V) :=
  (excessInList Q).zip (excessOutList Q)

lemma addedEdgeList_def : addedEdgeList Q = (excessInList Q).zip (excessOutList Q) := rfl

@[simp] theorem length_addedEdgeList :
    (addedEdgeList Q).length = (excessInList Q).length := by
  rw [addedEdgeList, List.length_zip, length_excessInList_eq_length_excessOutList, Nat.min_self]

@[simp] theorem map_fst_addedEdgeList :
    (addedEdgeList Q).map Prod.fst = excessInList Q :=
  List.map_fst_zip (Nat.le_of_eq (length_excessInList_eq_length_excessOutList Q))

@[simp] theorem map_snd_addedEdgeList :
    (addedEdgeList Q).map Prod.snd = excessOutList Q :=
  List.map_snd_zip (Nat.le_of_eq (length_excessInList_eq_length_excessOutList Q).symm)

/-- Artificial arrows `E'` from `u` to `v` produced by local Eulerization. -/
def AddedArrow (u v : V) : Type _ :=
  { i : Fin (addedEdgeList Q).length // (addedEdgeList Q)[i] = (u, v) }

noncomputable instance instFintypeAddedArrow (u v : V) : Fintype (AddedArrow Q u v) := by
  classical
  exact Subtype.fintype _

/-- Eulerized directed multigraph `G' = (V, E ∪ E')` obtained by adjoining `AddedArrow Q` to `Q`. -/
abbrev EulerizedArrow (u v : V) : Type _ :=
  Q u v ⊕ AddedArrow Q u v

private noncomputable def addedArrowEquivFin :
    (Σ u v, AddedArrow Q u v) ≃ Fin (addedEdgeList Q).length where
  toFun a := a.2.2.1
  invFun i := ⟨(addedEdgeList Q)[i].1, (addedEdgeList Q)[i].2, ⟨i, rfl⟩⟩
  left_inv := by
    rintro ⟨u, v, ⟨i, hi⟩⟩
    have hu : (addedEdgeList Q)[i].1 = u := (Prod.mk.inj hi).1
    have hv : (addedEdgeList Q)[i].2 = v := (Prod.mk.inj hi).2
    subst hu; subst hv
    rfl
  right_inv _ := rfl

@[simp] theorem arcCount_addedArrow :
    arcCount (AddedArrow Q) = (addedEdgeList Q).length := by
  rw [arcCount_def, Fintype.card_congr (addedArrowEquivFin Q), Fintype.card_fin]

omit [Fintype V] in
private lemma card_fin_fst_eq_count [DecidableEq V] (l : List (V × V)) (v : V) :
    #{i : Fin l.length | l[i].1 = v} = (l.map Prod.fst).count v := by
  have hofn : List.ofFn (fun i : Fin l.length ↦ l[i]) = l := List.ofFn_getElem (xs := l)
  conv_rhs => rw [← hofn, List.map_ofFn, List.count_ofFn]
  rfl

omit [Fintype V] in
private lemma card_fin_snd_eq_count [DecidableEq V] (l : List (V × V)) (v : V) :
    #{i : Fin l.length | l[i].2 = v} = (l.map Prod.snd).count v := by
  have hofn : List.ofFn (fun i : Fin l.length ↦ l[i]) = l := List.ofFn_getElem (xs := l)
  conv_rhs => rw [← hofn, List.map_ofFn, List.count_ofFn]
  rfl

@[simp] theorem outDegree_addedArrow (v : V) :
    outDegree (AddedArrow Q) v = (imbalance Q v).toNat := by
  classical
  have hbij : Fintype.card (Σ w : V, AddedArrow Q v w) =
      #{i : Fin (addedEdgeList Q).length | (addedEdgeList Q)[i].1 = v} := by
    refine Finset.card_bij (fun a _ ↦ a.2.1) ?_ ?_ ?_
    · intro a _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj a.2.2).1⟩
    · rintro ⟨w₁, ⟨i₁, h₁⟩⟩ _ ⟨w₂, ⟨i₂, h₂⟩⟩ _ hi
      dsimp only at hi h₁ h₂
      subst hi
      rw [h₁] at h₂
      obtain rfl := (Prod.mk.inj h₂).2
      rfl
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨(addedEdgeList Q)[i].2, ⟨i, Prod.ext hi rfl⟩⟩, Finset.mem_univ _, rfl⟩
  rw [outDegree_def, ← Fintype.card_sigma, hbij, card_fin_fst_eq_count (addedEdgeList Q) v,
    map_fst_addedEdgeList, count_excessInList]

@[simp] theorem inDegree_addedArrow (v : V) :
    inDegree (AddedArrow Q) v = (-imbalance Q v).toNat := by
  classical
  have hbij : Fintype.card (Σ w : V, AddedArrow Q w v) =
      #{i : Fin (addedEdgeList Q).length | (addedEdgeList Q)[i].2 = v} := by
    refine Finset.card_bij (fun a _ ↦ a.2.1) ?_ ?_ ?_
    · intro a _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj a.2.2).2⟩
    · rintro ⟨w₁, ⟨i₁, h₁⟩⟩ _ ⟨w₂, ⟨i₂, h₂⟩⟩ _ hi
      dsimp only at hi h₁ h₂
      subst hi
      rw [h₁] at h₂
      obtain rfl := (Prod.mk.inj h₂).1
      rfl
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨(addedEdgeList Q)[i].1, ⟨i, Prod.ext rfl hi⟩⟩, Finset.mem_univ _, rfl⟩
  rw [inDegree_def, ← Fintype.card_sigma, hbij, card_fin_snd_eq_count (addedEdgeList Q) v,
    map_snd_addedEdgeList, count_excessOutList]

@[simp] theorem outDegree_eulerizedArrow (v : V) :
    outDegree (EulerizedArrow Q) v = outDegree Q v + (imbalance Q v).toNat := by
  classical
  rw [outDegree_def]
  simp_rw [Fintype.card_sum]
  rw [Finset.sum_add_distrib, ← outDegree_def, ← outDegree_def, outDegree_addedArrow]

@[simp] theorem inDegree_eulerizedArrow (v : V) :
    inDegree (EulerizedArrow Q) v = inDegree Q v + (-imbalance Q v).toNat := by
  classical
  rw [inDegree_def]
  simp_rw [Fintype.card_sum]
  rw [Finset.sum_add_distrib, ← inDegree_def, ← inDegree_def, inDegree_addedArrow]

/-- **Lemma 1 (`thm:local_Euler`), Part 1**: the Eulerized multigraph `G' = (V, E ∪ E')` produced by
Algorithm 2 is balanced (`d⁻(v) = d⁺(v)` for every vertex `v`). -/
theorem isBalanced_eulerizedArrow : IsBalanced (EulerizedArrow Q) := by
  rw [isBalanced_iff]
  intro v
  rw [inDegree_eulerizedArrow, outDegree_eulerizedArrow]
  have h := imbalance_def Q v
  omega

/-- **Lemma 1 (`thm:local_Euler`), Part 2**: `G' = (V, E ∪ E')` is local Eulerian. -/
theorem isLocalEulerian_eulerizedArrow : IsLocalEulerian (EulerizedArrow Q) :=
  (isLocalEulerian_iff_isBalanced (EulerizedArrow Q)).mpr (isBalanced_eulerizedArrow Q)

/-- Exact added-edge formula `2 * |E'| = ∑ v ∈ V, |δ(v)|`. -/
theorem two_mul_length_addedEdgeList :
    2 * (addedEdgeList Q).length = ∑ v : V, (imbalance Q v).natAbs := by
  classical
  have h1 : (addedEdgeList Q).length = ∑ v : V, (imbalance Q v).toNat := by
    rw [← arcCount_addedArrow, ← sum_outDegree_eq_arcCount]
    simp
  have h2 : (addedEdgeList Q).length = ∑ v : V, (-imbalance Q v).toNat := by
    rw [← arcCount_addedArrow, ← sum_inDegree_eq_arcCount]
    simp
  have hsum : (∑ v : V, (imbalance Q v).toNat) + ∑ v : V, (-imbalance Q v).toNat =
      ∑ v : V, (imbalance Q v).natAbs := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    omega
  omega

/-- **Lemma 1 (`thm:local_Euler`), Part 3 (Optimality)**: any extension `E'` making `(V, E ∪ E')`
local Eulerian requires at least `(addedEdgeList Q).length` added edges. -/
theorem le_arcCount_of_isLocalEulerian_sum (E' : V → V → Type*) [∀ x y, Fintype (E' x y)]
    (hloc : IsLocalEulerian (fun x y ↦ Q x y ⊕ E' x y)) :
    (addedEdgeList Q).length ≤ arcCount E' := by
  have hbal : IsBalanced (fun x y ↦ Q x y ⊕ E' x y) :=
    (isLocalEulerian_iff_isBalanced _).mp hloc
  have hpoint : ∀ v : V, (imbalance Q v).natAbs ≤ outDegree E' v + inDegree E' v := by
    intro v
    have hv := hbal v
    rw [inDegree_def, outDegree_def] at hv
    simp_rw [Fintype.card_sum] at hv
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← inDegree_def, ← inDegree_def, ← outDegree_def, ← outDegree_def] at hv
    have hdef := imbalance_def Q v
    omega
  have hsum : ∑ v : V, (imbalance Q v).natAbs ≤ ∑ v : V, (outDegree E' v + inDegree E' v) :=
    Finset.sum_le_sum fun v _ ↦ hpoint v
  rw [← two_mul_length_addedEdgeList Q, Finset.sum_add_distrib,
    sum_outDegree_eq_arcCount, sum_inDegree_eq_arcCount] at hsum
  omega

/-- **Lemma 1 (`thm:local_Euler`), Part 3 (Supergraph Optimality)**: any local-Eulerian directed
multigraph `Q'` on `V` containing `Q` as a submultigraph (via an endpoint-preserving arrow
embedding `f`) has at least `arcCount Q + (addedEdgeList Q).length` arcs. -/
theorem le_sub_arcCount_of_isLocalEulerian_embedding (Q' : V → V → Type*)
    [∀ x y, Fintype (Q' x y)]
    (f : (Σ x y, Q x y) ↪ (Σ x y, Q' x y))
    (hf : ∀ a, (f a).1 = a.1 ∧ (f a).2.1 = a.2.1)
    (hloc : IsLocalEulerian Q') :
    arcCount Q + (addedEdgeList Q).length ≤ arcCount Q' := by
  classical
  have hbal : IsBalanced Q' := (isLocalEulerian_iff_isBalanced Q').mp hloc
  have hin_le : ∀ v : V, inDegree Q v ≤ inDegree Q' v := by
    intro v
    have hinj : Function.Injective
        (fun a : { a : Σ x y, Q x y // a.2.1 = v } ↦
          (⟨f a.1, (hf a.1).2.trans a.2⟩ : { a : Σ x y, Q' x y // a.2.1 = v })) := by
      rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ h
      exact Subtype.ext (f.injective (congrArg Subtype.val h))
    have hcard := Fintype.card_le_of_injective _ hinj
    have hq : Fintype.card { a : Σ x y, Q x y // a.2.1 = v } = inDegree Q v := by
      rw [inDegree_def, ← Fintype.card_sigma]
      exact Fintype.card_congr
        { toFun := fun ⟨⟨x, y, e⟩, hy⟩ ↦ ⟨x, hy ▸ e⟩
          invFun := fun ⟨x, e⟩ ↦ ⟨⟨x, v, e⟩, rfl⟩
          left_inv := by rintro ⟨⟨x, y, e⟩, rfl⟩; rfl
          right_inv := by rintro ⟨x, e⟩; rfl }
    have hq' : Fintype.card { a : Σ x y, Q' x y // a.2.1 = v } = inDegree Q' v := by
      rw [inDegree_def, ← Fintype.card_sigma]
      exact Fintype.card_congr
        { toFun := fun ⟨⟨x, y, e⟩, hy⟩ ↦ ⟨x, hy ▸ e⟩
          invFun := fun ⟨x, e⟩ ↦ ⟨⟨x, v, e⟩, rfl⟩
          left_inv := by rintro ⟨⟨x, y, e⟩, rfl⟩; rfl
          right_inv := by rintro ⟨x, e⟩; rfl }
    omega
  have hout_le : ∀ v : V, outDegree Q v ≤ outDegree Q' v := by
    intro v
    have hinj : Function.Injective
        (fun a : { a : Σ x y, Q x y // a.1 = v } ↦
          (⟨f a.1, (hf a.1).1.trans a.2⟩ : { a : Σ x y, Q' x y // a.1 = v })) := by
      rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ h
      exact Subtype.ext (f.injective (congrArg Subtype.val h))
    have hcard := Fintype.card_le_of_injective _ hinj
    have hq : Fintype.card { a : Σ x y, Q x y // a.1 = v } = outDegree Q v := by
      rw [outDegree_def, ← Fintype.card_sigma]
      exact Fintype.card_congr
        { toFun := fun ⟨⟨x, y, e⟩, hx⟩ ↦ ⟨y, hx ▸ e⟩
          invFun := fun ⟨y, e⟩ ↦ ⟨⟨v, y, e⟩, rfl⟩
          left_inv := by rintro ⟨⟨x, y, e⟩, rfl⟩; rfl
          right_inv := by rintro ⟨y, e⟩; rfl }
    have hq' : Fintype.card { a : Σ x y, Q' x y // a.1 = v } = outDegree Q' v := by
      rw [outDegree_def, ← Fintype.card_sigma]
      exact Fintype.card_congr
        { toFun := fun ⟨⟨x, y, e⟩, hx⟩ ↦ ⟨y, hx ▸ e⟩
          invFun := fun ⟨y, e⟩ ↦ ⟨⟨v, y, e⟩, rfl⟩
          left_inv := by rintro ⟨⟨x, y, e⟩, rfl⟩; rfl
          right_inv := by rintro ⟨y, e⟩; rfl }
    omega
  have hpoint : ∀ v : V,
      inDegree Q v + outDegree Q v + (imbalance Q v).natAbs ≤
        inDegree Q' v + outDegree Q' v := by
    intro v
    have hin := hin_le v
    have hout := hout_le v
    have hbv := hbal v
    have hdef := imbalance_def Q v
    omega
  have hsum :
      ∑ v : V, (inDegree Q v + outDegree Q v + (imbalance Q v).natAbs) ≤
        ∑ v : V, (inDegree Q' v + outDegree Q' v) :=
    Finset.sum_le_sum fun v _ ↦ hpoint v
  simp_rw [Finset.sum_add_distrib] at hsum
  rw [sum_inDegree_eq_arcCount Q, sum_outDegree_eq_arcCount Q,
    ← two_mul_length_addedEdgeList Q, sum_inDegree_eq_arcCount Q',
    sum_outDegree_eq_arcCount Q'] at hsum
  omega

/-- **Section 3.6 complexity bound**: the number of added edges satisfies `|E'| ≤ |E|`. -/
theorem length_addedEdgeList_le_arcCount :
    (addedEdgeList Q).length ≤ arcCount Q := by
  have hpoint : ∀ v : V, (imbalance Q v).natAbs ≤ inDegree Q v + outDegree Q v := by
    intro v
    have hdef := imbalance_def Q v
    omega
  have hsum : ∑ v : V, (imbalance Q v).natAbs ≤ ∑ v : V, (inDegree Q v + outDegree Q v) :=
    Finset.sum_le_sum fun v _ ↦ hpoint v
  rw [← two_mul_length_addedEdgeList Q, Finset.sum_add_distrib,
    sum_inDegree_eq_arcCount, sum_outDegree_eq_arcCount] at hsum
  omega

/-- **Section 3.6 complexity bound**: the Eulerized multigraph `G' = (V, E ∪ E')` has at most
`2 * |E|` directed edges (`|E ∪ E'| ≤ 2|E|`). -/
theorem arcCount_eulerizedArrow_le_two_mul :
    arcCount (EulerizedArrow Q) ≤ 2 * arcCount Q := by
  have harc : arcCount (EulerizedArrow Q) = arcCount Q + (addedEdgeList Q).length := by
    rw [← sum_outDegree_eq_arcCount]
    simp_rw [outDegree_eulerizedArrow, ← outDegree_addedArrow]
    rw [Finset.sum_add_distrib, sum_outDegree_eq_arcCount, sum_outDegree_eq_arcCount,
      arcCount_addedArrow]
  have hle := length_addedEdgeList_le_arcCount Q
  omega

end LocalEulerization

section RunningExampleAndAlgorithm2Discrepancy

/-- Helper constructor for `4`-mers over `Char`. -/
def mk4mer (a b c d : Char) : DeBruijnVertex Char 4 :=
  DeBruijnVertex.mk [a, b, c, d] rfl

/-- The 7 `4`-mers from Equation (1) / Figure 1:
`ATAC, ATCA, ATGA, ATGC, CATC, TCAT, TGCT`. -/
def fig1Kmers : List (DeBruijnVertex Char 4) :=
  [mk4mer 'A' 'T' 'A' 'C', mk4mer 'A' 'T' 'C' 'A', mk4mer 'A' 'T' 'G' 'A',
   mk4mer 'A' 'T' 'G' 'C', mk4mer 'C' 'A' 'T' 'C', mk4mer 'T' 'C' 'A' 'T',
   mk4mer 'T' 'G' 'C' 'T']

/-- The `4`-mer multiset `M` of Equation (1) / Figure 1. -/
def fig1Multiset : Multiset (DeBruijnVertex Char 4) :=
  Multiset.ofList fig1Kmers

lemma fig1Multiset_def : fig1Multiset = Multiset.ofList fig1Kmers := rfl

/-- Edge orientation in Algorithm 2 line 12: `(s_i^-, s_i^+)` instead of `(s_i^+, s_i^-)`. -/
noncomputable def buggyAddedEdgeList {V : Type*} [Fintype V]
    (Q : V → V → Type*) [∀ x y, Fintype (Q x y)] : List (V × V) :=
  (excessOutList Q).zip (excessInList Q)

/-- Multigraph obtained by adding the reversed edges `(s_i^-, s_i^+)` of Algorithm 2 line 12. -/
abbrev BuggyEulerizedArrow {V : Type*} [Fintype V]
    (Q : V → V → Type*) [∀ x y, Fintype (Q x y)] (u v : V) : Type _ :=
  Q u v ⊕ { i : Fin (buggyAddedEdgeList Q).length // (buggyAddedEdgeList Q)[i] = (u, v) }

/-- Basic counts on the running example of Equation (1) / Figure 1:
`kmerMultisetWeight M = 34`, `|V| = 9`, `|E| = 7`, and `|E'| = 3`. -/
theorem fig1_dbg_counts :
    kmerMultisetWeight fig1Multiset = 34 ∧
      Fintype.card (DBGVertex fig1Multiset) = 9 ∧
      arcCount (DBGArrow fig1Multiset) = 7 ∧
      (addedEdgeList (DBGArrow fig1Multiset)).length = 3 := by
  have hcard : fig1Multiset.card = 7 := rfl
  have hwt : kmerMultisetWeight fig1Multiset = 34 := by
    rw [kmerMultisetWeight_eq (by decide), hcard]
  have hfinset_eq : fig1Multiset.toFinset = fig1Kmers.toFinset := by
    ext x; simp [fig1Multiset]
  have hv : Fintype.card (DBGVertex fig1Multiset) = 9 := by
    rw [Fintype.card_coe]
    simp only [dbgVertices, hfinset_eq]
    decide
  have he : arcCount (DBGArrow fig1Multiset) = 7 := by
    rw [arcCount_dbgArrow, hcard]
  have he' : (addedEdgeList (DBGArrow fig1Multiset)).length = 3 := by
    have h2 := two_mul_length_addedEdgeList (DBGArrow fig1Multiset)
    have hsum : ∑ v : DBGVertex fig1Multiset, (imbalance (DBGArrow fig1Multiset) v).natAbs = 6 := by
      have hsub_in : ∀ v : DBGVertex fig1Multiset,
          inDegree (DBGArrow fig1Multiset) v =
            (fig1Kmers.filter fun w ↦ decide (kmerSuffix w = v.1)).length := by
        intro v
        rw [inDegree_dbgArrow_eq_card]
        dsimp only [fig1Multiset]
        rw [Multiset.filter_coe, Multiset.coe_card]
      have hsub_out : ∀ v : DBGVertex fig1Multiset,
          outDegree (DBGArrow fig1Multiset) v =
            (fig1Kmers.filter fun w ↦ decide (kmerPrefix w = v.1)).length := by
        intro v
        rw [outDegree_dbgArrow_eq_card]
        dsimp only [fig1Multiset]
        rw [Multiset.filter_coe, Multiset.coe_card]
      simp_rw [imbalance_def, hsub_in, hsub_out]
      rw [Finset.sum_coe_sort (dbgVertices fig1Multiset)
        (fun u ↦ (((fig1Kmers.filter fun w ↦ decide (kmerSuffix w = u)).length : ℤ) -
          ((fig1Kmers.filter fun w ↦ decide (kmerPrefix w = u)).length : ℤ)).natAbs)]
      simp only [dbgVertices, hfinset_eq]
      decide
    omega
  exact ⟨hwt, hv, he, he'⟩

/-- Stage 4 verification on the Figure 1 example (`compression-final.tex:428`):
`W = ["ATAC", "CATCAT", "ATGA", "ATGCT"]` has `puff(W) = fig1Multiset`, cardinality `4`,
`weight(W) = 22 < 34 = weight(M)`, `IsCompressedTextRep fig1Multiset W`, and compression ratio
`17 / 11`. -/
theorem fig1_stage4_witness :
    let W : Multiset (List Char) :=
      Multiset.ofList ["ATAC".toList, "CATCAT".toList, "ATGA".toList, "ATGCT".toList]
    puffMultiset 4 W = fig1Multiset ∧
      W.card = 4 ∧
      wordSetWeight W = 22 ∧
      IsCompressedTextRep fig1Multiset W ∧
      compressionRatio fig1Multiset W = 17 / 11 := by
  intro W
  have hpuff : puffMultiset 4 W = fig1Multiset := by decide
  have hcard : W.card = 4 := rfl
  have hwt : wordSetWeight W = 22 := rfl
  refine ⟨hpuff, hcard, hwt, ⟨hpuff, ?_⟩, ?_⟩
  · rw [hwt, fig1_dbg_counts.1]
    decide
  · rw [compressionRatio_def, hwt, fig1_dbg_counts.1]
    norm_num

/-- Concrete non-vacuity witness for Theorem 1 (`isLocalEulerian_iff_isBalanced`):
`EulerizedArrow (DBGArrow fig1Multiset)` is a non-trivial `9`-vertex, `10`-edge balanced
local-Eulerian multigraph, and the pure `3`-cycle `dBG(⟦ATCA, TCAT, CATC⟧)` is already balanced
and local Eulerian with `0` added edges. -/
theorem localEulerian_iff_isBalanced_witness :
    (IsBalanced (EulerizedArrow (DBGArrow fig1Multiset)) ∧
      IsLocalEulerian (EulerizedArrow (DBGArrow fig1Multiset)) ∧
      arcCount (EulerizedArrow (DBGArrow fig1Multiset)) = 10) ∧
    (let M_cycle : Multiset (DeBruijnVertex Char 4) :=
      Multiset.ofList [mk4mer 'A' 'T' 'C' 'A', mk4mer 'T' 'C' 'A' 'T', mk4mer 'C' 'A' 'T' 'C']
    IsBalanced (DBGArrow M_cycle) ∧
      IsLocalEulerian (DBGArrow M_cycle) ∧
      (addedEdgeList (DBGArrow M_cycle)).length = 0) := by
  refine ⟨⟨isBalanced_eulerizedArrow _,
    (isLocalEulerian_iff_isBalanced _).mpr (isBalanced_eulerizedArrow _), ?_⟩, ?_⟩
  · rw [← sum_outDegree_eq_arcCount]
    have hsum_art : ∑ v : DBGVertex fig1Multiset,
        (imbalance (DBGArrow fig1Multiset) v).toNat = 3 := by
      have h1 : ∀ v : DBGVertex fig1Multiset,
          (imbalance (DBGArrow fig1Multiset) v).toNat =
            outDegree (AddedArrow (DBGArrow fig1Multiset)) v :=
        fun v ↦ (outDegree_addedArrow _ v).symm
      simp_rw [h1]
      rw [sum_outDegree_eq_arcCount, arcCount_addedArrow, fig1_dbg_counts.2.2.2]
    simp_rw [outDegree_eulerizedArrow]
    rw [Finset.sum_add_distrib, sum_outDegree_eq_arcCount, fig1_dbg_counts.2.2.1, hsum_art]
  · intro M_cycle
    have hbal : IsBalanced (DBGArrow M_cycle) := by
      rw [isBalanced_iff]
      intro v
      rw [inDegree_dbgArrow_eq_card, outDegree_dbgArrow_eq_card]
      have hv : v.1 ∈ [mk4mer 'A' 'T' 'C' 'A', mk4mer 'T' 'C' 'A' 'T',
          mk4mer 'C' 'A' 'T' 'C'].toFinset.biUnion fun w ↦ {kmerPrefix w, kmerSuffix w} := by
        have h1 := v.2
        dsimp only [dbgVertices, M_cycle] at h1
        simpa using h1
      dsimp only [M_cycle]
      generalize v.1 = u at hv ⊢
      revert u hv
      decide
    have hloc : IsLocalEulerian (DBGArrow M_cycle) :=
      (isLocalEulerian_iff_isBalanced _).mpr hbal
    have hlen : (addedEdgeList (DBGArrow M_cycle)).length = 0 := by
      have h2 := two_mul_length_addedEdgeList (DBGArrow M_cycle)
      have hsum : ∑ v : DBGVertex M_cycle, (imbalance (DBGArrow M_cycle) v).natAbs = 0 := by
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        have himb := (isBalanced_iff_imbalance_eq_zero _).mp hbal v
        simp [himb]
      omega
    exact ⟨hbal, hloc, hlen⟩

/-- Concrete non-vacuity witness for Lemma 1 (`le_arcCount_of_isLocalEulerian_sum`):
on `Q = DBGArrow fig1Multiset` (`7` arcs) with `E' = AddedArrow Q` (`3` arcs), `Q ⊕ E'` is local
Eulerian and attains the exact minimum added-edge bound `(addedEdgeList Q).length = arcCount E'
≤ arcCount Q`. -/
theorem lemma1_optimality_witness :
    let Q := DBGArrow fig1Multiset
    let E' := AddedArrow Q
    IsLocalEulerian (fun x y ↦ Q x y ⊕ E' x y) ∧
      (addedEdgeList Q).length = 3 ∧
      arcCount E' = 3 ∧
      (addedEdgeList Q).length ≤ arcCount E' ∧
      (addedEdgeList Q).length ≤ arcCount Q := by
  intro Q E'
  have hloc : IsLocalEulerian (fun x y ↦ Q x y ⊕ E' x y) :=
    isLocalEulerian_eulerizedArrow Q
  have hlen : (addedEdgeList Q).length = 3 := fig1_dbg_counts.2.2.2
  have harc : arcCount E' = 3 := by
    rw [arcCount_addedArrow, hlen]
  exact ⟨hloc, hlen, harc,
    le_arcCount_of_isLocalEulerian_sum Q E' hloc,
    length_addedEdgeList_le_arcCount Q⟩

/-- **Source Discrepancy Counterexample (Algorithm 2, line 12)**: adding `(s_i^-, s_i^+)` instead
of `(s_i^+, s_i^-)` fails to balance `dBG(M)` or make it local Eulerian on the paper's Figure 1
example (`fig1Multiset`), whereas `EulerizedArrow (DBGArrow fig1Multiset)` is local Eulerian. -/
theorem buggyAlgorithm2_not_balanced_on_fig1 :
    IsLocalEulerian (EulerizedArrow (DBGArrow fig1Multiset)) ∧
      ¬ IsBalanced (BuggyEulerizedArrow (DBGArrow fig1Multiset)) ∧
      ¬ IsLocalEulerian (BuggyEulerizedArrow (DBGArrow fig1Multiset)) := by
  have hnot : ¬ IsBalanced (BuggyEulerizedArrow (DBGArrow fig1Multiset)) := by
    intro hbal
    have h_all : ∀ v : DBGVertex fig1Multiset, imbalance (DBGArrow fig1Multiset) v = 0 := by
      intro v
      have hv := hbal v
      have hmap_fst : (buggyAddedEdgeList (DBGArrow fig1Multiset)).map Prod.fst =
          excessOutList (DBGArrow fig1Multiset) :=
        List.map_fst_zip
          (Nat.le_of_eq (length_excessInList_eq_length_excessOutList _).symm)
      have hmap_snd : (buggyAddedEdgeList (DBGArrow fig1Multiset)).map Prod.snd =
          excessInList (DBGArrow fig1Multiset) :=
        List.map_snd_zip
          (Nat.le_of_eq (length_excessInList_eq_length_excessOutList _))
      have hout : outDegree (BuggyEulerizedArrow (DBGArrow fig1Multiset)) v =
          outDegree (DBGArrow fig1Multiset) v + (-imbalance (DBGArrow fig1Multiset) v).toNat := by
        classical
        rw [outDegree_def]
        simp_rw [Fintype.card_sum]
        rw [Finset.sum_add_distrib, ← outDegree_def]
        congr 1
        have hbij : Fintype.card (Σ w : DBGVertex fig1Multiset,
            { i : Fin (buggyAddedEdgeList (DBGArrow fig1Multiset)).length //
              (buggyAddedEdgeList (DBGArrow fig1Multiset))[i] = (v, w) }) =
            #{i : Fin (buggyAddedEdgeList (DBGArrow fig1Multiset)).length |
              (buggyAddedEdgeList (DBGArrow fig1Multiset))[i].1 = v} := by
          refine Finset.card_bij (fun a _ ↦ a.2.1) ?_ ?_ ?_
          · intro a _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj a.2.2).1⟩
          · rintro ⟨w₁, ⟨i₁, h₁⟩⟩ _ ⟨w₂, ⟨i₂, h₂⟩⟩ _ hi
            dsimp only at hi h₁ h₂
            subst hi
            rw [h₁] at h₂
            obtain rfl := (Prod.mk.inj h₂).2
            rfl
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨(buggyAddedEdgeList (DBGArrow fig1Multiset))[i].2, ⟨i, Prod.ext hi rfl⟩⟩,
              Finset.mem_univ _, rfl⟩
        rw [← Fintype.card_sigma, hbij, card_fin_fst_eq_count, hmap_fst, count_excessOutList]
      have hin : inDegree (BuggyEulerizedArrow (DBGArrow fig1Multiset)) v =
          inDegree (DBGArrow fig1Multiset) v + (imbalance (DBGArrow fig1Multiset) v).toNat := by
        classical
        rw [inDegree_def]
        simp_rw [Fintype.card_sum]
        rw [Finset.sum_add_distrib, ← inDegree_def]
        congr 1
        have hbij : Fintype.card (Σ w : DBGVertex fig1Multiset,
            { i : Fin (buggyAddedEdgeList (DBGArrow fig1Multiset)).length //
              (buggyAddedEdgeList (DBGArrow fig1Multiset))[i] = (w, v) }) =
            #{i : Fin (buggyAddedEdgeList (DBGArrow fig1Multiset)).length |
              (buggyAddedEdgeList (DBGArrow fig1Multiset))[i].2 = v} := by
          refine Finset.card_bij (fun a _ ↦ a.2.1) ?_ ?_ ?_
          · intro a _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj a.2.2).2⟩
          · rintro ⟨w₁, ⟨i₁, h₁⟩⟩ _ ⟨w₂, ⟨i₂, h₂⟩⟩ _ hi
            dsimp only at hi h₁ h₂
            subst hi
            rw [h₁] at h₂
            obtain rfl := (Prod.mk.inj h₂).1
            rfl
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨(buggyAddedEdgeList (DBGArrow fig1Multiset))[i].1, ⟨i, Prod.ext rfl hi⟩⟩,
              Finset.mem_univ _, rfl⟩
        rw [← Fintype.card_sigma, hbij, card_fin_snd_eq_count, hmap_snd, count_excessInList]
      rw [hin, hout] at hv
      have hdef := imbalance_def (DBGArrow fig1Multiset) v
      omega
    have h0 : (addedEdgeList (DBGArrow fig1Multiset)).length = 0 := by
      have h2 := two_mul_length_addedEdgeList (DBGArrow fig1Multiset)
      have hsum0 : ∑ v : DBGVertex fig1Multiset,
          (imbalance (DBGArrow fig1Multiset) v).natAbs = 0 := by
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        simp [h_all v]
      omega
    have h3 := fig1_dbg_counts.2.2.2
    omega
  exact ⟨isLocalEulerian_eulerizedArrow _, hnot,
    fun hloc ↦ hnot ((isLocalEulerian_iff_isBalanced _).mp hloc)⟩

end RunningExampleAndAlgorithm2Discrepancy

end Papers.arxiv_2510_22404
