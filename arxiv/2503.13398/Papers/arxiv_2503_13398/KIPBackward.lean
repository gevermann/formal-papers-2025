module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Lou De Carufel, Anil Maheshwari, Saeed
   Odak, Bodhayan Roy, Michiel Smid, Marc Vicuna, "Deciding if a DAG is Interesting is Hard",
   arXiv:2503.13398 (v1), https://arxiv.org/abs/2503.13398v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13398.Basic
public import Papers.arxiv_2503_13398.KIPGraph
public import PaperLib.Computability.Complexity.SetCover

/-!
# Structural Rigidity Lemmas for Directed $k$-Paths in the Reduction Gadget

Provides the rank-pigeonhole and path-routing lemmas used in the backward soundness proof of the
Section 3 reduction of De Carufel, Maheshwari, Odak, Roy, Smid, and Vicuna (`arXiv:2503.13398v1`,
lines 480–503, `figs/gadget2.pdf`):

- `inSetGadget` and `inElemGadget`: gadget-membership predicates on `KIPVertex`.
- `setPath_arcs`: any `(k + 1)`-vertex directed path starting in set gadget `j` traverses all
  arcs of set gadget `j`, including its unique initial arc and its three set-node arcs.
- `elemPath_connector`: any `(k + 1)`-vertex directed path starting in element gadget `i` exits
  through a connector arc `(v_{i,4}, u_{j, slot(j,i)})` for one of the two sets `j` containing `i`.
- `elemPath_elemNode23`: if neither containing set's internal node arcs are traversed by the path,
  then the path traverses `(v_{i,3}, v_{i,4})`.

## Main declarations

- `Papers.arxiv_2503_13398.kipSetGadgetPath`, `Papers.arxiv_2503_13398.kipElemBranch1Path`,
  `Papers.arxiv_2503_13398.kipElemBranch2Path`
- `Papers.arxiv_2503_13398.setPath_arcs`, `Papers.arxiv_2503_13398.elemPath_connector`,
  `Papers.arxiv_2503_13398.elemPath_elemNode23`

## Source correspondence

- `main.tex` (Section 3, lines 480–503) and
  `figs/gadget2.pdf`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_13398

open Computability

/-! ### Section 3.3: Canonical Forward $k$-Paths -/

/-- Canonical `(k + 1)`-vertex path traversing set gadget `j` from `a_{j,0}` to `u_{j,3}`. -/
def kipSetGadgetPath (k : ℕ) (I : SetCoverDecisionInstance) (j : Fin I.1.numSets) :
    List (Fin (kipNumVerts k I)) :=
  ((List.finRange (k - 3)).map fun t ↦ kipVertexEquiv k I (.setTail j t)) ++
    ((List.finRange 4).map fun s ↦ kipVertexEquiv k I (.setNode j s))

lemma kipSetGadgetPath_def (k : ℕ) (I : SetCoverDecisionInstance) (j : Fin I.1.numSets) :
    kipSetGadgetPath k I j =
      ((List.finRange (k - 3)).map fun t ↦ kipVertexEquiv k I (.setTail j t)) ++
        ((List.finRange 4).map fun s ↦ kipVertexEquiv k I (.setNode j s)) := rfl

/-- Canonical `(k + 1)`-vertex path along branch `b1` of element `i` ending at `u_{j, slot(j,i)}`.
-/
noncomputable def kipElemBranch1Path (k : ℕ) (I : SetCoverDecisionInstance)
    (i : Fin I.1.numElems) (j : Fin I.1.numSets) : List (Fin (kipNumVerts k I)) :=
  ((List.finRange (k - 3)).map fun t ↦ kipVertexEquiv k I (.elemTail1 i t)) ++
    [kipVertexEquiv k I (.elemNode i 0),
     kipVertexEquiv k I (.elemNode i 2),
     kipVertexEquiv k I (.elemNode i 3),
     kipVertexEquiv k I (.setNode j (elemSlot I.1 j i).castSucc)]

lemma kipElemBranch1Path_def (k : ℕ) (I : SetCoverDecisionInstance)
    (i : Fin I.1.numElems) (j : Fin I.1.numSets) :
    kipElemBranch1Path k I i j =
      ((List.finRange (k - 3)).map fun t ↦ kipVertexEquiv k I (.elemTail1 i t)) ++
        [kipVertexEquiv k I (.elemNode i 0),
         kipVertexEquiv k I (.elemNode i 2),
         kipVertexEquiv k I (.elemNode i 3),
         kipVertexEquiv k I (.setNode j (elemSlot I.1 j i).castSucc)] := rfl

/-- Canonical `(k + 1)`-vertex path along branch `b2` of element `i` traversing
`u_{j, slot(j,i)} → u_{j, slot(j,i) + 1}`. -/
noncomputable def kipElemBranch2Path (k : ℕ) (I : SetCoverDecisionInstance)
    (i : Fin I.1.numElems) (j : Fin I.1.numSets) : List (Fin (kipNumVerts k I)) :=
  let s := elemSlot I.1 j i
  ((List.finRange (k - 3)).map fun t ↦ kipVertexEquiv k I (.elemTail2 i t)) ++
    [kipVertexEquiv k I (.elemNode i 1),
     kipVertexEquiv k I (.elemNode i 3),
     kipVertexEquiv k I (.setNode j s.castSucc),
     kipVertexEquiv k I (.setNode j ⟨s.1 + 1, by omega⟩)]

lemma kipElemBranch2Path_def (k : ℕ) (I : SetCoverDecisionInstance)
    (i : Fin I.1.numElems) (j : Fin I.1.numSets) :
    kipElemBranch2Path k I i j =
      let s := elemSlot I.1 j i
      ((List.finRange (k - 3)).map fun t ↦ kipVertexEquiv k I (.elemTail2 i t)) ++
        [kipVertexEquiv k I (.elemNode i 1),
         kipVertexEquiv k I (.elemNode i 3),
         kipVertexEquiv k I (.setNode j s.castSucc),
         kipVertexEquiv k I (.setNode j ⟨s.1 + 1, by omega⟩)] := rfl

lemma kipSetGadgetPath_length {k : ℕ} (hk : 3 ≤ k) (I : SetCoverDecisionInstance)
    (j : Fin I.1.numSets) :
    (kipSetGadgetPath k I j).length = k + 1 := by
  simp only [kipSetGadgetPath, List.length_append, List.length_map, List.length_finRange]
  omega

lemma kipElemBranch1Path_length {k : ℕ} (hk : 3 ≤ k) (I : SetCoverDecisionInstance)
    (i : Fin I.1.numElems) (j : Fin I.1.numSets) :
    (kipElemBranch1Path k I i j).length = k + 1 := by
  simp only [kipElemBranch1Path, List.length_append, List.length_map, List.length_finRange,
    List.length_cons, List.length_nil]
  omega

lemma kipElemBranch2Path_length {k : ℕ} (hk : 3 ≤ k) (I : SetCoverDecisionInstance)
    (i : Fin I.1.numElems) (j : Fin I.1.numSets) :
    (kipElemBranch2Path k I i j).length = k + 1 := by
  simp only [kipElemBranch2Path, List.length_append, List.length_map, List.length_finRange,
    List.length_cons, List.length_nil]
  omega

private lemma isChain_finRange_map {V : Type*} (R : V → V → Prop) (n : ℕ) (f : Fin n → V)
    (hf : ∀ (a : ℕ) (ha : a + 1 < n), R (f ⟨a, by omega⟩) (f ⟨a + 1, ha⟩)) :
    ((List.finRange n).map f).IsChain R := by
  rw [List.isChain_iff_getElem]
  intro a ha
  simp only [List.getElem_map, List.getElem_finRange, List.length_map, List.length_finRange] at ha ⊢
  exact hf a ha

private lemma getLast?_finRange_map {V : Type*} (n : ℕ) (f : Fin n → V) (hn : 0 < n) :
    ((List.finRange n).map f).getLast? = some (f ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) := by
  have hne : ((List.finRange n).map f) ≠ [] := by simp [Nat.ne_of_gt hn]
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
  simp

lemma kipSetGadgetPath_isDirectedPath {k : ℕ} (hk : 3 ≤ k) (I : SetCoverDecisionInstance)
    (j : Fin I.1.numSets) :
    (kipReductionDigraph k I).IsDirectedPath (kipSetGadgetPath k I j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hlen := kipSetGadgetPath_length hk I j
    simp [h] at hlen
  · rw [kipSetGadgetPath, List.nodup_append]
    refine ⟨(List.nodup_finRange _).map ((kipVertexEquiv k I).injective.comp fun a b h ↦ by
        injection h),
      (List.nodup_finRange _).map ((kipVertexEquiv k I).injective.comp fun a b h ↦ by
        injection h), ?_⟩
    intro x hx y hy
    simp only [List.mem_map, List.mem_finRange, true_and] at hx hy
    obtain ⟨t, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    intro heq
    have := (kipVertexEquiv k I).injective heq
    cases this
  · rw [kipSetGadgetPath, List.isChain_append]
    refine ⟨isChain_finRange_map _ _ _ fun a ha ↦ ?_,
      isChain_finRange_map _ _ _ fun a ha ↦ ?_, fun x hx y hy ↦ ?_⟩
    · simp [kipVertexAdj_def]
    · simp [kipVertexAdj_def]
    · by_cases hd : k - 3 = 0
      · simp [hd] at hx
      · rw [getLast?_finRange_map (k - 3) _ (Nat.pos_of_ne_zero hd), Option.mem_def,
          Option.some.injEq] at hx
        subst x
        simp only [List.finRange_succ, List.map_cons, List.head?_cons, Option.mem_def,
          Option.some.injEq] at hy
        subst y
        rw [kipReductionDigraph_adj_equiv]
        refine ⟨rfl, by dsimp only; omega, rfl⟩

lemma kipElemBranch1Path_isDirectedPath {k : ℕ} (hk : 3 ≤ k) (I : SetCoverDecisionInstance)
    (i : Fin I.1.numElems) (j : Fin I.1.numSets)
    (hj : some j = firstSet I.1 i ∨ some j = secondSet I.1 i) :
    (kipReductionDigraph k I).IsDirectedPath (kipElemBranch1Path k I i j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have hlen := kipElemBranch1Path_length hk I i j; simp [h] at hlen
  · rw [kipElemBranch1Path, List.nodup_append]
    refine ⟨(List.nodup_finRange _).map ((kipVertexEquiv k I).injective.comp fun a b h ↦ by
        injection h), ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      all_goals intro h; have h' := (kipVertexEquiv k I).injective h; cases h'
    · intro x hx y hy
      simp only [List.mem_map, List.mem_finRange, true_and] at hx
      obtain ⟨t, rfl⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> intro heq <;>
        have h' := (kipVertexEquiv k I).injective heq <;> cases h'
  · rw [kipElemBranch1Path, List.isChain_append]
    refine ⟨isChain_finRange_map _ _ _ fun a ha ↦ ?_, ?_, fun x hx y hy ↦ ?_⟩
    · simp [kipVertexAdj_def]
    · simp [kipVertexAdj_def, hj]
    · by_cases hd : k - 3 = 0
      · simp [hd] at hx
      · rw [getLast?_finRange_map (k - 3) _ (Nat.pos_of_ne_zero hd), Option.mem_def,
          Option.some.injEq] at hx
        subst x
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst y
        rw [kipReductionDigraph_adj_equiv]
        refine ⟨rfl, by dsimp only; omega, rfl⟩

lemma kipElemBranch2Path_isDirectedPath {k : ℕ} (hk : 3 ≤ k) (I : SetCoverDecisionInstance)
    (i : Fin I.1.numElems) (j : Fin I.1.numSets)
    (hj : some j = firstSet I.1 i ∨ some j = secondSet I.1 i) :
    (kipReductionDigraph k I).IsDirectedPath (kipElemBranch2Path k I i j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have hlen := kipElemBranch2Path_length hk I i j; simp [h] at hlen
  · rw [kipElemBranch2Path, List.nodup_append]
    refine ⟨(List.nodup_finRange _).map ((kipVertexEquiv k I).injective.comp fun a b h ↦ by
        injection h), ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      all_goals intro h; have h' := (kipVertexEquiv k I).injective h
      all_goals try cases h'
      have hval := congrArg (fun v ↦ match v with | .setNode _ s => s.1 | _ => 0) h'
      dsimp only [Fin.val_castSucc] at hval
      omega
    · intro x hx y hy
      simp only [List.mem_map, List.mem_finRange, true_and] at hx
      obtain ⟨t, rfl⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> intro heq <;>
        have h' := (kipVertexEquiv k I).injective heq <;> cases h'
  · rw [kipElemBranch2Path, List.isChain_append]
    refine ⟨isChain_finRange_map _ _ _ fun a ha ↦ ?_, ?_, fun x hx y hy ↦ ?_⟩
    · simp [kipVertexAdj_def]
    · simp [kipVertexAdj_def, hj]
    · by_cases hd : k - 3 = 0
      · simp [hd] at hx
      · rw [getLast?_finRange_map (k - 3) _ (Nat.pos_of_ne_zero hd), Option.mem_def,
          Option.some.injEq] at hx
        subst x
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst y
        rw [kipReductionDigraph_adj_equiv]
        refine ⟨rfl, by dsimp only; omega, rfl⟩

lemma length_listArcs_of_length_eq {V : Type*} {P : List V} {k : ℕ}
    (hk : 1 ≤ k) (hlen : P.length = k + 1) :
    (Digraph.listArcs P).length = k := by
  rcases P with _ | ⟨u, _ | ⟨v, rest⟩⟩
  · simp at hlen
  · simp at hlen; omega
  · rw [Digraph.length_listArcs_cons_cons]
    simp only [List.length_cons] at hlen
    omega

lemma getElem_pair_mem_listArcs {V : Type*} (L : List V) (r : ℕ) (hr : r + 1 < L.length) :
    (L[r], L[r + 1]) ∈ Digraph.listArcs L := by
  induction L generalizing r with
  | nil => simp at hr
  | cons u tl ih =>
    rcases tl with _ | ⟨v, rest⟩
    · simp at hr
    · rcases r with _ | r'
      · simp
      · rw [Digraph.listArcs_cons_cons, List.mem_cons]
        right
        exact ih r' (by simp only [List.length_cons] at hr ⊢; omega)

lemma nodup_of_isEdgeDisjointKPaths {G : WeightedFinDigraph} {k : ℕ} (hk : 1 ≤ k)
    {paths : List (List (Fin G.numVerts))} (hpaths : IsEdgeDisjointKPaths G k paths) :
    paths.Nodup := by
  rw [isEdgeDisjointKPaths_iff, List.nodup_flatMap] at hpaths
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  by_contra hne
  have hi_arcs : (Digraph.listArcs paths[i]).length = k :=
    length_listArcs_of_length_eq hk (hpaths.1 paths[i] (List.getElem_mem i.2)).2
  have hne_nil : Digraph.listArcs paths[i] ≠ [] := by
    intro hnil; rw [hnil] at hi_arcs; simp at hi_arcs; omega
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne_nil
  have hdisj := List.pairwise_iff_getElem.mp hpaths.2.2
  have hej : e ∈ Digraph.listArcs paths[j] :=
    Eq.mp (congrArg (fun L ↦ e ∈ Digraph.listArcs L) hij) he
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hdisj i.1 j.1 i.2 j.2 hlt he hej
  · exact hdisj j.1 i.1 j.2 i.2 hgt hej he

/-- Predicate holding when a structured gadget vertex lies inside set gadget `j`. -/
def inSetGadget {m n d : ℕ} (j : Fin m) : KIPVertex m n d → Prop
  | .setTail j' _ => j' = j
  | .setNode j' _ => j' = j
  | _ => False

lemma inSetGadget_def {m n d : ℕ} (j : Fin m) (u : KIPVertex m n d) :
    inSetGadget j u =
      match u with
      | .setTail j' _ => j' = j
      | .setNode j' _ => j' = j
      | _ => False := by
  cases u <;> rfl

/-- Predicate holding when a structured gadget vertex lies inside element gadget `i`. -/
def inElemGadget {m n d : ℕ} (i : Fin n) : KIPVertex m n d → Prop
  | .elemTail1 i' _ => i' = i
  | .elemTail2 i' _ => i' = i
  | .elemNode i' _ => i' = i
  | _ => False

lemma inElemGadget_def {m n d : ℕ} (i : Fin n) (u : KIPVertex m n d) :
    inElemGadget i u =
      match u with
      | .elemTail1 i' _ => i' = i
      | .elemTail2 i' _ => i' = i
      | .elemNode i' _ => i' = i
      | _ => False := by
  cases u <;> rfl

lemma inSetGadget_step {k : ℕ} {I : SetCoverDecisionInstance} {j : Fin I.1.numSets}
    {u v : KIPVertex I.1.numSets I.1.numElems (k - 3)}
    (hu : inSetGadget j u) (hadj : kipVertexAdj k I u v) :
    inSetGadget j v := by
  cases u <;> cases v <;> simp_all [inSetGadget, kipVertexAdj_def]

lemma inSetGadget_rank_bounds {m n d : ℕ} {j : Fin m} {u : KIPVertex m n d}
    (hu : inSetGadget j u) :
    3 ≤ kipRank u ∧ kipRank u ≤ d + 6 := by
  cases u <;> simp_all [inSetGadget, kipRank_def] <;> omega

lemma inElemGadget_rank_le {m n d : ℕ} {i : Fin n} {u : KIPVertex m n d}
    (hu : inElemGadget i u) :
    kipRank u ≤ d + 2 := by
  cases u with
  | elemTail1 _ _ | elemTail2 _ _ => simp [kipRank_def]; omega
  | elemNode _ s => fin_cases s <;> simp [kipRank_def]
  | _ => simp [inElemGadget] at hu

/-- Unique vertex of rank `3 + r` (`0 ≤ r ≤ k`) inside set gadget `j`. -/
def setGadgetVertexAtRank (k : ℕ) (I : SetCoverDecisionInstance) (j : Fin I.1.numSets)
    (r : ℕ) : KIPVertex I.1.numSets I.1.numElems (k - 3) :=
  if hr : r < k - 3 then .setTail j ⟨r, hr⟩
  else .setNode j ⟨min (r - (k - 3)) 3, by omega⟩

lemma eq_setGadgetVertexAtRank {k : ℕ} {I : SetCoverDecisionInstance}
    {j : Fin I.1.numSets} {u : KIPVertex I.1.numSets I.1.numElems (k - 3)}
    (hu : inSetGadget j u) {r : ℕ} (hrank : kipRank u = 3 + r) :
    u = setGadgetVertexAtRank k I j r := by
  cases u with
  | setTail j' t =>
    simp only [inSetGadget] at hu; subst hu
    simp only [kipRank_def] at hrank
    have hlt : r < k - 3 := by omega
    simp only [setGadgetVertexAtRank, hlt, ↓reduceDIte, KIPVertex.setTail.injEq, Fin.ext_iff,
      true_and]
    omega
  | setNode j' s =>
    simp only [inSetGadget] at hu; subst hu
    simp only [kipRank_def] at hrank
    have hnot : ¬ r < k - 3 := by omega
    simp only [setGadgetVertexAtRank, hnot, ↓reduceDIte, KIPVertex.setNode.injEq, Fin.ext_iff,
      true_and]
    omega
  | _ => simp [inSetGadget] at hu

lemma kipPath_vAt_adj {k : ℕ} {I : SetCoverDecisionInstance}
    {P : List (Fin (kipNumVerts k I))}
    (hdir : (kipReductionDigraph k I).IsDirectedPath P) (hlen : P.length = k + 1)
    (r : ℕ) (hr : r < k) :
    kipVertexAdj k I ((kipVertexEquiv k I).symm (P[r]'(by omega)))
      ((kipVertexEquiv k I).symm (P[r + 1]'(by omega))) := by
  have hch := List.isChain_iff_getElem.mp hdir.isChain r (by omega)
  exact (kipReductionDigraph_adj_iff k I _ _).mp hch

lemma kipPath_rank_mono {k : ℕ} {I : SetCoverDecisionInstance}
    {P : List (Fin (kipNumVerts k I))}
    (hdir : (kipReductionDigraph k I).IsDirectedPath P) (hlen : P.length = k + 1)
    (r : ℕ) (hr : r ≤ k) :
    kipRank ((kipVertexEquiv k I).symm (P[0]'(by omega))) + r ≤
      kipRank ((kipVertexEquiv k I).symm (P[r]'(by omega))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hlt := kipRank_lt_of_kipVertexAdj (kipPath_vAt_adj hdir hlen r (by omega))
    have hprev := ih (by omega)
    omega

/-- Any `(k + 1)`-vertex directed path starting in set gadget `j` traverses the unique initial arc
of set gadget `j` as well as all three arcs between `u_{j,0}, u_{j,1}, u_{j,2}, u_{j,3}`. -/
lemma setPath_arcs {k : ℕ} (hk : 3 ≤ k) {I : SetCoverDecisionInstance}
    {P : List (Fin (kipNumVerts k I))}
    (hdir : (kipReductionDigraph k I).IsDirectedPath P) (hlen : P.length = k + 1)
    {j : Fin I.1.numSets}
    (hj0 : inSetGadget j ((kipVertexEquiv k I).symm (P[0]'(by omega)))) :
    (kipVertexEquiv k I (setGadgetVertexAtRank k I j 0),
        kipVertexEquiv k I (setGadgetVertexAtRank k I j 1)) ∈ Digraph.listArcs P ∧
      ∀ s : Fin 3,
        (kipVertexEquiv k I (.setNode j s.castSucc),
          kipVertexEquiv k I (.setNode j ⟨s.1 + 1, by omega⟩)) ∈ Digraph.listArcs P := by
  have hmem : ∀ (r : ℕ) (hr : r ≤ k),
      inSetGadget j ((kipVertexEquiv k I).symm (P[r]'(by omega))) := by
    intro r
    induction r with
    | zero => intro _; exact hj0
    | succ r ih =>
      intro hr
      exact inSetGadget_step (ih (by omega)) (kipPath_vAt_adj hdir hlen r (by omega))
  have h0_ge : 3 ≤ kipRank ((kipVertexEquiv k I).symm (P[0]'(by omega))) :=
    (inSetGadget_rank_bounds hj0).1
  have hk_le : kipRank ((kipVertexEquiv k I).symm (P[k]'(by omega))) ≤ (k - 3) + 6 :=
    (inSetGadget_rank_bounds (hmem k le_rfl)).2
  have h0k := kipPath_rank_mono hdir hlen k le_rfl
  have hrank : ∀ (r : ℕ) (hr : r ≤ k),
      kipRank ((kipVertexEquiv k I).symm (P[r]'(by omega))) = 3 + r := by
    intro r hr
    have h1 := kipPath_rank_mono hdir hlen r hr
    have h2 : kipRank ((kipVertexEquiv k I).symm (P[r]'(by omega))) + (k - r) ≤
        kipRank ((kipVertexEquiv k I).symm (P[k]'(by omega))) := by
      have : ∀ t (ht : r + t ≤ k),
          kipRank ((kipVertexEquiv k I).symm (P[r]'(by omega))) + t ≤
            kipRank ((kipVertexEquiv k I).symm (P[r + t]'(by omega))) := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t iht =>
          intro ht
          have hstep := kipRank_lt_of_kipVertexAdj (kipPath_vAt_adj hdir hlen (r + t) (by omega))
          have hprev := iht (by omega)
          have hidx : r + (t + 1) = r + t + 1 := by omega
          simp only [hidx] at hstep ⊢
          omega
      simpa [Nat.add_sub_of_le hr] using this (k - r) (by omega)
    omega
  have hvAt : ∀ (r : ℕ) (hr : r ≤ k),
      (kipVertexEquiv k I).symm (P[r]'(by omega)) = setGadgetVertexAtRank k I j r :=
    fun r hr ↦ eq_setGadgetVertexAtRank (hmem r hr) (hrank r hr)
  refine ⟨?_, fun s ↦ ?_⟩
  · have ha0 := getElem_pair_mem_listArcs P 0 (by omega)
    rw [← (kipVertexEquiv k I).apply_symm_apply P[0],
      ← (kipVertexEquiv k I).apply_symm_apply P[1], hvAt 0 (by omega), hvAt 1 (by omega)] at ha0
    exact ha0
  · let r := (k - 3) + s.1
    have ha := getElem_pair_mem_listArcs P r (by dsimp only [r]; omega)
    have hvr : setGadgetVertexAtRank k I j r = .setNode j s.castSucc := by
      have hnot : ¬ r < k - 3 := by dsimp only [r]; omega
      simp only [setGadgetVertexAtRank, hnot, ↓reduceDIte]
      exact congrArg (KIPVertex.setNode j)
        (Fin.ext (by simp only [Fin.val_castSucc]; dsimp only [r]; omega))
    have hvr1 : setGadgetVertexAtRank k I j (r + 1) =
        .setNode j ⟨s.1 + 1, by omega⟩ := by
      have hnot : ¬ r + 1 < k - 3 := by dsimp only [r]; omega
      simp only [setGadgetVertexAtRank, hnot, ↓reduceDIte]
      exact congrArg (KIPVertex.setNode j) (Fin.ext (by dsimp only [r]; omega))
    rw [← (kipVertexEquiv k I).apply_symm_apply P[r],
      ← (kipVertexEquiv k I).apply_symm_apply P[r + 1],
      hvAt r (by dsimp only [r]; omega), hvAt (r + 1) (by dsimp only [r]; omega),
      hvr, hvr1] at ha
    exact ha

/-- Any `(k + 1)`-vertex directed path starting in element gadget `i` crosses a connector arc
`(v_{i,4}, u_{j, slot(j,i)})` for one of the two sets `j` containing `i`. -/
lemma elemPath_connector {k : ℕ} (hk : 3 ≤ k) {I : SetCoverDecisionInstance}
    {P : List (Fin (kipNumVerts k I))}
    (hdir : (kipReductionDigraph k I).IsDirectedPath P) (hlen : P.length = k + 1)
    {i : Fin I.1.numElems}
    (hi0 : inElemGadget i ((kipVertexEquiv k I).symm (P[0]'(by omega)))) :
    ∃ (r : ℕ) (hr : r < k) (j : Fin I.1.numSets),
      (some j = firstSet I.1 i ∨ some j = secondSet I.1 i) ∧
        (kipVertexEquiv k I).symm (P[r]'(by omega)) = .elemNode i 3 ∧
        (kipVertexEquiv k I).symm (P[r + 1]'(by omega)) =
          .setNode j (elemSlot I.1 j i).castSucc := by
  have hex_exit : ∃ (r : ℕ) (hr : r ≤ k),
      ¬ inElemGadget i ((kipVertexEquiv k I).symm (P[r]'(by omega))) := by
    by_contra hall
    push Not at hall
    have hle := inElemGadget_rank_le (hall k le_rfl)
    have hmono := kipPath_rank_mono hdir hlen k le_rfl
    omega
  have hex_step : ∀ (m : ℕ) (hm : m ≤ k),
      (¬ inElemGadget i ((kipVertexEquiv k I).symm (P[m]'(by omega)))) →
      ∃ (r : ℕ) (hr : r < k),
        inElemGadget i ((kipVertexEquiv k I).symm (P[r]'(by omega))) ∧
        ¬ inElemGadget i ((kipVertexEquiv k I).symm (P[r + 1]'(by omega))) := by
    intro m
    induction m with
    | zero => intro _ hnot; exact absurd hi0 hnot
    | succ m ih =>
      intro hm hnot
      by_cases hm_in : inElemGadget i ((kipVertexEquiv k I).symm (P[m]'(by omega)))
      · exact ⟨m, by omega, hm_in, hnot⟩
      · exact ih (by omega) hm_in
  obtain ⟨m, hm, hnot⟩ := hex_exit
  obtain ⟨r, hr, hrin, hr1out⟩ := hex_step m hm hnot
  have hadj := kipPath_vAt_adj hdir hlen r hr
  generalize hu : (kipVertexEquiv k I).symm (P[r]'(by omega)) = u at hrin hadj ⊢
  generalize hv : (kipVertexEquiv k I).symm (P[r + 1]'(by omega)) = v at hr1out hadj ⊢
  cases u <;> cases v <;> simp only [inElemGadget, kipVertexAdj_def] at hrin hr1out hadj
  · exact False.elim (hr1out (hrin ▸ hadj.1.symm))
  · exact False.elim (hr1out (hrin ▸ hadj.1.symm))
  · exact False.elim (hr1out (hrin ▸ hadj.1.symm))
  · exact False.elim (hr1out (hrin ▸ hadj.1.symm))
  · rcases hadj with ⟨rfl, hj, rfl⟩
    subst hrin
    exact ⟨r, hr, _, hj, hu, hv⟩
  · exact False.elim (hr1out (hrin ▸ hadj.1.symm))

/-- If a `(k + 1)`-vertex directed path starting in element gadget `i` uses no internal set-node
arc of either set containing `i`, then it traverses the arc `(v_{i,3}, v_{i,4})`. -/
lemma elemPath_elemNode23 {k : ℕ} (hk : 3 ≤ k) {I : SetCoverDecisionInstance}
    {P : List (Fin (kipNumVerts k I))}
    (hdir : (kipReductionDigraph k I).IsDirectedPath P) (hlen : P.length = k + 1)
    {i : Fin I.1.numElems}
    (hi0 : inElemGadget i ((kipVertexEquiv k I).symm (P[0]'(by omega))))
    (hno_set : ∀ (j : Fin I.1.numSets),
      (some j = firstSet I.1 i ∨ some j = secondSet I.1 i) →
      ∀ s : Fin 3,
        (kipVertexEquiv k I (.setNode j s.castSucc),
          kipVertexEquiv k I (.setNode j ⟨s.1 + 1, by omega⟩)) ∉ Digraph.listArcs P) :
    (kipVertexEquiv k I (.elemNode i 2), kipVertexEquiv k I (.elemNode i 3)) ∈
      Digraph.listArcs P := by
  obtain ⟨r, hr, j, hj, hvr, hvr1⟩ := elemPath_connector hk hdir hlen hi0
  have hr_eq : r + 1 = k := by
    by_contra hlt
    have hadj1 := kipPath_vAt_adj hdir hlen (r + 1) (by omega)
    rw [hvr1] at hadj1
    generalize hv2 : (kipVertexEquiv k I).symm (P[r + 2]'(by omega)) = v2 at hadj1
    cases v2 <;> simp only [kipVertexAdj_def] at hadj1
    rcases hadj1 with ⟨rfl, hs⟩
    have harc := getElem_pair_mem_listArcs P (r + 1) (by omega)
    rw [← (kipVertexEquiv k I).apply_symm_apply P[r + 1],
      ← (kipVertexEquiv k I).apply_symm_apply P[r + 2], hvr1, hv2] at harc
    simp only [Fin.val_castSucc] at hs
    have hv2_eq : (KIPVertex.setNode j ‹Fin 4› : KIPVertex I.1.numSets I.1.numElems (k - 3)) =
        .setNode j ⟨(elemSlot I.1 j i).1 + 1, by omega⟩ :=
      congrArg (KIPVertex.setNode j) (Fin.ext (by dsimp only; omega))
    rw [hv2_eq] at harc
    exact hno_set j hj (elemSlot I.1 j i) harc
  have hprefix_in : ∀ (t : ℕ) (ht : t ≤ r),
      inElemGadget i ((kipVertexEquiv k I).symm (P[t]'(by omega))) := by
    intro t ht
    by_contra hnot
    have hex_step : ∀ (m : ℕ) (hm : m ≤ r),
        (¬ inElemGadget i ((kipVertexEquiv k I).symm (P[m]'(by omega)))) →
        ∃ (q : ℕ) (hq : q < r),
          inElemGadget i ((kipVertexEquiv k I).symm (P[q]'(by omega))) ∧
          ¬ inElemGadget i ((kipVertexEquiv k I).symm (P[q + 1]'(by omega))) := by
      intro m
      induction m with
      | zero => intro _ h0; exact absurd hi0 h0
      | succ m ih =>
        intro hm h0
        by_cases hm_in : inElemGadget i ((kipVertexEquiv k I).symm (P[m]'(by omega)))
        · exact ⟨m, by omega, hm_in, h0⟩
        · exact ih (by omega) hm_in
    obtain ⟨q, hq, hqin, hq1out⟩ := hex_step t ht hnot
    have hadj := kipPath_vAt_adj hdir hlen q (by omega)
    generalize hu : (kipVertexEquiv k I).symm (P[q]'(by omega)) = u at hqin hadj
    generalize hv : (kipVertexEquiv k I).symm (P[q + 1]'(by omega)) = v at hq1out hadj
    cases u with
    | setTail _ _ | setNode _ _ => simp [inElemGadget] at hqin
    | elemTail1 i' _ =>
      simp only [inElemGadget] at hqin; subst i'
      cases v <;> simp only [inElemGadget, kipVertexAdj_def] at hq1out hadj <;>
        exact hq1out hadj.1.symm
    | elemTail2 i' _ =>
      simp only [inElemGadget] at hqin; subst i'
      cases v <;> simp only [inElemGadget, kipVertexAdj_def] at hq1out hadj <;>
        exact hq1out hadj.1.symm
    | elemNode i' _ =>
      simp only [inElemGadget] at hqin; subst i'
      cases v with
      | setTail _ _ | elemTail1 _ _ | elemTail2 _ _ => simp [kipVertexAdj_def] at hadj
      | elemNode i'' _ =>
        simp only [inElemGadget, kipVertexAdj_def] at hq1out hadj
        exact hq1out hadj.1.symm
      | setNode j' _ =>
        simp only [kipVertexAdj_def] at hadj
        rcases hadj with ⟨rfl, _, rfl⟩
        have hset_stay : ∀ (s : ℕ) (hs : q + 1 + s ≤ r),
            inSetGadget j' ((kipVertexEquiv k I).symm (P[q + 1 + s]'(by omega))) := by
          intro s
          induction s with
          | zero =>
            intro _
            have hz : q + 1 + 0 = q + 1 := Nat.add_zero _
            simp only [hz, hv, inSetGadget]
          | succ s ihs =>
            intro hs
            have hstep := inSetGadget_step (ihs (by omega))
              (kipPath_vAt_adj hdir hlen (q + 1 + s) (by omega))
            have hidx : q + 1 + (s + 1) = q + 1 + s + 1 := by omega
            simp only [hidx]
            exact hstep
        have hset_r := hset_stay (r - (q + 1)) (by omega)
        have hsub : q + 1 + (r - (q + 1)) = r := Nat.add_sub_of_le (by omega)
        simp only [hsub, hvr, inSetGadget] at hset_r
  have hrank_r : kipRank ((kipVertexEquiv k I).symm (P[r]'(by omega))) = (k - 3) + 2 := by
    rw [hvr]; simp [kipRank_def]
  have hmono_r := kipPath_rank_mono hdir hlen r (by omega)
  have hrank_k2 : kipRank ((kipVertexEquiv k I).symm (P[k - 2]'(by omega))) = (k - 3) + 1 := by
    have h1 := kipPath_rank_mono hdir hlen (k - 2) (by omega)
    have h2 := kipRank_lt_of_kipVertexAdj (kipPath_vAt_adj hdir hlen (k - 2) (by omega))
    have hsub : k - 2 + 1 = r := by omega
    simp only [hsub] at h2
    omega
  have hk2_in := hprefix_in (k - 2) (by omega)
  have hk2_eq : (kipVertexEquiv k I).symm (P[k - 2]'(by omega)) = .elemNode i 2 := by
    generalize huk2 : (kipVertexEquiv k I).symm (P[k - 2]'(by omega)) = uk2 at hk2_in hrank_k2 ⊢
    cases uk2 with
    | setTail _ _ | setNode _ _ => simp [inElemGadget] at hk2_in
    | elemTail1 _ _ | elemTail2 _ _ => simp [kipRank_def] at hrank_k2; omega
    | elemNode i' s =>
      simp only [inElemGadget] at hk2_in
      subst i'
      fin_cases s <;> simp only [kipRank_def] at hrank_k2
      · omega
      · exfalso
        dsimp only at huk2
        have hs1 : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
        rw [hs1] at huk2
        have hk3_in : inElemGadget i ((kipVertexEquiv k I).symm (P[k - 3]'(by omega))) :=
          hprefix_in (k - 3) (by omega)
        have h1 := kipPath_rank_mono hdir hlen (k - 3) (by omega)
        have h2 := kipRank_lt_of_kipVertexAdj (kipPath_vAt_adj hdir hlen (k - 3) (by omega))
        have hadj_k3 := kipPath_vAt_adj hdir hlen (k - 3) (by omega)
        have hsub : k - 3 + 1 = k - 2 := by omega
        simp only [hsub, huk2] at h2 hadj_k3
        generalize hu3_def :
          (kipVertexEquiv k I).symm (P[k - 3]'(by omega)) = u3 at hk3_in h1 h2 hadj_k3
        have hrank_k3 : kipRank u3 = k - 3 := by
          have hr1 : kipRank (KIPVertex.elemNode i 1 :
              KIPVertex I.1.numSets I.1.numElems (k - 3)) = k - 3 + 1 := by
            simp [kipRank_def]
          omega
        have huk3_eq : u3 = .elemNode i 0 := by
          cases u3 with
          | setTail _ _ | setNode _ _ => simp [inElemGadget] at hk3_in
          | elemTail1 i' t =>
            have hrt : kipRank (KIPVertex.elemTail1 i' t :
                KIPVertex I.1.numSets I.1.numElems (k - 3)) = t.1 := rfl
            rw [hrt] at hrank_k3; omega
          | elemTail2 i' t =>
            exfalso
            have hrt : kipRank (KIPVertex.elemTail2 i' t :
                KIPVertex I.1.numSets I.1.numElems (k - 3)) = 1 + t.1 := rfl
            rw [hrt] at h1 hrank_k3
            have h0_in : inElemGadget i ((kipVertexEquiv k I).symm (P[0]'(by omega))) :=
              hprefix_in 0 (by omega)
            let isBr1 : KIPVertex I.1.numSets I.1.numElems (k - 3) → Prop :=
              fun u ↦ match u with
              | .elemTail1 i'' _ => i'' = i
              | .elemNode i'' 0 | .elemNode i'' 2 | .elemNode i'' 3 => i'' = i
              | _ => False
            have h0_br1 : isBr1 ((kipVertexEquiv k I).symm (P[0]'(by omega))) := by
              generalize hu0_def : (kipVertexEquiv k I).symm (P[0]'(by omega)) = u0 at h0_in h1
              cases u0 with
              | setTail _ _ | setNode _ _ => simp [inElemGadget] at h0_in
              | elemTail1 i'' _ => simp only [inElemGadget] at h0_in; exact h0_in
              | elemTail2 i'' t0 =>
                have hr0 : kipRank (KIPVertex.elemTail2 i'' t0 :
                    KIPVertex I.1.numSets I.1.numElems (k - 3)) = 1 + t0.1 := rfl
                rw [hr0] at h1; omega
              | elemNode i'' s0 =>
                fin_cases s0 <;> simp [kipRank_def] at h1 <;> omega
            have hbr1_stay : ∀ (m : ℕ) (hm : m ≤ k - 3),
                isBr1 ((kipVertexEquiv k I).symm (P[m]'(by omega))) := by
              intro m
              induction m with
              | zero => intro _; exact h0_br1
              | succ m ihm =>
                intro hm
                have hprev := ihm (by omega)
                have hadj_m := kipPath_vAt_adj hdir hlen m (by omega)
                have hm1_in := hprefix_in (m + 1) (by omega)
                generalize hum : (kipVertexEquiv k I).symm (P[m]'(by omega)) = um at hprev hadj_m
                generalize hum1 :
                  (kipVertexEquiv k I).symm (P[m + 1]'(by omega)) = um1 at hm1_in hadj_m ⊢
                cases um with
                | setTail _ _ | setNode _ _ | elemTail2 _ _ => simp [isBr1] at hprev
                | elemTail1 i'' _ =>
                  cases um1 <;> simp only [kipVertexAdj_def] at hadj_m
                  · simp only [isBr1] at hprev ⊢; exact hadj_m.1.symm.trans hprev
                  · rcases hadj_m with ⟨rfl, _, rfl⟩; simp only [isBr1] at hprev ⊢; exact hprev
                | elemNode i'' s_m =>
                  fin_cases s_m <;> simp only [isBr1] at hprev
                  all_goals
                    cases um1 <;> simp only [kipVertexAdj_def] at hadj_m
                    · simp [inElemGadget] at hm1_in
                    · simp_all [isBr1]
            have hk3_br1 := hbr1_stay (k - 3) le_rfl
            rw [hu3_def] at hk3_br1
            simp [isBr1] at hk3_br1
          | elemNode i'' s3 =>
            simp only [inElemGadget] at hk3_in
            subst i''
            fin_cases s3 <;> simp [kipRank_def] at hrank_k3 ⊢
        rw [huk3_eq] at hadj_k3
        simp [kipVertexAdj_def] at hadj_k3
      · rfl
      · omega
  have harc := getElem_pair_mem_listArcs P (k - 2) (by omega)
  have hsub : k - 2 + 1 = r := by omega
  rw [← (kipVertexEquiv k I).apply_symm_apply P[k - 2],
    ← (kipVertexEquiv k I).apply_symm_apply P[k - 2 + 1], hk2_eq] at harc
  simp only [hsub, hvr] at harc
  exact harc

end Papers.arxiv_2503_13398
