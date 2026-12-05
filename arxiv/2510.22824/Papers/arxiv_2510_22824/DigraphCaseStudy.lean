module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirco A. Mannucci, "Logical GANs:
   Adversarial Learning through Ehrenfeucht Fraisse Games", arXiv:2510.22824 (v1),
   https://arxiv.org/abs/2510.22824v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisse
public import Mathlib.ModelTheory.Graph

/-!
# Section 7.4 Case Study: Two Edge-Disjoint Directed Paths in Network Reliability

Formalizes Section 7.4 of Mirco A. Mannucci, *"Logical GANs:
Adversarial Learning through Ehrenfeucht–Fraïssé Games"* (`arXiv:2510.22824v1`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence
- **Two arc-disjoint directed paths specification**: `pathArcSet`,
  `exists_isDirectedPathFromTo_of_reflTransGen`, `AreArcDisjointPaths`,
  `HasTwoArcDisjointPathsBetween`, `HasTwoArcDisjointPaths`, `hasTwoArcDisjointPaths_iff_forall`,
  `isStronglyConnected_of_hasTwoArcDisjointPaths`.
- **Minimal fault witnesses and bypass-arc repair**: `IsUnitArcCut`, `deleteArc`,
  `IsDirectedBridge`, `isUnitArcCut_iff_not_reachable_deleteArc`,
  `isDirectedBridge_iff_exists_isUnitArcCut`, `isDirectedBridge_iff_isUnitArcCut_endpoints`,
  `not_isDirectedBridge_iff`, `insertBypassArc`, `not_isUnitArcCut_insertBypassArc`,
  `not_isUnitArcCut_insertBypassArc_of_reachable`.
- **Reliability certificates**: `HasMinInOutDegreeTwo`, `ArcOnDirectedCycle`,
  `hasMinInOutDegreeTwo_of_hasTwoArcDisjointPaths`,
  `arcOnDirectedCycle_of_hasTwoArcDisjointPaths`,
  `exists_isDirectedCycle_of_hasTwoArcDisjointPaths`.
- **One-way vs. bi-directed $n$-cycles, cycle-bridge caveat, and depth-$3$ EF separation**:
  `bidirectedCycle`, `isOriented_directedCycle`, `outDegree_directedCycle`,
  `inDegree_directedCycle`, `isDirectedBridge_directedCycle`, `isUnitArcCut_directedCycle`,
  `not_hasTwoArcDisjointPaths_directedCycle`, `arcOnDirectedCycle_directedCycle`,
  `exists_arcOnDirectedCycle_and_isDirectedBridge`, `outDegree_bidirectedCycle`,
  `inDegree_bidirectedCycle`, `hasMinInOutDegreeTwo_bidirectedCycle`,
  `hasTwoArcDisjointPaths_bidirectedCycle`, `not_isDirectedBridge_bidirectedCycle`,
  `arcOnDirectedCycle_bidirectedCycle`, `digraphStructure`,
  `nonempty_efStrategy_one_directedCycle_bidirectedCycle`,
  `isEmpty_efStrategy_two_directedCycle_bidirectedCycle`,
  `isEmpty_efStrategy_three_directedCycle_bidirectedCycle`, `existsTwoOutNeighborsSentence`,
  `quantifierRank_existsTwoOutNeighborsSentence`, `realize_existsTwoOutNeighborsSentence_iff`,
  `realize_existsTwoOutNeighborsSentence_bidirectedCycle`,
  `not_realize_existsTwoOutNeighborsSentence_directedCycle`.
-/

public section

namespace Papers.arxiv_2510_22824

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Relation

/-! ### Section 1: Directed Path Arc Sets and Two Arc-Disjoint Directed Paths -/

section PathArcSet
variable {V : Type*}

/-- The set of consecutive directed arcs `{e | e ∈ P.zip P.tail}` traversed by `P : List V`. -/
def pathArcSet (P : List V) : Set (V × V) := {e | e ∈ P.zip P.tail}
/-- Definitional unfolding of `pathArcSet`. -/
lemma pathArcSet_def (P : List V) : pathArcSet P = {e | e ∈ P.zip P.tail} := by rfl
/-- Membership characterization for `pathArcSet`. -/
@[simp, grind =] theorem mem_pathArcSet_iff {P : List V} {e : V × V} :
    e ∈ pathArcSet P ↔ e ∈ P.zip P.tail := by rfl
/-- The empty vertex list traverses no arcs. -/
@[simp] theorem pathArcSet_nil : pathArcSet ([] : List V) = ∅ := by ext; simp [pathArcSet]
/-- A singleton vertex list traverses no arcs. -/
@[simp] theorem pathArcSet_singleton (v : V) : pathArcSet [v] = ∅ := by ext; simp [pathArcSet]
/-- Prepending a step `u → v` inserts `(u, v)` into the arc set of `v :: rest`. -/
@[simp] theorem pathArcSet_cons_cons (u v : V) (rest : List V) :
    pathArcSet (u :: v :: rest) = insert (u, v) (pathArcSet (v :: rest)) := by
  ext e; simp [pathArcSet]
/-- A two-vertex list `[u, v]` has singleton arc set `{(u, v)}`. -/
theorem pathArcSet_pair (u v : V) : pathArcSet [u, v] = {(u, v)} := by simp

/-- A list `P` is chained by `R` iff every consecutive pair in `pathArcSet P` satisfies `R`. -/
theorem isChain_iff_forall_mem_pathArcSet {R : V → V → Prop} {P : List V} :
    P.IsChain R ↔ ∀ e ∈ pathArcSet P, R e.1 e.2 := by
  induction P with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v rest' =>
      rw [List.isChain_cons_cons, pathArcSet_cons_cons, ih]
      exact ⟨fun ⟨huv, hrest⟩ e he ↦ he.elim (fun h ↦ h ▸ huv) (hrest e),
        fun h ↦ ⟨h (u, v) (Set.mem_insert _ _), fun e he ↦ h e (Set.mem_insert_of_mem _ he)⟩⟩
/-- Every arc traversed by a directed path `P` in `D` is a directed arc of `D`. -/
theorem adj_of_mem_pathArcSet {D : Digraph V} {P : List V} (hP : D.IsDirectedPath P)
    {e : V × V} (he : e ∈ pathArcSet P) : D.Adj e.1 e.2 :=
  isChain_iff_forall_mem_pathArcSet.mp hP.isChain e he
/-- The tail vertex `e.1` of any arc `e ∈ pathArcSet P` belongs to `P`. -/
theorem fst_mem_of_mem_pathArcSet {P : List V} {e : V × V} (he : e ∈ pathArcSet P) : e.1 ∈ P := by
  induction P with
  | nil => simp at he
  | cons u rest ih =>
    cases rest with
    | nil => simp at he
    | cons v rest' =>
      rw [pathArcSet_cons_cons, Set.mem_insert_iff] at he
      exact he.elim (fun h ↦ h ▸ List.mem_cons_self) (fun h ↦ List.mem_cons_of_mem u (ih h))
/-- The head vertex `e.2` of any arc `e ∈ pathArcSet P` belongs to `P.tail`. -/
theorem snd_mem_tail_of_mem_pathArcSet {P : List V} {e : V × V} (he : e ∈ pathArcSet P) :
    e.2 ∈ P.tail := by
  induction P with
  | nil => simp at he
  | cons u rest ih =>
    cases rest with
    | nil => simp at he
    | cons v rest' =>
      rw [pathArcSet_cons_cons, Set.mem_insert_iff] at he
      exact he.elim (fun h ↦ h ▸ List.mem_cons_self) (fun h ↦ List.mem_cons_of_mem v (ih h))
/-- The head vertex `e.2` of any arc `e ∈ pathArcSet P` belongs to `P`. -/
theorem snd_mem_of_mem_pathArcSet {P : List V} {e : V × V} (he : e ∈ pathArcSet P) : e.2 ∈ P :=
  List.mem_of_mem_tail (snd_mem_tail_of_mem_pathArcSet he)
/-- Along a duplicate-free vertex list `P`, at most one outgoing arc leaves any vertex `u`. -/
theorem out_arc_unique_of_nodup {P : List V} (hnd : P.Nodup) {u v₁ v₂ : V}
    (h₁ : (u, v₁) ∈ pathArcSet P) (h₂ : (u, v₂) ∈ pathArcSet P) : v₁ = v₂ := by
  induction P with
  | nil => simp at h₁
  | cons a rest ih =>
    cases rest with
    | nil => simp at h₁
    | cons b rest' =>
      rw [pathArcSet_cons_cons, Set.mem_insert_iff, Prod.mk.injEq] at h₁ h₂
      have ha : a ∉ b :: rest' := (List.nodup_cons.mp hnd).1
      rcases h₁ with ⟨rfl, rfl⟩ | h₁
      · exact h₂.elim (fun h ↦ h.2.symm) (fun h ↦ (ha (fst_mem_of_mem_pathArcSet h)).elim)
      · exact h₂.elim (fun ⟨rfl, _⟩ ↦ (ha (fst_mem_of_mem_pathArcSet h₁)).elim)
          (ih hnd.of_cons h₁)
/-- Along a duplicate-free vertex list `P`, at most one incoming arc enters any vertex `v`. -/
theorem in_arc_unique_of_nodup {P : List V} (hnd : P.Nodup) {u₁ u₂ v : V}
    (h₁ : (u₁, v) ∈ pathArcSet P) (h₂ : (u₂, v) ∈ pathArcSet P) : u₁ = u₂ := by
  induction P with
  | nil => simp at h₁
  | cons a rest ih =>
    cases rest with
    | nil => simp at h₁
    | cons b rest' =>
      rw [pathArcSet_cons_cons, Set.mem_insert_iff, Prod.mk.injEq] at h₁ h₂
      have hb : b ∉ rest' := (List.nodup_cons.mp hnd.of_cons).1
      rcases h₁ with ⟨rfl, rfl⟩ | h₁
      · exact h₂.elim (fun h ↦ h.1.symm) (fun h ↦ (hb (snd_mem_tail_of_mem_pathArcSet h)).elim)
      · exact h₂.elim (fun ⟨_, rfl⟩ ↦ (hb (snd_mem_tail_of_mem_pathArcSet h₁)).elim)
          (ih hnd.of_cons h₁)
/-- Every directed path from `s` to `t` with `s ≠ t` contains at least two vertices. -/
theorem two_le_length_of_isDirectedPathFromTo {D : Digraph V} {P : List V} {s t : V}
    (hP : D.IsDirectedPathFromTo P s t) (hst : s ≠ t) : 2 ≤ P.length := by
  cases P with
  | nil => exact (hP.1.ne_nil rfl).elim
  | cons a rest =>
    cases rest with
    | nil =>
      have hs : a = s := by simpa using hP.2.1
      exact (hst (hs.symm.trans (by simpa using hP.2.2))).elim
    | cons b rest' => simp
/-- Every directed path `P` from `s` to `t` (`s ≠ t`) has an initial outgoing arc `(s, v)`. -/
theorem exists_out_arc_of_isDirectedPathFromTo {D : Digraph V} {P : List V} {s t : V}
    (hP : D.IsDirectedPathFromTo P s t) (hst : s ≠ t) :
    ∃ v : V, (s, v) ∈ pathArcSet P ∧ D.Adj s v := by
  cases P with
  | nil => exact (hP.1.ne_nil rfl).elim
  | cons a rest =>
    have ha : s = a := (by simpa using hP.2.1 : a = s).symm; subst ha
    cases rest with
    | nil => exact (hst (by simpa using hP.2.2)).elim
    | cons b rest' =>
      have hmem : (s, b) ∈ pathArcSet (s :: b :: rest') := by simp
      exact ⟨b, hmem, adj_of_mem_pathArcSet hP.1 hmem⟩

private lemma exists_last_arc_of_two_le_length {P : List V} (hlen : 2 ≤ P.length) {t : V}
    (ht : P.getLast? = some t) : ∃ u : V, (u, t) ∈ pathArcSet P := by
  induction P with
  | nil => simp at hlen
  | cons a rest ih =>
    cases rest with
    | nil => simp at hlen
    | cons b rest' =>
      cases rest' with
      | nil => have hbt : t = b := (by simpa using ht : b = t).symm; subst hbt; exact ⟨a, by simp⟩
      | cons c rest'' =>
        obtain ⟨u, hu⟩ := ih (by simp) (by simpa [List.getLast?_cons_cons] using ht)
        rw [pathArcSet_cons_cons]; exact ⟨u, Set.mem_insert_of_mem (a, b) hu⟩

/-- Every directed path `P` from `s` to `t` (`s ≠ t`) has a terminal incoming arc `(u, t)`. -/
theorem exists_in_arc_of_isDirectedPathFromTo {D : Digraph V} {P : List V} {s t : V}
    (hP : D.IsDirectedPathFromTo P s t) (hst : s ≠ t) :
    ∃ u : V, (u, t) ∈ pathArcSet P ∧ D.Adj u t := by
  obtain ⟨u, hu⟩ :=
    exists_last_arc_of_two_le_length (two_le_length_of_isDirectedPathFromTo hP hst) hP.2.2
  exact ⟨u, hu, adj_of_mem_pathArcSet hP.1 hu⟩

private lemma reflTransGen_of_isChain {D : Digraph V} {P : List V} {s t : V}
    (hchain : P.IsChain D.Adj) (hhead : P.head? = some s) (hlast : P.getLast? = some t) :
    ReflTransGen D.Adj s t := by
  induction P generalizing s with
  | nil => simp at hhead
  | cons a rest ih =>
    have ha : s = a := (by simpa using hhead : a = s).symm; subst ha
    cases rest with
    | nil => exact (by simpa using hlast : s = t) ▸ .refl
    | cons b rest' =>
      rw [List.isChain_cons_cons] at hchain
      exact .head hchain.1 (ih hchain.2 rfl (by simpa [List.getLast?_cons_cons] using hlast))

/-- Any directed path from `s` to `t` in `D` witnesses `ReflTransGen D.Adj s t`. -/
theorem reflTransGen_of_isDirectedPathFromTo {D : Digraph V} {P : List V} {s t : V}
    (hP : D.IsDirectedPathFromTo P s t) : ReflTransGen D.Adj s t :=
  reflTransGen_of_isChain hP.1.isChain hP.2.1 hP.2.2

/-- Directed reachability `ReflTransGen D.Adj s t` yields a simple directed path from `s` to `t`.
-/
theorem exists_isDirectedPathFromTo_of_reflTransGen {D : Digraph V} {s t : V}
    (h : ReflTransGen D.Adj s t) : ∃ P : List V, D.IsDirectedPathFromTo P s t := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[t], ⟨List.cons_ne_nil _ _, List.nodup_singleton t, List.isChain_singleton t⟩, rfl, rfl⟩
  | @head u v huv _ ih =>
    obtain ⟨P, hP⟩ := ih; classical
    by_cases hu : u ∈ P
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hu
      have hlast : (u :: l₂).getLast? = some t := by
        have h := hP.2.2; rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u l₂)] at h
      exact ⟨u :: l₂,
        ⟨List.cons_ne_nil _ _, hP.1.nodup.of_append_right, hP.1.isChain.right_of_append⟩,
        rfl, hlast⟩
    · cases P with
      | nil => exact (hP.1.ne_nil rfl).elim
      | cons a rest =>
        have hav : a = v := (by simpa using hP.2.1); subst hav
        refine ⟨u :: a :: rest, ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hu, hP.1.nodup⟩,
          List.isChain_cons_cons.mpr ⟨huv, hP.1.isChain⟩⟩, rfl, ?_⟩
        simpa [List.getLast?_cons_cons] using hP.2.2

/-- Two lists `P₁, P₂` form arc-disjoint directed paths from `s` to `t` in `D` if both are directed
paths from `s` to `t` in `D` with disjoint arc sets. -/
def AreArcDisjointPaths (D : Digraph V) (s t : V) (P₁ P₂ : List V) : Prop :=
  D.IsDirectedPathFromTo P₁ s t ∧ D.IsDirectedPathFromTo P₂ s t ∧
    Disjoint (pathArcSet P₁) (pathArcSet P₂)
/-- Ordered pair `(s, t)` admits two arc-disjoint directed paths from `s` to `t` in `D`. -/
def HasTwoArcDisjointPathsBetween (D : Digraph V) (s t : V) : Prop :=
  ∃ P₁ P₂ : List V, AreArcDisjointPaths D s t P₁ P₂
/-- Every ordered pair of distinct vertices `(s, t)` admits two arc-disjoint directed paths. -/
def HasTwoArcDisjointPaths (D : Digraph V) : Prop :=
  ∀ s t : V, s ≠ t → HasTwoArcDisjointPathsBetween D s t
/-- `HasTwoArcDisjointPaths D` holds iff every ordered pair `(s, t)` (including `s = t`) admits
two arc-disjoint directed paths from `s` to `t`. -/
theorem hasTwoArcDisjointPaths_iff_forall {D : Digraph V} :
    HasTwoArcDisjointPaths D ↔ ∀ s t : V, HasTwoArcDisjointPathsBetween D s t := by
  refine ⟨fun h s t ↦ ?_, fun h s t _ ↦ h s t⟩
  by_cases hst : s = t
  · subst hst
    have hs : D.IsDirectedPathFromTo [s] s s :=
      ⟨⟨List.cons_ne_nil _ _, List.nodup_singleton s, List.isChain_singleton s⟩, rfl, rfl⟩
    exact ⟨[s], [s], hs, hs, by simp⟩
  · exact h s t hst
/-- Every digraph satisfying `HasTwoArcDisjointPaths` is strongly connected. -/
theorem isStronglyConnected_of_hasTwoArcDisjointPaths {D : Digraph V}
    (h : HasTwoArcDisjointPaths D) : D.IsStronglyConnected := fun s t ↦ by
  obtain ⟨P₁, _, hP₁, _, _⟩ := hasTwoArcDisjointPaths_iff_forall.mp h s t
  exact reflTransGen_of_isDirectedPathFromTo hP₁

end PathArcSet

/-! ### Section 2: Opponent's Minimal Fault Witnesses and Builder's Bypass-Arc Repair -/

section FaultWitnessesAndRepair
variable {V : Type*}

/-- A unit `s → t` arc cut is an arc `e` of `D` such that `t` is reachable from `s` in `D` and
every directed path from `s` to `t` in `D` traverses `e`. -/
def IsUnitArcCut (D : Digraph V) (s t : V) (e : V × V) : Prop :=
  D.Adj e.1 e.2 ∧ ReflTransGen D.Adj s t ∧
    ∀ P : List V, D.IsDirectedPathFromTo P s t → e ∈ pathArcSet P
/-- A unit `s → t` arc cut precludes two arc-disjoint directed paths from `s` to `t`. -/
theorem not_hasTwoArcDisjointPathsBetween_of_isUnitArcCut {D : Digraph V} {s t : V} {e : V × V}
    (hcut : IsUnitArcCut D s t e) : ¬ HasTwoArcDisjointPathsBetween D s t := by
  rintro ⟨P₁, P₂, hP₁, hP₂, hdisj⟩
  exact Set.disjoint_left.mp hdisj (hcut.2.2 P₁ hP₁) (hcut.2.2 P₂ hP₂)
/-- In a digraph satisfying `HasTwoArcDisjointPaths`, no distinct pair `(s, t)` has a unit cut. -/
theorem not_isUnitArcCut_of_hasTwoArcDisjointPaths {D : Digraph V}
    (h : HasTwoArcDisjointPaths D) {s t : V} (hst : s ≠ t) (e : V × V) :
    ¬ IsUnitArcCut D s t e :=
  fun hcut ↦ not_hasTwoArcDisjointPathsBetween_of_isUnitArcCut hcut (h s t hst)

/-- The subdigraph of `D` obtained by deleting a single directed arc `e`. -/
def deleteArc (D : Digraph V) (e : V × V) : Digraph V := D \ Digraph.ofArcSet {e}
/-- Adjacency in `deleteArc D e` holds iff `(u, v)` is an arc of `D` distinct from `e`. -/
@[simp, grind =] theorem deleteArc_adj (D : Digraph V) (e : V × V) (u v : V) :
    (deleteArc D e).Adj u v ↔ D.Adj u v ∧ (u, v) ≠ e := by rfl
/-- A list `P` is a directed path from `s` to `t` in `deleteArc D e` iff it is a directed path
from `s` to `t` in `D` avoiding `e`. -/
theorem isDirectedPathFromTo_deleteArc_iff {D : Digraph V} {e : V × V} {P : List V} {s t : V} :
    (deleteArc D e).IsDirectedPathFromTo P s t ↔
      D.IsDirectedPathFromTo P s t ∧ e ∉ pathArcSet P := by
  simp only [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff,
    isChain_iff_forall_mem_pathArcSet, deleteArc_adj]
  refine ⟨fun ⟨⟨hne, hnd, hch⟩, hh, hl⟩ ↦
    ⟨⟨⟨hne, hnd, fun a ha ↦ (hch a ha).1⟩, hh, hl⟩, fun he ↦ (hch e he).2 rfl⟩,
    fun ⟨⟨⟨hne, hnd, hch⟩, hh, hl⟩, hne_e⟩ ↦
      ⟨⟨hne, hnd, fun a ha ↦ ⟨hch a ha, fun hEq ↦ hne_e (hEq ▸ ha)⟩⟩, hh, hl⟩⟩
/-- A directed path from `s` to `t` in `D` avoiding `e` witnesses reachability in `deleteArc D e`.
-/
theorem reflTransGen_deleteArc_of_isDirectedPathFromTo {D : Digraph V} {e : V × V} {P : List V}
    {s t : V} (hP : D.IsDirectedPathFromTo P s t) (he : e ∉ pathArcSet P) :
    ReflTransGen (deleteArc D e).Adj s t :=
  reflTransGen_of_isDirectedPathFromTo (isDirectedPathFromTo_deleteArc_iff.mpr ⟨hP, he⟩)
/-- An arc `e` is a unit `s → t` arc cut iff it belongs to `D`, `t` is reachable from `s` in `D`,
and deleting `e` destroys reachability from `s` to `t`. -/
theorem isUnitArcCut_iff_not_reachable_deleteArc {D : Digraph V} {s t : V} {e : V × V} :
    IsUnitArcCut D s t e ↔
      D.Adj e.1 e.2 ∧ ReflTransGen D.Adj s t ∧ ¬ ReflTransGen (deleteArc D e).Adj s t := by
  refine ⟨fun ⟨hadj, hst, hall⟩ ↦ ⟨hadj, hst, fun hdel ↦ ?_⟩,
    fun ⟨hadj, hst, hnot⟩ ↦ ⟨hadj, hst, fun P hP ↦ ?_⟩⟩
  · obtain ⟨P, hP⟩ := exists_isDirectedPathFromTo_of_reflTransGen hdel
    have ⟨hPD, hne⟩ := isDirectedPathFromTo_deleteArc_iff.mp hP; exact hne (hall P hPD)
  · by_contra he; exact hnot (reflTransGen_deleteArc_of_isDirectedPathFromTo hP he)

/-- A directed bridge is an arc `e` of `D` whose deletion destroys directed reachability for some
ordered pair `(s, t)`. -/
def IsDirectedBridge (D : Digraph V) (e : V × V) : Prop :=
  D.Adj e.1 e.2 ∧ ∃ s t : V, ReflTransGen D.Adj s t ∧ ¬ ReflTransGen (deleteArc D e).Adj s t
/-- An arc `e` is a directed bridge iff it is a unit `s → t` arc cut for some pair `(s, t)`. -/
theorem isDirectedBridge_iff_exists_isUnitArcCut {D : Digraph V} {e : V × V} :
    IsDirectedBridge D e ↔ ∃ s t : V, IsUnitArcCut D s t e := by
  simp only [IsDirectedBridge, isUnitArcCut_iff_not_reachable_deleteArc]
  exact ⟨fun ⟨hadj, s, t, hst, hnot⟩ ↦ ⟨s, t, hadj, hst, hnot⟩,
    fun ⟨s, t, hadj, hst, hnot⟩ ↦ ⟨hadj, s, t, hst, hnot⟩⟩
/-- Every directed bridge `e` is a unit `s → t` arc cut for some distinct vertices `s ≠ t`. -/
theorem exists_isUnitArcCut_of_isDirectedBridge {D : Digraph V} {e : V × V}
    (hb : IsDirectedBridge D e) : ∃ s t : V, s ≠ t ∧ IsUnitArcCut D s t e := by
  rcases hb with ⟨hadj, s, t, hst, hnot⟩
  exact ⟨s, t, fun hEq ↦ hnot (hEq ▸ .refl),
    isUnitArcCut_iff_not_reachable_deleteArc.mpr ⟨hadj, hst, hnot⟩⟩
/-- Every directed bridge `e` is a unit arc cut between its own distinct endpoints `(e.1, e.2)`. -/
theorem isUnitArcCut_endpoints_of_isDirectedBridge {D : Digraph V} {e : V × V}
    (hb : IsDirectedBridge D e) : e.1 ≠ e.2 ∧ IsUnitArcCut D e.1 e.2 e := by
  rcases hb with ⟨hadj, s, t, hst, hnot⟩
  have hnot12 : ¬ ReflTransGen (deleteArc D e).Adj e.1 e.2 := fun h12 ↦ hnot <| by
    clear hnot
    induction hst with
    | refl => exact .refl
    | @tail x y _ hxy ih =>
      by_cases hEq : (x, y) = e <;> [exact ih.trans (hEq ▸ h12); exact ih.tail ⟨hxy, hEq⟩]
  exact ⟨fun hEq ↦ hnot12 (hEq ▸ .refl),
    isUnitArcCut_iff_not_reachable_deleteArc.mpr ⟨hadj, .single hadj, hnot12⟩⟩
/-- An arc `e` is a directed bridge iff it is a unit arc cut between its own endpoints. -/
theorem isDirectedBridge_iff_isUnitArcCut_endpoints {D : Digraph V} {e : V × V} :
    IsDirectedBridge D e ↔ IsUnitArcCut D e.1 e.2 e :=
  ⟨fun hb ↦ (isUnitArcCut_endpoints_of_isDirectedBridge hb).2,
    fun hcut ↦ isDirectedBridge_iff_exists_isUnitArcCut.mpr ⟨e.1, e.2, hcut⟩⟩
/-- An arc `e` of `D` fails to be a directed bridge iff `e.2` remains reachable from `e.1` after
deleting `e`. -/
theorem not_isDirectedBridge_iff {D : Digraph V} {e : V × V} (he : D.Adj e.1 e.2) :
    ¬ IsDirectedBridge D e ↔ ReflTransGen (deleteArc D e).Adj e.1 e.2 := by
  rw [isDirectedBridge_iff_isUnitArcCut_endpoints, isUnitArcCut_iff_not_reachable_deleteArc]
  simp [he, ReflTransGen.single he]
/-- Any digraph containing a directed bridge fails `HasTwoArcDisjointPaths`. -/
theorem not_hasTwoArcDisjointPaths_of_isDirectedBridge {D : Digraph V} {e : V × V}
    (hb : IsDirectedBridge D e) : ¬ HasTwoArcDisjointPaths D := by
  obtain ⟨s, t, hst, hcut⟩ := exists_isUnitArcCut_of_isDirectedBridge hb
  exact fun h ↦ not_isUnitArcCut_of_hasTwoArcDisjointPaths h hst e hcut

/-- Bypass-arc repair inserting the directed arc `(s, t)` into `D`. -/
def insertBypassArc (D : Digraph V) (s t : V) : Digraph V := D ⊔ Digraph.ofArcSet {(s, t)}
/-- Adjacency in `insertBypassArc D s t` is adjacency in `D` or equality with `(s, t)`. -/
@[simp, grind =] theorem insertBypassArc_adj (D : Digraph V) (s t u v : V) :
    (insertBypassArc D s t).Adj u v ↔ D.Adj u v ∨ (u = s ∧ v = t) := by
  simp [insertBypassArc, Prod.mk.injEq]
/-- For `s ≠ t`, `[s, t]` is a directed path from `s` to `t` in `insertBypassArc D s t`. -/
theorem isDirectedPathFromTo_pair_insertBypassArc (D : Digraph V) {s t : V} (hst : s ≠ t) :
    (insertBypassArc D s t).IsDirectedPathFromTo [s, t] s t :=
  ⟨⟨List.cons_ne_nil _ _, by simp [hst], by simp⟩, rfl, rfl⟩
/-- Inserting `(s, t)` (`s ≠ t`) eliminates every unit `s → t` arc cut on any arc `e ≠ (s, t)`. -/
theorem not_isUnitArcCut_insertBypassArc (D : Digraph V) {s t : V} (hst : s ≠ t) {e : V × V}
    (he : e ≠ (s, t)) : ¬ IsUnitArcCut (insertBypassArc D s t) s t e := fun hcut ↦ by
  have hmem := hcut.2.2 [s, t] (isDirectedPathFromTo_pair_insertBypassArc D hst)
  rw [pathArcSet_pair, Set.mem_singleton_iff] at hmem; exact he hmem
/-- General bypass-arc repair: inserting any arc `(u, v) ≠ e` whose tail `u` is reachable from `s`
and whose head `v` reaches `t` in `deleteArc D e` eliminates `e` as a unit `s → t` arc cut. -/
theorem not_isUnitArcCut_insertBypassArc_of_reachable (D : Digraph V) {s t u v : V} {e : V × V}
    (he : e ≠ (u, v)) (hsu : ReflTransGen (deleteArc D e).Adj s u)
    (hvt : ReflTransGen (deleteArc D e).Adj v t) :
    ¬ IsUnitArcCut (insertBypassArc D u v) s t e := by
  rw [isUnitArcCut_iff_not_reachable_deleteArc]; rintro ⟨_, _, hnot⟩
  have hmono : ∀ x y, (deleteArc D e).Adj x y →
      (deleteArc (insertBypassArc D u v) e).Adj x y := fun _ _ hxy ↦ ⟨Or.inl hxy.1, hxy.2⟩
  have huv : (deleteArc (insertBypassArc D u v) e).Adj u v :=
    ⟨(insertBypassArc_adj D u v u v).mpr (Or.inr ⟨rfl, rfl⟩), he.symm⟩
  exact hnot ((ReflTransGen.mono hmono _ _ hsu).trans
    ((ReflTransGen.single huv).trans (ReflTransGen.mono hmono _ _ hvt)))
/-- If `D` already contains a directed path `P` from `s` to `t` (`s ≠ t`) avoiding `(s, t)`, then
`insertBypassArc D s t` has two arc-disjoint directed paths from `s` to `t` (`P` and `[s, t]`). -/
theorem hasTwoArcDisjointPathsBetween_insertBypassArc_of_path {D : Digraph V} {s t : V}
    (hst : s ≠ t) {P : List V} (hP : D.IsDirectedPathFromTo P s t)
    (hnot : (s, t) ∉ pathArcSet P) :
    HasTwoArcDisjointPathsBetween (insertBypassArc D s t) s t := by
  refine ⟨P, [s, t], hP.mono le_sup_left, isDirectedPathFromTo_pair_insertBypassArc D hst, ?_⟩
  rwa [pathArcSet_pair, Set.disjoint_singleton_right]

end FaultWitnessesAndRepair

/-! ### Section 3: Certificates: In/Out-Degree $\ge 2$ and Arcs on Directed Cycles -/

section Certificates
variable {V : Type*}

/-- Minimum in/out-degree $\ge 2$ certificate: every vertex `v` of a finite digraph `D` satisfies
`2 ≤ D.outDegree v` and `2 ≤ D.inDegree v`. -/
def HasMinInOutDegreeTwo [Fintype V] (D : Digraph V) : Prop :=
  ∀ v : V, 2 ≤ D.outDegree v ∧ 2 ≤ D.inDegree v

private lemma two_le_outDegree_of_adj_ne [Fintype V] {D : Digraph V} {u a₁ a₂ : V}
    (h₁ : D.Adj u a₁) (h₂ : D.Adj u a₂) (hne : a₁ ≠ a₂) : 2 ≤ D.outDegree u := by
  rw [D.outDegree_eq_ncard, ← Set.ncard_pair hne]
  exact Set.ncard_le_ncard (fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ h₁)
    (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ h₂)) (Set.toFinite _)

private lemma two_le_inDegree_of_adj_ne [Fintype V] {D : Digraph V} {v b₁ b₂ : V}
    (h₁ : D.Adj b₁ v) (h₂ : D.Adj b₂ v) (hne : b₁ ≠ b₂) : 2 ≤ D.inDegree v := by
  rw [D.inDegree_eq_ncard, ← Set.ncard_pair hne]
  exact Set.ncard_le_ncard (fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ h₁)
    (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ h₂)) (Set.toFinite _)

/-- Every finite digraph on at least two vertices satisfying `HasTwoArcDisjointPaths` has
out-degree $\ge 2$ and in-degree $\ge 2$ at every vertex. -/
theorem hasMinInOutDegreeTwo_of_hasTwoArcDisjointPaths [Fintype V] [Nontrivial V]
    {D : Digraph V} (h : HasTwoArcDisjointPaths D) : HasMinInOutDegreeTwo D := fun v ↦ by
  obtain ⟨w, hwv⟩ := exists_ne v; constructor
  · obtain ⟨P₁, P₂, hP₁, hP₂, hdisj⟩ := h v w hwv.symm
    obtain ⟨a₁, ha₁, hadj₁⟩ := exists_out_arc_of_isDirectedPathFromTo hP₁ hwv.symm
    obtain ⟨a₂, ha₂, hadj₂⟩ := exists_out_arc_of_isDirectedPathFromTo hP₂ hwv.symm
    exact two_le_outDegree_of_adj_ne hadj₁ hadj₂ fun hEq ↦
      Set.disjoint_left.mp hdisj ha₁ (hEq ▸ ha₂)
  · obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hdisj⟩ := h w v hwv
    obtain ⟨b₁, hb₁, hadj₁⟩ := exists_in_arc_of_isDirectedPathFromTo hQ₁ hwv
    obtain ⟨b₂, hb₂, hadj₂⟩ := exists_in_arc_of_isDirectedPathFromTo hQ₂ hwv
    exact two_le_inDegree_of_adj_ne hadj₁ hadj₂ fun hEq ↦
      Set.disjoint_left.mp hdisj hb₁ (hEq ▸ hb₂)

/-- Arc-on-directed-cycle certificate: an arc `e` of `D` whose head reaches its tail in `D`. -/
def ArcOnDirectedCycle (D : Digraph V) (e : V × V) : Prop :=
  D.Adj e.1 e.2 ∧ ReflTransGen D.Adj e.2 e.1
/-- In any digraph satisfying `HasTwoArcDisjointPaths`, every arc `e` lies on a directed cycle. -/
theorem arcOnDirectedCycle_of_hasTwoArcDisjointPaths {D : Digraph V}
    (h : HasTwoArcDisjointPaths D) {e : V × V} (he : D.Adj e.1 e.2) : ArcOnDirectedCycle D e :=
  ⟨he, isStronglyConnected_of_hasTwoArcDisjointPaths h e.2 e.1⟩
/-- In any digraph satisfying `HasTwoArcDisjointPaths`, every arc `(u, v)` with `u ≠ v` is the
closing arc of a simple directed cycle `C` (`D.IsDirectedCycle C`) of length at least `2`. -/
theorem exists_isDirectedCycle_of_hasTwoArcDisjointPaths {D : Digraph V}
    (h : HasTwoArcDisjointPaths D) {u v : V} (huv : D.Adj u v) (hne : u ≠ v) :
    ∃ C : List V, ∃ hC : D.IsDirectedCycle C, 2 ≤ C.length ∧
      C.getLast hC.ne_nil = u ∧ C.head hC.ne_nil = v := by
  obtain ⟨C, _, hC, _, _⟩ := h v u hne.symm
  have hlast : C.getLast hC.1.ne_nil = u := by
    simpa [List.getLast?_eq_some_getLast hC.1.ne_nil] using hC.2.2
  have hhead : C.head hC.1.ne_nil = v := by
    simpa [List.head?_eq_some_head hC.1.ne_nil] using hC.2.1
  refine ⟨C, ⟨hC.1.ne_nil, hC.1.nodup, hC.1.isChain, ?_⟩,
    two_le_length_of_isDirectedPathFromTo hC hne.symm, hlast, hhead⟩
  rw [hlast, hhead]; exact huv

end Certificates

/-! ### Section 4: One-Way vs. Bi-Directed $n$-Cycles and Depth-$3$ EF Separation -/

section CycleExemplarsAndEFSeparation

/-- The bi-directed $n$-cycle on `Fin n`, formed by taking the supremum of `Digraph.directedCycle n`
and its counterclockwise converse. -/
def bidirectedCycle (n : ℕ) : Digraph (Fin n) :=
  Digraph.directedCycle n ⊔ (Digraph.directedCycle n).reverse
/-- Adjacency in `bidirectedCycle n` holds iff `j` is the clockwise or counterclockwise neighbor
of `i` modulo `n`. -/
@[simp, grind =] theorem bidirectedCycle_adj {n : ℕ} (i j : Fin n) :
    (bidirectedCycle n).Adj i j ↔ (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val := by
  simp [bidirectedCycle]

/-- Decidable adjacency instance for the one-way directed `n`-cycle. -/
local instance instDecidableRelDirectedCycleAdj (n : ℕ) :
    DecidableRel (Digraph.directedCycle n).Adj :=
  fun i j ↦ decidable_of_iff ((i.val + 1) % n = j.val) (Digraph.directedCycle_adj i j).symm
/-- Decidable adjacency instance for the bi-directed `n`-cycle. -/
local instance instDecidableRelBidirectedCycleAdj (n : ℕ) :
    DecidableRel (bidirectedCycle n).Adj :=
  fun i j ↦ decidable_of_iff ((i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val)
    (bidirectedCycle_adj i j).symm

private lemma mod_add_eq_ite {n a b : ℕ} (h : a + b < 2 * n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- For `2 ≤ n`, the bi-directed cycle `bidirectedCycle n` is loopless. -/
theorem isLoopless_bidirectedCycle {n : ℕ} (hn : 2 ≤ n) : (bidirectedCycle n).IsLoopless := by
  intro v hv; rcases hv with hv | hv <;> exact Digraph.isLoopless_directedCycle hn v hv
/-- The bi-directed cycle `bidirectedCycle n` is symmetric for every `n`. -/
theorem isSymmetric_bidirectedCycle (n : ℕ) : (bidirectedCycle n).IsSymmetric :=
  fun _ _ h ↦ h.symm
/-- For `3 ≤ n`, the one-way directed `n`-cycle `Digraph.directedCycle n` is oriented. -/
theorem isOriented_directedCycle {n : ℕ} (hn : 3 ≤ n) : (Digraph.directedCycle n).IsOriented := by
  intro u v huv hvu
  rw [Digraph.directedCycle_adj] at huv hvu
  rw [mod_add_eq_ite (by omega)] at huv hvu; split_ifs at huv hvu <;> omega

/-- Every vertex of `Digraph.directedCycle n` (`1 ≤ n`) has out-degree `1`. -/
theorem outDegree_directedCycle {n : ℕ} (hn : 1 ≤ n) (v : Fin n) :
    (Digraph.directedCycle n).outDegree v = 1 := by
  rw [(Digraph.directedCycle n).outDegree_eq_ncard]
  have hset : (Digraph.directedCycle n).outNeighborSet v =
      {⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩} := by
    ext w; simp [Digraph.mem_outNeighborSet_iff, Digraph.directedCycle_adj, Fin.ext_iff, eq_comm]
  rw [hset, Set.ncard_singleton]
/-- Every vertex of `Digraph.directedCycle n` (`1 ≤ n`) has in-degree `1`. -/
theorem inDegree_directedCycle {n : ℕ} (hn : 1 ≤ n) (v : Fin n) :
    (Digraph.directedCycle n).inDegree v = 1 := by
  rw [(Digraph.directedCycle n).inDegree_eq_ncard]
  have hset : (Digraph.directedCycle n).inNeighborSet v =
      {⟨(v.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩} := by
    ext u; simp only [Digraph.mem_inNeighborSet_iff, Digraph.directedCycle_adj,
      Set.mem_singleton_iff, Fin.ext_iff]
    rw [mod_add_eq_ite (by omega), mod_add_eq_ite (by omega)]; split_ifs <;> omega
  rw [hset, Set.ncard_singleton]
/-- For `1 ≤ n`, `Digraph.directedCycle n` fails the minimum in/out-degree $\ge 2$ certificate. -/
theorem not_hasMinInOutDegreeTwo_directedCycle {n : ℕ} (hn : 1 ≤ n) :
    ¬ HasMinInOutDegreeTwo (Digraph.directedCycle n) := by
  intro h; have h0 := (h ⟨0, by omega⟩).1; rw [outDegree_directedCycle hn] at h0; omega

/-- For `2 ≤ n`, every arc of `Digraph.directedCycle n` is a directed bridge. -/
theorem isDirectedBridge_directedCycle {n : ℕ} (hn : 2 ≤ n) {e : Fin n × Fin n}
    (he : (Digraph.directedCycle n).Adj e.1 e.2) :
    IsDirectedBridge (Digraph.directedCycle n) e := by
  rcases e with ⟨u, v⟩
  refine ⟨he, u, v, .single he, fun hreach ↦ ?_⟩
  cases hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact Digraph.isLoopless_directedCycle hn u he
  | head hstep _ =>
    rw [deleteArc_adj, Digraph.directedCycle_adj] at hstep; rw [Digraph.directedCycle_adj] at he
    exact hstep.2 (Prod.ext rfl (Fin.ext (hstep.1.symm.trans he)))
/-- For `2 ≤ n`, every arc `e` of `Digraph.directedCycle n` is a unit arc cut between its
endpoints. -/
theorem isUnitArcCut_directedCycle {n : ℕ} (hn : 2 ≤ n) {e : Fin n × Fin n}
    (he : (Digraph.directedCycle n).Adj e.1 e.2) :
    IsUnitArcCut (Digraph.directedCycle n) e.1 e.2 e :=
  (isUnitArcCut_endpoints_of_isDirectedBridge (isDirectedBridge_directedCycle hn he)).2
/-- For `2 ≤ n`, the one-way directed `n`-cycle fails `HasTwoArcDisjointPaths`. -/
theorem not_hasTwoArcDisjointPaths_directedCycle {n : ℕ} (hn : 2 ≤ n) :
    ¬ HasTwoArcDisjointPaths (Digraph.directedCycle n) := by
  let e : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have he : (Digraph.directedCycle n).Adj e.1 e.2 := by
    rw [Digraph.directedCycle_adj]; simp [e, Nat.mod_eq_of_lt (by omega : 1 < n)]
  exact not_hasTwoArcDisjointPaths_of_isDirectedBridge (isDirectedBridge_directedCycle hn he)

private def cwPath (n : ℕ) (hn : 1 ≤ n) (s : Fin n) (d : ℕ) : List (Fin n) :=
  (List.range (d + 1)).map fun i ↦ ⟨(s.val + i) % n, Nat.mod_lt _ (by omega)⟩

private lemma isDirectedPathFromTo_cwPath {n : ℕ} (hn : 1 ≤ n) (s t : Fin n) :
    (Digraph.directedCycle n).IsDirectedPathFromTo
      (cwPath n hn s ((t.val + n - s.val) % n)) s t := by
  set d := (t.val + n - s.val) % n
  have hd : d < n := Nat.mod_lt _ (by omega)
  have hst : (s.val + d) % n = t.val := by
    rw [Nat.add_mod_mod]
    have hadd : s.val + (t.val + n - s.val) = t.val + n := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
  refine ⟨⟨by simp [cwPath], ?_, ?_⟩, ?_, ?_⟩
  · refine List.Nodup.map_on (fun i hi j hj hEq ↦ ?_) List.nodup_range
    rw [List.mem_range] at hi hj
    have hval : (s.val + i) % n = (s.val + j) % n := congrArg Fin.val hEq
    rw [mod_add_eq_ite (by omega), mod_add_eq_ite (by omega)] at hval; split_ifs at hval <;> omega
  · rw [List.isChain_iff_getElem]; intro i hi
    simp only [cwPath, List.getElem_map, List.getElem_range, Digraph.directedCycle_adj]
    rw [Nat.mod_add_mod, Nat.add_assoc]
  · rw [cwPath, List.head?_map, List.head?_eq_getElem?]; simp [Nat.mod_eq_of_lt s.isLt]
  · rw [cwPath, List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat]
    exact congrArg some (Fin.ext hst)

private lemma isDirectedPathFromTo_reverse {V : Type*} {D : Digraph V} {P : List V} {s t : V}
    (hP : D.IsDirectedPathFromTo P s t) :
    D.reverse.IsDirectedPathFromTo P.reverse t s :=
  ⟨⟨List.reverse_ne_nil_iff.mpr hP.1.ne_nil, List.nodup_reverse.mpr hP.1.nodup,
    List.isChain_reverse.mpr hP.1.isChain⟩,
    by simpa [List.head?_reverse] using hP.2.2, by simpa [List.getLast?_reverse] using hP.2.1⟩

/-- For `2 ≤ n`, every arc of `Digraph.directedCycle n` lies on a directed cycle. -/
theorem arcOnDirectedCycle_directedCycle {n : ℕ} (hn : 2 ≤ n) {e : Fin n × Fin n}
    (he : (Digraph.directedCycle n).Adj e.1 e.2) :
    ArcOnDirectedCycle (Digraph.directedCycle n) e :=
  ⟨he, reflTransGen_of_isDirectedPathFromTo (isDirectedPathFromTo_cwPath (by omega) e.2 e.1)⟩
/-- Counterexample showing that lying on a directed cycle does not prevent an arc from being a
directed bridge: in `Digraph.directedCycle n` (`2 ≤ n`), an arc lies on a directed cycle and is
simultaneously a directed bridge. -/
theorem exists_arcOnDirectedCycle_and_isDirectedBridge {n : ℕ} (hn : 2 ≤ n) :
    ∃ e : Fin n × Fin n, ArcOnDirectedCycle (Digraph.directedCycle n) e ∧
      IsDirectedBridge (Digraph.directedCycle n) e := by
  let e : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have he : (Digraph.directedCycle n).Adj e.1 e.2 := by
    rw [Digraph.directedCycle_adj]; simp [e, Nat.mod_eq_of_lt (by omega : 1 < n)]
  exact ⟨e, arcOnDirectedCycle_directedCycle hn he, isDirectedBridge_directedCycle hn he⟩

/-- For `3 ≤ n`, every vertex of `bidirectedCycle n` has out-degree `2`. -/
theorem outDegree_bidirectedCycle {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (bidirectedCycle n).outDegree v = 2 := by
  let w₁ : Fin n := ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let w₂ : Fin n := ⟨(v.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
  have hne : w₁ ≠ w₂ := by
    intro h; have hval := congrArg Fin.val h; dsimp [w₁, w₂] at hval
    rw [mod_add_eq_ite (by omega), mod_add_eq_ite (by omega)] at hval; split_ifs at hval <;> omega
  have hset : (bidirectedCycle n).outNeighborSet v = {w₁, w₂} := by
    ext w; simp only [Digraph.mem_outNeighborSet_iff, bidirectedCycle_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.ext_iff, w₁, w₂]
    rw [mod_add_eq_ite (by omega), mod_add_eq_ite (by omega), mod_add_eq_ite (by omega)]
    split_ifs <;> omega
  rw [(bidirectedCycle n).outDegree_eq_ncard, hset, Set.ncard_pair hne]
/-- For `3 ≤ n`, every vertex of `bidirectedCycle n` has in-degree `2`. -/
theorem inDegree_bidirectedCycle {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (bidirectedCycle n).inDegree v = 2 := by
  have heq : (bidirectedCycle n).inNeighborSet v = (bidirectedCycle n).outNeighborSet v := by
    ext u; simp only [Digraph.mem_inNeighborSet_iff, Digraph.mem_outNeighborSet_iff]
    exact ⟨fun h ↦ isSymmetric_bidirectedCycle n h, fun h ↦ isSymmetric_bidirectedCycle n h⟩
  rw [(bidirectedCycle n).inDegree_eq_ncard, heq, ← (bidirectedCycle n).outDegree_eq_ncard]
  exact outDegree_bidirectedCycle hn v
/-- For `3 ≤ n`, `bidirectedCycle n` satisfies the minimum in/out-degree $\ge 2$ certificate. -/
theorem hasMinInOutDegreeTwo_bidirectedCycle {n : ℕ} (hn : 3 ≤ n) :
    HasMinInOutDegreeTwo (bidirectedCycle n) :=
  fun v ↦ ⟨by rw [outDegree_bidirectedCycle hn], by rw [inDegree_bidirectedCycle hn]⟩
/-- For `3 ≤ n`, `bidirectedCycle n` satisfies `HasTwoArcDisjointPaths`: every distinct pair
`(s, t)` is connected by the clockwise directed path and the reversed clockwise path from `t` to
`s`, whose arc sets are disjoint by asymmetry of `Digraph.directedCycle n`. -/
theorem hasTwoArcDisjointPaths_bidirectedCycle {n : ℕ} (hn : 3 ≤ n) :
    HasTwoArcDisjointPaths (bidirectedCycle n) := by
  intro s t _
  have hP₁ := isDirectedPathFromTo_cwPath (n := n) (by omega) s t
  have hP₂ := isDirectedPathFromTo_reverse (isDirectedPathFromTo_cwPath (n := n) (by omega) t s)
  refine ⟨_, _, hP₁.mono le_sup_left, hP₂.mono le_sup_right, Set.disjoint_left.mpr fun e h₁ h₂ ↦ ?_⟩
  exact isOriented_directedCycle hn
    (adj_of_mem_pathArcSet hP₁.1 h₁) (adj_of_mem_pathArcSet hP₂.1 h₂)
/-- For `3 ≤ n`, no arc of `bidirectedCycle n` is a directed bridge. -/
theorem not_isDirectedBridge_bidirectedCycle {n : ℕ} (hn : 3 ≤ n) (e : Fin n × Fin n) :
    ¬ IsDirectedBridge (bidirectedCycle n) e :=
  fun hb ↦ not_hasTwoArcDisjointPaths_of_isDirectedBridge hb
    (hasTwoArcDisjointPaths_bidirectedCycle hn)
/-- For `3 ≤ n`, every arc of `bidirectedCycle n` lies on a directed cycle. -/
theorem arcOnDirectedCycle_bidirectedCycle {n : ℕ} (hn : 3 ≤ n) {e : Fin n × Fin n}
    (he : (bidirectedCycle n).Adj e.1 e.2) : ArcOnDirectedCycle (bidirectedCycle n) e :=
  arcOnDirectedCycle_of_hasTwoArcDisjointPaths (hasTwoArcDisjointPaths_bidirectedCycle hn) he

/-- First-order `FirstOrder.Language.graph`-structure associated to a directed graph `D`,
interpreting `FirstOrder.Language.adj` as directed adjacency `D.Adj`. -/
@[expose, instance_reducible]
def digraphStructure {V : Type*} (D : Digraph V) : Language.graph.Structure V where
  RelMap | .adj, x => D.Adj (x 0) (x 1)
/-- In `digraphStructure D`, `FirstOrder.Language.adj` holds of `x` iff `D.Adj (x 0) (x 1)`. -/
theorem relMap_digraphStructure_adj {V : Type*} (D : Digraph V) (x : Fin 2 → V) :
    @RelMap Language.graph V (digraphStructure D) 2 Language.adj x ↔ D.Adj (x 0) (x 1) := by rfl

/-- Two tuples `a : Fin n → V` and `b : Fin n → W` have the same atomic type in
`digraphStructure D₁` and `digraphStructure D₂` iff they match on equalities and directed arcs. -/
theorem sameAtomicType_digraphStructure_iff {V W : Type*} (D₁ : Digraph V) (D₂ : Digraph W)
    {n : ℕ} (a : Fin n → V) (b : Fin n → W) :
    @TauCeti.SameAtomicType Language.graph n V W
      (digraphStructure D₁) (digraphStructure D₂) _ a b ↔
      (∀ i j, a i = a j ↔ b i = b j) ∧ ∀ i j, D₁.Adj (a i) (a j) ↔ D₂.Adj (b i) (b j) := by
  rw [@TauCeti.sameAtomicType_iff Language.graph n V W
    (digraphStructure D₁) (digraphStructure D₂) _ a b]
  refine and_congr_right fun _ ↦ ⟨fun h i j ↦ h Language.adj ![i, j], fun h ↦ ?_⟩
  rintro _ ⟨⟩ f; exact h (f 0) (f 1)

/-- Between any two nonempty loopless digraphs, Duplicator has a winning 1-round EF strategy from
the empty tuple. -/
theorem nonempty_efStrategy_one_of_isLoopless {V W : Type*} [Nonempty V] [Nonempty W]
    {D₁ : Digraph V} {D₂ : Digraph W} (h₁ : D₁.IsLoopless) (h₂ : D₂.IsLoopless) :
    Nonempty (@TauCeti.EFStrategy Language.graph _ V W
      (digraphStructure D₁) (digraphStructure D₂) 1 0 Fin.elim0 Fin.elim0) := by
  have h0 : @TauCeti.SameAtomicType Language.graph 0 V W
      (digraphStructure D₁) (digraphStructure D₂) _ Fin.elim0 Fin.elim0 := by
    rw [sameAtomicType_digraphStructure_iff]; exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have h1 : ∀ (x : V) (y : W), @TauCeti.SameAtomicType Language.graph 1 V W
      (digraphStructure D₁) (digraphStructure D₂) _
      (Fin.snoc (Fin.elim0 : Fin 0 → V) x) (Fin.snoc (Fin.elim0 : Fin 0 → W) y) := fun x y ↦ by
    rw [sameAtomicType_digraphStructure_iff]
    refine ⟨fun i j ↦ by fin_cases i; fin_cases j; simp, fun i j ↦ ?_⟩
    fin_cases i; fin_cases j; exact iff_of_false (h₁.not_adj_self x) (h₂.not_adj_self y)
  exact ⟨@TauCeti.EFStrategy.succ Language.graph _ V W
    (digraphStructure D₁) (digraphStructure D₂) 0 0 Fin.elim0 Fin.elim0 h0
    (fun _ ↦ Classical.arbitrary W) (fun _ ↦ Classical.arbitrary V)
    (fun x ↦ @TauCeti.EFStrategy.zero Language.graph _ V W
      (digraphStructure D₁) (digraphStructure D₂) 1 _ _ (h1 x (Classical.arbitrary W)))
    (fun y ↦ @TauCeti.EFStrategy.zero Language.graph _ V W
      (digraphStructure D₁) (digraphStructure D₂) 1 _ _ (h1 (Classical.arbitrary V) y))⟩

/-- At round $k = 1$, Duplicator wins the Ehrenfeucht–Fraïssé game between
`Digraph.directedCycle n` and `bidirectedCycle m` for all `2 ≤ n` and `2 ≤ m`. -/
theorem nonempty_efStrategy_one_directedCycle_bidirectedCycle {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Nonempty (@TauCeti.EFStrategy Language.graph _ (Fin n) (Fin m)
      (digraphStructure (Digraph.directedCycle n)) (digraphStructure (bidirectedCycle m))
      1 0 Fin.elim0 Fin.elim0) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  exact nonempty_efStrategy_one_of_isLoopless
    (Digraph.isLoopless_directedCycle hn) (isLoopless_bidirectedCycle hm)

/-- At round $k = 2$, Duplicator has no winning Ehrenfeucht–Fraïssé strategy between
`Digraph.directedCycle n` and `bidirectedCycle m` (`3 ≤ n`, `3 ≤ m`), because Spoiler can pebble
the reciprocally adjacent pair `(0, 1)` in `bidirectedCycle m`. -/
theorem isEmpty_efStrategy_two_directedCycle_bidirectedCycle {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) :
    IsEmpty (@TauCeti.EFStrategy Language.graph _ (Fin n) (Fin m)
      (digraphStructure (Digraph.directedCycle n)) (digraphStructure (bidirectedCycle m))
      2 0 Fin.elim0 Fin.elim0) := ⟨fun s ↦ by
  cases s with
  | succ _ _ g₁ _ gc₁ =>
    cases gc₁ ⟨0, by omega⟩ with
    | succ _ _ g₂ _ gc₂ =>
      cases gc₂ ⟨1, by omega⟩ with
      | zero h₂ =>
        have hrel := (sameAtomicType_digraphStructure_iff
          (Digraph.directedCycle n) (bidirectedCycle m) _ _).mp h₂
        have hadj01 : (bidirectedCycle m).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
          rw [bidirectedCycle_adj]; left; simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
        exact isOriented_directedCycle hn ((hrel.2 0 1).mpr hadj01)
          ((hrel.2 1 0).mpr (isSymmetric_bidirectedCycle m hadj01))⟩

/-- At depth $k = 3$, Duplicator has no winning Ehrenfeucht–Fraïssé strategy between
`Digraph.directedCycle n` and `bidirectedCycle m` (`3 ≤ n`, `3 ≤ m`). -/
theorem isEmpty_efStrategy_three_directedCycle_bidirectedCycle {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) :
    IsEmpty (@TauCeti.EFStrategy Language.graph _ (Fin n) (Fin m)
      (digraphStructure (Digraph.directedCycle n)) (digraphStructure (bidirectedCycle m))
      3 0 Fin.elim0 Fin.elim0) :=
  ⟨fun s ↦ (isEmpty_efStrategy_two_directedCycle_bidirectedCycle hn hm).false
    (@TauCeti.EFStrategy.dropLast Language.graph _ (Fin n) (Fin m)
      (digraphStructure (Digraph.directedCycle n)) (digraphStructure (bidirectedCycle m))
      2 0 Fin.elim0 Fin.elim0 s)⟩

/-- Depth-$3$ first-order graph sentence `∃ x ∃ y ∃ z, E(x, y) ∧ E(x, z) ∧ y ≠ z` expressing the
existence of a vertex with at least two distinct out-neighbors. -/
def existsTwoOutNeighborsSentence : Language.graph.Sentence :=
  ((Language.adj.boundedFormula ![Term.var (Sum.inr (0 : Fin 3)), Term.var (Sum.inr 1)] ⊓
    Language.adj.boundedFormula ![Term.var (Sum.inr (0 : Fin 3)), Term.var (Sum.inr 2)]) ⊓
    ((Term.var (Sum.inr (1 : Fin 3))).bdEqual (Term.var (Sum.inr 2))).not).exs

/-- The witness sentence `existsTwoOutNeighborsSentence` has quantifier rank `3`. -/
@[simp] theorem quantifierRank_existsTwoOutNeighborsSentence :
    BoundedFormula.quantifierRank existsTwoOutNeighborsSentence = 3 := by
  simp [existsTwoOutNeighborsSentence]

/-- A digraph `D` satisfies `existsTwoOutNeighborsSentence` iff some vertex `x` has two distinct
out-neighbors `y ≠ z`. -/
theorem realize_existsTwoOutNeighborsSentence_iff {V : Type*} (D : Digraph V) :
    @Sentence.Realize Language.graph V (digraphStructure D) existsTwoOutNeighborsSentence ↔
      ∃ x y z : V, D.Adj x y ∧ D.Adj x z ∧ y ≠ z := by
  let : Language.graph.Structure V := digraphStructure D
  change Formula.Realize existsTwoOutNeighborsSentence Empty.elim ↔ _
  simp only [existsTwoOutNeighborsSentence, BoundedFormula.realize_exs, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, BoundedFormula.realize_rel,
    Term.realize_var, Sum.elim_inr]
  constructor
  · rintro ⟨ys, ⟨h1, h2⟩, hne⟩
    exact ⟨ys 0, ys 1, ys 2, (relMap_digraphStructure_adj D _).mp h1,
      (relMap_digraphStructure_adj D _).mp h2, hne⟩
  · rintro ⟨x, y, z, h1, h2, hne⟩
    exact ⟨![x, y, z], ⟨(relMap_digraphStructure_adj D _).mpr h1,
      (relMap_digraphStructure_adj D _).mpr h2⟩, hne⟩

/-- For `3 ≤ m`, `bidirectedCycle m` satisfies `existsTwoOutNeighborsSentence`. -/
theorem realize_existsTwoOutNeighborsSentence_bidirectedCycle {m : ℕ} (hm : 3 ≤ m) :
    @Sentence.Realize Language.graph (Fin m) (digraphStructure (bidirectedCycle m))
      existsTwoOutNeighborsSentence := by
  rw [realize_existsTwoOutNeighborsSentence_iff]
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨m - 1, by omega⟩, ?_, ?_, ?_⟩
  · rw [bidirectedCycle_adj]; left; simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
  · rw [bidirectedCycle_adj]; right; dsimp; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  · intro h; have := congrArg Fin.val h; dsimp at this; omega

/-- For `1 ≤ n`, `Digraph.directedCycle n` does not satisfy `existsTwoOutNeighborsSentence`,
because every vertex has out-degree `1`. -/
theorem not_realize_existsTwoOutNeighborsSentence_directedCycle {n : ℕ} (hn : 1 ≤ n) :
    ¬ @Sentence.Realize Language.graph (Fin n) (digraphStructure (Digraph.directedCycle n))
      existsTwoOutNeighborsSentence := by
  rw [realize_existsTwoOutNeighborsSentence_iff]
  rintro ⟨x, y, z, hxy, hxz, hne⟩
  have h2 := two_le_outDegree_of_adj_ne hxy hxz hne
  rw [outDegree_directedCycle hn] at h2; omega

end CycleExemplarsAndEFSeparation

end Papers.arxiv_2510_22824
