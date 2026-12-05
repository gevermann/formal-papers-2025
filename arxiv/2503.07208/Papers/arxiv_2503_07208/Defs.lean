module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Lawqueen Kanesh, Madhumita
   Kundu, Daniel Lokshtanov, Saket Saurabh, "A Quadratic Vertex Kernel and a Subexponential
   Algorithm for Subset-FAST", arXiv:2503.07208 (v1), https://arxiv.org/abs/2503.07208v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ArcReversal
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.TournamentColoring

/-!
# Core Problem Formulations and Arc-Reversal Algebra for `Subset-FAST`

This module formalizes Section 2 (Preliminaries) and the problem definitions of Jana, Kanesh,
Kundu, Lokshtanov, and Saurabh (`arXiv:2503.07208v1`):

1. **Directed path and cycle arc sets, `$S$-paths`, `$S$-cycles`, `$S$-triangles`, and
   `$S$-acyclicity`**:
   `pathArcSet`, `cycleArcSet`, `IsSPath`, `IsSPathFromTo`, `IsSCycle`, `IsSTriangle`, and
   `IsSAcyclic` on canonical `Digraph V` carriers, together with the reachability characterization
   `isSAcyclic_iff_forall_not_transGen` (`D` is `$S$-acyclic` iff `¬ TransGen D.Adj s s` for all
   `s ∈ S`).
2. **Arc deletion (`T - F`), simultaneous arc-set reversal (`T ⊛ F`), and `Subset-FAST` /
   `Subset-FAST-Rev` problem carriers**:
   `revArcSet`, `deleteArcs`, `reverseArcs`, tournament preservation `isTournament_reverseArcs`,
   single-arc bridge `reverseArcs_singleton_eq_reverseArc`, sequential/inverse reversal identities,
   `IsSFeedbackArcSet`, `IsSFeedbackArcSetRev`, minimum size `sfas`, and parameterized decision
   predicates `IsSubsetFASTYes` and `IsSubsetFASTRevYes` with integer budget `k : ℤ`.

## Main declarations

- `Papers.arxiv_2503_07208.pathArcSet`, `Papers.arxiv_2503_07208.cycleArcSet`,
  `Papers.arxiv_2503_07208.IsSPath`, `Papers.arxiv_2503_07208.IsSPathFromTo`,
  `Papers.arxiv_2503_07208.IsSCycle`, `Papers.arxiv_2503_07208.IsSTriangle`,
  `Papers.arxiv_2503_07208.IsSAcyclic`,
  `Papers.arxiv_2503_07208.isSAcyclic_iff_forall_not_transGen`
- `Papers.arxiv_2503_07208.revArcSet`, `Papers.arxiv_2503_07208.deleteArcs`,
  `Papers.arxiv_2503_07208.reverseArcs`, `Papers.arxiv_2503_07208.isTournament_reverseArcs`
- `Papers.arxiv_2503_07208.IsSFeedbackArcSet`,
  `Papers.arxiv_2503_07208.IsSFeedbackArcSetRev`, `Papers.arxiv_2503_07208.sfas`,
  `Papers.arxiv_2503_07208.IsSubsetFASTYes`, `Papers.arxiv_2503_07208.IsSubsetFASTRevYes`

## Source correspondence

- `main.tex` (`arXiv:2503.07208v1`, lines 330–467):
  Section 1 (`Subset-FAST` and `Subset-FAST-Rev` formulations) and Section 2 (Preliminaries).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_07208

open Finset Function Relation

/-! ### 1. Arc Sets of Paths and Cycles, $S$-Cycles, $S$-Triangles, and $S$-Acyclicity -/

section CoreDefs
variable {V : Type*}

/-- The set of directed arcs traversed along consecutive vertices of a list `P : List V`. -/
def pathArcSet : List V → Set (V × V)
  | [] => ∅
  | [_] => ∅
  | u :: v :: rest => insert (u, v) (pathArcSet (v :: rest))

@[simp] theorem pathArcSet_nil : pathArcSet ([] : List V) = ∅ := rfl
@[simp] theorem pathArcSet_singleton (u : V) : pathArcSet [u] = ∅ := rfl
@[simp] theorem pathArcSet_cons_cons (u v : V) (rest : List V) :
    pathArcSet (u :: v :: rest) = insert (u, v) (pathArcSet (v :: rest)) := rfl

/-- `P.IsChain D.Adj` holds if and only if `pathArcSet P ⊆ D.arcSet`. -/
theorem isChain_iff_pathArcSet_subset {D : Digraph V} {P : List V} :
    P.IsChain D.Adj ↔ pathArcSet P ⊆ D.arcSet := by
  induction P with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v tail =>
      simp only [List.isChain_cons_cons, pathArcSet_cons_cons, Set.insert_subset_iff, ih]
      rfl

/-- `pathArcSet P` is finite for every list `P`. -/
theorem finite_pathArcSet (P : List V) : (pathArcSet P).Finite := by
  induction P with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v tail => exact ih.insert (u, v)

/-- Every endpoint of an arc in `pathArcSet P` belongs to `P`. -/
theorem mem_of_mem_pathArcSet {P : List V} {e : V × V} (he : e ∈ pathArcSet P) :
    e.1 ∈ P ∧ e.2 ∈ P := by
  induction P with
  | nil => simp at he
  | cons u rest ih =>
    cases rest with
    | nil => simp at he
    | cons v tail =>
      rcases Set.mem_insert_iff.mp he with rfl | hmem
      · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem u (List.mem_cons_self ..)⟩
      · obtain ⟨h1, h2⟩ := ih hmem
        exact ⟨List.mem_cons_of_mem u h1, List.mem_cons_of_mem u h2⟩

/-- Appending a single vertex `[z]` to a nonempty list `xs` adds `(xs.getLast, z)` to
`pathArcSet xs`. -/
theorem pathArcSet_append_singleton {xs : List V} (hne : xs ≠ []) (z : V) :
    pathArcSet (xs ++ [z]) = insert (xs.getLast hne, z) (pathArcSet xs) := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xtail ih =>
    cases xtail with
    | nil => simp
    | cons y ytail =>
      have hne' : y :: ytail ≠ [] := List.cons_ne_nil y ytail
      change insert (x, y) (pathArcSet ((y :: ytail) ++ [z])) =
        insert ((x :: y :: ytail).getLast hne, z) (insert (x, y) (pathArcSet (y :: ytail)))
      rw [ih hne', List.getLast_cons hne']
      ext p; simp only [Set.mem_insert_iff]; tauto

/-- The set of directed arcs `A(C)` of a closed vertex list `C : List V`, consisting of
`pathArcSet C` together with the closing arc `(C.getLast, C.head)` when `C ≠ []`. -/
def cycleArcSet : List V → Set (V × V)
  | [] => ∅
  | u :: rest => insert ((u :: rest).getLast (List.cons_ne_nil u rest), u) (pathArcSet (u :: rest))

@[simp] theorem cycleArcSet_nil : cycleArcSet ([] : List V) = ∅ := rfl

theorem cycleArcSet_of_ne_nil {C : List V} (hC : C ≠ []) :
    cycleArcSet C = insert (C.getLast hC, C.head hC) (pathArcSet C) := by
  cases C with
  | nil => exact absurd rfl hC
  | cons u rest => rfl

/-- Rotating any list preserves `cycleArcSet`. -/
@[simp] theorem cycleArcSet_rotate (L : List V) (m : ℕ) :
    cycleArcSet (L.rotate m) = cycleArcSet L := by
  have hrot1 : ∀ xs : List V, cycleArcSet (xs.rotate 1) = cycleArcSet xs := by
    intro xs
    cases xs with
    | nil => simp
    | cons a t =>
      cases t with
      | nil => simp
      | cons b ts =>
        have hrot_eq : (a :: b :: ts).rotate 1 = (b :: ts) ++ [a] := by
          simp [List.rotate_cons_succ]
        rw [hrot_eq, cycleArcSet_of_ne_nil (by simp), cycleArcSet_of_ne_nil (by simp),
          pathArcSet_append_singleton (List.cons_ne_nil b ts) a]
        simp only [List.getLast_append_singleton,
          List.head_append_of_ne_nil (List.cons_ne_nil b ts),
          List.head_cons, List.getLast_cons (List.cons_ne_nil b ts), pathArcSet_cons_cons]
        ext p; simp only [Set.mem_insert_iff]; tauto
  induction m with
  | zero => simp
  | succ m ih => rw [← List.rotate_rotate, hrot1, ih]

/-- `cycleArcSet C` is finite for every list `C`. -/
theorem finite_cycleArcSet (C : List V) : (cycleArcSet C).Finite := by
  cases C with
  | nil => simp
  | cons u rest => exact (finite_pathArcSet (u :: rest)).insert _

/-- A nonempty duplicate-free list `C` is a directed cycle in `D` iff `cycleArcSet C ⊆ D.arcSet`. -/
theorem isDirectedCycle_iff_cycleArcSet_subset {D : Digraph V} {C : List V} :
    D.IsDirectedCycle C ↔ C ≠ [] ∧ C.Nodup ∧ cycleArcSet C ⊆ D.arcSet := by
  rw [Digraph.isDirectedCycle_iff]
  refine ⟨fun ⟨hne, hnd, hch, hlast⟩ ↦ ⟨hne, hnd, ?_⟩, fun ⟨hne, hnd, hsub⟩ ↦ ⟨hne, hnd, ?_, ?_⟩⟩
  · rw [cycleArcSet_of_ne_nil hne, Set.insert_subset_iff, ← isChain_iff_pathArcSet_subset]
    exact ⟨hlast, hch⟩
  · rw [cycleArcSet_of_ne_nil hne, Set.insert_subset_iff, ← isChain_iff_pathArcSet_subset] at hsub
    exact hsub.2
  · rw [cycleArcSet_of_ne_nil hne, Set.insert_subset_iff] at hsub
    exact hsub.1

/-- Every endpoint of an arc in `cycleArcSet C` belongs to `C`. -/
theorem mem_of_mem_cycleArcSet {C : List V} {e : V × V} (he : e ∈ cycleArcSet C) :
    e.1 ∈ C ∧ e.2 ∈ C := by
  cases C with
  | nil => simp at he
  | cons u rest =>
    rcases Set.mem_insert_iff.mp he with rfl | hmem
    · exact ⟨List.getLast_mem (List.cons_ne_nil u rest), List.mem_cons_self ..⟩
    · exact mem_of_mem_pathArcSet hmem

/-- A list `P` is an `$S$-path` in `D` (`main.tex:428`) if `P` is a directed path in `D` containing
at least one vertex of `S`. -/
def IsSPath (D : Digraph V) (S : Set V) (P : List V) : Prop :=
  D.IsDirectedPath P ∧ ∃ s ∈ S, s ∈ P

lemma isSPath_def (D : Digraph V) (S : Set V) (P : List V) :
    IsSPath D S P = (D.IsDirectedPath P ∧ ∃ s ∈ S, s ∈ P) := rfl

@[simp, grind =] theorem isSPath_iff {D : Digraph V} {S : Set V} {P : List V} :
    IsSPath D S P ↔ D.IsDirectedPath P ∧ ∃ s ∈ S, s ∈ P := .rfl

/-- An `$S$-path` from `u` to `v` in `D` is a directed path from `u` to `v` containing at least one
vertex of `S`. -/
def IsSPathFromTo (D : Digraph V) (S : Set V) (P : List V) (u v : V) : Prop :=
  D.IsDirectedPathFromTo P u v ∧ ∃ s ∈ S, s ∈ P

lemma isSPathFromTo_def (D : Digraph V) (S : Set V) (P : List V) (u v : V) :
    IsSPathFromTo D S P u v = (D.IsDirectedPathFromTo P u v ∧ ∃ s ∈ S, s ∈ P) := rfl

@[simp, grind =] theorem isSPathFromTo_iff {D : Digraph V} {S : Set V} {P : List V} {u v : V} :
    IsSPathFromTo D S P u v ↔ D.IsDirectedPathFromTo P u v ∧ ∃ s ∈ S, s ∈ P := .rfl

/-- A list `C` is an `$S$-cycle` in `D` (`main.tex:428`) if `C` is a directed cycle in `D`
containing at least one vertex of `S`. -/
def IsSCycle (D : Digraph V) (S : Set V) (C : List V) : Prop :=
  D.IsDirectedCycle C ∧ ∃ s ∈ S, s ∈ C

lemma isSCycle_def (D : Digraph V) (S : Set V) (C : List V) :
    IsSCycle D S C = (D.IsDirectedCycle C ∧ ∃ s ∈ S, s ∈ C) := rfl

@[simp, grind =] theorem isSCycle_iff {D : Digraph V} {S : Set V} {C : List V} :
    IsSCycle D S C ↔ D.IsDirectedCycle C ∧ ∃ s ∈ S, s ∈ C := .rfl

/-- Rotating an `$S$-cycle` preserves `IsSCycle`. -/
theorem IsSCycle.rotate {D : Digraph V} {S : Set V} {C : List V} (hC : IsSCycle D S C) (k : ℕ) :
    IsSCycle D S (C.rotate k) := by
  obtain ⟨hcyc, s, hsS, hsC⟩ := hC
  exact ⟨hcyc.rotate k, s, hsS, List.mem_rotate.mpr hsC⟩

/-- A vertex set `Δ : Set V` is an `$S$-triangle` in `D` (`main.tex:428`) if `Δ` is a cyclic
triangle in `D` intersecting `S`. -/
def IsSTriangle (D : Digraph V) (S : Set V) (Δ : Set V) : Prop :=
  D.IsCyclicTriangle Δ ∧ (Δ ∩ S).Nonempty

lemma isSTriangle_def (D : Digraph V) (S : Set V) (Δ : Set V) :
    IsSTriangle D S Δ = (D.IsCyclicTriangle Δ ∧ (Δ ∩ S).Nonempty) := rfl

@[simp, grind =] theorem isSTriangle_iff {D : Digraph V} {S : Set V} {Δ : Set V} :
    IsSTriangle D S Δ ↔ D.IsCyclicTriangle Δ ∧ (Δ ∩ S).Nonempty := .rfl

/-- A digraph `D` is `$S$-acyclic` (`main.tex:428`) if `D` contains no directed `$S$-cycle`. -/
def IsSAcyclic (D : Digraph V) (S : Set V) : Prop :=
  ¬ ∃ C : List V, IsSCycle D S C

lemma isSAcyclic_def (D : Digraph V) (S : Set V) :
    IsSAcyclic D S = ¬ ∃ C : List V, IsSCycle D S C := rfl

@[grind =] theorem isSAcyclic_iff {D : Digraph V} {S : Set V} :
    IsSAcyclic D S ↔ ¬ ∃ C : List V, IsSCycle D S C := .rfl

theorem IsSAcyclic.anti_digraph {D₁ D₂ : Digraph V} {S : Set V} (hle : D₁ ≤ D₂)
    (h : IsSAcyclic D₂ S) : IsSAcyclic D₁ S :=
  fun ⟨C, hC, hs⟩ ↦ h ⟨C, hC.mono hle, hs⟩

theorem IsSAcyclic.anti_set {D : Digraph V} {S₁ S₂ : Set V} (hsub : S₁ ⊆ S₂)
    (h : IsSAcyclic D S₂) : IsSAcyclic D S₁ :=
  fun ⟨C, hC, s, hs₁, hsC⟩ ↦ h ⟨C, hC, s, hsub hs₁, hsC⟩

@[simp] theorem isSAcyclic_empty (D : Digraph V) : IsSAcyclic D ∅ := by
  simp [IsSAcyclic]

@[simp] theorem isSAcyclic_bot (S : Set V) : IsSAcyclic (⊥ : Digraph V) S := by
  rintro ⟨C, hC, -⟩
  exact hC.adj_getLast_head

/-- Every `ReflTransGen D.Adj u v` witness can be simplified to a duplicate-free directed path from
`u` to `v`. -/
theorem exists_isDirectedPathFromTo_of_reflTransGen {D : Digraph V} {u v : V}
    (h : ReflTransGen D.Adj u v) : ∃ P : List V, D.IsDirectedPathFromTo P u v := by
  classical
  induction h with
  | refl =>
    exact ⟨[u], Digraph.isDirectedPath_singleton D u, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨P, hP, hhead, hlast⟩ := ih
    by_cases hc : c ∈ P
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      let Q := P.take (i + 1)
      have hQpath : D.IsDirectedPath Q := hP.take (Nat.succ_pos i)
      have hQhead : Q.head? = some u := by
        cases P with
        | nil => simp at hhead
        | cons x xs => simpa [Q] using hhead
      have hQlen : Q.length = i + 1 := by simp only [Q, List.length_take]; omega
      have hQlast : Q.getLast? = some P[i] := by
        rw [List.getLast?_eq_some_getLast hQpath.ne_nil, Option.some.injEq]
        rw [List.getLast_eq_getElem]
        simp only [Q, List.getElem_take, hQlen, Nat.add_sub_cancel]
      exact ⟨Q, hQpath, hQhead, hQlast⟩
    · have hne : P ++ [c] ≠ [] := by simp
      have hnd : (P ++ [c]).Nodup :=
        List.nodup_append.mpr ⟨hP.nodup, List.nodup_singleton c,
          fun x hx y hy hxy ↦ hc ((List.mem_singleton.mp hy ▸ hxy) ▸ hx)⟩
      have hch : (P ++ [c]).IsChain D.Adj := by
        rw [List.isChain_append]
        refine ⟨hP.isChain, List.isChain_singleton c, fun x hx y hy ↦ ?_⟩
        have hx' : b = x := by simpa [hlast] using hx
        have hy' : c = y := by simpa using hy
        exact hx' ▸ hy' ▸ hbc
      exact ⟨P ++ [c], ⟨hne, hnd, hch⟩,
        by rw [List.head?_append_of_ne_nil _ hP.ne_nil, hhead], by simp⟩

/-- Along any nonempty `L.IsChain D.Adj`, the head reaches every member `w ∈ L` and `w` reaches the
last entry via `ReflTransGen D.Adj`. -/
theorem reflTransGen_of_isChain_mem {D : Digraph V} {L : List V} (hne : L ≠ [])
    (hch : L.IsChain D.Adj) {w : V} (hw : w ∈ L) :
    ReflTransGen D.Adj (L.head hne) w ∧ ReflTransGen D.Adj w (L.getLast hne) := by
  induction L generalizing w with
  | nil => exact absurd rfl hne
  | cons a tail ih =>
    cases tail with
    | nil =>
      have hw' : w = a := List.mem_singleton.mp hw
      subst hw'; exact ⟨.refl, .refl⟩
    | cons b rest =>
      rw [List.isChain_cons_cons] at hch
      rcases List.mem_cons.mp hw with rfl | hw_tail
      · obtain ⟨_, h2⟩ := ih (List.cons_ne_nil b rest) hch.2 (List.mem_cons_self ..)
        exact ⟨.refl, .head hch.1 h2⟩
      · obtain ⟨h1, h2⟩ := ih (List.cons_ne_nil b rest) hch.2 hw_tail
        exact ⟨.head hch.1 h1, h2⟩

/-- Rotating a list `C` by `List.idxOf v C` places `v ∈ C` at the head. -/
theorem head_rotate_idxOf [DecidableEq V] {C : List V} {v : V} (hv : v ∈ C)
    (hne : C.rotate (C.idxOf v) ≠ []) :
    (C.rotate (C.idxOf v)).head hne = v := by
  have hk : C.idxOf v < C.length := List.idxOf_lt_length_of_mem hv
  rw [List.head_eq_getElem_zero]
  simp [List.getElem_rotate, Nat.mod_eq_of_lt hk]

/-- Every vertex `v` of a directed cycle `C` in `D` satisfies `TransGen D.Adj v v`. -/
theorem IsSCycle.transGen_of_mem {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {v : V} (hv : v ∈ C) : TransGen D.Adj v v := by
  classical
  let R := C.rotate (C.idxOf v)
  have hR : D.IsDirectedCycle R := hC.rotate (C.idxOf v)
  have hhead : R.head hR.ne_nil = v := head_rotate_idxOf hv hR.ne_nil
  have hvR : v ∈ R := hhead ▸ List.head_mem hR.ne_nil
  obtain ⟨_, h2⟩ := reflTransGen_of_isChain_mem hR.ne_nil hR.isChain hvR
  exact TransGen.tail' h2 (hhead ▸ hR.adj_getLast_head)

/-- A vertex `s` belongs to a directed cycle in `D` if and only if `TransGen D.Adj s s`. -/
theorem exists_isDirectedCycle_mem_iff_transGen {D : Digraph V} {s : V} :
    (∃ C : List V, D.IsDirectedCycle C ∧ s ∈ C) ↔ TransGen D.Adj s s := by
  refine ⟨fun ⟨C, hC, hs⟩ ↦ IsSCycle.transGen_of_mem hC hs, fun htr ↦ ?_⟩
  rcases TransGen.head'_iff.mp htr with ⟨u, hsu, hus⟩
  obtain ⟨P, hP, hhead, hlast⟩ := exists_isDirectedPathFromTo_of_reflTransGen hus
  refine ⟨P, ⟨hP.ne_nil, hP.nodup, hP.isChain, ?_⟩, ?_⟩
  · have hu : P.head hP.ne_nil = u :=
      Option.some.inj ((List.head?_eq_some_head hP.ne_nil).symm.trans hhead)
    have hs : P.getLast hP.ne_nil = s :=
      Option.some.inj ((List.getLast?_eq_some_getLast hP.ne_nil).symm.trans hlast)
    rw [hs, hu]; exact hsu
  · have hs : P.getLast hP.ne_nil = s :=
      Option.some.inj ((List.getLast?_eq_some_getLast hP.ne_nil).symm.trans hlast)
    exact hs ▸ List.getLast_mem hP.ne_nil

/-- Reachability characterization of `IsSAcyclic`: `D` is `$S$-acyclic` if and only if no vertex
`s ∈ S` reaches itself in one or more directed steps. -/
theorem isSAcyclic_iff_forall_not_transGen {D : Digraph V} {S : Set V} :
    IsSAcyclic D S ↔ ∀ s ∈ S, ¬ TransGen D.Adj s s := by
  constructor
  · intro h s hs htr
    obtain ⟨C, hC, hsC⟩ := exists_isDirectedCycle_mem_iff_transGen.mpr htr
    exact h ⟨C, hC, s, hs, hsC⟩
  · rintro h ⟨C, hC, s, hs, hsC⟩
    exact h s hs (IsSCycle.transGen_of_mem hC hsC)

/-- At `S = Set.univ`, `$S$-acyclicity` coincides with `Digraph.IsAcyclic`. -/
@[simp] theorem isSAcyclic_univ_iff {D : Digraph V} :
    IsSAcyclic D Set.univ ↔ D.IsAcyclic := by
  rw [isSAcyclic_iff_forall_not_transGen, Digraph.isAcyclic_iff]
  simp

/-- Every `$S$-triangle` `Δ` in `D` yields an `$S$-cycle` `[u, v, w]` of length `3`. -/
theorem IsSTriangle.exists_isSCycle {D : Digraph V} {S Δ : Set V} (hΔ : IsSTriangle D S Δ) :
    ∃ C : List V, IsSCycle D S C ∧ C.length = 3 ∧ ∀ v, v ∈ C ↔ v ∈ Δ := by
  obtain ⟨⟨u, v, w, huv, hvw, huw, rfl, h1, h2, h3⟩, x, hxΔ, hxS⟩ := hΔ
  have hC : D.IsDirectedCycle [u, v, w] := by
    refine ⟨by simp, ?_, ?_, h3⟩
    · simp [huv, huw, hvw]
    · simp [h1, h2]
  exact ⟨[u, v, w], ⟨hC, x, hxS, by simpa using hxΔ⟩, rfl, fun z ↦ by simp⟩

end CoreDefs

/-! ### 2. Arc Deletion, Arc-Set Reversal (`circledast`), and Subset-FAST Formulations -/

section ProblemFormulation
variable {V : Type*}

/-- Reversed arc set `rev(F) = {(u, v) | (v, u) ∈ F}` (`main.tex:431`). -/
def revArcSet (F : Set (V × V)) : Set (V × V) :=
  Prod.swap ⁻¹' F

lemma revArcSet_def (F : Set (V × V)) : revArcSet F = Prod.swap ⁻¹' F := rfl

@[simp, grind =] theorem mem_revArcSet_iff {F : Set (V × V)} {p : V × V} :
    p ∈ revArcSet F ↔ (p.2, p.1) ∈ F := .rfl

@[simp] theorem revArcSet_revArcSet (F : Set (V × V)) : revArcSet (revArcSet F) = F := rfl
@[simp] theorem revArcSet_empty : revArcSet (∅ : Set (V × V)) = ∅ := rfl

theorem revArcSet_eq_image_swap (F : Set (V × V)) : revArcSet F = Prod.swap '' F := by
  ext ⟨u, v⟩
  simp only [mem_revArcSet_iff, Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨v, u, h, rfl, rfl⟩, fun ⟨a, b, hab, ha, hb⟩ ↦ ha ▸ hb ▸ hab⟩

theorem Finite.revArcSet {F : Set (V × V)} (hF : F.Finite) : (revArcSet F).Finite := by
  rw [revArcSet_eq_image_swap]
  exact hF.image Prod.swap

@[simp] theorem ncard_revArcSet (F : Set (V × V)) : (revArcSet F).ncard = F.ncard := by
  rw [revArcSet_eq_image_swap, Set.ncard_image_of_injective F Prod.swap_injective]

/-- Arc deletion `D - F` (`main.tex:425`), removing all directed arcs in `F`. -/
def deleteArcs (D : Digraph V) (F : Set (V × V)) : Digraph V :=
  D \ Digraph.ofArcSet F

lemma deleteArcs_def (D : Digraph V) (F : Set (V × V)) :
    deleteArcs D F = D \ Digraph.ofArcSet F := rfl

@[simp, grind =] theorem deleteArcs_adj (D : Digraph V) (F : Set (V × V)) (u v : V) :
    (deleteArcs D F).Adj u v ↔ D.Adj u v ∧ (u, v) ∉ F := .rfl

@[simp] theorem deleteArcs_empty (D : Digraph V) : deleteArcs D ∅ = D := by
  ext; simp

theorem deleteArcs_le (D : Digraph V) (F : Set (V × V)) : deleteArcs D F ≤ D := sdiff_le

/-- Simultaneous arc-set reversal `D ⊛ F` (`main.tex:430-431`), with arc set
`(A(D) ∪ rev(F)) \ F`. -/
def reverseArcs (D : Digraph V) (F : Set (V × V)) : Digraph V :=
  (D ⊔ Digraph.ofArcSet (revArcSet F)) \ Digraph.ofArcSet F

lemma reverseArcs_def (D : Digraph V) (F : Set (V × V)) :
    reverseArcs D F = (D ⊔ Digraph.ofArcSet (revArcSet F)) \ Digraph.ofArcSet F := rfl

@[simp, grind =] theorem reverseArcs_adj (D : Digraph V) (F : Set (V × V)) (u v : V) :
    (reverseArcs D F).Adj u v ↔ (D.Adj u v ∨ (v, u) ∈ F) ∧ (u, v) ∉ F := .rfl

@[simp] theorem reverseArcs_empty (D : Digraph V) : reverseArcs D ∅ = D := by
  ext; simp

theorem deleteArcs_le_reverseArcs (D : Digraph V) (F : Set (V × V)) :
    deleteArcs D F ≤ reverseArcs D F :=
  fun _ _ ⟨hadj, hnot⟩ ↦ ⟨.inl hadj, hnot⟩

/-- On an oriented (asymmetric) digraph `D` with `F ⊆ D.arcSet`, `F` and `revArcSet F` are
disjoint. -/
theorem disjoint_revArcSet_of_isOriented {D : Digraph V} (hD : D.IsOriented)
    {F : Set (V × V)} (hF : F ⊆ D.arcSet) : Disjoint F (revArcSet F) :=
  Set.disjoint_left.mpr fun _ huv hvu ↦ hD.not_adj_symm (hF huv) (hF hvu)

/-- Reversing any subset `F ⊆ T.arcSet` of arcs in a tournament `T` yields a tournament. -/
theorem isTournament_reverseArcs {T : Digraph V} (hT : T.IsTournament)
    {F : Set (V × V)} (hF : F ⊆ T.arcSet) : (reverseArcs T F).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun u hu ↦ ?_, fun u v hne ↦ ?_⟩
  · simp only [reverseArcs_adj] at hu
    rcases hu.1 with huT | huF
    · exact hT.isLoopless u huT
    · exact hT.isLoopless u (hF huF)
  · simp only [reverseArcs_adj]
    have hdich := hT.adj_iff_not_adj hne
    have hnotboth : ¬ ((u, v) ∈ F ∧ (v, u) ∈ F) :=
      fun ⟨h1, h2⟩ ↦ hT.isOriented.not_adj_symm (hF h1) (hF h2)
    constructor
    · rintro ⟨hadj | hvuF, huvF⟩ ⟨hadj' | huvF', hvuF'⟩
      · exact (hdich.mp hadj) hadj'
      · exact huvF huvF'
      · exact hvuF' hvuF
      · exact huvF huvF'
    · intro hn
      by_cases huvT : T.Adj u v
      · by_cases huvF : (u, v) ∈ F
        · exfalso
          exact hn ⟨.inr huvF, fun hvuF ↦ hnotboth ⟨huvF, hvuF⟩⟩
        · exact ⟨.inl huvT, huvF⟩
      · have hvuT : T.Adj v u := (hT.adj_or_adj hne).resolve_left huvT
        by_cases hvuF : (v, u) ∈ F
        · exact ⟨.inr hvuF, fun huvF ↦ hnotboth ⟨huvF, hvuF⟩⟩
        · exfalso
          exact hn ⟨.inl hvuT, hvuF⟩

/-- Reversing a single present arc `(u, v) ∈ D.arcSet` of an oriented digraph `D` agrees with
`Digraph.reverseArc D u v`. -/
theorem reverseArcs_singleton_eq_reverseArc {D : Digraph V} (hD : D.IsOriented)
    {u v : V} (huv : D.Adj u v) : reverseArcs D {(u, v)} = D.reverseArc u v := by
  have hne : u ≠ v := hD.isLoopless.ne_of_adj huv
  have hnvu : ¬ D.Adj v u := hD.not_adj_symm huv
  ext x y
  simp only [reverseArcs_adj, Set.mem_singleton_iff, Prod.mk.injEq, Digraph.reverseArc_adj]
  by_cases hxy : x = u ∧ y = v
  · rcases hxy with ⟨rfl, rfl⟩; simp [hnvu, hne]
  · by_cases hyx : x = v ∧ y = u
    · rcases hyx with ⟨rfl, rfl⟩; simp [huv, hne.symm]
    · have h1 : ¬ (y = u ∧ x = v) := fun ⟨h, h'⟩ ↦ hyx ⟨h', h⟩
      simp [hxy, hyx, h1]

/-- Sequential reversal of a disjoint arc set: if `D.IsOriented`, `E ⊆ D.arcSet`, and
`F ⊆ (reverseArcs D E).arcSet` with `Disjoint (revArcSet E) F`, then reversing `E` then `F` equals
reversing `E ∪ F`. -/
theorem reverseArcs_reverseArcs_of_disjoint {D : Digraph V} (hD : D.IsOriented)
    {E F : Set (V × V)} (hE : E ⊆ D.arcSet) (hF : F ⊆ (reverseArcs D E).arcSet)
    (hdisj : Disjoint (revArcSet E) F) :
    reverseArcs (reverseArcs D E) F = reverseArcs D (E ∪ F) := by
  have hFD : F ⊆ D.arcSet := by
    intro ⟨u, v⟩ huv
    have h1 := hF huv
    simp only [Digraph.mem_arcSet_iff, reverseArcs_adj] at h1
    exact h1.1.resolve_right fun hvuE ↦ Set.disjoint_left.mp hdisj hvuE huv
  have hnot_symm : ∀ u v, ¬ ((u, v) ∈ E ∪ F ∧ (v, u) ∈ E ∪ F) := by
    rintro u v ⟨h1, h2⟩
    have hu : D.Adj u v := h1.elim (fun h ↦ hE h) (fun h ↦ hFD h)
    have hv : D.Adj v u := h2.elim (fun h ↦ hE h) (fun h ↦ hFD h)
    exact hD.not_adj_symm hu hv
  ext u v
  simp only [reverseArcs_adj, Set.mem_union]
  constructor
  · rintro ⟨⟨hadj | hvuE, huvE⟩ | hvuF, huvF⟩
    · exact ⟨.inl hadj, fun h ↦ h.elim huvE huvF⟩
    · exact ⟨.inr (.inl hvuE), fun h ↦ hnot_symm u v ⟨h, .inl hvuE⟩⟩
    · exact ⟨.inr (.inr hvuF), fun h ↦ hnot_symm u v ⟨h, .inr hvuF⟩⟩
  · rintro ⟨hadj | (hvuE | hvuF), hnEF⟩
    · exact ⟨.inl ⟨.inl hadj, fun h ↦ hnEF (.inl h)⟩, fun h ↦ hnEF (.inr h)⟩
    · exact ⟨.inl ⟨.inr hvuE, fun h ↦ hnEF (.inl h)⟩, fun h ↦ hnEF (.inr h)⟩
    · exact ⟨.inr hvuF, fun h ↦ hnEF (.inr h)⟩

/-- Reversing `F ⊆ D.arcSet` and then reversing `revArcSet F` recovers `D` on any oriented digraph
`D`. -/
theorem reverseArcs_revArcSet_cancel {D : Digraph V} (hD : D.IsOriented)
    {F : Set (V × V)} (hF : F ⊆ D.arcSet) :
    reverseArcs (reverseArcs D F) (revArcSet F) = D := by
  ext u v
  simp only [reverseArcs_adj, mem_revArcSet_iff]
  constructor
  · rintro ⟨⟨hadj | hvuF, _⟩ | huvF, hnvuF⟩
    · exact hadj
    · exact absurd hvuF hnvuF
    · exact hF huvF
  · intro hadj
    have hnvuF : (v, u) ∉ F := fun hvuF ↦ hD.not_adj_symm hadj (hF hvuF)
    by_cases huvF : (u, v) ∈ F
    · exact ⟨.inr huvF, hnvuF⟩
    · exact ⟨.inl ⟨.inl hadj, huvF⟩, hnvuF⟩

/-- An arc set `F` is an `$S$-feedback arc set` of `D` under deletion (`main.tex:330, 428`) if
`F ⊆ D.arcSet` and `D - F` is `$S$-acyclic`. -/
def IsSFeedbackArcSet (D : Digraph V) (S : Set V) (F : Set (V × V)) : Prop :=
  F ⊆ D.arcSet ∧ IsSAcyclic (deleteArcs D F) S

lemma isSFeedbackArcSet_def (D : Digraph V) (S : Set V) (F : Set (V × V)) :
    IsSFeedbackArcSet D S F = (F ⊆ D.arcSet ∧ IsSAcyclic (deleteArcs D F) S) := rfl

@[simp, grind =] theorem isSFeedbackArcSet_iff {D : Digraph V} {S : Set V} {F : Set (V × V)} :
    IsSFeedbackArcSet D S F ↔ F ⊆ D.arcSet ∧ IsSAcyclic (deleteArcs D F) S := .rfl

/-- Deleting all arcs of `D` always yields an `$S$-feedback arc set`. -/
theorem isSFeedbackArcSet_arcSet (D : Digraph V) (S : Set V) :
    IsSFeedbackArcSet D S D.arcSet := by
  refine ⟨Set.Subset.rfl, ?_⟩
  have hbot : deleteArcs D D.arcSet = ⊥ := by ext u v; simp [Digraph.mem_arcSet_iff]
  rw [hbot]; exact isSAcyclic_bot S

/-- An arc set `F` is a reversal `$S$-feedback arc set` (`Subset-FAST-Rev` solution,
`main.tex:357, 479`) if `F ⊆ D.arcSet` and `D ⊛ F` is `$S$-acyclic`. -/
def IsSFeedbackArcSetRev (D : Digraph V) (S : Set V) (F : Set (V × V)) : Prop :=
  F ⊆ D.arcSet ∧ IsSAcyclic (reverseArcs D F) S

lemma isSFeedbackArcSetRev_def (D : Digraph V) (S : Set V) (F : Set (V × V)) :
    IsSFeedbackArcSetRev D S F = (F ⊆ D.arcSet ∧ IsSAcyclic (reverseArcs D F) S) := rfl

@[simp, grind =] theorem isSFeedbackArcSetRev_iff {D : Digraph V} {S : Set V} {F : Set (V × V)} :
    IsSFeedbackArcSetRev D S F ↔ F ⊆ D.arcSet ∧ IsSAcyclic (reverseArcs D F) S := .rfl

/-- Every reversal solution is automatically a deletion solution, since `D - F ≤ D ⊛ F`. -/
theorem IsSFeedbackArcSetRev.to_isSFeedbackArcSet {D : Digraph V} {S : Set V} {F : Set (V × V)}
    (hF : IsSFeedbackArcSetRev D S F) : IsSFeedbackArcSet D S F :=
  ⟨hF.1, hF.2.anti_digraph (deleteArcs_le_reverseArcs D F)⟩

/-- Parameterized decision predicate for `Subset-FAST` (`main.tex:330`) with integer budget
`k : ℤ`. -/
def IsSubsetFASTYes (T : Digraph V) (S : Set V) (k : ℤ) : Prop :=
  ∃ F : Set (V × V), F.Finite ∧ (F.ncard : ℤ) ≤ k ∧ IsSFeedbackArcSet T S F

lemma isSubsetFASTYes_def (T : Digraph V) (S : Set V) (k : ℤ) :
    IsSubsetFASTYes T S k =
      ∃ F : Set (V × V), F.Finite ∧ (F.ncard : ℤ) ≤ k ∧ IsSFeedbackArcSet T S F := rfl

@[simp, grind =] theorem isSubsetFASTYes_iff {T : Digraph V} {S : Set V} {k : ℤ} :
    IsSubsetFASTYes T S k ↔
      ∃ F : Set (V × V), F.Finite ∧ (F.ncard : ℤ) ≤ k ∧ IsSFeedbackArcSet T S F := .rfl

/-- Parameterized decision predicate for `Subset-FAST-Rev` (`main.tex:357, 479`) with integer
budget `k : ℤ`. -/
def IsSubsetFASTRevYes (T : Digraph V) (S : Set V) (k : ℤ) : Prop :=
  ∃ F : Set (V × V), F.Finite ∧ (F.ncard : ℤ) ≤ k ∧ IsSFeedbackArcSetRev T S F

lemma isSubsetFASTRevYes_def (T : Digraph V) (S : Set V) (k : ℤ) :
    IsSubsetFASTRevYes T S k =
      ∃ F : Set (V × V), F.Finite ∧ (F.ncard : ℤ) ≤ k ∧ IsSFeedbackArcSetRev T S F := rfl

@[simp, grind =] theorem isSubsetFASTRevYes_iff {T : Digraph V} {S : Set V} {k : ℤ} :
    IsSubsetFASTRevYes T S k ↔
      ∃ F : Set (V × V), F.Finite ∧ (F.ncard : ℤ) ≤ k ∧ IsSFeedbackArcSetRev T S F := .rfl

theorem not_isSubsetFASTYes_of_neg {T : Digraph V} {S : Set V} {k : ℤ} (hk : k < 0) :
    ¬ IsSubsetFASTYes T S k := by
  rintro ⟨F, -, hcard, -⟩; omega

theorem not_isSubsetFASTRevYes_of_neg {T : Digraph V} {S : Set V} {k : ℤ} (hk : k < 0) :
    ¬ IsSubsetFASTRevYes T S k := by
  rintro ⟨F, -, hcard, -⟩; omega

/-- Size `Sfas(D, S)` of a minimum finite `$S$-feedback arc set` of a digraph `D`
(`main.tex:735-736`). -/
noncomputable def sfas (D : Digraph V) (S : Set V) : ℕ :=
  sInf {m : ℕ | ∃ F : Set (V × V), F.Finite ∧ F.ncard = m ∧ IsSFeedbackArcSet D S F}

lemma sfas_def (D : Digraph V) (S : Set V) :
    sfas D S =
      sInf {m : ℕ | ∃ F : Set (V × V), F.Finite ∧ F.ncard = m ∧ IsSFeedbackArcSet D S F} := rfl

theorem exists_isSFeedbackArcSet_ncard_eq_sfas [Finite V] (D : Digraph V) (S : Set V) :
    ∃ F : Set (V × V), F.ncard = sfas D S ∧ IsSFeedbackArcSet D S F := by
  have hne :
      {m : ℕ | ∃ F : Set (V × V), F.Finite ∧ F.ncard = m ∧ IsSFeedbackArcSet D S F}.Nonempty :=
    ⟨D.arcSet.ncard, D.arcSet, Set.toFinite _, rfl, isSFeedbackArcSet_arcSet D S⟩
  obtain ⟨F, -, hcard, hF⟩ := Nat.sInf_mem hne
  exact ⟨F, hcard, hF⟩

theorem sfas_le_of_isSFeedbackArcSet [Finite V] {D : Digraph V} {S : Set V} {F : Set (V × V)}
    (hF : IsSFeedbackArcSet D S F) : sfas D S ≤ F.ncard :=
  Nat.sInf_le ⟨F, Set.toFinite F, rfl, hF⟩

@[simp] theorem sfas_eq_zero_iff [Finite V] {D : Digraph V} {S : Set V} :
    sfas D S = 0 ↔ IsSAcyclic D S := by
  refine ⟨fun h0 ↦ ?_, fun hacyc ↦ Nat.eq_zero_of_le_zero ?_⟩
  · obtain ⟨F, hcard, -, hdel⟩ := exists_isSFeedbackArcSet_ncard_eq_sfas D S
    rw [h0, Set.ncard_eq_zero] at hcard
    subst hcard
    simpa using hdel
  · simpa using sfas_le_of_isSFeedbackArcSet (F := ∅) ⟨Set.empty_subset _, by simpa using hacyc⟩

theorem isSubsetFASTYes_iff_sfas_le [Finite V] {T : Digraph V} {S : Set V} {k : ℤ} :
    IsSubsetFASTYes T S k ↔ (sfas T S : ℤ) ≤ k := by
  refine ⟨fun ⟨F, _, hcard, hF⟩ ↦ ?_, fun hle ↦ ?_⟩
  · exact Int.le_trans (Int.ofNat_le.mpr (sfas_le_of_isSFeedbackArcSet hF)) hcard
  · obtain ⟨F, hcard, hF⟩ := exists_isSFeedbackArcSet_ncard_eq_sfas T S
    exact ⟨F, Set.toFinite F, by omega, hF⟩

end ProblemFormulation

end Papers.arxiv_2503_07208
