module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis J. Diaz-Diaz, Isaías F.
   de-la-Fuente-Jimenez, Teresa I. Hoekstra-Mendoza, Miguel E. Licona-Velázquez, Victoria
   Terrones-Segura, "Bikernels by monochromatic paths", arXiv:2503.11923 (v1),
   https://arxiv.org/abs/2503.11923. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Tournament

/-!
# Bicolored Digraphs, Monochromatic Paths, Bikernels, and Critical Vertices

This module formalizes the foundational definitions and first structural lemma from Section 1 of
*Bikernels by monochromatic paths* by Dennis J. Diaz-Diaz, Isaías F. de-la-Fuente-Jimenez,
Teresa I. Hoekstra-Mendoza, Miguel E. Licona-Velázquez, and Victoria Terrones-Segura
(`arXiv:2503.11923v1`):

1. **Bicolored digraphs and monochromatic paths**: `ArcColor` (colors `1` and `2`),
   `BicoloredDigraph V` built directly over canonical `Digraph V` color subdigraphs `arc1` and
   `arc2` (`IsProperlyBicolored` when `arc1 ⊓ arc2 = ⊥`), `IsBKColorable`, simple monochromatic
   directed paths (`IsMonochromaticPath`, `IsMonochromaticPathFromTo`), and the exact equivalence
   `exists_isMonochromaticPathFromTo_iff_transGen` between simple monochromatic `u`-`v` paths
   (`u ≠ v`) and `Relation.TransGen`.
2. **Bikernels by monochromatic paths**: `IsIndependentByMonochromaticPaths`,
   `IsAbsorbentColor1`, `IsDominantColor2`, `IsBikernel`, and `HasBikernel`.
3. **Colored degrees, 1-sinks, 2-sources, critical/supercritical vertices, and Lemma 1**:
   `outDegreeColor`, `inDegreeColor`, `outDegreeTotal`, `inDegreeTotal`, `degreeColor`,
   `IsSink`, `IsSource`, `IsOneSink`, `IsTwoSource`, `IsCritical`, `IsSupercritical`, and
   `IsBikernel.mem_of_isOneSink`, `IsBikernel.mem_of_isTwoSource`,
   `IsBikernel.mem_of_zero_degrees`, and `IsBikernel.mem_of_isCritical`.
4. **Nontrivial witnesses**: the 15-vertex grid digraph of Figure 1 admitting a 5-vertex
   bikernel (`fig1Digraph_isProperlyBicolored_and_isBikernel`), and the 5-vertex bicolored digraph
   of Figure 3 admitting a kernel by monochromatic paths
   (`noBikernelFig3Digraph_isKernelByMonochromaticPaths`) yet no bikernel
   (`noBikernelFig3Digraph_not_hasBikernel`).

## Main declarations

- `Papers.«arxiv-2503.11923».ArcColor`, `Papers.«arxiv-2503.11923».BicoloredDigraph`,
  `Papers.«arxiv-2503.11923».BicoloredDigraph.IsProperlyBicolored`,
  `Papers.«arxiv-2503.11923».BicoloredDigraph.ofColorFn`,
  `Papers.«arxiv-2503.11923».BicoloredDigraph.IsBKColorable`
- `Papers.«arxiv-2503.11923».BicoloredDigraph.IsMonochromaticPath`,
  `Papers.«arxiv-2503.11923».BicoloredDigraph.IsMonochromaticPathFromTo`,
  `Papers.«arxiv-2503.11923».BicoloredDigraph.exists_isMonochromaticPathFromTo_iff_transGen`
- `Papers.«arxiv-2503.11923».BicoloredDigraph.IsBikernel`,
  `Papers.«arxiv-2503.11923».BicoloredDigraph.HasBikernel`
- `Papers.«arxiv-2503.11923».BicoloredDigraph.IsOneSink`,
  `Papers.«arxiv-2503.11923».BicoloredDigraph.IsTwoSource`,
  `Papers.«arxiv-2503.11923».BicoloredDigraph.IsCritical`,
  `Papers.«arxiv-2503.11923».BicoloredDigraph.IsSupercritical`,
  `Papers.«arxiv-2503.11923».BicoloredDigraph.IsBikernel.mem_of_isOneSink`,
  `Papers.«arxiv-2503.11923».BicoloredDigraph.IsBikernel.mem_of_isTwoSource`,
  `Papers.«arxiv-2503.11923».BicoloredDigraph.IsBikernel.mem_of_isCritical`
- `Papers.«arxiv-2503.11923».fig1Digraph_isProperlyBicolored_and_isBikernel`,
  `Papers.«arxiv-2503.11923».noBikernelFig3Digraph_not_hasBikernel`

## Source correspondence

- Formalized version: `arXiv:2503.11923v1` (`main.tex`).
- Introduction (`\label{bikernel}`, lines 72–86): `ArcColor`, `BicoloredDigraph`,
  `IsMonochromaticPath`, `IsMonochromaticPathFromTo`, `IsBikernel`, `HasBikernel`.
- Figure 1 (`\label{1}`, lines 88–134): `fig1Digraph`, `fig1Bikernel`,
  `fig1Digraph_isProperlyBicolored_and_isBikernel`.
- Figure 3 (`\label{sinbikernel}`, lines 149–156): `noBikernelFig3Digraph`,
  `noBikernelFig3Digraph_isKernelByMonochromaticPaths`, `noBikernelFig3Digraph_not_hasBikernel`.
- Section 1, Definition 2 (lines 183–198): `outDegreeColor`, `inDegreeColor`, `outDegreeTotal`,
  `inDegreeTotal`, `degreeColor`.
- Section 1, Definition 3 & critical vertices (lines 202–204, 223): `IsSink`, `IsSource`,
  `IsOneSink`, `IsTwoSource`, `IsCritical`, `IsSupercritical`.
- Section 1, Lemma 1 (`\label{d}`, lines 207–221): `IsBikernel.mem_of_isOneSink`,
  `IsBikernel.mem_of_isTwoSource`, `IsBikernel.mem_of_outDegreeTotal_eq_zero`,
  `IsBikernel.mem_of_inDegreeTotal_eq_zero`, `IsBikernel.mem_of_degreeColor_eq_zero`,
  `IsBikernel.mem_of_isCritical`.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2503_11923

/-! ### 1. Arc Colors and Bicolored Digraphs -/

/-- The two arc colors (`1` and `2`) of a bicolored digraph. -/
inductive ArcColor : Type
  | one : ArcColor
  | two : ArcColor
  deriving DecidableEq, Repr

namespace ArcColor

/-- Swap between color `1` and color `2`. -/
def other : ArcColor → ArcColor
  | one => two
  | two => one

@[simp] theorem other_one : other one = two := by unfold other; rfl
@[simp] theorem other_two : other two = one := by unfold other; rfl
@[simp] theorem other_other (c : ArcColor) : c.other.other = c := by cases c <;> simp
theorem other_ne (c : ArcColor) : c.other ≠ c := by cases c <;> decide

instance instFintype : Fintype ArcColor where
  elems := {one, two}
  complete c := by cases c <;> simp

@[simp] theorem card_arcColor : Fintype.card ArcColor = 2 := rfl

end ArcColor

/-- A bicolored digraph on vertex type `V`, represented by its color-1 arc digraph `arc1` and
color-2 arc digraph `arc2` over canonical `Digraph V`. -/
@[ext] structure BicoloredDigraph (V : Type*) where
  /-- The spanning subdigraph of arcs colored with color `1`. -/
  arc1 : Digraph V
  /-- The spanning subdigraph of arcs colored with color `2`. -/
  arc2 : Digraph V

namespace BicoloredDigraph

section Core
variable {V : Type*}

/-- The subdigraph of arcs of color `c`. -/
def colorDigraph (G : BicoloredDigraph V) : ArcColor → Digraph V
  | .one => G.arc1
  | .two => G.arc2

@[simp] theorem colorDigraph_one (G : BicoloredDigraph V) : G.colorDigraph .one = G.arc1 := by
  unfold colorDigraph; rfl
@[simp] theorem colorDigraph_two (G : BicoloredDigraph V) : G.colorDigraph .two = G.arc2 := by
  unfold colorDigraph; rfl

/-- The underlying uncolored digraph `G.arc1 ⊔ G.arc2`. -/
def toDigraph (G : BicoloredDigraph V) : Digraph V := G.arc1 ⊔ G.arc2

lemma toDigraph_def (G : BicoloredDigraph V) : G.toDigraph = G.arc1 ⊔ G.arc2 := by
  unfold toDigraph; rfl

@[simp, grind =] theorem toDigraph_adj (G : BicoloredDigraph V) (u v : V) :
    G.toDigraph.Adj u v ↔ G.arc1.Adj u v ∨ G.arc2.Adj u v := by
  unfold toDigraph; rfl

/-- A bicolored digraph is properly bicolored if no ordered pair `(u, v)` is simultaneously an arc
of color `1` and an arc of color `2`. -/
def IsProperlyBicolored (G : BicoloredDigraph V) : Prop := G.arc1 ⊓ G.arc2 = ⊥

lemma isProperlyBicolored_def (G : BicoloredDigraph V) :
    G.IsProperlyBicolored = (G.arc1 ⊓ G.arc2 = ⊥) := by
  unfold IsProperlyBicolored; rfl

theorem isProperlyBicolored_iff (G : BicoloredDigraph V) :
    G.IsProperlyBicolored ↔ ∀ ⦃u v : V⦄, ¬ (G.arc1.Adj u v ∧ G.arc2.Adj u v) := by
  rw [isProperlyBicolored_def, Digraph.ext_iff, funext_iff]
  simp only [funext_iff, Digraph.inf_adj, Digraph.bot_adj, eq_iff_iff, iff_false]

/-- Construct a properly bicolored digraph from a base digraph `D` and an arc-coloring function
`c : V → V → ArcColor`. -/
def ofColorFn (D : Digraph V) (c : V → V → ArcColor) : BicoloredDigraph V where
  arc1 := { Adj := fun u v ↦ D.Adj u v ∧ c u v = .one }
  arc2 := { Adj := fun u v ↦ D.Adj u v ∧ c u v = .two }

@[simp] theorem ofColorFn_arc1_adj (D : Digraph V) (c : V → V → ArcColor) (u v : V) :
    (ofColorFn D c).arc1.Adj u v ↔ D.Adj u v ∧ c u v = .one := by
  unfold ofColorFn; rfl

@[simp] theorem ofColorFn_arc2_adj (D : Digraph V) (c : V → V → ArcColor) (u v : V) :
    (ofColorFn D c).arc2.Adj u v ↔ D.Adj u v ∧ c u v = .two := by
  unfold ofColorFn; rfl

@[simp] theorem ofColorFn_toDigraph (D : Digraph V) (c : V → V → ArcColor) :
    (ofColorFn D c).toDigraph = D := by
  ext u v
  simp only [toDigraph_adj, ofColorFn_arc1_adj, ofColorFn_arc2_adj]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h; cases hc : c u v with
    | one => exact .inl ⟨h, rfl⟩
    | two => exact .inr ⟨h, rfl⟩

theorem ofColorFn_isProperlyBicolored (D : Digraph V) (c : V → V → ArcColor) :
    (ofColorFn D c).IsProperlyBicolored := by
  rw [isProperlyBicolored_iff]
  rintro u v ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  rw [h1] at h2; cases h2

/-- Converse (arc-reversal) of a bicolored digraph. -/
def reverse (G : BicoloredDigraph V) : BicoloredDigraph V where
  arc1 := G.arc1.reverse
  arc2 := G.arc2.reverse

@[simp] theorem reverse_arc1 (G : BicoloredDigraph V) : G.reverse.arc1 = G.arc1.reverse := by
  unfold reverse; rfl
@[simp] theorem reverse_arc2 (G : BicoloredDigraph V) : G.reverse.arc2 = G.arc2.reverse := by
  unfold reverse; rfl
@[simp] theorem reverse_reverse (G : BicoloredDigraph V) : G.reverse.reverse = G := by
  ext <;> simp

end Core

/-! ### 2. Monochromatic Paths and Reachability -/

section MonochromaticPaths
variable {V : Type*}

/-- Any `D.Adj`-chain from `u` to `v` can be pruned to a duplicate-free simple directed path
`D.IsDirectedPathFromTo P u v`. -/
theorem exists_isDirectedPathFromTo_of_isChain {D : Digraph V} {L : List V} {u v : V}
    (hchain : L.IsChain D.Adj) (hhead : L.head? = some u) (hlast : L.getLast? = some v) :
    ∃ P : List V, D.IsDirectedPathFromTo P u v := by
  classical
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    have hne : L ≠ [] := by intro h0; simp [h0] at hhead
    by_cases hnodup : L.Nodup
    · exact ⟨L, ⟨hne, hnodup, hchain⟩, hhead, hlast⟩
    · rw [List.nodup_iff_getElem?_ne_getElem?] at hnodup
      push Not at hnodup
      obtain ⟨i, j, hij, hj, heq⟩ := hnodup
      have hi : i < L.length := lt_trans hij hj
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at heq
      have hval : L[i] = L[j] := Option.some.inj heq
      let L' := L.take (i + 1) ++ L.drop (j + 1)
      have hlen' : L'.length < n := by
        rw [← hlen]
        simp only [L', List.length_append, List.length_take, List.length_drop,
          Nat.min_eq_left (Nat.succ_le_of_lt hi)]
        omega
      have hhead' : L'.head? = some u := by
        have htake_ne : L.take (i + 1) ≠ [] := by simp [hne]
        rw [List.head?_append_of_ne_nil _ htake_ne, List.head?_take]
        simpa using hhead
      have hlast' : L'.getLast? = some v := by
        by_cases hdrop : L.drop (j + 1) = []
        · have hj_last : j + 1 = L.length := by
            have : L.length ≤ j + 1 := List.drop_eq_nil_iff.mp hdrop
            omega
          simp only [L', hdrop, List.append_nil]
          have htake_last : (L.take (i + 1)).getLast? = some L[i] := by
            rw [List.getLast?_take]
            simp [hi]
          have hL_last : L.getLast? = some L[j] := by
            rw [List.getLast?_eq_some_getLast hne]
            congr 1
            rw [List.getLast_eq_getElem]
            congr 1; omega
          rw [htake_last, hval, ← hL_last, hlast]
        · have hj1 : j + 1 < L.length := by
            have : ¬ L.length ≤ j + 1 := fun hge ↦ hdrop (List.drop_eq_nil_iff.mpr hge)
            omega
          rw [List.getLast?_append_of_ne_nil _ hdrop, List.getLast?_drop,
            ite_eq_right_iff.mpr fun hle ↦ absurd hle (Nat.not_le_of_lt hj1)]
          exact hlast
      have hchain' : L'.IsChain D.Adj := by
        by_cases hdrop : L.drop (j + 1) = []
        · simp only [L', hdrop, List.append_nil]
          exact hchain.take (i + 1)
        · rw [List.isChain_append]
          refine ⟨hchain.take (i + 1), hchain.drop (j + 1), ?_⟩
          intro x hx y hy
          have htake_last : (L.take (i + 1)).getLast? = some L[i] := by
            rw [List.getLast?_take]; simp [hi]
          rw [htake_last] at hx
          have hj1 : j + 1 < L.length := by
            have : ¬ L.length ≤ j + 1 := fun hge ↦ hdrop (List.drop_eq_nil_iff.mpr hge)
            omega
          have hdrop_head : (L.drop (j + 1)).head? = some L[j + 1] := by
            rw [List.head?_drop]
            exact List.getElem?_eq_getElem hj1
          rw [hdrop_head] at hy
          cases hx; cases hy
          rw [hval]
          exact List.isChain_iff_getElem.mp hchain j hj1
      exact ih L'.length hlen' hchain' hhead' hlast' rfl

/-- Existence of a simple directed path from `u` to `v` (`u ≠ v`) in `D` is equivalent to
positive-length reachability `Relation.TransGen D.Adj u v`. -/
theorem exists_isDirectedPathFromTo_iff_transGen {D : Digraph V} {u v : V} (hne : u ≠ v) :
    (∃ P : List V, D.IsDirectedPathFromTo P u v) ↔ Relation.TransGen D.Adj u v := by
  constructor
  · rintro ⟨P, hP, hhead, hlast⟩
    have hPne : P ≠ [] := hP.ne_nil
    induction P generalizing u with
    | nil => exact (hPne rfl).elim
    | cons a tl ih =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases tl with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        exact (hne hlast).elim
      | cons b tl' =>
        have hab : D.Adj a b := (List.isChain_cons_cons.mp hP.isChain).1
        by_cases hbv : b = v
        · subst hbv; exact Relation.TransGen.single hab
        · have htl : D.IsDirectedPath (b :: tl') :=
            ⟨List.cons_ne_nil _ _, hP.nodup.of_cons, (List.isChain_cons_cons.mp hP.isChain).2⟩
          have hlast' : (b :: tl').getLast? = some v := by simpa using hlast
          exact Relation.TransGen.head hab (ih hbv htl rfl hlast' (List.cons_ne_nil _ _))
  · intro htr
    have hwalk : ∀ {x y : V}, Relation.TransGen D.Adj x y →
        ∃ L : List V, L.IsChain D.Adj ∧ L.head? = some x ∧ L.getLast? = some y := by
      intro x y hxy
      induction hxy with
      | @single b hab =>
        exact ⟨[x, b], List.isChain_cons_cons.mpr ⟨hab, List.isChain_singleton b⟩, rfl, rfl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨L, hch, hh, hl⟩ := ih
        refine ⟨L ++ [c], ?_, ?_, ?_⟩
        · rw [List.isChain_append]
          refine ⟨hch, List.isChain_singleton c, fun w hw z hz ↦ ?_⟩
          rw [hl] at hw; cases hw
          simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hz
          subst hz; exact hbc
        · cases L with
          | nil => simp at hh
          | cons a tl => simpa using hh
        · simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c []),
            List.getLast?_singleton]
    obtain ⟨L, hch, hh, hl⟩ := hwalk htr
    exact exists_isDirectedPathFromTo_of_isChain hch hh hl

/-- A vertex list `P` is a monochromatic directed path of color `c` in `G` if `P` is a simple
directed path in `G.colorDigraph c`. -/
def IsMonochromaticPath (G : BicoloredDigraph V) (c : ArcColor) (P : List V) : Prop :=
  (G.colorDigraph c).IsDirectedPath P

lemma isMonochromaticPath_def (G : BicoloredDigraph V) (c : ArcColor) (P : List V) :
    G.IsMonochromaticPath c P = (G.colorDigraph c).IsDirectedPath P := by
  unfold IsMonochromaticPath; rfl

@[simp] theorem isMonochromaticPath_iff (G : BicoloredDigraph V) (c : ArcColor) (P : List V) :
    G.IsMonochromaticPath c P ↔ (G.colorDigraph c).IsDirectedPath P := by
  unfold IsMonochromaticPath; rfl

/-- A vertex list `P` is a monochromatic directed `u`-`v` path of color `c` in `G`. -/
def IsMonochromaticPathFromTo (G : BicoloredDigraph V) (c : ArcColor) (P : List V) (u v : V) :
    Prop :=
  (G.colorDigraph c).IsDirectedPathFromTo P u v

lemma isMonochromaticPathFromTo_def (G : BicoloredDigraph V) (c : ArcColor) (P : List V) (u v : V) :
    G.IsMonochromaticPathFromTo c P u v = (G.colorDigraph c).IsDirectedPathFromTo P u v := by
  unfold IsMonochromaticPathFromTo; rfl

@[simp] theorem isMonochromaticPathFromTo_iff (G : BicoloredDigraph V) (c : ArcColor) (P : List V)
    (u v : V) :
    G.IsMonochromaticPathFromTo c P u v ↔ (G.colorDigraph c).IsDirectedPathFromTo P u v := by
  unfold IsMonochromaticPathFromTo; rfl

theorem exists_isMonochromaticPathFromTo_iff_transGen (G : BicoloredDigraph V) (c : ArcColor)
    {u v : V} (hne : u ≠ v) :
    (∃ P : List V, G.IsMonochromaticPathFromTo c P u v) ↔
      Relation.TransGen (G.colorDigraph c).Adj u v :=
  exists_isDirectedPathFromTo_iff_transGen hne

/-! ### 3. Bikernels by Monochromatic Paths (Definition 1) -/

/-- `B ⊆ V` is independent by monochromatic paths if for all distinct `u, v ∈ B` there is no
monochromatic `u`-`v` path of either color. -/
def IsIndependentByMonochromaticPaths (G : BicoloredDigraph V) (B : Set V) : Prop :=
  ∀ ⦃u⦄, u ∈ B → ∀ ⦃v⦄, v ∈ B → u ≠ v →
    ∀ (c : ArcColor) (P : List V), ¬ G.IsMonochromaticPathFromTo c P u v

lemma isIndependentByMonochromaticPaths_def (G : BicoloredDigraph V) (B : Set V) :
    G.IsIndependentByMonochromaticPaths B =
      (∀ ⦃u⦄, u ∈ B → ∀ ⦃v⦄, v ∈ B → u ≠ v →
        ∀ (c : ArcColor) (P : List V), ¬ G.IsMonochromaticPathFromTo c P u v) := by
  unfold IsIndependentByMonochromaticPaths; rfl

theorem isIndependentByMonochromaticPaths_iff (G : BicoloredDigraph V) (B : Set V) :
    G.IsIndependentByMonochromaticPaths B ↔
      ∀ ⦃u⦄, u ∈ B → ∀ ⦃v⦄, v ∈ B → u ≠ v →
        ∀ (c : ArcColor) (P : List V), ¬ G.IsMonochromaticPathFromTo c P u v := by
  unfold IsIndependentByMonochromaticPaths; rfl

theorem isIndependentByMonochromaticPaths_iff_not_transGen (G : BicoloredDigraph V) (B : Set V) :
    G.IsIndependentByMonochromaticPaths B ↔
      ∀ ⦃u⦄, u ∈ B → ∀ ⦃v⦄, v ∈ B → u ≠ v →
        ∀ (c : ArcColor), ¬ Relation.TransGen (G.colorDigraph c).Adj u v := by
  constructor
  · intro h u hu v hv hne c htr
    obtain ⟨P, hP⟩ := (exists_isMonochromaticPathFromTo_iff_transGen G c hne).mpr htr
    exact h hu hv hne c P hP
  · intro h u hu v hv hne c P hP
    exact h hu hv hne c ((exists_isMonochromaticPathFromTo_iff_transGen G c hne).mp ⟨P, hP⟩)

/-- `B ⊆ V` is absorbent with color `1` if every vertex `v ∉ B` has a monochromatic path of color
`1` to some vertex `x ∈ B`. -/
def IsAbsorbentColor1 (G : BicoloredDigraph V) (B : Set V) : Prop :=
  ∀ ⦃v⦄, v ∉ B → ∃ x ∈ B, ∃ P : List V, G.IsMonochromaticPathFromTo .one P v x

lemma isAbsorbentColor1_def (G : BicoloredDigraph V) (B : Set V) :
    G.IsAbsorbentColor1 B =
      (∀ ⦃v⦄, v ∉ B → ∃ x ∈ B, ∃ P : List V, G.IsMonochromaticPathFromTo .one P v x) := by
  unfold IsAbsorbentColor1; rfl

theorem isAbsorbentColor1_iff (G : BicoloredDigraph V) (B : Set V) :
    G.IsAbsorbentColor1 B ↔
      ∀ ⦃v⦄, v ∉ B → ∃ x ∈ B, ∃ P : List V, G.IsMonochromaticPathFromTo .one P v x := by
  unfold IsAbsorbentColor1; rfl

theorem isAbsorbentColor1_iff_transGen (G : BicoloredDigraph V) (B : Set V) :
    G.IsAbsorbentColor1 B ↔
      ∀ ⦃v⦄, v ∉ B → ∃ x ∈ B, Relation.TransGen G.arc1.Adj v x := by
  constructor
  · intro h v hv
    obtain ⟨x, hx, P, hP⟩ := h hv
    have hne : v ≠ x := fun heq ↦ hv (heq ▸ hx)
    exact ⟨x, hx, (exists_isDirectedPathFromTo_iff_transGen hne).mp ⟨P, hP⟩⟩
  · intro h v hv
    obtain ⟨x, hx, htr⟩ := h hv
    have hne : v ≠ x := fun heq ↦ hv (heq ▸ hx)
    obtain ⟨P, hP⟩ := (exists_isDirectedPathFromTo_iff_transGen hne).mpr htr
    exact ⟨x, hx, P, hP⟩

/-- `B ⊆ V` is dominant with color `2` if every vertex `v ∉ B` is reached by a monochromatic path
of color `2` from some vertex `x ∈ B`. -/
def IsDominantColor2 (G : BicoloredDigraph V) (B : Set V) : Prop :=
  ∀ ⦃v⦄, v ∉ B → ∃ x ∈ B, ∃ P : List V, G.IsMonochromaticPathFromTo .two P x v

lemma isDominantColor2_def (G : BicoloredDigraph V) (B : Set V) :
    G.IsDominantColor2 B =
      (∀ ⦃v⦄, v ∉ B → ∃ x ∈ B, ∃ P : List V, G.IsMonochromaticPathFromTo .two P x v) := by
  unfold IsDominantColor2; rfl

theorem isDominantColor2_iff (G : BicoloredDigraph V) (B : Set V) :
    G.IsDominantColor2 B ↔
      ∀ ⦃v⦄, v ∉ B → ∃ x ∈ B, ∃ P : List V, G.IsMonochromaticPathFromTo .two P x v := by
  unfold IsDominantColor2; rfl

theorem isDominantColor2_iff_transGen (G : BicoloredDigraph V) (B : Set V) :
    G.IsDominantColor2 B ↔
      ∀ ⦃v⦄, v ∉ B → ∃ x ∈ B, Relation.TransGen G.arc2.Adj x v := by
  constructor
  · intro h v hv
    obtain ⟨x, hx, P, hP⟩ := h hv
    have hne : x ≠ v := fun heq ↦ hv (heq ▸ hx)
    exact ⟨x, hx, (exists_isDirectedPathFromTo_iff_transGen hne).mp ⟨P, hP⟩⟩
  · intro h v hv
    obtain ⟨x, hx, htr⟩ := h hv
    have hne : x ≠ v := fun heq ↦ hv (heq ▸ hx)
    obtain ⟨P, hP⟩ := (exists_isDirectedPathFromTo_iff_transGen hne).mpr htr
    exact ⟨x, hx, P, hP⟩

/-- Definition 1 (`\label{bikernel}`): A non-empty subset `B ⊆ V` is a *bikernel by monochromatic
paths* of `G` if `B` is independent by monochromatic paths, absorbent with color `1`, and dominant
with color `2`. -/
def IsBikernel (G : BicoloredDigraph V) (B : Set V) : Prop :=
  B.Nonempty ∧ G.IsIndependentByMonochromaticPaths B ∧ G.IsAbsorbentColor1 B ∧ G.IsDominantColor2 B

lemma isBikernel_def (G : BicoloredDigraph V) (B : Set V) :
    G.IsBikernel B =
      (B.Nonempty ∧ G.IsIndependentByMonochromaticPaths B ∧
        G.IsAbsorbentColor1 B ∧ G.IsDominantColor2 B) := by
  unfold IsBikernel; rfl

theorem isBikernel_iff (G : BicoloredDigraph V) (B : Set V) :
    G.IsBikernel B ↔
      B.Nonempty ∧ G.IsIndependentByMonochromaticPaths B ∧
        G.IsAbsorbentColor1 B ∧ G.IsDominantColor2 B := by
  unfold IsBikernel; rfl

/-- `G` has a bikernel by monochromatic paths. -/
def HasBikernel (G : BicoloredDigraph V) : Prop := ∃ B : Set V, G.IsBikernel B

lemma hasBikernel_def (G : BicoloredDigraph V) :
    G.HasBikernel = ∃ B : Set V, G.IsBikernel B := by
  unfold HasBikernel; rfl

theorem hasBikernel_iff (G : BicoloredDigraph V) :
    G.HasBikernel ↔ ∃ B : Set V, G.IsBikernel B := by
  unfold HasBikernel; rfl

/-- A digraph `D` is `BK`-colorable if there exists a proper bicoloring of `D` admitting a
bikernel by monochromatic paths. -/
def IsBKColorable (D : Digraph V) : Prop :=
  ∃ G : BicoloredDigraph V, G.toDigraph = D ∧ G.IsProperlyBicolored ∧ G.HasBikernel

lemma isBKColorable_def (D : Digraph V) :
    IsBKColorable D =
      ∃ G : BicoloredDigraph V, G.toDigraph = D ∧ G.IsProperlyBicolored ∧ G.HasBikernel := by
  unfold IsBKColorable; rfl

theorem isBKColorable_iff (D : Digraph V) :
    IsBKColorable D ↔
      ∃ G : BicoloredDigraph V, G.toDigraph = D ∧ G.IsProperlyBicolored ∧ G.HasBikernel := by
  unfold IsBKColorable; rfl

end MonochromaticPaths

/-! ### 4. Colored Degrees, Sinks, Sources, Critical Vertices, and Lemma 1 -/

section DegreesAndCritical
variable {V : Type*}

/-- The `i`-out-degree `δ_i^+(v)` of a vertex `v` in a finite bicolored digraph. -/
noncomputable def outDegreeColor [Fintype V] (G : BicoloredDigraph V) (c : ArcColor) (v : V) : ℕ :=
  (G.colorDigraph c).outDegree v

lemma outDegreeColor_def [Fintype V] (G : BicoloredDigraph V) (c : ArcColor) (v : V) :
    G.outDegreeColor c v = (G.colorDigraph c).outDegree v := by
  unfold outDegreeColor; rfl

/-- The `i`-in-degree `δ_i^-(v)` of a vertex `v` in a finite bicolored digraph. -/
noncomputable def inDegreeColor [Fintype V] (G : BicoloredDigraph V) (c : ArcColor) (v : V) : ℕ :=
  (G.colorDigraph c).inDegree v

lemma inDegreeColor_def [Fintype V] (G : BicoloredDigraph V) (c : ArcColor) (v : V) :
    G.inDegreeColor c v = (G.colorDigraph c).inDegree v := by
  unfold inDegreeColor; rfl

/-- The total out-degree `δ^+(v) = δ_1^+(v) + δ_2^+(v)`. -/
noncomputable def outDegreeTotal [Fintype V] (G : BicoloredDigraph V) (v : V) : ℕ :=
  G.outDegreeColor .one v + G.outDegreeColor .two v

lemma outDegreeTotal_def [Fintype V] (G : BicoloredDigraph V) (v : V) :
    G.outDegreeTotal v = G.outDegreeColor .one v + G.outDegreeColor .two v := by
  unfold outDegreeTotal; rfl

/-- The total in-degree `δ^-(v) = δ_1^-(v) + δ_2^-(v)`. -/
noncomputable def inDegreeTotal [Fintype V] (G : BicoloredDigraph V) (v : V) : ℕ :=
  G.inDegreeColor .one v + G.inDegreeColor .two v

lemma inDegreeTotal_def [Fintype V] (G : BicoloredDigraph V) (v : V) :
    G.inDegreeTotal v = G.inDegreeColor .one v + G.inDegreeColor .two v := by
  unfold inDegreeTotal; rfl

/-- The `i`-degree `δ_i(v) = δ_i^+(v) + δ_i^-(v)`. -/
noncomputable def degreeColor [Fintype V] (G : BicoloredDigraph V) (c : ArcColor) (v : V) : ℕ :=
  G.outDegreeColor c v + G.inDegreeColor c v

lemma degreeColor_def [Fintype V] (G : BicoloredDigraph V) (c : ArcColor) (v : V) :
    G.degreeColor c v = G.outDegreeColor c v + G.inDegreeColor c v := by
  unfold degreeColor; rfl

/-- A vertex `v` is a *sink* if it has no outward arcs in `G`. -/
def IsSink (G : BicoloredDigraph V) (v : V) : Prop := ∀ x : V, ¬ G.toDigraph.Adj v x

lemma isSink_def (G : BicoloredDigraph V) (v : V) :
    G.IsSink v = ∀ x : V, ¬ G.toDigraph.Adj v x := by
  unfold IsSink; rfl

@[simp] theorem isSink_iff (G : BicoloredDigraph V) (v : V) :
    G.IsSink v ↔ ∀ x : V, ¬ G.toDigraph.Adj v x := by
  unfold IsSink; rfl

/-- A vertex `v` is a *source* if it has no inward arcs in `G`. -/
def IsSource (G : BicoloredDigraph V) (v : V) : Prop := ∀ x : V, ¬ G.toDigraph.Adj x v

lemma isSource_def (G : BicoloredDigraph V) (v : V) :
    G.IsSource v = ∀ x : V, ¬ G.toDigraph.Adj x v := by
  unfold IsSource; rfl

@[simp] theorem isSource_iff (G : BicoloredDigraph V) (v : V) :
    G.IsSource v ↔ ∀ x : V, ¬ G.toDigraph.Adj x v := by
  unfold IsSource; rfl

/-- A vertex `v` is a *1-sink* (`δ_1^+(v) = 0`) if it has no outward arcs of color `1`. -/
def IsOneSink (G : BicoloredDigraph V) (v : V) : Prop := ∀ x : V, ¬ G.arc1.Adj v x

lemma isOneSink_def (G : BicoloredDigraph V) (v : V) :
    G.IsOneSink v = ∀ x : V, ¬ G.arc1.Adj v x := by
  unfold IsOneSink; rfl

@[simp] theorem isOneSink_iff (G : BicoloredDigraph V) (v : V) :
    G.IsOneSink v ↔ ∀ x : V, ¬ G.arc1.Adj v x := by
  unfold IsOneSink; rfl

/-- A vertex `v` is a *2-source* (`δ_2^-(v) = 0`) if it has no inward arcs of color `2`. -/
def IsTwoSource (G : BicoloredDigraph V) (v : V) : Prop := ∀ x : V, ¬ G.arc2.Adj x v

lemma isTwoSource_def (G : BicoloredDigraph V) (v : V) :
    G.IsTwoSource v = ∀ x : V, ¬ G.arc2.Adj x v := by
  unfold IsTwoSource; rfl

@[simp] theorem isTwoSource_iff (G : BicoloredDigraph V) (v : V) :
    G.IsTwoSource v ↔ ∀ x : V, ¬ G.arc2.Adj x v := by
  unfold IsTwoSource; rfl

/-- A vertex `v` is *critical* if it is a `1`-sink or a `2`-source. -/
def IsCritical (G : BicoloredDigraph V) (v : V) : Prop := G.IsOneSink v ∨ G.IsTwoSource v

lemma isCritical_def (G : BicoloredDigraph V) (v : V) :
    G.IsCritical v = (G.IsOneSink v ∨ G.IsTwoSource v) := by
  unfold IsCritical; rfl

@[simp] theorem isCritical_iff (G : BicoloredDigraph V) (v : V) :
    G.IsCritical v ↔ G.IsOneSink v ∨ G.IsTwoSource v := by
  unfold IsCritical; rfl

/-- A vertex `v` is *supercritical* if it is both a `1`-sink and a `2`-source. -/
def IsSupercritical (G : BicoloredDigraph V) (v : V) : Prop := G.IsOneSink v ∧ G.IsTwoSource v

lemma isSupercritical_def (G : BicoloredDigraph V) (v : V) :
    G.IsSupercritical v = (G.IsOneSink v ∧ G.IsTwoSource v) := by
  unfold IsSupercritical; rfl

@[simp] theorem isSupercritical_iff (G : BicoloredDigraph V) (v : V) :
    G.IsSupercritical v ↔ G.IsOneSink v ∧ G.IsTwoSource v := by
  unfold IsSupercritical; rfl

theorem isOneSink_iff_outDegreeColor_eq_zero [Fintype V] (G : BicoloredDigraph V) (v : V) :
    G.IsOneSink v ↔ G.outDegreeColor .one v = 0 := by
  rw [outDegreeColor_def, colorDigraph_one, ← Digraph.isSink_iff_outDegree_eq_zero,
    Digraph.isSink_iff, isOneSink_iff]

theorem isTwoSource_iff_inDegreeColor_eq_zero [Fintype V] (G : BicoloredDigraph V) (v : V) :
    G.IsTwoSource v ↔ G.inDegreeColor .two v = 0 := by
  rw [inDegreeColor_def, colorDigraph_two, ← Digraph.isSource_iff_inDegree_eq_zero,
    Digraph.isSource_iff, isTwoSource_iff]

theorem IsSink.isOneSink {G : BicoloredDigraph V} {v : V} (h : G.IsSink v) : G.IsOneSink v :=
  fun x hx ↦ h x (.inl hx)

theorem IsSource.isTwoSource {G : BicoloredDigraph V} {v : V} (h : G.IsSource v) :
    G.IsTwoSource v :=
  fun x hx ↦ h x (.inr hx)

theorem isOneSink_of_outDegreeTotal_eq_zero [Fintype V] {G : BicoloredDigraph V} {v : V}
    (h : G.outDegreeTotal v = 0) : G.IsOneSink v := by
  rw [isOneSink_iff_outDegreeColor_eq_zero]
  simp only [outDegreeTotal, Nat.add_eq_zero_iff] at h
  exact h.1

theorem isTwoSource_of_inDegreeTotal_eq_zero [Fintype V] {G : BicoloredDigraph V} {v : V}
    (h : G.inDegreeTotal v = 0) : G.IsTwoSource v := by
  rw [isTwoSource_iff_inDegreeColor_eq_zero]
  simp only [inDegreeTotal, Nat.add_eq_zero_iff] at h
  exact h.2

theorem isOneSink_of_degreeColor_one_eq_zero [Fintype V] {G : BicoloredDigraph V} {v : V}
    (h : G.degreeColor .one v = 0) : G.IsOneSink v := by
  rw [isOneSink_iff_outDegreeColor_eq_zero]
  simp only [degreeColor, Nat.add_eq_zero_iff] at h
  exact h.1

theorem isTwoSource_of_degreeColor_two_eq_zero [Fintype V] {G : BicoloredDigraph V} {v : V}
    (h : G.degreeColor .two v = 0) : G.IsTwoSource v := by
  rw [isTwoSource_iff_inDegreeColor_eq_zero]
  simp only [degreeColor, Nat.add_eq_zero_iff] at h
  exact h.2

/-- Lemma 1 (`\label{d}`), part 1: every `1`-sink belongs to every bikernel `B`. -/
theorem IsBikernel.mem_of_isOneSink {G : BicoloredDigraph V} {B : Set V} (hB : G.IsBikernel B)
    {v : V} (hv : G.IsOneSink v) : v ∈ B := by
  by_contra hnot
  obtain ⟨x, -, htr⟩ := (isAbsorbentColor1_iff_transGen G B).mp hB.2.2.1 hnot
  rcases Relation.TransGen.head'_iff.mp htr with ⟨w, hvw, -⟩
  exact hv w hvw

/-- Lemma 1 (`\label{d}`), part 2: every `2`-source belongs to every bikernel `B`. -/
theorem IsBikernel.mem_of_isTwoSource {G : BicoloredDigraph V} {B : Set V} (hB : G.IsBikernel B)
    {v : V} (hv : G.IsTwoSource v) : v ∈ B := by
  by_contra hnot
  obtain ⟨x, -, htr⟩ := (isDominantColor2_iff_transGen G B).mp hB.2.2.2 hnot
  rcases Relation.TransGen.tail'_iff.mp htr with ⟨w, -, hwv⟩
  exact hv w hwv

/-- Lemma 1 (`\label{d}`), part 3 (total out-degree zero). -/
theorem IsBikernel.mem_of_outDegreeTotal_eq_zero [Fintype V] {G : BicoloredDigraph V} {B : Set V}
    (hB : G.IsBikernel B) {v : V} (hv : G.outDegreeTotal v = 0) : v ∈ B :=
  hB.mem_of_isOneSink (isOneSink_of_outDegreeTotal_eq_zero hv)

/-- Lemma 1 (`\label{d}`), part 3 (total in-degree zero). -/
theorem IsBikernel.mem_of_inDegreeTotal_eq_zero [Fintype V] {G : BicoloredDigraph V} {B : Set V}
    (hB : G.IsBikernel B) {v : V} (hv : G.inDegreeTotal v = 0) : v ∈ B :=
  hB.mem_of_isTwoSource (isTwoSource_of_inDegreeTotal_eq_zero hv)

/-- Lemma 1 (`\label{d}`), part 3 (`1`-degree zero). -/
theorem IsBikernel.mem_of_degreeColor_one_eq_zero [Fintype V] {G : BicoloredDigraph V} {B : Set V}
    (hB : G.IsBikernel B) {v : V} (hv : G.degreeColor .one v = 0) : v ∈ B :=
  hB.mem_of_isOneSink (isOneSink_of_degreeColor_one_eq_zero hv)

/-- Lemma 1 (`\label{d}`), part 3 (`2`-degree zero). -/
theorem IsBikernel.mem_of_degreeColor_two_eq_zero [Fintype V] {G : BicoloredDigraph V} {B : Set V}
    (hB : G.IsBikernel B) {v : V} (hv : G.degreeColor .two v = 0) : v ∈ B :=
  hB.mem_of_isTwoSource (isTwoSource_of_degreeColor_two_eq_zero hv)

/-- Every critical vertex belongs to every bikernel `B`. -/
theorem IsBikernel.mem_of_isCritical {G : BicoloredDigraph V} {B : Set V} (hB : G.IsBikernel B)
    {v : V} (hv : G.IsCritical v) : v ∈ B :=
  hv.elim hB.mem_of_isOneSink hB.mem_of_isTwoSource

/-- A vertex `v` is a `1`-sink in `G` iff `v` is a sink in `G.arc1`. -/
theorem isOneSink_iff_arc1_isSink (G : BicoloredDigraph V) (v : V) :
    G.IsOneSink v ↔ G.arc1.IsSink v := by
  rw [isOneSink_iff, Digraph.isSink_iff]

/-- A vertex `v` is a `2`-source in `G` iff `v` is a source in `G.arc2`. -/
theorem isTwoSource_iff_arc2_isSource (G : BicoloredDigraph V) (v : V) :
    G.IsTwoSource v ↔ G.arc2.IsSource v := by
  rw [isTwoSource_iff, Digraph.isSource_iff]

/-- Distinct vertices in a bikernel cannot be joined by an arc of either color. -/
theorem IsBikernel.not_adj {G : BicoloredDigraph V} {B : Set V} (hB : G.IsBikernel B)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) (hne : u ≠ v) (c : ArcColor) :
    ¬ (G.colorDigraph c).Adj u v := fun hadj ↦
  (isIndependentByMonochromaticPaths_iff_not_transGen G B).mp hB.2.1 hu hv hne c
    (Relation.TransGen.single hadj)

/-- Every bikernel of a bicolored digraph whose underlying digraph is complete has at most one
vertex. -/
theorem IsBikernel.subsingleton_of_complete {G : BicoloredDigraph V} {B : Set V}
    (hB : G.IsBikernel B)
    (hcomp : ∀ ⦃u v : V⦄, u ≠ v → G.toDigraph.Adj u v ∨ G.toDigraph.Adj v u) :
    B.Subsingleton := by
  intro u hu v hv
  by_contra hne
  rcases hcomp hne with huv | hvu
  · rw [toDigraph_adj] at huv
    rcases huv with h1 | h2
    · exact hB.not_adj hu hv hne .one h1
    · exact hB.not_adj hu hv hne .two h2
  · rw [toDigraph_adj] at hvu
    rcases hvu with h1 | h2
    · exact hB.not_adj hv hu (Ne.symm hne) .one h1
    · exact hB.not_adj hv hu (Ne.symm hne) .two h2

end DegreesAndCritical

section Transfer

variable {V W : Type*}

/-- Transport a bicolored digraph along a vertex equivalence `e : V ≃ W`. -/
def mapEquiv (G : BicoloredDigraph V) (e : V ≃ W) : BicoloredDigraph W where
  arc1 := G.arc1.mapEquiv e
  arc2 := G.arc2.mapEquiv e

lemma mapEquiv_def (G : BicoloredDigraph V) (e : V ≃ W) :
    G.mapEquiv e = ⟨G.arc1.mapEquiv e, G.arc2.mapEquiv e⟩ := by
  unfold mapEquiv; rfl

@[simp] theorem mapEquiv_arc1 (G : BicoloredDigraph V) (e : V ≃ W) :
    (G.mapEquiv e).arc1 = G.arc1.mapEquiv e := by
  unfold mapEquiv; rfl

@[simp] theorem mapEquiv_arc2 (G : BicoloredDigraph V) (e : V ≃ W) :
    (G.mapEquiv e).arc2 = G.arc2.mapEquiv e := by
  unfold mapEquiv; rfl

@[simp] theorem mapEquiv_colorDigraph (G : BicoloredDigraph V) (e : V ≃ W) (c : ArcColor) :
    (G.mapEquiv e).colorDigraph c = (G.colorDigraph c).mapEquiv e := by
  cases c <;> simp

@[simp] theorem mapEquiv_toDigraph (G : BicoloredDigraph V) (e : V ≃ W) :
    (G.mapEquiv e).toDigraph = G.toDigraph.mapEquiv e := by
  ext u v
  simp [Digraph.mapEquiv_adj]

/-- Vertex equivalence preserves proper bicoloring. -/
theorem mapEquiv_isProperlyBicolored_iff (G : BicoloredDigraph V) (e : V ≃ W) :
    (G.mapEquiv e).IsProperlyBicolored ↔ G.IsProperlyBicolored := by
  simp only [isProperlyBicolored_iff, mapEquiv_arc1, mapEquiv_arc2, Digraph.mapEquiv_adj]
  constructor
  · intro h u v huv
    apply h (u := e u) (v := e v)
    simpa using huv
  · intro h u v huv
    exact h huv

private theorem transGen_mapEquiv_iff {D : Digraph V} {e : V ≃ W} {u v : W} :
    Relation.TransGen (D.mapEquiv e).Adj u v ↔ Relation.TransGen D.Adj (e.symm u) (e.symm v) := by
  constructor
  · intro h
    induction h with
    | @single y hy =>
      rw [Digraph.mapEquiv_adj] at hy
      exact .single hy
    | @tail y z _ hyz ih =>
      rw [Digraph.mapEquiv_adj] at hyz
      exact ih.tail hyz
  · intro h
    have h' : ∀ a b, Relation.TransGen D.Adj a b →
        Relation.TransGen (D.mapEquiv e).Adj (e a) (e b) := by
      intro a b hab
      induction hab with
      | @single y hy =>
        exact .single (by rw [Digraph.mapEquiv_adj]; simpa using hy)
      | @tail y z _ hyz ih =>
        exact ih.tail (by rw [Digraph.mapEquiv_adj]; simpa using hyz)
    simpa using h' (e.symm u) (e.symm v) h

@[simp] theorem mapEquiv_isBikernel_iff (G : BicoloredDigraph V) (e : V ≃ W) (B : Set V) :
    (G.mapEquiv e).IsBikernel (e '' B) ↔ G.IsBikernel B := by
  simp only [isBikernel_iff, isIndependentByMonochromaticPaths_iff_not_transGen,
    isAbsorbentColor1_iff_transGen, isDominantColor2_iff_transGen, mapEquiv_colorDigraph,
    mapEquiv_arc1, mapEquiv_arc2]
  constructor
  · rintro ⟨⟨w, u, hu, rfl⟩, hind, habs, hdom⟩
    refine ⟨⟨u, hu⟩, ?_, ?_, ?_⟩
    · intro x hx y hy hne c htr
      apply hind ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (e.injective.ne hne) c
      rw [transGen_mapEquiv_iff]; simpa using htr
    · intro v hv
      have hnv : e v ∉ e '' B := fun ⟨y, hy, hy'⟩ ↦ hv (e.injective hy' ▸ hy)
      obtain ⟨w, ⟨x, hx, rfl⟩, htr⟩ := habs hnv
      rw [transGen_mapEquiv_iff] at htr
      exact ⟨x, hx, by simpa using htr⟩
    · intro v hv
      have hnv : e v ∉ e '' B := fun ⟨y, hy, hy'⟩ ↦ hv (e.injective hy' ▸ hy)
      obtain ⟨w, ⟨x, hx, rfl⟩, htr⟩ := hdom hnv
      rw [transGen_mapEquiv_iff] at htr
      exact ⟨x, hx, by simpa using htr⟩
  · rintro ⟨⟨u, hu⟩, hind, habs, hdom⟩
    refine ⟨⟨e u, u, hu, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne c htr
      rw [transGen_mapEquiv_iff] at htr
      exact hind hx hy (fun h ↦ hne (h ▸ rfl)) c (by simpa using htr)
    · intro w hw
      have hw' : e.symm w ∉ B := fun h ↦ hw ⟨e.symm w, h, e.apply_symm_apply w⟩
      obtain ⟨x, hx, htr⟩ := habs hw'
      refine ⟨e x, ⟨x, hx, rfl⟩, ?_⟩
      rw [transGen_mapEquiv_iff]; simpa using htr
    · intro w hw
      have hw' : e.symm w ∉ B := fun h ↦ hw ⟨e.symm w, h, e.apply_symm_apply w⟩
      obtain ⟨x, hx, htr⟩ := hdom hw'
      refine ⟨e x, ⟨x, hx, rfl⟩, ?_⟩
      rw [transGen_mapEquiv_iff]; simpa using htr

@[simp] theorem mapEquiv_hasBikernel_iff (G : BicoloredDigraph V) (e : V ≃ W) :
    (G.mapEquiv e).HasBikernel ↔ G.HasBikernel := by
  constructor
  · rintro ⟨B', hB'⟩
    refine ⟨e.symm '' B', ?_⟩
    have himg : e '' (e.symm '' B') = B' := by
      ext w; simp
    rwa [← mapEquiv_isBikernel_iff G e (e.symm '' B'), himg]
  · rintro ⟨B, hB⟩
    exact ⟨e '' B, (mapEquiv_isBikernel_iff G e B).mpr hB⟩

/-- A digraph `D` is `BK`-colorable if and only if there exists a color assignment `c` making
`BicoloredDigraph.ofColorFn D c` admit a bikernel. -/
theorem isBKColorable_iff_exists_colorFn (D : Digraph V) :
    IsBKColorable D ↔ ∃ c : V → V → ArcColor, (ofColorFn D c).HasBikernel := by
  classical
  constructor
  · rintro ⟨G, rfl, hprop, hbik⟩
    refine ⟨fun u v ↦ if G.arc1.Adj u v then .one else .two, ?_⟩
    have heq : ofColorFn G.toDigraph
        (fun u v ↦ if G.arc1.Adj u v then .one else .two) = G := by
      ext u v <;> simp only [ofColorFn_arc1_adj, ofColorFn_arc2_adj, toDigraph_adj]
      · constructor
        · rintro ⟨_, hif⟩
          split_ifs at hif with h1
          exact h1
        · intro h1
          exact ⟨.inl h1, ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn⟩
      · constructor
        · rintro ⟨h12, hif⟩
          split_ifs at hif with h1
          exact h12.resolve_left h1
        · intro h2
          have hn1 : ¬ G.arc1.Adj u v := fun h1 ↦ (isProperlyBicolored_iff G).mp hprop ⟨h1, h2⟩
          exact ⟨.inr h2, ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hn1⟩
    rwa [heq]
  · rintro ⟨c, hbik⟩
    exact ⟨ofColorFn D c, ofColorFn_toDigraph D c, ofColorFn_isProperlyBicolored D c, hbik⟩

private lemma isBKColorable_of_iso {A : Type*} {B : Type*} {DA : Digraph A} {DB : Digraph B}
    (ψ : DA.Iso DB) (h : IsBKColorable DA) : IsBKColorable DB := by
  obtain ⟨G, hG, hprop, hbik⟩ := h
  refine ⟨G.mapEquiv ψ.toEquiv, ?_, (G.mapEquiv_isProperlyBicolored_iff ψ.toEquiv).mpr hprop,
    (G.mapEquiv_hasBikernel_iff ψ.toEquiv).mpr hbik⟩
  rw [mapEquiv_toDigraph, hG]
  ext x y
  simp only [Digraph.mapEquiv_adj]
  have hrel := (ψ.map_rel_iff (a := ψ.symm x) (b := ψ.symm y)).symm
  rwa [RelIso.apply_symm_apply, RelIso.apply_symm_apply] at hrel

/-- Digraph isomorphism preserves and reflects `BK`-colorability. -/
theorem isBKColorable_iff_of_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsBKColorable D ↔ IsBKColorable E :=
  ⟨isBKColorable_of_iso φ, isBKColorable_of_iso φ.symm⟩

end Transfer

end BicoloredDigraph

/-! ### 5. Concrete Figure 1 and Figure 3 Witnesses -/

/-- The 15-vertex bicolored grid digraph from Figure 1 (`\label{1}`), with blue (`color 1`)
horizontal arcs and red (`color 2`) vertical arcs. -/
def fig1Digraph : BicoloredDigraph (Fin 15) where
  arc1 :=
    { Adj := fun u v ↦ (u, v) ∈
        ([(1, 5), (2, 6), (6, 9), (3, 7), (7, 10), (10, 12), (4, 8), (8, 11), (11, 13), (13, 14)] :
          List (Fin 15 × Fin 15)) }
  arc2 :=
    { Adj := fun u v ↦ (u, v) ∈
        ([(0, 1), (1, 2), (2, 3), (3, 4), (5, 6), (6, 7), (7, 8), (9, 10), (10, 11), (12, 13)] :
          List (Fin 15 × Fin 15)) }

/-- The 5 black diagonal vertices `{0, 5, 9, 12, 14}` of Figure 1. -/
def fig1Bikernel : Set (Fin 15) := {0, 5, 9, 12, 14}

private def fig1Inv1 (a b : Fin 15) : Bool :=
  decide (a.val < b.val) && (a != 0) && (a != 5) && (a != 9) && (a != 12) && (a != 14)

private def fig1Inv2 (a b : Fin 15) : Bool :=
  decide (a.val < b.val) && (b != 0) && (b != 5) && (b != 9) && (b != 12) && (b != 14)

private theorem fig1_transGen_arc1 {a b : Fin 15}
    (hab : Relation.TransGen fig1Digraph.arc1.Adj a b) : fig1Inv1 a b = true := by
  induction hab with
  | @single y hay =>
    simp only [fig1Digraph] at hay
    revert a y; decide
  | @tail y z _ hyz ih =>
    simp only [fig1Digraph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hyz
    have hlt : y.val < z.val := by
      rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    simp only [fig1Inv1, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at ih ⊢
    rcases ih with ⟨⟨⟨⟨⟨hlt', h0⟩, h5⟩, h9⟩, h12⟩, h14⟩
    exact ⟨⟨⟨⟨⟨lt_trans hlt' hlt, h0⟩, h5⟩, h9⟩, h12⟩, h14⟩

private theorem fig1_transGen_arc2 {a b : Fin 15}
    (hab : Relation.TransGen fig1Digraph.arc2.Adj a b) : fig1Inv2 a b = true := by
  induction hab with
  | @single y hay =>
    simp only [fig1Digraph] at hay
    revert a y; decide
  | @tail y z _ hyz ih =>
    simp only [fig1Digraph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hyz
    have hlt : y.val < z.val ∧ z ≠ 0 ∧ z ≠ 5 ∧ z ≠ 9 ∧ z ≠ 12 ∧ z ≠ 14 := by
      rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    simp only [fig1Inv2, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at ih ⊢
    exact ⟨⟨⟨⟨⟨lt_trans ih.1.1.1.1.1 hlt.1, hlt.2.1⟩, hlt.2.2.1⟩,
      hlt.2.2.2.1⟩, hlt.2.2.2.2.1⟩, hlt.2.2.2.2.2⟩

/-- Verification that `fig1Digraph` is properly bicolored and `fig1Bikernel` is a bikernel. -/
theorem fig1Digraph_isProperlyBicolored_and_isBikernel :
    fig1Digraph.IsProperlyBicolored ∧ fig1Digraph.IsBikernel fig1Bikernel := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [BicoloredDigraph.isProperlyBicolored_iff]
    simp only [fig1Digraph]
    decide
  · exact ⟨0, by simp [fig1Bikernel]⟩
  · rw [BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen]
    intro u hu v hv hne c htr
    simp only [fig1Bikernel, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    cases c
    · have hinv := fig1_transGen_arc1 htr
      rcases hu with rfl | rfl | rfl | rfl | rfl <;>
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp_all [fig1Inv1]
    · have hinv := fig1_transGen_arc2 htr
      rcases hu with rfl | rfl | rfl | rfl | rfl <;>
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp_all [fig1Inv2]
  · rw [BicoloredDigraph.isAbsorbentColor1_iff_transGen]
    intro v hv
    simp only [fig1Digraph]
    fin_cases v <;> simp [fig1Bikernel] at hv
    · exact ⟨5, by simp [fig1Bikernel], .single (by decide)⟩
    · exact ⟨9, by simp [fig1Bikernel], .tail (b := 6) (.single (by decide)) (by decide)⟩
    · exact ⟨12, by simp [fig1Bikernel],
        .tail (b := 10) (.tail (b := 7) (.single (by decide)) (by decide)) (by decide)⟩
    · exact ⟨14, by simp [fig1Bikernel],
        .tail (b := 13) (.tail (b := 11) (.tail (b := 8)
          (.single (by decide)) (by decide)) (by decide)) (by decide)⟩
    · exact ⟨9, by simp [fig1Bikernel], .single (by decide)⟩
    · exact ⟨12, by simp [fig1Bikernel], .tail (b := 10) (.single (by decide)) (by decide)⟩
    · exact ⟨14, by simp [fig1Bikernel],
        .tail (b := 13) (.tail (b := 11) (.single (by decide)) (by decide)) (by decide)⟩
    · exact ⟨12, by simp [fig1Bikernel], .single (by decide)⟩
    · exact ⟨14, by simp [fig1Bikernel], .tail (b := 13) (.single (by decide)) (by decide)⟩
    · exact ⟨14, by simp [fig1Bikernel], .single (by decide)⟩
  · rw [BicoloredDigraph.isDominantColor2_iff_transGen]
    intro v hv
    simp only [fig1Digraph]
    fin_cases v <;> simp [fig1Bikernel] at hv
    · exact ⟨0, by simp [fig1Bikernel], .single (by decide)⟩
    · exact ⟨0, by simp [fig1Bikernel], .tail (b := 1) (.single (by decide)) (by decide)⟩
    · exact ⟨0, by simp [fig1Bikernel],
        .tail (b := 2) (.tail (b := 1) (.single (by decide)) (by decide)) (by decide)⟩
    · exact ⟨0, by simp [fig1Bikernel],
        .tail (b := 3) (.tail (b := 2) (.tail (b := 1)
          (.single (by decide)) (by decide)) (by decide)) (by decide)⟩
    · exact ⟨5, by simp [fig1Bikernel], .single (by decide)⟩
    · exact ⟨5, by simp [fig1Bikernel], .tail (b := 6) (.single (by decide)) (by decide)⟩
    · exact ⟨5, by simp [fig1Bikernel],
        .tail (b := 7) (.tail (b := 6) (.single (by decide)) (by decide)) (by decide)⟩
    · exact ⟨9, by simp [fig1Bikernel], .single (by decide)⟩
    · exact ⟨9, by simp [fig1Bikernel], .tail (b := 10) (.single (by decide)) (by decide)⟩
    · exact ⟨12, by simp [fig1Bikernel], .single (by decide)⟩

/-- The 5-vertex bicolored tournament from Figure 3 (`\label{sinbikernel}`, `bikernel.pdf`),
which admits a kernel by monochromatic paths `{0}` yet has no bikernel. -/
def noBikernelFig3Digraph : BicoloredDigraph (Fin 5) where
  arc1 :=
    { Adj := fun u v ↦ (u, v) ∈
        ([(1, 0), (2, 1), (3, 2), (3, 1), (3, 0), (0, 2)] : List (Fin 5 × Fin 5)) }
  arc2 :=
    { Adj := fun u v ↦ (u, v) ∈
        ([(4, 0), (1, 4), (2, 4), (3, 4)] : List (Fin 5 × Fin 5)) }

/-- The white vertex `0` of Figure 3 absorbs every other vertex via a monochromatic path of some
color (`1` or `2`), forming a kernel by monochromatic paths. -/
theorem noBikernelFig3Digraph_isKernelByMonochromaticPaths :
    ∀ v : Fin 5, v ∉ ({0} : Set (Fin 5)) →
      ∃ c : ArcColor, Relation.TransGen (noBikernelFig3Digraph.colorDigraph c).Adj v 0 := by
  intro v hv
  simp only [noBikernelFig3Digraph, BicoloredDigraph.colorDigraph]
  fin_cases v <;> simp at hv
  · exact ⟨.one, .single (by decide)⟩
  · exact ⟨.one, .tail (b := 1) (.single (by decide)) (by decide)⟩
  · exact ⟨.one, .single (by decide)⟩
  · exact ⟨.two, .single (by decide)⟩

/-- Verification that `noBikernelFig3Digraph` (Figure 3) has no bikernel by monochromatic paths. -/
theorem noBikernelFig3Digraph_not_hasBikernel : ¬ noBikernelFig3Digraph.HasBikernel := by
  rintro ⟨B, hne, hind, habs, hdom⟩
  have hsub : B.Subsingleton := by
    intro u hu v hv
    by_contra huv
    have hcomp : ∀ a b : Fin 5, a ≠ b →
        noBikernelFig3Digraph.arc1.Adj a b ∨ noBikernelFig3Digraph.arc1.Adj b a ∨
          noBikernelFig3Digraph.arc2.Adj a b ∨ noBikernelFig3Digraph.arc2.Adj b a := by
      intro a b hab
      simp only [noBikernelFig3Digraph]
      fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide
    have hind' := (BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen _ _).mp hind
    rcases hcomp u v huv with h1 | h2 | h3 | h4
    · exact hind' hu hv huv .one (.single h1)
    · exact hind' hv hu (Ne.symm huv) .one (.single h2)
    · exact hind' hu hv huv .two (.single h3)
    · exact hind' hv hu (Ne.symm huv) .two (.single h4)
  obtain ⟨b, hb⟩ := hne
  have hBeq : B = {b} :=
    Set.Subset.antisymm (fun x hx ↦ hsub hx hb) (Set.singleton_subset_iff.mpr hb)
  subst hBeq
  fin_cases b
  · obtain ⟨x, hx, htr⟩ := (BicoloredDigraph.isAbsorbentColor1_iff_transGen _ _).mp habs
      (by simp : (4 : Fin 5) ∉ ({0} : Set (Fin 5)))
    simp only [Set.mem_singleton_iff] at hx; subst hx
    rcases Relation.TransGen.head'_iff.mp htr with ⟨w, hw, -⟩
    simp only [noBikernelFig3Digraph] at hw
    revert w; decide
  · obtain ⟨x, hx, htr⟩ := (BicoloredDigraph.isDominantColor2_iff_transGen _ _).mp hdom
      (by simp : (3 : Fin 5) ∉ ({1} : Set (Fin 5)))
    simp only [Set.mem_singleton_iff] at hx; subst hx
    rcases Relation.TransGen.tail'_iff.mp htr with ⟨w, -, hw⟩
    simp only [noBikernelFig3Digraph] at hw
    revert w; decide
  · obtain ⟨x, hx, htr⟩ := (BicoloredDigraph.isDominantColor2_iff_transGen _ _).mp hdom
      (by simp : (3 : Fin 5) ∉ ({2} : Set (Fin 5)))
    simp only [Set.mem_singleton_iff] at hx; subst hx
    rcases Relation.TransGen.tail'_iff.mp htr with ⟨w, -, hw⟩
    simp only [noBikernelFig3Digraph] at hw
    revert w; decide
  · obtain ⟨x, hx, htr⟩ := (BicoloredDigraph.isDominantColor2_iff_transGen _ _).mp hdom
      (by simp : (1 : Fin 5) ∉ ({3} : Set (Fin 5)))
    simp only [Set.mem_singleton_iff] at hx; subst hx
    rcases Relation.TransGen.tail'_iff.mp htr with ⟨w, -, hw⟩
    simp only [noBikernelFig3Digraph] at hw
    revert w; decide
  · obtain ⟨x, hx, htr⟩ := (BicoloredDigraph.isAbsorbentColor1_iff_transGen _ _).mp habs
      (by simp : (0 : Fin 5) ∉ ({4} : Set (Fin 5)))
    simp only [Set.mem_singleton_iff] at hx; subst hx
    rcases Relation.TransGen.tail'_iff.mp htr with ⟨w, -, hw⟩
    simp only [noBikernelFig3Digraph] at hw
    revert w; decide

end Papers.arxiv_2503_11923
