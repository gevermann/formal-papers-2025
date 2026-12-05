module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan José Montellano-Ballesteros,
   Christian Rubio-Montiel, "On the dib-chromatic number of a digraph", arXiv:2511.08807v1,
   https://arxiv.org/abs/2511.08807. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.MultipartiteTournament
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import PaperLib.Combinatorics.Digraph.TournamentColoring
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.Digraph.Basic

/-!
# Foundations, Existence, and Basic Bipartite Bounds for the `dib`-Chromatic Number

This module formalizes Sections 1–2 and the initial bounds of Section 3 of
Juan José Montellano-Ballesteros and Christian Rubio-Montiel,
*On the dib-chromatic number of a digraph* (`arXiv:2511.08807v1`):

* Definitions of `b⁺`-vertices, `b⁻`-vertices, `b`-vertices, `b`-pairs, `b`-colorings,
  acyclic `b`-colorings, the `dib`-chromatic number `dibChromaticNumber`, and
  `b`-irreducibility (`IsBIrreducible` and the literal last-class variant
  `IsLastClassBIrreducible`).
* Lemma 1: single-class dissolution, symmetric `b`-irreducibility implies
  `b`-coloring (`isBColoring_of_isBIrreducible`), and a `Fin 3` counterexample
  (`symPathFinThree_counterexample_lastClassBIrreducible`) refuting the literal last-class-only
  phrasing in the source.
* Theorem 4: `D.chromaticNumber ≤ dibChromaticNumber D` (`chromaticNumber_le_dibChromaticNumber`)
  and attainment of `dibChromaticNumber`.
* Section 3 foundations (`IsBipartiteWith`, `IsCompleteSymmetricBipartiteOn`,
  `IsOrientationOfCompleteBipartite`, non-neighborhood sets, `minPartDegree`,
  `twoStepBetweenCount`, and bipartite acyclicity criteria).
* Proposition 5, Corollary 6, Lemma 7,
  and Lemma 8.
-/

public section

namespace Papers.arxiv_2511_08807

open Set Finset Relation

variable {V W α : Type*}

/-! ### Section 1–2: `b`-Vertices, `b`-Colorings, and the `dib`-Chromatic Number -/

/-- A vertex `u` is a `b⁺`-vertex with respect to a coloring `c : V → α` of `D` if for every
color `j ≠ c u` there is an out-neighbor `w` of `u` with color `j`. -/
def IsBPlusVertex (D : Digraph V) (c : V → α) (u : V) : Prop :=
  ∀ j : α, j ≠ c u → ∃ w : V, D.Adj u w ∧ c w = j

/-- Definitional unfolding of `IsBPlusVertex`. -/
lemma isBPlusVertex_def (D : Digraph V) (c : V → α) (u : V) :
    IsBPlusVertex D c u = ∀ j : α, j ≠ c u → ∃ w : V, D.Adj u w ∧ c w = j := by rfl

/-- Characterization of `IsBPlusVertex`. -/
theorem isBPlusVertex_iff {D : Digraph V} {c : V → α} {u : V} :
    IsBPlusVertex D c u ↔ ∀ j : α, j ≠ c u → ∃ w : V, D.Adj u w ∧ c w = j := by rfl

/-- A vertex `v` is a `b⁻`-vertex with respect to a coloring `c : V → α` of `D` if for every
color `j ≠ c v` there is an in-neighbor `w` of `v` with color `j`. -/
def IsBMinusVertex (D : Digraph V) (c : V → α) (v : V) : Prop :=
  ∀ j : α, j ≠ c v → ∃ w : V, D.Adj w v ∧ c w = j

/-- Definitional unfolding of `IsBMinusVertex`. -/
lemma isBMinusVertex_def (D : Digraph V) (c : V → α) (v : V) :
    IsBMinusVertex D c v = ∀ j : α, j ≠ c v → ∃ w : V, D.Adj w v ∧ c w = j := by rfl

/-- Characterization of `IsBMinusVertex`. -/
theorem isBMinusVertex_iff {D : Digraph V} {c : V → α} {v : V} :
    IsBMinusVertex D c v ↔ ∀ j : α, j ≠ c v → ∃ w : V, D.Adj w v ∧ c w = j := by rfl

/-- A vertex `x` is a `b`-vertex with respect to `c` if it is both a `b⁺`-vertex and a
`b⁻`-vertex. -/
def IsBVertex (D : Digraph V) (c : V → α) (x : V) : Prop :=
  IsBPlusVertex D c x ∧ IsBMinusVertex D c x

/-- Definitional unfolding of `IsBVertex`. -/
lemma isBVertex_def (D : Digraph V) (c : V → α) (x : V) :
    IsBVertex D c x = (IsBPlusVertex D c x ∧ IsBMinusVertex D c x) := by rfl

/-- Characterization of `IsBVertex`. -/
theorem isBVertex_iff {D : Digraph V} {c : V → α} {x : V} :
    IsBVertex D c x ↔ IsBPlusVertex D c x ∧ IsBMinusVertex D c x := by rfl

/-- A pair `(x, y)` is a `b`-pair for color `i` if both lie in color class `i`, `x` is a
`b⁺`-vertex, and `y` is a `b⁻`-vertex. -/
def IsBPair (D : Digraph V) (c : V → α) (i : α) (x y : V) : Prop :=
  c x = i ∧ c y = i ∧ IsBPlusVertex D c x ∧ IsBMinusVertex D c y

/-- Definitional unfolding of `IsBPair`. -/
lemma isBPair_def (D : Digraph V) (c : V → α) (i : α) (x y : V) :
    IsBPair D c i x y = (c x = i ∧ c y = i ∧ IsBPlusVertex D c x ∧ IsBMinusVertex D c y) := by
  rfl

/-- Characterization of `IsBPair`. -/
theorem isBPair_iff {D : Digraph V} {c : V → α} {i : α} {x y : V} :
    IsBPair D c i x y ↔ c x = i ∧ c y = i ∧ IsBPlusVertex D c x ∧ IsBMinusVertex D c y := by
  rfl

/-- A coloring `c : V → α` is a `b`-coloring of `D` if every color class `i : α` contains a
`b⁺`-vertex and a `b⁻`-vertex (either coinciding as a `b`-vertex or forming a `b`-pair). -/
def IsBColoring (D : Digraph V) (c : V → α) : Prop :=
  ∀ i : α, (∃ x : V, c x = i ∧ IsBPlusVertex D c x) ∧ (∃ y : V, c y = i ∧ IsBMinusVertex D c y)

/-- Definitional unfolding of `IsBColoring`. -/
lemma isBColoring_def (D : Digraph V) (c : V → α) :
    IsBColoring D c =
      ∀ i : α, (∃ x : V, c x = i ∧ IsBPlusVertex D c x) ∧
        (∃ y : V, c y = i ∧ IsBMinusVertex D c y) := by rfl

/-- Characterization of `IsBColoring`. -/
theorem isBColoring_iff {D : Digraph V} {c : V → α} :
    IsBColoring D c ↔
      ∀ i : α, (∃ x : V, c x = i ∧ IsBPlusVertex D c x) ∧
        (∃ y : V, c y = i ∧ IsBMinusVertex D c y) := by rfl

/-- A coloring `c : V → α` is an acyclic `b`-coloring of `D` if it is both an acyclic coloring
and a `b`-coloring. -/
def IsAcyclicBColoring (D : Digraph V) (c : V → α) : Prop :=
  D.IsAcyclicColoring c ∧ IsBColoring D c

/-- Definitional unfolding of `IsAcyclicBColoring`. -/
lemma isAcyclicBColoring_def (D : Digraph V) (c : V → α) :
    IsAcyclicBColoring D c = (D.IsAcyclicColoring c ∧ IsBColoring D c) := by rfl

/-- Characterization of `IsAcyclicBColoring`. -/
theorem isAcyclicBColoring_iff {D : Digraph V} {c : V → α} :
    IsAcyclicBColoring D c ↔ D.IsAcyclicColoring c ∧ IsBColoring D c := by rfl

/-- `D` admits an acyclic `b`-coloring with `k` colors. -/
def AcyclicBColorable (D : Digraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, IsAcyclicBColoring D c

/-- Definitional unfolding of `AcyclicBColorable`. -/
lemma acyclicBColorable_def (D : Digraph V) (k : ℕ) :
    AcyclicBColorable D k = ∃ c : V → Fin k, IsAcyclicBColoring D c := by rfl

/-- Characterization of `AcyclicBColorable`. -/
theorem acyclicBColorable_iff {D : Digraph V} {k : ℕ} :
    AcyclicBColorable D k ↔ ∃ c : V → Fin k, IsAcyclicBColoring D c := by rfl

/-- The `dib`-chromatic number of a digraph `D`: the supremum (maximum for finite loopless `D`)
of all `k : ℕ` such that `D` admits an acyclic `b`-coloring with `k` colors. -/
noncomputable def dibChromaticNumber (D : Digraph V) : ℕ :=
  sSup {k : ℕ | AcyclicBColorable D k}

/-- Definitional unfolding of `dibChromaticNumber`. -/
lemma dibChromaticNumber_def (D : Digraph V) :
    dibChromaticNumber D = sSup {k : ℕ | AcyclicBColorable D k} := by rfl

/-- Reversing `D` swaps `b⁺`-vertices and `b⁻`-vertices. -/
@[simp]
theorem isBPlusVertex_reverse_iff {D : Digraph V} {c : V → α} {u : V} :
    IsBPlusVertex D.reverse c u ↔ IsBMinusVertex D c u := by rfl

/-- Reversing `D` swaps `b⁻`-vertices and `b⁺`-vertices. -/
@[simp]
theorem isBMinusVertex_reverse_iff {D : Digraph V} {c : V → α} {v : V} :
    IsBMinusVertex D.reverse c v ↔ IsBPlusVertex D c v := by rfl

/-- Reversing `D` preserves `b`-vertices. -/
@[simp]
theorem isBVertex_reverse_iff {D : Digraph V} {c : V → α} {x : V} :
    IsBVertex D.reverse c x ↔ IsBVertex D c x := by
  simp [isBVertex_iff, and_comm]

/-- Reversing `D` preserves `b`-colorings. -/
@[simp]
theorem isBColoring_reverse_iff {D : Digraph V} {c : V → α} :
    IsBColoring D.reverse c ↔ IsBColoring D c := by
  simp [isBColoring_iff, and_comm]

/-- Reversing `D` preserves acyclic `b`-colorings. -/
@[simp]
theorem isAcyclicBColoring_reverse_iff {D : Digraph V} {c : V → α} :
    IsAcyclicBColoring D.reverse c ↔ IsAcyclicBColoring D c := by
  rw [isAcyclicBColoring_iff, isAcyclicBColoring_iff, Digraph.isAcyclicColoring_reverse_iff,
    isBColoring_reverse_iff]

/-- Reversing `D` preserves acyclic `b`-colorability. -/
@[simp]
theorem acyclicBColorable_reverse_iff {D : Digraph V} {k : ℕ} :
    AcyclicBColorable D.reverse k ↔ AcyclicBColorable D k := by
  rw [acyclicBColorable_iff, acyclicBColorable_iff]
  simp only [isAcyclicBColoring_reverse_iff]

/-- Reversing `D` preserves the `dib`-chromatic number. -/
@[simp]
theorem dibChromaticNumber_reverse (D : Digraph V) :
    dibChromaticNumber D.reverse = dibChromaticNumber D := by
  simp only [dibChromaticNumber_def, acyclicBColorable_reverse_iff]

/-- Reindexing colors along an equivalence preserves `b⁺`-vertices. -/
theorem IsBPlusVertex.comp_equiv {β : Type*} {D : Digraph V} {c : V → α} {u : V}
    (hu : IsBPlusVertex D c u) (e : α ≃ β) : IsBPlusVertex D (e ∘ c) u := by
  intro j hj
  have hj' : e.symm j ≠ c u := fun h => hj (by simpa [Function.comp_apply] using congrArg e h)
  obtain ⟨w, hwu, hcw⟩ := hu (e.symm j) hj'
  exact ⟨w, hwu, by simp [Function.comp_apply, hcw]⟩

/-- Reindexing colors along an equivalence preserves `b⁻`-vertices. -/
theorem IsBMinusVertex.comp_equiv {β : Type*} {D : Digraph V} {c : V → α} {v : V}
    (hv : IsBMinusVertex D c v) (e : α ≃ β) : IsBMinusVertex D (e ∘ c) v :=
  IsBPlusVertex.comp_equiv (D := D.reverse) hv e

/-- Reindexing colors along an equivalence preserves `b`-colorings. -/
theorem IsBColoring.comp_equiv {β : Type*} {D : Digraph V} {c : V → α}
    (hc : IsBColoring D c) (e : α ≃ β) : IsBColoring D (e ∘ c) := by
  intro j
  obtain ⟨⟨x, hcx, hxp⟩, ⟨y, hcy, hym⟩⟩ := hc (e.symm j)
  exact ⟨⟨x, by simp [hcx], hxp.comp_equiv e⟩, ⟨y, by simp [hcy], hym.comp_equiv e⟩⟩

/-- Reindexing colors along an equivalence preserves acyclic `b`-colorings. -/
theorem IsAcyclicBColoring.comp_equiv {β : Type*} {D : Digraph V} {c : V → α}
    (hc : IsAcyclicBColoring D c) (e : α ≃ β) : IsAcyclicBColoring D (e ∘ c) :=
  ⟨hc.1.comp_injective e.injective, hc.2.comp_equiv e⟩

/-- Every `b`-coloring is surjective onto its color set. -/
theorem IsBColoring.surjective {D : Digraph V} {c : V → α} (hc : IsBColoring D c) :
    Function.Surjective c := by
  intro i
  obtain ⟨⟨x, hcx, _⟩, _⟩ := hc i
  exact ⟨x, hcx⟩

/-- Every acyclic `b`-coloring of a finite digraph uses at most `Fintype.card V` colors. -/
theorem AcyclicBColorable.le_card [Fintype V] {D : Digraph V} {k : ℕ}
    (h : AcyclicBColorable D k) : k ≤ Fintype.card V := by
  obtain ⟨c, _, hbc⟩ := h
  have hle := Fintype.card_le_of_surjective c hbc.surjective
  simpa using hle

/-- The set of achievable acyclic `b`-coloring counts is bounded above for finite `V`. -/
theorem bddAbove_acyclicBColorable [Finite V] (D : Digraph V) :
    BddAbove {k : ℕ | AcyclicBColorable D k} := by
  have := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ hk => hk.le_card⟩

/-- If `D` admits an acyclic `b`-coloring with `k` colors on a finite vertex set, then
`k ≤ dibChromaticNumber D`. -/
theorem le_dibChromaticNumber_of_acyclicBColorable [Finite V] {D : Digraph V} {k : ℕ}
    (h : AcyclicBColorable D k) : k ≤ dibChromaticNumber D :=
  le_csSup (bddAbove_acyclicBColorable D) h

/-- For finite `V`, `dibChromaticNumber D ≤ Fintype.card V`. -/
theorem dibChromaticNumber_le_card [Fintype V] (D : Digraph V) :
    dibChromaticNumber D ≤ Fintype.card V := by
  by_cases hne : {k : ℕ | AcyclicBColorable D k}.Nonempty
  · exact csSup_le hne (fun _ hk => hk.le_card)
  · rw [dibChromaticNumber_def, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

/-- For finite `V`, `dibChromaticNumber D ≤ m` holds whenever every acyclic `b`-coloring uses at
most `m` colors. -/
theorem dibChromaticNumber_le_of_forall {D : Digraph V} {m : ℕ}
    (h : ∀ k : ℕ, AcyclicBColorable D k → k ≤ m) : dibChromaticNumber D ≤ m := by
  by_cases hne : {k : ℕ | AcyclicBColorable D k}.Nonempty
  · exact csSup_le hne h
  · rw [dibChromaticNumber_def, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

/-- On an empty vertex type, `dibChromaticNumber D = 0`. -/
theorem dibChromaticNumber_of_isEmpty [IsEmpty V] (D : Digraph V) :
    dibChromaticNumber D = 0 := by
  have := Fintype.ofFinite V
  exact Nat.eq_zero_of_le_zero (by simpa using dibChromaticNumber_le_card D)

/-- In any `b`-coloring with `k` colors, every `b⁺`-vertex has out-degree at least `k - 1`. -/
theorem IsBPlusVertex.pred_le_outDegree [Fintype V] {D : Digraph V} {k : ℕ}
    {c : V → Fin k} {u : V} (hu : IsBPlusVertex D c u) : k - 1 ≤ D.outDegree u := by
  classical
  have hsub : (Finset.univ.erase (c u)) ⊆ (D.outNeighborSet u).toFinset.image c := by
    intro j hj
    have hne : j ≠ c u := Finset.ne_of_mem_erase hj
    obtain ⟨w, hwu, hcw⟩ := hu j hne
    exact Finset.mem_image.mpr ⟨w, by simpa [Digraph.mem_outNeighborSet_iff] using hwu, hcw⟩
  have hcard : (Finset.univ.erase (c u)).card ≤ ((D.outNeighborSet u).toFinset.image c).card :=
    Finset.card_le_card hsub
  have himg : ((D.outNeighborSet u).toFinset.image c).card ≤ (D.outNeighborSet u).toFinset.card :=
    Finset.card_image_le
  have hdeg : (D.outNeighborSet u).toFinset.card = D.outDegree u := by
    rw [Digraph.outDegree_eq_ncard, Set.ncard_eq_toFinset_card']
  have herase : (Finset.univ.erase (c u)).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- In any `b`-coloring with `k` colors, every `b⁻`-vertex has in-degree at least `k - 1`. -/
theorem IsBMinusVertex.pred_le_inDegree [Fintype V] {D : Digraph V} {k : ℕ}
    {c : V → Fin k} {v : V} (hv : IsBMinusVertex D c v) : k - 1 ≤ D.inDegree v := by
  simpa [Digraph.outDegree_reverse] using
    (IsBPlusVertex.pred_le_outDegree (D := D.reverse) hv)

/-- Degree upper bound: if every vertex has out-degree at most `d`, then
`dibChromaticNumber D ≤ d + 1`. -/
theorem dibChromaticNumber_le_of_forall_outDegree_le [Fintype V] {D : Digraph V} {d : ℕ}
    (hd : ∀ v : V, D.outDegree v ≤ d) : dibChromaticNumber D ≤ d + 1 := by
  refine dibChromaticNumber_le_of_forall fun k hk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact Nat.zero_le _
  · obtain ⟨c, _, hbc⟩ := hk
    obtain ⟨⟨x, _, hxp⟩, _⟩ := hbc ⟨0, hkpos⟩
    have h1 := hxp.pred_le_outDegree
    have h2 := hd x
    omega

/-- In-degree upper bound: if every vertex has in-degree at most `d`, then
`dibChromaticNumber D ≤ d + 1`. -/
theorem dibChromaticNumber_le_of_forall_inDegree_le [Fintype V] {D : Digraph V} {d : ℕ}
    (hd : ∀ v : V, D.inDegree v ≤ d) : dibChromaticNumber D ≤ d + 1 := by
  rw [← dibChromaticNumber_reverse]
  exact dibChromaticNumber_le_of_forall_outDegree_le fun v => by
    simpa [Digraph.outDegree_reverse] using hd v

/-- Digraph isomorphisms preserve `dibChromaticNumber`. -/
theorem Digraph.Iso.dibChromaticNumber_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    dibChromaticNumber D = dibChromaticNumber E := by
  have hiff : ∀ k : ℕ, AcyclicBColorable D k ↔ AcyclicBColorable E k := by
    intro k
    constructor
    · rintro ⟨c, hac, hbc⟩
      refine ⟨c ∘ φ.symm, Digraph.Iso.isAcyclicColoring_comp (D := E) (E := D) φ.symm hac, ?_⟩
      intro i
      obtain ⟨⟨x, hcx, hxp⟩, ⟨y, hcy, hym⟩⟩ := hbc i
      refine ⟨⟨φ x, by simp [hcx], fun j hj => ?_⟩, ⟨φ y, by simp [hcy], fun j hj => ?_⟩⟩
      · obtain ⟨w, hxw, hcw⟩ := hxp j (by simpa using hj)
        exact ⟨φ w, (φ.map_rel_iff).mpr hxw, by simp [hcw]⟩
      · obtain ⟨w, hwy, hcw⟩ := hym j (by simpa using hj)
        exact ⟨φ w, (φ.map_rel_iff).mpr hwy, by simp [hcw]⟩
    · rintro ⟨c, hac, hbc⟩
      refine ⟨c ∘ φ, Digraph.Iso.isAcyclicColoring_comp (D := D) (E := E) φ hac, ?_⟩
      intro i
      obtain ⟨⟨x, hcx, hxp⟩, ⟨y, hcy, hym⟩⟩ := hbc i
      refine ⟨⟨φ.symm x, by simp [hcx], fun j hj => ?_⟩,
        ⟨φ.symm y, by simp [hcy], fun j hj => ?_⟩⟩
      · obtain ⟨w, hxw, hcw⟩ := hxp j (by simpa using hj)
        exact ⟨φ.symm w, (φ.symm.map_rel_iff).mpr hxw, by simp [hcw]⟩
      · obtain ⟨w, hwy, hcw⟩ := hym j (by simpa using hj)
        exact ⟨φ.symm w, (φ.symm.map_rel_iff).mpr hwy, by simp [hcw]⟩
  simp only [dibChromaticNumber_def, hiff]

/-! ### Section 2: `b`-Irreducibility, Lemma 1, and Theorem 4 -/

/-- Literal source phrasing of `b`-irreducibility (Section 2, line 67): an acyclic coloring
`c : V → Fin (r + 1)` is last-class `b`-irreducible if the last color class `Fin.last r` cannot
be dissolved into the remaining `r` colors while preserving all earlier classes. -/
def IsLastClassBIrreducible (D : Digraph V) {r : ℕ} (c : V → Fin (r + 1)) : Prop :=
  D.IsAcyclicColoring c ∧
    ¬ ∃ c' : V → Fin r, D.IsAcyclicColoring c' ∧
      ∀ i : Fin r, c ⁻¹' {i.castSucc} ⊆ c' ⁻¹' {i}

/-- Definitional unfolding of `IsLastClassBIrreducible`. -/
lemma isLastClassBIrreducible_def (D : Digraph V) {r : ℕ} (c : V → Fin (r + 1)) :
    IsLastClassBIrreducible D c =
      (D.IsAcyclicColoring c ∧
        ¬ ∃ c' : V → Fin r, D.IsAcyclicColoring c' ∧
          ∀ i : Fin r, c ⁻¹' {i.castSucc} ⊆ c' ⁻¹' {i}) := by rfl

/-- Symmetric `b`-irreducibility (repaired Definition for Lemma 1): an acyclic coloring
`c : V → Fin (r + 1)` is `b`-irreducible if *no* color class `k : Fin (r + 1)` can be dissolved
into the remaining `r` colors `{j // j ≠ k}` while preserving every other color class. -/
def IsBIrreducible (D : Digraph V) {r : ℕ} (c : V → Fin (r + 1)) : Prop :=
  D.IsAcyclicColoring c ∧
    ∀ k : Fin (r + 1), ¬ ∃ c' : V → {j : Fin (r + 1) // j ≠ k}, D.IsAcyclicColoring c' ∧
      ∀ j : {j : Fin (r + 1) // j ≠ k}, c ⁻¹' {j.1} ⊆ c' ⁻¹' {j}

/-- Definitional unfolding of `IsBIrreducible`. -/
lemma isBIrreducible_def (D : Digraph V) {r : ℕ} (c : V → Fin (r + 1)) :
    IsBIrreducible D c =
      (D.IsAcyclicColoring c ∧
        ∀ k : Fin (r + 1), ¬ ∃ c' : V → {j : Fin (r + 1) // j ≠ k}, D.IsAcyclicColoring c' ∧
          ∀ j : {j : Fin (r + 1) // j ≠ k}, c ⁻¹' {j.1} ⊆ c' ⁻¹' {j}) := by rfl

/-- Helper: if a color class `k` of an acyclic coloring `c` has no `b⁺`-vertex or no `b⁻`-vertex
(Claim 2 inside Lemma 1, line 84), then either every vertex in class `k` misses some out-color
`≠ k`, or every vertex in class `k` misses some in-color `≠ k`. -/
theorem forall_exists_missing_out_or_in {D : Digraph V} {c : V → α} {k : α}
    (h : ¬ ((∃ x : V, c x = k ∧ IsBPlusVertex D c x) ∧
      (∃ y : V, c y = k ∧ IsBMinusVertex D c y))) :
    (∀ x : V, c x = k → ∃ j : α, j ≠ k ∧ ∀ w : V, D.Adj x w → c w ≠ j) ∨
    (∀ x : V, c x = k → ∃ j : α, j ≠ k ∧ ∀ w : V, D.Adj w x → c w ≠ j) := by
  by_cases hplus : ∃ x : V, c x = k ∧ IsBPlusVertex D c x
  · right
    intro x hcx
    have hnot : ¬ IsBMinusVertex D c x := fun hx => h ⟨hplus, ⟨x, hcx, hx⟩⟩
    rw [isBMinusVertex_iff] at hnot
    push Not at hnot
    obtain ⟨j, hj, hno⟩ := hnot
    exact ⟨j, by simpa [hcx] using hj, fun w hw => hno w hw⟩
  · left
    intro x hcx
    have hnot : ¬ IsBPlusVertex D c x := fun hx => hplus ⟨x, hcx, hx⟩
    rw [isBPlusVertex_iff] at hnot
    push Not at hnot
    obtain ⟨j, hj, hno⟩ := hnot
    exact ⟨j, by simpa [hcx] using hj, fun w hw => hno w hw⟩

/-- Helper for Claim 3 inside Lemma 1 (line 97): adding vertices `B` to an acyclic set `A` with no
arcs from `B` to `A` preserves acyclicity whenever `D[B]` is acyclic. -/
theorem isAcyclic_induce_union_of_no_arcs_from {D : Digraph V} {A B : Set V}
    (hA : (D.induce A).IsAcyclic) (hB : (D.induce B).IsAcyclic)
    (hno : ∀ b ∈ B, ∀ a ∈ A, ¬ D.Adj b a) : (D.induce (A ∪ B)).IsAcyclic := by
  rw [Digraph.isAcyclic_iff] at hA hB ⊢
  intro ⟨x, hx⟩ hcycle
  have hstayB : ∀ u v : ↑(A ∪ B), TransGen (D.induce (A ∪ B)).Adj u v →
      ∀ huB : u.1 ∈ B, ∃ hvB : v.1 ∈ B, TransGen (D.induce B).Adj ⟨u.1, huB⟩ ⟨v.1, hvB⟩ := by
    intro u v huv
    induction huv with
    | @single z hadj =>
      intro huB
      have hadj' : D.Adj u.1 z.1 := Digraph.induce_adj.mp hadj
      have hzB : z.1 ∈ B := by
        rcases z.2 with hzA | hzB
        · exact False.elim (hno u.1 huB z.1 hzA hadj')
        · exact hzB
      exact ⟨hzB, TransGen.single (Digraph.induce_adj.mpr hadj')⟩
    | @tail w z _ hstep ih =>
      intro huB
      obtain ⟨hwB, hwalk⟩ := ih huB
      have hstep' : D.Adj w.1 z.1 := Digraph.induce_adj.mp hstep
      have hzB : z.1 ∈ B := by
        rcases z.2 with hzA | hzB
        · exact False.elim (hno w.1 hwB z.1 hzA hstep')
        · exact hzB
      exact ⟨hzB, TransGen.tail hwalk (Digraph.induce_adj.mpr hstep')⟩
  by_cases hxB : x ∈ B
  · obtain ⟨_, hwalk⟩ := hstayB ⟨x, hx⟩ ⟨x, hx⟩ hcycle hxB
    exact hB ⟨x, hxB⟩ hwalk
  · have hxA : x ∈ A := hx.resolve_right hxB
    have hstayA : ∀ u v : ↑(A ∪ B), TransGen (D.induce (A ∪ B)).Adj u v →
        ∀ (hvnotB : v.1 ∉ B) (huA : u.1 ∈ A),
        TransGen (D.induce A).Adj ⟨u.1, huA⟩ ⟨v.1, v.2.resolve_right hvnotB⟩ := by
      intro u v huv
      induction huv with
      | @single z hadj =>
        intro _ _
        have h' : D.Adj u.1 z.1 := Digraph.induce_adj.mp hadj
        exact TransGen.single (Digraph.induce_adj.mpr h')
      | @tail w z _ hstep ih =>
        intro hznotB huA
        have hstep' : D.Adj w.1 z.1 := Digraph.induce_adj.mp hstep
        have hwB : w.1 ∉ B := fun hwB =>
          hno w.1 hwB z.1 (z.2.resolve_right hznotB) hstep'
        exact TransGen.tail (ih hwB huA) (Digraph.induce_adj.mpr hstep')
    exact hA ⟨x, hxA⟩ (hstayA ⟨x, hx⟩ ⟨x, hx⟩ hcycle hxB hxA)

/-- Inducing on a subset of an acyclic induced subdigraph is acyclic. -/
theorem isAcyclic_induce_subset {D : Digraph V} {S T : Set V} (hST : S ⊆ T)
    (hT : (D.induce T).IsAcyclic) : (D.induce S).IsAcyclic := by
  rw [Digraph.isAcyclic_iff] at hT ⊢
  intro ⟨x, hx⟩ hcyc
  have hlift : ∀ u v : S, TransGen (D.induce S).Adj u v →
      TransGen (D.induce T).Adj ⟨u.1, hST u.2⟩ ⟨v.1, hST v.2⟩ := by
    intro u v huv
    induction huv with
    | @single z h =>
      have h' : D.Adj u.1 z.1 := Digraph.induce_adj.mp h
      exact TransGen.single (Digraph.induce_adj.mpr h')
    | @tail w z _ h ih =>
      have h' : D.Adj w.1 z.1 := Digraph.induce_adj.mp h
      exact TransGen.tail ih (Digraph.induce_adj.mpr h')
  exact hT ⟨x, hST hx⟩ (hlift ⟨x, hx⟩ ⟨x, hx⟩ hcyc)

/-- Reversing commutes with inducing a subdigraph. -/
theorem reverse_induce_eq {D : Digraph V} (S : Set V) :
    (D.induce S).reverse = D.reverse.induce S := by
  ext u v
  simp [Digraph.induce_adj]

/-- Dual helper: adding vertices `B` to an acyclic set `A` with no arcs from `A` to `B`
preserves acyclicity whenever `D[B]` is acyclic. -/
theorem isAcyclic_induce_union_of_no_arcs_to {D : Digraph V} {A B : Set V}
    (hA : (D.induce A).IsAcyclic) (hB : (D.induce B).IsAcyclic)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ D.Adj a b) : (D.induce (A ∪ B)).IsAcyclic := by
  rw [← Digraph.isAcyclic_reverse_iff, reverse_induce_eq]
  exact isAcyclic_induce_union_of_no_arcs_from
    (by rwa [← reverse_induce_eq, Digraph.isAcyclic_reverse_iff])
    (by rwa [← reverse_induce_eq, Digraph.isAcyclic_reverse_iff])
    (fun b hb a ha hba => hno a ha b hb hba)

/-- Single-class dissolution lemma (core of Lemma 1): if `c : V → α` is an
acyclic coloring and color class `k : α` lacks a `b⁺`-vertex or lacks a `b⁻`-vertex, then class
`k` can be dissolved into the remaining colors `{j : α // j ≠ k}` to produce an acyclic coloring
`c'` that preserves every other color class. -/
theorem exists_dissolve_color_of_not_hasBPlus_or_not_hasBMinus {D : Digraph V} {c : V → α}
    (hac : D.IsAcyclicColoring c) {k : α}
    (hk : ¬ ((∃ x : V, c x = k ∧ IsBPlusVertex D c x) ∧
      (∃ y : V, c y = k ∧ IsBMinusVertex D c y))) :
    ∃ c' : V → {j : α // j ≠ k}, D.IsAcyclicColoring c' ∧
      ∀ j : {j : α // j ≠ k}, c ⁻¹' {j.1} ⊆ c' ⁻¹' {j} := by
  classical
  have hac_iff := Digraph.isAcyclicColoring_iff.mp hac
  rcases forall_exists_missing_out_or_in hk with hout | hin
  · let f : {x : V // c x = k} → {j : α // j ≠ k} := fun x =>
      ⟨(hout x.1 x.2).choose, (hout x.1 x.2).choose_spec.1⟩
    let c' : V → {j : α // j ≠ k} := fun x =>
      if hx : c x = k then f ⟨x, hx⟩ else ⟨c x, hx⟩
    refine ⟨c', ?_, ?_⟩
    · rw [Digraph.isAcyclicColoring_iff]
      intro j
      let A := c ⁻¹' {j.1}
      let B := {x : V | ∃ hx : c x = k, f ⟨x, hx⟩ = j}
      have hpre : c' ⁻¹' {j} = A ∪ B := by
        ext x
        simp only [Set.mem_preimage, Set.mem_union, A, B, c']
        by_cases hx : c x = k
        · simp [hx, j.2.symm]
        · simp [hx, Subtype.ext_iff]
      rw [hpre]
      have hA : (D.induce A).IsAcyclic := hac_iff j.1
      have hB : (D.induce B).IsAcyclic :=
        isAcyclic_induce_subset (fun _ ⟨hx, _⟩ => hx) (hac_iff k)
      refine isAcyclic_induce_union_of_no_arcs_from hA hB ?_
      intro b ⟨hb, hfb⟩ a ha hba
      have hspec := (hout b hb).choose_spec.2 a hba
      have hfj : (hout b hb).choose = j.1 := congrArg Subtype.val hfb
      exact hspec (by simpa [A, hfj] using ha)
    · intro j x hx
      have hcx : c x = j.1 := hx
      have hne : c x ≠ k := by rw [hcx]; exact j.2
      simp only [Set.mem_preimage, Set.mem_singleton_iff, c', dite_eq_right hne]
      exact Subtype.ext hcx
  · let f : {x : V // c x = k} → {j : α // j ≠ k} := fun x =>
      ⟨(hin x.1 x.2).choose, (hin x.1 x.2).choose_spec.1⟩
    let c' : V → {j : α // j ≠ k} := fun x =>
      if hx : c x = k then f ⟨x, hx⟩ else ⟨c x, hx⟩
    refine ⟨c', ?_, ?_⟩
    · rw [Digraph.isAcyclicColoring_iff]
      intro j
      let A := c ⁻¹' {j.1}
      let B := {x : V | ∃ hx : c x = k, f ⟨x, hx⟩ = j}
      have hpre : c' ⁻¹' {j} = A ∪ B := by
        ext x
        simp only [Set.mem_preimage, Set.mem_union, A, B, c']
        by_cases hx : c x = k
        · simp [hx, j.2.symm]
        · simp [hx, Subtype.ext_iff]
      rw [hpre]
      have hA : (D.induce A).IsAcyclic := hac_iff j.1
      have hB : (D.induce B).IsAcyclic :=
        isAcyclic_induce_subset (fun _ ⟨hx, _⟩ => hx) (hac_iff k)
      refine isAcyclic_induce_union_of_no_arcs_to hA hB ?_
      intro a ha b ⟨hb, hfb⟩ hab
      have hspec := (hin b hb).choose_spec.2 a hab
      have hfj : (hin b hb).choose = j.1 := congrArg Subtype.val hfb
      exact hspec (by simpa [A, hfj] using ha)
    · intro j x hx
      have hcx : c x = j.1 := hx
      have hne : c x ≠ k := by rw [hcx]; exact j.2
      simp only [Set.mem_preimage, Set.mem_singleton_iff, c', dite_eq_right hne]
      exact Subtype.ext hcx

/-- Lemma 1 (`\label{existe}`, repaired symmetric form): if an acyclic coloring
`c : V → Fin (r + 1)` is `b`-irreducible (no color class can be dissolved into the remaining `r`
colors), then `c` is a `b`-coloring of `D`. -/
theorem isBColoring_of_isBIrreducible {D : Digraph V} {r : ℕ} {c : V → Fin (r + 1)}
    (hirr : IsBIrreducible D c) : IsBColoring D c := by
  intro k
  by_contra hk
  exact hirr.2 k (exists_dissolve_color_of_not_hasBPlus_or_not_hasBMinus hirr.1 hk)

/-- Exact last-class conclusion of Lemma 1 under the literal last-class-only definition: if `c` is
last-class `b`-irreducible, then the last color class `Fin.last r` has a `b⁺`-vertex and a
`b⁻`-vertex. -/
theorem last_class_has_bPair_of_isLastClassBIrreducible {D : Digraph V} {r : ℕ}
    {c : V → Fin (r + 1)} (hirr : IsLastClassBIrreducible D c) :
    (∃ x : V, c x = Fin.last r ∧ IsBPlusVertex D c x) ∧
    (∃ y : V, c y = Fin.last r ∧ IsBMinusVertex D c y) := by
  by_contra hk
  obtain ⟨c', hac', hsub⟩ := exists_dissolve_color_of_not_hasBPlus_or_not_hasBMinus hirr.1 hk
  let e : {j : Fin (r + 1) // j ≠ Fin.last r} ≃ Fin r :=
    { toFun := fun j => ⟨j.1.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp j.1.2)
        (fun h => j.2 (Fin.ext h))⟩
      invFun := fun i => ⟨i.castSucc, Fin.castSucc_ne_last i⟩
      left_inv := fun j => by ext; rfl
      right_inv := fun i => by ext; rfl }
  refine hirr.2 ⟨e ∘ c', hac'.comp_injective e.injective, ?_⟩
  intro i x hx
  have h1 : x ∈ c' ⁻¹' {e.symm i} := hsub (e.symm i) hx
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] at h1 ⊢
  rw [h1, e.apply_symm_apply]

/-- Symmetric path on `Fin 3` with digons `0 ↔ 1` and `1 ↔ 2` (and no arc between `0` and `2`),
used to refute the literal last-class-only phrasing of Lemma 1. -/
def symPathFinThree : Digraph (Fin 3) :=
  ⟨fun u v => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)⟩

/-- Adjacency characterization of `symPathFinThree`. -/
@[simp]
theorem symPathFinThree_adj (u v : Fin 3) :
    symPathFinThree.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by rfl

/-- `symPathFinThree` is loopless. -/
theorem isLoopless_symPathFinThree : symPathFinThree.IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro v
  fin_cases v <;> simp

/-- Counterexample to the literal last-class-only phrasing of Lemma 1 (`\label{existe}`, lines
67 and 75–76): on the finite loopless digraph `symPathFinThree`, the 3-coloring `0 ↦ 0, 2 ↦ 1,
1 ↦ 2` is acyclic and last-class `b`-irreducible, yet is not a `b`-coloring because color class `0`
(`{0}`) has no arc to color class `1` (`{2}`). -/
theorem symPathFinThree_counterexample_lastClassBIrreducible :
    ∃ c : Fin 3 → Fin 3,
      symPathFinThree.IsLoopless ∧
      IsLastClassBIrreducible symPathFinThree c ∧
      ¬ IsBColoring symPathFinThree c := by
  let c : Fin 3 → Fin 3 := fun
    | 0 => 0
    | 1 => 2
    | 2 => 1
  refine ⟨c, isLoopless_symPathFinThree, ⟨?_, ?_⟩, ?_⟩
  · rw [Digraph.isAcyclicColoring_iff]
    intro a
    rw [Digraph.isAcyclic_iff]
    rintro ⟨x, hx⟩ hcyc
    have hno : ∀ u v : ↑(c ⁻¹' {a}), ¬ (symPathFinThree.induce (c ⁻¹' {a})).Adj u v := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ hadj
      have hadj' : symPathFinThree.Adj u v := Digraph.induce_adj.mp hadj
      have hce : c u = c v := hu.trans hv.symm
      fin_cases u <;> fin_cases v <;> simp [c] at hce hadj'
    cases hcyc with
    | single hadj => exact hno _ _ hadj
    | tail _ hadj => exact hno _ _ hadj
  · rintro ⟨c', hac', hsub⟩
    have hc0 : c' 0 = 0 := hsub 0 (by simp [c])
    have hc2 : c' 2 = 1 := hsub 1 (by simp [c])
    have hac_iff := Digraph.isAcyclicColoring_iff.mp hac'
    cases h1 : c' 1 using Fin.cases with
    | zero =>
      have h01 : (symPathFinThree.induce (c' ⁻¹' {0})).Adj ⟨0, hc0⟩ ⟨1, h1⟩ :=
        Digraph.induce_adj.mpr (by simp)
      have h10 : (symPathFinThree.induce (c' ⁻¹' {0})).Adj ⟨1, h1⟩ ⟨0, hc0⟩ :=
        Digraph.induce_adj.mpr (by simp)
      exact (Digraph.isAcyclic_iff.mp (hac_iff 0)) ⟨0, hc0⟩
        (TransGen.tail (TransGen.single h01) h10)
    | succ j =>
      have hj0 : j = 0 := Fin.eq_zero j
      subst hj0
      have h21 : (symPathFinThree.induce (c' ⁻¹' {1})).Adj ⟨2, hc2⟩ ⟨1, h1⟩ :=
        Digraph.induce_adj.mpr (by simp)
      have h12 : (symPathFinThree.induce (c' ⁻¹' {1})).Adj ⟨1, h1⟩ ⟨2, hc2⟩ :=
        Digraph.induce_adj.mpr (by simp)
      exact (Digraph.isAcyclic_iff.mp (hac_iff 1)) ⟨2, hc2⟩
        (TransGen.tail (TransGen.single h21) h12)
  · intro hbc
    obtain ⟨⟨x, hcx, hxp⟩, _⟩ := hbc 0
    have hx0 : x = 0 := by fin_cases x <;> simp [c] at hcx ⊢
    subst hx0
    obtain ⟨w, h0w, hcw⟩ := hxp 1 (by decide)
    fin_cases w <;> simp [c] at h0w hcw

/-- Theorem 4 (lines 103–108): for every finite loopless digraph `D`, the dichromatic number
`D.chromaticNumber` is at most the `dib`-chromatic number `dibChromaticNumber D`. -/
theorem chromaticNumber_le_dibChromaticNumber [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.chromaticNumber ≤ dibChromaticNumber D := by
  have hac_dc : D.AcyclicColorable D.chromaticNumber :=
    Digraph.acyclicColorable_chromaticNumber_of_ne_top (Digraph.echromaticNumber_ne_top hD)
  rcases Nat.eq_zero_or_pos D.chromaticNumber with hdc0 | hdcpos
  · omega
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdcpos)
    rw [hr] at hac_dc ⊢
    obtain ⟨c, hac⟩ := Digraph.acyclicColorable_iff.mp hac_dc
    have hirr : IsBIrreducible D c := by
      refine ⟨hac, fun k hdis => ?_⟩
      obtain ⟨c', hac', _⟩ := hdis
      let e : {j : Fin (r + 1) // j ≠ k} ≃ Fin r :=
        Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl])
      have hcolr : D.AcyclicColorable r :=
        Digraph.acyclicColorable_iff.mpr ⟨e ∘ c', hac'.comp_injective e.injective⟩
      have hle : D.chromaticNumber ≤ r :=
        (Digraph.chromaticNumber_le_iff_acyclicColorable hD).mpr hcolr
      omega
    exact le_dibChromaticNumber_of_acyclicBColorable ⟨c, hac, isBColoring_of_isBIrreducible hirr⟩

/-- Existence of an acyclic `b`-coloring attaining `dibChromaticNumber D` for any finite loopless
digraph `D`. -/
theorem acyclicBColorable_dibChromaticNumber [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    AcyclicBColorable D (dibChromaticNumber D) := by
  have hne : {k : ℕ | AcyclicBColorable D k}.Nonempty := by
    rcases isEmpty_or_nonempty V with hE | hNE
    · refine ⟨0, Fin.elim0 ∘ IsEmpty.elim hE, ?_, fun i => Fin.elim0 i⟩
      rw [Digraph.isAcyclicColoring_iff]
      intro a; exact Fin.elim0 a
    · have hdc_pos : 0 < D.chromaticNumber := by
        by_contra h0
        have hdc0 : D.chromaticNumber = 0 := Nat.eq_zero_of_not_pos h0
        have hac0 : D.AcyclicColorable 0 :=
          (Digraph.chromaticNumber_le_iff_acyclicColorable hD).mp (by omega)
        exact not_isEmpty_of_nonempty V (Digraph.acyclicColorable_zero_iff.mp hac0)
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdc_pos)
      have hac_dc :=
        Digraph.acyclicColorable_chromaticNumber_of_ne_top (Digraph.echromaticNumber_ne_top hD)
      rw [hr] at hac_dc
      obtain ⟨c, hac⟩ := Digraph.acyclicColorable_iff.mp hac_dc
      refine ⟨r + 1, c, hac, isBColoring_of_isBIrreducible ⟨hac, fun k hdis => ?_⟩⟩
      obtain ⟨c', hac', _⟩ := hdis
      let e : {j : Fin (r + 1) // j ≠ k} ≃ Fin r :=
        Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl])
      have hcolr : D.AcyclicColorable r :=
        Digraph.acyclicColorable_iff.mpr ⟨e ∘ c', hac'.comp_injective e.injective⟩
      have hle : D.chromaticNumber ≤ r :=
        (Digraph.chromaticNumber_le_iff_acyclicColorable hD).mpr hcolr
      omega
  exact Nat.sSup_mem hne (bddAbove_acyclicBColorable D)

/-- Every nonempty finite loopless digraph satisfies `1 ≤ dibChromaticNumber D`. -/
theorem one_le_dibChromaticNumber [Finite V] [Nonempty V] {D : Digraph V} (hD : D.IsLoopless) :
    1 ≤ dibChromaticNumber D := by
  have hdc_pos : 1 ≤ D.chromaticNumber := by
    by_contra h0
    have hdc0 : D.chromaticNumber = 0 := by omega
    have hac0 : D.AcyclicColorable 0 :=
      (Digraph.chromaticNumber_le_iff_acyclicColorable hD).mp (by omega)
    exact not_isEmpty_of_nonempty V (Digraph.acyclicColorable_zero_iff.mp hac0)
  exact le_trans hdc_pos (chromaticNumber_le_dibChromaticNumber hD)

/-! ### Section 3: Bipartite Digraphs, Non-Neighborhoods, and Basic Bounds -/

/-- A digraph `D` is bipartite with bipartition `(A, B)` if `A` and `B` partition `V` into two
disjoint independent sets (every arc connects a vertex in `A` with a vertex in `B`). -/
structure IsBipartiteWith (D : Digraph V) (A B : Set V) : Prop where
  /-- The two parts `A` and `B` are disjoint. -/
  disjoint : Disjoint A B
  /-- The two parts cover all vertices. -/
  union_eq : A ∪ B = Set.univ
  /-- Every arc has one endpoint in `A` and the other in `B`. -/
  adj_mem ⦃u v : V⦄ : D.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

/-- Definitional characterization of `IsBipartiteWith`. -/
lemma isBipartiteWith_def (D : Digraph V) (A B : Set V) :
    IsBipartiteWith D A B ↔
      Disjoint A B ∧ A ∪ B = Set.univ ∧
        ∀ ⦃u v : V⦄, D.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) :=
  ⟨fun h => ⟨h.disjoint, h.union_eq, h.adj_mem⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- Symmetry of `IsBipartiteWith` in the two parts. -/
theorem IsBipartiteWith.symm {D : Digraph V} {A B : Set V} (h : IsBipartiteWith D A B) :
    IsBipartiteWith D B A where
  disjoint := h.disjoint.symm
  union_eq := by rw [Set.union_comm, h.union_eq]
  adj_mem u v huv := (h.adj_mem huv).symm

/-- Reversing a bipartite digraph preserves `IsBipartiteWith`. -/
theorem IsBipartiteWith.reverse {D : Digraph V} {A B : Set V} (h : IsBipartiteWith D A B) :
    IsBipartiteWith D.reverse A B where
  disjoint := h.disjoint
  union_eq := h.union_eq
  adj_mem u v huv := by
    rcases h.adj_mem huv with ⟨hvA, huB⟩ | ⟨hvB, huA⟩
    · exact Or.inr ⟨huB, hvA⟩
    · exact Or.inl ⟨huA, hvB⟩

/-- Every bipartite digraph is loopless. -/
theorem IsBipartiteWith.isLoopless {D : Digraph V} {A B : Set V} (h : IsBipartiteWith D A B) :
    D.IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro v hvv
  rcases h.adj_mem hvv with ⟨hvA, hvB⟩ | ⟨hvB, hvA⟩
  · exact Set.disjoint_left.mp h.disjoint hvA hvB
  · exact Set.disjoint_left.mp h.disjoint hvA hvB

/-- Every vertex of a bipartite digraph lies in `A` or in `B`. -/
theorem IsBipartiteWith.mem_or_mem {D : Digraph V} {A B : Set V} (h : IsBipartiteWith D A B)
    (v : V) : v ∈ A ∨ v ∈ B := by
  have : v ∈ A ∪ B := by rw [h.union_eq]; trivial
  exact this

/-- Membership in `A` implies non-membership in `B`. -/
theorem IsBipartiteWith.not_mem_right {D : Digraph V} {A B : Set V} (h : IsBipartiteWith D A B)
    {v : V} (hv : v ∈ A) : v ∉ B :=
  Set.disjoint_left.mp h.disjoint hv

/-- Membership in `B` implies non-membership in `A`. -/
theorem IsBipartiteWith.not_mem_left {D : Digraph V} {A B : Set V} (h : IsBipartiteWith D A B)
    {v : V} (hv : v ∈ B) : v ∉ A :=
  Set.disjoint_right.mp h.disjoint hv

/-- If `u ∈ A` and `D.Adj u v`, then `v ∈ B`. -/
theorem IsBipartiteWith.mem_right_of_adj_left {D : Digraph V} {A B : Set V}
    (h : IsBipartiteWith D A B) {u v : V} (hu : u ∈ A) (huv : D.Adj u v) : v ∈ B := by
  rcases h.adj_mem huv with ⟨_, hvB⟩ | ⟨huB, _⟩
  · exact hvB
  · exact False.elim (h.not_mem_right hu huB)

/-- If `u ∈ B` and `D.Adj u v`, then `v ∈ A`. -/
theorem IsBipartiteWith.mem_left_of_adj_right {D : Digraph V} {A B : Set V}
    (h : IsBipartiteWith D A B) {u v : V} (hu : u ∈ B) (huv : D.Adj u v) : v ∈ A :=
  h.symm.mem_right_of_adj_left hu huv

/-- If `v ∈ A` and `D.Adj u v`, then `u ∈ B`. -/
theorem IsBipartiteWith.mem_right_of_adj_right {D : Digraph V} {A B : Set V}
    (h : IsBipartiteWith D A B) {u v : V} (hv : v ∈ A) (huv : D.Adj u v) : u ∈ B :=
  h.reverse.mem_right_of_adj_left hv huv

/-- If `v ∈ B` and `D.Adj u v`, then `u ∈ A`. -/
theorem IsBipartiteWith.mem_left_of_adj_left {D : Digraph V} {A B : Set V}
    (h : IsBipartiteWith D A B) {u v : V} (hv : v ∈ B) (huv : D.Adj u v) : u ∈ A :=
  h.symm.mem_right_of_adj_right hv huv

/-- No arc connects two vertices in `A`. -/
theorem IsBipartiteWith.not_adj_left {D : Digraph V} {A B : Set V} (h : IsBipartiteWith D A B)
    {u v : V} (hu : u ∈ A) (hv : v ∈ A) : ¬ D.Adj u v := fun huv =>
  h.not_mem_right hv (h.mem_right_of_adj_left hu huv)

/-- No arc connects two vertices in `B`. -/
theorem IsBipartiteWith.not_adj_right {D : Digraph V} {A B : Set V} (h : IsBipartiteWith D A B)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) : ¬ D.Adj u v :=
  h.symm.not_adj_left hu hv

/-- The underlying inclusive simple graph of a bipartite digraph is bipartite with `(A, B)`. -/
theorem IsBipartiteWith.toSimpleGraphInclusive {D : Digraph V} {A B : Set V}
    (h : IsBipartiteWith D A B) : D.toSimpleGraphInclusive.IsBipartiteWith A B where
  disjoint := h.disjoint
  mem_of_adj u v huv := by
    rcases huv.2 with h1 | h2
    · exact h.adj_mem h1
    · rcases h.adj_mem h2 with ⟨hvA, huB⟩ | ⟨hvB, huA⟩
      · exact Or.inr ⟨huB, hvA⟩
      · exact Or.inl ⟨huA, hvB⟩

/-- `A` is an independent set of `D.toSimpleGraphInclusive`. -/
theorem IsBipartiteWith.isIndepSet_left {D : Digraph V} {A B : Set V}
    (h : IsBipartiteWith D A B) : D.toSimpleGraphInclusive.IsIndepSet A := by
  intro u hu v hv _ huv
  rcases huv.2 with h1 | h2
  · exact h.not_adj_left hu hv h1
  · exact h.not_adj_left hv hu h2

/-- `B` is an independent set of `D.toSimpleGraphInclusive`. -/
theorem IsBipartiteWith.isIndepSet_right {D : Digraph V} {A B : Set V}
    (h : IsBipartiteWith D A B) : D.toSimpleGraphInclusive.IsIndepSet B :=
  h.symm.isIndepSet_left

/-- Any subset `S` contained in `A` induces an acyclic subdigraph. -/
theorem IsBipartiteWith.isAcyclic_induce_of_subset_left {D : Digraph V} {A B S : Set V}
    (h : IsBipartiteWith D A B) (hS : S ⊆ A) : (D.induce S).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro u huv
  cases huv with
  | single hadj => exact h.not_adj_left (hS u.2) (hS u.2) (Digraph.induce_adj.mp hadj)
  | @tail w _ _ hadj => exact h.not_adj_left (hS w.2) (hS u.2) (Digraph.induce_adj.mp hadj)

/-- Any subset `S` contained in `B` induces an acyclic subdigraph. -/
theorem IsBipartiteWith.isAcyclic_induce_of_subset_right {D : Digraph V} {A B S : Set V}
    (h : IsBipartiteWith D A B) (hS : S ⊆ B) : (D.induce S).IsAcyclic :=
  h.symm.isAcyclic_induce_of_subset_left hS

/-- Star acyclicity criterion: in an oriented (simple) bipartite digraph `D = (A, B)`, any subset
`S` with at most one vertex in `A` induces an acyclic subdigraph. -/
theorem IsBipartiteWith.isAcyclic_induce_of_subsingleton_left {D : Digraph V} {A B S : Set V}
    (h : IsBipartiteWith D A B) (hor : D.IsOriented) (hsub : (S ∩ A).Subsingleton) :
    (D.induce S).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro ⟨x, hx⟩ hcyc
  have hno2 : ∀ u v w : S, D.Adj u.1 v.1 → D.Adj v.1 w.1 → u.1 ∈ A → False := by
    intro u v w huv hvw huA
    have hvB : v.1 ∈ B := h.mem_right_of_adj_left huA huv
    have hwA : w.1 ∈ A := h.mem_left_of_adj_right hvB hvw
    have huw : u.1 = w.1 := hsub ⟨u.2, huA⟩ ⟨w.2, hwA⟩
    rw [← huw] at hvw
    exact hor.not_adj_symm huv hvw
  have hex_two : ∀ u : S, TransGen (D.induce S).Adj u u →
      ∃ a b c : S, a.1 ∈ A ∧ D.Adj a.1 b.1 ∧ D.Adj b.1 c.1 := by
    intro u huu
    cases huu with
    | single hadj => exact False.elim (h.isLoopless.not_adj_self u.1 (Digraph.induce_adj.mp hadj))
    | @tail w _ hpre hadj =>
      have hwu : D.Adj w.1 u.1 := Digraph.induce_adj.mp hadj
      rcases h.mem_or_mem w.1 with hwA | hwB
      · obtain ⟨y, huy, _⟩ := TransGen.head'_iff.mp hpre
        exact ⟨w, u, y, hwA, hwu, Digraph.induce_adj.mp huy⟩
      · have huA : u.1 ∈ A := h.mem_left_of_adj_right hwB hwu
        obtain ⟨y, huy, hyw⟩ := TransGen.head'_iff.mp hpre
        have huy' : D.Adj u.1 y.1 := Digraph.induce_adj.mp huy
        rcases ReflTransGen.cases_head hyw with rfl | ⟨z, hyz, _⟩
        · exact ⟨u, y, u, huA, huy', hwu⟩
        · exact ⟨u, y, z, huA, huy', Digraph.induce_adj.mp hyz⟩
  obtain ⟨a, b, c, haA, hab, hbc⟩ := hex_two ⟨x, hx⟩ hcyc
  exact hno2 a b c hab hbc haA

/-- Dual star acyclicity criterion: in an oriented bipartite digraph `D = (A, B)`, any subset
`S` with at most one vertex in `B` induces an acyclic subdigraph. -/
theorem IsBipartiteWith.isAcyclic_induce_of_subsingleton_right {D : Digraph V} {A B S : Set V}
    (h : IsBipartiteWith D A B) (hor : D.IsOriented) (hsub : (S ∩ B).Subsingleton) :
    (D.induce S).IsAcyclic :=
  h.symm.isAcyclic_induce_of_subsingleton_left hor hsub

/-- Removing a vertex with no out-neighbors in `S` preserves acyclicity of `D[S]`. -/
theorem isAcyclic_induce_of_sink_in {D : Digraph V} {S : Set V} {v : V}
    (hsink : ∀ w ∈ S, ¬ D.Adj v w) (hrest : (D.induce (S \ {v})).IsAcyclic) :
    (D.induce S).IsAcyclic := by
  have hEq : S = (S \ {v}) ∪ (S ∩ {v}) := by
    ext x; by_cases hx : x = v <;> simp [hx]
  rw [hEq]
  refine isAcyclic_induce_union_of_no_arcs_from hrest ?_ ?_
  · rw [Digraph.isAcyclic_iff]
    intro u huv
    have hu : u.1 = v := u.2.2
    cases huv with
    | single hadj => exact hsink u.1 u.2.1 (by simpa [hu] using Digraph.induce_adj.mp hadj)
    | @tail w _ _ hadj =>
      have hw : w.1 = v := w.2.2
      exact hsink u.1 u.2.1 (by simpa [hw] using Digraph.induce_adj.mp hadj)
  · intro b ⟨_, hbv⟩ a ⟨haS, _⟩ hba
    have hbv' : b = v := hbv
    exact hsink a haS (hbv' ▸ hba)

/-- Removing a vertex with no in-neighbors in `S` preserves acyclicity of `D[S]`. -/
theorem isAcyclic_induce_of_source_in {D : Digraph V} {S : Set V} {v : V}
    (hsrc : ∀ w ∈ S, ¬ D.Adj w v) (hrest : (D.induce (S \ {v})).IsAcyclic) :
    (D.induce S).IsAcyclic := by
  rw [← Digraph.isAcyclic_reverse_iff, reverse_induce_eq]
  exact isAcyclic_induce_of_sink_in (D := D.reverse) hsrc
    (by rwa [← reverse_induce_eq, Digraph.isAcyclic_reverse_iff])

/-- Complete symmetric bipartite subdigraph predicate on a subset `C ⊆ V` relative to `(A, B)`:
every vertex in `C ∩ A` and every vertex in `C ∩ B` are joined by a digon. -/
def IsCompleteSymmetricBipartiteOn (D : Digraph V) (A B C : Set V) : Prop :=
  ∀ u ∈ C ∩ A, ∀ v ∈ C ∩ B, D.Adj u v ∧ D.Adj v u

/-- Definitional unfolding of `IsCompleteSymmetricBipartiteOn`. -/
lemma isCompleteSymmetricBipartiteOn_def (D : Digraph V) (A B C : Set V) :
    IsCompleteSymmetricBipartiteOn D A B C =
      ∀ u ∈ C ∩ A, ∀ v ∈ C ∩ B, D.Adj u v ∧ D.Adj v u := by rfl

/-- Characterization of `IsCompleteSymmetricBipartiteOn`. -/
@[simp]
theorem isCompleteSymmetricBipartiteOn_iff {D : Digraph V} {A B C : Set V} :
    IsCompleteSymmetricBipartiteOn D A B C ↔
      ∀ u ∈ C ∩ A, ∀ v ∈ C ∩ B, D.Adj u v ∧ D.Adj v u := by rfl

/-- An orientation of the complete bipartite graph on bipartition `(A, B)`: `D` is oriented,
`(A, B)` partitions `V`, and every pair `(u, v)` across `A` and `B` has an arc in exactly one
direction (and no arcs within `A` or `B`). -/
structure IsOrientationOfCompleteBipartite (D : Digraph V) (A B : Set V) : Prop where
  /-- `D` has no digons (and is loopless). -/
  isOriented : D.IsOriented
  /-- `A` and `B` are disjoint. -/
  disjoint : Disjoint A B
  /-- `A` and `B` cover `V`. -/
  union_eq : A ∪ B = Set.univ
  /-- Arcs exist between `u` and `v` in some direction iff they lie in opposite parts. -/
  adj_or_adj_iff ⦃u v : V⦄ : (D.Adj u v ∨ D.Adj v u) ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

/-- Every orientation of a complete bipartite graph is bipartite with `(A, B)`. -/
theorem IsOrientationOfCompleteBipartite.isBipartiteWith {D : Digraph V} {A B : Set V}
    (h : IsOrientationOfCompleteBipartite D A B) : IsBipartiteWith D A B where
  disjoint := h.disjoint
  union_eq := h.union_eq
  adj_mem _ _ huv := h.adj_or_adj_iff.mp (Or.inl huv)

/-- Equivalence with the canonical `Digraph.IsBipartiteTournament` when both parts are nonempty. -/
theorem isBipartiteTournament_iff_isOrientationOfCompleteBipartite {D : Digraph V} {A B : Set V} :
    D.IsBipartiteTournament A B ↔
      IsOrientationOfCompleteBipartite D A B ∧ A.Nonempty ∧ B.Nonempty := by
  rw [Digraph.isBipartiteTournament_iff]
  constructor
  · rintro ⟨hor, hd, hu, hA, hB, hadj⟩
    exact ⟨⟨hor, hd, hu, hadj⟩, hA, hB⟩
  · rintro ⟨⟨hor, hd, hu, hadj⟩, hA, hB⟩
    exact ⟨hor, hd, hu, hA, hB, hadj⟩

/-- Out-non-neighborhood `\overline{N}^+(v) = {u ∈ V | ¬ D.Adj v u ∧ v ≠ u}` (line 185). -/
def outNonNeighborSet (D : Digraph V) (v : V) : Set V :=
  {u : V | ¬ D.Adj v u ∧ v ≠ u}

/-- Definitional unfolding of `outNonNeighborSet`. -/
lemma outNonNeighborSet_def (D : Digraph V) (v : V) :
    outNonNeighborSet D v = {u : V | ¬ D.Adj v u ∧ v ≠ u} := by rfl

/-- Membership in `outNonNeighborSet`. -/
@[simp]
theorem mem_outNonNeighborSet {D : Digraph V} {v u : V} :
    u ∈ outNonNeighborSet D v ↔ ¬ D.Adj v u ∧ v ≠ u := by rfl

/-- In-non-neighborhood `\overline{N}^-(v) = {w ∈ V | ¬ D.Adj w v ∧ v ≠ w}` (line 185). -/
def inNonNeighborSet (D : Digraph V) (v : V) : Set V :=
  {w : V | ¬ D.Adj w v ∧ v ≠ w}

/-- Definitional unfolding of `inNonNeighborSet`. -/
lemma inNonNeighborSet_def (D : Digraph V) (v : V) :
    inNonNeighborSet D v = {w : V | ¬ D.Adj w v ∧ v ≠ w} := by rfl

/-- Membership in `inNonNeighborSet`. -/
@[simp]
theorem mem_inNonNeighborSet {D : Digraph V} {v w : V} :
    w ∈ inNonNeighborSet D v ↔ ¬ D.Adj w v ∧ v ≠ w := by rfl

/-- Union non-neighborhood `\overline{N}_\cup(v) = \overline{N}^+(v) ∪ \overline{N}^-(v)`. -/
def unionNonNeighborSet (D : Digraph V) (v : V) : Set V :=
  outNonNeighborSet D v ∪ inNonNeighborSet D v

/-- Definitional unfolding of `unionNonNeighborSet`. -/
lemma unionNonNeighborSet_def (D : Digraph V) (v : V) :
    unionNonNeighborSet D v = outNonNeighborSet D v ∪ inNonNeighborSet D v := by rfl

/-- Membership in `unionNonNeighborSet`. -/
@[simp]
theorem mem_unionNonNeighborSet {D : Digraph V} {v u : V} :
    u ∈ unionNonNeighborSet D v ↔ (¬ D.Adj v u ∨ ¬ D.Adj u v) ∧ v ≠ u := by
  simp only [unionNonNeighborSet, Set.mem_union, mem_outNonNeighborSet, mem_inNonNeighborSet]
  tauto

/-- Intersection non-neighborhood `\overline{N}_\cap(v) = \overline{N}^+(v) ∩ \overline{N}^-(v)`. -/
def interNonNeighborSet (D : Digraph V) (v : V) : Set V :=
  outNonNeighborSet D v ∩ inNonNeighborSet D v

/-- Definitional unfolding of `interNonNeighborSet`. -/
lemma interNonNeighborSet_def (D : Digraph V) (v : V) :
    interNonNeighborSet D v = outNonNeighborSet D v ∩ inNonNeighborSet D v := by rfl

/-- Membership in `interNonNeighborSet`. -/
@[simp]
theorem mem_interNonNeighborSet {D : Digraph V} {v u : V} :
    u ∈ interNonNeighborSet D v ↔ ¬ D.Adj v u ∧ ¬ D.Adj u v ∧ v ≠ u := by
  simp only [interNonNeighborSet, Set.mem_inter_iff, mem_outNonNeighborSet, mem_inNonNeighborSet]
  tauto

/-- Minimum semidegree restricted to a subset `S ⊆ V`:
`\delta_S = \min \{d^+_D(x), d^-_D(x) : x ∈ S\}` (line 307). -/
noncomputable def minPartDegree [Fintype V] (D : Digraph V) (S : Set V) : ℕ :=
  sInf {k : ℕ | ∃ x ∈ S, k = min (D.outDegree x) (D.inDegree x)}

/-- Definitional unfolding of `minPartDegree`. -/
lemma minPartDegree_def [Fintype V] (D : Digraph V) (S : Set V) :
    minPartDegree D S = sInf {k : ℕ | ∃ x ∈ S, k = min (D.outDegree x) (D.inDegree x)} := by rfl

/-- Every vertex `x ∈ S` has out-degree at least `minPartDegree D S`. -/
theorem minPartDegree_le_outDegree [Fintype V] {D : Digraph V} {S : Set V} {x : V} (hx : x ∈ S) :
    minPartDegree D S ≤ D.outDegree x := by
  have hmem : min (D.outDegree x) (D.inDegree x) ∈
      {k : ℕ | ∃ y ∈ S, k = min (D.outDegree y) (D.inDegree y)} := ⟨x, hx, rfl⟩
  exact le_trans (Nat.sInf_le hmem) (min_le_left _ _)

/-- Every vertex `x ∈ S` has in-degree at least `minPartDegree D S`. -/
theorem minPartDegree_le_inDegree [Fintype V] {D : Digraph V} {S : Set V} {x : V} (hx : x ∈ S) :
    minPartDegree D S ≤ D.inDegree x := by
  have hmem : min (D.outDegree x) (D.inDegree x) ∈
      {k : ℕ | ∃ y ∈ S, k = min (D.outDegree y) (D.inDegree y)} := ⟨x, hx, rfl⟩
  exact le_trans (Nat.sInf_le hmem) (min_le_right _ _)

/-- Characterization of `k ≤ minPartDegree D S` for nonempty `S`. -/
theorem le_minPartDegree_iff [Fintype V] {D : Digraph V} {S : Set V} (hS : S.Nonempty) {k : ℕ} :
    k ≤ minPartDegree D S ↔ ∀ x ∈ S, k ≤ D.outDegree x ∧ k ≤ D.inDegree x := by
  constructor
  · intro hk x hx
    exact ⟨le_trans hk (minPartDegree_le_outDegree hx), le_trans hk (minPartDegree_le_inDegree hx)⟩
  · intro h
    obtain ⟨x₀, hx₀⟩ := hS
    refine le_csInf ⟨min (D.outDegree x₀) (D.inDegree x₀), x₀, hx₀, rfl⟩ ?_
    rintro m ⟨x, hx, rfl⟩
    exact le_min (h x hx).1 (h x hx).2

/-- Common two-step neighbor count `c(y₁, y₂) = |N^+_D(y₁) ∩ N^-_D(y₂)|` (line 361). -/
noncomputable def twoStepBetweenCount (D : Digraph V) (y₁ y₂ : V) : ℕ :=
  (D.outNeighborSet y₁ ∩ D.inNeighborSet y₂).ncard

/-- Definitional unfolding of `twoStepBetweenCount`. -/
lemma twoStepBetweenCount_def (D : Digraph V) (y₁ y₂ : V) :
    twoStepBetweenCount D y₁ y₂ = (D.outNeighborSet y₁ ∩ D.inNeighborSet y₂).ncard := by rfl

/-! ### Proposition 5, Corollary 6, Lemma 7, and Lemma 8 -/

/-- Proposition 5 (`\label{prop5}`, lines 133–138): if `D = (A, B)` is a finite bipartite digraph
with `2 ≤ D.minSemidegree`, then `2 ≤ dibChromaticNumber D`. -/
theorem two_le_dibChromaticNumber_of_two_le_minSemidegree [Fintype V] {D : Digraph V}
    {A B : Set V} (hbip : IsBipartiteWith D A B) (hdeg : 2 ≤ D.minSemidegree) :
    2 ≤ dibChromaticNumber D := by
  have hne : Nonempty V := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    have h0 : D.minSemidegree = 0 := by
      simp [Digraph.minSemidegree_def, Digraph.minOutDegree_def, Set.range_eq_empty]
    omega
  have hnotacyc : ¬ D.IsAcyclic := by
    intro hacyc
    obtain ⟨v, hsink⟩ := hacyc.exists_isSink
    have h0 : D.outDegree v = 0 := Digraph.isSink_iff_outDegree_eq_zero.mp hsink
    have h2 : 2 ≤ D.outDegree v := le_trans hdeg (D.minSemidegree_le_outDegree v)
    omega
  have hdc : 2 ≤ D.chromaticNumber := by
    by_contra hlt
    have hle1 : D.chromaticNumber ≤ 1 := by omega
    have hac1 : D.AcyclicColorable 1 :=
      (Digraph.chromaticNumber_le_iff_acyclicColorable hbip.isLoopless).mp hle1
    exact hnotacyc (Digraph.acyclicColorable_one_iff.mp hac1)
  exact le_trans hdc (chromaticNumber_le_dibChromaticNumber hbip.isLoopless)

/-- Corollary 6 (`\label{cor5}`, lines 142–144): for every finite loopless digraph `D` of order
`n`, `dibChromaticNumber D ≤ Fintype.card V - D.toSimpleGraphInclusive.indepNum + 1`. -/
theorem dibChromaticNumber_le_card_sub_indepNum_add_one [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) :
    dibChromaticNumber D ≤ Fintype.card V - D.toSimpleGraphInclusive.indepNum + 1 := by
  classical
  obtain ⟨I, hIindep, hIcard⟩ := D.toSimpleGraphInclusive.exists_isNIndepSet_indepNum
  refine dibChromaticNumber_le_of_forall fun k hk => ?_
  obtain ⟨c, _, hbc⟩ := hk
  let inI : Finset (Fin k) := Finset.univ.filter fun i => ∀ v : V, c v = i → v ∈ I
  let outI : Finset (Fin k) := Finset.univ.filter fun i => ∃ v : V, c v = i ∧ v ∉ I
  have hunion : inI ∪ outI = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, inI, outI]
    by_cases h : ∀ v : V, c v = i → v ∈ I
    · exact Or.inl h
    · push Not at h; exact Or.inr h
  have hin_le : inI.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    by_contra hij
    have hi' : ∀ v : V, c v = i → v ∈ I := (Finset.mem_filter.mp hi).2
    have hj' : ∀ v : V, c v = j → v ∈ I := (Finset.mem_filter.mp hj).2
    obtain ⟨⟨x, hcx, hxp⟩, _⟩ := hbc i
    obtain ⟨w, hxw, hcw⟩ := hxp j (by simpa [hcx] using Ne.symm hij)
    have hxI : x ∈ I := hi' x hcx
    have hwI : w ∈ I := hj' w hcw
    have hxne : x ≠ w := hD.ne_of_adj hxw
    exact hIindep hxI hwI hxne ⟨hxne, Or.inl hxw⟩
  have hout_le : outI.card ≤ (Finset.univ \ I).card := by
    have hsub : outI ⊆ (Finset.univ \ I).image c := by
      intro i hi
      obtain ⟨v, hcv, hvI⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvI⟩, hcv⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hcomp : (Finset.univ \ I).card = Fintype.card V - D.toSimpleGraphInclusive.indepNum := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hIcard]
  have hk_eq : k = (inI ∪ outI).card := by rw [hunion, Finset.card_univ, Fintype.card_fin]
  have hsum := Finset.card_union_le inI outI
  omega

/-- Lemma 7 (`\label{lemma7}`, lines 146–151): if `D = (A, B)` is a finite bipartite digraph
with `A.ncard ≤ B.ncard`, then `dibChromaticNumber D ≤ A.ncard + 1`. -/
theorem dibChromaticNumber_le_ncard_left_add_one [Finite V] {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) (hAB : A.ncard ≤ B.ncard) :
    dibChromaticNumber D ≤ A.ncard + 1 := by
  classical
  have := Fintype.ofFinite V
  have hcor := dibChromaticNumber_le_card_sub_indepNum_add_one hbip.isLoopless
  have hAindep : D.toSimpleGraphInclusive.IsIndepSet (A.toFinset : Set V) := by
    simpa using hbip.isIndepSet_left
  have hBindep : D.toSimpleGraphInclusive.IsIndepSet (B.toFinset : Set V) := by
    simpa using hbip.isIndepSet_right
  have hmax : max A.ncard B.ncard ≤ D.toSimpleGraphInclusive.indepNum :=
    max_le (by rw [Set.ncard_eq_toFinset_card']; exact hAindep.card_le_indepNum)
      (by rw [Set.ncard_eq_toFinset_card']; exact hBindep.card_le_indepNum)
  rw [max_eq_right hAB] at hmax
  have hcard : Fintype.card V = A.ncard + B.ncard := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← hbip.union_eq,
      Set.ncard_union_eq hbip.disjoint (Set.toFinite A) (Set.toFinite B)]
  omega

/-- Lemma 8 (`\label{lema8}`, lines 153–158): if a bipartite digraph `D = (A, B)` admits a
`b`-coloring `c : V → Fin k` with `3 ≤ k`, then one part contains vertices of all `k` colors and
the other part contains vertices of at least `k - 1` colors. -/
theorem exists_all_colors_and_pred_colors_of_isBColoring [Finite V] {D : Digraph V} {A B : Set V}
    (hbip : IsBipartiteWith D A B) {k : ℕ} (hk : 3 ≤ k) {c : V → Fin k} (hbc : IsBColoring D c) :
    ((c '' A = Set.univ ∧ k - 1 ≤ (c '' B).ncard) ∨
     (c '' B = Set.univ ∧ k - 1 ≤ (c '' A).ncard)) := by
  classical
  have := Fintype.ofFinite V
  choose bp hbp_col hbp_plus using fun i : Fin k => (hbc i).1
  let inA : Finset (Fin k) := Finset.univ.filter fun i => bp i ∈ A
  let inB : Finset (Fin k) := Finset.univ.filter fun i => bp i ∈ B
  have hcov : inA ∪ inB = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, inA, inB]
    exact hbip.mem_or_mem (bp i)
  have hsum : k ≤ inA.card + inB.card := by
    have := Finset.card_union_le inA inB
    rw [hcov, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hhalf : ∀ {P Q : Set V} (hPQ : IsBipartiteWith D P Q),
      2 ≤ (Finset.univ.filter fun i : Fin k => bp i ∈ Q).card →
      c '' P = Set.univ ∧ k - 1 ≤ (c '' Q).ncard := by
    intro P Q hPQ h2
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) h2)
    have hq₁ : bp i₁ ∈ Q := (Finset.mem_filter.mp hi₁).2
    have hq₂ : bp i₂ ∈ Q := (Finset.mem_filter.mp hi₂).2
    have hallP : c '' P = Set.univ := by
      ext j
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      rcases eq_or_ne j i₁ with rfl | hj
      · obtain ⟨w, hw, hcw⟩ := hbp_plus i₂ j (by simpa [hbp_col] using hne)
        exact ⟨w, hPQ.mem_left_of_adj_right hq₂ hw, hcw⟩
      · obtain ⟨w, hw, hcw⟩ := hbp_plus i₁ j (by simpa [hbp_col] using hj)
        exact ⟨w, hPQ.mem_left_of_adj_right hq₁ hw, hcw⟩
    refine ⟨hallP, ?_⟩
    by_cases hexP : ∃ i : Fin k, bp i ∈ P
    · obtain ⟨i₀, hi₀⟩ := hexP
      have hsub : ((Finset.univ.erase i₀ : Finset (Fin k)) : Set (Fin k)) ⊆ c '' Q := by
        intro j hj
        have hjne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        obtain ⟨w, hw, hcw⟩ := hbp_plus i₀ j (by simpa [hbp_col] using hjne)
        exact ⟨w, hPQ.mem_right_of_adj_left hi₀ hw, hcw⟩
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin] at hle
      exact hle
    · push Not at hexP
      have hallQ : c '' Q = Set.univ := by
        ext j
        simp only [Set.mem_image, Set.mem_univ, iff_true]
        have hjQ : bp j ∈ Q := (hPQ.mem_or_mem (bp j)).resolve_left (hexP j)
        exact ⟨bp j, hjQ, hbp_col j⟩
      rw [hallQ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
  by_cases hB2 : 2 ≤ inB.card
  · exact Or.inl (hhalf hbip hB2)
  · have hA2 : 2 ≤ inA.card := by omega
    exact Or.inr (hhalf hbip.symm hA2)

end Papers.arxiv_2511_08807
