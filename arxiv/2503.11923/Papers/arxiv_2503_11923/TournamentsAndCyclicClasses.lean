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

public import Papers.arxiv_2503_11923.Basic
public import PaperLib.Combinatorics.Digraph.Connectivity

/-!
# Strongly Connected Tournaments and Cyclic Classes

This module formalizes Theorems 7 and 8 from *Bikernels by monochromatic paths* by
Dennis J. Diaz-Diaz, Isaías F. de-la-Fuente-Jimenez, Teresa I. Hoekstra-Mendoza,
Miguel E. Licona-Velázquez, and Victoria Terrones-Segura (`arXiv:2503.11923v1`), proved under
standard Lean axioms:

1. **Strongly connected tournaments (`4 ≤ |V|`, Theorem 7)**:
   - The 4-vertex TikZ tournament `tourFin4` and its proper 2-coloring `tourFin4Col` admitting `{0}`
     as a bikernel (`isBKColorable_tourFin4`).
   - Sharpness at order `3`: `not_isBKColorable_directedCycle_three` shows the directed 3-cycle
     tournament `Digraph.directedCycle 3` is strongly connected yet not `BK`-colorable.
   - `isBKColorable_iff_isStronglyConnected_of_isTournament`: every finite tournament on at least
     `4` vertices is `BK`-colorable if and only if it is strongly connected.
2. **Cyclic classes and bikernel existence (Theorem 8)**:
   - Bridge between monochromatic/uncolored mutual reachability (`SameMonoSCC`, `SameDigraphSCC`)
     and `Digraph.SCC` (`toSCC`, `toSCC_le_iff`, `toSCC_eq_iff`), including the partial-order
     characterizations for `[u]_i ≤_i [v]_i` and `[u] ≤ [v]`.
   - Maximal color-1 cyclic classes `maxColor1SCCs` (characterized as sink components via
     `Digraph.SCC.isSink_iff_isMax`) and minimal color-2 cyclic classes `minColor2SCCs`
     (characterized via `Digraph.sccReverseEquiv`), with finite extremal existence.
   - `hasBikernel_iff_exists_equiv_cyclicClasses` (and `Nonempty`-explicit finite form): a finite
     nonempty bicolored digraph admits a bikernel if and only if there is a bijection between its
     maximal `1`-cyclic classes and minimal `2`-cyclic classes whose paired classes intersect.

## Main declarations

- `Papers.«arxiv-2503.11923».tourFin4`, `Papers.«arxiv-2503.11923».tourFin4Col`,
  `Papers.«arxiv-2503.11923».isBKColorable_tourFin4`,
  `Papers.«arxiv-2503.11923».not_isBKColorable_directedCycle_three`
- `Papers.«arxiv-2503.11923».isBKColorable_iff_isStronglyConnected_of_isTournament`
- `Papers.«arxiv-2503.11923».BicoloredDigraph.SameMonoSCC`,
  `Papers.«arxiv-2503.11923».SameDigraphSCC`,
  `Papers.«arxiv-2503.11923».BicoloredDigraph.maxColor1SCCs`,
  `Papers.«arxiv-2503.11923».BicoloredDigraph.minColor2SCCs`
- `Papers.«arxiv-2503.11923».BicoloredDigraph.hasBikernel_iff_exists_equiv_cyclicClasses` (and
  `BicoloredDigraph.hasBikernel_iff_nonempty_and_exists_equiv_cyclicClasses`)

## Source correspondence

- Formalized version: `arXiv:2503.11923v1` (`main.tex`).
- Section 1.2, Theorem 7 (lines 412–437): `tourFin4`, `tourFin4Col`, `tourFin4_isTournament`,
  `tourFin4_isStronglyConnected`, `tourFin4_isBikernel_singleton_zero`, `isBKColorable_tourFin4`,
  `not_isBKColorable_directedCycle_three`, `isBKColorable_iff_isStronglyConnected_of_isTournament`.
- Section 1.2, Cyclic classes & Theorem 8 (lines 440–481): `SameMonoSCC`, `SameDigraphSCC`,
  `sameMonoSCC_iff_toSCC_eq`, `colorDigraph_toSCC_le_iff`, `maxColor1SCCs`, `minColor2SCCs`,
  `exists_le_isMax_scc`, `exists_isMin_le_scc`, `hasBikernel_iff_exists_equiv_cyclicClasses`.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2503_11923

/-! ### 1. Base Witness on `Fin 4` and Sharpness on `Fin 3` (Theorem 7) -/

/-- The 4-vertex strongly connected tournament from the TikZ figure in the proof of Theorem 7
(`main.tex` lines 421–434), reindexing vertices `1..4` to `0..3 : Fin 4`. -/
def tourFin4 : Digraph (Fin 4) where
  Adj u v :=
    (u, v) ∈ ([(0, 1), (1, 2), (2, 3), (2, 0), (3, 0), (1, 3)] : List (Fin 4 × Fin 4))

/-- Definitional unfolding of `tourFin4`. -/
lemma tourFin4_def :
    tourFin4 =
      ⟨fun u v ↦
        (u, v) ∈ ([(0, 1), (1, 2), (2, 3), (2, 0), (3, 0), (1, 3)] : List (Fin 4 × Fin 4))⟩ := by
  unfold tourFin4; rfl

/-- Explicit adjacency characterization of `tourFin4`. -/
@[simp, grind =] theorem tourFin4_adj (u v : Fin 4) :
    tourFin4.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
        (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 0) ∨ (u = 1 ∧ v = 3) := by
  change (u, v) ∈ ([(0, 1), (1, 2), (2, 3), (2, 0), (3, 0), (1, 3)] : List (Fin 4 × Fin 4)) ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]

/-- The 2-coloring of `tourFin4` from the proof of Theorem 7: purple (`color 2`) on
`(0, 1), (1, 2), (2, 3)` and blue (`color 1`) on `(2, 0), (3, 0), (1, 3)`. -/
def tourFin4Col (u v : Fin 4) : ArcColor :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) then .two else .one

/-- Definitional unfolding of `tourFin4Col`. -/
lemma tourFin4Col_def :
    tourFin4Col = fun u v : Fin 4 ↦
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) then .two else .one := by
  unfold tourFin4Col; rfl

/-- Applied evaluation formula for `tourFin4Col`. -/
@[simp] theorem tourFin4Col_apply (u v : Fin 4) :
    tourFin4Col u v =
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) then .two else .one := by
  unfold tourFin4Col; rfl

/-- `tourFin4` is a tournament on `Fin 4`. -/
theorem tourFin4_isTournament : tourFin4.IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
  refine ⟨?_, fun u v hne ↦ ?_⟩
  · intro v hv
    rw [tourFin4_adj] at hv
    fin_cases v <;> simp at hv
  · simp only [tourFin4_adj]
    fin_cases u <;> fin_cases v <;> simp_all

/-- `tourFin4` is strongly connected. -/
theorem tourFin4_isStronglyConnected : tourFin4.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  have h01 : TransGen tourFin4.Adj 0 1 := .single (by simp)
  have h12 : TransGen tourFin4.Adj 1 2 := .single (by simp)
  have h23 : TransGen tourFin4.Adj 2 3 := .single (by simp)
  have h30 : TransGen tourFin4.Adj 3 0 := .single (by simp)
  have hall : ∀ u v : Fin 4, TransGen tourFin4.Adj u v := by
    intro u v
    fin_cases u <;> fin_cases v
    · exact ((h01.trans h12).trans h23).trans h30
    · exact h01
    · exact h01.trans h12
    · exact (h01.trans h12).trans h23
    · exact (h12.trans h23).trans h30
    · exact ((h12.trans h23).trans h30).trans h01
    · exact h12
    · exact h12.trans h23
    · exact h23.trans h30
    · exact (h23.trans h30).trans h01
    · exact ((h23.trans h30).trans h01).trans h12
    · exact h23
    · exact h30
    · exact h30.trans h01
    · exact (h30.trans h01).trans h12
    · exact ((h30.trans h01).trans h12).trans h23
  exact fun u v ↦ (hall u v).to_reflTransGen

/-- `{0}` is a bikernel of `BicoloredDigraph.ofColorFn tourFin4 tourFin4Col`. -/
theorem tourFin4_isBikernel_singleton_zero :
    (BicoloredDigraph.ofColorFn tourFin4 tourFin4Col).IsBikernel {0} := by
  rw [BicoloredDigraph.isBikernel_iff,
    BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen,
    BicoloredDigraph.isAbsorbentColor1_iff_transGen,
    BicoloredDigraph.isDominantColor2_iff_transGen]
  have ha1 : ∀ a b : Fin 4, tourFin4.Adj a b → tourFin4Col a b = .one →
      (BicoloredDigraph.ofColorFn tourFin4 tourFin4Col).arc1.Adj a b :=
    fun a b h1 h2 ↦ (BicoloredDigraph.ofColorFn_arc1_adj _ _ _ _).mpr ⟨h1, h2⟩
  have ha2 : ∀ a b : Fin 4, tourFin4.Adj a b → tourFin4Col a b = .two →
      (BicoloredDigraph.ofColorFn tourFin4 tourFin4Col).arc2.Adj a b :=
    fun a b h1 h2 ↦ (BicoloredDigraph.ofColorFn_arc2_adj _ _ _ _).mpr ⟨h1, h2⟩
  refine ⟨⟨0, rfl⟩, ?_, ?_, ?_⟩
  · intro u hu v hv hne
    rw [Set.mem_singleton_iff] at hu hv
    exact (hne (hu.trans hv.symm)).elim
  · intro v hv
    refine ⟨0, rfl, ?_⟩
    fin_cases v
    · exact (hv rfl).elim
    · exact .tail (.single (ha1 1 3 (by simp) (by simp))) (ha1 3 0 (by simp) (by simp))
    · exact .single (ha1 2 0 (by simp) (by simp))
    · exact .single (ha1 3 0 (by simp) (by simp))
  · intro v hv
    refine ⟨0, rfl, ?_⟩
    fin_cases v
    · exact (hv rfl).elim
    · exact .single (ha2 0 1 (by simp) (by simp))
    · exact .tail (.single (ha2 0 1 (by simp) (by simp))) (ha2 1 2 (by simp) (by simp))
    · exact .tail (.tail (.single (ha2 0 1 (by simp) (by simp)))
        (ha2 1 2 (by simp) (by simp))) (ha2 2 3 (by simp) (by simp))

/-- The 4-vertex tournament `tourFin4` is `BK`-colorable. -/
theorem isBKColorable_tourFin4 : BicoloredDigraph.IsBKColorable tourFin4 :=
  (BicoloredDigraph.isBKColorable_iff_exists_colorFn tourFin4).mpr
    ⟨tourFin4Col, (BicoloredDigraph.hasBikernel_iff _).mpr
      ⟨{0}, tourFin4_isBikernel_singleton_zero⟩⟩

/-- The directed 3-cycle `Digraph.directedCycle 3` is a tournament on `Fin 3`. -/
theorem directedCycle_three_isTournament : (Digraph.directedCycle 3).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
  refine ⟨fun v hv ↦ ?_, fun u v hne ↦ ?_⟩
  · rw [Digraph.directedCycle_adj] at hv
    fin_cases v <;> simp at hv
  · simp only [Digraph.directedCycle_adj]
    fin_cases u <;> fin_cases v <;> simp_all

/-- The directed 3-cycle `Digraph.directedCycle 3` is strongly connected. -/
theorem directedCycle_three_isStronglyConnected :
    (Digraph.directedCycle 3).IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  have h01 : ReflTransGen (Digraph.directedCycle 3).Adj 0 1 :=
    .single (Digraph.directedCycle_adj _ _ |>.mpr (by decide))
  have h12 : ReflTransGen (Digraph.directedCycle 3).Adj 1 2 :=
    .single (Digraph.directedCycle_adj _ _ |>.mpr (by decide))
  have h20 : ReflTransGen (Digraph.directedCycle 3).Adj 2 0 :=
    .single (Digraph.directedCycle_adj _ _ |>.mpr (by decide))
  intro u v
  fin_cases u <;> fin_cases v
  exacts [.refl, h01, h01.trans h12, h12.trans h20, .refl, h12, h20, h20.trans h01, .refl]

/-- Sharpness witness for `n = 3`: the strongly connected 3-vertex tournament
`Digraph.directedCycle 3` is not `BK`-colorable, showing that `4 ≤ Fintype.card V` in Theorem 7
cannot be lowered to `3`. -/
theorem not_isBKColorable_directedCycle_three :
    ¬ BicoloredDigraph.IsBKColorable (Digraph.directedCycle 3) := by
  rw [BicoloredDigraph.isBKColorable_iff_exists_colorFn]
  rintro ⟨c, hbik⟩
  rw [BicoloredDigraph.hasBikernel_iff] at hbik
  obtain ⟨B, hB⟩ := hbik
  have hsub : B.Subsingleton := by
    refine hB.subsingleton_of_complete fun u v huv ↦ ?_
    simp only [BicoloredDigraph.ofColorFn_toDigraph]
    exact directedCycle_three_isTournament.adj_or_adj huv
  rw [BicoloredDigraph.isBikernel_iff] at hB
  obtain ⟨b, hb⟩ := hB.1
  have hBeq : B = {b} :=
    Set.Subset.antisymm (fun x hx ↦ hsub hx hb) (Set.singleton_subset_iff.mpr hb)
  subst hBeq
  have h1 : b + 1 ∉ ({b} : Set (Fin 3)) := by fin_cases b <;> decide
  have h2 : b + 2 ∉ ({b} : Set (Fin 3)) := by fin_cases b <;> decide
  obtain ⟨x, -, htr1⟩ := (BicoloredDigraph.isAbsorbentColor1_iff_transGen _ _).mp hB.2.2.1 h1
  obtain ⟨y, -, htr2⟩ := (BicoloredDigraph.isDominantColor2_iff_transGen _ _).mp hB.2.2.2 h2
  obtain ⟨w₁, hw₁, -⟩ := TransGen.head'_iff.mp htr1
  obtain ⟨w₂, -, hw₂⟩ := TransGen.tail'_iff.mp htr2
  rw [BicoloredDigraph.ofColorFn_arc1_adj, Digraph.directedCycle_adj] at hw₁
  rw [BicoloredDigraph.ofColorFn_arc2_adj, Digraph.directedCycle_adj] at hw₂
  have hstep1 : w₁ = b + 2 := by
    have hadj := hw₁.1
    fin_cases b <;> fin_cases w₁ <;> simp at hadj ⊢
  have hstep2 : w₂ = b + 1 := by
    have hadj := hw₂.1
    fin_cases b <;> fin_cases w₂ <;> simp at hadj ⊢
  subst hstep1 hstep2
  have hc1 := hw₁.2
  rw [hw₂.2] at hc1
  cases hc1

/-! ### 2. Strongly Connected Tournaments on at least `4` Vertices (Theorem 7) -/

private def cycleTourFin4 (b02 b13 : Bool) : Digraph (Fin 4) where
  Adj u v :=
    (u.val + 1) % 4 = v.val ∨
      (u = 0 ∧ v = 2 ∧ b02 = true) ∨ (u = 2 ∧ v = 0 ∧ b02 = false) ∨
      (u = 1 ∧ v = 3 ∧ b13 = true) ∨ (u = 3 ∧ v = 1 ∧ b13 = false)

private instance instDecidableRelCycleTourFin4Adj (b02 b13 : Bool) :
    DecidableRel (cycleTourFin4 b02 b13).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u.val + 1) % 4 = v.val ∨
      (u = 0 ∧ v = 2 ∧ b02 = true) ∨ (u = 2 ∧ v = 0 ∧ b02 = false) ∨
      (u = 1 ∧ v = 3 ∧ b13 = true) ∨ (u = 3 ∧ v = 1 ∧ b13 = false)))

private instance instDecidableRelTourFin4Adj : DecidableRel tourFin4.Adj :=
  fun u v ↦ decidable_of_iff
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
      (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 0) ∨ (u = 1 ∧ v = 3))
    (tourFin4_adj u v).symm

private lemma cycleTourFin4_shift_iso (b02 b13 : Bool) :
    ∃ k : Fin 4, ∀ i j : Fin 4, tourFin4.Adj i j ↔ (cycleTourFin4 b02 b13).Adj (i + k) (j + k) := by
  cases b02 <;> cases b13
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩

private lemma isBKColorable_of_fin4_cycle_tournament {T₀ : Digraph (Fin 4)}
    (hT₀ : T₀.IsTournament) (hcyc : ∀ i : Fin 4, T₀.Adj i (i + 1)) :
    BicoloredDigraph.IsBKColorable T₀ := by
  classical
  let b02 : Bool := decide (T₀.Adj 0 2)
  let b13 : Bool := decide (T₀.Adj 1 3)
  have heq : T₀ = cycleTourFin4 b02 b13 := by
    ext u v
    change T₀.Adj u v ↔
      (u.val + 1) % 4 = v.val ∨
        (u = 0 ∧ v = 2 ∧ b02 = true) ∨ (u = 2 ∧ v = 0 ∧ b02 = false) ∨
        (u = 1 ∧ v = 3 ∧ b13 = true) ∨ (u = 3 ∧ v = 1 ∧ b13 = false)
    have h01 : T₀.Adj 0 1 := hcyc 0
    have h12 : T₀.Adj 1 2 := hcyc 1
    have h23 : T₀.Adj 2 3 := hcyc 2
    have h30 : T₀.Adj 3 0 := hcyc 3
    have h01_ne : ¬ T₀.Adj 1 0 := hT₀.isOriented.not_adj_symm h01
    have h12_ne : ¬ T₀.Adj 2 1 := hT₀.isOriented.not_adj_symm h12
    have h23_ne : ¬ T₀.Adj 3 2 := hT₀.isOriented.not_adj_symm h23
    have h30_ne : ¬ T₀.Adj 0 3 := hT₀.isOriented.not_adj_symm h30
    have h20_iff : T₀.Adj 2 0 ↔ b02 = false := by
      simp only [b02, decide_eq_false_iff_not]
      exact hT₀.adj_iff_not_adj (by decide)
    have h02_iff : T₀.Adj 0 2 ↔ b02 = true := by
      simp only [b02, decide_eq_true_eq]
    have h31_iff : T₀.Adj 3 1 ↔ b13 = false := by
      simp only [b13, decide_eq_false_iff_not]
      exact hT₀.adj_iff_not_adj (by decide)
    have h13_iff : T₀.Adj 1 3 ↔ b13 = true := by
      simp only [b13, decide_eq_true_eq]
    fin_cases u <;> fin_cases v <;>
      simp [hT₀.isLoopless.not_adj_self, h01, h12, h23, h30, h01_ne, h12_ne, h23_ne, h30_ne,
        h02_iff, h20_iff, h13_iff, h31_iff]
  obtain ⟨k, hk⟩ := cycleTourFin4_shift_iso b02 b13
  let φ : tourFin4.Iso T₀ :=
    { toEquiv := Equiv.addRight k
      map_rel_iff' := by
        intro i j
        rw [heq]
        exact (hk i j).symm }
  exact (BicoloredDigraph.isBKColorable_iff_of_iso φ).mp isBKColorable_tourFin4

private lemma hasDirectedHamiltonCycle_of_isTournament_of_isStronglyConnected
    {V : Type*} [Fintype V] {T : Digraph V} (hT : T.IsTournament) (hcard : 3 ≤ Fintype.card V)
    (hstrong : T.IsStronglyConnected) : T.HasDirectedHamiltonCycle := by
  obtain ⟨v, c, hc, hlen⟩ :=
    (hT.isStronglyConnected_iff_exists_hamiltonian_cycle hcard).mp
      (Digraph.isStronglyConnected_iff_quiver.mp hstrong)
  obtain ⟨hcpos, hctail⟩ := (TauCeti.ArrowWalk.isCycle_def c).mp hc
  have hvlen : c.vertices.length = c.length + 1 :=
    @Quiver.Path.vertices_length V ⟨T.AdjHom⟩ v v c
  have hhead : c.vertices.head? = some v := @Quiver.Path.vertices_head? V ⟨T.AdjHom⟩ v v c
  have hlast : c.vertices.getLast? = some v := c.vertices_getLast?
  have hchain : c.vertices.IsChain T.Adj := Digraph.isChain_vertices c
  have hcons : c.vertices = v :: c.vertices.tail := List.eq_cons_of_mem_head? hhead
  have htail_ne : c.vertices.tail ≠ [] := by
    intro hnil
    rw [hcons, hnil, List.length_singleton] at hvlen
    omega
  have htail_len : c.vertices.tail.length = Fintype.card V := by
    rw [List.length_tail, hvlen, hlen]; omega
  have htail_chain : c.vertices.tail.IsChain T.Adj := by
    rw [hcons] at hchain
    exact hchain.tail
  have hclose : T.Adj (c.vertices.tail.getLast htail_ne) (c.vertices.tail.head htail_ne) := by
    have aux : ∀ (l : List V) (hl : l ≠ []), c.vertices = v :: l →
        T.Adj (l.getLast hl) (l.head hl) := by
      rintro (_ | ⟨w, ws⟩) hl hcons'
      · exact absurd rfl hl
      · have hlast_tail : (w :: ws).getLast (List.cons_ne_nil w ws) = v := by
          apply Option.some.inj
          rw [← List.getLast?_eq_some_getLast (List.cons_ne_nil w ws)]
          rw [hcons'] at hlast; exact hlast
        have h01 : T.Adj c.vertices[0] c.vertices[1] :=
          List.isChain_iff_getElem.mp hchain 0 (by rw [hvlen]; omega)
        simp only [hcons', List.getElem_cons_zero, List.getElem_cons_succ] at h01
        rwa [hlast_tail, List.head_cons]
    exact aux c.vertices.tail htail_ne hcons
  exact Digraph.IsDirectedCycle.hasDirectedHamiltonCycle_of_length_eq_card
    ⟨htail_ne, hctail, htail_chain, hclose⟩ htail_len

private lemma isBKColorable_of_isTournament_of_card_eq_four {V : Type*} [Fintype V]
    {T : Digraph V} (hT : T.IsTournament) (hstrong : T.IsStronglyConnected)
    (hcard : Fintype.card V = 4) : BicoloredDigraph.IsBKColorable T := by
  have hham := hasDirectedHamiltonCycle_of_isTournament_of_isStronglyConnected
    hT (by omega) hstrong
  rw [Digraph.hasDirectedHamiltonCycle_iff] at hham
  obtain ⟨ψ, hψ⟩ := hham
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  let f : Fin 4 → V := fun i ↦ ψ (i.val : ZMod (Fintype.card V))
  have hinj : Function.Injective f := by
    intro i j hij
    have hval := congrArg ZMod.val (ψ.injective hij)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact Fin.ext hval
  let e : Fin 4 ≃ V :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard]⟩)
  have hcyc : ∀ i : Fin 4, T.Adj (e i) (e (i + 1)) := by
    intro i
    change T.Adj (ψ (i.val : ZMod (Fintype.card V)))
      (ψ (((i + 1 : Fin 4).val : ZMod (Fintype.card V))))
    have hsucc : ((i + 1 : Fin 4).val : ZMod (Fintype.card V)) =
        (i.val : ZMod (Fintype.card V)) + 1 := by
      have hmod : (i + 1 : Fin 4).val = (i.val + 1) % Fintype.card V := by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hcard]
      rw [hmod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
    rw [hsucc]
    exact hψ (i.val : ZMod (Fintype.card V))
  let T₀ : Digraph (Fin 4) := T.mapEquiv e.symm
  have hT₀ : T₀.IsTournament := (T.isoMapEquiv e.symm).isTournament_iff.mp hT
  have hcyc₀ : ∀ i : Fin 4, T₀.Adj i (i + 1) := by
    intro i
    rw [Digraph.mapEquiv_adj, Equiv.symm_symm]
    exact hcyc i
  have hBK₀ : BicoloredDigraph.IsBKColorable T₀ :=
    isBKColorable_of_fin4_cycle_tournament hT₀ hcyc₀
  exact (BicoloredDigraph.isBKColorable_iff_of_iso (T.isoMapEquiv e.symm).symm).mp hBK₀

private lemma exists_omitted_vertex_induce_stronglyConnected {V : Type*} [Fintype V]
    {T : Digraph V} (hT : T.IsTournament) (hstrong : T.IsStronglyConnected)
    (hlt4 : 4 < Fintype.card V) :
    ∃ w : V, (T.induce {x : V | x ≠ w}).IsStronglyConnected := by
  classical
  let _ : Quiver V := ⟨T.AdjHom⟩
  have hpos : 0 < Fintype.card V := by omega
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
  obtain ⟨c, hc, hclen⟩ :=
    hT.exists_isCycle_of_isStronglyConnected (by omega)
      (Digraph.isStronglyConnected_iff_quiver.mp hstrong) v₀ (k := Fintype.card V - 1)
      (by omega) (by omega)
  obtain ⟨_, hctail⟩ := (TauCeti.ArrowWalk.isCycle_def c).mp hc
  have hvlen : c.vertices.length = c.length + 1 := Quiver.Path.vertices_length c
  have hhead : c.vertices.head? = some v₀ := Quiver.Path.vertices_head? c
  have hlast : c.vertices.getLast? = some v₀ := c.vertices_getLast?
  have hcons : c.vertices = v₀ :: c.vertices.tail := List.eq_cons_of_mem_head? hhead
  have hv₀_tail : v₀ ∈ c.vertices.tail := by
    rcases htail : c.vertices.tail with _ | ⟨b, bs⟩
    · rw [hcons, htail, List.length_singleton] at hvlen; omega
    · rw [hcons, htail] at hlast
      have hlast' : (b :: bs).getLast? = some v₀ := by
        simpa [List.getLast?_cons] using hlast
      have hget : (b :: bs).getLast (List.cons_ne_nil b bs) = v₀ :=
        Option.some.inj ((List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)).symm.trans
          hlast')
      have hmem : v₀ ∈ (b :: bs) := hget ▸ List.getLast_mem (List.cons_ne_nil b bs)
      exact htail ▸ hmem
  have hcard_tail : c.vertices.tail.toFinset.card = Fintype.card V - 1 := by
    rw [List.toFinset_card_of_nodup hctail, List.length_tail, hvlen, hclen]; omega
  have hcard_sdiff : (Finset.univ \ c.vertices.tail.toFinset).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_tail]
    omega
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
  have hmem_iff : ∀ u : V, u ∈ c.vertices ↔ u ≠ w := by
    intro u
    have htail_iff : u ∈ c.vertices.tail ↔ u ≠ w := by
      have h1 : u ∉ (Finset.univ \ c.vertices.tail.toFinset) ↔ u ≠ w := by
        rw [hw_eq, Finset.mem_singleton]
      simpa [Finset.mem_sdiff, List.mem_toFinset] using h1
    rw [← htail_iff, hcons, List.mem_cons]
    exact ⟨fun hu ↦ hu.elim (fun h ↦ h ▸ hv₀_tail) id, Or.inr⟩
  refine ⟨w, ?_⟩
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  intro x y
  have hx_mem : x.1 ∈ c.vertices := (hmem_iff x.1).mpr x.2
  have hy_mem : y.1 ∈ c.vertices := (hmem_iff y.1).mpr y.2
  obtain ⟨p₁, p₂, hp⟩ := Quiver.Path.exists_eq_comp_of_mem_vertices c hx_mem
  obtain ⟨q₁, q₂, hq⟩ := Quiver.Path.exists_eq_comp_of_mem_vertices c hy_mem
  have hp₂_sub : ∀ z ∈ p₂.vertices, z ∈ c.vertices := by
    intro z hz
    rw [hp, TauCeti.ArrowWalk.vertices_comp, List.mem_append]
    exact .inr hz
  have hq₁_sub : ∀ z ∈ q₁.vertices, z ∈ c.vertices := by
    intro z hz
    rw [hq, TauCeti.ArrowWalk.vertices_comp, List.mem_append]
    have hsplit : q₁.vertices.dropLast ++ [y.1] = q₁.vertices :=
      Quiver.Path.dropLast_append_end_eq q₁
    rw [← hsplit, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact .inl hz
    · exact .inr (Quiver.Path.start_mem_vertices q₂)
  refine Digraph.reflTransGen_induce_iff.mpr ⟨p₂.comp q₁, fun z hz ↦ ?_⟩
  rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hz
  exact (hmem_iff z).mp (hz.elim (fun h ↦ hp₂_sub z (List.mem_of_mem_dropLast h)) (hq₁_sub z))

private lemma transGen_of_induce_sub {V : Type*} {D : Digraph V} {S : Set V}
    {x y : S} (hxy : TransGen (D.induce S).Adj x y) : TransGen D.Adj x.1 y.1 := by
  induction hxy with
  | single hadj => exact .single (Digraph.induce_adj.mp hadj)
  | tail _ hadj ih => exact ih.tail (Digraph.induce_adj.mp hadj)

private lemma isBKColorable_of_isTournament_ind_aux :
    ∀ (n : ℕ), 4 ≤ n → ∀ {V : Type*} [Fintype V] {T : Digraph V},
      Fintype.card V = n → T.IsTournament → T.IsStronglyConnected →
      BicoloredDigraph.IsBKColorable T := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn4 V _ T hcard hT hstrong
    rcases eq_or_lt_of_le hn4 with rfl | hlt4
    · exact isBKColorable_of_isTournament_of_card_eq_four hT hstrong hcard
    · classical
      obtain ⟨w, hT'_strong⟩ :=
        exists_omitted_vertex_induce_stronglyConnected hT hstrong (hcard ▸ hlt4)
      let S : Set V := {x : V | x ≠ w}
      let T' : Digraph S := T.induce S
      have hS_card : Fintype.card S = n - 1 := by
        dsimp only [S]
        rw [Fintype.card_of_subtype (Finset.univ.erase w) (by simp),
          Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hcard]
      have hT'_tour : T'.IsTournament := hT.induce S
      have hBK' : BicoloredDigraph.IsBKColorable T' :=
        ih (n - 1) (by omega) (by omega) hS_card hT'_tour hT'_strong
      obtain ⟨c', hbik'⟩ := (BicoloredDigraph.isBKColorable_iff_exists_colorFn T').mp hBK'
      rw [BicoloredDigraph.hasBikernel_iff] at hbik'
      obtain ⟨B', hB'⟩ := hbik'
      have hsub' : B'.Subsingleton :=
        hB'.subsingleton_of_complete fun u v huv ↦ by
          simp only [BicoloredDigraph.ofColorFn_toDigraph]
          exact hT'_tour.adj_or_adj huv
      have hB'_iff := (BicoloredDigraph.isBikernel_iff _ _).mp hB'
      obtain ⟨k, hkB'⟩ := hB'_iff.1
      have hB'eq : ∀ x ∈ B', x = k := fun x hx ↦ hsub' hx hkB'
      let G' := BicoloredDigraph.ofColorFn T' c'
      let c : V → V → ArcColor := fun x y ↦
        if hx : x = w then .one
        else if hy : y = w then .two
        else c' ⟨x, hx⟩ ⟨y, hy⟩
      let G := BicoloredDigraph.ofColorFn T c
      have hG'_arc1_lift : ∀ {a b : S}, TransGen G'.arc1.Adj a b → TransGen G.arc1.Adj a.1 b.1 := by
        intro a b hab
        induction hab with
        | @single y hay =>
          rw [BicoloredDigraph.ofColorFn_arc1_adj, Digraph.induce_adj] at hay
          refine .single ?_
          rw [BicoloredDigraph.ofColorFn_arc1_adj]
          refine ⟨hay.1, ?_⟩
          dsimp only [c]; rw [dite_eq_right a.2, dite_eq_right y.2]; exact hay.2
        | @tail y z _ hyz ih_arc =>
          rw [BicoloredDigraph.ofColorFn_arc1_adj, Digraph.induce_adj] at hyz
          refine ih_arc.tail ?_
          rw [BicoloredDigraph.ofColorFn_arc1_adj]
          refine ⟨hyz.1, ?_⟩
          dsimp only [c]; rw [dite_eq_right y.2, dite_eq_right z.2]; exact hyz.2
      have hG'_arc2_lift : ∀ {a b : S}, TransGen G'.arc2.Adj a b → TransGen G.arc2.Adj a.1 b.1 := by
        intro a b hab
        induction hab with
        | @single y hay =>
          rw [BicoloredDigraph.ofColorFn_arc2_adj, Digraph.induce_adj] at hay
          refine .single ?_
          rw [BicoloredDigraph.ofColorFn_arc2_adj]
          refine ⟨hay.1, ?_⟩
          dsimp only [c]; rw [dite_eq_right a.2, dite_eq_right y.2]; exact hay.2
        | @tail y z _ hyz ih_arc =>
          rw [BicoloredDigraph.ofColorFn_arc2_adj, Digraph.induce_adj] at hyz
          refine ih_arc.tail ?_
          rw [BicoloredDigraph.ofColorFn_arc2_adj]
          refine ⟨hyz.1, ?_⟩
          dsimp only [c]; rw [dite_eq_right y.2, dite_eq_right z.2]; exact hyz.2
      refine (BicoloredDigraph.isBKColorable_iff_exists_colorFn T).mpr ?_
      refine ⟨c, (BicoloredDigraph.hasBikernel_iff _).mpr ⟨{k.1}, ?_⟩⟩
      rw [BicoloredDigraph.isBikernel_iff,
        BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen,
        BicoloredDigraph.isAbsorbentColor1_iff_transGen,
        BicoloredDigraph.isDominantColor2_iff_transGen]
      refine ⟨⟨k.1, rfl⟩, ?_, ?_, ?_⟩
      · intro u hu v hv hne
        rw [Set.mem_singleton_iff] at hu hv
        exact (hne (hu.trans hv.symm)).elim
      · intro z hz
        rw [Set.mem_singleton_iff] at hz
        refine ⟨k.1, rfl, ?_⟩
        by_cases hzw : z = w
        · have hk_ne_z : k.1 ≠ z := fun h ↦ k.2 (h.trans hzw)
          have hreach := (Digraph.isStronglyConnected_iff_forall_reflTransGen.mp hstrong) z k.1
          have htr_zk : TransGen T.Adj z k.1 :=
            (Relation.reflTransGen_iff_eq_or_transGen.mp hreach).resolve_left hk_ne_z
          obtain ⟨y, hzy, -⟩ := TransGen.head'_iff.mp htr_zk
          have hyw : y ≠ w := fun h ↦ (hT.isLoopless.ne_of_adj hzy) (hzw.trans h.symm)
          have hG1_wy : G.arc1.Adj z y := by
            rw [BicoloredDigraph.ofColorFn_arc1_adj]
            exact ⟨hzy, by simp [c, hzw]⟩
          by_cases hyk : y = k.1
          · exact hyk ▸ .single hG1_wy
          · have hy_notB' : (⟨y, hyw⟩ : S) ∉ B' :=
              fun hyB' ↦ hyk (congrArg Subtype.val (hB'eq _ hyB'))
            obtain ⟨b', hb'B', htr'⟩ :=
              (BicoloredDigraph.isAbsorbentColor1_iff_transGen _ _).mp hB'_iff.2.2.1 hy_notB'
            rw [hB'eq b' hb'B'] at htr'
            exact .head hG1_wy (hG'_arc1_lift htr')
        · have hz_notB' : (⟨z, hzw⟩ : S) ∉ B' :=
            fun hzB' ↦ hz (congrArg Subtype.val (hB'eq _ hzB'))
          obtain ⟨b', hb'B', htr'⟩ :=
            (BicoloredDigraph.isAbsorbentColor1_iff_transGen _ _).mp hB'_iff.2.2.1 hz_notB'
          rw [hB'eq b' hb'B'] at htr'
          exact hG'_arc1_lift htr'
      · intro z hz
        rw [Set.mem_singleton_iff] at hz
        refine ⟨k.1, rfl, ?_⟩
        by_cases hzw : z = w
        · have hk_ne_z : k.1 ≠ z := fun h ↦ k.2 (h.trans hzw)
          have hreach := (Digraph.isStronglyConnected_iff_forall_reflTransGen.mp hstrong) k.1 z
          have htr_kz : TransGen T.Adj k.1 z :=
            (Relation.reflTransGen_iff_eq_or_transGen.mp hreach).resolve_left hk_ne_z.symm
          obtain ⟨x, -, hxz⟩ := TransGen.tail'_iff.mp htr_kz
          have hxw : x ≠ w := fun h ↦ (hT.isLoopless.ne_of_adj hxz) (h.trans hzw.symm)
          have hG2_xw : G.arc2.Adj x z := by
            rw [BicoloredDigraph.ofColorFn_arc2_adj]
            exact ⟨hxz, by dsimp only [c]; rw [dite_eq_right hxw, dite_eq_left hzw]⟩
          by_cases hxk : x = k.1
          · exact hxk ▸ .single hG2_xw
          · have hx_notB' : (⟨x, hxw⟩ : S) ∉ B' :=
              fun hxB' ↦ hxk (congrArg Subtype.val (hB'eq _ hxB'))
            obtain ⟨b', hb'B', htr'⟩ :=
              (BicoloredDigraph.isDominantColor2_iff_transGen _ _).mp hB'_iff.2.2.2 hx_notB'
            rw [hB'eq b' hb'B'] at htr'
            exact (hG'_arc2_lift htr').tail hG2_xw
        · have hz_notB' : (⟨z, hzw⟩ : S) ∉ B' :=
            fun hzB' ↦ hz (congrArg Subtype.val (hB'eq _ hzB'))
          obtain ⟨b', hb'B', htr'⟩ :=
            (BicoloredDigraph.isDominantColor2_iff_transGen _ _).mp hB'_iff.2.2.2 hz_notB'
          rw [hB'eq b' hb'B'] at htr'
          exact hG'_arc2_lift htr'

/-- **Theorem 7 (`arXiv:2503.11923v1`, lines 412–437)**: a finite tournament `T` on at least `4`
vertices is `BK`-colorable if and only if `T` is strongly connected. -/
theorem isBKColorable_iff_isStronglyConnected_of_isTournament
    {V : Type*} [Fintype V] (hcard : 4 ≤ Fintype.card V)
    {T : Digraph V} (hT : T.IsTournament) :
    BicoloredDigraph.IsBKColorable T ↔ T.IsStronglyConnected := by
  constructor
  · intro hBK
    rw [BicoloredDigraph.isBKColorable_iff] at hBK
    obtain ⟨G, rfl, _, hbik⟩ := hBK
    rw [BicoloredDigraph.hasBikernel_iff] at hbik
    obtain ⟨B, hB⟩ := hbik
    have hsub : B.Subsingleton :=
      hB.subsingleton_of_complete fun u v huv ↦ hT.adj_or_adj huv
    have hB_iff := (BicoloredDigraph.isBikernel_iff _ _).mp hB
    obtain ⟨b, hb⟩ := hB_iff.1
    have hBeq : ∀ x ∈ B, x = b := fun x hx ↦ hsub hx hb
    have hto : ∀ w : V, ReflTransGen G.toDigraph.Adj w b := by
      intro w
      by_cases hwb : w = b
      · exact hwb ▸ .refl
      · have hw_notB : w ∉ B := fun hwB ↦ hwb (hBeq w hwB)
        obtain ⟨x, hxB, htr⟩ :=
          (BicoloredDigraph.isAbsorbentColor1_iff_transGen _ _).mp hB_iff.2.2.1 hw_notB
        rw [hBeq x hxB] at htr
        have hle : G.arc1 ≤ G.toDigraph := fun _ _ h ↦ (G.toDigraph_adj _ _).mpr (.inl h)
        exact (TransGen.mono hle _ _ htr).to_reflTransGen
    have hfrom : ∀ w : V, ReflTransGen G.toDigraph.Adj b w := by
      intro w
      by_cases hwb : w = b
      · exact hwb ▸ .refl
      · have hw_notB : w ∉ B := fun hwB ↦ hwb (hBeq w hwB)
        obtain ⟨x, hxB, htr⟩ :=
          (BicoloredDigraph.isDominantColor2_iff_transGen _ _).mp hB_iff.2.2.2 hw_notB
        rw [hBeq x hxB] at htr
        have hle : G.arc2 ≤ G.toDigraph := fun _ _ h ↦ (G.toDigraph_adj _ _).mpr (.inr h)
        exact (TransGen.mono hle _ _ htr).to_reflTransGen
    rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
    exact fun u v ↦ (hto u).trans (hfrom v)
  · exact isBKColorable_of_isTournament_ind_aux (Fintype.card V) hcard rfl hT

/-! ### 3. Cyclic Classes and Partial Orders (`main.tex` lines 440–456) -/

section CyclicClassesBridge

variable {V : Type*}

/-- The mutual monochromatic reachability relation `u ~_c v` (`main.tex` line 442): `u = v` or
`u ≠ v` and there exist simple monochromatic `u`-`v` and `v`-`u` paths of color `c`. -/
def BicoloredDigraph.SameMonoSCC (G : BicoloredDigraph V) (c : ArcColor) (u v : V) : Prop :=
  u = v ∨
    (u ≠ v ∧ (∃ P : List V, G.IsMonochromaticPathFromTo c P u v) ∧
      (∃ Q : List V, G.IsMonochromaticPathFromTo c Q v u))

/-- Definitional unfolding of `BicoloredDigraph.SameMonoSCC`. -/
lemma BicoloredDigraph.sameMonoSCC_def (G : BicoloredDigraph V) (c : ArcColor) (u v : V) :
    G.SameMonoSCC c u v =
      (u = v ∨
        (u ≠ v ∧ (∃ P : List V, G.IsMonochromaticPathFromTo c P u v) ∧
          (∃ Q : List V, G.IsMonochromaticPathFromTo c Q v u))) := by
  unfold BicoloredDigraph.SameMonoSCC; rfl

/-- Characterization of `BicoloredDigraph.SameMonoSCC`. -/
theorem BicoloredDigraph.sameMonoSCC_iff (G : BicoloredDigraph V) (c : ArcColor) (u v : V) :
    G.SameMonoSCC c u v ↔
      u = v ∨
        (u ≠ v ∧ (∃ P : List V, G.IsMonochromaticPathFromTo c P u v) ∧
          (∃ Q : List V, G.IsMonochromaticPathFromTo c Q v u)) := by
  unfold BicoloredDigraph.SameMonoSCC; rfl

/-- Mutual reachability `u ~_c v` holds if and only if `u` and `v` belong to the same strongly
connected component of `G.colorDigraph c`. -/
theorem BicoloredDigraph.sameMonoSCC_iff_toSCC_eq (G : BicoloredDigraph V) (c : ArcColor)
    (u v : V) :
    G.SameMonoSCC c u v ↔ (G.colorDigraph c).toSCC u = (G.colorDigraph c).toSCC v := by
  rw [BicoloredDigraph.sameMonoSCC_iff, Digraph.toSCC_eq_iff]
  by_cases huv : u = v
  · subst huv; simp [ReflTransGen.refl]
  · rw [BicoloredDigraph.exists_isMonochromaticPathFromTo_iff_transGen _ _ huv,
      BicoloredDigraph.exists_isMonochromaticPathFromTo_iff_transGen _ _ (Ne.symm huv)]
    simp [huv, Relation.reflTransGen_iff_eq_or_transGen, Ne.symm huv]

/-- `BicoloredDigraph.SameMonoSCC G c` is an equivalence relation on `V`. -/
theorem BicoloredDigraph.sameMonoSCC_equivalence (G : BicoloredDigraph V) (c : ArcColor) :
    Equivalence (G.SameMonoSCC c) where
  refl _ := .inl rfl
  symm h := (G.sameMonoSCC_iff_toSCC_eq c _ _).mpr ((G.sameMonoSCC_iff_toSCC_eq c _ _).mp h).symm
  trans h₁ h₂ :=
    (G.sameMonoSCC_iff_toSCC_eq c _ _).mpr
      (((G.sameMonoSCC_iff_toSCC_eq c _ _).mp h₁).trans
        ((G.sameMonoSCC_iff_toSCC_eq c _ _).mp h₂))

/-- The `c`-cyclic class `[u]_c` defined via `SameMonoSCC` coincides with the strongly connected
component carrier `((G.colorDigraph c).toSCC u).carrier`. -/
theorem BicoloredDigraph.setOf_sameMonoSCC_eq_carrier (G : BicoloredDigraph V) (c : ArcColor)
    (u : V) :
    {v : V | G.SameMonoSCC c u v} = ((G.colorDigraph c).toSCC u).carrier := by
  ext v
  rw [Set.mem_ofPred_eq, G.sameMonoSCC_iff_toSCC_eq c u v, Digraph.SCC.mem_carrier, eq_comm]

/-- The mutual reachability relation `u ~ v` in an uncolored digraph `D` (`main.tex` line 444):
`u = v` or `u ≠ v` and there exist simple directed paths from `u` to `v` and from `v` to `u`. -/
def SameDigraphSCC (D : Digraph V) (u v : V) : Prop :=
  u = v ∨
    (u ≠ v ∧ (∃ P : List V, D.IsDirectedPathFromTo P u v) ∧
      (∃ Q : List V, D.IsDirectedPathFromTo Q v u))

/-- Definitional unfolding of `SameDigraphSCC`. -/
lemma sameDigraphSCC_def (D : Digraph V) (u v : V) :
    SameDigraphSCC D u v =
      (u = v ∨
        (u ≠ v ∧ (∃ P : List V, D.IsDirectedPathFromTo P u v) ∧
          (∃ Q : List V, D.IsDirectedPathFromTo Q v u))) := by
  unfold SameDigraphSCC; rfl

/-- Characterization of `SameDigraphSCC`. -/
theorem sameDigraphSCC_iff (D : Digraph V) (u v : V) :
    SameDigraphSCC D u v ↔
      u = v ∨
        (u ≠ v ∧ (∃ P : List V, D.IsDirectedPathFromTo P u v) ∧
          (∃ Q : List V, D.IsDirectedPathFromTo Q v u)) := by
  unfold SameDigraphSCC; rfl

/-- Mutual reachability `SameDigraphSCC D u v` holds if and only if `D.toSCC u = D.toSCC v`. -/
theorem sameDigraphSCC_iff_toSCC_eq (D : Digraph V) (u v : V) :
    SameDigraphSCC D u v ↔ D.toSCC u = D.toSCC v := by
  rw [sameDigraphSCC_iff, Digraph.toSCC_eq_iff]
  by_cases huv : u = v
  · subst huv; simp [ReflTransGen.refl]
  · rw [BicoloredDigraph.exists_isDirectedPathFromTo_iff_transGen huv,
      BicoloredDigraph.exists_isDirectedPathFromTo_iff_transGen (Ne.symm huv)]
    simp [huv, Relation.reflTransGen_iff_eq_or_transGen, Ne.symm huv]

/-- `SameDigraphSCC D` is an equivalence relation on `V`. -/
theorem sameDigraphSCC_equivalence (D : Digraph V) : Equivalence (SameDigraphSCC D) where
  refl _ := .inl rfl
  symm h := (sameDigraphSCC_iff_toSCC_eq D _ _).mpr ((sameDigraphSCC_iff_toSCC_eq D _ _).mp h).symm
  trans h₁ h₂ :=
    (sameDigraphSCC_iff_toSCC_eq D _ _).mpr
      (((sameDigraphSCC_iff_toSCC_eq D _ _).mp h₁).trans
        ((sameDigraphSCC_iff_toSCC_eq D _ _).mp h₂))

/-- The reachability partial order `[u] ≤ [v]` on `D.SCC` (`main.tex` line 454) holds if and
only if `u = v` or `u ≠ v` and there exists a simple directed `u`-`v` path in `D`. -/
theorem toSCC_le_iff_eq_or_exists_isDirectedPathFromTo (D : Digraph V) (u v : V) :
    D.toSCC u ≤ D.toSCC v ↔ u = v ∨ (u ≠ v ∧ ∃ P : List V, D.IsDirectedPathFromTo P u v) := by
  rw [Digraph.toSCC_le_iff, Relation.reflTransGen_iff_eq_or_transGen]
  by_cases huv : u = v
  · subst huv; simp
  · rw [BicoloredDigraph.exists_isDirectedPathFromTo_iff_transGen huv]
    exact ⟨fun h ↦ .inr ⟨huv, h.resolve_left (Ne.symm huv)⟩,
      fun h ↦ h.elim (fun heq ↦ absurd heq huv) fun h2 ↦ .inr h2.2⟩

/-- The reachability partial order `[u]_c ≤_c [v]_c` on `(G.colorDigraph c).SCC` (`main.tex`
line 452) holds if and only if `u = v` or `u ≠ v` and there exists a simple monochromatic `u`-`v`
path of color `c`. -/
theorem colorDigraph_toSCC_le_iff (G : BicoloredDigraph V) (c : ArcColor) (u v : V) :
    (G.colorDigraph c).toSCC u ≤ (G.colorDigraph c).toSCC v ↔
      u = v ∨ (u ≠ v ∧ ∃ P : List V, G.IsMonochromaticPathFromTo c P u v) := by
  simpa [BicoloredDigraph.isMonochromaticPathFromTo_iff] using
    toSCC_le_iff_eq_or_exists_isDirectedPathFromTo (G.colorDigraph c) u v

end CyclicClassesBridge

/-! ### 4. Maximal `1`-Cyclic Classes, Minimal `2`-Cyclic Classes, and Theorem 8 -/

section Theorem8

variable {V : Type*}

/-- The set `M₁` of maximal `1`-cyclic classes in `G.arc1.SCC` (`main.tex` lines 466–468). -/
def BicoloredDigraph.maxColor1SCCs (G : BicoloredDigraph V) : Set G.arc1.SCC := {C | IsMax C}

/-- Definitional unfolding of `BicoloredDigraph.maxColor1SCCs`. -/
lemma BicoloredDigraph.maxColor1SCCs_def (G : BicoloredDigraph V) :
    G.maxColor1SCCs = {C | IsMax C} := by
  unfold BicoloredDigraph.maxColor1SCCs; rfl

/-- Membership characterization for `BicoloredDigraph.maxColor1SCCs`. -/
@[simp] theorem BicoloredDigraph.mem_maxColor1SCCs_iff (G : BicoloredDigraph V) (C : G.arc1.SCC) :
    C ∈ G.maxColor1SCCs ↔ IsMax C := by
  unfold BicoloredDigraph.maxColor1SCCs; rfl

/-- Maximal color-`1` cyclic classes are precisely the sink components of `G.arc1`. -/
theorem BicoloredDigraph.mem_maxColor1SCCs_iff_isSink (G : BicoloredDigraph V) (C : G.arc1.SCC) :
    C ∈ G.maxColor1SCCs ↔ C.IsSink :=
  (G.mem_maxColor1SCCs_iff C).trans Digraph.SCC.isSink_iff_isMax.symm

/-- The set `M₂` of minimal `2`-cyclic classes in `G.arc2.SCC` (`main.tex` lines 466–468). -/
def BicoloredDigraph.minColor2SCCs (G : BicoloredDigraph V) : Set G.arc2.SCC := {C | IsMin C}

/-- Definitional unfolding of `BicoloredDigraph.minColor2SCCs`. -/
lemma BicoloredDigraph.minColor2SCCs_def (G : BicoloredDigraph V) :
    G.minColor2SCCs = {C | IsMin C} := by
  unfold BicoloredDigraph.minColor2SCCs; rfl

/-- Membership characterization for `BicoloredDigraph.minColor2SCCs`. -/
@[simp] theorem BicoloredDigraph.mem_minColor2SCCs_iff (G : BicoloredDigraph V) (C : G.arc2.SCC) :
    C ∈ G.minColor2SCCs ↔ IsMin C := by
  unfold BicoloredDigraph.minColor2SCCs; rfl

/-- A strongly connected component `C : D.SCC` is minimal if and only if its reverse counterpart
`D.sccReverseEquiv.symm C` is a sink component of `D.reverse`. -/
theorem scc_isMin_iff_isSink_sccReverseEquiv_symm {D : Digraph V} {C : D.SCC} :
    IsMin C ↔ (D.sccReverseEquiv.symm C).IsSink := by
  rw [Digraph.SCC.isSink_iff_isMax]
  constructor
  · intro hmin R' hle
    rw [← D.sccReverseEquiv_le_iff] at hle ⊢
    simp only [Equiv.apply_symm_apply] at hle ⊢
    exact hmin hle
  · intro hmax C' hle
    have hle' : D.sccReverseEquiv.symm C ≤ D.sccReverseEquiv.symm C' := by
      rw [← D.sccReverseEquiv_le_iff]
      simpa using hle
    have hge' : D.sccReverseEquiv.symm C' ≤ D.sccReverseEquiv.symm C := hmax hle'
    rw [← D.sccReverseEquiv_le_iff] at hge'
    simpa using hge'

/-- Minimal color-`2` cyclic classes are precisely the components whose reverse image under
`G.arc2.sccReverseEquiv.symm` is a sink component of `G.arc2.reverse`. -/
theorem BicoloredDigraph.mem_minColor2SCCs_iff_isSink_sccReverseEquiv_symm
    (G : BicoloredDigraph V) (C : G.arc2.SCC) :
    C ∈ G.minColor2SCCs ↔ (G.arc2.sccReverseEquiv.symm C).IsSink :=
  (G.mem_minColor2SCCs_iff C).trans scc_isMin_iff_isSink_sccReverseEquiv_symm

/-- A strongly connected component `C : D.SCC` is minimal if and only if its carrier is closed
under incoming arcs. -/
theorem scc_isMin_iff_forall_adj {D : Digraph V} {C : D.SCC} :
    IsMin C ↔ ∀ u : V, ∀ v ∈ C.carrier, D.Adj u v → u ∈ C.carrier := by
  rw [scc_isMin_iff_isSink_sccReverseEquiv_symm, Digraph.SCC.isSink_iff_forall_adj]
  have hcar : (D.sccReverseEquiv.symm C).carrier = C.carrier := by
    have h := D.carrier_sccReverseEquiv (D.sccReverseEquiv.symm C)
    simpa using h.symm
  simp only [hcar, Digraph.reverse_adj]
  exact ⟨fun h u v hv huv ↦ h v hv u huv, fun h v hv u huv ↦ h u v hv huv⟩

/-- A strongly connected component `C : D.SCC` is minimal if and only if its carrier is closed
under backward reachability along `Relation.ReflTransGen D.Adj`. -/
theorem scc_isMin_iff_forall_reflTransGen {D : Digraph V} {C : D.SCC} :
    IsMin C ↔ ∀ u : V, ∀ v ∈ C.carrier, ReflTransGen D.Adj u v → u ∈ C.carrier := by
  rw [scc_isMin_iff_isSink_sccReverseEquiv_symm, Digraph.SCC.isSink_iff_forall_reflTransGen]
  have hcar : (D.sccReverseEquiv.symm C).carrier = C.carrier := by
    have h := D.carrier_sccReverseEquiv (D.sccReverseEquiv.symm C)
    simpa using h.symm
  simp only [hcar, Digraph.reflTransGen_reverse_iff]
  exact ⟨fun h u v hv huv ↦ h v hv u huv, fun h v hv u huv ↦ h u v hv huv⟩

/-- If `C : D.SCC` is minimal and `u` reaches `v ∈ C.carrier`, then `u ∈ C.carrier`. -/
theorem scc_isMin_mem_carrier_of_reflTransGen {D : Digraph V} {C : D.SCC} (hC : IsMin C)
    {u v : V} (hv : v ∈ C.carrier) (huv : ReflTransGen D.Adj u v) : u ∈ C.carrier :=
  scc_isMin_iff_forall_reflTransGen.mp hC u v hv huv

/-- On a finite vertex type, every strongly connected component lies below some maximal SCC. -/
theorem exists_le_isMax_scc [Finite V] (D : Digraph V) (C : D.SCC) :
    ∃ M : D.SCC, C ≤ M ∧ IsMax M := by
  obtain ⟨M, hMsink, hle⟩ := D.exists_isSink_le C
  exact ⟨M, hle, Digraph.SCC.isSink_iff_isMax.mp hMsink⟩

/-- On a finite vertex type, every strongly connected component lies above some minimal SCC. -/
theorem exists_isMin_le_scc [Finite V] (D : Digraph V) (C : D.SCC) :
    ∃ M : D.SCC, M ≤ C ∧ IsMin M := by
  obtain ⟨R, hRsink, hle⟩ := D.reverse.exists_isSink_le (D.sccReverseEquiv.symm C)
  refine ⟨D.sccReverseEquiv R, ?_, ?_⟩
  · rw [← D.sccReverseEquiv_le_iff] at hle
    simpa using hle
  · rw [scc_isMin_iff_isSink_sccReverseEquiv_symm]
    simpa using hRsink

private lemma exists_unique_mem_max1_of_isBikernel {G : BicoloredDigraph V} {B : Set V}
    (hB : G.IsBikernel B) {m₁ : G.arc1.SCC} (hm₁ : IsMax m₁) :
    ∃! v : V, v ∈ m₁.carrier ∧ v ∈ B := by
  have hB_iff := (BicoloredDigraph.isBikernel_iff _ _).mp hB
  obtain ⟨v', hv'⟩ := m₁.carrier_nonempty
  have hex : ∃ v : V, v ∈ m₁.carrier ∧ v ∈ B := by
    by_contra hno
    push Not at hno
    have hv'_notB : v' ∉ B := hno v' hv'
    obtain ⟨b, hbB, htr⟩ :=
      (BicoloredDigraph.isAbsorbentColor1_iff_transGen _ _).mp hB_iff.2.2.1 hv'_notB
    have hsink : m₁.IsSink := Digraph.SCC.isSink_iff_isMax.mpr hm₁
    have hb_mem : b ∈ m₁.carrier := hsink.mem_carrier_of_reflTransGen hv' htr.to_reflTransGen
    exact hno b hb_mem hbB
  obtain ⟨v, hv₁, hvB⟩ := hex
  refine ⟨v, ⟨hv₁, hvB⟩, ?_⟩
  rintro u ⟨hu₁, huB⟩
  by_contra huv
  have hrt : ReflTransGen G.arc1.Adj u v := Digraph.SCC.reflTransGen_of_mem_carrier hu₁ hv₁
  have htr : TransGen G.arc1.Adj u v :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp hrt).resolve_left (Ne.symm huv)
  rw [← BicoloredDigraph.colorDigraph_one] at htr
  exact (BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen _ _).mp
    hB_iff.2.1 huB hvB huv .one htr

private lemma exists_unique_mem_min2_of_isBikernel {G : BicoloredDigraph V} {B : Set V}
    (hB : G.IsBikernel B) {m₂ : G.arc2.SCC} (hm₂ : IsMin m₂) :
    ∃! v : V, v ∈ m₂.carrier ∧ v ∈ B := by
  have hB_iff := (BicoloredDigraph.isBikernel_iff _ _).mp hB
  obtain ⟨v', hv'⟩ := m₂.carrier_nonempty
  have hex : ∃ v : V, v ∈ m₂.carrier ∧ v ∈ B := by
    by_contra hno
    push Not at hno
    have hv'_notB : v' ∉ B := hno v' hv'
    obtain ⟨b, hbB, htr⟩ :=
      (BicoloredDigraph.isDominantColor2_iff_transGen _ _).mp hB_iff.2.2.2 hv'_notB
    have hb_mem : b ∈ m₂.carrier :=
      scc_isMin_mem_carrier_of_reflTransGen hm₂ hv' htr.to_reflTransGen
    exact hno b hb_mem hbB
  obtain ⟨v, hv₂, hvB⟩ := hex
  refine ⟨v, ⟨hv₂, hvB⟩, ?_⟩
  rintro u ⟨hu₂, huB⟩
  by_contra huv
  have hrt : ReflTransGen G.arc2.Adj u v := Digraph.SCC.reflTransGen_of_mem_carrier hu₂ hv₂
  have htr : TransGen G.arc2.Adj u v :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp hrt).resolve_left (Ne.symm huv)
  rw [← BicoloredDigraph.colorDigraph_two] at htr
  exact (BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen _ _).mp
    hB_iff.2.1 huB hvB huv .two htr

private lemma isMax_toSCC_arc1_of_mem_isBikernel [Finite V] {G : BicoloredDigraph V} {B : Set V}
    (hB : G.IsBikernel B) {b : V} (hb : b ∈ B) : IsMax (G.arc1.toSCC b) := by
  have hB_iff := (BicoloredDigraph.isBikernel_iff _ _).mp hB
  obtain ⟨M₁, hle, hmax⟩ := exists_le_isMax_scc G.arc1 (G.arc1.toSCC b)
  obtain ⟨b', ⟨hb'₁, hb'B⟩, -⟩ := exists_unique_mem_max1_of_isBikernel hB hmax
  have heq : G.arc1.toSCC b = M₁ := by
    by_contra hne
    have hbb'_ne : b ≠ b' := fun heq_v ↦ hne (heq_v ▸ hb'₁)
    have hle' : G.arc1.toSCC b ≤ G.arc1.toSCC b' := hb'₁.symm ▸ hle
    have hrt : ReflTransGen G.arc1.Adj b b' := Digraph.toSCC_le_iff.mp hle'
    have htr : TransGen G.arc1.Adj b b' :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp hrt).resolve_left hbb'_ne.symm
    rw [← BicoloredDigraph.colorDigraph_one] at htr
    exact (BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen _ _).mp
      hB_iff.2.1 hb hb'B hbb'_ne .one htr
  exact heq ▸ hmax

private lemma isMin_toSCC_arc2_of_mem_isBikernel [Finite V] {G : BicoloredDigraph V} {B : Set V}
    (hB : G.IsBikernel B) {b : V} (hb : b ∈ B) : IsMin (G.arc2.toSCC b) := by
  have hB_iff := (BicoloredDigraph.isBikernel_iff _ _).mp hB
  obtain ⟨M₂, hle, hmin⟩ := exists_isMin_le_scc G.arc2 (G.arc2.toSCC b)
  obtain ⟨b', ⟨hb'₂, hb'B⟩, -⟩ := exists_unique_mem_min2_of_isBikernel hB hmin
  have heq : G.arc2.toSCC b = M₂ := by
    by_contra hne
    have hbb'_ne : b' ≠ b := fun heq_v ↦ hne (heq_v.symm ▸ hb'₂)
    have hle' : G.arc2.toSCC b' ≤ G.arc2.toSCC b := hb'₂.symm ▸ hle
    have hrt : ReflTransGen G.arc2.Adj b' b := Digraph.toSCC_le_iff.mp hle'
    have htr : TransGen G.arc2.Adj b' b :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp hrt).resolve_left hbb'_ne.symm
    rw [← BicoloredDigraph.colorDigraph_two] at htr
    exact (BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen _ _).mp
      hB_iff.2.1 hb'B hb hbb'_ne .two htr
  exact heq ▸ hmin

/-- **Theorem 8 (`arXiv:2503.11923v1`, lines 466–481)**: a finite nonempty bicolored digraph `G`
has a bikernel by monochromatic paths if and only if there exists a bijection `f` between its
maximal `1`-cyclic classes and minimal `2`-cyclic classes such that `m₁ ∩ f m₁ ≠ ∅` for every
maximal `1`-cyclic class `m₁`. -/
theorem BicoloredDigraph.hasBikernel_iff_exists_equiv_cyclicClasses
    {V : Type*} [Finite V] [Nonempty V] (G : BicoloredDigraph V) :
    G.HasBikernel ↔
      ∃ f : {C : G.arc1.SCC | IsMax C} ≃ {C : G.arc2.SCC | IsMin C},
        ∀ m₁ : {C : G.arc1.SCC | IsMax C}, (m₁.1.carrier ∩ (f m₁).1.carrier).Nonempty := by
  classical
  constructor
  · intro hG
    rw [BicoloredDigraph.hasBikernel_iff] at hG
    obtain ⟨B, hB⟩ := hG
    have hex1 : ∀ m₁ : {C : G.arc1.SCC | IsMax C}, ∃ v : V, v ∈ m₁.1.carrier ∧ v ∈ B :=
      fun m₁ ↦ (exists_unique_mem_max1_of_isBikernel hB m₁.2).exists
    have hex2 : ∀ m₂ : {C : G.arc2.SCC | IsMin C}, ∃ v : V, v ∈ m₂.1.carrier ∧ v ∈ B :=
      fun m₂ ↦ (exists_unique_mem_min2_of_isBikernel hB m₂.2).exists
    let v₁ : {C : G.arc1.SCC | IsMax C} → V := fun m₁ ↦ Classical.choose (hex1 m₁)
    let v₂ : {C : G.arc2.SCC | IsMin C} → V := fun m₂ ↦ Classical.choose (hex2 m₂)
    have hv₁_spec : ∀ m₁, v₁ m₁ ∈ m₁.1.carrier ∧ v₁ m₁ ∈ B :=
      fun m₁ ↦ Classical.choose_spec (hex1 m₁)
    have hv₂_spec : ∀ m₂, v₂ m₂ ∈ m₂.1.carrier ∧ v₂ m₂ ∈ B :=
      fun m₂ ↦ Classical.choose_spec (hex2 m₂)
    let toFun : {C : G.arc1.SCC | IsMax C} → {C : G.arc2.SCC | IsMin C} := fun m₁ ↦
      ⟨G.arc2.toSCC (v₁ m₁), isMin_toSCC_arc2_of_mem_isBikernel hB (hv₁_spec m₁).2⟩
    let invFun : {C : G.arc2.SCC | IsMin C} → {C : G.arc1.SCC | IsMax C} := fun m₂ ↦
      ⟨G.arc1.toSCC (v₂ m₂), isMax_toSCC_arc1_of_mem_isBikernel hB (hv₂_spec m₂).2⟩
    have hleft : LeftInverse invFun toFun := by
      intro m₁
      have hv_eq : v₂ (toFun m₁) = v₁ m₁ :=
        (exists_unique_mem_min2_of_isBikernel hB (toFun m₁).2).unique
          (hv₂_spec (toFun m₁)) ⟨rfl, (hv₁_spec m₁).2⟩
      apply Subtype.ext
      change G.arc1.toSCC (v₂ (toFun m₁)) = m₁.1
      rw [hv_eq]
      exact (hv₁_spec m₁).1
    have hright : RightInverse invFun toFun := by
      intro m₂
      have hv_eq : v₁ (invFun m₂) = v₂ m₂ :=
        (exists_unique_mem_max1_of_isBikernel hB (invFun m₂).2).unique
          (hv₁_spec (invFun m₂)) ⟨rfl, (hv₂_spec m₂).2⟩
      apply Subtype.ext
      change G.arc2.toSCC (v₁ (invFun m₂)) = m₂.1
      rw [hv_eq]
      exact (hv₂_spec m₂).1
    refine ⟨⟨toFun, invFun, hleft, hright⟩, fun m₁ ↦ ?_⟩
    exact ⟨v₁ m₁, (hv₁_spec m₁).1, rfl⟩
  · rintro ⟨f, hf⟩
    let x : {C : G.arc1.SCC | IsMax C} → V := fun m₁ ↦ Classical.choose (hf m₁)
    have hx_spec : ∀ m₁, x m₁ ∈ m₁.1.carrier ∧ x m₁ ∈ (f m₁).1.carrier :=
      fun m₁ ↦ Classical.choose_spec (hf m₁)
    let B : Set V := Set.range x
    rw [BicoloredDigraph.hasBikernel_iff]
    refine ⟨B, ?_⟩
    rw [BicoloredDigraph.isBikernel_iff,
      BicoloredDigraph.isIndependentByMonochromaticPaths_iff_not_transGen,
      BicoloredDigraph.isAbsorbentColor1_iff_transGen,
      BicoloredDigraph.isDominantColor2_iff_transGen]
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      obtain ⟨M₁, -, hM₁⟩ := exists_le_isMax_scc G.arc1 (G.arc1.toSCC v₀)
      exact ⟨x ⟨M₁, hM₁⟩, ⟨⟨M₁, hM₁⟩, rfl⟩⟩
    · rintro u ⟨m₁, rfl⟩ v ⟨m₁', rfl⟩ hne c htr
      have hm_ne : m₁ ≠ m₁' := fun hm ↦ hne (hm ▸ rfl)
      cases c with
      | one =>
        rw [BicoloredDigraph.colorDigraph_one] at htr
        have hsink : m₁.1.IsSink := Digraph.SCC.isSink_iff_isMax.mpr m₁.2
        have hv_mem : x m₁' ∈ m₁.1.carrier :=
          hsink.mem_carrier_of_reflTransGen (hx_spec m₁).1 htr.to_reflTransGen
        have hm_eq : m₁ = m₁' := Subtype.ext (hv_mem.symm.trans (hx_spec m₁').1)
        exact hm_ne hm_eq
      | two =>
        rw [BicoloredDigraph.colorDigraph_two] at htr
        have hu_mem : x m₁ ∈ (f m₁').1.carrier :=
          scc_isMin_mem_carrier_of_reflTransGen (f m₁').2 (hx_spec m₁').2 htr.to_reflTransGen
        have hfm_eq : f m₁ = f m₁' := Subtype.ext ((hx_spec m₁).2.symm.trans hu_mem)
        exact hm_ne (f.injective hfm_eq)
    · intro v hv
      obtain ⟨M₁, hle, hM₁⟩ := exists_le_isMax_scc G.arc1 (G.arc1.toSCC v)
      let m₁ : {C : G.arc1.SCC | IsMax C} := ⟨M₁, hM₁⟩
      have hxb_mem : x m₁ ∈ B := ⟨m₁, rfl⟩
      have hne : v ≠ x m₁ := fun heq ↦ hv (heq ▸ hxb_mem)
      have hle' : G.arc1.toSCC v ≤ G.arc1.toSCC (x m₁) := by
        have hcar : G.arc1.toSCC (x m₁) = M₁ := (hx_spec m₁).1
        exact hcar ▸ hle
      have hrt : ReflTransGen G.arc1.Adj v (x m₁) := Digraph.toSCC_le_iff.mp hle'
      exact ⟨x m₁, hxb_mem,
        (Relation.reflTransGen_iff_eq_or_transGen.mp hrt).resolve_left hne.symm⟩
    · intro v hv
      obtain ⟨M₂, hle, hM₂⟩ := exists_isMin_le_scc G.arc2 (G.arc2.toSCC v)
      let m₂ : {C : G.arc2.SCC | IsMin C} := ⟨M₂, hM₂⟩
      let m₁ : {C : G.arc1.SCC | IsMax C} := f.symm m₂
      have hxb_mem : x m₁ ∈ B := ⟨m₁, rfl⟩
      have hne : x m₁ ≠ v := fun heq ↦ hv (heq ▸ hxb_mem)
      have hle' : G.arc2.toSCC (x m₁) ≤ G.arc2.toSCC v := by
        have hcar : G.arc2.toSCC (x m₁) = M₂ := by
          have h := (hx_spec m₁).2
          simpa [m₁] using h
        exact hcar ▸ hle
      have hrt : ReflTransGen G.arc2.Adj (x m₁) v := Digraph.toSCC_le_iff.mp hle'
      exact ⟨x m₁, hxb_mem,
        (Relation.reflTransGen_iff_eq_or_transGen.mp hrt).resolve_left hne.symm⟩

/-- Theorem 8 on an arbitrary finite vertex type `V` (making `Nonempty V` explicit, since an
empty digraph has no bikernel whereas the empty bijection on maximal/minimal classes exists
vacuously). -/
theorem BicoloredDigraph.hasBikernel_iff_nonempty_and_exists_equiv_cyclicClasses
    {V : Type*} [Finite V] (G : BicoloredDigraph V) :
    G.HasBikernel ↔
      Nonempty V ∧
        ∃ f : {C : G.arc1.SCC | IsMax C} ≃ {C : G.arc2.SCC | IsMin C},
          ∀ m₁ : {C : G.arc1.SCC | IsMax C}, (m₁.1.carrier ∩ (f m₁).1.carrier).Nonempty := by
  constructor
  · intro hG
    have hG' := hG
    rw [BicoloredDigraph.hasBikernel_iff] at hG'
    obtain ⟨B, hB⟩ := hG'
    have hne := ((BicoloredDigraph.isBikernel_iff _ _).mp hB).1
    have : Nonempty V := ⟨hne.some⟩
    exact ⟨‹Nonempty V›, (G.hasBikernel_iff_exists_equiv_cyclicClasses).mp hG⟩
  · rintro ⟨hV, hf⟩
    exact (G.hasBikernel_iff_exists_equiv_cyclicClasses).mpr hf

end Theorem8

end Papers.arxiv_2503_11923
