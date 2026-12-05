module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Toyos-Marfurt, Petr Kuznetsov,
   "Space-Time Trade-off in Bounded Iterated Memory", arXiv:2509.13157,
   https://arxiv.org/abs/2509.13157. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2509_13157.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Greedy Star Algorithm, Termination Repair, Lemma 7, Lemma 8 Refutation, and Theorem 3

This module formalizes Section 5 of Toyos-Marfurt and Kuznetsov,
*"Space-Time Trade-off in Bounded Iterated Memory"* (`arXiv:2509.13157`):

## Main definitions

* `Papers.arxiv_2509_13157.algGreedyCoverLiteralIter`: faithful model of the literal Algorithm 2
  pseudocode (`main.tex:822-849`, with `V_u ← V_u ∪ V(S)` at `main.tex:836`).
* `Papers.arxiv_2509_13157.greedyStarFaceRounds`: repaired Algorithm 2 removing only the
  selected star center (`V_u ← V_u ∪ {v}`, matching the proof prose at `main.tex:859`) and
  assigning globally unique encodings to active vertices (`main.tex:863, 927`).
* `Papers.arxiv_2509_13157.gsProtocol`: the `ITER` protocol driven by the repaired Greedy Star
  encoding sequence under the Iterated Collect (`IC`) pattern (`main.tex:919-958`).
* `Papers.arxiv_2509_13157.monoColorStar` and
  `Papers.arxiv_2509_13157.completeBipartiteComplex`: concrete finite chromatic complexes
  refuting Lemma 8 and the 4-iteration outer-loop claim.

## Main results

* `Papers.arxiv_2509_13157.refute_alg_greedyCover_terminates` (termination disproof of literal
  Algorithm 2, `main.tex:828-845`): on the 6-vertex chromatic path `P₆` with vertex order
  `[0, 5, 2, 1, 3, 4]`, literal Algorithm 2 empties `V` after 2 iterations while leaving edge
  `{3, 4}` permanently uncovered.
* `Papers.arxiv_2509_13157.lemma_greedyStar_covers` (repaired Lemma 7, `main.tex:851-866`):
  repaired Greedy Star terminates in at most `|V(I)|` rounds and outputs an encoding sequence `ω_S`
  satisfying `D(ω_S, I) = I`.
* `Papers.arxiv_2509_13157.refute_lemma_max_rounds_star` (refutation of Lemma 8,
  `lemma:max_rounds_star`, `main.tex:879-888`): on the 10-leaf single-color star (`n = 10, b = 1`),
  every `1`-bit cover needs at least `10` rounds (and even raw Definition 1 with 2 values needs at
  least `5`), exceeding `4 ⌈10 / 10⌉ = 4`; additionally `refute_greedyStar_four_outer_iterations`
  shows repaired Greedy Star requires at least `5 > 4` outer iterations on `K_{5,5}`.
* `Papers.arxiv_2509_13157.theorem_gs_gives_collect` (Theorem 3, `theorem:gs_gives_collect`,
  `main.tex:951-999`): `gsProtocol` induces a carrier-preserving chromatic isomorphism
  `ProtocolMapIso .ic _ I 1` (`Ξ_{GS}(I) ≅ Ξ_{FI_IC}(I)`).
-/

public section

namespace Papers.arxiv_2509_13157

open Finset

/-! ### Finite Star Operations and Literal vs. Repaired Algorithm 2 -/

/-- The finite set of all vertices of a chromatic complex on a finite vertex type `V`. -/
noncomputable def allVertices {V Proc : Type*} [Fintype V]
    (I : ChromaticComplex V Proc) : Finset V := by
  classical
  exact Finset.univ.filter fun v => I.IsVertex v

theorem mem_allVertices_iff {V Proc : Type*} [Fintype V]
    {I : ChromaticComplex V Proc} {v : V} :
    v ∈ allVertices I ↔ I.IsVertex v := by
  classical
  simp [allVertices]

/-- The finite set of all faces of a chromatic complex on a finite vertex type `V`. -/
noncomputable def allFaces {V Proc : Type*} [Fintype V]
    (I : ChromaticComplex V Proc) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun σ => σ ∈ I.complex

/-- The finite set of faces in the closed star `St(I, v)` (`main.tex:279, 833`). -/
noncomputable def starFaces {V Proc : Type*} [Fintype V] [DecidableEq V]
    (I : ChromaticComplex V Proc) (v : V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun σ => σ ∈ (I.star v).complex

/-- The finite set of vertices in `St(I, v)` (`V(S)` in `main.tex:834-838`). -/
noncomputable def starVertices {V Proc : Type*} [Fintype V] [DecidableEq V]
    (I : ChromaticComplex V Proc) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w => (I.star v).IsVertex w

theorem mem_allFaces_iff {V Proc : Type*} [Fintype V]
    {I : ChromaticComplex V Proc} {σ : Finset V} :
    σ ∈ allFaces I ↔ σ ∈ I.complex := by
  classical
  simp [allFaces]

theorem mem_starFaces_iff {V Proc : Type*} [Fintype V] [DecidableEq V]
    {I : ChromaticComplex V Proc} {v : V} {σ : Finset V} :
    σ ∈ starFaces I v ↔ σ ∈ (I.star v).complex := by
  classical
  simp [starFaces]

theorem mem_starVertices_iff {V Proc : Type*} [Fintype V] [DecidableEq V]
    {I : ChromaticComplex V Proc} {v w : V} :
    w ∈ starVertices I v ↔ (I.star v).IsVertex w := by
  classical
  simp [starVertices]

private noncomputable def algGreedyStepFn {V Proc : Type*} [Fintype V] [DecidableEq V]
    (I : ChromaticComplex V Proc) (removeFullStar : Bool) (Vrem : Finset V)
    (acc : Finset (Finset V) × Finset V × Finset V) (v : V) :
    Finset (Finset V) × Finset V × Finset V := by
  classical
  exact if v ∈ Vrem ∧ ∀ w ∈ starVertices I v, Disjoint (starFaces I w) acc.1 then
    (acc.1 ∪ starFaces I v,
     acc.2.1 ∪ (if removeFullStar then starVertices I v else {v}),
     insert v acc.2.2)
  else acc

private theorem algGreedyStepFn_pos {V Proc : Type*} [Fintype V] [DecidableEq V]
    (I : ChromaticComplex V Proc) (removeFullStar : Bool) (Vrem : Finset V)
    (acc : Finset (Finset V) × Finset V × Finset V) (v : V)
    (h : v ∈ Vrem ∧ ∀ w ∈ starVertices I v, Disjoint (starFaces I w) acc.1) :
    algGreedyStepFn I removeFullStar Vrem acc v =
      (acc.1 ∪ starFaces I v,
       acc.2.1 ∪ (if removeFullStar then starVertices I v else {v}),
       insert v acc.2.2) := by
  unfold algGreedyStepFn
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

private theorem algGreedyStepFn_neg {V Proc : Type*} [Fintype V] [DecidableEq V]
    (I : ChromaticComplex V Proc) (removeFullStar : Bool) (Vrem : Finset V)
    (acc : Finset (Finset V) × Finset V × Finset V) (v : V)
    (h : ¬ (v ∈ Vrem ∧ ∀ w ∈ starVertices I v, Disjoint (starFaces I w) acc.1)) :
    algGreedyStepFn I removeFullStar Vrem acc v = acc := by
  unfold algGreedyStepFn
  exact ite_eq_right_of_eq_false _ _ (eq_false h)

/-- State of one inner `foreach` pass of Algorithm 2: `(U, Vu, chosen)` where `U` is the union of
stars selected in this outer iteration, `Vu` is the set of vertices to remove from `V`, and
`chosen` is the set of selected star centers. -/
noncomputable def algGreedyForEach {V Proc : Type*} [Fintype V] [DecidableEq V]
    (I : ChromaticComplex V Proc) (removeFullStar : Bool) (Vrem : Finset V) (order : List V) :
    Finset (Finset V) × Finset V × Finset V :=
  order.foldl (algGreedyStepFn I removeFullStar Vrem) (∅, ∅, ∅)

/-- One outer while-loop iteration of literal Algorithm 2
(`main.tex:828-845`, `V_u ← V_u ∪ V(S)`). -/
noncomputable def algGreedyCoverLiteralStep {V Proc : Type*} [Fintype V] [DecidableEq V]
    (I : ChromaticComplex V Proc) (order : List V)
    (st : Finset (Finset V) × Finset V) : Finset (Finset V) × Finset V :=
  let res := algGreedyForEach I true st.2 order
  (st.1 ∪ res.1, st.2 \ res.2.1)

/-- State `(A, V)` of literal Algorithm 2 after `k` outer iterations starting from
`(∅, V(I))`. -/
noncomputable def algGreedyCoverLiteralIter {V Proc : Type*} [Fintype V] [DecidableEq V]
    (I : ChromaticComplex V Proc) (order : List V) : ℕ → Finset (Finset V) × Finset V
  | 0 => (∅, allVertices I)
  | k + 1 => algGreedyCoverLiteralStep I order (algGreedyCoverLiteralIter I order k)

/-! ### Termination Disproof of Literal Algorithm 2 (`main.tex:828-845`) -/

/-- The 6-vertex chromatic path `P₆` (`0 - 1 - 2 - 3 - 4 - 5`) on 2 processes (`Fin 2`). -/
def path6Complex : ChromaticComplex (Fin 6) (Fin 2) where
  complex :=
    { faces := {τ | τ.Nonempty ∧
        (τ ⊆ {0, 1} ∨ τ ⊆ {1, 2} ∨ τ ⊆ {2, 3} ∨ τ ⊆ {3, 4} ∨ τ ⊆ {4, 5})}
      isRelLowerSet_faces := by
        rintro τ ⟨hne, h⟩
        refine ⟨hne, fun {τ'} hτ' hne' => ⟨hne', ?_⟩⟩
        rcases h with h | h | h | h | h
        · exact Or.inl (hτ'.trans h)
        · exact Or.inr (Or.inl (hτ'.trans h))
        · exact Or.inr (Or.inr (Or.inl (hτ'.trans h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hτ'.trans h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (hτ'.trans h)))) }
  color v := ⟨v.val % 2, Nat.mod_lt _ (by norm_num)⟩
  chromatic := by
    rintro τ ⟨_, h⟩ x hx y hy hcol
    rcases h with h | h | h | h | h <;>
    · have hx' := h hx; have hy' := h hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> first | rfl | (simp at hcol)

private theorem path6_isVertex (v : Fin 6) : path6Complex.IsVertex v := by
  rw [ChromaticComplex.isVertex_iff]
  fin_cases v
  · exact ⟨Finset.singleton_nonempty _, Or.inl (by decide)⟩
  · exact ⟨Finset.singleton_nonempty _, Or.inl (by decide)⟩
  · exact ⟨Finset.singleton_nonempty _, Or.inr (Or.inl (by decide))⟩
  · exact ⟨Finset.singleton_nonempty _, Or.inr (Or.inr (Or.inl (by decide)))⟩
  · exact ⟨Finset.singleton_nonempty _, Or.inr (Or.inr (Or.inr (Or.inl (by decide))))⟩
  · exact ⟨Finset.singleton_nonempty _, Or.inr (Or.inr (Or.inr (Or.inr (by decide))))⟩

private theorem path6_starVertices_eq :
    starVertices path6Complex 0 = {0, 1} ∧
    starVertices path6Complex 1 = {0, 1, 2} ∧
    starVertices path6Complex 2 = {1, 2, 3} ∧
    starVertices path6Complex 3 = {2, 3, 4} ∧
    starVertices path6Complex 4 = {3, 4, 5} ∧
    starVertices path6Complex 5 = {4, 5} := by
  have hmem : ∀ v w : Fin 6, w ∈ starVertices path6Complex v ↔
      ({w, v} : Finset (Fin 6)) ⊆ {0, 1} ∨ ({w, v} : Finset (Fin 6)) ⊆ {1, 2} ∨
      ({w, v} : Finset (Fin 6)) ⊆ {2, 3} ∨ ({w, v} : Finset (Fin 6)) ⊆ {3, 4} ∨
      ({w, v} : Finset (Fin 6)) ⊆ {4, 5} := by
    intro v w
    rw [mem_starVertices_iff, ChromaticComplex.isVertex_star_iff]
    change (path6Complex.IsVertex w ∧ ({w, v} : Finset (Fin 6)).Nonempty ∧ _) ↔ _
    simp only [path6_isVertex w, Finset.insert_nonempty, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext w; rw [hmem]; fin_cases w <;> decide

private theorem path6_mem_starFaces_iff (v : Fin 6) (σ : Finset (Fin 6)) :
    σ ∈ starFaces path6Complex v ↔ σ.Nonempty ∧
      ((σ ∪ {v} ⊆ {0, 1}) ∨ (σ ∪ {v} ⊆ {1, 2}) ∨ (σ ∪ {v} ⊆ {2, 3}) ∨
       (σ ∪ {v} ⊆ {3, 4}) ∨ (σ ∪ {v} ⊆ {4, 5})) := by
  rw [mem_starFaces_iff, ChromaticComplex.mem_star_iff]
  change (σ.Nonempty ∧ _) ∧ ((σ ∪ {v}).Nonempty ∧ _) ↔ _
  constructor
  · rintro ⟨⟨hne, _⟩, ⟨_, h⟩⟩; exact ⟨hne, h⟩
  · rintro ⟨hne, h⟩
    refine ⟨⟨hne, ?_⟩, ⟨hne.mono Finset.subset_union_left, h⟩⟩
    rcases h with h | h | h | h | h
    · exact Or.inl (Finset.subset_union_left.trans h)
    · exact Or.inr (Or.inl (Finset.subset_union_left.trans h))
    · exact Or.inr (Or.inr (Or.inl (Finset.subset_union_left.trans h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.subset_union_left.trans h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.subset_union_left.trans h))))

private theorem path6_starFaces_sub_union (v : Fin 6) {σ : Finset (Fin 6)}
    (hσ : σ ∈ starFaces path6Complex v) : σ ⊆ starVertices path6Complex v := by
  intro w hw
  rw [mem_starVertices_iff, ChromaticComplex.isVertex_star_iff]
  rw [mem_starFaces_iff, ChromaticComplex.mem_star_iff] at hσ
  refine ⟨path6_isVertex w, (path6Complex.complex.isRelLowerSet_faces hσ.2).2 ?_
    (Finset.insert_nonempty _ _)⟩
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact Finset.mem_union_left _ hw
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

/-- **Termination disproof of literal Algorithm 2** (`alg:greedyCover`, `main.tex:828-845`):
on the 6-vertex chromatic path `P₆` with vertex enumeration `[0, 5, 2, 1, 3, 4]`, literal
Algorithm 2 (`V_u ← V_u ∪ V(S)`, `main.tex:836`) empties the candidate set `V` after 2 iterations
while leaving the edge `{3, 4} ∈ P₆` permanently uncovered for all iterations `k : ℕ`, so the
`while A ≠ I` loop never terminates. -/
theorem refute_alg_greedyCover_terminates :
    let order : List (Fin 6) := [0, 5, 2, 1, 3, 4]
    order.Nodup ∧
    (∀ v : Fin 6, path6Complex.IsVertex v ↔ v ∈ order) ∧
    ({3, 4} : Finset (Fin 6)) ∈ path6Complex.complex ∧
    (algGreedyCoverLiteralIter path6Complex order 2).2 = ∅ ∧
    ∀ k : ℕ, ({3, 4} : Finset (Fin 6)) ∉ (algGreedyCoverLiteralIter path6Complex order k).1 := by
  classical
  let order : List (Fin 6) := [0, 5, 2, 1, 3, 4]
  have hnodup : order.Nodup := by decide
  have hord_mem : ∀ v : Fin 6, path6Complex.IsVertex v ↔ v ∈ order := fun v => by
    simp only [path6_isVertex v, true_iff]; fin_cases v <;> decide
  have h34_mem : ({3, 4} : Finset (Fin 6)) ∈ path6Complex.complex :=
    ⟨Finset.insert_nonempty _ _, Or.inr (Or.inr (Or.inr (Or.inl Subset.rfl)))⟩
  have hsv := path6_starVertices_eq
  have h34_not_0 : ({3, 4} : Finset (Fin 6)) ∉ starFaces path6Complex 0 := by
    rw [path6_mem_starFaces_iff]; decide
  have h34_not_5 : ({3, 4} : Finset (Fin 6)) ∉ starFaces path6Complex 5 := by
    rw [path6_mem_starFaces_iff]; decide
  have h34_not_2 : ({3, 4} : Finset (Fin 6)) ∉ starFaces path6Complex 2 := by
    rw [path6_mem_starFaces_iff]; decide
  have hdisj_4_0 : Disjoint (starFaces path6Complex 4) (starFaces path6Complex 0) := by
    refine Finset.disjoint_left.mpr fun σ h4 h0 => ?_
    have h4sub := (path6_starFaces_sub_union 4 h4).trans (by rw [hsv.2.2.2.2.1])
    have h0sub := (path6_starFaces_sub_union 0 h0).trans (by rw [hsv.1])
    obtain ⟨z, hz⟩ := (path6_mem_starFaces_iff 4 σ).mp h4 |>.1
    have hz4 := h4sub hz; have hz0 := h0sub hz
    fin_cases z <;> simp at hz4 hz0
  have hdisj_5_0 : Disjoint (starFaces path6Complex 5) (starFaces path6Complex 0) := by
    refine Finset.disjoint_left.mpr fun σ h5 h0 => ?_
    have h5sub := (path6_starFaces_sub_union 5 h5).trans (by rw [hsv.2.2.2.2.2])
    have h0sub := (path6_starFaces_sub_union 0 h0).trans (by rw [hsv.1])
    obtain ⟨z, hz⟩ := (path6_mem_starFaces_iff 5 σ).mp h5 |>.1
    have hz5 := h5sub hz; have hz0 := h0sub hz
    fin_cases z <;> simp at hz5 hz0
  have hiter0 : algGreedyCoverLiteralIter path6Complex order 0 = (∅, Finset.univ) := by
    simp only [algGreedyCoverLiteralIter, Prod.mk.injEq, true_and]
    ext v; simp [mem_allVertices_iff, path6_isVertex v]
  have h1_in_st0 : ({1} : Finset (Fin 6)) ∈ starFaces path6Complex 0 := by
    rw [path6_mem_starFaces_iff]; decide
  have h1_in_st1 : ({1} : Finset (Fin 6)) ∈ starFaces path6Complex 1 := by
    rw [path6_mem_starFaces_iff]; decide
  have h4_in_st5 : ({4} : Finset (Fin 6)) ∈ starFaces path6Complex 5 := by
    rw [path6_mem_starFaces_iff]; decide
  have h4_in_st4 : ({4} : Finset (Fin 6)) ∈ starFaces path6Complex 4 := by
    rw [path6_mem_starFaces_iff]; decide
  have hiter1 : algGreedyCoverLiteralIter path6Complex order 1 =
      (starFaces path6Complex 0 ∪ starFaces path6Complex 5, {2, 3}) := by
    change algGreedyCoverLiteralStep path6Complex order
      (algGreedyCoverLiteralIter path6Complex order 0) = _
    rw [hiter0]
    unfold algGreedyCoverLiteralStep algGreedyForEach
    dsimp only [order, List.foldl_cons, List.foldl_nil]
    have hc0 : (0 : Fin 6) ∈ (Finset.univ : Finset (Fin 6)) ∧
        ∀ w ∈ starVertices path6Complex 0, Disjoint (starFaces path6Complex w) ∅ :=
      ⟨Finset.mem_univ _, fun _ _ => Finset.disjoint_empty_right _⟩
    rw [algGreedyStepFn_pos _ _ _ _ 0 hc0]
    simp only [Finset.empty_union, ↓reduceIte]
    have hc5 : (5 : Fin 6) ∈ (Finset.univ : Finset (Fin 6)) ∧
        ∀ w ∈ starVertices path6Complex 5,
          Disjoint (starFaces path6Complex w) (starFaces path6Complex 0) := by
      refine ⟨Finset.mem_univ _, fun w hw => ?_⟩
      rw [hsv.2.2.2.2.2] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hdisj_4_0
      · exact hdisj_5_0
    rw [algGreedyStepFn_pos _ _ _ _ 5 hc5]
    simp only [↓reduceIte]
    have hc2 : ¬ ((2 : Fin 6) ∈ (Finset.univ : Finset (Fin 6)) ∧
        ∀ w ∈ starVertices path6Complex 2,
          Disjoint (starFaces path6Complex w)
            (starFaces path6Complex 0 ∪ starFaces path6Complex 5)) := fun h => by
      have h1_mem : (1 : Fin 6) ∈ starVertices path6Complex 2 := by rw [hsv.2.2.1]; decide
      exact Finset.disjoint_left.mp (h.2 1 h1_mem) h1_in_st1 (Finset.mem_union_left _ h1_in_st0)
    rw [algGreedyStepFn_neg _ _ _ _ 2 hc2]
    have hc1 : ¬ ((1 : Fin 6) ∈ (Finset.univ : Finset (Fin 6)) ∧
        ∀ w ∈ starVertices path6Complex 1,
          Disjoint (starFaces path6Complex w)
            (starFaces path6Complex 0 ∪ starFaces path6Complex 5)) := fun h => by
      have h1_mem : (1 : Fin 6) ∈ starVertices path6Complex 1 := by rw [hsv.2.1]; decide
      exact Finset.disjoint_left.mp (h.2 1 h1_mem) h1_in_st1 (Finset.mem_union_left _ h1_in_st0)
    rw [algGreedyStepFn_neg _ _ _ _ 1 hc1]
    have hc3 : ¬ ((3 : Fin 6) ∈ (Finset.univ : Finset (Fin 6)) ∧
        ∀ w ∈ starVertices path6Complex 3,
          Disjoint (starFaces path6Complex w)
            (starFaces path6Complex 0 ∪ starFaces path6Complex 5)) := fun h => by
      have h4_mem : (4 : Fin 6) ∈ starVertices path6Complex 3 := by rw [hsv.2.2.2.1]; decide
      exact Finset.disjoint_left.mp (h.2 4 h4_mem) h4_in_st4 (Finset.mem_union_right _ h4_in_st5)
    rw [algGreedyStepFn_neg _ _ _ _ 3 hc3]
    have hc4 : ¬ ((4 : Fin 6) ∈ (Finset.univ : Finset (Fin 6)) ∧
        ∀ w ∈ starVertices path6Complex 4,
          Disjoint (starFaces path6Complex w)
            (starFaces path6Complex 0 ∪ starFaces path6Complex 5)) := fun h => by
      have h4_mem : (4 : Fin 6) ∈ starVertices path6Complex 4 := by rw [hsv.2.2.2.2.1]; decide
      exact Finset.disjoint_left.mp (h.2 4 h4_mem) h4_in_st4 (Finset.mem_union_right _ h4_in_st5)
    rw [algGreedyStepFn_neg _ _ _ _ 4 hc4]
    refine Prod.ext (by simp) ?_
    dsimp only
    rw [hsv.1, hsv.2.2.2.2.2]
    decide
  have h3_in_st2 : ({3} : Finset (Fin 6)) ∈ starFaces path6Complex 2 := by
    rw [path6_mem_starFaces_iff]; decide
  have h3_in_st3 : ({3} : Finset (Fin 6)) ∈ starFaces path6Complex 3 := by
    rw [path6_mem_starFaces_iff]; decide
  have hiter2 : algGreedyCoverLiteralIter path6Complex order 2 =
      ((starFaces path6Complex 0 ∪ starFaces path6Complex 5) ∪ starFaces path6Complex 2, ∅) := by
    change algGreedyCoverLiteralStep path6Complex order
      (algGreedyCoverLiteralIter path6Complex order 1) = _
    rw [hiter1]
    unfold algGreedyCoverLiteralStep algGreedyForEach
    dsimp only [order, List.foldl_cons, List.foldl_nil]
    have h0n : ¬ ((0 : Fin 6) ∈ ({2, 3} : Finset (Fin 6)) ∧
        ∀ w ∈ starVertices path6Complex 0, Disjoint (starFaces path6Complex w) ∅) := fun h =>
      absurd h.1 (by decide)
    rw [algGreedyStepFn_neg _ _ _ _ 0 h0n]
    have h5n : ¬ ((5 : Fin 6) ∈ ({2, 3} : Finset (Fin 6)) ∧
        ∀ w ∈ starVertices path6Complex 5, Disjoint (starFaces path6Complex w) ∅) := fun h =>
      absurd h.1 (by decide)
    rw [algGreedyStepFn_neg _ _ _ _ 5 h5n]
    have h2y : (2 : Fin 6) ∈ ({2, 3} : Finset (Fin 6)) ∧
        ∀ w ∈ starVertices path6Complex 2, Disjoint (starFaces path6Complex w) ∅ :=
      ⟨by decide, fun _ _ => Finset.disjoint_empty_right _⟩
    rw [algGreedyStepFn_pos _ _ _ _ 2 h2y]
    simp only [Finset.empty_union, ↓reduceIte]
    have h1n : ¬ ((1 : Fin 6) ∈ ({2, 3} : Finset (Fin 6)) ∧
        ∀ w ∈ starVertices path6Complex 1,
          Disjoint (starFaces path6Complex w) (starFaces path6Complex 2)) := fun h =>
      absurd h.1 (by decide)
    rw [algGreedyStepFn_neg _ _ _ _ 1 h1n]
    have h3n : ¬ ((3 : Fin 6) ∈ ({2, 3} : Finset (Fin 6)) ∧
        ∀ w ∈ starVertices path6Complex 3,
          Disjoint (starFaces path6Complex w) (starFaces path6Complex 2)) := fun h => by
      have h3_mem : (3 : Fin 6) ∈ starVertices path6Complex 3 := by rw [hsv.2.2.2.1]; decide
      exact Finset.disjoint_left.mp (h.2 3 h3_mem) h3_in_st3 h3_in_st2
    rw [algGreedyStepFn_neg _ _ _ _ 3 h3n]
    have h4n : ¬ ((4 : Fin 6) ∈ ({2, 3} : Finset (Fin 6)) ∧
        ∀ w ∈ starVertices path6Complex 4,
          Disjoint (starFaces path6Complex w) (starFaces path6Complex 2)) := fun h =>
      absurd h.1 (by decide)
    rw [algGreedyStepFn_neg _ _ _ _ 4 h4n]
    refine Prod.ext rfl ?_
    dsimp only
    rw [hsv.2.2.1]
    decide
  have hstep_empty : ∀ A : Finset (Finset (Fin 6)),
      algGreedyCoverLiteralStep path6Complex order (A, ∅) = (A, ∅) := by
    intro A
    unfold algGreedyCoverLiteralStep algGreedyForEach
    have hfold : ∀ l : List (Fin 6),
        l.foldl (algGreedyStepFn path6Complex true ∅) (∅, ∅, ∅) = (∅, ∅, ∅) := by
      intro l
      induction l with
      | nil => rfl
      | cons a tl ih =>
        rw [List.foldl_cons, algGreedyStepFn_neg _ _ _ _ _ (by simp), ih]
    dsimp only
    rw [hfold]
    simp
  have hiter_ge2 : ∀ m : ℕ, algGreedyCoverLiteralIter path6Complex order (m + 2) =
      algGreedyCoverLiteralIter path6Complex order 2 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      change algGreedyCoverLiteralStep path6Complex order
        (algGreedyCoverLiteralIter path6Complex order (m + 2)) = _
      rw [ih, hiter2, hstep_empty]
  refine ⟨hnodup, hord_mem, h34_mem, by rw [hiter2], fun k => ?_⟩
  rcases k with _ | _ | m
  · rw [hiter0]; simp
  · rw [hiter1]
    simp [h34_not_0, h34_not_5]
  · rw [hiter_ge2 m, hiter2]
    simp [h34_not_0, h34_not_5, h34_not_2]

/-! ### Repaired Greedy Star Algorithm and Lemma 7 (`main.tex:851-866`) -/

private theorem foldl_greedy_progress {V Proc : Type*} [Fintype V] [DecidableEq V]
    (I : ChromaticComplex V Proc) (Vrem : Finset V) (l : List V) :
    ∀ acc : Finset (Finset V) × Finset V × Finset V,
      let f := algGreedyStepFn I false Vrem
      acc.2.2 ⊆ (l.foldl f acc).2.2 ∧
      (acc.2.2 ⊆ Vrem → (l.foldl f acc).2.2 ⊆ Vrem) ∧
      (acc.1 = ∅ → (∃ v ∈ l, v ∈ Vrem) → (l.foldl f acc).2.2.Nonempty) ∧
      ((∀ v ∈ acc.2.2, starFaces I v ⊆ acc.1) →
        ∀ v ∈ (l.foldl f acc).2.2, starFaces I v ⊆ (l.foldl f acc).1) := by
  induction l with
  | nil =>
    intro acc
    refine ⟨Subset.rfl, id, fun _ ⟨v, hv, _⟩ => by simp at hv, id⟩
  | cons a tl ih =>
    intro acc
    simp only [List.foldl_cons]
    have htl := ih (algGreedyStepFn I false Vrem acc a)
    by_cases hcond : a ∈ Vrem ∧ ∀ w ∈ starVertices I a, Disjoint (starFaces I w) acc.1
    · have hf_eq : algGreedyStepFn I false Vrem acc a =
          (acc.1 ∪ starFaces I a, acc.2.1 ∪ {a}, insert a acc.2.2) := by
        simpa using algGreedyStepFn_pos I false Vrem acc a hcond
      rw [hf_eq] at htl ⊢
      have hsub1 : acc.2.2 ⊆ insert a acc.2.2 := Finset.subset_insert a acc.2.2
      refine ⟨hsub1.trans htl.1, ?_, ?_, ?_⟩
      · intro hsub
        exact htl.2.1 (Finset.insert_subset_iff.mpr ⟨hcond.1, hsub⟩)
      · intro _ _
        exact ⟨a, htl.1 (Finset.mem_insert_self a acc.2.2)⟩
      · intro hinv
        refine htl.2.2.2 ?_
        intro v hv
        simp only [Finset.mem_insert] at hv
        rcases hv with rfl | hv'
        · exact Finset.subset_union_right
        · exact (hinv v hv').trans Finset.subset_union_left
    · have hf_eq : algGreedyStepFn I false Vrem acc a = acc :=
        algGreedyStepFn_neg I false Vrem acc a hcond
      rw [hf_eq] at htl ⊢
      refine ⟨htl.1, htl.2.1, fun h0 ⟨v, hv, hvV⟩ => ?_, htl.2.2.2⟩
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hvtl
      · exact absurd ⟨hvV, fun _ _ => h0 ▸ Finset.disjoint_empty_right _⟩ hcond
      · exact htl.2.2.1 h0 ⟨v, hvtl, hvV⟩

/-- Repaired Greedy Star outer-step helper: returns `(U, chosen)` with `Vu = chosen`
(`main.tex:859`). -/
noncomputable def greedyStarRepairedStep {V Proc : Type*} [Fintype V] [DecidableEq V]
    (I : ChromaticComplex V Proc) (order : List V) (Vrem : Finset V) :
    Finset (Finset V) × Finset V :=
  let res := algGreedyForEach I false Vrem order
  (res.1, res.2.2)

/-- List of per-round active vertex sets produced by repaired Algorithm 2 (`main.tex:828-845`
with `V_u ← V_u ∪ {v}` matching `main.tex:859`), terminating in at most `Vrem.card` rounds. -/
noncomputable def greedyStarRepairedRounds {V Proc : Type*} [Fintype V] [DecidableEq V]
    (I : ChromaticComplex V Proc) (order : List V) :
    (fuel : ℕ) → Finset V → List (Finset (Finset V))
  | 0, _ => []
  | fuel + 1, Vrem =>
    if Vrem = ∅ then []
    else
      let step := greedyStarRepairedStep I order Vrem
      step.1 :: greedyStarRepairedRounds I order fuel (Vrem \ step.2)

/-- Globally unique encoding function associated with a round's active subcomplex `U`: every
vertex appearing in some face of `U` writes its unique identifier `some ((Fintype.equivFin V) x)`,
and all inactive vertices write `none` (`⊥`, `main.tex:863, 927`). -/
noncomputable def roundEncodingOfFaces {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset (Finset V)) (x : V) : Option ℕ := by
  classical
  exact if ∃ σ ∈ U, x ∈ σ then some ((Fintype.equivFin V x).val) else none

/-- Full list of repaired Greedy Star encoding rounds for a finite chromatic complex `I` using a
complete vertex enumeration `order`. -/
noncomputable def greedyStarFaceRounds {V Proc : Type*} [Fintype V] [DecidableEq V]
    (I : ChromaticComplex V Proc) (order : List V) : List (Finset (Finset V)) :=
  greedyStarRepairedRounds I order (allVertices I).card (allVertices I)

/-- Indexed sequence of encoding functions `ω_S(I)` returned by repaired Greedy Star. -/
noncomputable def greedyStarEncodings {V Proc : Type*} [Fintype V] [DecidableEq V]
    (I : ChromaticComplex V Proc) (order : List V)
    (k : Fin (greedyStarFaceRounds I order).length) (x : V) : Option ℕ :=
  roundEncodingOfFaces ((greedyStarFaceRounds I order)[k.val]) x

/-- **Lemma 7 (repaired)** (`main.tex:851-866`): for any finite chromatic complex `I` and complete
vertex enumeration `order`, repaired Greedy Star terminates in at most `|V(I)|` rounds and outputs
a sequence of encoding functions `ω_S` such that `D(ω_S, I) = I`. -/
theorem lemma_greedyStar_covers {V Proc : Type*} [Fintype V] [DecidableEq V]
    (I : ChromaticComplex V Proc) (order : List V)
    (hord : ∀ v : V, I.IsVertex v → v ∈ order) :
    (greedyStarFaceRounds I order).length ≤ (allVertices I).card ∧
    distinguishableSubcomplex (greedyStarEncodings I order) I = I := by
  classical
  have hstep_props : ∀ Vrem : Finset V, (∀ v ∈ Vrem, v ∈ order) →
      let step := greedyStarRepairedStep I order Vrem
      step.2 ⊆ Vrem ∧
      (Vrem.Nonempty → step.2.Nonempty) ∧
      (∀ v ∈ step.2, starFaces I v ⊆ step.1) := by
    intro Vrem hsub
    have hfold := foldl_greedy_progress I Vrem order (∅, ∅, ∅)
    refine ⟨?_, ?_, ?_⟩
    · exact hfold.2.1 (Finset.empty_subset Vrem)
    · intro ⟨v, hv⟩
      exact hfold.2.2.1 rfl ⟨v, hsub v hv, hv⟩
    · exact hfold.2.2.2 (fun _ hv => by simp at hv)
  have hrounds_len : ∀ (fuel : ℕ) (Vrem : Finset V),
      (greedyStarRepairedRounds I order fuel Vrem).length ≤ fuel := by
    intro fuel
    induction fuel with
    | zero => intro _; simp [greedyStarRepairedRounds]
    | succ fuel ih =>
      intro Vrem
      unfold greedyStarRepairedRounds
      split
      · simp
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (ih _)
  have hrounds_cov : ∀ (fuel : ℕ) (Vrem : Finset V),
      Vrem.card ≤ fuel → (∀ v ∈ Vrem, v ∈ order) →
      ∀ v ∈ Vrem, ∃ U ∈ greedyStarRepairedRounds I order fuel Vrem, starFaces I v ⊆ U := by
    intro fuel
    induction fuel with
    | zero =>
      intro Vrem hcard _ v hv
      have hne : Vrem.Nonempty := ⟨v, hv⟩
      have hpos := Finset.card_pos.mpr hne
      omega
    | succ fuel ih =>
      intro Vrem hcard hsub v hv
      have hne : Vrem.Nonempty := ⟨v, hv⟩
      have hne_empty : Vrem ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
      unfold greedyStarRepairedRounds
      simp only [hne_empty, ↓reduceIte]
      have hp := hstep_props Vrem hsub
      by_cases hv_ch : v ∈ (greedyStarRepairedStep I order Vrem).2
      · exact ⟨(greedyStarRepairedStep I order Vrem).1, List.mem_cons_self .., hp.2.2 v hv_ch⟩
      · have hcard_lt : (Vrem \ (greedyStarRepairedStep I order Vrem).2).card < Vrem.card := by
          obtain ⟨w, hw⟩ := hp.2.1 hne
          exact Finset.card_lt_card (Finset.sdiff_ssubset hp.1 ⟨w, hw⟩)
        have hsub' : ∀ u ∈ Vrem \ (greedyStarRepairedStep I order Vrem).2, u ∈ order :=
          fun u hu => hsub u (Finset.mem_sdiff.mp hu).1
        obtain ⟨U, hU_mem, hU_sub⟩ :=
          ih (Vrem \ (greedyStarRepairedStep I order Vrem).2) (by omega) hsub' v
            (Finset.mem_sdiff.mpr ⟨hv, hv_ch⟩)
        exact ⟨U, List.mem_cons_of_mem _ hU_mem, hU_sub⟩
  refine ⟨hrounds_len _ _, ?_⟩
  rw [distinguishableSubcomplex_eq_self_iff]
  intro σ hσ
  obtain ⟨v, hvσ⟩ := (I.complex.isRelLowerSet_faces hσ).1
  have hv_vert : I.IsVertex v := I.isVertex_of_mem_face hσ hvσ
  have hv0 : v ∈ allVertices I := mem_allVertices_iff.mpr hv_vert
  have hsub0 : ∀ w ∈ allVertices I, w ∈ order := fun w hw => hord w (mem_allVertices_iff.mp hw)
  obtain ⟨U, hU_mem, hU_sub⟩ :=
    hrounds_cov (allVertices I).card (allVertices I) le_rfl hsub0 v hv0
  have hU_mem' : U ∈ greedyStarFaceRounds I order := hU_mem
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hU_mem'
  refine ⟨⟨idx, hidx_lt⟩, ?_⟩
  rw [isFaceDistinguishable_iff]
  intro w hwσ
  have hσ_star : σ ∈ starFaces I v := by
    rw [mem_starFaces_iff, ChromaticComplex.mem_star_iff]
    refine ⟨hσ, ?_⟩
    have hunion : σ ∪ {v} = σ := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hvσ)
    rwa [hunion]
  have hσ_U : σ ∈ (greedyStarFaceRounds I order)[idx] := hidx_eq.symm ▸ hU_sub hσ_star
  rw [isVertexDistinguishable_iff, isVertexDistinguishableRaw_iff]
  refine ⟨?_, I.isVertex_of_mem_face hσ hwσ, fun u _ => ?_⟩
  · simp only [greedyStarEncodings, roundEncodingOfFaces]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨σ, hσ_U, hwσ⟩)]
    rfl
  · rintro ⟨x, hxw, _, hω, _⟩
    simp only [greedyStarEncodings, roundEncodingOfFaces] at hω
    have hex_w : ∃ τ ∈ (greedyStarFaceRounds I order)[idx], w ∈ τ := ⟨σ, hσ_U, hwσ⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hex_w)] at hω
    by_cases hex_x : ∃ τ ∈ (greedyStarFaceRounds I order)[idx], x ∈ τ
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hex_x), Option.some.injEq] at hω
      have hfin : Fintype.equivFin V w = Fintype.equivFin V x := Fin.ext hω
      exact hxw ((Fintype.equivFin V).injective hfin).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hex_x)] at hω
      cases hω

/-! ### Refutation of Lemma 8 (`lemma:max_rounds_star`, `main.tex:879-888`) -/

/-- A `k`-leaf star complex on `n` process colors (`Fin (n + 1)`) where the hub `none` has color
`0` and all `k` leaves `some i` share color `1`. -/
def monoColorStar (n k : ℕ) : ChromaticComplex (Option (Fin k)) (Fin (n + 2)) where
  complex :=
    { faces := {τ | τ.Nonempty ∧ ∃ i : Fin k, τ ⊆ {none, some i}}
      isRelLowerSet_faces := by
        rintro τ ⟨hne, i, hsub⟩
        exact ⟨hne, fun {τ'} hτ' hne' => ⟨hne', i, hτ'.trans hsub⟩⟩ }
  color
    | none => 0
    | some _ => 1
  chromatic := by
    rintro τ ⟨_, i, hsub⟩ x hx y hy hcol
    have hx' := hsub hx; have hy' := hsub hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · rfl
    · simp at hcol
    · simp at hcol
    · rfl

theorem deg_monoColorStar_hub (n k : ℕ) : (monoColorStar n k).deg none = k := by
  have hN : (monoColorStar n k).neighborSet none =
      ((Finset.univ.image (some : Fin k → Option (Fin k))) : Set (Option (Fin k))) := by
    ext v
    rw [ChromaticComplex.mem_neighborSet_iff, ChromaticComplex.adj_iff_pair_mem, Finset.mem_coe,
      Finset.mem_image]
    change (none ≠ v ∧ ({none, v} : Finset _).Nonempty ∧
      ∃ i : Fin k, ({none, v} : Finset _) ⊆ {none, some i}) ↔ _
    constructor
    · rintro ⟨hne, -, i, hsub⟩
      have hv := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      exact ⟨i, Finset.mem_univ i, (hv.resolve_left hne.symm).symm⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨by simp, Finset.insert_nonempty _ _, i, Subset.rfl⟩
  rw [ChromaticComplex.deg_eq_ncard, hN, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ, Fintype.card_fin]

theorem deg_monoColorStar_le (n k : ℕ) (v : Option (Fin k)) :
    (monoColorStar n k).deg v ≤ k := by
  cases v with
  | none => rw [deg_monoColorStar_hub]
  | some i =>
    have hsub : (monoColorStar n k).neighborSet (some i) ⊆ ({none} : Finset (Option (Fin k))) := by
      intro u hu
      rw [ChromaticComplex.mem_neighborSet_iff, ChromaticComplex.adj_iff_pair_mem] at hu
      obtain ⟨hne, _, j, hsub'⟩ := hu
      have hi := hsub' (Finset.mem_insert_self (some i) {u})
      have hu' := hsub' (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hu'
      have hij : i = j := Option.some.inj (hi.resolve_left (by simp))
      subst hij
      rw [Finset.mem_coe, Finset.mem_singleton]
      exact hu'.resolve_right hne.symm
    have hle : (monoColorStar n k).deg (some i) ≤ 1 := by
      rw [ChromaticComplex.deg_eq_ncard]
      calc ((monoColorStar n k).neighborSet (some i)).ncard
          ≤ (({none} : Finset (Option (Fin k))) : Set _).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = 1 := by rw [Set.ncard_coe_finset, Finset.card_singleton]
    have hk : 1 ≤ k := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    omega

/-- **Refutation of Lemma 8** (`lemma:max_rounds_star`, `main.tex:879-888`):
on the 10-leaf single-color star complex `monoColorStar 8 10` (`n = 10` process colors,
`max_v deg(I, v) = 10`, `b = 1` bit), Lemma 8 claims an encoding cover of length
`≤ 4 * ⌈10 / (10 * (2^1 - 1))⌉ = 4`.
Yet NO `1`-bit covering sequence (`|Im_{≠ ⊥} ω_k| ≤ 1`) of length `R ≤ 4` exists (every such
cover requires `R ≥ 10`), and even under raw Definition 1 with 2 values `{0, 1}` no cover of
length `R ≤ 4` exists (every such cover requires `R ≥ 5`). -/
theorem refute_lemma_max_rounds_star :
    let I := monoColorStar 8 10
    (∀ v, I.deg v ≤ 10) ∧ I.deg none = 10 ∧
    4 * Nat.ceil ((10 : ℝ) / ((Fintype.card (Fin 10) : ℝ) * ((2 ^ 1 - 1 : ℕ) : ℝ))) = 4 ∧
    (¬ ∃ (E : Type) (R : ℕ) (ωs : Fin R → Option (Fin 10) → Option E),
      R ≤ 4 * Nat.ceil ((10 : ℝ) / ((Fintype.card (Fin 10) : ℝ) * ((2 ^ 1 - 1 : ℕ) : ℝ))) ∧
      (∀ k : Fin R, ∃ F : Finset E, F.card ≤ 2 ^ 1 - 1 ∧ ∀ v e, ωs k v = some e → e ∈ F) ∧
      distinguishableSubcomplex ωs I = I) ∧
    (¬ ∃ (R : ℕ) (ωs : Fin R → Option (Fin 10) → Bool),
      R ≤ 4 * Nat.ceil ((10 : ℝ) / ((Fintype.card (Fin 10) : ℝ) * ((2 ^ 1 - 1 : ℕ) : ℝ))) ∧
      ∀ σ ∈ I.complex, ∃ k : Fin R, IsFaceDistinguishableRaw I σ (ωs k)) := by
  have hceil : 4 * Nat.ceil ((10 : ℝ) /
      ((Fintype.card (Fin 10) : ℝ) * ((2 ^ 1 - 1 : ℕ) : ℝ))) = 4 := by
    rw [Fintype.card_fin]
    have h1 : ((10 : ℝ) / (((10 : ℕ) : ℝ) * ((2 ^ 1 - 1 : ℕ) : ℝ))) = 1 := by norm_num
    rw [h1, Nat.ceil_one]
  have hadj_leaf : ∀ i : Fin 10, (monoColorStar 8 10).Adj none (some i) := fun i => by
    rw [ChromaticComplex.adj_iff_pair_mem]
    exact ⟨by simp, Finset.insert_nonempty _ _, i, Subset.rfl⟩
  refine ⟨deg_monoColorStar_le 8 10, deg_monoColorStar_hub 8 10, hceil, ?_, ?_⟩
  · rintro ⟨E, R, ωs, hR, hbit, hcov⟩
    classical
    choose F hF_card hF_mem using hbit
    have hround : ∀ i : Fin 10, ∃ k : Fin R,
        IsVertexDistinguishable (monoColorStar 8 10) (ωs k) (some i) := fun i => by
      obtain ⟨k, hk⟩ := distinguishableSubcomplex_eq_self_iff.mp hcov {some i}
        ⟨Finset.singleton_nonempty _, i,
          Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      exact ⟨k, isFaceDistinguishable_iff.mp hk (some i) (Finset.mem_singleton_self _)⟩
    choose rOf hrOf using hround
    have hinj : Function.Injective rOf := by
      intro i j hij
      by_contra hne
      obtain ⟨ei, hei⟩ := Option.isSome_iff_exists.mp (isVertexDistinguishable_iff.mp (hrOf i)).1
      obtain ⟨ej, hej⟩ := Option.isSome_iff_exists.mp (isVertexDistinguishable_iff.mp (hrOf j)).1
      have heiF : ei ∈ F (rOf i) := hF_mem _ _ _ hei
      have hejF : ej ∈ F (rOf i) := hij ▸ hF_mem _ _ _ hej
      have heq_e : ei = ej := Finset.card_le_one.mp (hF_card (rOf i)) ei heiF ej hejF
      have hω : ωs (rOf i) (some i) = ωs (rOf i) (some j) := by
        rw [hei, hij, hej, heq_e]
      exact (isVertexDistinguishableRaw_iff.mp
        (isVertexDistinguishable_iff.mp (hrOf i)).2).2 none
        ((monoColorStar 8 10).adj_symm (hadj_leaf i))
        ⟨some j, fun h => hne (Option.some.inj h).symm, hadj_leaf j, hω, rfl⟩
    have hcard := Fintype.card_le_of_injective rOf hinj
    simp only [Fintype.card_fin] at hcard
    rw [hceil] at hR
    omega
  · rintro ⟨R, ωs, hR, hcov⟩
    classical
    have hround : ∀ i : Fin 10, ∃ k : Fin R,
        IsVertexDistinguishableRaw (monoColorStar 8 10) (ωs k) (some i) := fun i => by
      obtain ⟨k, hk⟩ := hcov {some i}
        ⟨Finset.singleton_nonempty _, i,
          Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      exact ⟨k, isFaceDistinguishableRaw_iff.mp hk (some i) (Finset.mem_singleton_self _)⟩
    choose rOf hrOf using hround
    let φ : Fin 10 → Fin R × Bool := fun i => (rOf i, ωs (rOf i) (some i))
    have hinj : Function.Injective φ := by
      intro i j heq
      by_contra hne
      have hk : rOf i = rOf j := congrArg Prod.fst heq
      have hω : ωs (rOf i) (some i) = ωs (rOf i) (some j) := by
        have hv : ωs (rOf i) (some i) = ωs (rOf j) (some j) := congrArg Prod.snd heq
        rwa [← hk] at hv
      exact (isVertexDistinguishableRaw_iff.mp (hrOf i)).2 none
        ((monoColorStar 8 10).adj_symm (hadj_leaf i))
        ⟨some j, fun h => hne (Option.some.inj h).symm, hadj_leaf j, hω, rfl⟩
    have hcard := Fintype.card_le_of_injective φ hinj
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hcard
    rw [hceil] at hR
    omega

/-- Complete bipartite chromatic complex `K_{m,m}` on 2 processes (`Fin 2`). -/
def completeBipartiteComplex (m : ℕ) : ChromaticComplex (Fin m ⊕ Fin m) (Fin 2) where
  complex :=
    { faces := {τ | τ.Nonempty ∧ ∃ i j : Fin m, τ ⊆ {Sum.inl i, Sum.inr j}}
      isRelLowerSet_faces := by
        rintro τ ⟨hne, i, j, hsub⟩
        exact ⟨hne, fun {τ'} hτ' hne' => ⟨hne', i, j, hτ'.trans hsub⟩⟩ }
  color
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  chromatic := by
    rintro τ ⟨_, i, j, hsub⟩ x hx y hy hcol
    have hx' := hsub hx; have hy' := hsub hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · rfl
    · simp at hcol
    · simp at hcol
    · rfl

/-- **Refutation of the 4-outer-iteration claim in the proof of Lemma 8** (`main.tex:901`):
on the complete bipartite complex `K_{5,5}` (`m = 5`, `n = 2`), every two vertices have graph
distance at most `2`, so every outer iteration of repaired Greedy Star can select at most ONE star
center; since 4 stars cover at most `4 * 5 = 20 < 25` edges, repaired Greedy Star cannot finish
in `≤ 4` outer iterations for ANY vertex enumeration `order`. -/
theorem refute_greedyStar_four_outer_iterations (order : List (Fin 5 ⊕ Fin 5))
    (hord : ∀ v : Fin 5 ⊕ Fin 5, (completeBipartiteComplex 5).IsVertex v → v ∈ order) :
    ¬ (greedyStarFaceRounds (completeBipartiteComplex 5) order).length ≤ 4 := by
  classical
  have hisV : ∀ v : Fin 5 ⊕ Fin 5, (completeBipartiteComplex 5).IsVertex v := fun v => by
    rw [ChromaticComplex.isVertex_iff]
    cases v with
    | inl i =>
      exact ⟨Finset.singleton_nonempty _, i, 0,
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
    | inr j =>
      exact ⟨Finset.singleton_nonempty _, 0, j,
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hstar_all_intersect : ∀ (u v : Fin 5 ⊕ Fin 5),
      ∃ w ∈ starVertices (completeBipartiteComplex 5) v,
        ¬ Disjoint (starFaces (completeBipartiteComplex 5) w)
          (starFaces (completeBipartiteComplex 5) u) := by
    intro u v
    cases u with
    | inl i =>
      cases v with
      | inl i' =>
        refine ⟨Sum.inr 0, ?_, ?_⟩
        · rw [mem_starVertices_iff, ChromaticComplex.isVertex_star_iff]
          exact ⟨hisV _, Finset.insert_nonempty _ _, i', 0, by simp [Finset.insert_subset_iff]⟩
        · rw [Finset.not_disjoint_iff]
          refine ⟨{Sum.inr 0}, ?_, ?_⟩
          · rw [mem_starFaces_iff, ChromaticComplex.mem_star_iff]
            exact ⟨ChromaticComplex.isVertex_iff.mp (hisV _),
              by simpa using ChromaticComplex.isVertex_iff.mp (hisV (Sum.inr 0))⟩
          · rw [mem_starFaces_iff, ChromaticComplex.mem_star_iff]
            exact ⟨ChromaticComplex.isVertex_iff.mp (hisV _),
              Finset.union_nonempty.mpr (Or.inl (Finset.singleton_nonempty _)), i, 0,
              by rw [Finset.singleton_union, Finset.pair_comm]⟩
      | inr j' =>
        refine ⟨Sum.inr j', ?_, ?_⟩
        · rw [mem_starVertices_iff, ChromaticComplex.isVertex_star_iff]
          exact ⟨hisV _, Finset.insert_nonempty _ _, 0, j', by simp⟩
        · rw [Finset.not_disjoint_iff]
          refine ⟨{Sum.inr j'}, ?_, ?_⟩
          · rw [mem_starFaces_iff, ChromaticComplex.mem_star_iff]
            exact ⟨ChromaticComplex.isVertex_iff.mp (hisV _),
              by simpa using ChromaticComplex.isVertex_iff.mp (hisV (Sum.inr j'))⟩
          · rw [mem_starFaces_iff, ChromaticComplex.mem_star_iff]
            exact ⟨ChromaticComplex.isVertex_iff.mp (hisV _),
              Finset.union_nonempty.mpr (Or.inl (Finset.singleton_nonempty _)), i, j',
              by rw [Finset.singleton_union, Finset.pair_comm]⟩
    | inr j =>
      cases v with
      | inl i' =>
        refine ⟨Sum.inl i', ?_, ?_⟩
        · rw [mem_starVertices_iff, ChromaticComplex.isVertex_star_iff]
          exact ⟨hisV _, Finset.insert_nonempty _ _, i', 0, by simp⟩
        · rw [Finset.not_disjoint_iff]
          refine ⟨{Sum.inl i'}, ?_, ?_⟩
          · rw [mem_starFaces_iff, ChromaticComplex.mem_star_iff]
            exact ⟨ChromaticComplex.isVertex_iff.mp (hisV _),
              by simpa using ChromaticComplex.isVertex_iff.mp (hisV (Sum.inl i'))⟩
          · rw [mem_starFaces_iff, ChromaticComplex.mem_star_iff]
            exact ⟨ChromaticComplex.isVertex_iff.mp (hisV _),
              Finset.union_nonempty.mpr (Or.inl (Finset.singleton_nonempty _)), i', j, by simp⟩
      | inr j' =>
        refine ⟨Sum.inl 0, ?_, ?_⟩
        · rw [mem_starVertices_iff, ChromaticComplex.isVertex_star_iff]
          exact ⟨hisV _, Finset.insert_nonempty _ _, 0, j', by simp⟩
        · rw [Finset.not_disjoint_iff]
          refine ⟨{Sum.inl 0}, ?_, ?_⟩
          · rw [mem_starFaces_iff, ChromaticComplex.mem_star_iff]
            exact ⟨ChromaticComplex.isVertex_iff.mp (hisV _),
              by simpa using ChromaticComplex.isVertex_iff.mp (hisV (Sum.inl 0))⟩
          · rw [mem_starFaces_iff, ChromaticComplex.mem_star_iff]
            exact ⟨ChromaticComplex.isVertex_iff.mp (hisV _),
              Finset.union_nonempty.mpr (Or.inl (Finset.singleton_nonempty _)), 0, j, by simp⟩
  have hfold_at_most_one : ∀ (Vrem : Finset (Fin 5 ⊕ Fin 5)) (l : List (Fin 5 ⊕ Fin 5))
      (acc : Finset (Finset (Fin 5 ⊕ Fin 5)) × Finset (Fin 5 ⊕ Fin 5) × Finset (Fin 5 ⊕ Fin 5)),
      (acc.1 = ∅ ∨ ∃ u, starFaces (completeBipartiteComplex 5) u ⊆ acc.1) →
      (acc.1 = ∅ →
        (l.foldl (algGreedyStepFn (completeBipartiteComplex 5) false Vrem) acc).1 = ∅ ∨
        ∃ u, (l.foldl (algGreedyStepFn (completeBipartiteComplex 5) false Vrem) acc).1 =
          starFaces (completeBipartiteComplex 5) u) ∧
      (∀ u, starFaces (completeBipartiteComplex 5) u ⊆ acc.1 →
        (l.foldl (algGreedyStepFn (completeBipartiteComplex 5) false Vrem) acc).1 = acc.1) := by
    intro Vrem l
    induction l with
    | nil =>
      intro acc _
      exact ⟨fun h0 => Or.inl h0, fun _ _ => rfl⟩
    | cons a tl ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      have hcond_false : ∀ u, starFaces (completeBipartiteComplex 5) u ⊆ acc.1 →
          ¬ (a ∈ Vrem ∧ ∀ w ∈ starVertices (completeBipartiteComplex 5) a,
              Disjoint (starFaces (completeBipartiteComplex 5) w) acc.1) := fun u hu h => by
        obtain ⟨w, hw, hnd⟩ := hstar_all_intersect u a
        exact hnd ((h.2 w hw).mono_right hu)
      constructor
      · intro h0
        by_cases hcond : a ∈ Vrem ∧ ∀ w ∈ starVertices (completeBipartiteComplex 5) a,
            Disjoint (starFaces (completeBipartiteComplex 5) w) acc.1
        · have hf_eq : algGreedyStepFn (completeBipartiteComplex 5) false Vrem acc a =
              (starFaces (completeBipartiteComplex 5) a, acc.2.1 ∪ {a}, insert a acc.2.2) := by
            rw [algGreedyStepFn_pos _ _ _ _ _ hcond, h0]; simp
          right
          refine ⟨a, ?_⟩
          rw [hf_eq]
          exact (ih _ (Or.inr ⟨a, Subset.rfl⟩)).2 a Subset.rfl
        · rw [algGreedyStepFn_neg _ _ _ _ _ hcond]
          exact (ih acc hacc).1 h0
      · intro u hu
        rw [algGreedyStepFn_neg _ _ _ _ _ (hcond_false u hu)]
        exact (ih acc hacc).2 u hu
  have hround_is_star : ∀ U ∈ greedyStarFaceRounds (completeBipartiteComplex 5) order,
      U = ∅ ∨ ∃ u : Fin 5 ⊕ Fin 5, U = starFaces (completeBipartiteComplex 5) u := by
    have haux : ∀ (fuel : ℕ) (Vrem : Finset (Fin 5 ⊕ Fin 5)) U,
        U ∈ greedyStarRepairedRounds (completeBipartiteComplex 5) order fuel Vrem →
        U = ∅ ∨ ∃ u : Fin 5 ⊕ Fin 5, U = starFaces (completeBipartiteComplex 5) u := by
      intro fuel
      induction fuel with
      | zero => intro _ _ h; simp [greedyStarRepairedRounds] at h
      | succ fuel ih =>
        intro Vrem U hU
        unfold greedyStarRepairedRounds at hU
        split at hU
        · simp at hU
        · simp only [List.mem_cons] at hU
          rcases hU with rfl | htl
          · exact (hfold_at_most_one Vrem order (∅, ∅, ∅) (Or.inl rfl)).1 rfl
          · exact ih _ U htl
    exact fun U hU => haux _ _ U hU
  let edges : Finset (Finset (Fin 5 ⊕ Fin 5)) :=
    (Finset.univ : Finset (Fin 5 × Fin 5)).image fun p => ({Sum.inl p.1, Sum.inr p.2} : Finset _)
  have hedges_card : edges.card = 25 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro p q hpq
      dsimp only at hpq
      have h1 : Sum.inl p.1 ∈ ({Sum.inl q.1, Sum.inr q.2} : Finset _) :=
        hpq ▸ Finset.mem_insert_self _ _
      have h2 : Sum.inr p.2 ∈ ({Sum.inl q.1, Sum.inr q.2} : Finset _) :=
        hpq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false, false_or,
        Sum.inl.injEq, Sum.inr.injEq] at h1 h2
      exact Prod.ext h1 h2
  have hstar_edge_card : ∀ u : Fin 5 ⊕ Fin 5,
      (edges ∩ starFaces (completeBipartiteComplex 5) u).card ≤ 5 := by
    intro u
    cases u with
    | inl i =>
      have hsub : edges ∩ starFaces (completeBipartiteComplex 5) (Sum.inl i) ⊆
          (Finset.univ : Finset (Fin 5)).image fun j => ({Sum.inl i, Sum.inr j} : Finset _) := by
        intro σ hσ
        obtain ⟨he, hs⟩ := Finset.mem_inter.mp hσ
        obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp he
        rw [mem_starFaces_iff, ChromaticComplex.mem_star_iff] at hs
        obtain ⟨_, i', j', hsub'⟩ := hs.2
        have ha : Sum.inl a ∈ ({Sum.inl i', Sum.inr j'} : Finset _) :=
          hsub' (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
        have hi : Sum.inl i ∈ ({Sum.inl i', Sum.inr j'} : Finset _) :=
          hsub' (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false,
          Sum.inl.injEq] at ha hi
        subst ha; subst hi
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    | inr j =>
      have hsub : edges ∩ starFaces (completeBipartiteComplex 5) (Sum.inr j) ⊆
          (Finset.univ : Finset (Fin 5)).image fun i => ({Sum.inl i, Sum.inr j} : Finset _) := by
        intro σ hσ
        obtain ⟨he, hs⟩ := Finset.mem_inter.mp hσ
        obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp he
        rw [mem_starFaces_iff, ChromaticComplex.mem_star_iff] at hs
        obtain ⟨_, i', j', hsub'⟩ := hs.2
        have hb : Sum.inr b ∈ ({Sum.inl i', Sum.inr j'} : Finset _) :=
          hsub' (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have hj : Sum.inr j ∈ ({Sum.inl i', Sum.inr j'} : Finset _) :=
          hsub' (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
          Sum.inr.injEq] at hb hj
        subst hb; subst hj
        exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hcov := (lemma_greedyStar_covers (completeBipartiteComplex 5) order hord).2
  set rounds := greedyStarFaceRounds (completeBipartiteComplex 5) order
  have hedges_cov : edges ⊆
      (Finset.univ : Finset (Fin rounds.length)).biUnion fun k => edges ∩ rounds[k.val] := by
    intro σ hσ
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hσ
    have hσ_K : ({Sum.inl i, Sum.inr j} : Finset (Fin 5 ⊕ Fin 5)) ∈
        (completeBipartiteComplex 5).complex :=
      ⟨Finset.insert_nonempty _ _, i, j, Subset.rfl⟩
    obtain ⟨k, hk⟩ := distinguishableSubcomplex_eq_self_iff.mp hcov _ hσ_K
    have hi_act := (isVertexDistinguishable_iff.mp
      (isFaceDistinguishable_iff.mp hk (Sum.inl i) (Finset.mem_insert_self _ _))).1
    have hj_act := (isVertexDistinguishable_iff.mp
      (isFaceDistinguishable_iff.mp hk (Sum.inr j)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).1
    simp only [greedyStarEncodings, roundEncodingOfFaces] at hi_act hj_act
    have hex_i : ∃ τ ∈ rounds[k.val], Sum.inl i ∈ τ := by
      by_contra h; simp [rounds, h] at hi_act
    have hex_j : ∃ τ ∈ rounds[k.val], Sum.inr j ∈ τ := by
      by_contra h; simp [rounds, h] at hj_act
    rcases hround_is_star _ (List.getElem_mem k.isLt) with hempty | ⟨u, hu_eq⟩
    · obtain ⟨τ, hτ, _⟩ := hex_i; rw [hempty] at hτ; simp at hτ
    · refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_inter.mpr ⟨hσ, ?_⟩⟩
      rw [hu_eq, mem_starFaces_iff, ChromaticComplex.mem_star_iff]
      refine ⟨hσ_K, ?_⟩
      obtain ⟨τi, hτi, hiτ⟩ := hex_i
      obtain ⟨τj, hτj, hjτ⟩ := hex_j
      rw [hu_eq, mem_starFaces_iff, ChromaticComplex.mem_star_iff] at hτi hτj
      cases u with
      | inl i0 =>
        obtain ⟨_, a, b, hsub'⟩ := hτi.2
        have h1 : Sum.inl i ∈ ({Sum.inl a, Sum.inr b} : Finset _) :=
          hsub' (Finset.mem_union_left _ hiτ)
        have h2 : Sum.inl i0 ∈ ({Sum.inl a, Sum.inr b} : Finset _) :=
          hsub' (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false,
          Sum.inl.injEq] at h1 h2
        have hii0 : i0 = i := h2.trans h1.symm
        rw [hii0]
        exact ⟨Finset.union_nonempty.mpr (Or.inl (Finset.insert_nonempty _ _)), i, j, by simp⟩
      | inr j0 =>
        obtain ⟨_, a, b, hsub'⟩ := hτj.2
        have h1 : Sum.inr j ∈ ({Sum.inl a, Sum.inr b} : Finset _) :=
          hsub' (Finset.mem_union_left _ hjτ)
        have h2 : Sum.inr j0 ∈ ({Sum.inl a, Sum.inr b} : Finset _) :=
          hsub' (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
          Sum.inr.injEq] at h1 h2
        have hjj0 : j0 = j := h2.trans h1.symm
        rw [hjj0]
        exact ⟨Finset.union_nonempty.mpr (Or.inl (Finset.insert_nonempty _ _)), i, j, by simp⟩
  have h25 : 25 ≤ 5 * rounds.length := by
    calc 25 = edges.card := hedges_card.symm
      _ ≤ (Finset.univ.biUnion fun k : Fin rounds.length => edges ∩ rounds[k.val]).card :=
          Finset.card_le_card hedges_cov
      _ ≤ ∑ k : Fin rounds.length, (edges ∩ rounds[k.val]).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin rounds.length, 5 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rcases hround_is_star _ (List.getElem_mem k.isLt) with hempty | ⟨u, hu_eq⟩
          · rw [hempty]; simp
          · rw [hu_eq]; exact hstar_edge_card u
      _ = 5 * rounds.length := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  omega

/-! ### Theorem 3: Greedy Star Simulates `FI_IC` (`theorem:gs_gives_collect`, `main.tex:951-999`) -/

/-- The `ITER` protocol `GS` driven by repaired Greedy Star (`main.tex:919-958`):
each process starts at `(some v, {v})`, in round `k` writes `greedyStarEncodings I order k v`, and
if active (`≠ none`), decodes every active neighbor's encoding into its accumulated vertex set. -/
noncomputable def gsProtocol {V Proc : Type*} [Fintype V] [DecidableEq V]
    (I : ChromaticComplex V Proc) (order : List V) :
    IterProtocol V Proc (Option V × Finset V) ℕ (greedyStarFaceRounds I order).length where
  initState v := (some v, {v})
  encode k st :=
    match st.1 with
    | some v => greedyStarEncodings I order k v
    | none => none
  nextState k st view :=
    match st.1 with
    | some v =>
      if (greedyStarEncodings I order k v).isSome then
        (some v, st.2 ∪ Finset.univ.filter fun w =>
          view (I.color w) = some ((Fintype.equivFin V w).val))
      else st
    | none => st

private theorem gsProtocol_runPrefix_eq {V Proc : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Proc] (I : ChromaticComplex V Proc) (order : List V)
    {σ : Finset V} (hσ : σ ∈ I.complex)
    (scheds : Fin (greedyStarFaceRounds I order).length → (Proc → Finset Proc)) :
    ∀ (t : ℕ) (ht : t ≤ (greedyStarFaceRounds I order).length) (p : Proc),
      (gsProtocol I order).runPrefix scheds ((gsProtocol I order).initStateOn I σ) t ht p =
        if h : ∃ v ∈ σ, I.color v = p then
          let v := h.choose
          some (some v, insert v (σ.filter fun w =>
            ∃ j : Fin (greedyStarFaceRounds I order).length, j.val < t ∧
              (greedyStarEncodings I order j v).isSome ∧
              (greedyStarEncodings I order j w).isSome ∧
              I.color w ∈ scheds j p))
        else none
  | 0, _, p => by
    classical
    rw [IterProtocol.runPrefix_zero]
    by_cases h : ∃ v ∈ σ, I.color v = p
    · have hv_mem : h.choose ∈ σ := h.choose_spec.1
      have hv_col : I.color h.choose = p := h.choose_spec.2
      have hinit := (gsProtocol I order).initStateOn_eq_some hσ hv_mem
      rw [hv_col] at hinit
      simp only [h, ↓reduceDIte]
      rw [hinit]
      simp [gsProtocol]
    · have hp_not : p ∉ σ.image I.color := by
        intro hp
        obtain ⟨v, hv, hvc⟩ := Finset.mem_image.mp hp
        exact h ⟨v, hv, hvc⟩
      simp only [h, ↓reduceDIte]
      exact (gsProtocol I order).initStateOn_eq_none hp_not
  | t + 1, ht, p => by
    classical
    have ih := gsProtocol_runPrefix_eq I order hσ scheds t (Nat.le_of_succ_le ht)
    rw [IterProtocol.runPrefix_succ]
    by_cases h : ∃ v ∈ σ, I.color v = p
    · have ihp := ih p
      simp only [h, ↓reduceDIte] at ihp
      rw [IterProtocol.runRound_some _ _ _ ihp]
      simp only [h, ↓reduceDIte]
      set v := h.choose
      set k : Fin (greedyStarFaceRounds I order).length := ⟨t, ht⟩
      have hview_iff : ∀ w : V,
          (if I.color w ∈ scheds k p then
            ((gsProtocol I order).runPrefix scheds ((gsProtocol I order).initStateOn I σ) t
              (Nat.le_of_succ_le ht) (I.color w)).bind ((gsProtocol I order).encode k)
           else none) = some ((Fintype.equivFin V w).val) ↔
          w ∈ σ ∧ (greedyStarEncodings I order k w).isSome ∧ I.color w ∈ scheds k p := by
        intro w
        constructor
        · intro hveq
          by_cases hws : I.color w ∈ scheds k p
          · simp only [hws, ↓reduceIte] at hveq
            rw [ih (I.color w)] at hveq
            by_cases hexw : ∃ u ∈ σ, I.color u = I.color w
            · simp only [hexw, ↓reduceDIte, Option.bind_some] at hveq
              have huσ : hexw.choose ∈ σ := hexw.choose_spec.1
              simp only [gsProtocol, greedyStarEncodings, roundEncodingOfFaces] at hveq
              by_cases hu_act : ∃ τ ∈ (greedyStarFaceRounds I order)[k.val], hexw.choose ∈ τ
              · simp only [hu_act, ↓reduceIte, Option.some.injEq] at hveq
                have huw : hexw.choose = w := (Fintype.equivFin V).injective (Fin.ext hveq)
                rw [huw] at huσ hu_act
                refine ⟨huσ, ?_, hws⟩
                simp [greedyStarEncodings, roundEncodingOfFaces, hu_act]
              · simp only [hu_act, ↓reduceIte] at hveq; cases hveq
            · simp only [hexw, ↓reduceDIte] at hveq; cases hveq
          · simp only [hws, ↓reduceIte] at hveq; cases hveq
        · rintro ⟨hwσ, hw_act, hws⟩
          have hexw : ∃ u ∈ σ, I.color u = I.color w := ⟨w, hwσ, rfl⟩
          simp only [hws, ↓reduceIte]
          rw [ih (I.color w)]
          simp only [hexw, ↓reduceDIte, Option.bind_some]
          have hch_eq : hexw.choose = w :=
            I.eq_of_mem_face_of_color_eq hσ hexw.choose_spec.1 hwσ hexw.choose_spec.2
          rw [hch_eq]
          simp only [gsProtocol, greedyStarEncodings, roundEncodingOfFaces] at hw_act ⊢
          by_cases hactw : ∃ τ ∈ (greedyStarFaceRounds I order)[k.val], w ∈ τ
          · simp only [hactw, ↓reduceIte]
          · simp [hactw] at hw_act
      by_cases hact : (greedyStarEncodings I order k v).isSome
      · change some (if (greedyStarEncodings I order k v).isSome then
          (some v, insert v (σ.filter _) ∪ Finset.univ.filter fun w =>
            (if I.color w ∈ scheds k p then
              ((gsProtocol I order).runPrefix scheds ((gsProtocol I order).initStateOn I σ) t
                (Nat.le_of_succ_le ht) (I.color w)).bind ((gsProtocol I order).encode k)
             else none) = some ((Fintype.equivFin V w).val))
          else _) = _
        simp only [hact, ↓reduceIte]
        congr 1; refine Prod.ext rfl ?_
        ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
          true_and, hview_iff w]
        constructor
        · rintro ((rfl | ⟨hwσ, j, hjt, hjv, hjw, hjs⟩) | ⟨hwσ, hkw, hks⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨hwσ, j, Nat.lt_succ_of_lt hjt, hjv, hjw, hjs⟩
          · exact Or.inr ⟨hwσ, k, Nat.lt_succ_self t, hact, hkw, hks⟩
        · rintro (rfl | ⟨hwσ, j, hjt, hjv, hjw, hjs⟩)
          · exact Or.inl (Or.inl rfl)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hjt with hlt | heq
            · exact Or.inl (Or.inr ⟨hwσ, j, hlt, hjv, hjw, hjs⟩)
            · have hjk : j = k := Fin.ext heq
              subst hjk
              exact Or.inr ⟨hwσ, hjw, hjs⟩
      · change some (if (greedyStarEncodings I order k v).isSome then _ else
          (some v, insert v (σ.filter _))) = _
        rw [ite_eq_right_of_eq_false _ _ (eq_false hact)]
        congr 1; refine Prod.ext rfl ?_
        ext w
        simp only [Finset.mem_insert, Finset.mem_filter]
        constructor
        · rintro (rfl | ⟨hwσ, j, hjt, hjv, hjw, hjs⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨hwσ, j, Nat.lt_succ_of_lt hjt, hjv, hjw, hjs⟩
        · rintro (rfl | ⟨hwσ, j, hjt, hjv, hjw, hjs⟩)
          · exact Or.inl rfl
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hjt with hlt | heq
            · exact Or.inr ⟨hwσ, j, hlt, hjv, hjw, hjs⟩
            · have hjk : j = k := Fin.ext heq
              subst hjk
              exact absurd hjv hact
    · have ihp := ih p
      simp only [h, ↓reduceDIte] at ihp
      rw [IterProtocol.runRound_none _ _ _ ihp]
      simp only [h, ↓reduceDIte]

/-- **Theorem 3** (`theorem:gs_gives_collect`, `main.tex:951-999`):
for any finite chromatic input complex `I` and complete vertex enumeration `order`, the Iterated
Collect protocol `gsProtocol I order` built from repaired Greedy Star induces a carrier-preserving
chromatic isomorphism `ProtocolMapIso .ic (gsProtocol I order) I 1` (`Ξ_{GS}(I) ≅ Ξ_{FI_IC}(I)`). -/
theorem theorem_gs_gives_collect.{u} {V Proc : Type u} [Fintype V] [DecidableEq V]
    [DecidableEq Proc] (I : ChromaticComplex V Proc) (order : List V)
    (hord : ∀ v : V, I.IsVertex v → v ∈ order) :
    Nonempty (ProtocolMapIso .ic (gsProtocol I order) I 1) := by
  classical
  have hcov : distinguishableSubcomplex (greedyStarEncodings I order) I = I :=
    (lemma_greedyStar_covers I order hord).2
  let toFI : Proc × (Option V × Finset V) → Proc × Finset V := fun x => (x.1, x.2.2)
  let fromFI : Proc × Finset V → Proc × (Option V × Finset V) := fun y =>
    if h : ∃ v ∈ y.2, I.color v = y.1 then (y.1, (some h.choose, y.2)) else (y.1, (none, y.2))
  have hmap_sub : ∀ (sub : PreAbstractSimplicialComplex V) (hsub : sub ≤ I.complex)
      (τ : Finset (Proc × (Option V × Finset V))),
      τ ∈ ((gsProtocol I order).protocolComplexOn .ic I sub).complex →
        τ.image toFI ∈ (fiStep .ic (I.subcomplex sub hsub)).complex := by
    intro sub hsub τ hτ
    rw [IterProtocol.mem_protocolComplexOn_iff] at hτ
    obtain ⟨hne, σ, hσ_sub, hσ_I, scheds, hallows, hrun⟩ := hτ
    obtain ⟨kStar, hkStar⟩ := distinguishableSubcomplex_eq_self_iff.mp hcov σ hσ_I
    have hkStar_act : ∀ v ∈ σ, (greedyStarEncodings I order kStar v).isSome := fun v hv =>
      (isVertexDistinguishable_iff.mp (isFaceDistinguishable_iff.mp hkStar v hv)).1
    let U : Finset Proc := σ.image I.color
    have hks : IsICScheduleOn U (scheds kStar) :=
      WriteReadPattern.allows_ic_iff.mp (hallows kStar)
    obtain ⟨_, _, rank, hinj, hord_k⟩ := hks
    let Sfin : Proc → Finset Proc := fun p =>
      if h : ∃ v ∈ σ, I.color v = p then
        (insert h.choose (σ.filter fun w =>
          ∃ j : Fin (greedyStarFaceRounds I order).length,
            (greedyStarEncodings I order j h.choose).isSome ∧
            (greedyStarEncodings I order j w).isSome ∧
            I.color w ∈ scheds j p)).image I.color
      else ∅
    have hSfin_ic : WriteReadPattern.ic.Allows U Sfin := by
      rw [WriteReadPattern.allows_ic_iff]
      refine ⟨?_, ?_, rank, hinj, fun p hp q hq hle => ?_⟩
      · intro p hp
        have hnex : ¬ ∃ v ∈ σ, I.color v = p := by
          rintro ⟨v, hv, rfl⟩; exact hp (Finset.mem_image_of_mem I.color hv)
        simp [Sfin, hnex]
      · intro p hp
        obtain ⟨v, hv, hvc⟩ := Finset.mem_image.mp hp
        have hex : ∃ u ∈ σ, I.color u = p := ⟨v, hv, hvc⟩
        simp only [Sfin, hex, ↓reduceDIte]
        refine Finset.image_subset_image ?_
        exact Finset.insert_subset hex.choose_spec.1 (Finset.filter_subset _ _)
      · obtain ⟨vp, hvpσ, hvpcol⟩ := Finset.mem_image.mp hp
        obtain ⟨vq, hvqσ, hvqcol⟩ := Finset.mem_image.mp hq
        have hex : ∃ u ∈ σ, I.color u = q := ⟨vq, hvqσ, hvqcol⟩
        simp only [Sfin, hex, ↓reduceDIte]
        refine Finset.mem_image.mpr ⟨vp, Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨hvpσ, kStar, hkStar_act _ hex.choose_spec.1, hkStar_act vp hvpσ,
            hvpcol.symm ▸ hord_k p hp q hq hle⟩), hvpcol⟩
    rw [mem_fiStep_iff]
    simp only [ChromaticComplex.subcomplex_complex, ChromaticComplex.subcomplex_color]
    refine ⟨hne.image toFI, σ, hσ_sub, Sfin, hSfin_ic, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hz_run := hrun z hz
    rw [IterProtocol.runFinal_eq, gsProtocol_runPrefix_eq I order hσ_I scheds] at hz_run
    by_cases hex : ∃ v ∈ σ, I.color v = z.1
    · simp only [hex, ↓reduceDIte, Option.some.injEq] at hz_run
      have hzU : z.1 ∈ U := Finset.mem_image.mpr ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2⟩
      refine ⟨hzU, ?_⟩
      have hz2 : z.2.2 = insert hex.choose (σ.filter fun w =>
          ∃ j : Fin (greedyStarFaceRounds I order).length,
            (greedyStarEncodings I order j hex.choose).isSome ∧
            (greedyStarEncodings I order j w).isSome ∧
            I.color w ∈ scheds j z.1) := by
        have h2 := congrArg Prod.snd hz_run.symm
        simpa only [Fin.isLt, true_and] using h2
      dsimp only [toFI]
      rw [hz2]
      have hsub_σ : insert hex.choose (σ.filter fun w =>
          ∃ j : Fin (greedyStarFaceRounds I order).length,
            (greedyStarEncodings I order j hex.choose).isSome ∧
            (greedyStarEncodings I order j w).isSome ∧
            I.color w ∈ scheds j z.1) ⊆ σ :=
        Finset.insert_subset hex.choose_spec.1 (Finset.filter_subset _ _)
      have hSfin_z : Sfin z.1 = (insert hex.choose (σ.filter fun w =>
          ∃ j : Fin (greedyStarFaceRounds I order).length,
            (greedyStarEncodings I order j hex.choose).isSome ∧
            (greedyStarEncodings I order j w).isSome ∧
            I.color w ∈ scheds j z.1)).image I.color := by
        simp [Sfin, hex]
      rw [hSfin_z]
      exact (I.filter_color_eq_of_subset hσ_I hsub_σ).symm
    · simp only [hex, ↓reduceDIte] at hz_run; cases hz_run
  have hinv_sub : ∀ (sub : PreAbstractSimplicialComplex V) (hsub : sub ≤ I.complex)
      (τ : Finset (Proc × Finset V)),
      τ ∈ (fiStep .ic (I.subcomplex sub hsub)).complex →
        τ.image fromFI ∈ ((gsProtocol I order).protocolComplexOn .ic I sub).complex := by
    intro sub hsub τ hτ
    rw [mem_fiStep_iff] at hτ
    obtain ⟨hne, σ, hσ_sub, S, hS, hview⟩ := hτ
    simp only [ChromaticComplex.subcomplex_complex, ChromaticComplex.subcomplex_color]
      at hσ_sub hS hview
    have hσ_I : σ ∈ I.complex := hsub hσ_sub
    obtain ⟨kStar, hkStar⟩ := distinguishableSubcomplex_eq_self_iff.mp hcov σ hσ_I
    have hkStar_act : ∀ v ∈ σ, (greedyStarEncodings I order kStar v).isSome := fun v hv =>
      (isVertexDistinguishable_iff.mp (isFaceDistinguishable_iff.mp hkStar v hv)).1
    rw [IterProtocol.mem_protocolComplexOn_iff]
    refine ⟨hne.image fromFI, σ, hσ_sub, hσ_I, fun _ => S, fun _ => hS, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hzU, hz2⟩ := hview z hz
    obtain ⟨v, hvσ, hvcol⟩ := Finset.mem_image.mp hzU
    have hv_in_z2 : v ∈ z.2 := by
      rw [hz2, Finset.mem_filter]
      exact ⟨hvσ, hvcol.symm ▸ WriteReadPattern.self_mem_of_allows hS hzU⟩
    have hex_z2 : ∃ u ∈ z.2, I.color u = z.1 := ⟨v, hv_in_z2, hvcol⟩
    have hex_σ : ∃ u ∈ σ, I.color u = z.1 := ⟨v, hvσ, hvcol⟩
    have hch_eq : hex_z2.choose = hex_σ.choose := by
      have h1 : hex_z2.choose ∈ σ :=
        (Finset.mem_filter.mp (Eq.mp (congrArg (hex_z2.choose ∈ ·) hz2) hex_z2.choose_spec.1)).1
      exact I.eq_of_mem_face_of_color_eq hσ_I h1 hex_σ.choose_spec.1
        (hex_z2.choose_spec.2.trans hex_σ.choose_spec.2.symm)
    simp only [fromFI, hex_z2, ↓reduceDIte]
    rw [IterProtocol.runFinal_eq, gsProtocol_runPrefix_eq I order hσ_I (fun _ => S)]
    simp only [hex_σ, ↓reduceDIte, Option.some.injEq]
    refine Prod.ext (congrArg some hch_eq.symm) ?_
    rw [hz2]
    ext w
    simp only [Finset.mem_insert, Finset.mem_filter, Fin.isLt, true_and]
    constructor
    · rintro (rfl | ⟨hwσ, _, _, _, hws⟩)
      · exact ⟨hex_σ.choose_spec.1,
          hex_σ.choose_spec.2.symm ▸ WriteReadPattern.self_mem_of_allows hS hzU⟩
      · exact ⟨hwσ, hws⟩
    · rintro ⟨hwσ, hws⟩
      exact Or.inr ⟨hwσ, kStar, hkStar_act _ hex_σ.choose_spec.1, hkStar_act w hwσ, hws⟩
  have hleft_inv : ∀ x : Proc × (Option V × Finset V),
      ((gsProtocol I order).protocolComplex .ic I).IsVertex x → fromFI (toFI x) = x := by
    intro x hx
    rw [ChromaticComplex.isVertex_iff, IterProtocol.mem_protocolComplex_iff] at hx
    obtain ⟨-, σ, hσ, scheds, _, hrun⟩ := hx
    have hx_run := hrun x (Finset.mem_singleton_self x)
    rw [IterProtocol.runFinal_eq, gsProtocol_runPrefix_eq I order hσ scheds] at hx_run
    by_cases hex : ∃ v ∈ σ, I.color v = x.1
    · simp only [hex, ↓reduceDIte, Option.some.injEq] at hx_run
      rcases x with ⟨p, st⟩
      dsimp only at hx_run
      rw [← hx_run]
      dsimp only [toFI, fromFI]
      let Sx := insert hex.choose (σ.filter fun w =>
        ∃ j : Fin (greedyStarFaceRounds I order).length,
          j.val < (greedyStarFaceRounds I order).length ∧
          (greedyStarEncodings I order j hex.choose).isSome ∧
          (greedyStarEncodings I order j w).isSome ∧ I.color w ∈ scheds j p)
      have hex2 : ∃ u ∈ Sx, I.color u = p :=
        ⟨hex.choose, Finset.mem_insert_self _ _, hex.choose_spec.2⟩
      change (if h : ∃ u ∈ Sx, I.color u = p then (p, some h.choose, Sx) else (p, none, Sx)) = _
      simp only [hex2, ↓reduceDIte]
      congr 2; congr 1
      have hsub : Sx ⊆ σ :=
        Finset.insert_subset hex.choose_spec.1 (Finset.filter_subset _ _)
      exact I.eq_of_mem_face_of_color_eq hσ (hsub hex2.choose_spec.1) hex.choose_spec.1
        (hex2.choose_spec.2.trans hex.choose_spec.2.symm)
    · simp only [hex, ↓reduceDIte] at hx_run; cases hx_run
  have hright_inv : ∀ y : Proc × Finset V,
      (iterFIStep .ic I 1).IsVertex y → toFI (fromFI y) = y := by
    rintro ⟨p, s⟩ _
    dsimp only [fromFI]
    split <;> rfl
  have hsub_full : I.subcomplex I.complex le_rfl = I := by ext τ <;> simp
  refine ⟨⟨⟨toFI, fromFI, hleft_inv, hright_inv, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro x _
    rw [iterFIStep_succ, fiStep_color, IterProtocol.protocolComplex_color]
  · intro τ hτ
    rw [IterProtocol.protocolComplex_eq_protocolComplexOn] at hτ
    rw [iterFIStep_succ, iterFIStep_zero, ← hsub_full]
    exact hmap_sub I.complex le_rfl τ hτ
  · intro τ hτ
    rw [IterProtocol.protocolComplex_eq_protocolComplexOn]
    rw [iterFIStep_succ, iterFIStep_zero, ← hsub_full] at hτ
    exact hinv_sub I.complex le_rfl τ hτ
  · intro sub hsub τ hτ
    rw [iterFIStep_succ, iterFIStep_zero]
    exact hmap_sub sub hsub τ hτ
  · intro sub hsub τ hτ
    rw [iterFIStep_succ, iterFIStep_zero] at hτ
    exact hinv_sub sub hsub τ hτ

/-! ### Non-Vacuity Witness -/

/-- Unconditional non-degenerate witness for repaired Lemma 7 and Theorem 3 on `path6Complex`. -/
theorem nonvacuity_greedyStar_path6 :
    let order : List (Fin 6) := [0, 5, 2, 1, 3, 4]
    distinguishableSubcomplex (greedyStarEncodings path6Complex order) path6Complex =
      path6Complex ∧
    Nonempty (ProtocolMapIso .ic (gsProtocol path6Complex order) path6Complex 1) := by
  have hord : ∀ v : Fin 6, path6Complex.IsVertex v → v ∈ ([0, 5, 2, 1, 3, 4] : List (Fin 6)) :=
    fun v _ => by fin_cases v <;> decide
  exact ⟨(lemma_greedyStar_covers path6Complex _ hord).2,
    theorem_gs_gives_collect path6Complex _ hord⟩

end Papers.arxiv_2509_13157
