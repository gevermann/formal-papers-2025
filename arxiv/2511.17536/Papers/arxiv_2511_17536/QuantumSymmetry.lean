/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Husam Ismaeel, "Rado's Graph has no Quantum
   Symmetry", arXiv:2511.17536 (v1), https://arxiv.org/abs/2511.17536. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.QuantumAutomorphism
public import PaperLib.Combinatorics.SimpleGraph.RadoGraph
public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty
public import TauCeti.ModelTheory.Scott.RandomGraph

/-!
# Preliminaries on Quantum Automorphisms and Rado's Graph

Formalizes Section 2 (*Preliminaries*) of Husam Ismaeel, *"Rado's Graph has no Quantum Symmetry"*
(`arXiv:2511.17536v1`, 2025) on canonical `PaperLib` and `TauCeti` carriers inside
`namespace Papers.arxiv_2511_17536`.

## Main declarations

- `Papers.arxiv_2511_17536.quantumPermutation_iff_paper`: equivalence between
  `QuantumSymmetry.IsQuantumPermutation` and the definition of a quantum permutation via
  projections, SOT row/column sums to `1`, and orthogonality of distinct entries sharing a row or
  column.
- `Papers.arxiv_2511_17536.classicalPermutationℂ`,
  `Papers.arxiv_2511_17536.isQuantumPermutation_classicalPermutationℂ`,
  `Papers.arxiv_2511_17536.commute_classicalPermutationℂ`: classical permutation embedding at
  `H = ℂ` (Remark after Definition 2.1).
- `Papers.arxiv_2511_17536.quantumAutomorphism_iff_paper`: equivalence between
  `SimpleGraph.IsQuantumAutomorphism` and Definition 2.2 phrased
  via adjacency indicator equality.
- `Papers.arxiv_2511_17536.classicalAutomorphismℂ`,
  `Papers.arxiv_2511_17536.isQuantumAutomorphism_classicalAutomorphismℂ`,
  `Papers.arxiv_2511_17536.commute_classicalAutomorphismℂ`,
  `Papers.arxiv_2511_17536.hasQuantumSymmetry_iff_paper`: classical graph automorphism
  embedding at `H = ℂ` and the definition of quantum symmetry (Remarks after Definition 2.2).
- `Papers.arxiv_2511_17536.radoPrimesGraph_is_radoGraph`,
  `Papers.arxiv_2511_17536.countable_hasExtensionProperty_iff_iso_radoGraph`: the
  quadratic-residue prime graph and unique countable extension-property characterizations of Rado's
  graph (Section 2, final paragraph).

## Source correspondence

`main.tex` (`arXiv:2511.17536v1`):
- Definition 2.1 (`main.tex:37-43`): `quantumPermutation_iff_paper`.
- Remark (`main.tex:44`): `classicalPermutationℂ`, `isQuantumPermutation_classicalPermutationℂ`,
  `commute_classicalPermutationℂ`.
- Definition 2.2 (`main.tex:45-51`): `quantumAutomorphism_iff_paper`.
- Remarks (`main.tex:52-55`): `classicalAutomorphismℂ`,
  `isQuantumAutomorphism_classicalAutomorphismℂ`, `commute_classicalAutomorphismℂ`,
  `hasQuantumSymmetry_iff_paper`, `radoPrimesGraph_is_radoGraph`,
  `countable_hasExtensionProperty_iff_iso_radoGraph`.
-/

public section

namespace Papers.arxiv_2511_17536

open QuantumSymmetry SimpleGraph

section QuantumPermutations

variable {𝕜 X H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Characterization of a quantum permutation `u` of `X` on a Hilbert space `H`: every entry is an
orthogonal projection, rows and columns sum unconditionally to `1` in the strong operator topology
(`PointwiseConvergenceCLM`), and distinct entries in the same row or column are orthogonal
(`u x y * u a b = 0`). -/
theorem quantumPermutation_iff_paper (u : X → X → (H →L[𝕜] H)) :
    IsQuantumPermutation u ↔
      (∀ x y, IsStarProjection (u x y)) ∧
      (∀ x, HasSum
        (fun y ↦ ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (.id 𝕜) H H (u x y))
        (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (.id 𝕜) H H 1)) ∧
      (∀ y, HasSum
        (fun x ↦ ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (.id 𝕜) H H (u x y))
        (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (.id 𝕜) H H 1)) ∧
      (∀ x y a b, (x, y) ≠ (a, b) → (x = a ∨ y = b) → u x y * u a b = 0) := by
  rw [isQuantumPermutation_def]
  constructor
  · rintro ⟨hp, hr, hc, hro, hco⟩
    refine ⟨hp, hr, hc, fun x y a b hne hrc ↦ ?_⟩
    rcases hrc with rfl | rfl
    · exact hro x fun hy ↦ hne (by rw [hy])
    · exact hco y fun hx ↦ hne (by rw [hx])
  · rintro ⟨hp, hr, hc, hortho⟩
    refine ⟨hp, hr, hc, fun x {y₁ y₂} hne ↦ ?_, fun {x₁ x₂} y hne ↦ ?_⟩
    · exact hortho x y₁ x y₂ (fun h ↦ hne (congrArg Prod.snd h)) (Or.inl rfl)
    · exact hortho x₁ y x₂ y (fun h ↦ hne (congrArg Prod.fst h)) (Or.inr rfl)

/-- Classical permutation matrix on `H = ℂ` attached to `σ : Equiv.Perm X`. -/
noncomputable def classicalPermutationℂ (σ : Equiv.Perm X) : X → X → (ℂ →L[ℂ] ℂ) :=
  IsQuantumPermutation.classicalPerm ℂ ℂ σ

/-- Evaluation lemma for `classicalPermutationℂ`. -/
@[simp]
theorem classicalPermutationℂ_apply (σ : Equiv.Perm X) [DecidableEq X] (x y : X) :
    classicalPermutationℂ σ x y = if σ x = y then 1 else 0 :=
  IsQuantumPermutation.classicalPerm_apply σ x y

/-- Every classical permutation of `X` defines a quantum permutation on `H = ℂ`. -/
theorem isQuantumPermutation_classicalPermutationℂ (σ : Equiv.Perm X) :
    IsQuantumPermutation (classicalPermutationℂ σ) :=
  IsQuantumPermutation.isQuantumPermutation_classicalPerm σ

/-- Entries of `classicalPermutationℂ σ` pairwise commute. -/
theorem commute_classicalPermutationℂ (σ : Equiv.Perm X) (x y s t : X) :
    Commute (classicalPermutationℂ σ x y) (classicalPermutationℂ σ s t) :=
  IsQuantumPermutation.commute_classicalPerm σ x y s t

end QuantumPermutations

section QuantumAutomorphisms

variable {𝕜 V H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Adjacency-indicator characterization of a quantum automorphism of a simple graph `G`: a
quantum permutation `u` of `V` satisfying `u x₁ y₁ * u x₂ y₂ = 0` whenever the adjacency
indicators of `(x₁, x₂)` and `(y₁, y₂)` differ. -/
theorem quantumAutomorphism_iff_paper (G : SimpleGraph V) (u : V → V → (H →L[𝕜] H)) :
    G.IsQuantumAutomorphism u ↔
      IsQuantumPermutation u ∧
        ∀ x₁ x₂ y₁ y₂,
          (by classical exact decide (G.Adj x₁ x₂) ≠ decide (G.Adj y₁ y₂)) →
          u x₁ y₁ * u x₂ y₂ = 0 := by
  classical
  rw [SimpleGraph.isQuantumAutomorphism_def]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h x₁ x₂ y₁ y₂ hne
    apply h
    intro hadj
    exact hne (by simp [hadj])
  · intro h x₁ x₂ y₁ y₂ hnot
    apply h
    intro heq
    apply hnot
    simpa [decide_eq_decide] using heq

/-- Classical graph automorphism matrix on `H = ℂ` attached to `e : G ≃g G`. -/
noncomputable def classicalAutomorphismℂ {G : SimpleGraph V} (e : G ≃g G) :
    V → V → (ℂ →L[ℂ] ℂ) :=
  G.classicalAut ℂ ℂ e

/-- Evaluation lemma for `classicalAutomorphismℂ`. -/
@[simp]
theorem classicalAutomorphismℂ_apply {G : SimpleGraph V} (e : G ≃g G) [DecidableEq V]
    (x y : V) : classicalAutomorphismℂ e x y = if e x = y then 1 else 0 :=
  G.classicalAut_apply e x y

/-- Every classical graph automorphism defines a quantum automorphism on `H = ℂ`. -/
theorem isQuantumAutomorphism_classicalAutomorphismℂ {G : SimpleGraph V} (e : G ≃g G) :
    G.IsQuantumAutomorphism (classicalAutomorphismℂ e) :=
  G.isQuantumAutomorphism_classicalAut e

/-- Entries of `classicalAutomorphismℂ e` pairwise commute. -/
theorem commute_classicalAutomorphismℂ {G : SimpleGraph V} (e : G ≃g G) (x y s t : V) :
    Commute (classicalAutomorphismℂ e x y) (classicalAutomorphismℂ e s t) :=
  G.commute_classicalAut e x y s t

end QuantumAutomorphisms

section QuantumSymmetryEquiv

universe u

/-- A simple graph `G` has quantum symmetry iff it admits a quantum automorphism over `ℂ` whose
entries do not all commute. -/
theorem hasQuantumSymmetry_iff_paper {V : Type*} (G : SimpleGraph V) :
    G.HasQuantumSymmetry.{u} ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (u : V → V → (H →L[ℂ] H)),
        G.IsQuantumAutomorphism u ∧ ∃ x y s t : V, u x y * u s t ≠ u s t * u x y := by
  rw [SimpleGraph.hasQuantumSymmetry_def, SimpleGraph.hasQuantumSymmetryOver_def]
  simp only [Commute, SemiconjBy, ne_eq]

end QuantumSymmetryEquiv

section RadoGraphCharacterizations

/-- Rado's quadratic-residue graph on primes `p ≡ 1 (mod 4)` satisfies the extension property and
is isomorphic to the canonical countable random graph `TauCeti.radoGraph`. -/
theorem radoPrimesGraph_is_radoGraph :
    radoPrimesGraph.HasExtensionProperty ∧ Nonempty (radoPrimesGraph ≃g TauCeti.radoGraph) :=
  ⟨hasExtensionProperty_radoPrimesGraph, nonempty_iso_radoPrimesGraph_radoGraph⟩

/-- Uniqueness of Rado's graph among countable simple graphs: a countable graph `G` is isomorphic
to `TauCeti.radoGraph` iff it satisfies the finite extension property. -/
theorem countable_hasExtensionProperty_iff_iso_radoGraph {V : Type*} [Countable V]
    (G : SimpleGraph V) :
    Nonempty (G ≃g TauCeti.radoGraph) ↔ G.HasExtensionProperty :=
  TauCeti.nonempty_iso_radoGraph_iff

end RadoGraphCharacterizations

end Papers.arxiv_2511_17536
