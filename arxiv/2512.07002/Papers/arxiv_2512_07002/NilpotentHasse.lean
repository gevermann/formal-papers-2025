module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdenacer Makhlouf, Andrés
   Pérez-Rodríguez, "On formal deformations and degenerations of evolution algebras",
   arXiv:2512.07002, https://arxiv.org/abs/2512.07002v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07002.NilpotentClassification
public import Papers.arxiv_2512_07002.NilpotentHasseEdges

import PaperLib.Algebra.EvolutionAlgebra.Basic
import PaperLib.Algebra.EvolutionAlgebra.UpperAnnihilating
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Lie.Derivation.Basic

/-!
# Hasse Diagrams and Rigidity in Dimensions Two to Four

Complete Hasse diagrams, invariant obstructions, and uniqueness of degeneration-rigid nilpotent
complex evolution algebras in $\mathcal{N}_n(\mathbb{C})$ for $n \in \{2, 3, 4\}$ from Section
5.1.1 and Section 5.1.2 of Makhlouf and Pérez-Rodríguez (`arXiv:2512.07002v1`) under standard Lean
axioms:

- **Transitive invariant monotonicity**: `TransitiveDegenerationNilpotent.refl`,
  `TransitiveDegenerationNilpotent.congr`, `IsRigidInNilpotent.congr`,
  `TransitiveDegenerationNilpotent.annihilatingType_lex_le`,
  `TransitiveDegenerationNilpotent.finrank_squareSubmodule_le`, and
  `TransitiveDegenerationNilpotent.finrank_derivation_le`.
- **Dimension 2 (Section 5.1.1)**: `not_formalDegeneration_mu2_1_mu2_2`,
  `not_transitiveDegenerationNilpotent_mu2_1_mu2_2`, `isRigidInNilpotent_mu2_2`, and
  `unique_rigid_mu2`.
- **Dimension 3 (Theorem 5.12 & Corollaries 5.13–5.14)**: `formalDegeneration_mu3_iff`,
  `transitiveDegenerationNilpotent_mu3_iff`, `theorem5_12_mu3`, `isRigidInNilpotent_mu3_3`,
  `corollary5_13_unique_rigid_mu3`, and `corollary5_14_transitive_iff_formalDegeneration_mu3`.
- **Dimension 4 (Proposition 5.15, Figure 1, & Corollary 5.17)**: `hasse4Edge`, `hasse4Reach`,
  `proposition5_15_grey_ellipse_iff`, `proposition5_15_fig1`, `isRigidInNilpotent_mu4_11`, and
  `corollary5_17_unique_rigid_mu4`.

## Main declarations

- `Papers.arxiv_2512_07002.TransitiveDegenerationNilpotent.annihilatingType_lex_le`,
  `Papers.arxiv_2512_07002.TransitiveDegenerationNilpotent.finrank_squareSubmodule_le`,
  `Papers.arxiv_2512_07002.TransitiveDegenerationNilpotent.finrank_derivation_le`
- `Papers.arxiv_2512_07002.unique_rigid_mu2`
- `Papers.arxiv_2512_07002.theorem5_12_mu3`,
  `Papers.arxiv_2512_07002.corollary5_13_unique_rigid_mu3`,
  `Papers.arxiv_2512_07002.corollary5_14_transitive_iff_formalDegeneration_mu3`
- `Papers.arxiv_2512_07002.proposition5_15_grey_ellipse_iff`,
  `Papers.arxiv_2512_07002.proposition5_15_fig1`,
  `Papers.arxiv_2512_07002.corollary5_17_unique_rigid_mu4`

## Source correspondence

- `deformation_evolution.tex` (`arXiv:2512.07002v1`):
  - Section 5.1.1 (lines 810–812): `not_formalDegeneration_mu2_1_mu2_2`, `unique_rigid_mu2`.
  - Theorem 5.12 (`\label{th:deg_3}`, lines 814–833): `theorem5_12_mu3`.
  - Corollary 5.13 & Corollary 5.14 (lines 835–840): `corollary5_13_unique_rigid_mu3`,
    `corollary5_14_transitive_iff_formalDegeneration_mu3`.
  - Proposition 5.15 & Figure 1 (`\label{prop:deg_4}`, lines 844–894):
    `proposition5_15_grey_ellipse_iff`, `proposition5_15_fig1`.
  - Corollary 5.17 (lines 917–919): `corollary5_17_unique_rigid_mu4`.
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2512_07002

open EvolutionAlgebra

/-! ### 1. Congruence and monotonicity under transitive nilpotent degenerations -/

section TransitiveMonotonicity

private theorem isNilpotentEvoAlg_congr {K C D : Type*} [Field K] {n : ℕ}
    [NonUnitalNonAssocRing C] [Module K C] [NonUnitalNonAssocRing D] [Module K D]
    (e : C ≃ₙₐ[K] D) :
    IsNilpotentEvoAlg K n C ↔ IsNilpotentEvoAlg K n D := by
  simp only [isNilpotentEvoAlg_iff]
  refine ⟨fun ⟨he, hfin, hdim, hnil⟩ ↦ ?_, fun ⟨he, hfin, hdim, hnil⟩ ↦ ?_⟩
  · have : FiniteDimensional K C := hfin
    exact ⟨(isEvolutionAlgebra_congr e).mp he,
      (NonAssocAlgebra.toLinearEquiv e).finiteDimensional,
      (NonAssocAlgebra.toLinearEquiv e).finrank_eq.symm.trans hdim,
      (NonAssocAlgebra.isNilpotent_congr e).mp hnil⟩
  · have : FiniteDimensional K D := hfin
    exact ⟨(isEvolutionAlgebra_congr e).mpr he,
      (NonAssocAlgebra.toLinearEquiv e.symm).finiteDimensional,
      (NonAssocAlgebra.toLinearEquiv e.symm).finrank_eq.symm.trans hdim,
      (NonAssocAlgebra.isNilpotent_congr e).mpr hnil⟩

/-- Reflexivity of `TransitiveDegenerationNilpotent`. -/
theorem TransitiveDegenerationNilpotent.refl {K A : Type*} {n : ℕ} [RCLike K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hA : IsNilpotentEvoAlg K n A) :
    TransitiveDegenerationNilpotent K n A A := by
  have hA' := (isNilpotentEvoAlg_iff K n A).mp hA
  obtain ⟨s, b₀, hb₀⟩ := hA'.1
  have : FiniteDimensional K A := hA'.2.1
  have : Finite s := Module.Finite.finite_basis b₀
  let _ : Fintype s := Fintype.ofFinite s
  let e : s ≃ Fin n :=
    Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis b₀, hA'.2.2.1])
  let b : Module.Basis (Fin n) K A := b₀.reindex e
  have hb : IsNaturalBasis b := fun i j hij ↦ by
    simpa [b, Module.Basis.reindex_apply] using hb₀ _ _ fun h ↦ hij (e.symm.injective h)
  exact (FormalDegeneration.refl_of_basis b hb).transitiveDegenerationNilpotent hA hA

/-- Invariance of `TransitiveDegenerationNilpotent` under algebra isomorphisms. -/
theorem TransitiveDegenerationNilpotent.congr {K A A' B B' : Type*} {n : ℕ} [RCLike K]
    [NonUnitalNonAssocRing A] [Module K A] [NonUnitalNonAssocRing A'] [Module K A']
    [NonUnitalNonAssocRing B] [Module K B] [NonUnitalNonAssocRing B'] [Module K B']
    (eA : A ≃ₙₐ[K] A') (eB : B ≃ₙₐ[K] B') :
    TransitiveDegenerationNilpotent K n A B ↔ TransitiveDegenerationNilpotent K n A' B' := by
  simp only [transitiveDegenerationNilpotent_iff]
  constructor
  · rintro ⟨hA, hB, k, seq, hnil, ⟨fA⟩, ⟨fB⟩, hsteps⟩
    exact ⟨(isNilpotentEvoAlg_congr eA).mp hA, (isNilpotentEvoAlg_congr eB).mp hB,
      k, seq, hnil, ⟨eA.symm.trans fA⟩, ⟨eB.symm.trans fB⟩, hsteps⟩
  · rintro ⟨hA', hB', k, seq, hnil, ⟨fA'⟩, ⟨fB'⟩, hsteps⟩
    exact ⟨(isNilpotentEvoAlg_congr eA).mpr hA', (isNilpotentEvoAlg_congr eB).mpr hB',
      k, seq, hnil, ⟨eA.trans fA'⟩, ⟨eB.trans fB'⟩, hsteps⟩

/-- Invariance of `IsRigidInNilpotent` under algebra isomorphisms. -/
theorem IsRigidInNilpotent.congr {K C D : Type*} {n : ℕ} [RCLike K]
    [NonUnitalNonAssocRing C] [Module K C] [NonUnitalNonAssocRing D] [Module K D]
    (e : C ≃ₙₐ[K] D) :
    IsRigidInNilpotent K n C ↔ IsRigidInNilpotent K n D := by
  simp only [isRigidInNilpotent_iff]
  constructor
  · rintro ⟨hC, hrig⟩
    refine ⟨(isNilpotentEvoAlg_congr e).mp hC, fun M hnil hdeg ↦ ?_⟩
    obtain ⟨f⟩ := hrig M hnil
      ((FormalDegeneration.congr (NonUnitalAlgEquiv.refl K (OfMatrix M)) e).mpr hdeg)
    exact ⟨f.trans e⟩
  · rintro ⟨hD, hrig⟩
    refine ⟨(isNilpotentEvoAlg_congr e).mpr hD, fun M hnil hdeg ↦ ?_⟩
    obtain ⟨f⟩ := hrig M hnil
      ((FormalDegeneration.congr (NonUnitalAlgEquiv.refl K (OfMatrix M)) e).mp hdeg)
    exact ⟨f.trans e.symm⟩

/-- Upper annihilating types are non-decreasing in lexicographic order along transitive
degenerations $\mu \rightsquigarrow \lambda$ (Proposition 5.7(ii)). -/
theorem TransitiveDegenerationNilpotent.annihilatingType_lex_le {K A B : Type*} {n : ℕ}
    [RCLike K] [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (htrans : TransitiveDegenerationNilpotent K n A B) (r : ℕ) :
    annihilatingType K A r ≤ annihilatingType K B r := by
  obtain ⟨_, _, k, seq, _, ⟨eA⟩, ⟨eB⟩, hsteps⟩ :=
    (transitiveDegenerationNilpotent_iff K n A B).mp htrans
  have hchain : ∀ m : ℕ, (hm : m ≤ k) →
      annihilatingType K (OfMatrix (seq 0)) r ≤
        annihilatingType K (OfMatrix (seq ⟨m, by omega⟩)) r := by
    intro m hm
    induction m with
    | zero =>
      have h0 : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := rfl
      rw [h0]
    | succ m ih =>
      exact (ih (by omega)).trans (annihilatingType_lex_le_of_degeneration
        (hsteps ⟨m, by omega⟩) r)
  have h0k := hchain k le_rfl
  have hlast : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
  rw [hlast] at h0k
  rwa [annihilatingType_congr eA r, annihilatingType_congr eB r]

/-- Square dimensions are non-increasing along transitive degenerations $\mu \rightsquigarrow
\lambda$ (Proposition 5.7(iii)). -/
theorem TransitiveDegenerationNilpotent.finrank_squareSubmodule_le {K A B : Type*} {n : ℕ}
    [RCLike K] [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B]
    (htrans : TransitiveDegenerationNilpotent K n A B) :
    Module.finrank K (NonAssocAlgebra.squareSubmodule K B) ≤
      Module.finrank K (NonAssocAlgebra.squareSubmodule K A) := by
  obtain ⟨_, _, k, seq, _, ⟨eA⟩, ⟨eB⟩, hsteps⟩ :=
    (transitiveDegenerationNilpotent_iff K n A B).mp htrans
  have hchain : ∀ m : ℕ, (hm : m ≤ k) →
      Module.finrank K (NonAssocAlgebra.squareSubmodule K (OfMatrix (seq ⟨m, by omega⟩))) ≤
        Module.finrank K (NonAssocAlgebra.squareSubmodule K (OfMatrix (seq 0))) := by
    intro m hm
    induction m with
    | zero =>
      have h0 : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := rfl
      rw [h0]
    | succ m ih =>
      exact (finrank_squareSubmodule_le_of_degeneration (hsteps ⟨m, by omega⟩)).trans
        (ih (by omega))
  have h0k := hchain k le_rfl
  have hlast : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
  rw [hlast] at h0k
  rwa [finrank_squareSubmodule_congr eA, finrank_squareSubmodule_congr eB]

/-- Derivation Lie algebra dimensions are non-decreasing along transitive degenerations $\mu
\rightsquigarrow \lambda$. -/
theorem TransitiveDegenerationNilpotent.finrank_derivation_le {K A B : Type*} {n : ℕ}
    [RCLike K] [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (htrans : TransitiveDegenerationNilpotent K n A B) :
    Module.finrank K (TauCeti.derivationLieAlgebra K A) ≤
      Module.finrank K (TauCeti.derivationLieAlgebra K B) := by
  obtain ⟨_, _, k, seq, _, ⟨eA⟩, ⟨eB⟩, hsteps⟩ :=
    (transitiveDegenerationNilpotent_iff K n A B).mp htrans
  have hchain : ∀ m : ℕ, (hm : m ≤ k) →
      Module.finrank K (TauCeti.derivationLieAlgebra K (OfMatrix (seq 0))) ≤
        Module.finrank K (TauCeti.derivationLieAlgebra K (OfMatrix (seq ⟨m, by omega⟩))) := by
    intro m hm
    induction m with
    | zero =>
      have h0 : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := rfl
      rw [h0]
    | succ m ih =>
      exact (ih (by omega)).trans (finrank_derivation_le_of_degeneration (hsteps ⟨m, by omega⟩))
  have h0k := hchain k le_rfl
  have hlast : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
  rw [hlast] at h0k
  rwa [finrank_derivation_congr eA, finrank_derivation_congr eB]

end TransitiveMonotonicity

/-! ### 2. Hasse diagram of $\mathcal{N}_2(\mathbb{C})$ (Section 5.1.1) -/

section Dim2Hasse

/-- $\mu_{2,1}$ does not formally degenerate to $\mu_{2,2}$ (Section 5.1.1). -/
theorem not_formalDegeneration_mu2_1_mu2_2 :
    ¬ FormalDegeneration ℂ (OfMatrix (mu2_1 ℂ)) (OfMatrix (mu2_2 ℂ)) := by
  intro hdeg
  have hann := annihilatingType_lex_le_of_degeneration hdeg 2
  rw [annihilatingType_mu2_1, annihilatingType_mu2_2] at hann
  clear hdeg; revert hann; decide

/-- $\mu_{2,1}$ does not transitively degenerate to $\mu_{2,2}$ in $\mathcal{N}_2(\mathbb{C})$. -/
theorem not_transitiveDegenerationNilpotent_mu2_1_mu2_2 :
    ¬ TransitiveDegenerationNilpotent ℂ 2 (OfMatrix (mu2_1 ℂ)) (OfMatrix (mu2_2 ℂ)) := by
  intro htrans
  have hann := htrans.annihilatingType_lex_le 2
  rw [annihilatingType_mu2_1, annihilatingType_mu2_2] at hann
  clear htrans; revert hann; decide

/-- Transitive degeneration $\mu_{2,2} \rightsquigarrow \mu_{2,1}$ in $\mathcal{N}_2(\mathbb{C})$.
-/
theorem transitiveDegenerationNilpotent_mu2_2_mu2_1 :
    TransitiveDegenerationNilpotent ℂ 2 (OfMatrix (mu2_2 ℂ)) (OfMatrix (mu2_1 ℂ)) :=
  degen_mu2_2_to_mu2_1.transitiveDegenerationNilpotent isNilpotentEvoAlg_mu2_2
    isNilpotentEvoAlg_mu2_1

/-- $\mu_{2,2}$ is degeneration-rigid in $\mathcal{N}_2(\mathbb{C})$ (Section 5.1.1). -/
theorem isRigidInNilpotent_mu2_2 : IsRigidInNilpotent ℂ 2 (OfMatrix (mu2_2 ℂ)) := by
  rw [isRigidInNilpotent_iff]
  refine ⟨isNilpotentEvoAlg_mu2_2, fun M hnil hdeg ↦ ?_⟩
  rcases exists_iso_mu2 ((isNilpotentEvoAlg_ofMatrix_iff M).mpr hnil) with h1 | h2
  · obtain ⟨e⟩ := h1
    exfalso
    exact not_formalDegeneration_mu2_1_mu2_2
      ((FormalDegeneration.congr e (NonUnitalAlgEquiv.refl ℂ _)).mp hdeg)
  · exact h2

/-- $\mu_{2,1}$ is not degeneration-rigid in $\mathcal{N}_2(\mathbb{C})$. -/
theorem not_isRigidInNilpotent_mu2_1 : ¬ IsRigidInNilpotent ℂ 2 (OfMatrix (mu2_1 ℂ)) := by
  rw [isRigidInNilpotent_iff]
  intro ⟨_, hrig⟩
  obtain ⟨e⟩ := hrig (mu2_2 ℂ) ((isNilpotentEvoAlg_ofMatrix_iff _).mp isNilpotentEvoAlg_mu2_2)
    degen_mu2_2_to_mu2_1
  exact not_nonempty_algEquiv_mu2_1_mu2_2.false e.symm

/-- $\mu_{2,2}$ is the unique degeneration-rigid algebra in $\mathcal{N}_2(\mathbb{C})$
(Section 5.1.1). -/
theorem unique_rigid_mu2 {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (hA : IsNilpotentEvoAlg ℂ 2 A) :
    IsRigidInNilpotent ℂ 2 A ↔ Nonempty (A ≃ₙₐ[ℂ] OfMatrix (mu2_2 ℂ)) := by
  constructor
  · intro hrig
    rcases exists_iso_mu2 hA with h1 | h2
    · obtain ⟨e⟩ := h1
      exact absurd ((IsRigidInNilpotent.congr e).mp hrig) not_isRigidInNilpotent_mu2_1
    · exact h2
  · rintro ⟨e⟩
    exact (IsRigidInNilpotent.congr e).mpr isRigidInNilpotent_mu2_2

end Dim2Hasse

/-! ### 3. Hasse diagram of $\mathcal{N}_3(\mathbb{C})$ (Theorem 5.12 & Corollaries 5.13–5.14) -/

section Dim3Hasse

/-- Complete characterization of direct degenerations among the canonical 3-dimensional nilpotent
evolution algebras $\mu_{3,1}, \dots, \mu_{3,4}$ (`Theorem 5.12` and `Corollary 5.14`). -/
theorem formalDegeneration_mu3_iff (i j : Fin 4) :
    FormalDegeneration ℂ (OfMatrix (mu3 ℂ i)) (OfMatrix (mu3 ℂ j)) ↔ j.val ≤ i.val := by
  constructor
  · intro hdeg
    have hann := annihilatingType_lex_le_of_degeneration hdeg 3
    rw [annihilatingType_mu3 i, annihilatingType_mu3 j] at hann
    clear hdeg; revert i j hann; decide
  · intro hle
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hle (by decide)
      | exact FormalDegeneration.refl_of_basis (stdBasis _) (isNaturalBasis_stdBasis _)
      | exact degen_mu3_to_mu3_0 _
      | exact degen_mu3_2_to_mu3_1
      | exact degen_mu3_3_to_mu3_1
      | exact degen_mu3_3_to_mu3_2

/-- Complete characterization of transitive degenerations among the canonical 3-dimensional
nilpotent evolution algebras (`Theorem 5.12`). -/
theorem transitiveDegenerationNilpotent_mu3_iff (i j : Fin 4) :
    TransitiveDegenerationNilpotent ℂ 3 (OfMatrix (mu3 ℂ i)) (OfMatrix (mu3 ℂ j)) ↔
      j.val ≤ i.val := by
  refine ⟨fun htrans ↦ ?_, fun hle ↦ ?_⟩
  · have hann := htrans.annihilatingType_lex_le 3
    rw [annihilatingType_mu3 i, annihilatingType_mu3 j] at hann
    clear htrans; revert i j hann; decide
  · exact ((formalDegeneration_mu3_iff i j).mpr hle).transitiveDegenerationNilpotent
      (isNilpotentEvoAlg_mu3 i) (isNilpotentEvoAlg_mu3 j)

/-- **Theorem 5.12**: the Hasse diagram $\mu_{3,4} \to \mu_{3,3} \to
\mu_{3,2} \to \mu_{3,1}$ (together with the direct degeneration $\mu_{3,4} \to \mu_{3,2}$) captures
all transitive degenerations among $\mathcal{N}_3(\mathbb{C})$. -/
theorem theorem5_12_mu3 :
    FormalDegeneration ℂ (OfMatrix (mu3 ℂ 3)) (OfMatrix (mu3 ℂ 2)) ∧
    FormalDegeneration ℂ (OfMatrix (mu3 ℂ 2)) (OfMatrix (mu3 ℂ 1)) ∧
    FormalDegeneration ℂ (OfMatrix (mu3 ℂ 1)) (OfMatrix (mu3 ℂ 0)) ∧
    FormalDegeneration ℂ (OfMatrix (mu3 ℂ 3)) (OfMatrix (mu3 ℂ 1)) ∧
    (∀ i j : Fin 4,
      TransitiveDegenerationNilpotent ℂ 3 (OfMatrix (mu3 ℂ i)) (OfMatrix (mu3 ℂ j)) ↔
        j.val ≤ i.val) :=
  ⟨degen_mu3_3_to_mu3_2, degen_mu3_2_to_mu3_1, degen_mu3_to_mu3_0 1, degen_mu3_3_to_mu3_1,
    transitiveDegenerationNilpotent_mu3_iff⟩

/-- $\mu_{3,4}$ is degeneration-rigid in $\mathcal{N}_3(\mathbb{C})$ (Corollary 5.13). -/
theorem isRigidInNilpotent_mu3_3 : IsRigidInNilpotent ℂ 3 (OfMatrix (mu3 ℂ 3)) := by
  rw [isRigidInNilpotent_iff]
  refine ⟨isNilpotentEvoAlg_mu3 3, fun M hnil hdeg ↦ ?_⟩
  obtain ⟨k, ⟨ek⟩⟩ := exists_iso_mu3 ((isNilpotentEvoAlg_ofMatrix_iff M).mpr hnil)
  have hle := (formalDegeneration_mu3_iff k 3).mp
    ((FormalDegeneration.congr ek (NonUnitalAlgEquiv.refl ℂ _)).mp hdeg)
  have h3 : (3 : Fin 4).val = 3 := rfl
  have hk3 : k = 3 := Fin.ext (by omega)
  subst hk3; exact ⟨ek⟩

/-- None of $\mu_{3,1}, \mu_{3,2}, \mu_{3,3}$ is rigid in $\mathcal{N}_3(\mathbb{C})$. -/
theorem not_isRigidInNilpotent_mu3_of_ne {k : Fin 4} (hk : k ≠ 3) :
    ¬ IsRigidInNilpotent ℂ 3 (OfMatrix (mu3 ℂ k)) := by
  rw [isRigidInNilpotent_iff]
  intro ⟨_, hrig⟩
  have hdeg : FormalDegeneration ℂ (OfMatrix (mu3 ℂ 3)) (OfMatrix (mu3 ℂ k)) :=
    (formalDegeneration_mu3_iff 3 k).mpr (by omega)
  obtain ⟨e⟩ := hrig (mu3 ℂ 3) ((isNilpotentEvoAlg_ofMatrix_iff _).mp (isNilpotentEvoAlg_mu3 3))
    hdeg
  exact (pairwise_not_algEquiv_mu3 3 k hk.symm).false e

/-- **Corollary 5.13**: $\mu_{3,4}$ is the unique rigid evolution algebra in
$\mathcal{N}_3(\mathbb{C})$. -/
theorem corollary5_13_unique_rigid_mu3 {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (hA : IsNilpotentEvoAlg ℂ 3 A) :
    IsRigidInNilpotent ℂ 3 A ↔ Nonempty (A ≃ₙₐ[ℂ] OfMatrix (mu3 ℂ 3)) := by
  constructor
  · intro hrig
    obtain ⟨k, ⟨ek⟩⟩ := exists_iso_mu3 hA
    by_cases hk3 : k = 3
    · subst hk3; exact ⟨ek⟩
    · exact absurd ((IsRigidInNilpotent.congr ek).mp hrig) (not_isRigidInNilpotent_mu3_of_ne hk3)
  · rintro ⟨e⟩
    exact (IsRigidInNilpotent.congr e).mpr isRigidInNilpotent_mu3_3

/-- **Corollary 5.14**: for all $\mu, \lambda \in \mathcal{N}_3(\mathbb{C})$, transitive
degeneration $\mu \rightsquigarrow \lambda$ coincides with direct formal degeneration
$\mu \to \lambda$. -/
theorem corollary5_14_transitive_iff_formalDegeneration_mu3 {A B : Type*}
    [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [NonUnitalNonAssocRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (hA : IsNilpotentEvoAlg ℂ 3 A) (hB : IsNilpotentEvoAlg ℂ 3 B) :
    TransitiveDegenerationNilpotent ℂ 3 A B ↔ FormalDegeneration ℂ A B := by
  refine ⟨fun htrans ↦ ?_, fun hdeg ↦ hdeg.transitiveDegenerationNilpotent hA hB⟩
  obtain ⟨i, ⟨ei⟩⟩ := exists_iso_mu3 hA
  obtain ⟨j, ⟨ej⟩⟩ := exists_iso_mu3 hB
  rw [TransitiveDegenerationNilpotent.congr ei ej] at htrans
  rw [FormalDegeneration.congr ei ej]
  exact (formalDegeneration_mu3_iff i j).mpr
    ((transitiveDegenerationNilpotent_mu3_iff i j).mp htrans)

end Dim3Hasse

/-! ### 4. Hasse diagram of $\mathcal{N}_4(\mathbb{C})$ (Proposition 5.15 & Corollary 5.17) -/

section Dim4Hasse

private def hasse4Next : Fin 12 → List (Fin 12)
  | ⟨11, _⟩ => [10, 9, 7]
  | ⟨10, _⟩ => [6]
  | ⟨9, _⟩ => [8]
  | ⟨8, _⟩ => [5]
  | ⟨7, _⟩ => [5]
  | ⟨6, _⟩ => [5, 4]
  | ⟨5, _⟩ => [2]
  | ⟨4, _⟩ => [3]
  | ⟨3, _⟩ => [2]
  | ⟨2, _⟩ => [1]
  | ⟨1, _⟩ => [0]
  | ⟨0, _⟩ => []

/-- Directed edges of the Figure 1 Hasse diagram in $\mathcal{N}_4(\mathbb{C})$ (`0`-indexed
corresponding to $\mu_{4,1}, \dots, \mu_{4,12}$). -/
def hasse4Edge (i j : Fin 12) : Bool :=
  (hasse4Next i).elem j

/-- Reflexive-transitive reachability in at most `k` steps along `hasse4Edge`. -/
def hasse4Reach : ℕ → Fin 12 → Fin 12 → Bool
  | 0, i, j => i == j
  | k + 1, i, j => (i == j) || (hasse4Next i).any fun m ↦ hasse4Reach k m j

/-- Every directed edge of Figure 1 realizes a direct `FormalDegeneration`. -/
theorem formalDegeneration_of_hasse4Edge {i j : Fin 12} (h : hasse4Edge i j = true) :
    FormalDegeneration ℂ (OfMatrix (mu4 i)) (OfMatrix (mu4 j)) := by
  fin_cases i <;> fin_cases j <;> simp [hasse4Edge, hasse4Next] at h
  · exact degen_mu4_1_to_0
  · exact degen_mu4_2_to_1
  · exact degen_mu4_3_to_2
  · exact degen_mu4_4_to_3
  · exact degen_mu4_5_to_2
  · exact degen_mu4_6_to_4
  · exact degen_mu4_6_to_5
  · exact degen_mu4_7_to_5
  · exact degen_mu4_8_to_5
  · exact degen_mu4_9_to_8
  · exact degen_mu4_10_to_6
  · exact degen_mu4_11_to_7
  · exact degen_mu4_11_to_9
  · exact degen_mu4_11_to_10

/-- Every reachability relation in Figure 1 realizes a `TransitiveDegenerationNilpotent`. -/
theorem transitiveDegenerationNilpotent_of_hasse4Reach (k : ℕ) {i j : Fin 12}
    (h : hasse4Reach k i j = true) :
    TransitiveDegenerationNilpotent ℂ 4 (OfMatrix (mu4 i)) (OfMatrix (mu4 j)) := by
  induction k generalizing i with
  | zero =>
    have heq : i = j := by simpa [hasse4Reach] using h
    subst heq
    exact TransitiveDegenerationNilpotent.refl (isNilpotentEvoAlg_mu4 i)
  | succ k ih =>
    simp only [hasse4Reach, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
    rcases h with rfl | ⟨m, hm, hmj⟩
    · exact TransitiveDegenerationNilpotent.refl (isNilpotentEvoAlg_mu4 i)
    · have him : hasse4Edge i m = true := List.elem_eq_true_of_mem hm
      exact ((formalDegeneration_of_hasse4Edge him).transitiveDegenerationNilpotent
        (isNilpotentEvoAlg_mu4 i) (isNilpotentEvoAlg_mu4 m)).trans (ih hmj)

/-- Non-degeneration $\mu_{4,4} \not\rightsquigarrow \mu_{4,6}$ inside the grey ellipse. -/
theorem not_transitiveDegenerationNilpotent_mu4_3_5 :
    ¬ TransitiveDegenerationNilpotent ℂ 4 (OfMatrix (mu4 3)) (OfMatrix (mu4 5)) := by
  intro htrans
  have hann := htrans.annihilatingType_lex_le 4
  rw [annihilatingType_mu4 3, annihilatingType_mu4 5] at hann
  revert hann; decide

/-- Non-degeneration $\mu_{4,5} \not\rightsquigarrow \mu_{4,6}$ inside the grey ellipse. -/
theorem not_transitiveDegenerationNilpotent_mu4_4_5 :
    ¬ TransitiveDegenerationNilpotent ℂ 4 (OfMatrix (mu4 4)) (OfMatrix (mu4 5)) := by
  intro htrans
  have hann := htrans.annihilatingType_lex_le 4
  rw [annihilatingType_mu4 4, annihilatingType_mu4 5] at hann
  revert hann; decide

/-- Non-degeneration $\mu_{4,6} \not\rightsquigarrow \mu_{4,4}$ inside the grey ellipse. -/
theorem not_transitiveDegenerationNilpotent_mu4_5_3 :
    ¬ TransitiveDegenerationNilpotent ℂ 4 (OfMatrix (mu4 5)) (OfMatrix (mu4 3)) := by
  intro htrans
  have hsq := htrans.finrank_squareSubmodule_le
  rw [finrank_squareSubmodule_mu4 5, finrank_squareSubmodule_mu4 3] at hsq
  norm_num at hsq

/-- Non-degeneration $\mu_{4,6} \not\rightsquigarrow \mu_{4,5}$ inside the grey ellipse. -/
theorem not_transitiveDegenerationNilpotent_mu4_5_4 :
    ¬ TransitiveDegenerationNilpotent ℂ 4 (OfMatrix (mu4 5)) (OfMatrix (mu4 4)) := by
  intro htrans
  have hsq := htrans.finrank_squareSubmodule_le
  rw [finrank_squareSubmodule_mu4 5, finrank_squareSubmodule_mu4 4] at hsq
  norm_num at hsq

/-- **Proposition 5.15** (grey ellipse completeness): among $\{\mu_{4,1}, \dots, \mu_{4,7}\}$
(`i.val ≤ 6, j.val ≤ 6`), Figure 1 captures all transitive degenerations: `mu4 i` transitively
degenerates to `mu4 j` if and only if `j.val ≤ i.val` and `(i.val, j.val) ∉ {(5, 3), (5, 4)}`
(i.e. $\mu_{4,6} \not\rightsquigarrow \mu_{4,4}, \mu_{4,5}$). -/
theorem proposition5_15_grey_ellipse_iff {i j : Fin 12} (hi : i.val ≤ 6) (hj : j.val ≤ 6) :
    TransitiveDegenerationNilpotent ℂ 4 (OfMatrix (mu4 i)) (OfMatrix (mu4 j)) ↔
      j.val ≤ i.val ∧ ¬ (i.val = 5 ∧ (j.val = 3 ∨ j.val = 4)) := by
  constructor
  · intro htrans
    have hann := htrans.annihilatingType_lex_le 4
    have hsq := htrans.finrank_squareSubmodule_le
    rw [annihilatingType_mu4 i, annihilatingType_mu4 j] at hann
    rw [finrank_squareSubmodule_mu4 i, finrank_squareSubmodule_mu4 j] at hsq
    clear htrans; revert i j hi hj hann hsq; decide
  · intro hcond
    have hreach : hasse4Reach 11 i j = true := by revert i j hi hj hcond; decide
    exact transitiveDegenerationNilpotent_of_hasse4Reach 11 hreach

/-- **Proposition 5.15** (`\label{prop:deg_4}` and Figure 1 `\label{fig:deg_4}`): all 14 edges of
Figure 1 are formal degenerations, all paths along Figure 1 give transitive degenerations in
$\mathcal{N}_4(\mathbb{C})$, and Figure 1 captures all transitive degenerations inside the grey
ellipse $\{\mu_{4,1}, \dots, \mu_{4,7}\}$. -/
theorem proposition5_15_fig1 :
    (∀ i j : Fin 12, hasse4Edge i j = true →
      FormalDegeneration ℂ (OfMatrix (mu4 i)) (OfMatrix (mu4 j))) ∧
    (∀ i j : Fin 12, hasse4Reach 11 i j = true →
      TransitiveDegenerationNilpotent ℂ 4 (OfMatrix (mu4 i)) (OfMatrix (mu4 j))) ∧
    (∀ i j : Fin 12, i.val ≤ 6 → j.val ≤ 6 →
      (TransitiveDegenerationNilpotent ℂ 4 (OfMatrix (mu4 i)) (OfMatrix (mu4 j)) ↔
        j.val ≤ i.val ∧ ¬ (i.val = 5 ∧ (j.val = 3 ∨ j.val = 4)))) :=
  ⟨fun _ _ h ↦ formalDegeneration_of_hasse4Edge h,
   fun _ _ h ↦ transitiveDegenerationNilpotent_of_hasse4Reach 11 h,
   fun _ _ hi hj ↦ proposition5_15_grey_ellipse_iff hi hj⟩

/-- $\mu_{4,12}$ is degeneration-rigid in $\mathcal{N}_4(\mathbb{C})$ (Corollary 5.17). -/
theorem isRigidInNilpotent_mu4_11 : IsRigidInNilpotent ℂ 4 (OfMatrix (mu4 11)) := by
  rw [isRigidInNilpotent_iff]
  refine ⟨isNilpotentEvoAlg_mu4 11, fun M hnil hdeg ↦ ?_⟩
  obtain ⟨k, ⟨ek⟩⟩ := exists_iso_mu4 ((isNilpotentEvoAlg_ofMatrix_iff M).mpr hnil)
  have hdeg' : FormalDegeneration ℂ (OfMatrix (mu4 k)) (OfMatrix (mu4 11)) :=
    (FormalDegeneration.congr ek (NonUnitalAlgEquiv.refl ℂ _)).mp hdeg
  by_cases hk11 : k = 11
  · subst hk11; exact ⟨ek⟩
  · exfalso
    by_cases hk10 : k = 10
    · subst hk10
      have hder := finrank_derivation_le_of_degeneration hdeg'
      rw [finrank_derivation_mu4_10, finrank_derivation_mu4_11] at hder
      omega
    · have hann := annihilatingType_lex_le_of_degeneration hdeg' 4
      rw [annihilatingType_mu4 k, annihilatingType_mu4 11] at hann
      clear M hnil hdeg ek hdeg'
      revert k hk11 hk10 hann; decide

/-- None of $\mu_{4,1}, \dots, \mu_{4,11}$ is rigid in $\mathcal{N}_4(\mathbb{C})$. -/
theorem not_isRigidInNilpotent_mu4_of_ne {k : Fin 12} (hk : k ≠ 11) :
    ¬ IsRigidInNilpotent ℂ 4 (OfMatrix (mu4 k)) := by
  have hex : ∃ m : Fin 12, hasse4Edge m k = true ∧ m ≠ k := by revert k hk; decide
  rw [isRigidInNilpotent_iff]
  intro ⟨_, hrig⟩
  obtain ⟨m, hm, hne⟩ := hex
  obtain ⟨e⟩ := hrig (mu4 m) ((isNilpotentEvoAlg_ofMatrix_iff _).mp (isNilpotentEvoAlg_mu4 m))
    (formalDegeneration_of_hasse4Edge hm)
  exact (pairwise_not_algEquiv_mu4 m k hne).false e

/-- **Corollary 5.17**: $\mu_{4,12}$ is the unique rigid evolution algebra in
$\mathcal{N}_4(\mathbb{C})$. -/
theorem corollary5_17_unique_rigid_mu4 {A : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (hA : IsNilpotentEvoAlg ℂ 4 A) :
    IsRigidInNilpotent ℂ 4 A ↔ Nonempty (A ≃ₙₐ[ℂ] OfMatrix (mu4 11)) := by
  constructor
  · intro hrig
    obtain ⟨k, ⟨ek⟩⟩ := exists_iso_mu4 hA
    by_cases hk11 : k = 11
    · subst hk11; exact ⟨ek⟩
    · exact absurd ((IsRigidInNilpotent.congr ek).mp hrig) (not_isRigidInNilpotent_mu4_of_ne hk11)
  · rintro ⟨e⟩
    exact (IsRigidInNilpotent.congr e).mpr isRigidInNilpotent_mu4_11

end Dim4Hasse

end Papers.arxiv_2512_07002
