module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Jarosław Swaczyna, "The
   $\pi$-property of a Banach space along a filter", arXiv:2508.21242,
   https://arxiv.org/abs/2508.21242v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.EffrosSubspace
public import PaperLib.SetTheory.Descriptive.ProjectiveHierarchy
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Semicontinuity.Michael

/-!
# Admissible Polish Topologies and Continuous Dense Selections on $\mathsf{SB}$

This module formalizes the preliminaries on admissible Polish topologies and continuous dense
selections from Section 2 of Tomasz Kania and Jarosław Swaczyna, *"The $\pi$-property of a Banach
space along a filter"*, `arXiv:2508.21242v1`:

1. **Admissible Polish topologies**: following Godefroy and Saint-Raymond, we define
   `IsAdmissibleTopology`, prove that every admissible topology has Borel $\sigma$-algebra equal
   to `ClosedSubmodule.effrosMeasurableSpace`, establish that `ClosedSubmodule.wijsmanTopology` is
   admissible on any separable Banach space over `[RCLike 𝕜]` (and in particular on
   $\mathsf{SB} = \mathrm{ClosedSubmodule}\;\mathbb{K}\;C(\Delta, \mathbb{K})$), and prove
   invariance of the boldface projective pointclasses $\boldsymbol{\Sigma}^1_n$,
   $\boldsymbol{\Pi}^1_n$, and $\boldsymbol{\Delta}^1_n$ across Polish topologies sharing the
   same Borel $\sigma$-algebra (hence across all admissible topologies).
2. **Continuous dense selections**: via Michael's selection theorem, we construct a sequence of
   continuous maps $g_i \colon (\mathrm{ClosedSubmodule}(\mathbb{K}, E), \tau) \to E$ with
   respect to any admissible Polish topology $\tau$ whose values $\{g_i(X) \mid i \in \mathbb{N}\}$
   are dense in $X$ for every closed subspace $X$, together with the specialization to
   $C(\mathbb{N} \to \mathrm{Bool}, \mathbb{K})$.

## Main declarations

- `Papers.arxiv_2508_21242.secondCountableTopology_continuousMap_cantor`,
  `Papers.arxiv_2508_21242.separableSpace_continuousMap_cantor`: second-countability and
  separability of `C(ℕ → Bool, 𝕜)` over `[RCLike 𝕜]`.
- `Papers.arxiv_2508_21242.IsAdmissibleTopology`,
  `Papers.arxiv_2508_21242.IsAdmissibleTopology.borel_eq_effrosMeasurableSpace`,
  `Papers.arxiv_2508_21242.IsAdmissibleTopology.borelSpace`,
  `Papers.arxiv_2508_21242.isAdmissibleTopology_wijsmanTopology`,
  `Papers.arxiv_2508_21242.isAdmissibleTopology_wijsmanTopology_cantor`: admissible Polish
  topologies, Borel coincidence with the Effros $\sigma$-algebra, and admissibility of the
  Wijsman topology.
- `Papers.arxiv_2508_21242.isProjectiveSigma_iff_of_borel_eq`,
  `Papers.arxiv_2508_21242.isProjectivePi_iff_of_borel_eq`,
  `Papers.arxiv_2508_21242.isProjectiveDelta_iff_of_borel_eq`,
  `Papers.arxiv_2508_21242.isProjectiveSigma_iff_of_isAdmissibleTopology`,
  `Papers.arxiv_2508_21242.isProjectivePi_iff_of_isAdmissibleTopology`,
  `Papers.arxiv_2508_21242.isProjectiveDelta_iff_of_isAdmissibleTopology`: invariance of boldface
  projective classes across Polish topologies with identical Borel $\sigma$-algebras and across
  admissible topologies.
- `Papers.arxiv_2508_21242.exists_continuous_dense_selections`,
  `Papers.arxiv_2508_21242.exists_continuous_dense_selections_cantor`: existence of continuous
  dense selections with respect to any admissible Polish topology.

## Source correspondence

- `Filter_pi_bases.tex`, Section 2 preliminaries (lines 186–196):
  `secondCountableTopology_continuousMap_cantor`, `separableSpace_continuousMap_cantor`,
  `IsAdmissibleTopology`, `IsAdmissibleTopology.borel_eq_effrosMeasurableSpace`,
  `isAdmissibleTopology_wijsmanTopology`, `isAdmissibleTopology_wijsmanTopology_cantor`,
  `isProjectiveSigma_iff_of_borel_eq`, `isProjectiveSigma_iff_of_isAdmissibleTopology`.
- `Filter_pi_bases.tex`, Theorem 2.1 (`\label{thm:continuous_selections}`, lines 197–202):
  `exists_continuous_dense_selections`, `exists_continuous_dense_selections_cantor`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Function TopologicalSpace Filter MeasureTheory ClosedSubmodule Descriptive
open scoped Topology

namespace Papers.arxiv_2508_21242

/-! ### Projective class invariance across Polish topologies with identical Borel $\sigma$-algebras
-/

section BorelInvariance

universe u

/-- On any type `Z`, if two Polish topologies `τ₁` and `τ₂` generate the same Borel
$\sigma$-algebra, then $\boldsymbol{\Sigma}^1_n$ membership is identical for `τ₁` and `τ₂` at every
level `n : ℕ`. -/
theorem isProjectiveSigma_iff_of_borel_eq {Z : Type u}
    (τ₁ τ₂ : TopologicalSpace Z) [hP₁ : @PolishSpace Z τ₁] [hP₂ : @PolishSpace Z τ₂]
    (hb : @borel Z τ₁ = @borel Z τ₂) (n : ℕ) (A : Set Z) :
    @IsProjectiveSigma n Z τ₁ A ↔ @IsProjectiveSigma n Z τ₂ A := by
  have imp : ∀ (σ₁ σ₂ : TopologicalSpace Z), @PolishSpace Z σ₁ → @PolishSpace Z σ₂ →
      @borel Z σ₁ = @borel Z σ₂ → @IsProjectiveSigma n Z σ₂ A → @IsProjectiveSigma n Z σ₁ A := by
    intro σ₁ σ₂ h₁ h₂ hEq hA
    have hid : @IsProjectiveDeltaMeasurable Z Z σ₁ σ₂ n id := by
      let _ : TopologicalSpace Z := σ₁
      have _ : PolishSpace Z := h₁
      let _ : MeasurableSpace Z := @borel Z σ₁
      have _ : BorelSpace Z := ⟨rfl⟩
      intro B hB
      have hB₁ : @MeasurableSet Z (@borel Z σ₁) B := hEq.symm ▸ hB
      exact @MeasurableSet.isProjectiveDelta Z σ₁ _ _ _ B hB₁ n
    exact @IsProjectiveSigma.preimage_of_isProjectiveDeltaMeasurable Z Z σ₁ σ₂ h₂ n id hid A hA
  exact ⟨imp τ₂ τ₁ hP₂ hP₁ hb.symm, imp τ₁ τ₂ hP₁ hP₂ hb⟩

/-- On any type `Z`, if two Polish topologies `τ₁` and `τ₂` generate the same Borel
$\sigma$-algebra, then $\boldsymbol{\Pi}^1_n$ membership is identical for `τ₁` and `τ₂` at every
level `n : ℕ`. -/
theorem isProjectivePi_iff_of_borel_eq {Z : Type u}
    (τ₁ τ₂ : TopologicalSpace Z) [@PolishSpace Z τ₁] [@PolishSpace Z τ₂]
    (hb : @borel Z τ₁ = @borel Z τ₂) (n : ℕ) (A : Set Z) :
    @IsProjectivePi n Z τ₁ A ↔ @IsProjectivePi n Z τ₂ A :=
  isProjectiveSigma_iff_of_borel_eq τ₁ τ₂ hb n Aᶜ

/-- On any type `Z`, if two Polish topologies `τ₁` and `τ₂` generate the same Borel
$\sigma$-algebra, then $\boldsymbol{\Delta}^1_n$ membership is identical for `τ₁` and `τ₂` at every
level `n : ℕ`. -/
theorem isProjectiveDelta_iff_of_borel_eq {Z : Type u}
    (τ₁ τ₂ : TopologicalSpace Z) [@PolishSpace Z τ₁] [@PolishSpace Z τ₂]
    (hb : @borel Z τ₁ = @borel Z τ₂) (n : ℕ) (A : Set Z) :
    @IsProjectiveDelta n Z τ₁ A ↔ @IsProjectiveDelta n Z τ₂ A :=
  and_congr (isProjectiveSigma_iff_of_borel_eq τ₁ τ₂ hb n A)
    (isProjectivePi_iff_of_borel_eq τ₁ τ₂ hb n A)

end BorelInvariance

/-! ### Separability of continuous functions on Cantor space over `[RCLike 𝕜]` -/

section RCLikeHelpers

/-- Every `[RCLike 𝕜]` scalar field is second-countable. -/
theorem secondCountableTopology_of_rclike (𝕜 : Type*) [RCLike 𝕜] :
    SecondCountableTopology 𝕜 := by
  let f : ℝ × ℝ → 𝕜 := fun p ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I
  have hsurj : Surjective f := fun z ↦ ⟨(RCLike.re z, RCLike.im z), RCLike.re_add_im z⟩
  have hcont : Continuous f := (RCLike.continuous_ofReal.comp continuous_fst).add
    ((RCLike.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have _ : SeparableSpace 𝕜 := ⟨⟨range (f ∘ denseSeq (ℝ × ℝ)), countable_range _,
    hsurj.denseRange.comp (denseRange_denseSeq (ℝ × ℝ)) hcont⟩⟩
  exact UniformSpace.secondCountable_of_separable 𝕜

/-- Every `[RCLike 𝕜]` scalar field is separable. -/
theorem separableSpace_of_rclike (𝕜 : Type*) [RCLike 𝕜] : SeparableSpace 𝕜 := by
  have _ := secondCountableTopology_of_rclike 𝕜
  infer_instance

/-- The Banach space `C(ℕ → Bool, 𝕜)` of continuous `𝕜`-valued functions on Cantor space is
second-countable over `[RCLike 𝕜]`. -/
theorem secondCountableTopology_continuousMap_cantor (𝕜 : Type*) [RCLike 𝕜] :
    SecondCountableTopology C(ℕ → Bool, 𝕜) := by
  have _ : SecondCountableTopology 𝕜 := secondCountableTopology_of_rclike 𝕜
  infer_instance

/-- The Banach space `C(ℕ → Bool, 𝕜)` of continuous `𝕜`-valued functions on Cantor space is
separable over `[RCLike 𝕜]`. -/
theorem separableSpace_continuousMap_cantor (𝕜 : Type*) [RCLike 𝕜] :
    SeparableSpace C(ℕ → Bool, 𝕜) := by
  have _ : SecondCountableTopology C(ℕ → Bool, 𝕜) := secondCountableTopology_continuousMap_cantor 𝕜
  infer_instance

end RCLikeHelpers

/-! ### Admissible Polish topologies on `ClosedSubmodule 𝕜 E` -/

section AdmissibleTopology

variable {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [TopologicalSpace E] [Module 𝕜 E]

variable (𝕜 E) in
/-- A topology `τ` on `ClosedSubmodule 𝕜 E` is **admissible** (in the sense of Godefroy and
Saint-Raymond) if `(ClosedSubmodule 𝕜 E, τ)` is a Polish space, `effrosLowerSet 𝕜 U` is `τ`-open
for every open subset `U ⊆ E`, and `τ` admits a subbasis every element of which is a countable union
of differences `effrosLowerSet 𝕜 (U k) \ effrosLowerSet 𝕜 (V k)` of open subsets `U k, V k ⊆ E`. -/
def IsAdmissibleTopology (τ : TopologicalSpace (ClosedSubmodule 𝕜 E)) : Prop :=
  @PolishSpace (ClosedSubmodule 𝕜 E) τ ∧
    (∀ U : Set E, IsOpen U → @IsOpen (ClosedSubmodule 𝕜 E) τ (effrosLowerSet 𝕜 U)) ∧
    ∃ B : Set (Set (ClosedSubmodule 𝕜 E)),
      τ = TopologicalSpace.generateFrom B ∧
      ∀ W ∈ B, ∃ U V : ℕ → Set E,
        (∀ k, IsOpen (U k)) ∧ (∀ k, IsOpen (V k)) ∧
        W = ⋃ k : ℕ, effrosLowerSet 𝕜 (U k) \ effrosLowerSet 𝕜 (V k)

theorem isAdmissibleTopology_def (τ : TopologicalSpace (ClosedSubmodule 𝕜 E)) :
    IsAdmissibleTopology 𝕜 E τ =
      (@PolishSpace (ClosedSubmodule 𝕜 E) τ ∧
        (∀ U : Set E, IsOpen U → @IsOpen (ClosedSubmodule 𝕜 E) τ (effrosLowerSet 𝕜 U)) ∧
        ∃ B : Set (Set (ClosedSubmodule 𝕜 E)),
          τ = TopologicalSpace.generateFrom B ∧
          ∀ W ∈ B, ∃ U V : ℕ → Set E,
            (∀ k, IsOpen (U k)) ∧ (∀ k, IsOpen (V k)) ∧
            W = ⋃ k : ℕ, effrosLowerSet 𝕜 (U k) \ effrosLowerSet 𝕜 (V k)) := rfl

@[simp, grind =]
theorem isAdmissibleTopology_iff {τ : TopologicalSpace (ClosedSubmodule 𝕜 E)} :
    IsAdmissibleTopology 𝕜 E τ ↔
      @PolishSpace (ClosedSubmodule 𝕜 E) τ ∧
        (∀ U : Set E, IsOpen U → @IsOpen (ClosedSubmodule 𝕜 E) τ (effrosLowerSet 𝕜 U)) ∧
        ∃ B : Set (Set (ClosedSubmodule 𝕜 E)),
          τ = TopologicalSpace.generateFrom B ∧
          ∀ W ∈ B, ∃ U V : ℕ → Set E,
            (∀ k, IsOpen (U k)) ∧ (∀ k, IsOpen (V k)) ∧
            W = ⋃ k : ℕ, effrosLowerSet 𝕜 (U k) \ effrosLowerSet 𝕜 (V k) := Iff.rfl

/-- Every admissible topology on `ClosedSubmodule 𝕜 E` is a `PolishSpace`. -/
theorem IsAdmissibleTopology.polishSpace {τ : TopologicalSpace (ClosedSubmodule 𝕜 E)}
    (hτ : IsAdmissibleTopology 𝕜 E τ) : @PolishSpace (ClosedSubmodule 𝕜 E) τ := hτ.1

/-- For every admissible topology `τ` and every open `U ⊆ E`, `effrosLowerSet 𝕜 U` is `τ`-open. -/
theorem IsAdmissibleTopology.isOpen_effrosLowerSet {τ : TopologicalSpace (ClosedSubmodule 𝕜 E)}
    (hτ : IsAdmissibleTopology 𝕜 E τ) {U : Set E} (hU : IsOpen U) :
    @IsOpen (ClosedSubmodule 𝕜 E) τ (effrosLowerSet 𝕜 U) := hτ.2.1 U hU

/-- Subbasis presentation of an admissible topology `τ` on `ClosedSubmodule 𝕜 E`. -/
theorem IsAdmissibleTopology.exists_subbasis {τ : TopologicalSpace (ClosedSubmodule 𝕜 E)}
    (hτ : IsAdmissibleTopology 𝕜 E τ) :
    ∃ B : Set (Set (ClosedSubmodule 𝕜 E)),
      τ = TopologicalSpace.generateFrom B ∧
      ∀ W ∈ B, ∃ U V : ℕ → Set E,
        (∀ k, IsOpen (U k)) ∧ (∀ k, IsOpen (V k)) ∧
        W = ⋃ k : ℕ, effrosLowerSet 𝕜 (U k) \ effrosLowerSet 𝕜 (V k) := hτ.2.2

/-- Every admissible Polish topology `τ` on `ClosedSubmodule 𝕜 E` has Borel $\sigma$-algebra equal
to `effrosMeasurableSpace 𝕜 E`. -/
theorem IsAdmissibleTopology.borel_eq_effrosMeasurableSpace
    {τ : TopologicalSpace (ClosedSubmodule 𝕜 E)} (hτ : IsAdmissibleTopology 𝕜 E τ) :
    @borel (ClosedSubmodule 𝕜 E) τ = effrosMeasurableSpace 𝕜 E := by
  let _ : TopologicalSpace (ClosedSubmodule 𝕜 E) := τ
  have _ : PolishSpace (ClosedSubmodule 𝕜 E) := hτ.polishSpace
  obtain ⟨B, hB_eq, hB_mem⟩ := hτ.exists_subbasis
  apply le_antisymm
  · rw [borel_eq_generateFrom_of_subbasis hB_eq]
    refine MeasurableSpace.generateFrom_le fun W hW ↦ ?_
    obtain ⟨U, V, hU, hV, rfl⟩ := hB_mem W hW
    exact MeasurableSet.iUnion fun k ↦
      (measurableSet_effrosLowerSet (hU k)).diff (measurableSet_effrosLowerSet (hV k))
  · rw [effrosMeasurableSpace_def]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨U, hU, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom (hτ.isOpen_effrosLowerSet hU)

/-- For every admissible Polish topology `τ`, `(ClosedSubmodule 𝕜 E, τ)` is a `BorelSpace` for
`effrosMeasurableSpace 𝕜 E`. -/
theorem IsAdmissibleTopology.borelSpace {τ : TopologicalSpace (ClosedSubmodule 𝕜 E)}
    (hτ : IsAdmissibleTopology 𝕜 E τ) :
    @BorelSpace (ClosedSubmodule 𝕜 E) τ (effrosMeasurableSpace 𝕜 E) :=
  ⟨hτ.borel_eq_effrosMeasurableSpace.symm⟩

/-- Any two admissible Polish topologies `τ₁` and `τ₂` on `ClosedSubmodule 𝕜 E` agree on
$\boldsymbol{\Sigma}^1_n$ subsets at every level `n : ℕ`. -/
theorem isProjectiveSigma_iff_of_isAdmissibleTopology
    {τ₁ τ₂ : TopologicalSpace (ClosedSubmodule 𝕜 E)}
    (hτ₁ : IsAdmissibleTopology 𝕜 E τ₁) (hτ₂ : IsAdmissibleTopology 𝕜 E τ₂)
    (n : ℕ) (A : Set (ClosedSubmodule 𝕜 E)) :
    @IsProjectiveSigma n (ClosedSubmodule 𝕜 E) τ₁ A ↔
      @IsProjectiveSigma n (ClosedSubmodule 𝕜 E) τ₂ A := by
  have _ := hτ₁.polishSpace
  have _ := hτ₂.polishSpace
  exact isProjectiveSigma_iff_of_borel_eq τ₁ τ₂
    (hτ₁.borel_eq_effrosMeasurableSpace.trans hτ₂.borel_eq_effrosMeasurableSpace.symm) n A

/-- Any two admissible Polish topologies `τ₁` and `τ₂` on `ClosedSubmodule 𝕜 E` agree on
$\boldsymbol{\Pi}^1_n$ subsets at every level `n : ℕ`. -/
theorem isProjectivePi_iff_of_isAdmissibleTopology
    {τ₁ τ₂ : TopologicalSpace (ClosedSubmodule 𝕜 E)}
    (hτ₁ : IsAdmissibleTopology 𝕜 E τ₁) (hτ₂ : IsAdmissibleTopology 𝕜 E τ₂)
    (n : ℕ) (A : Set (ClosedSubmodule 𝕜 E)) :
    @IsProjectivePi n (ClosedSubmodule 𝕜 E) τ₁ A ↔
      @IsProjectivePi n (ClosedSubmodule 𝕜 E) τ₂ A :=
  isProjectiveSigma_iff_of_isAdmissibleTopology hτ₁ hτ₂ n Aᶜ

/-- Any two admissible Polish topologies `τ₁` and `τ₂` on `ClosedSubmodule 𝕜 E` agree on
$\boldsymbol{\Delta}^1_n$ subsets at every level `n : ℕ`. -/
theorem isProjectiveDelta_iff_of_isAdmissibleTopology
    {τ₁ τ₂ : TopologicalSpace (ClosedSubmodule 𝕜 E)}
    (hτ₁ : IsAdmissibleTopology 𝕜 E τ₁) (hτ₂ : IsAdmissibleTopology 𝕜 E τ₂)
    (n : ℕ) (A : Set (ClosedSubmodule 𝕜 E)) :
    @IsProjectiveDelta n (ClosedSubmodule 𝕜 E) τ₁ A ↔
      @IsProjectiveDelta n (ClosedSubmodule 𝕜 E) τ₂ A :=
  and_congr (isProjectiveSigma_iff_of_isAdmissibleTopology hτ₁ hτ₂ n A)
    (isProjectivePi_iff_of_isAdmissibleTopology hτ₁ hτ₂ n A)

end AdmissibleTopology

section WijsmanAdmissible

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [SeparableSpace E]

/-- On any separable Banach space `E` over `[RCLike 𝕜]`, the Wijsman topology
`wijsmanTopology 𝕜 E` is an admissible Polish topology on `ClosedSubmodule 𝕜 E`. -/
theorem isAdmissibleTopology_wijsmanTopology : IsAdmissibleTopology 𝕜 E (wijsmanTopology 𝕜 E) := by
  have _ : SeparableSpace 𝕜 := separableSpace_of_rclike 𝕜
  refine ⟨polishSpace_wijsmanTopology, fun U hU ↦ isOpen_wijsmanTopology_effrosLowerSet hU, ?_⟩
  refine ⟨{S : Set (ClosedSubmodule 𝕜 E) | ∃ U : Set E, IsOpen U ∧ S = effrosLowerSet 𝕜 U} ∪
      {S : Set (ClosedSubmodule 𝕜 E) |
        ∃ (x : E) (r : ℝ), 0 < r ∧
          S = {Y : ClosedSubmodule 𝕜 E | r < Metric.infDist x (Y : Set E)}},
    wijsmanTopology_eq_generateFrom, ?_⟩
  rintro W (⟨U, hU, rfl⟩ | ⟨x, r, -, rfl⟩)
  · refine ⟨fun _ ↦ U, fun _ ↦ ∅, fun _ ↦ hU, fun _ ↦ isOpen_empty, ?_⟩
    ext Y
    simp
  · refine ⟨fun _ ↦ univ, fun k ↦ Metric.ball x (r + 1 / ((k : ℝ) + 1)),
      fun _ ↦ isOpen_univ, fun _ ↦ Metric.isOpen_ball, ?_⟩
    ext Y
    simp only [mem_ofPred_eq, mem_iUnion, Set.mem_sdiff, effrosLowerSet_univ, mem_univ, true_and,
      ← setOf_infDist_lt_eq_effrosLowerSet_ball, not_lt]
    refine ⟨fun hlt ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      exact ⟨k, by linarith⟩
    · have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith

end WijsmanAdmissible

/-- On the space $\mathsf{SB}$ of closed subspaces of `C(ℕ → Bool, 𝕜)` over `[RCLike 𝕜]`, the
Wijsman topology `wijsmanTopology 𝕜 C(ℕ → Bool, 𝕜)` is admissible. -/
theorem isAdmissibleTopology_wijsmanTopology_cantor (𝕜 : Type*) [RCLike 𝕜] :
    IsAdmissibleTopology 𝕜 C(ℕ → Bool, 𝕜) (wijsmanTopology 𝕜 C(ℕ → Bool, 𝕜)) := by
  have _ : SeparableSpace C(ℕ → Bool, 𝕜) := separableSpace_continuousMap_cantor 𝕜
  exact isAdmissibleTopology_wijsmanTopology

/-! ### Continuous dense selections via Michael's selection theorem -/

section MichaelStep

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

private noncomputable def michaelCorrespondence (C : Set (ClosedSubmodule 𝕜 E)) (B : Set E)
    (X : ClosedSubmodule 𝕜 E) : Set E :=
  @ite _ (X ∈ C) (Classical.propDecidable _) (closure ((X : Set E) ∩ B)) (X : Set E)

private lemma exists_continuous_selection_closed_ball
    {τ : TopologicalSpace (ClosedSubmodule 𝕜 E)} (hτ : IsAdmissibleTopology 𝕜 E τ)
    {C : Set (ClosedSubmodule 𝕜 E)} (hC_closed : @IsClosed (ClosedSubmodule 𝕜 E) τ C)
    {x : E} {r : ℝ}
    (hC_sub : C ⊆ effrosLowerSet 𝕜 (Metric.ball x r)) :
    ∃ g : ClosedSubmodule 𝕜 E → E,
      @Continuous (ClosedSubmodule 𝕜 E) E τ _ g ∧
      (∀ X : ClosedSubmodule 𝕜 E, g X ∈ X) ∧
      ∀ X ∈ C, g X ∈ Metric.closedBall x r := by
  let _ : TopologicalSpace (ClosedSubmodule 𝕜 E) := τ
  have _ : PolishSpace (ClosedSubmodule 𝕜 E) := hτ.polishSpace
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable (ClosedSubmodule 𝕜 E)
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let B : Set E := Metric.ball x r
  let F : ClosedSubmodule 𝕜 E → Set E := michaelCorrespondence C B
  have hF_lhc : LowerHemicontinuous F := by
    rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
    intro U hU
    have hEq : {X : ClosedSubmodule 𝕜 E | (F X ∩ U).Nonempty} =
        effrosLowerSet 𝕜 (B ∩ U) ∪ (Cᶜ ∩ effrosLowerSet 𝕜 U) := by
      ext X
      simp only [F, michaelCorrespondence, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff,
        mem_effrosLowerSet_iff]
      by_cases hXC : X ∈ C
      · simp only [hXC, ↓reduceIte, not_true_eq_false, false_and, or_false,
          closure_inter_open_nonempty_iff hU, inter_assoc]
      · simp only [hXC, ↓reduceIte, not_false_eq_true, true_and]
        exact ⟨Or.inr, fun h ↦ h.elim (fun hBU ↦ hBU.mono (inter_subset_inter_right _
          inter_subset_right)) id⟩
    rw [hEq]
    exact (hτ.isOpen_effrosLowerSet (Metric.isOpen_ball.inter hU)).union
      (hC_closed.isOpen_compl.inter (hτ.isOpen_effrosLowerSet hU))
  have hF_ne : ∀ X : ClosedSubmodule 𝕜 E, (F X).Nonempty := fun X ↦ by
    dsimp [F, michaelCorrespondence]
    split_ifs with hXC
    · exact (hC_sub hXC).closure
    · exact X.coe_nonempty
  have hF_conv : ∀ X : ClosedSubmodule 𝕜 E, Convex ℝ (F X) := fun X ↦ by
    dsimp [F, michaelCorrespondence]
    have hX_conv : Convex ℝ (X : Set E) := (X.toSubmodule.restrictScalars ℝ).convex
    split_ifs
    · exact (hX_conv.inter (convex_ball x r)).closure
    · exact hX_conv
  have hF_closed : ∀ X : ClosedSubmodule 𝕜 E, IsClosed (F X) := fun X ↦ by
    dsimp [F, michaelCorrespondence]
    split_ifs
    · exact isClosed_closure
    · exact X.isClosed
  obtain ⟨g, hg_cont, hg_mem⟩ :=
    hF_lhc.exists_continuous_selection hF_ne hF_conv hF_closed
  refine ⟨g, hg_cont, fun X ↦ ?_, fun X hXC ↦ ?_⟩
  · have h := hg_mem X
    dsimp [F, michaelCorrespondence] at h
    split_ifs at h
    · exact closure_minimal inter_subset_left X.isClosed h
    · exact h
  · have h := hg_mem X
    simp only [F, michaelCorrespondence, hXC, ↓reduceIte] at h
    exact ((closure_mono inter_subset_right).trans Metric.closure_ball_subset_closedBall) h

end MichaelStep

section ContinuousSelections

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [SeparableSpace E]

/-- For every separable Banach space `E` over `[RCLike 𝕜]` and every admissible Polish topology
`τ` on `ClosedSubmodule 𝕜 E`, there exists a sequence of `τ`-continuous maps
`g : ℕ → ClosedSubmodule 𝕜 E → E` such that `(X : Set E) = closure (Set.range fun i ↦ g i X)` for
every `X : ClosedSubmodule 𝕜 E`. -/
theorem exists_continuous_dense_selections
    {τ : TopologicalSpace (ClosedSubmodule 𝕜 E)} (hτ : IsAdmissibleTopology 𝕜 E τ) :
    ∃ g : ℕ → ClosedSubmodule 𝕜 E → E,
      (∀ i, @Continuous (ClosedSubmodule 𝕜 E) E τ _ (g i)) ∧
      ∀ X : ClosedSubmodule 𝕜 E, (X : Set E) = closure (Set.range fun i ↦ g i X) := by
  have _ : Nonempty E := ⟨0⟩
  let _ : TopologicalSpace (ClosedSubmodule 𝕜 E) := τ
  have _ : PolishSpace (ClosedSubmodule 𝕜 E) := hτ.polishSpace
  let d : ℕ → E := denseSeq E
  have hd : DenseRange d := denseRange_denseSeq E
  have hO_fsigma : ∀ p m : ℕ, ∃ C : ℕ → Set (ClosedSubmodule 𝕜 E),
      (∀ k, IsClosed (C k)) ∧
      effrosLowerSet 𝕜 (Metric.ball (d p) (1 / ((m : ℝ) + 1))) = ⋃ k, C k := fun p m ↦ by
    have hO : IsOpen (effrosLowerSet 𝕜 (Metric.ball (d p) (1 / ((m : ℝ) + 1)))) :=
      hτ.isOpen_effrosLowerSet Metric.isOpen_ball
    obtain ⟨V, hV, hVc⟩ := isGδ_iff_eq_iInter_nat.mp hO.isClosed_compl.isGδ
    refine ⟨fun k ↦ (V k)ᶜ, fun k ↦ (hV k).isClosed_compl, ?_⟩
    rw [← compl_compl (effrosLowerSet 𝕜 _), hVc, compl_iInter]
  choose C hC_closed hC_eq using hO_fsigma
  have hsel : ∀ i : ℕ,
      let p := (Nat.unpair (Nat.unpair i).1).1
      let m := (Nat.unpair (Nat.unpair i).1).2
      let k := (Nat.unpair i).2
      ∃ g : ClosedSubmodule 𝕜 E → E,
        Continuous g ∧
        (∀ X : ClosedSubmodule 𝕜 E, g X ∈ X) ∧
        ∀ X ∈ C p m k, g X ∈ Metric.closedBall (d p) (1 / ((m : ℝ) + 1)) := fun i ↦ by
    dsimp only
    let p := (Nat.unpair (Nat.unpair i).1).1
    let m := (Nat.unpair (Nat.unpair i).1).2
    let k := (Nat.unpair i).2
    refine exists_continuous_selection_closed_ball hτ (hC_closed p m k) ?_
    intro X hXC
    rw [hC_eq p m]
    exact mem_iUnion.mpr ⟨k, hXC⟩
  choose g hg_cont hg_mem hg_ball using hsel
  refine ⟨g, hg_cont, fun X ↦ Subset.antisymm ?_ ?_⟩
  · intro x hx
    rw [Metric.mem_closure_range_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    have hr : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨p, hp⟩ := hd.exists_dist_lt x hr
    have hX_mem : X ∈ effrosLowerSet 𝕜 (Metric.ball (d p) (1 / ((m : ℝ) + 1))) :=
      ⟨x, hx, Metric.mem_ball.mpr hp⟩
    rw [hC_eq p m, mem_iUnion] at hX_mem
    obtain ⟨k, hk⟩ := hX_mem
    let i := Nat.pair (Nat.pair p m) k
    have hk' : X ∈ C (Nat.unpair (Nat.unpair i).1).1 (Nat.unpair (Nat.unpair i).1).2
        (Nat.unpair i).2 := by
      simpa only [i, Nat.unpair_pair] using hk
    have hi_ball : g i X ∈ Metric.closedBall (d p) (1 / ((m : ℝ) + 1)) := by
      simpa only [i, Nat.unpair_pair] using hg_ball i X hk'
    rw [Metric.mem_closedBall, dist_comm] at hi_ball
    refine ⟨i, ?_⟩
    have htri := dist_triangle x (d p) (g i X)
    linarith
  · exact closure_minimal (by rintro _ ⟨i, rfl⟩; exact hg_mem i X) X.isClosed

end ContinuousSelections

/-- Specialization to the space $\mathsf{SB}$ of closed subspaces of `C(ℕ → Bool, 𝕜)` over
`[RCLike 𝕜]`: for any admissible Polish topology `τ` on `ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)`, there
exists a sequence of `τ`-continuous maps `g : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜)`
whose values are dense in every closed subspace `X`. -/
theorem exists_continuous_dense_selections_cantor {𝕜 : Type*} [RCLike 𝕜]
    {τ : TopologicalSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜))}
    (hτ : IsAdmissibleTopology 𝕜 C(ℕ → Bool, 𝕜) τ) :
    ∃ g : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜),
      (∀ i, @Continuous (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) C(ℕ → Bool, 𝕜) τ _ (g i)) ∧
      ∀ X : ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜),
        (X : Set C(ℕ → Bool, 𝕜)) = closure (Set.range fun i ↦ g i X) := by
  have _ : SeparableSpace C(ℕ → Bool, 𝕜) := separableSpace_continuousMap_cantor 𝕜
  exact exists_continuous_dense_selections hτ

end Papers.arxiv_2508_21242
