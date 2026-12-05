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

public import Papers.arxiv_2508_21242.AdmissibleTopologies
public import Papers.arxiv_2508_21242.BorelSelections
public import Papers.arxiv_2508_21242.FilterPiCharacterization
public import Papers.arxiv_2508_21242.TheoremB
public import PaperLib.Topology.Sets.LowerPowerspace
public import PaperLib.SetTheory.Descriptive.QuasiPolishBorel

import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Module.Basic
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Projective Complexity of $\mathsf{SB}_{\mathrm{Filter}\text{-}\pi}$ (Theorem C)

This module formalizes Theorem C (`\label{Th:C}`, lines 180–182 and proof at lines 684–736) of
Tomasz Kania and Jarosław Swaczyna, *"The $\pi$-property of a Banach space along a filter"*,
`arXiv:2508.21242v1`:

1. **The class $\mathsf{SB}_{\mathrm{Filter}\text{-}\pi}$ (`someFilterPiSet`)**: the subset of
   closed subspaces $X \in \mathrm{ClosedSubmodule}\;\mathbb{K}\;C(\mathbb{N} \to \mathrm{Bool},
   \mathbb{K})$ possessing the $\mathcal{F}$-$\pi$-property for some free filter $\mathcal{F}$ on
   $\mathbb{N}$.
2. **Standard Borel Polish coding of closed subsets of $\{0,1\}^{\mathbb{N}} \times
   \mathbb{N}^{\mathbb{N}}$ (`CodeSpace`)**: equipping
   `LowerPowerspace ((ℕ → Bool) × (ℕ → ℕ))` with a finer clopen-based quasi-Polish (hence $T_3$
   and Polish) topology preserving its Effros-Borel $\sigma$-algebra, and proving Borel
   measurability of the membership relation `(D, y) ↦ y ∈ D`.
3. **$\boldsymbol{\Pi}^1_2$ coding of free analytic filters (`analyticFreeFilterCodeSet`)**:
   defining the code set $\mathbb{AF}$ of closed subsets $D \subseteq (\mathbb{N} \to
   \mathrm{Bool}) \times (\mathbb{N} \to \mathbb{N})$ whose first projections are closed under
   binary intersections (`𝕀ℕ𝕋`) and supersets (`𝕊𝕌ℙ`), exclude $\emptyset$ (`ℕ𝕆ℕ𝔼𝕄ℙ𝕋𝕐`), and
   contain all cofinite intervals (`𝔽ℝ𝔼ℂℍ𝔼𝕋`), proving that $\mathbb{AF}$ is
   $\boldsymbol{\Pi}^1_2$, and showing that $\mathbb{AF}$ projects onto the class of all free
   analytic filters on $\mathbb{N}$.
4. **Main theorem (`isProjectiveSigma_three_someFilterPiSet`)**: combining Theorem B (free
   analytic filter reduction), Lemma 3.1 (matrix characterization), and the $\boldsymbol{\Pi}^1_2$
   code space $\mathbb{AF}$ to show that $\mathsf{SB}_{\mathrm{Filter}\text{-}\pi}$ is
   $\boldsymbol{\Sigma}^1_3$ in $\mathsf{SB}$ with respect to every admissible Polish topology.

## Main declarations

- `Papers.arxiv_2508_21242.someFilterPiSet`,
  `Papers.arxiv_2508_21242.someFilterPiSet_def`,
  `Papers.arxiv_2508_21242.mem_someFilterPiSet_iff`: the class
  $\mathsf{SB}_{\mathrm{Filter}\text{-}\pi}$ of separable Banach spaces in $\mathsf{SB}$
  admitting an $\mathcal{F}$-$\pi$-basis for some free filter $\mathcal{F}$ on $\mathbb{N}$.
- `Papers.arxiv_2508_21242.CodeSpace`,
  `Papers.arxiv_2508_21242.analyticFreeFilterCodeSet`,
  `Papers.arxiv_2508_21242.analyticFreeFilterCodeSet_def`,
  `Papers.arxiv_2508_21242.mem_analyticFreeFilterCodeSet_iff`,
  `Papers.arxiv_2508_21242.isProjectivePi_two_analyticFreeFilterCodeSet`,
  `Papers.arxiv_2508_21242.mem_analyticFreeFilterCodeSet_iff_exists_filter`: standard Borel
  coding and $\boldsymbol{\Pi}^1_2$ complexity of free analytic filters on $\mathbb{N}$.
- `Papers.arxiv_2508_21242.isProjectiveSigma_three_someFilterPiSet`: Theorem C, showing that
  `someFilterPiSet 𝕜` belongs to $\boldsymbol{\Sigma}^1_3$ for every admissible Polish topology.

## Source correspondence

- `Filter_pi_bases.tex`, Theorem C (`\label{Th:C}`, lines 180–182 and proof at lines 684–736):
  `someFilterPiSet`, `CodeSpace`, `analyticFreeFilterCodeSet`,
  `isProjectivePi_two_analyticFreeFilterCodeSet`,
  `mem_analyticFreeFilterCodeSet_iff_exists_filter`,
  `isProjectiveSigma_three_someFilterPiSet`.

## Formalization Notes

In `arXiv:2508.21242v1`, the proof of Theorem C (lines 687–705) defines $\mathbb{AF} =
\mathbb{SUP} \cap \mathbb{INT}$ without excluding $\emptyset$ from $\Pi_{\{0,1\}^{\mathbb{N}}}[D]$
or requiring containment of the Fréchet filter (which would admit $D = \{0,1\}^{\mathbb{N}} \times
\mathbb{N}^{\mathbb{N}}$ with improper projection $\mathcal{P}(\mathbb{N})$), and line 729 omits
guarding $x \in X$ inside the universal quantifier over $x \in B_{C(\Delta)}$. The formalization
includes both $\emptyset \notin \Pi[D]$ and Fréchet-filter containment in
`analyticFreeFilterCodeSet` and guards $x \in X$ via `guardSet`, preserving the exact
$\boldsymbol{\Pi}^1_2$ and $\boldsymbol{\Sigma}^1_3$ complexity bounds.
-/

public section

open Filter Set TopologicalSpace MeasureTheory Descriptive
open scoped Topology

namespace Papers.arxiv_2508_21242

/-! ### Definition of $\mathsf{SB}_{\mathrm{Filter}\text{-}\pi}$ and free analytic reduction -/

section SomeFilterPi

/-- The subset $\mathsf{SB}_{\mathrm{Filter}\text{-}\pi} \subseteq
\mathrm{ClosedSubmodule}\;\mathbb{K}\;C(\mathbb{N} \to \mathrm{Bool}, \mathbb{K})$ consisting of
closed subspaces of $C(\Delta, \mathbb{K})$ that admit an $\mathcal{F}$-$\pi$-basis for some free
filter $\mathcal{F}$ on $\mathbb{N}$. -/
def someFilterPiSet (𝕜 : Type*) [RCLike 𝕜] : Set (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) :=
  {X | ∃ F : Filter ℕ, F.IsFree ∧ HasFilterPiProperty 𝕜 F X}

/-- Definitional unfolding of `someFilterPiSet`. -/
lemma someFilterPiSet_def (𝕜 : Type*) [RCLike 𝕜] :
    someFilterPiSet 𝕜 =
      {X : ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) |
        ∃ F : Filter ℕ, F.IsFree ∧ HasFilterPiProperty 𝕜 F X} := by
  unfold someFilterPiSet
  rfl

/-- Membership characterization for `someFilterPiSet`. -/
@[simp, grind =]
lemma mem_someFilterPiSet_iff {𝕜 : Type*} [RCLike 𝕜] {X : ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)} :
    X ∈ someFilterPiSet 𝕜 ↔ ∃ F : Filter ℕ, F.IsFree ∧ HasFilterPiProperty 𝕜 F X := Iff.rfl

private lemma mem_someFilterPiSet_iff_exists_isFree_isAnalytic {𝕜 : Type*} [RCLike 𝕜]
    {X : ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)} :
    X ∈ someFilterPiSet 𝕜 ↔
      ∃ F : Filter ℕ, F.IsFree ∧ F.IsAnalytic ∧ HasFilterPiProperty 𝕜 F X := by
  have _ : TopologicalSpace.SeparableSpace 𝕜 := separableSpace_of_rclike 𝕜
  have _ : CompleteSpace X := X.isClosed.completeSpace_coe
  refine ⟨?_, fun ⟨F, hF, _, hHas⟩ ↦ ⟨F, hF, hHas⟩⟩
  rintro ⟨F, hF, P, hP⟩
  obtain ⟨F', -, hF'_free, hF'_an, hP'⟩ := exists_isFree_isAnalytic_isFilterPiBasis hF hP
  exact ⟨F', hF'_free, hF'_an, ⟨P, hP'⟩⟩

end SomeFilterPi

/-! ### Universe-polymorphic Polish quantifier helpers -/

section PolishQuantifiers

universe u

private theorem setOf_exists_of_polish_type0
    {X : Type u} [TopologicalSpace X] {P : Type} [TopologicalSpace P] [PolishSpace P]
    {n : ℕ} {B : Set (X × P)} (hB : IsProjectiveSigma n B) :
    IsProjectiveSigma n {x : X | ∃ y : P, (x, y) ∈ B} := by
  have _ : PolishSpace (ULift.{u} P) := Homeomorph.ulift.isClosedEmbedding.polishSpace
  let e : X × ULift.{u} P ≃ₜ X × P := (Homeomorph.refl X).prodCongr Homeomorph.ulift
  have hpre : IsProjectiveSigma n (e ⁻¹' B) := hB.preimage e.continuous
  have heq : {x : X | ∃ y : P, (x, y) ∈ B} =
      {x : X | ∃ y : ULift.{u} P, (x, y) ∈ e ⁻¹' B} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y⟩, hy⟩, fun ⟨⟨y⟩, hy⟩ ↦ ⟨y, hy⟩⟩
  rw [heq]
  exact hpre.setOf_exists_of_polish

private theorem setOf_forall_of_polish_type0
    {X : Type u} [TopologicalSpace X] {P : Type} [TopologicalSpace P] [PolishSpace P]
    {n : ℕ} {B : Set (X × P)} (hB : IsProjectivePi n B) :
    IsProjectivePi n {x : X | ∀ y : P, (x, y) ∈ B} := by
  rw [isProjectivePi_iff]
  have hcompl : {x : X | ∀ y : P, (x, y) ∈ B}ᶜ = {x : X | ∃ y : P, (x, y) ∈ Bᶜ} := by
    ext x
    simp
  rw [hcompl]
  exact setOf_exists_of_polish_type0 hB

end PolishQuantifiers

/-! ### Standard Borel Polish refinement of `LowerPowerspace ((ℕ → Bool) × (ℕ → ℕ))` -/

section CodeSpaceSection

/-- The Effros-Borel / lower powerspace of closed subsets of Cantor $\times$ Baire space,
used to parameterize analytic subsets of Cantor space $\{0,1\}^{\mathbb{N}}$. -/
abbrev CodeSpace := LowerPowerspace ((ℕ → Bool) × (ℕ → ℕ))

private theorem exists_polishTopology_codeSpace :
    ∃ τCode : TopologicalSpace CodeSpace,
      τCode ≤ LowerPowerspace.instTopologicalSpace ∧
      @PolishSpace CodeSpace τCode ∧
      @borel CodeSpace τCode = @borel CodeSpace LowerPowerspace.instTopologicalSpace := by
  obtain ⟨τCode, hτ_le, hτ_qp, hτ_basis, hτ_borel⟩ :=
    Descriptive.exists_le_isQuasiPolishSpace_isTopologicalBasis_isClopen CodeSpace
  let _ : TopologicalSpace CodeSpace := τCode
  have _ : IsQuasiPolishSpace CodeSpace := hτ_qp
  have _ : T0Space CodeSpace := IsQuasiPolishSpace.t0Space
  have _ : RegularSpace CodeSpace :=
    RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs ↦ by
      obtain ⟨U, hUs, hU_open, hxU⟩ := mem_nhds_iff.mp hs
      obtain ⟨W, hW_clopen, hxW, hWU⟩ := hτ_basis.exists_subset_of_mem_open hxU hU_open
      exact ⟨W, hW_clopen.isOpen.mem_nhds hxW, hW_clopen.isClosed, hWU.trans hUs⟩
  have hPol : @PolishSpace CodeSpace τCode :=
    (Descriptive.isQuasiPolishSpace_and_t3Space_iff_polishSpace CodeSpace).mp
      ⟨hτ_qp, inferInstance⟩
  exact ⟨τCode, hτ_le, hPol, hτ_borel⟩

private def codeMemRel : Set (CodeSpace × ((ℕ → Bool) × (ℕ → ℕ))) :=
  {p | p.2 ∈ (p.1 : Set ((ℕ → Bool) × (ℕ → ℕ)))}

private theorem measurableSet_codeMemRel
    (τCode : TopologicalSpace CodeSpace)
    (hb : @borel CodeSpace τCode = @borel CodeSpace LowerPowerspace.instTopologicalSpace) :
    @MeasurableSet (CodeSpace × ((ℕ → Bool) × (ℕ → ℕ)))
      (@Prod.instMeasurableSpace CodeSpace ((ℕ → Bool) × (ℕ → ℕ)) (@borel CodeSpace τCode)
        (borel ((ℕ → Bool) × (ℕ → ℕ)))) codeMemRel := by
  let Y := (ℕ → Bool) × (ℕ → ℕ)
  let _ : TopologicalSpace CodeSpace := τCode
  let _ : MeasurableSpace CodeSpace := @borel CodeSpace τCode
  have _ : BorelSpace CodeSpace := ⟨rfl⟩
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  let B₀ := countableBasis Y
  have hB₀_basis : IsTopologicalBasis B₀ := isBasis_countableBasis Y
  have hB₀_ne : B₀.Nonempty := by
    obtain ⟨U, hUB, -⟩ :=
      hB₀_basis.exists_subset_of_mem_open (mem_univ (fun _ ↦ false, fun _ ↦ 0)) isOpen_univ
    exact ⟨U, hUB⟩
  obtain ⟨B, hB_range⟩ := (countable_countableBasis Y).exists_eq_range hB₀_ne
  have hB_open : ∀ k : ℕ, IsOpen (B k) := fun k ↦
    isOpen_of_mem_countableBasis (hB_range ▸ mem_range_self k)
  have hB_basis : IsTopologicalBasis (Set.range B) := hB_range.symm ▸ hB₀_basis
  have hEq : codeMemRel =
      ⋂ k : ℕ, ({p : CodeSpace × Y | p.2 ∈ B k}ᶜ ∪
        {p : CodeSpace × Y | p.1 ∈ LowerPowerspace.diamond (B k)}) := by
    ext ⟨D, y⟩
    simp only [codeMemRel, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff,
      LowerPowerspace.mem_diamond, ← imp_iff_not_or]
    refine ⟨fun hyD k hyB ↦ ⟨y, hyD, hyB⟩, fun hall ↦ ?_⟩
    by_contra hyD
    obtain ⟨_, ⟨k, rfl⟩, hyB, hBk_sub⟩ :=
      hB_basis.exists_subset_of_mem_open hyD D.isClosed.isOpen_compl
    obtain ⟨z, hzD, hzB⟩ := hall k hyB
    exact hBk_sub hzB hzD
  rw [hEq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.union ?_ ?_
  · have hBk_meas : MeasurableSet (B k) := (hB_open k).measurableSet
    exact (hBk_meas.preimage measurable_snd).compl
  · have hdiam_open :
        @IsOpen CodeSpace LowerPowerspace.instTopologicalSpace (LowerPowerspace.diamond (B k)) :=
      LowerPowerspace.isOpen_diamond (hB_open k)
    have hdiam_meas :
        @MeasurableSet CodeSpace (@borel CodeSpace τCode) (LowerPowerspace.diamond (B k)) := by
      rw [hb]
      exact @MeasurableSpace.measurableSet_generateFrom CodeSpace
        {s | @IsOpen CodeSpace LowerPowerspace.instTopologicalSpace s} _ hdiam_open
    exact hdiam_meas.preimage measurable_fst

end CodeSpaceSection

/-! ### $\boldsymbol{\Pi}^1_2$ coding of free analytic filters (`analyticFreeFilterCodeSet`) -/

section AnalyticFreeCodes

/-- The code set $\mathbb{AF} \subseteq \mathrm{CodeSpace}$ consisting of closed subsets
$D \subseteq (\mathbb{N} \to \mathrm{Bool}) \times (\mathbb{N} \to \mathbb{N})$ whose first
projections are closed under binary intersections (`𝕀ℕ𝕋`) and supersets (`𝕊𝕌ℙ`), exclude
$\emptyset$ (`ℕ𝕆ℕ𝔼𝕄ℙ𝕋𝕐`), and contain all cofinite tails (`𝔽ℝ𝔼ℂℍ𝔼𝕋`). -/
def analyticFreeFilterCodeSet : Set CodeSpace :=
  {D : CodeSpace |
    (∀ (a₁ a₂ : ℕ → Bool) (b₁ b₂ : ℕ → ℕ),
      (a₁, b₁) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ))) →
      (a₂, b₂) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ))) →
      ∃ b₃ : ℕ → ℕ, ((fun n ↦ a₁ n && a₂ n), b₃) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ)))) ∧
    (∀ (a₁ a : ℕ → Bool) (b₁ : ℕ → ℕ),
      (a₁, b₁) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ))) →
      (∀ n : ℕ, a₁ n = true → a n = true) →
      ∃ b₂ : ℕ → ℕ, (a, b₂) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ)))) ∧
    (∀ b : ℕ → ℕ, ((fun _ ↦ false), b) ∉ (D : Set ((ℕ → Bool) × (ℕ → ℕ)))) ∧
    (∀ m : ℕ, ∃ b : ℕ → ℕ, ((fun n ↦ decide (m ≤ n)), b) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ))))}

/-- Definitional unfolding of `analyticFreeFilterCodeSet`. -/
lemma analyticFreeFilterCodeSet_def :
    analyticFreeFilterCodeSet =
      {D : CodeSpace |
        (∀ (a₁ a₂ : ℕ → Bool) (b₁ b₂ : ℕ → ℕ),
          (a₁, b₁) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ))) →
          (a₂, b₂) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ))) →
          ∃ b₃ : ℕ → ℕ, ((fun n ↦ a₁ n && a₂ n), b₃) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ)))) ∧
        (∀ (a₁ a : ℕ → Bool) (b₁ : ℕ → ℕ),
          (a₁, b₁) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ))) →
          (∀ n : ℕ, a₁ n = true → a n = true) →
          ∃ b₂ : ℕ → ℕ, (a, b₂) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ)))) ∧
        (∀ b : ℕ → ℕ, ((fun _ ↦ false), b) ∉ (D : Set ((ℕ → Bool) × (ℕ → ℕ)))) ∧
        (∀ m : ℕ, ∃ b : ℕ → ℕ,
          ((fun n ↦ decide (m ≤ n)), b) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ))))} := by
  unfold analyticFreeFilterCodeSet
  rfl

/-- Membership characterization for `analyticFreeFilterCodeSet`. -/
@[simp, grind =]
lemma mem_analyticFreeFilterCodeSet_iff {D : CodeSpace} :
    D ∈ analyticFreeFilterCodeSet ↔
      (∀ (a₁ a₂ : ℕ → Bool) (b₁ b₂ : ℕ → ℕ),
        (a₁, b₁) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ))) →
        (a₂, b₂) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ))) →
        ∃ b₃ : ℕ → ℕ, ((fun n ↦ a₁ n && a₂ n), b₃) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ)))) ∧
      (∀ (a₁ a : ℕ → Bool) (b₁ : ℕ → ℕ),
        (a₁, b₁) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ))) →
        (∀ n : ℕ, a₁ n = true → a n = true) →
        ∃ b₂ : ℕ → ℕ, (a, b₂) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ)))) ∧
      (∀ b : ℕ → ℕ, ((fun _ ↦ false), b) ∉ (D : Set ((ℕ → Bool) × (ℕ → ℕ)))) ∧
      (∀ m : ℕ, ∃ b : ℕ → ℕ, ((fun n ↦ decide (m ≤ n)), b) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ)))) :=
  Iff.rfl

/-- `analyticFreeFilterCodeSet` belongs to
$\boldsymbol{\Pi}^1_2(\mathrm{CodeSpace}, \tau_{\mathrm{Code}})$ for any Polish topology `τCode` on
`CodeSpace` whose Borel $\sigma$-algebra agrees with the Effros-Borel $\sigma$-algebra. -/
theorem isProjectivePi_two_analyticFreeFilterCodeSet
    (τCode : TopologicalSpace CodeSpace) [@PolishSpace CodeSpace τCode]
    (hb : @borel CodeSpace τCode = @borel CodeSpace LowerPowerspace.instTopologicalSpace) :
    @IsProjectivePi 2 CodeSpace τCode analyticFreeFilterCodeSet := by
  let _ : TopologicalSpace CodeSpace := τCode
  have _ : SecondCountableTopology CodeSpace :=
    (inferInstance : PolishSpace CodeSpace).toSecondCountableTopology
  let _ : MeasurableSpace CodeSpace := @borel CodeSpace τCode
  have _ : BorelSpace CodeSpace := ⟨rfl⟩
  have _ : SecondCountableTopology (ℕ → Bool) :=
    (inferInstance : PolishSpace (ℕ → Bool)).toSecondCountableTopology
  have _ : SecondCountableTopology (ℕ → ℕ) :=
    (inferInstance : PolishSpace (ℕ → ℕ)).toSecondCountableTopology
  have _ : SecondCountableTopology ((ℕ → Bool) × (ℕ → Bool)) := inferInstance
  have _ : SecondCountableTopology ((ℕ → ℕ) × (ℕ → ℕ)) := inferInstance
  have _ : SecondCountableTopology (((ℕ → Bool) × (ℕ → Bool)) × ((ℕ → ℕ) × (ℕ → ℕ))) :=
    inferInstance
  have _ : SecondCountableTopology (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → ℕ)) :=
    inferInstance
  have _ : BorelSpace (((ℕ → Bool) × (ℕ → Bool)) × ((ℕ → ℕ) × (ℕ → ℕ))) := inferInstance
  have _ : BorelSpace (CodeSpace × (((ℕ → Bool) × (ℕ → Bool)) × ((ℕ → ℕ) × (ℕ → ℕ)))) :=
    inferInstance
  let Y := (ℕ → Bool) × (ℕ → ℕ)
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  have hmem_meas : MeasurableSet codeMemRel := measurableSet_codeMemRel τCode hb
  have hcand : Continuous (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ fun n ↦ p.1 n && p.2 n) :=
    continuous_pi fun n ↦
      Continuous.comp (f := fun p : (ℕ → Bool) × (ℕ → Bool) ↦ (p.1 n, p.2 n))
        (g := fun q : Bool × Bool ↦ q.1 && q.2) continuous_of_discreteTopology
        (((continuous_apply n).comp continuous_fst).prodMk
          ((continuous_apply n).comp continuous_snd))
  -- 1. Intersection closure (`𝕀ℕ𝕋`)
  let B₁ : Set (CodeSpace × (((ℕ → Bool) × (ℕ → Bool)) × ((ℕ → ℕ) × (ℕ → ℕ)))) :=
    {q | (q.1, (q.2.1.1, q.2.2.1)) ∉ codeMemRel} ∪
    {q | (q.1, (q.2.1.2, q.2.2.2)) ∉ codeMemRel} ∪
    {q | ∃ b₃ : ℕ → ℕ, (q.1, ((fun n ↦ q.2.1.1 n && q.2.1.2 n), b₃)) ∈ codeMemRel}
  have hB₁_pi2 : IsProjectivePi 2 B₁ := by
    have h1 : IsProjectiveSigma 1
        {q : CodeSpace × (((ℕ → Bool) × (ℕ → Bool)) × ((ℕ → ℕ) × (ℕ → ℕ))) |
          (q.1, (q.2.1.1, q.2.2.1)) ∉ codeMemRel} :=
      ((hmem_meas.preimage (by fun_prop)).compl.isProjectiveDelta_one).1
    have h2 : IsProjectiveSigma 1
        {q : CodeSpace × (((ℕ → Bool) × (ℕ → Bool)) × ((ℕ → ℕ) × (ℕ → ℕ))) |
          (q.1, (q.2.1.2, q.2.2.2)) ∉ codeMemRel} :=
      ((hmem_meas.preimage (by fun_prop)).compl.isProjectiveDelta_one).1
    have h3_base : MeasurableSet
        {z : (CodeSpace × (((ℕ → Bool) × (ℕ → Bool)) × ((ℕ → ℕ) × (ℕ → ℕ)))) × (ℕ → ℕ) |
          (z.1.1, ((fun n ↦ z.1.2.1.1 n && z.1.2.1.2 n), z.2)) ∈ codeMemRel} :=
      hmem_meas.preimage ((continuous_fst.comp continuous_fst).prodMk
        ((hcand.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
          continuous_snd)).measurable
    have h3 : IsProjectiveSigma 1
        {q : CodeSpace × (((ℕ → Bool) × (ℕ → Bool)) × ((ℕ → ℕ) × (ℕ → ℕ))) |
          ∃ b₃ : ℕ → ℕ, (q.1, ((fun n ↦ q.2.1.1 n && q.2.1.2 n), b₃)) ∈ codeMemRel} :=
      (h3_base.isProjectiveDelta_one).1.setOf_exists_of_polish
    exact ((h1.union h2).union h3).isProjectivePi_succ le_rfl
  have hInt_pi2 : IsProjectivePi 2
      {D : CodeSpace | ∀ p : ((ℕ → Bool) × (ℕ → Bool)) × ((ℕ → ℕ) × (ℕ → ℕ)), (D, p) ∈ B₁} :=
    hB₁_pi2.setOf_forall_of_polish
  -- 2. Superset closure (`𝕊𝕌ℙ`)
  let B₂ : Set (CodeSpace × (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → ℕ))) :=
    {q | (q.1, (q.2.1.1, q.2.2)) ∉ codeMemRel} ∪
    (⋃ n : ℕ, {q : CodeSpace × (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → ℕ)) |
      q.2.1.1 n = true ∧ q.2.1.2 n = false}) ∪
    {q | ∃ b₂ : ℕ → ℕ, (q.1, (q.2.1.2, b₂)) ∈ codeMemRel}
  have hB₂_pi2 : IsProjectivePi 2 B₂ := by
    have h1 : IsProjectiveSigma 1
        {q : CodeSpace × (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → ℕ)) |
          (q.1, (q.2.1.1, q.2.2)) ∉ codeMemRel} :=
      ((hmem_meas.preimage (by fun_prop)).compl.isProjectiveDelta_one).1
    have h2 : IsProjectiveSigma 1
        (⋃ n : ℕ, {q : CodeSpace × (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → ℕ)) |
          q.2.1.1 n = true ∧ q.2.1.2 n = false}) := by
      refine IsProjectiveSigma.iUnion_nat fun n ↦ IsOpen.isProjectiveSigma_one ?_
      let ev : CodeSpace × (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → ℕ)) → Bool × Bool :=
        fun q ↦ (q.2.1.1 n, q.2.1.2 n)
      have hev : Continuous ev :=
        ((continuous_apply n).comp
            (continuous_fst.comp (continuous_fst.comp continuous_snd))).prodMk
          ((continuous_apply n).comp (continuous_snd.comp (continuous_fst.comp continuous_snd)))
      have hev_set :
          {q : CodeSpace × (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → ℕ)) |
            q.2.1.1 n = true ∧ q.2.1.2 n = false} = ev ⁻¹' {(true, false)} := by
        ext q; simp [ev]
      rw [hev_set]
      exact (isOpen_discrete _).preimage hev
    have h3_base : MeasurableSet
        {z : (CodeSpace × (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → ℕ))) × (ℕ → ℕ) |
          (z.1.1, (z.1.2.1.2, z.2)) ∈ codeMemRel} :=
      hmem_meas.preimage (by fun_prop)
    have h3 : IsProjectiveSigma 1
        {q : CodeSpace × (((ℕ → Bool) × (ℕ → Bool)) × (ℕ → ℕ)) |
          ∃ b₂ : ℕ → ℕ, (q.1, (q.2.1.2, b₂)) ∈ codeMemRel} :=
      (h3_base.isProjectiveDelta_one).1.setOf_exists_of_polish
    exact ((h1.union h2).union h3).isProjectivePi_succ le_rfl
  have hSup_pi2 : IsProjectivePi 2
      {D : CodeSpace | ∀ p : ((ℕ → Bool) × (ℕ → Bool)) × (ℕ → ℕ), (D, p) ∈ B₂} :=
    hB₂_pi2.setOf_forall_of_polish
  -- 3. Nonemptiness (`ℕ𝕆ℕ𝔼𝕄ℙ𝕋𝕐`)
  have hNe_base : MeasurableSet
      {q : CodeSpace × (ℕ → ℕ) | (q.1, ((fun _ ↦ false), q.2)) ∉ codeMemRel} :=
    (hmem_meas.preimage (by fun_prop)).compl
  have hNe_pi2 : IsProjectivePi 2
      {D : CodeSpace | ∀ b : ℕ → ℕ, (D, ((fun _ ↦ false), b)) ∉ codeMemRel} :=
    ((hNe_base.isProjectiveDelta_one).2.setOf_forall_of_polish).mono_succ
  -- 4. Cofinite containment (`𝔽ℝ𝔼ℂℍ𝔼𝕋`)
  have hFr_pi2 : IsProjectivePi 2
      (⋂ m : ℕ,
        {D : CodeSpace | ∃ b : ℕ → ℕ, (D, ((fun n ↦ decide (m ≤ n)), b)) ∈ codeMemRel}) := by
    refine IsProjectiveSigma.isProjectivePi_succ le_rfl (IsProjectiveSigma.iInter_nat fun m ↦ ?_)
    have hm_base : MeasurableSet
        {q : CodeSpace × (ℕ → ℕ) | (q.1, ((fun n ↦ decide (m ≤ n)), q.2)) ∈ codeMemRel} :=
      hmem_meas.preimage (by fun_prop)
    exact (hm_base.isProjectiveDelta_one).1.setOf_exists_of_polish
  have hEq : analyticFreeFilterCodeSet =
      {D : CodeSpace | ∀ p : ((ℕ → Bool) × (ℕ → Bool)) × ((ℕ → ℕ) × (ℕ → ℕ)), (D, p) ∈ B₁} ∩
      {D : CodeSpace | ∀ p : ((ℕ → Bool) × (ℕ → Bool)) × (ℕ → ℕ), (D, p) ∈ B₂} ∩
      {D : CodeSpace | ∀ b : ℕ → ℕ, (D, ((fun _ ↦ false), b)) ∉ codeMemRel} ∩
      (⋂ m : ℕ, {D : CodeSpace |
        ∃ b : ℕ → ℕ, (D, ((fun n ↦ decide (m ≤ n)), b)) ∈ codeMemRel}) := by
    ext D
    simp only [analyticFreeFilterCodeSet, codeMemRel, mem_ofPred_eq, mem_inter_iff, mem_iInter,
      mem_union, mem_iUnion, B₁, B₂, Prod.forall, and_assoc]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦
        ⟨fun a₁ a₂ b₁ b₂ ↦ by have := h1 a₁ a₂ b₁ b₂; tauto,
         fun a₁ a b₁ ↦ ?_, h3, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦
        ⟨fun a₁ a₂ b₁ b₂ ↦ by have := h1 a₁ a₂ b₁ b₂; tauto,
         fun a₁ a b₁ hb1 hsub ↦ ?_, h3, h4⟩⟩
    · by_cases hb1 : (a₁, b₁) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ)))
      · by_cases hex : ∃ b₂ : ℕ → ℕ, (a, b₂) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ)))
        · exact Or.inr hex
        · refine Or.inl (Or.inr ?_)
          by_contra hnot
          push Not at hnot
          exact absurd (h2 a₁ a b₁ hb1 fun k hk ↦ Bool.eq_true_of_not_eq_false (hnot k hk)) hex
      · exact Or.inl (Or.inl hb1)
    · rcases h2 a₁ a b₁ with (hb1' | ⟨n, hn, hna⟩) | hex
      · exact absurd hb1 hb1'
      · exact absurd (hsub n hn) (by simp [hna])
      · exact hex
  rw [hEq]
  exact ((hInt_pi2.inter hSup_pi2).inter hNe_pi2).inter hFr_pi2

/-- A closed set $D \in \mathrm{CodeSpace}$ belongs to `analyticFreeFilterCodeSet` if and only if
its first projection $\{a \in \{0,1\}^{\mathbb{N}} \mid \exists b \in \mathbb{N}^{\mathbb{N}},
(a, b) \in D\}$ is `F.cantorSet` for some free analytic filter `F` on `ℕ`. -/
theorem mem_analyticFreeFilterCodeSet_iff_exists_filter (D : CodeSpace) :
    D ∈ analyticFreeFilterCodeSet ↔
      ∃ F : Filter ℕ, F.IsFree ∧ F.IsAnalytic ∧
        F.cantorSet = {a : ℕ → Bool | ∃ b : ℕ → ℕ, (a, b) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ)))} := by
  classical
  constructor
  · rintro ⟨hInt, hSup, hNe, hFr⟩
    let projD : Set (ℕ → Bool) :=
      {a : ℕ → Bool | ∃ b : ℕ → ℕ, (a, b) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ)))}
    let F : Filter ℕ :=
      { sets := {S : Set ℕ | (fun n : ℕ ↦ decide (n ∈ S)) ∈ projD}
        univ_sets := by
          obtain ⟨b, hb⟩ := hFr 0
          refine ⟨b, ?_⟩
          convert hb using 2
          ext n
          simp
        sets_of_superset := by
          rintro S T ⟨b₁, hb₁⟩ hST
          exact hSup _ _ b₁ hb₁ fun n hn ↦ decide_eq_true (hST (of_decide_eq_true hn))
        inter_sets := by
          rintro S T ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
          obtain ⟨b₃, hb₃⟩ := hInt _ _ b₁ b₂ hb₁ hb₂
          refine ⟨b₃, ?_⟩
          convert hb₃ using 2
          ext n
          by_cases hnS : n ∈ S <;> by_cases hnT : n ∈ T <;> simp [hnS, hnT] }
    have hF_cantor : F.cantorSet = projD := by
      ext a
      rw [Filter.mem_cantorSet_iff]
      dsimp only [F]
      rw [Filter.mem_mk, mem_ofPred_eq]
      refine iff_of_eq (congrArg (· ∈ projD) ?_)
      ext n
      by_cases ha : a n = true <;> simp [ha]
    have hF_neBot : F.NeBot := Filter.neBot_iff.mpr fun hemp ↦ by
      have hemp' : (∅ : Set ℕ) ∈ F := hemp ▸ Filter.mem_bot
      obtain ⟨b, hb⟩ := hemp'
      have hb' : ((fun _ : ℕ ↦ false), b) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ))) := by
        convert hb using 2
        ext n
        simp
      exact hNe b hb'
    have hF_cof : F ≤ Filter.cofinite := by
      rw [Nat.cofinite_eq_atTop]
      refine Filter.atTop_basis.ge_iff.mpr fun m _ ↦ ?_
      obtain ⟨b, hb⟩ := hFr m
      refine ⟨b, ?_⟩
      convert hb using 2
      ext n
      simp
    have hF_an : F.IsAnalytic := by
      rw [Filter.isAnalytic_iff_isProjectiveSigma_one, hF_cantor,
        Descriptive.isProjectiveSigma_one_iff_setOf_exists]
      exact ⟨(D : Set ((ℕ → Bool) × (ℕ → ℕ))), D.isClosed, rfl⟩
    exact ⟨F, ⟨hF_neBot, hF_cof⟩, hF_an, hF_cantor⟩
  · rintro ⟨F, hF_free, _, hF_cantor⟩
    have hmem : ∀ a : ℕ → Bool,
        (∃ b : ℕ → ℕ, (a, b) ∈ (D : Set ((ℕ → Bool) × (ℕ → ℕ)))) ↔ {n : ℕ | a n = true} ∈ F := by
      intro a
      change a ∈ {x : ℕ → Bool | ∃ b : ℕ → ℕ, (x, b) ∈ (D : Set _)} ↔ a ∈ F.cantorSet
      rw [hF_cantor]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a₁ a₂ b₁ b₂ h1 h2
      rw [hmem]
      have h1' : {n : ℕ | a₁ n = true} ∈ F := (hmem a₁).mp ⟨b₁, h1⟩
      have h2' : {n : ℕ | a₂ n = true} ∈ F := (hmem a₂).mp ⟨b₂, h2⟩
      have heq : {n : ℕ | (a₁ n && a₂ n) = true} =
          {n : ℕ | a₁ n = true} ∩ {n : ℕ | a₂ n = true} := by
        ext n
        simp
      rw [heq]
      exact Filter.inter_mem h1' h2'
    · intro a₁ a b₁ h1 hsub
      rw [hmem]
      exact Filter.mem_of_superset ((hmem a₁).mp ⟨b₁, h1⟩) fun n hn ↦ hsub n hn
    · intro b hb
      have hemp : {n : ℕ | (false : Bool) = true} ∈ F := (hmem _).mp ⟨b, hb⟩
      have heq : {n : ℕ | (false : Bool) = true} = ∅ := by
        ext n
        simp
      rw [heq] at hemp
      exact @Filter.empty_notMem _ F hF_free.1 hemp
    · intro m
      rw [hmem]
      have hmem_cof : {n : ℕ | decide (m ≤ n) = true} ∈ Filter.cofinite := by
        rw [Nat.cofinite_eq_atTop]
        refine Filter.eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩
        simp [hn]
      exact hF_free.le_cofinite hmem_cof

end AnalyticFreeCodes

/-! ### Borel definability of matrix witnesses and Theorem C -/

section MainTheorem

private def matrixBaseSetC (𝕜 : Type*) [RCLike 𝕜]
    (f : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜)) :
    Set (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) × (ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜)) :=
  {p | p.2.2 ∈ finiteRowMatrixSpace 𝕜 ∧
    HasMatrixNormBound 𝕜 (fun i ↦ f i p.1) p.2.1 p.2.2 ∧
    HasMatrixIdemBound 𝕜 (fun i ↦ f i p.1) p.2.1 p.2.2}

private lemma measurableSet_matrixBaseSetC
    {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [MeasurableSpace C(ℕ → Bool, 𝕜)] [BorelSpace C(ℕ → Bool, 𝕜)]
    [MeasurableSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜))]
    {f : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜)}
    (hf : ∀ i, Measurable (f i)) :
    MeasurableSet (matrixBaseSetC 𝕜 f) := by
  have _ : SecondCountableTopology 𝕜 := secondCountableTopology_of_rclike 𝕜
  have _ : SecondCountableTopology C(ℕ → Bool, 𝕜) := secondCountableTopology_continuousMap_cantor 𝕜
  let XX := ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) × (ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜)
  have hσ_entry : ∀ n i j : ℕ, Measurable (fun p : XX ↦ p.2.2 n i j) := fun n i j ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)))
  have hlam_entry : ∀ n : ℕ, Measurable (fun p : XX ↦ p.2.1 n) := fun n ↦
    (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)
  have hf_entry : ∀ j : ℕ, Measurable (fun p : XX ↦ f j p.1) := fun j ↦
    (hf j).comp measurable_fst
  have hvanish : ∀ n m : ℕ, MeasurableSet {p : XX | ∀ j ≥ m, ∀ i : ℕ, p.2.2 n i j = 0} := by
    intro n m
    have hEq : {p : XX | ∀ j ≥ m, ∀ i : ℕ, p.2.2 n i j = 0} =
        ⋂ (j : ℕ) (_ : m ≤ j) (i : ℕ), (fun p : XX ↦ p.2.2 n i j) ⁻¹' {0} := by
      ext p; simp
    rw [hEq]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun i ↦
      hσ_entry n i j (measurableSet_singleton 0)
  have hcombo : ∀ α : List (ℚ × ℚ),
      Measurable (fun p : XX ↦ finiteRationalCombo 𝕜 (fun i ↦ f i p.1) α) := fun α ↦
    Finset.measurable_sum Finset.univ fun i _ ↦ (hf_entry i).const_smul (ratComplex 𝕜 (α[i]))
  have hact : ∀ (n m : ℕ) (α : List (ℚ × ℚ)),
      Measurable (fun p : XX ↦ matrixActionCombo 𝕜 (fun i ↦ f i p.1) p.2.2 n m α) := fun n m α ↦
    Finset.measurable_sum Finset.univ fun i _ ↦
      (Finset.measurable_sum (Finset.range m) fun j _ ↦
        (hσ_entry n i j).smul (hf_entry j)).const_smul (ratComplex 𝕜 (α[i]))
  have hsq : ∀ (n m : ℕ) (α : List (ℚ × ℚ)),
      Measurable (fun p : XX ↦ matrixSqActionCombo 𝕜 (fun i ↦ f i p.1) p.2.2 n m α) := fun n m α ↦
    Finset.measurable_sum Finset.univ fun i _ ↦
      (Finset.measurable_sum (Finset.range m) fun j _ ↦
        Finset.measurable_sum (Finset.range m) fun t _ ↦
          ((hσ_entry n i j).mul (hσ_entry n j t)).smul (hf_entry t)).const_smul
        (ratComplex 𝕜 (α[i]))
  have hX₀ : MeasurableSet {p : XX | p.2.2 ∈ finiteRowMatrixSpace 𝕜} :=
    (measurableSet_finiteRowMatrixSpace 𝕜).preimage (measurable_snd.comp measurable_snd)
  have hX₁ : MeasurableSet {p : XX | HasMatrixNormBound 𝕜 (fun i ↦ f i p.1) p.2.1 p.2.2} := by
    have hEq : {p : XX | HasMatrixNormBound 𝕜 (fun i ↦ f i p.1) p.2.1 p.2.2} =
        ⋂ (n : ℕ) (m : ℕ) (α : List (ℚ × ℚ)),
          {p : XX | ∀ j ≥ m, ∀ i : ℕ, p.2.2 n i j = 0}ᶜ ∪
            {p : XX | ‖matrixActionCombo 𝕜 (fun i ↦ f i p.1) p.2.2 n m α‖ ≤
              ((p.2.1 n : ℝ) + 1) * ‖finiteRationalCombo 𝕜 (fun i ↦ f i p.1) α‖} := by
      ext p
      simp only [hasMatrixNormBound_def, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff,
        ← imp_iff_not_or]
    rw [hEq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun α ↦ ?_
    have hcoeff : Measurable (fun p : XX ↦ ((p.2.1 n : ℝ) + 1)) :=
      (measurable_of_countable fun k : ℕ ↦ ((k : ℝ) + 1)).comp (hlam_entry n)
    exact (hvanish n m).compl.union
      (measurableSet_le (hact n m α).norm (hcoeff.mul (hcombo α).norm))
  have hX₂ : MeasurableSet {p : XX | HasMatrixIdemBound 𝕜 (fun i ↦ f i p.1) p.2.1 p.2.2} := by
    have hEq : {p : XX | HasMatrixIdemBound 𝕜 (fun i ↦ f i p.1) p.2.1 p.2.2} =
        ⋂ (n : ℕ) (m : ℕ) (α : List (ℚ × ℚ)),
          {p : XX | ∀ j ≥ m, ∀ i : ℕ, p.2.2 n i j = 0}ᶜ ∪
            {p : XX | ‖matrixActionCombo 𝕜 (fun i ↦ f i p.1) p.2.2 n m α -
                matrixSqActionCombo 𝕜 (fun i ↦ f i p.1) p.2.2 n m α‖ ≤
              casazzaKaltonTheta ((p.2.1 n : ℝ) + 1) (1 / ((n : ℝ) + 1)) *
                ‖finiteRationalCombo 𝕜 (fun i ↦ f i p.1) α‖} := by
      ext p
      simp only [hasMatrixIdemBound_def, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff,
        ← imp_iff_not_or]
    rw [hEq]
    refine MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun α ↦ ?_
    have htheta : Measurable (fun p : XX ↦
        casazzaKaltonTheta ((p.2.1 n : ℝ) + 1) (1 / ((n : ℝ) + 1))) :=
      (measurable_of_countable fun k : ℕ ↦
        casazzaKaltonTheta ((k : ℝ) + 1) (1 / ((n : ℝ) + 1))).comp (hlam_entry n)
    exact (hvanish n m).compl.union
      (measurableSet_le ((hact n m α).sub (hsq n m α)).norm (htheta.mul (hcombo α).norm))
  have hsplit : matrixBaseSetC 𝕜 f =
      {p : XX | p.2.2 ∈ finiteRowMatrixSpace 𝕜} ∩
        {p : XX | HasMatrixNormBound 𝕜 (fun i ↦ f i p.1) p.2.1 p.2.2} ∩
        {p : XX | HasMatrixIdemBound 𝕜 (fun i ↦ f i p.1) p.2.1 p.2.2} := by
    ext p; dsimp only [matrixBaseSetC]; simp only [mem_inter_iff]; exact and_assoc.symm
  rw [hsplit]
  exact (hX₀.inter hX₁).inter hX₂

private def approxStepC (𝕜 : Type*) [RCLike 𝕜]
    (f : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜)) (r : ℕ) :
    Set (((ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) × (ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜)) × C(ℕ → Bool, 𝕜)) ×
      (ℕ → Bool)) :=
  ⋂ n : ℕ, ⋃ i : ℕ,
    {q | q.2 n = false} ∪
      ⋃ m : ℕ,
        (⋂ (j : ℕ) (_ : m ≤ j) (k : ℕ), {q | q.1.1.2.2 n k j = 0}) ∩
        {q | ‖q.1.2 - f i q.1.1.1‖ ≤
          (1 / ((r : ℝ) + 1)) * (1 / (12 * ((q.1.1.2.1 n : ℝ) + 1)))} ∩
        {q | ‖f i q.1.1.1 - ∑ j ∈ Finset.range m, q.1.1.2.2 n i j • f j q.1.1.1‖ <
          1 / (4 * ((r : ℝ) + 1))}

private lemma measurableSet_approxStepC
    {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [MeasurableSpace C(ℕ → Bool, 𝕜)] [BorelSpace C(ℕ → Bool, 𝕜)]
    [MeasurableSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜))]
    {f : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜)}
    (hf : ∀ i, Measurable (f i)) (r : ℕ) :
    MeasurableSet (approxStepC 𝕜 f r) := by
  have _ : SecondCountableTopology 𝕜 := secondCountableTopology_of_rclike 𝕜
  have _ : SecondCountableTopology C(ℕ → Bool, 𝕜) := secondCountableTopology_continuousMap_cantor 𝕜
  let Q := ((ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) × (ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜)) × C(ℕ → Bool, 𝕜)) ×
    (ℕ → Bool)
  have hσ_entry : ∀ n i j : ℕ, Measurable (fun q : Q ↦ q.1.1.2.2 n i j) := fun n i j ↦
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply n).comp
        ((measurable_snd.comp measurable_snd).comp (measurable_fst.comp measurable_fst))))
  have hlam_entry : ∀ n : ℕ, Measurable (fun q : Q ↦ q.1.1.2.1 n) := fun n ↦
    (measurable_pi_apply n).comp
      ((measurable_fst.comp measurable_snd).comp (measurable_fst.comp measurable_fst))
  have hf_entry : ∀ j : ℕ, Measurable (fun q : Q ↦ f j q.1.1.1) := fun j ↦
    (hf j).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun i ↦ ?_
  have hA_bit : MeasurableSet {q : Q | q.2 n = false} :=
    (measurableSet_singleton false).preimage ((measurable_pi_apply n).comp measurable_snd)
  refine hA_bit.union (MeasurableSet.iUnion fun m ↦ ?_)
  have hvanish : MeasurableSet (⋂ (j : ℕ) (_ : m ≤ j) (k : ℕ), {q : Q | q.1.1.2.2 n k j = 0}) :=
    MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun k ↦
      hσ_entry n k j (measurableSet_singleton 0)
  have hrad : Measurable (fun q : Q ↦
      (1 / ((r : ℝ) + 1)) * (1 / (12 * ((q.1.1.2.1 n : ℝ) + 1)))) :=
    (measurable_of_countable fun l : ℕ ↦
      (1 / ((r : ℝ) + 1)) * (1 / (12 * ((l : ℝ) + 1)))).comp (hlam_entry n)
  have hnear : MeasurableSet {q : Q | ‖q.1.2 - f i q.1.1.1‖ ≤
      (1 / ((r : ℝ) + 1)) * (1 / (12 * ((q.1.1.2.1 n : ℝ) + 1)))} :=
    measurableSet_le ((measurable_snd.comp measurable_fst).sub (hf_entry i)).norm hrad
  have hsum : Measurable (fun q : Q ↦ ∑ j ∈ Finset.range m, q.1.1.2.2 n i j • f j q.1.1.1) :=
    Finset.measurable_sum (Finset.range m) fun j _ ↦ (hσ_entry n i j).smul (hf_entry j)
  have hfix : MeasurableSet {q : Q | ‖f i q.1.1.1 -
      ∑ j ∈ Finset.range m, q.1.1.2.2 n i j • f j q.1.1.1‖ < 1 / (4 * ((r : ℝ) + 1))} :=
    measurableSet_lt ((hf_entry i).sub hsum).norm measurable_const
  exact (hvanish.inter hnear).inter hfix

private lemma hasFilterPiProperty_iff_exists_matrixBaseSetC
    {𝕜 : Type*} [RCLike 𝕜] {F : Filter ℕ} (hF : F ≤ Filter.cofinite)
    {f : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜)}
    (hf_dense : ∀ X : ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜),
      (X : Set C(ℕ → Bool, 𝕜)) = closure (range fun i ↦ f i X))
    (X : ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) :
    HasFilterPiProperty 𝕜 F X ↔
      ∃ (lam : ℕ → ℕ) (σ : ℕ → ℕ → ℕ → 𝕜),
        (X, lam, σ) ∈ matrixBaseSetC 𝕜 f ∧
        ∀ y ∈ (X : Set C(ℕ → Bool, 𝕜)), ‖y‖ ≤ 1 → ∀ r : ℕ, ∃ S ∈ F, ∀ n ∈ S, ∃ (i m : ℕ),
          (∀ j ≥ m, ∀ k : ℕ, σ n k j = 0) ∧
          ‖y - f i X‖ ≤ (1 / ((r : ℝ) + 1)) * (1 / (12 * ((lam n : ℝ) + 1))) ∧
          ‖f i X - ∑ j ∈ Finset.range m, σ n i j • f j X‖ < 1 / (4 * ((r : ℝ) + 1)) := by
  have _ : CompleteSpace X := X.isClosed.completeSpace_coe
  have hf_mem : ∀ i : ℕ, f i X ∈ X := fun i ↦ by
    rw [← SetLike.mem_coe, hf_dense X]
    exact subset_closure ⟨i, rfl⟩
  let x : ℕ → X := fun i ↦ ⟨f i X, hf_mem i⟩
  have hx_dense : DenseRange x := by
    rw [Metric.denseRange_iff]
    intro y ε hε
    have hy : (y : C(ℕ → Bool, 𝕜)) ∈ closure (range fun i ↦ f i X) := by
      rw [← hf_dense X]; exact y.2
    obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.mp hy ε hε
    exact ⟨i, by simpa [x, Subtype.dist_eq] using hi⟩
  rw [hasFilterPiProperty_iff_exists_matrix_witness hF hx_dense]
  refine exists₂_congr fun lam σ ↦ ?_
  have hnorm_iff : HasMatrixNormBound 𝕜 x lam σ ↔
      HasMatrixNormBound 𝕜 (fun i ↦ f i X) lam σ := by
    refine forall₃_congr fun n m α ↦ imp_congr_right fun _ ↦ ?_
    have hlhs : ‖matrixActionCombo 𝕜 x σ n m α‖ =
        ‖matrixActionCombo 𝕜 (fun i ↦ f i X) σ n m α‖ := by
      rw [← ClosedSubmodule.norm_coe]; congr 1
      rw [matrixActionCombo_def, matrixActionCombo_def]
      push_cast; rfl
    have hrhs : ‖finiteRationalCombo 𝕜 x α‖ = ‖finiteRationalCombo 𝕜 (fun i ↦ f i X) α‖ := by
      rw [← ClosedSubmodule.norm_coe]; congr 1
      rw [finiteRationalCombo_def, finiteRationalCombo_def]
      push_cast; rfl
    rw [hlhs, hrhs]
  have hidem_iff : HasMatrixIdemBound 𝕜 x lam σ ↔
      HasMatrixIdemBound 𝕜 (fun i ↦ f i X) lam σ := by
    refine forall₃_congr fun n m α ↦ imp_congr_right fun _ ↦ ?_
    have hlhs : ‖matrixActionCombo 𝕜 x σ n m α - matrixSqActionCombo 𝕜 x σ n m α‖ =
        ‖matrixActionCombo 𝕜 (fun i ↦ f i X) σ n m α -
          matrixSqActionCombo 𝕜 (fun i ↦ f i X) σ n m α‖ := by
      rw [← ClosedSubmodule.norm_coe]; congr 1
      rw [matrixActionCombo_def, matrixSqActionCombo_def,
        matrixActionCombo_def, matrixSqActionCombo_def]
      push_cast; rfl
    have hrhs : ‖finiteRationalCombo 𝕜 x α‖ = ‖finiteRationalCombo 𝕜 (fun i ↦ f i X) α‖ := by
      rw [← ClosedSubmodule.norm_coe]; congr 1
      rw [finiteRationalCombo_def, finiteRationalCombo_def]
      push_cast; rfl
    rw [hlhs, hrhs]
  have happrox_iff : HasMatrixApproxProperty 𝕜 x F lam σ ↔
      ∀ y ∈ (X : Set C(ℕ → Bool, 𝕜)), ‖y‖ ≤ 1 → ∀ r : ℕ, ∃ S ∈ F, ∀ n ∈ S, ∃ (i m : ℕ),
        (∀ j ≥ m, ∀ k : ℕ, σ n k j = 0) ∧
        ‖y - f i X‖ ≤ (1 / ((r : ℝ) + 1)) * (1 / (12 * ((lam n : ℝ) + 1))) ∧
        ‖f i X - ∑ j ∈ Finset.range m, σ n i j • f j X‖ < 1 / (4 * ((r : ℝ) + 1)) := by
    rw [hasMatrixApproxProperty_def]
    refine ⟨fun h y hyX hy1 r ↦ ?_, fun h y hy1 r ↦ ?_⟩
    · obtain ⟨S, hSF, hS⟩ := h ⟨y, hyX⟩ hy1 r
      refine ⟨S, hSF, fun n hnS ↦ ?_⟩
      obtain ⟨i, m, hm, h1, h2⟩ := hS n hnS
      exact ⟨i, m, hm, by simpa [x, ← ClosedSubmodule.norm_coe] using h1,
        by simpa [x, ← ClosedSubmodule.norm_coe] using h2⟩
    · obtain ⟨S, hSF, hS⟩ := h y.1 y.2 hy1 r
      refine ⟨S, hSF, fun n hnS ↦ ?_⟩
      obtain ⟨i, m, hm, h1, h2⟩ := hS n hnS
      exact ⟨i, m, hm, by simpa [x, ← ClosedSubmodule.norm_coe] using h1,
        by simpa [x, ← ClosedSubmodule.norm_coe] using h2⟩
  simp only [matrixBaseSetC, mem_ofPred_eq, and_assoc, hnorm_iff, hidem_iff, happrox_iff]

/-- **Theorem C (`\label{Th:C}`, lines 180–182 and 684–736)**: the class
$\mathsf{SB}_{\mathrm{Filter}\text{-}\pi}$ of all separable Banach spaces in $\mathsf{SB}$
admitting an $\mathcal{F}$-$\pi$-basis for some free filter $\mathcal{F}$ on $\mathbb{N}$
belongs to $\boldsymbol{\Sigma}^1_3$ with respect to every admissible Polish topology $\tau$ on
$\mathrm{ClosedSubmodule}\;\mathbb{K}\;C(\mathbb{N} \to \mathrm{Bool}, \mathbb{K})$. -/
theorem isProjectiveSigma_three_someFilterPiSet {𝕜 : Type*} [RCLike 𝕜]
    (τ : TopologicalSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)))
    (hτ : IsAdmissibleTopology 𝕜 C(ℕ → Bool, 𝕜) τ) :
    @IsProjectiveSigma 3 (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) τ (someFilterPiSet 𝕜) := by
  classical
  let SB := ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)
  let _ : TopologicalSpace SB := τ
  have _ : PolishSpace SB := hτ.polishSpace
  have _ : SecondCountableTopology SB := hτ.polishSpace.toSecondCountableTopology
  let _ : MeasurableSpace SB := @borel SB τ
  have _ : BorelSpace SB := ⟨rfl⟩
  have _ : SecondCountableTopology 𝕜 := secondCountableTopology_of_rclike 𝕜
  have _ : PolishSpace 𝕜 := inferInstance
  let _ : MeasurableSpace 𝕜 := borel 𝕜
  have _ : BorelSpace 𝕜 := ⟨rfl⟩
  have _ : SecondCountableTopology C(ℕ → Bool, 𝕜) := secondCountableTopology_continuousMap_cantor 𝕜
  have _ : PolishSpace C(ℕ → Bool, 𝕜) := inferInstance
  let _ : MeasurableSpace C(ℕ → Bool, 𝕜) := borel C(ℕ → Bool, 𝕜)
  have _ : BorelSpace C(ℕ → Bool, 𝕜) := ⟨rfl⟩
  obtain ⟨τCode, _, hCode_pol, hCode_borel⟩ := exists_polishTopology_codeSpace
  let _ : TopologicalSpace CodeSpace := τCode
  have _ : PolishSpace CodeSpace := hCode_pol
  have _ : SecondCountableTopology CodeSpace := hCode_pol.toSecondCountableTopology
  let _ : MeasurableSpace CodeSpace := @borel CodeSpace τCode
  have _ : BorelSpace CodeSpace := ⟨rfl⟩
  have hCodeMem_meas :
      @MeasurableSet (CodeSpace × ((ℕ → Bool) × (ℕ → ℕ)))
        (@Prod.instMeasurableSpace CodeSpace ((ℕ → Bool) × (ℕ → ℕ)) (@borel CodeSpace τCode)
          Prod.instMeasurableSpace) codeMemRel := by
    have hm := measurableSet_codeMemRel τCode hCode_borel
    have hprod :
        (Prod.instMeasurableSpace : MeasurableSpace ((ℕ → Bool) × (ℕ → ℕ))) =
          borel ((ℕ → Bool) × (ℕ → ℕ)) :=
      @BorelSpace.measurable_eq ((ℕ → Bool) × (ℕ → ℕ)) _ _ inferInstance
    rwa [hprod]
  have hAF_pi2 : IsProjectivePi 2 analyticFreeFilterCodeSet :=
    isProjectivePi_two_analyticFreeFilterCodeSet τCode hCode_borel
  obtain ⟨f, hf_effros, hf_dense, -⟩ :=
    exists_measurable_dense_linearIndependent_selections_cantor (𝕜 := 𝕜)
  have hf_meas : ∀ i : ℕ, Measurable (f i) := fun i ↦ by
    have h : @Measurable _ _ (ClosedSubmodule.effrosMeasurableSpace 𝕜 C(ℕ → Bool, 𝕜)) _ (f i) :=
      hf_effros i
    rwa [← hτ.borel_eq_effrosMeasurableSpace] at h
  let XX := SB × (ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜)
  let YY := XX × CodeSpace
  have _ : SecondCountableTopology XX := inferInstance
  have _ : BorelSpace XX := inferInstance
  have _ : SecondCountableTopology YY := inferInstance
  have _ : BorelSpace YY := inferInstance
  let Y₁₂ : Set YY := Prod.fst ⁻¹' matrixBaseSetC 𝕜 f
  have hY₁₂_pi2 : IsProjectivePi 2 Y₁₂ :=
    (((measurableSet_matrixBaseSetC hf_meas).preimage measurable_fst).isProjectiveDelta 2).2
  let Ur : ℕ → Set ((YY × C(ℕ → Bool, 𝕜)) × (ℕ → Bool)) := fun r ↦
    {z | ∃ b : ℕ → ℕ, (z.1.1.2, (z.2, b)) ∈ codeMemRel} ∩
      ((fun z : (YY × C(ℕ → Bool, 𝕜)) × (ℕ → Bool) ↦ ((z.1.1.1, z.1.2), z.2)) ⁻¹'
        approxStepC 𝕜 f r)
  have hUr_sigma : ∀ r : ℕ, IsProjectiveSigma 1 (Ur r) := fun r ↦ by
    have h1_base : MeasurableSet
        {w : ((YY × C(ℕ → Bool, 𝕜)) × (ℕ → Bool)) × (ℕ → ℕ) |
          (w.1.1.1.2, (w.1.2, w.2)) ∈ codeMemRel} :=
      hCodeMem_meas.preimage
        ((measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have h1 : IsProjectiveSigma 1
        {z : (YY × C(ℕ → Bool, 𝕜)) × (ℕ → Bool) |
          ∃ b : ℕ → ℕ, (z.1.1.2, (z.2, b)) ∈ codeMemRel} :=
      setOf_exists_of_polish_type0 (h1_base.isProjectiveDelta_one).1
    have h2 : IsProjectiveSigma 1
        ((fun z : (YY × C(ℕ → Bool, 𝕜)) × (ℕ → Bool) ↦ ((z.1.1.1, z.1.2), z.2)) ⁻¹'
          approxStepC 𝕜 f r) :=
      (((measurableSet_approxStepC hf_meas r).preimage
        (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).isProjectiveDelta_one).1
    exact h1.inter h2
  let U : Set (YY × C(ℕ → Bool, 𝕜)) :=
    ⋂ r : ℕ, {z : YY × C(ℕ → Bool, 𝕜) | ∃ A : ℕ → Bool, (z, A) ∈ Ur r}
  have hU_sigma : IsProjectiveSigma 1 U :=
    IsProjectiveSigma.iInter_nat fun r ↦ setOf_exists_of_polish_type0 (hUr_sigma r)
  let guardSet : Set (YY × C(ℕ → Bool, 𝕜)) :=
    (⋂ k : ℕ, ⋃ i : ℕ, {z : YY × C(ℕ → Bool, 𝕜) | ‖z.2 - f i z.1.1.1‖ < 1 / ((k : ℝ) + 1)}) ∩
      {z : YY × C(ℕ → Bool, 𝕜) | ‖z.2‖ ≤ 1}
  have hguard_meas : MeasurableSet guardSet := by
    refine (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun i ↦ ?_).inter
      (measurableSet_le measurable_snd.norm measurable_const)
    have hdiff : Measurable (fun z : YY × C(ℕ → Bool, 𝕜) ↦ z.2 - f i z.1.1.1) :=
      measurable_snd.sub
        ((hf_meas i).comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
    exact measurableSet_lt hdiff.norm measurable_const
  let Y₃ : Set YY := {q : YY | ∀ y : C(ℕ → Bool, 𝕜), (q, y) ∈ guardSetᶜ ∪ U}
  have hY₃_pi2 : IsProjectivePi 2 Y₃ := by
    have hunion : IsProjectivePi 2 (guardSetᶜ ∪ U) :=
      ((hguard_meas.compl.isProjectiveDelta_one).1.union hU_sigma).isProjectivePi_succ le_rfl
    exact hunion.setOf_forall_of_polish
  let C_all : Set YY := Y₁₂ ∩ Y₃ ∩ {q : YY | q.2 ∈ analyticFreeFilterCodeSet}
  have hC_sigma3 : IsProjectiveSigma 3 C_all :=
    ((hY₁₂_pi2.inter hY₃_pi2).inter (hAF_pi2.preimage continuous_snd)).isProjectiveSigma_succ
      (by norm_num)
  let W := ((ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜)) × CodeSpace
  have _ : PolishSpace W := inferInstance
  let eAssoc : SB × W ≃ₜ YY :=
    (Homeomorph.prodAssoc SB ((ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜)) CodeSpace).symm
  have heAssoc_sigma3 : IsProjectiveSigma 3 (eAssoc ⁻¹' C_all) :=
    hC_sigma3.preimage eAssoc.continuous
  have hEq : someFilterPiSet 𝕜 = {X : SB | ∃ w : W, (X, w) ∈ eAssoc ⁻¹' C_all} := by
    ext X
    rw [mem_someFilterPiSet_iff_exists_isFree_isAnalytic]
    simp only [mem_ofPred_eq, mem_preimage, C_all, mem_inter_iff, Y₁₂, Y₃, U, Ur, codeMemRel,
      approxStepC, guardSet, mem_union, mem_compl_iff, mem_iInter, mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨F, hF_free, hF_an, hHas⟩
      obtain ⟨D₀, hD₀_closed, hF_eq⟩ :=
        Descriptive.isProjectiveSigma_one_iff_setOf_exists.mp
          (F.isAnalytic_iff_isProjectiveSigma_one.mp hF_an)
      let D : CodeSpace := ⟨⟨D₀, hD₀_closed⟩⟩
      have hD_af : D ∈ analyticFreeFilterCodeSet :=
        (mem_analyticFreeFilterCodeSet_iff_exists_filter D).mpr ⟨F, hF_free, hF_an, hF_eq⟩
      obtain ⟨lam, σ, hbase, happrox⟩ :=
        (hasFilterPiProperty_iff_exists_matrixBaseSetC hF_free.le_cofinite hf_dense X).mp hHas
      refine ⟨⟨⟨lam, σ⟩, D⟩, ⟨hbase, fun y ↦ ?_⟩, hD_af⟩
      by_cases hy_guard :
          (∀ k : ℕ, ∃ i : ℕ, ‖y - f i X‖ < 1 / ((k : ℝ) + 1)) ∧ ‖y‖ ≤ 1
      · right
        have hyX : y ∈ (X : Set C(ℕ → Bool, 𝕜)) := by
          rw [hf_dense X, Metric.mem_closure_range_iff]
          intro ε hε
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
          obtain ⟨i, hi⟩ := hy_guard.1 k
          exact ⟨i, by rw [dist_eq_norm]; exact hi.trans hk⟩
        intro r
        obtain ⟨S, hSF, hS⟩ := happrox y hyX hy_guard.2 r
        let A : ℕ → Bool := fun n ↦ decide (n ∈ S)
        have hA_cantor : A ∈ F.cantorSet := by
          change {n : ℕ | decide (n ∈ S) = true} ∈ F
          simpa using hSF
        rw [hF_eq] at hA_cantor
        obtain ⟨b, hb⟩ := hA_cantor
        refine ⟨A, ⟨b, hb⟩, fun n ↦ ?_⟩
        by_cases hnS : n ∈ S
        · obtain ⟨i, m, hm, h1, h2⟩ := hS n hnS
          exact ⟨i, Or.inr ⟨m, ⟨hm, h1⟩, h2⟩⟩
        · exact ⟨0, Or.inl (by change decide (n ∈ S) = false; simp [hnS])⟩
      · exact Or.inl hy_guard
    · rintro ⟨⟨⟨lam, σ⟩, D⟩, ⟨hbase, hstep⟩, hD_af⟩
      obtain ⟨F, hF_free, hF_an, hF_eq⟩ :=
        (mem_analyticFreeFilterCodeSet_iff_exists_filter D).mp hD_af
      refine ⟨F, hF_free, hF_an,
        (hasFilterPiProperty_iff_exists_matrixBaseSetC hF_free.le_cofinite hf_dense X).mpr
          ⟨lam, σ, hbase, fun y hyX hy1 r ↦ ?_⟩⟩
      have hy_guard :
          (∀ k : ℕ, ∃ i : ℕ, ‖y - f i X‖ < 1 / ((k : ℝ) + 1)) ∧ ‖y‖ ≤ 1 := by
        refine ⟨fun k ↦ ?_, hy1⟩
        rw [hf_dense X, Metric.mem_closure_range_iff] at hyX
        obtain ⟨i, hi⟩ := hyX (1 / ((k : ℝ) + 1)) (by positivity)
        rw [dist_eq_norm] at hi
        exact ⟨i, hi⟩
      obtain ⟨A, ⟨b, hb⟩, hA⟩ := (hstep y).resolve_left (not_not.mpr hy_guard) r
      have hA_F : {n : ℕ | A n = true} ∈ F := by
        change A ∈ F.cantorSet
        rw [hF_eq]
        exact ⟨b, hb⟩
      refine ⟨{n : ℕ | A n = true}, hA_F, fun n hn ↦ ?_⟩
      obtain ⟨i, hcase⟩ := hA n
      rcases hcase with hfalse | ⟨m, ⟨hm, h1⟩, h2⟩
      · change A n = false at hfalse
        change A n = true at hn
        rw [hn] at hfalse
        cases hfalse
      · exact ⟨i, m, hm, h1, h2⟩
  rw [hEq]
  exact heAssoc_sigma3.setOf_exists_of_polish

end MainTheorem

end Papers.arxiv_2508_21242
