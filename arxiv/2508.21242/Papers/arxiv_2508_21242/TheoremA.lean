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
public import PaperLib.Order.Filter.Analytic
public import PaperLib.SetTheory.Descriptive.ProjectiveHierarchy
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Order.Filter.CountablyGenerated
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Projective Complexity of $\mathsf{SB}_{\mathcal{F}\text{-}\pi}$ (Theorem A)

This module formalizes Theorem A (`\label{Th:A}`, lines 164–169 and 553–634) of Tomasz Kania and
Jarosław Swaczyna, *"The $\pi$-property of a Banach space along a filter"*, `arXiv:2508.21242v1`:

1. **The class $\mathsf{SB}_{\mathcal{F}\text{-}\pi}$ (`filterPiSet`)**: the subset of closed
   subspaces $X \in \mathrm{ClosedSubmodule}\;\mathbb{K}\;C(\mathbb{N} \to \mathrm{Bool},
   \mathbb{K})$ possessing the $\mathcal{F}$-$\pi$-property (`HasFilterPiProperty 𝕜 F X`).
2. **Projective complexity for $\boldsymbol{\Sigma}^1_s$ and analytic filters
   (`isProjectiveSigma_filterPiSet_of_isProjectiveSigma`,
   `isProjectiveSigma_three_filterPiSet_of_isAnalytic`)**: whenever $\mathcal{F}$ is a filter on
   $\mathbb{N}$ containing the Fréchet filter (`F ≤ Filter.cofinite`) whose Cantor-space code
   `F.cantorSet` lies in $\boldsymbol{\Sigma}^1_s(\mathbb{N} \to \mathrm{Bool})$ ($s \ge 1$), the
   set $\mathsf{SB}_{\mathcal{F}\text{-}\pi}$ belongs to $\boldsymbol{\Sigma}^1_{s+2}$ with
   respect to every admissible Polish topology $\tau$ on
   $\mathrm{ClosedSubmodule}\;\mathbb{K}\;C(\mathbb{N} \to \mathrm{Bool}, \mathbb{K})$. In
   particular, if $\mathcal{F}$ is analytic (`F.IsAnalytic`), then
   $\mathsf{SB}_{\mathcal{F}\text{-}\pi}$ is $\boldsymbol{\Sigma}^1_3$.
3. **Projective complexity for countably generated filters
   (`isProjectiveSigma_two_filterPiSet_of_isCountablyGenerated`)**: whenever $\mathcal{F}$ is
   countably generated (`F.IsCountablyGenerated`), replacing the existential quantification over
   $A \in \mathcal{F}$ in Lemma 3.1 by countable quantification over a generating sequence lowers
   the complexity bound of $\mathsf{SB}_{\mathcal{F}\text{-}\pi}$ to $\boldsymbol{\Sigma}^1_2$.

## Main declarations

- `Papers.arxiv_2508_21242.filterPiSet`, `Papers.arxiv_2508_21242.filterPiSet_def`,
  `Papers.arxiv_2508_21242.mem_filterPiSet_iff`: the set $\mathsf{SB}_{\mathcal{F}\text{-}\pi}$
  of closed subspaces of $C(\mathbb{N} \to \mathrm{Bool}, \mathbb{K})$ with the
  $\mathcal{F}$-$\pi$-property.
- `Papers.arxiv_2508_21242.isProjectiveSigma_filterPiSet_of_isProjectiveSigma`:
  $\boldsymbol{\Sigma}^1_{s+2}$ complexity of $\mathsf{SB}_{\mathcal{F}\text{-}\pi}$ when
  `F.cantorSet` is $\boldsymbol{\Sigma}^1_s$ ($1 \le s$).
- `Papers.arxiv_2508_21242.isProjectiveSigma_three_filterPiSet_of_isAnalytic`:
  $\boldsymbol{\Sigma}^1_3$ complexity of $\mathsf{SB}_{\mathcal{F}\text{-}\pi}$ for analytic
  filters $\mathcal{F}$.
- `Papers.arxiv_2508_21242.isProjectiveSigma_two_filterPiSet_of_isCountablyGenerated`:
  $\boldsymbol{\Sigma}^1_2$ complexity of $\mathsf{SB}_{\mathcal{F}\text{-}\pi}$ for countably
  generated filters $\mathcal{F}$.

## Source correspondence

- `Filter_pi_bases.tex`, Theorem A (`\label{Th:A}`, lines 164–169 and 553–634):
  `filterPiSet`, `isProjectiveSigma_filterPiSet_of_isProjectiveSigma`,
  `isProjectiveSigma_three_filterPiSet_of_isAnalytic`,
  `isProjectiveSigma_two_filterPiSet_of_isCountablyGenerated`.

## Formalization Notes

In `arXiv:2508.21242v1`, the proof of Theorem A (line 599) remarks that membership in
$\mathbb{W}_r$ for a fixed $r \in \mathbb{N}$ implies $x \in X$; this holds only after taking the
intersection over all $r \in \mathbb{N}$ using properness of $\mathcal{F}$. The formalization
enforces $x \in X \cap B_{C(\Delta)}$ explicitly via `ballDenseGuardSet`.
-/

public section

open Filter Set TopologicalSpace MeasureTheory Descriptive
open scoped Topology

namespace Papers.arxiv_2508_21242

/-! ### Definition of $\mathsf{SB}_{\mathcal{F}\text{-}\pi}$ -/

/-- The subset $\mathsf{SB}_{\mathcal{F}\text{-}\pi} \subseteq
\mathrm{ClosedSubmodule}\;\mathbb{K}\;C(\mathbb{N} \to \mathrm{Bool}, \mathbb{K})$ consisting of
closed subspaces of $C(\Delta, \mathbb{K})$ that enjoy the $\mathcal{F}$-$\pi$-property. -/
@[expose] def filterPiSet (𝕜 : Type*) [RCLike 𝕜] (F : Filter ℕ) :
    Set (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) :=
  {X : ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) | HasFilterPiProperty 𝕜 F X}

/-- Definitional unfolding of `filterPiSet`. -/
lemma filterPiSet_def (𝕜 : Type*) [RCLike 𝕜] (F : Filter ℕ) :
    filterPiSet 𝕜 F = {X : ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) | HasFilterPiProperty 𝕜 F X} := rfl

/-- Membership characterization for `filterPiSet`. -/
@[simp, grind =]
lemma mem_filterPiSet_iff {𝕜 : Type*} [RCLike 𝕜] {F : Filter ℕ}
    {X : ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)} :
    X ∈ filterPiSet 𝕜 F ↔ HasFilterPiProperty 𝕜 F X := Iff.rfl

/-! ### Universe-polymorphic Polish quantifier helpers -/

section PolishQuantifiers

universe u

private theorem setOf_exists_of_polish_type0
    {X : Type u} [TopologicalSpace X] {P : Type} [TopologicalSpace P] [PolishSpace P]
    {n : ℕ} {B : Set (X × P)} (hB : IsProjectiveSigma n B) :
    IsProjectiveSigma n {x : X | ∃ y : P, (x, y) ∈ B} := by
  have _ : PolishSpace (ULift.{u} P) := Homeomorph.ulift.isClosedEmbedding.polishSpace
  let e : X × ULift.{u} P ≃ₜ X × P := (Homeomorph.refl X).prodCongr Homeomorph.ulift
  have heq : {x : X | ∃ y : P, (x, y) ∈ B} =
      {x : X | ∃ y : ULift.{u} P, (x, y) ∈ e ⁻¹' B} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y⟩, hy⟩, fun ⟨⟨y⟩, hy⟩ ↦ ⟨y, hy⟩⟩
  rw [heq]
  exact (hB.preimage e.continuous).setOf_exists_of_polish

private theorem setOf_forall_of_polish_type0
    {X : Type u} [TopologicalSpace X] {P : Type} [TopologicalSpace P] [PolishSpace P]
    {n : ℕ} {B : Set (X × P)} (hB : IsProjectivePi n B) :
    IsProjectivePi n {x : X | ∀ y : P, (x, y) ∈ B} := by
  rw [isProjectivePi_iff]
  have hcompl : {x : X | ∀ y : P, (x, y) ∈ B}ᶜ = {x : X | ∃ y : P, (x, y) ∈ Bᶜ} := by ext x; simp
  rw [hcompl]
  exact setOf_exists_of_polish_type0 hB

end PolishQuantifiers

/-! ### Borel definability of matrix bounds and unit-ball membership -/

section BorelSets

private def matrixWitnessBaseSet (𝕜 : Type*) [RCLike 𝕜]
    (f : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜)) :
    Set (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) × (ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜)) :=
  {p | p.2.2 ∈ finiteRowMatrixSpace 𝕜 ∧
    HasMatrixNormBound 𝕜 (fun i ↦ f i p.1) p.2.1 p.2.2 ∧
    HasMatrixIdemBound 𝕜 (fun i ↦ f i p.1) p.2.1 p.2.2}

private lemma measurableSet_matrixWitnessBaseSet
    {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [MeasurableSpace C(ℕ → Bool, 𝕜)] [BorelSpace C(ℕ → Bool, 𝕜)]
    [MeasurableSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜))]
    {f : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜)}
    (hf : ∀ i, Measurable (f i)) :
    MeasurableSet (matrixWitnessBaseSet 𝕜 f) := by
  have _ : SecondCountableTopology 𝕜 := secondCountableTopology_of_rclike 𝕜
  have _ : SecondCountableTopology C(ℕ → Bool, 𝕜) := secondCountableTopology_continuousMap_cantor 𝕜
  let XX := ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) × (ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜)
  have hσ_entry : ∀ n i j : ℕ, Measurable (fun p : XX ↦ p.2.2 n i j) := fun n i j ↦ by
    have h1 : Measurable (fun σ : ℕ → ℕ → ℕ → 𝕜 ↦ σ n i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_pi_apply n))
    exact h1.comp (measurable_snd.comp measurable_snd)
  have hlam_entry : ∀ n : ℕ, Measurable (fun p : XX ↦ p.2.1 n) := fun n ↦
    (measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)
  have hf_entry : ∀ j : ℕ, Measurable (fun p : XX ↦ f j p.1) := fun j ↦
    (hf j).comp measurable_fst
  have hvanish : ∀ n m : ℕ, MeasurableSet {p : XX | ∀ j ≥ m, ∀ i : ℕ, p.2.2 n i j = 0} := by
    intro n m
    have hEq : {p : XX | ∀ j ≥ m, ∀ i : ℕ, p.2.2 n i j = 0} =
        ⋂ (j : ℕ) (_ : m ≤ j) (i : ℕ), (fun p : XX ↦ p.2.2 n i j) ⁻¹' {0} := by
      ext p
      simp
    rw [hEq]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun i ↦
      hσ_entry n i j (measurableSet_singleton 0)
  have hcombo : ∀ α : List (ℚ × ℚ),
      Measurable (fun p : XX ↦ finiteRationalCombo 𝕜 (fun i ↦ f i p.1) α) := fun α ↦
    Finset.measurable_sum Finset.univ fun i _ ↦ (hf_entry i).const_smul (ratComplex 𝕜 (α[i]))
  have hact : ∀ (n m : ℕ) (α : List (ℚ × ℚ)),
      Measurable (fun p : XX ↦ matrixActionCombo 𝕜 (fun i ↦ f i p.1) p.2.2 n m α) := by
    intro n m α
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hsum : Measurable (fun p : XX ↦ ∑ j ∈ Finset.range m, p.2.2 n i j • f j p.1) :=
      Finset.measurable_sum (Finset.range m) fun j _ ↦ (hσ_entry n i j).smul (hf_entry j)
    exact hsum.const_smul (ratComplex 𝕜 (α[i]))
  have hsq : ∀ (n m : ℕ) (α : List (ℚ × ℚ)),
      Measurable (fun p : XX ↦ matrixSqActionCombo 𝕜 (fun i ↦ f i p.1) p.2.2 n m α) := by
    intro n m α
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hsum : Measurable (fun p : XX ↦
        ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range m, (p.2.2 n i j * p.2.2 n j t) • f t p.1) :=
      Finset.measurable_sum (Finset.range m) fun j _ ↦
        Finset.measurable_sum (Finset.range m) fun t _ ↦
          ((hσ_entry n i j).mul (hσ_entry n j t)).smul (hf_entry t)
    exact hsum.const_smul (ratComplex 𝕜 (α[i]))
  have hX₀ : MeasurableSet {p : XX | p.2.2 ∈ finiteRowMatrixSpace 𝕜} :=
    (measurableSet_finiteRowMatrixSpace 𝕜).preimage (measurable_snd.comp measurable_snd)
  have hX₁ : MeasurableSet {p : XX | HasMatrixNormBound 𝕜 (fun i ↦ f i p.1) p.2.1 p.2.2} := by
    have hEq : {p : XX | HasMatrixNormBound 𝕜 (fun i ↦ f i p.1) p.2.1 p.2.2} =
        ⋂ (n : ℕ) (m : ℕ) (α : List (ℚ × ℚ)),
          {p : XX | ∀ j ≥ m, ∀ i : ℕ, p.2.2 n i j = 0}ᶜ ∪
            {p : XX | ‖matrixActionCombo 𝕜 (fun i ↦ f i p.1) p.2.2 n m α‖ ≤
              ((p.2.1 n : ℝ) + 1) * ‖finiteRationalCombo 𝕜 (fun i ↦ f i p.1) α‖} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, ← imp_iff_not_or]
      rfl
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
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, ← imp_iff_not_or]
      rfl
    rw [hEq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun α ↦ ?_
    have htheta : Measurable (fun p : XX ↦
        casazzaKaltonTheta ((p.2.1 n : ℝ) + 1) (1 / ((n : ℝ) + 1))) :=
      (measurable_of_countable fun k : ℕ ↦
        casazzaKaltonTheta ((k : ℝ) + 1) (1 / ((n : ℝ) + 1))).comp (hlam_entry n)
    exact (hvanish n m).compl.union
      (measurableSet_le ((hact n m α).sub (hsq n m α)).norm (htheta.mul (hcombo α).norm))
  have hsplit : matrixWitnessBaseSet 𝕜 f =
      {p : XX | p.2.2 ∈ finiteRowMatrixSpace 𝕜} ∩
        {p : XX | HasMatrixNormBound 𝕜 (fun i ↦ f i p.1) p.2.1 p.2.2} ∩
        {p : XX | HasMatrixIdemBound 𝕜 (fun i ↦ f i p.1) p.2.1 p.2.2} := by
    ext p
    dsimp only [matrixWitnessBaseSet]
    simp only [mem_inter_iff]
    exact and_assoc.symm
  rw [hsplit]
  exact (hX₀.inter hX₁).inter hX₂

private def ballDenseGuardSet (𝕜 : Type*) [RCLike 𝕜]
    (f : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜)) :
    Set ((ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) × (ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜)) × C(ℕ → Bool, 𝕜)) :=
  {z | (∀ k : ℕ, ∃ i : ℕ, ‖z.2 - f i z.1.1‖ < 1 / ((k : ℝ) + 1)) ∧ ‖z.2‖ ≤ 1}

private lemma mem_ballDenseGuardSet_iff {𝕜 : Type*} [RCLike 𝕜]
    {f : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜)}
    (hf_dense : ∀ X : ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜),
      (X : Set C(ℕ → Bool, 𝕜)) = closure (range fun i ↦ f i X))
    (p : ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) × (ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜))
    (y : C(ℕ → Bool, 𝕜)) :
    (p, y) ∈ ballDenseGuardSet 𝕜 f ↔ y ∈ (p.1 : Set C(ℕ → Bool, 𝕜)) ∧ ‖y‖ ≤ 1 := by
  simp only [ballDenseGuardSet, mem_ofPred_eq]
  refine and_congr_left fun _ ↦ ?_
  rw [hf_dense p.1, Metric.mem_closure_range_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h k ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨i, hi⟩ := h k
    refine ⟨i, ?_⟩
    rw [dist_eq_norm]
    exact hi.trans hk
  · obtain ⟨i, hi⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
    rw [dist_eq_norm] at hi
    exact ⟨i, hi⟩

private lemma measurableSet_ballDenseGuardSet
    {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [MeasurableSpace C(ℕ → Bool, 𝕜)] [BorelSpace C(ℕ → Bool, 𝕜)]
    [MeasurableSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜))]
    {f : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜)}
    (hf : ∀ i, Measurable (f i)) :
    MeasurableSet (ballDenseGuardSet 𝕜 f) := by
  let Z := (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) × (ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜)) × C(ℕ → Bool, 𝕜)
  have hEq : ballDenseGuardSet 𝕜 f =
      (⋂ k : ℕ, ⋃ i : ℕ, {z : Z | ‖z.2 - f i z.1.1‖ < 1 / ((k : ℝ) + 1)}) ∩
        {z : Z | ‖z.2‖ ≤ 1} := by
    ext z
    dsimp only [ballDenseGuardSet]
    simp only [mem_inter_iff, mem_iInter, mem_iUnion]
    rfl
  rw [hEq]
  refine (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun i ↦ ?_).inter ?_
  · have hdiff : Measurable (fun z : Z ↦ z.2 - f i z.1.1) :=
      measurable_snd.sub ((hf i).comp (measurable_fst.comp measurable_fst))
    exact measurableSet_lt hdiff.norm measurable_const
  · exact measurableSet_le measurable_snd.norm measurable_const

private def matrixApproxNodeSet (𝕜 : Type*) [RCLike 𝕜]
    (f : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜)) (r n i : ℕ) :
    Set ((ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) × (ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜)) × C(ℕ → Bool, 𝕜)) :=
  ⋃ m : ℕ,
    (⋂ (j : ℕ) (_ : m ≤ j) (k : ℕ), {z | z.1.2.2 n k j = 0}) ∩
    {z | ‖z.2 - f i z.1.1‖ ≤
      (1 / ((r : ℝ) + 1)) * (1 / (12 * ((z.1.2.1 n : ℝ) + 1)))} ∩
    {z | ‖f i z.1.1 - ∑ j ∈ Finset.range m, z.1.2.2 n i j • f j z.1.1‖ <
      1 / (4 * ((r : ℝ) + 1))}

private lemma measurableSet_matrixApproxNodeSet
    {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [MeasurableSpace C(ℕ → Bool, 𝕜)] [BorelSpace C(ℕ → Bool, 𝕜)]
    [MeasurableSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜))]
    {f : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜)}
    (hf : ∀ i, Measurable (f i)) (r n i : ℕ) :
    MeasurableSet (matrixApproxNodeSet 𝕜 f r n i) := by
  have _ : SecondCountableTopology 𝕜 := secondCountableTopology_of_rclike 𝕜
  have _ : SecondCountableTopology C(ℕ → Bool, 𝕜) := secondCountableTopology_continuousMap_cantor 𝕜
  let Z := (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) × (ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜)) × C(ℕ → Bool, 𝕜)
  have hσ_entry : ∀ n' i' j' : ℕ, Measurable (fun z : Z ↦ z.1.2.2 n' i' j') := fun n' i' j' ↦ by
    have h1 : Measurable (fun σ : ℕ → ℕ → ℕ → 𝕜 ↦ σ n' i' j') :=
      (measurable_pi_apply j').comp ((measurable_pi_apply i').comp (measurable_pi_apply n'))
    exact h1.comp ((measurable_snd.comp measurable_snd).comp measurable_fst)
  have hlam_entry : Measurable (fun z : Z ↦ z.1.2.1 n) :=
    (measurable_pi_apply n).comp ((measurable_fst.comp measurable_snd).comp measurable_fst)
  have hf_entry : ∀ j : ℕ, Measurable (fun z : Z ↦ f j z.1.1) := fun j ↦
    (hf j).comp (measurable_fst.comp measurable_fst)
  refine MeasurableSet.iUnion fun m ↦ ?_
  have hvanish : MeasurableSet (⋂ (j : ℕ) (_ : m ≤ j) (k : ℕ), {z : Z | z.1.2.2 n k j = 0}) :=
    MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun k ↦
      hσ_entry n k j (measurableSet_singleton 0)
  have hrad : Measurable (fun z : Z ↦
      (1 / ((r : ℝ) + 1)) * (1 / (12 * ((z.1.2.1 n : ℝ) + 1)))) :=
    (measurable_of_countable fun l : ℕ ↦
      (1 / ((r : ℝ) + 1)) * (1 / (12 * ((l : ℝ) + 1)))).comp hlam_entry
  have hnear : MeasurableSet {z : Z | ‖z.2 - f i z.1.1‖ ≤
      (1 / ((r : ℝ) + 1)) * (1 / (12 * ((z.1.2.1 n : ℝ) + 1)))} :=
    measurableSet_le (measurable_snd.sub (hf_entry i)).norm hrad
  have hsum : Measurable (fun z : Z ↦ ∑ j ∈ Finset.range m, z.1.2.2 n i j • f j z.1.1) :=
    Finset.measurable_sum (Finset.range m) fun j _ ↦ (hσ_entry n i j).smul (hf_entry j)
  have hfix : MeasurableSet {z : Z | ‖f i z.1.1 -
      ∑ j ∈ Finset.range m, z.1.2.2 n i j • f j z.1.1‖ < 1 / (4 * ((r : ℝ) + 1))} :=
    measurableSet_lt ((hf_entry i).sub hsum).norm measurable_const
  exact (hvanish.inter hnear).inter hfix

private def matrixApproxStepSet (𝕜 : Type*) [RCLike 𝕜]
    (f : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜)) (r : ℕ) :
    Set (((ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) × (ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜)) × C(ℕ → Bool, 𝕜)) ×
      (ℕ → Bool)) :=
  ⋂ n : ℕ, ⋃ i : ℕ, {q | q.2 n = false} ∪ Prod.fst ⁻¹' matrixApproxNodeSet 𝕜 f r n i

private lemma measurableSet_matrixApproxStepSet
    {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [MeasurableSpace C(ℕ → Bool, 𝕜)] [BorelSpace C(ℕ → Bool, 𝕜)]
    [MeasurableSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜))]
    {f : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜)}
    (hf : ∀ i, Measurable (f i)) (r : ℕ) :
    MeasurableSet (matrixApproxStepSet 𝕜 f r) := by
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun i ↦ ?_
  have hA_bit : MeasurableSet
      {q : ((ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) × (ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜)) ×
        C(ℕ → Bool, 𝕜)) × (ℕ → Bool) | q.2 n = false} :=
    (measurableSet_singleton false).preimage ((measurable_pi_apply n).comp measurable_snd)
  exact hA_bit.union ((measurableSet_matrixApproxNodeSet hf r n i).preimage measurable_fst)

private lemma coe_finiteRationalCombo (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {X : ClosedSubmodule 𝕜 E} (x : ℕ → X) (α : List (ℚ × ℚ)) :
    (finiteRationalCombo 𝕜 (X := X) x α : E) =
      finiteRationalCombo 𝕜 (fun i ↦ (x i : E)) α := by
  change (∑ i : Fin α.length, ratComplex 𝕜 (α[i]) • x i : X) =
    ∑ i : Fin α.length, ratComplex 𝕜 (α[i]) • (x i : E)
  push_cast; rfl

private lemma coe_matrixActionCombo (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {X : ClosedSubmodule 𝕜 E} (x : ℕ → X) (σ : ℕ → ℕ → ℕ → 𝕜) (n m : ℕ)
    (α : List (ℚ × ℚ)) :
    (matrixActionCombo 𝕜 (X := X) x σ n m α : E) =
      matrixActionCombo 𝕜 (fun i ↦ (x i : E)) σ n m α := by
  change (∑ i : Fin α.length, ratComplex 𝕜 (α[i]) • ∑ j ∈ Finset.range m, σ n i j • x j : X) =
    ∑ i : Fin α.length, ratComplex 𝕜 (α[i]) • ∑ j ∈ Finset.range m, σ n i j • (x j : E)
  push_cast; rfl

private lemma coe_matrixSqActionCombo (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {X : ClosedSubmodule 𝕜 E} (x : ℕ → X) (σ : ℕ → ℕ → ℕ → 𝕜) (n m : ℕ)
    (α : List (ℚ × ℚ)) :
    (matrixSqActionCombo 𝕜 (X := X) x σ n m α : E) =
      matrixSqActionCombo 𝕜 (fun i ↦ (x i : E)) σ n m α := by
  change (∑ i : Fin α.length, ratComplex 𝕜 (α[i]) •
      ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range m, (σ n i j * σ n j t) • x t : X) =
    ∑ i : Fin α.length, ratComplex 𝕜 (α[i]) •
      ∑ j ∈ Finset.range m, ∑ t ∈ Finset.range m, (σ n i j * σ n j t) • (x t : E)
  push_cast; rfl

private lemma hasFilterPiProperty_iff_exists_matrixWitnessBaseSet
    {𝕜 : Type*} [RCLike 𝕜] {F : Filter ℕ} (hF : F ≤ Filter.cofinite)
    {f : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜)}
    (hf_dense : ∀ X : ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜),
      (X : Set C(ℕ → Bool, 𝕜)) = closure (range fun i ↦ f i X))
    (X : ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) :
    HasFilterPiProperty 𝕜 F X ↔
      ∃ (lam : ℕ → ℕ) (σ : ℕ → ℕ → ℕ → 𝕜),
        (X, lam, σ) ∈ matrixWitnessBaseSet 𝕜 f ∧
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
      rw [← hf_dense X]
      exact y.2
    obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.mp hy ε hε
    exact ⟨i, by simpa [x, Subtype.dist_eq] using hi⟩
  rw [hasFilterPiProperty_iff_exists_matrix_witness hF hx_dense]
  refine exists₂_congr fun lam σ ↦ ?_
  have hnorm_iff : HasMatrixNormBound 𝕜 x lam σ ↔
      HasMatrixNormBound 𝕜 (fun i ↦ f i X) lam σ := by
    refine forall₃_congr fun n m α ↦ imp_congr_right fun _ ↦ ?_
    have hlhs : ‖matrixActionCombo 𝕜 x σ n m α‖ =
        ‖matrixActionCombo 𝕜 (fun i ↦ f i X) σ n m α‖ := by
      rw [← ClosedSubmodule.norm_coe, coe_matrixActionCombo]
    have hrhs : ‖finiteRationalCombo 𝕜 x α‖ = ‖finiteRationalCombo 𝕜 (fun i ↦ f i X) α‖ := by
      rw [← ClosedSubmodule.norm_coe, coe_finiteRationalCombo]
    rw [hlhs, hrhs]
  have hidem_iff : HasMatrixIdemBound 𝕜 x lam σ ↔
      HasMatrixIdemBound 𝕜 (fun i ↦ f i X) lam σ := by
    refine forall₃_congr fun n m α ↦ imp_congr_right fun _ ↦ ?_
    have hlhs : ‖matrixActionCombo 𝕜 x σ n m α - matrixSqActionCombo 𝕜 x σ n m α‖ =
        ‖matrixActionCombo 𝕜 (fun i ↦ f i X) σ n m α -
          matrixSqActionCombo 𝕜 (fun i ↦ f i X) σ n m α‖ := by
      rw [← ClosedSubmodule.norm_coe, Submodule.coe_sub, coe_matrixActionCombo,
        coe_matrixSqActionCombo]
    have hrhs : ‖finiteRationalCombo 𝕜 x α‖ = ‖finiteRationalCombo 𝕜 (fun i ↦ f i X) α‖ := by
      rw [← ClosedSubmodule.norm_coe, coe_finiteRationalCombo]
    rw [hlhs, hrhs]
  have happrox_iff : HasMatrixApproxProperty 𝕜 x F lam σ ↔
      ∀ y ∈ (X : Set C(ℕ → Bool, 𝕜)), ‖y‖ ≤ 1 → ∀ r : ℕ, ∃ S ∈ F, ∀ n ∈ S, ∃ (i m : ℕ),
        (∀ j ≥ m, ∀ k : ℕ, σ n k j = 0) ∧
        ‖y - f i X‖ ≤ (1 / ((r : ℝ) + 1)) * (1 / (12 * ((lam n : ℝ) + 1))) ∧
        ‖f i X - ∑ j ∈ Finset.range m, σ n i j • f j X‖ < 1 / (4 * ((r : ℝ) + 1)) := by
    refine ⟨fun h y hyX hy1 r ↦ ?_, fun h y hy1 r ↦ ?_⟩
    · obtain ⟨S, hSF, hS⟩ := h ⟨y, hyX⟩ hy1 r
      refine ⟨S, hSF, fun n hnS ↦ ?_⟩
      obtain ⟨i, m, hm, h1, h2⟩ := hS n hnS
      refine ⟨i, m, hm, ?_, ?_⟩
      · simpa [x, ← ClosedSubmodule.norm_coe] using h1
      · simpa [x, ← ClosedSubmodule.norm_coe] using h2
    · obtain ⟨S, hSF, hS⟩ := h y.1 y.2 hy1 r
      refine ⟨S, hSF, fun n hnS ↦ ?_⟩
      obtain ⟨i, m, hm, h1, h2⟩ := hS n hnS
      refine ⟨i, m, hm, ?_, ?_⟩
      · simpa [x, ← ClosedSubmodule.norm_coe] using h1
      · simpa [x, ← ClosedSubmodule.norm_coe] using h2
  simp only [matrixWitnessBaseSet, mem_ofPred_eq, and_assoc, hnorm_iff, hidem_iff, happrox_iff]

end BorelSets

/-! ### Main projective complexity theorems (Theorem A) -/

section MainTheorems

private lemma exists_borel_dense_selections_of_isAdmissible {𝕜 : Type*} [RCLike 𝕜]
    [MeasurableSpace C(ℕ → Bool, 𝕜)] [BorelSpace C(ℕ → Bool, 𝕜)]
    (τ : TopologicalSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)))
    (hτ : IsAdmissibleTopology 𝕜 C(ℕ → Bool, 𝕜) τ) :
    ∃ f : ℕ → ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) → C(ℕ → Bool, 𝕜),
      (∀ i : ℕ, @Measurable _ _ (@borel _ τ) _ (f i)) ∧
      ∀ X : ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜),
        (X : Set C(ℕ → Bool, 𝕜)) = closure (range fun i ↦ f i X) := by
  obtain ⟨f, hf_effros, hf_dense, -⟩ :=
    exists_measurable_dense_linearIndependent_selections_cantor (𝕜 := 𝕜)
  refine ⟨f, fun i ↦ ?_, hf_dense⟩
  have h : @Measurable _ _ (ClosedSubmodule.effrosMeasurableSpace 𝕜 C(ℕ → Bool, 𝕜)) _ (f i) :=
    hf_effros i
  rwa [← hτ.borel_eq_effrosMeasurableSpace] at h

/-- **Theorem A (projective case, lines 554–612)**: let $\mathcal{F}$ be a filter
on $\mathbb{N}$ containing the Fréchet filter (`F ≤ Filter.cofinite`) whose Cantor-space code
`F.cantorSet` belongs to $\boldsymbol{\Sigma}^1_s(\mathbb{N} \to \mathrm{Bool})$ with $s \ge 1$.
Then with respect to any admissible Polish topology $\tau$ on
$\mathrm{ClosedSubmodule}\;\mathbb{K}\;C(\mathbb{N} \to \mathrm{Bool}, \mathbb{K})$, the class
$\mathsf{SB}_{\mathcal{F}\text{-}\pi}$ belongs to $\boldsymbol{\Sigma}^1_{s+2}$. -/
theorem isProjectiveSigma_filterPiSet_of_isProjectiveSigma {𝕜 : Type*} [RCLike 𝕜]
    (τ : TopologicalSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)))
    (hτ : IsAdmissibleTopology 𝕜 C(ℕ → Bool, 𝕜) τ)
    {F : Filter ℕ} (hF : F ≤ Filter.cofinite)
    {s : ℕ} (hs : 1 ≤ s) (hFs : IsProjectiveSigma s F.cantorSet) :
    @IsProjectiveSigma (s + 2) (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) τ (filterPiSet 𝕜 F) := by
  classical
  let _ : TopologicalSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) := τ
  have _ : PolishSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) := hτ.polishSpace
  have _ : SecondCountableTopology (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) :=
    hτ.polishSpace.toSecondCountableTopology
  let _ : MeasurableSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) :=
    @borel (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) τ
  have _ : BorelSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) := ⟨rfl⟩
  have _ : SecondCountableTopology 𝕜 := secondCountableTopology_of_rclike 𝕜
  have _ : PolishSpace 𝕜 := inferInstance
  let _ : MeasurableSpace 𝕜 := borel 𝕜
  have _ : BorelSpace 𝕜 := ⟨rfl⟩
  have _ : SecondCountableTopology C(ℕ → Bool, 𝕜) := secondCountableTopology_continuousMap_cantor 𝕜
  have _ : PolishSpace C(ℕ → Bool, 𝕜) := inferInstance
  let _ : MeasurableSpace C(ℕ → Bool, 𝕜) := borel C(ℕ → Bool, 𝕜)
  have _ : BorelSpace C(ℕ → Bool, 𝕜) := ⟨rfl⟩
  obtain ⟨f, hf_meas, hf_dense⟩ := exists_borel_dense_selections_of_isAdmissible τ hτ
  let XX := ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) × (ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜)
  have _ : SecondCountableTopology XX := inferInstance
  have _ : BorelSpace XX := inferInstance
  let V : Set (XX × C(ℕ → Bool, 𝕜)) :=
    ⋂ r : ℕ, {z : XX × C(ℕ → Bool, 𝕜) |
      ∃ A : ℕ → Bool, (z, A) ∈ matrixApproxStepSet 𝕜 f r ∩ {q | q.2 ∈ F.cantorSet}}
  have hV_sigma : IsProjectiveSigma s V := by
    refine IsProjectiveSigma.iInter_nat fun r ↦ ?_
    refine setOf_exists_of_polish_type0 ?_
    have hWr : IsProjectiveSigma s (matrixApproxStepSet 𝕜 f r) :=
      ((measurableSet_matrixApproxStepSet hf_meas r).isProjectiveDelta s).1
    have hFr : IsProjectiveSigma s
        {q : (XX × C(ℕ → Bool, 𝕜)) × (ℕ → Bool) | q.2 ∈ F.cantorSet} :=
      hFs.preimage continuous_snd
    exact hWr.inter hFr
  let X₃ : Set XX := {p : XX | ∀ y : C(ℕ → Bool, 𝕜), (p, y) ∈ (ballDenseGuardSet 𝕜 f)ᶜ ∪ V}
  have hX₃_pi : IsProjectivePi (s + 1) X₃ := by
    have hguard_sigma : IsProjectiveSigma s (ballDenseGuardSet 𝕜 f)ᶜ :=
      ((measurableSet_ballDenseGuardSet hf_meas).compl.isProjectiveDelta s).1
    have hunion_pi : IsProjectivePi (s + 1) ((ballDenseGuardSet 𝕜 f)ᶜ ∪ V) :=
      (hguard_sigma.union hV_sigma).isProjectivePi_succ hs
    exact hunion_pi.setOf_forall_of_polish
  let B_all : Set XX := matrixWitnessBaseSet 𝕜 f ∩ X₃
  have hB_sigma : IsProjectiveSigma (s + 2) B_all := by
    have hbase_pi : IsProjectivePi (s + 1) (matrixWitnessBaseSet 𝕜 f) :=
      ((measurableSet_matrixWitnessBaseSet hf_meas).isProjectiveDelta (s + 1)).2
    exact (hbase_pi.inter hX₃_pi).isProjectiveSigma_succ (by omega)
  have hEq : filterPiSet 𝕜 F =
      {X : ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) |
        ∃ q : (ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜), (X, q) ∈ B_all} := by
    ext X
    rw [mem_filterPiSet_iff, hasFilterPiProperty_iff_exists_matrixWitnessBaseSet hF hf_dense X]
    simp only [mem_ofPred_eq, Prod.exists, B_all, mem_inter_iff]
    refine exists₂_congr fun lam σ ↦ and_congr_right fun _ ↦ ?_
    simp only [X₃, V, matrixApproxStepSet, matrixApproxNodeSet, mem_ofPred_eq, mem_union,
      mem_compl_iff, mem_ballDenseGuardSet_iff hf_dense, imp_iff_not_or.symm, and_imp, mem_iInter,
      mem_iUnion, mem_inter_iff, mem_preimage]
    refine forall₃_congr fun y hyX hy1 ↦ forall_congr' fun r ↦ ?_
    refine ⟨fun ⟨S, hSF, hS⟩ ↦ ⟨fun n ↦ decide (n ∈ S), fun n ↦ ?_, ?_⟩,
      fun ⟨A, hA, hAF⟩ ↦ ⟨{n : ℕ | A n = true}, hAF, fun n hn ↦ ?_⟩⟩
    · by_cases hnS : n ∈ S
      · obtain ⟨i, m, hm, h1, h2⟩ := hS n hnS
        exact ⟨i, Or.inr ⟨m, ⟨hm, h1⟩, h2⟩⟩
      · exact ⟨0, Or.inl (by change decide (n ∈ S) = false; simp [hnS])⟩
    · change {n : ℕ | decide (n ∈ S) = true} ∈ F
      simpa using hSF
    · obtain ⟨i, hcase⟩ := hA n
      rcases hcase with hfalse | ⟨m, ⟨hm, h1⟩, h2⟩
      · change A n = false at hfalse
        change A n = true at hn
        rw [hn] at hfalse
        cases hfalse
      · exact ⟨i, m, hm, h1, h2⟩
  rw [hEq]
  exact hB_sigma.setOf_exists_of_polish

/-- **Theorem A (analytic case, line 166)**: if $\mathcal{F}$ is an analytic filter
on $\mathbb{N}$ containing the Fréchet filter (`F ≤ Filter.cofinite`), then
$\mathsf{SB}_{\mathcal{F}\text{-}\pi}$ is $\boldsymbol{\Sigma}^1_3$ with respect to every
admissible Polish topology $\tau$ on
$\mathrm{ClosedSubmodule}\;\mathbb{K}\;C(\mathbb{N} \to \mathrm{Bool}, \mathbb{K})$. -/
theorem isProjectiveSigma_three_filterPiSet_of_isAnalytic {𝕜 : Type*} [RCLike 𝕜]
    (τ : TopologicalSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)))
    (hτ : IsAdmissibleTopology 𝕜 C(ℕ → Bool, 𝕜) τ)
    {F : Filter ℕ} (hF : F ≤ Filter.cofinite) (hFa : F.IsAnalytic) :
    @IsProjectiveSigma 3 (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) τ (filterPiSet 𝕜 F) :=
  isProjectiveSigma_filterPiSet_of_isProjectiveSigma τ hτ hF le_rfl
    (F.isAnalytic_iff_isProjectiveSigma_one.mp hFa)

/-- **Theorem A (countably generated case, lines 167 and 613–633)**: if
$\mathcal{F}$ is a countably generated filter on $\mathbb{N}$ containing the Fréchet filter
(`F ≤ Filter.cofinite`), then $\mathsf{SB}_{\mathcal{F}\text{-}\pi}$ is $\boldsymbol{\Sigma}^1_2$
with respect to every admissible Polish topology $\tau$ on
$\mathrm{ClosedSubmodule}\;\mathbb{K}\;C(\mathbb{N} \to \mathrm{Bool}, \mathbb{K})$. -/
theorem isProjectiveSigma_two_filterPiSet_of_isCountablyGenerated {𝕜 : Type*} [RCLike 𝕜]
    (τ : TopologicalSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)))
    (hτ : IsAdmissibleTopology 𝕜 C(ℕ → Bool, 𝕜) τ)
    {F : Filter ℕ} (hF : F ≤ Filter.cofinite) (hFcg : F.IsCountablyGenerated) :
    @IsProjectiveSigma 2 (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) τ (filterPiSet 𝕜 F) := by
  let _ : TopologicalSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) := τ
  have _ : PolishSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) := hτ.polishSpace
  have _ : SecondCountableTopology (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) :=
    hτ.polishSpace.toSecondCountableTopology
  let _ : MeasurableSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) :=
    @borel (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) τ
  have _ : BorelSpace (ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜)) := ⟨rfl⟩
  have _ : SecondCountableTopology 𝕜 := secondCountableTopology_of_rclike 𝕜
  have _ : PolishSpace 𝕜 := inferInstance
  let _ : MeasurableSpace 𝕜 := borel 𝕜
  have _ : BorelSpace 𝕜 := ⟨rfl⟩
  have _ : SecondCountableTopology C(ℕ → Bool, 𝕜) := secondCountableTopology_continuousMap_cantor 𝕜
  have _ : PolishSpace C(ℕ → Bool, 𝕜) := inferInstance
  let _ : MeasurableSpace C(ℕ → Bool, 𝕜) := borel C(ℕ → Bool, 𝕜)
  have _ : BorelSpace C(ℕ → Bool, 𝕜) := ⟨rfl⟩
  have : F.IsCountablyGenerated := hFcg
  obtain ⟨A, -, hA_mem⟩ := F.exists_antitone_seq
  obtain ⟨f, hf_meas, hf_dense⟩ := exists_borel_dense_selections_of_isAdmissible τ hτ
  let XX := ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) × (ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜)
  have _ : SecondCountableTopology XX := inferInstance
  have _ : BorelSpace XX := inferInstance
  let Z := XX × C(ℕ → Bool, 𝕜)
  let V' : Set Z :=
    ⋂ r : ℕ, ⋃ l : ℕ, ⋂ n : ℕ, ⋃ i : ℕ, {z : Z | n ∉ A l} ∪ matrixApproxNodeSet 𝕜 f r n i
  have hV'_meas : MeasurableSet V' := by
    refine MeasurableSet.iInter fun r ↦ MeasurableSet.iUnion fun l ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun i ↦ ?_
    have hnotA : MeasurableSet {z : Z | n ∉ A l} := by
      by_cases hnl : n ∈ A l
      · have hemp : {z : Z | n ∉ A l} = ∅ := by ext z; simp [hnl]
        rw [hemp]; exact MeasurableSet.empty
      · have huniv : {z : Z | n ∉ A l} = univ := by ext z; simp [hnl]
        rw [huniv]; exact MeasurableSet.univ
    exact hnotA.union (measurableSet_matrixApproxNodeSet hf_meas r n i)
  let X'₃ : Set XX := {p : XX | ∀ y : C(ℕ → Bool, 𝕜), (p, y) ∈ (ballDenseGuardSet 𝕜 f)ᶜ ∪ V'}
  have hX'₃_pi : IsProjectivePi 1 X'₃ := by
    have hunion_pi : IsProjectivePi 1 ((ballDenseGuardSet 𝕜 f)ᶜ ∪ V') :=
      (((measurableSet_ballDenseGuardSet hf_meas).compl.union hV'_meas).isProjectiveDelta_one).2
    exact hunion_pi.setOf_forall_of_polish
  let B' : Set XX := matrixWitnessBaseSet 𝕜 f ∩ X'₃
  have hB'_sigma : IsProjectiveSigma 2 B' := by
    have hbase_pi : IsProjectivePi 1 (matrixWitnessBaseSet 𝕜 f) :=
      ((measurableSet_matrixWitnessBaseSet hf_meas).isProjectiveDelta_one).2
    exact (hbase_pi.inter hX'₃_pi).isProjectiveSigma_succ le_rfl
  have hEq : filterPiSet 𝕜 F =
      {X : ClosedSubmodule 𝕜 C(ℕ → Bool, 𝕜) |
        ∃ q : (ℕ → ℕ) × (ℕ → ℕ → ℕ → 𝕜), (X, q) ∈ B'} := by
    ext X
    rw [mem_filterPiSet_iff, hasFilterPiProperty_iff_exists_matrixWitnessBaseSet hF hf_dense X]
    simp only [mem_ofPred_eq, Prod.exists, B', mem_inter_iff]
    refine exists₂_congr fun lam σ ↦ and_congr_right fun _ ↦ ?_
    simp only [X'₃, V', matrixApproxNodeSet, mem_union, mem_compl_iff,
      mem_ballDenseGuardSet_iff hf_dense, imp_iff_not_or.symm, and_imp, mem_iInter, mem_iUnion,
      mem_inter_iff]
    refine forall₃_congr fun y hyX hy1 ↦ forall_congr' fun r ↦ ?_
    refine ⟨fun ⟨S, hSF, hS⟩ ↦ ?_, fun ⟨l, hl⟩ ↦ ?_⟩
    · obtain ⟨l, hlS⟩ := hA_mem.mp hSF
      refine ⟨l, fun n ↦ ?_⟩
      by_cases hnl : n ∈ A l
      · obtain ⟨i, m, hm, h1, h2⟩ := hS n (hlS hnl)
        exact ⟨i, Or.inr ⟨m, ⟨hm, h1⟩, h2⟩⟩
      · exact ⟨0, Or.inl hnl⟩
    · refine ⟨A l, hA_mem.mpr ⟨l, Subset.rfl⟩, fun n hnl ↦ ?_⟩
      obtain ⟨i, hcase⟩ := hl n
      rcases hcase with hnot | ⟨m, ⟨hm, h1⟩, h2⟩
      · exact (hnot hnl).elim
      · exact ⟨i, m, hm, h1, h2⟩
  rw [hEq]
  exact hB'_sigma.setOf_exists_of_polish

end MainTheorems

end Papers.arxiv_2508_21242
