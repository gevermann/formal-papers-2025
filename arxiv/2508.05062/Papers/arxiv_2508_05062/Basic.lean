module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thom Badings, Alessandro Abate,
   "Probabilistic Alternating Simulations for Policy Synthesis in Uncertain Stochastic Dynamical
   Systems", arXiv:2508.05062 (v1), https://arxiv.org/abs/2508.05062v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.UniversallyMeasurableTraj
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continuous MDPs, Lifted Relations, and Probabilistic Simulation Relations

This module formalizes the foundational definitions and results of Section II of Thom Badings and
Alessandro Abate, *Probabilistic Alternating Simulations for Policy Synthesis in Uncertain
Stochastic Dynamical Systems* (`arXiv:2508.05062v1`):

- Binary relations, images, preimages, single-valued relations (`IsSingleValuedRel`) and their
  induced state-space partition (`singleValuedRelSetoid`), and relation liftings to probability
  measures (`LiftedRel`, bridged to `TauCeti.IsCoupling` in `liftedRel_iff_isCoupling`), together
  with the characterization via Borel measurable selectors on Polish spaces (`liftedRel_iff_map_eq`)
  and the V-shaped uniform distribution lifting example (`example_lifting_liftedRel`).
- Continuous Markov decision processes (`MDP`), Markov policies (`MarkovPolicy`), closed-loop
  trajectory probability measures (`MDP.trajMeasure`, `MDP.labelTrajMeasure`) constructed via
  universally measurable Ionescu–Tulcea extension (`ProbabilityTheory.Kernel.univTrajMeasure`), and
  sampled executions (`MDP.IsSampledExecution`).
- Probabilistic simulation relations (`IsPSR`), Jankov–von Neumann measurable policy selector
  construction (`exists_univMeasurable_psr_selector`), and the PSR policy refinement theorem
  (`psr_policy_refinement`).

## Main declarations

- `Papers.arxiv_2508_05062.MDP`, `Papers.arxiv_2508_05062.MarkovPolicy`,
  `Papers.arxiv_2508_05062.MDP.stepKernel`, `Papers.arxiv_2508_05062.MDP.trajMeasure`,
  `Papers.arxiv_2508_05062.MDP.IsSampledExecution`,
  `Papers.arxiv_2508_05062.MDP.labelTraj`, `Papers.arxiv_2508_05062.MDP.labelTrajMeasure`:
  continuous MDPs, Markov policies, trajectory probability laws, and sampled executions.
- `Papers.arxiv_2508_05062.relImage`, `Papers.arxiv_2508_05062.relPreimage`,
  `Papers.arxiv_2508_05062.relSetImage`, `Papers.arxiv_2508_05062.relSetPreimage`,
  `Papers.arxiv_2508_05062.IsSingleValuedRel`, `Papers.arxiv_2508_05062.relFun`,
  `Papers.arxiv_2508_05062.singleValuedRelSetoid`, `Papers.arxiv_2508_05062.LiftedRel`,
  `Papers.arxiv_2508_05062.liftedRel_iff_isCoupling`,
  `Papers.arxiv_2508_05062.liftedRel_iff_marginals`,
  `Papers.arxiv_2508_05062.liftedRel_iff_map_eq`,
  `Papers.arxiv_2508_05062.liftedRel_measure_relSetPreimage`,
  `Papers.arxiv_2508_05062.liftedRel_measure_le_relSetImage`: binary relations and
  distribution liftings.
- `Papers.arxiv_2508_05062.isProbabilityMeasure_exampleLiftingDelta`,
  `Papers.arxiv_2508_05062.isProbabilityMeasure_exampleLiftingTheta`,
  `Papers.arxiv_2508_05062.exampleLiftingDeltaProba`,
  `Papers.arxiv_2508_05062.exampleLiftingThetaProba`,
  `Papers.arxiv_2508_05062.example_lifting_liftedRel`: uniform lifting on `|x| = y`.
- `Papers.arxiv_2508_05062.IsPSR`,
  `Papers.arxiv_2508_05062.exists_univMeasurable_psr_selector`,
  `Papers.arxiv_2508_05062.psr_policy_refinement`,
  `Papers.arxiv_2508_05062.psr_policy_refinement_nonvacuous`: probabilistic simulation relations,
  policy refinement for continuous MDPs, and its non-vacuity witness.

## Source correspondence

- `main_CDC.tex` (`arXiv:2508.05062v1`):
  - Preliminaries (`lines 105–108`): `relImage`, `relPreimage`, `relSetImage`, `relSetPreimage`,
    `IsSingleValuedRel`, `singleValuedRelSetoid`.
  - Definition `\label{def:MDP}`: `MDP`.
  - Definition `\label{def:policy}` and Execution (`lines 158–163`): `MarkovPolicy`,
    `MDP.stepKernel`, `MDP.trajMeasure`, `MDP.IsSampledExecution`, `MDP.labelTrajMeasure`.
  - Definition `\label{def:lifting}`: `LiftedRel`, `liftedRel_iff_isCoupling`,
    `liftedRel_iff_marginals`.
  - Example `\label{example:lifting}`: `example_lifting_liftedRel`.
  - Definition `\label{def:PSR}`: `IsPSR`.
  - Theorem `\label{thm:PSR_synthesis}`: `psr_policy_refinement`.

## Formalization notes

None in Section II; see `Papers/arxiv_2508_05062/README.md` (`## Formalization Notes`) for
Sections III–IV.
-/

@[expose] public section

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2508_05062

attribute [local instance] MeasureTheory.ProbabilityMeasure.instCountablyGenerated
  MeasureTheory.ProbabilityMeasure.instMeasurableEq

/-! ### Binary Relations and Distribution Liftings -/

section Relations

variable {X Y : Type*}

/-- Image slice $\mathcal{R}(x) = \{y \in Y : (x, y) \in \mathcal{R}\}$. -/
def relImage (R : Set (X × Y)) (x : X) : Set Y :=
  {y | (x, y) ∈ R}

/-- Preimage slice $\mathcal{R}^{-1}(y) = \{x \in X : (x, y) \in \mathcal{R}\}$. -/
def relPreimage (R : Set (X × Y)) (y : Y) : Set X :=
  {x | (x, y) ∈ R}

/-- Set image $\mathcal{R}(X') = \{y \in Y : \exists x \in X', (x, y) \in \mathcal{R}\}$. -/
def relSetImage (R : Set (X × Y)) (X' : Set X) : Set Y :=
  {y | ∃ x ∈ X', (x, y) ∈ R}

/-- Set preimage $\mathcal{R}^{-1}(Y') = \{x \in X : \exists y \in Y', (x, y) \in \mathcal{R}\}$. -/
def relSetPreimage (R : Set (X × Y)) (Y' : Set Y) : Set X :=
  {x | ∃ y ∈ Y', (x, y) ∈ R}

@[simp]
theorem mem_relImage {R : Set (X × Y)} {x : X} {y : Y} :
    y ∈ relImage R x ↔ (x, y) ∈ R :=
  Iff.rfl

@[simp]
theorem mem_relPreimage {R : Set (X × Y)} {x : X} {y : Y} :
    x ∈ relPreimage R y ↔ (x, y) ∈ R :=
  Iff.rfl

@[simp]
theorem mem_relSetImage {R : Set (X × Y)} {X' : Set X} {y : Y} :
    y ∈ relSetImage R X' ↔ ∃ x ∈ X', (x, y) ∈ R :=
  Iff.rfl

@[simp]
theorem mem_relSetPreimage {R : Set (X × Y)} {Y' : Set Y} {x : X} :
    x ∈ relSetPreimage R Y' ↔ ∃ y ∈ Y', (x, y) ∈ R :=
  Iff.rfl

/-- A binary relation $\mathcal{R} \subseteq X \times Y$ is *single-valued* if every $x \in X$ has
a unique $y \in Y$ with $(x, y) \in \mathcal{R}$ (i.e., $|\mathcal{R}(x)| = 1$). -/
def IsSingleValuedRel (R : Set (X × Y)) : Prop :=
  ∀ x : X, ∃! y : Y, (x, y) ∈ R

theorem isSingleValuedRel_def (R : Set (X × Y)) :
    IsSingleValuedRel R ↔ ∀ x : X, ∃! y : Y, (x, y) ∈ R :=
  Iff.rfl

/-- The unique functional selector $r : X \to Y$ associated with a single-valued relation `R`. -/
noncomputable def relFun (R : Set (X × Y)) (hR : IsSingleValuedRel R) (x : X) : Y :=
  (hR x).choose

/-- Every pair `(x, relFun R hR x)` lies in `R`. -/
theorem relFun_mem (R : Set (X × Y)) (hR : IsSingleValuedRel R) (x : X) :
    (x, relFun R hR x) ∈ R :=
  (hR x).choose_spec.1

/-- Uniqueness of the image under a single-valued relation `R`. -/
theorem eq_relFun_of_mem (R : Set (X × Y)) (hR : IsSingleValuedRel R) {x : X} {y : Y}
    (hxy : (x, y) ∈ R) :
    y = relFun R hR x :=
  (hR x).choose_spec.2 y hxy

/-- Membership in a single-valued relation `R` is equivalent to `relFun R hR x = y`. -/
theorem relFun_iff_mem (R : Set (X × Y)) (hR : IsSingleValuedRel R) (x : X) (y : Y) :
    (x, y) ∈ R ↔ relFun R hR x = y :=
  ⟨fun hxy ↦ (eq_relFun_of_mem R hR hxy).symm, fun heq ↦ heq ▸ relFun_mem R hR x⟩

/-- Preimage under `relFun` coincides with `relSetPreimage`. -/
theorem relFun_preimage_eq (R : Set (X × Y)) (hR : IsSingleValuedRel R) (Y' : Set Y) :
    relFun R hR ⁻¹' Y' = relSetPreimage R Y' := by
  ext x
  refine ⟨fun hx ↦ ⟨relFun R hR x, hx, relFun_mem R hR x⟩, ?_⟩
  rintro ⟨y, hy, hxy⟩
  rw [mem_preimage, ← eq_relFun_of_mem R hR hxy]
  exact hy

/-- Equivalence relation on `X` induced by a single-valued relation `R ⊆ X × Y`, partitioning `X`
into fibers of `relImage R` (`main_CDC.tex` line 107). -/
def singleValuedRelSetoid (R : Set (X × Y)) (_hR : IsSingleValuedRel R) : Setoid X where
  r x₁ x₂ := relImage R x₁ = relImage R x₂
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp]
theorem singleValuedRelSetoid_rel_iff (R : Set (X × Y)) (hR : IsSingleValuedRel R)
    (x₁ x₂ : X) :
    (singleValuedRelSetoid R hR).r x₁ x₂ ↔ relFun R hR x₁ = relFun R hR x₂ := by
  change relImage R x₁ = relImage R x₂ ↔ relFun R hR x₁ = relFun R hR x₂
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : relFun R hR x₁ ∈ relImage R x₂ := h ▸ relFun_mem R hR x₁
    exact eq_relFun_of_mem R hR hmem
  · ext y
    simp only [mem_relImage, relFun_iff_mem R hR, h]

/-- Suslin's Borel graph theorem: the functional selector `relFun R hR` of a single-valued Borel
measurable relation between Polish Borel spaces is Borel measurable. -/
theorem measurable_relFun_of_measurableSet [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {R : Set (X × Y)} (hR_meas : MeasurableSet R)
    (hR : IsSingleValuedRel R) :
    Measurable (relFun R hR) := by
  obtain ⟨r, hr_meas, hr_iff⟩ := exists_measurable_of_singleValued_measurableSet hR_meas hR
  have heq : relFun R hR = r := by
    ext x
    exact ((hr_iff x (relFun R hR x)).mp (relFun_mem R hR x)).symm
  rwa [heq]

/-- Suslin's Borel graph theorem (analytic version): the functional selector `relFun R hR` of a
single-valued analytic relation between Polish Borel spaces is Borel measurable. -/
theorem measurable_relFun_of_analyticSet [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {R : Set (X × Y)} (hR_ana : AnalyticSet R)
    (hR : IsSingleValuedRel R) :
    Measurable (relFun R hR) := by
  obtain ⟨r, hr_meas, hr_iff⟩ := exists_measurable_of_singleValued_analyticSet hR_ana hR
  have heq : relFun R hR = r := by
    ext x
    exact ((hr_iff x (relFun R hR x)).mp (relFun_mem R hR x)).symm
  rwa [heq]

/-- Lifted relation $\mathcal{R}^{\mathcal{P}}$ (`def:lifting`): two probability measures $\Delta$
on $X$ and $\Theta$ on $Y$ are related by $\mathcal{R}^{\mathcal{P}}$ if there exists a coupling
probability measure $\mathbb{W}$ on $X \times Y$ with marginals $\Delta$, $\Theta$ and full
outer mass $\mathbb{W}(\mathcal{R}) = 1$. -/
def LiftedRel [MeasurableSpace X] [MeasurableSpace Y] (R : Set (X × Y))
    (Δ : Measure X) (Θ : Measure Y) : Prop :=
  ∃ W : Measure (X × Y), IsProbabilityMeasure W ∧ W.fst = Δ ∧ W.snd = Θ ∧ W R = 1

theorem liftedRel_def [MeasurableSpace X] [MeasurableSpace Y] (R : Set (X × Y))
    (Δ : Measure X) (Θ : Measure Y) :
    LiftedRel R Δ Θ ↔
      ∃ W : Measure (X × Y), IsProbabilityMeasure W ∧ W.fst = Δ ∧ W.snd = Θ ∧ W R = 1 :=
  Iff.rfl

/-- Characterization of `LiftedRel` via `TauCeti.IsCoupling`. -/
theorem liftedRel_iff_isCoupling [MeasurableSpace X] [MeasurableSpace Y] (R : Set (X × Y))
    (Δ : Measure X) (Θ : Measure Y) :
    LiftedRel R Δ Θ ↔
      ∃ W : Measure (X × Y), IsProbabilityMeasure W ∧ TauCeti.IsCoupling W Δ Θ ∧ W R = 1 := by
  refine ⟨fun ⟨W, hW, hfst, hsnd, hR⟩ ↦ ⟨W, hW, ⟨hfst, hsnd⟩, hR⟩, ?_⟩
  rintro ⟨W, hW, ⟨hfst, hsnd⟩, hR⟩
  exact ⟨W, hW, hfst, hsnd, hR⟩

/-- Characterization of `LiftedRel` matching the three explicit marginal/support equations of
`def:lifting`. -/
theorem liftedRel_iff_marginals [MeasurableSpace X] [MeasurableSpace Y] (R : Set (X × Y))
    (Δ : Measure X) (Θ : Measure Y) :
    LiftedRel R Δ Θ ↔
      ∃ W : Measure (X × Y), IsProbabilityMeasure W ∧
        (∀ X₁ : Set X, MeasurableSet X₁ → W (X₁ ×ˢ Set.univ) = Δ X₁) ∧
        (∀ Y₁ : Set Y, MeasurableSet Y₁ → W (Set.univ ×ˢ Y₁) = Θ Y₁) ∧
        W R = 1 := by
  constructor
  · rintro ⟨W, hW, hfst, hsnd, hR⟩
    refine ⟨W, hW, fun X₁ hX₁ ↦ ?_, fun Y₁ hY₁ ↦ ?_, hR⟩
    · rw [← hfst, Measure.fst_apply hX₁, Set.prod_univ]
    · rw [← hsnd, Measure.snd_apply hY₁, Set.univ_prod]
  · rintro ⟨W, hW, hfst, hsnd, hR⟩
    refine ⟨W, hW, ?_, ?_, hR⟩
    · exact Measure.ext fun X₁ hX₁ ↦ (Measure.fst_apply hX₁).trans
        (by rw [← Set.prod_univ]; exact hfst X₁ hX₁)
    · exact Measure.ext fun Y₁ hY₁ ↦ (Measure.snd_apply hY₁).trans
        (by rw [← Set.univ_prod]; exact hsnd Y₁ hY₁)

/-- For any single-valued relation `R` with measurable selector `relFun R hR`, a lifted relation
`LiftedRel R Δ Θ` implies that `relFun R hR` pushes `Δ` forward to `Θ`. -/
theorem liftedRel_map_eq [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    {R : Set (X × Y)} (hR : IsSingleValuedRel R) (hr_meas : Measurable (relFun R hR))
    {Δ : Measure X} {Θ : Measure Y} (hlift : LiftedRel R Δ Θ) :
    Δ.map (relFun R hR) = Θ := by
  obtain ⟨W, hW, hfst, hsnd, hWR⟩ := hlift
  let G : Set (X × Y) := {p : X × Y | p.2 = relFun R hR p.1}
  have hG_meas : MeasurableSet G :=
    measurableSet_diagonal.preimage (measurable_snd.prodMk (hr_meas.comp measurable_fst))
  have hRG : R ⊆ G := fun ⟨x, y⟩ hxy ↦ eq_relFun_of_mem R hR hxy
  have hWG : W G = 1 := le_antisymm prob_le_one (hWR ▸ measure_mono hRG)
  have hWGc : W Gᶜ = 0 := by
    rw [measure_compl hG_meas (measure_ne_top W G), hWG, measure_univ, tsub_self]
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply hr_meas hB, ← hfst, Measure.fst_apply (hr_meas hB),
    ← hsnd, Measure.snd_apply hB, ← Set.prod_univ, ← Set.univ_prod]
  have h1 : W ((relFun R hR ⁻¹' B) ×ˢ Set.univ) =
      W (((relFun R hR ⁻¹' B) ×ˢ Set.univ) ∩ G) := by
    have hsub : ((relFun R hR ⁻¹' B) ×ˢ Set.univ) \ G ⊆ Gᶜ := fun _ hp ↦ hp.2
    have hzero : W (((relFun R hR ⁻¹' B) ×ˢ Set.univ) \ G) = 0 :=
      measure_mono_null hsub hWGc
    rw [← measure_inter_add_sdiff ((relFun R hR ⁻¹' B) ×ˢ Set.univ) hG_meas, hzero, add_zero]
  have h2 : W (Set.univ ×ˢ B) = W ((Set.univ ×ˢ B) ∩ G) := by
    have hsub : (Set.univ ×ˢ B) \ G ⊆ Gᶜ := fun _ hp ↦ hp.2
    have hzero : W ((Set.univ ×ˢ B) \ G) = 0 :=
      measure_mono_null hsub hWGc
    rw [← measure_inter_add_sdiff (Set.univ ×ˢ B) hG_meas, hzero, add_zero]
  have heq_set : ((relFun R hR ⁻¹' B) ×ˢ Set.univ) ∩ G = (Set.univ ×ˢ B) ∩ G := by
    ext ⟨x, y⟩
    simp only [mem_inter_iff, mem_prod, mem_preimage, mem_univ, and_true, true_and, G,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨hx, hyx⟩ ↦ ⟨hyx ▸ hx, hyx⟩, fun ⟨hy, hyx⟩ ↦ ⟨hyx.symm ▸ hy, hyx⟩⟩
  rw [h1, heq_set, ← h2]

/-- Pushing a probability measure `Δ` forward along a measurable graph selector `f` whose graph
is contained in `R` produces a coupling witnessing `LiftedRel R Δ (Δ.map f)`. -/
theorem liftedRel_of_map_eq [MeasurableSpace X] [MeasurableSpace Y] {R : Set (X × Y)}
    {Δ : Measure X} [IsProbabilityMeasure Δ] {f : X → Y} (hf : Measurable f)
    {Θ : Measure Y} (hmap : Δ.map f = Θ) (hmem : ∀ x, (x, f x) ∈ R) :
    LiftedRel R Δ Θ := by
  let φ : X → X × Y := fun x ↦ (x, f x)
  have hφ : Measurable φ := measurable_id.prodMk hf
  have hφ_prob : IsProbabilityMeasure (Δ.map φ) :=
    ⟨by rw [Measure.map_apply hφ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine ⟨Δ.map φ, hφ_prob, ?_, ?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst hφ]
    exact Measure.map_id
  · rw [Measure.snd, Measure.map_map measurable_snd hφ]
    exact hmap
  · have huniv : Δ (φ ⁻¹' R) = 1 := by
      have hpre : φ ⁻¹' R = Set.univ := eq_univ_iff_forall.mpr hmem
      rw [hpre, measure_univ]
    exact le_antisymm prob_le_one (huniv ▸ Measure.le_map_apply hφ.aemeasurable R)

/-- On Polish Borel spaces, `LiftedRel R Δ Θ` for a single-valued relation `R` with measurable
selector `relFun R hR` is equivalent to `Δ.map (relFun R hR) = Θ`. -/
theorem liftedRel_iff_map_eq [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    {R : Set (X × Y)} (hR : IsSingleValuedRel R) (hr_meas : Measurable (relFun R hR))
    {Δ : Measure X} [IsProbabilityMeasure Δ] {Θ : Measure Y} :
    LiftedRel R Δ Θ ↔ Δ.map (relFun R hR) = Θ :=
  ⟨liftedRel_map_eq hR hr_meas, fun hmap ↦ liftedRel_of_map_eq hr_meas hmap (relFun_mem R hR)⟩

/-- For a single-valued relation `R` with measurable selector `relFun R hR`, a lifted relation
`LiftedRel R Δ Θ` equates `Θ Y'` with the `Δ`-measure of the relational preimage
`relSetPreimage R Y'` for every measurable `Y' : Set Y` (`main_CDC.tex` line 436). -/
theorem liftedRel_measure_relSetPreimage [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableEq Y] {R : Set (X × Y)} (hR : IsSingleValuedRel R)
    (hr_meas : Measurable (relFun R hR)) {Δ : Measure X} {Θ : Measure Y}
    (hlift : LiftedRel R Δ Θ) {Y' : Set Y} (hY' : MeasurableSet Y') :
    Θ Y' = Δ (relSetPreimage R Y') := by
  rw [← liftedRel_map_eq hR hr_meas hlift, Measure.map_apply hr_meas hY',
    relFun_preimage_eq R hR Y']

/-- For a single-valued relation `R` with measurable selector `relFun R hR`, a lifted relation
`LiftedRel R Δ Θ` implies the one-sided image bound `Δ X' ≤ Θ (relSetImage R X')` whenever
`relSetImage R X'` is measurable (see `Papers/arxiv_2508_05062/README.md`, `## Formalization Notes`,
item 2). -/
theorem liftedRel_measure_le_relSetImage [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableEq Y] {R : Set (X × Y)} (hR : IsSingleValuedRel R)
    (hr_meas : Measurable (relFun R hR)) {Δ : Measure X} {Θ : Measure Y}
    (hlift : LiftedRel R Δ Θ) (X' : Set X) (him : MeasurableSet (relSetImage R X')) :
    Δ X' ≤ Θ (relSetImage R X') := by
  rw [liftedRel_measure_relSetPreimage hR hr_meas hlift him]
  refine measure_mono fun x hx ↦ ?_
  exact ⟨relFun R hR x, ⟨x, hx, relFun_mem R hR x⟩, relFun_mem R hR x⟩

end Relations

/-! ### Example 2: Uniform Lifting on `|x| = y` -/

section ExampleLifting

/-- The relation $\mathcal{R} = \{(x, y) \in \mathbb{R} \times \mathbb{R}_{\ge 0} \mid |x| = y\}$
from `example:lifting`. -/
def exampleLiftingRel : Set (ℝ × {y : ℝ // 0 ≤ y}) :=
  {p | |p.1| = p.2.1}

/-- The uniform distribution $\Delta = U(-1, 1)$ on $\mathbb{R}$. -/
noncomputable def exampleLiftingDelta : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Ioo (-1 : ℝ) 1)

/-- The uniform distribution $\Theta = U(0, 1)$ on $\mathbb{R}_{\ge 0}$. -/
noncomputable def exampleLiftingTheta : Measure {y : ℝ // 0 ≤ y} :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).comap Subtype.val

/-- The uniform distribution $\Delta = U(-1, 1)$ is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_exampleLiftingDelta :
    IsProbabilityMeasure exampleLiftingDelta := by
  refine ⟨?_⟩
  rw [exampleLiftingDelta, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma exampleLifting_abs_map :
    exampleLiftingDelta.map (fun x : ℝ ↦ (⟨|x|, abs_nonneg x⟩ : {y : ℝ // 0 ≤ y})) =
      exampleLiftingTheta := by
  have habs_meas : Measurable (fun x : ℝ ↦ (⟨|x|, abs_nonneg x⟩ : {y : ℝ // 0 ≤ y})) :=
    continuous_abs.measurable.subtype_mk
  have hemb : MeasurableEmbedding (Subtype.val : {y : ℝ // 0 ≤ y} → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  have h1 :
      (exampleLiftingDelta.map (fun x : ℝ ↦ (⟨|x|, abs_nonneg x⟩ : {y : ℝ // 0 ≤ y}))).map
        Subtype.val = exampleLiftingDelta.map (fun x : ℝ ↦ |x|) :=
    Measure.map_map measurable_subtype_coe habs_meas
  have h2 : exampleLiftingTheta.map Subtype.val = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    rw [exampleLiftingTheta, hemb.map_comap,
      Measure.restrict_restrict hemb.measurableSet_range]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_range, Subtype.exists, exists_prop,
      exists_eq_right, mem_Ioo, and_iff_right_iff_imp]
    exact fun hx ↦ le_of_lt hx.1
  have hreal : exampleLiftingDelta.map (fun x : ℝ ↦ |x|) = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    have : IsProbabilityMeasure exampleLiftingDelta := isProbabilityMeasure_exampleLiftingDelta
    have : IsProbabilityMeasure (exampleLiftingDelta.map (fun x : ℝ ↦ |x|)) :=
      ⟨by rw [Measure.map_apply continuous_abs.measurable MeasurableSet.univ,
        preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
      norm_num
    refine Measure.ext_of_Iic _ _ fun c ↦ ?_
    rw [Measure.map_apply continuous_abs.measurable measurableSet_Iic,
      exampleLiftingDelta, smul_apply, smul_eq_mul,
      Measure.restrict_apply (continuous_abs.measurable measurableSet_Iic),
      Measure.restrict_apply measurableSet_Iic]
    by_cases hc0 : c < 0
    · have hpre : (fun x : ℝ ↦ |x|) ⁻¹' Iic c = ∅ := by
        ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le hc0 (abs_nonneg x)
      have hinter : Iic c ∩ Ioo (0 : ℝ) 1 = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
        intro hxc hx0; linarith
      rw [hpre, empty_inter, measure_empty, mul_zero, hinter, measure_empty]
    · push Not at hc0
      by_cases hc1 : c < 1
      · have hpre : ((fun x : ℝ ↦ |x|) ⁻¹' Iic c) ∩ Ioo (-1 : ℝ) 1 = Icc (-c) c := by
          ext x
          simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Icc, abs_le]
          refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith, by linarith⟩⟩
        have hinter : Iic c ∩ Ioo (0 : ℝ) 1 = Ioc 0 c := by
          ext x
          simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
          refine ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, by linarith⟩⟩
        rw [hpre, hinter, Real.volume_Icc, Real.volume_Ioc]
        have hlin : c - -c = 2 * c := by ring
        rw [hlin, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
          ← mul_assoc]
        norm_num
        rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      · push Not at hc1
        have hpre : ((fun x : ℝ ↦ |x|) ⁻¹' Iic c) ∩ Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
          ext x
          simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, abs_le, and_iff_right_iff_imp]
          intro hx; constructor <;> linarith
        have hinter : Iic c ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
          ext x
          simp only [mem_inter_iff, mem_Iic, mem_Ioo, and_iff_right_iff_imp]
          intro hx; linarith
        rw [hpre, hinter, Real.volume_Ioo, Real.volume_Ioo]
        norm_num
        exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  rw [← hemb.comap_map (exampleLiftingDelta.map _), h1, hreal, ← h2, hemb.comap_map]

/-- The uniform distribution $\Theta = U(0, 1)$ is a probability measure on $\mathbb{R}_{\ge 0}$. -/
theorem isProbabilityMeasure_exampleLiftingTheta :
    IsProbabilityMeasure exampleLiftingTheta := by
  have : IsProbabilityMeasure exampleLiftingDelta := isProbabilityMeasure_exampleLiftingDelta
  have habs_meas : Measurable (fun x : ℝ ↦ (⟨|x|, abs_nonneg x⟩ : {y : ℝ // 0 ≤ y})) :=
    continuous_abs.measurable.subtype_mk
  exact ⟨by rw [← exampleLifting_abs_map, Measure.map_apply habs_meas MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- The uniform distribution $\Delta = U(-1, 1)$ packaged as a `ProbabilityMeasure ℝ`. -/
noncomputable def exampleLiftingDeltaProba : ProbabilityMeasure ℝ :=
  ⟨exampleLiftingDelta, isProbabilityMeasure_exampleLiftingDelta⟩

/-- The uniform distribution $\Theta = U(0, 1)$ packaged as a
`ProbabilityMeasure {y : ℝ // 0 ≤ y}`. -/
noncomputable def exampleLiftingThetaProba : ProbabilityMeasure {y : ℝ // 0 ≤ y} :=
  ⟨exampleLiftingTheta, isProbabilityMeasure_exampleLiftingTheta⟩

/-- Formalization of `example:lifting`: $U(-1, 1)$ and $U(0, 1)$ are related by the lifting of
$\mathcal{R} = \{(x, y) \in \mathbb{R} \times \mathbb{R}_{\ge 0} \mid |x| = y\}$. -/
theorem example_lifting_liftedRel :
    LiftedRel exampleLiftingRel exampleLiftingDelta exampleLiftingTheta := by
  have : IsProbabilityMeasure exampleLiftingDelta := isProbabilityMeasure_exampleLiftingDelta
  have habs_meas : Measurable (fun x : ℝ ↦ (⟨|x|, abs_nonneg x⟩ : {y : ℝ // 0 ≤ y})) :=
    continuous_abs.measurable.subtype_mk
  exact liftedRel_of_map_eq habs_meas exampleLifting_abs_map (fun _ ↦ rfl)

end ExampleLifting

/-! ### Continuous MDPs, Markov Policies, and Trajectory Measures -/

section ContinuousMDP

/-- A continuous Markov decision process $\mathcal{D} = (\mathbb{X}, \bar{x}, \mathbb{U},
\mathbb{T}, \mathbb{L}, h)$ (`def:MDP`). The Polish and Borel assumptions on `X` and `U`,
finiteness of `L`, Markov property `[IsMarkovKernel D.kernel]`, and measurability of `D.label`
are carried as standard typeclass and theorem hypotheses. -/
@[ext]
structure MDP (X U L : Type*) [MeasurableSpace X] [MeasurableSpace U] where
  /-- Initial state distribution $\bar{x} \in \mathcal{P}(\mathbb{X})$. -/
  initState : ProbabilityMeasure X
  /-- Stochastic transition kernel $\mathbb{T}(\cdot \mid x, u)$. -/
  kernel : Kernel (X × U) X
  /-- State labelling function $h : \mathbb{X} \to 2^{\mathbb{L}}$. -/
  label : X → Set L

/-- A Markov policy $\mu = (\mu_0, \mu_1, \dots)$ (`def:policy`), where each
$\mu_k : \mathbb{X} \to \mathcal{P}(\mathbb{U})$ is a universally measurable Markov kernel. -/
abbrev MarkovPolicy (X U : Type*) [MeasurableSpace X] [MeasurableSpace U] :=
  ℕ → Kernel[universallyMeasurable X] X U

/-- Construct a Markov policy from universally measurable maps
`f k : X → ProbabilityMeasure U`. -/
noncomputable def MarkovPolicy.ofProba {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (f : ℕ → X → ProbabilityMeasure U)
    (hf : ∀ k, @Measurable X (ProbabilityMeasure U) (universallyMeasurable X) inferInstance (f k)) :
    MarkovPolicy X U :=
  fun k ↦ Kernel.ofUnivProba (f k) (hf k)

instance instIsMarkovKernelMarkovPolicyOfProba {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] (f : ℕ → X → ProbabilityMeasure U)
    (hf : ∀ k, @Measurable X (ProbabilityMeasure U) (universallyMeasurable X) inferInstance (f k))
    (k : ℕ) :
    IsMarkovKernel (MarkovPolicy.ofProba f hf k) :=
  Kernel.instIsMarkovKernelOfUnivProba (f k) (hf k)

@[simp]
theorem MarkovPolicy.ofProba_apply {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (f : ℕ → X → ProbabilityMeasure U)
    (hf : ∀ k, @Measurable X (ProbabilityMeasure U) (universallyMeasurable X) inferInstance (f k))
    (k : ℕ) (x : X) :
    MarkovPolicy.ofProba f hf k x = (f k x : Measure U) :=
  rfl

/-- View a Markov policy as a sequence of universally measurable maps into
`ProbabilityMeasure U`. -/
noncomputable def MarkovPolicy.toProba {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)] (k : ℕ) (x : X) :
    ProbabilityMeasure U :=
  ⟨μ k x, inferInstance⟩

theorem MarkovPolicy.measurable_toProba {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)] (k : ℕ) :
    @Measurable X (ProbabilityMeasure U) (universallyMeasurable X) inferInstance (μ.toProba k) :=
  Kernel.measurable_universallyMeasurable_kernel_toProbabilityMeasure (μ k)

/-- Construct a deterministic Markov policy from universally measurable state-feedback maps
`u k : X → U`. -/
noncomputable def MarkovPolicy.deterministic {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (u : ℕ → X → U)
    (hu : ∀ k, @Measurable X U (universallyMeasurable X) inferInstance (u k)) :
    MarkovPolicy X U :=
  fun k ↦ @Kernel.deterministic X U (universallyMeasurable X) inferInstance (u k) (hu k)

instance instIsMarkovKernelMarkovPolicyDeterministic {X U : Type*} [MeasurableSpace X]
    [MeasurableSpace U] (u : ℕ → X → U)
    (hu : ∀ k, @Measurable X U (universallyMeasurable X) inferInstance (u k)) (k : ℕ) :
    IsMarkovKernel (MarkovPolicy.deterministic u hu k) := by
  dsimp only [MarkovPolicy.deterministic]
  infer_instance

@[simp]
theorem MarkovPolicy.deterministic_apply {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (u : ℕ → X → U)
    (hu : ∀ k, @Measurable X U (universallyMeasurable X) inferInstance (u k)) (k : ℕ) (x : X) :
    MarkovPolicy.deterministic u hu k x = Measure.dirac (u k x) :=
  rfl

namespace MDP

variable {X U L : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- One-step closed-loop transition kernel of MDP `D` at time `k` under Markov policy `μ`. -/
noncomputable def stepKernel (D : MDP X U L) (μ : MarkovPolicy X U)
    [∀ k, IsMarkovKernel (μ k)] (k : ℕ) :
    Kernel[universallyMeasurable X] X X :=
  Kernel.univCompKernel (μ k) D.kernel

instance instIsMarkovKernelStepKernel (D : MDP X U L) [IsMarkovKernel D.kernel]
    (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)] (k : ℕ) :
    IsMarkovKernel (D.stepKernel μ k) :=
  Kernel.instIsMarkovKernelUnivCompKernel (μ k) D.kernel

@[simp]
theorem stepKernel_apply (D : MDP X U L) (μ : MarkovPolicy X U)
    [∀ k, IsMarkovKernel (μ k)] (k : ℕ) (x : X) :
    D.stepKernel μ k x =
      (D.kernel.comap (fun u ↦ (x, u)) measurable_prodMk_left) ∘ₘ (μ k x) :=
  rfl

theorem stepKernel_apply_set (D : MDP X U L) (μ : MarkovPolicy X U)
    [∀ k, IsMarkovKernel (μ k)] (k : ℕ) (x : X) {A : Set X} (hA : MeasurableSet A) :
    D.stepKernel μ k x A = ∫⁻ u, D.kernel (x, u) A ∂(μ k x) := by
  rw [stepKernel_apply]
  let κ' := D.kernel.comap (fun u ↦ (x, u)) measurable_prodMk_left
  change (μ k x).bind κ' A = _
  rw [Measure.bind_apply hA κ'.measurable.aemeasurable]
  exact lintegral_congr fun u ↦ by simp [κ', Kernel.comap_apply]

/-- History-indexed step kernel lifting `D.stepKernel μ k` to finite-horizon state prefixes. -/
noncomputable def histStepKernel (D : MDP X U L) (μ : MarkovPolicy X U)
    [∀ k, IsMarkovKernel (μ k)] (k : ℕ) :
    Kernel[universallyMeasurable (Π _ : Finset.Iic k, X)] (Π _ : Finset.Iic k, X) X :=
  @Kernel.comap X X (universallyMeasurable X) inferInstance
    (Π _ : Finset.Iic k, X) (universallyMeasurable _) (D.stepKernel μ k)
    (fun h ↦ h ⟨k, Finset.mem_Iic.mpr le_rfl⟩)
    ((measurable_pi_apply _).universallyMeasurable)

instance instIsMarkovKernelHistStepKernel (D : MDP X U L) [IsMarkovKernel D.kernel]
    (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)] (k : ℕ) :
    IsMarkovKernel (D.histStepKernel μ k) :=
  ⟨fun h ↦ by
    dsimp only [histStepKernel]
    rw [Kernel.comap_apply]
    exact (instIsMarkovKernelStepKernel D μ k).isProbabilityMeasure _⟩

@[simp]
theorem histStepKernel_apply (D : MDP X U L) (μ : MarkovPolicy X U)
    [∀ k, IsMarkovKernel (μ k)] (k : ℕ) (h : Π _ : Finset.Iic k, X) :
    D.histStepKernel μ k h = D.stepKernel μ k (h ⟨k, Finset.mem_Iic.mpr le_rfl⟩) := by
  dsimp only [histStepKernel]
  rw [Kernel.comap_apply]

/-- Closed-loop trajectory probability measure $\mathbb{P}_{\mathcal{D}}^{\mu}$ on
$\Omega = \mathbb{N} \to \mathbb{X}$ for MDP `D` under Markov policy `μ`. -/
noncomputable def trajMeasure [CountablyGenerated X] (D : MDP X U L)
    [IsMarkovKernel D.kernel] (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)] :
    Measure (ℕ → X) :=
  @Kernel.univTrajMeasure (fun _ : ℕ ↦ X) _ _ D.initState.1 D.initState.2
    (D.histStepKernel μ) (fun k ↦ instIsMarkovKernelHistStepKernel D μ k)

instance instIsProbabilityMeasureTrajMeasure [CountablyGenerated X] (D : MDP X U L)
    [IsMarkovKernel D.kernel] (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)] :
    IsProbabilityMeasure (D.trajMeasure μ) :=
  @Kernel.isProbabilityMeasure_univTrajMeasure (fun _ : ℕ ↦ X) _ _ D.initState.1 D.initState.2
    (D.histStepKernel μ) (fun k ↦ instIsMarkovKernelHistStepKernel D μ k)

/-- Labelling trajectory map $(x_0, x_1, \dots) \mapsto (h(x_0), h(x_1), \dots)$. -/
def labelTraj (D : MDP X U L) (x : ℕ → X) : ℕ → Set L :=
  fun k ↦ D.label (x k)

theorem measurable_labelTraj (D : MDP X U L) (hD : Measurable D.label) :
    Measurable D.labelTraj :=
  measurable_pi_iff.mpr fun k ↦ hD.comp (measurable_pi_apply k)

/-- Distribution of state-label trajectories $\{h(x_k)\}_{k \in \mathbb{N}}$ under
$\mathbb{P}_{\mathcal{D}}^{\mu}$. -/
noncomputable def labelTrajMeasure [CountablyGenerated X] (D : MDP X U L)
    [IsMarkovKernel D.kernel] (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)] :
    Measure (ℕ → Set L) :=
  (D.trajMeasure μ).map D.labelTraj

theorem labelTrajMeasure_apply [CountablyGenerated X] (D : MDP X U L)
    [IsMarkovKernel D.kernel] (μ : MarkovPolicy X U) [∀ k, IsMarkovKernel (μ k)]
    (hD : Measurable D.label) {φ : Set (ℕ → Set L)} (hφ : MeasurableSet φ) :
    D.labelTrajMeasure μ φ = D.trajMeasure μ {x | D.labelTraj x ∈ φ} :=
  Measure.map_apply (D.measurable_labelTraj hD) hφ

/-- A *sampled execution* (`main_CDC.tex` line 162) of MDP `D` under policy `μ` is a state
sequence `x : ℕ → X` satisfying $x_{k+1} \in \mathrm{support}(\mathbb{T}(\cdot \mid x_k,
\mu_k(x_k)))$ at every step `k`. -/
def IsSampledExecution [TopologicalSpace X] (D : MDP X U L) (μ : MarkovPolicy X U)
    [∀ k, IsMarkovKernel (μ k)] (x : ℕ → X) : Prop :=
  ∀ k : ℕ, x (k + 1) ∈ (D.stepKernel μ k (x k)).support

theorem isSampledExecution_def [TopologicalSpace X] (D : MDP X U L) (μ : MarkovPolicy X U)
    [∀ k, IsMarkovKernel (μ k)] (x : ℕ → X) :
    D.IsSampledExecution μ x ↔ ∀ k : ℕ, x (k + 1) ∈ (D.stepKernel μ k (x k)).support :=
  Iff.rfl

end MDP

end ContinuousMDP

/-! ### Probabilistic Simulation Relations and PSR Policy Refinement -/

section ProbabilisticSimulation

/-- Probabilistic simulation relation (PSR) from $\mathcal{D}_2$ to $\mathcal{D}_1$
($\mathcal{D}_2 \preceq \mathcal{D}_1$, `def:PSR`). -/
def IsPSR {X₁ U₁ X₂ U₂ L : Type*} [MeasurableSpace X₁] [MeasurableSpace U₁]
    [MeasurableSpace X₂] [MeasurableSpace U₂]
    (D₁ : MDP X₁ U₁ L) (D₂ : MDP X₂ U₂ L) (R : Set (X₁ × X₂)) : Prop :=
  IsSingleValuedRel R ∧
    LiftedRel R D₁.initState.1 D₂.initState.1 ∧
    (∀ x₁ x₂, (x₁, x₂) ∈ R → ∀ u₂ : U₂, ∃ u₁ : U₁,
      LiftedRel R (D₁.kernel (x₁, u₁)) (D₂.kernel (x₂, u₂))) ∧
    (∀ x₁ x₂, (x₁, x₂) ∈ R → D₁.label x₁ = D₂.label x₂)

theorem isPSR_def {X₁ U₁ X₂ U₂ L : Type*} [MeasurableSpace X₁] [MeasurableSpace U₁]
    [MeasurableSpace X₂] [MeasurableSpace U₂]
    (D₁ : MDP X₁ U₁ L) (D₂ : MDP X₂ U₂ L) (R : Set (X₁ × X₂)) :
    IsPSR D₁ D₂ R ↔
      IsSingleValuedRel R ∧
      LiftedRel R D₁.initState.1 D₂.initState.1 ∧
      (∀ x₁ x₂, (x₁, x₂) ∈ R → ∀ u₂ : U₂, ∃ u₁ : U₁,
        LiftedRel R (D₁.kernel (x₁, u₁)) (D₂.kernel (x₂, u₂))) ∧
      (∀ x₁ x₂, (x₁, x₂) ∈ R → D₁.label x₁ = D₂.label x₂) :=
  Iff.rfl

/-- Jankov–von Neumann measurable selector for a PSR `IsPSR D₁ D₂ R`: there exists a universally
measurable map $\sigma : \mathbb{X}_1 \times \mathbb{U}_2 \to \mathbb{U}_1$ preserving the lifted
transition kernels at every $(x_1, u_2) \in \mathbb{X}_1 \times \mathbb{U}_2$. -/
theorem exists_univMeasurable_psr_selector {X₁ U₁ X₂ U₂ L : Type*}
    [TopologicalSpace X₁] [PolishSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace U₁] [PolishSpace U₁] [MeasurableSpace U₁] [BorelSpace U₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [TopologicalSpace U₂] [PolishSpace U₂] [MeasurableSpace U₂] [BorelSpace U₂]
    (D₁ : MDP X₁ U₁ L) [IsMarkovKernel D₁.kernel]
    (D₂ : MDP X₂ U₂ L) [IsMarkovKernel D₂.kernel]
    {R : Set (X₁ × X₂)} (hR_meas : MeasurableSet R) (hPSR : IsPSR D₁ D₂ R) :
    ∃ σ : X₁ × U₂ → U₁,
      @Measurable (X₁ × U₂) U₁ (universallyMeasurable _) _ σ ∧
      ∀ x₁ u₂,
        LiftedRel R (D₁.kernel (x₁, σ (x₁, u₂)))
          (D₂.kernel (relFun R hPSR.1 x₁, u₂)) := by
  by_cases hU₂ : Nonempty U₂
  · let r : X₁ → X₂ := relFun R hPSR.1
    have hr_meas : Measurable r := measurable_relFun_of_measurableSet hR_meas hPSR.1
    have hX₁ : Nonempty X₁ := @Measure.nonempty_of_neZero X₁ _ D₁.initState.1
      (@IsProbabilityMeasure.neZero X₁ _ D₁.initState.1 D₁.initState.2)
    have hU₁ : Nonempty U₁ := by
      obtain ⟨x₁⟩ := hX₁
      obtain ⟨u₂⟩ := hU₂
      obtain ⟨u₁, _⟩ := hPSR.2.2.1 x₁ (r x₁) (relFun_mem R hPSR.1 x₁) u₂
      exact ⟨u₁⟩
    let κ₁ : Kernel (X₁ × U₁) X₂ := D₁.kernel.map r
    have : IsMarkovKernel κ₁ := Kernel.IsMarkovKernel.map D₁.kernel hr_meas
    let f₁ : (X₁ × U₂) × U₁ → ProbabilityMeasure X₂ :=
      fun p ↦ ⟨κ₁ (p.1.1, p.2), inferInstance⟩
    let f₂ : (X₁ × U₂) × U₁ → ProbabilityMeasure X₂ :=
      fun p ↦ ⟨D₂.kernel (r p.1.1, p.1.2), inferInstance⟩
    have hf₁ : Measurable f₁ :=
      κ₁.measurable.subtype_mk.comp (measurable_fst.fst.prodMk measurable_snd)
    have hf₂ : Measurable f₂ :=
      D₂.kernel.measurable.subtype_mk.comp
        ((hr_meas.comp measurable_fst.fst).prodMk measurable_fst.snd)
    let G : Set ((X₁ × U₂) × U₁) := {p | f₁ p = f₂ p}
    have hG_meas : MeasurableSet G :=
      measurableSet_diagonal.preimage (hf₁.prodMk hf₂)
    obtain ⟨σ, hσ_univ, hσG⟩ :=
      @AnalyticSet.exists_universallyMeasurable_uniformization (X₁ × U₂) U₁ _ _ _ _ _ _ _ hU₁
        G hG_meas.analyticSet
    refine ⟨σ, hσ_univ, fun x₁ u₂ ↦ ?_⟩
    have hex : (x₁, u₂) ∈ Prod.fst '' G := by
      obtain ⟨u₁, hu₁⟩ := hPSR.2.2.1 x₁ (r x₁) (relFun_mem R hPSR.1 x₁) u₂
      refine ⟨((x₁, u₂), u₁), ?_, rfl⟩
      simp only [G, Set.mem_ofPred_eq]
      apply Subtype.ext
      simp only [f₁, f₂, κ₁, Kernel.map_apply _ hr_meas]
      exact liftedRel_map_eq hPSR.1 hr_meas hu₁
    have hmem := hσG (x₁, u₂) hex
    simp only [G, Set.mem_ofPred_eq] at hmem
    have hmap : (D₁.kernel (x₁, σ (x₁, u₂))).map r = D₂.kernel (r x₁, u₂) := by
      have hval := congrArg Subtype.val hmem
      simpa only [f₁, f₂, κ₁, Kernel.map_apply _ hr_meas] using hval
    have : IsProbabilityMeasure (D₁.kernel (x₁, σ (x₁, u₂))) := inferInstance
    exact liftedRel_of_map_eq hr_meas hmap (relFun_mem R hPSR.1)
  · refine ⟨fun p ↦ False.elim (hU₂ ⟨p.2⟩), ?_, fun _ u₂ ↦ False.elim (hU₂ ⟨u₂⟩)⟩
    intro s _
    have hempty : (fun p : X₁ × U₂ ↦ False.elim (C := U₁) (hU₂ ⟨p.2⟩)) ⁻¹' s = ∅ := by
      ext p; exact False.elim (hU₂ ⟨p.2⟩)
    rw [hempty]
    exact @MeasurableSet.empty (X₁ × U₂) (universallyMeasurable _)

/-- **PSR Policy Refinement (`thm:PSR_synthesis`)**: if $\mathcal{D}_2 \preceq \mathcal{D}_1$ via
a Borel measurable single-valued relation $R$, then for every Markov policy $\mu_2$ of
$\mathcal{D}_2$, there exists a Markov policy $\mu_1$ of $\mathcal{D}_1$ inducing the exact same
trajectory distribution over label sequences, hence the same probability for every measurable
event $\varphi \subseteq (2^{\mathbb{L}})^{\mathbb{N}}$. -/
theorem psr_policy_refinement {X₁ U₁ X₂ U₂ L : Type*}
    [TopologicalSpace X₁] [PolishSpace X₁] [MeasurableSpace X₁] [BorelSpace X₁]
    [TopologicalSpace U₁] [PolishSpace U₁] [MeasurableSpace U₁] [BorelSpace U₁]
    [TopologicalSpace X₂] [PolishSpace X₂] [MeasurableSpace X₂] [BorelSpace X₂]
    [TopologicalSpace U₂] [PolishSpace U₂] [MeasurableSpace U₂] [BorelSpace U₂]
    (D₁ : MDP X₁ U₁ L) [IsMarkovKernel D₁.kernel] (hD₁_label : Measurable D₁.label)
    (D₂ : MDP X₂ U₂ L) [IsMarkovKernel D₂.kernel] (hD₂_label : Measurable D₂.label)
    {R : Set (X₁ × X₂)} (hR_meas : MeasurableSet R) (hPSR : IsPSR D₁ D₂ R)
    (μ₂ : MarkovPolicy X₂ U₂) [∀ k, IsMarkovKernel (μ₂ k)] :
    ∃ (μ₁ : MarkovPolicy X₁ U₁) (_ : ∀ k, IsMarkovKernel (μ₁ k)),
      D₁.labelTrajMeasure μ₁ = D₂.labelTrajMeasure μ₂ ∧
      ∀ φ : Set (ℕ → Set L), MeasurableSet φ →
        D₁.trajMeasure μ₁ {x | D₁.labelTraj x ∈ φ} =
          D₂.trajMeasure μ₂ {x | D₂.labelTraj x ∈ φ} := by
  let r : X₁ → X₂ := relFun R hPSR.1
  have hr_meas : Measurable r := measurable_relFun_of_measurableSet hR_meas hPSR.1
  obtain ⟨σ, hσ_univ, hσ⟩ := exists_univMeasurable_psr_selector D₁ D₂ hR_meas hPSR
  let κ₂ : ℕ → Kernel[universallyMeasurable X₁] X₁ U₂ := fun k ↦
    @Kernel.comap X₂ U₂ (universallyMeasurable X₂) inferInstance
      X₁ (universallyMeasurable X₁) (μ₂ k) r hr_meas.universallyMeasurable
  have hκ₂_markov (k : ℕ) : IsMarkovKernel (κ₂ k) :=
    ⟨fun x₁ ↦ by
      dsimp only [κ₂]
      rw [Kernel.comap_apply]
      exact (‹∀ k, IsMarkovKernel (μ₂ k)› k).isProbabilityMeasure _⟩
  let μ₁ : MarkovPolicy X₁ U₁ := fun k ↦ Kernel.mapUnivProd (κ₂ k) σ hσ_univ
  have hμ₁_markov (k : ℕ) : IsMarkovKernel (μ₁ k) :=
    Kernel.instIsMarkovKernelMapUnivProd (κ₂ k) σ hσ_univ
  have hinit : D₁.initState.1.map r = D₂.initState.1 :=
    liftedRel_map_eq hPSR.1 hr_meas hPSR.2.1
  have hstep : ∀ (k : ℕ) (h : Π _ : Finset.Iic k, X₁),
      (D₁.histStepKernel μ₁ k h).map r =
        D₂.histStepKernel μ₂ k (fun i ↦ r (h i)) := by
    intro k h
    let x₁ : X₁ := h ⟨k, Finset.mem_Iic.mpr le_rfl⟩
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply hr_meas hB]
    dsimp only [MDP.histStepKernel]
    rw [Kernel.comap_apply, Kernel.comap_apply,
      D₁.stepKernel_apply_set μ₁ k x₁ (hr_meas hB),
      D₂.stepKernel_apply_set μ₂ k (r x₁) hB]
    have hker1 : Measurable (fun u₁ : U₁ ↦ D₁.kernel (x₁, u₁) (r ⁻¹' B)) :=
      (D₁.kernel.measurable_coe (hr_meas hB)).comp measurable_prodMk_left
    have hσ_slice : @Measurable U₂ U₁ (universallyMeasurable U₂) inferInstance
        (fun u₂ : U₂ ↦ σ (x₁, u₂)) :=
      hσ_univ.comp
        ((@measurable_prodMk_left X₁ U₂ inferInstance inferInstance x₁).universallyMeasurable)
    have hcomp : @Measurable U₂ ℝ≥0∞ (universallyMeasurable U₂) inferInstance
        (fun u₂ : U₂ ↦ D₁.kernel (x₁, σ (x₁, u₂)) (r ⁻¹' B)) :=
      hker1.comp hσ_slice
    have hκ₂_eq : κ₂ k x₁ = μ₂ k (r x₁) := by
      dsimp only [κ₂]; rw [Kernel.comap_apply]
    dsimp only [μ₁]
    rw [Kernel.lintegral_mapUnivProd (κ₂ k) σ hσ_univ x₁ hker1,
      lintegral_toUniversallyMeasurable (κ₂ k x₁) hcomp, hκ₂_eq]
    refine lintegral_congr fun u₂ ↦ ?_
    have hmap_u₂ := liftedRel_map_eq hPSR.1 hr_meas (hσ x₁ u₂)
    rw [← Measure.map_apply hr_meas hB, hmap_u₂]
  let mapR : (ℕ → X₁) → (ℕ → X₂) := fun x n ↦ r (x n)
  have hmapR : Measurable mapR :=
    measurable_pi_iff.mpr fun n ↦ hr_meas.comp (measurable_pi_apply n)
  have htraj : (D₁.trajMeasure μ₁).map mapR = D₂.trajMeasure μ₂ :=
    @Kernel.univTrajMeasure_map_eq (fun _ : ℕ ↦ X₁) (fun _ : ℕ ↦ X₂) _ _ _ _
      D₁.initState.1 D₁.initState.2 D₂.initState.1 D₂.initState.2
      (D₁.histStepKernel μ₁) (fun k ↦ MDP.instIsMarkovKernelHistStepKernel D₁ μ₁ k)
      (D₂.histStepKernel μ₂) (fun k ↦ MDP.instIsMarkovKernelHistStepKernel D₂ μ₂ k)
      (fun _ ↦ r) (fun _ ↦ hr_meas) hinit hstep
  have hlabel_comp : D₁.labelTraj = D₂.labelTraj ∘ mapR := by
    funext x k
    exact hPSR.2.2.2 (x k) (r (x k)) (relFun_mem R hPSR.1 (x k))
  have hlabel_eq : D₁.labelTrajMeasure μ₁ = D₂.labelTrajMeasure μ₂ := by
    rw [MDP.labelTrajMeasure, MDP.labelTrajMeasure, hlabel_comp,
      ← Measure.map_map (D₂.measurable_labelTraj hD₂_label) hmapR, htraj]
  refine ⟨μ₁, hμ₁_markov, hlabel_eq, fun φ hφ ↦ ?_⟩
  rw [← D₁.labelTrajMeasure_apply μ₁ hD₁_label hφ,
    ← D₂.labelTrajMeasure_apply μ₂ hD₂_label hφ, hlabel_eq]

private def psrWitnessMap : Fin 3 → Bool :=
  fun x ↦ decide (x = 2)

private def psrWitnessR : Set (Fin 3 × Bool) :=
  {p | psrWitnessMap p.1 = p.2}

private noncomputable def psrWitnessDist₁ (x : Fin 3) : Measure (Fin 3) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (if x = 1 then (1 : Fin 3) else 0) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac 2

private noncomputable def psrWitnessDist₂ : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_psrWitnessDist₁ (x : Fin 3) :
    IsProbabilityMeasure (psrWitnessDist₁ x) := by
  refine ⟨?_⟩
  simp only [psrWitnessDist₁, add_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma isProbabilityMeasure_psrWitnessDist₂ :
    IsProbabilityMeasure psrWitnessDist₂ := by
  refine ⟨?_⟩
  simp only [psrWitnessDist₂, add_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma psrWitnessDist₁_map (x : Fin 3) :
    (psrWitnessDist₁ x).map psrWitnessMap = psrWitnessDist₂ := by
  rw [psrWitnessDist₁, psrWitnessDist₂, Measure.map_add _ _ (measurable_of_countable _),
    Measure.map_smul, Measure.map_smul, Measure.map_dirac, Measure.map_dirac]
  · fin_cases x <;> rfl
  · exact (measurable_of_countable _).aemeasurable
  · exact (measurable_of_countable _).aemeasurable

private noncomputable def psrWitnessD₁ : MDP (Fin 3) PUnit.{1} Bool where
  initState := ⟨psrWitnessDist₁ 0, isProbabilityMeasure_psrWitnessDist₁ 0⟩
  kernel := ⟨fun p ↦ psrWitnessDist₁ p.1, measurable_of_countable _⟩
  label := fun x ↦ {psrWitnessMap x}

private noncomputable def psrWitnessD₂ : MDP Bool PUnit.{1} Bool where
  initState := ⟨psrWitnessDist₂, isProbabilityMeasure_psrWitnessDist₂⟩
  kernel := ⟨fun _ ↦ psrWitnessDist₂, measurable_of_countable _⟩
  label := fun b ↦ {b}

/-- Non-vacuity witness for `psr_policy_refinement`: concrete non-singleton Polish Borel MDPs
`D₁ : MDP (Fin 3) PUnit.{1} Bool` and `D₂ : MDP Bool PUnit.{1} Bool` related by a non-identity
state-merging Borel PSR `R` (merging `0, 1 : Fin 3` to `false : Bool` and `2 : Fin 3` to
`true : Bool`) with `1/2`–`1/2` stochastic transitions and distinct labels `{false}` and `{true}`,
for which `psr_policy_refinement` produces a refining Markov policy `μ₁` matching the label
trajectory distribution of `μ₂`. -/
theorem psr_policy_refinement_nonvacuous :
    ∃ (D₁ : MDP (Fin 3) PUnit.{1} Bool) (_ : IsMarkovKernel D₁.kernel)
      (D₂ : MDP Bool PUnit.{1} Bool) (_ : IsMarkovKernel D₂.kernel)
      (R : Set (Fin 3 × Bool)) (μ₂ : MarkovPolicy Bool PUnit.{1})
      (_ : ∀ k, IsMarkovKernel (μ₂ k)),
      ¬ Subsingleton (Fin 3) ∧ ¬ Subsingleton Bool ∧
      (0, false) ∈ R ∧ (1, false) ∈ R ∧ (2, true) ∈ R ∧
      D₁.label 0 = {false} ∧ D₁.label 2 = {true} ∧ D₁.label 0 ≠ D₁.label 2 ∧
      D₁.kernel (0, ()) {0} = 1 / 2 ∧ D₁.kernel (0, ()) {2} = 1 / 2 ∧
      D₂.kernel (false, ()) {false} = 1 / 2 ∧ D₂.kernel (false, ()) {true} = 1 / 2 ∧
      IsMarkovKernel D₁.kernel ∧ Measurable D₁.label ∧
      IsMarkovKernel D₂.kernel ∧ Measurable D₂.label ∧
      MeasurableSet R ∧ IsPSR D₁ D₂ R ∧
      ∃ (μ₁ : MarkovPolicy (Fin 3) PUnit.{1}) (_ : ∀ k, IsMarkovKernel (μ₁ k)),
        D₁.labelTrajMeasure μ₁ = D₂.labelTrajMeasure μ₂ := by
  let μ₂ : MarkovPolicy Bool PUnit.{1} :=
    MarkovPolicy.deterministic (fun _ _ ↦ ()) (fun _ ↦ measurable_const)
  have hμ₂ : ∀ k, IsMarkovKernel (μ₂ k) :=
    fun k ↦ instIsMarkovKernelMarkovPolicyDeterministic _ _ k
  have hD₁_ker : IsMarkovKernel psrWitnessD₁.kernel :=
    ⟨fun p ↦ isProbabilityMeasure_psrWitnessDist₁ p.1⟩
  have hD₂_ker : IsMarkovKernel psrWitnessD₂.kernel :=
    ⟨fun _ ↦ isProbabilityMeasure_psrWitnessDist₂⟩
  have hD₁_label : Measurable psrWitnessD₁.label := measurable_of_countable _
  have hD₂_label : Measurable psrWitnessD₂.label := measurable_of_countable _
  have hR_meas : MeasurableSet psrWitnessR := MeasurableSet.of_discrete
  have hPSR : IsPSR psrWitnessD₁ psrWitnessD₂ psrWitnessR := by
    refine ⟨fun x ↦ ⟨psrWitnessMap x, rfl, fun y hy ↦ hy.symm⟩, ?_, ?_, ?_⟩
    · have : IsProbabilityMeasure psrWitnessD₁.initState.1 := psrWitnessD₁.initState.2
      exact liftedRel_of_map_eq (measurable_of_countable _) (psrWitnessDist₁_map 0) (fun _ ↦ rfl)
    · intro x₁ x₂ _ _
      refine ⟨(), ?_⟩
      have : IsProbabilityMeasure (psrWitnessD₁.kernel (x₁, ())) :=
        hD₁_ker.isProbabilityMeasure _
      exact liftedRel_of_map_eq (measurable_of_countable _) (psrWitnessDist₁_map x₁) (fun _ ↦ rfl)
    · intro x₁ x₂ hx
      change {psrWitnessMap x₁} = {x₂}
      rw [hx]
  obtain ⟨μ₁, hμ₁, hlabel_eq, _⟩ :=
    psr_policy_refinement psrWitnessD₁ hD₁_label psrWitnessD₂ hD₂_label hR_meas hPSR μ₂
  refine ⟨psrWitnessD₁, hD₁_ker, psrWitnessD₂, hD₂_ker, psrWitnessR, μ₂, hμ₂,
    fun h ↦ absurd (@Subsingleton.elim (Fin 3) h 0 2) (by decide),
    fun h ↦ absurd (@Subsingleton.elim Bool h false true) (by decide),
    rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_,
    hD₁_ker, hD₁_label, hD₂_ker, hD₂_label, hR_meas, hPSR, μ₁, hμ₁, hlabel_eq⟩
  · intro h
    have hmem : false ∈ psrWitnessD₁.label 0 := rfl
    rw [h] at hmem
    exact Bool.false_ne_true hmem
  · simp [psrWitnessD₁, psrWitnessDist₁]
  · simp [psrWitnessD₁, psrWitnessDist₁]
  · simp [psrWitnessD₂, psrWitnessDist₂]
  · simp [psrWitnessD₂, psrWitnessDist₂]

end ProbabilisticSimulation

end Papers.arxiv_2508_05062

end
