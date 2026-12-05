module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On the regularity of
   generic Hausdorff-type transformations", arXiv:2508.01452, https://arxiv.org/abs/2508.01452,
   DOI: https://doi.org/10.1134/S1995080225616108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.MultiTranslate
public import PaperLib.Topology.Algebra.Group.Braconnier
public import PaperLib.Topology.Compactness.MooreSmithNet
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Constructions
public import Papers.arxiv_2508_01452.Regularity

import PaperLib.MeasureTheory.Integral.VitaliFilter
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Topological Groups, Delsarte Shifts, and Moore--Smith Nets

This module formalizes the topological-group, Delsarte-shift, and Moore--Smith net results of
Section 2 of A. R. Mirotin, "On the regularity of generic Hausdorff-type transformations"
(`arXiv:2508.01452v1`): Hausdorff-type operators over locally compact `σ`-compact groups indexed
by continuous families of Braconnier automorphisms, the generalized shift operator of Delsarte,
and Moore--Smith net regularity, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2508.01452».cocompact_isCountablyGenerated`,
  `Papers.«arxiv-2508.01452».continuous_eval_braconnierAut`,
  `Papers.«arxiv-2508.01452».agreesWithFilter_braconnierAut`,
  `Papers.«arxiv-2508.01452».hausdorff_isRegular_braconnierAut`,
  `Papers.«arxiv-2508.01452».isRegularHausdorff_braconnierAut_iff_of_nontrivial`,
  `Papers.«arxiv-2508.01452».isRegularHausdorff_braconnierAut_iff`, Borel/strongly-measurable
  counterparts (`tendsto_hausdorffTypeOp_braconnierAut_iff`), and
  `Papers.«arxiv-2508.01452».braconnierAut_nontrivial_witness`: regularity characterization and
  non-degenerate joint-hypothesis witness for continuous Braconnier automorphism families on
  locally compact `σ`-compact groups.
- `Papers.«arxiv-2508.01452».delsarteAvgOp`, `Papers.«arxiv-2508.01452».delsarteShiftOp`,
  `Papers.«arxiv-2508.01452».delsarteAvgOp_isRegular_of_sigmaCompact`,
  `Papers.«arxiv-2508.01452».tendsto_delsarteAvgOp_cocompact`,
  `Papers.«arxiv-2508.01452».tendsto_delsarteShiftOp_cocompact`, and
  `Papers.«arxiv-2508.01452».delsarteShiftOp_nontrivial_witness`: Delsarte averaging and
  generalized shift operators for compact subgroups of `BraconnierAut G`, including an
  unconditional proof without `SigmaCompactSpace G` and a bridge to the Braconnier theorem.
- `Papers.«arxiv-2508.01452».IsNetTendstoInfinity`,
  `Papers.«arxiv-2508.01452».HasCountableCofinal`,
  `Papers.«arxiv-2508.01452».MapsInfinityToInfinity`,
  `Papers.«arxiv-2508.01452».tendsto_integral_smul_sub_zero_of_ae_tendsto`,
  `Papers.«arxiv-2508.01452».counterexample_net_singleNetLimit`,
  `Papers.«arxiv-2508.01452».hausdorff_net_tendsto_of_tendsto_cocompact`,
  `Papers.«arxiv-2508.01452».hausdorff_net_tendsto_of_ae_net_tendsto`,
  `Papers.«arxiv-2508.01452».hausdorff_net_tendsto_of_forall_net_tendsto`,
  `Papers.«arxiv-2508.01452».hausdorff_net_iff_of_nontrivial`,
  `Papers.«arxiv-2508.01452».hausdorff_net_iff`,
  `Papers.«arxiv-2508.01452».hausdorff_net_forall_iff_of_nontrivial`, and
  `Papers.«arxiv-2508.01452».hausdorff_net_forall_iff`: net convergence definitions, countable
  cofinal filter countability, the single-net counterexample, and repaired net regularity
  theorems under both topological and universal-net convergence readings.

## Source correspondence

Corresponds to Section 2 (`\ref{group}`, `\ref{delsarte}`, and `\ref{th:3}`) of A. R. Mirotin
(`arXiv:2508.01452v1`).

## Formalization notes

1. In `\ref{th:3}`, assuming `A(u)(∞) = ∞` and single-net convergence `lim_{i ∈ I} f(x_i) = l`
   along one net `(x_i)` does not imply `lim_{i ∈ I} (H_{Φ, A, μ} f)(x_i) = l`
   (`counterexample_net_singleNetLimit`). Repaired versions assume `f → l` along `cocompact S`
   (`hausdorff_net_tendsto_of_tendsto_cocompact`), universal net convergence across all directed
   nets with countable cofinal part (`hausdorff_net_tendsto_of_forall_net_tendsto`,
   `hausdorff_net_forall_iff`), or `μ`-a.e. net convergence `f(A u (x_i)) → l`
   (`hausdorff_net_tendsto_of_ae_net_tendsto`).
-/

@[expose] public section

namespace Papers.arxiv_2508_01452

open Filter MeasureTheory Set Topology TopologicalGroup
open scoped ENNReal Topology

section TopologicalGroupBraconnier

/-- In any weakly locally compact `σ`-compact topological space, the cocompact filter is
countably generated (with a countable basis formed by complements of a `CompactExhaustion`). -/
theorem cocompact_isCountablyGenerated {X : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X] :
    (cocompact X).IsCountablyGenerated := by
  let K := CompactExhaustion.choice X
  have hb : (cocompact X).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (K n)ᶜ :=
    hasBasis_cocompact.to_hasBasis
      (fun s hs ↦ let ⟨n, hn⟩ := K.exists_superset_of_isCompact hs
        ⟨n, trivial, compl_subset_compl.mpr hn⟩)
      fun n _ ↦ ⟨K n, K.isCompact n, Subset.rfl⟩
  exact hb.isCountablyGenerated

/-- For a continuous family `A : Ω → BraconnierAut G` of topological automorphisms, each point
evaluation `u ↦ A u x` is continuous. -/
theorem continuous_eval_braconnierAut {Ω G : Type*} [TopologicalSpace Ω] [Mul G]
    [TopologicalSpace G] {A : Ω → BraconnierAut G} (hA : Continuous A) (x : G) :
    Continuous fun u : Ω ↦ A u x :=
  (continuous_eval_const x).comp hA

/-- Any family `A : Ω → BraconnierAut G` of topological automorphisms agrees with `cocompact G`
everywhere on `Ω`. -/
theorem agreesWithFilter_braconnierAut {Ω G : Type*} [MeasurableSpace Ω] [Mul G]
    [TopologicalSpace G] (A : Ω → BraconnierAut G) (μ : Measure Ω) :
    AgreesWithFilter (fun u x ↦ A u x) μ (cocompact G) := by
  rw [agreesWithFilter_iff]
  exact Eventually.of_forall fun u ↦ (A u).toHomeomorph.map_cocompact

/-- Sufficiency direction of the Braconnier-automorphism regularity theorem for `IsRegularHausdorff`
on a locally compact `σ`-compact group (without requiring `IsTopologicalGroup G` or continuity of
`A`, since `AEStronglyMeasurable` is part of `IsRegularHausdorff`). -/
theorem hausdorff_isRegular_braconnierAut {Ω G 𝕜 V : Type*} [MeasurableSpace Ω]
    [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V]
    {Φ : Ω → G → 𝕜} (A : Ω → BraconnierAut G) {μ : Measure Ω}
    (hΦ_meas : ∀ x : G, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (cocompact G)) (hiii : HasHausdorffCondIII Φ μ)
    (hiv : Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (cocompact G) (𝓝 1)) :
    IsRegularHausdorff Φ (fun u x ↦ A u x) μ (cocompact G) (cocompact G) V := by
  have _ : (cocompact G).IsCountablyGenerated := cocompact_isCountablyGenerated
  exact hausdorff_isRegular_of_conds hΦ_meas (agreesWithFilter_braconnierAut A μ) hi_a hi_b hii
    hiii hiv

/-- Regularity equivalence on a locally compact `σ`-compact group for any fixed nontrivial Banach
space `V`. -/
theorem isRegularHausdorff_braconnierAut_iff_of_nontrivial {Ω G 𝕜 V : Type*} [MeasurableSpace Ω]
    [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V]
    [Nontrivial V] {Φ : Ω → G → 𝕜} (A : Ω → BraconnierAut G) {μ : Measure Ω}
    (hΦ_meas : ∀ x : G, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (cocompact G)) (hiii : HasHausdorffCondIII Φ μ) :
    IsRegularHausdorff Φ (fun u x ↦ A u x) μ (cocompact G) (cocompact G) V ↔
      Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (cocompact G) (𝓝 1) := by
  have _ : (cocompact G).IsCountablyGenerated := cocompact_isCountablyGenerated
  exact isRegularHausdorff_iff_tendsto_integral_one_of_nontrivial hΦ_meas
    (agreesWithFilter_braconnierAut A μ) hi_a hi_b hii hiii

universe u_b in
/-- Regularity equivalence on a locally compact `σ`-compact group across all Banach spaces `V`. -/
theorem isRegularHausdorff_braconnierAut_iff {Ω G : Type*} {𝕜 : Type u_b} [MeasurableSpace Ω]
    [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [SigmaCompactSpace G] [RCLike 𝕜]
    {Φ : Ω → G → 𝕜} (A : Ω → BraconnierAut G) {μ : Measure Ω}
    (hΦ_meas : ∀ x : G, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (cocompact G)) (hiii : HasHausdorffCondIII Φ μ) :
    (∀ (V : Type u_b) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V],
      IsRegularHausdorff Φ (fun u x ↦ A u x) μ (cocompact G) (cocompact G) V) ↔
      Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (cocompact G) (𝓝 1) := by
  have _ : (cocompact G).IsCountablyGenerated := cocompact_isCountablyGenerated
  exact isRegularHausdorff_iff_tendsto_integral_one hΦ_meas
    (agreesWithFilter_braconnierAut A μ) hi_a hi_b hii hiii

/-- Borel/strongly-measurable sufficiency for a continuous Braconnier automorphism family `A` on
a locally compact `σ`-compact group: continuity of `A` supplies Borel measurability of `u ↦ A u x`
so every bounded strongly measurable `f : G → V` satisfies `f (A · x)` is `μ`-a.e. strongly
measurable. -/
theorem tendsto_hausdorffTypeOp_braconnierAut_of_stronglyMeasurable {Ω G 𝕜 V : Type*}
    [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V]
    {Φ : Ω → G → 𝕜} {A : Ω → BraconnierAut G} {μ : Measure Ω} (hA : Continuous A)
    (hΦ_meas : ∀ x : G, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (cocompact G)) (hiii : HasHausdorffCondIII Φ μ)
    (hiv : Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (cocompact G) (𝓝 1))
    {f : G → V} (hf_bdd : ∃ C : ℝ, ∀ y : G, ‖f y‖ ≤ C) (hf_sm : StronglyMeasurable f)
    {l : V} (hfl : Tendsto f (cocompact G) (𝓝 l)) :
    Tendsto (hausdorffTypeOp Φ (fun u x ↦ A u x) μ f) (cocompact G) (𝓝 l) := by
  have hreg : IsRegularHausdorff Φ (fun u x ↦ A u x) μ (cocompact G) (cocompact G) V :=
    hausdorff_isRegular_braconnierAut A hΦ_meas hi_a hi_b hii hiii hiv
  refine hreg f hf_bdd (fun x ↦ ?_) l hfl
  exact (hf_sm.comp_measurable (continuous_eval_braconnierAut hA x).measurable).aestronglyMeasurable

/-- Borel-measurable sufficiency for a continuous Braconnier automorphism family `A` when the
target Banach space `V` is second-countable. -/
theorem tendsto_hausdorffTypeOp_braconnierAut_of_measurable {Ω G 𝕜 V : Type*}
    [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V]
    [MeasurableSpace V] [OpensMeasurableSpace V] [SecondCountableTopology V]
    {Φ : Ω → G → 𝕜} {A : Ω → BraconnierAut G} {μ : Measure Ω} (hA : Continuous A)
    (hΦ_meas : ∀ x : G, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (cocompact G)) (hiii : HasHausdorffCondIII Φ μ)
    (hiv : Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (cocompact G) (𝓝 1))
    {f : G → V} (hf_bdd : ∃ C : ℝ, ∀ y : G, ‖f y‖ ≤ C) (hf_meas : Measurable f)
    {l : V} (hfl : Tendsto f (cocompact G) (𝓝 l)) :
    Tendsto (hausdorffTypeOp Φ (fun u x ↦ A u x) μ f) (cocompact G) (𝓝 l) :=
  tendsto_hausdorffTypeOp_braconnierAut_of_stronglyMeasurable hA hΦ_meas hi_a hi_b hii hiii hiv
    hf_bdd hf_meas.stronglyMeasurable hfl

/-- Borel/strongly-measurable regularity equivalence for a fixed nontrivial Banach space `V` under
a continuous Braconnier automorphism family `A`. -/
theorem tendsto_hausdorffTypeOp_braconnierAut_iff_of_nontrivial {Ω G 𝕜 V : Type*}
    [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V]
    [Nontrivial V] {Φ : Ω → G → 𝕜} {A : Ω → BraconnierAut G} {μ : Measure Ω} (hA : Continuous A)
    (hΦ_meas : ∀ x : G, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (cocompact G)) (hiii : HasHausdorffCondIII Φ μ) :
    (∀ (f : G → V), (∃ C : ℝ, ∀ y : G, ‖f y‖ ≤ C) → StronglyMeasurable f → ∀ l : V,
        Tendsto f (cocompact G) (𝓝 l) →
        Tendsto (hausdorffTypeOp Φ (fun u x ↦ A u x) μ f) (cocompact G) (𝓝 l)) ↔
      Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (cocompact G) (𝓝 1) := by
  refine ⟨fun hreg ↦ ?_, fun hiv f hf_bdd hf_sm l hfl ↦
    tendsto_hausdorffTypeOp_braconnierAut_of_stronglyMeasurable hA hΦ_meas hi_a hi_b hii hiii hiv
      hf_bdd hf_sm hfl⟩
  obtain ⟨l, hl⟩ := exists_ne (0 : V)
  have hconst := hreg (fun _ ↦ l) ⟨‖l‖, fun _ ↦ le_rfl⟩ stronglyMeasurable_const l
    tendsto_const_nhds
  have hnorm_pos : 0 < ‖l‖ := norm_pos_iff.mpr hl
  have hzero : Tendsto (fun x ↦ ‖(∫ u, Φ u x ∂μ - 1) • l‖) (cocompact G) (𝓝 0) := by
    refine (tendsto_iff_dist_tendsto_zero.mp hconst).congr fun x ↦ ?_
    rw [hausdorffTypeOp_const, dist_eq_norm, sub_smul, one_smul]
  have hnorm_tend : Tendsto (fun x ↦ ‖∫ u, Φ u x ∂μ - 1‖) (cocompact G) (𝓝 0) := by
    have hdiv := hzero.div_const ‖l‖
    simp only [norm_smul, mul_div_cancel_right₀ _ hnorm_pos.ne', zero_div] at hdiv
    exact hdiv
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tend

universe u_s in
/-- Borel/strongly-measurable regularity equivalence across all Banach spaces `V` under a
continuous Braconnier automorphism family `A`. -/
theorem tendsto_hausdorffTypeOp_braconnierAut_iff {Ω G : Type*} {𝕜 : Type u_s}
    [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [RCLike 𝕜]
    {Φ : Ω → G → 𝕜} {A : Ω → BraconnierAut G} {μ : Measure Ω} (hA : Continuous A)
    (hΦ_meas : ∀ x : G, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (cocompact G)) (hiii : HasHausdorffCondIII Φ μ) :
    (∀ (V : Type u_s) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V]
        (f : G → V), (∃ C : ℝ, ∀ y : G, ‖f y‖ ≤ C) → StronglyMeasurable f → ∀ l : V,
        Tendsto f (cocompact G) (𝓝 l) →
        Tendsto (hausdorffTypeOp Φ (fun u x ↦ A u x) μ f) (cocompact G) (𝓝 l)) ↔
      Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (cocompact G) (𝓝 1) :=
  ⟨fun h ↦ (tendsto_hausdorffTypeOp_braconnierAut_iff_of_nontrivial (V := 𝕜) hA hΦ_meas hi_a hi_b
      hii hiii).mp (h 𝕜),
    fun hiv _V _ _ _ _ _f hf_bdd hf_sm _l hfl ↦
      tendsto_hausdorffTypeOp_braconnierAut_of_stronglyMeasurable hA hΦ_meas hi_a hi_b hii hiii hiv
        hf_bdd hf_sm hfl⟩

/-- Non-degenerate joint-hypothesis witness for the Braconnier-automorphism regularity theorem:
on `G = Multiplicative ℝ` (noncompact, locally compact, `σ`-compact topological group),
`Ω = Set.Icc (1 : ℝ) 2` with Lebesgue probability measure `Measure.comap Subtype.val volume`,
the non-constant continuous family `u ↦ unitsEquivReal.symm (Units.mk0 u.1 _)` and `Φ ≡ 1`
satisfy every hypothesis of `tendsto_hausdorffTypeOp_braconnierAut_iff`, yielding regularity
on `Multiplicative ℝ`. -/
theorem braconnierAut_nontrivial_witness :
    let G := Multiplicative ℝ
    let _ : MeasurableSpace G := borel G
    let Ω := Set.Icc (1 : ℝ) 2
    let μ : Measure Ω := Measure.comap Subtype.val volume
    let A : Ω → BraconnierAut G := fun u ↦
      BraconnierAut.unitsEquivReal.symm (Units.mk0 u.1 (by linarith [u.2.1]))
    let Φ : Ω → G → ℝ := fun _ _ ↦ 1
    Continuous A ∧ IsProbabilityMeasure μ ∧
      (∀ x : G, AEStronglyMeasurable (fun u ↦ Φ u x) μ) ∧
      HasHausdorffCondI Φ μ ∧ HasHausdorffCondII Φ μ (cocompact G) ∧
      HasHausdorffCondIII Φ μ ∧ Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (cocompact G) (𝓝 1) ∧
      IsRegularHausdorff Φ (fun u x ↦ A u x) μ (cocompact G) (cocompact G) ℝ ∧
      A ⟨1, ⟨le_rfl, by norm_num⟩⟩ ≠ A ⟨2, ⟨by norm_num, le_rfl⟩⟩ := by
  intro G mG Ω μ A Φ
  have _ : BorelSpace G := ⟨rfl⟩
  have hU_cont : Continuous (fun u : Ω ↦ Units.mk0 u.1 (by linarith [u.2.1])) := by
    rw [Units.continuous_iff]
    refine ⟨continuous_subtype_val, ?_⟩
    change Continuous fun u : Ω ↦ u.1⁻¹
    exact continuous_subtype_val.inv₀ fun u ↦ by linarith [u.2.1]
  have hA_cont : Continuous A := BraconnierAut.unitsEquivReal.symm.continuous.comp hU_cont
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, image_univ,
      Subtype.range_coe, Real.volume_Icc]
    norm_num
  have hΦ_meas : ∀ x : G, AEStronglyMeasurable (fun u ↦ Φ u x) μ :=
    fun _ ↦ aestronglyMeasurable_const
  have hia : HasHausdorffCondIa Φ μ := by
    rw [hasHausdorffCondIa_iff]
    simp only [Φ, eNorm_one, lintegral_const, measure_univ, mul_one]
    exact (iSup_le fun _ ↦ le_rfl).trans_lt ENNReal.one_lt_top
  have hib : HasHausdorffCondIb Φ :=
    (hasHausdorffCondIb_iff_exists Φ).mpr fun _ ↦ ⟨1, fun _ ↦ by simp [Φ]⟩
  have hii : HasHausdorffCondII Φ μ (cocompact G) :=
    hasHausdorffCondII_of_isFiniteMeasure Φ (cocompact G)
  have hiii : HasHausdorffCondIII Φ μ := hasHausdorffCondIII_of_bdd ⟨1, fun _ _ ↦ by simp [Φ]⟩
  have hiv : Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (cocompact G) (𝓝 1) := by
    simp only [Φ, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    exact tendsto_const_nhds
  have hreg : IsRegularHausdorff Φ (fun u x ↦ A u x) μ (cocompact G) (cocompact G) ℝ :=
    hausdorff_isRegular_braconnierAut A hΦ_meas hia hib hii hiii hiv
  have hne : A ⟨1, ⟨le_rfl, by norm_num⟩⟩ ≠ A ⟨2, ⟨by norm_num, le_rfl⟩⟩ := by
    intro heq
    have hval := congrArg (fun B : BraconnierAut G ↦ (BraconnierAut.unitsEquivReal B : ℝ)) heq
    simp [A] at hval
  exact ⟨hA_cont, hprob, hΦ_meas, ⟨hia, hib⟩, hii, hiii, hiv, hreg, hne⟩

end TopologicalGroupBraconnier

section DelsarteExample

/-- The averaging Hausdorff-type operator `H_1 f(x) = ∫_Ω f(u(x)) dμ(u)` associated to a compact
subgroup `Ω` of `BraconnierAut G` equipped with normalized Haar probability measure. -/
noncomputable def delsarteAvgOp {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (Ω : Subgroup (BraconnierAut G))
    [CompactSpace Ω] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : G → V) (x : G) : V :=
  let _ : MeasurableSpace Ω := borel Ω
  ∫ u : Ω, f (u.1 x) ∂TopologicalGroup.haarProbMeasure Ω

/-- Definitional unfolding of `delsarteAvgOp`. -/
theorem delsarteAvgOp_def {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (Ω : Subgroup (BraconnierAut G)) [CompactSpace Ω]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : G → V) :
    delsarteAvgOp Ω f = fun x ↦
      let _ : MeasurableSpace Ω := borel Ω
      ∫ u : Ω, f (u.1 x) ∂TopologicalGroup.haarProbMeasure Ω :=
  rfl

/-- Pointwise evaluation of `delsarteAvgOp`. -/
@[simp, grind =]
theorem delsarteAvgOp_apply {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (Ω : Subgroup (BraconnierAut G)) [CompactSpace Ω]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : G → V) (x : G) :
    delsarteAvgOp Ω f x =
      (let _ : MeasurableSpace Ω := borel Ω
      ∫ u : Ω, f (u.1 x) ∂TopologicalGroup.haarProbMeasure Ω) :=
  rfl

/-- Identification of `delsarteAvgOp` with `hausdorffTypeOp` for `Φ ≡ 1`, `A u = u.1`, and
`Measure.haarProbMeasure Ω` when `Ω` carries a `BorelSpace` structure. -/
theorem delsarteAvgOp_eq_hausdorffTypeOp {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (Ω : Subgroup (BraconnierAut G))
    [CompactSpace Ω] [MeasurableSpace Ω] [hB : BorelSpace Ω]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : G → V) (x : G) :
    delsarteAvgOp Ω f x =
      hausdorffTypeOp (𝕜 := ℝ) (fun (_ : Ω) (_ : G) ↦ (1 : ℝ)) (fun u y ↦ u.1 y)
        (Measure.haarProbMeasure Ω) f x := by
  rcases hB with ⟨rfl⟩
  simp only [delsarteAvgOp_apply, hausdorffTypeOp_apply, one_smul]
  rfl

/-- Generalized shift operator of Delsarte `(T_h f)(x) = ∫_Ω f(h * u(x)) dμ(u)` for a compact
subgroup `Ω` of `BraconnierAut G` equipped with normalized Haar probability measure. -/
noncomputable def delsarteShiftOp {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (Ω : Subgroup (BraconnierAut G))
    [CompactSpace Ω] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G) (f : G → V) (x : G) : V :=
  delsarteAvgOp Ω (fun y ↦ f (h * y)) x

/-- Definitional unfolding of `delsarteShiftOp`. -/
theorem delsarteShiftOp_def {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (Ω : Subgroup (BraconnierAut G)) [CompactSpace Ω]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (h : G) (f : G → V) :
    delsarteShiftOp Ω h f = fun x ↦ delsarteAvgOp Ω (fun y ↦ f (h * y)) x :=
  rfl

/-- Pointwise evaluation of `delsarteShiftOp`. -/
@[simp, grind =]
theorem delsarteShiftOp_apply {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (Ω : Subgroup (BraconnierAut G)) [CompactSpace Ω]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (h : G) (f : G → V) (x : G) :
    delsarteShiftOp Ω h f x =
      (let _ : MeasurableSpace Ω := borel Ω
      ∫ u : Ω, f (h * u.1 x) ∂TopologicalGroup.haarProbMeasure Ω) :=
  rfl

/-- Factorization `T_h f = H_1 (S_h f)` of the Delsarte generalized shift as `delsarteAvgOp`
composed with the left shift `y ↦ f (h * y)`. -/
theorem delsarteShiftOp_eq_delsarteAvgOp_leftShift {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (Ω : Subgroup (BraconnierAut G))
    [CompactSpace Ω] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : G) (f : G → V) :
    delsarteShiftOp Ω h f = delsarteAvgOp Ω (fun y ↦ f (h * y)) :=
  rfl

/-- Verification of all kernel and continuity conditions for the Braconnier regularity theorem on
`delsarteAvgOp` over any Borel compact subgroup `Ω ≤ BraconnierAut G`. -/
theorem delsarteAvgOp_conds {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (Ω : Subgroup (BraconnierAut G)) [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] :
    let Φ : Ω → G → ℝ := fun _ _ ↦ 1
    let μ : Measure Ω := Measure.haarProbMeasure Ω
    Continuous (Subtype.val : Ω → BraconnierAut G) ∧
      (∀ x : G, AEStronglyMeasurable (fun u ↦ Φ u x) μ) ∧
      HasHausdorffCondIa Φ μ ∧ HasHausdorffCondIb Φ ∧
      HasHausdorffCondII Φ μ (cocompact G) ∧ HasHausdorffCondIII Φ μ ∧
      Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) (cocompact G) (𝓝 1) := by
  intro Φ μ
  refine ⟨continuous_subtype_val, fun _ ↦ aestronglyMeasurable_const, ?_,
    (hasHausdorffCondIb_iff_exists Φ).mpr fun _ ↦ ⟨1, fun _ ↦ by simp [Φ]⟩,
    hasHausdorffCondII_of_isFiniteMeasure Φ (cocompact G),
    hasHausdorffCondIII_of_bdd ⟨1, fun _ _ ↦ by simp [Φ]⟩, ?_⟩
  · rw [hasHausdorffCondIa_iff]
    simp only [Φ, eNorm_one, lintegral_const, measure_univ, mul_one]
    exact (iSup_le fun _ ↦ le_rfl).trans_lt ENNReal.one_lt_top
  · simp only [Φ, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    exact tendsto_const_nhds

/-- Under `[SigmaCompactSpace G]`, `delsarteAvgOp` satisfies `IsRegularHausdorff` directly as a
specialization of the Braconnier-automorphism regularity theorem. -/
theorem delsarteAvgOp_isRegular_of_sigmaCompact {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    (Ω : Subgroup (BraconnierAut G)) [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] :
    IsRegularHausdorff (fun (_ : Ω) (_ : G) ↦ (1 : ℝ)) (fun u x ↦ u.1 x)
      (Measure.haarProbMeasure Ω) (cocompact G) (cocompact G) V := by
  obtain ⟨_, hΦ_meas, hia, hib, hii, hiii, hiv⟩ := delsarteAvgOp_conds Ω
  exact hausdorff_isRegular_braconnierAut Subtype.val hΦ_meas hia hib hii hiii hiv

/-- Unconditional regularity of `delsarteAvgOp` for every locally compact topological group `G`
(requiring no `[SigmaCompactSpace G]`), proved directly via joint continuity of inverse evaluation
and compactness of `Ω`. -/
theorem tendsto_delsarteAvgOp_cocompact {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (Ω : Subgroup (BraconnierAut G))
    [CompactSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : G → V} (hf_bdd : ∃ C : ℝ, ∀ y : G, ‖f y‖ ≤ C)
    (hf_meas : ∀ x : G, @AEStronglyMeasurable Ω V _ (borel Ω) (borel Ω) (fun u ↦ f (u.1 x))
      (TopologicalGroup.haarProbMeasure Ω))
    {l : V} (hfl : Tendsto f (cocompact G) (𝓝 l)) :
    Tendsto (delsarteAvgOp Ω f) (cocompact G) (𝓝 l) := by
  let mΩ : MeasurableSpace Ω := borel Ω
  have hBΩ : BorelSpace Ω := ⟨rfl⟩
  let μ : Measure Ω := TopologicalGroup.haarProbMeasure Ω
  have hμ_eq : μ = Measure.haarProbMeasure Ω := TopologicalGroup.haarProbMeasure_def Ω
  have hprob : IsProbabilityMeasure μ := by rw [hμ_eq]; infer_instance
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK, hK_sub⟩ := mem_cocompact.mp ((Metric.tendsto_nhds.mp hfl) (ε / 2) (half_pos hε))
  let φ : Ω × G → G := fun p ↦ p.1.1⁻¹ p.2
  have hφ_cont : Continuous φ :=
    BraconnierAut.continuous_eval_inv.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)
  let K' : Set G := φ '' (Set.univ ×ˢ K)
  have hK' : IsCompact K' := (isCompact_univ.prod hK).image hφ_cont
  filter_upwards [hK'.compl_mem_cocompact] with x hxK'
  have hx_notin : ∀ u : Ω, u.1 x ∈ Kᶜ := by
    intro u huK
    apply hxK'
    refine ⟨(u, u.1 x), ⟨trivial, huK⟩, ?_⟩
    simp [φ]
  have hint : Integrable (fun u : Ω ↦ f (u.1 x)) μ :=
    (integrable_hausdorffTypeOp_integrand (Φ := fun (_ : Ω) (_ : G) ↦ (1 : ℝ))
      (A := fun (u : Ω) (y : G) ↦ u.1 y) (integrable_const (1 : ℝ)) hf_bdd (hf_meas x)).congr
      (ae_of_all _ fun _ ↦ one_smul _ _)
  have hsub_eq : delsarteAvgOp Ω f x - l = ∫ u : Ω, (f (u.1 x) - l) ∂μ := by
    change (∫ u : Ω, f (u.1 x) ∂μ) - l = ∫ u : Ω, (f (u.1 x) - l) ∂μ
    rw [integral_sub hint (integrable_const l), integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul]
  have hnorm_le : ∫ u : Ω, ‖f (u.1 x) - l‖ ∂μ ≤ ε / 2 := by
    calc ∫ u : Ω, ‖f (u.1 x) - l‖ ∂μ
        ≤ ∫ _ : Ω, ε / 2 ∂μ :=
          integral_mono (hint.sub (integrable_const l)).norm (integrable_const (ε / 2)) fun u ↦ by
            have hlt : dist (f (u.1 x)) l < ε / 2 := hK_sub (hx_notin u)
            rw [dist_eq_norm] at hlt
            exact hlt.le
      _ = ε / 2 := by
          rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  rw [dist_eq_norm, hsub_eq]
  exact ((norm_integral_le_integral_norm _).trans hnorm_le).trans_lt (half_lt_self hε)

/-- Unconditional regularity of the Delsarte generalized shift `delsarteShiftOp Ω h f` for all
`h : G` on any locally compact topological group `G`. -/
theorem tendsto_delsarteShiftOp_cocompact {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (Ω : Subgroup (BraconnierAut G))
    [CompactSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (h : G) {f : G → V} (hf_bdd : ∃ C : ℝ, ∀ y : G, ‖f y‖ ≤ C)
    (hf_meas : ∀ x : G, @AEStronglyMeasurable Ω V _ (borel Ω) (borel Ω) (fun u ↦ f (h * u.1 x))
      (TopologicalGroup.haarProbMeasure Ω))
    {l : V} (hfl : Tendsto f (cocompact G) (𝓝 l)) :
    Tendsto (delsarteShiftOp Ω h f) (cocompact G) (𝓝 l) := by
  have hfl_shift : Tendsto (fun y ↦ f (h * y)) (cocompact G) (𝓝 l) :=
    hfl.comp (Homeomorph.mulLeft h).map_cocompact.le
  obtain ⟨C, hC⟩ := hf_bdd
  exact tendsto_delsarteAvgOp_cocompact Ω ⟨C, fun y ↦ hC (h * y)⟩ hf_meas
    (f := fun y ↦ f (h * y)) hfl_shift

/-- Strongly measurable specialization of `tendsto_delsarteShiftOp_cocompact` for an arbitrary
Banach space `V`. -/
theorem tendsto_delsarteShiftOp_cocompact_of_stronglyMeasurable {G V : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (Ω : Subgroup (BraconnierAut G)) [CompactSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (h : G) {f : G → V}
    (hf_bdd : ∃ C : ℝ, ∀ y : G, ‖f y‖ ≤ C) (hf_sm : StronglyMeasurable f)
    {l : V} (hfl : Tendsto f (cocompact G) (𝓝 l)) :
    Tendsto (delsarteShiftOp Ω h f) (cocompact G) (𝓝 l) := by
  let _ : MeasurableSpace Ω := borel Ω
  have _ : BorelSpace Ω := ⟨rfl⟩
  refine tendsto_delsarteShiftOp_cocompact Ω h hf_bdd (fun x ↦ ?_) hfl
  have hcont : Continuous fun u : Ω ↦ h * u.1 x :=
    continuous_const_mul h |>.comp (continuous_eval_braconnierAut continuous_subtype_val x)
  exact (hf_sm.comp_measurable hcont.measurable).aestronglyMeasurable

/-- Borel-measurable specialization of `tendsto_delsarteShiftOp_cocompact` for separable-target
Banach spaces `V` (in particular `V = ℂ` or `ℝ`). -/
theorem tendsto_delsarteShiftOp_cocompact_of_measurable {G V : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (Ω : Subgroup (BraconnierAut G)) [CompactSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace V] [OpensMeasurableSpace V] [SecondCountableTopology V]
    (h : G) {f : G → V} (hf_bdd : ∃ C : ℝ, ∀ y : G, ‖f y‖ ≤ C) (hf_meas : Measurable f)
    {l : V} (hfl : Tendsto f (cocompact G) (𝓝 l)) :
    Tendsto (delsarteShiftOp Ω h f) (cocompact G) (𝓝 l) :=
  tendsto_delsarteShiftOp_cocompact_of_stronglyMeasurable Ω h hf_bdd hf_meas.stronglyMeasurable hfl

/-- Non-vacuity witness for Delsarte's generalized shift: `G = Multiplicative ℝ` admits the
nontrivial compact two-element subgroup `{1, invAut (Multiplicative ℝ)} ≤ BraconnierAut G`, and its
Delsarte shift preserves limits along `cocompact (Multiplicative ℝ)`. -/
theorem delsarteShiftOp_nontrivial_witness :
    let _ : MeasurableSpace (Multiplicative ℝ) := borel (Multiplicative ℝ)
    ∃ (Ω : Subgroup (BraconnierAut (Multiplicative ℝ))) (hcomp : CompactSpace Ω),
      let _ := hcomp
      Ω ≠ ⊥ ∧
        ∀ (h : Multiplicative ℝ) (f : Multiplicative ℝ → ℝ),
          (∃ C : ℝ, ∀ y, ‖f y‖ ≤ C) → Measurable f → ∀ l : ℝ,
          Tendsto f (cocompact (Multiplicative ℝ)) (𝓝 l) →
          Tendsto (delsarteShiftOp Ω h f) (cocompact (Multiplicative ℝ)) (𝓝 l) := by
  intro mG
  have _ : BorelSpace (Multiplicative ℝ) := ⟨rfl⟩
  let g : BraconnierAut (Multiplicative ℝ) := BraconnierAut.invAut (Multiplicative ℝ)
  let Ω : Subgroup (BraconnierAut (Multiplicative ℝ)) :=
    { carrier := {1, g}
      mul_mem' := by
        intro a b ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · simp
        · simp
        · simp
        · left
          ext x
          simp [g]
      one_mem' := by simp
      inv_mem' := by
        intro a ha
        rcases ha with rfl | rfl
        · simp
        · right; simp [g] }
  have hfin : Finite Ω := by
    have hset : Finite ({1, g} : Set (BraconnierAut (Multiplicative ℝ))) := by
      convert (Set.finite_singleton (1 : BraconnierAut (Multiplicative ℝ)) |>.insert g).to_subtype
        using 2
      ext x
      simp [or_comm]
    exact hset
  let _ : CompactSpace Ω := Finite.compactSpace
  have hne : Ω ≠ ⊥ := by
    intro hbot
    have hg_mem : g ∈ Ω := by simp [Ω]
    rw [hbot, Subgroup.mem_bot] at hg_mem
    have hval := congrArg Multiplicative.toAdd (DFunLike.congr_fun hg_mem (Multiplicative.ofAdd 1))
    change -(1 : ℝ) = 1 at hval
    linarith
  exact ⟨Ω, inferInstance, hne, fun h f hf_bdd hf_meas l hfl ↦
    tendsto_delsarteShiftOp_cocompact_of_measurable Ω h hf_bdd hf_meas hfl⟩

end DelsarteExample

section MooreSmithNets

/-- A net `x : I → S` along a binary relation `r : I → I → Prop` approaches infinity
(`x_i → ∞`) if for every compact `K ⊆ S`, `x i ∉ K` eventually along `r`. -/
def IsNetTendstoInfinity {I S : Type*} [TopologicalSpace S] (r : I → I → Prop) (x : I → S) :
    Prop :=
  ∀ K : Set S, IsCompact K → ∃ i₀ : I, ∀ i : I, r i i₀ → x i ∉ K

/-- Definitional unfolding of `IsNetTendstoInfinity`. -/
theorem isNetTendstoInfinity_def {I S : Type*} [TopologicalSpace S] (r : I → I → Prop)
    (x : I → S) :
    IsNetTendstoInfinity r x = (∀ K : Set S, IsCompact K → ∃ i₀ : I, ∀ i : I, r i i₀ → x i ∉ K) :=
  rfl

/-- Characterization of `IsNetTendstoInfinity`. -/
@[simp, grind =]
theorem isNetTendstoInfinity_iff {I S : Type*} [TopologicalSpace S] (r : I → I → Prop)
    (x : I → S) :
    IsNetTendstoInfinity r x ↔
      ∀ K : Set S, IsCompact K → ∃ i₀ : I, ∀ i : I, r i i₀ → x i ∉ K :=
  Iff.rfl

/-- For a Moore--Smith directed relation `r`, `IsNetTendstoInfinity r x` is equivalent to
`Filter.Tendsto x (directedTailFilter r) (cocompact S)`. -/
theorem isNetTendstoInfinity_iff_tendsto_cocompact {I S : Type*} [TopologicalSpace S]
    {r : I → I → Prop} (hr : IsDirectedRel r) (x : I → S) :
    IsNetTendstoInfinity r x ↔ Tendsto x (directedTailFilter r) (cocompact S) := by
  rw [isNetTendstoInfinity_iff, hasBasis_cocompact.tendsto_right_iff]
  refine forall₂_congr fun K _ ↦ ?_
  exact (mem_directedTailFilter_iff hr (s := x ⁻¹' Kᶜ)).symm

/-- A subset `C ⊆ I` is cofinal with respect to `r : I → I → Prop` if every `i : I` admits
some `j ∈ C` with `r j i`. -/
def IsCofinalSubset {I : Type*} (r : I → I → Prop) (C : Set I) : Prop :=
  ∀ i : I, ∃ j ∈ C, r j i

/-- Definitional unfolding of `IsCofinalSubset`. -/
theorem isCofinalSubset_def {I : Type*} (r : I → I → Prop) (C : Set I) :
    IsCofinalSubset r C = (∀ i : I, ∃ j ∈ C, r j i) :=
  rfl

/-- Characterization of `IsCofinalSubset`. -/
@[simp, grind =]
theorem isCofinalSubset_iff {I : Type*} (r : I → I → Prop) (C : Set I) :
    IsCofinalSubset r C ↔ ∀ i : I, ∃ j ∈ C, r j i :=
  Iff.rfl

/-- A relation `r : I → I → Prop` admits a countable cofinal subset. -/
def HasCountableCofinal {I : Type*} (r : I → I → Prop) : Prop :=
  ∃ C : Set I, C.Countable ∧ IsCofinalSubset r C

/-- Definitional unfolding of `HasCountableCofinal`. -/
theorem hasCountableCofinal_def {I : Type*} (r : I → I → Prop) :
    HasCountableCofinal r = (∃ C : Set I, C.Countable ∧ IsCofinalSubset r C) :=
  rfl

/-- Characterization of `HasCountableCofinal`. -/
@[simp, grind =]
theorem hasCountableCofinal_iff {I : Type*} (r : I → I → Prop) :
    HasCountableCofinal r ↔ ∃ C : Set I, C.Countable ∧ IsCofinalSubset r C :=
  Iff.rfl

/-- The standard order `(· ≥ ·)` on `ℕ` admits a countable cofinal subset. -/
theorem hasCountableCofinal_nat_ge : HasCountableCofinal (I := ℕ) (· ≥ ·) :=
  ⟨Set.univ, Set.countable_univ, fun i ↦ ⟨i, trivial, le_rfl⟩⟩

/-- The strict order `(· > ·)` on `ℕ` admits a countable cofinal subset. -/
theorem hasCountableCofinal_nat_gt : HasCountableCofinal (I := ℕ) (· > ·) :=
  ⟨Set.univ, Set.countable_univ, fun i ↦ ⟨i + 1, trivial, Nat.lt_succ_self i⟩⟩

/-- Every Moore--Smith directed relation `r` having a countable cofinal subset yields a countably
generated tail filter `directedTailFilter r`. -/
theorem IsDirectedRel.isCountablyGenerated_directedTailFilter {I : Type*} {r : I → I → Prop}
    (hr : IsDirectedRel r) (hcof : HasCountableCofinal r) :
    (directedTailFilter r).IsCountablyGenerated := by
  obtain ⟨C, hC_count, hC_cof⟩ := hcof
  have hEq : directedTailFilter r = ⨅ j : C, 𝓟 {d : I | r d j.1} := by
    refine le_antisymm (le_iInf fun j ↦ iInf_le _ j.1) (le_iInf fun i ↦ ?_)
    obtain ⟨j, hjC, hji⟩ := hC_cof i
    exact iInf_le_of_le ⟨j, hjC⟩ (principal_mono.mpr fun d hdj ↦ hr.trans hdj hji)
  have _ : Countable C := hC_count.to_subtype
  rw [hEq]
  exact Filter.isCountablyGenerated_seq fun j : C ↦ {d : I | r d j.1}

/-- A map `A : S → S` preserves infinity along nets (`A(∞) = ∞`) for index types in `Type u_i` if
whenever a Moore--Smith net `x : I → S` with a countable cofinal part approaches infinity, so does
`A ∘ x`. -/
def MapsInfinityToInfinity.{u_s, u_i} {S : Type u_s} [TopologicalSpace S] (A : S → S) : Prop :=
  ∀ {I : Type u_i} (r : I → I → Prop) (x : I → S),
    IsDirectedRel r → HasCountableCofinal r → IsNetTendstoInfinity r x →
      IsNetTendstoInfinity r (A ∘ x)

/-- Definitional unfolding of `MapsInfinityToInfinity`. -/
theorem mapsInfinityToInfinity_def.{u_s, u_i} {S : Type u_s} [TopologicalSpace S] (A : S → S) :
    MapsInfinityToInfinity.{u_s, u_i} A =
      (∀ {I : Type u_i} (r : I → I → Prop) (x : I → S),
        IsDirectedRel r → HasCountableCofinal r → IsNetTendstoInfinity r x →
          IsNetTendstoInfinity r (A ∘ x)) :=
  rfl

/-- Characterization of `MapsInfinityToInfinity`. -/
@[simp, grind =]
theorem mapsInfinityToInfinity_iff.{u_s, u_i} {S : Type u_s} [TopologicalSpace S] (A : S → S) :
    MapsInfinityToInfinity.{u_s, u_i} A ↔
      ∀ {I : Type u_i} (r : I → I → Prop) (x : I → S),
        IsDirectedRel r → HasCountableCofinal r → IsNetTendstoInfinity r x →
          IsNetTendstoInfinity r (A ∘ x) :=
  Iff.rfl

/-- Any map `A : S → S` satisfying `Tendsto A (cocompact S) (cocompact S)` preserves infinity
along nets in every index universe. -/
theorem mapsInfinityToInfinity_of_tendsto_cocompact.{u_s, u_i} {S : Type u_s}
    [TopologicalSpace S] {A : S → S} (hA : Tendsto A (cocompact S) (cocompact S)) :
    MapsInfinityToInfinity.{u_s, u_i} A := by
  intro I r x hr _ hx
  rw [isNetTendstoInfinity_iff_tendsto_cocompact hr] at hx ⊢
  exact hA.comp hx

section VitaliGeneralTendsto

variable {Ω S S' 𝕜 V : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]

omit [NormedSpace ℝ V] in
private lemma integrable_norm_mul_sub_const_ae {Φ : Ω → S → 𝕜} {A : Ω → S → S'}
    {μ : Measure Ω} {f : S' → V} {l : V} {x : S} (hΦ_int : Integrable (fun u ↦ Φ u x) μ)
    (hf_bdd : ∃ C : ℝ, ∀ y : S', ‖f y‖ ≤ C)
    (hf_meas : AEStronglyMeasurable (fun u ↦ f (A u x)) μ) :
    Integrable (fun u ↦ ‖Φ u x‖ * ‖f (A u x) - l‖) μ := by
  obtain ⟨C, hC⟩ := hf_bdd
  exact (integrable_hausdorffTypeOp_integrand hΦ_int ⟨C + ‖l‖, fun y ↦
    (norm_sub_le (f y) l).trans (add_le_add (hC y) le_rfl)⟩
    (hf_meas.sub aestronglyMeasurable_const)).norm.congr
    (ae_of_all _ fun u ↦ norm_smul (Φ u x) (f (A u x) - l))

/-- Lebesgue-Vitali convergence lemma for `∫ u, Φ u x • (f (A u x) - l) ∂μ → 0` along a
countably generated filter `F`, requiring only `μ`-almost-everywhere convergence
`∀ᵐ u ∂μ, Tendsto (fun x ↦ f (A u x)) F (𝓝 l)` rather than full filter equality
`AgreesWithFilters`. -/
theorem tendsto_integral_smul_sub_zero_of_ae_tendsto {Φ : Ω → S → 𝕜} {A : Ω → S → S'}
    {μ : Measure Ω} {F : Filter S} [F.IsCountablyGenerated]
    (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ F) (hiii : HasHausdorffCondIII Φ μ)
    {f : S' → V} (hf_bdd : ∃ C : ℝ, ∀ y : S', ‖f y‖ ≤ C)
    (hf_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ f (A u x)) μ)
    {l : V} (hf_tend : ∀ᵐ u ∂μ, Tendsto (fun x ↦ f (A u x)) F (𝓝 l)) :
    Tendsto (fun x : S ↦ ∫ u, Φ u x • (f (A u x) - l) ∂μ) F (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hC⟩ := hf_bdd
  let M₀ : ℝ := max (C + ‖l‖) 1
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le (le_max_right _ 1)
  have hf_sub_bdd : ∀ y : S', ‖f y - l‖ ≤ M₀ := fun y ↦
    ((norm_sub_le (f y) l).trans (add_le_add (hC y) le_rfl)).trans (le_max_left _ 1)
  obtain ⟨K, hK_meas, hK_fin, E, hEF, hK_tail⟩ :=
    (hasHausdorffCondII_iff_measurable Φ μ F).mp hii (ε / (3 * M₀)) (by positivity)
  have hfin_K : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK_fin.ne
  let g : S → Ω → ℝ := fun x u ↦ ‖Φ u x‖ * ‖f (A u x) - l‖
  have hg_meas : ∀ x : S, AEStronglyMeasurable (g x) (μ.restrict K) := fun x ↦
    ((hΦ_meas x).norm.mul ((hf_meas x).sub aestronglyMeasurable_const).norm).restrict
  have hg_ui : UnifIntegrable g 1 (μ.restrict K) := by
    refine (unifIntegrable_one_iff_setLIntegral_real hg_meas).mpr fun η hη ↦ ?_
    obtain ⟨δ, hδ_pos, hδ_bound⟩ := hiii (η / M₀) (div_pos hη hM₀_pos)
    refine ⟨δ / 2, half_pos hδ_pos, fun x s hs hμs ↦ ?_⟩
    have hΦ_s : ∫⁻ u in s ∩ K, ‖Φ u x‖ₑ ∂μ ≤ ENNReal.ofReal (η / M₀) := by
      refine (le_iSup (fun y ↦ ∫⁻ u in s ∩ K, ‖Φ u y‖ₑ ∂μ) x).trans (hδ_bound (s ∩ K) ?_).le
      rw [← Measure.restrict_apply hs]
      exact hμs.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (half_lt_self hδ_pos))
    rw [Measure.restrict_restrict hs]
    calc ∫⁻ u in s ∩ K, ‖g x u‖ₑ ∂μ
        ≤ ∫⁻ u in s ∩ K, ENNReal.ofReal M₀ * ‖Φ u x‖ₑ ∂μ := lintegral_mono fun u ↦ by
          rw [Real.eNorm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            ← ofReal_norm, ← ENNReal.ofReal_mul hM₀_pos.le]
          exact ENNReal.ofReal_le_ofReal
            ((mul_le_mul_of_nonneg_left (hf_sub_bdd (A u x)) (norm_nonneg _)).trans_eq
              (mul_comm _ _))
      _ = ENNReal.ofReal M₀ * ∫⁻ u in s ∩ K, ‖Φ u x‖ₑ ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal M₀ * ENNReal.ofReal (η / M₀) := mul_le_mul_right hΦ_s _
      _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_mul hM₀_pos.le, mul_div_cancel₀ _ hM₀_pos.ne']
  have hg_ae : ∀ᵐ u ∂(μ.restrict K), Tendsto (fun x ↦ g x u) F (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae hf_tend] with u hu
    obtain ⟨Bu, hBu⟩ := (hasHausdorffCondIb_iff_exists Φ).mp hi_b u
    refine squeeze_zero (fun x ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun x ↦ mul_le_mul_of_nonneg_right ((hBu x).trans (le_max_left Bu 0)) (norm_nonneg _)) ?_
    simpa only [mul_zero] using
      (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hu)).const_mul
        (max Bu 0)
  have hB : {x : S | ∫ u in K, g x u ∂μ < ε / 3} ∈ F :=
    ((tendsto_integral_norm_zero_of_unifIntegrable hg_meas hg_ui hg_ae).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).mono fun x hx ↦ by
        simpa only [show (fun u ↦ ‖g x u‖) = g x from funext fun u ↦
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using hx
  filter_upwards [hEF, hB] with x hxE hxB
  have hx_int : Integrable (fun u ↦ Φ u x) μ := hi_a.integrable hΦ_meas x
  have htail_lt : ∫ u in Kᶜ, g x u ∂μ < ε / 3 := calc
    ∫ u in Kᶜ, g x u ∂μ ≤ ∫ u in Kᶜ, M₀ * ‖Φ u x‖ ∂μ := integral_mono_of_nonneg
      (ae_of_all _ fun u ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (hx_int.norm.const_mul M₀).integrableOn (ae_of_all _ fun u ↦
        (mul_le_mul_of_nonneg_left (hf_sub_bdd (A u x)) (norm_nonneg _)).trans_eq (mul_comm _ _))
    _ = M₀ * ∫ u in Kᶜ, ‖Φ u x‖ ∂μ := integral_const_mul _ _
    _ < M₀ * (ε / (3 * M₀)) := mul_lt_mul_of_pos_left (by
        rw [integral_norm_eq_lintegral_eNorm (hΦ_meas x).restrict]
        exact ENNReal.toReal_lt_of_lt_ofReal ((le_iSup₂ x hxE).trans_lt hK_tail)) hM₀_pos
    _ = ε / 3 := by field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  calc ‖∫ u, Φ u x • (f (A u x) - l) ∂μ‖
      ≤ ∫ u, g x u ∂μ := by simpa only [g, norm_smul] using
        norm_integral_le_integral_norm (μ := μ) fun u ↦ Φ u x • (f (A u x) - l)
    _ = ∫ u in K, g x u ∂μ + ∫ u in Kᶜ, g x u ∂μ :=
        (integral_add_compl hK_meas
          (integrable_norm_mul_sub_const_ae hx_int ⟨C, hC⟩ (hf_meas x))).symm
    _ < ε / 3 + ε / 3 := add_lt_add hxB htail_lt
    _ < ε := by linarith

/-- Regularity along a countably generated filter `F` from kernel conditions `(i)`–`(iv)` and
`μ`-almost-everywhere convergence `∀ᵐ u ∂μ, Tendsto (fun x ↦ f (A u x)) F (𝓝 l)`. -/
theorem tendsto_hausdorffTypeOp_of_ae_tendsto [CompleteSpace V] {Φ : Ω → S → 𝕜} {A : Ω → S → S'}
    {μ : Measure Ω} {F : Filter S} [F.IsCountablyGenerated]
    (hΦ_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ Φ u x) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ F) (hiii : HasHausdorffCondIII Φ μ)
    (hiv : Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 1))
    {f : S' → V} (hf_bdd : ∃ C : ℝ, ∀ y : S', ‖f y‖ ≤ C)
    (hf_meas : ∀ x : S, AEStronglyMeasurable (fun u ↦ f (A u x)) μ)
    {l : V} (hf_tend : ∀ᵐ u ∂μ, Tendsto (fun x ↦ f (A u x)) F (𝓝 l)) :
    Tendsto (hausdorffTypeOp Φ A μ f) F (𝓝 l) := by
  have h1 := tendsto_integral_smul_sub_zero_of_ae_tendsto hΦ_meas hi_a hi_b hii hiii hf_bdd
    hf_meas hf_tend
  have h2 : Tendsto (fun x ↦ (∫ u, Φ u x ∂μ - 1) • l) F (𝓝 0) := by
    simpa only [sub_self, zero_smul] using
      (hiv.sub (tendsto_const_nhds (x := (1 : 𝕜)))).smul_const l
  rw [← tendsto_sub_nhds_zero_iff]
  refine (by simpa only [add_zero] using h1.add h2 : Tendsto
    (fun x ↦ ∫ u, Φ u x • (f (A u x) - l) ∂μ + (∫ u, Φ u x ∂μ - 1) • l) F (𝓝 0)).congr
    fun x ↦ ?_
  have hx_int : Integrable (fun u ↦ Φ u x) μ := hi_a.integrable hΦ_meas x
  simp only [smul_sub]
  rw [integral_sub (integrable_hausdorffTypeOp_integrand hx_int hf_bdd (hf_meas x))
      (hx_int.smul_const l), hausdorffTypeOp_apply, integral_smul_const, sub_smul, one_smul]
  abel

end VitaliGeneralTendsto

/-- Counterexample demonstrating that assuming `A(u)(∞) = ∞` and single-net convergence
`f(x_i) → l` along one net `(x_i)` does not force `(H_{Φ, A, μ} f)(x_i) → l`: on `S = ℝ`,
`Ω = Unit`, `μ = dirac ()`, `Φ ≡ 1`, `A () x = x + 1`, `f y = (1 + cos (π * y)) / 2` (bounded,
smooth, Borel measurable), and `x_k = 2 * k`, all conditions including `A(u)(∞) = ∞` in every
universe, `AgreesWithFilter A μ (cocompact ℝ)`, and the normalization `∫ Φ(u, y_i) dμ = 1` hold,
`x_k → ∞`, and `f(x_k) → 1`, yet `(H f)(x_k) = 0 → 0 ≠ 1`. -/
theorem counterexample_net_singleNetLimit :
    let Ω := Unit
    let S := ℝ
    let μ : Measure Ω := Measure.dirac ()
    let Φ : Ω → S → ℝ := fun _ _ ↦ 1
    let A : Ω → S → S := fun _ x ↦ x + 1
    let f : S → ℝ := fun y ↦ (1 + Real.cos (Real.pi * y)) / 2
    let x : ℕ → S := fun k ↦ 2 * (k : ℝ)
    (∀ y : S, AEStronglyMeasurable (fun u ↦ Φ u y) μ) ∧
      HasHausdorffCondI Φ μ ∧ HasHausdorffCondII Φ μ (cocompact S) ∧ HasHausdorffCondIII Φ μ ∧
      AgreesWithFilter A μ (cocompact S) ∧
      (∀ u : Ω, Tendsto (A u) (cocompact S) (cocompact S)) ∧
      (∀ (I : Type*) (r : I → I → Prop) (y : I → S),
        IsDirectedRel r → IsNetTendsto r (fun i ↦ ∫ u, Φ u (y i) ∂μ) 1) ∧
      (∃ C : ℝ, ∀ y : S, ‖f y‖ ≤ C) ∧ Continuous f ∧
      (∀ y : S, AEStronglyMeasurable (fun u ↦ f (A u y)) μ) ∧
      IsDirectedRel (D := ℕ) (· ≥ ·) ∧ HasCountableCofinal (I := ℕ) (· ≥ ·) ∧
      IsNetTendstoInfinity (· ≥ ·) x ∧ IsNetTendsto (· ≥ ·) (f ∘ x) 1 ∧
      ¬ IsNetTendsto (· ≥ ·) (fun k ↦ hausdorffTypeOp Φ A μ f (x k)) 1 := by
  intro Ω S μ Φ A f x
  have hΦ_meas : ∀ y : S, AEStronglyMeasurable (fun u ↦ Φ u y) μ :=
    fun _ ↦ aestronglyMeasurable_const
  have hia : HasHausdorffCondIa Φ μ := by
    rw [hasHausdorffCondIa_iff]
    simp only [Φ, eNorm_one, lintegral_const, measure_univ, mul_one]
    exact (iSup_le fun _ ↦ le_rfl).trans_lt ENNReal.one_lt_top
  have hib : HasHausdorffCondIb Φ :=
    (hasHausdorffCondIb_iff_exists Φ).mpr fun _ ↦ ⟨1, fun _ ↦ by simp [Φ]⟩
  have hii : HasHausdorffCondII Φ μ (cocompact S) :=
    hasHausdorffCondII_of_isFiniteMeasure Φ (cocompact S)
  have hiii : HasHausdorffCondIII Φ μ := hasHausdorffCondIII_of_bdd ⟨1, fun _ _ ↦ by simp [Φ]⟩
  have hagree : AgreesWithFilter A μ (cocompact S) := by
    rw [agreesWithFilter_iff]
    exact Eventually.of_forall fun _ ↦ (Homeomorph.addRight (1 : ℝ)).map_cocompact
  have hA_cocomp : ∀ u : Ω, Tendsto (A u) (cocompact S) (cocompact S) :=
    fun _ ↦ (Homeomorph.addRight (1 : ℝ)).map_cocompact.le
  have hnorm_net : ∀ (I : Type _) (r : I → I → Prop) (y : I → S),
      IsDirectedRel r → IsNetTendsto r (fun i ↦ ∫ u, Φ u (y i) ∂μ) 1 := by
    intro I r y hr
    have _ : Nonempty I := hr.nonempty
    simpa only [Φ, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      mul_one] using isNetTendsto_const (D := I) (r := r) (1 : ℝ)
  have hf_bdd : ∃ C : ℝ, ∀ y : S, ‖f y‖ ≤ C := by
    refine ⟨1, fun y ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    have hcos := Real.abs_cos_le_one (Real.pi * y)
    linarith [abs_add_le (1 : ℝ) (Real.cos (Real.pi * y)), (abs_one : |(1 : ℝ)| = 1)]
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hf_meas : ∀ y : S, AEStronglyMeasurable (fun u ↦ f (A u y)) μ :=
    fun _ ↦ StronglyMeasurable.of_discrete.aestronglyMeasurable
  have hx_inf : IsNetTendstoInfinity (· ≥ ·) x := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    refine ⟨⌊|R|⌋₊ + 1, fun k hk ↦ ?_⟩
    intro hkK
    have hball := hR hkK
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
    have hk_ge : |R| < (k : ℝ) := by
      have hk1 : (⌊|R|⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
      exact (Nat.lt_floor_add_one |R|).trans_le hk1
    have hx_eq : |x k| = 2 * (k : ℝ) := abs_of_nonneg (by positivity)
    linarith [le_abs_self R, hx_eq]
  have hfx_one : ∀ k : ℕ, (f ∘ x) k = 1 := fun k ↦ by
    simp only [Function.comp_def, f, x]
    rw [show Real.pi * (2 * (k : ℝ)) = (k : ℝ) * (2 * Real.pi) by ring, Real.cos_nat_mul_two_pi]
    norm_num
  have hfx_tend : IsNetTendsto (· ≥ ·) (f ∘ x) 1 := by
    rw [isNetTendsto_iff_tendsto isDirectedRel_nat_ge, directedTailFilter_nat_ge_eq_atTop]
    exact tendsto_const_nhds.congr fun k ↦ (hfx_one k).symm
  have hH_zero : ∀ k : ℕ, hausdorffTypeOp Φ A μ f (x k) = 0 := fun k ↦ by
    rw [hausdorffTypeOp_apply]
    simp only [Φ, smul_eq_mul, one_mul, μ, integral_dirac]
    simp only [f, A, x]
    rw [show Real.pi * (2 * (k : ℝ) + 1) = (k : ℝ) * (2 * Real.pi) + Real.pi by ring,
      Real.cos_nat_mul_two_pi_add_pi]
    norm_num
  have hH_not : ¬ IsNetTendsto (· ≥ ·) (fun k ↦ hausdorffTypeOp Φ A μ f (x k)) 1 := by
    intro h
    rw [isNetTendsto_iff_tendsto isDirectedRel_nat_ge, directedTailFilter_nat_ge_eq_atTop] at h
    have h0 : Tendsto (fun k ↦ hausdorffTypeOp Φ A μ f (x k)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun k ↦ (hH_zero k).symm
    exact zero_ne_one (tendsto_nhds_unique h0 h)
  exact ⟨hΦ_meas, ⟨hia, hib⟩, hii, hiii, hagree, hA_cocomp, hnorm_net, hf_bdd, hf_cont, hf_meas,
    isDirectedRel_nat_ge, hasCountableCofinal_nat_ge, hx_inf, hfx_tend, hH_not⟩

section RepairedNetRegularity

universe u_i

private lemma condII_net_of_cocompact {Ω S 𝕜 : Type*} [MeasurableSpace Ω] [TopologicalSpace S]
    [NormedAddCommGroup 𝕜] {Φ : Ω → S → 𝕜} {μ : Measure Ω}
    (hii : HasHausdorffCondII Φ μ (cocompact S)) {I : Type*} {r : I → I → Prop} {x : I → S}
    (hr : IsDirectedRel r) (hx : IsNetTendstoInfinity r x) :
    HasHausdorffCondII (fun u (i : I) ↦ Φ u (x i)) μ (directedTailFilter r) := by
  rw [hasHausdorffCondII_iff_forall_le] at hii ⊢
  intro ε hε
  obtain ⟨K, hKm, hKf, E, hEF, hE_bound⟩ := hii ε hε
  have hx_event : x ⁻¹' E ∈ directedTailFilter r :=
    ((isNetTendstoInfinity_iff_tendsto_cocompact hr x).mp hx) hEF
  exact ⟨K, hKm, hKf, x ⁻¹' E, hx_event, fun i hi ↦ hE_bound (x i) hi⟩

/-- Repaired net regularity theorem (single-net `μ`-a.e. convergence version): under `(i)`–`(iii)`,
`x_i → ∞` along a directed relation with a countable cofinal part, normalization
`∫ Φ(u, x_i) dμ → 1`, and `∀ᵐ u ∂μ, f(A u (x_i)) → l`, one has `(H_{Φ, A, μ} f)(x_i) → l`. -/
theorem hausdorff_net_tendsto_of_ae_net_tendsto {Ω S 𝕜 V : Type*} {I : Type u_i}
    [MeasurableSpace Ω] [TopologicalSpace S] [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V]
    {Φ : Ω → S → 𝕜} {A : Ω → S → S} {μ : Measure Ω} {r : I → I → Prop} {x : I → S}
    (hr : IsDirectedRel r) (hcof : HasCountableCofinal r) (hx : IsNetTendstoInfinity r x)
    (hΦ_meas : ∀ i : I, AEStronglyMeasurable (fun u ↦ Φ u (x i)) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (cocompact S)) (hiii : HasHausdorffCondIII Φ μ)
    (hiv : IsNetTendsto r (fun i ↦ ∫ u, Φ u (x i) ∂μ) 1)
    {f : S → V} (hf_bdd : ∃ C : ℝ, ∀ y : S, ‖f y‖ ≤ C)
    (hf_meas : ∀ i : I, AEStronglyMeasurable (fun u ↦ f (A u (x i))) μ)
    {l : V} (hf_tend : ∀ᵐ u ∂μ, IsNetTendsto r (fun i ↦ f (A u (x i))) l) :
    IsNetTendsto r (fun i ↦ hausdorffTypeOp Φ A μ f (x i)) l := by
  have _ : (directedTailFilter r).IsCountablyGenerated :=
    IsDirectedRel.isCountablyGenerated_directedTailFilter hr hcof
  rw [isNetTendsto_iff_tendsto hr] at hiv ⊢
  have hia' : HasHausdorffCondIa (fun u i ↦ Φ u (x i)) μ :=
    (hasHausdorffCondIa_iff _ _).mpr <|
      (iSup_le fun i ↦ le_iSup (fun y ↦ ∫⁻ u, ‖Φ u y‖ₑ ∂μ) (x i)).trans_lt hi_a
  have hib' : HasHausdorffCondIb (fun u i ↦ Φ u (x i)) :=
    (hasHausdorffCondIb_iff_exists _).mpr fun u ↦
      let ⟨M, hM⟩ := (hasHausdorffCondIb_iff_exists Φ).mp hi_b u
      ⟨M, fun i ↦ hM (x i)⟩
  have hii' := condII_net_of_cocompact hii hr hx
  have hiii' : HasHausdorffCondIII (fun u i ↦ Φ u (x i)) μ := by
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hiii ε hε
    exact ⟨δ, hδ, fun E hE ↦
      (iSup_le fun i ↦ le_iSup (fun y ↦ ∫⁻ u in E, ‖Φ u y‖ₑ ∂μ) (x i)).trans_lt (hbound E hE)⟩
  have hf_tend' : ∀ᵐ u ∂μ, Tendsto (fun i ↦ f (A u (x i))) (directedTailFilter r) (𝓝 l) :=
    hf_tend.mono fun u hu ↦ (isNetTendsto_iff_tendsto hr).mp hu
  exact tendsto_hausdorffTypeOp_of_ae_tendsto hΦ_meas hia' hib' hii' hiii' hiv hf_bdd hf_meas
    hf_tend'

/-- Repaired net regularity theorem (topological `cocompact S` limit version): assuming
`(i)`–`(iii)`, `A(u)(∞) = ∞` for all `u`, normalization along `(x_i)`, and
`Tendsto f (cocompact S) (𝓝 l)` for a bounded `f : S → V` with `μ`-measurable slices,
`(H_{Φ, A, μ} f)(x_i) → l`. -/
theorem hausdorff_net_tendsto_of_tendsto_cocompact {Ω S 𝕜 V : Type*} {I : Type u_i}
    [MeasurableSpace Ω] [TopologicalSpace S] [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V]
    {Φ : Ω → S → 𝕜} {A : Ω → S → S} {μ : Measure Ω} {r : I → I → Prop} {x : I → S}
    (hr : IsDirectedRel r) (hcof : HasCountableCofinal r) (hx : IsNetTendstoInfinity r x)
    (hA_inf : ∀ u : Ω, MapsInfinityToInfinity.{_, u_i} (A u))
    (hΦ_meas : ∀ s : S, AEStronglyMeasurable (fun u ↦ Φ u s) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (cocompact S)) (hiii : HasHausdorffCondIII Φ μ)
    (hiv : IsNetTendsto r (fun i ↦ ∫ u, Φ u (x i) ∂μ) 1)
    {f : S → V} (hf_bdd : ∃ C : ℝ, ∀ y : S, ‖f y‖ ≤ C)
    (hf_meas : ∀ s : S, AEStronglyMeasurable (fun u ↦ f (A u s)) μ)
    {l : V} (hfl : Tendsto f (cocompact S) (𝓝 l)) :
    IsNetTendsto r (fun i ↦ hausdorffTypeOp Φ A μ f (x i)) l := by
  refine hausdorff_net_tendsto_of_ae_net_tendsto hr hcof hx (fun i ↦ hΦ_meas (x i))
    hi_a hi_b hii hiii hiv hf_bdd (fun i ↦ hf_meas (x i)) (ae_of_all _ fun u ↦ ?_)
  rw [isNetTendsto_iff_tendsto hr]
  exact hfl.comp ((isNetTendstoInfinity_iff_tendsto_cocompact hr (A u ∘ x)).mp
    (hA_inf u r x hr hcof hx))

/-- Repaired net regularity equivalence for any fixed nontrivial Banach space `V`. -/
theorem hausdorff_net_iff_of_nontrivial {Ω S 𝕜 V : Type*}
    [MeasurableSpace Ω] [TopologicalSpace S] [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V] [Nontrivial V]
    (Φ : Ω → S → 𝕜) (A : Ω → S → S) (μ : Measure Ω)
    (hA_inf : ∀ u : Ω, MapsInfinityToInfinity.{_, u_i} (A u))
    (hΦ_meas : ∀ s : S, AEStronglyMeasurable (fun u ↦ Φ u s) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (cocompact S)) (hiii : HasHausdorffCondIII Φ μ) :
    (∀ (f : S → V), (∃ C : ℝ, ∀ y : S, ‖f y‖ ≤ C) →
        (∀ s : S, AEStronglyMeasurable (fun u ↦ f (A u s)) μ) → ∀ (l : V),
        Tendsto f (cocompact S) (𝓝 l) →
        ∀ {I : Type u_i} {r : I → I → Prop} {x : I → S},
          IsDirectedRel r → HasCountableCofinal r → IsNetTendstoInfinity r x →
          IsNetTendsto r (fun i ↦ hausdorffTypeOp Φ A μ f (x i)) l) ↔
      (∀ {I : Type u_i} {r : I → I → Prop} {x : I → S},
        IsDirectedRel r → HasCountableCofinal r → IsNetTendstoInfinity r x →
        IsNetTendsto r (fun i ↦ ∫ u, Φ u (x i) ∂μ) 1) := by
  refine ⟨fun hreg I r x hr hcof hx ↦ ?_,
    fun hnorm f hf_bdd hf_meas l hfl I r x hr hcof hx ↦
      hausdorff_net_tendsto_of_tendsto_cocompact hr hcof hx hA_inf hΦ_meas hi_a hi_b hii hiii
        (hnorm hr hcof hx) hf_bdd hf_meas hfl⟩
  obtain ⟨l, hl⟩ := exists_ne (0 : V)
  have hconst := hreg (fun _ ↦ l) ⟨‖l‖, fun _ ↦ le_rfl⟩
    (fun _ ↦ aestronglyMeasurable_const) l tendsto_const_nhds hr hcof hx
  rw [isNetTendsto_iff_tendsto hr] at hconst ⊢
  have _ : (directedTailFilter r).NeBot := hr.neBot_directedTailFilter
  have hnorm_pos : 0 < ‖l‖ := norm_pos_iff.mpr hl
  have hzero : Tendsto (fun i ↦ ‖(∫ u, Φ u (x i) ∂μ - 1) • l‖) (directedTailFilter r) (𝓝 0) := by
    refine (tendsto_iff_dist_tendsto_zero.mp hconst).congr fun i ↦ ?_
    rw [hausdorffTypeOp_const, dist_eq_norm, sub_smul, one_smul]
  have hnorm_tend : Tendsto (fun i ↦ ‖∫ u, Φ u (x i) ∂μ - 1‖) (directedTailFilter r) (𝓝 0) := by
    have hdiv := hzero.div_const ‖l‖
    simp only [norm_smul, mul_div_cancel_right₀ _ hnorm_pos.ne', zero_div] at hdiv
    exact hdiv
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tend

universe u_n in
/-- Repaired net regularity equivalence across all Banach spaces `V`. -/
theorem hausdorff_net_iff {Ω S : Type*} {𝕜 : Type u_n}
    [MeasurableSpace Ω] [TopologicalSpace S] [RCLike 𝕜]
    (Φ : Ω → S → 𝕜) (A : Ω → S → S) (μ : Measure Ω)
    (hA_inf : ∀ u : Ω, MapsInfinityToInfinity.{_, u_i} (A u))
    (hΦ_meas : ∀ s : S, AEStronglyMeasurable (fun u ↦ Φ u s) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (cocompact S)) (hiii : HasHausdorffCondIII Φ μ) :
    (∀ (V : Type u_n) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V]
        (f : S → V), (∃ C : ℝ, ∀ y : S, ‖f y‖ ≤ C) →
        (∀ s : S, AEStronglyMeasurable (fun u ↦ f (A u s)) μ) → ∀ (l : V),
        Tendsto f (cocompact S) (𝓝 l) →
        ∀ {I : Type u_i} {r : I → I → Prop} {x : I → S},
          IsDirectedRel r → HasCountableCofinal r → IsNetTendstoInfinity r x →
          IsNetTendsto r (fun i ↦ hausdorffTypeOp Φ A μ f (x i)) l) ↔
      (∀ {I : Type u_i} {r : I → I → Prop} {x : I → S},
        IsDirectedRel r → HasCountableCofinal r → IsNetTendstoInfinity r x →
        IsNetTendsto r (fun i ↦ ∫ u, Φ u (x i) ∂μ) 1) :=
  ⟨fun h ↦ (hausdorff_net_iff_of_nontrivial (V := 𝕜) Φ A μ hA_inf hΦ_meas hi_a hi_b hii
      hiii).mp (h 𝕜),
    fun hnorm _V _ _ _ _ _f hf_bdd hf_meas _l hfl _I _r _x hr hcof hx ↦
      hausdorff_net_tendsto_of_tendsto_cocompact hr hcof hx hA_inf hΦ_meas hi_a hi_b hii hiii
        (hnorm hr hcof hx) hf_bdd hf_meas hfl⟩

/-- Repaired net regularity theorem (Reading 2: universal net convergence over all directed nets
with a countable cofinal part, without requiring `Tendsto f (cocompact S) (𝓝 l)`): under
`(i)`–`(iii)`, `A(u)(∞) = ∞` for all `u`, normalization along `(x_i)`, and `f(y_j) → l` for every
directed net `(y_j)` with a countable cofinal part and `y_j → ∞`, one has
`(H_{Φ, A, μ} f)(x_i) → l`. -/
theorem hausdorff_net_tendsto_of_forall_net_tendsto {Ω S 𝕜 V : Type*} {I : Type u_i}
    [MeasurableSpace Ω] [TopologicalSpace S] [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V]
    {Φ : Ω → S → 𝕜} {A : Ω → S → S} {μ : Measure Ω} {r : I → I → Prop} {x : I → S}
    (hr : IsDirectedRel r) (hcof : HasCountableCofinal r) (hx : IsNetTendstoInfinity r x)
    (hA_inf : ∀ u : Ω, MapsInfinityToInfinity.{_, u_i} (A u))
    (hΦ_meas : ∀ s : S, AEStronglyMeasurable (fun u ↦ Φ u s) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (cocompact S)) (hiii : HasHausdorffCondIII Φ μ)
    (hiv : IsNetTendsto r (fun i ↦ ∫ u, Φ u (x i) ∂μ) 1)
    {f : S → V} (hf_bdd : ∃ C : ℝ, ∀ y : S, ‖f y‖ ≤ C)
    (hf_meas : ∀ s : S, AEStronglyMeasurable (fun u ↦ f (A u s)) μ)
    {l : V}
    (hf_nets : ∀ {J : Type u_i} {rJ : J → J → Prop} {y : J → S},
      IsDirectedRel rJ → HasCountableCofinal rJ → IsNetTendstoInfinity rJ y →
      IsNetTendsto rJ (f ∘ y) l) :
    IsNetTendsto r (fun i ↦ hausdorffTypeOp Φ A μ f (x i)) l :=
  hausdorff_net_tendsto_of_ae_net_tendsto hr hcof hx (fun i ↦ hΦ_meas (x i)) hi_a hi_b hii hiii
    hiv hf_bdd (fun i ↦ hf_meas (x i))
    (ae_of_all _ fun u ↦ hf_nets hr hcof (hA_inf u r x hr hcof hx))

/-- Repaired net regularity equivalence (Reading 2: universal net convergence over directed nets
with countable cofinal part) for any fixed nontrivial Banach space `V`. -/
theorem hausdorff_net_forall_iff_of_nontrivial {Ω S 𝕜 V : Type*}
    [MeasurableSpace Ω] [TopologicalSpace S] [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V] [Nontrivial V]
    (Φ : Ω → S → 𝕜) (A : Ω → S → S) (μ : Measure Ω)
    (hA_inf : ∀ u : Ω, MapsInfinityToInfinity.{_, u_i} (A u))
    (hΦ_meas : ∀ s : S, AEStronglyMeasurable (fun u ↦ Φ u s) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (cocompact S)) (hiii : HasHausdorffCondIII Φ μ) :
    (∀ (f : S → V), (∃ C : ℝ, ∀ y : S, ‖f y‖ ≤ C) →
        (∀ s : S, AEStronglyMeasurable (fun u ↦ f (A u s)) μ) → ∀ (l : V),
        (∀ {J : Type u_i} {rJ : J → J → Prop} {y : J → S},
          IsDirectedRel rJ → HasCountableCofinal rJ → IsNetTendstoInfinity rJ y →
          IsNetTendsto rJ (f ∘ y) l) →
        ∀ {I : Type u_i} {r : I → I → Prop} {x : I → S},
          IsDirectedRel r → HasCountableCofinal r → IsNetTendstoInfinity r x →
          IsNetTendsto r (fun i ↦ hausdorffTypeOp Φ A μ f (x i)) l) ↔
      (∀ {I : Type u_i} {r : I → I → Prop} {x : I → S},
        IsDirectedRel r → HasCountableCofinal r → IsNetTendstoInfinity r x →
        IsNetTendsto r (fun i ↦ ∫ u, Φ u (x i) ∂μ) 1) := by
  refine ⟨fun hreg I r x hr hcof hx ↦ ?_,
    fun hnorm f hf_bdd hf_meas l hf_nets I r x hr hcof hx ↦
      hausdorff_net_tendsto_of_forall_net_tendsto hr hcof hx hA_inf hΦ_meas hi_a hi_b hii hiii
        (hnorm hr hcof hx) hf_bdd hf_meas hf_nets⟩
  obtain ⟨l, hl⟩ := exists_ne (0 : V)
  have hconst_net : ∀ {J : Type u_i} {rJ : J → J → Prop} {y : J → S},
      IsDirectedRel rJ → HasCountableCofinal rJ → IsNetTendstoInfinity rJ y →
      IsNetTendsto rJ ((fun _ : S ↦ l) ∘ y) l := by
    intro J rJ y hrJ _ _
    have _ : Nonempty J := hrJ.nonempty
    exact isNetTendsto_const l
  have hconst := hreg (fun _ ↦ l) ⟨‖l‖, fun _ ↦ le_rfl⟩
    (fun _ ↦ aestronglyMeasurable_const) l hconst_net hr hcof hx
  rw [isNetTendsto_iff_tendsto hr] at hconst ⊢
  have _ : (directedTailFilter r).NeBot := hr.neBot_directedTailFilter
  have hnorm_pos : 0 < ‖l‖ := norm_pos_iff.mpr hl
  have hzero : Tendsto (fun i ↦ ‖(∫ u, Φ u (x i) ∂μ - 1) • l‖) (directedTailFilter r) (𝓝 0) := by
    refine (tendsto_iff_dist_tendsto_zero.mp hconst).congr fun i ↦ ?_
    rw [hausdorffTypeOp_const, dist_eq_norm, sub_smul, one_smul]
  have hnorm_tend : Tendsto (fun i ↦ ‖∫ u, Φ u (x i) ∂μ - 1‖) (directedTailFilter r) (𝓝 0) := by
    have hdiv := hzero.div_const ‖l‖
    simp only [norm_smul, mul_div_cancel_right₀ _ hnorm_pos.ne', zero_div] at hdiv
    exact hdiv
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tend

universe u_nf in
/-- Repaired net regularity equivalence (Reading 2: universal net convergence over directed nets
with countable cofinal part) across all Banach spaces `V`. -/
theorem hausdorff_net_forall_iff {Ω S : Type*} {𝕜 : Type u_nf}
    [MeasurableSpace Ω] [TopologicalSpace S] [RCLike 𝕜]
    (Φ : Ω → S → 𝕜) (A : Ω → S → S) (μ : Measure Ω)
    (hA_inf : ∀ u : Ω, MapsInfinityToInfinity.{_, u_i} (A u))
    (hΦ_meas : ∀ s : S, AEStronglyMeasurable (fun u ↦ Φ u s) μ)
    (hi_a : HasHausdorffCondIa Φ μ) (hi_b : HasHausdorffCondIb Φ)
    (hii : HasHausdorffCondII Φ μ (cocompact S)) (hiii : HasHausdorffCondIII Φ μ) :
    (∀ (V : Type u_nf) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V]
        (f : S → V), (∃ C : ℝ, ∀ y : S, ‖f y‖ ≤ C) →
        (∀ s : S, AEStronglyMeasurable (fun u ↦ f (A u s)) μ) → ∀ (l : V),
        (∀ {J : Type u_i} {rJ : J → J → Prop} {y : J → S},
          IsDirectedRel rJ → HasCountableCofinal rJ → IsNetTendstoInfinity rJ y →
          IsNetTendsto rJ (f ∘ y) l) →
        ∀ {I : Type u_i} {r : I → I → Prop} {x : I → S},
          IsDirectedRel r → HasCountableCofinal r → IsNetTendstoInfinity r x →
          IsNetTendsto r (fun i ↦ hausdorffTypeOp Φ A μ f (x i)) l) ↔
      (∀ {I : Type u_i} {r : I → I → Prop} {x : I → S},
        IsDirectedRel r → HasCountableCofinal r → IsNetTendstoInfinity r x →
        IsNetTendsto r (fun i ↦ ∫ u, Φ u (x i) ∂μ) 1) :=
  ⟨fun h ↦ (hausdorff_net_forall_iff_of_nontrivial (V := 𝕜) Φ A μ hA_inf hΦ_meas hi_a hi_b hii
      hiii).mp (h 𝕜),
    fun hnorm _V _ _ _ _ _f hf_bdd hf_meas _l hf_nets _I _r _x hr hcof hx ↦
      hausdorff_net_tendsto_of_forall_net_tendsto hr hcof hx hA_inf hΦ_meas hi_a hi_b hii hiii
        (hnorm hr hcof hx) hf_bdd hf_meas hf_nets⟩

end RepairedNetRegularity

end MooreSmithNets

end Papers.arxiv_2508_01452
