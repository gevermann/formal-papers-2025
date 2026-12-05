module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, "Spaces with the maximal
   projection constant revisited", arXiv:2505.24526 (v2), https://arxiv.org/abs/2505.24526v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24526.MeasureFrameBound
public import Papers.arxiv_2505_24526.ProjectionConstants

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Discrete Probability Measures, Scalar-Sign Cutoff, and `L^2(μ)` Quotient Trace Helpers

This module provides reusable measure-theoretic and Hilbert-quotient lemmas supporting the proof of
Theorem 1.2 from Tomasz Kobos, *Spaces with the maximal projection constant
revisited* (`arXiv:2505.24526v2`), proved under standard Lean axioms:

1. Finite convex combinations of Dirac measures (`discreteProbMeasure`), their Bochner and product
   integrals, and weak-convergence continuity of continuous `ℝ`-, `𝕜`-, and `EuclideanSpace`-valued
   integrands on compact Borel spaces.
2. Quantitative scalar-sign phase-defect bounds and the continuous scalar-sign cutoff
   `cutoffScalarSign` on `Ω × Ω`.
3. Quotient `L^2(μ)` inner-product structure and orthonormal trace decomposition
   (`exists_l2_quotient_orthonormal_trace`) for finite-dimensional operators vanishing on `L^2`-null
   vectors.

## Main declarations

- `Papers.arxiv_2505_24526.discreteProbMeasure`,
  `Papers.arxiv_2505_24526.integral_discreteProbMeasure`,
  `Papers.arxiv_2505_24526.integral_prod_discreteProbMeasure`,
  `Papers.arxiv_2505_24526.map_fst_discreteProbMeasure`: finite discrete probability measures and
  pushforward/Fubini identities.
- `Papers.arxiv_2505_24526.cutoffScalarSign`,
  `Papers.arxiv_2505_24526.continuous_cutoffScalarSign`,
  `Papers.arxiv_2505_24526.norm_sub_cutoffScalarSign_sq_le`: continuous scalar-sign cutoff and
  pointwise quadratic phase-defect inequality.
- `Papers.arxiv_2505_24526.exists_l2_quotient_orthonormal_trace`: `L^2(μ)`-orthonormal quotient
  lift and trace expansion on `X ⧸ V_∞`.

## Source correspondence

Supports the general-space proof of Theorem 1.2 (`\label{twrchar}`, lines 135–139, Section 4) of
`MaxProjConstRevised.tex` (`arXiv:2505.24526v2`).

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal Topology

/-! ### 1. Discrete Probability Measures and Weak-Convergence Integral Helpers -/

section DiscreteMeasureHelpers

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  simp

lemma tendsto_finset_sum {ι β : Type*} [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → ℕ → β} {g : ι → β}
    (hf : ∀ i ∈ s, Filter.Tendsto (fun m ↦ f i m) Filter.atTop (𝓝 (g i))) :
    Filter.Tendsto (fun m ↦ ∑ i ∈ s, f i m) Filter.atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.cons_induction_on with
  | empty => simpa using tendsto_const_nhds
  | cons a t hat ih =>
      simp_rw [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Finite convex combination of Dirac point masses as a `ProbabilityMeasure`. -/
noncomputable def discreteProbMeasure {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i : ι, p i = 1) (f : ι → α) :
    ProbabilityMeasure α :=
  ⟨∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac (f i), ⟨by
    rw [measure_finset_sum_apply]
    have hterm : ∀ i : ι,
        (ENNReal.ofReal (p i) • Measure.dirac (f i)) Set.univ = ENNReal.ofReal (p i) := fun i ↦ by
      simp
    simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hp0 i, hp1, ENNReal.ofReal_one]⟩⟩

lemma integral_discreteProbMeasure {α ι E : Type*} [TopologicalSpace α] [T1Space α]
    [MeasurableSpace α] [BorelSpace α] [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i : ι, p i = 1) (f : ι → α) (g : α → E) :
    ∫ a, g a ∂(discreteProbMeasure p hp0 hp1 f : Measure α) = ∑ i : ι, p i • g (f i) := by
  change ∫ a, g a ∂(∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac (f i)) = _
  rw [integral_finsetSum_measure fun i _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp0 i)]

lemma integrable_of_continuous_compact' {Ω E : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [NormedAddCommGroup E]
    [SecondCountableTopology E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → E} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ hC ω (Set.mem_univ ω))

lemma integral_prod_discreteProbMeasure {α ι E : Type*} [TopologicalSpace α]
    [CompactSpace α] [SecondCountableTopology α] [T1Space α] [MeasurableSpace α] [BorelSpace α]
    [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E]
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i : ι, p i = 1) (f : ι → α)
    {g : α × α → E} (hg : Continuous g) :
    ∫ q : α × α, g q
      ∂(((discreteProbMeasure p hp0 hp1 f).prod (discreteProbMeasure p hp0 hp1 f) :
          ProbabilityMeasure (α × α)) : Measure (α × α)) =
      ∑ j : ι, p j • ∑ k : ι, p k • g (f j, f k) := by
  let μd := discreteProbMeasure p hp0 hp1 f
  rw [ProbabilityMeasure.toMeasure_prod, integral_prod g (integrable_of_continuous_compact' hg)]
  rw [integral_discreteProbMeasure p hp0 hp1 f]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_discreteProbMeasure p hp0 hp1 f]

lemma map_fst_discreteProbMeasure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype ι] (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i : ι, p i = 1) (f : ι → α)
    (c : ι → β) :
    (discreteProbMeasure p hp0 hp1 fun i ↦ (f i, c i)).map Prod.fst =
      discreteProbMeasure p hp0 hp1 f := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_fst hs]
  change (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac (f i, c i)) (Prod.fst ⁻¹' s) =
    (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac (f i)) s
  rw [measure_finset_sum_apply, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hfi : f i ∈ s <;>
    simp [Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ hs, hfi]

lemma tendsto_integral_real_of_tendsto_prob {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μs : ℕ → ProbabilityMeasure α} {μ₀ : ProbabilityMeasure α}
    (hlim : Filter.Tendsto μs Filter.atTop (𝓝 μ₀)) {g : α → ℝ} (hg : Continuous g) :
    Filter.Tendsto (fun m ↦ ∫ a, g a ∂(μs m : Measure α)) Filter.atTop
      (𝓝 (∫ a, g a ∂(μ₀ : Measure α))) :=
  ((ProbabilityMeasure.continuous_integral_continuousMap (ContinuousMap.mk g hg)).tendsto μ₀).comp
    hlim

lemma tendsto_integral_rclike_of_tendsto_prob {𝕜 α : Type*} [RCLike 𝕜]
    [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μs : ℕ → ProbabilityMeasure α} {μ₀ : ProbabilityMeasure α}
    (hlim : Filter.Tendsto μs Filter.atTop (𝓝 μ₀)) {g : α → 𝕜} (hg : Continuous g) :
    Filter.Tendsto (fun m ↦ ∫ a, g a ∂(μs m : Measure α)) Filter.atTop
      (𝓝 (∫ a, g a ∂(μ₀ : Measure α))) := by
  have hdecomp (μ : Measure α) [IsFiniteMeasure μ] :
      (∫ a, g a ∂μ) =
        ((∫ a, RCLike.re (g a) ∂μ : ℝ) : 𝕜) +
          ((∫ a, RCLike.im (g a) ∂μ : ℝ) : 𝕜) * (RCLike.I : 𝕜) := by
    have hint : Integrable g μ := integrable_of_continuous_compact' (μ := μ) hg
    have hre : ∫ a, RCLike.re (g a) ∂μ = RCLike.re (∫ a, g a ∂μ) :=
      (RCLike.reCLM (K := 𝕜)).integral_comp_comm hint
    have him : ∫ a, RCLike.im (g a) ∂μ = RCLike.im (∫ a, g a ∂μ) :=
      (RCLike.imCLM (K := 𝕜)).integral_comp_comm hint
    rw [hre, him, RCLike.re_add_im]
  have hre_lim := ((RCLike.continuous_ofReal (K := 𝕜)).tendsto _).comp
    (tendsto_integral_real_of_tendsto_prob hlim (RCLike.continuous_re.comp hg))
  have him_lim := (((RCLike.continuous_ofReal (K := 𝕜)).tendsto _).comp
    (tendsto_integral_real_of_tendsto_prob hlim (RCLike.continuous_im.comp hg))).mul_const
      (RCLike.I : 𝕜)
  simpa only [Function.comp_apply, ← hdecomp] using hre_lim.add him_lim

lemma integral_euclidean_apply {𝕜 α : Type*} [RCLike 𝕜] {q : ℕ} [TopologicalSpace α]
    [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → EuclideanSpace 𝕜 (Fin q)} (hg : Continuous g) (r : Fin q) :
    (∫ a, g a ∂μ) r = ∫ a, (g a) r ∂μ := by
  have hcomm :=
    ((EuclideanSpace.proj (𝕜 := 𝕜) r).restrictScalars ℝ).integral_comp_comm
      (integrable_of_continuous_compact' (μ := μ) hg)
  exact hcomm.symm

lemma tendsto_integral_euclidean_of_tendsto_prob {𝕜 α : Type*} [RCLike 𝕜] {q : ℕ}
    [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μs : ℕ → ProbabilityMeasure α} {μ₀ : ProbabilityMeasure α}
    (hlim : Filter.Tendsto μs Filter.atTop (𝓝 μ₀))
    {g : α → EuclideanSpace 𝕜 (Fin q)} (hg : Continuous g) :
    Filter.Tendsto (fun m ↦ ∫ a, g a ∂(μs m : Measure α)) Filter.atTop
      (𝓝 (∫ a, g a ∂(μ₀ : Measure α))) := by
  have hdecomp (v : EuclideanSpace 𝕜 (Fin q)) :
      v = ∑ r : Fin q, v r • PiLp.single 2 r (1 : 𝕜) := by
    ext s
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  have hcoord (r : Fin q) :
      Filter.Tendsto (fun m ↦ (∫ a, g a ∂(μs m : Measure α)) r) Filter.atTop
        (𝓝 ((∫ a, g a ∂(μ₀ : Measure α)) r)) := by
    simp_rw [integral_euclidean_apply hg r]
    exact tendsto_integral_rclike_of_tendsto_prob hlim
      ((PiLp.continuous_apply 2 (fun _ : Fin q ↦ 𝕜) r).comp hg)
  let e_bas : Fin q → EuclideanSpace 𝕜 (Fin q) := fun r ↦ PiLp.single 2 r (1 : 𝕜)
  have hsum := tendsto_finset_sum (Finset.univ : Finset (Fin q)) fun r _ ↦
    (hcoord r).smul_const (e_bas r)
  simpa only [e_bas, ← hdecomp] using hsum

end DiscreteMeasureHelpers

/-! ### 2. Scalar-Sign Phase Defect and Continuous Cutoff Helpers -/

section PhaseDefectHelpers

/-- Quantitative scalar-sign phase defect: for any `c, z : 𝕜` with `‖c‖ ≤ 1`,
`‖z‖ * ‖c - scalarSign z‖ ^ 2 ≤ 2 * (‖z‖ - RCLike.re (c * z))`. -/
private lemma norm_mul_sub_scalarSign_sq_le {𝕜 : Type*} [RCLike 𝕜] {c z : 𝕜}
    (hc : ‖c‖ ≤ 1) :
    ‖z‖ * ‖c - scalarSign z‖ ^ 2 ≤ 2 * (‖z‖ - RCLike.re (c * z)) := by
  by_cases hz : z = 0
  · subst hz; simp
  · let s : 𝕜 := scalarSign z
    have hs_norm : ‖s‖ = 1 := norm_scalarSign z
    have hcz : RCLike.re (c * z) = ‖z‖ * RCLike.re (c * conj s) := by
      have hz_eq : z = conj s * (‖z‖ : 𝕜) := by
        rw [← RCLike.star_def, star_scalarSign_mul_norm]
      conv_lhs => rw [hz_eq, ← mul_assoc, mul_comm _ (‖z‖ : 𝕜), RCLike.re_ofReal_mul]
    have hsq : ‖c - s‖ ^ 2 = ‖c‖ ^ 2 + ‖s‖ ^ 2 - 2 * RCLike.re (c * conj s) := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [map_sub, RCLike.inner_apply, RCLike.mul_conj, ← RCLike.ofReal_pow,
        RCLike.ofReal_re]
      have h1 : RCLike.re (s * conj c) = RCLike.re (c * conj s) := by
        have hc_conj : conj (conj c) = c := by simp [← RCLike.star_def]
        rw [← RCLike.conj_re (s * conj c), map_mul, hc_conj, mul_comm]
      rw [h1]; ring
    have hc_sq : ‖c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c]
    have hle2 : ‖c - s‖ ^ 2 ≤ 2 - 2 * RCLike.re (c * conj s) := by
      rw [hsq, hs_norm]; nlinarith
    rw [hcz]
    nlinarith [norm_nonneg z]

/-- Continuous scalar-sign cutoff `(χ p : 𝕜) * scalarSign ⟪u p.1, u p.2⟫_𝕜` on `Ω × Ω`, where
`χ p = min 1 (max 0 (2 * ‖⟪u p.2, u p.1⟫_𝕜‖ / r₀ - 1))` vanishes for `‖⟪u p.2, u p.1⟫_𝕜‖ ≤ r₀/2`
and equals `1` for `‖⟪u p.2, u p.1⟫_𝕜‖ ≥ r₀`. -/
noncomputable def cutoffScalarSign {𝕜 Ω : Type*} [RCLike 𝕜] {n : ℕ}
    (u : Ω → EuclideanSpace 𝕜 (Fin n)) (r₀ : ℝ) (p : Ω × Ω) : 𝕜 :=
  ((min 1 (max 0 (2 * ‖⟪u p.2, u p.1⟫_𝕜‖ / r₀ - 1)) : ℝ) : 𝕜) * scalarSign ⟪u p.1, u p.2⟫_𝕜

lemma cutoffScalarSign_apply {𝕜 Ω : Type*} [RCLike 𝕜] {n : ℕ}
    (u : Ω → EuclideanSpace 𝕜 (Fin n)) (r₀ : ℝ) (p : Ω × Ω) :
    cutoffScalarSign u r₀ p =
      ((min 1 (max 0 (2 * ‖⟪u p.2, u p.1⟫_𝕜‖ / r₀ - 1)) : ℝ) : 𝕜) *
        scalarSign ⟪u p.1, u p.2⟫_𝕜 := by
  unfold cutoffScalarSign; rfl

lemma continuous_cutoffScalarSign {𝕜 Ω : Type*} [RCLike 𝕜] {n : ℕ} [TopologicalSpace Ω]
    {u : Ω → EuclideanSpace 𝕜 (Fin n)} (hu : Continuous u) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Continuous (cutoffScalarSign u r₀) := by
  let g : Ω × Ω → ℝ := fun p ↦ ‖⟪u p.2, u p.1⟫_𝕜‖
  have hg_cont : Continuous g := ((hu.comp continuous_snd).inner (hu.comp continuous_fst)).norm
  let χ : Ω × Ω → ℝ := fun p ↦ min 1 (max 0 (2 * g p / r₀ - 1))
  have hχ_cont : Continuous χ :=
    continuous_const.min (continuous_const.max
      (((continuous_const.mul hg_cont).div_const r₀).sub continuous_const))
  rw [continuous_iff_continuousAt]
  intro p₀
  by_cases hp₀ : ⟪u p₀.1, u p₀.2⟫_𝕜 = 0
  · have hg0 : g p₀ = 0 := by
      dsimp [g]; rw [norm_inner_symm, hp₀, norm_zero]
    have hev : cutoffScalarSign u r₀ =ᶠ[𝓝 p₀] 0 := by
      have hopen : {p : Ω × Ω | g p < r₀ / 2} ∈ 𝓝 p₀ :=
        (isOpen_lt hg_cont continuous_const).mem_nhds (by rw [Set.mem_ofPred_eq, hg0]; positivity)
      filter_upwards [hopen] with p hp
      have hle : 2 * g p / r₀ - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hr₀]; linarith [show g p < r₀ / 2 from hp]
      have hχ0 : χ p = 0 := by
        dsimp [χ]; rw [max_eq_left hle, min_eq_right zero_le_one]
      change ((χ p : ℝ) : 𝕜) * scalarSign ⟪u p.1, u p.2⟫_𝕜 = 0
      rw [hχ0, RCLike.ofReal_zero, zero_mul]
    exact continuousAt_const.congr hev.symm
  · have hinner_cont : Continuous (fun p : Ω × Ω ↦ ⟪u p.1, u p.2⟫_𝕜) :=
      (hu.comp continuous_fst).inner (hu.comp continuous_snd)
    have hnorm_ne : ((‖⟪u p₀.1, u p₀.2⟫_𝕜‖ : ℝ) : 𝕜) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr hp₀
    have hopen_ne : {p : Ω × Ω | ⟪u p.1, u p.2⟫_𝕜 ≠ 0} ∈ 𝓝 p₀ :=
      (isOpen_ne.preimage hinner_cont).mem_nhds hp₀
    have hsgn_ev : (fun p : Ω × Ω ↦ scalarSign ⟪u p.1, u p.2⟫_𝕜) =ᶠ[𝓝 p₀]
        fun p : Ω × Ω ↦ star ⟪u p.1, u p.2⟫_𝕜 / ((‖⟪u p.1, u p.2⟫_𝕜‖ : ℝ) : 𝕜) := by
      filter_upwards [hopen_ne] with p hp
      rw [scalarSign_def, ite_eq_right_iff.mpr fun h ↦ (hp h).elim]
    have hsgn_cont : ContinuousAt (fun p : Ω × Ω ↦ scalarSign ⟪u p.1, u p.2⟫_𝕜) p₀ :=
      ((continuous_star.comp hinner_cont).continuousAt.div
        (RCLike.continuous_ofReal.comp hinner_cont.norm).continuousAt hnorm_ne).congr hsgn_ev.symm
    exact ((RCLike.continuous_ofReal.comp hχ_cont).continuousAt).mul hsgn_cont

lemma norm_sub_cutoffScalarSign_sq_le {𝕜 Ω : Type*} [RCLike 𝕜] {n : ℕ}
    (u : Ω → EuclideanSpace 𝕜 (Fin n)) {r₀ : ℝ} (hr₀ : 0 < r₀) (p : Ω × Ω) {c : 𝕜}
    (hc : ‖c‖ ≤ 1) :
    let χ : ℝ := min 1 (max 0 (2 * ‖⟪u p.2, u p.1⟫_𝕜‖ / r₀ - 1))
    ‖c - cutoffScalarSign u r₀ p‖ ^ 2 ≤
      (8 / r₀) * (‖⟪u p.2, u p.1⟫_𝕜‖ - RCLike.re (c * ⟪u p.1, u p.2⟫_𝕜)) + 4 * (1 - χ) := by
  intro χ
  let z : 𝕜 := ⟪u p.1, u p.2⟫_𝕜
  have hz_norm : ‖⟪u p.2, u p.1⟫_𝕜‖ = ‖z‖ := norm_inner_symm _ _
  have hχ0 : 0 ≤ χ := le_min zero_le_one (le_max_left _ _)
  have hχ1 : χ ≤ 1 := min_le_left _ _
  have hdef := norm_mul_sub_scalarSign_sq_le (z := z) hc
  have hnonneg_def : 0 ≤ ‖z‖ - RCLike.re (c * z) := by
    have hre : RCLike.re (c * z) ≤ ‖z‖ :=
      (RCLike.re_le_norm _).trans ((norm_mul c z).trans_le
        (mul_le_of_le_one_left (norm_nonneg z) hc))
    linarith
  by_cases hlt : ‖z‖ < r₀ / 2
  · have hle : 2 * ‖⟪u p.2, u p.1⟫_𝕜‖ / r₀ - 1 ≤ 0 := by
      rw [hz_norm, sub_nonpos, div_le_one hr₀]; linarith
    have hχ_zero : χ = 0 := by dsimp [χ]; rw [max_eq_left hle, min_eq_right zero_le_one]
    have hcut_zero : cutoffScalarSign u r₀ p = 0 := by
      change ((χ : ℝ) : 𝕜) * _ = 0; rw [hχ_zero, RCLike.ofReal_zero, zero_mul]
    rw [hcut_zero, sub_zero, hχ_zero, hz_norm]
    have hc2 : ‖c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c]
    have hpos_term : 0 ≤ (8 / r₀) * (‖z‖ - RCLike.re (c * z)) := by positivity
    linarith
  · push Not at hlt
    let s : 𝕜 := scalarSign z
    have hcut_sub : s - cutoffScalarSign u r₀ p = ((1 - χ : ℝ) : 𝕜) * s := by
      change s - ((χ : ℝ) : 𝕜) * scalarSign z = _
      rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_mul, one_mul]
    have htri : ‖c - cutoffScalarSign u r₀ p‖ ≤ ‖c - s‖ + (1 - χ) := by
      calc ‖c - cutoffScalarSign u r₀ p‖
          = ‖(c - s) + (s - cutoffScalarSign u r₀ p)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖c - s‖ + ‖s - cutoffScalarSign u r₀ p‖ := norm_add_le _ _
        _ = ‖c - s‖ + (1 - χ) * ‖s‖ := by
            rw [hcut_sub, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
        _ ≤ ‖c - s‖ + (1 - χ) * 1 := by
            gcongr; exact norm_scalarSign_le_one z
        _ = ‖c - s‖ + (1 - χ) := by ring
    have hsq_tri : ‖c - cutoffScalarSign u r₀ p‖ ^ 2 ≤ 2 * ‖c - s‖ ^ 2 + 2 * (1 - χ) ^ 2 := by
      have h0 : 0 ≤ ‖c - cutoffScalarSign u r₀ p‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖c - s‖ - (1 - χ)), norm_nonneg (c - s)]
    have hcs_bound : 2 * ‖c - s‖ ^ 2 ≤ (8 / r₀) * (‖z‖ - RCLike.re (c * z)) := by
      have h1 : (r₀ / 2) * ‖c - s‖ ^ 2 ≤ ‖z‖ * ‖c - s‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hlt (sq_nonneg _)
      have h2 : (r₀ / 2) * ‖c - s‖ ^ 2 ≤ 2 * (‖z‖ - RCLike.re (c * z)) := h1.trans hdef
      rw [div_mul_eq_mul_div, le_div_iff₀' hr₀]
      linarith
    have hχ_sq : (1 - χ) ^ 2 ≤ 1 - χ := by nlinarith
    rw [hz_norm]
    change ‖c - cutoffScalarSign u r₀ p‖ ^ 2 ≤ (8 / r₀) * (‖z‖ - RCLike.re (c * z)) + 4 * (1 - χ)
    linarith

end PhaseDefectHelpers

/-! ### 3. `L^2(μ)` Quotient Inner-Product Wrapper -/

section QuotL2Wrapper

private structure QuotL2 (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (V : Submodule 𝕜 X) where
  val : X ⧸ V

private lemma QuotL2.ext {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {V : Submodule 𝕜 X} {a b : QuotL2 𝕜 V} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

private local instance instAddCommGroupQuotL2 {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] {V : Submodule 𝕜 X} : AddCommGroup (QuotL2 𝕜 V) where
  zero := ⟨0⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul k a := ⟨k • a.val⟩
  zsmul z a := ⟨z • a.val⟩
  add_assoc a b c := QuotL2.ext (add_assoc a.val b.val c.val)
  zero_add a := QuotL2.ext (zero_add a.val)
  add_zero a := QuotL2.ext (add_zero a.val)
  nsmul_zero a := QuotL2.ext (zero_smul ℕ a.val)
  nsmul_succ k a := QuotL2.ext (succ_nsmul a.val k)
  sub_eq_add_neg a b := QuotL2.ext (sub_eq_add_neg a.val b.val)
  zsmul_zero' a := QuotL2.ext (zero_smul ℤ a.val)
  zsmul_succ' k a := QuotL2.ext (SubNegMonoid.zsmul_succ' k a.val)
  zsmul_neg' k a := QuotL2.ext (SubNegMonoid.zsmul_neg' k a.val)
  neg_add_cancel a := QuotL2.ext (neg_add_cancel a.val)
  add_comm a b := QuotL2.ext (add_comm a.val b.val)

private local instance instModuleQuotL2 {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {V : Submodule 𝕜 X} : Module 𝕜 (QuotL2 𝕜 V) where
  smul c a := ⟨c • a.val⟩
  one_smul a := QuotL2.ext (one_smul 𝕜 a.val)
  mul_smul c d a := QuotL2.ext (mul_smul c d a.val)
  smul_zero c := QuotL2.ext (smul_zero c)
  smul_add c a b := QuotL2.ext (smul_add c a.val b.val)
  add_smul c d a := QuotL2.ext (add_smul c d a.val)
  zero_smul a := QuotL2.ext (zero_smul 𝕜 a.val)

private def quotL2Equiv {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (V : Submodule 𝕜 X) : QuotL2 𝕜 V ≃ₗ[𝕜] (X ⧸ V) where
  toFun := QuotL2.val
  invFun q := ⟨q⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma integral_norm_eq_zero_of_sq_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable f μ) (hsq_int : Integrable (fun ω ↦ (f ω) ^ 2) μ)
    (hsq0 : ∫ ω, (f ω) ^ 2 ∂μ = 0) :
    ∫ ω, f ω ∂μ = 0 := by
  refine le_antisymm ?_ (integral_nonneg hf0)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hbound : ∀ ω, f ω ≤ ε + (1 / (4 * ε)) * (f ω) ^ 2 := fun ω ↦ by
    have h4ε : 0 < 4 * ε := by positivity
    refine le_of_mul_le_mul_left ?_ h4ε
    have hcancel : (4 * ε) * ((1 / (4 * ε)) * (f ω) ^ 2) = (f ω) ^ 2 := by
      field_simp [h4ε.ne']
    nlinarith [sq_nonneg (f ω - 2 * ε), hcancel]
  calc ∫ ω, f ω ∂μ
      ≤ ∫ ω, (ε + (1 / (4 * ε)) * (f ω) ^ 2) ∂μ :=
        integral_mono hf_int ((integrable_const ε).add (hsq_int.const_mul _)) hbound
    _ = (∫ _ω, ε ∂μ) + (1 / (4 * ε)) * ∫ ω, (f ω) ^ 2 ∂μ := by
        rw [integral_add (integrable_const ε) (hsq_int.const_mul _), integral_const_mul]
    _ = ε := by simp [hsq0]

/-- Extracting an `L^2(μ)`-orthonormal family `y : Fin q → X` representing `X ⧸ V_∞` and computing
`LinearMap.trace 𝕜 X L` as `∑ r : Fin q, ∫ ω, conj (evalΩ ω (y r)) * evalΩ ω (L (y r)) ∂μ`. -/
lemma exists_l2_quotient_orthonormal_trace {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {evalΩ : Ω → StrongDual 𝕜 X}
    (hΩ_eval : ∀ x : X, Continuous fun ω : Ω ↦ evalΩ ω x)
    (hΩ_norm : ∀ (ω : Ω) (x : X), ‖evalΩ ω x‖ ≤ ‖x‖)
    (μ : ProbabilityMeasure Ω) (L : X →ₗ[𝕜] X)
    (hL_bound : ∀ x : X, ∫ ω, ‖evalΩ ω x‖ ^ 2 ∂(μ : Measure Ω) = 0 → L x = 0) :
    ∃ (V : Submodule 𝕜 X) (q : ℕ) (y : Fin q → X),
      q = Module.finrank 𝕜 (X ⧸ V) ∧
      q + Module.finrank 𝕜 V = Module.finrank 𝕜 X ∧
      (∀ x : X, x ∈ V ↔ ∫ ω, ‖evalΩ ω x‖ ^ 2 ∂(μ : Measure Ω) = 0) ∧
      (∀ r s : Fin q,
        ∫ ω, conj (evalΩ ω (y r)) * evalΩ ω (y s) ∂(μ : Measure Ω) =
          if r = s then 1 else 0) ∧
      LinearMap.trace 𝕜 X L =
        ∑ r : Fin q,
          ∫ ω, conj (evalΩ ω (y r)) * evalΩ ω (L (y r)) ∂(μ : Measure Ω) := by
  classical
  let μm : Measure Ω := (μ : Measure Ω)
  let sqInt : X → ℝ := fun x ↦ ∫ ω, ‖evalΩ ω x‖ ^ 2 ∂μm
  have hsq_cont (x : X) : Continuous (fun ω : Ω ↦ ‖evalΩ ω x‖ ^ 2) :=
    ((hΩ_eval x).norm).pow 2
  have hsq_int (x : X) : Integrable (fun ω : Ω ↦ ‖evalΩ ω x‖ ^ 2) μm :=
    integrable_of_continuous_compact' (hsq_cont x)
  let V : Submodule 𝕜 X :=
    { carrier := {x : X | sqInt x = 0}
      zero_mem' := by simp [sqInt]
      add_mem' := fun {a b} ha hb ↦ by
        refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
        have hle : ∀ ω : Ω, ‖evalΩ ω (a + b)‖ ^ 2 ≤
            2 * ‖evalΩ ω a‖ ^ 2 + 2 * ‖evalΩ ω b‖ ^ 2 := fun ω ↦ by
          have htri : ‖evalΩ ω (a + b)‖ ≤ ‖evalΩ ω a‖ + ‖evalΩ ω b‖ := by
            rw [map_add]; exact norm_add_le _ _
          have h0 : 0 ≤ ‖evalΩ ω (a + b)‖ := norm_nonneg _
          nlinarith [sq_nonneg (‖evalΩ ω a‖ - ‖evalΩ ω b‖)]
        calc sqInt (a + b)
            ≤ ∫ ω, (2 * ‖evalΩ ω a‖ ^ 2 + 2 * ‖evalΩ ω b‖ ^ 2) ∂μm :=
              integral_mono (hsq_int (a + b)) ((hsq_int a).const_mul 2 |>.add
                ((hsq_int b).const_mul 2)) hle
          _ = 2 * sqInt a + 2 * sqInt b := by
              rw [integral_add ((hsq_int a).const_mul 2) ((hsq_int b).const_mul 2),
                integral_const_mul, integral_const_mul]
          _ = 0 := by rw [ha, hb]; ring
      smul_mem' := fun c {a} ha ↦ by
        have ha' : ∫ ω, ‖evalΩ ω a‖ ^ 2 ∂μm = 0 := ha
        have heq : (fun ω : Ω ↦ ‖evalΩ ω (c • a)‖ ^ 2) =
            fun ω : Ω ↦ ‖c‖ ^ 2 * ‖evalΩ ω a‖ ^ 2 := by
          ext ω; rw [map_smul, norm_smul, mul_pow]
        dsimp [sqInt]; rw [heq, integral_const_mul, ha', mul_zero] }
  let ipX : X → X → 𝕜 := fun x z ↦
    ∫ ω, conj (evalΩ ω x) * evalΩ ω z ∂μm
  have hip_cont (x z : X) :
      Continuous (fun ω : Ω ↦ conj (evalΩ ω x) * evalΩ ω z) :=
    (continuous_star.comp (hΩ_eval x)).mul (hΩ_eval z)
  have hip_int (x z : X) :
      Integrable (fun ω : Ω ↦ conj (evalΩ ω x) * evalΩ ω z) μm :=
    integrable_of_continuous_compact' (hip_cont x z)
  have hip_zero_left {x : X} (hx : x ∈ V) (z : X) : ipX x z = 0 := by
    have hnorm1 : ∫ ω, ‖evalΩ ω x‖ ∂μm = 0 :=
      integral_norm_eq_zero_of_sq_eq_zero (fun _ ↦ norm_nonneg _)
        (integrable_of_continuous_compact' (hΩ_eval x).norm) (hsq_int x) hx
    refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
    calc ‖ipX x z‖
        ≤ ∫ ω, ‖conj (evalΩ ω x) * evalΩ ω z‖ ∂μm :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (‖z‖ * ‖evalΩ ω x‖) ∂μm := by
          refine integral_mono (hip_int x z).norm
            ((integrable_of_continuous_compact' (hΩ_eval x).norm).const_mul ‖z‖) fun ω ↦ ?_
          rw [norm_mul, RCLike.norm_conj, mul_comm]
          exact mul_le_mul_of_nonneg_right (hΩ_norm ω z) (norm_nonneg _)
      _ = ‖z‖ * ∫ ω, ‖evalΩ ω x‖ ∂μm := integral_const_mul _ _
      _ = 0 := by rw [hnorm1, mul_zero]
  have hip_symm (x z : X) : conj (ipX z x) = ipX x z := by
    have hcomm := (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap.integral_comp_comm (hip_int z x)
    have hlhs : conj (ipX z x) = (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap (ipX z x) := rfl
    rw [hlhs, ← hcomm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [mul_comm]
  have hip_zero_right (x : X) {z : X} (hz : z ∈ V) : ipX x z = 0 := by
    rw [← hip_symm x z, hip_zero_left hz x, map_zero]
  have hip_add_left (x₁ x₂ z : X) : ipX (x₁ + x₂) z = ipX x₁ z + ipX x₂ z := by
    have heq : (fun ω : Ω ↦ conj (evalΩ ω (x₁ + x₂)) * evalΩ ω z) =
        fun ω : Ω ↦ conj (evalΩ ω x₁) * evalΩ ω z + conj (evalΩ ω x₂) * evalΩ ω z := by
      ext ω; simp [map_add, add_mul]
    dsimp [ipX]; rw [heq, integral_add (hip_int x₁ z) (hip_int x₂ z)]
  have hip_add_right (x z₁ z₂ : X) : ipX x (z₁ + z₂) = ipX x z₁ + ipX x z₂ := by
    rw [← hip_symm, hip_add_left, map_add, hip_symm, hip_symm]
  have hip_neg_left (x z : X) : ipX (-x) z = -ipX x z := by
    have heq : (fun ω : Ω ↦ conj (evalΩ ω (-x)) * evalΩ ω z) =
        fun ω : Ω ↦ -(conj (evalΩ ω x) * evalΩ ω z) := by
      ext ω; simp
    dsimp [ipX]; rw [heq, integral_neg]
  have hip_self (x : X) : ipX x x = ((sqInt x : ℝ) : 𝕜) := by
    have heq : (fun ω : Ω ↦ conj (evalΩ ω x) * evalΩ ω x) =
        fun ω : Ω ↦ ((‖evalΩ ω x‖ ^ 2 : ℝ) : 𝕜) := by
      ext ω; rw [RCLike.conj_mul, RCLike.ofReal_pow]
    dsimp [ipX]
    rw [heq]
    exact (RCLike.ofRealCLM (K := 𝕜)).integral_comp_comm (hsq_int x)
  let ipQ : (X ⧸ V) → (X ⧸ V) → 𝕜 := fun q₁ q₂ ↦
    Quotient.liftOn₂' q₁ q₂ ipX fun a₁ a₂ b₁ b₂ h₁ h₂ ↦ by
      have ha : a₁ - b₁ ∈ V := (Submodule.Quotient.eq V).mp (Quotient.sound h₁)
      have hb : a₂ - b₂ ∈ V := (Submodule.Quotient.eq V).mp (Quotient.sound h₂)
      have hd1 : ipX a₁ a₂ - ipX b₁ a₂ = ipX (a₁ - b₁) a₂ := by
        rw [show a₁ - b₁ = a₁ + (-b₁) from sub_eq_add_neg a₁ b₁, hip_add_left, hip_neg_left,
          ← sub_eq_add_neg]
      have hd2 : ipX b₁ a₂ - ipX b₁ b₂ = ipX b₁ (a₂ - b₂) := by
        rw [show a₂ - b₂ = a₂ + (-b₂) from sub_eq_add_neg a₂ b₂, hip_add_right,
          ← hip_symm b₁ (-b₂), hip_neg_left, map_neg, hip_symm, ← sub_eq_add_neg]
      rw [hip_zero_left ha a₂] at hd1
      rw [hip_zero_right b₁ hb] at hd2
      exact (sub_eq_zero.mp hd1).trans (sub_eq_zero.mp hd2)
  let core : InnerProductSpace.Core 𝕜 (QuotL2 𝕜 V) :=
    { inner := fun a b ↦ ipQ a.val b.val
      conj_inner_symm := fun a b ↦ by
        rcases Quotient.exists_rep a.val with ⟨x, hx⟩
        rcases Quotient.exists_rep b.val with ⟨z, hz⟩
        rw [← hx, ← hz]; exact hip_symm x z
      re_inner_nonneg := fun a ↦ by
        rcases Quotient.exists_rep a.val with ⟨x, hx⟩
        rw [← hx]; change 0 ≤ RCLike.re (ipX x x)
        rw [hip_self x, RCLike.ofReal_re]
        exact integral_nonneg fun _ ↦ sq_nonneg _
      definite := fun a ha0 ↦ by
        rcases Quotient.exists_rep a.val with ⟨x, hx⟩
        apply QuotL2.ext; rw [← hx]
        change Submodule.Quotient.mk x = 0
        rw [Submodule.Quotient.mk_eq_zero]
        have hip0 : ipX x x = 0 := by
          have hq0 : ipQ a.val a.val = 0 := ha0
          rw [← hx] at hq0; exact hq0
        rw [hip_self x] at hip0
        exact RCLike.ofReal_eq_zero.mp hip0
      add_left := fun a b c ↦ by
        rcases Quotient.exists_rep a.val with ⟨x₁, hx₁⟩
        rcases Quotient.exists_rep b.val with ⟨x₂, hx₂⟩
        rcases Quotient.exists_rep c.val with ⟨z, hz⟩
        change ipQ (a.val + b.val) c.val = ipQ a.val c.val + ipQ b.val c.val
        rw [← hx₁, ← hx₂, ← hz]; exact hip_add_left x₁ x₂ z
      smul_left := fun a b c ↦ by
        rcases Quotient.exists_rep a.val with ⟨x, hx⟩
        rcases Quotient.exists_rep b.val with ⟨z, hz⟩
        change ipQ (c • a.val) b.val = conj c * ipQ a.val b.val
        rw [← hx, ← hz]
        change ipX (c • x) z = conj c * ipX x z
        have heq : (fun ω : Ω ↦ conj (evalΩ ω (c • x)) * evalΩ ω z) =
            fun ω : Ω ↦ conj c * (conj (evalΩ ω x) * evalΩ ω z) := by
          ext ω; simp [map_smul, mul_assoc]
        dsimp [ipX]; rw [heq, integral_const_mul] }
  let _ : NormedAddCommGroup (QuotL2 𝕜 V) := core.toNormedAddCommGroup
  let _ : InnerProductSpace 𝕜 (QuotL2 𝕜 V) := InnerProductSpace.ofCore core.toCore
  let eQ := quotL2Equiv V
  have _ : FiniteDimensional 𝕜 (QuotL2 𝕜 V) := Module.Finite.equiv eQ.symm
  let q : ℕ := Module.finrank 𝕜 (X ⧸ V)
  have hq_dim : Module.finrank 𝕜 (QuotL2 𝕜 V) = q := eQ.finrank_eq
  let b₀ := stdOrthonormalBasis 𝕜 (QuotL2 𝕜 V)
  let b : OrthonormalBasis (Fin q) 𝕜 (QuotL2 𝕜 V) := b₀.reindex (finCongr hq_dim)
  have hy_ex : ∀ r : Fin q, ∃ yr : X, Submodule.Quotient.mk yr = (b r).val :=
    fun r ↦ Quotient.exists_rep (b r).val
  choose y hy using hy_ex
  have hV_ker : V ≤ LinearMap.ker L := fun x hx ↦ LinearMap.mem_ker.mpr (hL_bound x hx)
  have hV_comap : V ≤ V.comap L := fun x hx ↦ by
    rw [Submodule.mem_comap, hL_bound x hx]; exact V.zero_mem
  let L_quot : (X ⧸ V) →ₗ[𝕜] (X ⧸ V) := V.mapQ V L hV_comap
  let L_Q : QuotL2 𝕜 V →ₗ[𝕜] QuotL2 𝕜 V := eQ.symm.conj L_quot
  have htr_eq : LinearMap.trace 𝕜 X L = LinearMap.trace 𝕜 (QuotL2 𝕜 V) L_Q := by
    rw [← LinearMap.trace_mapQ_eq_trace_of_le_ker V L hV_ker hV_comap]
    exact (LinearMap.trace_conj' L_quot eQ.symm).symm
  have htr_sum : LinearMap.trace 𝕜 (QuotL2 𝕜 V) L_Q = ∑ r : Fin q, ⟪b r, L_Q (b r)⟫_𝕜 := by
    rw [LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis L_Q, Matrix.trace]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, b.repr_apply_apply]
  refine ⟨V, q, y, rfl, Submodule.finrank_quotient_add_finrank V, fun _ ↦ Iff.rfl,
    fun r s ↦ ?_, ?_⟩
  · have horth := orthonormal_iff_ite.mp b.orthonormal r s
    change ipQ (b r).val (b s).val = _ at horth
    rw [← hy r, ← hy s] at horth
    exact horth
  · rw [htr_eq, htr_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change ipQ (b r).val (L_quot (b r).val) = _
    rw [← hy r, Submodule.mapQ_apply]
    rfl

end QuotL2Wrapper

end Papers.arxiv_2505_24526
