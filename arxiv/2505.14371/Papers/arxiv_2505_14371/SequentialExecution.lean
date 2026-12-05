module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anh Duc Nguyen, Ilia Markov, Frank
   Zhengqing Wu, Ali Ramezani-Kebrya, Kimon Antonakopoulos, Dan Alistarh, Volkan Cevher,
   "Layer-wise Quantization for Quantized Optimistic Dual Averaging", arXiv:2505.14371 (v1),
   https://arxiv.org/abs/2505.14371v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14371.QuantizationBounds
public import Papers.arxiv_2505_14371.StochasticProcess

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Bases

/-!
# Sequential Adapted $K$-Node QODA Execution and Stage-Oracle Moment Bounds

Sequential stochastic execution infrastructure on `RunHistory` and `NodeBatch` for
`arXiv:2505.14371v1` (*Layer-wise Quantization for Quantized Optimistic Dual Averaging*):

1. **Joint noise measurability and supremum integrability**: Borel-product measurability of
   state-dependent noise kernels (`StronglyMeasurableNoise`,
   `stronglyMeasurableNoise_of_continuous_left`, `stronglyMeasurableNoise_rcdOracle`) and
   measurable/integrable suprema over separable test domains
   (`measurable_sSup_image_of_continuousOn`, `integrable_restrictedGap_of_integrable`).
2. **Scaled averaged-feedback learning-rate schedule**: `scaledAvgStepsize` and its reciprocal,
   antotonicity, and stabilized AdaGrad sum bounds (`sum_scaledAvgStepsize_succ_mul_diff_le`).
3. **Sequential adapted QODA trajectories**: parallel $K$-node uncompressed and layer-wise quantized
   batch oracles (`uncompressedBatchOracle`, `quantizedBatchOracle`), projected and unconstrained
   QODA primal/midpoint/ergodic trajectories (`projOdaPrimalX`, `projOdaMidpointX`,
   `projQodaFeedback`, `projQodaErgodicMidpoint`, `qodaFeedback`, `qodaErgodicMidpoint`), and
   adapted stage-oracle moment, Pythagoras, and martingale-orthogonality bounds
   (`IsRegularStageOracle`, `projQoda_stage_moment_bounds`,
   `expected_restrictedGap_projQodaErgodicMidpoint_le`, `quantSample_prod_properties`,
   `isRegularStageOracle_uncompressed`, `isRegularStageOracle_quantized`).

## Main declarations

- **Measurability & suprema**:
  `Papers.arxiv_2505_14371.StronglyMeasurableNoise`,
  `Papers.arxiv_2505_14371.stronglyMeasurableNoise_of_continuous_left`,
  `Papers.arxiv_2505_14371.stronglyMeasurableNoise_rcdOracle`,
  `Papers.arxiv_2505_14371.measurable_sSup_image_of_continuousOn`,
  `Papers.arxiv_2505_14371.sSup_image_add_const`,
  `Papers.arxiv_2505_14371.integrable_restrictedGap_of_integrable`,
  `Papers.arxiv_2505_14371.integrable_sSup_inner_sub_of_integrable`.
- **Scaled learning rates**:
  `Papers.arxiv_2505_14371.scaledAvgStepsize`,
  `Papers.arxiv_2505_14371.scaledAvgStepsize_pos`,
  `Papers.arxiv_2505_14371.scaledAvgStepsize_antitone`,
  `Papers.arxiv_2505_14371.sum_scaledAvgStepsize_succ_mul_diff_le`.
- **Sequential QODA execution**:
  `Papers.arxiv_2505_14371.uncompressedBatchOracle`,
  `Papers.arxiv_2505_14371.quantizedBatchOracle`,
  `Papers.arxiv_2505_14371.projOdaPrimalX`,
  `Papers.arxiv_2505_14371.projOdaMidpointX`,
  `Papers.arxiv_2505_14371.projQodaFeedback`,
  `Papers.arxiv_2505_14371.projQodaErgodicMidpoint`,
  `Papers.arxiv_2505_14371.qodaFeedback`,
  `Papers.arxiv_2505_14371.qodaErgodicMidpoint`,
  `Papers.arxiv_2505_14371.projQodaFeedback_succ_eq_oracle`,
  `Papers.arxiv_2505_14371.IsRegularStageOracle`,
  `Papers.arxiv_2505_14371.stageBatchOracle`,
  `Papers.arxiv_2505_14371.projQoda_stage_moment_bounds`,
  `Papers.arxiv_2505_14371.expected_restrictedGap_projQodaErgodicMidpoint_le`,
  `Papers.arxiv_2505_14371.quantSample_prod_properties`,
  `Papers.arxiv_2505_14371.isRegularStageOracle_uncompressed`,
  `Papers.arxiv_2505_14371.isRegularStageOracle_quantized`.

## Source correspondence

- `algorithm.tex`: `\label{alg:Q-OptDA+X}`, `\label{eq:general_stepsize}`.
- `guarantees.tex`: `\label{sec:algorithm_complexity}`.
- `appendix.tex`: `\label{lemma:compression_absolute}`, `\label{sec:rel_gen}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped BigOperators RealInnerProductSpace Topology MeasureTheory Papers.arxiv_2505_14371
open MeasureTheory Filter
open Finset (Icc)
open Real (sqrt)

namespace Papers.arxiv_2505_14371

/-! ### 1. Measurability, Scaled Step-Size Schedule, and Sequential QODA Execution -/
section StochasticQODAExecution

private def BC (E : Type*) : Type _ := E
private instance {E : Type*} [t : TopologicalSpace E] : TopologicalSpace (BC E) := t
private instance {E : Type*} [TopologicalSpace E] : MeasurableSpace (BC E) := borel E
private instance {E : Type*} [TopologicalSpace E] : BorelSpace (BC E) := ⟨rfl⟩
private instance {E : Type*} [g : NormedAddCommGroup E] : NormedAddCommGroup (BC E) := g
private instance {E : Type*} [TopologicalSpace E] [s : SecondCountableTopology E] :
    SecondCountableTopology (BC E) := s
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma iAdd {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}
    {f g : α → F} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω ↦ f ω + g ω) μ := hf.add hg

private lemma iSub {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}
    {f g : α → F} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω ↦ f ω - g ω) μ := hf.sub hg

private lemma sum_Icc_succ_right {M : Type*} [AddCommMonoid M] (a m : ℕ) (hm : a ≤ m + 1)
    (f : ℕ → M) : (∑ t ∈ Icc a (m + 1), f t) = f (m + 1) + ∑ t ∈ Icc a m, f t := by
  rw [show Icc a (m + 1) = insert (m + 1) (Icc a m) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
  exact Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)

private lemma norm_sq_add_le {F : Type*} [NormedAddCommGroup F] (x y : F) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2, sq_nonneg (‖x‖ - ‖y‖)]

private lemma norm_sq_sub_le {F : Type*} [NormedAddCommGroup F] (x y : F) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2, sq_nonneg (‖x‖ - ‖y‖)]

/-- Joint strong measurability of a state-dependent noise kernel $U : E \to \Omega \to E$ with
respect to the Borel $\sigma$-algebra on $E$ and the sample $\sigma$-algebra on $\Omega$. -/
def StronglyMeasurableNoise {E Ω : Type*} [TopologicalSpace E] [MeasurableSpace Ω]
    (U : E → Ω → E) : Prop :=
  StronglyMeasurable[@Prod.instMeasurableSpace E Ω (borel E) _] (Function.uncurry U)

/-- Composition of `StronglyMeasurableNoise` with a strongly measurable state and measurable sample
variable. -/
lemma StronglyMeasurableNoise.comp_state_sample {E Ω H : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] [MeasurableSpace H] {U : E → Ω → E} (hU : StronglyMeasurableNoise U)
    {x : H → E} (hx : StronglyMeasurable x) {s : H → Ω} (hs : Measurable s) :
    StronglyMeasurable (fun h : H ↦ U (x h) (s h)) := by
  let xB : H → BC E := x; have hx' : StronglyMeasurable xB := hx
  exact (hU : StronglyMeasurable fun z : BC E × Ω ↦ U z.1 z.2).comp_measurable
    (hx'.measurable.prodMk hs)

/-- Zero noise satisfies `StronglyMeasurableNoise`. -/
lemma stronglyMeasurableNoise_zero {E Ω : Type*} [TopologicalSpace E] [MeasurableSpace Ω]
    [Zero E] : StronglyMeasurableNoise (fun (_ : E) (_ : Ω) ↦ (0 : E)) :=
  (stronglyMeasurable_const : StronglyMeasurable fun _ : BC E × Ω ↦ (0 : E))

/-- State-independent strongly measurable noise satisfies `StronglyMeasurableNoise`. -/
lemma stronglyMeasurableNoise_const_left {E Ω : Type*} [TopologicalSpace E] [MeasurableSpace Ω]
    {ξ : Ω → E} (hξ : StronglyMeasurable ξ) : StronglyMeasurableNoise (fun _ ω ↦ ξ ω) :=
  (hξ.comp_measurable measurable_snd : StronglyMeasurable fun z : BC E × Ω ↦ ξ z.2)

/-- Carathéodory criterion for `StronglyMeasurableNoise` on a second-countable normed group $E$. -/
theorem stronglyMeasurableNoise_of_continuous_left {E Ω : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace Ω] {U : E → Ω → E}
    (hcont : ∀ ω : Ω, Continuous fun x : E ↦ U x ω) (hmeas : ∀ x : E, StronglyMeasurable (U x)) :
    StronglyMeasurableNoise U := by
  classical
  have h1 : StronglyMeasurable (fun z : BC E × Ω ↦ (z.1 : BC E)) :=
    measurable_fst.stronglyMeasurable
  let ap := h1.approx
  refine (stronglyMeasurable_of_tendsto atTop (f := fun n (z : BC E × Ω) ↦ U (ap n z) z.2)
    (fun n ↦ ?_) (tendsto_pi_nhds.mpr fun z ↦ by
      have htend : Tendsto (fun n ↦ (ap n z : E)) atTop (𝓝 z.1) := h1.tendsto_approx z
      exact (hcont z.2).continuousAt.tendsto.comp htend) :
    StronglyMeasurable fun z : BC E × Ω ↦ U z.1 z.2)
  rw [show (fun z : BC E × Ω ↦ U (ap n z) z.2) = ∑ e ∈ (ap n).range,
      Set.indicator ((ap n) ⁻¹' {e}) (fun z : BC E × Ω ↦ U e z.2) from by
    ext z; rw [Finset.sum_apply, Finset.sum_eq_single (ap n z)]; · simp
    · intro e _ hne; simp [show z ∉ (ap n) ⁻¹' {e} from fun h ↦ hne h.symm]
    · exact fun hn ↦ (hn ((ap n).mem_range_self z)).elim]
  exact Finset.stronglyMeasurable_sum (ap n).range fun e _ ↦
    ((hmeas e).comp_measurable measurable_snd).indicator ((ap n).measurableSet_fiber e)

/-- Random Coordinate Descent noise $g_{\mathrm{RCD}}(x; i) - A(x)$ satisfies
`StronglyMeasurableNoise` whenever $A$ is continuous. -/
theorem stronglyMeasurableNoise_rcdOracle {d : ℕ} [MeasurableSpace (Fin d)]
    [MeasurableSingletonClass (Fin d)] {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA : Continuous A) : StronglyMeasurableNoise (fun x (i : Fin d) ↦ rcdOracle A x i - A x) := by
  refine stronglyMeasurableNoise_of_continuous_left (fun i ↦ ?_) fun _ ↦
    StronglyMeasurable.of_discrete
  have hb : (fun x : Euc d ↦ rcdOracle A x i) = fun x ↦ ((d : ℝ) * (A x).ofLp i) •
      EuclideanSpace.single i (1 : ℝ) := by ext x j; simp [rcdOracle_ofLp, eq_comm]
  exact ((by rw [hb]; exact (continuous_const.mul
    ((EuclideanSpace.proj i).continuous.comp hA)).smul continuous_const) : Continuous _).sub hA

/-- Measurability of the pointwise supremum over a nonempty subspace of a second-countable space
when each sample path is continuous on `Xcal`. -/
lemma measurable_sSup_image_of_continuousOn {E α : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [MeasurableSpace α] {Xcal : Set E} (hX_ne : Xcal.Nonempty)
    {F : α → E → ℝ} (hcont : ∀ ω : α, ContinuousOn (F ω) Xcal)
    (hmeas : ∀ p ∈ Xcal, Measurable fun ω : α ↦ F ω p) (hbdd : ∀ ω : α, BddAbove ((F ω) '' Xcal)) :
    Measurable fun ω : α ↦ sSup ((F ω) '' Xcal) := by
  have _ : Nonempty Xcal := hX_ne.to_subtype; let d : ℕ → Xcal := TopologicalSpace.denseSeq Xcal
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq Xcal
  rw [show (fun ω : α ↦ sSup ((F ω) '' Xcal)) = fun ω : α ↦ ⨆ n : ℕ, F ω (d n).1 from by
    ext ω; have hbs : BddAbove (Set.range fun n : ℕ ↦ F ω (d n).1) := ⟨sSup ((F ω) '' Xcal), by
      rintro _ ⟨n, rfl⟩; exact le_csSup (hbdd ω) ⟨(d n).1, (d n).2, rfl⟩⟩
    refine le_antisymm (csSup_le (hX_ne.image (F ω)) ?_)
      (ciSup_le fun n ↦ le_csSup (hbdd ω) ⟨(d n).1, (d n).2, rfl⟩)
    rintro _ ⟨p, hp, rfl⟩
    have hu : closure (Set.range d) ⊆ {x : Xcal | F ω x.1 ≤ ⨆ n : ℕ, F ω (d n).1} :=
      (isClosed_le (hcont ω).domRestrict continuous_const).closure_subset_iff.mpr
        (by rintro _ ⟨n, rfl⟩; exact le_ciSup hbs n)
    rw [hd.closure_eq] at hu; exact hu (Set.mem_univ ⟨p, hp⟩)]
  exact Measurable.iSup fun n ↦ hmeas (d n).1 (d n).2

private lemma int_sSup_bound {E α : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace α] {μ : Measure α} {Xcal : Set E} (hX_ne : Xcal.Nonempty) {F : α → E → ℝ}
    {M : α → ℝ} (hcont : ∀ ω, ContinuousOn (F ω) Xcal) (hm : ∀ p ∈ Xcal, Measurable fun ω ↦ F ω p)
    (hM : Integrable M μ) (hpt : ∀ ω, ∀ p ∈ Xcal, |F ω p| ≤ M ω) :
    Integrable (fun ω ↦ sSup ((F ω) '' Xcal)) μ := by
  have hb : ∀ ω, BddAbove ((F ω) '' Xcal) := fun ω ↦
    ⟨M ω, by rintro _ ⟨p, hp, rfl⟩; exact le_trans (le_abs_self _) (hpt ω p hp)⟩
  rcases hX_ne with ⟨p0, hp0⟩
  refine hM.mono' (measurable_sSup_image_of_continuousOn ⟨p0, hp0⟩ hcont hm hb).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [le_csSup (hb ω) ⟨p0, hp0, rfl⟩,
    (abs_le.mp (hpt ω p0 hp0)).1], csSup_le ⟨_, ⟨p0, hp0, rfl⟩⟩
    (by rintro _ ⟨p, hp, rfl⟩; exact le_trans (le_abs_self _) (hpt ω p hp))⟩

/-- Shift-invariance of `sSup` over a nonempty image under addition of a constant. -/
lemma sSup_image_add_const {E : Type*} {Xcal : Set E} (hX_ne : Xcal.Nonempty) {f : E → ℝ}
    (hbdd : BddAbove (f '' Xcal)) (c : ℝ) :
    sSup ((fun p ↦ f p + c) '' Xcal) = sSup (f '' Xcal) + c := by
  rcases hbdd with ⟨B, hB⟩; have ha : BddAbove ((fun p ↦ f p + c) '' Xcal) :=
    ⟨B + c, by rintro _ ⟨p, hp, rfl⟩; exact add_le_add (hB ⟨p, hp, rfl⟩) le_rfl⟩
  have h1 : sSup ((fun p ↦ f p + c) '' Xcal) ≤ sSup (f '' Xcal) + c := csSup_le (hX_ne.image _)
    (by rintro _ ⟨p, hp, rfl⟩; exact add_le_add (le_csSup ⟨B, hB⟩ ⟨p, hp, rfl⟩) le_rfl)
  have h2 : sSup (f '' Xcal) ≤ sSup ((fun p ↦ f p + c) '' Xcal) - c := csSup_le (hX_ne.image f)
    (by rintro _ ⟨p, hp, rfl⟩; linarith [le_csSup ha ⟨p, hp, rfl⟩])
  linarith

section InnerMeasurability
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
  {α : Type*} [MeasurableSpace α] {μ : Measure α}

omit [SecondCountableTopology E] in
private lemma int_inner_sq {f g : α → E} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ) (hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) μ := by
  refine ((iAdd hf2 hg2).div_const 2).mono'
    (continuous_inner.comp_stronglyMeasurable (hf.prodMk hg)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  change ‖⟪f ω, g ω⟫‖ ≤ (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) / 2; rw [Real.norm_eq_abs]
  linarith [abs_real_inner_le_norm (f ω) (g ω), sq_nonneg (‖f ω‖ - ‖g ω‖)]

/-- Integrability of `restrictedGap A Xcal (xHat ω)` for an integrable strongly measurable random
point `xHat` when `A` is $L$-Lipschitz and `Xcal` is bounded around `X1`. -/
lemma integrable_restrictedGap_of_integrable [IsProbabilityMeasure μ] {A : E → E} {Xcal : Set E}
    {L D : ℝ} {X1 : E} (hX_ne : Xcal.Nonempty) (hL : IsLipschitzOperator L A) (hD_nonneg : 0 ≤ D)
    (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D) {xHat : α → E} (hx_sm : StronglyMeasurable xHat)
    (hx_int : Integrable xHat μ) : Integrable (fun ω : α ↦ restrictedGap A Xcal (xHat ω)) μ := by
  simp_rw [restrictedGap_def]; refine int_sSup_bound hX_ne
    (fun _ ↦ hL.continuous.continuousOn.inner (continuousOn_const.sub continuousOn_id))
    (fun _ _ ↦ (continuous_inner.comp_stronglyMeasurable
      (stronglyMeasurable_const.prodMk (hx_sm.sub stronglyMeasurable_const))).measurable)
    ((iAdd (iSub hx_int (integrable_const X1)).norm (integrable_const D)).const_mul
      (L * D + ‖A X1‖)) fun ω p hp ↦ ?_
  have h1 := norm_add_le (A p - A X1) (A X1); rw [sub_add_cancel] at h1
  have h2 := hL.norm_sub_le p X1; rw [norm_sub_rev p X1] at h2
  have h3 := norm_add_le (xHat ω - X1) (X1 - p); rw [sub_add_sub_cancel] at h3
  exact le_trans (abs_real_inner_le_norm _ _) (mul_le_mul (by
      linarith [mul_le_mul_of_nonneg_left (hD p hp) hL.pos.le])
    (by linarith [hD p hp]) (norm_nonneg _) (by have := hL.pos; positivity))

/-- Integrability of $\sup_{p \in \mathcal{X}} \langle Z(\omega), p - X_1 \rangle$ for an
integrable strongly measurable random vector $Z$. -/
lemma integrable_sSup_inner_sub_of_integrable {Xcal : Set E} {D : ℝ} (hX_ne : Xcal.Nonempty)
    (X1 : E) (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D) {Z : α → E} (hZ_sm : StronglyMeasurable Z)
    (hZ_int : Integrable Z μ) :
    Integrable (fun ω : α ↦ sSup ((fun p ↦ ⟪Z ω, p - X1⟫) '' Xcal)) μ :=
  int_sSup_bound hX_ne (fun _ ↦ continuousOn_const.inner (continuousOn_id.sub continuousOn_const))
    (fun _ _ ↦ (continuous_inner.comp_stronglyMeasurable
      (hZ_sm.prodMk stronglyMeasurable_const)).measurable) (hZ_int.norm.const_mul D)
    fun ω p hp ↦ by
      have h1 := abs_real_inner_le_norm (Z ω) (p - X1); rw [norm_sub_rev] at h1
      nlinarith [hD p hp, norm_nonneg (Z ω)]

end InnerMeasurability

section ScaledStepsize
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ}

/-- Scaled averaged-feedback adaptive learning-rate schedule. -/
def scaledAvgStepsize (η0 : ℝ) (Vhat : ℕ → Fin K → E) (t : ℕ) : ℝ := η0 * generalAvgStepsize Vhat t

/-- Definitional unfolding of `scaledAvgStepsize`. -/
lemma scaledAvgStepsize_def (η0 : ℝ) (Vhat : ℕ → Fin K → E) (t : ℕ) :
    scaledAvgStepsize η0 Vhat t = η0 * generalAvgStepsize Vhat t := rfl

/-- At unit scale $\eta_0 = 1$, `scaledAvgStepsize` coincides with `generalAvgStepsize`. -/
@[simp, grind =] lemma scaledAvgStepsize_one_scale (Vhat : ℕ → Fin K → E) :
    scaledAvgStepsize 1 Vhat = generalAvgStepsize Vhat := by ext t; simp [scaledAvgStepsize]

/-- Initial learning rate `scaledAvgStepsize η0 Vhat 1 = η0`. -/
@[simp, grind =] lemma scaledAvgStepsize_one (η0 : ℝ) (Vhat : ℕ → Fin K → E) :
    scaledAvgStepsize η0 Vhat 1 = η0 := by simp [scaledAvgStepsize]

/-- Strict positivity of `scaledAvgStepsize` for $\eta_0 > 0$. -/
theorem scaledAvgStepsize_pos {η0 : ℝ} (hη0 : 0 < η0) (Vhat : ℕ → Fin K → E) (t : ℕ) :
    0 < scaledAvgStepsize η0 Vhat t := mul_pos hη0 (generalAvgStepsize_pos Vhat t)

/-- Nonnegativity of `scaledAvgStepsize` for $\eta_0 \ge 0$. -/
lemma scaledAvgStepsize_nonneg {η0 : ℝ} (hη0 : 0 ≤ η0) (Vhat : ℕ → Fin K → E) (t : ℕ) :
    0 ≤ scaledAvgStepsize η0 Vhat t := mul_nonneg hη0 (generalAvgStepsize_pos Vhat t).le

/-- Upper bound `scaledAvgStepsize η0 Vhat t ≤ η0` for $\eta_0 \ge 0$. -/
theorem scaledAvgStepsize_le {η0 : ℝ} (hη0 : 0 ≤ η0) (Vhat : ℕ → Fin K → E) (t : ℕ) :
    scaledAvgStepsize η0 Vhat t ≤ η0 :=
  mul_le_of_le_one_right hη0 (generalAvgStepsize_le_one Vhat t)

/-- Monotone non-increasing property of `scaledAvgStepsize` for $\eta_0 \ge 0$. -/
theorem scaledAvgStepsize_antitone {η0 : ℝ} (hη0 : 0 ≤ η0) (Vhat : ℕ → Fin K → E) :
    Antitone (scaledAvgStepsize η0 Vhat) := fun _ _ hle ↦
  mul_le_mul_of_nonneg_left (generalAvgStepsize_antitone Vhat hle) hη0

/-- Explicit reciprocal-square-root expression for `generalAvgStepsize`. -/
lemma generalAvgStepsize_eq_one_div_sqrt (V : ℕ → Fin K → E) (t : ℕ) :
    generalAvgStepsize V t = 1 / sqrt (1 + ∑ s ∈ Icc 1 (t - 1),
      ‖avgFeedback V s - avgFeedback V (s - 1)‖ ^ 2) := by
  have hs := Finset.sum_nonneg (s := Icc 1 (t - 1)) fun s _ ↦
    sq_nonneg ‖avgFeedback V s - avgFeedback V (s - 1)‖
  rw [generalAvgStepsize_def, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, one_div]

/-- Ratio $\eta_0 / \eta_{T+1}$ as a square root of cumulative averaged-feedback differences. -/
lemma div_scaledAvgStepsize_succ {η0 : ℝ} (hη0 : η0 ≠ 0) (Vhat : ℕ → Fin K → E) (T : ℕ) :
    η0 / scaledAvgStepsize η0 Vhat (T + 1) = sqrt (1 + ∑ s ∈ Icc 1 T,
      ‖avgFeedback Vhat s - avgFeedback Vhat (s - 1)‖ ^ 2) := by
  rw [scaledAvgStepsize, generalAvgStepsize_eq_one_div_sqrt, Nat.add_sub_cancel]
  have hs := Finset.sum_nonneg (s := Icc 1 T) fun s _ ↦
    sq_nonneg ‖avgFeedback Vhat s - avgFeedback Vhat (s - 1)‖
  have hp : 0 < sqrt (1 + ∑ s ∈ Icc 1 T, ‖avgFeedback Vhat s - avgFeedback Vhat (s - 1)‖ ^ 2) :=
    Real.sqrt_pos.mpr (by linarith)
  field_simp [hη0, hp.ne']

/-- Squared ratio $(\eta_0 / \eta_{T+1})^2$ identity. -/
lemma sq_div_scaledAvgStepsize_succ {η0 : ℝ} (hη0 : η0 ≠ 0) (Vhat : ℕ → Fin K → E) (T : ℕ) :
    (η0 / scaledAvgStepsize η0 Vhat (T + 1)) ^ 2 =
      1 + ∑ s ∈ Icc 1 T, ‖avgFeedback Vhat s - avgFeedback Vhat (s - 1)‖ ^ 2 := by
  have hs := Finset.sum_nonneg (s := Icc 1 T) fun s _ ↦
    sq_nonneg ‖avgFeedback Vhat s - avgFeedback Vhat (s - 1)‖
  rw [div_scaledAvgStepsize_succ hη0, Real.sq_sqrt (by linarith)]

/-- Consecutive averaged-feedback squared differences bounded by four times squared norms. -/
lemma sum_avgFeedback_diff_sq_le_four_mul {Vhat : ℕ → Fin K → E} (hV0 : ∀ k, Vhat 0 k = 0) (T : ℕ) :
    (∑ s ∈ Icc 1 T, ‖avgFeedback Vhat s - avgFeedback Vhat (s - 1)‖ ^ 2) ≤
      4 * ∑ s ∈ Icc 1 T, ‖avgFeedback Vhat s‖ ^ 2 := by
  suffices h : ∀ n, (∑ s ∈ Icc 1 n, ‖avgFeedback Vhat s - avgFeedback Vhat (s - 1)‖ ^ 2) +
      2 * ‖avgFeedback Vhat n‖ ^ 2 ≤ 4 * ∑ s ∈ Icc 1 n, ‖avgFeedback Vhat s‖ ^ 2 by
    linarith [h T, sq_nonneg ‖avgFeedback Vhat T‖]
  intro n; induction n with
  | zero => rw [avgFeedback_eq_zero_of_forall_zero hV0]; simp
  | succ m ih =>
      rw [sum_Icc_succ_right 1 m (Nat.succ_pos m), sum_Icc_succ_right 1 m (Nat.succ_pos m),
        Nat.add_sub_cancel]
      linarith [norm_sq_sub_le (avgFeedback Vhat (m + 1)) (avgFeedback Vhat m)]

/-- Stabilized sum-of-fractions bound for `scaledAvgStepsize`. -/
theorem sum_scaledAvgStepsize_succ_mul_diff_le {η0 : ℝ} (hη0 : 0 < η0) (Vhat : ℕ → Fin K → E)
    (T : ℕ) : (∑ t ∈ Icc 1 T, scaledAvgStepsize η0 Vhat (t + 1) *
        ‖avgFeedback Vhat t - avgFeedback Vhat (t - 1)‖ ^ 2) ≤
      2 * η0 * (η0 / scaledAvgStepsize η0 Vhat (T + 1)) := by
  let α : ℕ → ℝ := fun t ↦ ‖avgFeedback Vhat t - avgFeedback Vhat (t - 1)‖ ^ 2
  have hα : ∀ t ∈ Icc 1 T, 0 ≤ α t := fun _ _ ↦ sq_nonneg _
  change (∑ t ∈ Icc 1 T, scaledAvgStepsize η0 Vhat (t + 1) * α t) ≤ _
  rw [show (∑ t ∈ Icc 1 T, scaledAvgStepsize η0 Vhat (t + 1) * α t) = η0 * ∑ t ∈ Icc 1 T,
      α t / sqrt (1 + ∑ i ∈ Icc 1 t, α i) from (by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by
          rw [scaledAvgStepsize, generalAvgStepsize_eq_one_div_sqrt, Nat.add_sub_cancel]; ring),
    div_scaledAvgStepsize_succ hη0.ne']
  nlinarith [sum_div_sqrt_one_add_le α T hα, Real.sqrt_le_sqrt (by linarith [Finset.sum_nonneg hα] :
    ∑ t ∈ Icc 1 T, α t ≤ 1 + ∑ t ∈ Icc 1 T, α t)]

end ScaledStepsize

section SequentialExecution
variable {E : Type*} [NormedAddCommGroup E]

/-- Uncompressed $K$-node parallel batch oracle querying `stochasticDualVector A U`. -/
def uncompressedBatchOracle {Ω : Type*} {K : ℕ} (A : E → E) (U : E → Ω → E) :
    ℕ → E → NodeBatch Ω K → Fin K → E := fun _ x b k ↦ stochasticDualVector A U x (nodeSample b k)

/-- Definitional unfolding of `uncompressedBatchOracle`. -/
lemma uncompressedBatchOracle_def {Ω : Type*} {K : ℕ} (A : E → E) (U : E → Ω → E) :
    uncompressedBatchOracle (K := K) A U =
      fun _ x b k ↦ stochasticDualVector A U x (nodeSample b k) := rfl

/-- Multi-stage layer-wise quantized $K$-node parallel batch oracle on `EuclideanSpace ℝ (Fin d)`.
-/
def quantizedBatchOracle {d M : ℕ} {Ω : Type*} {K : ℕ} (S : ℕ → LayerQuantScheme d M) (q : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (x : EuclideanSpace ℝ (Fin d)) (b : NodeBatch (Ω × CoinSpace d) K) (k : Fin K) :
    EuclideanSpace ℝ (Fin d) :=
  quantSample (S s) q (stochasticDualVector A U x (nodeSample b k).1) (nodeSample b k).2

/-- Definitional unfolding of `quantizedBatchOracle`. -/
lemma quantizedBatchOracle_def {d M : ℕ} {Ω : Type*} {K : ℕ} (S : ℕ → LayerQuantScheme d M)
    (q : ℝ) (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)) :
    quantizedBatchOracle (K := K) S q A U = fun s x b k ↦
      quantSample (S s) q (stochasticDualVector A U x (nodeSample b k).1) (nodeSample b k).2 := rfl

/-- Parallel $K$-node batch oracle formed by evaluating a stagewise single-sample oracle `G s x` on
each independent coordinate `nodeSample b k`. -/
def stageBatchOracle {Ω₀ : Type*} (K : ℕ) (G : ℕ → E → Ω₀ → E) :
    ℕ → E → NodeBatch Ω₀ K → Fin K → E := fun s x b k ↦ G s x (nodeSample b k)

omit [NormedAddCommGroup E] in
/-- Definitional unfolding of `stageBatchOracle`. -/
lemma stageBatchOracle_def {Ω₀ : Type*} (K : ℕ) (G : ℕ → E → Ω₀ → E) :
    stageBatchOracle K G = fun s x b k ↦ G s x (nodeSample b k) := rfl

/-- Identification of `uncompressedBatchOracle` as a `stageBatchOracle`. -/
lemma uncompressedBatchOracle_eq_stageBatchOracle {Ω : Type*} {K : ℕ} (A : E → E)
    (U : E → Ω → E) : uncompressedBatchOracle (K := K) A U =
      stageBatchOracle K (fun _ x ω ↦ stochasticDualVector A U x ω) := rfl

/-- Identification of `quantizedBatchOracle` as a `stageBatchOracle`. -/
lemma quantizedBatchOracle_eq_stageBatchOracle {d M K : ℕ} {Ω : Type*}
    (S : ℕ → LayerQuantScheme d M) (q : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)) :
    quantizedBatchOracle (K := K) S q A U = stageBatchOracle K (fun s x (ωθ : Ω × CoinSpace d) ↦
      quantSample (S s) q (stochasticDualVector A U x ωθ.1) ωθ.2) := rfl

private lemma sm_finset_sum_vec {ι α : Type*} [MeasurableSpace α] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, StronglyMeasurable (f i)) : StronglyMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) := by
  rw [(Finset.sum_fn s f).symm]; exact Finset.stronglyMeasurable_sum s hf

section NormedSequential
variable [NormedSpace ℝ E] {B : ℕ → Type*} {K : ℕ}

/-- Projected Optimistic Dual Averaging primal sequence $X_t = \Pi(X_1 + \eta_t Y_t)$. -/
def projOdaPrimalX (proj : E → E) (X1 : E) (η : ℕ → ℝ) (Vhat : ℕ → Fin K → E) (t : ℕ) : E :=
  proj (X1 + η t • odaDualY Vhat t)

/-- Definitional unfolding of `projOdaPrimalX`. -/
lemma projOdaPrimalX_def (proj : E → E) (X1 : E) (η : ℕ → ℝ) (Vhat : ℕ → Fin K → E) (t : ℕ) :
    projOdaPrimalX proj X1 η Vhat t = proj (X1 + η t • odaDualY Vhat t) := rfl

/-- Projected Optimistic Dual Averaging midpoint sequence
$X_{t+1/2} = \Pi(X_t - \gamma_t \mathrm{avgFeedback}\ \hat{V}\ (t - 1))$. -/
def projOdaMidpointX (proj : E → E) (X1 : E) (γ η : ℕ → ℝ) (Vhat : ℕ → Fin K → E) (t : ℕ) : E :=
  proj (projOdaPrimalX proj X1 η Vhat t - γ t • avgFeedback Vhat (t - 1))

/-- Definitional unfolding of `projOdaMidpointX`. -/
lemma projOdaMidpointX_def (proj : E → E) (X1 : E) (γ η : ℕ → ℝ) (Vhat : ℕ → Fin K → E)
    (t : ℕ) :
    projOdaMidpointX proj X1 γ η Vhat t =
      proj (projOdaPrimalX proj X1 η Vhat t - γ t • avgFeedback Vhat (t - 1)) := rfl

/-- Under `proj = id`, `projOdaPrimalX` reduces to `odaPrimalX`. -/
@[simp] lemma projOdaPrimalX_id (X1 : E) (η : ℕ → ℝ) (Vhat : ℕ → Fin K → E) (t : ℕ) :
    projOdaPrimalX id X1 η Vhat t = odaPrimalX X1 η Vhat t := rfl

/-- Under `proj = id`, `projOdaMidpointX` reduces to `odaMidpointX`. -/
@[simp] lemma projOdaMidpointX_id (X1 : E) (γ η : ℕ → ℝ) (Vhat : ℕ → Fin K → E) (t : ℕ) :
    projOdaMidpointX id X1 γ η Vhat t = odaMidpointX X1 γ η Vhat t := rfl

/-- Sequential adapted $K$-node feedback trajectory on `RunHistory B n` under projection `proj`. -/
def projQodaFeedback (proj : E → E) (X1 : E) (η0 : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E) :
    ∀ {n : ℕ}, RunHistory B n → ℕ → Fin K → E
  | 0, _, _, _ => 0
  | n + 1, ω, t, k =>
      let prev := projQodaFeedback proj X1 η0 oracle ω.1
      if t ≤ n then prev t k else if t = n + 1 then
        oracle n (projOdaMidpointX proj X1 (scaledAvgStepsize η0 prev)
          (scaledAvgStepsize η0 prev) prev (n + 1)) ω.2 k
      else 0

/-- Recursive step unfolding of `projQodaFeedback`. -/
lemma projQodaFeedback_succ (proj : E → E) (X1 : E) (η0 : ℝ)
    (oracle : ∀ s : ℕ, E → B s → Fin K → E) {n : ℕ} (ω : RunHistory B (n + 1)) (t : ℕ)
    (k : Fin K) :
    projQodaFeedback proj X1 η0 oracle ω t k =
      let prev := projQodaFeedback proj X1 η0 oracle ω.1
      if t ≤ n then prev t k else if t = n + 1 then
        oracle n (projOdaMidpointX proj X1 (scaledAvgStepsize η0 prev)
          (scaledAvgStepsize η0 prev) prev (n + 1)) ω.2 k
      else 0 := rfl

/-- Ergodic average midpoint output $\overline{X}_{T+1/2}(\omega)$ of projected QODA. -/
def projQodaErgodicMidpoint (proj : E → E) (X1 : E) (η0 : ℝ)
    (oracle : ∀ s : ℕ, E → B s → Fin K → E) (T : ℕ) (ω : RunHistory B T) : E :=
  let Vhat := projQodaFeedback proj X1 η0 oracle ω
  ergodicMidpoint (projOdaMidpointX proj X1 (scaledAvgStepsize η0 Vhat)
    (scaledAvgStepsize η0 Vhat) Vhat) T

/-- Definitional unfolding of `projQodaErgodicMidpoint`. -/
lemma projQodaErgodicMidpoint_def (proj : E → E) (X1 : E) (η0 : ℝ)
    (oracle : ∀ s : ℕ, E → B s → Fin K → E) (T : ℕ) (ω : RunHistory B T) :
    projQodaErgodicMidpoint proj X1 η0 oracle T ω =
      let Vhat := projQodaFeedback proj X1 η0 oracle ω
      ergodicMidpoint (projOdaMidpointX proj X1 (scaledAvgStepsize η0 Vhat)
        (scaledAvgStepsize η0 Vhat) Vhat) T := rfl

/-- Unconstrained sequential adapted $K$-node QODA feedback trajectory (`proj = id`). -/
def qodaFeedback (X1 : E) (η0 : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E) {n : ℕ}
    (ω : RunHistory B n) : ℕ → Fin K → E := projQodaFeedback id X1 η0 oracle ω

/-- Definitional unfolding of `qodaFeedback`. -/
lemma qodaFeedback_def (X1 : E) (η0 : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E) {n : ℕ}
    (ω : RunHistory B n) :
    qodaFeedback X1 η0 oracle ω = projQodaFeedback id X1 η0 oracle ω := rfl

/-- Unconstrained ergodic average midpoint output of $T$-step QODA (`proj = id`). -/
def qodaErgodicMidpoint (X1 : E) (η0 : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E) (T : ℕ)
    (ω : RunHistory B T) : E := projQodaErgodicMidpoint id X1 η0 oracle T ω

/-- Definitional unfolding of `qodaErgodicMidpoint`. -/
lemma qodaErgodicMidpoint_def (X1 : E) (η0 : ℝ) (oracle : ∀ s : ℕ, E → B s → Fin K → E) (T : ℕ)
    (ω : RunHistory B T) :
    qodaErgodicMidpoint X1 η0 oracle T ω = projQodaErgodicMidpoint id X1 η0 oracle T ω := rfl

/-- Initial zero-feedback convention $\hat{V}_{k, 1/2} = 0$ at index $t = 0$. -/
@[simp] lemma projQodaFeedback_zero_step (proj : E → E) (X1 : E) (η0 : ℝ)
    (oracle : ∀ s : ℕ, E → B s → Fin K → E) :
    ∀ {n : ℕ} (ω : RunHistory B n) (k : Fin K), projQodaFeedback proj X1 η0 oracle ω 0 k = 0
  | 0, _, _ => rfl
  | _ + 1, ω, k => by
      simp only [projQodaFeedback, Nat.zero_le, ↓reduceIte]
      exact projQodaFeedback_zero_step proj X1 η0 oracle ω.1 k

/-- Prefix adaptation of `projQodaFeedback`: step $t \le m$ depends only on `runPrefix hm ω`. -/
lemma projQodaFeedback_eq_runPrefix (proj : E → E) (X1 : E) (η0 : ℝ)
    (oracle : ∀ s : ℕ, E → B s → Fin K → E) :
    ∀ {m n : ℕ} (hm : m ≤ n) {t : ℕ}, t ≤ m → ∀ (ω : RunHistory B n) (k : Fin K),
      projQodaFeedback proj X1 η0 oracle ω t k =
        projQodaFeedback proj X1 η0 oracle (runPrefix hm ω) t k
  | m, 0, hm, _, _, ω, _ => by obtain rfl := Nat.eq_zero_of_le_zero hm; rw [runPrefix_rfl]
  | m, n + 1, hm, t, ht, ω, k => by
      by_cases hEq : m = n + 1
      · subst hEq; rw [runPrefix_rfl]
      · have hle : m ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hm hEq)
        simp only [projQodaFeedback, le_trans ht hle, ↓reduceIte, runPrefix_succ_of_le hle ω]
        exact projQodaFeedback_eq_runPrefix proj X1 η0 oracle hle ht ω.1 k

private lemma avgFeedback_congr {V₁ V₂ : ℕ → Fin K → E} {s : ℕ} (h : ∀ k, V₁ s k = V₂ s k) :
    avgFeedback V₁ s = avgFeedback V₂ s := by simp only [avgFeedback_apply, h]

private lemma projOdaMidpointX_congr_upto (proj : E → E) (X1 : E) (η0 : ℝ)
    {V₁ V₂ : ℕ → Fin K → E} {m t : ℕ} (ht : t ≤ m + 1) (h : ∀ s ≤ m, ∀ k, V₁ s k = V₂ s k) :
    projOdaMidpointX proj X1 (scaledAvgStepsize η0 V₁) (scaledAvgStepsize η0 V₁) V₁ t =
      projOdaMidpointX proj X1 (scaledAvgStepsize η0 V₂) (scaledAvgStepsize η0 V₂) V₂ t := by
  have hη : scaledAvgStepsize η0 V₁ t = scaledAvgStepsize η0 V₂ t := by
    rw [scaledAvgStepsize, scaledAvgStepsize, generalAvgStepsize_def, generalAvgStepsize_def]
    congr 3; refine Finset.sum_congr rfl fun s hs ↦ ?_; have := (Finset.mem_Icc.mp hs).2
    rw [avgFeedback_congr (h s (by omega)), avgFeedback_congr (h (s - 1) (by omega))]
  have hY : odaDualY V₁ t = odaDualY V₂ t := by
    rw [odaDualY_def, odaDualY_def]; congr 1; exact Finset.sum_congr rfl fun s hs ↦
      avgFeedback_congr (h s (by have := (Finset.mem_Icc.mp hs).2; omega))
  simp only [projOdaMidpointX, projOdaPrimalX, hη, hY, avgFeedback_congr (h (t - 1) (by omega))]

private def projQodaMidpointStep (proj : E → E) (X1 : E) (η0 : ℝ)
    (oracle : ∀ s : ℕ, E → B s → Fin K → E) (s : ℕ) (h : RunHistory B s) : E :=
  let V := projQodaFeedback proj X1 η0 oracle h
  projOdaMidpointX proj X1 (scaledAvgStepsize η0 V) (scaledAvgStepsize η0 V) V (s + 1)

private lemma projOdaMidpointX_eq_step (proj : E → E) (X1 : E) (η0 : ℝ)
    (oracle : ∀ s : ℕ, E → B s → Fin K → E) {s T : ℕ} (hs : s ≤ T) (ω : RunHistory B T) :
    let V := projQodaFeedback proj X1 η0 oracle ω
    projOdaMidpointX proj X1 (scaledAvgStepsize η0 V) (scaledAvgStepsize η0 V) V (s + 1) =
      projQodaMidpointStep proj X1 η0 oracle s (runPrefix hs ω) :=
  projOdaMidpointX_congr_upto proj X1 η0 le_rfl fun _ hr k ↦
    projQodaFeedback_eq_runPrefix proj X1 η0 oracle hs hr ω k

/-- Pointwise sequential QODA oracle equation on `RunHistory B T`. -/
theorem projQodaFeedback_succ_eq_oracle (proj : E → E) (X1 : E) (η0 : ℝ)
    (oracle : ∀ s : ℕ, E → B s → Fin K → E) {s T : ℕ} (hlt : s < T) (ω : RunHistory B T)
    (k : Fin K) :
    let Vhat := projQodaFeedback proj X1 η0 oracle ω
    let η := scaledAvgStepsize η0 Vhat
    Vhat (s + 1) k = oracle s (projOdaMidpointX proj X1 η η Vhat (s + 1)) (runStep hlt ω) k := by
  dsimp only; rw [projOdaMidpointX_eq_step proj X1 η0 oracle (Nat.le_of_lt hlt) ω,
    projQodaFeedback_eq_runPrefix proj X1 η0 oracle (Nat.succ_le_of_lt hlt) le_rfl ω k]
  let p : RunHistory B s × B s := runPrefix (Nat.succ_le_of_lt hlt) ω
  change projQodaFeedback (n := s + 1) proj X1 η0 oracle p (s + 1) k = _
  simp only [projQodaFeedback, show ¬(s + 1 ≤ s) by omega, ↓reduceIte]
  rw [← projQodaMidpointStep, runPrefix_succ_fst hlt ω]; rfl

end NormedSequential

section StepOracleProperties

private def SmSq {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] (μ : Measure α)
    (f : α → F) : Prop := StronglyMeasurable f ∧ Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ

section InnerStepOracle
variable [InnerProductSpace ℝ E]

private lemma iSum {ι α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] (μ : Measure α)
    (s : Finset ι) {f : ι → α → F} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; exact iAdd (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intSum {ι α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure α) (s : Finset ι) {f : ι → α → F} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (iSum μ s hs), ih hs]

section SmSqHelpers
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

omit [InnerProductSpace ℝ E] in
private lemma int_of_smSq [IsProbabilityMeasure μ] {f : α → E} (hf : SmSq μ f) : Integrable f μ :=
  (iAdd (integrable_const (1 : ℝ)) hf.2).mono' hf.1.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by linarith [sq_nonneg (‖f ω‖ - 1 / 2)])

omit [InnerProductSpace ℝ E] in
private lemma smSq_add {f g : α → E} (hf : SmSq μ f) (hg : SmSq μ g) :
    SmSq μ (fun ω ↦ f ω + g ω) := by
  have hsm := continuous_add.comp_stronglyMeasurable (hf.1.prodMk hg.1)
  refine ⟨hsm, ((iAdd hf.2 hg.2).const_mul 2).mono'
    (hsm.norm.measurable.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)⟩
  change ‖‖f ω + g ω‖ ^ 2‖ ≤ 2 * (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; linarith [norm_sq_add_le (f ω) (g ω)]

omit [InnerProductSpace ℝ E] in
private lemma smSq_sub {f g : α → E} (hf : SmSq μ f) (hg : SmSq μ g) :
    SmSq μ (fun ω ↦ f ω - g ω) := by
  simpa only [sub_eq_add_neg] using smSq_add hf ⟨continuous_neg.comp_stronglyMeasurable hg.1,
    by simpa only [norm_neg] using hg.2⟩

omit [InnerProductSpace ℝ E] in
private lemma smSq_sum {ι : Type*} (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, SmSq μ (f i)) :
    SmSq μ (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨stronglyMeasurable_const, by simp⟩
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact smSq_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma smSq_smul {η : α → ℝ} {C : ℝ} (hη : Measurable η) (hC : ∀ ω, |η ω| ≤ C)
    {f : α → E} (hf : SmSq μ f) : SmSq μ (fun ω ↦ η ω • f ω) := by
  have hsm := hη.stronglyMeasurable.smul hf.1
  refine ⟨hsm, (hf.2.const_mul (C ^ 2)).mono' (hsm.norm.measurable.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)⟩
  change ‖‖η ω • f ω‖ ^ 2‖ ≤ C ^ 2 * ‖f ω‖ ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hC ω) 2) (sq_nonneg _)

omit [InnerProductSpace ℝ E] in
private lemma smSq_lip_sub {proj : E → E} (hproj : LipschitzWith 1 proj) {X1 : E}
    (hfix : proj X1 = X1) {z : α → E} (hz_sm : StronglyMeasurable z)
    (hz : Integrable (fun ω ↦ ‖z ω - X1‖ ^ 2) μ) :
    StronglyMeasurable (fun ω ↦ proj (z ω)) ∧ SmSq μ (fun ω ↦ proj (z ω) - X1) := by
  have hp := hproj.continuous.comp_stronglyMeasurable hz_sm
  have hs : StronglyMeasurable (fun ω ↦ proj (z ω) - X1) :=
    continuous_sub.comp_stronglyMeasurable (hp.prodMk stronglyMeasurable_const)
  refine ⟨hp, hs, hz.mono' (hs.norm.measurable.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)⟩
  change ‖‖proj (z ω) - X1‖ ^ 2‖ ≤ ‖z ω - X1‖ ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [dist_eq_norm, hfix] using hproj.dist_le_mul (z ω) X1) 2

private lemma midpoint_smSq_of_prev [IsProbabilityMeasure μ] {K : ℕ} {proj : E → E}
    (hproj : LipschitzWith 1 proj) {X1 : E} (hfix : proj X1 = X1) {A : E → E} {L η0 : ℝ}
    (hL : IsLipschitzOperator L A) (hη0 : 0 ≤ η0) (V : α → ℕ → Fin K → E) (m : ℕ)
    (hV : ∀ s ≤ m, ∀ k, SmSq μ (fun ω ↦ V ω s k)) :
    let xS := fun ω ↦ projOdaMidpointX proj X1 (scaledAvgStepsize η0 (V ω))
      (scaledAvgStepsize η0 (V ω)) (V ω) (m + 1)
    StronglyMeasurable xS ∧ Integrable (fun ω ↦ ‖xS ω - X1‖ ^ 2) μ ∧
      Integrable (fun ω ↦ ‖A (xS ω)‖ ^ 2) μ := by
  intro xS; let ηm : α → ℝ := fun ω ↦ scaledAvgStepsize η0 (V ω) (m + 1)
  have havg : ∀ s ≤ m, SmSq μ (fun ω ↦ avgFeedback (V ω) s) := fun s hs ↦ by
    simpa only [avgFeedback_apply] using smSq_smul (C := 1 / (K : ℝ)) measurable_const
      (fun _ ↦ by rw [abs_of_nonneg (by positivity)]) (smSq_sum Finset.univ fun k _ ↦ hV s hs k)
  have hη_m : Measurable ηm := by
    simp_rw [ηm, scaledAvgStepsize, generalAvgStepsize_def, Nat.add_sub_cancel]
    exact measurable_const.mul ((measurable_const.add (Finset.measurable_sum (Icc 1 m) fun s hs ↦
      ((havg s (Finset.mem_Icc.mp hs).2).1.sub (havg (s - 1) (by
        have := (Finset.mem_Icc.mp hs).2; omega)).1).norm.measurable.pow_const 2)).pow_const _)
  have hη_b : ∀ ω, |ηm ω| ≤ η0 := fun ω ↦ by
    rw [abs_of_nonneg (scaledAvgStepsize_nonneg hη0 (V ω) (m + 1))]
    exact scaledAvgStepsize_le hη0 (V ω) (m + 1)
  have hY : SmSq μ (fun ω ↦ odaDualY (V ω) (m + 1)) := by
    simp_rw [odaDualY_def, Nat.add_sub_cancel]; have hs := smSq_sum (Icc 1 m) fun s hs ↦
      havg s (Finset.mem_Icc.mp hs).2
    exact ⟨continuous_neg.comp_stronglyMeasurable hs.1, by simpa only [norm_neg] using hs.2⟩
  have hηY := smSq_smul hη_m hη_b hY; have hηA := smSq_smul hη_m hη_b (havg m le_rfl)
  have hXt := smSq_lip_sub hproj hfix (z := fun ω ↦ X1 + ηm ω • odaDualY (V ω) (m + 1))
    (stronglyMeasurable_const.add hηY.1) (by simpa only [add_sub_cancel_left] using hηY.2)
  have hx := smSq_lip_sub hproj hfix
    (z := fun ω ↦ proj (X1 + ηm ω • odaDualY (V ω) (m + 1)) - ηm ω • avgFeedback (V ω) m)
    (continuous_sub.comp_stronglyMeasurable (hXt.1.prodMk hηA.1))
    (by simpa only [sub_right_comm] using (smSq_sub hXt.2 hηA).2)
  have heq : xS = fun ω ↦ proj (proj (X1 + ηm ω • odaDualY (V ω) (m + 1)) -
      ηm ω • avgFeedback (V ω) m) := by ext ω; simp [xS, ηm, projOdaMidpointX, projOdaPrimalX]
  have hsm : StronglyMeasurable xS := by rw [heq]; exact hx.1
  have hs2 : Integrable (fun ω ↦ ‖xS ω - X1‖ ^ 2) μ := by rw [heq]; exact hx.2.2
  refine ⟨hsm, hs2, (iAdd (hs2.const_mul (2 * L ^ 2)) (integrable_const (2 * ‖A X1‖ ^ 2))).mono'
    ((hL.continuous.comp_stronglyMeasurable hsm).norm.measurable.pow_const
      2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)⟩
  change ‖‖A (xS ω)‖ ^ 2‖ ≤ 2 * L ^ 2 * ‖xS ω - X1‖ ^ 2 + 2 * ‖A X1‖ ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 := norm_sq_add_le (A (xS ω) - A X1) (A X1)
  rw [sub_add_cancel] at h1
  linarith [hL.norm_sub_sq_le (xS ω) X1]

end SmSqHelpers

/-- Stagewise measurability, affine second-moment growth, and conditional unbiasedness of a
single-sample stochastic oracle family $G : \mathbb{N} \to E \to \Omega_0 \to E$ for $A$. -/
def IsRegularStageOracle.{v} {Ω₀ : Type v} [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    (A : E → E) (G : ℕ → E → Ω₀ → E) : Prop :=
  (∀ (s : ℕ) {X : Type v} [MeasurableSpace X] {x : X → E} {z : X → Ω₀},
    StronglyMeasurable x → Measurable z → StronglyMeasurable fun w : X ↦ G s (x w) (z w)) ∧
  (∀ s : ℕ, ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ x : E, Integrable (fun ω₀ ↦ ‖G s x ω₀‖ ^ 2) μ₀ ∧
    (∫ ω₀, ‖G s x ω₀‖ ^ 2 ∂μ₀) ≤ C₁ * ‖A x‖ ^ 2 + C₂) ∧
  (∀ (s : ℕ) (x : E), Integrable (fun ω₀ ↦ G s x ω₀ - A x) μ₀ ∧
    (∫ ω₀, (G s x ω₀ - A x) ∂μ₀) = 0 ∧ Integrable (fun ω₀ ↦ ‖G s x ω₀ - A x‖ ^ 2) μ₀)

private lemma int_norm_sq_sdv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : E → E) {U : E → Ω → E} (x : E) (h1 : Integrable (U x) μ)
    (h2 : Integrable (fun ω ↦ ‖U x ω‖ ^ 2) μ) :
    Integrable (fun ω : Ω ↦ ‖stochasticDualVector A U x ω‖ ^ 2) μ := by
  rw [show (fun ω : Ω ↦ ‖stochasticDualVector A U x ω‖ ^ 2) = fun ω ↦
    (‖A x‖ ^ 2 + 2 * ⟪A x, U x ω⟫) + ‖U x ω‖ ^ 2 from by
      ext ω; simp only [stochasticDualVector_apply, norm_add_sq_real]]
  exact iAdd (iAdd (integrable_const _)
    (((innerSL ℝ (A x)).integrable_comp h1).const_mul 2)) h2

/-- Regularity of the uncompressed stochastic dual-vector oracle `stochasticDualVector A U`. -/
theorem isRegularStageOracle_uncompressed {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : E → E} {U : E → Ω → E} {L c₁ c₂ : ℝ}
    (hL : IsLipschitzOperator L A) (hU_m : StronglyMeasurableNoise U) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hU : ∀ x, Integrable (U x) μ ∧ (∫ ω, U x ω ∂μ) = 0 ∧ Integrable (fun ω ↦ ‖U x ω‖ ^ 2) μ ∧
      (∫ ω, ‖stochasticDualVector A U x ω‖ ^ 2 ∂μ) ≤ c₁ * ‖A x‖ ^ 2 + c₂) :
    IsRegularStageOracle μ A (fun _ x ω ↦ stochasticDualVector A U x ω) := by
  refine ⟨fun _ {X} _ {x z} hx hz ↦ ?_, fun _ ↦ ⟨c₁, c₂, hc₁, hc₂, fun x ↦
    ⟨int_norm_sq_sdv A x (hU x).1 (hU x).2.2.1, (hU x).2.2.2⟩⟩, fun _ x ↦ ?_⟩
  · simp_rw [stochasticDualVector_apply]
    exact (hL.continuous.comp_stronglyMeasurable hx).add (hU_m.comp_state_sample hx hz)
  · simp_rw [stochasticDualVector_sub_operator]; exact ⟨(hU x).1, (hU x).2.1, (hU x).2.2.1⟩

private structure StepCtx (E Ω₀ : Type*) where
  (K : ℕ) (proj : E → E) (X1 : E) (η0 : ℝ) (A : E → E) (G : ℕ → E → Ω₀ → E)

section SampleExecution
variable [CompleteSpace E] [SecondCountableTopology E]
  {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]

private abbrev StepCtx.Hist (P : StepCtx E Ω₀) (n : ℕ) := RunHistory (fun _ ↦ NodeBatch Ω₀ P.K) n
private abbrev StepCtx.meas (P : StepCtx E Ω₀) (μ₀ : Measure Ω₀) (n : ℕ) :=
  runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ P.K) n
private abbrev StepCtx.pref (P : StepCtx E Ω₀) {s n : ℕ} (h : s ≤ n) :=
  runPrefix (B := fun _ ↦ NodeBatch Ω₀ P.K) h
private abbrev StepCtx.vhat (P : StepCtx E Ω₀) {n : ℕ} (ω : P.Hist n) :=
  projQodaFeedback P.proj P.X1 P.η0 (stageBatchOracle P.K P.G) ω
private abbrev StepCtx.xhalf (P : StepCtx E Ω₀) {n : ℕ} (ω : P.Hist n) (t : ℕ) :=
  projOdaMidpointX P.proj P.X1 (scaledAvgStepsize P.η0 (P.vhat ω))
    (scaledAvgStepsize P.η0 (P.vhat ω)) (P.vhat ω) t
private abbrev StepCtx.uStep (P : StepCtx E Ω₀) {n : ℕ} (ω : P.Hist n) (t : ℕ) :=
  avgFeedback (P.vhat ω) t - P.A (P.xhalf ω t)
private abbrev StepCtx.midStep (P : StepCtx E Ω₀) (s : ℕ) (h : P.Hist s) :=
  projQodaMidpointStep P.proj P.X1 P.η0 (stageBatchOracle P.K P.G) s h
private abbrev StepCtx.ergodic (P : StepCtx E Ω₀) (T : ℕ) (ω : P.Hist T) :=
  projQodaErgodicMidpoint P.proj P.X1 P.η0 (stageBatchOracle P.K P.G) T ω
private abbrev StepCtx.invStep (P : StepCtx E Ω₀) (T : ℕ) (ω : P.Hist T) :=
  P.η0 / scaledAvgStepsize P.η0 (P.vhat ω) (T + 1)
private def StepCtx.Valid (P : StepCtx E Ω₀) (μ₀ : Measure Ω₀) (L : ℝ) : Prop :=
  LipschitzWith 1 P.proj ∧ P.proj P.X1 = P.X1 ∧ IsLipschitzOperator L P.A ∧ 0 ≤ P.η0 ∧
    IsRegularStageOracle μ₀ P.A P.G

omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma smSq_G_prod {P : StepCtx E Ω₀} {L : ℝ} (hP : P.Valid μ₀ L) (s : ℕ)
    {xStep : P.Hist s → E} (hx_sm : StronglyMeasurable xStep)
    (hA2 : Integrable (fun h ↦ ‖P.A (xStep h)‖ ^ 2) (P.meas μ₀ s)) (k : Fin P.K) :
    SmSq ((P.meas μ₀ s).prod (nodeBatchMeasure μ₀ P.K))
      (fun hb : P.Hist s × NodeBatch Ω₀ P.K ↦ P.G s (xStep hb.1) (nodeSample hb.2 k)) := by
  let f : P.Hist s × NodeBatch Ω₀ P.K → E := fun hb ↦ P.G s (xStep hb.1) (nodeSample hb.2 k)
  have hf_sm : StronglyMeasurable f := hP.2.2.2.2.1 s (hx_sm.comp_measurable measurable_fst)
    ((measurable_nodeSample k).comp measurable_snd)
  have hg_sm := (hf_sm.norm.measurable.pow_const 2).stronglyMeasurable
  rcases hP.2.2.2.2.2.1 s with ⟨C₁, C₂, _, _, hgr⟩
  refine ⟨hf_sm, (integrable_prod_iff hg_sm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun h ↦ integrable_comp_nodeSample μ₀ k (hgr (xStep h)).1,
      (iAdd (hA2.const_mul C₁) (integrable_const C₂)).mono'
        hg_sm.aestronglyMeasurable.norm.integral_prod_right' (Eventually.of_forall fun h ↦ ?_)⟩⟩
  change ‖∫ b, ‖‖f (h, b)‖ ^ 2‖ ∂nodeBatchMeasure μ₀ P.K‖ ≤ C₁ * ‖P.A (xStep h)‖ ^ 2 + C₂
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
    integral_congr_ae (Eventually.of_forall fun b ↦ by
      change ‖‖P.G s (xStep h) (nodeSample b k)‖ ^ 2‖ = ‖P.G s (xStep h) (nodeSample b k)‖ ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]),
    integral_comp_nodeSample μ₀ k (hgr (xStep h)).1]
  exact (hgr (xStep h)).2

omit [CompleteSpace E] [SecondCountableTopology E] in
private theorem StepCtx.vhat_smSq (P : StepCtx E Ω₀) {L : ℝ} (hP : P.Valid μ₀ L) :
    ∀ (n t : ℕ) (k : Fin P.K), SmSq (P.meas μ₀ n) (fun ω : P.Hist n ↦ P.vhat ω t k)
  | 0, _, _ => ⟨stronglyMeasurable_const, by simp [StepCtx.vhat, projQodaFeedback]⟩
  | n + 1, t, k => by
      have ih := P.vhat_smSq hP n; by_cases htn : t ≤ n
      · have hr : (fun ω : P.Hist (n + 1) ↦ P.vhat ω t k) =
            fun ω : P.Hist n × NodeBatch Ω₀ P.K ↦ P.vhat ω.1 t k := by
          ext ω; simp [StepCtx.vhat, projQodaFeedback, htn]
        rw [hr]; exact ⟨(ih t k).1.comp_measurable measurable_fst, (ih t k).2.comp_fst _⟩
      · by_cases ht_eq : t = n + 1
        · subst ht_eq
          have hxS := midpoint_smSq_of_prev hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1
            (fun ω : P.Hist n ↦ P.vhat ω) n fun s _ j ↦ ih s j
          have hr : (fun hb : P.Hist n × NodeBatch Ω₀ P.K ↦ P.vhat (n := n + 1) hb (n + 1) k) =
              fun hb ↦ P.G n (P.midStep n hb.1) (nodeSample hb.2 k) := by
            ext hb; simp [StepCtx.vhat, projQodaFeedback, StepCtx.midStep, projQodaMidpointStep,
              show ¬(n + 1 ≤ n) by omega, stageBatchOracle]
          change SmSq ((P.meas μ₀ n).prod _)
            (fun hb : P.Hist n × NodeBatch Ω₀ P.K ↦ P.vhat (n := n + 1) hb (n + 1) k)
          rw [hr]; exact smSq_G_prod hP n (xStep := P.midStep n) hxS.1 hxS.2.2 k
        · have hr : (fun ω : P.Hist (n + 1) ↦ P.vhat ω t k) = fun _ ↦ 0 := by
            ext ω; simp [StepCtx.vhat, projQodaFeedback, htn, ht_eq]
          rw [hr]; exact ⟨stronglyMeasurable_const, by simp⟩

omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma StepCtx.midStep_smSq (P : StepCtx E Ω₀) {L : ℝ} (hP : P.Valid μ₀ L) (s : ℕ) :
    StronglyMeasurable (P.midStep s) ∧
      Integrable (fun h ↦ ‖P.midStep s h - P.X1‖ ^ 2) (P.meas μ₀ s) ∧
      Integrable (fun h ↦ ‖P.A (P.midStep s h)‖ ^ 2) (P.meas μ₀ s) :=
  midpoint_smSq_of_prev hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 (fun ω : P.Hist s ↦ P.vhat ω) s
    fun r _ k ↦ P.vhat_smSq hP s r k

omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma StepCtx.avg_smSq (P : StepCtx E Ω₀) {L : ℝ} (hP : P.Valid μ₀ L) (n t : ℕ) :
    SmSq (P.meas μ₀ n) (fun ω : P.Hist n ↦ avgFeedback (P.vhat ω) t) := by
  simpa only [avgFeedback_apply] using smSq_smul (C := 1 / (P.K : ℝ)) measurable_const
    (fun _ ↦ by rw [abs_of_nonneg (by positivity)])
    (smSq_sum Finset.univ fun k _ ↦ P.vhat_smSq hP n t k)

omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace Ω₀] in
private lemma StepCtx.xhalf_eq_of_Icc (P : StepCtx E Ω₀) {T t : ℕ} (ht : t ∈ Icc 1 T)
    (ω : P.Hist T) :
    P.xhalf ω t = P.midStep (t - 1) (P.pref (by have := (Finset.mem_Icc.mp ht).2; omega) ω) := by
  have hts : t - 1 + 1 = t := by have := (Finset.mem_Icc.mp ht).1; omega
  dsimp only [StepCtx.xhalf, StepCtx.vhat]; conv_lhs => rw [← hts]
  exact projOdaMidpointX_eq_step P.proj P.X1 P.η0 (stageBatchOracle P.K P.G) _ ω

omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma StepCtx.ergodic_sm_int (P : StepCtx E Ω₀) {L : ℝ} (hP : P.Valid μ₀ L) (T : ℕ) :
    StronglyMeasurable (P.ergodic T) ∧ Integrable (P.ergodic T) (P.meas μ₀ T) := by
  have hterm : ∀ t ∈ Icc 1 T, StronglyMeasurable (fun ω : P.Hist T ↦ P.xhalf ω t) ∧
      Integrable (fun ω : P.Hist T ↦ P.xhalf ω t) (P.meas μ₀ T) := fun t ht ↦ by
    have hle : t - 1 ≤ T := by have := (Finset.mem_Icc.mp ht).2; omega
    have hxS := P.midStep_smSq hP (t - 1)
    have hsm : StronglyMeasurable (fun ω : P.Hist T ↦ P.xhalf ω t) := by
      rw [funext (P.xhalf_eq_of_Icc ht)]; exact hxS.1.comp_measurable (measurable_runPrefix hle)
    have hr : (fun ω : P.Hist T ↦ ‖P.xhalf ω t - P.X1‖ ^ 2) =
        fun ω ↦ (fun h ↦ ‖P.midStep (t - 1) h - P.X1‖ ^ 2) (P.pref hle ω) :=
      funext fun ω ↦ by rw [P.xhalf_eq_of_Icc ht ω]
    have hsub := int_of_smSq ⟨continuous_sub.comp_stronglyMeasurable
        (hsm.prodMk stronglyMeasurable_const),
      by rw [hr]; exact integrable_comp_runPrefix (fun _ ↦ nodeBatchMeasure μ₀ P.K) hle hxS.2.1⟩
    exact ⟨hsm, by rw [show (fun ω : P.Hist T ↦ P.xhalf ω t) = fun ω ↦ (P.xhalf ω t - P.X1) + P.X1
      from funext fun _ ↦ by abel]; exact iAdd hsub (integrable_const P.X1)⟩
  have herg : P.ergodic T = fun ω ↦ (1 / (T : ℝ)) • ∑ t ∈ Icc 1 T, P.xhalf ω t :=
    funext fun ω ↦ by simp [StepCtx.ergodic, projQodaErgodicMidpoint, ergodicMidpoint_def]
  rw [herg]; exact ⟨(sm_finset_sum_vec _ fun t ht ↦ (hterm t ht).1).const_smul _,
    (iSum _ _ fun t ht ↦ (hterm t ht).2).smul _⟩

omit [SecondCountableTopology E] in
private lemma StepCtx.step_props (P : StepCtx E Ω₀) {L : ℝ} (hP : P.Valid μ₀ L) (hK : 1 ≤ P.K)
    {s T : ℕ} (hlt : s < T) :
    let μT := P.meas μ₀ T
    SmSq μT (fun ω : P.Hist T ↦ P.uStep ω (s + 1)) ∧
      Integrable (fun ω : P.Hist T ↦ ‖avgFeedback (P.vhat ω) (s + 1)‖ ^ 2) μT ∧
      Integrable (fun ω : P.Hist T ↦ ‖P.A (P.xhalf ω (s + 1))‖ ^ 2) μT ∧
      (∫ ω, ‖avgFeedback (P.vhat ω) (s + 1)‖ ^ 2 ∂μT) =
        (∫ ω, ‖P.A (P.xhalf ω (s + 1))‖ ^ 2 ∂μT) + (∫ ω, ‖P.uStep ω (s + 1)‖ ^ 2 ∂μT) ∧
      (∀ (W : P.Hist s → E), SmSq (P.meas μ₀ s) W →
        (∫ ω, ⟪W (P.pref (Nat.le_of_lt hlt) ω), P.uStep ω (s + 1)⟫ ∂μT) = 0) ∧
      (∀ {c₁ c₂ : ℝ}, (∀ h : P.Hist s,
          (∫ ω₀, ‖P.G s (P.midStep s h) ω₀ - P.A (P.midStep s h)‖ ^ 2 ∂μ₀) ≤
            c₁ * ‖P.A (P.midStep s h)‖ ^ 2 + c₂) →
        (∫ ω, ‖P.uStep ω (s + 1)‖ ^ 2 ∂μT) ≤
          (c₁ / (P.K : ℝ)) * (∫ ω, ‖P.A (P.xhalf ω (s + 1))‖ ^ 2 ∂μT) + c₂ / (P.K : ℝ)) := by
  intro μT; let B : ℕ → Type _ := fun _ ↦ NodeBatch Ω₀ P.K
  let ν : ∀ r : ℕ, Measure (B r) := fun _ ↦ nodeBatchMeasure μ₀ P.K
  let rP := P.pref (Nat.le_of_lt hlt); let hg := hP.2.2.2.2.2.2 s
  let uB : P.Hist s → B s → E := fun h b ↦
    (1 / (P.K : ℝ)) • ∑ k : Fin P.K, (P.G s (P.midStep s h) (nodeSample b k) - P.A (P.midStep s h))
  have hK_pos : (0 : ℝ) < (P.K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_avg : ∀ x : E, (1 / (P.K : ℝ)) • ∑ _ : Fin P.K, P.A x = P.A x := fun x ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, one_div_mul_cancel hK_pos.ne', one_smul]
  have hXh : ∀ ω : P.Hist T, P.xhalf ω (s + 1) = P.midStep s (rP ω) := fun ω ↦
    projOdaMidpointX_eq_step P.proj P.X1 P.η0 (stageBatchOracle P.K P.G) (Nat.le_of_lt hlt) ω
  have huEq : ∀ ω : P.Hist T, P.uStep ω (s + 1) = uB (rP ω) (runStep (B := B) hlt ω) := fun ω ↦ by
    have hX := hXh ω; dsimp only [StepCtx.uStep]; conv_lhs => rw [hX, ← hA_avg (P.midStep s (rP ω))]
    dsimp only [uB, StepCtx.midStep]; rw [avgFeedback_apply, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have ho := projQodaFeedback_succ_eq_oracle P.proj P.X1 P.η0 (stageBatchOracle P.K P.G) hlt ω k
    dsimp only [StepCtx.xhalf, StepCtx.vhat] at hX; dsimp only at ho
    dsimp only [StepCtx.vhat]; rw [ho, hX]; rfl
  have hVT := P.avg_smSq hP T (s + 1); have hxS := P.midStep_smSq hP s
  have hAs := hP.2.2.1.continuous.comp_stronglyMeasurable hxS.1
  have huB : SmSq ((P.meas μ₀ s).prod (ν s)) (fun hb : P.Hist s × B s ↦ uB hb.1 hb.2) :=
    smSq_smul (C := 1 / (P.K : ℝ)) measurable_const (fun _ ↦ by rw [abs_of_nonneg (by positivity)])
      (smSq_sum Finset.univ fun k _ ↦ smSq_sub (smSq_G_prod hP s (xStep := P.midStep s) hxS.1
        hxS.2.2 k) ⟨(hAs.comp_measurable measurable_fst : StronglyMeasurable fun hb :
          P.Hist s × B s ↦ P.A (P.midStep s hb.1)), hxS.2.2.comp_fst (ν s)⟩)
  have huB_i : ∀ h, Integrable (uB h) (ν s) := fun h ↦ (iSum (ν s) Finset.univ
    fun k _ ↦ integrable_comp_nodeSample μ₀ k (hg (P.midStep s h)).1).smul (1 / (P.K : ℝ))
  have huB_0 : ∀ h, (∫ b, uB h b ∂ν s) = 0 := fun h ↦ by
    dsimp only [uB]; rw [integral_smul, intSum (ν s) Finset.univ fun k _ ↦
      integrable_comp_nodeSample μ₀ k (hg (P.midStep s h)).1, Finset.sum_eq_zero fun k _ ↦
        (integral_comp_nodeSample μ₀ k (hg (P.midStep s h)).1).trans (hg (P.midStep s h)).2.1,
      smul_zero]
  have hAT_sm : StronglyMeasurable (fun ω : P.Hist T ↦ P.A (P.xhalf ω (s + 1))) := by
    rw [show (fun ω : P.Hist T ↦ P.A (P.xhalf ω (s + 1))) = fun ω ↦ P.A (P.midStep s (rP ω)) from
      funext fun ω ↦ congrArg P.A (hXh ω)]
    exact hAs.comp_measurable (measurable_runPrefix (Nat.le_of_lt hlt))
  have hAT_p : (fun ω : P.Hist T ↦ ‖P.A (P.xhalf ω (s + 1))‖ ^ 2) =
      fun ω ↦ (fun h ↦ ‖P.A (P.midStep s h)‖ ^ 2) (rP ω) := funext fun ω ↦ by rw [hXh ω]
  have hu_p : (fun ω : P.Hist T ↦ ‖P.uStep ω (s + 1)‖ ^ 2) = fun ω ↦
      (fun hb : P.Hist s × B s ↦ ‖uB hb.1 hb.2‖ ^ 2) (P.pref (Nat.succ_le_of_lt hlt) ω) := by
    ext ω; simp [huEq ω, rP, StepCtx.pref, runStep_def, runPrefix_succ_fst (B := B) hlt ω]
  have hAT_2 : Integrable (fun ω : P.Hist T ↦ ‖P.A (P.xhalf ω (s + 1))‖ ^ 2) μT := by
    rw [hAT_p]; exact integrable_comp_runPrefix ν (Nat.le_of_lt hlt) hxS.2.2
  have huT_2 : Integrable (fun ω : P.Hist T ↦ ‖P.uStep ω (s + 1)‖ ^ 2) μT := by
    rw [hu_p]; exact integrable_comp_runPrefix ν (Nat.succ_le_of_lt hlt) huB.2
  have horth : ∀ (W : P.Hist s → E), SmSq (P.meas μ₀ s) W →
      (∫ ω, ⟪W (rP ω), P.uStep ω (s + 1)⟫ ∂μT) = 0 := fun W hW ↦ by
    simpa only [huEq] using integral_inner_adapted_eq_zero ν hlt W uB
      (int_inner_sq (hW.1.comp_measurable measurable_fst) huB.1
        (hW.2.comp_fst (ν s)) huB.2) huB_i huB_0
  have huT_sm : StronglyMeasurable (fun ω : P.Hist T ↦ P.uStep ω (s + 1)) :=
    continuous_sub.comp_stronglyMeasurable (hVT.1.prodMk hAT_sm)
  have hpyth : (∫ ω, ‖avgFeedback (P.vhat ω) (s + 1)‖ ^ 2 ∂μT) =
      (∫ ω, ‖P.A (P.xhalf ω (s + 1))‖ ^ 2 ∂μT) + (∫ ω, ‖P.uStep ω (s + 1)‖ ^ 2 ∂μT) := by
    have hin2 : Integrable (fun ω : P.Hist T ↦ 2 * ⟪P.A (P.midStep s (rP ω)), P.uStep ω (s + 1)⟫)
        μT := (int_inner_sq
      (hAs.comp_measurable (measurable_runPrefix (Nat.le_of_lt hlt))) huT_sm
      (integrable_comp_runPrefix ν (Nat.le_of_lt hlt) hxS.2.2) huT_2).const_mul 2
    have hexp : (fun ω : P.Hist T ↦ ‖avgFeedback (P.vhat ω) (s + 1)‖ ^ 2) = fun ω ↦
        (‖P.A (P.xhalf ω (s + 1))‖ ^ 2 + 2 * ⟪P.A (P.midStep s (rP ω)), P.uStep ω (s + 1)⟫) +
          ‖P.uStep ω (s + 1)‖ ^ 2 := funext fun ω ↦ by
      conv_lhs => rw [← add_sub_cancel (P.A (P.xhalf ω (s + 1))) (avgFeedback (P.vhat ω) (s + 1))]
      rw [norm_add_sq_real]; dsimp only [StepCtx.uStep]; rw [hXh ω]
    rw [hexp, integral_add (iAdd hAT_2 hin2) huT_2, integral_add hAT_2 hin2,
      integral_const_mul, horth _ ⟨hAs, hxS.2.2⟩, mul_zero, add_zero]
  refine ⟨⟨huT_sm, huT_2⟩, hVT.2, hAT_2, hpyth, horth, fun {c₁ c₂} hvar ↦ ?_⟩
  rw [hu_p, integral_comp_runPrefix ν (Nat.succ_le_of_lt hlt) huB.2,
    hAT_p, integral_comp_runPrefix ν (Nat.le_of_lt hlt) hxS.2.2]
  change (∫ hb : P.Hist s × B s, ‖uB hb.1 hb.2‖ ^ 2 ∂(P.meas μ₀ s).prod (ν s)) ≤ _
  rw [integral_prod _ huB.2]
  calc (∫ h, (∫ b, ‖uB h b‖ ^ 2 ∂ν s) ∂P.meas μ₀ s)
      ≤ ∫ h, ((c₁ / (P.K : ℝ)) * ‖P.A (P.midStep s h)‖ ^ 2 + c₂ / (P.K : ℝ)) ∂P.meas μ₀ s :=
        integral_mono huB.2.integral_prod_left (iAdd (hxS.2.2.const_mul _) (integrable_const _))
          fun h ↦ le_trans (integral_norm_avg_nodeSample_sq_le μ₀
            (fun _ : Fin P.K ↦ fun ω₀ ↦ P.G s (P.midStep s h) ω₀ - P.A (P.midStep s h))
            (fun _ ↦ (hg _).1) (fun _ ↦ (hg _).2.2) (fun _ ↦ (hg _).2.1) (fun _ ↦ hvar h))
            (by ring_nf; exact le_rfl)
    _ = (c₁ / (P.K : ℝ)) * (∫ h, ‖P.A (P.midStep s h)‖ ^ 2 ∂P.meas μ₀ s) + c₂ / (P.K : ℝ) := by
        rw [integral_add (hxS.2.2.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]

omit [SecondCountableTopology E] in
private lemma StepCtx.sum_inner_sub_uStep_zero (P : StepCtx E Ω₀) {L : ℝ} (hP : P.Valid μ₀ L)
    (hK : 1 ≤ P.K) (T : ℕ) (x0 : E) :
    Integrable (fun ω : P.Hist T ↦ ∑ t ∈ Icc 1 T, ⟪P.xhalf ω t - x0, P.uStep ω t⟫) (P.meas μ₀ T) ∧
    (∫ ω, (∑ t ∈ Icc 1 T, ⟪P.xhalf ω t - x0, P.uStep ω t⟫) ∂P.meas μ₀ T) = 0 := by
  have hin : ∀ t ∈ Icc 1 T,
      Integrable (fun ω : P.Hist T ↦ ⟪P.xhalf ω t - x0, P.uStep ω t⟫) (P.meas μ₀ T) ∧
      (∫ ω, ⟪P.xhalf ω t - x0, P.uStep ω t⟫ ∂P.meas μ₀ T) = 0 := fun t ht ↦ by
    have ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht; have hlt : t - 1 < T := by omega
    have hp := P.step_props hP hK hlt; have hxS := P.midStep_smSq hP (t - 1)
    let W : P.Hist (t - 1) → E := fun h ↦ (P.midStep (t - 1) h - P.X1) + (P.X1 - x0)
    have hW : SmSq (P.meas μ₀ (t - 1)) W := smSq_add
      ⟨continuous_sub.comp_stronglyMeasurable (hxS.1.prodMk stronglyMeasurable_const), hxS.2.1⟩
      ⟨stronglyMeasurable_const, integrable_const _⟩
    have hr : (fun ω : P.Hist T ↦ ⟪P.xhalf ω t - x0, P.uStep ω t⟫) =
        fun ω ↦ ⟪W (P.pref (Nat.le_of_lt hlt) ω), P.uStep ω (t - 1 + 1)⟫ := funext fun ω ↦ by
      dsimp only [W]; rw [sub_add_sub_cancel, P.xhalf_eq_of_Icc ht ω]
      conv_rhs => rw [show t - 1 + 1 = t by omega]
    rw [hr]; exact ⟨int_inner_sq (hW.1.comp_measurable (measurable_runPrefix _))
      hp.1.1 (integrable_comp_runPrefix _ (Nat.le_of_lt hlt) hW.2) hp.1.2, hp.2.2.2.2.1 W hW⟩
  exact ⟨iSum _ _ fun t ht ↦ (hin t ht).1,
    (intSum _ _ fun t ht ↦ (hin t ht).1).trans (Finset.sum_eq_zero fun t ht ↦ (hin t ht).2)⟩

omit [SecondCountableTopology E] in
private lemma StepCtx.sum_bounds (P : StepCtx E Ω₀) {L c₁ : ℝ} (hP : P.Valid μ₀ L) (hK : 1 ≤ P.K)
    (T : ℕ) (c₂ : ℕ → ℝ) (hvar : ∀ t ∈ Icc 1 T, ∀ h : P.Hist (t - 1),
      (∫ ω₀, ‖P.G (t - 1) (P.midStep (t - 1) h) ω₀ - P.A (P.midStep (t - 1) h)‖ ^ 2 ∂μ₀) ≤
        c₁ * ‖P.A (P.midStep (t - 1) h)‖ ^ 2 + c₂ t) :
    let μT := P.meas μ₀ T
    let eA := fun t ↦ ∫ ω, ‖P.A (P.xhalf ω t)‖ ^ 2 ∂μT
    let eU := fun t ↦ ∫ ω, ‖P.uStep ω t‖ ^ 2 ∂μT
    let eV := fun t ↦ ∫ ω, ‖avgFeedback (P.vhat ω) t‖ ^ 2 ∂μT
    Integrable (fun ω : P.Hist T ↦ ∑ t ∈ Icc 1 T, ‖P.A (P.xhalf ω t)‖ ^ 2) μT ∧
      (∫ ω, (∑ t ∈ Icc 1 T, ‖P.A (P.xhalf ω t)‖ ^ 2) ∂μT) = ∑ t ∈ Icc 1 T, eA t ∧
      Integrable (fun ω : P.Hist T ↦ ∑ t ∈ Icc 1 T, ‖P.uStep ω t‖ ^ 2) μT ∧
      (∫ ω, (∑ t ∈ Icc 1 T, ‖P.uStep ω t‖ ^ 2) ∂μT) = ∑ t ∈ Icc 1 T, eU t ∧
      Integrable (fun ω : P.Hist T ↦ ∑ t ∈ Icc 1 T, ‖avgFeedback (P.vhat ω) t‖ ^ 2) μT ∧
      (∫ ω, (∑ t ∈ Icc 1 T, ‖avgFeedback (P.vhat ω) t‖ ^ 2) ∂μT) = ∑ t ∈ Icc 1 T, eV t ∧
      (∀ t ∈ Icc 1 T, eV t = eA t + eU t ∧ eU t ≤ (c₁ / (P.K : ℝ)) * eA t + c₂ t / (P.K : ℝ)) ∧
      (∑ t ∈ Icc 1 T, eU t) ≤
        (c₁ / (P.K : ℝ)) * (∑ t ∈ Icc 1 T, eA t) + (∑ t ∈ Icc 1 T, c₂ t) / (P.K : ℝ) ∧
      (∀ xStar : E, Integrable (fun ω : P.Hist T ↦
          ∑ t ∈ Icc 1 T, ⟪P.xhalf ω t - xStar, P.uStep ω t⟫) μT ∧
        (∫ ω, (∑ t ∈ Icc 1 T, ⟪P.xhalf ω t - xStar, P.uStep ω t⟫) ∂μT) = 0) := by
  intro μT eA eU eV
  have hst : ∀ t ∈ Icc 1 T, Integrable (fun ω : P.Hist T ↦ ‖P.A (P.xhalf ω t)‖ ^ 2) μT ∧
      Integrable (fun ω : P.Hist T ↦ ‖P.uStep ω t‖ ^ 2) μT ∧
      Integrable (fun ω : P.Hist T ↦ ‖avgFeedback (P.vhat ω) t‖ ^ 2) μT ∧
      eV t = eA t + eU t ∧ eU t ≤ (c₁ / (P.K : ℝ)) * eA t + c₂ t / (P.K : ℝ) := fun t ht ↦ by
    have ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht; have hts : t - 1 + 1 = t := by omega
    have hp := P.step_props hP hK (by omega : t - 1 < T); have hv := hp.2.2.2.2.2 (hvar t ht)
    have hpy := hp.2.2.2.1; rw [hts] at hv hpy
    exact ⟨by simpa only [hts] using hp.2.2.1, by simpa only [hts] using hp.1.2,
      by simpa only [hts] using hp.2.1, hpy, hv⟩
  refine ⟨iSum μT _ fun t ht ↦ (hst t ht).1,
    intSum μT _ fun t ht ↦ (hst t ht).1,
    iSum μT _ fun t ht ↦ (hst t ht).2.1,
    intSum μT _ fun t ht ↦ (hst t ht).2.1,
    iSum μT _ fun t ht ↦ (hst t ht).2.2.1,
    intSum μT _ fun t ht ↦ (hst t ht).2.2.1, fun t ht ↦ (hst t ht).2.2.2, ?_,
    P.sum_inner_sub_uStep_zero hP hK T⟩
  calc (∑ t ∈ Icc 1 T, eU t) ≤ ∑ t ∈ Icc 1 T, ((c₁ / (P.K : ℝ)) * eA t + c₂ t / (P.K : ℝ)) :=
        Finset.sum_le_sum fun t ht ↦ (hst t ht).2.2.2.2
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]

omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma StepCtx.inv_stepsize_props (P : StepCtx E Ω₀) {L : ℝ} (hP : P.Valid μ₀ L)
    (hη0 : 0 < P.η0) (T : ℕ) :
    let μT := P.meas μ₀ T
    Integrable (P.invStep T) μT ∧ Integrable (fun ω ↦ P.invStep T ω ^ 2) μT ∧
      1 ≤ (∫ ω, P.invStep T ω ∂μT) ∧
      (∫ ω, P.invStep T ω ^ 2 ∂μT) ≤
        1 + 4 * ∑ t ∈ Icc 1 T, ∫ ω, ‖avgFeedback (P.vhat ω) t‖ ^ 2 ∂μT ∧
      (∫ ω, P.invStep T ω ∂μT) ≤
        sqrt (1 + 4 * ∑ t ∈ Icc 1 T, ∫ ω, ‖avgFeedback (P.vhat ω) t‖ ^ 2 ∂μT) := by
  intro μT; have havg := P.avg_smSq hP T
  have hZ_m : Measurable (P.invStep T) := by
    rw [show P.invStep T = fun ω ↦ sqrt (1 + ∑ s ∈ Icc 1 T,
        ‖avgFeedback (P.vhat ω) s - avgFeedback (P.vhat ω) (s - 1)‖ ^ 2) from
      funext fun ω ↦ div_scaledAvgStepsize_succ hη0.ne' (P.vhat ω) T]
    exact (measurable_const.add (Finset.measurable_sum (Icc 1 T) fun s _ ↦
      ((havg s).1.sub (havg (s - 1)).1).norm.measurable.pow_const 2)).sqrt
  have hsum_i := iSum μT (Icc 1 T) fun t _ ↦ (havg t).2
  have hdom := iAdd (integrable_const (1 : ℝ)) (hsum_i.const_mul 4)
  have hZ2_pt : ∀ ω, P.invStep T ω ^ 2 ≤ 1 + 4 * ∑ t ∈ Icc 1 T, ‖avgFeedback (P.vhat ω) t‖ ^ 2 :=
    fun ω ↦ by
      rw [sq_div_scaledAvgStepsize_succ hη0.ne' (P.vhat ω) T]
      linarith [sum_avgFeedback_diff_sq_le_four_mul
        (fun k ↦ projQodaFeedback_zero_step P.proj P.X1 P.η0 (stageBatchOracle P.K P.G) ω k) T]
  have hZ2_i := hdom.mono' (hZ_m.pow_const 2).aestronglyMeasurable (Eventually.of_forall
    fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hZ2_pt ω)
  have hZ1 : ∀ ω, 1 ≤ P.invStep T ω := fun ω ↦
    (one_le_div (scaledAvgStepsize_pos hη0 (P.vhat ω) (T + 1))).mpr
      (scaledAvgStepsize_le hη0.le (P.vhat ω) (T + 1))
  have hZ_i := hZ2_i.mono' hZ_m.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
    have h1 := hZ1 ω; rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; nlinarith)
  have h1_le : 1 ≤ ∫ ω, P.invStep T ω ∂μT := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const (1 : ℝ)) hZ_i hZ1
  have hZ2_le : (∫ ω, P.invStep T ω ^ 2 ∂μT) ≤
      1 + 4 * ∑ t ∈ Icc 1 T, ∫ ω, ‖avgFeedback (P.vhat ω) t‖ ^ 2 ∂μT := by
    refine le_trans (integral_mono hZ2_i hdom hZ2_pt) (le_of_eq ?_)
    rw [integral_add (integrable_const 1) (hsum_i.const_mul 4), integral_const, probReal_univ,
      one_smul, integral_const_mul, intSum μT _ fun t _ ↦ (havg t).2]
  have hsq := Real.sqrt_le_sqrt (le_trans (sq_integral_le_integral_sq μT hZ_i hZ2_i) hZ2_le)
  rw [Real.sqrt_sq (by linarith)] at hsq; exact ⟨hZ_i, hZ2_i, h1_le, hZ2_le, hsq⟩

private lemma StepCtx.sSup_noise_le (P : StepCtx E Ω₀) {L D : ℝ} (hP : P.Valid μ₀ L) (hK : 1 ≤ P.K)
    {Xcal : Set E} (hX_ne : Xcal.Nonempty) (hD_nn : 0 ≤ D) (hD : ∀ p ∈ Xcal, ‖P.X1 - p‖ ≤ D)
    (T : ℕ) :
    let μT := P.meas μ₀ T
    let supF := fun ω : P.Hist T ↦ sSup ((fun p ↦ ∑ t ∈ Icc 1 T,
      ⟪P.uStep ω t, p - P.xhalf ω t⟫) '' Xcal)
    Integrable supF μT ∧
      (∫ ω, supF ω ∂μT) ≤ D * sqrt (∑ t ∈ Icc 1 T, ∫ ω, ‖P.uStep ω t‖ ^ 2 ∂μT) ∧
      ∀ (ω : P.Hist T), ∀ p ∈ Xcal, (∑ t ∈ Icc 1 T, ⟪P.uStep ω t, p - P.xhalf ω t⟫) ≤ supF ω := by
  intro μT supF
  have hst : ∀ {t}, t ∈ Icc 1 T → SmSq μT (fun ω : P.Hist T ↦ P.uStep ω t) := fun {t} ht ↦ by
    have ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht; have hts : t - 1 + 1 = t := by omega
    have hp := (P.step_props hP hK (by omega : t - 1 < T)).1
    exact ⟨by simpa only [hts] using hp.1, by simpa only [hts] using hp.2⟩
  let Zs : P.Hist T → E := fun ω ↦ ∑ t ∈ Icc 1 T, P.uStep ω t
  have hZ_sm := sm_finset_sum_vec (Icc 1 T) fun t ht ↦ (hst ht).1
  have hZ_i := iSum μT (Icc 1 T) fun t ht ↦ int_of_smSq ⟨(hst ht).1, (hst ht).2⟩
  let sup0 : P.Hist T → ℝ := fun ω ↦ sSup ((fun p ↦ ⟪Zs ω, p - P.X1⟫) '' Xcal)
  have hsup0 := integrable_sSup_inner_sub_of_integrable hX_ne P.X1 hD hZ_sm hZ_i
  let sh : P.Hist T → ℝ := fun ω ↦ ∑ t ∈ Icc 1 T, ⟪P.X1 - P.xhalf ω t, P.uStep ω t⟫
  have hsh0 := P.sum_inner_sub_uStep_zero hP hK T P.X1
  have hsh_neg : sh = fun ω ↦ -(∑ t ∈ Icc 1 T, ⟪P.xhalf ω t - P.X1, P.uStep ω t⟫) := by
    ext ω; dsimp only [sh]; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by
      rw [show P.X1 - P.xhalf ω t = -(P.xhalf ω t - P.X1) by abel, inner_neg_left]
  have hsh_i : Integrable sh μT := by rw [hsh_neg]; exact hsh0.1.neg
  have hbdd0 : ∀ ω, BddAbove ((fun p ↦ ⟪Zs ω, p - P.X1⟫) '' Xcal) := fun ω ↦ ⟨D * ‖Zs ω‖, by
    rintro _ ⟨p, hp, rfl⟩; have h1 := real_inner_le_norm (Zs ω) (p - P.X1)
    rw [norm_sub_rev] at h1; nlinarith [hD p hp, norm_nonneg (Zs ω)]⟩
  have hfun : ∀ ω, (fun p ↦ ∑ t ∈ Icc 1 T, ⟪P.uStep ω t, p - P.xhalf ω t⟫) =
      fun p ↦ ⟪Zs ω, p - P.X1⟫ + sh ω := fun ω ↦ by
    ext p; dsimp only [Zs, sh]; rw [sum_inner, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [real_inner_comm (P.uStep ω t) (P.X1 - P.xhalf ω t), ← inner_add_right, sub_add_sub_cancel]
  have hsupF : supF = fun ω ↦ sup0 ω + sh ω := funext fun ω ↦ by
    dsimp only [supF, sup0]; rw [hfun ω, sSup_image_add_const hX_ne (hbdd0 ω) (sh ω)]
  refine ⟨by rw [hsupF]; exact iAdd hsup0 hsh_i, ?_, fun ω p hp ↦ ?_⟩
  · rw [hsupF, integral_add hsup0 hsh_i, hsh_neg, integral_neg, hsh0.2, neg_zero, add_zero]
    have horth : ∀ {a b}, a ∈ Icc 1 T → b ∈ Icc 1 T → a < b →
        (∫ ω, ⟪P.uStep ω a, P.uStep ω b⟫ ∂μT) = 0 := fun {a b} ha hb hab ↦ by
      have ⟨ha1, _⟩ := Finset.mem_Icc.mp ha; have ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
      have hlt : b - 1 < T := by omega
      have hua : ∀ ω : P.Hist T, P.uStep ω a = P.uStep (P.pref (Nat.le_of_lt hlt) ω) a := fun ω ↦ by
        have hfb : ∀ r ≤ b - 1, ∀ k, P.vhat ω r k = P.vhat (P.pref (Nat.le_of_lt hlt) ω) r k :=
          fun r hr k ↦ projQodaFeedback_eq_runPrefix P.proj P.X1 P.η0 (stageBatchOracle P.K P.G)
            (Nat.le_of_lt hlt) hr ω k
        dsimp only [StepCtx.uStep, StepCtx.xhalf]; rw [avgFeedback_congr (hfb a (by omega)),
          projOdaMidpointX_congr_upto P.proj P.X1 P.η0 (by omega) hfb]
      have hpa := (P.step_props hP hK (T := b - 1) (by omega : a - 1 < b - 1)).1
      rw [show a - 1 + 1 = a by omega] at hpa
      rw [show (fun ω : P.Hist T ↦ ⟪P.uStep ω a, P.uStep ω b⟫) = fun ω ↦
          ⟪(fun h : P.Hist (b - 1) ↦ P.uStep h a) (P.pref (Nat.le_of_lt hlt) ω),
            P.uStep ω (b - 1 + 1)⟫ from funext fun ω ↦ by rw [hua ω, show b - 1 + 1 = b by omega]]
      exact (P.step_props hP hK (T := T) hlt).2.2.2.2.1 _ hpa
    exact lem_sum_of_noise_sup μT hX_ne P.X1 hD_nn
      (fun p hp ↦ by rw [norm_sub_rev]; exact hD p hp) (fun t ω ↦ P.uStep ω t) T hsup0 hZ_i.norm
      (fun s hs t ht ↦ int_inner_sq (hst hs).1 (hst ht).1 (hst hs).2 (hst ht).2)
      fun s hs t ht hne ↦ by
        rcases lt_or_gt_of_ne hne with hab | hba
        · exact horth hs ht hab
        · rw [show (fun ω : P.Hist T ↦ ⟪P.uStep ω s, P.uStep ω t⟫) =
            fun ω ↦ ⟪P.uStep ω t, P.uStep ω s⟫ from funext fun _ ↦ real_inner_comm _ _]
          exact horth ht hs hba
  · rw [congrFun hsupF ω, show (∑ t ∈ Icc 1 T, ⟪P.uStep ω t, p - P.xhalf ω t⟫) =
      ⟪Zs ω, p - P.X1⟫ + sh ω from congrFun (hfun ω) p]
    exact add_le_add (le_csSup (hbdd0 ω) ⟨p, hp, rfl⟩) le_rfl

private lemma StepCtx.expected_gap_le (P : StepCtx E Ω₀) {L D : ℝ} (hP : P.Valid μ₀ L)
    (hK : 1 ≤ P.K) {Xcal : Set E} (hX_ne : Xcal.Nonempty) (hmono : IsMonotoneOperator P.A)
    (hD_nn : 0 ≤ D) (hD : ∀ p ∈ Xcal, ‖P.X1 - p‖ ≤ D) {T : ℕ} (hT : 1 ≤ T)
    {R : P.Hist T → ℝ} (hR_int : Integrable R (P.meas μ₀ T))
    (hR : ∀ (ω : P.Hist T), ∀ p ∈ Xcal,
      (∑ t ∈ Icc 1 T, ⟪avgFeedback (P.vhat ω) t, P.xhalf ω t - p⟫) ≤ R ω) :
    let μT := P.meas μ₀ T
    Integrable (fun ω ↦ restrictedGap P.A Xcal (P.ergodic T ω)) μT ∧
      (∫ ω, restrictedGap P.A Xcal (P.ergodic T ω) ∂μT) ≤
        (1 / (T : ℝ)) * ((∫ ω, R ω ∂μT) +
          D * sqrt (∑ t ∈ Icc 1 T, ∫ ω, ‖P.uStep ω t‖ ^ 2 ∂μT)) := by
  intro μT; have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have herg := P.ergodic_sm_int hP T
  have hgap := integrable_restrictedGap_of_integrable hX_ne hP.2.2.1 hD_nn hD herg.1 herg.2
  rcases P.sSup_noise_le hP hK hX_ne hD_nn hD T with ⟨hsup_i, hsup_le, hsup_pt⟩
  refine ⟨hgap, le_trans (integral_mono hgap ((iAdd hR_int hsup_i).const_mul (1 / (T : ℝ)))
    fun ω ↦ ?_) ?_⟩
  · refine restrictedGap_le_of_forall_le hX_ne fun p hp ↦ ?_
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hT_pos]
    have hm := monotone_inner_ergodicMidpoint_le hmono (P.xhalf ω) hT p
    have hid : (∑ t ∈ Icc 1 T, ⟪P.A (P.xhalf ω t), P.xhalf ω t - p⟫) =
        (∑ t ∈ Icc 1 T, ⟪avgFeedback (P.vhat ω) t, P.xhalf ω t - p⟫) +
          ∑ t ∈ Icc 1 T, ⟪P.uStep ω t, p - P.xhalf ω t⟫ := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [show P.A (P.xhalf ω t) = avgFeedback (P.vhat ω) t - P.uStep ω t by
        dsimp only [StepCtx.uStep]; abel, inner_sub_left,
        show p - P.xhalf ω t = -(P.xhalf ω t - p) by abel, inner_neg_right]; ring
    change (T : ℝ) * ⟪P.A p, ergodicMidpoint (P.xhalf ω) T - p⟫ ≤ _
    linarith [hR ω p hp, hsup_pt ω p hp]
  · rw [integral_const_mul, integral_add hR_int hsup_i]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsup_le) (by positivity)

omit [SecondCountableTopology E] in
/-- Adapted $T$-step second-moment, Pythagoras, inverse step-size, and martingale-orthogonality
bounds for sequential $K$-node projected QODA driven by `stageBatchOracle K G`. -/
theorem projQoda_stage_moment_bounds {K : ℕ} {proj : E → E} {X1 : E} {η0 L c₁ : ℝ} {A : E → E}
    {G : ℕ → E → Ω₀ → E} {S_inv : Set E} (hproj : LipschitzWith 1 proj) (hfix : proj X1 = X1)
    (hproj_mem : ∀ z : E, proj z ∈ S_inv) (hL : IsLipschitzOperator L A) (hη0 : 0 < η0)
    (hreg : IsRegularStageOracle μ₀ A G) (hK : 1 ≤ K) (T : ℕ) (c₂ : ℕ → ℝ)
    (hvar : ∀ t ∈ Icc 1 T, ∀ x ∈ S_inv,
      (∫ ω₀, ‖G (t - 1) x ω₀ - A x‖ ^ 2 ∂μ₀) ≤ c₁ * ‖A x‖ ^ 2 + c₂ t) :
    let ν := fun _ : ℕ ↦ nodeBatchMeasure μ₀ K
    let μT := runHistoryMeasure ν T
    let vhat := fun ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T ↦
      projQodaFeedback proj X1 η0 (stageBatchOracle K G) ω
    let xhalf := fun ω t ↦ projOdaMidpointX proj X1 (scaledAvgStepsize η0 (vhat ω))
      (scaledAvgStepsize η0 (vhat ω)) (vhat ω) t
    let uStep := fun ω t ↦ avgFeedback (vhat ω) t - A (xhalf ω t)
    let invStep := fun ω ↦ η0 / scaledAvgStepsize η0 (vhat ω) (T + 1)
    let eA := fun t ↦ ∫ ω, ‖A (xhalf ω t)‖ ^ 2 ∂μT
    let eU := fun t ↦ ∫ ω, ‖uStep ω t‖ ^ 2 ∂μT
    let eV := fun t ↦ ∫ ω, ‖avgFeedback (vhat ω) t‖ ^ 2 ∂μT
    Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, ‖A (xhalf ω t)‖ ^ 2) μT ∧
      (∫ ω, (∑ t ∈ Icc 1 T, ‖A (xhalf ω t)‖ ^ 2) ∂μT) = ∑ t ∈ Icc 1 T, eA t ∧
      Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, ‖uStep ω t‖ ^ 2) μT ∧
      (∫ ω, (∑ t ∈ Icc 1 T, ‖uStep ω t‖ ^ 2) ∂μT) = ∑ t ∈ Icc 1 T, eU t ∧
      Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, ‖avgFeedback (vhat ω) t‖ ^ 2) μT ∧
      (∫ ω, (∑ t ∈ Icc 1 T, ‖avgFeedback (vhat ω) t‖ ^ 2) ∂μT) = ∑ t ∈ Icc 1 T, eV t ∧
      (∀ t ∈ Icc 1 T, eV t = eA t + eU t ∧ eU t ≤ (c₁ / (K : ℝ)) * eA t + c₂ t / (K : ℝ)) ∧
      (∑ t ∈ Icc 1 T, eU t) ≤
        (c₁ / (K : ℝ)) * (∑ t ∈ Icc 1 T, eA t) + (∑ t ∈ Icc 1 T, c₂ t) / (K : ℝ) ∧
      (∀ xStar : E, Integrable (fun ω ↦ ∑ t ∈ Icc 1 T, ⟪xhalf ω t - xStar, uStep ω t⟫) μT ∧
        (∫ ω, (∑ t ∈ Icc 1 T, ⟪xhalf ω t - xStar, uStep ω t⟫) ∂μT) = 0) ∧
      Integrable invStep μT ∧ Integrable (fun ω ↦ invStep ω ^ 2) μT ∧
      1 ≤ (∫ ω, invStep ω ∂μT) ∧
      (∫ ω, invStep ω ^ 2 ∂μT) ≤ 1 + 4 * ∑ t ∈ Icc 1 T, eV t := by
  let P : StepCtx E Ω₀ := ⟨K, proj, X1, η0, A, G⟩
  have hP : P.Valid μ₀ L := ⟨hproj, hfix, hL, hη0.le, hreg⟩
  have hsb := P.sum_bounds (c₁ := c₁) hP hK T c₂ fun t ht h ↦
    hvar t ht (P.midStep (t - 1) h) (hproj_mem _)
  have hinv := P.inv_stepsize_props hP hη0 T
  exact ⟨hsb.1, hsb.2.1, hsb.2.2.1, hsb.2.2.2.1, hsb.2.2.2.2.1, hsb.2.2.2.2.2.1,
    hsb.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.1, hsb.2.2.2.2.2.2.2.2,
    hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1⟩

/-- Expected restricted-gap bound for `projQodaErgodicMidpoint` from a pathwise template upper
bound `R` and martingale-difference noise variance. -/
theorem expected_restrictedGap_projQodaErgodicMidpoint_le {K T : ℕ} {proj : E → E} {X1 : E}
    {η0 L D : ℝ} {A : E → E} {G : ℕ → E → Ω₀ → E} {Xcal : Set E}
    (hproj : LipschitzWith 1 proj) (hfix : proj X1 = X1) (hL : IsLipschitzOperator L A)
    (hη0 : 0 ≤ η0) (hreg : IsRegularStageOracle μ₀ A G) (hK : 1 ≤ K) (hX_ne : Xcal.Nonempty)
    (hmono : IsMonotoneOperator A) (hD_nn : 0 ≤ D) (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D) (hT : 1 ≤ T)
    {R : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℝ}
    (hR_int : Integrable R (runHistoryMeasure (fun _ : ℕ ↦ nodeBatchMeasure μ₀ K) T))
    (hR : ∀ (ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T), ∀ p ∈ Xcal,
      let vhat := projQodaFeedback proj X1 η0 (stageBatchOracle K G) ω
      let xhalf := projOdaMidpointX proj X1 (scaledAvgStepsize η0 vhat)
        (scaledAvgStepsize η0 vhat) vhat
      (∑ t ∈ Icc 1 T, ⟪avgFeedback vhat t, xhalf t - p⟫) ≤ R ω) :
    let ν := fun _ : ℕ ↦ nodeBatchMeasure μ₀ K
    let μT := runHistoryMeasure ν T
    let vhat := fun ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T ↦
      projQodaFeedback proj X1 η0 (stageBatchOracle K G) ω
    let xhalf := fun ω t ↦ projOdaMidpointX proj X1 (scaledAvgStepsize η0 (vhat ω))
      (scaledAvgStepsize η0 (vhat ω)) (vhat ω) t
    let uStep := fun ω t ↦ avgFeedback (vhat ω) t - A (xhalf ω t)
    Integrable (fun ω ↦ restrictedGap A Xcal
      (projQodaErgodicMidpoint proj X1 η0 (stageBatchOracle K G) T ω)) μT ∧
      (∫ ω, restrictedGap A Xcal
          (projQodaErgodicMidpoint proj X1 η0 (stageBatchOracle K G) T ω) ∂μT) ≤
        (1 / (T : ℝ)) * ((∫ ω, R ω ∂μT) + D * sqrt (∑ t ∈ Icc 1 T, ∫ ω, ‖uStep ω t‖ ^ 2 ∂μT)) :=
  StepCtx.expected_gap_le ⟨K, proj, X1, η0, A, G⟩ ⟨hproj, hfix, hL, hη0, hreg⟩
    hK hX_ne hmono hD_nn hD hT hR_int hR

end SampleExecution
end InnerStepOracle

private lemma sm_quantSample_joint {d M : ℕ} {X : Type*} [MeasurableSpace X]
    (S : LayerQuantScheme d M) (q : ℝ) {g : X → EuclideanSpace ℝ (Fin d)}
    {θ : X → CoinSpace d} (hg : StronglyMeasurable g) (hθ : Measurable θ) :
    StronglyMeasurable (fun w : X ↦ quantSample S q (g w) (θ w)) := by
  have hp : Measurable (fun w : X ↦ (w, θ w)) := measurable_id.prodMk hθ
  have hf : (fun w : X ↦ quantSample S q (g w) (θ w)) =
      (fun xθ : X × CoinSpace d ↦ quantSample S q (g xθ.1) xθ.2) ∘ fun w ↦ (w, θ w) := rfl
  rw [hf]
  exact (stronglyMeasurable_quantSample_comp S q hg).comp_measurable hp

/-- Product-measure integrability, unbiasedness, and Fubini variance reduction for
`quantSample S q (stochasticDualVector A U x ω) θ` on `μ.prod (coinMeasure d)`. -/
theorem quantSample_prod_properties {d M : ℕ} (S : LayerQuantScheme d M) {q : ℝ} (hq : 1 ≤ q)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {U : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    (hU_m : StronglyMeasurableNoise U) (x : EuclideanSpace ℝ (Fin d)) (hi : Integrable (U x) μ)
    (hi2 : Integrable (fun ω ↦ ‖U x ω‖ ^ 2) μ) (h0 : (∫ ω, U x ω ∂μ) = 0) :
    let qf := fun ωθ : Ω × CoinSpace d ↦ quantSample S q (stochasticDualVector A U x ωθ.1) ωθ.2
    Integrable (fun ωθ ↦ ‖qf ωθ‖ ^ 2) (μ.prod (coinMeasure d)) ∧
    (∫ ωθ, ‖qf ωθ‖ ^ 2 ∂μ.prod (coinMeasure d)) ≤
      (d : ℝ) ^ 2 * (∫ ω, ‖stochasticDualVector A U x ω‖ ^ 2 ∂μ) ∧
    Integrable (fun ωθ ↦ qf ωθ - A x) (μ.prod (coinMeasure d)) ∧
    (∫ ωθ, (qf ωθ - A x) ∂μ.prod (coinMeasure d)) = 0 ∧
    Integrable (fun ωθ ↦ ‖qf ωθ - A x‖ ^ 2) (μ.prod (coinMeasure d)) ∧
    (∫ ωθ, ‖qf ωθ - A x‖ ^ 2 ∂μ.prod (coinMeasure d)) =
      ∫ ω, (∑ ε : Fin d → Bool, layerQuantProb S q (stochasticDualVector A U x ω).ofLp ε *
        ‖layerQuantEuclidean S q (stochasticDualVector A U x ω) ε - A x‖ ^ 2) ∂μ := by
  intro g; let ν₀ := μ.prod (coinMeasure d); have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hsd_sm : StronglyMeasurable (fun ω : Ω ↦ stochasticDualVector A U x ω) := by
    simp_rw [stochasticDualVector_apply]
    exact stronglyMeasurable_const.add
      (hU_m.comp_state_sample stronglyMeasurable_const measurable_id)
  have hg_sm : StronglyMeasurable g := stronglyMeasurable_quantSample_comp S q hsd_sm
  have hsd2 := int_norm_sq_sdv A x hi hi2
  have hdom := (hsd2.comp_fst (coinMeasure d)).const_mul ((d : ℝ) ^ 2)
  have hg_pt : ∀ ωθ : Ω × CoinSpace d,
      ‖g ωθ‖ ^ 2 ≤ (d : ℝ) ^ 2 * ‖stochasticDualVector A U x ωθ.1‖ ^ 2 := fun ωθ ↦ by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_quantSample_le S hq (stochasticDualVector A U x ωθ.1) ωθ.2) 2
    rwa [mul_pow] at hsq
  have hg2 := hdom.mono' (hg_sm.norm.measurable.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ωθ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hg_pt ωθ)
  have hg2_le : (∫ ωθ, ‖g ωθ‖ ^ 2 ∂ν₀) ≤
      (d : ℝ) ^ 2 * ∫ ω, ‖stochasticDualVector A U x ω‖ ^ 2 ∂μ := by
    refine le_trans (integral_mono hg2 hdom hg_pt) (le_of_eq ?_)
    dsimp only [ν₀]; rw [integral_const_mul, integral_comp_fst_prob μ (coinMeasure d) hsd2]
  have hgsub := smSq_sub ⟨hg_sm, hg2⟩ ⟨stronglyMeasurable_const, integrable_const (‖A x‖ ^ 2)⟩
  have hgsub_i := int_of_smSq hgsub
  refine ⟨hg2, hg2_le, hgsub_i, ?_, hgsub.2, ?_⟩
  · dsimp only [ν₀, g]; rw [integral_prod _ hgsub_i]
    refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans h0
    have hw : Integrable (fun θ ↦ quantSample S q (stochasticDualVector A U x ω) θ)
        (coinMeasure d) := (integrable_const ((d : ℝ) * ‖stochasticDualVector A U x ω‖)).mono'
      (sm_quantSample_joint S q stronglyMeasurable_const measurable_id).aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ norm_quantSample_le S hq _ θ)
    rw [integral_sub hw (integrable_const (A x)), expected_quantSample S hq_pos _, integral_const,
      probReal_univ, one_smul, stochasticDualVector_sub_operator]
  · dsimp only [ν₀, g]; rw [integral_prod _ hgsub.2]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      simpa only [smul_eq_mul] using integral_coinMeasure_quantSample S hq_pos
        (stochasticDualVector A U x ω) (fun w ↦ ‖w - A x‖ ^ 2))

/-- Stagewise regularity of the layer-wise quantized stochastic dual-vector oracle on
`μ.prod (coinMeasure d)`. -/
theorem isRegularStageOracle_quantized {d M : ℕ} (S : ℕ → LayerQuantScheme d M) {q : ℝ}
    (hq : 1 ≤ q) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)} {L c₁ c₂ : ℝ}
    (hL : IsLipschitzOperator L A) (hU_m : StronglyMeasurableNoise U) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hU : ∀ x, Integrable (U x) μ ∧ (∫ ω, U x ω ∂μ) = 0 ∧ Integrable (fun ω ↦ ‖U x ω‖ ^ 2) μ ∧
      (∫ ω, ‖stochasticDualVector A U x ω‖ ^ 2 ∂μ) ≤ c₁ * ‖A x‖ ^ 2 + c₂) :
    IsRegularStageOracle (μ.prod (coinMeasure d)) A (fun s x (ωθ : Ω × CoinSpace d) ↦
      quantSample (S s) q (stochasticDualVector A U x ωθ.1) ωθ.2) := by
  refine ⟨fun s {X} _ {x z} hx hz ↦ ?_, fun s ↦ ⟨(d : ℝ) ^ 2 * c₁, (d : ℝ) ^ 2 * c₂,
      mul_nonneg (sq_nonneg _) hc₁, mul_nonneg (sq_nonneg _) hc₂, fun x ↦ ?_⟩, fun s x ↦ ?_⟩
  · refine sm_quantSample_joint (S s) q ?_ (measurable_snd.comp hz)
    simp_rw [stochasticDualVector_apply]; exact (hL.continuous.comp_stronglyMeasurable hx).add
      (hU_m.comp_state_sample hx (measurable_fst.comp hz))
  · have hp := quantSample_prod_properties (S s) hq A hU_m x (hU x).1 (hU x).2.2.1 (hU x).2.1
    exact ⟨hp.1, le_trans hp.2.1 (by nlinarith [(hU x).2.2.2, sq_nonneg (d : ℝ)])⟩
  · have hp := quantSample_prod_properties (S s) hq A hU_m x (hU x).1 (hU x).2.2.1 (hU x).2.1
    exact ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩

end StepOracleProperties
end SequentialExecution
end StochasticQODAExecution

end Papers.arxiv_2505_14371
