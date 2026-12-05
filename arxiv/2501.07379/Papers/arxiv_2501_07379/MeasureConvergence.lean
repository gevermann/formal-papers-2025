module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Hong Duong, Fabian Spill, Blaine van
   Rensburg, "Eco-evolutionary dynamics of a trait-structured predator-prey model",
   arXiv:2501.07379, https://arxiv.org/abs/2501.07379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.CompactOpen
public import Papers.arxiv_2501_07379.GaussianWasserstein

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

/-!
# Continuity and Compact-Open Weak Convergence in `C((0, ∞), FiniteMeasure ℝ)`

This module formalizes the finite-measure solution curves on `(0, ∞)` and proves their convergence
in the compact-open weak topology `C((0, ∞), FiniteMeasure ℝ)` toward monomorphic Dirac curves
`t ↦ ρ(t) δ_{Z₀(t)}` under locally uniform convergence of total population size and `W₁` trait
concentration for `arXiv:2501.07379` (*Eco-evolutionary dynamics of trait-structured, sexually
reproducing interacting populations with time-dependent birth and mortality rates*, by Manh Hong
Duong, Fabian Spill, and Blaine van Rensburg). All proofs hold under standard Lean axioms.

## Main definitions and results

* `popFiniteMeasure`, `popMeasureCurve`, `limitingPopMeasureCurve`: finite-measure and continuous
  curve wrappers on `(0, ∞)` for trait-structured solutions and their monomorphic limits.
* `continuous_popFiniteMeasure_of_isSingleSpeciesSolution`: continuity of `popFiniteMeasure` on
  `(0, ∞)` for any `IsSingleSpeciesSolution`.
* `tendsto_continuousMap_finiteMeasure_of_forall_tendstoUniformlyOn`: criterion for convergence in
  `C(Y, FiniteMeasure ℝ)` via compact-uniform convergence against bounded continuous nonnegative
  test functions.
* `tendsto_popMeasureCurve_compactOpen`, `tendsto_popMeasureCurve_compactOpen_of_wasserstein`:
  compact-open weak convergence to `t ↦ ρ(t) δ_{Z₀(t)}` from locally uniform mass convergence and
  first absolute central moment / `W₁` concentration.
-/

public section

namespace Papers.arxiv_2501_07379

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal MeasureTheory BoundedContinuousFunction

private theorem edist_real_eq_ofReal_abs (x y : ℝ) :
    edist x y = ENNReal.ofReal |x - y| := by
  rw [edist_dist, Real.dist_eq]

private theorem bcf_coe_le_nndist_zero (φ : ℝ →ᵇ ℝ≥0) (x : ℝ) :
    (φ x : ℝ) ≤ (nndist φ 0 : ℝ) := by
  have h1 : dist (φ x) (0 : ℝ≥0) ≤ dist φ 0 :=
    BoundedContinuousFunction.dist_coe_le_dist (f := φ) (g := 0) x
  have h2 : dist (φ x) (0 : ℝ≥0) = (φ x : ℝ) := by
    rw [dist_nndist, NNReal.nndist_zero_eq_val']
  have h3 : dist φ 0 = (nndist φ 0 : ℝ) := dist_nndist φ 0
  linarith

/-- Population finite measure at time `t > 0` for a nonnegative integrable solution `n`. -/
noncomputable def popFiniteMeasure (n : ℝ → ℝ → ℝ)
    (hint : ∀ t > 0, Integrable (fun x ↦ n x t))
    (t : Set.Ioi (0 : ℝ)) : MeasureTheory.FiniteMeasure ℝ :=
  ⟨popMeasure n t.1, by
    rw [popMeasure_apply, densityMeasure_apply]
    refine isFiniteMeasure_withDensity
      (ne_of_lt ((hint t.1 t.2).hasFiniteIntegral.trans_le' ?_))
    exact lintegral_mono fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)⟩

/-- Unapplied definitional equality for `popFiniteMeasure`. -/
theorem popFiniteMeasure_def (n : ℝ → ℝ → ℝ)
    (hint : ∀ t > 0, Integrable (fun x ↦ n x t)) :
    popFiniteMeasure n hint = fun t ↦
      ⟨popMeasure n t.1, by
        rw [popMeasure_apply, densityMeasure_apply]
        refine isFiniteMeasure_withDensity
          (ne_of_lt ((hint t.1 t.2).hasFiniteIntegral.trans_le' ?_))
        exact lintegral_mono fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)⟩ := by
  rfl

/-- Pointwise evaluation of `popFiniteMeasure`. -/
theorem popFiniteMeasure_apply (n : ℝ → ℝ → ℝ)
    (hint : ∀ t > 0, Integrable (fun x ↦ n x t)) (t : Set.Ioi (0 : ℝ)) :
    popFiniteMeasure n hint t =
      ⟨popMeasure n t.1, by
        rw [popMeasure_apply, densityMeasure_apply]
        refine isFiniteMeasure_withDensity
          (ne_of_lt ((hint t.1 t.2).hasFiniteIntegral.trans_le' ?_))
        exact lintegral_mono fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)⟩ := by
  rfl

/-- Coercing `popFiniteMeasure` to `Measure ℝ` yields `popMeasure n t`. -/
theorem popFiniteMeasure_toMeasure (n : ℝ → ℝ → ℝ)
    (hint : ∀ t > 0, Integrable (fun x ↦ n x t)) (t : Set.Ioi (0 : ℝ)) :
    (popFiniteMeasure n hint t : Measure ℝ) = popMeasure n t.1 := by
  rfl

/-- Real value of `testAgainstNN` for `popFiniteMeasure` equals `∫ x, (φ x : ℝ) * n x t`. -/
theorem toReal_testAgainstNN_popFiniteMeasure {n : ℝ → ℝ → ℝ}
    (hnn : ∀ x, ∀ t > 0, 0 ≤ n x t) (hint : ∀ t > 0, Integrable (fun x ↦ n x t))
    (t : Set.Ioi (0 : ℝ)) (φ : ℝ →ᵇ ℝ≥0) :
    ((popFiniteMeasure n hint t).testAgainstNN φ : ℝ) = ∫ x, (φ x : ℝ) * n x t.1 := by
  have hprod_int : Integrable (fun x ↦ (φ x : ℝ) * n x t.1) := by
    refine ((hint t.1 t.2).const_mul (nndist φ 0 : ℝ)).mono'
      ((NNReal.continuous_coe.comp φ.continuous).aestronglyMeasurable.mul
        (hint t.1 t.2).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (hnn x t.1 t.2))]
    exact mul_le_mul_of_nonneg_right (bcf_coe_le_nndist_zero φ x) (hnn x t.1 t.2)
  have hcoe :
      (((popFiniteMeasure n hint t).testAgainstNN φ : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (∫ x, (φ x : ℝ) * n x t.1) := by
    have hdens_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (n x t.1)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hint t.1 t.2).aemeasurable
    have hφ_aem : AEMeasurable (fun x ↦ ((φ x : ℝ≥0) : ℝ≥0∞)) volume :=
      (ENNReal.continuous_coe.comp φ.continuous).measurable.aemeasurable
    rw [FiniteMeasure.testAgainstNN_coe_eq, popFiniteMeasure_toMeasure, popMeasure_apply,
      densityMeasure_apply, lintegral_withDensity_eq_lintegral_mul₀ hdens_aem hφ_aem,
      ofReal_integral_eq_lintegral_ofReal hprod_int
        (Eventually.of_forall fun x ↦ mul_nonneg (NNReal.coe_nonneg _) (hnn x t.1 t.2))]
    refine lintegral_congr fun x ↦ ?_
    rw [Pi.mul_apply, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      mul_comm]
  have hres := congrArg ENNReal.toReal hcoe
  rw [ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦
      mul_nonneg (NNReal.coe_nonneg _) (hnn x t.1 t.2))] at hres
  exact hres

/-- Real value of `testAgainstNN` for `limitingPopFiniteMeasure` equals `ρ t * φ (Z₀ t)`. -/
theorem toReal_testAgainstNN_limitingPopFiniteMeasure {ρ Z₀ : ℝ → ℝ}
    (hρ : ∀ t > 0, 0 ≤ ρ t) (t : Set.Ioi (0 : ℝ)) (φ : ℝ →ᵇ ℝ≥0) :
    ((limitingPopFiniteMeasure ρ Z₀ hρ t).testAgainstNN φ : ℝ) = ρ t.1 * (φ (Z₀ t.1) : ℝ) := by
  have hcoe :
      (((limitingPopFiniteMeasure ρ Z₀ hρ t).testAgainstNN φ : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (ρ t.1 * (φ (Z₀ t.1) : ℝ)) := by
    have hφ_meas : Measurable (fun x : ℝ ↦ ((φ x : ℝ≥0) : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.comp φ.continuous).measurable
    rw [FiniteMeasure.testAgainstNN_coe_eq, limitingPopFiniteMeasure_toMeasure,
      lintegral_smul_measure, lintegral_dirac' (Z₀ t.1) hφ_meas,
      smul_eq_mul, ENNReal.ofReal_mul (hρ t.1 t.2), ENNReal.ofReal_coe_nnreal]
  have hres := congrArg ENNReal.toReal hcoe
  rw [ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (mul_nonneg (hρ t.1 t.2) (NNReal.coe_nonneg _))] at hres
  exact hres

/-- Continuity of `t ↦ popFiniteMeasure n _ t` on `(0, ∞)` for any single-species solution `n`. -/
theorem continuous_popFiniteMeasure_of_isSingleSpeciesSolution
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) :
    Continuous (popFiniteMeasure n (fun _ ht ↦ hsol.integrable ht.le)) := by
  rcases isSingleSpeciesSolution_iff.mp hsol with
    ⟨_, hnn, _, hcont_x, hcont_joint, _, ⟨β, hβ, htail⟩, _⟩
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, FiniteMeasure.tendsto_iff_forall_testAgainstNN_tendsto]
  intro φ
  have hreal :
      Tendsto (fun t : Set.Ioi (0 : ℝ) ↦
          ((popFiniteMeasure n (fun _ hs ↦ hsol.integrable hs.le) t).testAgainstNN φ : ℝ))
        (𝓝 t₀)
        (𝓝 ((popFiniteMeasure n (fun _ hs ↦ hsol.integrable hs.le) t₀).testAgainstNN φ : ℝ)) := by
    simp_rw [toReal_testAgainstNN_popFiniteMeasure (fun x t ht ↦ hnn x t ht.le)]
    obtain ⟨C, _, hbound⟩ := htail (t₀.1 + 1) (by linarith [t₀.2.le])
    have hnbhd : ∀ᶠ t : Set.Ioi (0 : ℝ) in 𝓝 t₀, t.1 ≤ t₀.1 + 1 := by
      have hopen : IsOpen {t : Set.Ioi (0 : ℝ) | t.1 < t₀.1 + 1} :=
        isOpen_lt continuous_subtype_val continuous_const
      have hmem : t₀ ∈ {t : Set.Ioi (0 : ℝ) | t.1 < t₀.1 + 1} := by
        change t₀.1 < t₀.1 + 1
        linarith
      exact Filter.mem_of_superset (hopen.mem_nhds hmem) fun t (ht : t.1 < t₀.1 + 1) ↦ ht.le
    refine continuousAt_of_dominated
      (bound := fun x : ℝ ↦ (nndist φ 0 : ℝ) * (C * Real.exp (-β * |x|))) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun t ↦ ?_
      exact ((NNReal.continuous_coe.comp φ.continuous).mul
        (hcont_x t.1 t.2.le)).aestronglyMeasurable
    · refine hnbhd.mono fun t ht ↦ Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (hnn x t.1 t.2.le))]
      exact mul_le_mul (bcf_coe_le_nndist_zero φ x) (hbound t.1 ⟨t.2.le, ht⟩ x)
        (hnn x t.1 t.2.le) (NNReal.coe_nonneg _)
    · have hexp : Integrable (fun x : ℝ ↦ Real.exp (-β * |x|)) := by
        simpa [neg_mul] using TauCeti.integrable_exp_neg_mul_abs hβ
      exact (hexp.const_mul C).const_mul (nndist φ 0 : ℝ)
    · refine Eventually.of_forall fun x ↦ ?_
      have hcont_t : Continuous (fun t : Set.Ioi (0 : ℝ) ↦ n x t.1) :=
        hcont_joint.comp_continuous (continuous_const.prodMk continuous_subtype_val)
          fun t ↦ ⟨Set.mem_univ x, t.2.le⟩
      exact (continuous_const.mul hcont_t).continuousAt
  exact NNReal.isEmbedding_coe.isInducing.tendsto_nhds_iff.mpr hreal

/-- Bundled continuous curve `C((0, ∞), FiniteMeasure ℝ)` for a single-species solution `n`. -/
noncomputable def popMeasureCurve
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) :
    C(Set.Ioi (0 : ℝ), MeasureTheory.FiniteMeasure ℝ) :=
  ⟨popFiniteMeasure n (fun _ ht ↦ hsol.integrable ht.le),
    continuous_popFiniteMeasure_of_isSingleSpeciesSolution hsol⟩

/-- Definitional equality for `popMeasureCurve`. -/
theorem popMeasureCurve_def
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) :
    popMeasureCurve hsol =
      ⟨popFiniteMeasure n (fun _ ht ↦ hsol.integrable ht.le),
        continuous_popFiniteMeasure_of_isSingleSpeciesSolution hsol⟩ := by
  rfl

/-- Pointwise evaluation of `popMeasureCurve`. -/
@[simp]
theorem popMeasureCurve_apply
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) (t : Set.Ioi (0 : ℝ)) :
    popMeasureCurve hsol t = popFiniteMeasure n (fun _ ht ↦ hsol.integrable ht.le) t := by
  rfl

/-- Coercing `popMeasureCurve` at `t` to `Measure ℝ` yields `popMeasure n t`. -/
theorem popMeasureCurve_toMeasure
    {ε κ : ℝ} {r : ℝ → ℝ} {mTilde : ℝ → ℝ → ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsSingleSpeciesSolution ε κ r mTilde n₀ n) (t : Set.Ioi (0 : ℝ)) :
    (popMeasureCurve hsol t : Measure ℝ) = popMeasure n t.1 := by
  rfl

/-- Bundled continuous limiting curve `t ↦ ρ(t) δ_{Z₀(t)}` in `C((0, ∞), FiniteMeasure ℝ)`. -/
noncomputable def limitingPopMeasureCurve {ρ Z₀ : ℝ → ℝ}
    (hρ : ∀ t > 0, 0 ≤ ρ t) (hρ_cont : ContinuousOn ρ (Set.Ioi 0))
    (hZ_cont : ContinuousOn Z₀ (Set.Ioi 0)) :
    C(Set.Ioi (0 : ℝ), MeasureTheory.FiniteMeasure ℝ) :=
  ⟨limitingPopFiniteMeasure ρ Z₀ hρ, continuous_limitingPopFiniteMeasure hρ hρ_cont hZ_cont⟩

/-- Definitional equality for `limitingPopMeasureCurve`. -/
theorem limitingPopMeasureCurve_def {ρ Z₀ : ℝ → ℝ}
    (hρ : ∀ t > 0, 0 ≤ ρ t) (hρ_cont : ContinuousOn ρ (Set.Ioi 0))
    (hZ_cont : ContinuousOn Z₀ (Set.Ioi 0)) :
    limitingPopMeasureCurve hρ hρ_cont hZ_cont =
      ⟨limitingPopFiniteMeasure ρ Z₀ hρ,
        continuous_limitingPopFiniteMeasure hρ hρ_cont hZ_cont⟩ := by
  rfl

/-- Pointwise evaluation of `limitingPopMeasureCurve`. -/
theorem limitingPopMeasureCurve_apply {ρ Z₀ : ℝ → ℝ}
    (hρ : ∀ t > 0, 0 ≤ ρ t) (hρ_cont : ContinuousOn ρ (Set.Ioi 0))
    (hZ_cont : ContinuousOn Z₀ (Set.Ioi 0)) (t : Set.Ioi (0 : ℝ)) :
    limitingPopMeasureCurve hρ hρ_cont hZ_cont t = limitingPopFiniteMeasure ρ Z₀ hρ t := by
  rfl

/-- Characterization of convergence in the compact-open topology on `C(Y, FiniteMeasure ℝ)`:
a net of continuous finite-measure curves `F a` converges to `G` in `C(Y, FiniteMeasure ℝ)`
whenever `t ↦ (F a t).testAgainstNN φ` converges uniformly on every compact `K ⊆ Y` for every
`φ : ℝ →ᵇ ℝ≥0`. -/
theorem tendsto_continuousMap_finiteMeasure_of_forall_tendstoUniformlyOn
    {α Y : Type*} [TopologicalSpace Y] {l : Filter α}
    {F : α → C(Y, MeasureTheory.FiniteMeasure ℝ)} {G : C(Y, MeasureTheory.FiniteMeasure ℝ)}
    (h : ∀ (φ : ℝ →ᵇ ℝ≥0) (K : Set Y), IsCompact K →
      TendstoUniformlyOn (fun a (t : Y) ↦ ((F a t).testAgainstNN φ : ℝ))
        (fun t : Y ↦ ((G t).testAgainstNN φ : ℝ)) l K) :
    Tendsto F l (𝓝 G) := by
  let embFun : MeasureTheory.FiniteMeasure ℝ → ((ℝ →ᵇ ℝ≥0) → ℝ) :=
    fun μ φ ↦ (μ.testAgainstNN φ : ℝ)
  have hemb_ind : Topology.IsInducing embFun := by
    have h1 : Topology.IsInducing (FiniteMeasure.toWeakDualBCNN (Ω := ℝ)) := ⟨rfl⟩
    have h2 : Topology.IsInducing
        (fun (ψ : WeakDual ℝ≥0 (ℝ →ᵇ ℝ≥0)) (φ : ℝ →ᵇ ℝ≥0) ↦ ψ φ) :=
      (WeakBilin.isEmbedding (B := topDualPairing ℝ≥0 (ℝ →ᵇ ℝ≥0))
        (fun x y hxy ↦ by
          apply ContinuousLinearMap.ext
          intro φ
          exact DFunLike.congr_fun hxy φ)).isInducing
    have h3 : Topology.IsInducing
        (Pi.map fun (_ : ℝ →ᵇ ℝ≥0) ↦ (NNReal.toReal : ℝ≥0 → ℝ)) :=
      Topology.IsInducing.piMap (fun _ ↦ NNReal.isEmbedding_coe.isInducing)
    exact h3.comp (h2.comp h1)
  let embCM : C(MeasureTheory.FiniteMeasure ℝ, (ℝ →ᵇ ℝ≥0) → ℝ) :=
    ⟨embFun, hemb_ind.continuous⟩
  have hpost_ind : Topology.IsInducing
      (embCM.comp : C(Y, MeasureTheory.FiniteMeasure ℝ) → C(Y, (ℝ →ᵇ ℝ≥0) → ℝ)) :=
    ContinuousMap.isInducing_postcomp embCM hemb_ind
  rw [hpost_ind.tendsto_nhds_iff, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  rw [tendstoUniformlyOn_iff_tendsto, Pi.uniformity, tendsto_iInf]
  intro φ
  rw [tendsto_comap_iff]
  exact tendstoUniformlyOn_iff_tendsto.mp (h φ K hK)

/-- **Compact-open weak convergence in `C((0, ∞), FiniteMeasure ℝ)`**:
suppose a family of continuous curves `popCurve ε : C((0, ∞), FiniteMeasure ℝ)` represents
`popMeasure (n ε)` with nonnegative integrable densities `n ε (·, t)` and positive mass
`popSize (n ε) t > 0` for `t > 0`, while `ρ, Z₀` are continuous on `(0, ∞)` with `0 ≤ ρ`.
If on every compact `K ⊆ (0, ∞)` both `popSize (n ε) → ρ` and
`∫ x, |x - Z₀ t| * traitDist (n ε) x t → 0` uniformly as `ε → 0⁺`, then
`popCurve ε → limitingPopMeasureCurve hρ hρ_cont hZ_cont` in `C((0, ∞), FiniteMeasure ℝ)`. -/
theorem tendsto_popMeasureCurve_compactOpen
    {n : ℝ → ℝ → ℝ → ℝ}
    {popCurve : ℝ → C(Set.Ioi (0 : ℝ), MeasureTheory.FiniteMeasure ℝ)}
    (hcurve : ∀ ε > 0, ∀ t : Set.Ioi (0 : ℝ), (popCurve ε t : Measure ℝ) = popMeasure (n ε) t.1)
    (hnn : ∀ ε > 0, ∀ x, ∀ t > 0, 0 ≤ n ε x t)
    (hint : ∀ ε > 0, ∀ t > 0, Integrable (fun x ↦ n ε x t))
    (hpos : ∀ ε > 0, ∀ t > 0, 0 < popSize (n ε) t)
    (habs_int : ∀ ε > 0, ∀ t > 0, Integrable (fun x ↦ |x| * n ε x t))
    {ρ Z₀ : ℝ → ℝ} (hρ : ∀ t > 0, 0 ≤ ρ t)
    (hρ_cont : ContinuousOn ρ (Set.Ioi 0)) (hZ_cont : ContinuousOn Z₀ (Set.Ioi 0))
    (hρ_unif : ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi (0 : ℝ) →
      TendstoUniformlyOn (fun ε t ↦ popSize (n ε) t) ρ (𝓝[>] (0 : ℝ)) K)
    (hW1_unif : ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi (0 : ℝ) →
      TendstoUniformlyOn (fun ε t ↦ ∫ x, |x - Z₀ t| * traitDist (n ε) x t)
        (fun _ ↦ 0) (𝓝[>] (0 : ℝ)) K) :
    Tendsto popCurve (𝓝[>] (0 : ℝ))
      (𝓝 (limitingPopMeasureCurve hρ hρ_cont hZ_cont)) := by
  refine tendsto_continuousMap_finiteMeasure_of_forall_tendstoUniformlyOn fun φ K hK ↦ ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  let Kℝ : Set ℝ := Subtype.val '' K
  have hKℝ_comp : IsCompact Kℝ := hK.image continuous_subtype_val
  have hKℝ_sub : Kℝ ⊆ Set.Ioi (0 : ℝ) := by
    rintro _ ⟨t, _, rfl⟩
    exact t.2
  let Mφ : ℝ := (nndist φ 0 : ℝ)
  have hMφ_nn : 0 ≤ Mφ := NNReal.coe_nonneg _
  have hφ_le : ∀ x, (φ x : ℝ) ≤ Mφ := bcf_coe_le_nndist_zero φ
  have hρ_bdd : ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Kℝ, ρ t ≤ B := by
    rcases Kℝ.eq_empty_or_nonempty with hEmpty | hNe
    · exact ⟨1, one_pos, fun t ht ↦ by simp [hEmpty] at ht⟩
    · obtain ⟨tMax, _, htMax⟩ := hKℝ_comp.exists_isMaxOn hNe (hρ_cont.mono hKℝ_sub)
      exact ⟨max (ρ tMax) 0 + 1, by positivity, fun t ht ↦
        (htMax ht).trans ((le_max_left _ _).trans (by linarith))⟩
  obtain ⟨B, hB_pos, hρ_le_B⟩ := hρ_bdd
  have hZK_comp : IsCompact (Z₀ '' Kℝ) := hKℝ_comp.image_of_continuousOn (hZ_cont.mono hKℝ_sub)
  obtain ⟨r₀, hr₀_pos, hthick_comp⟩ := hZK_comp.exists_isCompact_cthickening
  have hφ_ucont :
      UniformContinuousOn (fun x : ℝ ↦ (φ x : ℝ)) (Metric.cthickening r₀ (Z₀ '' Kℝ)) :=
    hthick_comp.uniformContinuousOn_of_continuous
      (NNReal.continuous_coe.comp φ.continuous).continuousOn
  rw [Metric.uniformContinuousOn_iff] at hφ_ucont
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hφ_ucont (δ / (4 * (B + 1))) (by positivity)
  set r : ℝ := min (r₀ / 2) (r₁ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) (half_pos hr₁_pos)
  have hr_lt_r₀ : r ≤ r₀ := (min_le_left _ _).trans (by linarith)
  have hr_lt_r₁ : r < r₁ := (min_le_right _ _).trans_lt (half_lt_self hr₁_pos)
  have hmass_tol : 0 < min 1 (δ / (4 * (Mφ + 1))) := lt_min one_pos (by positivity)
  have hmom_tol : 0 < r * δ / (4 * (B + 1) * (Mφ + 1)) := by positivity
  have hev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hev_ρ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ t ∈ Kℝ, |ρ t - popSize (n ε) t| < min 1 (δ / (4 * (Mφ + 1))) := by
    have h1 := Metric.tendstoUniformlyOn_iff.mp (hρ_unif Kℝ hKℝ_comp hKℝ_sub) _ hmass_tol
    simpa [Real.dist_eq] using h1
  have hev_mom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Kℝ,
      |∫ x, |x - Z₀ t| * traitDist (n ε) x t| < r * δ / (4 * (B + 1) * (Mφ + 1)) := by
    have h1 := Metric.tendstoUniformlyOn_iff.mp (hW1_unif Kℝ hKℝ_comp hKℝ_sub) _ hmom_tol
    refine h1.mono fun ε hε t ht ↦ ?_
    have ht1 := hε t ht
    rw [Real.dist_eq, zero_sub, abs_neg] at ht1
    exact ht1
  filter_upwards [hev_pos, hev_ρ, hev_mom] with ε hε hρ_close hmom_close t htK
  have htKℝ : t.1 ∈ Kℝ := ⟨t, htK, rfl⟩
  have hpop_eq : popCurve ε t = popFiniteMeasure (n ε) (hint ε hε) t := by
    apply FiniteMeasure.eq_of_forall_toMeasure_apply_eq
    intro s _
    rw [hcurve ε hε t, popFiniteMeasure_toMeasure]
  rw [hpop_eq, limitingPopMeasureCurve_apply,
    toReal_testAgainstNN_popFiniteMeasure (hnn ε hε) (hint ε hε) t φ,
    toReal_testAgainstNN_limitingPopFiniteMeasure hρ t φ, Real.dist_eq]
  have hρ_diff := hρ_close t.1 htKℝ
  have hρ_diff_1 : |ρ t.1 - popSize (n ε) t.1| < 1 := lt_of_lt_of_le hρ_diff (min_le_left _ _)
  have hρ_diff_δ : |ρ t.1 - popSize (n ε) t.1| < δ / (4 * (Mφ + 1)) :=
    lt_of_lt_of_le hρ_diff (min_le_right _ _)
  have hpop_le : popSize (n ε) t.1 ≤ B + 1 := by
    have h1 : popSize (n ε) t.1 - ρ t.1 ≤ |ρ t.1 - popSize (n ε) t.1| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith [hρ_le_B t.1 htKℝ]
  have hφn_int : Integrable (fun x ↦ (φ x : ℝ) * n ε x t.1) := by
    refine ((hint ε hε t.1 t.2).const_mul Mφ).mono'
      ((NNReal.continuous_coe.comp φ.continuous).aestronglyMeasurable.mul
        (hint ε hε t.1 t.2).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (hnn ε hε x t.1 t.2))]
    exact mul_le_mul_of_nonneg_right (hφ_le x) (hnn ε hε x t.1 t.2)
  have hcn_int : Integrable (fun x ↦ (φ (Z₀ t.1) : ℝ) * n ε x t.1) :=
    (hint ε hε t.1 t.2).const_mul _
  have habs_shift_int : Integrable (fun x ↦ |x - Z₀ t.1| * n ε x t.1) := by
    have hdom_shift : Integrable (fun x ↦ |x| * n ε x t.1 + |Z₀ t.1| * n ε x t.1) :=
      (habs_int ε hε t.1 t.2).add ((hint ε hε t.1 t.2).const_mul |Z₀ t.1|)
    refine hdom_shift.mono'
      ((continuous_abs.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
        (hint ε hε t.1 t.2).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hnn ε hε x t.1 t.2))]
    have htri : |x - Z₀ t.1| ≤ |x| + |Z₀ t.1| := by
      simpa [sub_eq_add_neg] using abs_add_le x (-Z₀ t.1)
    have h1 := mul_le_mul_of_nonneg_right htri (hnn ε hε x t.1 t.2)
    linarith
  have hdecomp :
      ρ t.1 * (φ (Z₀ t.1) : ℝ) - ∫ x, (φ x : ℝ) * n ε x t.1 =
        (ρ t.1 - popSize (n ε) t.1) * (φ (Z₀ t.1) : ℝ) +
          ∫ x, ((φ (Z₀ t.1) : ℝ) - (φ x : ℝ)) * n ε x t.1 := by
    have hsub :
        ∫ x, ((φ (Z₀ t.1) : ℝ) - (φ x : ℝ)) * n ε x t.1 =
          (φ (Z₀ t.1) : ℝ) * popSize (n ε) t.1 - ∫ x, (φ x : ℝ) * n ε x t.1 := by
      have heq : (fun x ↦ ((φ (Z₀ t.1) : ℝ) - (φ x : ℝ)) * n ε x t.1) =
          fun x ↦ (φ (Z₀ t.1) : ℝ) * n ε x t.1 - (φ x : ℝ) * n ε x t.1 := by
        ext x; ring
      rw [heq, integral_sub hcn_int hφn_int, integral_const_mul, ← popSize_apply]
    rw [hsub]
    ring
  rw [hdecomp]
  have hterm1 : |(ρ t.1 - popSize (n ε) t.1) * (φ (Z₀ t.1) : ℝ)| < δ / 4 := by
    rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
    calc
      |ρ t.1 - popSize (n ε) t.1| * (φ (Z₀ t.1) : ℝ)
          ≤ |ρ t.1 - popSize (n ε) t.1| * (Mφ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [hφ_le (Z₀ t.1)]) (abs_nonneg _)
      _ < (δ / (4 * (Mφ + 1))) * (Mφ + 1) :=
        mul_lt_mul_of_pos_right hρ_diff_δ (by positivity)
      _ = δ / 4 := by field_simp [show Mφ + 1 ≠ 0 by positivity]
  have hpt_bound :
      ∀ x, |((φ (Z₀ t.1) : ℝ) - (φ x : ℝ)) * n ε x t.1| ≤
        (δ / (4 * (B + 1))) * n ε x t.1 + (Mφ / r) * (|x - Z₀ t.1| * n ε x t.1) := by
    intro x
    rw [abs_mul, abs_of_nonneg (hnn ε hε x t.1 t.2)]
    by_cases hclose : |x - Z₀ t.1| ≤ r
    · have hx_thick : x ∈ Metric.cthickening r₀ (Z₀ '' Kℝ) := by
        refine Metric.mem_cthickening_of_dist_le x (Z₀ t.1) r₀ (Z₀ '' Kℝ) ⟨t.1, htKℝ, rfl⟩ ?_
        simpa [Real.dist_eq] using hclose.trans hr_lt_r₀
      have hZ_thick : Z₀ t.1 ∈ Metric.cthickening r₀ (Z₀ '' Kℝ) :=
        Metric.self_subset_cthickening (Z₀ '' Kℝ) ⟨t.1, htKℝ, rfl⟩
      have hdist_r₁ : dist (Z₀ t.1) x < r₁ := by
        rw [Real.dist_eq, abs_sub_comm]
        exact hclose.trans_lt hr_lt_r₁
      have hφ_close : |(φ (Z₀ t.1) : ℝ) - (φ x : ℝ)| < δ / (4 * (B + 1)) := by
        simpa [Real.dist_eq] using hr₁ (Z₀ t.1) hZ_thick x hx_thick hdist_r₁
      have hnn_extra : 0 ≤ (Mφ / r) * (|x - Z₀ t.1| * n ε x t.1) :=
        mul_nonneg (div_nonneg hMφ_nn hr_pos.le) (mul_nonneg (abs_nonneg _) (hnn ε hε x t.1 t.2))
      linarith [mul_le_mul_of_nonneg_right hφ_close.le (hnn ε hε x t.1 t.2)]
    · push Not at hclose
      have hdiff_le : |(φ (Z₀ t.1) : ℝ) - (φ x : ℝ)| ≤ Mφ := by
        rw [abs_le]
        constructor <;> linarith [NNReal.coe_nonneg (φ (Z₀ t.1)), NNReal.coe_nonneg (φ x),
          hφ_le (Z₀ t.1), hφ_le x]
      have h1 : 1 ≤ |x - Z₀ t.1| / r := (one_le_div hr_pos).mpr hclose.le
      have h2 : |(φ (Z₀ t.1) : ℝ) - (φ x : ℝ)| ≤ (Mφ / r) * |x - Z₀ t.1| := by
        calc
          |(φ (Z₀ t.1) : ℝ) - (φ x : ℝ)| ≤ Mφ * 1 := by linarith
          _ ≤ Mφ * (|x - Z₀ t.1| / r) := mul_le_mul_of_nonneg_left h1 hMφ_nn
          _ = (Mφ / r) * |x - Z₀ t.1| := by ring
      have hnn_first : 0 ≤ (δ / (4 * (B + 1))) * n ε x t.1 :=
        mul_nonneg (by positivity) (hnn ε hε x t.1 t.2)
      have hmul := mul_le_mul_of_nonneg_right h2 (hnn ε hε x t.1 t.2)
      linarith
  have hterm2 : |∫ x, ((φ (Z₀ t.1) : ℝ) - (φ x : ℝ)) * n ε x t.1| ≤ δ / 2 := by
    have hdiff_int : Integrable (fun x ↦ ((φ (Z₀ t.1) : ℝ) - (φ x : ℝ)) * n ε x t.1) := by
      have heq : (fun x ↦ ((φ (Z₀ t.1) : ℝ) - (φ x : ℝ)) * n ε x t.1) =
          fun x ↦ (φ (Z₀ t.1) : ℝ) * n ε x t.1 - (φ x : ℝ) * n ε x t.1 := by
        ext x; ring
      rw [heq]
      exact hcn_int.sub hφn_int
    have hdom_int : Integrable (fun x ↦ (δ / (4 * (B + 1))) * n ε x t.1 +
        (Mφ / r) * (|x - Z₀ t.1| * n ε x t.1)) :=
      ((hint ε hε t.1 t.2).const_mul _).add (habs_shift_int.const_mul _)
    have hstep1 :
        |∫ x, ((φ (Z₀ t.1) : ℝ) - (φ x : ℝ)) * n ε x t.1| ≤
          (δ / (4 * (B + 1))) * popSize (n ε) t.1 +
            (Mφ / r) * (popSize (n ε) t.1 * ∫ x, |x - Z₀ t.1| * traitDist (n ε) x t.1) := by
      have hscale :
          ∫ x, |x - Z₀ t.1| * n ε x t.1 =
            popSize (n ε) t.1 * ∫ x, |x - Z₀ t.1| * traitDist (n ε) x t.1 := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [traitDist_apply]
        have hpos_ne : popSize (n ε) t.1 ≠ 0 := (hpos ε hε t.1 t.2).ne'
        field_simp [hpos_ne]
      calc
        |∫ x, ((φ (Z₀ t.1) : ℝ) - (φ x : ℝ)) * n ε x t.1|
            ≤ ∫ x, |((φ (Z₀ t.1) : ℝ) - (φ x : ℝ)) * n ε x t.1| := abs_integral_le_integral_abs
        _ ≤ ∫ x, ((δ / (4 * (B + 1))) * n ε x t.1 +
              (Mφ / r) * (|x - Z₀ t.1| * n ε x t.1)) :=
          integral_mono hdiff_int.abs hdom_int hpt_bound
        _ = (δ / (4 * (B + 1))) * popSize (n ε) t.1 +
              (Mφ / r) * ∫ x, |x - Z₀ t.1| * n ε x t.1 := by
          rw [integral_add ((hint ε hε t.1 t.2).const_mul _) (habs_shift_int.const_mul _),
            integral_const_mul, integral_const_mul, ← popSize_apply]
        _ = (δ / (4 * (B + 1))) * popSize (n ε) t.1 +
              (Mφ / r) * (popSize (n ε) t.1 * ∫ x, |x - Z₀ t.1| * traitDist (n ε) x t.1) := by
          rw [hscale]
    have hp1 : (δ / (4 * (B + 1))) * popSize (n ε) t.1 ≤ δ / 4 := by
      calc
        (δ / (4 * (B + 1))) * popSize (n ε) t.1 ≤ (δ / (4 * (B + 1))) * (B + 1) :=
          mul_le_mul_of_nonneg_left hpop_le (by positivity)
        _ = δ / 4 := by field_simp [show B + 1 ≠ 0 by positivity]
    have hmom_nn : 0 ≤ ∫ x, |x - Z₀ t.1| * traitDist (n ε) x t.1 :=
      integral_nonneg fun x ↦ by
        rw [traitDist_apply]
        exact mul_nonneg (abs_nonneg _) (div_nonneg (hnn ε hε x t.1 t.2) (hpos ε hε t.1 t.2).le)
    have hmom_lt : ∫ x, |x - Z₀ t.1| * traitDist (n ε) x t.1 <
        r * δ / (4 * (B + 1) * (Mφ + 1)) := by
      have hc := hmom_close t.1 htKℝ
      rwa [abs_of_nonneg hmom_nn] at hc
    have hp2 :
        (Mφ / r) * (popSize (n ε) t.1 * ∫ x, |x - Z₀ t.1| * traitDist (n ε) x t.1) ≤ δ / 4 := by
      calc
        (Mφ / r) * (popSize (n ε) t.1 * ∫ x, |x - Z₀ t.1| * traitDist (n ε) x t.1)
            ≤ ((Mφ + 1) / r) * ((B + 1) * (r * δ / (4 * (B + 1) * (Mφ + 1)))) := by
          refine mul_le_mul (div_le_div_of_nonneg_right (by linarith) hr_pos.le)
            (mul_le_mul hpop_le hmom_lt.le hmom_nn (by positivity))
            (mul_nonneg (hpos ε hε t.1 t.2).le hmom_nn) (by positivity)
        _ = δ / 4 := by
          field_simp [hr_pos.ne', show B + 1 ≠ 0 by positivity, show Mφ + 1 ≠ 0 by positivity]
    linarith
  calc
    |(ρ t.1 - popSize (n ε) t.1) * (φ (Z₀ t.1) : ℝ) +
        ∫ x, ((φ (Z₀ t.1) : ℝ) - (φ x : ℝ)) * n ε x t.1|
        ≤ |(ρ t.1 - popSize (n ε) t.1) * (φ (Z₀ t.1) : ℝ)| +
            |∫ x, ((φ (Z₀ t.1) : ℝ) - (φ x : ℝ)) * n ε x t.1| := abs_add_le _ _
    _ < δ / 4 + δ / 2 := add_lt_add_of_lt_of_le hterm1 hterm2
    _ < δ := by linarith

/-- Corollary of `tendsto_popMeasureCurve_compactOpen` formulated directly in terms of uniform
convergence of `(W₁(traitMeasure (n ε) t, δ_{Z₀ t})).toReal → 0`. -/
theorem tendsto_popMeasureCurve_compactOpen_of_wasserstein
    {n : ℝ → ℝ → ℝ → ℝ}
    {popCurve : ℝ → C(Set.Ioi (0 : ℝ), MeasureTheory.FiniteMeasure ℝ)}
    (hcurve : ∀ ε > 0, ∀ t : Set.Ioi (0 : ℝ), (popCurve ε t : Measure ℝ) = popMeasure (n ε) t.1)
    (hnn : ∀ ε > 0, ∀ x, ∀ t > 0, 0 ≤ n ε x t)
    (hint : ∀ ε > 0, ∀ t > 0, Integrable (fun x ↦ n ε x t))
    (hpos : ∀ ε > 0, ∀ t > 0, 0 < popSize (n ε) t)
    (habs_int : ∀ ε > 0, ∀ t > 0, Integrable (fun x ↦ |x| * n ε x t))
    {ρ Z₀ : ℝ → ℝ} (hρ : ∀ t > 0, 0 ≤ ρ t)
    (hρ_cont : ContinuousOn ρ (Set.Ioi 0)) (hZ_cont : ContinuousOn Z₀ (Set.Ioi 0))
    (hρ_unif : ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi (0 : ℝ) →
      TendstoUniformlyOn (fun ε t ↦ popSize (n ε) t) ρ (𝓝[>] (0 : ℝ)) K)
    (hW1_unif : ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi (0 : ℝ) →
      TendstoUniformlyOn
        (fun ε t ↦
          (TauCeti.wassersteinEDist 1 (traitMeasure (n ε) t) (Measure.dirac (Z₀ t))).toReal)
        (fun _ ↦ 0) (𝓝[>] (0 : ℝ)) K) :
    Tendsto popCurve (𝓝[>] (0 : ℝ))
      (𝓝 (limitingPopMeasureCurve hρ hρ_cont hZ_cont)) := by
  refine tendsto_popMeasureCurve_compactOpen hcurve hnn hint hpos habs_int hρ hρ_cont hZ_cont
    hρ_unif fun K hK hKsub ↦ ?_
  have hev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ K,
      (TauCeti.wassersteinEDist 1 (traitMeasure (n ε) t) (Measure.dirac (Z₀ t))).toReal =
        ∫ x, |x - Z₀ t| * traitDist (n ε) x t := by
    refine hev_pos.mono fun ε hε t ht ↦ ?_
    have ht_pos : 0 < t := hKsub ht
    have hq_nn : ∀ x, 0 ≤ traitDist (n ε) x t := fun x ↦ by
      rw [traitDist_apply]
      exact div_nonneg (hnn ε hε x t ht_pos) (hpos ε hε t ht_pos).le
    have hq_int : Integrable (fun x ↦ traitDist (n ε) x t) := by
      simp_rw [traitDist_apply]
      exact (hint ε hε t ht_pos).div_const _
    have hq1 : ∫ x, traitDist (n ε) x t = 1 := by
      simp_rw [traitDist_apply, div_eq_mul_inv]
      rw [integral_mul_const, ← popSize_apply, mul_inv_cancel₀ (hpos ε hε t ht_pos).ne']
    have : IsProbabilityMeasure (traitMeasure (n ε) t) := by
      rw [traitMeasure_apply]
      exact isProbabilityMeasure_densityMeasure hq_nn hq_int hq1
    have habs_q : Integrable (fun x ↦ |x - Z₀ t| * traitDist (n ε) x t) := by
      have hdom : Integrable (fun x ↦ (|x| * n ε x t + |Z₀ t| * n ε x t) / popSize (n ε) t) :=
        ((habs_int ε hε t ht_pos).add ((hint ε hε t ht_pos).const_mul |Z₀ t|)).div_const _
      refine hdom.mono'
        ((continuous_abs.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
          hq_int.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hq_nn x)), traitDist_apply]
      have htri : |x - Z₀ t| ≤ |x| + |Z₀ t| := by
        simpa [sub_eq_add_neg] using abs_add_le x (-Z₀ t)
      rw [mul_div_assoc', ← add_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htri (hnn ε hε x t ht_pos))
        (hpos ε hε t ht_pos).le
    have hq_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (traitDist (n ε) x t)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable hq_int.aemeasurable
    have he_aem : AEMeasurable (fun x : ℝ ↦ ‖edist x (Z₀ t)‖ₑ) volume :=
      measurable_edist_left.aemeasurable.eNorm
    rw [TauCeti.wassersteinEDist_dirac_right measurable_edist 1 _ (Z₀ t),
      eLpNorm_one_eq_lintegral_eNorm measurable_edist_left.aestronglyMeasurable,
      traitMeasure_apply, densityMeasure_apply,
      lintegral_withDensity_eq_lintegral_mul₀ hq_aem he_aem]
    have hlint :
        ∫⁻ x, ((fun x ↦ ENNReal.ofReal (traitDist (n ε) x t)) * fun x ↦ ‖edist x (Z₀ t)‖ₑ) x =
          ENNReal.ofReal (∫ x, |x - Z₀ t| * traitDist (n ε) x t) := by
      rw [ofReal_integral_eq_lintegral_ofReal habs_q
        (Eventually.of_forall fun x ↦ mul_nonneg (abs_nonneg _) (hq_nn x))]
      refine lintegral_congr fun x ↦ ?_
      rw [Pi.mul_apply, eNorm_eq_self, edist_real_eq_ofReal_abs,
        ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
    have hnn_int : 0 ≤ ∫ x, |x - Z₀ t| * traitDist (n ε) x t :=
      integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (hq_nn x)
    rw [hlint, ENNReal.toReal_ofReal hnn_int]
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hW1_unif K hK hKsub) δ hδ, heq] with
    ε hε_u hε_eq t ht
  rw [← hε_eq t ht]
  exact hε_u t ht

end Papers.arxiv_2501_07379
