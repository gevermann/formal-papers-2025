module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renaud Leplaideur, "On the speed of
   convergence of the pressure function at zero temperature", arXiv:2501.10932,
   https://arxiv.org/abs/2501.10932. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10932.Subactions
public import Papers.arxiv_2501_10932.EntropySemicontinuity
public import PaperLib.Dynamics.ThermodynamicFormalism.ZeroTempGap.PrimitiveGap
public import PaperLib.Probability.Ergodic.ErgodicDecomposition

import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Maximal-Entropy Maximizing Measures and Irreducible Aubry Components (`arXiv:2501.10932`)

Formalizes the ergodic/topological-entropy decomposition of the Aubry set $\Omega$ and its
irreducible components $\Omega_i$ used throughout Section 1.2 (lines 275–289) and Section 3.1
(line 817):
- `exists_ergodic_maxEntropy_maximizing`: existence of an ergodic $A$-maximizing probability
  measure with Kolmogorov–Sinai entropy at least $h = h_{\mathrm{top}}(\Omega)$.
- `subshiftEntropy_aubrySet_eq_groundStateEntropy`,
  `subshiftEntropy_irreducibleComponent_le_groundStateEntropy`, and
  `exists_irreducibleComponent_entropy_eq`:
  $h_{\mathrm{top}}(\Omega) = \max_i h_{\mathrm{top}}(\Omega_i) = h$.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2501_10932

section GroundStateEntropyDecomposition

variable {ι : Type*}

private lemma branchCondProb_ergodicComponentKernel_ae_eq
    [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop}
    [StandardBorelSpace (Dynamics.OneSidedMarkovSpace T)]
    {μ : Measure (Dynamics.OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (Dynamics.oneSidedMarkovShift T) μ μ) (a : ι) :
    ∀ᵐ ω ∂μ,
      Dynamics.branchCondProb T
        (ProbabilityTheory.ergodicComponentKernel μ (Dynamics.oneSidedMarkovShift T) ω) a =ᵐ[
        ProbabilityTheory.ergodicComponentKernel μ (Dynamics.oneSidedMarkovShift T) ω]
      Dynamics.branchCondProb T μ a := by
  let X := Dynamics.OneSidedMarkovSpace T
  let σ := Dynamics.oneSidedMarkovShift T
  let κ := ProbabilityTheory.ergodicComponentKernel μ σ
  have hκ_mp := ProbabilityTheory.ae_measurePreserving_ergodicComponentKernel hmp
  have hcond_cylinder (n : ℕ) (w : Fin n → ι) :
      ∀ᵐ ω ∂μ,
        ∫ x in Dynamics.oneSidedCylinder T w, Dynamics.branchCondProb T (κ ω) a x ∂(κ ω) =
        ∫ x in Dynamics.oneSidedCylinder T w, Dynamics.branchCondProb T μ a x ∂(κ ω) := by
    let C := Dynamics.oneSidedCylinder T w
    have hC_meas : MeasurableSet C := Dynamics.measurableSet_oneSidedCylinder T w
    let E := Dynamics.oneSidedAtomSet T a ∩ σ ⁻¹' C
    have hE_meas : MeasurableSet E :=
      (Dynamics.measurableSet_oneSidedAtomSet T a).inter
        ((Dynamics.measurable_oneSidedMarkovShift T) hC_meas)
    let f : X → ℝ := fun ω ↦ ∫ x in C, Dynamics.branchCondProb T (κ ω) a x ∂(κ ω)
    let g : X → ℝ := fun ω ↦ ∫ x in C, Dynamics.branchCondProb T μ a x ∂(κ ω)
    have hf_ae : f =ᵐ[μ] fun ω ↦ (κ ω).real E :=
      hκ_mp.mono fun ω hω ↦ Dynamics.setIntegral_branchCondProb hω a hC_meas
    have hE_ce : μ[E.indicator (1 : X → ℝ) | MeasurableSpace.invariants σ] =ᵐ[μ]
        fun ω ↦ (κ ω).real E := by
      refine (ProbabilityTheory.condExp_invariants_ae_eq_integral_ergodicComponentKernel σ
        ((integrable_const (1 : ℝ)).indicator hE_meas)).trans (Eventually.of_forall fun ω ↦ ?_)
      simpa only [smul_eq_mul, mul_one] using integral_indicator_const (1 : ℝ) hE_meas
    have hg_ce :
        μ[C.indicator (Dynamics.branchCondProb T μ a) | MeasurableSpace.invariants σ] =ᵐ[μ] g := by
      refine (ProbabilityTheory.condExp_invariants_ae_eq_integral_ergodicComponentKernel σ
        ((Dynamics.integrable_branchCondProb hmp a).indicator hC_meas)).trans
        (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [integral_indicator hC_meas]
    have hce_eq : μ[E.indicator (1 : X → ℝ) | MeasurableSpace.invariants σ] =ᵐ[μ]
        μ[C.indicator (Dynamics.branchCondProb T μ a) | MeasurableSpace.invariants σ] := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.invariants_le σ)
        ((integrable_const (1 : ℝ)).indicator hE_meas)
        (fun J _ _ ↦ integrable_condExp.integrableOn)
        (fun J hJ _ ↦ ?_)
        stronglyMeasurable_condExp.aestronglyMeasurable).symm
      have hJ_meas : MeasurableSet J := hJ.1
      have hJ_pre : σ ⁻¹' J = J := hJ.2
      rw [setIntegral_condExp (MeasurableSpace.invariants_le σ)
          ((Dynamics.integrable_branchCondProb hmp a).indicator hC_meas) hJ,
        setIntegral_indicator hC_meas, setIntegral_indicator hE_meas,
        setIntegral_const, smul_eq_mul, mul_one,
        Dynamics.setIntegral_branchCondProb hmp a (hJ_meas.inter hC_meas)]
      have hset : Dynamics.oneSidedAtomSet T a ∩ σ ⁻¹' (J ∩ C) = J ∩ E := by
        dsimp only [E]
        rw [Set.preimage_inter, hJ_pre]
        ext z
        simp only [Set.mem_inter_iff]
        tauto
      rw [hset]
    exact hf_ae.trans (hE_ce.symm.trans (hce_eq.trans hg_ce))
  have hall_w : ∀ᵐ ω ∂μ, ∀ (p : (n : ℕ) × (Fin n → ι)),
      ∫ x in Dynamics.oneSidedCylinder T p.2, Dynamics.branchCondProb T (κ ω) a x ∂(κ ω) =
      ∫ x in Dynamics.oneSidedCylinder T p.2, Dynamics.branchCondProb T μ a x ∂(κ ω) :=
    ae_all_iff.mpr fun p ↦ hcond_cylinder p.1 p.2
  have hbad_meas : MeasurableSet {z | Dynamics.branchCondProb T μ a z ≤ 1}ᶜ :=
    (measurableSet_le (Dynamics.measurable_branchCondProb T μ a) measurable_const).compl
  have hnull : μ {z | Dynamics.branchCondProb T μ a z ≤ 1}ᶜ = 0 :=
    ae_iff.mp (Dynamics.branchCondProb_ae_le_one hmp a)
  have hlint : ∫⁻ w, κ w {z | Dynamics.branchCondProb T μ a z ≤ 1}ᶜ ∂μ = 0 := by
    rw [ProbabilityTheory.lintegral_ergodicComponentKernel_apply μ σ hbad_meas, hnull]
  have hnull_ae : ∀ᵐ ω ∂μ, κ ω {z | Dynamics.branchCondProb T μ a z ≤ 1}ᶜ = 0 :=
    (lintegral_eq_zero_iff
      ((ProbabilityTheory.measurable_invariants_ergodicComponentKernel_apply μ σ hbad_meas).mono
        (MeasurableSpace.invariants_le σ) le_rfl)).mp hlint
  filter_upwards [hκ_mp, hall_w, hnull_ae] with ω hω hω_cyl hnullω
  have instκ : IsProbabilityMeasure (κ ω) :=
    ProbabilityTheory.IsMarkovKernel.isProbabilityMeasure ω
  let ν₁ : Measure X :=
    (κ ω).withDensity (fun x ↦ ENNReal.ofReal (Dynamics.branchCondProb T (κ ω) a x))
  let ν₂ : Measure X :=
    (κ ω).withDensity (fun x ↦ ENNReal.ofReal (Dynamics.branchCondProb T μ a x))
  have hν₁_le : ν₁ ≤ κ ω := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    dsimp only [ν₁]
    rw [withDensity_apply _ hs]
    exact (lintegral_mono_ae (ae_restrict_of_ae
      ((Dynamics.branchCondProb_ae_le_one hω a).mono fun _ hx ↦
        ENNReal.ofReal_le_one.mpr hx))).trans (by simp; rfl)
  have hle_ae : ∀ᵐ z ∂(κ ω), Dynamics.branchCondProb T μ a z ≤ 1 :=
    ae_iff.mpr hnullω
  have hν₂_le : ν₂ ≤ κ ω := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    dsimp only [ν₂]
    rw [withDensity_apply _ hs]
    exact (lintegral_mono_ae (ae_restrict_of_ae
      (hle_ae.mono fun _ hx ↦ ENNReal.ofReal_le_one.mpr hx))).trans (by simp)
  have _ : IsFiniteMeasure ν₁ := isFiniteMeasure_of_le (κ ω) hν₁_le
  have _ : IsFiniteMeasure ν₂ := isFiniteMeasure_of_le (κ ω) hν₂_le
  have hν_eq : ν₁ = ν₂ := by
    refine Measure.ext_of_generateFrom_of_iUnion (C := Dynamics.oneSidedCylinders T)
      (B := fun _ : ℕ ↦ Dynamics.oneSidedCylinder T Fin.elim0)
      Dynamics.generateFrom_oneSidedCylinders
      (Dynamics.isPiSystem_oneSidedCylinders T)
      (by
        ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        exact ⟨0, fun j ↦ j.elim0⟩)
      (fun _ ↦ ⟨0, Fin.elim0, rfl⟩)
      (fun _ ↦ measure_ne_top ν₁ _)
      (fun S hS ↦ ?_)
    obtain ⟨n, w, rfl⟩ := hS
    have hC_meas : MeasurableSet (Dynamics.oneSidedCylinder T w) :=
      Dynamics.measurableSet_oneSidedCylinder T w
    have h1 : ν₁ (Dynamics.oneSidedCylinder T w) =
        ENNReal.ofReal (∫ x in Dynamics.oneSidedCylinder T w,
          Dynamics.branchCondProb T (κ ω) a x ∂(κ ω)) := by
      dsimp only [ν₁]
      rw [withDensity_apply _ hC_meas,
        ← ofReal_integral_eq_lintegral_ofReal
          ((Dynamics.integrable_branchCondProb hω a).integrableOn)
          (Eventually.of_forall fun _ ↦ Dynamics.branchCondProb_nonneg _ _ _ _)]
    have h2 : ν₂ (Dynamics.oneSidedCylinder T w) =
        ENNReal.ofReal (∫ x in Dynamics.oneSidedCylinder T w,
          Dynamics.branchCondProb T μ a x ∂(κ ω)) := by
      dsimp only [ν₂]
      rw [withDensity_apply _ hC_meas,
        ← ofReal_integral_eq_lintegral_ofReal
          ((Integrable.of_bound (Dynamics.measurable_branchCondProb T μ a).aestronglyMeasurable 1
            (hle_ae.mono fun z hz ↦ by
              rwa [Real.norm_eq_abs,
                abs_of_nonneg (Dynamics.branchCondProb_nonneg _ _ _ _)])).integrableOn)
          (Eventually.of_forall fun _ ↦ Dynamics.branchCondProb_nonneg _ _ _ _)]
    rw [h1, h2, hω_cyl ⟨n, w⟩]
  have hrn := (withDensity_eq_iff_of_sigmaFinite
    (Dynamics.measurable_branchCondProb T (κ ω) a).ennreal_ofReal.aemeasurable
    (Dynamics.measurable_branchCondProb T μ a).ennreal_ofReal.aemeasurable).mp hν_eq
  exact hrn.mono fun x hx ↦ by
    have h1 := congrArg ENNReal.toReal hx
    rwa [ENNReal.toReal_ofReal (Dynamics.branchCondProb_nonneg _ _ _ _),
      ENNReal.toReal_ofReal (Dynamics.branchCondProb_nonneg _ _ _ _)] at h1

private lemma abs_negMulLog_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.negMulLog t| ≤ 1 := by
  rw [abs_of_nonneg (Real.negMulLog_nonneg ht0 ht1)]
  linarith [Real.negMulLog_le_one_sub_self ht0]

private lemma kolmogorovSinaiEntropy_integral_ergodicComponentKernel
    [Finite ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop}
    [StandardBorelSpace (Dynamics.OneSidedMarkovSpace T)]
    {μ : Measure (Dynamics.OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (Dynamics.oneSidedMarkovShift T) μ μ) :
    (MeasureTheory.kolmogorovSinaiEntropy (Dynamics.oneSidedMarkovShift T) μ).toReal =
      ∫ ω, (MeasureTheory.kolmogorovSinaiEntropy (Dynamics.oneSidedMarkovShift T)
        (ProbabilityTheory.ergodicComponentKernel μ
          (Dynamics.oneSidedMarkovShift T) ω)).toReal ∂μ := by
  classical
  have := Fintype.ofFinite ι
  let X := Dynamics.OneSidedMarkovSpace T
  let σ := Dynamics.oneSidedMarkovShift T
  let κ := ProbabilityTheory.ergodicComponentKernel μ σ
  have hκ_mp := ProbabilityTheory.ae_measurePreserving_ergodicComponentKernel hmp
  have hq_ae := branchCondProb_ergodicComponentKernel_ae_eq hmp
  let g_a (a : ι) (x : X) : ℝ := Real.negMulLog (Dynamics.branchCondProb T μ a x)
  have hg_int (a : ι) : Integrable (g_a a) μ := by
    have hg_meas : Measurable (g_a a) :=
      Real.continuous_negMulLog.measurable.comp (Dynamics.measurable_branchCondProb T μ a)
    have hg_bdd : ∀ᵐ x ∂μ, |g_a a x| ≤ 1 :=
      (Dynamics.branchCondProb_ae_le_one hmp a).mono fun x hx ↦
        abs_negMulLog_le_one (Dynamics.branchCondProb_nonneg _ _ _ _) hx
    exact Integrable.of_bound hg_meas.aestronglyMeasurable 1
      (hg_bdd.mono fun x hx ↦ by simpa using hx)
  rw [Dynamics.kolmogorovSinaiEntropy_oneSidedMarkovShift_eq_integral_negMulLog hmp]
  have h_eq_int : ∫ ω, (MeasureTheory.kolmogorovSinaiEntropy σ (κ ω)).toReal ∂μ =
      ∫ ω, (∑ a : ι, ∫ x, g_a a x ∂(κ ω)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hκ_mp, ae_all_iff.mpr hq_ae] with ω hω hqω
    rw [Dynamics.kolmogorovSinaiEntropy_oneSidedMarkovShift_eq_integral_negMulLog hω]
    exact Finset.sum_congr rfl fun a _ ↦
      integral_congr_ae ((hqω a).mono fun x hx ↦ congrArg Real.negMulLog hx)
  rw [h_eq_int, integral_finsetSum Finset.univ (fun a _ ↦
    (integrable_condExp (m := MeasurableSpace.invariants σ)).congr
      (ProbabilityTheory.condExp_invariants_ae_eq_integral_ergodicComponentKernel σ (hg_int a)))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hce :=
    ProbabilityTheory.condExp_invariants_ae_eq_integral_ergodicComponentKernel σ (hg_int a)
  rw [← integral_condExp (MeasurableSpace.invariants_le σ)]
  exact integral_congr_ae hce

private lemma shift_iterate_mem_aubrySet
    {T : ι → ι → Prop} {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A) (hA_nonpos : ∀ x, A x ≤ 0)
    {z : Dynamics.OneSidedMarkovSpace T} (hz : z ∈ aubrySet T A) :
    ∀ r : ℕ, (Dynamics.oneSidedMarkovShift T)^[r] z ∈ aubrySet T A
  | 0 => hz
  | r + 1 => by
    rw [Function.iterate_succ_apply']
    exact shift_mem_aubrySet hA hA_nonpos (shift_iterate_mem_aubrySet hA hA_nonpos hz r)

/-- Existence of an ergodic $A$-maximizing probability measure with Kolmogorov–Sinai entropy
at least $h = h_{\mathrm{top}}(\Omega)$ (Section 1.2, lines 275–289). -/
theorem exists_ergodic_maxEntropy_maximizing [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) (hmA : Dynamics.maxErgodicAverage T A = 0) :
    ∃ μ : ProbabilityMeasure (Dynamics.OneSidedMarkovSpace T),
      Ergodic (Dynamics.oneSidedMarkovShift T)
        (μ : Measure (Dynamics.OneSidedMarkovSpace T)) ∧
      ∫ x, A x ∂(μ : Measure (Dynamics.OneSidedMarkovSpace T)) = 0 ∧
      Dynamics.groundStateEntropy T A ≤
        (MeasureTheory.kolmogorovSinaiEntropy (Dynamics.oneSidedMarkovShift T)
          (μ : Measure (Dynamics.OneSidedMarkovSpace T))).toReal := by
  let X := Dynamics.OneSidedMarkovSpace T
  let σ := Dynamics.oneSidedMarkovShift T
  have : Nonempty X := Dynamics.nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  have : Countable ι := Finite.to_countable
  have : DiscreteMeasurableSpace ι := ⟨fun s ↦ s.toFinite.measurableSet⟩
  have : StandardBorelSpace X :=
    (Dynamics.isClosed_oneSidedMarkovSet T).measurableSet.standardBorel
  have hρ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨x₀, hx₀⟩ := aubrySet_nonempty hprim hA hA_nonpos hmA
  have hgs_ne : (Dynamics.groundStateSet T A).Nonempty :=
    ⟨x₀, Dynamics.mem_groundStateSet_iff.mpr fun k ↦
      potential_eq_zero_of_mem_aubrySet hA hA_nonpos
        (shift_iterate_mem_aubrySet hA hA_nonpos hx₀ k)⟩
  let tSeq : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have ht_pos (k : ℕ) : 0 < tSeq k := by dsimp [tSeq]; positivity
  have hRPF (k : ℕ) :=
    Dynamics.ruelle_perronFrobenius_gibbs_of_isPrimitive hprim hρ0 hρ1 (hA.smul (tSeq k))
  let ν_meas (k : ℕ) : Measure X :=
    (hRPF k).choose_spec.choose_spec.choose_spec.choose
  have hRG (k : ℕ) : Dynamics.IsRuelleGibbsEquilibrium T (1 / 2) (tSeq k • A)
      (hRPF k).choose (hRPF k).choose_spec.choose
      (hRPF k).choose_spec.choose_spec.choose (ν_meas k)
      (hRPF k).choose_spec.choose_spec.choose_spec.choose_spec.choose :=
    (hRPF k).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hprob_k (k : ℕ) : IsProbabilityMeasure (ν_meas k) := (hRG k).isProbabilityMeasure_nu
  have hmp_k (k : ℕ) : MeasurePreserving σ (ν_meas k) (ν_meas k) :=
    (hRG k).measurePreserving_oneSidedMarkovShift_nu
  have hent_ge (k : ℕ) :
      Dynamics.groundStateEntropy T A ≤
        (MeasureTheory.kolmogorovSinaiEntropy σ (ν_meas k)).toReal := by
    have _ := hprob_k k
    have h1 := Dynamics.groundStateEntropy_le_sftTopologicalPressure_smul hρ0 hρ1 hA hgs_ne
      (ht_pos k).le
    rw [← (hRG k).measureFreeEnergy_eq_sftTopologicalPressure, Dynamics.measureFreeEnergy_def,
      show ∫ z, (tSeq k • A) z ∂(ν_meas k) = tSeq k * ∫ z, A z ∂(ν_meas k) by
        simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]] at h1
    have hint_le0 : ∫ z, A z ∂(ν_meas k) ≤ 0 :=
      integral_nonpos_of_ae (Eventually.of_forall hA_nonpos)
    nlinarith [ht_pos k]
  let μ_seq (k : ℕ) : ProbabilityMeasure X := ⟨ν_meas k, hprob_k k⟩
  obtain ⟨μ₀, sub, hsub_mono, hlim⟩ := exists_weakLimit_probMeasure μ_seq
  have hmp₀ : MeasurePreserving σ (μ₀ : Measure X) (μ₀ : Measure X) := by
    let μ_map : ProbabilityMeasure X :=
      ⟨(μ₀ : Measure X).map σ, ⟨by
        rw [Measure.map_apply (Dynamics.measurable_oneSidedMarkovShift T) .univ,
          Set.preimage_univ, measure_univ]⟩⟩
    have heq_prob : μ_map = μ₀ := by
      have h1 : Tendsto (fun _ : ℕ ↦ μ_map) atTop (𝓝 μ_map) := tendsto_const_nhds
      have h2 : Tendsto (fun _ : ℕ ↦ μ_map) atTop (𝓝 μ₀) := by
        rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
        intro f
        let fσ : X →ᵇ ℝ := f.compContinuous ⟨σ, Dynamics.continuous_oneSidedMarkovShift T⟩
        have hf1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim fσ
        have hf2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f
        have hstep (n : ℕ) :
            ∫ z, fσ z ∂(μ_seq (sub n) : Measure X) = ∫ z, f z ∂(μ_seq (sub n) : Measure X) := by
          change ∫ z, f (σ z) ∂(ν_meas (sub n)) = ∫ z, f z ∂(ν_meas (sub n))
          rw [← integral_map (Dynamics.measurable_oneSidedMarkovShift T).aemeasurable
            f.continuous.aestronglyMeasurable, (hmp_k (sub n)).map_eq]
        have hlim_eq := tendsto_nhds_unique (hf1.congr hstep) hf2
        have hmap_int : ∫ z, f z ∂(μ_map : Measure X) = ∫ z, f z ∂(μ₀ : Measure X) := by
          change ∫ z, f z ∂((μ₀ : Measure X).map σ) = ∫ z, f z ∂(μ₀ : Measure X)
          rw [integral_map (Dynamics.measurable_oneSidedMarkovShift T).aemeasurable
            f.continuous.aestronglyMeasurable]
          exact hlim_eq
        simpa only [hmap_int] using tendsto_const_nhds
      exact tendsto_nhds_unique h1 h2
    exact ⟨Dynamics.measurable_oneSidedMarkovShift T, congrArg Subtype.val heq_prob⟩
  have hintA₀ : ∫ z, A z ∂(μ₀ : Measure X) = 0 := by
    let fA : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨A, hA.continuous hρ1⟩
    have hfA := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim fA
    have ht_top : Tendsto (fun n : ℕ ↦ tSeq (sub n)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hsub_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    have hP_lim : Tendsto (fun n : ℕ ↦
        Dynamics.sftTopologicalPressure T (tSeq (sub n) • A) / tSeq (sub n))
        atTop (𝓝 0) := by
      rw [← hmA]
      exact (Dynamics.tendsto_sftTopologicalPressure_div_atTop
        (Dynamics.abs_apply_le_oneSidedSupNorm hA)).comp ht_top
    have hint_diff (n : ℕ) :
        |(∫ z, A z ∂(μ_seq (sub n) : Measure X)) -
          Dynamics.sftTopologicalPressure T (tSeq (sub n) • A) / tSeq (sub n)| ≤
        Real.log (Fintype.card ι) / tSeq (sub n) := by
      let k := sub n
      have htk : 0 < tSeq k := ht_pos k
      have _ := hprob_k k
      have hfe := (hRG k).measureFreeEnergy_eq_sftTopologicalPressure
      rw [Dynamics.measureFreeEnergy_def,
        show ∫ z, (tSeq k • A) z ∂(ν_meas k) = tSeq k * ∫ z, A z ∂(ν_meas k) by
          simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]] at hfe
      have hdiff : (∫ z, A z ∂(ν_meas k)) -
          Dynamics.sftTopologicalPressure T (tSeq k • A) / tSeq k =
          -((MeasureTheory.kolmogorovSinaiEntropy σ (ν_meas k)).toReal / tSeq k) := by
        rw [← hfe]; field_simp [htk.ne']; ring
      change |(∫ z, A z ∂(ν_meas k)) -
        Dynamics.sftTopologicalPressure T (tSeq k • A) / tSeq k| ≤ _
      rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg htk.le)]
      have hle_log : (MeasureTheory.kolmogorovSinaiEntropy σ (ν_meas k)).toReal ≤
          Real.log (Fintype.card ι) := by
        have hsub_u : (ν_meas k).support ⊆ Set.univ := Set.subset_univ _
        refine (kolmogorovSinaiEntropy_le_subshiftEntropy_of_support (hmp_k k) hsub_u).trans ?_
        rw [subshiftEntropy_def]
        have hbdd : BddBelow ((fun m : ℕ ↦
            Real.log (subshiftWordCount T (Set.univ : Set X) m) / (m : ℝ)) '' Set.Ici 1) := by
          refine ⟨0, ?_⟩
          rintro _ ⟨m, _, rfl⟩
          exact div_nonneg
            (Real.log_nonneg (Nat.one_le_cast.mpr (one_le_subshiftWordCount ⟨x₀, trivial⟩ m)))
            (Nat.cast_nonneg m)
        refine (csInf_le hbdd ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩).trans ?_
        dsimp only
        rw [Nat.cast_one, div_one]
        refine Real.log_le_log (Nat.cast_pos.mpr (one_le_subshiftWordCount ⟨x₀, trivial⟩ 1)) ?_
        rw [subshiftWordCount_def]
        exact_mod_cast (Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective).trans_eq
          (by rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, pow_one])
      exact div_le_div_of_nonneg_right hle_log htk.le
    have hzero_lim : Tendsto (fun n : ℕ ↦
        (∫ z, A z ∂(μ_seq (sub n) : Measure X)) -
          Dynamics.sftTopologicalPressure T (tSeq (sub n) • A) / tSeq (sub n))
        atTop (𝓝 0) :=
      squeeze_zero_norm
        (fun n ↦ Real.norm_eq_abs _ ▸ hint_diff n)
        ((tendsto_const_nhds (x := Real.log (Fintype.card ι))).div_atTop ht_top)
    change Tendsto (fun n ↦ ∫ z, A z ∂(μ_seq (sub n) : Measure X)) atTop
      (𝓝 (∫ z, A z ∂(μ₀ : Measure X))) at hfA
    exact tendsto_nhds_unique hfA (by simpa using hP_lim.add hzero_lim)
  have hent₀ : Dynamics.groundStateEntropy T A ≤
      (MeasureTheory.kolmogorovSinaiEntropy σ (μ₀ : Measure X)).toReal := by
    by_contra hlt; push Not at hlt
    obtain ⟨N, hN⟩ := eventually_atTop.mp (upperSemicontinuous_kolmogorovSinaiEntropy
      (fun k ↦ hmp_k (sub k)) hmp₀ hlim hlt)
    exact not_lt_of_ge (hent_ge (sub N)) (hN N le_rfl)
  let κ := ProbabilityTheory.ergodicComponentKernel (μ₀ : Measure X) σ
  have hκ_erg : ∀ᵐ ω ∂(μ₀ : Measure X), Ergodic σ (κ ω) :=
    ProbabilityTheory.ae_ergodic_ergodicComponentKernel hmp₀
  have hκ_A0 : ∀ᵐ ω ∂(μ₀ : Measure X), ∫ z, A z ∂(κ ω) = 0 := by
    have hnonneg : 0 ≤ᵐ[(μ₀ : Measure X)] fun ω ↦ -(∫ z, A z ∂(κ ω)) :=
      Eventually.of_forall fun ω ↦
        neg_nonneg.mpr (integral_nonpos_of_ae (Eventually.of_forall hA_nonpos))
    have hce := ProbabilityTheory.condExp_invariants_ae_eq_integral_ergodicComponentKernel σ
      (hA.integrable hρ1 (μ₀ : Measure X))
    have hint_eq : ∫ ω, (∫ z, A z ∂(κ ω)) ∂(μ₀ : Measure X) = 0 := by
      rw [← integral_congr_ae hce, integral_condExp (MeasurableSpace.invariants_le σ), hintA₀]
    have hint_neg : ∫ ω, -(∫ z, A z ∂(κ ω)) ∂(μ₀ : Measure X) = 0 := by
      rw [integral_neg, hint_eq, neg_zero]
    have haesm_int : AEStronglyMeasurable (fun ω ↦ -(∫ z, A z ∂(κ ω))) (μ₀ : Measure X) :=
      ((stronglyMeasurable_condExp (μ := (μ₀ : Measure X))
        (m := MeasurableSpace.invariants σ) (f := A)).mono
        (MeasurableSpace.invariants_le σ)).neg.aestronglyMeasurable.congr
        (hce.mono fun _ h ↦ by dsimp only; rw [Pi.neg_apply, h])
    have hneg0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg
      (Integrable.of_bound haesm_int (Dynamics.oneSidedSupNorm A)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_neg]
          exact (abs_integral_le_integral_abs).trans
            ((integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (integrable_const _)
              (.of_forall (Dynamics.abs_apply_le_oneSidedSupNorm hA))).trans (by simp))))).mp
      hint_neg
    exact hneg0.mono fun ω hω ↦ neg_eq_zero.mp hω
  have hex_ω : ∃ ω : X, Ergodic σ (κ ω) ∧ ∫ z, A z ∂(κ ω) = 0 ∧
      Dynamics.groundStateEntropy T A ≤ (MeasureTheory.kolmogorovSinaiEntropy σ (κ ω)).toReal := by
    by_contra! hall
    have hlt_ae : ∀ᵐ ω ∂(μ₀ : Measure X),
        (MeasureTheory.kolmogorovSinaiEntropy σ (κ ω)).toReal <
          Dynamics.groundStateEntropy T A := by
      filter_upwards [hκ_erg, hκ_A0] with ω hω_erg hω_A0
      exact hall ω hω_erg hω_A0
    have hint_ent := kolmogorovSinaiEntropy_integral_ergodicComponentKernel hmp₀
    let g_a (a : ι) (x : X) : ℝ := Real.negMulLog (Dynamics.branchCondProb T (μ₀ : Measure X) a x)
    have hg_int (a : ι) : Integrable (g_a a) (μ₀ : Measure X) :=
      Integrable.of_bound
        ((Real.continuous_negMulLog.measurable.comp
          (Dynamics.measurable_branchCondProb T (μ₀ : Measure X) a)).aestronglyMeasurable)
        1 ((Dynamics.branchCondProb_ae_le_one hmp₀ a).mono fun x hx ↦ by
          simpa using abs_negMulLog_le_one (Dynamics.branchCondProb_nonneg _ _ _ _) hx)
    let H : X → ℝ := fun ω ↦
      ∑ a : ι, ((μ₀ : Measure X)[g_a a | MeasurableSpace.invariants σ]) ω
    have hH_meas : Measurable H :=
      Finset.measurable_sum Finset.univ fun a _ ↦
        ((stronglyMeasurable_condExp (μ := (μ₀ : Measure X))
          (m := MeasurableSpace.invariants σ) (f := g_a a)).mono
          (MeasurableSpace.invariants_le σ)).measurable
    have hH_ae : H =ᵐ[(μ₀ : Measure X)]
        fun ω ↦ (MeasureTheory.kolmogorovSinaiEntropy σ (κ ω)).toReal := by
      have hall_ce : ∀ᵐ ω ∂(μ₀ : Measure X), ∀ a : ι,
          ((μ₀ : Measure X)[g_a a | MeasurableSpace.invariants σ]) ω = ∫ x, g_a a x ∂(κ ω) :=
        ae_all_iff.mpr fun a ↦
          ProbabilityTheory.condExp_invariants_ae_eq_integral_ergodicComponentKernel σ (hg_int a)
      have hκ_mp := ProbabilityTheory.ae_measurePreserving_ergodicComponentKernel hmp₀
      filter_upwards [hκ_mp, hall_ce,
        ae_all_iff.mpr (branchCondProb_ergodicComponentKernel_ae_eq hmp₀)] with ω hω hceω hqω
      rw [Dynamics.kolmogorovSinaiEntropy_oneSidedMarkovShift_eq_integral_negMulLog hω]
      dsimp only [H]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hceω a]
      exact integral_congr_ae ((hqω a).symm.mono fun x hx ↦ congrArg Real.negMulLog hx)
    have hH_int : Integrable H (μ₀ : Measure X) :=
      integrable_finsetSum Finset.univ fun a _ ↦ integrable_condExp
    have hint_H : ∫ ω, H ω ∂(μ₀ : Measure X) =
        (MeasureTheory.kolmogorovSinaiEntropy σ (μ₀ : Measure X)).toReal := by
      rw [integral_congr_ae hH_ae, ← hint_ent]
    let diff : X → ℝ := fun ω ↦ max 0 (Dynamics.groundStateEntropy T A - H ω)
    have hdiff_meas : Measurable diff :=
      measurable_const.max (measurable_const.sub hH_meas)
    have hdiff_nonneg : 0 ≤ᵐ[(μ₀ : Measure X)] diff :=
      Eventually.of_forall fun _ ↦ le_max_left _ _
    have hdiff_eq_ae : diff =ᵐ[(μ₀ : Measure X)]
        fun ω ↦ Dynamics.groundStateEntropy T A - H ω := by
      filter_upwards [hH_ae, hlt_ae] with ω hHω hltω
      dsimp only [diff]; rw [hHω]; exact max_eq_right (sub_pos.mpr hltω).le
    have hdiff_int : Integrable diff (μ₀ : Measure X) :=
      ((integrable_const _).sub hH_int).congr hdiff_eq_ae.symm
    have hdiff_zero_int : ∫ ω, diff ω ∂(μ₀ : Measure X) = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ le_max_left _ _)
      rw [integral_congr_ae hdiff_eq_ae, integral_sub (integrable_const _) hH_int,
        integral_const, smul_eq_mul, probReal_univ, one_mul, hint_H]
      linarith
    have hdiff_ae0 := (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp hdiff_zero_int
    obtain ⟨ω, hHω, hltω, hd0⟩ := (hH_ae.and (hlt_ae.and hdiff_ae0)).exists
    dsimp only [diff] at hd0; rw [hHω] at hd0
    have hle0 : Dynamics.groundStateEntropy T A -
        (MeasureTheory.kolmogorovSinaiEntropy σ (κ ω)).toReal ≤ 0 :=
      (le_max_right 0 _).trans_eq hd0
    linarith
  obtain ⟨ω, hω_erg, hω_A0, hω_ent⟩ := hex_ω
  exact ⟨⟨κ ω, inferInstance⟩, hω_erg, hω_A0, hω_ent⟩

/-- Equality $h_{\mathrm{top}}(\Omega) = h = \lim_{\beta \to +\infty} P(\beta A)$ between the
topological entropy of the Aubry set $\Omega$ and the zero-temperature pressure limit
(Section 1.2, lines 275–289). -/
theorem subshiftEntropy_aubrySet_eq_groundStateEntropy [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) (hmA : Dynamics.maxErgodicAverage T A = 0) :
    subshiftEntropy T (aubrySet T A) = Dynamics.groundStateEntropy T A := by
  classical
  let X := Dynamics.OneSidedMarkovSpace T
  let σ := Dynamics.oneSidedMarkovShift T
  have : Nonempty X := Dynamics.nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  have hρ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨x₀, hx₀⟩ := aubrySet_nonempty hprim hA hA_nonpos hmA
  have hgs_ne_A : (Dynamics.groundStateSet T A).Nonempty :=
    ⟨x₀, Dynamics.mem_groundStateSet_iff.mpr fun k ↦
      potential_eq_zero_of_mem_aubrySet hA hA_nonpos
        (shift_iterate_mem_aubrySet hA hA_nonpos hx₀ k)⟩
  obtain ⟨V, hV_cal⟩ := Dynamics.exists_calibrated_subaction_of_isPrimitive hprim hρ0 hρ1 hA
  have hcal_sup : ∀ x : X,
      (⨆ (z : X) (_ : σ z = x), ((A z + V z : ℝ) : WithBot ℝ)) =
        ((Dynamics.maxErgodicAverage T A + V x : ℝ) : WithBot ℝ) := by
    intro x
    have hbddV : BddAbove (Set.range fun z : X ↦
        ⨆ (_ : σ z = x), ((A z + V z : ℝ) : WithBot ℝ)) := by
      refine ⟨((Dynamics.oneSidedSupNorm A + Dynamics.oneSidedSupNorm V : ℝ) : WithBot ℝ), ?_⟩
      rintro _ ⟨z, rfl⟩
      refine ciSup_le' fun _ ↦ WithBot.coe_le_coe.mpr ?_
      linarith [(abs_le.mp (Dynamics.abs_apply_le_oneSidedSupNorm hA z)).2,
        (abs_le.mp (Dynamics.abs_apply_le_oneSidedSupNorm hV_cal.1 z)).2]
    obtain ⟨a, ha, heq⟩ := (hV_cal.2 x).2
    refine le_antisymm (ciSup_le' fun z ↦ ciSup_le' fun hz ↦ ?_) ?_
    · obtain ⟨hstep, hz_eq⟩ := oneSidedMarkovCons_self_of_shift_eq hz
      rw [← hz_eq]
      exact WithBot.coe_le_coe.mpr ((hV_cal.2 x).1 (z.1 0) hstep)
    · refine (le_ciSup hbddV (Dynamics.oneSidedMarkovCons a x ha)).trans' ?_
      rw [ciSup_pos (shift_oneSidedMarkovCons a x ha), heq]
  let A' := Dynamics.calibratedPotential T A V (Dynamics.maxErgodicAverage T A)
  obtain ⟨hA'_hol, hA'_nonpos, _, _, hP_shift⟩ :=
    calibratedPotential_nonpos_and_maxErgodicAverage_zero hA hV_cal.1 hcal_sup
  have haubry_sub_gs' : aubrySet T A ⊆ Dynamics.groundStateSet T A' := by
    intro x hx
    rw [Dynamics.mem_groundStateSet_iff]; intro k
    have hxk : σ^[k] x ∈ aubrySet T A := shift_iterate_mem_aubrySet hA hA_nonpos hx k
    have hxk1 : σ^[k + 1] x ∈ aubrySet T A := shift_iterate_mem_aubrySet hA hA_nonpos hx (k + 1)
    have hrel : aubryRel T A (σ^[k] x) (σ^[k + 1] x) := by
      have h1 := shift_mem_aubryRel hA hA_nonpos hxk
      dsimp only [σ] at h1 ⊢
      rwa [← Function.iterate_succ_apply' (Dynamics.oneSidedMarkovShift T) k x] at h1
    have hV_eq : V (σ^[k] x) = V (σ^[k + 1] x) :=
      calibratedSubaction_const_on_irreducibleComponent hA hA_nonpos ⟨hV_cal.1, fun y ↦ by
        have h := hcal_sup y; rwa [hmA, zero_add] at h⟩ ⟨σ^[k] x, hxk, rfl⟩
        (aubryRel_refl_of_mem_aubrySet hxk) hrel
    have hA_eq0 : A (σ^[k] x) = 0 := potential_eq_zero_of_mem_aubrySet hA hA_nonpos hxk
    dsimp only [A', σ]
    rw [Dynamics.calibratedPotential_apply,
      ← Function.iterate_succ_apply' (Dynamics.oneSidedMarkovShift T) k x,
      hA_eq0, hV_eq, hmA]
    ring
  have hgs_ne_A' : (Dynamics.groundStateSet T A').Nonempty := ⟨x₀, haubry_sub_gs' hx₀⟩
  have hgs_ent_eq : Dynamics.groundStateEntropy T A' = Dynamics.groundStateEntropy T A := by
    have htA := Dynamics.tendsto_sftTopologicalPressure_calibrated_atTop hρ0 hρ1 hA
      hA_nonpos hgs_ne_A
    have htA' := Dynamics.tendsto_sftTopologicalPressure_calibrated_atTop hρ0 hρ1 hA'_hol
      hA'_nonpos hgs_ne_A'
    have heq_fn : (fun t : ℝ ↦ Dynamics.sftTopologicalPressure T (t • A')) =
        fun t : ℝ ↦ Dynamics.sftTopologicalPressure T (t • A) := by
      ext t; rw [hP_shift t, hmA, mul_zero, sub_zero]
    rw [heq_fn] at htA'
    exact tendsto_nhds_unique htA' htA
  have h_upper : subshiftEntropy T (aubrySet T A) ≤ Dynamics.groundStateEntropy T A := by
    rw [← hgs_ent_eq, subshiftEntropy_def, Dynamics.groundStateEntropy_def]
    refine le_csInf (Set.Nonempty.image _ ⟨1, Set.mem_Ici.mpr le_rfl⟩) ?_
    rintro _ ⟨n, hn1, rfl⟩
    refine (csInf_le (bddBelow_subshiftWordCount ⟨x₀, hx₀⟩) ⟨n, hn1, rfl⟩).trans ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    refine Real.log_le_log (Nat.cast_pos.mpr (one_le_subshiftWordCount ⟨x₀, hx₀⟩ n)) ?_
    rw [subshiftWordCount_def, Dynamics.groundStateWordCount_def,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hinj : Function.Injective (fun w : {w : Fin n → ι // IsSubshiftWord T (aubrySet T A) n w} ↦
        (⟨w.1, by
          obtain ⟨y, hyA, hyw⟩ := w.2
          exact ⟨y, haubry_sub_gs' hyA, hyw⟩⟩ :
          {w : Fin n → ι // Dynamics.IsGroundStateWord T A' n w})) :=
      fun _ _ h ↦ Subtype.ext (congrArg
        (fun u : {w : Fin n → ι // Dynamics.IsGroundStateWord T A' n w} ↦ u.1) h)
    exact Nat.cast_le.mpr (Fintype.card_le_of_injective _ hinj)
  obtain ⟨μ, herg, hmax, hent_ge⟩ := exists_ergodic_maxEntropy_maximizing hprim hA hA_nonpos hmA
  obtain ⟨C, ⟨y₀, hy₀, rfl⟩, hsuppC⟩ :=
    support_ergodic_maximizing_subset_irreducibleComponent hA hA_nonpos hmA herg hmax
  have hC_sub : {z | aubryRel T A y₀ z} ⊆ aubrySet T A := fun z hz ↦
    mem_aubrySet_right_of_aubryRel hA hA_nonpos hz
  have h_lower : Dynamics.groundStateEntropy T A ≤ subshiftEntropy T (aubrySet T A) :=
    hent_ge.trans ((kolmogorovSinaiEntropy_le_subshiftEntropy_of_support herg.1
      hsuppC).trans (subshiftEntropy_le_subshiftEntropy_of_subset
        hC_sub ⟨y₀, aubryRel_refl_of_mem_aubrySet hy₀⟩))
  exact le_antisymm h_upper h_lower

/-- Every irreducible component $\Omega_j$ of $\Omega$ satisfies $h_{\mathrm{top}}(\Omega_j) \le h$
(Section 1.2, lines 287–289; Section 3.1, line 817). -/
theorem subshiftEntropy_irreducibleComponent_le_groundStateEntropy [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) (hmA : Dynamics.maxErgodicAverage T A = 0)
    {C : Set (Dynamics.OneSidedMarkovSpace T)} (hC : IsIrreducibleComponent T A C) :
    subshiftEntropy T C ≤ Dynamics.groundStateEntropy T A := by
  obtain ⟨x₀, hx₀, rfl⟩ := hC
  have hC_ne : ({y | aubryRel T A x₀ y}).Nonempty := ⟨x₀, aubryRel_refl_of_mem_aubrySet hx₀⟩
  have hC_sub : {y | aubryRel T A x₀ y} ⊆ aubrySet T A := fun z hz ↦
    mem_aubrySet_right_of_aubryRel hA hA_nonpos hz
  exact (subshiftEntropy_le_subshiftEntropy_of_subset hC_sub hC_ne).trans_eq
    (subshiftEntropy_aubrySet_eq_groundStateEntropy hprim hA hA_nonpos hmA)

/-- Existence of an irreducible component $\Omega_i$ of $\Omega$ achieving the maximal entropy
$h_{\mathrm{top}}(\Omega_i) = h$ (Section 1.2, lines 287–289; Section 3.1, line 817). -/
theorem exists_irreducibleComponent_entropy_eq [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {A : Dynamics.OneSidedMarkovSpace T → ℝ}
    (hA : Dynamics.IsOneSidedHolder (1 / 2) A)
    (hA_nonpos : ∀ x, A x ≤ 0) (hmA : Dynamics.maxErgodicAverage T A = 0) :
    ∃ C : Set (Dynamics.OneSidedMarkovSpace T),
      IsIrreducibleComponent T A C ∧
      subshiftEntropy T C = Dynamics.groundStateEntropy T A := by
  obtain ⟨μ, herg, hmax, hent_ge⟩ := exists_ergodic_maxEntropy_maximizing hprim hA hA_nonpos hmA
  obtain ⟨C, hC, hsuppC⟩ :=
    support_ergodic_maximizing_subset_irreducibleComponent hA hA_nonpos hmA herg hmax
  refine ⟨C, hC, le_antisymm
    (subshiftEntropy_irreducibleComponent_le_groundStateEntropy hprim hA hA_nonpos hmA hC) ?_⟩
  exact hent_ge.trans (kolmogorovSinaiEntropy_le_subshiftEntropy_of_support
    herg.1 hsuppC)

end GroundStateEntropyDecomposition

end Papers.arxiv_2501_10932
