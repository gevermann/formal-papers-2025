module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mary Chriselda Antony Oliver, Emmanuel
   Hartman, Tom Needham, "Conic Formulations of Transport Metrics for Unbalanced Measure
   Networks and Hypernetworks", arXiv:2508.10888 (v2), https://arxiv.org/abs/2508.10888. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_10888/README.md.
-/

public import Papers.arxiv_2508_10888.Defs

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Séjourné–Vialard–Peyré Equivalence for Conic Gromov–Wasserstein

Formalizes Section 3.3 (Proposition 1) of `arXiv:2508.10888v2` under standard Lean axioms,
establishing that `cgwDist (1 / 2) Ω` coincides with the Séjourné–Vialard–Peyré conic
Gromov–Wasserstein distance `cgwSVPDist Ω` for compact metric measure spaces.

## Source correspondence

- `CGW_arXiv_revised.tex` (`arXiv:2508.10888v2`):
  - Section 3.3, Proposition 1: `cgwDist_half_eq_cgwSVPDist`.

## Formalization Notes

None in Section 3.3.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_10888

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

universe u v

/-! ### Proposition 1: Equivalence with `CGW_SVP` at `δ = 1 / 2` -/

private lemma rnDeriv_prod_ae_eq_sigmaFinite {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ σA : Measure A} {ν σB : Measure B} [IsFiniteMeasure μ] [SigmaFinite σA]
    [IsFiniteMeasure ν] [SigmaFinite σB] (hμ : μ ≪ σA) (hν : ν ≪ σB) :
    (μ.prod ν).rnDeriv (σA.prod σB) =ᵐ[σA.prod σB]
      fun p ↦ μ.rnDeriv σA p.1 * ν.rnDeriv σB p.2 := by
  let f : A × B → ℝ≥0∞ := fun p ↦ μ.rnDeriv σA p.1 * ν.rnDeriv σB p.2
  have hf : Measurable f := ((Measure.measurable_rnDeriv _ _).comp measurable_fst).mul
    ((Measure.measurable_rnDeriv _ _).comp measurable_snd)
  have hwith : μ.prod ν = (σA.prod σB).withDensity f := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.prod_prod, withDensity_apply _ (hs.prod ht), setLIntegral_prod f hf.aemeasurable]
    simp_rw [show ∀ a, ∫⁻ b in t, f (a, b) ∂σB = μ.rnDeriv σA a * ν t from fun a ↦ by
      dsimp only [f]; rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
        Measure.setLIntegral_rnDeriv hν]]
    rw [lintegral_mul_const _ (Measure.measurable_rnDeriv _ _), Measure.setLIntegral_rnDeriv hμ]
  exact hwith ▸ Measure.rnDeriv_withDensity (σA.prod σB) hf

private lemma hellingerPairing_eq_of_ac_sigmaFinite {Z : Type*} [MeasurableSpace Z]
    {Φ : Z → ℝ} {μ ν γ : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite γ]
    (hμγ : μ ≪ γ) (hνγ : ν ≪ γ) :
    hellingerPairing Φ μ ν =
      ∫ z, Φ z * Real.sqrt (μ.rnDeriv γ z).toReal * Real.sqrt (ν.rnDeriv γ z).toReal ∂γ := by
  set σ : Measure Z := μ + ν
  have hμσ : μ ≪ σ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hνσ : ν ≪ σ := (Measure.le_add_left le_rfl).absolutelyContinuous
  rw [hellingerPairing_def, ← MeasureTheory.integral_rnDeriv_smul (hμγ.add_left hνγ)
    (f := fun z ↦ Φ z * Real.sqrt (μ.rnDeriv σ z).toReal * Real.sqrt (ν.rnDeriv σ z).toReal)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := γ) hμσ,
    Measure.rnDeriv_mul_rnDeriv (κ := γ) hνσ] with z hz0 hz1
  dsimp only [smul_eq_mul]
  rw [show (μ.rnDeriv γ z).toReal = (μ.rnDeriv σ z).toReal * (σ.rnDeriv γ z).toReal by
      rw [← hz0, Pi.mul_apply, ENNReal.toReal_mul],
    show (ν.rnDeriv γ z).toReal = (ν.rnDeriv σ z).toReal * (σ.rnDeriv γ z).toReal by
      rw [← hz1, Pi.mul_apply, ENNReal.toReal_mul],
    Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]
  linear_combination -(Φ z * Real.sqrt (μ.rnDeriv σ z).toReal * Real.sqrt (ν.rnDeriv σ z).toReal) *
    Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := σ.rnDeriv γ z))

private lemma measurable_conePairKernel {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace (X × X)]
    [OpensMeasurableSpace (Y × Y)] {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω) :
    Measurable fun q : (X × Y) × (X × Y) ↦
      Ω (|dist q.1.1 q.2.1 - dist q.1.2 q.2.2| / (2 * (1 / 2))) :=
  hΩ.measurable.comp ((continuous_abs.measurable.comp ((continuous_dist.measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).sub
    (continuous_dist.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))))).div_const _)

private lemma svpLoss_eq_prodHellingerPairing {Ω : ℝ → ℝ}
    [hΩm : Fact (IsMetricConeKernel (1 / 2) Ω)]
    {MX : MetricMeasureSpace.{u}} {MY : MetricMeasureSpace.{v}}
    {α : Measure (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier)}
    (hα : IsSVPConicCoupling Ω MX MY α) (x₀ : MX.Carrier) (y₀ : MY.Carrier) :
    let α₀ := α.withDensity (fun p ↦ ENNReal.ofReal (p.1.rad ^ 2))
    let α₁ := α.withDensity (fun p ↦ ENNReal.ofReal (p.2.rad ^ 2))
    IsFiniteMeasure α₀ ∧ IsFiniteMeasure α₁ ∧
    svpLoss Ω MX MY α = MX.μ.real univ ^ 2 + MY.μ.real univ ^ 2 -
      2 * prodHellingerPairing
        (fun pq : (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier) ×
            (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier) ↦
          Ω |dist (pq.1.1.dir x₀) (pq.2.1.dir x₀) - dist (pq.1.2.dir y₀) (pq.2.2.dir y₀)|)
        α₀ α₁ α₀ α₁ := by
  intro α₀ α₁; obtain ⟨_, hα_x, hα_y⟩ := isSVPConicCoupling_iff.1 hα
  have hmx_univ : α₀ univ = MX.μ univ := by
    have hm := congrArg (· univ) (hα_x x₀)
    have hdir : Measurable (fun p : ConeSpace (1 / 2) Ω MX.Carrier ×
        ConeSpace (1 / 2) Ω MY.Carrier ↦ p.1.dir x₀) :=
      (ConeSpace.measurable_dir x₀).comp measurable_fst
    rwa [Measure.map_apply hdir .univ, preimage_univ] at hm
  have hmy_univ : α₁ univ = MY.μ univ := by
    have hm := congrArg (· univ) (hα_y y₀)
    have hdir : Measurable (fun p : ConeSpace (1 / 2) Ω MX.Carrier ×
        ConeSpace (1 / 2) Ω MY.Carrier ↦ p.2.dir y₀) :=
      (ConeSpace.measurable_dir y₀).comp measurable_snd
    rwa [Measure.map_apply hdir .univ, preimage_univ] at hm
  have hfin0 : IsFiniteMeasure α₀ := ⟨hmx_univ ▸ measure_lt_top MX.μ univ⟩
  have hfin1 : IsFiniteMeasure α₁ := ⟨hmy_univ ▸ measure_lt_top MY.μ univ⟩
  refine ⟨hfin0, hfin1, ?_⟩
  have hα₀_ac : α₀ ≪ α := withDensity_absolutelyContinuous _ _
  have hα₁_ac : α₁ ≪ α := withDensity_absolutelyContinuous _ _
  have hr0 : α₀.rnDeriv α =ᵐ[α] fun p ↦ ENNReal.ofReal (p.1.rad ^ 2) :=
    Measure.rnDeriv_withDensity α
      ((ConeSpace.measurable_rad.comp measurable_fst).pow_const 2).ennreal_ofReal
  have hr1 : α₁.rnDeriv α =ᵐ[α] fun p ↦ ENNReal.ofReal (p.2.rad ^ 2) :=
    Measure.rnDeriv_withDensity α
      ((ConeSpace.measurable_rad.comp measurable_snd).pow_const 2).ennreal_ofReal
  have ha0 : (fun p ↦ (α₀.rnDeriv α p).toReal) =ᵐ[α] fun p ↦ p.1.rad ^ 2 :=
    hr0.mono fun _ hp ↦ by dsimp only; rw [hp, ENNReal.toReal_ofReal (sq_nonneg _)]
  have ha1 : (fun p ↦ (α₁.rnDeriv α p).toReal) =ᵐ[α] fun p ↦ p.2.rad ^ 2 :=
    hr1.mono fun _ hp ↦ by dsimp only; rw [hp, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hrad0 : Integrable (fun p ↦ p.1.rad ^ 2) α := Measure.integrable_toReal_rnDeriv.congr ha0
  have hrad1 : Integrable (fun p ↦ p.2.rad ^ 2) α := Measure.integrable_toReal_rnDeriv.congr ha1
  have hint0 : ∫ p, p.1.rad ^ 2 ∂α = MX.μ.real univ := by
    rw [← integral_congr_ae ha0, Measure.integral_toReal_rnDeriv hα₀_ac, Measure.real_def,
      hmx_univ]; rfl
  have hint1 : ∫ p, p.2.rad ^ 2 ∂α = MY.μ.real univ := by
    rw [← integral_congr_ae ha1, Measure.integral_toReal_rnDeriv hα₁_ac, Measure.real_def,
      hmy_univ]; rfl
  have hΩ := hΩm.out.isConeKernel
  let πXY : ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier →
      MX.Carrier × MY.Carrier := fun p ↦ (p.1.dir x₀, p.2.dir y₀)
  have hπXY : Measurable πXY := ((ConeSpace.measurable_dir x₀).comp measurable_fst).prodMk
    ((ConeSpace.measurable_dir y₀).comp measurable_snd)
  let Φ : (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier) ×
      (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier) → ℝ :=
    fun pq ↦ Ω |dist (pq.1.1.dir x₀) (pq.2.1.dir x₀) - dist (pq.1.2.dir y₀) (pq.2.2.dir y₀)|
  have hΦ_meas : Measurable Φ := by
    have heq : Φ = (fun q : (MX.Carrier × MY.Carrier) × (MX.Carrier × MY.Carrier) ↦
        Ω (|dist q.1.1 q.2.1 - dist q.1.2 q.2.2| / (2 * (1 / 2)))) ∘ Prod.map πXY πXY := by
      ext pq; simp [Φ, πXY]
    exact heq ▸ (measurable_conePairKernel hΩ).comp (hπXY.prodMap hπXY)
  have hae_cr : (fun pq ↦ Φ pq * Real.sqrt ((α₀.prod α₀).rnDeriv (α.prod α) pq).toReal *
        Real.sqrt ((α₁.prod α₁).rnDeriv (α.prod α) pq).toReal) =ᵐ[α.prod α]
      fun pq ↦ Φ pq * (pq.1.1.rad * pq.2.1.rad) * (pq.1.2.rad * pq.2.2.rad) := by
    filter_upwards [rnDeriv_prod_ae_eq_sigmaFinite hα₀_ac hα₀_ac,
      rnDeriv_prod_ae_eq_sigmaFinite hα₁_ac hα₁_ac, Measure.quasiMeasurePreserving_fst.ae hr0,
      Measure.quasiMeasurePreserving_snd.ae hr0, Measure.quasiMeasurePreserving_fst.ae hr1,
      Measure.quasiMeasurePreserving_snd.ae hr1] with pq hp0 hp1 hr01 hr02 hr11 hr12
    rw [hp0, hp1, hr01, hr02, hr11, hr12, ENNReal.toReal_mul, ENNReal.toReal_mul,
      Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq pq.1.1.rad_nonneg,
      Real.sqrt_sq pq.2.1.rad_nonneg, Real.sqrt_sq pq.1.2.rad_nonneg,
      Real.sqrt_sq pq.2.2.rad_nonneg]
  have hpair : prodHellingerPairing Φ α₀ α₁ α₀ α₁ =
      ∫ pq, Φ pq * (pq.1.1.rad * pq.2.1.rad) * (pq.1.2.rad * pq.2.2.rad) ∂(α.prod α) := by
    rw [prodHellingerPairing_eq_hellingerPairing_prod hΦ_meas (fun _ ↦ hΩ.nonneg _),
      hellingerPairing_eq_of_ac_sigmaFinite (hα₀_ac.prod hα₀_ac) (hα₁_ac.prod hα₁_ac)]
    exact integral_congr_ae hae_cr
  have hcross_int := (integrable_hellinger_integrand hΦ_meas
    (fun _ ↦ by dsimp only [Φ]; rw [abs_of_nonneg (hΩ.nonneg _)]; exact hΩ.le_one _)
    (α₀.prod α₀) (α₁.prod α₁) (α.prod α)).congr hae_cr
  have hpt : (fun pq : (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier) ×
      (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier) ↦
      genConeDist (1 / 2) Ω (.mkPoint (conePairDist pq.1.1 pq.2.1) (pq.1.1.rad * pq.2.1.rad))
        (.mkPoint (conePairDist pq.1.2 pq.2.2) (pq.1.2.rad * pq.2.2.rad)) ^ 2) =
      fun pq ↦ (pq.1.1.rad ^ 2 * pq.2.1.rad ^ 2 + pq.1.2.rad ^ 2 * pq.2.2.rad ^ 2) -
        2 * (Φ pq * (pq.1.1.rad * pq.2.1.rad) * (pq.1.2.rad * pq.2.2.rad)) := funext fun pq ↦ by
    rw [mkPoint_conePairDist_eq_dir x₀, mkPoint_conePairDist_eq_dir y₀,
      genConeDist_mkPoint_sq hΩ (1 / 2) _ _ (mul_nonneg pq.1.1.rad_nonneg pq.2.1.rad_nonneg)
        (mul_nonneg pq.1.2.rad_nonneg pq.2.2.rad_nonneg),
      Real.dist_eq, show 2 * (1 / 2 : ℝ) = 1 by norm_num, div_one,
      show 4 * (1 / 2 : ℝ) ^ 2 = 1 by norm_num, one_mul]; dsimp only [Φ]; ring
  rw [svpLoss_def, hpt,
    integral_sub ((hrad0.mul_prod hrad0).fun_add (hrad1.mul_prod hrad1)) (hcross_int.const_mul 2),
    integral_add (hrad0.mul_prod hrad0) (hrad1.mul_prod hrad1), integral_const_mul,
    integral_prod_mul (μ := α) (ν := α) (fun p ↦ p.1.rad ^ 2) (fun p ↦ p.1.rad ^ 2),
    integral_prod_mul (μ := α) (ν := α) (fun p ↦ p.2.rad ^ 2) (fun p ↦ p.2.rad ^ 2),
    hint0, hint1, ← sq, ← sq, hpair]

private lemma map_coneProj_dir {Z A : Type*} [MeasurableSpace Z] [PseudoMetricSpace A]
    [MeasurableSpace A] [BorelSpace A] {δ : ℝ} {Ω : ℝ → ℝ} [Fact (IsMetricConeKernel δ Ω)]
    {η γ : Measure Z} [IsFiniteMeasure η] [IsFiniteMeasure γ] (hηγ : η ≪ γ)
    {W : Type*} [MeasurableSpace W] {T : Z → W} (hT : Measurable T)
    {proj : W → ConeSpace δ Ω A} (hproj : Measurable proj) {m : Z → A} (hm : Measurable m)
    (a₀ : A) (hpt : ∀ z, proj (T z) = ConeSpace.mkPoint (m z) (Real.sqrt (η.rnDeriv γ z).toReal)) :
    ((γ.map T).withDensity (fun w ↦ ENNReal.ofReal ((proj w).rad ^ 2))).map
        (fun w ↦ (proj w).dir a₀) = η.map m := by
  have : η.HaveLebesgueDecomposition γ := Measure.haveLebesgueDecomposition_of_sigmaFinite η γ
  ext s hs
  have hdir_m : Measurable (fun w ↦ (proj w).dir a₀) := (ConeSpace.measurable_dir a₀).comp hproj
  have hrad_m : Measurable (fun w ↦ ENNReal.ofReal ((proj w).rad ^ 2)) :=
    ((ConeSpace.measurable_rad.comp hproj).pow_const 2).ennreal_ofReal
  rw [Measure.map_apply hdir_m hs, withDensity_apply _ (hdir_m hs),
    setLIntegral_map (hdir_m hs) hrad_m hT, ← lintegral_indicator ((hdir_m hs).preimage hT),
    Measure.map_apply hm hs, ← Measure.setLIntegral_rnDeriv hηγ, ← lintegral_indicator (hm hs)]
  refine lintegral_congr_ae ?_; filter_upwards [Measure.rnDeriv_lt_top η γ] with z hz
  have hrad : ENNReal.ofReal ((proj (T z)).rad ^ 2) = η.rnDeriv γ z := by
    rw [hpt z, ConeSpace.rad_mkPoint (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hz.ne]
  by_cases hr0 : η.rnDeriv γ z = 0
  · classical rw [indicator_apply, indicator_apply, hrad, hr0]; split_ifs <;> rfl
  · have hdir : (proj (T z)).dir a₀ = m z :=
      (hpt z) ▸ ConeSpace.dir_mkPoint_of_pos a₀ (Real.sqrt_pos.2 (ENNReal.toReal_pos hr0 hz.ne))
    by_cases hzs : m z ∈ s <;> simp [hzs, hdir, hrad]

private lemma isSVPConicCoupling_of_semiCoupling (Ω : ℝ → ℝ)
    [hΩm : Fact (IsMetricConeKernel (1 / 2) Ω)] [hΩc : Fact (ContinuousOn Ω (Set.Ici 0))]
    {MX : MetricMeasureSpace.{u}} {MY : MetricMeasureSpace.{v}}
    {γ₀ γ₁ : Measure (MX.Carrier × MY.Carrier)} (hγ : IsHeteroSemiCoupling γ₀ γ₁ MX.μ MY.μ) :
    let T : MX.Carrier × MY.Carrier →
        ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier :=
      fun z ↦ (ConeSpace.mkPoint z.1 (Real.sqrt (γ₀.rnDeriv (γ₀ + γ₁) z).toReal),
        ConeSpace.mkPoint z.2 (Real.sqrt (γ₁.rnDeriv (γ₀ + γ₁) z).toReal))
    Measurable T ∧ IsSVPConicCoupling Ω MX MY ((γ₀ + γ₁).map T) ∧
      svpLoss Ω MX MY ((γ₀ + γ₁).map T) =
        cgwLoss (1 / 2) Ω MX.toMeasureNetwork MY.toMeasureNetwork γ₀ γ₁ := by
  set γ := γ₀ + γ₁; have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  have : IsFiniteMeasure γ := inferInstance
  let T : MX.Carrier × MY.Carrier →
      ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier := fun z ↦
    (ConeSpace.mkPoint z.1 (Real.sqrt (γ₀.rnDeriv γ z).toReal),
      ConeSpace.mkPoint z.2 (Real.sqrt (γ₁.rnDeriv γ z).toReal))
  have hT : Measurable T :=
    ((ConeSpace.measurable_mkPoint (X := MX.Carrier) hΩc.out).comp
      (measurable_fst.prodMk (Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt)).prodMk
    ((ConeSpace.measurable_mkPoint (X := MY.Carrier) hΩc.out).comp
      (measurable_snd.prodMk (Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt))
  have : IsFiniteMeasure (γ.map T) := Measure.isFiniteMeasure_map γ T
  inhabit MX.Carrier; inhabit MY.Carrier
  have hα : IsSVPConicCoupling Ω MX MY (γ.map T) := isSVPConicCoupling_of_point default default
    ((map_coneProj_dir (Measure.le_add_right le_rfl).absolutelyContinuous hT measurable_fst
      measurable_fst default (fun _ ↦ rfl)).trans hγ.fst_eq)
    ((map_coneProj_dir (Measure.le_add_left le_rfl).absolutelyContinuous hT measurable_snd
      measurable_snd default (fun _ ↦ rfl)).trans hγ.snd_eq)
  have hloss_eq : svpLoss Ω MX MY (γ.map T) =
      cgwLoss (1 / 2) Ω MX.toMeasureNetwork MY.toMeasureNetwork γ₀ γ₁ := by
    let x₀ : MX.Carrier := default; let y₀ : MY.Carrier := default
    have hΩ := hΩm.out.isConeKernel
    obtain ⟨_, _, hsvp⟩ := svpLoss_eq_prodHellingerPairing hα x₀ y₀
    have hdir0 : (γ.map T).withDensity (fun p ↦ ENNReal.ofReal (p.1.rad ^ 2)) ≪ γ.map T :=
      withDensity_absolutelyContinuous _ _
    have hdir1 : (γ.map T).withDensity (fun p ↦ ENNReal.ofReal (p.2.rad ^ 2)) ≪ γ.map T :=
      withDensity_absolutelyContinuous _ _
    let Φ : (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier) ×
        (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier) → ℝ :=
      fun pq ↦ Ω |dist (pq.1.1.dir x₀) (pq.2.1.dir x₀) - dist (pq.1.2.dir y₀) (pq.2.2.dir y₀)|
    let πXY : ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier →
        MX.Carrier × MY.Carrier := fun p ↦ (p.1.dir x₀, p.2.dir y₀)
    have hπXY : Measurable πXY := ((ConeSpace.measurable_dir x₀).comp measurable_fst).prodMk
      ((ConeSpace.measurable_dir y₀).comp measurable_snd)
    have hΦm : Measurable Φ := (show Φ = (fun q : (MX.Carrier × MY.Carrier) ×
        (MX.Carrier × MY.Carrier) ↦ Ω (|dist q.1.1 q.2.1 - dist q.1.2 q.2.2| / (2 * (1 / 2)))) ∘
        Prod.map πXY πXY from funext fun pq ↦ by simp [Φ, πXY]) ▸
      (measurable_conePairKernel hΩ).comp (hπXY.prodMap hπXY)
    have hr0 : ((γ.map T).withDensity fun p ↦ ENNReal.ofReal (p.1.rad ^ 2)).rnDeriv (γ.map T)
        =ᵐ[γ.map T] fun p ↦ ENNReal.ofReal (p.1.rad ^ 2) :=
      Measure.rnDeriv_withDensity (γ.map T)
        ((ConeSpace.measurable_rad.comp measurable_fst).pow_const 2).ennreal_ofReal
    have hr1 : ((γ.map T).withDensity fun p ↦ ENNReal.ofReal (p.2.rad ^ 2)).rnDeriv (γ.map T)
        =ᵐ[γ.map T] fun p ↦ ENNReal.ofReal (p.2.rad ^ 2) :=
      Measure.rnDeriv_withDensity (γ.map T)
        ((ConeSpace.measurable_rad.comp measurable_snd).pow_const 2).ennreal_ofReal
    have hqmp := hT.quasiMeasurePreserving γ
    let K_net : (MX.Carrier × MY.Carrier) × (MX.Carrier × MY.Carrier) → ℝ := fun q ↦
      Ω (|dist q.1.1 q.2.1 - dist q.1.2 q.2.2| / (2 * (1 / 2)))
    have hp_eq : prodHellingerPairing Φ
        ((γ.map T).withDensity fun p ↦ ENNReal.ofReal (p.1.rad ^ 2))
        ((γ.map T).withDensity fun p ↦ ENNReal.ofReal (p.2.rad ^ 2))
        ((γ.map T).withDensity fun p ↦ ENNReal.ofReal (p.1.rad ^ 2))
        ((γ.map T).withDensity fun p ↦ ENNReal.ofReal (p.2.rad ^ 2)) =
        prodHellingerPairing K_net γ₀ γ₁ γ₀ γ₁ := by
      rw [prodHellingerPairing_eq_of_ac hΦm (fun _ ↦ hΩ.nonneg _) hdir0 hdir1 hdir0 hdir1]
      have hm_int : Measurable fun pq : (ConeSpace (1 / 2) Ω MX.Carrier ×
            ConeSpace (1 / 2) Ω MY.Carrier) ×
          (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier) ↦
          Φ pq * (Real.sqrt (((γ.map T).withDensity fun p ↦ ENNReal.ofReal (p.1.rad ^ 2)).rnDeriv
              (γ.map T) pq.1).toReal *
            Real.sqrt (((γ.map T).withDensity fun p ↦ ENNReal.ofReal (p.1.rad ^ 2)).rnDeriv
              (γ.map T) pq.2).toReal) *
          (Real.sqrt (((γ.map T).withDensity fun p ↦ ENNReal.ofReal (p.2.rad ^ 2)).rnDeriv
              (γ.map T) pq.1).toReal *
            Real.sqrt (((γ.map T).withDensity fun p ↦ ENNReal.ofReal (p.2.rad ^ 2)).rnDeriv
              (γ.map T) pq.2).toReal) :=
        (hΦm.mul (((Measure.measurable_rnDeriv _ _).comp measurable_fst).ennreal_toReal.sqrt.mul
          ((Measure.measurable_rnDeriv _ _).comp measurable_snd).ennreal_toReal.sqrt)).mul
          (((Measure.measurable_rnDeriv _ _).comp measurable_fst).ennreal_toReal.sqrt.mul
            ((Measure.measurable_rnDeriv _ _).comp measurable_snd).ennreal_toReal.sqrt)
      rw [Measure.map_prod_map γ γ hT hT,
        integral_map (hT.prodMap hT).aemeasurable hm_int.aestronglyMeasurable,
        prodHellingerPairing_def]
      refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hqmp.ae hr0),
        Measure.quasiMeasurePreserving_snd.ae (hqmp.ae hr0),
        Measure.quasiMeasurePreserving_fst.ae (hqmp.ae hr1),
        Measure.quasiMeasurePreserving_snd.ae (hqmp.ae hr1)] with q h01 h02 h11 h12
      dsimp only [Prod.map]; rw [h01, h02, h11, h12]
      simp only [ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (T _).1.rad_nonneg,
        Real.sqrt_sq (T _).2.rad_nonneg]
      have hs0 : (T q.1).1.rad * (T q.2).1.rad =
          Real.sqrt (γ₀.rnDeriv γ q.1).toReal * Real.sqrt (γ₀.rnDeriv γ q.2).toReal := by
        dsimp only [T]; rw [ConeSpace.rad_mkPoint (Real.sqrt_nonneg _),
          ConeSpace.rad_mkPoint (Real.sqrt_nonneg _)]
      have hs1 : (T q.1).2.rad * (T q.2).2.rad =
          Real.sqrt (γ₁.rnDeriv γ q.1).toReal * Real.sqrt (γ₁.rnDeriv γ q.2).toReal := by
        dsimp only [T]; rw [ConeSpace.rad_mkPoint (Real.sqrt_nonneg _),
          ConeSpace.rad_mkPoint (Real.sqrt_nonneg _)]
      rw [hs0, hs1]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (γ₀.rnDeriv γ q.1).toReal) with h | h01p
      · simp [← h, γ]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (γ₀.rnDeriv γ q.2).toReal) with h | h02p
      · simp [← h, γ]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (γ₁.rnDeriv γ q.1).toReal) with h | h11p
      · simp [← h, γ]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (γ₁.rnDeriv γ q.2).toReal) with h | h12p
      · simp [← h, γ]
      rw [show Φ (T q.1, T q.2) = K_net q by
        dsimp only [Φ, K_net, T]; rw [ConeSpace.dir_mkPoint_of_pos _ (Real.sqrt_pos.2 h01p),
          ConeSpace.dir_mkPoint_of_pos _ (Real.sqrt_pos.2 h02p),
          ConeSpace.dir_mkPoint_of_pos _ (Real.sqrt_pos.2 h11p),
          ConeSpace.dir_mkPoint_of_pos _ (Real.sqrt_pos.2 h12p),
          show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one]]
    have hnet := cgwLoss_eq_prodHellingerPairing
      (NX := MX.toMeasureNetwork) (NY := MY.toMeasureNetwork) (1 / 2) hΩ hγ
    rw [show cgwDistortionKernel (1 / 2) Ω MX.toMeasureNetwork MY.toMeasureNetwork = K_net from
      funext fun q ↦ by rw [cgwDistortionKernel_apply]; rfl,
      show (4 : ℝ) * (1 / 2) ^ 2 = 1 by norm_num, one_mul,
      show (8 : ℝ) * (1 / 2) ^ 2 = 2 by norm_num] at hnet
    rw [hsvp, hp_eq, hnet]; rfl
  exact ⟨hT, hα, hloss_eq⟩

/-- Equivalence of `cgwDist (1 / 2) Ω` and `cgwSVPDist Ω` for compact metric measure spaces and any
metric cone kernel `(1 / 2, Ω)` continuous on `[0, ∞)`. -/
theorem cgwDist_half_eq_cgwSVPDist (Ω : ℝ → ℝ) [hΩm : Fact (IsMetricConeKernel (1 / 2) Ω)]
    [hΩc : Fact (ContinuousOn Ω (Set.Ici 0))]
    (MX : MetricMeasureSpace.{u}) (MY : MetricMeasureSpace.{v}) :
    cgwDist (1 / 2) Ω MX.toMeasureNetwork MY.toMeasureNetwork = cgwSVPDist Ω MX MY := by
  have hΩ := hΩm.out.isConeKernel; inhabit MX.Carrier; inhabit MY.Carrier
  have : Nonempty MX.toMeasureNetwork.Carrier := MX.nonemptyCarrier
  have : Nonempty MY.toMeasureNetwork.Carrier := MY.nonemptyCarrier
  have hge :
      cgwSVPDist Ω MX MY ^ 2 ≤ cgwDist (1 / 2) Ω MX.toMeasureNetwork MY.toMeasureNetwork ^ 2 :=
    le_cgwDist_sq_of_forall (1 / 2) Ω MX.toMeasureNetwork MY.toMeasureNetwork fun γ₀ γ₁ hγ ↦
      (isSVPConicCoupling_of_semiCoupling Ω hγ).2.2 ▸
        cgwSVPDist_sq_le_svpLoss (isSVPConicCoupling_of_semiCoupling Ω hγ).2.1
  have hle :
      cgwDist (1 / 2) Ω MX.toMeasureNetwork MY.toMeasureNetwork ^ 2 ≤ cgwSVPDist Ω MX MY ^ 2 := by
    have hne : ∃ α, IsSVPConicCoupling Ω MX MY α :=
      let ⟨_, _, hγ⟩ := exists_isHeteroSemiCoupling MX.μ MY.μ
      ⟨_, (isSVPConicCoupling_of_semiCoupling Ω hγ).2.1⟩
    refine le_cgwSVPDist_sq_of_forall hne fun α hα ↦ ?_
    obtain ⟨hfin0, hfin1, hsvp⟩ := svpLoss_eq_prodHellingerPairing hα default default
    set α₀ := α.withDensity (fun p ↦ ENNReal.ofReal (p.1.rad ^ 2))
    set α₁ := α.withDensity (fun p ↦ ENNReal.ofReal (p.2.rad ^ 2))
    let πXY : ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier →
        MX.Carrier × MY.Carrier := fun p ↦ (p.1.dir default, p.2.dir default)
    have hπXY : Measurable πXY := ((ConeSpace.measurable_dir default).comp measurable_fst).prodMk
      ((ConeSpace.measurable_dir default).comp measurable_snd)
    let γ₀ : Measure (MX.Carrier × MY.Carrier) := α₀.map πXY
    let γ₁ : Measure (MX.Carrier × MY.Carrier) := α₁.map πXY
    obtain ⟨_, hα_x, hα_y⟩ := isSVPConicCoupling_iff.1 hα
    have hγ : IsHeteroSemiCoupling γ₀ γ₁ MX.μ MY.μ :=
      ⟨by change (α₀.map πXY).map Prod.fst = MX.μ; rw [Measure.map_map measurable_fst hπXY]
          exact hα_x default,
       by change (α₁.map πXY).map Prod.snd = MY.μ; rw [Measure.map_map measurable_snd hπXY]
          exact hα_y default⟩
    let Φ : (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier) ×
        (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier) → ℝ := fun pq ↦
      Ω |dist (pq.1.1.dir default) (pq.2.1.dir default) -
        dist (pq.1.2.dir default) (pq.2.2.dir default)|
    let K_net : (MX.Carrier × MY.Carrier) × (MX.Carrier × MY.Carrier) → ℝ := fun q ↦
      Ω (|dist q.1.1 q.2.1 - dist q.1.2 q.2.2| / (2 * (1 / 2)))
    have hK_meas : Measurable K_net := measurable_conePairKernel hΩ
    have hΦ_eq : Φ = K_net ∘ Prod.map πXY πXY := by ext pq; simp [Φ, K_net, πXY]
    have hΦ_meas : Measurable Φ := hΦ_eq ▸ hK_meas.comp (hπXY.prodMap hπXY)
    set σ := α₀ + α₁; have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
    have hac0 : α₀.prod α₀ ≪ σ.prod σ := (Measure.le_add_right le_rfl).absolutelyContinuous.prod
      (Measure.le_add_right le_rfl).absolutelyContinuous
    have hac1 : α₁.prod α₁ ≪ σ.prod σ := (Measure.le_add_left le_rfl).absolutelyContinuous.prod
      (Measure.le_add_left le_rfl).absolutelyContinuous
    have hpush :=
      lintegral_sqrt_rnDeriv_mul_le_map hac0 hac1 (hπXY.prodMap hπXY) hK_meas.ennreal_ofReal
    have hmap0 : (α₀.prod α₀).map (Prod.map πXY πXY) = γ₀.prod γ₀ :=
      (Measure.map_prod_map _ _ hπXY hπXY).symm
    have hmap1 : (α₁.prod α₁).map (Prod.map πXY πXY) = γ₁.prod γ₁ :=
      (Measure.map_prod_map _ _ hπXY hπXY).symm
    have hmapσ : (σ.prod σ).map (Prod.map πXY πXY) = (γ₀ + γ₁).prod (γ₀ + γ₁) := by
      rw [← Measure.map_prod_map _ _ hπXY hπXY]
      change ((α₀ + α₁).map πXY).prod ((α₀ + α₁).map πXY) = _; rw [Measure.map_add α₀ α₁ hπXY]
    rw [hmap0, hmap1, hmapσ] at hpush
    have hbound :
        prodHellingerPairing Φ α₀ α₁ α₀ α₁ ≤ prodHellingerPairing K_net γ₀ γ₁ γ₀ γ₁ := by
      rw [prodHellingerPairing_eq_hellingerPairing_prod hΦ_meas (fun _ ↦ hΩ.nonneg _),
        prodHellingerPairing_eq_hellingerPairing_prod hK_meas (fun _ ↦ hΩ.nonneg _),
        hellingerPairing_eq_of_ac hΦ_meas (fun _ ↦ hΩ.nonneg _) hac0 hac1,
        hellingerPairing_eq_of_ac hK_meas (fun _ ↦ hΩ.nonneg _)
          ((Measure.le_add_right le_rfl).absolutelyContinuous.prod
            (Measure.le_add_right le_rfl).absolutelyContinuous)
          ((Measure.le_add_left le_rfl).absolutelyContinuous.prod
            (Measure.le_add_left le_rfl).absolutelyContinuous)]
      refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦
        mul_nonneg (mul_nonneg (hΩ.nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).1 ?_
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_hellinger_integrand hΦ_meas
            (fun _ ↦ by dsimp only [Φ]; rw [abs_of_nonneg (hΩ.nonneg _)]; exact hΩ.le_one _)
            (α₀.prod α₀) (α₁.prod α₁) (σ.prod σ))
          (Eventually.of_forall fun _ ↦ mul_nonneg (mul_nonneg (hΩ.nonneg _)
            (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)),
        ofReal_integral_eq_lintegral_ofReal (integrable_hellinger_integrand hK_meas
            (fun q ↦ by dsimp only [K_net]; rw [abs_of_nonneg (hΩ.nonneg _)]; exact hΩ.le_one _)
            (γ₀.prod γ₀) (γ₁.prod γ₁) ((γ₀ + γ₁).prod (γ₀ + γ₁)))
          (Eventually.of_forall fun _ ↦ mul_nonneg (mul_nonneg (hΩ.nonneg _)
            (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))]
      have hl1 : ∫⁻ pq, ENNReal.ofReal
            (Φ pq * Real.sqrt ((α₀.prod α₀).rnDeriv (σ.prod σ) pq).toReal *
              Real.sqrt ((α₁.prod α₁).rnDeriv (σ.prod σ) pq).toReal) ∂(σ.prod σ) =
          ∫⁻ pq, ENNReal.ofReal (Real.sqrt ((α₀.prod α₀).rnDeriv (σ.prod σ) pq).toReal *
              Real.sqrt ((α₁.prod α₁).rnDeriv (σ.prod σ) pq).toReal) *
            ENNReal.ofReal (K_net (Prod.map πXY πXY pq)) ∂(σ.prod σ) :=
        lintegral_congr_ae (Eventually.of_forall fun pq ↦ by
          change ENNReal.ofReal (Φ pq * _ * _) = _
          rw [hΦ_eq, Function.comp_apply, mul_assoc, ENNReal.ofReal_mul (hΩ.nonneg _), mul_comm])
      have hl2 : ∫⁻ q, ENNReal.ofReal
            (Real.sqrt ((γ₀.prod γ₀).rnDeriv ((γ₀ + γ₁).prod (γ₀ + γ₁)) q).toReal *
              Real.sqrt ((γ₁.prod γ₁).rnDeriv ((γ₀ + γ₁).prod (γ₀ + γ₁)) q).toReal) *
            ENNReal.ofReal (K_net q) ∂((γ₀ + γ₁).prod (γ₀ + γ₁)) =
          ∫⁻ q, ENNReal.ofReal (K_net q *
            Real.sqrt ((γ₀.prod γ₀).rnDeriv ((γ₀ + γ₁).prod (γ₀ + γ₁)) q).toReal *
            Real.sqrt ((γ₁.prod γ₁).rnDeriv ((γ₀ + γ₁).prod (γ₀ + γ₁)) q).toReal)
            ∂((γ₀ + γ₁).prod (γ₀ + γ₁)) :=
        lintegral_congr_ae (Eventually.of_forall fun q ↦ by
          change ENNReal.ofReal (_ * _) * ENNReal.ofReal (K_net q) =
            ENNReal.ofReal (K_net q * _ * _)
          rw [mul_assoc, ENNReal.ofReal_mul (hΩ.nonneg _), mul_comm])
      exact hl1 ▸ hl2 ▸ hpush
    have hnet := cgwLoss_eq_prodHellingerPairing
      (NX := MX.toMeasureNetwork) (NY := MY.toMeasureNetwork) (1 / 2) hΩ hγ
    rw [show cgwDistortionKernel (1 / 2) Ω MX.toMeasureNetwork MY.toMeasureNetwork = K_net from
      funext fun q ↦ by rw [cgwDistortionKernel_apply]; rfl] at hnet
    have hloss_le : cgwLoss (1 / 2) Ω MX.toMeasureNetwork MY.toMeasureNetwork γ₀ γ₁ ≤
        svpLoss Ω MX MY α := by
      rw [hnet, hsvp, show (4 : ℝ) * (1 / 2) ^ 2 = 1 by norm_num, one_mul,
        show (8 : ℝ) * (1 / 2) ^ 2 = 2 by norm_num]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hbound (by norm_num)) _
    exact (cgwDist_sq_le_cgwLoss (1 / 2) Ω hγ).trans hloss_le
  rw [← Real.sqrt_sq (cgwDist_nonneg (1 / 2) Ω _ _), ← Real.sqrt_sq (cgwSVPDist_nonneg Ω MX MY)]
  exact congrArg Real.sqrt (le_antisymm hle hge)

end Papers.arxiv_2508_10888
