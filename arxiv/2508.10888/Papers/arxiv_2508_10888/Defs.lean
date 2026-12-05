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

public import PaperLib.MeasureTheory.OptimalTransport.ConicTransport.ConeSpace
public import PaperLib.MeasureTheory.OptimalTransport.ConicTransport.TensorHellinger
public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.WeakIsomorphism
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Core Carriers, Conic Losses, and Transport Distances for Unbalanced Networks

Formalizes the foundational carriers, conic transport losses, Radon–Nikodym and Hellinger loss
formulas, dominating-measure invariance, and weak-isomorphism bridges of `arXiv:2508.10888v2`
under standard Lean axioms.

## Source correspondence

- `CGW_arXiv_revised.tex` (`arXiv:2508.10888v2`):
  - Section 2.2: `genConeDist_truncCosKernel_sq`, `genConeDist_gaussianConeKernel_sq`,
    `uotLossWith`, `uotLoss`, `uotDist`, `uotLoss_eq_hellinger`, `uotLossWith_eq_uotLoss`.
  - Sections 2.3–2.4: `MeasureNetwork`, `gwDist`,
    `MetricMeasureSpace`, `conePairDist`, `IsSVPConicCoupling`, `svpLoss`, `cgwSVPDist`.
  - Sections 3.1–3.2: `cgwLossWith`, `cgwLoss`, `cgwDist`,
    `cgwLossWith_eq_formula`, `cgwLoss_eq_prodHellingerPairing`, `MeasureNetwork.WeaklyIsomorphic`.
  - Sections 5.1–5.3:
    `MeasureHypernetwork`, `MeasureNetwork.toHypernetwork`, `cotDist`, `ccotLossWith`, `ccotLoss`,
    `ccotDist`, `ccotLossWith_eq_formula`, `MeasureHypernetwork.WeaklyIsomorphic`, `ucotDist`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_10888

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

universe u u' v v'

/-! ### 1. Cone Metric Bridges and Conic Unbalanced Optimal Transport -/

private lemma hellingerPairing_eq_of_ac_sigmaFinite {Z : Type*} [MeasurableSpace Z] (Φ : Z → ℝ)
    {μ ν γ : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite γ]
    (hμγ : μ ≪ γ) (hνγ : ν ≪ γ) : hellingerPairing Φ μ ν =
      ∫ z, Φ z * Real.sqrt (μ.rnDeriv γ z).toReal * Real.sqrt (ν.rnDeriv γ z).toReal ∂γ := by
  set σ : Measure Z := μ + ν
  have hμσ : μ ≪ σ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hνσ : ν ≪ σ := (Measure.le_add_left le_rfl).absolutelyContinuous
  rw [hellingerPairing_def, ← MeasureTheory.integral_rnDeriv_smul (hμγ.add_left hνγ)
    (f := fun z ↦ Φ z * Real.sqrt (μ.rnDeriv σ z).toReal * Real.sqrt (ν.rnDeriv σ z).toReal)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := γ) hμσ,
    Measure.rnDeriv_mul_rnDeriv (κ := γ) hνσ] with z hz0 hz1
  have h0 : (μ.rnDeriv γ z).toReal = (μ.rnDeriv σ z).toReal * (σ.rnDeriv γ z).toReal := by
    rw [← hz0, Pi.mul_apply, ENNReal.toReal_mul]
  have h1 : (ν.rnDeriv γ z).toReal = (ν.rnDeriv σ z).toReal * (σ.rnDeriv γ z).toReal := by
    rw [← hz1, Pi.mul_apply, ENNReal.toReal_mul]
  dsimp only [smul_eq_mul]
  rw [h0, h1, Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]
  have hsq := Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := σ.rnDeriv γ z))
  linear_combination -(Φ z * Real.sqrt (μ.rnDeriv σ z).toReal *
    Real.sqrt (ν.rnDeriv σ z).toReal) * hsq

private lemma integral_coneQuad_rnDeriv {Z : Type*} [MeasurableSpace Z] (δ : ℝ) {Ω : ℝ → ℝ}
    (hΩ : IsConeKernel Ω) {d : Z → ℝ} (hd : Measurable d) {μ ν γ : Measure Z}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite γ] (hμ : μ ≪ γ) (hν : ν ≪ γ) :
    (∫ z, 4 * δ ^ 2 * ((μ.rnDeriv γ z).toReal + (ν.rnDeriv γ z).toReal -
        2 * Real.sqrt (μ.rnDeriv γ z).toReal * Real.sqrt (ν.rnDeriv γ z).toReal *
          Ω (d z / (2 * δ))) ∂γ) = 4 * δ ^ 2 * (μ.real Set.univ + ν.real Set.univ) -
      8 * δ ^ 2 * ∫ z, Ω (d z / (2 * δ)) * Real.sqrt (μ.rnDeriv γ z).toReal *
        Real.sqrt (ν.rnDeriv γ z).toReal ∂γ := by
  let Φ : Z → ℝ := fun z ↦ Ω (d z / (2 * δ))
  have h0 : Integrable (fun z ↦ (μ.rnDeriv γ z).toReal) γ := Measure.integrable_toReal_rnDeriv
  have h1 : Integrable (fun z ↦ (ν.rnDeriv γ z).toReal) γ := Measure.integrable_toReal_rnDeriv
  have hH : Integrable (fun z ↦ Φ z * Real.sqrt (μ.rnDeriv γ z).toReal *
      Real.sqrt (ν.rnDeriv γ z).toReal) γ :=
    integrable_hellinger_integrand (hΩ.measurable.comp (hd.div_const (2 * δ)))
      (fun _ ↦ (abs_of_nonneg (hΩ.nonneg _)).trans_le (hΩ.le_one _)) μ ν γ
  simp_rw [show ∀ z, 4 * δ ^ 2 * ((μ.rnDeriv γ z).toReal + (ν.rnDeriv γ z).toReal -
      2 * Real.sqrt (μ.rnDeriv γ z).toReal * Real.sqrt (ν.rnDeriv γ z).toReal *
        Ω (d z / (2 * δ))) = 4 * δ ^ 2 * ((μ.rnDeriv γ z).toReal + (ν.rnDeriv γ z).toReal) -
      8 * δ ^ 2 * (Φ z * Real.sqrt (μ.rnDeriv γ z).toReal * Real.sqrt (ν.rnDeriv γ z).toReal)
    from fun _ ↦ by dsimp only [Φ]; ring]
  rw [integral_sub ((h0.fun_add h1).const_mul _) (hH.const_mul _), integral_const_mul,
    integral_const_mul, integral_add h0 h1, Measure.integral_toReal_rnDeriv hμ,
    Measure.integral_toReal_rnDeriv hν]

section UOT
variable {X : Type u} [PseudoMetricSpace X]

theorem genConeDist_truncCosKernel_sq {δ : ℝ} (hδ : 0 < δ) (x y : X) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) : genConeDist δ truncCosKernel (.mkPoint x r) (.mkPoint y s) ^ 2 =
      4 * δ ^ 2 *
        (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (min (dist x y / (2 * δ)) (Real.pi / 2))) := by
  rw [genConeDist_mkPoint_sq isConeKernel_truncCos δ x y hr hs, truncCosKernel_def,
    max_eq_left (div_nonneg dist_nonneg (by positivity))]

theorem genConeDist_gaussianConeKernel_sq {δ : ℝ} (hδ : 0 < δ) (x y : X) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    genConeDist δ gaussianConeKernel (.mkPoint x r) (.mkPoint y s) ^ 2 =
      4 * δ ^ 2 * (r ^ 2 + s ^ 2 - 2 * r * s * Real.exp (-dist x y ^ 2 / (4 * δ ^ 2))) := by
  rw [genConeDist_mkPoint_sq isConeKernel_gaussianConeKernel δ x y hr hs, gaussianConeKernel_def,
    max_eq_left (div_nonneg dist_nonneg (by positivity))]; congr 4; ring

variable [MeasurableSpace X]

section UOTDefs
variable (δ : ℝ) (Ω : ℝ → ℝ)

/-- Conic unbalanced optimal transport loss $\mathbf{J}_\delta(\gamma_0, \gamma_1)$ wrt `γ`. -/
def uotLossWith (γ₀ γ₁ γ : Measure (X × X)) : ℝ :=
  ∫ z, genConeDist δ Ω (.mkPoint z.1 (Real.sqrt (γ₀.rnDeriv γ z).toReal))
    (.mkPoint z.2 (Real.sqrt (γ₁.rnDeriv γ z).toReal)) ^ 2 ∂γ
theorem uotLossWith_def (γ₀ γ₁ γ : Measure (X × X)) : uotLossWith δ Ω γ₀ γ₁ γ =
    ∫ z, genConeDist δ Ω (.mkPoint z.1 (Real.sqrt (γ₀.rnDeriv γ z).toReal))
      (.mkPoint z.2 (Real.sqrt (γ₁.rnDeriv γ z).toReal)) ^ 2 ∂γ := by rfl

/-- Canonical conic unbalanced optimal transport loss evaluated against `γ₀ + γ₁`. -/
def uotLoss (γ₀ γ₁ : Measure (X × X)) : ℝ := uotLossWith δ Ω γ₀ γ₁ (γ₀ + γ₁)
theorem uotLoss_def (γ₀ γ₁ : Measure (X × X)) :
    uotLoss δ Ω γ₀ γ₁ = uotLossWith δ Ω γ₀ γ₁ (γ₀ + γ₁) := by rfl

/-- Conic unbalanced optimal transport distance $\mathrm{UOT}_\delta(\mu, \nu)$. -/
def uotDist (μ ν : Measure X) : ℝ :=
  Real.sqrt (sInf {r : ℝ | ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ μ ν ∧ uotLoss δ Ω γ₀ γ₁ = r})
theorem uotDist_def (μ ν : Measure X) : uotDist δ Ω μ ν = Real.sqrt
    (sInf {r : ℝ | ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ μ ν ∧ uotLoss δ Ω γ₀ γ₁ = r}) := by rfl

theorem uotLossWith_nonneg (γ₀ γ₁ γ : Measure (X × X)) : 0 ≤ uotLossWith δ Ω γ₀ γ₁ γ :=
  integral_nonneg fun _ ↦ sq_nonneg _
theorem uotLoss_nonneg (γ₀ γ₁ : Measure (X × X)) : 0 ≤ uotLoss δ Ω γ₀ γ₁ :=
  uotLossWith_nonneg δ Ω γ₀ γ₁ (γ₀ + γ₁)
theorem uotDist_nonneg (μ ν : Measure X) : 0 ≤ uotDist δ Ω μ ν := Real.sqrt_nonneg _
theorem uotDist_sq_eq_sInf (μ ν : Measure X) : uotDist δ Ω μ ν ^ 2 =
    sInf {r : ℝ | ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ μ ν ∧ uotLoss δ Ω γ₀ γ₁ = r} :=
  Real.sq_sqrt (Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ uotLoss_nonneg _ _ _ _)
theorem uotDist_sq_le_uotLoss {μ ν : Measure X} {γ₀ γ₁ : Measure (X × X)}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ μ ν) : uotDist δ Ω μ ν ^ 2 ≤ uotLoss δ Ω γ₀ γ₁ := by
  rw [uotDist_sq_eq_sInf]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ uotLoss_nonneg _ _ _ _⟩ ⟨γ₀, γ₁, hγ, rfl⟩
end UOTDefs

theorem uotLoss_eq_hellinger [OpensMeasurableSpace (X × X)] (δ : ℝ) {Ω : ℝ → ℝ}
    (hΩ : IsConeKernel Ω) {γ₀ γ₁ γ : Measure (X × X)}
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [SigmaFinite γ] (hγ₀ : γ₀ ≪ γ) (hγ₁ : γ₁ ≪ γ) :
    uotLossWith δ Ω γ₀ γ₁ γ = 4 * δ ^ 2 * (γ₀.real Set.univ + γ₁.real Set.univ -
      2 * hellingerPairing (fun z : X × X ↦ Ω (dist z.1 z.2 / (2 * δ))) γ₀ γ₁) := by
  rw [uotLossWith_def]
  simp_rw [genConeDist_mkPoint_sq hΩ δ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [integral_coneQuad_rnDeriv δ hΩ (continuous_fst.dist continuous_snd).measurable hγ₀ hγ₁,
    ← hellingerPairing_eq_of_ac_sigmaFinite _ hγ₀ hγ₁]; ring

theorem uotLossWith_eq_uotLoss [OpensMeasurableSpace (X × X)] (δ : ℝ) {Ω : ℝ → ℝ}
    (hΩ : IsConeKernel Ω) {γ₀ γ₁ γ : Measure (X × X)}
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [SigmaFinite γ] (hγ₀ : γ₀ ≪ γ) (hγ₁ : γ₁ ≪ γ) :
    uotLossWith δ Ω γ₀ γ₁ γ = uotLoss δ Ω γ₀ γ₁ := by
  rw [uotLoss_def, uotLoss_eq_hellinger δ hΩ hγ₀ hγ₁, uotLoss_eq_hellinger δ hΩ
    (Measure.le_add_right le_rfl).absolutelyContinuous
    (Measure.le_add_left le_rfl).absolutelyContinuous]

theorem uotLoss_eq_hellinger_self [OpensMeasurableSpace (X × X)] (δ : ℝ) {Ω : ℝ → ℝ}
    (hΩ : IsConeKernel Ω) (γ₀ γ₁ : Measure (X × X)) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    uotLoss δ Ω γ₀ γ₁ = 4 * δ ^ 2 * (γ₀.real Set.univ + γ₁.real Set.univ -
      2 * hellingerPairing (fun z : X × X ↦ Ω (dist z.1 z.2 / (2 * δ))) γ₀ γ₁) :=
  uotLoss_eq_hellinger δ hΩ (Measure.le_add_right le_rfl).absolutelyContinuous
    (Measure.le_add_left le_rfl).absolutelyContinuous

theorem le_uotDist_sq_of_forall [Nonempty X] (δ : ℝ) (Ω : ℝ → ℝ) (μ ν : Measure X)
    [IsFiniteMeasure ν] {c : ℝ}
    (hc : ∀ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ μ ν → c ≤ uotLoss δ Ω γ₀ γ₁) :
    c ≤ uotDist δ Ω μ ν ^ 2 := by
  rw [uotDist_sq_eq_sInf]; obtain ⟨γ₀, γ₁, hγ⟩ := exists_isHeteroSemiCoupling μ ν
  exact le_csInf ⟨uotLoss δ Ω γ₀ γ₁, γ₀, γ₁, hγ, rfl⟩ fun _ ⟨η₀, η₁, hη, hr⟩ ↦ hr ▸ hc η₀ η₁ hη
end UOT

/-! ### 2. Measure Networks, Gromov–Wasserstein Distance, mm-Spaces, and `CGW_SVP` -/

/-- A Polish Borel measure network $(X, \mu_X, \omega_X)$. -/
structure MeasureNetwork : Type (u + 1) where
  /-- Underlying Polish space. -/ Carrier : Type u
  /-- Topology on `Carrier`. -/ [topSpace : TopologicalSpace Carrier]
  /-- Sigma-algebra on `Carrier`. -/ [measSpace : MeasurableSpace Carrier]
  /-- Borel compatibility on `Carrier`. -/ [borelSpace : BorelSpace Carrier]
  /-- Polish space structure on `Carrier`. -/ [polishSpace : PolishSpace Carrier]
  /-- Finite Borel reference measure on `Carrier`. -/ μ : Measure Carrier
  /-- Finiteness of `μ`. -/ [finiteMeasure : IsFiniteMeasure μ]
  /-- Pairwise relational kernel on `Carrier × Carrier`. -/ ω : Carrier × Carrier → ℝ
  /-- Borel measurability of `ω`. -/ measurable_ω : Measurable ω
  /-- Pointwise nonnegativity of `ω`. -/ nonneg_ω : ∀ p, 0 ≤ ω p
  /-- Uniform upper bound on `ω`. -/ bdd_ω : ∃ M : ℝ, ∀ p, ω p ≤ M

attribute [scoped instance] MeasureNetwork.topSpace MeasureNetwork.measSpace
  MeasureNetwork.borelSpace MeasureNetwork.polishSpace MeasureNetwork.finiteMeasure

namespace MeasureNetwork
/-- Predicate stating that a measure network has unit total mass (`IsProbabilityMeasure N.μ`). -/
def IsProbability (N : MeasureNetwork.{u}) : Prop := IsProbabilityMeasure N.μ
theorem isProbability_def (N : MeasureNetwork.{u}) :
    N.IsProbability ↔ IsProbabilityMeasure N.μ := by rfl
@[simp] theorem isProbability_iff {N : MeasureNetwork.{u}} :
    N.IsProbability ↔ IsProbabilityMeasure N.μ := by rfl
theorem IsProbability.isProbabilityMeasure {N : MeasureNetwork.{u}} (h : N.IsProbability) :
    IsProbabilityMeasure N.μ := h
theorem IsProbability.measure_univ {N : MeasureNetwork.{u}} (h : N.IsProbability) :
    N.μ Set.univ = 1 := @MeasureTheory.measure_univ _ _ N.μ h
theorem IsProbability.real_univ {N : MeasureNetwork.{u}} (h : N.IsProbability) :
    N.μ.real Set.univ = 1 := by simp [Measure.real, h.measure_univ]

/-- Rescales the measure of a `MeasureNetwork` by `r : ℝ≥0`, preserving carrier and kernel. -/
@[expose] def scaleMeasure (r : ℝ≥0) (N : MeasureNetwork.{u}) : MeasureNetwork.{u} where
  Carrier := N.Carrier; topSpace := N.topSpace; measSpace := N.measSpace
  borelSpace := N.borelSpace; polishSpace := N.polishSpace; μ := (r : ℝ≥0∞) • N.μ
  finiteMeasure := ⟨by simp [ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top N.μ Set.univ)]⟩
  ω := N.ω; measurable_ω := N.measurable_ω; nonneg_ω := N.nonneg_ω; bdd_ω := N.bdd_ω
@[simp] theorem scaleMeasure_Carrier (r : ℝ≥0) (N : MeasureNetwork.{u}) :
    (N.scaleMeasure r).Carrier = N.Carrier := by rfl
@[simp] theorem scaleMeasure_μ (r : ℝ≥0) (N : MeasureNetwork.{u}) :
    (N.scaleMeasure r).μ = (r : ℝ≥0∞) • N.μ := by rfl
@[simp] theorem scaleMeasure_ω (r : ℝ≥0) (N : MeasureNetwork.{u}) :
    (N.scaleMeasure r).ω = N.ω := by rfl
theorem scaleMeasure_real_univ (r : ℝ≥0) (N : MeasureNetwork.{u}) :
    (N.scaleMeasure r).μ.real Set.univ = (r : ℝ) * N.μ.real Set.univ := by
  change ((r : ℝ≥0∞) * N.μ Set.univ).toReal = (r : ℝ) * (N.μ Set.univ).toReal
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
@[simp] theorem scaleMeasure_one (N : MeasureNetwork.{u}) : N.scaleMeasure 1 = N := by
  cases N; simp [scaleMeasure]
end MeasureNetwork

/-- The $p$-Gromov–Wasserstein distance $\mathrm{GW}_p(\mathcal{N}_X, \mathcal{N}_Y)$. -/
def gwDist (p : ℝ≥0∞) (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) : ℝ :=
  (1 / 2 : ℝ) * (TauCeti.gromovWassersteinEDist p NX.μ NX.ω NY.μ NY.ω).toReal
theorem gwDist_def (p : ℝ≥0∞) (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) : gwDist p NX NY =
    (1 / 2 : ℝ) * (TauCeti.gromovWassersteinEDist p NX.μ NX.ω NY.μ NY.ω).toReal := by rfl
theorem gwDist_nonneg (p : ℝ≥0∞) (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    0 ≤ gwDist p NX NY := mul_nonneg (by positivity) ENNReal.toReal_nonneg

/-- A compact, nonempty metric measure space $(X, \mu_X, d_X)$ with finite Borel measure `μ`. -/
structure MetricMeasureSpace : Type (u + 1) where
  /-- Underlying compact metric space. -/ Carrier : Type u
  /-- Metric structure on `Carrier`. -/ [metricSpace : MetricSpace Carrier]
  /-- Compactness of `Carrier`. -/ [compactSpace : CompactSpace Carrier]
  /-- Sigma-algebra on `Carrier`. -/ [measSpace : MeasurableSpace Carrier]
  /-- Borel compatibility on `Carrier`. -/ [borelSpace : BorelSpace Carrier]
  /-- Nonemptiness of `Carrier`. -/ [nonemptyCarrier : Nonempty Carrier]
  /-- Finite Borel measure on `Carrier`. -/ μ : Measure Carrier
  /-- Finiteness of `μ`. -/ [finiteMeasure : IsFiniteMeasure μ]

attribute [scoped instance] MetricMeasureSpace.metricSpace MetricMeasureSpace.compactSpace
  MetricMeasureSpace.measSpace MetricMeasureSpace.borelSpace
  MetricMeasureSpace.nonemptyCarrier MetricMeasureSpace.finiteMeasure

/-- Canonical embedding of a `MetricMeasureSpace` into `MeasureNetwork` with kernel `dist`. -/
@[expose] def MetricMeasureSpace.toMeasureNetwork (M : MetricMeasureSpace.{u}) :
    MeasureNetwork.{u} where
  Carrier := M.Carrier; topSpace := inferInstance; measSpace := M.measSpace
  borelSpace := M.borelSpace
  polishSpace := by
    have : TopologicalSpace.SeparableSpace M.Carrier :=
      TopologicalSpace.isSeparable_univ_iff.1 isCompact_univ.totallyBounded.isSeparable
    infer_instance
  μ := M.μ; finiteMeasure := M.finiteMeasure; ω p := dist p.1 p.2
  measurable_ω := continuous_dist.measurable; nonneg_ω _ := dist_nonneg
  bdd_ω := by
    obtain ⟨C, hC⟩ :=
      (isCompact_univ (X := M.Carrier × M.Carrier)).bddAbove_image continuous_dist.continuousOn
    exact ⟨C, fun p ↦ hC (mem_image_of_mem _ (mem_univ p))⟩
@[simp] theorem MetricMeasureSpace.toMeasureNetwork_Carrier (M : MetricMeasureSpace.{u}) :
    M.toMeasureNetwork.Carrier = M.Carrier := by rfl
@[simp] theorem MetricMeasureSpace.toMeasureNetwork_μ (M : MetricMeasureSpace.{u}) :
    M.toMeasureNetwork.μ = M.μ := by rfl
@[simp] theorem MetricMeasureSpace.toMeasureNetwork_ω (M : MetricMeasureSpace.{u})
    (p : M.Carrier × M.Carrier) : M.toMeasureNetwork.ω p = dist p.1 p.2 := by rfl

/-- Base-point distance lifted to `ConeSpace δ Ω X`, returning `0` if either input is `.vertex`. -/
def conePairDist {δ : ℝ} {Ω : ℝ → ℝ} {X : Type u} [PseudoMetricSpace X] :
    ConeSpace δ Ω X → ConeSpace δ Ω X → ℝ
  | .ray x _ _, .ray x' _ _ => dist x x'
  | _, _ => 0
@[simp] theorem conePairDist_ray_ray {δ : ℝ} {Ω : ℝ → ℝ} {X : Type u} [PseudoMetricSpace X]
    (x x' : X) (r r' : ℝ) (hr : 0 < r) (hr' : 0 < r') :
    conePairDist (.ray x r hr : ConeSpace δ Ω X) (.ray x' r' hr') = dist x x' := by rfl
@[simp] theorem conePairDist_vertex_left {δ : ℝ} {Ω : ℝ → ℝ} {X : Type u} [PseudoMetricSpace X]
    (c' : ConeSpace δ Ω X) : conePairDist (.vertex : ConeSpace δ Ω X) c' = 0 := by rfl
@[simp] theorem conePairDist_vertex_right {δ : ℝ} {Ω : ℝ → ℝ} {X : Type u} [PseudoMetricSpace X]
    (c : ConeSpace δ Ω X) : conePairDist c (.vertex : ConeSpace δ Ω X) = 0 := by cases c <;> rfl

theorem mkPoint_conePairDist_eq_dir {δ : ℝ} {Ω : ℝ → ℝ} {X : Type u} [PseudoMetricSpace X]
    (x₀ : X) (c c' : ConeSpace δ Ω X) :
    GenMetricCone.mkPoint (conePairDist c c') (c.rad * c'.rad) =
      GenMetricCone.mkPoint (dist (c.dir x₀) (c'.dir x₀)) (c.rad * c'.rad) := by
  match c, c' with
  | .vertex, _ =>
    rw [ConeSpace.rad_vertex, zero_mul, GenMetricCone.mkPoint_zero, GenMetricCone.mkPoint_zero]
  | .ray _ _ _, .vertex =>
    rw [ConeSpace.rad_vertex, mul_zero, GenMetricCone.mkPoint_zero, GenMetricCone.mkPoint_zero]
  | .ray _ _ _, .ray _ _ _ => rfl

private lemma map_dir_withDensity_rad_sq_eq {P Z : Type*} [MeasurableSpace P]
    [PseudoMetricSpace Z] [MeasurableSpace Z] {δ : ℝ} {Ω : ℝ → ℝ}
    [Fact (IsMetricConeKernel δ Ω)] (α : Measure P) {π : P → ConeSpace δ Ω Z}
    (hπ : Measurable π) (z₀ z₁ : Z) :
    (α.withDensity (fun p ↦ ENNReal.ofReal ((π p).rad ^ 2))).map (fun p ↦ (π p).dir z₀) =
      (α.withDensity (fun p ↦ ENNReal.ofReal ((π p).rad ^ 2))).map (fun p ↦ (π p).dir z₁) := by
  refine Measure.map_congr ?_; rw [Filter.EventuallyEq, ae_iff]
  have hsub : {p : P | (π p).dir z₀ ≠ (π p).dir z₁} ⊆ {p : P | (π p).rad = 0} := fun p hp ↦ by
    by_contra hne; have hpos := lt_of_le_of_ne (π p).rad_nonneg (Ne.symm hne)
    exact hp (by conv_lhs => rw [← ConeSpace.mkPoint_dir_rad z₁ (π p)]
                 exact ConeSpace.dir_mkPoint_of_pos z₀ hpos)
  have hmeas : MeasurableSet {p : P | (π p).rad = 0} :=
    (ConeSpace.measurable_rad.comp hπ) (measurableSet_singleton 0)
  refine measure_mono_null hsub ?_
  rw [withDensity_apply _ hmeas, setLIntegral_congr_fun (g := fun _ ↦ 0) hmeas
    (fun p hp ↦ by have hp0 : (π p).rad = 0 := hp; simp [hp0]), lintegral_zero]

section SVPDefs
variable (Ω : ℝ → ℝ) [Fact (IsMetricConeKernel (1 / 2) Ω)]
  (MX : MetricMeasureSpace.{u}) (MY : MetricMeasureSpace.{v})

/-- Admissible Séjourné–Vialard–Peyré conic coupling $\alpha \in \mathrm{A}(\mu_X, \mu_Y)$. -/
def IsSVPConicCoupling
    (α : Measure (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier)) : Prop :=
  SigmaFinite α ∧
    (∀ x₀ : MX.Carrier,
      (α.withDensity (fun p ↦ ENNReal.ofReal (p.1.rad ^ 2))).map (fun p ↦ p.1.dir x₀) = MX.μ) ∧
    (∀ y₀ : MY.Carrier,
      (α.withDensity (fun p ↦ ENNReal.ofReal (p.2.rad ^ 2))).map (fun p ↦ p.2.dir y₀) = MY.μ)
theorem isSVPConicCoupling_def
    (α : Measure (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier)) :
    IsSVPConicCoupling Ω MX MY α ↔ SigmaFinite α ∧
      (∀ x₀ : MX.Carrier,
        (α.withDensity (fun p ↦ ENNReal.ofReal (p.1.rad ^ 2))).map (fun p ↦ p.1.dir x₀) = MX.μ) ∧
      (∀ y₀ : MY.Carrier,
        (α.withDensity (fun p ↦ ENNReal.ofReal (p.2.rad ^ 2))).map (fun p ↦ p.2.dir y₀) =
          MY.μ) := by rfl

/-- Séjourné–Vialard–Peyré conic Gromov–Wasserstein quadratic loss $\mathbf{K}(\alpha)$. -/
def svpLoss
    (α : Measure (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier)) : ℝ :=
  ∫ q, genConeDist (1 / 2) Ω (.mkPoint (conePairDist q.1.1 q.2.1) (q.1.1.rad * q.2.1.rad))
    (.mkPoint (conePairDist q.1.2 q.2.2) (q.1.2.rad * q.2.2.rad)) ^ 2 ∂(α.prod α)
theorem svpLoss_def
    (α : Measure (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier)) :
    svpLoss Ω MX MY α =
      ∫ q, genConeDist (1 / 2) Ω (.mkPoint (conePairDist q.1.1 q.2.1) (q.1.1.rad * q.2.1.rad))
        (.mkPoint (conePairDist q.1.2 q.2.2) (q.1.2.rad * q.2.2.rad)) ^ 2 ∂(α.prod α) := by rfl
theorem svpLoss_nonneg
    (α : Measure (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier)) :
    0 ≤ svpLoss Ω MX MY α := integral_nonneg fun _ ↦ sq_nonneg _

/-- Séjourné–Vialard–Peyré conic Gromov–Wasserstein distance $\mathrm{CGW}_{\mathrm{SVP}}$. -/
def cgwSVPDist : ℝ :=
  Real.sqrt (sInf {r : ℝ | ∃ α, IsSVPConicCoupling Ω MX MY α ∧ svpLoss Ω MX MY α = r})
theorem cgwSVPDist_def : cgwSVPDist Ω MX MY =
    Real.sqrt (sInf {r : ℝ | ∃ α, IsSVPConicCoupling Ω MX MY α ∧ svpLoss Ω MX MY α = r}) := by rfl
theorem cgwSVPDist_nonneg : 0 ≤ cgwSVPDist Ω MX MY := Real.sqrt_nonneg _
theorem cgwSVPDist_sq_eq_sInf : cgwSVPDist Ω MX MY ^ 2 =
    sInf {r : ℝ | ∃ α, IsSVPConicCoupling Ω MX MY α ∧ svpLoss Ω MX MY α = r} :=
  Real.sq_sqrt (Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ svpLoss_nonneg _ _ _ _)
end SVPDefs

section SVPLemmas
variable {Ω : ℝ → ℝ} [Fact (IsMetricConeKernel (1 / 2) Ω)]
  {MX : MetricMeasureSpace.{u}} {MY : MetricMeasureSpace.{v}}

@[simp] theorem isSVPConicCoupling_iff
    {α : Measure (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier)} :
    IsSVPConicCoupling Ω MX MY α ↔ SigmaFinite α ∧
      (∀ x₀ : MX.Carrier,
        (α.withDensity (fun p ↦ ENNReal.ofReal (p.1.rad ^ 2))).map (fun p ↦ p.1.dir x₀) = MX.μ) ∧
      (∀ y₀ : MY.Carrier,
        (α.withDensity (fun p ↦ ENNReal.ofReal (p.2.rad ^ 2))).map (fun p ↦ p.2.dir y₀) =
          MY.μ) := by rfl
theorem isSVPConicCoupling_of_point
    {α : Measure (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier)}
    [SigmaFinite α] (x₀ : MX.Carrier) (y₀ : MY.Carrier)
    (hx : (α.withDensity (fun p ↦ ENNReal.ofReal (p.1.rad ^ 2))).map (fun p ↦ p.1.dir x₀) = MX.μ)
    (hy : (α.withDensity (fun p ↦ ENNReal.ofReal (p.2.rad ^ 2))).map (fun p ↦ p.2.dir y₀) = MY.μ) :
    IsSVPConicCoupling Ω MX MY α :=
  ⟨‹_›, fun x₁ ↦ (map_dir_withDensity_rad_sq_eq α measurable_fst x₁ x₀).trans hx,
    fun y₁ ↦ (map_dir_withDensity_rad_sq_eq α measurable_snd y₁ y₀).trans hy⟩
theorem cgwSVPDist_sq_le_svpLoss
    {α : Measure (ConeSpace (1 / 2) Ω MX.Carrier × ConeSpace (1 / 2) Ω MY.Carrier)}
    (hα : IsSVPConicCoupling Ω MX MY α) : cgwSVPDist Ω MX MY ^ 2 ≤ svpLoss Ω MX MY α := by
  rw [cgwSVPDist_sq_eq_sInf]
  exact csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ svpLoss_nonneg _ _ _ _⟩ ⟨α, hα, rfl⟩
theorem le_cgwSVPDist_sq_of_forall (hne : ∃ α, IsSVPConicCoupling Ω MX MY α) {c : ℝ}
    (hc : ∀ α, IsSVPConicCoupling Ω MX MY α → c ≤ svpLoss Ω MX MY α) :
    c ≤ cgwSVPDist Ω MX MY ^ 2 := by
  rw [cgwSVPDist_sq_eq_sInf]; obtain ⟨α₀, hα₀⟩ := hne
  exact le_csInf ⟨svpLoss Ω MX MY α₀, α₀, hα₀, rfl⟩ fun _ ⟨α, hα, hr⟩ ↦ hr ▸ hc α hα
end SVPLemmas

/-! ### 3. Measure Hypernetworks, `COT_p`, `CCOT` Loss, `CCOT_δ`, and `UCOT` -/

/-- A Polish Borel measure hypernetwork $\mathcal{H}_X = (X, \mu_X, X', \mu_X', \omega_X)$. -/
structure MeasureHypernetwork : Type (max u u' + 1) where
  /-- First underlying Polish space. -/ Carrier : Type u
  /-- Second underlying Polish space. -/ Carrier' : Type u'
  /-- Topology on `Carrier`. -/ [topSpace : TopologicalSpace Carrier]
  /-- Sigma-algebra on `Carrier`. -/ [measSpace : MeasurableSpace Carrier]
  /-- Borel compatibility on `Carrier`. -/ [borelSpace : BorelSpace Carrier]
  /-- Polish space structure on `Carrier`. -/ [polishSpace : PolishSpace Carrier]
  /-- Topology on `Carrier'`. -/ [topSpace' : TopologicalSpace Carrier']
  /-- Sigma-algebra on `Carrier'`. -/ [measSpace' : MeasurableSpace Carrier']
  /-- Borel compatibility on `Carrier'`. -/ [borelSpace' : BorelSpace Carrier']
  /-- Polish space structure on `Carrier'`. -/ [polishSpace' : PolishSpace Carrier']
  /-- Finite Borel measure on `Carrier`. -/ μ : Measure Carrier
  /-- Finiteness of `μ`. -/ [finiteMeasure : IsFiniteMeasure μ]
  /-- Finite Borel measure on `Carrier'`. -/ μ' : Measure Carrier'
  /-- Finiteness of `μ'`. -/ [finiteMeasure' : IsFiniteMeasure μ']
  /-- Rectangular weight kernel on `Carrier × Carrier'`. -/ ω : Carrier × Carrier' → ℝ
  /-- Borel measurability of `ω`. -/ measurable_ω : Measurable ω
  /-- Pointwise nonnegativity of `ω`. -/ nonneg_ω : ∀ p, 0 ≤ ω p
  /-- Uniform upper bound on `ω`. -/ bdd_ω : ∃ M : ℝ, ∀ p, ω p ≤ M

attribute [scoped instance] MeasureHypernetwork.topSpace MeasureHypernetwork.measSpace
  MeasureHypernetwork.borelSpace MeasureHypernetwork.polishSpace
  MeasureHypernetwork.topSpace' MeasureHypernetwork.measSpace'
  MeasureHypernetwork.borelSpace' MeasureHypernetwork.polishSpace'
  MeasureHypernetwork.finiteMeasure MeasureHypernetwork.finiteMeasure'

namespace MeasureHypernetwork
/-- Predicate stating that both measures of a `MeasureHypernetwork` are probability measures. -/
def IsProbability (H : MeasureHypernetwork.{u, u'}) : Prop :=
  IsProbabilityMeasure H.μ ∧ IsProbabilityMeasure H.μ'
theorem isProbability_def (H : MeasureHypernetwork.{u, u'}) :
    H.IsProbability ↔ IsProbabilityMeasure H.μ ∧ IsProbabilityMeasure H.μ' := by rfl
@[simp] theorem isProbability_iff {H : MeasureHypernetwork.{u, u'}} :
    H.IsProbability ↔ IsProbabilityMeasure H.μ ∧ IsProbabilityMeasure H.μ' := by rfl

/-- Rescales the two measures of a `MeasureHypernetwork` by `(r, r') : ℝ≥0 × ℝ≥0`. -/
@[expose] def scaleMeasures (r r' : ℝ≥0) (H : MeasureHypernetwork.{u, u'}) :
    MeasureHypernetwork.{u, u'} where
  Carrier := H.Carrier; Carrier' := H.Carrier'; topSpace := H.topSpace; measSpace := H.measSpace
  borelSpace := H.borelSpace; polishSpace := H.polishSpace; topSpace' := H.topSpace'
  measSpace' := H.measSpace'; borelSpace' := H.borelSpace'; polishSpace' := H.polishSpace'
  μ := (r : ℝ≥0∞) • H.μ
  finiteMeasure := ⟨by simp [ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top H.μ Set.univ)]⟩
  μ' := (r' : ℝ≥0∞) • H.μ'
  finiteMeasure' := ⟨by simp [ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top H.μ' Set.univ)]⟩
  ω := H.ω; measurable_ω := H.measurable_ω; nonneg_ω := H.nonneg_ω; bdd_ω := H.bdd_ω
@[simp] theorem scaleMeasures_Carrier (r r' : ℝ≥0) (H : MeasureHypernetwork.{u, u'}) :
    (H.scaleMeasures r r').Carrier = H.Carrier := by rfl
@[simp] theorem scaleMeasures_Carrier' (r r' : ℝ≥0) (H : MeasureHypernetwork.{u, u'}) :
    (H.scaleMeasures r r').Carrier' = H.Carrier' := by rfl
@[simp] theorem scaleMeasures_μ (r r' : ℝ≥0) (H : MeasureHypernetwork.{u, u'}) :
    (H.scaleMeasures r r').μ = (r : ℝ≥0∞) • H.μ := by rfl
@[simp] theorem scaleMeasures_μ' (r r' : ℝ≥0) (H : MeasureHypernetwork.{u, u'}) :
    (H.scaleMeasures r r').μ' = (r' : ℝ≥0∞) • H.μ' := by rfl
@[simp] theorem scaleMeasures_ω (r r' : ℝ≥0) (H : MeasureHypernetwork.{u, u'}) :
    (H.scaleMeasures r r').ω = H.ω := by rfl
theorem scaleMeasures_real_univ_left (r r' : ℝ≥0) (H : MeasureHypernetwork.{u, u'}) :
    (H.scaleMeasures r r').μ.real Set.univ = (r : ℝ) * H.μ.real Set.univ := by
  change ((r : ℝ≥0∞) * H.μ Set.univ).toReal = (r : ℝ) * (H.μ Set.univ).toReal
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
theorem scaleMeasures_real_univ_right (r r' : ℝ≥0) (H : MeasureHypernetwork.{u, u'}) :
    (H.scaleMeasures r r').μ'.real Set.univ = (r' : ℝ) * H.μ'.real Set.univ := by
  change ((r' : ℝ≥0∞) * H.μ' Set.univ).toReal = (r' : ℝ) * (H.μ' Set.univ).toReal
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
end MeasureHypernetwork

/-- Diagonal embedding of a `MeasureNetwork` as a `MeasureHypernetwork` `(X, μ_X, X, μ_X, ω_X)`. -/
@[expose] def MeasureNetwork.toHypernetwork (N : MeasureNetwork.{u}) :
    MeasureHypernetwork.{u, u} where
  Carrier := N.Carrier; Carrier' := N.Carrier; topSpace := N.topSpace; measSpace := N.measSpace
  borelSpace := N.borelSpace; polishSpace := N.polishSpace; topSpace' := N.topSpace
  measSpace' := N.measSpace; borelSpace' := N.borelSpace; polishSpace' := N.polishSpace
  μ := N.μ; finiteMeasure := N.finiteMeasure; μ' := N.μ; finiteMeasure' := N.finiteMeasure
  ω := N.ω; measurable_ω := N.measurable_ω; nonneg_ω := N.nonneg_ω; bdd_ω := N.bdd_ω
@[simp] theorem MeasureNetwork.toHypernetwork_Carrier (N : MeasureNetwork.{u}) :
    N.toHypernetwork.Carrier = N.Carrier := by rfl
@[simp] theorem MeasureNetwork.toHypernetwork_Carrier' (N : MeasureNetwork.{u}) :
    N.toHypernetwork.Carrier' = N.Carrier := by rfl
@[simp] theorem MeasureNetwork.toHypernetwork_μ (N : MeasureNetwork.{u}) :
    N.toHypernetwork.μ = N.μ := by rfl
@[simp] theorem MeasureNetwork.toHypernetwork_μ' (N : MeasureNetwork.{u}) :
    N.toHypernetwork.μ' = N.μ := by rfl
@[simp] theorem MeasureNetwork.toHypernetwork_ω (N : MeasureNetwork.{u}) :
    N.toHypernetwork.ω = N.ω := by rfl
theorem MeasureNetwork.toHypernetwork_isProbability_iff {N : MeasureNetwork.{u}} :
    N.toHypernetwork.IsProbability ↔ N.IsProbability := by
  rw [MeasureHypernetwork.isProbability_iff, MeasureNetwork.isProbability_iff]
  exact ⟨And.left, fun h ↦ ⟨h, h⟩⟩

/-- The $p$-Co-Optimal Transport distance $\mathrm{COT}_p(\mathcal{H}_X, \mathcal{H}_Y)$. -/
def cotDist (p : ℝ≥0∞) (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'}) : ℝ :=
  (1 / 2 : ℝ) * (⨅ (π : Measure (HX.Carrier × HY.Carrier)) (_ : TauCeti.IsCoupling π HX.μ HY.μ)
    (π' : Measure (HX.Carrier' × HY.Carrier')) (_ : TauCeti.IsCoupling π' HX.μ' HY.μ'),
      eLpNorm (fun q : (HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier') ↦
        edist (HX.ω (q.1.1, q.2.1)) (HY.ω (q.1.2, q.2.2))) p (π.prod π')).toReal
theorem cotDist_def (p : ℝ≥0∞) (HX : MeasureHypernetwork.{u, u'})
    (HY : MeasureHypernetwork.{v, v'}) : cotDist p HX HY = (1 / 2 : ℝ) *
      (⨅ (π : Measure (HX.Carrier × HY.Carrier)) (_ : TauCeti.IsCoupling π HX.μ HY.μ)
         (π' : Measure (HX.Carrier' × HY.Carrier')) (_ : TauCeti.IsCoupling π' HX.μ' HY.μ'),
        eLpNorm (fun q : (HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier') ↦
          edist (HX.ω (q.1.1, q.2.1)) (HY.ω (q.1.2, q.2.2))) p (π.prod π')).toReal := by rfl
theorem cotDist_nonneg (p : ℝ≥0∞) (HX : MeasureHypernetwork.{u, u'})
    (HY : MeasureHypernetwork.{v, v'}) : 0 ≤ cotDist p HX HY :=
  mul_nonneg (by positivity) ENNReal.toReal_nonneg

private lemma measurable_ccotDiff (HX : MeasureHypernetwork.{u, u'})
    (HY : MeasureHypernetwork.{v, v'}) :
    Measurable fun q : (HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier') ↦
      HX.ω (q.1.1, q.2.1) - HY.ω (q.1.2, q.2.2) :=
  (HX.measurable_ω.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))).sub (HY.measurable_ω.comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

section CCOT
variable (δ : ℝ) (Ω : ℝ → ℝ) (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'})

/-- First cone-lift map $p_X^{\gamma_0, \gamma_0', \gamma, \gamma'}$ into `GenMetricCone ℝ`. -/
def ccotConePointX (γ₀ : Measure (HX.Carrier × HY.Carrier))
    (γ₀' : Measure (HX.Carrier' × HY.Carrier')) (γ : Measure (HX.Carrier × HY.Carrier))
    (γ' : Measure (HX.Carrier' × HY.Carrier'))
    (q : (HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier')) : GenMetricCone ℝ :=
  .mkPoint (HX.ω (q.1.1, q.2.1))
    (Real.sqrt ((γ₀.rnDeriv γ q.1).toReal * (γ₀'.rnDeriv γ' q.2).toReal))
theorem ccotConePointX_def (γ₀ : Measure (HX.Carrier × HY.Carrier))
    (γ₀' : Measure (HX.Carrier' × HY.Carrier')) (γ : Measure (HX.Carrier × HY.Carrier))
    (γ' : Measure (HX.Carrier' × HY.Carrier')) : ccotConePointX HX HY γ₀ γ₀' γ γ' =
      fun q ↦ .mkPoint (HX.ω (q.1.1, q.2.1))
        (Real.sqrt ((γ₀.rnDeriv γ q.1).toReal * (γ₀'.rnDeriv γ' q.2).toReal)) := by rfl
@[simp] theorem ccotConePointX_apply (γ₀ : Measure (HX.Carrier × HY.Carrier))
    (γ₀' : Measure (HX.Carrier' × HY.Carrier')) (γ : Measure (HX.Carrier × HY.Carrier))
    (γ' : Measure (HX.Carrier' × HY.Carrier'))
    (q : (HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier')) :
    ccotConePointX HX HY γ₀ γ₀' γ γ' q = .mkPoint (HX.ω (q.1.1, q.2.1))
      (Real.sqrt ((γ₀.rnDeriv γ q.1).toReal * (γ₀'.rnDeriv γ' q.2).toReal)) := by rfl

/-- Second cone-lift map $p_Y^{\gamma_1, \gamma_1', \gamma, \gamma'}$ into `GenMetricCone ℝ`. -/
def ccotConePointY (γ₁ : Measure (HX.Carrier × HY.Carrier))
    (γ₁' : Measure (HX.Carrier' × HY.Carrier')) (γ : Measure (HX.Carrier × HY.Carrier))
    (γ' : Measure (HX.Carrier' × HY.Carrier'))
    (q : (HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier')) : GenMetricCone ℝ :=
  .mkPoint (HY.ω (q.1.2, q.2.2))
    (Real.sqrt ((γ₁.rnDeriv γ q.1).toReal * (γ₁'.rnDeriv γ' q.2).toReal))
theorem ccotConePointY_def (γ₁ : Measure (HX.Carrier × HY.Carrier))
    (γ₁' : Measure (HX.Carrier' × HY.Carrier')) (γ : Measure (HX.Carrier × HY.Carrier))
    (γ' : Measure (HX.Carrier' × HY.Carrier')) : ccotConePointY HX HY γ₁ γ₁' γ γ' =
      fun q ↦ .mkPoint (HY.ω (q.1.2, q.2.2))
        (Real.sqrt ((γ₁.rnDeriv γ q.1).toReal * (γ₁'.rnDeriv γ' q.2).toReal)) := by rfl
@[simp] theorem ccotConePointY_apply (γ₁ : Measure (HX.Carrier × HY.Carrier))
    (γ₁' : Measure (HX.Carrier' × HY.Carrier')) (γ : Measure (HX.Carrier × HY.Carrier))
    (γ' : Measure (HX.Carrier' × HY.Carrier'))
    (q : (HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier')) :
    ccotConePointY HX HY γ₁ γ₁' γ γ' q = .mkPoint (HY.ω (q.1.2, q.2.2))
      (Real.sqrt ((γ₁.rnDeriv γ q.1).toReal * (γ₁'.rnDeriv γ' q.2).toReal)) := by rfl

/-- Attenuation distortion kernel $\Omega(|\omega_X(x, x') - \omega_Y(y, y')| / (2\delta))$. -/
def ccotDistortionKernel (q : (HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier')) : ℝ :=
  Ω (|HX.ω (q.1.1, q.2.1) - HY.ω (q.1.2, q.2.2)| / (2 * δ))
theorem ccotDistortionKernel_def : ccotDistortionKernel δ Ω HX HY =
    fun q ↦ Ω (|HX.ω (q.1.1, q.2.1) - HY.ω (q.1.2, q.2.2)| / (2 * δ)) := by rfl
@[simp] theorem ccotDistortionKernel_apply
    (q : (HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier')) :
    ccotDistortionKernel δ Ω HX HY q =
      Ω (|HX.ω (q.1.1, q.2.1) - HY.ω (q.1.2, q.2.2)| / (2 * δ)) := by rfl
theorem measurable_ccotDistortionKernel {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω) :
    Measurable (ccotDistortionKernel δ Ω HX HY) :=
  hΩ.measurable.comp ((continuous_abs.measurable.comp (measurable_ccotDiff HX HY)).div_const _)

/-- Conic Co-Optimal Transport loss $\mathbf{L}_\delta$ wrt `γ` and `γ'`. -/
def ccotLossWith (γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier))
    (γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier'))
    (γ : Measure (HX.Carrier × HY.Carrier)) (γ' : Measure (HX.Carrier' × HY.Carrier')) : ℝ :=
  ∫ q, genConeDist δ Ω (ccotConePointX HX HY γ₀ γ₀' γ γ' q)
    (ccotConePointY HX HY γ₁ γ₁' γ γ' q) ^ 2 ∂(γ.prod γ')
theorem ccotLossWith_def (γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier))
    (γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier'))
    (γ : Measure (HX.Carrier × HY.Carrier)) (γ' : Measure (HX.Carrier' × HY.Carrier')) :
    ccotLossWith δ Ω HX HY γ₀ γ₁ γ₀' γ₁' γ γ' =
      ∫ q, genConeDist δ Ω (ccotConePointX HX HY γ₀ γ₀' γ γ' q)
        (ccotConePointY HX HY γ₁ γ₁' γ γ' q) ^ 2 ∂(γ.prod γ') := by rfl

/-- Canonical Conic Co-Optimal Transport loss evaluated against `γ₀ + γ₁` and `γ₀' + γ₁'`. -/
def ccotLoss (γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier))
    (γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier')) : ℝ :=
  ccotLossWith δ Ω HX HY γ₀ γ₁ γ₀' γ₁' (γ₀ + γ₁) (γ₀' + γ₁')
theorem ccotLoss_def (γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier))
    (γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier')) : ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁' =
      ccotLossWith δ Ω HX HY γ₀ γ₁ γ₀' γ₁' (γ₀ + γ₁) (γ₀' + γ₁') := by rfl

/-- Conic Co-Optimal Transport distance $\mathrm{CCOT}_\delta(\mathcal{H}_X, \mathcal{H}_Y)$. -/
def ccotDist : ℝ :=
  @ite _ ((∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ) ∧
      (∃ γ₀' γ₁', IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ'))
    (Classical.propDecidable _)
    (Real.sqrt (sInf {r : ℝ | ∃ γ₀ γ₁ γ₀' γ₁',
      IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ ∧ IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ' ∧
        ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁' = r}))
    (2 * |δ| * Real.sqrt (HX.μ.real Set.univ * HX.μ'.real Set.univ +
      HY.μ.real Set.univ * HY.μ'.real Set.univ))
theorem ccotDist_def : ccotDist δ Ω HX HY =
    @ite _ ((∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ) ∧
        (∃ γ₀' γ₁', IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ'))
      (Classical.propDecidable _)
      (Real.sqrt (sInf {r : ℝ | ∃ γ₀ γ₁ γ₀' γ₁',
        IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ ∧ IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ' ∧
          ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁' = r}))
      (2 * |δ| * Real.sqrt (HX.μ.real Set.univ * HX.μ'.real Set.univ +
        HY.μ.real Set.univ * HY.μ'.real Set.univ)) := by rfl

theorem ccotLossWith_nonneg (γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier))
    (γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier'))
    (γ : Measure (HX.Carrier × HY.Carrier)) (γ' : Measure (HX.Carrier' × HY.Carrier')) :
    0 ≤ ccotLossWith δ Ω HX HY γ₀ γ₁ γ₀' γ₁' γ γ' := integral_nonneg fun _ ↦ sq_nonneg _
theorem ccotLoss_nonneg (γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier))
    (γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier')) : 0 ≤ ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁' :=
  ccotLossWith_nonneg δ Ω HX HY γ₀ γ₁ γ₀' γ₁' (γ₀ + γ₁) (γ₀' + γ₁')
theorem ccotDist_nonneg : 0 ≤ ccotDist δ Ω HX HY := by
  classical rw [ccotDist_def]; split_ifs
  · exact Real.sqrt_nonneg _
  · positivity
theorem ccotDist_eq_of_not_exists
    (hne : ¬ ((∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ) ∧
      (∃ γ₀' γ₁', IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ'))) :
    ccotDist δ Ω HX HY = 2 * |δ| * Real.sqrt (HX.μ.real Set.univ * HX.μ'.real Set.univ +
      HY.μ.real Set.univ * HY.μ'.real Set.univ) := by
  classical simp only [ccotDist_def, hne, ↓reduceIte]
theorem ccotDist_sq_eq_sInf_of_exists
    (hne : (∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ) ∧
      (∃ γ₀' γ₁', IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ')) :
    ccotDist δ Ω HX HY ^ 2 = sInf {r : ℝ | ∃ γ₀ γ₁ γ₀' γ₁',
      IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ ∧ IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ' ∧
        ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁' = r} := by
  classical simp only [ccotDist_def, hne]
  exact Real.sq_sqrt (Real.sInf_nonneg fun _ ⟨_, _, _, _, _, _, hr⟩ ↦
    hr ▸ ccotLoss_nonneg _ _ _ _ _ _ _ _)
theorem ccotDist_sq_eq_sInf [Nonempty HX.Carrier] [Nonempty HY.Carrier]
    [Nonempty HX.Carrier'] [Nonempty HY.Carrier'] :
    ccotDist δ Ω HX HY ^ 2 = sInf {r : ℝ | ∃ γ₀ γ₁ γ₀' γ₁',
      IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ ∧ IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ' ∧
        ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁' = r} :=
  ccotDist_sq_eq_sInf_of_exists δ Ω HX HY
    ⟨exists_isHeteroSemiCoupling HX.μ HY.μ, exists_isHeteroSemiCoupling HX.μ' HY.μ'⟩
theorem le_ccotDist_sq_of_forall_of_nonempty
    (hne : (∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ) ∧
      (∃ γ₀' γ₁', IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ')) {c : ℝ}
    (hc : ∀ γ₀ γ₁ γ₀' γ₁', IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ →
      IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ' → c ≤ ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁') :
    c ≤ ccotDist δ Ω HX HY ^ 2 := by
  rw [ccotDist_sq_eq_sInf_of_exists δ Ω HX HY hne]
  obtain ⟨⟨γ₀, γ₁, hγ⟩, ⟨γ₀', γ₁', hγ'⟩⟩ := hne
  exact le_csInf ⟨ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁', γ₀, γ₁, γ₀', γ₁', hγ, hγ', rfl⟩
    fun _ ⟨η₀, η₁, η₀', η₁', hη, hη', hr⟩ ↦ hr ▸ hc η₀ η₁ η₀' η₁' hη hη'
theorem le_ccotDist_sq_of_forall [Nonempty HX.Carrier] [Nonempty HY.Carrier]
    [Nonempty HX.Carrier'] [Nonempty HY.Carrier'] {c : ℝ}
    (hc : ∀ γ₀ γ₁ γ₀' γ₁', IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ →
      IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ' → c ≤ ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁') :
    c ≤ ccotDist δ Ω HX HY ^ 2 :=
  le_ccotDist_sq_of_forall_of_nonempty δ Ω HX HY
    ⟨exists_isHeteroSemiCoupling HX.μ HY.μ, exists_isHeteroSemiCoupling HX.μ' HY.μ'⟩ hc
end CCOT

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
      dsimp only [f]
      rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _), Measure.setLIntegral_rnDeriv hν]]
    rw [lintegral_mul_const _ (Measure.measurable_rnDeriv _ _), Measure.setLIntegral_rnDeriv hμ]
  exact hwith ▸ Measure.rnDeriv_withDensity (σA.prod σB) hf

private lemma integral_rnDeriv_prod_sqrt_eq {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (Φ : A × B → ℝ) {γ₀ γ₁ γ : Measure A} {γ₀' γ₁' γ' : Measure B}
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [SigmaFinite γ]
    [IsFiniteMeasure γ₀'] [IsFiniteMeasure γ₁'] [SigmaFinite γ']
    (hγ₀ : γ₀ ≪ γ) (hγ₁ : γ₁ ≪ γ) (hγ₀' : γ₀' ≪ γ') (hγ₁' : γ₁' ≪ γ') :
    (∫ q, Φ q * Real.sqrt ((γ₀.prod γ₀').rnDeriv (γ.prod γ') q).toReal *
        Real.sqrt ((γ₁.prod γ₁').rnDeriv (γ.prod γ') q).toReal ∂(γ.prod γ')) =
      ∫ q, Φ q * Real.sqrt ((γ₀.rnDeriv γ q.1).toReal * (γ₁.rnDeriv γ q.1).toReal *
        ((γ₀'.rnDeriv γ' q.2).toReal * (γ₁'.rnDeriv γ' q.2).toReal)) ∂(γ.prod γ') := by
  refine integral_congr_ae ?_
  filter_upwards [rnDeriv_prod_ae_eq_sigmaFinite hγ₀ hγ₀',
    rnDeriv_prod_ae_eq_sigmaFinite hγ₁ hγ₁'] with q h0 h1
  rw [h0, h1, ENNReal.toReal_mul, ENNReal.toReal_mul, mul_assoc (Φ q),
    ← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]; congr 2; ring

theorem ccotLossWith_eq_formula_of_isFiniteMeasure (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'})
    {γ₀ γ₁ γ : Measure (HX.Carrier × HY.Carrier)}
    {γ₀' γ₁' γ' : Measure (HX.Carrier' × HY.Carrier')}
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [SigmaFinite γ]
    [IsFiniteMeasure γ₀'] [IsFiniteMeasure γ₁'] [SigmaFinite γ']
    (hγ₀ : γ₀ ≪ γ) (hγ₁ : γ₁ ≪ γ) (hγ₀' : γ₀' ≪ γ') (hγ₁' : γ₁' ≪ γ') :
    ccotLossWith δ Ω HX HY γ₀ γ₁ γ₀' γ₁' γ γ' =
      4 * δ ^ 2 * (γ₀.real Set.univ * γ₀'.real Set.univ + γ₁.real Set.univ * γ₁'.real Set.univ) -
      8 * δ ^ 2 * ∫ q, ccotDistortionKernel δ Ω HX HY q *
        Real.sqrt ((γ₀.rnDeriv γ q.1).toReal * (γ₁.rnDeriv γ q.1).toReal *
          ((γ₀'.rnDeriv γ' q.2).toReal * (γ₁'.rnDeriv γ' q.2).toReal)) ∂(γ.prod γ') := by
  have hd : Measurable fun q : (HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier') ↦
      |HX.ω (q.1.1, q.2.1) - HY.ω (q.1.2, q.2.2)| :=
    continuous_abs.measurable.comp (measurable_ccotDiff HX HY)
  have hae1 : (∫ q, genConeDist δ Ω (ccotConePointX HX HY γ₀ γ₀' γ γ' q)
      (ccotConePointY HX HY γ₁ γ₁' γ γ' q) ^ 2 ∂(γ.prod γ')) =
      ∫ q, 4 * δ ^ 2 * (((γ₀.prod γ₀').rnDeriv (γ.prod γ') q).toReal +
        ((γ₁.prod γ₁').rnDeriv (γ.prod γ') q).toReal -
        2 * Real.sqrt ((γ₀.prod γ₀').rnDeriv (γ.prod γ') q).toReal *
          Real.sqrt ((γ₁.prod γ₁').rnDeriv (γ.prod γ') q).toReal *
          Ω (|HX.ω (q.1.1, q.2.1) - HY.ω (q.1.2, q.2.2)| / (2 * δ))) ∂(γ.prod γ') := by
    refine integral_congr_ae ?_
    filter_upwards [rnDeriv_prod_ae_eq_sigmaFinite hγ₀ hγ₀',
      rnDeriv_prod_ae_eq_sigmaFinite hγ₁ hγ₁'] with q h0 h1
    have h0' : ((γ₀.prod γ₀').rnDeriv (γ.prod γ') q).toReal =
        (γ₀.rnDeriv γ q.1).toReal * (γ₀'.rnDeriv γ' q.2).toReal := by rw [h0, ENNReal.toReal_mul]
    have h1' : ((γ₁.prod γ₁').rnDeriv (γ.prod γ') q).toReal =
        (γ₁.rnDeriv γ q.1).toReal * (γ₁'.rnDeriv γ' q.2).toReal := by rw [h1, ENNReal.toReal_mul]
    rw [ccotConePointX_apply, ccotConePointY_apply,
      genConeDist_mkPoint_sq hΩ δ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), Real.dist_eq,
      ← h0', ← h1', Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hreal (μ : Measure (HX.Carrier × HY.Carrier)) (ν : Measure (HX.Carrier' × HY.Carrier'))
      [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      (μ.prod ν).real Set.univ = μ.real Set.univ * ν.real Set.univ := by
    rw [Measure.real, Measure.real, Measure.real, ← Set.univ_prod_univ, Measure.prod_prod,
      ENNReal.toReal_mul]
  rw [ccotLossWith_def, hae1, integral_coneQuad_rnDeriv δ hΩ hd (hγ₀.prod hγ₀') (hγ₁.prod hγ₁'),
    hreal, hreal,
    ← integral_rnDeriv_prod_sqrt_eq (ccotDistortionKernel δ Ω HX HY) hγ₀ hγ₁ hγ₀' hγ₁']
  rfl

private lemma ccotLossWith_eq_prodHellingerPairing_aux (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'})
    {γ₀ γ₁ γ : Measure (HX.Carrier × HY.Carrier)}
    {γ₀' γ₁' γ' : Measure (HX.Carrier' × HY.Carrier')}
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [SigmaFinite γ]
    [IsFiniteMeasure γ₀'] [IsFiniteMeasure γ₁'] [SigmaFinite γ']
    (hγ₀ : γ₀ ≪ γ) (hγ₁ : γ₁ ≪ γ) (hγ₀' : γ₀' ≪ γ') (hγ₁' : γ₁' ≪ γ') :
    ccotLossWith δ Ω HX HY γ₀ γ₁ γ₀' γ₁' γ γ' =
      4 * δ ^ 2 * (γ₀.real Set.univ * γ₀'.real Set.univ + γ₁.real Set.univ * γ₁'.real Set.univ) -
      8 * δ ^ 2 * prodHellingerPairing (ccotDistortionKernel δ Ω HX HY) γ₀ γ₁ γ₀' γ₁' := by
  rw [ccotLossWith_eq_formula_of_isFiniteMeasure δ hΩ HX HY hγ₀ hγ₁ hγ₀' hγ₁',
    prodHellingerPairing_eq_hellingerPairing_prod (measurable_ccotDistortionKernel δ HX HY hΩ)
      (fun _ ↦ hΩ.nonneg _),
    hellingerPairing_eq_of_ac_sigmaFinite _ (hγ₀.prod hγ₀') (hγ₁.prod hγ₁'),
    integral_rnDeriv_prod_sqrt_eq _ hγ₀ hγ₁ hγ₀' hγ₁']

theorem ccotLossWith_eq_ccotLoss (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'})
    {γ₀ γ₁ γ : Measure (HX.Carrier × HY.Carrier)}
    {γ₀' γ₁' γ' : Measure (HX.Carrier' × HY.Carrier')}
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [SigmaFinite γ]
    [IsFiniteMeasure γ₀'] [IsFiniteMeasure γ₁'] [SigmaFinite γ']
    (hγ₀ : γ₀ ≪ γ) (hγ₁ : γ₁ ≪ γ) (hγ₀' : γ₀' ≪ γ') (hγ₁' : γ₁' ≪ γ') :
    ccotLossWith δ Ω HX HY γ₀ γ₁ γ₀' γ₁' γ γ' = ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁' := by
  rw [ccotLoss_def, ccotLossWith_eq_prodHellingerPairing_aux δ hΩ HX HY hγ₀ hγ₁ hγ₀' hγ₁',
    ccotLossWith_eq_prodHellingerPairing_aux δ hΩ HX HY
      (Measure.le_add_right le_rfl).absolutelyContinuous
      (Measure.le_add_left le_rfl).absolutelyContinuous
      (Measure.le_add_right le_rfl).absolutelyContinuous
      (Measure.le_add_left le_rfl).absolutelyContinuous]

theorem ccotLoss_eq_prodHellingerPairing_of_isFiniteMeasure (δ : ℝ) {Ω : ℝ → ℝ}
    (hΩ : IsConeKernel Ω) (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'})
    (γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier)) (γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier'))
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [IsFiniteMeasure γ₀'] [IsFiniteMeasure γ₁'] :
    ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁' =
      4 * δ ^ 2 * (γ₀.real Set.univ * γ₀'.real Set.univ + γ₁.real Set.univ * γ₁'.real Set.univ) -
      8 * δ ^ 2 * prodHellingerPairing (ccotDistortionKernel δ Ω HX HY) γ₀ γ₁ γ₀' γ₁' :=
  ccotLossWith_eq_prodHellingerPairing_aux δ hΩ HX HY
    (Measure.le_add_right le_rfl).absolutelyContinuous
    (Measure.le_add_left le_rfl).absolutelyContinuous
    (Measure.le_add_right le_rfl).absolutelyContinuous
    (Measure.le_add_left le_rfl).absolutelyContinuous

theorem ccotLossWith_eq_formula (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {HX : MeasureHypernetwork.{u, u'}} {HY : MeasureHypernetwork.{v, v'}}
    {γ₀ γ₁ γ : Measure (HX.Carrier × HY.Carrier)}
    {γ₀' γ₁' γ' : Measure (HX.Carrier' × HY.Carrier')}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ) (hγ' : IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ')
    [SigmaFinite γ] [SigmaFinite γ']
    (hγ₀ : γ₀ ≪ γ) (hγ₁ : γ₁ ≪ γ) (hγ₀' : γ₀' ≪ γ') (hγ₁' : γ₁' ≪ γ') :
    ccotLossWith δ Ω HX HY γ₀ γ₁ γ₀' γ₁' γ γ' =
      4 * δ ^ 2 * (HX.μ.real Set.univ * HX.μ'.real Set.univ +
        HY.μ.real Set.univ * HY.μ'.real Set.univ) -
      8 * δ ^ 2 * ∫ q, ccotDistortionKernel δ Ω HX HY q *
        Real.sqrt ((γ₀.rnDeriv γ q.1).toReal * (γ₁.rnDeriv γ q.1).toReal *
          ((γ₀'.rnDeriv γ' q.2).toReal * (γ₁'.rnDeriv γ' q.2).toReal)) ∂(γ.prod γ') := by
  have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  have := hγ'.isFiniteMeasure_fst; have := hγ'.isFiniteMeasure_snd
  rw [ccotLossWith_eq_formula_of_isFiniteMeasure δ hΩ HX HY hγ₀ hγ₁ hγ₀' hγ₁',
    hγ.real_univ_left, hγ.real_univ_right, hγ'.real_univ_left, hγ'.real_univ_right]

theorem ccotLoss_eq_prodHellingerPairing (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {HX : MeasureHypernetwork.{u, u'}} {HY : MeasureHypernetwork.{v, v'}}
    {γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier)} {γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier')}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ) (hγ' : IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ') :
    ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁' =
      4 * δ ^ 2 * (HX.μ.real Set.univ * HX.μ'.real Set.univ +
        HY.μ.real Set.univ * HY.μ'.real Set.univ) -
      8 * δ ^ 2 * prodHellingerPairing (ccotDistortionKernel δ Ω HX HY) γ₀ γ₁ γ₀' γ₁' := by
  have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  have := hγ'.isFiniteMeasure_fst; have := hγ'.isFiniteMeasure_snd
  rw [ccotLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩ HX HY γ₀ γ₁ γ₀' γ₁',
    hγ.real_univ_left, hγ.real_univ_right, hγ'.real_univ_left, hγ'.real_univ_right]

theorem ccotDist_sq_le_ccotLoss (δ : ℝ) (Ω : ℝ → ℝ) {HX : MeasureHypernetwork.{u, u'}}
    {HY : MeasureHypernetwork.{v, v'}} {γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier)}
    {γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier')}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ) (hγ' : IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ') :
    ccotDist δ Ω HX HY ^ 2 ≤ ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁' := by
  rw [ccotDist_sq_eq_sInf_of_exists δ Ω HX HY ⟨⟨γ₀, γ₁, hγ⟩, ⟨γ₀', γ₁', hγ'⟩⟩]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, _, _, _, hr⟩ ↦ hr ▸ ccotLoss_nonneg _ _ _ _ _ _ _ _⟩
    ⟨γ₀, γ₁, γ₀', γ₁', hγ, hγ', rfl⟩

theorem ccotDist_le_sqrt_ccotLoss (δ : ℝ) (Ω : ℝ → ℝ) {HX : MeasureHypernetwork.{u, u'}}
    {HY : MeasureHypernetwork.{v, v'}} {γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier)}
    {γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier')}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ) (hγ' : IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ') :
    ccotDist δ Ω HX HY ≤ Real.sqrt (ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁') := by
  rw [← Real.sqrt_sq (ccotDist_nonneg δ Ω HX HY)]
  exact Real.sqrt_le_sqrt (ccotDist_sq_le_ccotLoss δ Ω hγ hγ')

private lemma prodHellingerPairing_eq_zero_of_zero {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] {Φ : A × B → ℝ} (hΦ : Measurable Φ) (hΦ_nn : ∀ p, 0 ≤ Φ p)
    {μ₀ μ₁ : Measure A} {ν₀ ν₁ : Measure B} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁]
    (h : μ₀ = 0 ∨ μ₁ = 0 ∨ ν₀ = 0 ∨ ν₁ = 0) :
    prodHellingerPairing Φ μ₀ μ₁ ν₀ ν₁ = 0 := by
  rw [prodHellingerPairing_eq_hellingerPairing_prod hΦ hΦ_nn, hellingerPairing_def]
  have h0 : ∀ (α β : Measure (A × B)), [IsFiniteMeasure α] → [IsFiniteMeasure β] →
      (α = 0 ∨ β = 0) →
      ∫ z, Φ z * Real.sqrt (α.rnDeriv (α + β) z).toReal *
        Real.sqrt (β.rnDeriv (α + β) z).toReal ∂(α + β) = 0 := by
    intro α β _ _ hαβ
    rcases hαβ with rfl | rfl
    · rw [zero_add]
      have hzero : (fun z ↦ Φ z * Real.sqrt ((0 : Measure (A × B)).rnDeriv β z).toReal *
          Real.sqrt (β.rnDeriv β z).toReal) =ᵐ[β] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Measure.rnDeriv_zero β] with z hz
        simp [hz]
      rw [integral_congr_ae hzero, integral_zero]
    · rw [add_zero]
      have hzero : (fun z ↦ Φ z * Real.sqrt (α.rnDeriv α z).toReal *
          Real.sqrt ((0 : Measure (A × B)).rnDeriv α z).toReal) =ᵐ[α] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Measure.rnDeriv_zero α] with z hz
        simp [hz]
      rw [integral_congr_ae hzero, integral_zero]
  exact h0 _ _ (by rcases h with rfl | rfl | rfl | rfl <;> simp)

private lemma ccotLoss_eq_of_prod_zero_left (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {HX : MeasureHypernetwork.{u, u'}} {HY : MeasureHypernetwork.{v, v'}}
    {γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier)} {γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier')}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ) (hγ' : IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ')
    (h : HX.μ = 0 ∨ HX.μ' = 0) :
    ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁' = 4 * δ ^ 2 * (HY.μ.real Set.univ * HY.μ'.real Set.univ) := by
  have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  have := hγ'.isFiniteMeasure_fst; have := hγ'.isFiniteMeasure_snd
  have hγ_zero : γ₀ = 0 ∨ γ₀' = 0 := by
    rcases h with hμ | hμ'
    · left; rw [← Measure.measure_univ_eq_zero, hγ.measure_univ_left, hμ]; simp
    · right; rw [← Measure.measure_univ_eq_zero, hγ'.measure_univ_left, hμ']; simp
  have hprod : HX.μ.real Set.univ * HX.μ'.real Set.univ = 0 := by
    rcases h with hμ | hμ'
    · simp [hμ, Measure.real]
    · simp [hμ', Measure.real]
  have hP : prodHellingerPairing (ccotDistortionKernel δ Ω HX HY) γ₀ γ₁ γ₀' γ₁' = 0 :=
    prodHellingerPairing_eq_zero_of_zero (measurable_ccotDistortionKernel δ HX HY hΩ)
      (fun _ ↦ hΩ.nonneg _) (hγ_zero.imp id (fun h' ↦ Or.inr (Or.inl h')))
  rw [ccotLoss_eq_prodHellingerPairing δ hΩ hγ hγ', hprod, zero_add, hP, mul_zero, sub_zero]

private lemma ccotLoss_eq_of_prod_zero_right (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {HX : MeasureHypernetwork.{u, u'}} {HY : MeasureHypernetwork.{v, v'}}
    {γ₀ γ₁ : Measure (HX.Carrier × HY.Carrier)} {γ₀' γ₁' : Measure (HX.Carrier' × HY.Carrier')}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ) (hγ' : IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ')
    (h : HY.μ = 0 ∨ HY.μ' = 0) :
    ccotLoss δ Ω HX HY γ₀ γ₁ γ₀' γ₁' = 4 * δ ^ 2 * (HX.μ.real Set.univ * HX.μ'.real Set.univ) := by
  have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  have := hγ'.isFiniteMeasure_fst; have := hγ'.isFiniteMeasure_snd
  have hγ_zero : γ₁ = 0 ∨ γ₁' = 0 := by
    rcases h with hμ | hμ'
    · left; rw [← Measure.measure_univ_eq_zero, hγ.measure_univ_right, hμ]; simp
    · right; rw [← Measure.measure_univ_eq_zero, hγ'.measure_univ_right, hμ']; simp
  have hprod : HY.μ.real Set.univ * HY.μ'.real Set.univ = 0 := by
    rcases h with hμ | hμ'
    · simp [hμ, Measure.real]
    · simp [hμ', Measure.real]
  have hP : prodHellingerPairing (ccotDistortionKernel δ Ω HX HY) γ₀ γ₁ γ₀' γ₁' = 0 :=
    prodHellingerPairing_eq_zero_of_zero (measurable_ccotDistortionKernel δ HX HY hΩ)
      (fun _ ↦ hΩ.nonneg _) (Or.inr (hγ_zero.imp id (fun h' ↦ Or.inr h')))
  rw [ccotLoss_eq_prodHellingerPairing δ hΩ hγ hγ', hprod, add_zero, hP, mul_zero, sub_zero]

theorem ccotDist_eq_of_prod_zero_left (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {HX : MeasureHypernetwork.{u, u'}} {HY : MeasureHypernetwork.{v, v'}}
    (h : HX.μ = 0 ∨ HX.μ' = 0) :
    ccotDist δ Ω HX HY = 2 * |δ| * Real.sqrt (HY.μ.real Set.univ * HY.μ'.real Set.univ) := by
  have hprod : HX.μ.real Set.univ * HX.μ'.real Set.univ = 0 := by
    rcases h with hμ | hμ'
    · simp [hμ, Measure.real]
    · simp [hμ', Measure.real]
  by_cases hne : (∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ) ∧
      (∃ γ₀' γ₁', IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ')
  · obtain ⟨⟨γ₀, γ₁, hγ⟩, ⟨γ₀', γ₁', hγ'⟩⟩ := hne
    have hsq : ccotDist δ Ω HX HY ^ 2 =
        4 * δ ^ 2 * (HY.μ.real Set.univ * HY.μ'.real Set.univ) := by
      apply le_antisymm
      · exact (ccotDist_sq_le_ccotLoss δ Ω hγ hγ').trans_eq
          (ccotLoss_eq_of_prod_zero_left δ hΩ hγ hγ' h)
      · exact le_ccotDist_sq_of_forall_of_nonempty δ Ω HX HY ⟨⟨γ₀, γ₁, hγ⟩, ⟨γ₀', γ₁', hγ'⟩⟩
          fun η₀ η₁ η₀' η₁' hη hη' ↦ (ccotLoss_eq_of_prod_zero_left δ hΩ hη hη' h).ge
    rw [← Real.sqrt_sq (ccotDist_nonneg δ Ω HX HY), hsq, Real.sqrt_mul (by positivity),
      show (4 * δ ^ 2 : ℝ) = (2 * |δ|) ^ 2 by nlinarith [sq_abs δ],
      Real.sqrt_sq (by positivity)]
  · rw [ccotDist_eq_of_not_exists δ Ω HX HY hne, hprod, zero_add]

theorem ccotDist_eq_of_prod_zero_right (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {HX : MeasureHypernetwork.{u, u'}} {HY : MeasureHypernetwork.{v, v'}}
    (h : HY.μ = 0 ∨ HY.μ' = 0) :
    ccotDist δ Ω HX HY = 2 * |δ| * Real.sqrt (HX.μ.real Set.univ * HX.μ'.real Set.univ) := by
  have hprod : HY.μ.real Set.univ * HY.μ'.real Set.univ = 0 := by
    rcases h with hμ | hμ'
    · simp [hμ, Measure.real]
    · simp [hμ', Measure.real]
  by_cases hne : (∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ HX.μ HY.μ) ∧
      (∃ γ₀' γ₁', IsHeteroSemiCoupling γ₀' γ₁' HX.μ' HY.μ')
  · obtain ⟨⟨γ₀, γ₁, hγ⟩, ⟨γ₀', γ₁', hγ'⟩⟩ := hne
    have hsq : ccotDist δ Ω HX HY ^ 2 =
        4 * δ ^ 2 * (HX.μ.real Set.univ * HX.μ'.real Set.univ) := by
      apply le_antisymm
      · exact (ccotDist_sq_le_ccotLoss δ Ω hγ hγ').trans_eq
          (ccotLoss_eq_of_prod_zero_right δ hΩ hγ hγ' h)
      · exact le_ccotDist_sq_of_forall_of_nonempty δ Ω HX HY ⟨⟨γ₀, γ₁, hγ⟩, ⟨γ₀', γ₁', hγ'⟩⟩
          fun η₀ η₁ η₀' η₁' hη hη' ↦ (ccotLoss_eq_of_prod_zero_right δ hΩ hη hη' h).ge
    rw [← Real.sqrt_sq (ccotDist_nonneg δ Ω HX HY), hsq, Real.sqrt_mul (by positivity),
      show (4 * δ ^ 2 : ℝ) = (2 * |δ|) ^ 2 by nlinarith [sq_abs δ],
      Real.sqrt_sq (by positivity)]
  · rw [ccotDist_eq_of_not_exists δ Ω HX HY hne, hprod, add_zero]

/-- Weak isomorphism between measure hypernetworks via Polish Borel parameter spaces `(Z, μ_Z)`
and `(Z', μ_{Z'})` with $L^\infty$-pullback kernel agreement. -/
def MeasureHypernetwork.WeaklyIsomorphic (HX : MeasureHypernetwork.{u, u'})
    (HY : MeasureHypernetwork.{v, v'}) : Prop :=
  ∃ (Z : Type (max u v)) (_ : TopologicalSpace Z) (_ : PolishSpace Z)
    (_ : MeasurableSpace Z) (_ : BorelSpace Z) (μZ : Measure Z) (_ : IsFiniteMeasure μZ)
    (Z' : Type (max u' v')) (_ : TopologicalSpace Z') (_ : PolishSpace Z')
    (_ : MeasurableSpace Z') (_ : BorelSpace Z') (μZ' : Measure Z') (_ : IsFiniteMeasure μZ')
    (f : Z → HX.Carrier) (f' : Z' → HX.Carrier') (g : Z → HY.Carrier) (g' : Z' → HY.Carrier'),
    Measurable f ∧ Measurable f' ∧ Measurable g ∧ Measurable g' ∧
    μZ.map f = HX.μ ∧ μZ'.map f' = HX.μ' ∧ μZ.map g = HY.μ ∧ μZ'.map g' = HY.μ' ∧
    eLpNorm (fun q : Z × Z' ↦ HX.ω (f q.1, f' q.2) - HY.ω (g q.1, g' q.2)) ⊤ (μZ.prod μZ') = 0
theorem MeasureHypernetwork.weaklyIsomorphic_def (HX : MeasureHypernetwork.{u, u'})
    (HY : MeasureHypernetwork.{v, v'}) : HX.WeaklyIsomorphic HY ↔
      ∃ (Z : Type (max u v)) (_ : TopologicalSpace Z) (_ : PolishSpace Z)
        (_ : MeasurableSpace Z) (_ : BorelSpace Z) (μZ : Measure Z) (_ : IsFiniteMeasure μZ)
        (Z' : Type (max u' v')) (_ : TopologicalSpace Z') (_ : PolishSpace Z')
        (_ : MeasurableSpace Z') (_ : BorelSpace Z') (μZ' : Measure Z') (_ : IsFiniteMeasure μZ')
        (f : Z → HX.Carrier) (f' : Z' → HX.Carrier') (g : Z → HY.Carrier) (g' : Z' → HY.Carrier'),
        Measurable f ∧ Measurable f' ∧ Measurable g ∧ Measurable g' ∧
        μZ.map f = HX.μ ∧ μZ'.map f' = HX.μ' ∧ μZ.map g = HY.μ ∧ μZ'.map g' = HY.μ' ∧
        eLpNorm (fun q : Z × Z' ↦ HX.ω (f q.1, f' q.2) - HY.ω (g q.1, g' q.2)) ⊤
          (μZ.prod μZ') = 0 := by rfl

theorem MeasureHypernetwork.weaklyIsomorphic_iff_exists_couplings
    {HX : MeasureHypernetwork.{u, u'}} {HY : MeasureHypernetwork.{v, v'}} :
    HX.WeaklyIsomorphic HY ↔
      ∃ (π : Measure (HX.Carrier × HY.Carrier)) (π' : Measure (HX.Carrier' × HY.Carrier')),
        TauCeti.IsCoupling π HX.μ HY.μ ∧ TauCeti.IsCoupling π' HX.μ' HY.μ' ∧
        (fun q : (HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier') ↦ HX.ω (q.1.1, q.2.1))
          =ᵐ[π.prod π'] (fun q ↦ HY.ω (q.1.2, q.2.2)) := by
  constructor
  · rintro ⟨Z, _, _, _, _, μZ, _, Z', _, _, _, _, μZ', _, f, f', g, g',
        hf, hf', hg, hg', hfμ, hf'μ, hgμ, hg'μ, heLp⟩
    let φ : Z → HX.Carrier × HY.Carrier := fun z ↦ (f z, g z)
    let φ' : Z' → HX.Carrier' × HY.Carrier' := fun z' ↦ (f' z', g' z')
    have hφ : Measurable φ := hf.prodMk hg
    have hφ' : Measurable φ' := hf'.prodMk hg'
    refine ⟨μZ.map φ, μZ'.map φ',
      TauCeti.isCoupling_map_prodMk_of_aemeasurable hf.aemeasurable hg.aemeasurable hfμ hgμ,
      TauCeti.isCoupling_map_prodMk_of_aemeasurable hf'.aemeasurable hg'.aemeasurable hf'μ hg'μ, ?_⟩
    have haeZ : (fun p : Z × Z' ↦ HX.ω (f p.1, f' p.2) - HY.ω (g p.1, g' p.2))
        =ᵐ[μZ.prod μZ'] 0 := (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).1 heLp
    have hset : MeasurableSet {q : (HX.Carrier × HY.Carrier) × (HX.Carrier' × HY.Carrier') |
        HX.ω (q.1.1, q.2.1) ≠ HY.ω (q.1.2, q.2.2)} :=
      (measurableSet_eq_fun (HX.measurable_ω.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))) (HY.measurable_ω.comp
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))).compl
    rw [Filter.EventuallyEq, ae_iff, Measure.map_prod_map _ _ hφ hφ',
      Measure.map_apply (hφ.prodMap hφ') hset]
    exact measure_mono_null (fun p hp ↦ sub_ne_zero.2 hp) (ae_iff.1 haeZ)
  · rintro ⟨π, π', hπ, hπ', hae⟩
    have := hπ.isFiniteMeasure; have := hπ'.isFiniteMeasure
    refine ⟨HX.Carrier × HY.Carrier, inferInstance, inferInstance, inferInstance, inferInstance,
      π, inferInstance, HX.Carrier' × HY.Carrier', inferInstance, inferInstance, inferInstance,
      inferInstance, π', inferInstance, Prod.fst, Prod.fst, Prod.snd, Prod.snd,
      measurable_fst, measurable_fst, measurable_snd, measurable_snd,
      hπ.fst_eq, hπ'.fst_eq, hπ.snd_eq, hπ'.snd_eq, ?_⟩
    rw [eLpNorm_eq_zero_iff ENNReal.top_ne_zero]
    filter_upwards [hae] with q hq using sub_eq_zero.2 hq

section UCOT
variable (HX : MeasureHypernetwork.{u, u'}) (HY : MeasureHypernetwork.{v, v'})

/-- Extended-nonnegative-real Unbalanced Co-Optimal Transport objective. -/
def ucotLossENNReal (γ : Measure (HX.Carrier × HY.Carrier))
    (γ' : Measure (HX.Carrier' × HY.Carrier')) : ℝ≥0∞ :=
  (∫⁻ q, ENNReal.ofReal ((HX.ω (q.1.1, q.2.1) - HY.ω (q.1.2, q.2.2)) ^ 2) ∂(γ.prod γ')) +
    InformationTheory.klDiv ((γ.map Prod.fst).prod (γ'.map Prod.fst)) (HX.μ.prod HX.μ') +
    InformationTheory.klDiv ((γ.map Prod.snd).prod (γ'.map Prod.snd)) (HY.μ.prod HY.μ')
theorem ucotLossENNReal_def (γ : Measure (HX.Carrier × HY.Carrier))
    (γ' : Measure (HX.Carrier' × HY.Carrier')) : ucotLossENNReal HX HY γ γ' =
      (∫⁻ q, ENNReal.ofReal ((HX.ω (q.1.1, q.2.1) - HY.ω (q.1.2, q.2.2)) ^ 2) ∂(γ.prod γ')) +
        InformationTheory.klDiv ((γ.map Prod.fst).prod (γ'.map Prod.fst)) (HX.μ.prod HX.μ') +
        InformationTheory.klDiv ((γ.map Prod.snd).prod (γ'.map Prod.snd)) (HY.μ.prod HY.μ') := by
  rfl

/-- Unbalanced Co-Optimal Transport distance $\mathrm{UCOT}(\mathcal{H}_X, \mathcal{H}_Y)$. -/
def ucotDist : ℝ := Real.sqrt ((⨅ (γ : Measure (HX.Carrier × HY.Carrier)) (_ : IsFiniteMeasure γ)
  (γ' : Measure (HX.Carrier' × HY.Carrier')) (_ : IsFiniteMeasure γ'),
    ucotLossENNReal HX HY γ γ').toReal)
theorem ucotDist_def : ucotDist HX HY = Real.sqrt
    ((⨅ (γ : Measure (HX.Carrier × HY.Carrier)) (_ : IsFiniteMeasure γ)
        (γ' : Measure (HX.Carrier' × HY.Carrier')) (_ : IsFiniteMeasure γ'),
        ucotLossENNReal HX HY γ γ').toReal) := by rfl

theorem ucotLossENNReal_zero : ucotLossENNReal HX HY 0 0 =
    HX.μ Set.univ * HX.μ' Set.univ + HY.μ Set.univ * HY.μ' Set.univ ∧
      ucotLossENNReal HX HY 0 0 < ⊤ := by
  have heq : ucotLossENNReal HX HY 0 0 =
      HX.μ Set.univ * HX.μ' Set.univ + HY.μ Set.univ * HY.μ' Set.univ := by
    simp [ucotLossENNReal_def, InformationTheory.klDiv_zero_left, ← Set.univ_prod_univ,
      Measure.prod_prod]
  exact ⟨heq, heq ▸ ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top (measure_lt_top HX.μ _) (measure_lt_top HX.μ' _),
     ENNReal.mul_lt_top (measure_lt_top HY.μ _) (measure_lt_top HY.μ' _)⟩⟩

theorem ucotDist_nonneg : 0 ≤ ucotDist HX HY := Real.sqrt_nonneg _
theorem ucotDist_sq_eq_toReal_iInf : ucotDist HX HY ^ 2 =
    (⨅ (γ : Measure (HX.Carrier × HY.Carrier)) (_ : IsFiniteMeasure γ)
       (γ' : Measure (HX.Carrier' × HY.Carrier')) (_ : IsFiniteMeasure γ'),
       ucotLossENNReal HX HY γ γ').toReal := Real.sq_sqrt ENNReal.toReal_nonneg

theorem le_ucotDist_sq_of_forall {c : ℝ}
    (hc : ∀ (γ : Measure (HX.Carrier × HY.Carrier)) [IsFiniteMeasure γ]
      (γ' : Measure (HX.Carrier' × HY.Carrier')) [IsFiniteMeasure γ'],
      ucotLossENNReal HX HY γ γ' ≠ ⊤ → c ≤ (ucotLossENNReal HX HY γ γ').toReal) :
    c ≤ ucotDist HX HY ^ 2 := by
  rw [ucotDist_sq_eq_toReal_iInf]
  rcases le_or_gt c 0 with hc0 | hcpos
  · exact hc0.trans ENNReal.toReal_nonneg
  let γZ : Measure (HX.Carrier × HY.Carrier) := 0
  let γZ' : Measure (HX.Carrier' × HY.Carrier') := 0
  have hZ : IsFiniteMeasure γZ := inferInstance
  have hZ' : IsFiniteMeasure γZ' := inferInstance
  have hInf_ne_top : (⨅ (γ : Measure (HX.Carrier × HY.Carrier)) (_ : IsFiniteMeasure γ)
      (γ' : Measure (HX.Carrier' × HY.Carrier')) (_ : IsFiniteMeasure γ'),
        ucotLossENNReal HX HY γ γ') ≠ ⊤ :=
    ((iInf_le_of_le γZ (iInf_le_of_le hZ (iInf_le_of_le γZ'
      (iInf_le _ hZ')))).trans_lt (ucotLossENNReal_zero HX HY).2).ne
  have hle : ENNReal.ofReal c ≤ ⨅ (γ : Measure (HX.Carrier × HY.Carrier)) (_ : IsFiniteMeasure γ)
      (γ' : Measure (HX.Carrier' × HY.Carrier')) (_ : IsFiniteMeasure γ'),
        ucotLossENNReal HX HY γ γ' := by
    refine le_iInf fun γ ↦ le_iInf fun _ ↦ le_iInf fun γ' ↦ le_iInf fun _ ↦ ?_
    rcases eq_or_ne (ucotLossENNReal HX HY γ γ') ⊤ with htop | hntop
    · simp [htop]
    · exact (ENNReal.ofReal_le_ofReal (hc γ γ' hntop)).trans_eq (ENNReal.ofReal_toReal hntop)
  simpa [ENNReal.toReal_ofReal hcpos.le] using ENNReal.toReal_mono hInf_ne_top hle
end UCOT

theorem ucotDist_sq_le_of_ne_top {HX : MeasureHypernetwork.{u, u'}}
    {HY : MeasureHypernetwork.{v, v'}} {γ : Measure (HX.Carrier × HY.Carrier)} [IsFiniteMeasure γ]
    {γ' : Measure (HX.Carrier' × HY.Carrier')} [IsFiniteMeasure γ']
    (h : ucotLossENNReal HX HY γ γ' ≠ ⊤) :
    ucotDist HX HY ^ 2 ≤ (ucotLossENNReal HX HY γ γ').toReal := by
  rw [ucotDist_sq_eq_toReal_iInf]
  exact ENNReal.toReal_mono h
    (iInf_le_of_le γ (iInf_le_of_le ‹_› (iInf_le_of_le γ' (iInf_le _ ‹_›))))

/-! ### 4. Conic Gromov–Wasserstein Loss, `CGW_δ`, and Network Weak Isomorphism -/

section CGW
variable (δ : ℝ) (Ω : ℝ → ℝ) (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})

/-- First cone-lift map $p_X^{\gamma_0, \gamma}$ into `GenMetricCone ℝ` for `CGW`. -/
def cgwConePointX (γ₀ γ : Measure (NX.Carrier × NY.Carrier))
    (q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier)) : GenMetricCone ℝ :=
  .mkPoint (NX.ω (q.1.1, q.2.1))
    (Real.sqrt ((γ₀.rnDeriv γ q.1).toReal * (γ₀.rnDeriv γ q.2).toReal))
theorem cgwConePointX_def (γ₀ γ : Measure (NX.Carrier × NY.Carrier)) :
    cgwConePointX NX NY γ₀ γ = fun q ↦ .mkPoint (NX.ω (q.1.1, q.2.1))
      (Real.sqrt ((γ₀.rnDeriv γ q.1).toReal * (γ₀.rnDeriv γ q.2).toReal)) := by rfl
@[simp] theorem cgwConePointX_apply (γ₀ γ : Measure (NX.Carrier × NY.Carrier))
    (q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier)) :
    cgwConePointX NX NY γ₀ γ q = .mkPoint (NX.ω (q.1.1, q.2.1))
      (Real.sqrt ((γ₀.rnDeriv γ q.1).toReal * (γ₀.rnDeriv γ q.2).toReal)) := by rfl

/-- Second cone-lift map $p_Y^{\gamma_1, \gamma}$ into `GenMetricCone ℝ` for `CGW`. -/
def cgwConePointY (γ₁ γ : Measure (NX.Carrier × NY.Carrier))
    (q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier)) : GenMetricCone ℝ :=
  .mkPoint (NY.ω (q.1.2, q.2.2))
    (Real.sqrt ((γ₁.rnDeriv γ q.1).toReal * (γ₁.rnDeriv γ q.2).toReal))
theorem cgwConePointY_def (γ₁ γ : Measure (NX.Carrier × NY.Carrier)) :
    cgwConePointY NX NY γ₁ γ = fun q ↦ .mkPoint (NY.ω (q.1.2, q.2.2))
      (Real.sqrt ((γ₁.rnDeriv γ q.1).toReal * (γ₁.rnDeriv γ q.2).toReal)) := by rfl
@[simp] theorem cgwConePointY_apply (γ₁ γ : Measure (NX.Carrier × NY.Carrier))
    (q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier)) :
    cgwConePointY NX NY γ₁ γ q = .mkPoint (NY.ω (q.1.2, q.2.2))
      (Real.sqrt ((γ₁.rnDeriv γ q.1).toReal * (γ₁.rnDeriv γ q.2).toReal)) := by rfl

/-- Attenuation distortion kernel $\Omega(|\omega_X(x, x') - \omega_Y(y, y')| / (2\delta))$ for
Conic Gromov–Wasserstein distance. -/
def cgwDistortionKernel (q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier)) : ℝ :=
  Ω (|NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)| / (2 * δ))
theorem cgwDistortionKernel_def : cgwDistortionKernel δ Ω NX NY =
    fun q ↦ Ω (|NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)| / (2 * δ)) := by rfl
@[simp] theorem cgwDistortionKernel_apply
    (q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier)) :
    cgwDistortionKernel δ Ω NX NY q =
      Ω (|NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)| / (2 * δ)) := by rfl
theorem measurable_cgwDistortionKernel {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω) :
    Measurable (cgwDistortionKernel δ Ω NX NY) :=
  measurable_ccotDistortionKernel δ NX.toHypernetwork NY.toHypernetwork hΩ

/-- Conic Gromov–Wasserstein loss $\mathbf{H}_\delta(\gamma_0, \gamma_1)$ with respect to `γ`. -/
def cgwLossWith (γ₀ γ₁ γ : Measure (NX.Carrier × NY.Carrier)) : ℝ :=
  ∫ q, genConeDist δ Ω (cgwConePointX NX NY γ₀ γ q) (cgwConePointY NX NY γ₁ γ q) ^ 2 ∂(γ.prod γ)
theorem cgwLossWith_def (γ₀ γ₁ γ : Measure (NX.Carrier × NY.Carrier)) :
    cgwLossWith δ Ω NX NY γ₀ γ₁ γ = ∫ q, genConeDist δ Ω (cgwConePointX NX NY γ₀ γ q)
      (cgwConePointY NX NY γ₁ γ q) ^ 2 ∂(γ.prod γ) := by rfl

/-- Canonical Conic Gromov–Wasserstein loss evaluated against `γ₀ + γ₁`. -/
def cgwLoss (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) : ℝ := cgwLossWith δ Ω NX NY γ₀ γ₁ (γ₀ + γ₁)
theorem cgwLoss_def (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) :
    cgwLoss δ Ω NX NY γ₀ γ₁ = cgwLossWith δ Ω NX NY γ₀ γ₁ (γ₀ + γ₁) := by rfl

/-- Conic Gromov–Wasserstein distance $\mathrm{CGW}_\delta(\mathcal{N}_X, \mathcal{N}_Y)$. -/
def cgwDist : ℝ :=
  @ite _ (∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ)
    (Classical.propDecidable _)
    (Real.sqrt (sInf {r : ℝ | ∃ γ₀ γ₁,
      IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ ∧ cgwLoss δ Ω NX NY γ₀ γ₁ = r}))
    (2 * |δ| * Real.sqrt (NX.μ.real Set.univ ^ 2 + NY.μ.real Set.univ ^ 2))
theorem cgwDist_def : cgwDist δ Ω NX NY =
    @ite _ (∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ)
      (Classical.propDecidable _)
      (Real.sqrt (sInf {r : ℝ | ∃ γ₀ γ₁,
        IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ ∧ cgwLoss δ Ω NX NY γ₀ γ₁ = r}))
      (2 * |δ| * Real.sqrt (NX.μ.real Set.univ ^ 2 + NY.μ.real Set.univ ^ 2)) := by rfl

@[simp] theorem ccotDistortionKernel_toHypernetwork :
    ccotDistortionKernel δ Ω NX.toHypernetwork NY.toHypernetwork =
      cgwDistortionKernel δ Ω NX NY := by rfl
@[simp] theorem ccotLossWith_toHypernetwork_diag (γ₀ γ₁ γ : Measure (NX.Carrier × NY.Carrier)) :
    ccotLossWith δ Ω NX.toHypernetwork NY.toHypernetwork γ₀ γ₁ γ₀ γ₁ γ γ =
      cgwLossWith δ Ω NX NY γ₀ γ₁ γ := by rfl
@[simp] theorem ccotLoss_toHypernetwork_diag (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) :
    ccotLoss δ Ω NX.toHypernetwork NY.toHypernetwork γ₀ γ₁ γ₀ γ₁ =
      cgwLoss δ Ω NX NY γ₀ γ₁ := by rfl

theorem cgwLossWith_nonneg (γ₀ γ₁ γ : Measure (NX.Carrier × NY.Carrier)) :
    0 ≤ cgwLossWith δ Ω NX NY γ₀ γ₁ γ :=
  ccotLossWith_nonneg δ Ω NX.toHypernetwork NY.toHypernetwork γ₀ γ₁ γ₀ γ₁ γ γ
theorem cgwLoss_nonneg (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) :
    0 ≤ cgwLoss δ Ω NX NY γ₀ γ₁ :=
  ccotLoss_nonneg δ Ω NX.toHypernetwork NY.toHypernetwork γ₀ γ₁ γ₀ γ₁
theorem cgwDist_nonneg : 0 ≤ cgwDist δ Ω NX NY := by
  classical rw [cgwDist_def]; split_ifs
  · exact Real.sqrt_nonneg _
  · positivity
theorem cgwDist_eq_of_not_exists (hne : ¬ ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) :
    cgwDist δ Ω NX NY =
      2 * |δ| * Real.sqrt (NX.μ.real Set.univ ^ 2 + NY.μ.real Set.univ ^ 2) := by
  classical simp only [cgwDist_def, hne, ↓reduceIte]
theorem cgwDist_sq_eq_sInf_of_exists (hne : ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) :
    cgwDist δ Ω NX NY ^ 2 =
      sInf {r : ℝ | ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ ∧
        cgwLoss δ Ω NX NY γ₀ γ₁ = r} := by
  classical simp only [cgwDist_def, hne, ↓reduceIte]
  exact Real.sq_sqrt (Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ cgwLoss_nonneg _ _ _ _ _ _)
theorem cgwDist_sq_eq_sInf [Nonempty NX.Carrier] [Nonempty NY.Carrier] :
    cgwDist δ Ω NX NY ^ 2 =
      sInf {r : ℝ | ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ ∧ cgwLoss δ Ω NX NY γ₀ γ₁ = r} :=
  cgwDist_sq_eq_sInf_of_exists δ Ω NX NY (exists_isHeteroSemiCoupling NX.μ NY.μ)
theorem le_cgwDist_sq_of_forall_of_nonempty
    (hne : ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) {c : ℝ}
    (hc : ∀ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ → c ≤ cgwLoss δ Ω NX NY γ₀ γ₁) :
    c ≤ cgwDist δ Ω NX NY ^ 2 := by
  rw [cgwDist_sq_eq_sInf_of_exists δ Ω NX NY hne]; obtain ⟨γ₀, γ₁, hγ⟩ := hne
  exact le_csInf ⟨cgwLoss δ Ω NX NY γ₀ γ₁, γ₀, γ₁, hγ, rfl⟩
    fun _ ⟨η₀, η₁, hη, hr⟩ ↦ hr ▸ hc η₀ η₁ hη
theorem le_cgwDist_sq_of_forall [Nonempty NX.Carrier] [Nonempty NY.Carrier] {c : ℝ}
    (hc : ∀ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ → c ≤ cgwLoss δ Ω NX NY γ₀ γ₁) :
    c ≤ cgwDist δ Ω NX NY ^ 2 :=
  le_cgwDist_sq_of_forall_of_nonempty δ Ω NX NY (exists_isHeteroSemiCoupling NX.μ NY.μ) hc
end CGW

theorem cgwLossWith_eq_formula (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}}
    {γ₀ γ₁ γ : Measure (NX.Carrier × NY.Carrier)}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) [SigmaFinite γ] (hγ₀ : γ₀ ≪ γ) (hγ₁ : γ₁ ≪ γ) :
    cgwLossWith δ Ω NX NY γ₀ γ₁ γ = 4 * δ ^ 2 * (NX.μ.real Set.univ ^ 2 + NY.μ.real Set.univ ^ 2) -
      8 * δ ^ 2 * ∫ q, cgwDistortionKernel δ Ω NX NY q *
        Real.sqrt ((γ₀.rnDeriv γ q.1).toReal * (γ₁.rnDeriv γ q.1).toReal *
          ((γ₀.rnDeriv γ q.2).toReal * (γ₁.rnDeriv γ q.2).toReal)) ∂(γ.prod γ) := by
  refine (@ccotLossWith_eq_formula δ Ω hΩ NX.toHypernetwork NY.toHypernetwork γ₀ γ₁ γ γ₀ γ₁ γ
    hγ hγ ‹_› ‹_› hγ₀ hγ₁ hγ₀ hγ₁).trans ?_
  change 4 * δ ^ 2 * (NX.μ.real Set.univ * NX.μ.real Set.univ +
      NY.μ.real Set.univ * NY.μ.real Set.univ) - _ = _
  rw [← sq, ← sq]; rfl

theorem cgwLossWith_eq_cgwLoss (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    {γ₀ γ₁ γ : Measure (NX.Carrier × NY.Carrier)}
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [SigmaFinite γ] (hγ₀ : γ₀ ≪ γ) (hγ₁ : γ₁ ≪ γ) :
    cgwLossWith δ Ω NX NY γ₀ γ₁ γ = cgwLoss δ Ω NX NY γ₀ γ₁ :=
  @ccotLossWith_eq_ccotLoss δ Ω hΩ NX.toHypernetwork NY.toHypernetwork γ₀ γ₁ γ γ₀ γ₁ γ
    ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› hγ₀ hγ₁ hγ₀ hγ₁

theorem cgwLoss_eq_prodHellingerPairing_of_isFiniteMeasure (δ : ℝ) {Ω : ℝ → ℝ}
    (hΩ : IsConeKernel Ω) (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)) [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    cgwLoss δ Ω NX NY γ₀ γ₁ = 4 * δ ^ 2 * (γ₀.real Set.univ ^ 2 + γ₁.real Set.univ ^ 2) -
      8 * δ ^ 2 * prodHellingerPairing (cgwDistortionKernel δ Ω NX NY) γ₀ γ₁ γ₀ γ₁ := by
  refine (@ccotLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ Ω hΩ
    NX.toHypernetwork NY.toHypernetwork γ₀ γ₁ γ₀ γ₁ ‹_› ‹_› ‹_› ‹_›).trans ?_
  change 4 * δ ^ 2 * (γ₀.real Set.univ * γ₀.real Set.univ +
      γ₁.real Set.univ * γ₁.real Set.univ) - _ = _
  rw [← sq, ← sq]; rfl

theorem cgwLoss_eq_prodHellingerPairing (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}}
    {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)} (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) :
    cgwLoss δ Ω NX NY γ₀ γ₁ = 4 * δ ^ 2 * (NX.μ.real Set.univ ^ 2 + NY.μ.real Set.univ ^ 2) -
      8 * δ ^ 2 * prodHellingerPairing (cgwDistortionKernel δ Ω NX NY) γ₀ γ₁ γ₀ γ₁ := by
  refine (ccotLoss_eq_prodHellingerPairing (HX := NX.toHypernetwork) (HY := NY.toHypernetwork)
    δ hΩ hγ hγ).trans ?_
  change 4 * δ ^ 2 * (NX.μ.real Set.univ * NX.μ.real Set.univ +
      NY.μ.real Set.univ * NY.μ.real Set.univ) - _ = _
  rw [← sq, ← sq]; rfl

theorem cgwDist_sq_le_cgwLoss (δ : ℝ) (Ω : ℝ → ℝ) {NX : MeasureNetwork.{u}}
    {NY : MeasureNetwork.{v}} {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) :
    cgwDist δ Ω NX NY ^ 2 ≤ cgwLoss δ Ω NX NY γ₀ γ₁ := by
  rw [cgwDist_sq_eq_sInf_of_exists δ Ω NX NY ⟨γ₀, γ₁, hγ⟩]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ cgwLoss_nonneg _ _ _ _ _ _⟩ ⟨γ₀, γ₁, hγ, rfl⟩

theorem cgwDist_le_sqrt_cgwLoss (δ : ℝ) (Ω : ℝ → ℝ) {NX : MeasureNetwork.{u}}
    {NY : MeasureNetwork.{v}} {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) :
    cgwDist δ Ω NX NY ≤ Real.sqrt (cgwLoss δ Ω NX NY γ₀ γ₁) := by
  rw [← Real.sqrt_sq (cgwDist_nonneg δ Ω NX NY)]
  exact Real.sqrt_le_sqrt (cgwDist_sq_le_cgwLoss δ Ω hγ)

theorem cgwDist_eq_of_mu_eq_zero_left (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}} (h : NX.μ = 0) :
    cgwDist δ Ω NX NY = 2 * |δ| * NY.μ.real Set.univ := by
  by_cases hne : ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ
  · obtain ⟨γ₀, γ₁, hγ⟩ := hne
    have hloss : ∀ η₀ η₁, IsHeteroSemiCoupling η₀ η₁ NX.μ NY.μ →
        cgwLoss δ Ω NX NY η₀ η₁ = 4 * δ ^ 2 * NY.μ.real Set.univ ^ 2 := fun η₀ η₁ hη ↦ by
      refine (ccotLoss_eq_of_prod_zero_left (HX := NX.toHypernetwork) (HY := NY.toHypernetwork)
        δ hΩ hη hη (Or.inl h)).trans ?_
      change 4 * δ ^ 2 * (NY.μ.real Set.univ * NY.μ.real Set.univ) = _
      rw [← sq]
    have hsq : cgwDist δ Ω NX NY ^ 2 = 4 * δ ^ 2 * NY.μ.real Set.univ ^ 2 := by
      apply le_antisymm
      · exact (cgwDist_sq_le_cgwLoss δ Ω hγ).trans_eq (hloss γ₀ γ₁ hγ)
      · exact le_cgwDist_sq_of_forall_of_nonempty δ Ω NX NY ⟨γ₀, γ₁, hγ⟩
          fun η₀ η₁ hη ↦ (hloss η₀ η₁ hη).ge
    rw [← Real.sqrt_sq (cgwDist_nonneg δ Ω NX NY), hsq,
      show (4 * δ ^ 2 * NY.μ.real Set.univ ^ 2 : ℝ) = (2 * |δ| * NY.μ.real Set.univ) ^ 2 by
        nlinarith [sq_abs δ],
      Real.sqrt_sq (by positivity)]
  · rw [cgwDist_eq_of_not_exists δ Ω NX NY hne, h,
      show (0 : Measure NX.Carrier).real Set.univ = 0 by simp [Measure.real],
      zero_pow two_ne_zero, zero_add, Real.sqrt_sq measureReal_nonneg]

theorem cgwDist_eq_of_mu_eq_zero_right (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}} (h : NY.μ = 0) :
    cgwDist δ Ω NX NY = 2 * |δ| * NX.μ.real Set.univ := by
  by_cases hne : ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ
  · obtain ⟨γ₀, γ₁, hγ⟩ := hne
    have hloss : ∀ η₀ η₁, IsHeteroSemiCoupling η₀ η₁ NX.μ NY.μ →
        cgwLoss δ Ω NX NY η₀ η₁ = 4 * δ ^ 2 * NX.μ.real Set.univ ^ 2 := fun η₀ η₁ hη ↦ by
      refine (ccotLoss_eq_of_prod_zero_right (HX := NX.toHypernetwork) (HY := NY.toHypernetwork)
        δ hΩ hη hη (Or.inl h)).trans ?_
      change 4 * δ ^ 2 * (NX.μ.real Set.univ * NX.μ.real Set.univ) = _
      rw [← sq]
    have hsq : cgwDist δ Ω NX NY ^ 2 = 4 * δ ^ 2 * NX.μ.real Set.univ ^ 2 := by
      apply le_antisymm
      · exact (cgwDist_sq_le_cgwLoss δ Ω hγ).trans_eq (hloss γ₀ γ₁ hγ)
      · exact le_cgwDist_sq_of_forall_of_nonempty δ Ω NX NY ⟨γ₀, γ₁, hγ⟩
          fun η₀ η₁ hη ↦ (hloss η₀ η₁ hη).ge
    rw [← Real.sqrt_sq (cgwDist_nonneg δ Ω NX NY), hsq,
      show (4 * δ ^ 2 * NX.μ.real Set.univ ^ 2 : ℝ) = (2 * |δ| * NX.μ.real Set.univ) ^ 2 by
        nlinarith [sq_abs δ],
      Real.sqrt_sq (by positivity)]
  · rw [cgwDist_eq_of_not_exists δ Ω NX NY hne, h,
      show (0 : Measure NY.Carrier).real Set.univ = 0 by simp [Measure.real],
      zero_pow two_ne_zero, add_zero, Real.sqrt_sq measureReal_nonneg]

theorem cgwDist_eq_of_isEmpty_left (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}} [IsEmpty NX.Carrier] :
    cgwDist δ Ω NX NY = 2 * |δ| * NY.μ.real Set.univ :=
  cgwDist_eq_of_mu_eq_zero_left δ hΩ (Subsingleton.elim NX.μ 0)

theorem cgwDist_eq_of_isEmpty_right (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}} [IsEmpty NY.Carrier] :
    cgwDist δ Ω NX NY = 2 * |δ| * NX.μ.real Set.univ :=
  cgwDist_eq_of_mu_eq_zero_right δ hΩ (Subsingleton.elim NY.μ 0)

/-- Weak isomorphism between measure networks via a Polish Borel parameter space `(Z, μ_Z)`. -/
def MeasureNetwork.WeaklyIsomorphic (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) : Prop :=
  ∃ (Z : Type (max u v)) (_ : TopologicalSpace Z) (_ : PolishSpace Z)
    (_ : MeasurableSpace Z) (_ : BorelSpace Z) (μZ : Measure Z) (_ : IsFiniteMeasure μZ)
    (f : Z → NX.Carrier) (g : Z → NY.Carrier),
    Measurable f ∧ Measurable g ∧ μZ.map f = NX.μ ∧ μZ.map g = NY.μ ∧
    eLpNorm (fun q : Z × Z ↦ NX.ω (f q.1, f q.2) - NY.ω (g q.1, g q.2)) ⊤ (μZ.prod μZ) = 0
theorem MeasureNetwork.weaklyIsomorphic_def (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    NX.WeaklyIsomorphic NY ↔ ∃ (Z : Type (max u v)) (_ : TopologicalSpace Z) (_ : PolishSpace Z)
      (_ : MeasurableSpace Z) (_ : BorelSpace Z) (μZ : Measure Z) (_ : IsFiniteMeasure μZ)
      (f : Z → NX.Carrier) (g : Z → NY.Carrier),
      Measurable f ∧ Measurable g ∧ μZ.map f = NX.μ ∧ μZ.map g = NY.μ ∧
      eLpNorm (fun q : Z × Z ↦ NX.ω (f q.1, f q.2) - NY.ω (g q.1, g q.2)) ⊤ (μZ.prod μZ) = 0 := by
  rfl

theorem MeasureNetwork.weaklyIsomorphic_iff_areWeaklyIsomorphicKernels
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}} :
    NX.WeaklyIsomorphic NY ↔ TauCeti.AreWeaklyIsomorphicKernels NX.μ NX.ω NY.μ NY.ω := by
  constructor
  · rintro ⟨Z, _, _, _, _, μZ, _, f, g, hf, hg, hfμ, hgμ, heLp⟩
    refine TauCeti.areWeaklyIsomorphicKernels_of_common_parametrization_of_aemeasurable
      ⟨hf, hfμ⟩ ⟨hg, hgμ⟩ NX.measurable_ω.aemeasurable NY.measurable_ω.aemeasurable ?_
    filter_upwards [(eLpNorm_eq_zero_iff ENNReal.top_ne_zero).1 heLp] with q hq using
      sub_eq_zero.1 hq
  · intro h
    obtain ⟨π, hπ, hae⟩ := h.exists_isCoupling; have := hπ.isFiniteMeasure
    refine ⟨NX.Carrier × NY.Carrier, inferInstance, inferInstance, inferInstance, inferInstance,
      π, inferInstance, Prod.fst, Prod.snd, measurable_fst, measurable_snd,
      hπ.fst_eq, hπ.snd_eq, ?_⟩
    rw [eLpNorm_eq_zero_iff ENNReal.top_ne_zero]
    filter_upwards [hae] with q hq using sub_eq_zero.2 hq

end Papers.arxiv_2508_10888
