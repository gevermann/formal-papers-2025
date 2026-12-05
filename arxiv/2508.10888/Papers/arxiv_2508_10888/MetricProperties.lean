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
public import PaperLib.MeasureTheory.OptimalTransport.ConicTransport.SemiCouplingGluing

import Papers.arxiv_2508_10888.PolishWeak
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Metric Properties for Conic Gromov–Wasserstein

Formalizes Section 3.2 of `arXiv:2508.10888v2` under standard Lean axioms.

## Source correspondence

- `CGW_arXiv_revised.tex` (`arXiv:2508.10888v2`):
  - Section 3.2, Lemma 1: `upperSemicontinuousOn_cgwHellinger`,
    `lowerSemicontinuousOn_cgwLoss`, `exists_optimal_cgwLoss`.
  - Section 3.2, Theorem 1: `cgwLoss_swap`, `cgwDist_comm`,
    `cgwDist_self`, `cgwDist_eq_zero_of_weaklyIsomorphic`, `weaklyIsomorphic_of_cgwLoss_eq_zero`,
    `cgwDist_eq_zero_iff_weaklyIsomorphic`, `cgwDist_triangle`, `cgwDist_congr`,
    `measureNetworkSetoid`, `MeasureNetworkQuot`, `ConicNetworkQuot`, `cgwMetricSpaceQuot`,
    `instMetricSpaceConicNetworkQuot`.

## Formalization Notes

None in Section 3.2.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_10888

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

universe u v w

/-! ### 1. Lemma 1: Weak Lower Semicontinuity and Attainment of `CGW_δ` -/

private lemma cgwKernel_nonneg {δ : ℝ} {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}} (q) :
    0 ≤ cgwDistortionKernel δ Ω NX NY q := cgwDistortionKernel_apply .. ▸ hΩ.nonneg _

private lemma cgwKernel_abs_le_one {δ : ℝ} {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}} (q) :
    |cgwDistortionKernel δ Ω NX NY q| ≤ 1 :=
  (abs_of_nonneg (cgwKernel_nonneg hΩ q)).trans_le (cgwDistortionKernel_apply .. ▸ hΩ.le_one _)

private lemma hellingerPairing_indicator_le_sqrt {Z : Type*} [MeasurableSpace Z]
    {A : Set Z} (hA : MeasurableSet A) (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerPairing (A.indicator fun _ ↦ (1 : ℝ)) μ ν ≤ Real.sqrt (μ.real A * ν.real univ) := by
  have hwd : μ.restrict A = (μ + ν).withDensity (A.indicator (μ.rnDeriv (μ + ν))) := by
    ext s hs; rw [Measure.restrict_apply hs]
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ (μ + ν)
      (Measure.le_add_right le_rfl).absolutelyContinuous]
    rw [withDensity_apply _ (hs.inter hA), withDensity_apply _ hs,
      ← lintegral_indicator (hs.inter hA), ← lintegral_indicator hs]
    exact lintegral_congr_ae (Eventually.of_forall fun z ↦ by
      by_cases hzs : z ∈ s <;> by_cases hzA : z ∈ A <;> simp [hzs, hzA])
  have heq : hellingerPairing (A.indicator fun _ ↦ (1 : ℝ)) μ ν =
      hellingerPairing (fun _ ↦ (1 : ℝ)) (μ.restrict A) ν := by
    rw [hellingerPairing_def, hellingerPairing_eq_of_ac (γ := μ + ν) measurable_const
      (fun _ ↦ zero_le_one) (Measure.restrict_le_self.trans
        (Measure.le_add_right le_rfl)).absolutelyContinuous
      (Measure.le_add_left le_rfl).absolutelyContinuous]
    refine integral_congr_ae ?_; filter_upwards [hwd ▸ Measure.rnDeriv_withDensity (μ + ν)
      ((Measure.measurable_rnDeriv μ (μ + ν)).indicator hA)] with z hz
    rw [hz]; by_cases hzA : z ∈ A <;> simp [hzA]
  exact heq ▸ (hellingerPairing_const_one_le_sqrt (μ.restrict A) ν).trans_eq
    (by rw [Measure.real_def, Measure.restrict_apply .univ, univ_inter, ← Measure.real_def])

private lemma abs_prodHellingerPairing_cgw_sub_le {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {Φ Ψ : (X × Y) × (X × Y) → ℝ} (hΦm : Measurable Φ) (hΨm : Measurable Ψ)
    (hΦnn : ∀ p, 0 ≤ Φ p) (hΨnn : ∀ p, 0 ≤ Ψ p) (hΦb : ∀ p, |Φ p| ≤ 1) (hΨb : ∀ p, |Ψ p| ≤ 1)
    {SX : Set (X × X)} (hSX : MeasurableSet SX) {SY : Set (Y × Y)} (hSY : MeasurableSet SY)
    (hagree : ∀ p : (X × Y) × (X × Y), (p.1.1, p.2.1) ∉ SX → (p.1.2, p.2.2) ∉ SY → Φ p = Ψ p)
    {μX : Measure X} {μY : Measure Y} [IsFiniteMeasure μX] [IsFiniteMeasure μY]
    {γ₀ γ₁ : Measure (X × Y)} (hγ : IsHeteroSemiCoupling γ₀ γ₁ μX μY) :
    |prodHellingerPairing Φ γ₀ γ₁ γ₀ γ₁ - prodHellingerPairing Ψ γ₀ γ₁ γ₀ γ₁| ≤
      2 * (Real.sqrt ((μX.prod μX).real SX) * μY.real univ +
        μX.real univ * Real.sqrt ((μY.prod μY).real SY)) := by
  have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  set μ := γ₀.prod γ₀; set ν := γ₁.prod γ₁; set σ := μ + ν
  let gX : (X × Y) × (X × Y) → X × X := Prod.map Prod.fst Prod.fst
  let gY : (X × Y) × (X × Y) → Y × Y := Prod.map Prod.snd Prod.snd
  have hgX : Measurable gX := measurable_fst.prodMap measurable_fst
  have hgY : Measurable gY := measurable_snd.prodMap measurable_snd
  set A := gX ⁻¹' SX; set B := gY ⁻¹' SY
  have hA : MeasurableSet A := hgX hSX; have hB : MeasurableSet B := hgY hSY
  have hInd := fun {S : Set _} (hS : MeasurableSet S) ↦ integrable_hellinger_integrand
    (Φ := S.indicator fun _ ↦ (1 : ℝ)) (measurable_const.indicator hS) (M := 1)
    (fun z ↦ by by_cases hz : z ∈ S <;> simp [hz]) μ ν σ
  have hmX : μ.real A = (μX.prod μX).real SX := by
    rw [← show μ.map gX = μX.prod μX by
      rw [← Measure.map_prod_map _ _ measurable_fst measurable_fst, hγ.fst_eq],
      Measure.real_def, Measure.real_def, Measure.map_apply hgX hSX]
  have hmY : ν.real B = (μY.prod μY).real SY := by
    rw [← show ν.map gY = μY.prod μY by
      rw [← Measure.map_prod_map _ _ measurable_snd measurable_snd, hγ.snd_eq],
      Measure.real_def, Measure.real_def, Measure.map_apply hgY hSY]
  have huX : μ.real univ = μX.real univ ^ 2 := by
    rw [Measure.real_def, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real_def, hγ.real_univ_left, sq]
  have huY : ν.real univ = μY.real univ ^ 2 := by
    rw [Measure.real_def, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real_def, hγ.real_univ_right, sq]
  have h1 := hellingerPairing_indicator_le_sqrt hA μ ν
  have h2 := hellingerPairing_indicator_le_sqrt hB ν μ; rw [mul_comm (ν.real B)] at h2
  have hint : |prodHellingerPairing Φ γ₀ γ₁ γ₀ γ₁ - prodHellingerPairing Ψ γ₀ γ₁ γ₀ γ₁| ≤
      2 * (hellingerPairing (A.indicator fun _ ↦ (1 : ℝ)) μ ν +
        hellingerPairing (B.indicator fun _ ↦ (1 : ℝ)) ν μ) := by
    rw [prodHellingerPairing_eq_hellingerPairing_prod hΦm hΦnn,
      prodHellingerPairing_eq_hellingerPairing_prod hΨm hΨnn,
      hellingerPairing_comm (B.indicator _) ν μ, hellingerPairing_def, hellingerPairing_def,
      hellingerPairing_def, hellingerPairing_def, ← integral_sub
        (integrable_hellinger_integrand hΦm hΦb μ ν σ)
        (integrable_hellinger_integrand hΨm hΨb μ ν σ),
      ← integral_add (hInd hA) (hInd hB), ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono
      ((integrable_hellinger_integrand hΦm hΦb μ ν σ).sub
        (integrable_hellinger_integrand hΨm hΨb μ ν σ)).abs
      (((hInd hA).add (hInd hB)).const_mul 2) fun z ↦ ?_)
    have hw : 0 ≤ Real.sqrt (μ.rnDeriv σ z).toReal * Real.sqrt (ν.rnDeriv σ z).toReal :=
      by positivity
    have hd : |Φ z - Ψ z| ≤ 2 := (abs_sub _ _).trans (by linarith [hΦb z, hΨb z])
    dsimp only [Pi.sub_apply]
    rw [show Φ z * Real.sqrt (μ.rnDeriv σ z).toReal * Real.sqrt (ν.rnDeriv σ z).toReal -
        Ψ z * Real.sqrt (μ.rnDeriv σ z).toReal * Real.sqrt (ν.rnDeriv σ z).toReal =
      (Φ z - Ψ z) * (Real.sqrt (μ.rnDeriv σ z).toReal * Real.sqrt (ν.rnDeriv σ z).toReal) by ring,
      abs_mul, abs_of_nonneg hw, mul_assoc (A.indicator _ z), mul_assoc (B.indicator _ z)]
    by_cases hzA : z ∈ A <;> by_cases hzB : z ∈ B
    · rw [indicator_of_mem hzA, indicator_of_mem hzB]; nlinarith
    · rw [indicator_of_mem hzA, indicator_of_notMem hzB]; nlinarith
    · rw [indicator_of_notMem hzA, indicator_of_mem hzB]; nlinarith
    · rw [indicator_of_notMem hzA, indicator_of_notMem hzB, hagree z hzA hzB]; norm_num
  rw [hmX, huY, Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq measureReal_nonneg] at h1
  rw [hmY, huX, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq measureReal_nonneg] at h2; linarith

private lemma exists_boundedContinuous_cgwWeight_near (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (hΩc : ContinuousOn Ω (Ici 0)) (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Φc : ((NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier)) →ᵇ ℝ,
      (∀ q, 0 ≤ Φc q) ∧
      ∀ γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier), IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ →
        |prodHellingerPairing (cgwDistortionKernel δ Ω NX NY) γ₀ γ₁ γ₀ γ₁ -
          prodHellingerPairing Φc γ₀ γ₁ γ₀ γ₁| < ε := by
  have hΩ_cont : Continuous Ω :=
    (funext fun z ↦ (le_total z 0).elim (fun hz ↦ by rw [max_eq_right hz, hΩ.zero_eq z hz,
      hΩ.apply_zero]) (fun hz ↦ by rw [max_eq_left hz]) : Ω = fun z ↦ Ω (max z 0)) ▸
      hΩc.comp_continuous (continuous_id.max continuous_const) fun z ↦ le_max_right z 0
  set C : ℝ := NY.μ.real univ + NX.μ.real univ
  set η : ℝ := (ε / (2 * (C + 1))) ^ 2; have hη : 0 < η := by positivity
  obtain ⟨MX, hMX⟩ := NX.bdd_ω; obtain ⟨MY, hMY⟩ := NY.bdd_ω
  obtain ⟨FX, ωXc, hFXc, hFXm, -, hωXc⟩ :=
    exists_boundedContinuous_omega_near (μ := NX.μ) NX.measurable_ω NX.nonneg_ω hMX hη
  obtain ⟨FY, ωYc, hFYc, hFYm, -, hωYc⟩ :=
    exists_boundedContinuous_omega_near (μ := NY.μ) NY.measurable_ω NY.nonneg_ω hMY hη
  let Φc : ((NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier)) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun q ↦ Ω (|ωXc (q.1.1, q.2.1) - ωYc (q.1.2, q.2.2)| / (2 * δ)), hΩ_cont.comp
        ((continuous_abs.comp ((ωXc.continuous.comp (continuous_fst.prodMap continuous_fst)).sub
          (ωYc.continuous.comp (continuous_snd.prodMap continuous_snd)))).div_const _)⟩
      1 fun q₁ q₂ ↦ by
        rw [Real.dist_eq, abs_sub_le_iff, ContinuousMap.coe_mk]
        constructor <;> linarith
          [hΩ.nonneg (|ωXc (q₁.1.1, q₁.2.1) - ωYc (q₁.1.2, q₁.2.2)| / (2 * δ)),
          hΩ.le_one (|ωXc (q₁.1.1, q₁.2.1) - ωYc (q₁.1.2, q₁.2.2)| / (2 * δ)),
          hΩ.nonneg (|ωXc (q₂.1.1, q₂.2.1) - ωYc (q₂.1.2, q₂.2.2)| / (2 * δ)),
          hΩ.le_one (|ωXc (q₂.1.1, q₂.2.1) - ωYc (q₂.1.2, q₂.2.2)| / (2 * δ))]
  refine ⟨Φc, fun _ ↦ hΩ.nonneg _, fun γ₀ γ₁ hγ ↦ ?_⟩
  have hle := abs_prodHellingerPairing_cgw_sub_le (measurable_cgwDistortionKernel δ NX NY hΩ)
    Φc.continuous.measurable (cgwKernel_nonneg hΩ) (fun _ ↦ hΩ.nonneg _) (cgwKernel_abs_le_one hΩ)
    (fun _ ↦ (abs_of_nonneg (hΩ.nonneg _)).trans_le (hΩ.le_one _))
    hFXc.isOpen_compl.measurableSet hFYc.isOpen_compl.measurableSet (fun q hqX hqY ↦ by
      rw [cgwDistortionKernel_apply, show Φc q = Ω _ from rfl,
        hωXc _ (notMem_compl_iff.1 hqX), hωYc _ (notMem_compl_iff.1 hqY)]) hγ
  have hsX : Real.sqrt ((NX.μ.prod NX.μ).real FXᶜ) ≤ ε / (2 * (C + 1)) :=
    (Real.sqrt_le_sqrt (ENNReal.toReal_lt_of_lt_ofReal hFXm).le).trans_eq
      (Real.sqrt_sq (by positivity))
  have hsY : Real.sqrt ((NY.μ.prod NY.μ).real FYᶜ) ≤ ε / (2 * (C + 1)) :=
    (Real.sqrt_le_sqrt (ENNReal.toReal_lt_of_lt_ofReal hFYm).le).trans_eq
      (Real.sqrt_sq (by positivity))
  have h1 := mul_le_mul_of_nonneg_right hsX (measureReal_nonneg (μ := NY.μ) (s := univ))
  have h2 := mul_le_mul_of_nonneg_left hsY (measureReal_nonneg (μ := NX.μ) (s := univ))
  have hlt : 2 * (C * (ε / (2 * (C + 1)))) < ε := by
    have hC1 : 0 < C + 1 := by positivity
    rw [show 2 * (C * (ε / (2 * (C + 1)))) = ε * (C / (C + 1)) by field_simp]
    exact mul_lt_of_lt_one_right hε ((div_lt_one hC1).2 (lt_add_one C))
  exact hle.trans_lt (lt_of_le_of_lt (by dsimp only [C] at *; linarith) hlt)

/-- Weak upper semicontinuity of `prodHellingerPairing (cgwDistortionKernel δ Ω NX NY)`. -/
theorem upperSemicontinuousOn_cgwHellinger (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (hΩ_cont : ContinuousOn Ω (Set.Ici 0)) (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    UpperSemicontinuousOn
      (fun p : FiniteMeasure (NX.Carrier × NY.Carrier) ×
          FiniteMeasure (NX.Carrier × NY.Carrier) ↦
        prodHellingerPairing (cgwDistortionKernel δ Ω NX NY)
          (p.1 : Measure _) (p.2 : Measure _) (p.1 : Measure _) (p.2 : Measure _))
      {p | IsHeteroSemiCoupling (p.1 : Measure _) (p.2 : Measure _) NX.μ NY.μ} := by
  intro p hp c hlt
  set ε : ℝ := (c - prodHellingerPairing (cgwDistortionKernel δ Ω NX NY)
    (p.1 : Measure _) (p.2 : Measure _) (p.1 : Measure _) (p.2 : Measure _)) / 3
  have hε : 0 < ε := by dsimp only [ε]; linarith [hlt]
  obtain ⟨Φc, hΦc_nn, hnear⟩ := exists_boundedContinuous_cgwWeight_near δ hΩ hΩ_cont NX NY hε
  have husc : UpperSemicontinuous (fun q : FiniteMeasure (NX.Carrier × NY.Carrier) ×
      FiniteMeasure (NX.Carrier × NY.Carrier) ↦ prodHellingerPairing Φc
        (q.1 : Measure _) (q.2 : Measure _) (q.1 : Measure _) (q.2 : Measure _)) :=
    (upperSemicontinuous_prodHellingerPairing_polish Φc hΦc_nn).comp
      (continuous_id.prodMk continuous_id)
  have hp1 := (abs_lt.1 (hnear _ _ hp)).1; rw [eventually_nhdsWithin_iff]
  filter_upwards [((upperSemicontinuous_iff_isOpen_preimage.1 husc) (c - ε)).mem_nhds
    (by change prodHellingerPairing Φc _ _ _ _ < c - ε; dsimp only [ε] at hp1 ⊢; linarith)] with
    p' hp'U hp'S
  have hp'2 := (abs_lt.1 (hnear _ _ hp'S)).2
  change prodHellingerPairing Φc _ _ _ _ < c - ε at hp'U; linarith

/-- Weak lower semicontinuity of `cgwLoss` on `Γ(NX.μ, NY.μ)`. -/
theorem lowerSemicontinuousOn_cgwLoss {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (hΩ_cont : ContinuousOn Ω (Set.Ici 0)) (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    LowerSemicontinuousOn
      (fun p : FiniteMeasure (NX.Carrier × NY.Carrier) ×
          FiniteMeasure (NX.Carrier × NY.Carrier) ↦
        cgwLoss δ Ω NX NY (p.1 : Measure _) (p.2 : Measure _))
      {p | IsHeteroSemiCoupling (p.1 : Measure _) (p.2 : Measure _) NX.μ NY.μ} := by
  intro p hp c hlt; dsimp only at hlt; have h8 : 0 < 8 * δ ^ 2 := by positivity
  set M : ℝ := NX.μ.real univ ^ 2 + NY.μ.real univ ^ 2
  rw [cgwLoss_eq_prodHellingerPairing δ hΩ hp] at hlt
  set c' : ℝ := (4 * δ ^ 2 * M - c) / (8 * δ ^ 2)
  have hlt' : prodHellingerPairing (cgwDistortionKernel δ Ω NX NY)
      (p.1 : Measure _) (p.2 : Measure _) (p.1 : Measure _) (p.2 : Measure _) < c' :=
    (lt_div_iff₀ h8).2 (by dsimp only [M]; linarith only [hlt])
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_nhdsWithin_iff.1
    (upperSemicontinuousOn_cgwHellinger δ hΩ hΩ_cont NX NY p hp c' hlt')] with p' hp' hp'S
  have hlt_p' := (lt_div_iff₀ h8).1 (hp' hp'S)
  change c < cgwLoss δ Ω NX NY (p'.1 : Measure _) (p'.2 : Measure _)
  rw [cgwLoss_eq_prodHellingerPairing δ hΩ hp'S]; dsimp only [M] at hlt_p'; linarith only [hlt_p']

/-- **Lemma 1**: Attainment of `cgwDist δ Ω NX NY` for compact
nonempty measure networks. -/
theorem exists_optimal_cgwLoss {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (hΩ_cont : ContinuousOn Ω (Set.Ici 0)) (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    [CompactSpace NX.Carrier] [CompactSpace NY.Carrier]
    [Nonempty NX.Carrier] [Nonempty NY.Carrier] :
    ∃ γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier),
      IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ ∧
      cgwLoss δ Ω NX NY γ₀ γ₁ = cgwDist δ Ω NX NY ^ 2 ∧
      Real.sqrt (cgwLoss δ Ω NX NY γ₀ γ₁) = cgwDist δ Ω NX NY := by
  let _ : MetricSpace NX.Carrier := TopologicalSpace.metrizableSpaceMetric NX.Carrier
  let _ : MetricSpace NY.Carrier := TopologicalSpace.metrizableSpaceMetric NY.Carrier
  obtain ⟨γ₀₀, γ₀₁, hγ₀⟩ := exists_isHeteroSemiCoupling NX.μ NY.μ
  have := hγ₀.isFiniteMeasure_fst; have := hγ₀.isFiniteMeasure_snd
  obtain ⟨p, hp, hmin⟩ := (lowerSemicontinuousOn_cgwLoss hδ hΩ hΩ_cont NX NY).exists_isMinOn
    ⟨(⟨γ₀₀, inferInstance⟩, ⟨γ₀₁, inferInstance⟩), hγ₀⟩
    (isCompact_isHeteroSemiCoupling ⟨NX.μ, inferInstance⟩ ⟨NY.μ, inferInstance⟩)
  have hsq : cgwLoss δ Ω NX NY (p.1 : Measure _) (p.2 : Measure _) = cgwDist δ Ω NX NY ^ 2 :=
    le_antisymm (le_cgwDist_sq_of_forall δ Ω NX NY fun σ₀ σ₁ hσ ↦
      let _ := hσ.isFiniteMeasure_fst; let _ := hσ.isFiniteMeasure_snd
      hmin (show (⟨σ₀, inferInstance⟩, ⟨σ₁, inferInstance⟩) ∈ {q : FiniteMeasure _ ×
        FiniteMeasure _ | IsHeteroSemiCoupling (q.1 : Measure _) (q.2 : Measure _) NX.μ NY.μ}
        from hσ)) (cgwDist_sq_le_cgwLoss δ Ω hp)
  exact ⟨p.1, p.2, hp, hsq, by rw [hsq, Real.sqrt_sq (cgwDist_nonneg δ Ω NX NY)]⟩

/-! ### 2. Theorem 1: Pseudometric Properties and Quotient Metric Space -/

/-- Swapping factors preserves `cgwLoss`. -/
theorem cgwLoss_swap (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω) (NX : MeasureNetwork.{u})
    (NY : MeasureNetwork.{v}) (γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier))
    [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] :
    cgwLoss δ Ω NX NY γ₀ γ₁ = cgwLoss δ Ω NY NX (γ₁.map Prod.swap) (γ₀.map Prod.swap) := by
  let e1 : (NX.Carrier × NY.Carrier) ≃ᵐ (NY.Carrier × NX.Carrier) := MeasurableEquiv.prodComm
  let e := e1.prodCongr e1; set σ := γ₀ + γ₁
  have h01 : (γ₀.map Prod.swap).real univ = γ₀.real univ ∧
      (γ₁.map Prod.swap).real univ = γ₁.real univ := by
    simp [Measure.real, Measure.map_apply measurable_swap .univ]
  have ha1 : γ₁.map Prod.swap + γ₀.map Prod.swap = σ.map e1 := by
    change γ₁.map e1 + γ₀.map e1 = _; rw [← Measure.map_add _ _ e1.measurable, add_comm]
  have hmp : (σ.map e1).prod (σ.map e1) = (σ.prod σ).map e :=
    (Measure.map_prod_map _ _ e1.measurable e1.measurable).trans (Measure.map_congr .rfl)
  have hpair : prodHellingerPairing (cgwDistortionKernel δ Ω NY NX)
      (γ₁.map Prod.swap) (γ₀.map Prod.swap) (γ₁.map Prod.swap) (γ₀.map Prod.swap) =
      prodHellingerPairing (cgwDistortionKernel δ Ω NX NY) γ₀ γ₁ γ₀ γ₁ := by
    simp only [prodHellingerPairing_def, ha1, hmp, e.measurableEmbedding.integral_map]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (e1.measurableEmbedding.rnDeriv_map γ₀ σ),
      Measure.quasiMeasurePreserving_fst.ae (e1.measurableEmbedding.rnDeriv_map γ₁ σ),
      Measure.quasiMeasurePreserving_snd.ae (e1.measurableEmbedding.rnDeriv_map γ₀ σ),
      Measure.quasiMeasurePreserving_snd.ae (e1.measurableEmbedding.rnDeriv_map γ₁ σ)] with
      ⟨p₁, p₂⟩ h0a h1a h0b h1b
    change cgwDistortionKernel δ Ω NY NX (e (p₁, p₂)) * (Real.sqrt ((γ₁.map e1).rnDeriv (σ.map e1)
        (e1 p₁)).toReal * Real.sqrt ((γ₁.map e1).rnDeriv (σ.map e1) (e1 p₂)).toReal) *
      (Real.sqrt ((γ₀.map e1).rnDeriv (σ.map e1) (e1 p₁)).toReal *
        Real.sqrt ((γ₀.map e1).rnDeriv (σ.map e1) (e1 p₂)).toReal) = _
    rw [show cgwDistortionKernel δ Ω NY NX (e (p₁, p₂)) = cgwDistortionKernel δ Ω NX NY (p₁, p₂)
      from by simp only [cgwDistortionKernel_apply, e, e1]; rw [abs_sub_comm]; rfl,
      h0a, h1a, h0b, h1b]; ring
  rw [cgwLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩ NX NY,
    cgwLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩ NY NX, h01.1, h01.2, hpair]; ring

private lemma cgwDist_le_swap (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (A : MeasureNetwork.{u}) (B : MeasureNetwork.{v}) : cgwDist δ Ω A B ≤ cgwDist δ Ω B A := by
  by_cases hne : ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ B.μ A.μ
  · rw [← Real.sqrt_sq (cgwDist_nonneg δ Ω A B), ← Real.sqrt_sq (cgwDist_nonneg δ Ω B A)]
    refine Real.sqrt_le_sqrt (le_cgwDist_sq_of_forall_of_nonempty δ Ω B A hne fun γ₀ γ₁ hγ ↦ ?_)
    have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
    rw [cgwLoss_swap δ hΩ B A]; exact cgwDist_sq_le_cgwLoss δ Ω hγ.swap
  · have hne' : ¬ ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ A.μ B.μ := fun ⟨γ₀, γ₁, hγ⟩ ↦
      hne ⟨γ₁.map Prod.swap, γ₀.map Prod.swap, hγ.swap⟩
    rw [cgwDist_eq_of_not_exists δ Ω A B hne', cgwDist_eq_of_not_exists δ Ω B A hne, add_comm]

/-- Symmetry of `cgwDist`. -/
theorem cgwDist_comm (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω) (NX : MeasureNetwork.{u})
    (NY : MeasureNetwork.{v}) : cgwDist δ Ω NX NY = cgwDist δ Ω NY NX :=
  le_antisymm (cgwDist_le_swap δ hΩ NX NY) (cgwDist_le_swap δ hΩ NY NX)

/-- Weakly isomorphic measure networks have zero `cgwDist`. -/
theorem cgwDist_eq_zero_of_weaklyIsomorphic {δ : ℝ} (_ : 0 < δ) {Ω : ℝ → ℝ}
    (hΩ : IsConeKernel Ω) {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}}
    (hiso : NX.WeaklyIsomorphic NY) : cgwDist δ Ω NX NY = 0 := by
  obtain ⟨π, hπ, hae⟩ :=
    (MeasureNetwork.weaklyIsomorphic_iff_areWeaklyIsomorphicKernels.1 hiso).exists_isCoupling
  have := hπ.isFiniteMeasure; have hγ : IsHeteroSemiCoupling π π NX.μ NY.μ := ⟨hπ.fst_eq, hπ.snd_eq⟩
  have hloss : cgwLoss δ Ω NX NY π π = 0 := by
    rw [← cgwLossWith_eq_cgwLoss δ hΩ NX NY .rfl .rfl, cgwLossWith_eq_formula δ hΩ hγ .rfl .rfl]
    have hae1 : (fun q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) ↦
        cgwDistortionKernel δ Ω NX NY q * Real.sqrt ((π.rnDeriv π q.1).toReal *
          (π.rnDeriv π q.1).toReal * ((π.rnDeriv π q.2).toReal * (π.rnDeriv π q.2).toReal)))
        =ᵐ[π.prod π] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.rnDeriv_self π),
        Measure.quasiMeasurePreserving_snd.ae (Measure.rnDeriv_self π), hae] with q hq1 hq2 hω
      rw [cgwDistortionKernel_apply, hω, sub_self, abs_zero, zero_div, hΩ.apply_zero,
        hq1, hq2, ENNReal.toReal_one]; norm_num
    have hprod_real : (π.prod π).real univ = π.real univ ^ 2 := by
      rw [Measure.real_def, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
        ← Measure.real_def, sq]
    rw [integral_congr_ae hae1, integral_const, smul_eq_mul, mul_one, hprod_real,
      ← hγ.real_univ_left, ← hγ.real_univ_right]; ring
  exact le_antisymm ((cgwDist_le_sqrt_cgwLoss δ Ω hγ).trans (by rw [hloss, Real.sqrt_zero]))
    (cgwDist_nonneg δ Ω NX NY)

/-- Reflexivity: `cgwDist δ Ω NX NX = 0`. -/
theorem cgwDist_self {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (NX : MeasureNetwork.{u}) : cgwDist δ Ω NX NX = 0 :=
  cgwDist_eq_zero_of_weaklyIsomorphic hδ hΩ
    (MeasureNetwork.weaklyIsomorphic_iff_areWeaklyIsomorphicKernels.2
      (TauCeti.areWeaklyIsomorphicKernels_refl_of_aemeasurable NX.measurable_ω.aemeasurable))

/-- AM–GM density rigidity: zero `cgwLoss` implies `γ₀ = γ₁` and `NX.WeaklyIsomorphic NY`. -/
theorem weaklyIsomorphic_of_cgwLoss_eq_zero {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}} {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) (hzero : cgwLoss δ Ω NX NY γ₀ γ₁ = 0) :
    γ₀ = γ₁ ∧ NX.WeaklyIsomorphic NY := by
  set γ := γ₀ + γ₁; have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  have : IsFiniteMeasure γ := inferInstance
  have : γ₀.HaveLebesgueDecomposition γ := Measure.haveLebesgueDecomposition_of_sigmaFinite γ₀ γ
  have : γ₁.HaveLebesgueDecomposition γ := Measure.haveLebesgueDecomposition_of_sigmaFinite γ₁ γ
  have hγ₀ : γ₀ ≪ γ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hγ₁ : γ₁ ≪ γ := (Measure.le_add_left le_rfl).absolutelyContinuous
  set a : NX.Carrier × NY.Carrier → ℝ := fun z ↦ (γ₀.rnDeriv γ z).toReal
  set b : NX.Carrier × NY.Carrier → ℝ := fun z ↦ (γ₁.rnDeriv γ z).toReal
  have ha_int : Integrable a γ := Measure.integrable_toReal_rnDeriv
  have hb_int : Integrable b γ := Measure.integrable_toReal_rnDeriv
  have hcross_int : Integrable (fun q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) ↦
      cgwDistortionKernel δ Ω NX NY q * Real.sqrt (a q.1 * b q.1 * (a q.2 * b q.2))) (γ.prod γ) :=
    (integrable_prodHellinger_integrand (measurable_cgwDistortionKernel δ NX NY hΩ)
      (cgwKernel_abs_le_one hΩ) γ₀ γ₁ γ₀ γ₁).congr (Eventually.of_forall fun q ↦ by
      dsimp only [a, b, γ]; rw [mul_assoc (cgwDistortionKernel δ Ω NX NY q),
        ← Real.sqrt_mul ENNReal.toReal_nonneg, ← Real.sqrt_mul ENNReal.toReal_nonneg,
        ← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]; congr 2; ring)
  set g : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) → ℝ := fun q ↦ a q.1 * a q.2 +
    b q.1 * b q.2 -
    2 * (cgwDistortionKernel δ Ω NX NY q * Real.sqrt (a q.1 * b q.1 * (a q.2 * b q.2)))
  have hg_amgm : ∀ q, 0 ≤ g q ∧ (g q = 0 → a q.1 * a q.2 = b q.1 * b q.2) := fun q ↦ by
    have haa : 0 ≤ a q.1 * a q.2 := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hbb : 0 ≤ b q.1 * b q.2 := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hsq1 : Real.sqrt (a q.1 * b q.1 * (a q.2 * b q.2)) =
        Real.sqrt (a q.1 * a q.2) * Real.sqrt (b q.1 * b q.2) := by
      rw [show a q.1 * b q.1 * (a q.2 * b q.2) = (a q.1 * a q.2) * (b q.1 * b q.2) by ring,
        Real.sqrt_mul haa]
    have hmult := mul_le_mul_of_nonneg_right
      (cgwDistortionKernel_apply .. ▸ hΩ.le_one _ : cgwDistortionKernel δ Ω NX NY q ≤ 1)
      (mul_nonneg (Real.sqrt_nonneg (a q.1 * a q.2)) (Real.sqrt_nonneg (b q.1 * b q.2)))
    have hsq_a := Real.sq_sqrt haa; have hsq_b := Real.sq_sqrt hbb
    refine ⟨by dsimp only [g]; rw [hsq1]; nlinarith [sq_nonneg (Real.sqrt (a q.1 * a q.2) -
      Real.sqrt (b q.1 * b q.2))], fun hq0 ↦ ?_⟩
    dsimp only [g] at hq0; rw [hsq1] at hq0
    have hs0 : (Real.sqrt (a q.1 * a q.2) - Real.sqrt (b q.1 * b q.2)) ^ 2 ≤ 0 := by nlinarith
    linarith [congrArg (· ^ 2) (sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hs0 (sq_nonneg _))))]
  have hint_zero : ∫ q, g q ∂(γ.prod γ) = 0 := by
    have hloss_eq : cgwLoss δ Ω NX NY γ₀ γ₁ = 4 * δ ^ 2 * ∫ q, g q ∂(γ.prod γ) := by
      rw [← cgwLossWith_eq_cgwLoss δ hΩ NX NY hγ₀ hγ₁, cgwLossWith_eq_formula δ hΩ hγ hγ₀ hγ₁]
      have hsub : ∫ q, g q ∂(γ.prod γ) = (NX.μ.real univ ^ 2 + NY.μ.real univ ^ 2) -
          2 * ∫ q, cgwDistortionKernel δ Ω NX NY q *
            Real.sqrt (a q.1 * b q.1 * (a q.2 * b q.2)) ∂(γ.prod γ) := by
        dsimp only [g]
        rw [integral_sub ((ha_int.mul_prod ha_int).fun_add (hb_int.mul_prod hb_int))
            (hcross_int.const_mul 2),
          integral_add (ha_int.mul_prod ha_int) (hb_int.mul_prod hb_int), integral_prod_mul,
          integral_prod_mul, integral_const_mul, Measure.integral_toReal_rnDeriv hγ₀,
          Measure.integral_toReal_rnDeriv hγ₁, hγ.real_univ_left, hγ.real_univ_right, ← sq, ← sq]
      rw [hsub]; ring
    rw [hloss_eq, mul_eq_zero] at hzero; exact hzero.resolve_left (by positivity)
  have hg_ae : g =ᵐ[γ.prod γ] 0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun q ↦ (hg_amgm q).1) (((ha_int.mul_prod ha_int).fun_add
      (hb_int.mul_prod hb_int)).sub (hcross_int.const_mul 2))).1 hint_zero
  have ha_eq_b_prod : (fun q ↦ a q.1 * a q.2) =ᵐ[γ.prod γ] fun q ↦ b q.1 * b q.2 :=
    hg_ae.mono fun q hq ↦ (hg_amgm q).2 hq
  have ha_eq_b : a =ᵐ[γ] b := by
    rcases eq_or_ne (γ univ) 0 with hγ0_mass | hγ_ne
    · rw [Measure.measure_univ_eq_zero.1 hγ0_mass]; simp [Filter.EventuallyEq]
    · have hadd : ∀ᵐ z ∂γ, a z + b z = 1 := by
        filter_upwards [Measure.rnDeriv_add γ₀ γ₁ γ, Measure.rnDeriv_self γ,
          Measure.rnDeriv_lt_top γ₀ γ, Measure.rnDeriv_lt_top γ₁ γ] with z hz1 hz2 hlt0 hlt1
        dsimp only [a, b]; rw [← ENNReal.toReal_add hlt0.ne hlt1.ne,
          show γ₀.rnDeriv γ z + γ₁.rnDeriv γ z = (γ₀ + γ₁).rnDeriv γ z from hz1.symm, hz2,
          ENNReal.toReal_one]
      have hint_ab : ∫ z, a z ∂γ = ∫ z, b z ∂γ :=
        (sq_eq_sq₀ (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
          (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)).1 <| by
          rw [sq, sq, ← integral_prod_mul (μ := γ) (ν := γ) a a,
            ← integral_prod_mul (μ := γ) (ν := γ) b b]; exact integral_congr_ae ha_eq_b_prod
      have ha_pos : 0 < ∫ z, a z ∂γ := by
        have hsum : ∫ z, a z ∂γ + ∫ z, b z ∂γ = γ.real univ := by
          rw [← integral_add ha_int hb_int, integral_congr_ae hadd, integral_const, smul_eq_mul,
            mul_one, Measure.real_def]
        have hγ_pos : 0 < γ.real univ := ENNReal.toReal_pos hγ_ne (measure_ne_top γ univ); linarith
      have hpos_set : 0 < γ {z | 0 < a z} := by
        by_contra! hzero_set
        have hae0 : a =ᵐ[γ] 0 := by
          rw [Filter.EventuallyEq, ae_iff]
          exact measure_mono_null (fun z hz ↦ lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz))
            (le_antisymm hzero_set bot_le)
        linarith [integral_eq_zero_of_ae hae0]
      have hfst : ∃ z₀, 0 < a z₀ ∧ (fun z₂ ↦ a z₀ * a z₂) =ᵐ[γ] fun z₂ ↦ b z₀ * b z₂ := by
        have : (ae (γ.restrict {z | 0 < a z})).NeBot :=
          ae_neBot.2 (mt Measure.restrict_eq_zero.1 hpos_set.ne')
        exact ((ae_restrict_iff' (measurableSet_lt measurable_const
            (Measure.measurable_rnDeriv _ _).ennreal_toReal)).2
          ((Measure.ae_ae_of_ae_prod ha_eq_b_prod).mono fun _ hz hza ↦ ⟨hza, hz⟩)).exists
      obtain ⟨z₀, hz₀_pos, hlin⟩ := hfst
      have hz₀_ab : a z₀ = b z₀ := mul_right_cancel₀ ha_pos.ne' <| by
        conv_rhs => rw [hint_ab]
        rw [← integral_const_mul, ← integral_const_mul]; exact integral_congr_ae hlin
      filter_upwards [hlin] with z hz
      rw [hz₀_ab] at hz; exact mul_left_cancel₀ (hz₀_ab ▸ hz₀_pos).ne' hz
  have hγ_eq : γ₀ = γ₁ := by
    have h0' : γ₀.rnDeriv γ =ᵐ[γ] γ₁.rnDeriv γ := by
      filter_upwards [ha_eq_b, Measure.rnDeriv_lt_top γ₀ γ, Measure.rnDeriv_lt_top γ₁ γ]
        with z hz hlt0 hlt1 using (ENNReal.toReal_eq_toReal_iff' hlt0.ne hlt1.ne).1 hz
    rw [← Measure.withDensity_rnDeriv_eq γ₀ γ hγ₀, ← Measure.withDensity_rnDeriv_eq γ₁ γ hγ₁]
    exact withDensity_congr_ae h0'
  refine ⟨hγ_eq, ?_⟩; subst hγ_eq
  have hrn : γ₀.rnDeriv (γ₀ + γ₀) =ᵐ[γ₀] fun _ ↦ (2⁻¹ : ℝ≥0∞) := by
    have h1 : γ₀ = (γ₀ + γ₀).withDensity (fun _ ↦ (2⁻¹ : ℝ≥0∞)) := by
      ext s hs; rw [withDensity_apply _ hs, setLIntegral_const, add_apply, ← two_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel two_ne_zero (by norm_num), one_mul]
    have h2 :=
      Measure.rnDeriv_withDensity (γ₀ + γ₀) (measurable_const : Measurable fun _ ↦ (2⁻¹ : ℝ≥0∞))
    rw [← h1] at h2; filter_upwards [hγ₀ h2] with z hz using hz
  have hω_ae : (fun q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) ↦
      NX.ω (q.1.1, q.2.1)) =ᵐ[γ₀.prod γ₀] fun q ↦ NY.ω (q.1.2, q.2.2) := by
    filter_upwards [(hγ₀.prod hγ₀) hg_ae, Measure.quasiMeasurePreserving_fst.ae hrn,
      Measure.quasiMeasurePreserving_snd.ae hrn] with q hq hq1 hq2
    have hq0 : g q = 0 := hq; dsimp only [g, a, b] at hq0
    rw [hq1, hq2, show (2⁻¹ : ℝ≥0∞).toReal = 1 / 2 by norm_num,
      show Real.sqrt ((1 / 2 : ℝ) * (1 / 2) * ((1 / 2) * (1 / 2))) = 1 / 4 by
        rw [show (1 / 2 : ℝ) * (1 / 2) * ((1 / 2) * (1 / 2)) = (1 / 4 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]] at hq0
    have hker1 : cgwDistortionKernel δ Ω NX NY q = 1 := by linarith
    rw [cgwDistortionKernel_apply, hΩ.eq_one_iff] at hker1
    have hle0 : |NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)| ≤ 0 := by
      by_contra! hpos; exact (div_pos hpos (by positivity)).not_ge hker1
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hle0 (abs_nonneg _)))
  exact MeasureNetwork.weaklyIsomorphic_iff_areWeaklyIsomorphicKernels.2
    (TauCeti.areWeaklyIsomorphicKernels_of_isCoupling ⟨hγ.fst_eq, hγ.snd_eq⟩ hω_ae)

private lemma mass_diff_le_cgwDist (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    2 * |δ| * |NX.μ.real univ - NY.μ.real univ| ≤ cgwDist δ Ω NX NY := by
  set a : ℝ := NX.μ.real univ; set b : ℝ := NY.μ.real univ
  have ha : 0 ≤ a := measureReal_nonneg; have hb : 0 ≤ b := measureReal_nonneg
  have hsq_le : (2 * |δ| * |a - b|) ^ 2 ≤ cgwDist δ Ω NX NY ^ 2 := by
    by_cases hne : ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ
    · refine le_cgwDist_sq_of_forall_of_nonempty δ Ω NX NY hne fun γ₀ γ₁ hγ ↦ ?_
      have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
      have hH_le : prodHellingerPairing (cgwDistortionKernel δ Ω NX NY) γ₀ γ₁ γ₀ γ₁ ≤ a * b := by
        have hmono : prodHellingerPairing (cgwDistortionKernel δ Ω NX NY) γ₀ γ₁ γ₀ γ₁ ≤
            prodHellingerPairing (fun _ ↦ (1 : ℝ)) γ₀ γ₁ γ₀ γ₁ :=
          prodHellingerPairing_mono (measurable_cgwDistortionKernel δ NX NY hΩ) measurable_const
            (cgwKernel_abs_le_one hΩ) (fun _ ↦ by norm_num)
            (fun q ↦ cgwDistortionKernel_apply .. ▸ hΩ.le_one _) γ₀ γ₁ γ₀ γ₁
        have h1 : prodHellingerPairing (fun _ ↦ (1 : ℝ)) γ₀ γ₁ γ₀ γ₁ =
            hellingerPairing (fun _ ↦ (1 : ℝ)) γ₀ γ₁ ^ 2 := by
          rw [prodHellingerPairing_const_one, sq]
        have h2 : hellingerPairing (fun _ ↦ (1 : ℝ)) γ₀ γ₁ ≤ Real.sqrt (a * b) := by
          simpa [a, b, hγ.real_univ_left, hγ.real_univ_right] using
            hellingerPairing_const_one_le_sqrt γ₀ γ₁
        have h3 : hellingerPairing (fun _ ↦ (1 : ℝ)) γ₀ γ₁ ^ 2 ≤ a * b := by
          calc hellingerPairing (fun _ ↦ (1 : ℝ)) γ₀ γ₁ ^ 2
              ≤ Real.sqrt (a * b) ^ 2 :=
                pow_le_pow_left₀ (hellingerPairing_nonneg (fun _ ↦ zero_le_one) γ₀ γ₁) h2 2
            _ = a * b := Real.sq_sqrt (mul_nonneg ha hb)
        exact hmono.trans (h1 ▸ h3)
      rw [cgwLoss_eq_prodHellingerPairing δ hΩ hγ]
      have h4 : (2 * |δ| * |a - b|) ^ 2 = 4 * δ ^ 2 * (a ^ 2 + b ^ 2 - 2 * (a * b)) := by
        calc (2 * |δ| * |a - b|) ^ 2 = 4 * |δ| ^ 2 * |a - b| ^ 2 := by ring
          _ = 4 * δ ^ 2 * (a - b) ^ 2 := by rw [sq_abs, sq_abs]
          _ = 4 * δ ^ 2 * (a ^ 2 + b ^ 2 - 2 * (a * b)) := by ring
      rw [h4]; dsimp only [a, b] at hH_le ⊢
      nlinarith [sq_nonneg δ]
    · rw [cgwDist_eq_of_not_exists δ Ω NX NY hne,
        mul_pow (2 * |δ|), mul_pow (2 * |δ|), Real.sq_sqrt (by positivity)]
      have hab : |a - b| ^ 2 ≤ a ^ 2 + b ^ 2 := by
        rw [sq_abs]; nlinarith [mul_nonneg ha hb]
      exact mul_le_mul_of_nonneg_left hab (sq_nonneg _)
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * |δ| * |a - b|),
    ← Real.sqrt_sq (cgwDist_nonneg δ Ω NX NY)]
  exact Real.sqrt_le_sqrt hsq_le

private lemma hellingerPairing_smul_left_right {Z : Type*} [MeasurableSpace Z]
    (Φ : Z → ℝ) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerPairing Φ (c • μ) (c • ν) = c.toReal * hellingerPairing Φ μ ν := by
  have h1 : IsFiniteMeasure (c • μ) :=
    ⟨by simp [ENNReal.mul_lt_top hctop.lt_top (measure_lt_top μ univ)]⟩
  have h2 : IsFiniteMeasure (c • ν) :=
    ⟨by simp [ENNReal.mul_lt_top hctop.lt_top (measure_lt_top ν univ)]⟩
  rw [hellingerPairing_def, hellingerPairing_def, ← smul_add, integral_smul_measure, smul_eq_mul]
  congr 1
  have hrn : ∀ α β : Measure Z, [IsFiniteMeasure α] → [IsFiniteMeasure β] →
      (c • α).rnDeriv (c • (α + β)) =ᵐ[α + β] α.rnDeriv (α + β) := fun α β _ _ ↦ by
    have : IsFiniteMeasure (c • (α + β)) := ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hctop.lt_top (measure_lt_top (α + β) univ)⟩
    have hwd : c • α = (c • (α + β)).withDensity (α.rnDeriv (α + β)) := by
      ext s hs
      rw [smul_apply, withDensity_apply _ hs, Measure.restrict_smul, lintegral_smul_measure,
        Measure.setLIntegral_rnDeriv (Measure.le_add_right le_rfl).absolutelyContinuous,
          smul_eq_mul]
    have hq : (α + β) ≪ c • (α + β) := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
      rw [smul_apply, smul_eq_mul, mul_eq_zero] at hs
      exact hs.resolve_left hc0
    exact hq (hwd ▸ Measure.rnDeriv_withDensity (c • (α + β)) (Measure.measurable_rnDeriv α _))
  have hrn1 : (c • ν).rnDeriv (c • (μ + ν)) =ᵐ[μ + ν] ν.rnDeriv (μ + ν) := by
    have h := hrn ν μ; rwa [add_comm ν μ] at h
  refine integral_congr_ae ?_
  filter_upwards [hrn μ ν, hrn1] with z h0 h1
  rw [h0, h1]

private lemma prodHellingerPairing_smul_all {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {Φ : A × B → ℝ} (hΦ : Measurable Φ) (hΦ_nn : ∀ p, 0 ≤ Φ p)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (μ₀ μ₁ : Measure A) (ν₀ ν₁ : Measure B)
    [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁] :
    prodHellingerPairing Φ (c • μ₀) (c • μ₁) (c • ν₀) (c • ν₁) =
      c.toReal ^ 2 * prodHellingerPairing Φ μ₀ μ₁ ν₀ ν₁ := by
  have : IsFiniteMeasure (c • μ₀) :=
    ⟨by simp [ENNReal.mul_lt_top hctop.lt_top (measure_lt_top μ₀ univ)]⟩
  have : IsFiniteMeasure (c • μ₁) :=
    ⟨by simp [ENNReal.mul_lt_top hctop.lt_top (measure_lt_top μ₁ univ)]⟩
  have : IsFiniteMeasure (c • ν₀) :=
    ⟨by simp [ENNReal.mul_lt_top hctop.lt_top (measure_lt_top ν₀ univ)]⟩
  have : IsFiniteMeasure (c • ν₁) :=
    ⟨by simp [ENNReal.mul_lt_top hctop.lt_top (measure_lt_top ν₁ univ)]⟩
  rw [prodHellingerPairing_eq_hellingerPairing_prod hΦ hΦ_nn,
    prodHellingerPairing_eq_hellingerPairing_prod hΦ hΦ_nn,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    hellingerPairing_smul_left_right Φ (mul_ne_zero hc0 hc0) (ENNReal.mul_ne_top hctop hctop),
    ENNReal.toReal_mul, sq]

private lemma cgwLoss_smul_eq {δ : ℝ} {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}}
    {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)} [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁]
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    cgwLoss δ Ω NX NY (c • γ₀) (c • γ₁) = c.toReal ^ 2 * cgwLoss δ Ω NX NY γ₀ γ₁ := by
  have : IsFiniteMeasure (c • γ₀) :=
    ⟨by simp [ENNReal.mul_lt_top hctop.lt_top (measure_lt_top γ₀ univ)]⟩
  have : IsFiniteMeasure (c • γ₁) :=
    ⟨by simp [ENNReal.mul_lt_top hctop.lt_top (measure_lt_top γ₁ univ)]⟩
  have hr0 : (c • γ₀).real univ = c.toReal * γ₀.real univ := by
    simp [Measure.real, ENNReal.toReal_mul]
  have hr1 : (c • γ₁).real univ = c.toReal * γ₁.real univ := by
    simp [Measure.real, ENNReal.toReal_mul]
  rw [cgwLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩ NX NY,
    cgwLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩ NX NY,
    hr0, hr1, prodHellingerPairing_smul_all (measurable_cgwDistortionKernel δ NX NY hΩ)
      (cgwKernel_nonneg hΩ) hc0 hctop]
  ring

private lemma nonempty_of_measure_ne_zero {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (hμ : μ ≠ 0) : Nonempty Z := by
  by_contra hZ; have : IsEmpty Z := not_nonempty_iff.mp hZ
  exact hμ (Subsingleton.elim μ 0)

/-- `cgwDist δ Ω NX NY = 0 ↔ NX.WeaklyIsomorphic NY` for arbitrary Polish measure networks. -/
theorem cgwDist_eq_zero_iff_weaklyIsomorphic {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ}
    (hΩ : IsConeKernel Ω) (hΩ_cont : ContinuousOn Ω (Set.Ici 0))
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    cgwDist δ Ω NX NY = 0 ↔ NX.WeaklyIsomorphic NY := by
  refine ⟨fun h0 ↦ ?_, cgwDist_eq_zero_of_weaklyIsomorphic hδ hΩ⟩
  by_cases hzero : NX.μ = 0 ∨ NY.μ = 0
  · have hboth : NX.μ = 0 ∧ NY.μ = 0 := by
      rcases hzero with hX | hY
      · refine ⟨hX, Measure.measure_univ_eq_zero.1 ?_⟩
        rw [cgwDist_eq_of_mu_eq_zero_left δ hΩ hX] at h0
        have hYreal : NY.μ.real univ = 0 :=
          (mul_eq_zero.1 h0).resolve_left (by positivity)
        exact (ENNReal.toReal_eq_zero_iff _).1 hYreal |>.resolve_right (measure_ne_top NY.μ univ)
      · refine ⟨Measure.measure_univ_eq_zero.1 ?_, hY⟩
        rw [cgwDist_eq_of_mu_eq_zero_right δ hΩ hY] at h0
        have hXreal : NX.μ.real univ = 0 :=
          (mul_eq_zero.1 h0).resolve_left (by positivity)
        exact (ENNReal.toReal_eq_zero_iff _).1 hXreal |>.resolve_right (measure_ne_top NX.μ univ)
    exact MeasureNetwork.weaklyIsomorphic_iff_areWeaklyIsomorphicKernels.2
      (TauCeti.areWeaklyIsomorphicKernels_of_isCoupling (π := 0)
        ⟨by simp [hboth.1], by simp [hboth.2]⟩ (by simp [Filter.EventuallyEq]))
  · push Not at hzero; rcases hzero with ⟨hXne, hYne⟩
    have : Nonempty NX.Carrier := nonempty_of_measure_ne_zero hXne
    have : Nonempty NY.Carrier := nonempty_of_measure_ne_zero hYne
    set a : ℝ := NX.μ.real univ; set b : ℝ := NY.μ.real univ
    have ha_pos : 0 < a := ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.1 hXne)
      (measure_ne_top NX.μ univ)
    have hdiff : |a - b| ≤ 0 := by
      have hlb := mass_diff_le_cgwDist δ hΩ NX NY
      rw [h0] at hlb
      have h2δ : 0 < 2 * |δ| := by positivity
      nlinarith
    have hab : b = a := (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hdiff (abs_nonneg _)))).symm
    have hne : {r : ℝ | ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ ∧
        cgwLoss δ Ω NX NY γ₀ γ₁ = r}.Nonempty :=
      let ⟨γ₀, γ₁, hγ⟩ := exists_isHeteroSemiCoupling NX.μ NY.μ; ⟨_, ⟨γ₀, γ₁, hγ, rfl⟩⟩
    have hseq : ∀ n : ℕ, ∃ γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier),
        IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ ∧ cgwLoss δ Ω NX NY γ₀ γ₁ < 1 / ((n : ℝ) + 1) := by
      intro n
      have hlt : sInf {r : ℝ | ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ ∧
          cgwLoss δ Ω NX NY γ₀ γ₁ = r} < 1 / ((n : ℝ) + 1) := by
        rw [← cgwDist_sq_eq_sInf, h0, zero_pow two_ne_zero]; positivity
      obtain ⟨_, ⟨γ₀, γ₁, hγ, rfl⟩, hγlt⟩ := exists_lt_of_csInf_lt hne hlt
      exact ⟨γ₀, γ₁, hγ, hγlt⟩
    choose γ₀ γ₁ hγ hloss_lt using hseq
    set c : ℝ≥0∞ := ENNReal.ofReal a⁻¹
    have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 ha_pos)).ne'
    have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
    have hc_real : c.toReal = a⁻¹ := ENNReal.toReal_ofReal (inv_pos.2 ha_pos).le
    set c_inv : ℝ≥0∞ := ENNReal.ofReal a
    have hcinv0 : c_inv ≠ 0 := (ENNReal.ofReal_pos.2 ha_pos).ne'
    have hcinvtop : c_inv ≠ ⊤ := ENNReal.ofReal_ne_top
    have hc_mul : c_inv * c = 1 := by
      rw [← ENNReal.ofReal_mul ha_pos.le, mul_inv_cancel₀ ha_pos.ne', ENNReal.ofReal_one]
    have hμp : IsProbabilityMeasure (c • NX.μ) := ⟨by
      rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top NX.μ univ),
        show (NX.μ univ).toReal = a from rfl,
        ← ENNReal.ofReal_mul (inv_pos.2 ha_pos).le, inv_mul_cancel₀ ha_pos.ne', ENNReal.ofReal_one]⟩
    have hνp : IsProbabilityMeasure (c • NY.μ) := ⟨by
      rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top NY.μ univ),
        show (NY.μ univ).toReal = a from hab,
        ← ENNReal.ofReal_mul (inv_pos.2 ha_pos).le, inv_mul_cancel₀ ha_pos.ne', ENNReal.ofReal_one]⟩
    let η₀ : ℕ → FiniteMeasure (NX.Carrier × NY.Carrier) := fun n ↦
      have := (hγ n).isFiniteMeasure_fst
      ⟨c • γ₀ n, ⟨by simp [ENNReal.mul_lt_top hctop.lt_top (measure_lt_top (γ₀ n) univ)]⟩⟩
    let η₁ : ℕ → FiniteMeasure (NX.Carrier × NY.Carrier) := fun n ↦
      have := (hγ n).isFiniteMeasure_snd
      ⟨c • γ₁ n, ⟨by simp [ENNReal.mul_lt_top hctop.lt_top (measure_lt_top (γ₁ n) univ)]⟩⟩
    have hη_semi : ∀ n, IsHeteroSemiCoupling (η₀ n : Measure _) (η₁ n : Measure _)
        (c • NX.μ) (c • NY.μ) := fun n ↦ (hγ n).smul c
    have hH_tend : Tendsto (fun n ↦ hellingerPairing (fun _ : NX.Carrier × NY.Carrier ↦ (1 : ℝ))
        (η₀ n : Measure _) (η₁ n : Measure _)) atTop (𝓝 1) := by
      have hsq_tend : Tendsto (fun n ↦ hellingerPairing (fun _ : NX.Carrier × NY.Carrier ↦ (1 : ℝ))
          (η₀ n : Measure _) (η₁ n : Measure _) ^ 2) atTop (𝓝 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun n : ℕ ↦ 1 - 1 / (8 * δ ^ 2 * a ^ 2 * ((n : ℝ) + 1)))
          (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
        · have hdiv : Tendsto (fun n : ℕ ↦ 1 / (8 * δ ^ 2 * a ^ 2 * ((n : ℝ) + 1)))
              atTop (𝓝 0) := by
            have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            have h2 := (tendsto_const_nhds (x := (8 * δ ^ 2 * a ^ 2)⁻¹)).mul h1
            rw [mul_zero] at h2
            refine h2.congr fun n ↦ ?_; field_simp
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
        · have := (hγ n).isFiniteMeasure_fst; have := (hγ n).isFiniteMeasure_snd
          have hP_le : prodHellingerPairing (cgwDistortionKernel δ Ω NX NY)
                (γ₀ n) (γ₁ n) (γ₀ n) (γ₁ n) ≤
              a ^ 2 * hellingerPairing (fun _ : NX.Carrier × NY.Carrier ↦ (1 : ℝ))
                (η₀ n : Measure _) (η₁ n : Measure _) ^ 2 := by
            have hmono := prodHellingerPairing_mono (Ψ := fun _ ↦ (1 : ℝ))
              (measurable_cgwDistortionKernel δ NX NY hΩ) measurable_const
              (cgwKernel_abs_le_one hΩ) (fun _ ↦ by norm_num)
              (fun q ↦ cgwDistortionKernel_apply .. ▸ hΩ.le_one _) (γ₀ n) (γ₁ n) (γ₀ n) (γ₁ n)
            have hsm : hellingerPairing (fun _ : NX.Carrier × NY.Carrier ↦ (1 : ℝ))
                (η₀ n : Measure _) (η₁ n : Measure _) =
                a⁻¹ * hellingerPairing (fun _ ↦ (1 : ℝ)) (γ₀ n) (γ₁ n) := by
              change hellingerPairing (fun _ ↦ (1 : ℝ)) (c • γ₀ n) (c • γ₁ n) = _
              rw [hellingerPairing_smul_left_right _ hc0 hctop, hc_real]
            rw [prodHellingerPairing_const_one, ← sq] at hmono
            rw [hsm, mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 ha_pos.ne'),
              one_mul]
            exact hmono
          have hL := hloss_lt n
          rw [cgwLoss_eq_prodHellingerPairing δ hΩ (hγ n)] at hL
          have hpos8 : 0 < 8 * δ ^ 2 * a ^ 2 := by positivity
          have hdiff_le : 8 * δ ^ 2 * a ^ 2 *
              (1 - hellingerPairing (fun _ : NX.Carrier × NY.Carrier ↦ (1 : ℝ))
                (η₀ n : Measure _) (η₁ n : Measure _) ^ 2) ≤
              1 / ((n : ℝ) + 1) := by
            have hEq : 4 * δ ^ 2 * (a ^ 2 + b ^ 2) = 8 * δ ^ 2 * a ^ 2 := by rw [hab]; ring
            dsimp only [a, b] at hEq hP_le ⊢
            nlinarith [sq_nonneg δ]
          have hsub_le : 1 - hellingerPairing (fun _ : NX.Carrier × NY.Carrier ↦ (1 : ℝ))
              (η₀ n : Measure _) (η₁ n : Measure _) ^ 2 ≤
              1 / (8 * δ ^ 2 * a ^ 2 * ((n : ℝ) + 1)) := by
            rw [le_div_iff₀ (by positivity : 0 < 8 * δ ^ 2 * a ^ 2 * ((n : ℝ) + 1))]
            have hmul := mul_le_mul_of_nonneg_right hdiff_le (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
            rw [div_mul_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)] at hmul
            linarith
          linarith
        · have hle1 : hellingerPairing (fun _ : NX.Carrier × NY.Carrier ↦ (1 : ℝ))
              (η₀ n : Measure _) (η₁ n : Measure _) ≤ 1 := by
            have h1 := hellingerPairing_const_one_le_sqrt
              (η₀ n : Measure (NX.Carrier × NY.Carrier))
              (η₁ n : Measure (NX.Carrier × NY.Carrier))
            have hu0 : (η₀ n).toMeasure.real univ = 1 := by
              rw [(hη_semi n).real_univ_left, Measure.real_def, hμp.measure_univ,
                ENNReal.toReal_one]
            have hu1 : (η₁ n).toMeasure.real univ = 1 := by
              rw [(hη_semi n).real_univ_right, Measure.real_def, hνp.measure_univ,
                ENNReal.toReal_one]
            simpa [hu0, hu1] using h1
          nlinarith [hellingerPairing_nonneg (fun _ : NX.Carrier × NY.Carrier ↦ zero_le_one)
            (η₀ n : Measure _) (η₁ n : Measure _)]
      have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hsq_tend
      simp only [Function.comp_def, Real.sqrt_one] at hsqrt
      exact hsqrt.congr fun n ↦ Real.sqrt_sq
        (hellingerPairing_nonneg (fun _ : NX.Carrier × NY.Carrier ↦ zero_le_one)
          (η₀ n : Measure _) (η₁ n : Measure _))
    obtain ⟨p₀, φ, hp₀_semi, hφ_mono, hφ_tend⟩ :=
      exists_subseq_tendsto_semiCoupling_of_hellinger_tendsto_one η₀ η₁ hη_semi hH_tend
    let NX' : MeasureNetwork.{u} :=
      { NX with
        μ := c • NX.μ
        finiteMeasure := inferInstance }
    let NY' : MeasureNetwork.{v} :=
      { NY with
        μ := c • NY.μ
        finiteMeasure := inferInstance }
    have hloss_eq_NX' : ∀ (μ₀ μ₁ : Measure (NX.Carrier × NY.Carrier)),
        [IsFiniteMeasure μ₀] → [IsFiniteMeasure μ₁] →
        cgwLoss δ Ω NX' NY' μ₀ μ₁ = cgwLoss δ Ω NX NY μ₀ μ₁ := fun μ₀ μ₁ _ _ ↦ by
      rw [cgwLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩ NX' NY',
        cgwLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩ NX NY]
      have hK : cgwDistortionKernel δ Ω NX' NY' = cgwDistortionKernel δ Ω NX NY :=
        funext fun q ↦ by simp [cgwDistortionKernel_apply, NX', NY']
      rw [hK]
    have hloss_p₀_le0 : cgwLoss δ Ω NX' NY' (p₀.1 : Measure _) (p₀.2 : Measure _) ≤ 0 := by
      by_contra! hpos
      have hlsc := lowerSemicontinuousOn_cgwLoss hδ hΩ hΩ_cont NX' NY' p₀ hp₀_semi
        (cgwLoss δ Ω NX' NY' (p₀.1 : Measure _) (p₀.2 : Measure _) / 2) (by linarith)
      have hev_nhds := (eventually_nhdsWithin_iff.1 hlsc)
      have hev_k : ∀ᶠ k in atTop,
          cgwLoss δ Ω NX' NY' (p₀.1 : Measure _) (p₀.2 : Measure _) / 2 <
            cgwLoss δ Ω NX' NY' (η₀ (φ k) : Measure _) (η₁ (φ k) : Measure _) := by
        filter_upwards [hφ_tend.eventually hev_nhds] with k hk
        exact hk (hη_semi (φ k))
      have hbound_k : ∀ k, cgwLoss δ Ω NX' NY' (η₀ (φ k) : Measure _) (η₁ (φ k) : Measure _) <
          a⁻¹ ^ 2 * (1 / ((φ k : ℝ) + 1)) := fun k ↦ by
        have := (hγ (φ k)).isFiniteMeasure_fst; have := (hγ (φ k)).isFiniteMeasure_snd
        have heq : cgwLoss δ Ω NX' NY' (η₀ (φ k) : Measure _) (η₁ (φ k) : Measure _) =
            a⁻¹ ^ 2 * cgwLoss δ Ω NX NY (γ₀ (φ k)) (γ₁ (φ k)) := by
          rw [hloss_eq_NX']
          change cgwLoss δ Ω NX NY (c • γ₀ (φ k)) (c • γ₁ (φ k)) = _
          rw [cgwLoss_smul_eq hΩ hc0 hctop, hc_real]
        rw [heq]; exact mul_lt_mul_of_pos_left (hloss_lt (φ k)) (by positivity)
      have htend0 : Tendsto (fun k : ℕ ↦ a⁻¹ ^ 2 * (1 / ((φ k : ℝ) + 1))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
        have h2 := (tendsto_const_nhds (x := a⁻¹ ^ 2)).mul h1
        rw [mul_zero] at h2
        exact h2.congr fun k ↦ by rw [one_div]
      have hev_small := htend0.eventually (gt_mem_nhds
        (half_pos hpos : 0 < cgwLoss δ Ω NX' NY' (p₀.1 : Measure _) (p₀.2 : Measure _) / 2))
      obtain ⟨k, hk1, hk2⟩ := (hev_k.and hev_small).exists
      linarith [hbound_k k]
    have hloss_p₀_zero : cgwLoss δ Ω NX' NY' (p₀.1 : Measure _) (p₀.2 : Measure _) = 0 :=
      le_antisymm hloss_p₀_le0 (cgwLoss_nonneg _ _ _ _ _ _)
    have hscaled_semi : IsHeteroSemiCoupling (c_inv • (p₀.1 : Measure _))
        (c_inv • (p₀.2 : Measure _)) NX.μ NY.μ := by
      have hs := hp₀_semi.smul c_inv
      rwa [smul_smul, smul_smul, hc_mul, one_smul, one_smul] at hs
    have hscaled_zero : cgwLoss δ Ω NX NY (c_inv • (p₀.1 : Measure _))
        (c_inv • (p₀.2 : Measure _)) = 0 := by
      rw [cgwLoss_smul_eq hΩ hcinv0 hcinvtop, ← hloss_eq_NX', hloss_p₀_zero, mul_zero]
    exact (weaklyIsomorphic_of_cgwLoss_eq_zero hδ hΩ hscaled_semi hscaled_zero).2

private lemma l2_triangle_sq {α : Type*} [MeasurableSpace α] (τ : Measure α) (f g h : α → ℝ)
    (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) (hh0 : ∀ t, 0 ≤ h t) (hle : ∀ t, h t ≤ f t + g t)
    (hmf : Measurable f) (hmg : Measurable g) (hf2 : Integrable (fun t ↦ f t ^ 2) τ)
    (hg2 : Integrable (fun t ↦ g t ^ 2) τ) (hh2 : Integrable (fun t ↦ h t ^ 2) τ) :
    ∫ t, h t ^ 2 ∂τ ≤ (Real.sqrt (∫ t, f t ^ 2 ∂τ) + Real.sqrt (∫ t, g t ^ 2 ∂τ)) ^ 2 := by
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall hf0) (Eventually.of_forall hg0)
    (by
      simpa [ENNReal.ofReal_ofNat] using
        (memLp_two_iff_integrable_sq hmf.aestronglyMeasurable).2 hf2)
    (by
      simpa [ENNReal.ofReal_ofNat] using
        (memLp_two_iff_integrable_sq hmg.aestronglyMeasurable).2 hg2)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  have hfg : Integrable (fun t ↦ f t * g t) τ :=
    ((hf2.add hg2).div_const 2).mono' (hmf.mul hmg).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 t) (hg0 t))]
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f t - g t)])
  have h1 : ∫ t, h t ^ 2 ∂τ ≤ ∫ t, (f t + g t) ^ 2 ∂τ := integral_mono hh2
    (((hf2.add (hfg.const_mul 2)).add hg2).congr (Eventually.of_forall fun t ↦ by
      dsimp only [Pi.add_apply]; ring)) fun t ↦ by nlinarith [hle t, hh0 t]
  have hexp : ∫ t, (f t + g t) ^ 2 ∂τ =
      (∫ t, f t ^ 2 ∂τ) + 2 * (∫ t, f t * g t ∂τ) + ∫ t, g t ^ 2 ∂τ := by
    simp_rw [show ∀ t, (f t + g t) ^ 2 = (f t ^ 2 + 2 * (f t * g t)) + g t ^ 2 from fun _ ↦ by ring]
    rw [integral_add (hf2.fun_add (hfg.const_mul 2)) hg2, integral_add hf2 (hfg.const_mul 2),
      integral_const_mul]
  have hsq1 := Real.sq_sqrt (integral_nonneg (μ := τ) fun t ↦ sq_nonneg (f t))
  have hsq2 := Real.sq_sqrt (integral_nonneg (μ := τ) fun t ↦ sq_nonneg (g t))
  nlinarith [add_sq (Real.sqrt (∫ t, f t ^ 2 ∂τ)) (Real.sqrt (∫ t, g t ^ 2 ∂τ))]

private lemma sqrt_four_mul_sq_add_le {δ s₁ s₂ i₁ i₂ i₃ f₁ f₂ : ℝ} (hδ : 0 < δ)
    (hf₁ : f₁ = 4 * δ ^ 2 * (s₁ + i₁)) (hf₂ : f₂ = 4 * δ ^ 2 * (s₂ + i₂))
    (h₃ : i₃ ≤ (Real.sqrt i₁ + Real.sqrt i₂) ^ 2) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hi₁ : 0 ≤ i₁) (hi₂ : 0 ≤ i₂) :
    Real.sqrt (4 * δ ^ 2 * (s₁ + s₂ + i₃)) ≤ Real.sqrt f₁ + Real.sqrt f₂ := by
  have h2δ : (0 : ℝ) ≤ 2 * δ := by positivity
  have hsq : Real.sqrt (s₁ + s₂ + (Real.sqrt i₁ + Real.sqrt i₂) ^ 2) ≤
      Real.sqrt (s₁ + i₁) + Real.sqrt (s₂ + i₂) := Real.sqrt_le_iff.2 ⟨by positivity, by
    have hcs : Real.sqrt i₁ * Real.sqrt i₂ ≤ Real.sqrt (s₁ + i₁) * Real.sqrt (s₂ + i₂) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt
        (by nlinarith [mul_nonneg hs₁ hs₂, mul_nonneg hs₁ hi₂, mul_nonneg hi₁ hs₂])
    rw [add_sq (Real.sqrt i₁) (Real.sqrt i₂), add_sq (Real.sqrt (s₁ + i₁)) (Real.sqrt (s₂ + i₂)),
      Real.sq_sqrt hi₁, Real.sq_sqrt hi₂, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    linarith⟩
  calc Real.sqrt (4 * δ ^ 2 * (s₁ + s₂ + i₃))
      = 2 * δ * Real.sqrt (s₁ + s₂ + i₃) := by
        rw [show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq h2δ]
    _ ≤ 2 * δ * Real.sqrt (s₁ + s₂ + (Real.sqrt i₁ + Real.sqrt i₂) ^ 2) := by gcongr
    _ ≤ 2 * δ * (Real.sqrt (s₁ + i₁) + Real.sqrt (s₂ + i₂)) := mul_le_mul_of_nonneg_left hsq h2δ
    _ = Real.sqrt f₁ + Real.sqrt f₂ := by
        rw [hf₁, hf₂, show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_sq h2δ, mul_add]

private lemma coneQuad_prod_integral_eq {α : Type*} [MeasurableSpace α] (τ : Measure α)
    [IsFiniteMeasure τ] {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω) (f g : α → ℝ) (z : α × α → ℝ)
    (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) (hf : Integrable f τ) (hg : Integrable g τ)
    (hmf : Measurable f) (hmg : Measurable g) (hmz : Measurable z) :
    let d : α × α → ℝ := fun p ↦ Real.sqrt (f p.1 * f p.2 + g p.1 * g p.2 -
      2 * Real.sqrt (f p.1 * f p.2) * Real.sqrt (g p.1 * g p.2) * Ω (z p))
    Measurable d ∧ Integrable (fun p ↦ d p ^ 2) (τ.prod τ) ∧
      ∫ p, d p ^ 2 ∂(τ.prod τ) = (∫ t, f t ∂τ) ^ 2 + (∫ t, g t ∂τ) ^ 2 -
        2 * ∫ p, Ω (z p) * (Real.sqrt (f p.1 * f p.2) * Real.sqrt (g p.1 * g p.2)) ∂(τ.prod τ) := by
  have hmff : Measurable fun p : α × α ↦ f p.1 * f p.2 :=
    (hmf.comp measurable_fst).mul (hmf.comp measurable_snd)
  have hmgg : Measurable fun p : α × α ↦ g p.1 * g p.2 :=
    (hmg.comp measurable_fst).mul (hmg.comp measurable_snd)
  have hcr : Integrable (fun p ↦
      Ω (z p) * (Real.sqrt (f p.1 * f p.2) * Real.sqrt (g p.1 * g p.2))) (τ.prod τ) := by
    refine (((hf.mul_prod hf).add (hg.mul_prod hg)).div_const 2).mono'
      ((hΩ.measurable.comp hmz).mul (hmff.sqrt.mul hmgg.sqrt)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΩ.nonneg _),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have h1 := mul_le_mul_of_nonneg_right (hΩ.le_one (z p))
      (mul_nonneg (Real.sqrt_nonneg (f p.1 * f p.2)) (Real.sqrt_nonneg (g p.1 * g p.2)))
    have hsqa := Real.sq_sqrt (mul_nonneg (hf0 p.1) (hf0 p.2))
    have hsqb := Real.sq_sqrt (mul_nonneg (hg0 p.1) (hg0 p.2))
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (Real.sqrt (f p.1 * f p.2) - Real.sqrt (g p.1 * g p.2))]
  have hrew : ∀ p : α × α, Real.sqrt (f p.1 * f p.2 + g p.1 * g p.2 -
      2 * Real.sqrt (f p.1 * f p.2) * Real.sqrt (g p.1 * g p.2) * Ω (z p)) ^ 2 =
      (f p.1 * f p.2 + g p.1 * g p.2) -
        2 * (Ω (z p) * (Real.sqrt (f p.1 * f p.2) * Real.sqrt (g p.1 * g p.2))) := fun p ↦ by
    have hq := hΩ.coneQuad_nonneg (Real.sqrt_nonneg (f p.1 * f p.2))
      (Real.sqrt_nonneg (g p.1 * g p.2)) (z p)
    rw [Real.sq_sqrt (mul_nonneg (hf0 p.1) (hf0 p.2)),
      Real.sq_sqrt (mul_nonneg (hg0 p.1) (hg0 p.2))] at hq
    rw [Real.sq_sqrt hq]; ring
  refine ⟨((hmff.add hmgg).sub (((measurable_const.mul hmff.sqrt).mul hmgg.sqrt).mul
      (hΩ.measurable.comp hmz))).sqrt, (((hf.mul_prod hf).add (hg.mul_prod hg)).sub
        (hcr.const_mul 2)).congr (Eventually.of_forall fun p ↦ (hrew p).symm), ?_⟩
  simp_rw [hrew]; rw [integral_sub ((hf.mul_prod hf).fun_add (hg.mul_prod hg)) (hcr.const_mul 2),
    integral_add (hf.mul_prod hf) (hg.mul_prod hg), integral_const_mul,
    integral_prod_mul f f, integral_prod_mul g g, ← sq, ← sq]

private lemma cgwLoss_glued_le {δ : ℝ} {Ω : ℝ → ℝ} (hδΩ : IsMetricConeKernel δ Ω)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) (NZ : MeasureNetwork.{w})
    {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)} {σ₀ σ₁ : Measure (NY.Carrier × NZ.Carrier)}
    (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) (hσ : IsHeteroSemiCoupling σ₀ σ₁ NY.μ NZ.μ)
    {τ : Measure (NX.Carrier × NY.Carrier × NZ.Carrier)} [IsFiniteMeasure τ]
    (hτ₁₂ : τ.map (fun t ↦ (t.1, t.2.1)) = γ₁) (hτ₂₃ : τ.map Prod.snd = σ₀)
    (x₀ : NX.Carrier) (z₀ : NZ.Carrier) :
    Real.sqrt (cgwLoss δ Ω NX NZ
      (gluedSemiCouplingLeft γ₀ γ₁ τ z₀) (gluedSemiCouplingRight σ₀ σ₁ τ x₀)) ≤
      Real.sqrt (cgwLoss δ Ω NX NY γ₀ γ₁) + Real.sqrt (cgwLoss δ Ω NY NZ σ₀ σ₁) := by
  have hδ := hδΩ.delta_pos; have hΩ := hδΩ.isConeKernel
  have := hγ.isFiniteMeasure_fst; have := hγ.isFiniteMeasure_snd
  have := hσ.isFiniteMeasure_fst; have := hσ.isFiniteMeasure_snd
  have hη := isHeteroSemiCoupling_glued hγ hσ hτ₁₂ hτ₂₃ x₀ z₀
  have := hη.isFiniteMeasure_fst; have := hη.isFiniteMeasure_snd
  set π₁₂ : NX.Carrier × NY.Carrier × NZ.Carrier → NX.Carrier × NY.Carrier := fun t ↦ (t.1, t.2.1)
  have hπ₁₂ : Measurable π₁₂ := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  set a : NX.Carrier × NY.Carrier × NZ.Carrier → ℝ :=
    fun t ↦ (gluedDensityLeft γ₀ γ₁ (π₁₂ t)).toReal
  set c : NX.Carrier × NY.Carrier × NZ.Carrier → ℝ := fun t ↦ (gluedDensityRight σ₀ σ₁ t.2).toReal
  have hma : Measurable a := ((measurable_gluedDensityLeft γ₀ γ₁).comp hπ₁₂).ennreal_toReal
  have hmc : Measurable c :=
    ((measurable_gluedDensityRight σ₀ σ₁).comp measurable_snd).ennreal_toReal
  have hint_a := integrable_toReal_gluedDensityLeft γ₀ γ₁ hτ₁₂
  have hint_c := integrable_toReal_gluedDensityRight σ₀ σ₁ hτ₂₃
  have hγ₁_m : γ₁.real univ = τ.real univ := by
    simp [Measure.real, ← hτ₁₂, Measure.map_apply hπ₁₂ .univ]
  have hσ₀_m : σ₀.real univ = τ.real univ := by
    simp [Measure.real, ← hτ₂₃, Measure.map_apply measurable_snd .univ]
  set S₁ : ℝ := (γ₀.restrict {z | 0 < γ₁.rnDeriv (γ₀ + γ₁) z}ᶜ).real univ
  set T₃ : ℝ := (σ₁.restrict {z | 0 < σ₀.rnDeriv (σ₁ + σ₀) z}ᶜ).real univ
  set A₁ : ℝ := ∫ t, a t ∂τ; set C₃ : ℝ := ∫ t, c t ∂τ
  set z₁₂ := fun p : (NX.Carrier × NY.Carrier × NZ.Carrier) ×
      (NX.Carrier × NY.Carrier × NZ.Carrier) ↦
    |NX.ω (p.1.1, p.2.1) - NY.ω (p.1.2.1, p.2.2.1)| / (2 * δ)
  set z₂₃ := fun p : (NX.Carrier × NY.Carrier × NZ.Carrier) ×
      (NX.Carrier × NY.Carrier × NZ.Carrier) ↦
    |NY.ω (p.1.2.1, p.2.2.1) - NZ.ω (p.1.2.2, p.2.2.2)| / (2 * δ)
  set z₁₃ := fun p : (NX.Carrier × NY.Carrier × NZ.Carrier) ×
      (NX.Carrier × NY.Carrier × NZ.Carrier) ↦
    |NX.ω (p.1.1, p.2.1) - NZ.ω (p.1.2.2, p.2.2.2)| / (2 * δ)
  have hωX_m : Measurable (fun p : (NX.Carrier × NY.Carrier × NZ.Carrier) ×
      (NX.Carrier × NY.Carrier × NZ.Carrier) ↦ NX.ω (p.1.1, p.2.1)) :=
    NX.measurable_ω.comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hωY_m : Measurable (fun p : (NX.Carrier × NY.Carrier × NZ.Carrier) ×
      (NX.Carrier × NY.Carrier × NZ.Carrier) ↦ NY.ω (p.1.2.1, p.2.2.1)) :=
    NY.measurable_ω.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hωZ_m : Measurable (fun p : (NX.Carrier × NY.Carrier × NZ.Carrier) ×
      (NX.Carrier × NY.Carrier × NZ.Carrier) ↦ NZ.ω (p.1.2.2, p.2.2.2)) :=
    NZ.measurable_ω.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hpair₁₂ := prodHellingerPairing_eq_integral_gluedDensityLeft
    (measurable_cgwDistortionKernel δ NX NY hΩ) (cgwKernel_nonneg hΩ) γ₀ γ₁ γ₀ γ₁ hτ₁₂ hτ₁₂
  have hpair₂₃ := prodHellingerPairing_eq_integral_gluedDensityRight
    (measurable_cgwDistortionKernel δ NY NZ hΩ) (cgwKernel_nonneg hΩ) σ₀ σ₁ σ₀ σ₁ hτ₂₃ hτ₂₃
  have hpush13 := le_prodHellingerPairing_gluedSemiCoupling
    (measurable_cgwDistortionKernel δ NX NZ hΩ) (cgwKernel_nonneg hΩ) (cgwKernel_abs_le_one hΩ)
    γ₀ γ₁ σ₀ σ₁ hτ₁₂ hτ₂₃ γ₀ γ₁ σ₀ σ₁ hτ₁₂ hτ₂₃ x₀ z₀ x₀ z₀
  obtain ⟨hmd₁₂, hint_d₁₂_sq, hI12⟩ := coneQuad_prod_integral_eq τ hΩ a (fun _ ↦ 1) z₁₂
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ zero_le_one) hint_a (integrable_const 1)
    hma measurable_const ((continuous_abs.measurable.comp (hωX_m.sub hωY_m)).div_const (2 * δ))
  obtain ⟨hmd₂₃, hint_d₂₃_sq, hI23⟩ := coneQuad_prod_integral_eq τ hΩ (fun _ ↦ 1) c z₂₃
    (fun _ ↦ zero_le_one) (fun _ ↦ ENNReal.toReal_nonneg) (integrable_const 1) hint_c
    measurable_const hmc ((continuous_abs.measurable.comp (hωY_m.sub hωZ_m)).div_const (2 * δ))
  obtain ⟨_, hint_d₁₃_sq, hI13⟩ := coneQuad_prod_integral_eq τ hΩ a c z₁₃
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg) hint_a hint_c hma hmc
    ((continuous_abs.measurable.comp (hωX_m.sub hωZ_m)).div_const (2 * δ))
  set d₁₂ := fun p ↦ Real.sqrt (a p.1 * a p.2 + (1 : ℝ) * 1 -
    2 * Real.sqrt (a p.1 * a p.2) * Real.sqrt ((1 : ℝ) * 1) * Ω (z₁₂ p))
  set d₂₃ := fun p ↦ Real.sqrt ((1 : ℝ) * 1 + c p.1 * c p.2 -
    2 * Real.sqrt ((1 : ℝ) * 1) * Real.sqrt (c p.1 * c p.2) * Ω (z₂₃ p))
  set d₁₃ := fun p ↦ Real.sqrt (a p.1 * a p.2 + c p.1 * c p.2 -
    2 * Real.sqrt (a p.1 * a p.2) * Real.sqrt (c p.1 * c p.2) * Ω (z₁₃ p))
  have hpt_tri : ∀ p, d₁₃ p ≤ d₁₂ p + d₂₃ p := fun p ↦ by
    have haa : 0 ≤ a p.1 * a p.2 := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hcc : 0 ≤ c p.1 * c p.2 := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hmul_eq : ∀ (x y r s : ℝ), 0 ≤ r → 0 ≤ s →
        genConeDist δ Ω (.mkPoint x (Real.sqrt r)) (.mkPoint y (Real.sqrt s)) =
          2 * δ * Real.sqrt (r + s - 2 * Real.sqrt r * Real.sqrt s * Ω (|x - y| / (2 * δ))) :=
      fun x y r s hr hs ↦ by
      have hq := hΩ.coneQuad_nonneg (Real.sqrt_nonneg r) (Real.sqrt_nonneg s) (|x - y| / (2 * δ))
      rw [Real.sq_sqrt hr, Real.sq_sqrt hs] at hq
      rw [← Real.sqrt_sq (genConeDist_nonneg hδ.le _ _),
        ← Real.sqrt_sq (mul_nonneg (by positivity) (Real.sqrt_nonneg _)),
        genConeDist_mkPoint_sq hΩ δ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hr,
        Real.sq_sqrt hs, mul_pow, Real.sq_sqrt hq, Real.dist_eq,
        show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring]
    have htri := hδΩ.triangle
      (GenMetricCone.mkPoint (NX.ω (p.1.1, p.2.1)) (Real.sqrt (a p.1 * a p.2)))
      (GenMetricCone.mkPoint (NY.ω (p.1.2.1, p.2.2.1)) (Real.sqrt ((1 : ℝ) * 1)))
      (GenMetricCone.mkPoint (NZ.ω (p.1.2.2, p.2.2.2)) (Real.sqrt (c p.1 * c p.2)))
    rw [hmul_eq _ _ _ _ haa hcc, hmul_eq _ _ _ _ haa (by norm_num : (0 : ℝ) ≤ (1 : ℝ) * 1),
      hmul_eq _ _ _ _ (by norm_num : (0 : ℝ) ≤ (1 : ℝ) * 1) hcc, ← mul_add] at htri
    exact le_of_mul_le_mul_left htri (by positivity)
  have hmink := l2_triangle_sq (τ.prod τ) d₁₂ d₂₃ d₁₃ (fun _ ↦ Real.sqrt_nonneg _)
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _) hpt_tri hmd₁₂ hmd₂₃ hint_d₁₂_sq
    hint_d₂₃_sq hint_d₁₃_sq
  have h1_int : ∫ _ : NX.Carrier × NY.Carrier × NZ.Carrier, (1 : ℝ) ∂τ = τ.real univ := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real]
  set σ₁₂ : ℝ := S₁ ^ 2 + 2 * S₁ * A₁; set σ₂₃ : ℝ := T₃ ^ 2 + 2 * T₃ * C₃
  have hL_m := real_univ_eq_restrict_compl_add_integral_gluedDensityLeft γ₀ γ₁ hτ₁₂
  have hR_m := real_univ_eq_restrict_compl_add_integral_gluedDensityRight σ₀ σ₁ hτ₂₃
  have hsqrt1 : Real.sqrt ((1 : ℝ) * 1) = 1 := by rw [one_mul, Real.sqrt_one]
  have hf₁ : cgwLoss δ Ω NX NY γ₀ γ₁ = 4 * δ ^ 2 * (σ₁₂ + ∫ p, d₁₂ p ^ 2 ∂(τ.prod τ)) := by
    rw [cgwLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩ NX NY, hL_m, hγ₁_m, hI12, h1_int,
      show prodHellingerPairing (cgwDistortionKernel δ Ω NX NY) γ₀ γ₁ γ₀ γ₁ =
        ∫ p, Ω (z₁₂ p) * Real.sqrt (a p.1 * a p.2) ∂(τ.prod τ) from hpair₁₂.trans
      (integral_congr_ae (Eventually.of_forall fun p ↦ by
        dsimp only [a, π₁₂, z₁₂]
        rw [cgwDistortionKernel_apply, Real.sqrt_mul ENNReal.toReal_nonneg])),
      hsqrt1]; simp_rw [mul_one]; dsimp only [S₁, A₁, a, π₁₂, σ₁₂]; ring
  have hf₂ : cgwLoss δ Ω NY NZ σ₀ σ₁ = 4 * δ ^ 2 * (σ₂₃ + ∫ p, d₂₃ p ^ 2 ∂(τ.prod τ)) := by
    rw [cgwLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩ NY NZ, hσ₀_m, hR_m, hI23, h1_int,
      show prodHellingerPairing (cgwDistortionKernel δ Ω NY NZ) σ₀ σ₁ σ₀ σ₁ =
        ∫ p, Ω (z₂₃ p) * Real.sqrt (c p.1 * c p.2) ∂(τ.prod τ) from hpair₂₃.trans
      (integral_congr_ae (Eventually.of_forall fun p ↦ by
        dsimp only [c, z₂₃]; rw [cgwDistortionKernel_apply, Real.sqrt_mul ENNReal.toReal_nonneg])),
      hsqrt1]; simp_rw [one_mul]; dsimp only [T₃, C₃, c, σ₂₃]; ring
  have hf₃ : cgwLoss δ Ω NX NZ
      (gluedSemiCouplingLeft γ₀ γ₁ τ z₀) (gluedSemiCouplingRight σ₀ σ₁ τ x₀) ≤
      4 * δ ^ 2 * (σ₁₂ + σ₂₃ + ∫ p, d₁₃ p ^ 2 ∂(τ.prod τ)) := by
    rw [cgwLoss_eq_prodHellingerPairing_of_isFiniteMeasure δ hΩ NX NZ,
      real_univ_gluedSemiCouplingLeft γ₀ γ₁ hτ₁₂ z₀,
      real_univ_gluedSemiCouplingRight σ₀ σ₁ hτ₂₃ x₀, hL_m, hR_m,
      show 4 * δ ^ 2 * (σ₁₂ + σ₂₃ + ∫ p, d₁₃ p ^ 2 ∂(τ.prod τ)) =
        4 * δ ^ 2 * ((S₁ + A₁) ^ 2 + (T₃ + C₃) ^ 2) - 8 * δ ^ 2 * ∫ p, Ω (z₁₃ p) *
          (Real.sqrt (a p.1 * a p.2) * Real.sqrt (c p.1 * c p.2)) ∂(τ.prod τ) by
        rw [hI13]; dsimp only [S₁, A₁, a, T₃, C₃, c, σ₁₂, σ₂₃]; ring]
    simp only [cgwDistortionKernel_apply] at hpush13
    have hmul := mul_le_mul_of_nonneg_left hpush13 (by positivity : (0 : ℝ) ≤ 8 * δ ^ 2)
    dsimp only [S₁, A₁, a, T₃, C₃, c, z₁₃, π₁₂] at *; linarith
  exact (Real.sqrt_le_sqrt hf₃).trans (sqrt_four_mul_sq_add_le hδ hf₁ hf₂ hmink
    (by positivity) (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _))

/-- **Theorem 1 (Triangle inequality)**: for any metric cone kernel `(δ, Ω)` and Polish measure
networks `NX, NY, NZ`, `cgwDist δ Ω NX NZ ≤ cgwDist δ Ω NX NY + cgwDist δ Ω NY NZ`. -/
theorem cgwDist_triangle {δ : ℝ} {Ω : ℝ → ℝ} (hΩ : IsMetricConeKernel δ Ω)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) (NZ : MeasureNetwork.{w}) :
    cgwDist δ Ω NX NZ ≤ cgwDist δ Ω NX NY + cgwDist δ Ω NY NZ := by
  have hCone := hΩ.isConeKernel
  by_cases hX : IsEmpty NX.Carrier
  · rw [cgwDist_eq_of_isEmpty_left δ hCone (NX := NX) (NY := NZ),
      cgwDist_eq_of_isEmpty_left δ hCone (NX := NX) (NY := NY)]
    have hlb := mass_diff_le_cgwDist δ hCone NY NZ
    have hle : NZ.μ.real univ - NY.μ.real univ ≤ |NY.μ.real univ - NZ.μ.real univ| := by
      rw [abs_sub_comm]; exact le_abs_self _
    nlinarith [abs_nonneg δ]
  by_cases hZ : IsEmpty NZ.Carrier
  · rw [cgwDist_eq_of_isEmpty_right δ hCone (NX := NX) (NY := NZ),
      cgwDist_eq_of_isEmpty_right δ hCone (NX := NY) (NY := NZ)]
    have hlb := mass_diff_le_cgwDist δ hCone NX NY
    have hle : NX.μ.real univ - NY.μ.real univ ≤ |NX.μ.real univ - NY.μ.real univ| :=
      le_abs_self _
    nlinarith [abs_nonneg δ]
  by_cases hY : IsEmpty NY.Carrier
  · have : Nonempty NX.Carrier := not_isEmpty_iff.1 hX
    have : Nonempty NZ.Carrier := not_isEmpty_iff.1 hZ
    rw [cgwDist_eq_of_isEmpty_right δ hCone (NX := NX) (NY := NY),
      cgwDist_eq_of_isEmpty_left δ hCone (NX := NY) (NY := NZ)]
    obtain ⟨γ₀, γ₁, hγ⟩ := exists_isHeteroSemiCoupling NX.μ NZ.μ
    have hle_loss : cgwDist δ Ω NX NZ ^ 2 ≤
        4 * δ ^ 2 * (NX.μ.real univ ^ 2 + NZ.μ.real univ ^ 2) := by
      refine (cgwDist_sq_le_cgwLoss δ Ω hγ).trans ?_
      rw [cgwLoss_eq_prodHellingerPairing δ hCone hγ]
      have hPnn : 0 ≤ prodHellingerPairing (cgwDistortionKernel δ Ω NX NZ) γ₀ γ₁ γ₀ γ₁ :=
        prodHellingerPairing_nonneg (cgwKernel_nonneg hCone) γ₀ γ₁ γ₀ γ₁
      nlinarith [sq_nonneg δ]
    have hsum_sq : 4 * δ ^ 2 * (NX.μ.real univ ^ 2 + NZ.μ.real univ ^ 2) ≤
        (2 * |δ| * NX.μ.real univ + 2 * |δ| * NZ.μ.real univ) ^ 2 := by
      calc 4 * δ ^ 2 * (NX.μ.real univ ^ 2 + NZ.μ.real univ ^ 2)
          ≤ 4 * δ ^ 2 * (NX.μ.real univ + NZ.μ.real univ) ^ 2 := by
            nlinarith [sq_nonneg δ,
              mul_nonneg (measureReal_nonneg (μ := NX.μ) (s := univ))
                (measureReal_nonneg (μ := NZ.μ) (s := univ))]
        _ = (2 * |δ| * NX.μ.real univ + 2 * |δ| * NZ.μ.real univ) ^ 2 := by
            nlinarith [sq_abs δ]
    rw [← Real.sqrt_sq (cgwDist_nonneg δ Ω NX NZ),
      ← Real.sqrt_sq (by positivity : 0 ≤ 2 * |δ| * NX.μ.real univ + 2 * |δ| * NZ.μ.real univ)]
    exact Real.sqrt_le_sqrt (hle_loss.trans hsum_sq)
  have : Nonempty NX.Carrier := not_isEmpty_iff.1 hX
  have : Nonempty NY.Carrier := not_isEmpty_iff.1 hY
  have : Nonempty NZ.Carrier := not_isEmpty_iff.1 hZ
  inhabit NX.Carrier; inhabit NZ.Carrier
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hne₁ : {r : ℝ | ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ ∧
      cgwLoss δ Ω NX NY γ₀ γ₁ = r}.Nonempty :=
    let ⟨γ₀, γ₁, hγ⟩ := exists_isHeteroSemiCoupling NX.μ NY.μ; ⟨_, ⟨γ₀, γ₁, hγ, rfl⟩⟩
  have hne₂ : {r : ℝ | ∃ σ₀ σ₁, IsHeteroSemiCoupling σ₀ σ₁ NY.μ NZ.μ ∧
      cgwLoss δ Ω NY NZ σ₀ σ₁ = r}.Nonempty :=
    let ⟨σ₀, σ₁, hσ⟩ := exists_isHeteroSemiCoupling NY.μ NZ.μ; ⟨_, ⟨σ₀, σ₁, hσ, rfl⟩⟩
  have hc₁ : cgwDist δ Ω NX NY ^ 2 < (cgwDist δ Ω NX NY + ε / 2) ^ 2 :=
    sq_lt_sq' (by linarith [cgwDist_nonneg δ Ω NX NY]) (lt_add_of_pos_right _ (half_pos hε))
  have hc₂ : cgwDist δ Ω NY NZ ^ 2 < (cgwDist δ Ω NY NZ + ε / 2) ^ 2 :=
    sq_lt_sq' (by linarith [cgwDist_nonneg δ Ω NY NZ]) (lt_add_of_pos_right _ (half_pos hε))
  rw [cgwDist_sq_eq_sInf] at hc₁ hc₂
  obtain ⟨_, ⟨γ₀, γ₁, hγ, rfl⟩, hlt₁⟩ := exists_lt_of_csInf_lt hne₁ hc₁
  obtain ⟨_, ⟨σ₀, σ₁, hσ, rfl⟩, hlt₂⟩ := exists_lt_of_csInf_lt hne₂ hc₂
  have hr₁ : Real.sqrt (cgwLoss δ Ω NX NY γ₀ γ₁) < cgwDist δ Ω NX NY + ε / 2 :=
    (Real.sqrt_lt_sqrt (cgwLoss_nonneg _ _ _ _ _ _) hlt₁).trans_eq
      (Real.sqrt_sq (by linarith [cgwDist_nonneg δ Ω NX NY]))
  have hr₂ : Real.sqrt (cgwLoss δ Ω NY NZ σ₀ σ₁) < cgwDist δ Ω NY NZ + ε / 2 :=
    (Real.sqrt_lt_sqrt (cgwLoss_nonneg _ _ _ _ _ _) hlt₂).trans_eq
      (Real.sqrt_sq (by linarith [cgwDist_nonneg δ Ω NY NZ]))
  obtain ⟨τ, _, hτ₁₂, hτ₂₃⟩ := exists_semiCoupling_glue hγ hσ
  have hη :=
    isHeteroSemiCoupling_glued hγ hσ hτ₁₂ hτ₂₃ (default : NX.Carrier) (default : NZ.Carrier)
  linarith [cgwLoss_glued_le hΩ NX NY NZ hγ hσ hτ₁₂ hτ₂₃ default default,
    cgwDist_le_sqrt_cgwLoss δ Ω hη]

private lemma cgwDist_le_of_iso {δ : ℝ} {Ω : ℝ → ℝ} (hΩ : IsMetricConeKernel δ Ω)
    {A A' : MeasureNetwork.{u}} {B B' : MeasureNetwork.{v}}
    (hA : A.WeaklyIsomorphic A') (hB : B.WeaklyIsomorphic B') :
    cgwDist δ Ω A B ≤ cgwDist δ Ω A' B' := by
  have h1 := cgwDist_eq_zero_of_weaklyIsomorphic hΩ.delta_pos hΩ.isConeKernel hA
  have h2 : cgwDist δ Ω B' B = 0 := (cgwDist_comm δ hΩ.isConeKernel B' B).trans
    (cgwDist_eq_zero_of_weaklyIsomorphic hΩ.delta_pos hΩ.isConeKernel hB)
  linarith [cgwDist_triangle hΩ A A' B, cgwDist_triangle hΩ A' B' B]

/-- Well-definedness of `cgwDist` under weak isomorphism in both arguments. -/
theorem cgwDist_congr {δ : ℝ} {Ω : ℝ → ℝ} (hΩ : IsMetricConeKernel δ Ω)
    {NX NX' : MeasureNetwork.{u}} {NY NY' : MeasureNetwork.{v}}
    (hX : NX.WeaklyIsomorphic NX') (hY : NY.WeaklyIsomorphic NY') :
    cgwDist δ Ω NX NY = cgwDist δ Ω NX' NY' :=
  le_antisymm (cgwDist_le_of_iso hΩ hX hY) (cgwDist_le_of_iso hΩ
    (MeasureNetwork.weaklyIsomorphic_iff_areWeaklyIsomorphicKernels.2
      (MeasureNetwork.weaklyIsomorphic_iff_areWeaklyIsomorphicKernels.1 hX).symm)
    (MeasureNetwork.weaklyIsomorphic_iff_areWeaklyIsomorphicKernels.2
      (MeasureNetwork.weaklyIsomorphic_iff_areWeaklyIsomorphicKernels.1 hY).symm))

/-- Weak isomorphism is an equivalence relation on `MeasureNetwork.{u}`. -/
@[expose] def measureNetworkSetoid : Setoid MeasureNetwork.{u} where
  r := MeasureNetwork.WeaklyIsomorphic
  iseqv :=
    ⟨fun N ↦ MeasureNetwork.weaklyIsomorphic_iff_areWeaklyIsomorphicKernels.2
        (TauCeti.areWeaklyIsomorphicKernels_refl_of_aemeasurable N.measurable_ω.aemeasurable),
     fun h ↦ MeasureNetwork.weaklyIsomorphic_iff_areWeaklyIsomorphicKernels.2
        (MeasureNetwork.weaklyIsomorphic_iff_areWeaklyIsomorphicKernels.1 h).symm,
     fun {N₁ _ N₃} h1 h2 ↦ MeasureNetwork.weaklyIsomorphic_iff_areWeaklyIsomorphicKernels.2
        ((MeasureNetwork.weaklyIsomorphic_iff_areWeaklyIsomorphicKernels.1 h1).trans_of_aemeasurable
          (MeasureNetwork.weaklyIsomorphic_iff_areWeaklyIsomorphicKernels.1 h2)
          N₁.measurable_ω.aemeasurable N₃.measurable_ω.aemeasurable)⟩

/-- Quotient of Polish measure networks modulo weak isomorphism. -/
@[expose] def MeasureNetworkQuot : Type (u + 1) := Quotient measureNetworkSetoid.{u}

/-- Quotient of Polish measure networks modulo weak isomorphism, parameterized by `(δ, Ω)`. -/
@[expose] def ConicNetworkQuot (_δ : ℝ) (_Ω : ℝ → ℝ) : Type (u + 1) :=
  Quotient measureNetworkSetoid.{u}

/-- Quotient `MetricSpace` on `ConicNetworkQuot.{u} δ Ω` (**Theorem 1**). -/
@[instance_reducible]
def cgwMetricSpaceQuot {δ : ℝ} {Ω : ℝ → ℝ} (hΩ : IsMetricConeKernel δ Ω)
    (hΩ_cont : ContinuousOn Ω (Set.Ici 0)) : MetricSpace (ConicNetworkQuot.{u} δ Ω) where
  dist := Quotient.lift₂ (cgwDist δ Ω) fun _ _ _ _ h1 h2 ↦ cgwDist_congr hΩ h1 h2
  dist_self q := Quotient.inductionOn q fun N ↦ cgwDist_self hΩ.delta_pos hΩ.isConeKernel N
  dist_comm q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun N₁ N₂ ↦ cgwDist_comm δ hΩ.isConeKernel N₁ N₂
  dist_triangle q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun N₁ N₂ N₃ ↦
    cgwDist_triangle hΩ N₁ N₂ N₃
  eq_of_dist_eq_zero {q₁ q₂} hq := Quotient.inductionOn₂ q₁ q₂ (fun N₁ N₂ h ↦
    Quotient.sound ((cgwDist_eq_zero_iff_weaklyIsomorphic hΩ.delta_pos hΩ.isConeKernel
      hΩ_cont N₁ N₂).1 h)) hq

/-- Quotient `MetricSpace` instance on `ConicNetworkQuot.{u} δ Ω`. -/
instance instMetricSpaceConicNetworkQuot (δ : ℝ) (Ω : ℝ → ℝ)
    [hΩ : Fact (IsMetricConeKernel δ Ω)] [hΩc : Fact (ContinuousOn Ω (Set.Ici 0))] :
    MetricSpace (ConicNetworkQuot.{u} δ Ω) :=
  cgwMetricSpaceQuot hΩ.out hΩc.out

end Papers.arxiv_2508_10888
