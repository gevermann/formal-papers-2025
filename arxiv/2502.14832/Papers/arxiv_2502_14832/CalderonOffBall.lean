module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Lee, Shinya Moritoh,
   "Pandey-Upadhyay's wavelet transform and microlocal Sobolev singularities of functions",
   arXiv:2502.14832, https://arxiv.org/abs/2502.14832. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14832.CalderonSynthesis
public import PaperLib.Analysis.Sobolev.Microlocal.AngularFourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2502_14832.WaveletInversion
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Fourier.Decay

/-!
# Off-Ball Rapid Frequency Decay of Calderón Wavelet Synthesis

Proves that if a Calderón-integrable phase-space function `h` on `ℝ² × (ℝ \ {0})²` vanishes
whenever `x ∈ ball x₀ (r / 2)` or `ξ ∉ waveletCone ξ₀ \ closedBall 0 1`, and `χ` is a smooth test
function supported inside `ball x₀ (r / 4)`, then `χ * calderonSynth hψ hh` belongs to `H^s(ℝ²)`
for every `s : ℝ`. This formalizes the off-ball rapid decay reduction invoked in the proof of
Theorem 1(b) (`arXiv:2502.14832v1`, `CA_Lee_Moritoh.tex:384–387`).

## Main declarations

* `Papers.«arxiv-2502.14832».exists_coord_abs_ge_on_waveletCone`:
  uniform coordinate separation `c * ‖ξ‖ ≤ |ξ i|` across `waveletCone ξ₀`.
*
  `Papers.«arxiv-2502.14832».integrable_weighted_angularFourierEuclidean_mul_calderonSynth_off_ball`
  (global `H^s(ℝ²)` integrability of `angularFourierEuclidean (χ * calderonSynth hψ hh)` when
  `h` is supported on `(ball x₀ (r / 2))ᶜ × (waveletCone ξ₀ \ closedBall 0 1)` and
  `tsupport χ ⊆ ball x₀ (r / 4)`).

## Source correspondence

* `CA_Lee_Moritoh.tex`:
  * Section 2 (`384–387`): local property / spatial cutoff localization in the proof of
    Theorem 1(b).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace TestFunction
open scoped ContDiff Distributions ENNReal FourierTransform InnerProductSpace Real
  RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2502_14832

private theorem nonZeroSet_measurable3 :
    MeasurableSet {ξ : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, ξ i ≠ 0} := by
  have hs : {ξ : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, ξ i ≠ 0} =
      ⋂ i : Fin 2, {ξ : EuclideanSpace ℝ (Fin 2) | ξ i ≠ 0} := by ext; simp
  rw [hs]
  exact (isOpen_iInter_of_finite fun i ↦
    isOpen_ne_fun (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)
      continuous_const).measurableSet

private theorem nonZeroSet_ae3 :
    ∀ᵐ τ : EuclideanSpace ℝ (Fin 2), ∀ i : Fin 2, τ i ≠ 0 := by
  rw [eventually_all]
  intro i
  have hsub : {τ : EuclideanSpace ℝ (Fin 2) | τ i = 0} =
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).ker :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    ext τ
    simp [LinearMap.mem_ker]
  have hker_ne : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).ker ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).ker := by
      rw [htop]
      trivial
    simp [LinearMap.mem_ker] at hmem
  have hnull : volume {τ : EuclideanSpace ℝ (Fin 2) | τ i ≠ 0}ᶜ = 0 := by
    have hc : {τ : EuclideanSpace ℝ (Fin 2) | τ i ≠ 0}ᶜ =
        {τ : EuclideanSpace ℝ (Fin 2) | τ i = 0} := by ext; simp
    rw [hc, hsub]
    exact Measure.addHaar_submodule volume _ hker_ne
  exact mem_ae_iff.2 hnull

private theorem measurable_coordDiv_prod3 :
    Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 fun i : Fin 2 ↦ (p.1 i)⁻¹ * p.2 i) :=
  (PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).measurable.comp
    (Measurable.of_eval fun i ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable.comp measurable_fst).inv.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable.comp measurable_snd))

private theorem continuous_angularFourierEuclidean_schwartz3
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Continuous (MeasureTheory.angularFourierEuclidean ψ) := by
  rw [← MeasureTheory.angularFourierEuclidean_schwartz_eq ψ]
  exact (SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin 2)) ℂ ψ).continuous

private def coordMulCLM2 (ξ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  e.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ ξ i • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i)

@[simp]
private theorem coordMulCLM2_apply (ξ x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    coordMulCLM2 ξ x i = ξ i * x i := rfl

private theorem norm_coordMulCLM2_le (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖coordMulCLM2 ξ‖ ≤ ‖ξ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) fun x ↦ ?_
  have hsq : ‖coordMulCLM2 ξ x‖ ^ 2 ≤ (‖ξ‖ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, ← Finset.sum_congr rfl fun i _ ↦ rfl]
    calc ∑ i : Fin 2, ‖coordMulCLM2 ξ x i‖ ^ 2
        = ∑ i : Fin 2, ‖ξ i‖ ^ 2 * ‖x i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [coordMulCLM2_apply, norm_mul, mul_pow]
      _ ≤ ∑ i : Fin 2, ‖ξ‖ ^ 2 * ‖x i‖ ^ 2 := by
          gcongr with i
          exact PiLp.norm_apply_le ξ i
      _ = ‖ξ‖ ^ 2 * ∑ i : Fin 2, ‖x i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = ‖ξ‖ ^ 2 * ‖x‖ ^ 2 := by rw [← EuclideanSpace.norm_sq_eq]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg ξ) (norm_nonneg x))).1 hsq

/-- Uniform coordinate separation `c * ‖ξ‖ ≤ |ξ i|` on `waveletCone ξ₀` for `ξ₀ ∈ (ℝ_{>0})²`. -/
theorem exists_coord_abs_ge_on_waveletCone {ξ₀ : EuclideanSpace ℝ (Fin 2)}
    (hξ₀ : ∀ i : Fin 2, 0 < ξ₀ i) :
    ∃ c > 0, ∀ ξ ∈ waveletCone ξ₀, ∀ i : Fin 2, c * ‖ξ‖ ≤ |ξ i| := by
  let r₀ : ℝ := ξ₀ 0 / ξ₀ 1
  have hr₀ : 0 < r₀ := div_pos (hξ₀ 0) (hξ₀ 1)
  let Γ_wide : Set (EuclideanSpace ℝ (Fin 2)) :=
    {τ | (∀ i : Fin 2, 0 < τ i) ∧ (1 / 6 : ℝ) * r₀ < τ 0 / τ 1 ∧ τ 0 / τ 1 < 6 * r₀}
  have hwide_open : IsOpen Γ_wide := by
    have hc0 : Continuous fun τ : EuclideanSpace ℝ (Fin 2) ↦ τ 0 := PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous fun τ : EuclideanSpace ℝ (Fin 2) ↦ τ 1 := PiLp.continuous_apply 2 _ 1
    have hq : IsOpen {τ : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < τ i} := by
      have hs : {τ : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < τ i} =
          ⋂ i : Fin 2, {τ : EuclideanSpace ℝ (Fin 2) | 0 < τ i} := by ext; simp
      rw [hs]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
    have hlow : IsOpen {τ : EuclideanSpace ℝ (Fin 2) | (1 / 6 : ℝ) * r₀ * τ 1 < τ 0} :=
      isOpen_lt (continuous_const.mul hc1) hc0
    have hhigh : IsOpen {τ : EuclideanSpace ℝ (Fin 2) | τ 0 < 6 * r₀ * τ 1} :=
      isOpen_lt hc0 (continuous_const.mul hc1)
    have heq : Γ_wide = {τ | ∀ i : Fin 2, 0 < τ i} ∩
        ({τ | (1 / 6 : ℝ) * r₀ * τ 1 < τ 0} ∩ {τ | τ 0 < 6 * r₀ * τ 1}) := by
      ext τ
      simp only [Γ_wide, Set.mem_ofPred_eq, Set.mem_inter_iff]
      refine ⟨fun ⟨hpos, hl, hh⟩ ↦ ⟨hpos, (lt_div_iff₀ (hpos 1)).1 hl,
          (div_lt_iff₀ (hpos 1)).1 hh⟩,
        fun ⟨hpos, hl, hh⟩ ↦ ⟨hpos, (lt_div_iff₀ (hpos 1)).2 hl,
          (div_lt_iff₀ (hpos 1)).2 hh⟩⟩
    rw [heq]
    exact hq.inter (hlow.inter hhigh)
  let Γ_wide_opens : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Γ_wide, hwide_open⟩
  have hsub_cl : closure (waveletCone ξ₀ ∩ Metric.sphere 0 1) ⊆ Γ_wide := by
    let C : Set (EuclideanSpace ℝ (Fin 2)) :=
      {τ | (∀ i : Fin 2, 0 ≤ τ i) ∧
        (1 / 5 : ℝ) * r₀ * τ 1 ≤ τ 0 ∧ τ 0 ≤ 5 * r₀ * τ 1} ∩ Metric.sphere 0 1
    have hc0 : Continuous fun τ : EuclideanSpace ℝ (Fin 2) ↦ τ 0 := PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous fun τ : EuclideanSpace ℝ (Fin 2) ↦ τ 1 := PiLp.continuous_apply 2 _ 1
    have hC_closed : IsClosed C := by
      have hq : IsClosed {τ : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 ≤ τ i} := by
        have hs : {τ : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 ≤ τ i} =
            ⋂ i : Fin 2, {τ : EuclideanSpace ℝ (Fin 2) | 0 ≤ τ i} := by ext; simp
        rw [hs]
        exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
      exact (hq.inter ((isClosed_le (continuous_const.mul hc1) hc0).inter
        (isClosed_le hc0 (continuous_const.mul hc1)))).inter isClosed_sphere
    have hsub1 : waveletCone ξ₀ ∩ Metric.sphere 0 1 ⊆ C := by
      rintro τ ⟨hτ, hsp⟩
      rw [mem_waveletCone] at hτ
      exact ⟨⟨fun i ↦ (hτ.1 i).le, ((lt_div_iff₀ (hτ.1 1)).1 hτ.2.1).le,
        ((div_lt_iff₀ (hτ.1 1)).1 hτ.2.2).le⟩, hsp⟩
    refine (closure_minimal hsub1 hC_closed).trans ?_
    rintro τ ⟨⟨hnn, hl, hh⟩, hsp⟩
    have hτ_ne : τ ≠ 0 := by
      intro h0
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hsp
      exact zero_ne_one hsp
    have hτ1_pos : 0 < τ 1 := by
      rcases lt_or_eq_of_le (hnn 1) with hpos | h0
      · exact hpos
      · exfalso
        have hτ0_le : τ 0 ≤ 0 := by
          rw [← h0, mul_zero] at hh
          exact hh
        have hτ0_eq : τ 0 = 0 := le_antisymm hτ0_le (hnn 0)
        apply hτ_ne
        ext i
        fin_cases i
        · exact hτ0_eq
        · exact h0.symm
    have hτ0_pos : 0 < τ 0 := lt_of_lt_of_le (by positivity) hl
    refine ⟨fun i ↦ by fin_cases i; exacts [hτ0_pos, hτ1_pos], ?_, ?_⟩
    · rw [lt_div_iff₀ hτ1_pos]
      linarith [mul_pos hr₀ hτ1_pos]
    · rw [div_lt_iff₀ hτ1_pos]
      linarith [mul_pos hr₀ hτ1_pos]
  exact exists_coord_abs_ge_on_subcone (Γ := Γ_wide_opens) (isOpenCone_waveletCone ξ₀) hsub_cl
    (fun _ hτ i ↦ (hτ.1 i).ne')

/-- Parseval frequency-to-space identity for a slice `g ∈ L²(ℝ²)` paired against a smooth test
cutoff `χ` and wavelet multiplier `angularFourierEuclidean ψ (ξ⁻¹ η)`:
`(2π)⁻² ∫_η angularFourierEuclidean χ (τ - η) * unnormalizedFourierLp _ ℂ g η *
  angularFourierEuclidean ψ (ξ⁻¹ η) dη =
  ∫_x g x * angularFourierEuclidean (fun t ↦ χ(t) * |ξ₀ ξ₁| * ψ(ξ(t - x))) τ dx`. -/
private theorem integral_testFunction_mul_unnormalizedFourierLp_wavelet
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (τ : EuclideanSpace ℝ (Fin 2))
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ∀ i : Fin 2, ξ i ≠ 0) :
    ((2 * Real.pi : ℂ)⁻¹ ^ 2) *
      (∫ η, MeasureTheory.angularFourierEuclidean (fun t ↦ (χ t : ℂ)) (τ - η) *
        MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ g η *
        MeasureTheory.angularFourierEuclidean ψ
          (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * η i)) =
      ∫ x, g x * MeasureTheory.angularFourierEuclidean
        (fun t ↦ (χ t : ℂ) * ((|∏ i : Fin 2, ξ i| : ℝ) : ℂ) *
          ψ (WithLp.toLp 2 fun i : Fin 2 ↦ ξ i * (t i - x i))) τ := by
  let k_χ : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun t ↦ (χ t : ℂ) * Complex.exp (-Complex.I * ⟪t, τ⟫_ℝ)
  have hk_cont : Continuous k_χ := by fun_prop
  have hk_supp : HasCompactSupport k_χ :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  let K : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦
    k_χ p.1 * (g p.2 * (((|∏ i : Fin 2, ξ i| : ℝ) : ℂ) *
      ψ (WithLp.toLp 2 fun i : Fin 2 ↦ ξ i * (p.1 i - p.2 i))))
  let hcle : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toLinearEquiv :=
        { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ (-ξ i) * x i
          invFun := fun y ↦ WithLp.toLp 2 fun i : Fin 2 ↦ (-ξ i)⁻¹ * y i
          map_add' := fun x y ↦ by ext i; simp [mul_add]
          map_smul' := fun c x ↦ by ext i; simp; ring
          left_inv := fun x ↦ by
            ext i
            simp only [inv_mul_cancel_left₀ (neg_ne_zero.2 (hξ i))]
          right_inv := fun y ↦ by
            ext i
            simp only [mul_inv_cancel_left₀ (neg_ne_zero.2 (hξ i))] }
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ continuous_const.mul (PiLp.continuous_apply 2 _ i))
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ continuous_const.mul (PiLp.continuous_apply 2 _ i)) }
  have hhcle_apply : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ i : Fin 2, hcle x i = (-ξ i) * x i :=
    fun _ _ ↦ rfl
  have hK_aesm : AEStronglyMeasurable K (volume.prod volume) := by
    have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        k_χ p.1 := hk_cont.comp continuous_fst
    have hc2 : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ g p.2)
        (volume.prod volume) :=
      (Lp.aestronglyMeasurable g).comp_snd
    have hc3 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ((|∏ i : Fin 2, ξ i| : ℝ) : ℂ) *
          ψ (WithLp.toLp 2 fun i : Fin 2 ↦ ξ i * (p.1 i - p.2 i)) :=
      continuous_const.mul (ψ.continuous.comp ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ continuous_const.mul
          (((PiLp.continuous_apply 2 _ i).comp continuous_fst).sub
            ((PiLp.continuous_apply 2 _ i).comp continuous_snd)))))
    exact hc1.aestronglyMeasurable.mul (hc2.mul hc3.aestronglyMeasurable)
  have hK_prod : Integrable K (volume.prod volume) := by
    rw [integrable_prod_iff hK_aesm]
    refine ⟨.of_forall fun t ↦ ?_, ?_⟩
    · let ψ_tx : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
        k_χ t * (((|∏ i : Fin 2, ξ i| : ℝ) : ℂ) *
          ψ (WithLp.toLp 2 fun i : Fin 2 ↦ ξ i * (t i - x i)))
      have hψ_tx_mem2 : MemLp ψ_tx 2 := by
        let Φ_s : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
          (k_χ t * ((|∏ i : Fin 2, ξ i| : ℝ) : ℂ)) •
            (SchwartzMap.compSubConstCLM ℂ t
              (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ hcle ψ))
        have hΦ_eq : ψ_tx = Φ_s := by
          ext x
          dsimp only [ψ_tx, Φ_s]
          simp only [smul_apply, smul_eq_mul, SchwartzMap.compSubConstCLM_apply,
            SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
          rw [← mul_assoc]
          congr 1
          apply congrArg ψ
          ext i
          rw [PiLp.toLp_apply, hhcle_apply, PiLp.sub_apply]
          ring
        rw [hΦ_eq]
        exact Φ_s.memLp 2
      refine ((Lp.memLp g).integrable_mul hψ_tx_mem2).congr (.of_forall fun x ↦ ?_)
      dsimp only [K, ψ_tx, Pi.mul_apply]
      ring
    · let ψ₀ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
        ((|∏ i : Fin 2, ξ i| : ℝ) : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ hcle ψ
      have hψ₀_int2 : Integrable (fun y ↦ ‖ψ₀ y‖ ^ 2) :=
        (ψ₀.memLp 2).integrable_norm_pow two_ne_zero
      have hg_int2 : Integrable (fun x ↦ ‖g x‖ ^ 2) :=
        (Lp.memLp g).integrable_norm_pow two_ne_zero
      let C_x : ℝ := ((∫ x, ‖g x‖ ^ 2) + ∫ y, ‖ψ₀ y‖ ^ 2) / 2
      have hk_int : Integrable (fun t ↦ ‖k_χ t‖ * C_x) :=
        (hk_cont.integrable_of_hasCompactSupport hk_supp).norm.mul_const C_x
      refine hk_int.mono' hK_aesm.norm.integral_prod_right' (.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have htrans_int : Integrable (fun x ↦ ‖ψ₀ (x - t)‖ ^ 2) :=
        hψ₀_int2.comp_sub_right t
      have hdom_x : ∀ x, ‖K (t, x)‖ ≤ ‖k_χ t‖ * ((‖g x‖ ^ 2 + ‖ψ₀ (x - t)‖ ^ 2) / 2) := by
        intro x
        have hψ₀_eq : ((|∏ i : Fin 2, ξ i| : ℝ) : ℂ) *
            ψ (WithLp.toLp 2 fun i : Fin 2 ↦ ξ i * (t i - x i)) = ψ₀ (x - t) := by
          dsimp only [ψ₀]
          simp only [smul_apply, smul_eq_mul,
            SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
          congr 1
          apply congrArg ψ
          ext i
          rw [PiLp.toLp_apply, hhcle_apply, PiLp.sub_apply]
          ring
        change ‖k_χ t * (g x * (((|∏ i : Fin 2, ξ i| : ℝ) : ℂ) *
          ψ (WithLp.toLp 2 fun i : Fin 2 ↦ ξ i * (t i - x i))))‖ ≤ _
        rw [hψ₀_eq, norm_mul, norm_mul (g x)]
        have h2ab := two_mul_le_add_sq ‖g x‖ ‖ψ₀ (x - t)‖
        have hle_am : ‖g x‖ * ‖ψ₀ (x - t)‖ ≤ (‖g x‖ ^ 2 + ‖ψ₀ (x - t)‖ ^ 2) / 2 := by linarith
        exact mul_le_mul_of_nonneg_left hle_am (norm_nonneg (k_χ t))
      have hint_sum : Integrable (fun x ↦ ‖k_χ t‖ * ((‖g x‖ ^ 2 + ‖ψ₀ (x - t)‖ ^ 2) / 2)) :=
        ((Integrable.add hg_int2 htrans_int).div_const 2).const_mul ‖k_χ t‖
      have hint_K_t : Integrable (fun x ↦ ‖K (t, x)‖) := by
        refine hint_sum.mono'
          (by
            have hc2 := Lp.aestronglyMeasurable g
            have hc3 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
                ((|∏ i : Fin 2, ξ i| : ℝ) : ℂ) *
                  ψ (WithLp.toLp 2 fun i : Fin 2 ↦ ξ i * (t i - x i)) :=
              continuous_const.mul (ψ.continuous.comp ((PiLp.continuous_toLp 2 _).comp
                (continuous_pi fun i ↦ continuous_const.mul
                  (continuous_const.sub (PiLp.continuous_apply 2 _ i)))))
            exact ((aestronglyMeasurable_const (b := k_χ t)).mul
              (hc2.mul hc3.aestronglyMeasurable)).norm)
          (.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact hdom_x x)
      have hmono := integral_mono hint_K_t hint_sum hdom_x
      refine hmono.trans_eq ?_
      rw [integral_const_mul, integral_div, integral_add hg_int2 htrans_int,
        integral_sub_right_eq_self (fun y ↦ ‖ψ₀ y‖ ^ 2) t]
  have hswap := integral_integral_swap (f := fun t x ↦ K (t, x)) hK_prod
  have hlhs_swap : (∫ t, ∫ x, K (t, x)) =
      ((2 * Real.pi : ℂ)⁻¹ ^ 2) *
        ∫ η, MeasureTheory.angularFourierEuclidean (fun t ↦ (χ t : ℂ)) (τ - η) *
          MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ g η *
          MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * η i) := by
    have hstep1 : (∫ t, ∫ x, K (t, x)) =
        ∫ t, k_χ t * (((2 * Real.pi : ℂ)⁻¹ ^ 2) *
          ∫ η, Complex.exp ((⟪t, η⟫_ℝ : ℂ) * Complex.I) *
            MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ g η *
            MeasureTheory.angularFourierEuclidean ψ
              (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * η i)) := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [K]
      rw [integral_const_mul, ← integral_lp_mul_waveletAtom ψ g t ξ hξ]
      congr 1
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      ring
    rw [hstep1]
    let m_η : EuclideanSpace ℝ (Fin 2) → ℂ := fun η ↦
      MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ g η *
        MeasureTheory.angularFourierEuclidean ψ (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * η i)
    have hm_η_int : Integrable m_η := by
      let hcle_inv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        { toLinearEquiv :=
            { toFun := fun z ↦ WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * z i
              invFun := fun u ↦ WithLp.toLp 2 fun i : Fin 2 ↦ ξ i * u i
              map_add' := fun x y ↦ by ext i; simp [mul_add]
              map_smul' := fun c x ↦ by ext i; simp; ring
              left_inv := fun x ↦ by
                ext i
                simp only [mul_inv_cancel_left₀ (hξ i)]
              right_inv := fun y ↦ by
                ext i
                simp only [inv_mul_cancel_left₀ (hξ i)] }
          continuous_toFun := (PiLp.continuous_toLp 2 _).comp
            (continuous_pi fun i ↦ continuous_const.mul (PiLp.continuous_apply 2 _ i))
          continuous_invFun := (PiLp.continuous_toLp 2 _).comp
            (continuous_pi fun i ↦ continuous_const.mul (PiLp.continuous_apply 2 _ i)) }
      let Φ_η : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ hcle_inv
          (SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin 2)) ℂ ψ)
      have hΦ_eq : ∀ η, Φ_η η = MeasureTheory.angularFourierEuclidean ψ
          (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * η i) := fun η ↦ by
        dsimp only [Φ_η]
        rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
          MeasureTheory.angularFourierEuclidean_schwartz_eq]
        rfl
      have hm2 := (Lp.memLp (MeasureTheory.unnormalizedFourierLp
        (EuclideanSpace ℝ (Fin 2)) ℂ g)).integrable_mul (Φ_η.memLp 2)
      refine hm2.congr (.of_forall fun η ↦ ?_)
      dsimp only [m_η, Pi.mul_apply]
      rw [hΦ_eq η]
    have hk_int1 : Integrable k_χ := hk_cont.integrable_of_hasCompactSupport hk_supp
    let J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ := fun t η ↦
      k_χ t * Complex.exp ((⟪t, η⟫_ℝ : ℂ) * Complex.I) * m_η η
    have hJ_int : Integrable (Function.uncurry J) (volume.prod volume) := by
      have haesm_J : AEStronglyMeasurable (Function.uncurry J) (volume.prod volume) := by
        have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            k_χ p.1 * Complex.exp ((⟪p.1, p.2⟫_ℝ : ℂ) * Complex.I) :=
          (hk_cont.comp continuous_fst).mul (by fun_prop)
        exact hc1.aestronglyMeasurable.mul (hm_η_int.aestronglyMeasurable.comp_snd)
      refine (hk_int1.norm.smul_prod hm_η_int.norm).mono' haesm_J (.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry, J, smul_eq_mul]
      rw [norm_mul, norm_mul, mul_comm ((⟪p.1, p.2⟫_ℝ : ℂ)), Complex.norm_exp_I_mul_ofReal, mul_one]
    have hpull : (∫ t, k_χ t * (((2 * Real.pi : ℂ)⁻¹ ^ 2) *
        ∫ η, Complex.exp ((⟪t, η⟫_ℝ : ℂ) * Complex.I) *
          MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ g η *
          MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * η i))) =
        ((2 * Real.pi : ℂ)⁻¹ ^ 2) * ∫ t, ∫ η, J t η := by
      have hcon : (fun t ↦ k_χ t * (((2 * Real.pi : ℂ)⁻¹ ^ 2) *
          ∫ η, Complex.exp ((⟪t, η⟫_ℝ : ℂ) * Complex.I) *
            MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ g η *
            MeasureTheory.angularFourierEuclidean ψ
              (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * η i))) =
          fun t ↦ ((2 * Real.pi : ℂ)⁻¹ ^ 2) * ∫ η, J t η := by
        ext t
        have hin : k_χ t * (∫ η, Complex.exp ((⟪t, η⟫_ℝ : ℂ) * Complex.I) * m_η η) =
            ∫ η, J t η := by
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun η ↦ ?_)
          dsimp only [J, m_η]
          ring
        calc k_χ t * (((2 * Real.pi : ℂ)⁻¹ ^ 2) *
              ∫ η, Complex.exp ((⟪t, η⟫_ℝ : ℂ) * Complex.I) *
                MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ g η *
                MeasureTheory.angularFourierEuclidean ψ
                  (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * η i))
            = ((2 * Real.pi : ℂ)⁻¹ ^ 2) *
                (k_χ t * ∫ η, Complex.exp ((⟪t, η⟫_ℝ : ℂ) * Complex.I) * m_η η) := by
              dsimp only [m_η]
              have hcon2 : (fun η ↦ Complex.exp ((⟪t, η⟫_ℝ : ℂ) * Complex.I) *
                  MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ g η *
                  MeasureTheory.angularFourierEuclidean ψ
                    (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * η i)) =
                  fun η ↦ Complex.exp ((⟪t, η⟫_ℝ : ℂ) * Complex.I) *
                    (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ g η *
                      MeasureTheory.angularFourierEuclidean ψ
                        (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * η i)) := by
                ext η; ring
              rw [hcon2]
              ring
          _ = ((2 * Real.pi : ℂ)⁻¹ ^ 2) * ∫ η, J t η := by rw [hin]
      rw [hcon, integral_const_mul]
    rw [hpull, integral_integral_swap hJ_int]
    congr 1
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    dsimp only [J, k_χ]
    have hfactor : (fun t ↦ (χ t : ℂ) * Complex.exp (-Complex.I * ⟪t, τ⟫_ℝ) *
        Complex.exp ((⟪t, η⟫_ℝ : ℂ) * Complex.I) * m_η η) =
        fun t ↦ ((χ t : ℂ) * Complex.exp (-Complex.I * ⟪t, τ - η⟫_ℝ)) * m_η η := by
      ext t
      have hexp : Complex.exp (-Complex.I * ⟪t, τ⟫_ℝ) *
          Complex.exp ((⟪t, η⟫_ℝ : ℂ) * Complex.I) =
          Complex.exp (-Complex.I * ⟪t, τ - η⟫_ℝ) := by
        rw [← Complex.exp_add, inner_sub_right, Complex.ofReal_sub]
        congr 1
        ring
      calc (χ t : ℂ) * Complex.exp (-Complex.I * ⟪t, τ⟫_ℝ) *
            Complex.exp ((⟪t, η⟫_ℝ : ℂ) * Complex.I) * m_η η
          = (χ t : ℂ) * (Complex.exp (-Complex.I * ⟪t, τ⟫_ℝ) *
              Complex.exp ((⟪t, η⟫_ℝ : ℂ) * Complex.I)) * m_η η := by ring
        _ = ((χ t : ℂ) * Complex.exp (-Complex.I * ⟪t, τ - η⟫_ℝ)) * m_η η := by
            rw [hexp]
    rw [hfactor, integral_mul_const, ← MeasureTheory.angularFourierEuclidean_apply]
    dsimp only [m_η]
    ring
  have hrhs_swap : (∫ x, ∫ t, K (t, x)) =
      ∫ x, g x * MeasureTheory.angularFourierEuclidean
        (fun t ↦ (χ t : ℂ) * ((|∏ i : Fin 2, ξ i| : ℝ) : ℂ) *
          ψ (WithLp.toLp 2 fun i : Fin 2 ↦ ξ i * (t i - x i))) τ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [MeasureTheory.angularFourierEuclidean_apply, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [K, k_χ]
    ring
  exact hlhs_swap.symm.trans (hswap.trans hrhs_swap)

private theorem schwartz_iteratedFDeriv_decay2 (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (K q : ℕ) :
    ∃ C ≥ 0, ∀ u : EuclideanSpace ℝ (Fin 2),
      (1 + ‖u‖) ^ K * ‖iteratedFDeriv ℝ q ψ u‖ ≤ C := by
  refine ⟨2 ^ K * (SchwartzMap.seminorm ℝ 0 q ψ + SchwartzMap.seminorm ℝ K q ψ),
    by positivity, fun u ↦ ?_⟩
  have hpow : (1 + ‖u‖) ^ K ≤ 2 ^ K * (1 + ‖u‖ ^ K) := by
    calc (1 + ‖u‖) ^ K
        ≤ 2 ^ (K - 1) * (1 ^ K + ‖u‖ ^ K) := add_pow_le zero_le_one (norm_nonneg u) K
      _ ≤ 2 ^ K * (1 + ‖u‖ ^ K) := by
          rw [one_pow]
          gcongr
          exacts [one_le_two, Nat.sub_le _ 1]
  have hs0 : ‖iteratedFDeriv ℝ q ψ u‖ ≤ SchwartzMap.seminorm ℝ 0 q ψ := by
    simpa using ψ.le_seminorm ℝ 0 q u
  have hsK : ‖u‖ ^ K * ‖iteratedFDeriv ℝ q ψ u‖ ≤ SchwartzMap.seminorm ℝ K q ψ := by
    simpa using ψ.le_seminorm ℝ K q u
  calc (1 + ‖u‖) ^ K * ‖iteratedFDeriv ℝ q ψ u‖
      ≤ 2 ^ K * (1 + ‖u‖ ^ K) * ‖iteratedFDeriv ℝ q ψ u‖ := by gcongr
    _ = 2 ^ K * (‖iteratedFDeriv ℝ q ψ u‖ + ‖u‖ ^ K * ‖iteratedFDeriv ℝ q ψ u‖) := by ring
    _ ≤ 2 ^ K * (SchwartzMap.seminorm ℝ 0 q ψ + SchwartzMap.seminorm ℝ K q ψ) := by gcongr

private theorem norm_angularFourierEuclidean_testFunction_mul_waveletAtom_le
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (x₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ∀ i : Fin 2, 0 < ξ₀ i)
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ))
    (hχ_supp : tsupport (χ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ Metric.ball x₀ (r / 4))
    (N_dec : ℕ) :
    ∃ C_four ≥ 0,
      ∀ x ∉ Metric.ball x₀ (r / 2),
      ∀ ξ ∈ waveletCone ξ₀ \ Metric.closedBall 0 1,
      ∀ τ : EuclideanSpace ℝ (Fin 2),
        ‖MeasureTheory.angularFourierEuclidean
            (fun t ↦ (χ t : ℂ) * ((|∏ i : Fin 2, ξ i| : ℝ) : ℂ) *
              ψ (WithLp.toLp 2 fun i : Fin 2 ↦ ξ i * (t i - x i))) τ‖ ≤
          C_four * (1 + ‖τ‖) ^ (-(N_dec : ℝ)) *
            (1 + ‖ξ‖) ^ (-4 : ℝ) * (1 + ‖x - x₀‖) ^ (-3 : ℝ) := by
  obtain ⟨c_sep, hc_sep, hsep⟩ := exists_coord_abs_ge_on_waveletCone hξ₀
  let K_dec : ℕ := (N_dec + 6) + 3
  let χ_C : EuclideanSpace ℝ (Fin 2) → ℂ := fun t ↦ (χ t : ℂ)
  have hχ_cd : ContDiff ℝ (∞ : ℕ∞ω) χ_C := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hχ_comp : HasCompactSupport χ_C := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hχ_tsupp : tsupport χ_C ⊆ Metric.ball x₀ (r / 4) := by
    have heq : Function.support χ_C = Function.support (χ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
      ext t
      simp [χ_C]
    rw [tsupport, heq]
    exact hχ_supp
  have hex_Bχ : ∀ j : ℕ, ∃ B ≥ 0, ∀ t, ‖iteratedFDeriv ℝ j χ_C t‖ ≤ B := fun j ↦ by
    have hcont_j : Continuous fun t ↦ ‖iteratedFDeriv ℝ j χ_C t‖ :=
      (hχ_cd.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    have hcomp_j : HasCompactSupport fun t ↦ ‖iteratedFDeriv ℝ j χ_C t‖ :=
      (hχ_comp.iteratedFDeriv j).norm
    obtain ⟨B, hB⟩ := hcomp_j.exists_bound_of_continuous hcont_j
    refine ⟨max B 0, le_max_right _ _, fun t ↦ ?_⟩
    have hBt := hB t
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hBt
    exact hBt.trans (le_max_left _ _)
  let Bχ_fn : ℕ → ℝ := fun j ↦ (hex_Bχ j).choose
  have hBχ_nn : ∀ j, 0 ≤ Bχ_fn j := fun j ↦ (hex_Bχ j).choose_spec.1
  have hBχ_le : ∀ j t, ‖iteratedFDeriv ℝ j χ_C t‖ ≤ Bχ_fn j :=
    fun j t ↦ (hex_Bχ j).choose_spec.2 t
  let M_χ : ℝ := ∑ j ∈ Finset.range (N_dec + 1), Bχ_fn j
  have hMχ_nn : 0 ≤ M_χ := Finset.sum_nonneg fun j _ ↦ hBχ_nn j
  have hex_Bψ : ∀ q : ℕ, ∃ C ≥ 0, ∀ u, (1 + ‖u‖) ^ K_dec * ‖iteratedFDeriv ℝ q ψ u‖ ≤ C :=
    fun q ↦ schwartz_iteratedFDeriv_decay2 ψ K_dec q
  let Bψ_fn : ℕ → ℝ := fun q ↦ (hex_Bψ q).choose
  have hBψ_nn : ∀ q, 0 ≤ Bψ_fn q := fun q ↦ (hex_Bψ q).choose_spec.1
  have hBψ_le : ∀ q u, (1 + ‖u‖) ^ K_dec * ‖iteratedFDeriv ℝ q ψ u‖ ≤ Bψ_fn q :=
    fun q u ↦ (hex_Bψ q).choose_spec.2 u
  let M_ψ : ℝ := ∑ q ∈ Finset.range (N_dec + 1), Bψ_fn q
  have hMψ_nn : 0 ≤ M_ψ := Finset.sum_nonneg fun q _ ↦ hBψ_nn q
  let α : ℝ := min 1 (min (c_sep * r / 16) (c_sep / 4))
  have hα_pos : 0 < α :=
    lt_min one_pos (lt_min (div_pos (mul_pos hc_sep hr) (by norm_num))
      (div_pos hc_sep (by norm_num)))
  let C_deriv : ℝ := (2 : ℝ) ^ N_dec * M_χ * M_ψ * (α⁻¹) ^ K_dec
  let B_rect : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball x₀ (r / 4)
  have hB_fin : volume B_rect ≠ ⊤ := measure_ball_lt_top.ne
  let C_four : ℝ := ((2 * Real.pi) ^ N_dec * 2 ^ N_dec) * (C_deriv * volume.real B_rect)
  have hC_four_nn : 0 ≤ C_four := by
    dsimp only [C_four, C_deriv]
    positivity
  refine ⟨C_four, hC_four_nn, fun x hx_out ξ hξ_high τ ↦ ?_⟩
  have hξ_cone : ξ ∈ waveletCone ξ₀ := hξ_high.1
  have hξ_gt1 : 1 < ‖ξ‖ := by
    have hnot : ξ ∉ Metric.closedBall 0 1 := hξ_high.2
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    exact hnot
  rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx_out
  let g_atom : EuclideanSpace ℝ (Fin 2) → ℂ := fun t ↦
    χ_C t * (((|∏ i : Fin 2, ξ i| : ℝ) : ℂ) *
      ψ (coordMulCLM2 ξ (t - x)))
  have hg_eq : (fun t ↦ (χ t : ℂ) * ((|∏ i : Fin 2, ξ i| : ℝ) : ℂ) *
      ψ (WithLp.toLp 2 fun i : Fin 2 ↦ ξ i * (t i - x i))) = g_atom := by
    ext t
    have hut : (WithLp.toLp 2 fun i : Fin 2 ↦ ξ i * (t i - x i)) = coordMulCLM2 ξ (t - x) := by
      ext i
      rw [coordMulCLM2_apply, PiLp.sub_apply]
    simp only [g_atom, χ_C, hut, mul_assoc]
  rw [hg_eq, MeasureTheory.angularFourierEuclidean_eq_fourier]
  let ψ_x : EuclideanSpace ℝ (Fin 2) → ℂ := fun t ↦
    ((|∏ i : Fin 2, ξ i| : ℝ) : ℂ) * ψ (coordMulCLM2 ξ (t - x))
  have hψ_x_cd : ContDiff ℝ (N_dec : ℕ∞ω) ψ_x := by
    have h1 : ContDiff ℝ (N_dec : ℕ∞ω) (fun z ↦ ψ (coordMulCLM2 ξ z)) :=
      ((ψ.smooth (N_dec : ℕ∞) : ContDiff ℝ (N_dec : ℕ∞ω) ψ)).comp (coordMulCLM2 ξ).contDiff
    exact contDiff_const.mul (h1.comp (contDiff_id.sub contDiff_const))
  have hg_cd : ContDiff ℝ (N_dec : ℕ∞ω) g_atom :=
    (hχ_cd.of_le (by exact_mod_cast le_top)).mul hψ_x_cd
  have hg_tsupp : tsupport g_atom ⊆ B_rect :=
    (tsupport_mul_subset_left (f := χ_C) (g := ψ_x)).trans hχ_tsupp
  let bound_xξ : ℝ :=
    C_deriv * (1 + ‖ξ‖) ^ (-4 : ℝ) * (1 + ‖x - x₀‖) ^ (-3 : ℝ)
  have hbound_deriv : ∀ p ≤ N_dec, ∀ t : EuclideanSpace ℝ (Fin 2),
      ‖iteratedFDeriv ℝ p g_atom t‖ ≤ bound_xξ := by
    intro p hp t
    by_cases htB : t ∈ B_rect
    · have ht_dist : ‖t - x₀‖ < r / 4 := by
        simpa [B_rect, Metric.mem_ball, dist_eq_norm] using htB
      have htx_ge : r / 4 ≤ ‖t - x‖ := by
        have htri : ‖x - x₀‖ ≤ ‖x - t‖ + ‖t - x₀‖ := by
          calc ‖x - x₀‖ = ‖(x - t) + (t - x₀)‖ := by abel_nf
            _ ≤ ‖x - t‖ + ‖t - x₀‖ := norm_add_le _ _
        rw [norm_sub_rev x t] at htri
        linarith
      have hxx0_le : ‖x - x₀‖ ≤ 2 * ‖t - x‖ := by
        have htri : ‖x - x₀‖ ≤ ‖x - t‖ + ‖t - x₀‖ := by
          calc ‖x - x₀‖ = ‖(x - t) + (t - x₀)‖ := by abel_nf
            _ ≤ ‖x - t‖ + ‖t - x₀‖ := norm_add_le _ _
        rw [norm_sub_rev x t] at htri
        linarith
      let u : EuclideanSpace ℝ (Fin 2) := coordMulCLM2 ξ (t - x)
      have hsum_tx : ‖t - x‖ ≤ ∑ i : Fin 2, |t i - x i| := by
        have hsq : ‖t - x‖ ^ 2 ≤ (∑ i : Fin 2, |t i - x i|) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, sq, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ ↦ abs_nonneg (t j - x j)) (Finset.mem_univ i))
            (abs_nonneg _)
        exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).1 hsq
      have hu_sum : c_sep * ‖ξ‖ * ‖t - x‖ ≤ 2 * ‖u‖ := by
        calc c_sep * ‖ξ‖ * ‖t - x‖
            ≤ c_sep * ‖ξ‖ * ∑ i : Fin 2, |t i - x i| := by gcongr
          _ = ∑ i : Fin 2, (c_sep * ‖ξ‖) * |t i - x i| := Finset.mul_sum _ _ _
          _ ≤ ∑ i : Fin 2, |ξ i| * |t i - x i| := by
                gcongr with i
                exact hsep ξ hξ_cone i
          _ = ∑ i : Fin 2, ‖u i‖ := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                dsimp only [u]
                rw [coordMulCLM2_apply, PiLp.sub_apply, Real.norm_eq_abs, abs_mul]
          _ ≤ ∑ _i : Fin 2, ‖u‖ := by
                gcongr with i
                exact PiLp.norm_apply_le u i
          _ = 2 * ‖u‖ := by simp
      have hu_xi : α * (1 + ‖ξ‖) ≤ 1 + ‖u‖ := by
        have h1 : c_sep * r / 4 * ‖ξ‖ ≤ 2 * ‖u‖ := by
          calc c_sep * r / 4 * ‖ξ‖ = c_sep * ‖ξ‖ * (r / 4) := by ring
            _ ≤ c_sep * ‖ξ‖ * ‖t - x‖ := by gcongr
            _ ≤ 2 * ‖u‖ := hu_sum
        have h2 : (c_sep * r / 16) * (1 + ‖ξ‖) ≤ ‖u‖ := by
          have : 1 + ‖ξ‖ ≤ 2 * ‖ξ‖ := by linarith
          have h3 : (c_sep * r / 16) * (1 + ‖ξ‖) ≤ (c_sep * r / 16) * (2 * ‖ξ‖) := by gcongr
          linarith
        have hα1 : α ≤ c_sep * r / 16 := (min_le_right _ _).trans (min_le_left _ _)
        calc α * (1 + ‖ξ‖) ≤ (c_sep * r / 16) * (1 + ‖ξ‖) := by gcongr
          _ ≤ ‖u‖ := h2
          _ ≤ 1 + ‖u‖ := by linarith [norm_nonneg u]
      have hu_xx0 : α * (1 + ‖x - x₀‖) ≤ 1 + ‖u‖ := by
        have h1 : c_sep * ‖t - x‖ ≤ 2 * ‖u‖ := by
          have hle_xi : c_sep * ‖t - x‖ ≤ c_sep * ‖ξ‖ * ‖t - x‖ := by
            calc c_sep * ‖t - x‖ = (c_sep * 1) * ‖t - x‖ := by ring
              _ ≤ (c_sep * ‖ξ‖) * ‖t - x‖ := by gcongr
          exact hle_xi.trans hu_sum
        have h2 : (c_sep / 4) * ‖x - x₀‖ ≤ ‖u‖ := by
          have h3 : c_sep * ‖x - x₀‖ ≤ c_sep * (2 * ‖t - x‖) := by gcongr
          linarith
        have hα2 : α ≤ c_sep / 4 := (min_le_right _ _).trans (min_le_right _ _)
        have hα_le1 : α ≤ 1 := min_le_left _ _
        have h3 : α * ‖x - x₀‖ ≤ ‖u‖ :=
          (mul_le_mul_of_nonneg_right hα2 (norm_nonneg _)).trans h2
        linarith
      have hpow_u : α ^ K_dec * ((1 + ‖ξ‖) ^ (N_dec + 6) * (1 + ‖x - x₀‖) ^ 3) ≤
          (1 + ‖u‖) ^ K_dec := by
        have hK : K_dec = (N_dec + 6) + 3 := rfl
        rw [hK, pow_add α, pow_add (1 + ‖u‖), mul_mul_mul_comm, ← mul_pow, ← mul_pow]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hu_xi _)
          (pow_le_pow_left₀ (by positivity) hu_xx0 _) (by positivity) (by positivity)
      have hψ_x_deriv : ∀ q ≤ N_dec,
          ‖iteratedFDeriv ℝ q ψ_x t‖ ≤
            M_ψ * (α⁻¹) ^ K_dec * (1 + ‖ξ‖) ^ (-4 : ℝ) * (1 + ‖x - x₀‖) ^ (-3 : ℝ) := by
        intro q hq
        have hsmul : ψ_x = fun z ↦
            (((|∏ i : Fin 2, ξ i| : ℝ) : ℂ) • (ψ ∘ coordMulCLM2 ξ)) (z - x) := by
          ext z; simp [ψ_x, smul_eq_mul]
        have hcd_comp : ContDiff ℝ (N_dec : ℕ∞ω) (ψ ∘ coordMulCLM2 ξ) :=
          ((ψ.smooth (N_dec : ℕ∞) : ContDiff ℝ (N_dec : ℕ∞ω) ψ)).comp (coordMulCLM2 ξ).contDiff
        have hnorm_smul : ‖iteratedFDeriv ℝ q ψ_x t‖ =
            |∏ i : Fin 2, ξ i| * ‖iteratedFDeriv ℝ q (ψ ∘ coordMulCLM2 ξ) (t - x)‖ := by
          rw [hsmul, iteratedFDeriv_comp_sub]
          have hsm := iteratedFDeriv_const_smul_apply (𝕜 := ℝ)
            (a := ((|∏ i : Fin 2, ξ i| : ℝ) : ℂ))
            ((hcd_comp.contDiffAt (x := t - x)).of_le (by exact_mod_cast hq))
          rw [hsm, norm_smul, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _)]
        rw [hnorm_smul]
        have hcomp_le := (coordMulCLM2 ξ).norm_iteratedFDeriv_comp_right_le
          (ψ.smooth (N_dec : ℕ∞) : ContDiff ℝ (N_dec : ℕ∞ω) ψ) (t - x) (i := q)
          (by exact_mod_cast hq : (q : ℕ∞ω) ≤ (N_dec : ℕ∞ω))
        have hprod_xi : |∏ i : Fin 2, ξ i| ≤ (1 + ‖ξ‖) ^ 2 := by
          rw [Finset.abs_prod]
          calc ∏ i : Fin 2, |ξ i| ≤ ∏ _i : Fin 2, (1 + ‖ξ‖) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
                  have := PiLp.norm_apply_le ξ i
                  rw [Real.norm_eq_abs] at this
                  linarith
            _ = (1 + ‖ξ‖) ^ 2 := by simp
        have hclm_pow : ‖coordMulCLM2 ξ‖ ^ q ≤ (1 + ‖ξ‖) ^ N_dec := by
          calc ‖coordMulCLM2 ξ‖ ^ q ≤ ‖ξ‖ ^ q :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_coordMulCLM2_le ξ) q
            _ ≤ (1 + ‖ξ‖) ^ q := pow_le_pow_left₀ (norm_nonneg _) (by linarith) q
            _ ≤ (1 + ‖ξ‖) ^ N_dec := pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) hq
        have hBψ_M : Bψ_fn q ≤ M_ψ :=
          Finset.single_le_sum (fun k _ ↦ hBψ_nn k)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hq))
        have hψ_u_le : ‖iteratedFDeriv ℝ q ψ u‖ ≤
            M_ψ * (α⁻¹) ^ K_dec * ((1 + ‖ξ‖) ^ (N_dec + 6))⁻¹ *
              ((1 + ‖x - x₀‖) ^ 3)⁻¹ := by
          have hpos_den : 0 < α ^ K_dec * ((1 + ‖ξ‖) ^ (N_dec + 6) * (1 + ‖x - x₀‖) ^ 3) := by
            positivity
          have hstep : (α ^ K_dec * ((1 + ‖ξ‖) ^ (N_dec + 6) * (1 + ‖x - x₀‖) ^ 3)) *
              ‖iteratedFDeriv ℝ q ψ u‖ ≤ M_ψ :=
            ((mul_le_mul_of_nonneg_right hpow_u (norm_nonneg _)).trans (hBψ_le q u)).trans hBψ_M
          rw [inv_pow]
          calc ‖iteratedFDeriv ℝ q ψ u‖
              = (α ^ K_dec * ((1 + ‖ξ‖) ^ (N_dec + 6) * (1 + ‖x - x₀‖) ^ 3))⁻¹ *
                  ((α ^ K_dec * ((1 + ‖ξ‖) ^ (N_dec + 6) * (1 + ‖x - x₀‖) ^ 3)) *
                    ‖iteratedFDeriv ℝ q ψ u‖) := by
                rw [inv_mul_cancel_left₀ hpos_den.ne']
            _ ≤ (α ^ K_dec * ((1 + ‖ξ‖) ^ (N_dec + 6) * (1 + ‖x - x₀‖) ^ 3))⁻¹ * M_ψ := by
                gcongr
            _ = M_ψ * (α ^ K_dec)⁻¹ * ((1 + ‖ξ‖) ^ (N_dec + 6))⁻¹ *
                  ((1 + ‖x - x₀‖) ^ 3)⁻¹ := by simp only [mul_inv_rev]; ring
        have hxi_cancel : (1 + ‖ξ‖) ^ 2 * (1 + ‖ξ‖) ^ N_dec *
            ((1 + ‖ξ‖) ^ (N_dec + 6))⁻¹ = (1 + ‖ξ‖) ^ (-4 : ℝ) := by
          have h1 : (1 + ‖ξ‖) ^ (N_dec + 6) =
              ((1 + ‖ξ‖) ^ 2 * (1 + ‖ξ‖) ^ N_dec) * (1 + ‖ξ‖) ^ 4 := by ring
          have hne1 : (1 + ‖ξ‖) ^ 2 * (1 + ‖ξ‖) ^ N_dec ≠ 0 := by positivity
          rw [h1, mul_inv_rev, mul_comm (((1 + ‖ξ‖) ^ 4)⁻¹), ← mul_assoc,
            mul_inv_cancel₀ hne1, one_mul, Real.rpow_neg (by positivity)]
          norm_num
        have hxx_inv : ((1 + ‖x - x₀‖) ^ 3)⁻¹ = (1 + ‖x - x₀‖) ^ (-3 : ℝ) := by
          rw [Real.rpow_neg (by positivity)]
          norm_num
        calc |∏ i : Fin 2, ξ i| * ‖iteratedFDeriv ℝ q (ψ ∘ coordMulCLM2 ξ) (t - x)‖
            ≤ (1 + ‖ξ‖) ^ 2 * (‖iteratedFDeriv ℝ q ψ u‖ * ‖coordMulCLM2 ξ‖ ^ q) := by
                gcongr
          _ ≤ (1 + ‖ξ‖) ^ 2 * ((M_ψ * (α⁻¹) ^ K_dec * ((1 + ‖ξ‖) ^ (N_dec + 6))⁻¹ *
                ((1 + ‖x - x₀‖) ^ 3)⁻¹) * (1 + ‖ξ‖) ^ N_dec) := by gcongr
          _ = M_ψ * (α⁻¹) ^ K_dec *
                ((1 + ‖ξ‖) ^ 2 * (1 + ‖ξ‖) ^ N_dec * ((1 + ‖ξ‖) ^ (N_dec + 6))⁻¹) *
                ((1 + ‖x - x₀‖) ^ 3)⁻¹ := by ring
          _ = M_ψ * (α⁻¹) ^ K_dec * (1 + ‖ξ‖) ^ (-4 : ℝ) * (1 + ‖x - x₀‖) ^ (-3 : ℝ) := by
                rw [hxi_cancel, hxx_inv]
      have hleib := norm_iteratedFDeriv_mul_le
        (hχ_cd.of_le (by exact_mod_cast le_top)) hψ_x_cd t
        (by exact_mod_cast hp : (p : ℕ∞ω) ≤ (N_dec : ℕ∞ω))
      refine hleib.trans ?_
      let factor_xξ : ℝ :=
        M_ψ * (α⁻¹) ^ K_dec * (1 + ‖ξ‖) ^ (-4 : ℝ) * (1 + ‖x - x₀‖) ^ (-3 : ℝ)
      have hfac_nn : 0 ≤ factor_xξ := by dsimp only [factor_xξ]; positivity
      have hsum_le : ∑ j ∈ Finset.range (p + 1),
          (p.choose j : ℝ) * ‖iteratedFDeriv ℝ j χ_C t‖ *
            ‖iteratedFDeriv ℝ (p - j) ψ_x t‖ ≤
          ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * M_χ * factor_xξ := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjp : j ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hjN : j ≤ N_dec := hjp.trans hp
        have hχ_j : ‖iteratedFDeriv ℝ j χ_C t‖ ≤ M_χ :=
          (hBχ_le j t).trans (Finset.single_le_sum (fun k _ ↦ hBχ_nn k)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hjN)))
        have hψ_pj : ‖iteratedFDeriv ℝ (p - j) ψ_x t‖ ≤ factor_xξ :=
          hψ_x_deriv (p - j) ((Nat.sub_le p j).trans hp)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hχ_j (Nat.cast_nonneg _))
          hψ_pj (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMχ_nn)
      have hchoose_sum : ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) = (2 : ℝ) ^ p := by
        exact_mod_cast Nat.sum_range_choose p
      have h2p : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ N_dec :=
        pow_le_pow_right₀ one_le_two hp
      calc ∑ j ∈ Finset.range (p + 1),
            (p.choose j : ℝ) * ‖iteratedFDeriv ℝ j χ_C t‖ *
              ‖iteratedFDeriv ℝ (p - j) ψ_x t‖
          ≤ ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * M_χ * factor_xξ := hsum_le
        _ = (∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ)) * (M_χ * factor_xξ) := by
              simp_rw [mul_assoc, ← Finset.sum_mul]
        _ = (2 : ℝ) ^ p * (M_χ * factor_xξ) := by rw [hchoose_sum]
        _ ≤ (2 : ℝ) ^ N_dec * (M_χ * factor_xξ) := by gcongr
        _ = bound_xξ := by dsimp only [bound_xξ, C_deriv, factor_xξ]; ring
    · have hzero_d : iteratedFDeriv ℝ p g_atom t = 0 :=
        Function.notMem_support.1 fun hmem ↦
          htB (hg_tsupp (support_iteratedFDeriv_subset p hmem))
      rw [hzero_d, norm_zero]
      dsimp only [bound_xξ, C_deriv]
      positivity
  have hf_decay := TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset
    (N := N_dec) (by exact_mod_cast hg_cd) hB_fin hg_tsupp hbound_deriv
    ((2 * Real.pi)⁻¹ • τ)
  have h2pi_gt1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have htau_le : 1 + ‖τ‖ ≤ (2 * Real.pi) * (1 + ‖(2 * Real.pi)⁻¹ • τ‖) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 Real.two_pi_pos.le)]
    have hmul : (2 * Real.pi) * ((2 * Real.pi)⁻¹ * ‖τ‖) = ‖τ‖ :=
      mul_inv_cancel_left₀ Real.two_pi_pos.ne' ‖τ‖
    linarith
  have hpow_tau : (1 + ‖τ‖) ^ N_dec ≤
      (2 * Real.pi) ^ N_dec * (1 + ‖(2 * Real.pi)⁻¹ • τ‖) ^ N_dec := by
    calc (1 + ‖τ‖) ^ N_dec
        ≤ ((2 * Real.pi) * (1 + ‖(2 * Real.pi)⁻¹ • τ‖)) ^ N_dec :=
          pow_le_pow_left₀ (by positivity) htau_le N_dec
      _ = (2 * Real.pi) ^ N_dec * (1 + ‖(2 * Real.pi)⁻¹ • τ‖) ^ N_dec := mul_pow _ _ _
  have hmul_fourier : (1 + ‖τ‖) ^ N_dec * ‖𝓕 g_atom ((2 * Real.pi)⁻¹ • τ)‖ ≤
      C_four * (1 + ‖ξ‖) ^ (-4 : ℝ) * (1 + ‖x - x₀‖) ^ (-3 : ℝ) := by
    calc (1 + ‖τ‖) ^ N_dec * ‖𝓕 g_atom ((2 * Real.pi)⁻¹ • τ)‖
        ≤ ((2 * Real.pi) ^ N_dec * (1 + ‖(2 * Real.pi)⁻¹ • τ‖) ^ N_dec) *
            ‖𝓕 g_atom ((2 * Real.pi)⁻¹ • τ)‖ := by gcongr
      _ = (2 * Real.pi) ^ N_dec *
            ((1 + ‖(2 * Real.pi)⁻¹ • τ‖) ^ N_dec * ‖𝓕 g_atom ((2 * Real.pi)⁻¹ • τ)‖) := by ring
      _ ≤ (2 * Real.pi) ^ N_dec * (2 ^ N_dec * (bound_xξ * volume.real B_rect)) := by gcongr
      _ = C_four * (1 + ‖ξ‖) ^ (-4 : ℝ) * (1 + ‖x - x₀‖) ^ (-3 : ℝ) := by
            dsimp only [C_four, bound_xξ]; ring
  have hpos_t : 0 < (1 + ‖τ‖) ^ N_dec := by positivity
  have htau_inv : ((1 + ‖τ‖) ^ N_dec)⁻¹ = (1 + ‖τ‖) ^ (-(N_dec : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  calc ‖𝓕 g_atom ((2 * Real.pi)⁻¹ • τ)‖
      = ((1 + ‖τ‖) ^ N_dec)⁻¹ * ((1 + ‖τ‖) ^ N_dec * ‖𝓕 g_atom ((2 * Real.pi)⁻¹ • τ)‖) := by
          rw [inv_mul_cancel_left₀ hpos_t.ne']
    _ ≤ ((1 + ‖τ‖) ^ N_dec)⁻¹ *
          (C_four * (1 + ‖ξ‖) ^ (-4 : ℝ) * (1 + ‖x - x₀‖) ^ (-3 : ℝ)) := by gcongr
    _ = C_four * (1 + ‖τ‖) ^ (-(N_dec : ℝ)) *
          (1 + ‖ξ‖) ^ (-4 : ℝ) * (1 + ‖x - x₀‖) ^ (-3 : ℝ) := by
          rw [htau_inv]; ring

/-- **Off-ball smooth-cutoff rapid decay of Calderón synthesis (`CA_Lee_Moritoh.tex:384–387`).**
If `h` is Calderón-integrable on `ℝ² × (ℝ \ {0})²`, vanishes whenever `x ∈ ball x₀ (r / 2)` or
`ξ ∉ waveletCone ξ₀ \ closedBall 0 1` (`r > 0`, `ξ₀ ∈ (ℝ_{>0})²`), and `χ` is a smooth test
function supported inside `ball x₀ (r / 4)`, then
`‖angularFourierEuclidean (χ * calderonSynth hψ hh) τ‖^2 * (1 + ‖τ‖^2)^s` is integrable on `ℝ²`
for every `s : ℝ`. -/
theorem integrable_weighted_angularFourierEuclidean_mul_calderonSynth_off_ball
    {ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    {h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hh : IsCalderonIntegrable h)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ∀ i : Fin 2, 0 < ξ₀ i)
    (h_ball : ∀ x ∈ Metric.ball x₀ (r / 2), ∀ ξ : EuclideanSpace ℝ (Fin 2), h x ξ = 0)
    (h_high : ∀ x : EuclideanSpace ℝ (Fin 2),
      ∀ ξ ∉ waveletCone ξ₀ \ Metric.closedBall 0 1, h x ξ = 0)
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ))
    (hχ_supp : tsupport (χ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ Metric.ball x₀ (r / 4))
    (s : ℝ) :
    Integrable (fun τ : EuclideanSpace ℝ (Fin 2) ↦
      ‖MeasureTheory.angularFourierEuclidean (fun t ↦ (χ t : ℂ) * calderonSynth hψ hh t) τ‖ ^ 2 *
        (1 + ‖τ‖ ^ 2) ^ s) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | ∀ i : Fin 2, ξ i ≠ 0}
  have hS_meas : MeasurableSet S := nonZeroSet_measurable3
  let Γ_high : Set (EuclideanSpace ℝ (Fin 2)) := waveletCone ξ₀ \ Metric.closedBall 0 1
  have hΓ_high_meas : MeasurableSet Γ_high :=
    (isOpen_waveletCone ξ₀).measurableSet.diff Metric.isClosed_closedBall.measurableSet
  obtain ⟨c_sep, hc_sep, hsep⟩ := exists_coord_abs_ge_on_waveletCone hξ₀
  obtain ⟨M_s, hMs⟩ := exists_nat_ge s
  let N_dec : ℕ := M_s + 3
  let χ_C : EuclideanSpace ℝ (Fin 2) → ℂ := fun t ↦ (χ t : ℂ)
  have hχ_cd : ContDiff ℝ (∞ : ℕ∞ω) χ_C := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hχ_comp : HasCompactSupport χ_C := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨C_four, hC_four_nn, h_atom_decay⟩ :=
    norm_angularFourierEuclidean_testFunction_mul_waveletAtom_le ψ x₀ hr hξ₀ χ hχ_supp N_dec
  -- Step 2: Pointwise bound on `‖angularFourierEuclidean (χ * calderonSynth hψ hh) τ‖`.
  have hCψ_pos : 0 < admissibilityConst ψ := hψ.admissibilityConst_pos
  have hm_prod : Measurable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ |∏ i : Fin 2, ξ i|⁻¹) :=
    (by fun_prop : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ∏ i : Fin 2, ξ i).abs.measurable.inv
  -- Auxiliary integrals `I_x`, `I_ξ`, and `E_h`.
  have hint_wx2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖x - x₀‖) ^ (-6 : ℝ)) := by
    have h0 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖z‖) ^ (-6 : ℝ)) :=
      integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
    exact h0.comp_sub_right x₀
  have hint_wxi2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖ξ‖) ^ (-8 : ℝ)) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
  let M_tot : ℝ := (admissibilityConst ψ)⁻¹ * C_four * (1 / 2 : ℝ) *
    ((∫ p in Set.univ ×ˢ S, ‖h p.1 p.2‖ ^ 2 * |∏ i : Fin 2, p.2 i|⁻¹) +
      (c_sep⁻¹) ^ 2 * (∫ x : EuclideanSpace ℝ (Fin 2), (1 + ‖x - x₀‖) ^ (-6 : ℝ)) *
        (∫ ξ : EuclideanSpace ℝ (Fin 2), (1 + ‖ξ‖) ^ (-8 : ℝ)))
  have hpt_tau : ∀ τ : EuclideanSpace ℝ (Fin 2),
      ‖MeasureTheory.angularFourierEuclidean (fun t ↦ (χ t : ℂ) * calderonSynth hψ hh t) τ‖ ≤
        M_tot * (1 + ‖τ‖) ^ (-(N_dec : ℝ)) := by
    intro τ
    rw [MeasureTheory.angularFourierEuclidean_testFunction_mul_eq_integral]
    have hcon_eta : (∫ η, MeasureTheory.angularFourierEuclidean χ_C (τ - η) *
        MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ
          (calderonSynth hψ hh) η) =
        ((admissibilityConst ψ : ℝ) : ℂ)⁻¹ *
          ∫ η, MeasureTheory.angularFourierEuclidean χ_C (τ - η) *
            ∫ ξ in S, calderonSliceFourier hh ξ η *
              MeasureTheory.angularFourierEuclidean ψ
                (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * η i) *
              ((|∏ i : Fin 2, ξ i|⁻¹ : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [unnormalizedFourierLp_calderonSynth_ae hψ hh] with η hη
      dsimp only [χ_C]
      rw [hη, calderonFreq_def]
      ring
    change ‖(2 * Real.pi)⁻¹ ^ 2 * ∫ η, MeasureTheory.angularFourierEuclidean χ_C (τ - η) *
      MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ
        (calderonSynth hψ hh) η‖ ≤ _
    rw [hcon_eta]
    let F_ηξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ := fun η ξ ↦
      MeasureTheory.angularFourierEuclidean χ_C (τ - η) *
        (calderonSliceFourier hh ξ η *
          MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * η i) *
          ((|∏ i : Fin 2, ξ i|⁻¹ : ℝ) : ℂ))
    have hχ_schwartz : ∃ Φ_χ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ),
        ∀ ζ, MeasureTheory.angularFourierEuclidean χ_C ζ = Φ_χ ζ := by
      let χ_S : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := hχ_comp.toSchwartzMap hχ_cd
      refine ⟨SchwartzMap.unnormalizedFourierCLE (EuclideanSpace ℝ (Fin 2)) ℂ χ_S, fun ζ ↦ ?_⟩
      rw [MeasureTheory.angularFourierEuclidean_schwartz_eq]
      rfl
    obtain ⟨Φ_χ, hΦ_χ_eq⟩ := hχ_schwartz
    have hF_meas : Measurable (Function.uncurry F_ηξ) := by
      have h1 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          MeasureTheory.angularFourierEuclidean χ_C (τ - p.1) := by
        have heq : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            MeasureTheory.angularFourierEuclidean χ_C (τ - p.1)) =
            fun p ↦ Φ_χ (τ - p.1) := by
          ext p; exact hΦ_χ_eq _
        rw [heq]
        exact Φ_χ.continuous.measurable.comp (measurable_const.sub measurable_fst)
      have h2 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          calderonSliceFourier hh p.2 p.1 :=
        (measurable_calderonSliceFourier hh).comp measurable_swap
      have h3 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin 2 ↦ (p.2 i)⁻¹ * p.1 i) :=
        (continuous_angularFourierEuclidean_schwartz3 ψ).measurable.comp
          (measurable_coordDiv_prod3.comp measurable_swap)
      have h4 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ((|∏ i : Fin 2, p.2 i|⁻¹ : ℝ) : ℂ) :=
        Complex.continuous_ofReal.measurable.comp (hm_prod.comp measurable_snd)
      exact h1.mul ((h2.mul h3).mul h4)
    have hF_int : Integrable (Function.uncurry F_ηξ) (volume.prod (volume.restrict S)) := by
      refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm, lintegral_prod _ hF_meas.norm.ennreal_ofReal.aemeasurable]
      have hslice_eta : ∀ᵐ η : EuclideanSpace ℝ (Fin 2),
          (∫⁻ ξ in S, ENNReal.ofReal ‖F_ηξ η ξ‖) ≤
            ENNReal.ofReal ((admissibilityConst ψ / 2) * ‖Φ_χ (τ - η)‖ ^ 2) +
              ENNReal.ofReal (1 / 2 : ℝ) *
                ∫⁻ ξ in S, ENNReal.ofReal
                  (‖calderonSliceFourier hh ξ η‖ ^ 2 * |∏ i : Fin 2, ξ i|⁻¹) := by
        filter_upwards [nonZeroSet_ae3] with η hη
        have hpt_amgm : ∀ ξ : EuclideanSpace ℝ (Fin 2),
            ENNReal.ofReal ‖F_ηξ η ξ‖ ≤
              ENNReal.ofReal ((1 / 2 : ℝ) * ‖Φ_χ (τ - η)‖ ^ 2 *
                (‖MeasureTheory.angularFourierEuclidean ψ
                  (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * η i)‖ ^ 2 *
                  |∏ i : Fin 2, ξ i|⁻¹)) +
                ENNReal.ofReal (1 / 2 : ℝ) *
                  ENNReal.ofReal (‖calderonSliceFourier hh ξ η‖ ^ 2 * |∏ i : Fin 2, ξ i|⁻¹) := by
          intro ξ
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [F_ηξ]
          rw [hΦ_χ_eq (τ - η), norm_mul, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          have h2ab := two_mul_le_add_sq
            (‖Φ_χ (τ - η)‖ *
              ‖MeasureTheory.angularFourierEuclidean ψ
                (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * η i)‖)
            ‖calderonSliceFourier hh ξ η‖
          have hw_nn : 0 ≤ |∏ i : Fin 2, ξ i|⁻¹ := by positivity
          nlinarith
        refine (lintegral_mono hpt_amgm).trans ?_
        have hm1 : Measurable fun ξ : EuclideanSpace ℝ (Fin 2) ↦
            ENNReal.ofReal ((1 / 2 : ℝ) * ‖Φ_χ (τ - η)‖ ^ 2 *
              (‖MeasureTheory.angularFourierEuclidean ψ
                (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * η i)‖ ^ 2 *
                |∏ i : Fin 2, ξ i|⁻¹)) :=
          (measurable_const.mul ((((continuous_angularFourierEuclidean_schwartz3 ψ).measurable.comp
            (measurable_coordDiv_prod3.comp
              (measurable_id.prodMk measurable_const))).norm.pow_const 2).mul
            hm_prod)).ennreal_ofReal
        have hm2 : Measurable fun ξ : EuclideanSpace ℝ (Fin 2) ↦
            ENNReal.ofReal (‖calderonSliceFourier hh ξ η‖ ^ 2 * |∏ i : Fin 2, ξ i|⁻¹) :=
          ((((measurable_calderonSliceFourier hh).comp
            (measurable_id.prodMk measurable_const)).norm.pow_const 2).mul hm_prod).ennreal_ofReal
        rw [lintegral_add_left hm1, lintegral_const_mul _ hm2]
        have hint_w := (integrableOn_coordDiv_angularFourierEuclidean_wavelet hψ η hη).const_mul
          ((1 / 2 : ℝ) * ‖Φ_χ (τ - η)‖ ^ 2)
        have hval1 : (∫⁻ ξ in S, ENNReal.ofReal ((1 / 2 : ℝ) * ‖Φ_χ (τ - η)‖ ^ 2 *
            (‖MeasureTheory.angularFourierEuclidean ψ
              (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * η i)‖ ^ 2 *
              |∏ i : Fin 2, ξ i|⁻¹))) =
            ENNReal.ofReal ((admissibilityConst ψ / 2) * ‖Φ_χ (τ - η)‖ ^ 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_w (.of_forall fun _ ↦ by positivity),
            integral_const_mul, integral_coordDiv_angularFourierEuclidean_wavelet hψ η hη]
          congr 1; ring
        rw [hval1]
      refine (lintegral_mono_ae hslice_eta).trans_lt ?_
      have hm_phi : Measurable fun η : EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal ((admissibilityConst ψ / 2) * ‖Φ_χ (τ - η)‖ ^ 2) :=
        (measurable_const.mul
          ((Φ_χ.continuous.measurable.comp
            (measurable_const.sub measurable_id)).norm.pow_const 2)).ennreal_ofReal
      rw [lintegral_add_left hm_phi]
      refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
      · have hint_phi : Integrable fun η : EuclideanSpace ℝ (Fin 2) ↦
            (admissibilityConst ψ / 2) * ‖Φ_χ (τ - η)‖ ^ 2 := by
          have h0 : Integrable fun ζ : EuclideanSpace ℝ (Fin 2) ↦ ‖Φ_χ ζ‖ ^ 2 :=
            (Φ_χ.memLp 2).integrable_norm_pow two_ne_zero
          have htr : Integrable fun η : EuclideanSpace ℝ (Fin 2) ↦ ‖Φ_χ (τ - η)‖ ^ 2 :=
            ((Measure.measurePreserving_sub_left volume τ).integrable_comp_emb
              (Homeomorph.subLeft τ).measurableEmbedding).2 h0
          exact htr.const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint_phi (.of_forall fun _ ↦ by positivity)]
        exact ENNReal.ofReal_lt_top
      · have hm_j : Measurable
            (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              ENNReal.ofReal (‖calderonSliceFourier hh q.2 q.1‖ ^ 2 * |∏ i : Fin 2, q.2 i|⁻¹)) :=
          ((((measurable_calderonSliceFourier hh).comp measurable_swap).norm.pow_const 2).mul
            (hm_prod.comp measurable_snd)).ennreal_ofReal
        rw [lintegral_const_mul _ hm_j.lintegral_prod_right',
          ← lintegral_prod _ hm_j.aemeasurable, lintegral_prod_symm _ hm_j.aemeasurable]
        have hpl : ∀ᵐ ξ ∂volume.restrict S,
            (∫⁻ η, ENNReal.ofReal (‖calderonSliceFourier hh ξ η‖ ^ 2 * |∏ i : Fin 2, ξ i|⁻¹)) =
            ENNReal.ofReal ((2 * Real.pi) ^ 2) *
              ∫⁻ x, ENNReal.ofReal (‖h x ξ‖ ^ 2 * |∏ i : Fin 2, ξ i|⁻¹) := by
          filter_upwards [ae_restrict_mem hS_meas, calderonSliceFourier_ae_eq hh] with ξ hξ h_ae
          have hfa_i : Integrable
              (fun η ↦ ‖calderonSliceFourier hh ξ η‖ ^ 2 * |∏ i : Fin 2, ξ i|⁻¹) := by
            refine (((Lp.memLp (MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ
              (calderonSliceLp hh hξ))).integrable_norm_pow two_ne_zero).mul_const
              (|∏ i : Fin 2, ξ i|⁻¹)).congr ?_
            filter_upwards [h_ae hξ] with η hη
            rw [hη]
          have hx_i := ((hh.2.1 ξ hξ).integrable_norm_pow two_ne_zero).mul_const
            (|∏ i : Fin 2, ξ i|⁻¹)
          have hpl_eq : (∫ η, ‖calderonSliceFourier hh ξ η‖ ^ 2) =
              (2 * Real.pi) ^ 2 * ∫ x, ‖h x ξ‖ ^ 2 := by
            have hl : (∫ η, ‖calderonSliceFourier hh ξ η‖ ^ 2) =
                ∫ η, ‖MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ
                  (calderonSliceLp hh hξ) η‖ ^ 2 := by
              refine integral_congr_ae ?_
              filter_upwards [h_ae hξ] with η hη
              rw [hη]
            have hr : (∫ x, ‖(calderonSliceLp hh hξ : EuclideanSpace ℝ (Fin 2) → ℂ) x‖ ^ 2) =
                ∫ x, ‖h x ξ‖ ^ 2 := by
              refine integral_congr_ae ?_
              filter_upwards [(hh.2.1 ξ hξ).coeFn_toLp] with x hx
              rw [calderonSliceLp_def, hx]
            rw [hl, MeasureTheory.integral_norm_sq_unnormalizedFourierLp,
              finrank_euclideanSpace_fin, hr]
          rw [← ofReal_integral_eq_lintegral_ofReal hfa_i (.of_forall fun _ ↦ by positivity),
            ← ofReal_integral_eq_lintegral_ofReal hx_i (.of_forall fun _ ↦ by positivity),
            integral_mul_const, integral_mul_const, hpl_eq, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        rw [lintegral_congr_ae hpl]
        have hprod_eq :
            (volume : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).restrict
              (Set.univ ×ˢ S) =
            (volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume.restrict S) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        have hae_m : AEMeasurable
            (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              ENNReal.ofReal (‖h p.1 p.2‖ ^ 2 * |∏ i : Fin 2, p.2 i|⁻¹))
            ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume.restrict S)) := by
          rw [← hprod_eq]
          exact hh.2.2.1.aemeasurable.ennreal_ofReal
        rw [lintegral_const_mul'' _ hae_m.lintegral_prod_left',
          ← lintegral_prod_symm _ hae_m, ← hprod_eq]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ by positivity)).1 hh.2.2.2))
    have hpull_F : (∫ η, MeasureTheory.angularFourierEuclidean χ_C (τ - η) *
        ∫ ξ in S, calderonSliceFourier hh ξ η *
          MeasureTheory.angularFourierEuclidean ψ
            (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * η i) *
          ((|∏ i : Fin 2, ξ i|⁻¹ : ℝ) : ℂ)) =
        ∫ ξ in S, ∫ η, F_ηξ η ξ := by
      have h1 : (∫ η, MeasureTheory.angularFourierEuclidean χ_C (τ - η) *
          ∫ ξ in S, calderonSliceFourier hh ξ η *
            MeasureTheory.angularFourierEuclidean ψ
              (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * η i) *
            ((|∏ i : Fin 2, ξ i|⁻¹ : ℝ) : ℂ)) =
          ∫ η, ∫ ξ in S, F_ηξ η ξ := by
        refine integral_congr_ae (.of_forall fun η ↦ ?_)
        dsimp only [F_ηξ]
        rw [← integral_const_mul]
      rw [h1]
      exact integral_integral_swap hF_int
    rw [hpull_F]
    have hfactor_pi : ((2 * Real.pi : ℂ)⁻¹ ^ 2) *
        (((admissibilityConst ψ : ℝ) : ℂ)⁻¹ * ∫ ξ in S, ∫ η, F_ηξ η ξ) =
        ((admissibilityConst ψ : ℝ) : ℂ)⁻¹ *
          ∫ ξ in S, ((2 * Real.pi : ℂ)⁻¹ ^ 2) * ∫ η, F_ηξ η ξ := by
      rw [← mul_assoc, mul_comm ((2 * Real.pi : ℂ)⁻¹ ^ 2), mul_assoc, ← integral_const_mul]
    push_cast
    rw [hfactor_pi, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hCψ_pos.le]
    have hinner_bound_ae : ∀ᵐ ξ ∂volume.restrict S,
        ‖((2 * Real.pi : ℂ)⁻¹ ^ 2) * ∫ η, F_ηξ η ξ‖ ≤
          Γ_high.indicator (fun ξ ↦
            C_four * (1 + ‖τ‖) ^ (-(N_dec : ℝ)) * (1 / 2 : ℝ) *
              ((∫ x, ‖h x ξ‖ ^ 2 * |∏ i : Fin 2, ξ i|⁻¹) +
                (c_sep⁻¹) ^ 2 * (∫ x : EuclideanSpace ℝ (Fin 2), (1 + ‖x - x₀‖) ^ (-6 : ℝ)) *
                  (1 + ‖ξ‖) ^ (-8 : ℝ))) ξ := by
      filter_upwards [ae_restrict_mem hS_meas, calderonSliceFourier_ae_eq hh] with ξ hξS h_ae
      by_cases hξ_high : ξ ∈ Γ_high
      · rw [Set.indicator_of_mem hξ_high]
        have hcon_in : (∫ η, F_ηξ η ξ) =
            (∫ η, MeasureTheory.angularFourierEuclidean χ_C (τ - η) *
              MeasureTheory.unnormalizedFourierLp (EuclideanSpace ℝ (Fin 2)) ℂ
                (calderonSliceLp hh hξS) η *
              MeasureTheory.angularFourierEuclidean ψ
                (WithLp.toLp 2 fun i : Fin 2 ↦ (ξ i)⁻¹ * η i)) *
            ((|∏ i : Fin 2, ξ i|⁻¹ : ℝ) : ℂ) := by
          rw [← integral_mul_const]
          refine integral_congr_ae ?_
          filter_upwards [h_ae hξS] with η hη
          dsimp only [F_ηξ]
          rw [hη]
          ring
        rw [hcon_in, ← mul_assoc,
          integral_testFunction_mul_unnormalizedFourierLp_wavelet ψ χ
            (calderonSliceLp hh hξS) τ hξS]
        have hcon_x : (∫ x, (calderonSliceLp hh hξS : EuclideanSpace ℝ (Fin 2) → ℂ) x *
            MeasureTheory.angularFourierEuclidean
              (fun t ↦ (χ t : ℂ) * ((|∏ i : Fin 2, ξ i| : ℝ) : ℂ) *
                ψ (WithLp.toLp 2 fun i : Fin 2 ↦ ξ i * (t i - x i))) τ) =
            ∫ x, h x ξ * MeasureTheory.angularFourierEuclidean
              (fun t ↦ (χ t : ℂ) * ((|∏ i : Fin 2, ξ i| : ℝ) : ℂ) *
                ψ (WithLp.toLp 2 fun i : Fin 2 ↦ ξ i * (t i - x i))) τ := by
          refine integral_congr_ae ?_
          filter_upwards [(hh.2.1 ξ hξS).coeFn_toLp] with x hx
          rw [calderonSliceLp_def, hx]
        rw [hcon_x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hx_sq_int : Integrable (fun x ↦ ‖h x ξ‖ ^ 2 * |∏ i : Fin 2, ξ i|⁻¹) :=
          ((hh.2.1 ξ hξS).integrable_norm_pow two_ne_zero).mul_const (|∏ i : Fin 2, ξ i|⁻¹)
        have hprod_inv_le : |∏ i : Fin 2, ξ i|⁻¹ ≤ (c_sep⁻¹) ^ 2 := by
          have hξ_gt1 : 1 < ‖ξ‖ := by
            have hnot : ξ ∉ Metric.closedBall 0 1 := hξ_high.2
            rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
            exact hnot
          have hc_le : c_sep ^ 2 ≤ |∏ i : Fin 2, ξ i| := by
            rw [Finset.abs_prod]
            calc c_sep ^ 2 = ∏ _i : Fin 2, c_sep := by simp
              _ ≤ ∏ i : Fin 2, |ξ i| :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ hc_sep.le) fun i _ ↦
                    (le_mul_of_one_le_right hc_sep.le hξ_gt1.le).trans (hsep ξ hξ_high.1 i)
          rw [inv_pow]
          exact inv_anti₀ (pow_pos hc_sep 2) hc_le
        let maj_x : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
          C_four * (1 + ‖τ‖) ^ (-(N_dec : ℝ)) * (1 / 2 : ℝ) *
            (‖h x ξ‖ ^ 2 * |∏ i : Fin 2, ξ i|⁻¹ +
              (c_sep⁻¹) ^ 2 * (1 + ‖x - x₀‖) ^ (-6 : ℝ) * (1 + ‖ξ‖) ^ (-8 : ℝ))
        have hmaj_x_int : Integrable maj_x :=
          (hx_sq_int.add ((hint_wx2.const_mul ((c_sep⁻¹) ^ 2)).mul_const
            ((1 + ‖ξ‖) ^ (-8 : ℝ)))).const_mul _
        have hpt_x : ∀ x : EuclideanSpace ℝ (Fin 2),
            ‖h x ξ * MeasureTheory.angularFourierEuclidean
                (fun t ↦ (χ t : ℂ) * ((|∏ i : Fin 2, ξ i| : ℝ) : ℂ) *
                  ψ (WithLp.toLp 2 fun i : Fin 2 ↦ ξ i * (t i - x i))) τ‖ *
              |∏ i : Fin 2, ξ i|⁻¹ ≤ maj_x x := by
          intro x
          by_cases hxb : x ∈ Metric.ball x₀ (r / 2)
          · rw [h_ball x hxb ξ, zero_mul, norm_zero, zero_mul]
            dsimp only [maj_x]
            positivity
          · have hatom := h_atom_decay x hxb ξ hξ_high τ
            have h2ab := two_mul_le_add_sq ‖h x ξ‖
              ((1 + ‖ξ‖) ^ (-4 : ℝ) * (1 + ‖x - x₀‖) ^ (-3 : ℝ))
            have hsq_b : ((1 + ‖ξ‖) ^ (-4 : ℝ) * (1 + ‖x - x₀‖) ^ (-3 : ℝ)) ^ 2 =
                (1 + ‖x - x₀‖) ^ (-6 : ℝ) * (1 + ‖ξ‖) ^ (-8 : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
                ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
              have e1 : (-4 : ℝ) * ((2 : ℕ) : ℝ) = -8 := by norm_num
              have e2 : (-3 : ℝ) * ((2 : ℕ) : ℝ) = -6 := by norm_num
              rw [e1, e2, mul_comm]
            have ham : ‖h x ξ‖ * ((1 + ‖ξ‖) ^ (-4 : ℝ) * (1 + ‖x - x₀‖) ^ (-3 : ℝ)) ≤
                (1 / 2 : ℝ) * (‖h x ξ‖ ^ 2 +
                  (1 + ‖x - x₀‖) ^ (-6 : ℝ) * (1 + ‖ξ‖) ^ (-8 : ℝ)) := by
              linarith
            rw [norm_mul]
            calc ‖h x ξ‖ * ‖MeasureTheory.angularFourierEuclidean _ τ‖ * |∏ i : Fin 2, ξ i|⁻¹
                ≤ ‖h x ξ‖ * (C_four * (1 + ‖τ‖) ^ (-(N_dec : ℝ)) *
                    (1 + ‖ξ‖) ^ (-4 : ℝ) * (1 + ‖x - x₀‖) ^ (-3 : ℝ)) *
                    |∏ i : Fin 2, ξ i|⁻¹ := by gcongr
              _ = C_four * (1 + ‖τ‖) ^ (-(N_dec : ℝ)) *
                    (‖h x ξ‖ * ((1 + ‖ξ‖) ^ (-4 : ℝ) * (1 + ‖x - x₀‖) ^ (-3 : ℝ))) *
                    |∏ i : Fin 2, ξ i|⁻¹ := by ring
              _ ≤ C_four * (1 + ‖τ‖) ^ (-(N_dec : ℝ)) *
                    ((1 / 2 : ℝ) * (‖h x ξ‖ ^ 2 +
                      (1 + ‖x - x₀‖) ^ (-6 : ℝ) * (1 + ‖ξ‖) ^ (-8 : ℝ))) *
                    |∏ i : Fin 2, ξ i|⁻¹ := by gcongr
              _ = C_four * (1 + ‖τ‖) ^ (-(N_dec : ℝ)) * (1 / 2 : ℝ) *
                    (‖h x ξ‖ ^ 2 * |∏ i : Fin 2, ξ i|⁻¹ +
                      |∏ i : Fin 2, ξ i|⁻¹ *
                        ((1 + ‖x - x₀‖) ^ (-6 : ℝ) * (1 + ‖ξ‖) ^ (-8 : ℝ))) := by ring
              _ ≤ maj_x x := by
                    dsimp only [maj_x]
                    have hm : |∏ i : Fin 2, ξ i|⁻¹ *
                        ((1 + ‖x - x₀‖) ^ (-6 : ℝ) * (1 + ‖ξ‖) ^ (-8 : ℝ)) ≤
                        (c_sep⁻¹) ^ 2 * (1 + ‖x - x₀‖) ^ (-6 : ℝ) * (1 + ‖ξ‖) ^ (-8 : ℝ) := by
                      have hnn : 0 ≤ (1 + ‖x - x₀‖) ^ (-6 : ℝ) * (1 + ‖ξ‖) ^ (-8 : ℝ) := by
                        positivity
                      calc |∏ i : Fin 2, ξ i|⁻¹ *
                            ((1 + ‖x - x₀‖) ^ (-6 : ℝ) * (1 + ‖ξ‖) ^ (-8 : ℝ))
                          ≤ (c_sep⁻¹) ^ 2 *
                              ((1 + ‖x - x₀‖) ^ (-6 : ℝ) * (1 + ‖ξ‖) ^ (-8 : ℝ)) :=
                            mul_le_mul_of_nonneg_right hprod_inv_le hnn
                        _ = (c_sep⁻¹) ^ 2 * (1 + ‖x - x₀‖) ^ (-6 : ℝ) * (1 + ‖ξ‖) ^ (-8 : ℝ) :=
                            (mul_assoc _ _ _).symm
                    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) (by positivity)
        calc ‖∫ x, h x ξ * MeasureTheory.angularFourierEuclidean _ τ‖ * |∏ i : Fin 2, ξ i|⁻¹
            ≤ (∫ x, ‖h x ξ * MeasureTheory.angularFourierEuclidean _ τ‖) *
                |∏ i : Fin 2, ξ i|⁻¹ := by
                gcongr; exact norm_integral_le_integral_norm _
          _ = ∫ x, ‖h x ξ * MeasureTheory.angularFourierEuclidean _ τ‖ *
                |∏ i : Fin 2, ξ i|⁻¹ :=
                (integral_mul_const _ _).symm
          _ ≤ ∫ x, maj_x x := by
                refine integral_mono ?_ hmaj_x_int hpt_x
                refine hmaj_x_int.mono' ?_ (.of_forall fun x ↦ by
                  rw [Real.norm_of_nonneg (by positivity)]
                  exact hpt_x x)
                have hc_jt : Continuous
                    (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
                      ((χ p.2 : ℂ) * ((|∏ i : Fin 2, ξ i| : ℝ) : ℂ) *
                        ψ (WithLp.toLp 2 fun i : Fin 2 ↦ ξ i * (p.2 i - p.1 i))) *
                      Complex.exp (-Complex.I * ⟪p.2, τ⟫_ℝ)) := by
                  refine ((((Complex.continuous_ofReal.comp χ.contDiff.continuous).comp
                    continuous_snd).mul continuous_const).mul ?_).mul ?_
                  · exact ψ.continuous.comp ((PiLp.continuous_toLp 2 _).comp
                      (continuous_pi fun i ↦ continuous_const.mul
                        (((PiLp.continuous_apply 2 _ i).comp continuous_snd).sub
                          ((PiLp.continuous_apply 2 _ i).comp continuous_fst))))
                  · fun_prop
                have hm_fa : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
                    MeasureTheory.angularFourierEuclidean
                      (fun t ↦ (χ t : ℂ) * ((|∏ i : Fin 2, ξ i| : ℝ) : ℂ) *
                        ψ (WithLp.toLp 2 fun i : Fin 2 ↦ ξ i * (t i - x i))) τ) := by
                  simpa only [MeasureTheory.angularFourierEuclidean_apply] using
                    (hc_jt.measurable.stronglyMeasurable.integral_prod_right'
                      (ν := volume) |>.measurable)
                exact (((hh.2.1 ξ hξS).aestronglyMeasurable.mul
                  hm_fa.aestronglyMeasurable).norm).mul_const (|∏ i : Fin 2, ξ i|⁻¹)
          _ = C_four * (1 + ‖τ‖) ^ (-(N_dec : ℝ)) * (1 / 2 : ℝ) *
                ((∫ x, ‖h x ξ‖ ^ 2 * |∏ i : Fin 2, ξ i|⁻¹) +
                  (c_sep⁻¹) ^ 2 * (∫ x : EuclideanSpace ℝ (Fin 2), (1 + ‖x - x₀‖) ^ (-6 : ℝ)) *
                    (1 + ‖ξ‖) ^ (-8 : ℝ)) := by
                dsimp only [maj_x]
                rw [integral_const_mul,
                  integral_add hx_sq_int
                    ((hint_wx2.const_mul ((c_sep⁻¹) ^ 2)).mul_const ((1 + ‖ξ‖) ^ (-8 : ℝ))),
                  integral_mul_const ((1 + ‖ξ‖) ^ (-8 : ℝ)),
                  integral_const_mul ((c_sep⁻¹) ^ 2)]
      · -- When `ξ ∉ Γ_high`, `h · ξ = 0` everywhere, so the inner integral vanishes.
        rw [Set.indicator_of_notMem hξ_high]
        have hsl0 : calderonSliceLp hh hξS = 0 := by
          apply Lp.ext
          filter_upwards [(hh.2.1 ξ hξS).coeFn_toLp, Lp.coeFn_zero ℂ 2 volume] with x hx hz
          rw [calderonSliceLp_def, hx, hz, Pi.zero_apply, h_high x ξ hξ_high]
        have hint0 : (∫ η, F_ηξ η ξ) = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [h_ae hξS, Lp.coeFn_zero ℂ 2 volume] with η hη hz
          dsimp only [F_ηξ]
          rw [hη, hsl0, map_zero, hz, Pi.zero_apply, zero_mul, zero_mul, mul_zero]
        rw [hint0, mul_zero, norm_zero]
    -- Integrate `hinner_bound_ae` over `ξ ∈ S`!
    let maj_ξ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      Γ_high.indicator (fun ξ ↦
        C_four * (1 + ‖τ‖) ^ (-(N_dec : ℝ)) * (1 / 2 : ℝ) *
          ((∫ x, ‖h x ξ‖ ^ 2 * |∏ i : Fin 2, ξ i|⁻¹) +
            (c_sep⁻¹) ^ 2 * (∫ x : EuclideanSpace ℝ (Fin 2), (1 + ‖x - x₀‖) ^ (-6 : ℝ)) *
              (1 + ‖ξ‖) ^ (-8 : ℝ)))
    have hprod_S :
        (volume : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).restrict
          (Set.univ ×ˢ S) =
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume.restrict S) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hh_prod_int : Integrable
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ‖h p.1 p.2‖ ^ 2 * |∏ i : Fin 2, p.2 i|⁻¹)
        ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume.restrict S)) := by
      rw [← hprod_S]
      exact hh.2.2
    have hh_xi_int : IntegrableOn
        (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ∫ x, ‖h x ξ‖ ^ 2 * |∏ i : Fin 2, ξ i|⁻¹) S :=
      hh_prod_int.integral_prod_right
    let full_ξ : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
      C_four * (1 + ‖τ‖) ^ (-(N_dec : ℝ)) * (1 / 2 : ℝ) *
        ((∫ x, ‖h x ξ‖ ^ 2 * |∏ i : Fin 2, ξ i|⁻¹) +
          (c_sep⁻¹) ^ 2 * (∫ x : EuclideanSpace ℝ (Fin 2), (1 + ‖x - x₀‖) ^ (-6 : ℝ)) *
            (1 + ‖ξ‖) ^ (-8 : ℝ))
    have hfull_int : IntegrableOn full_ξ S :=
      (hh_xi_int.add (hint_wxi2.integrableOn.const_mul _)).const_mul _
    have hmaj_ξ_int : IntegrableOn maj_ξ S := hfull_int.indicator hΓ_high_meas
    have hint_le := norm_integral_le_of_norm_le hmaj_ξ_int hinner_bound_ae
    have hmaj_ξ_le : (∫ ξ in S, maj_ξ ξ) ≤
        C_four * (1 + ‖τ‖) ^ (-(N_dec : ℝ)) * (1 / 2 : ℝ) *
          ((∫ p in Set.univ ×ˢ S, ‖h p.1 p.2‖ ^ 2 * |∏ i : Fin 2, p.2 i|⁻¹) +
            (c_sep⁻¹) ^ 2 * (∫ x : EuclideanSpace ℝ (Fin 2), (1 + ‖x - x₀‖) ^ (-6 : ℝ)) *
              (∫ ξ : EuclideanSpace ℝ (Fin 2), (1 + ‖ξ‖) ^ (-8 : ℝ))) := by
      have hle1 : (∫ ξ in S, maj_ξ ξ) ≤ ∫ ξ in S, full_ξ ξ := by
        refine integral_mono hmaj_ξ_int hfull_int fun ξ ↦ ?_
        dsimp only [maj_ξ, full_ξ]
        by_cases hmem : ξ ∈ Γ_high
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]
          have h1 : 0 ≤ ∫ x, ‖h x ξ‖ ^ 2 * |∏ i : Fin 2, ξ i|⁻¹ :=
            integral_nonneg fun _ ↦ by positivity
          have h2 : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin 2), (1 + ‖x - x₀‖) ^ (-6 : ℝ) :=
            integral_nonneg fun _ ↦ by positivity
          positivity
      refine hle1.trans ?_
      dsimp only [full_ξ]
      rw [integral_const_mul, integral_add hh_xi_int (hint_wxi2.integrableOn.const_mul _),
        integral_const_mul]
      have hprod_eq_int : (∫ ξ in S, ∫ x, ‖h x ξ‖ ^ 2 * |∏ i : Fin 2, ξ i|⁻¹) =
          ∫ p in Set.univ ×ˢ S, ‖h p.1 p.2‖ ^ 2 * |∏ i : Fin 2, p.2 i|⁻¹ := by
        have hsym := (integral_prod_symm _ hh_prod_int).symm
        rwa [← hprod_S] at hsym
      rw [hprod_eq_int]
      have hsub_int : (∫ ξ in S, (1 + ‖ξ‖) ^ (-8 : ℝ)) ≤
          ∫ ξ : EuclideanSpace ℝ (Fin 2), (1 + ‖ξ‖) ^ (-8 : ℝ) :=
        setIntegral_le_integral hint_wxi2 (.of_forall fun _ ↦ by positivity)
      have hIx_nn : 0 ≤ (c_sep⁻¹) ^ 2 *
          ∫ x : EuclideanSpace ℝ (Fin 2), (1 + ‖x - x₀‖) ^ (-6 : ℝ) := by
        have h0 : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin 2), (1 + ‖x - x₀‖) ^ (-6 : ℝ) :=
          integral_nonneg fun _ ↦ by positivity
        positivity
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub_int hIx_nn)) (by positivity)
    calc (admissibilityConst ψ)⁻¹ * ‖∫ ξ in S, ((2 * Real.pi : ℂ)⁻¹ ^ 2) * ∫ η, F_ηξ η ξ‖
        ≤ (admissibilityConst ψ)⁻¹ * ∫ ξ in S, maj_ξ ξ :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 hCψ_pos.le)
      _ ≤ (admissibilityConst ψ)⁻¹ *
            (C_four * (1 + ‖τ‖) ^ (-(N_dec : ℝ)) * (1 / 2 : ℝ) *
              ((∫ p in Set.univ ×ˢ S, ‖h p.1 p.2‖ ^ 2 * |∏ i : Fin 2, p.2 i|⁻¹) +
                (c_sep⁻¹) ^ 2 * (∫ x : EuclideanSpace ℝ (Fin 2), (1 + ‖x - x₀‖) ^ (-6 : ℝ)) *
                  (∫ ξ : EuclideanSpace ℝ (Fin 2), (1 + ‖ξ‖) ^ (-8 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hmaj_ξ_le (inv_nonneg.2 hCψ_pos.le)
      _ = M_tot * (1 + ‖τ‖) ^ (-(N_dec : ℝ)) := by dsimp only [M_tot]; ring
  -- Step 3: Conclude weighted `H^s` integrability.
  have hint_dom : Integrable (fun τ : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖τ‖) ^ (-6 : ℝ)) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
  have haesm_target : AEStronglyMeasurable
      (fun τ : EuclideanSpace ℝ (Fin 2) ↦
        ‖MeasureTheory.angularFourierEuclidean (fun t ↦ (χ t : ℂ) * calderonSynth hψ hh t) τ‖ ^ 2 *
          (1 + ‖τ‖ ^ 2) ^ s) volume := by
    have hχ_mem2 : MemLp χ_C 2 :=
      (Complex.continuous_ofReal.comp χ.contDiff.continuous).memLp_of_hasCompactSupport hχ_comp
    have hprod_int1 : Integrable (fun t ↦ (χ t : ℂ) * calderonSynth hψ hh t) :=
      hχ_mem2.integrable_mul (Lp.memLp (calderonSynth hψ hh))
    have hcF : Continuous (MeasureTheory.angularFourierEuclidean
        (fun t ↦ (χ t : ℂ) * calderonSynth hψ hh t)) := by
      rw [show MeasureTheory.angularFourierEuclidean
            (fun t ↦ (χ t : ℂ) * calderonSynth hψ hh t) =
          fun τ ↦ 𝓕 (fun t ↦ (χ t : ℂ) * calderonSynth hψ hh t) ((2 * Real.pi)⁻¹ • τ) from
        funext (MeasureTheory.angularFourierEuclidean_eq_fourier _)]
      exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hprod_int1).comp (continuous_const_smul _)
    exact ((hcF.norm.pow 2).mul
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun τ ↦
        Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖τ‖ ^ 2)))).aestronglyMeasurable
  have hMtot_nn : 0 ≤ M_tot := by
    have h1 : 0 ≤ ∫ p in Set.univ ×ˢ S, ‖h p.1 p.2‖ ^ 2 * |∏ i : Fin 2, p.2 i|⁻¹ :=
      integral_nonneg fun _ ↦ by positivity
    have h2 : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin 2), (1 + ‖x - x₀‖) ^ (-6 : ℝ) :=
      integral_nonneg fun _ ↦ by positivity
    have h3 : 0 ≤ ∫ ξ : EuclideanSpace ℝ (Fin 2), (1 + ‖ξ‖) ^ (-8 : ℝ) :=
      integral_nonneg fun _ ↦ by positivity
    dsimp only [M_tot]
    positivity
  refine (hint_dom.const_mul (M_tot ^ 2)).mono' haesm_target (.of_forall fun τ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 :
      ‖MeasureTheory.angularFourierEuclidean (fun t ↦ (χ t : ℂ) * calderonSynth hψ hh t) τ‖ ^ 2 ≤
      (M_tot * (1 + ‖τ‖) ^ (-(N_dec : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hpt_tau τ) 2
  have h2 : (1 + ‖τ‖ ^ 2) ^ s ≤ (1 + ‖τ‖) ^ ((2 * M_s : ℕ) : ℝ) := by
    calc (1 + ‖τ‖ ^ 2) ^ s
        ≤ (1 + ‖τ‖ ^ 2) ^ (M_s : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖τ‖]) hMs
      _ = (1 + ‖τ‖ ^ 2) ^ M_s := Real.rpow_natCast _ M_s
      _ ≤ ((1 + ‖τ‖) ^ 2) ^ M_s :=
          pow_le_pow_left₀ (by positivity) (by rw [add_sq]; linarith [norm_nonneg τ]) M_s
      _ = (1 + ‖τ‖) ^ (2 * M_s) := by rw [← pow_mul, mul_comm]
      _ = (1 + ‖τ‖) ^ ((2 * M_s : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
  have hexp : (1 + ‖τ‖) ^ (-(N_dec : ℝ)) * (1 + ‖τ‖) ^ (-(N_dec : ℝ)) *
      (1 + ‖τ‖) ^ ((2 * M_s : ℕ) : ℝ) = (1 + ‖τ‖) ^ (-6 : ℝ) := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
    congr 1
    dsimp only [N_dec]
    push_cast
    ring
  calc ‖MeasureTheory.angularFourierEuclidean
          (fun t ↦ (χ t : ℂ) * calderonSynth hψ hh t) τ‖ ^ 2 *
        (1 + ‖τ‖ ^ 2) ^ s
      ≤ (M_tot * (1 + ‖τ‖) ^ (-(N_dec : ℝ))) ^ 2 * (1 + ‖τ‖) ^ ((2 * M_s : ℕ) : ℝ) := by gcongr
    _ = M_tot ^ 2 * ((1 + ‖τ‖) ^ (-(N_dec : ℝ)) * (1 + ‖τ‖) ^ (-(N_dec : ℝ)) *
          (1 + ‖τ‖) ^ ((2 * M_s : ℕ) : ℝ)) := by ring
    _ = M_tot ^ 2 * (1 + ‖τ‖) ^ (-6 : ℝ) := by rw [hexp]

end Papers.arxiv_2502_14832
