module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, "Spectral Barron spaces
   arising from quantum harmonic analysis", arXiv:2509.14676, https://arxiv.org/abs/2509.14676.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.QuantumHarmonic.WeylModels
public import Papers.arxiv_2509_14676.Defs
public import Papers.arxiv_2509_14676.Peetre

import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spectral Barron Space Embeddings, Interpolation, and Composition Algebra

Formalization of Section 3 (Theorems 3.6 and 3.8) of Yaogan Mensah, "Spectral Barron spaces
arising from quantum harmonic analysis" (`arXiv:2509.14676`), on the canonical
`PaperLib.Analysis.Fourier.QuantumHarmonic` stack, together with the non-subadditive
counterexample for Theorem 3.8 on `QuantumHarmonic.FiniteWeylPhase` / `clockShiftOp`.

## Source correspondence

* Section 3, Theorem 3.6 (`qBarron_spaces.tex:269-297`):
  `spectralBarronInclusionCLM`, `spectralBarron_interpolation_le`,
  `spectralBarronZeroToCompactCLM`.
* Section 3, Theorem 3.8 (`qBarron_spaces.tex:308-333`):
  `memSpectralBarron_zero_comp`, `spectralBarronZeroMul`, `norm_spectralBarronZeroMul_le`,
  `memSpectralBarron_comp_of_subadditive`, `spectralBarronComp`, `norm_spectralBarronComp_le`,
  and the counterexample without subadditivity
  `errata_thm_3_8_counterexample_without_subadditivity`.

## Formalization Notes

* Section 3, Theorem 3.8 (`qBarron_spaces.tex:308-333`): For `s > 0`, stability under operator
  composition with the bound `‖S ∘L T‖ ≤ 2 ^ (s / 2) * ‖S‖ * ‖T‖` requires subadditivity
  `∀ ξ η : PontryaginDual G, γ (ξ * η) ≤ γ ξ + γ η` (at `s = 0` it holds unconditionally via
  `spectralBarronZeroMul` and `norm_spectralBarronZeroMul_le`). Without subadditivity, the bound
  fails at `s = 2` on `QuantumHarmonic.FiniteWeylPhase` / `clockShiftOp`
  (`errata_thm_3_8_counterexample_without_subadditivity`).
-/

public section
noncomputable section

namespace Papers.arxiv_2509_14676

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace QuantumHarmonic

lemma integrable_weight_mul_norm_fourierSymbol
    {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace.SeparableSpace H]
    {U : G → H →L[ℂ] H} {m : G → G → Circle}
    {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
    {hm : hU.IsHeisenbergMultiplier} {hirr : QuantumHarmonic.IsTopIrreducible U}
    {hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ}
    {γ : PontryaginDual G → ℝ} {hγ : IsBarronWeight γ} {s : ℝ}
    (T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    Integrable (fun ξ : PontryaginDual G ↦
      barronSymbolWeight γ s ξ * ‖(T.fourierSymbol : PontryaginDual G → ℂ) ξ‖)
      (hm.plancherelMeasure hirr hsq) :=
  T.integrable_weighted_fourierSymbol.norm.congr (Filter.Eventually.of_forall fun ξ ↦ by
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (barronSymbolWeight_nonneg γ s ξ)])

private lemma memLp_rpow_of_nonneg_integrable {K : Type*} [MeasurableSpace K] {ν : Measure K}
    {F : K → ℝ} (hF_int : Integrable F ν) (hF_nn : ∀ ξ, 0 ≤ F ξ) {α : ℝ} (hα : 0 < α) :
    MemLp (fun ξ : K ↦ F ξ ^ α) (ENNReal.ofReal α⁻¹) ν := by
  rw [← show (1 : ℝ≥0∞) / ENNReal.ofReal α = ENNReal.ofReal α⁻¹ by
    rw [one_div, ENNReal.ofReal_inv_of_pos hα]]
  exact MemLp.ae_eq (Filter.Eventually.of_forall fun ξ ↦ by
      simp only [ENNReal.toReal_ofReal hα.le, Real.norm_of_nonneg (hF_nn ξ)])
    ((memLp_norm_rpow_iff hF_int.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hα) ENNReal.ofReal_ne_top).mpr
      (memLp_one_iff_integrable.mpr hF_int))

/-! ### 1. Continuous Embeddings and Interpolation (Theorem 3.6) -/

section ContinuousEmbeddings

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}
  {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
  (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
  (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
  (γ : PontryaginDual G → ℝ) (hγ : IsBarronWeight γ)

private lemma norm_inclusion_le {s t : ℝ} (hst : s ≤ t)
    (T : SpectralBarronSpace hm hirr hsq γ hγ t) :
    ‖(⟨T.toContinuousLinearMap, T.mem_spectralBarron.of_le hst hγ⟩ :
      SpectralBarronSpace hm hirr hsq γ hγ s)‖ ≤ ‖T‖ := by
  let Ts : SpectralBarronSpace hm hirr hsq γ hγ s :=
    ⟨T.toContinuousLinearMap, T.mem_spectralBarron.of_le hst hγ⟩
  have hsym : Ts.fourierSymbol = T.fourierSymbol :=
    Ts.fourierSymbol_of_invQuantumFourierL1 T.invQuantumFourierL1_fourierSymbol
  rw [Ts.norm_eq_integral, T.norm_eq_integral]
  refine integral_mono (integrable_weight_mul_norm_fourierSymbol Ts)
    (integrable_weight_mul_norm_fourierSymbol T) fun ξ ↦ ?_
  rw [hsym]
  exact mul_le_mul_of_nonneg_right (barronSymbolWeight_mono γ hst ξ) (norm_nonneg _)

/-- **Theorem 3.6(i)** (`qBarron_spaces.tex:271-272`): continuous inclusion `𝔟^t_γ(H) ↪ 𝔟^s_γ(H)`
whenever `s ≤ t`, with operator norm at most `1`. -/
def spectralBarronInclusionCLM (s t : ℝ) (hst : s ≤ t) :
    SpectralBarronSpace hm hirr hsq γ hγ t →L[ℂ]
      SpectralBarronSpace hm hirr hsq γ hγ s :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ ⟨T.toContinuousLinearMap, T.mem_spectralBarron.of_le hst hγ⟩
      map_add' := fun _ _ ↦ SpectralBarronSpace.ext rfl
      map_smul' := fun _ _ ↦ SpectralBarronSpace.ext rfl }
    1 fun T ↦ by rw [one_mul]; exact norm_inclusion_le hm hirr hsq γ hγ hst T

theorem spectralBarronInclusionCLM_def (s t : ℝ) (hst : s ≤ t) :
    (spectralBarronInclusionCLM hm hirr hsq γ hγ s t hst :
      SpectralBarronSpace hm hirr hsq γ hγ t →
        SpectralBarronSpace hm hirr hsq γ hγ s) =
      fun T ↦ ⟨T.toContinuousLinearMap, T.mem_spectralBarron.of_le hst hγ⟩ := by rfl

theorem spectralBarronInclusionCLM_apply (s t : ℝ) (hst : s ≤ t)
    (T : SpectralBarronSpace hm hirr hsq γ hγ t) :
    spectralBarronInclusionCLM hm hirr hsq γ hγ s t hst T =
      ⟨T.toContinuousLinearMap, T.mem_spectralBarron.of_le hst hγ⟩ := by rfl

@[simp, grind =]
theorem toContinuousLinearMap_spectralBarronInclusionCLM (s t : ℝ) (hst : s ≤ t)
    (T : SpectralBarronSpace hm hirr hsq γ hγ t) :
    (spectralBarronInclusionCLM hm hirr hsq γ hγ s t hst T).toContinuousLinearMap =
      T.toContinuousLinearMap := by rfl

@[simp, grind =]
theorem fourierSymbol_spectralBarronInclusionCLM (s t : ℝ) (hst : s ≤ t)
    (T : SpectralBarronSpace hm hirr hsq γ hγ t) :
    (spectralBarronInclusionCLM hm hirr hsq γ hγ s t hst T).fourierSymbol =
      T.fourierSymbol :=
  SpectralBarronSpace.fourierSymbol_of_invQuantumFourierL1 _ T.invQuantumFourierL1_fourierSymbol

theorem spectralBarronInclusionCLM_injective (s t : ℝ) (hst : s ≤ t) :
    Function.Injective (spectralBarronInclusionCLM hm hirr hsq γ hγ s t hst) :=
  fun _ _ h ↦ SpectralBarronSpace.ext <| by
    simpa only [toContinuousLinearMap_spectralBarronInclusionCLM] using
      congrArg SpectralBarronSpace.toContinuousLinearMap h

theorem norm_spectralBarronInclusionCLM_apply_le (s t : ℝ) (hst : s ≤ t)
    (T : SpectralBarronSpace hm hirr hsq γ hγ t) :
    ‖spectralBarronInclusionCLM hm hirr hsq γ hγ s t hst T‖ ≤ ‖T‖ :=
  norm_inclusion_le hm hirr hsq γ hγ hst T

theorem norm_spectralBarronInclusionCLM_le (s t : ℝ) (hst : s ≤ t) :
    ‖spectralBarronInclusionCLM hm hirr hsq γ hγ s t hst‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- **Theorem 3.6(ii)** (`qBarron_spaces.tex:274-276`, Hölder log-convexity interpolation): for
`r ≤ t`, `s ∈ [r, t]`, and `α ∈ [0, 1]` with `s = α * r + (1 - α) * t`, every `T ∈ 𝔟^t_γ(H)`
satisfies `‖T‖_{𝔟^s} ≤ ‖T‖_{𝔟^r}^α * ‖T‖_{𝔟^t}^(1 - α)` (holding for all `r : ℝ`). -/
theorem spectralBarron_interpolation_le {r s t α : ℝ} (hs_mem : s ∈ Set.Icc r t)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hs_eq : s = α * r + (1 - α) * t)
    (T : SpectralBarronSpace hm hirr hsq γ hγ t) :
    ‖spectralBarronInclusionCLM hm hirr hsq γ hγ s t hs_mem.2 T‖ ≤
      ‖spectralBarronInclusionCLM hm hirr hsq γ hγ r t (hs_mem.1.trans hs_mem.2) T‖ ^
        α * ‖T‖ ^ (1 - α) := by
  let ν := hm.plancherelMeasure hirr hsq
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · have hst : s = t := by simpa using hs_eq
    subst hst
    simp only [Real.rpow_zero, sub_zero, Real.rpow_one, one_mul]
    exact norm_spectralBarronInclusionCLM_apply_le hm hirr hsq γ hγ s s hs_mem.2 T
  rcases eq_or_lt_of_le hα.2 with rfl | hα_lt
  · have hsr : s = r := by simpa using hs_eq
    subst hsr
    simp only [sub_self, Real.rpow_zero, Real.rpow_one, mul_one, le_refl]
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  have hpq : Real.HolderConjugate α⁻¹ (1 - α)⁻¹ := by
    rw [Real.holderConjugate_iff]
    exact ⟨one_lt_inv₀ hα_pos |>.mpr hα_lt, by rw [inv_inv, inv_inv, add_sub_cancel]⟩
  let Ts := spectralBarronInclusionCLM hm hirr hsq γ hγ s t hs_mem.2 T
  let Tr := spectralBarronInclusionCLM hm hirr hsq γ hγ r t (hs_mem.1.trans hs_mem.2) T
  let F : PontryaginDual G → ℝ :=
    fun ξ ↦ barronSymbolWeight γ r ξ * ‖(T.fourierSymbol : PontryaginDual G → ℂ) ξ‖
  let Gfn : PontryaginDual G → ℝ :=
    fun ξ ↦ barronSymbolWeight γ t ξ * ‖(T.fourierSymbol : PontryaginDual G → ℂ) ξ‖
  have hF_int : Integrable F ν := (integrable_weight_mul_norm_fourierSymbol Tr).congr
    (Filter.Eventually.of_forall fun ξ ↦ by
      dsimp only [F]
      rw [fourierSymbol_spectralBarronInclusionCLM])
  have hF_nn : ∀ ξ, 0 ≤ F ξ :=
    fun ξ ↦ mul_nonneg (barronSymbolWeight_nonneg γ r ξ) (norm_nonneg _)
  have hG_nn : ∀ ξ, 0 ≤ Gfn ξ :=
    fun ξ ↦ mul_nonneg (barronSymbolWeight_nonneg γ t ξ) (norm_nonneg _)
  let f : PontryaginDual G → ℝ := fun ξ ↦ F ξ ^ α
  let g : PontryaginDual G → ℝ := fun ξ ↦ Gfn ξ ^ (1 - α)
  have h_hold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun ξ ↦ Real.rpow_nonneg (hF_nn ξ) α)
    (Filter.Eventually.of_forall fun ξ ↦ Real.rpow_nonneg (hG_nn ξ) (1 - α))
    (memLp_rpow_of_nonneg_integrable hF_int hF_nn hα_pos)
    (memLp_rpow_of_nonneg_integrable (integrable_weight_mul_norm_fourierSymbol T) hG_nn h1α_pos)
  have h_lhs : ‖Ts‖ = ∫ ξ : PontryaginDual G, f ξ * g ξ ∂ν := by
    rw [Ts.norm_eq_integral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [f, g, F, Gfn]
    rw [fourierSymbol_spectralBarronInclusionCLM,
      Real.mul_rpow (barronSymbolWeight_nonneg γ r ξ) (norm_nonneg _),
      Real.mul_rpow (barronSymbolWeight_nonneg γ t ξ) (norm_nonneg _),
      barronSymbolWeight_rpow, barronSymbolWeight_rpow]
    have hnp : ‖(T.fourierSymbol : PontryaginDual G → ℂ) ξ‖ ^ α *
        ‖(T.fourierSymbol : PontryaginDual G → ℂ) ξ‖ ^ (1 - α) =
        ‖(T.fourierSymbol : PontryaginDual G → ℂ) ξ‖ := by
      rcases eq_or_lt_of_le (norm_nonneg ((T.fourierSymbol : PontryaginDual G → ℂ) ξ)) with
        hz | hpos
      · rw [← hz, Real.zero_rpow hα_pos.ne', Real.zero_rpow h1α_pos.ne', mul_zero]
      · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
    calc barronSymbolWeight γ s ξ * ‖(T.fourierSymbol : PontryaginDual G → ℂ) ξ‖
        = (barronSymbolWeight γ (α * r) ξ * barronSymbolWeight γ ((1 - α) * t) ξ) *
            (‖(T.fourierSymbol : PontryaginDual G → ℂ) ξ‖ ^ α *
              ‖(T.fourierSymbol : PontryaginDual G → ℂ) ξ‖ ^ (1 - α)) := by
          rw [← barronSymbolWeight_add, ← hs_eq, hnp]
      _ = _ := by ring
  have h_rhs1 : (∫ ξ : PontryaginDual G, f ξ ^ α⁻¹ ∂ν) ^ (1 / α⁻¹) = ‖Tr‖ ^ α := by
    rw [one_div, inv_inv, Tr.norm_eq_integral]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [f, F]
    rw [fourierSymbol_spectralBarronInclusionCLM,
      ← Real.rpow_mul (hF_nn ξ), mul_inv_cancel₀ hα_pos.ne', Real.rpow_one]
  have h_rhs2 : (∫ ξ : PontryaginDual G, g ξ ^ (1 - α)⁻¹ ∂ν) ^ (1 / (1 - α)⁻¹) = ‖T‖ ^ (1 - α) := by
    rw [one_div, inv_inv, T.norm_eq_integral]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [g, Gfn]
    rw [← Real.rpow_mul (hG_nn ξ), mul_inv_cancel₀ h1α_pos.ne', Real.rpow_one]
  change ‖Ts‖ ≤ ‖Tr‖ ^ α * ‖T‖ ^ (1 - α)
  rw [h_lhs, ← h_rhs1, ← h_rhs2]
  exact h_hold

/-- **Theorem 3.6(iii)** (`qBarron_spaces.tex:277-278`): continuous embedding
`𝔟^0_γ(H) ↪ 𝒦(H)` into compact operators on `H` with operator norm at most `1`. -/
def spectralBarronZeroToCompactCLM :
    SpectralBarronSpace hm hirr hsq γ hγ 0 →L[ℂ]
      compactOperator (RingHom.id ℂ) H H :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ ⟨T.toContinuousLinearMap, T.toContinuousLinearMap_mem_compactOperator⟩
      map_add' := fun _ _ ↦ Subtype.ext (SpectralBarronSpace.toContinuousLinearMap_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (SpectralBarronSpace.toContinuousLinearMap_smul _ _) }
    1 fun T ↦ by rw [one_mul]; exact T.toContinuousLinearMap_norm_le_of_nonneg le_rfl

theorem spectralBarronZeroToCompactCLM_def :
    (fun T ↦ ((spectralBarronZeroToCompactCLM hm hirr hsq γ hγ T :
        compactOperator (RingHom.id ℂ) H H) : H →L[ℂ] H)) =
      SpectralBarronSpace.toContinuousLinearMap := by rfl

@[simp, grind =]
theorem coe_spectralBarronZeroToCompactCLM
    (T : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    ((spectralBarronZeroToCompactCLM hm hirr hsq γ hγ T :
        compactOperator (RingHom.id ℂ) H H) : H →L[ℂ] H) = T.toContinuousLinearMap := by rfl

theorem spectralBarronZeroToCompactCLM_injective :
    Function.Injective (spectralBarronZeroToCompactCLM hm hirr hsq γ hγ) :=
  fun _ _ h ↦ SpectralBarronSpace.ext (congrArg Subtype.val h)

theorem norm_spectralBarronZeroToCompactCLM_apply_le
    (T : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    ‖spectralBarronZeroToCompactCLM hm hirr hsq γ hγ T‖ ≤ ‖T‖ :=
  T.toContinuousLinearMap_norm_le_of_nonneg le_rfl

theorem norm_spectralBarronZeroToCompactCLM_le :
    ‖spectralBarronZeroToCompactCLM hm hirr hsq γ hγ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end ContinuousEmbeddings

/-! ### 2. Banach Algebra Composition (Theorem 3.8) and Non-Subadditive Counterexample -/

section AlgebraComposition

section ZeroAndWeightedOrder

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}
  {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
  {hm : hU.IsHeisenbergMultiplier} {hirr : QuantumHarmonic.IsTopIrreducible U}
  {hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ}
  {γ : PontryaginDual G → ℝ}

/-- Unconditional `s = 0` algebra closure of `MemSpectralBarron` under operator composition. -/
theorem memSpectralBarron_zero_comp {S T : H →L[ℂ] H}
    (hS : MemSpectralBarron hm hirr hsq γ 0 S)
    (hT : MemSpectralBarron hm hirr hsq γ 0 T) :
    MemSpectralBarron hm hirr hsq γ 0 (S.comp T) := by
  rw [memSpectralBarron_zero_iff] at hS hT ⊢
  rcases hS with ⟨ψ₁, rfl⟩
  rcases hT with ⟨ψ₂, rfl⟩
  let ν := hm.plancherelMeasure hirr hsq
  let hconv := QuantumHarmonic.twistedConvolution ν hm.dualCocycle
    (ψ₁ : PontryaginDual G → ℂ) (ψ₂ : PontryaginDual G → ℂ)
  have hint : Integrable hconv ν := QuantumHarmonic.integrable_twistedConvolution_dual
    hm hirr hsq (L1.integrable_coeFn ψ₁) (L1.integrable_coeFn ψ₂)
  refine ⟨(memLp_one_iff_integrable.mpr hint).toLp hconv, ?_⟩
  rw [QuantumHarmonic.invQuantumFourierL1_toLp hm hirr hsq hint,
    QuantumHarmonic.invQuantumFourierL1_apply, QuantumHarmonic.invQuantumFourierL1_apply]
  exact QuantumHarmonic.invQuantumFourier_twistedConvolution hm hirr hsq
    (L1.integrable_coeFn ψ₁) (L1.integrable_coeFn ψ₂) hint

omit [TopologicalSpace.SeparableSpace H] in
private lemma integrable_weighted_twistedConvolution (hγ : IsBarronWeight γ) {s : ℝ} (hs : 0 ≤ s)
    (hγ_sub : ∀ ξ η : PontryaginDual G, γ (ξ * η) ≤ γ ξ + γ η)
    {f g : PontryaginDual G → ℂ}
    (hf : Integrable f (hm.plancherelMeasure hirr hsq))
    (hg : Integrable g (hm.plancherelMeasure hirr hsq))
    (hfw : Integrable (fun ξ : PontryaginDual G ↦ (barronSymbolWeight γ s ξ : ℂ) * f ξ)
      (hm.plancherelMeasure hirr hsq))
    (hgw : Integrable (fun ξ : PontryaginDual G ↦ (barronSymbolWeight γ s ξ : ℂ) * g ξ)
      (hm.plancherelMeasure hirr hsq)) :
    Integrable (fun ξ : PontryaginDual G ↦ (barronSymbolWeight γ s ξ : ℂ) *
        QuantumHarmonic.twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
          f g ξ) (hm.plancherelMeasure hirr hsq) ∧
      (∫ ξ : PontryaginDual G, barronSymbolWeight γ s ξ *
          ‖QuantumHarmonic.twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
            f g ξ‖ ∂(hm.plancherelMeasure hirr hsq)) ≤
        (2 : ℝ) ^ (s / 2) *
          (∫ ξ : PontryaginDual G, barronSymbolWeight γ s ξ * ‖f ξ‖
            ∂(hm.plancherelMeasure hirr hsq)) *
          (∫ η : PontryaginDual G, barronSymbolWeight γ s η * ‖g η‖
            ∂(hm.plancherelMeasure hirr hsq)) := by
  let ν := hm.plancherelMeasure hirr hsq
  have : SecondCountableTopology (PontryaginDual G) :=
    hm.symplecticEquiv.symm.isInducing.secondCountableTopology
  have : ν.IsMulRightInvariant := IsMulLeftInvariant.isMulRightInvariant
  let F : PontryaginDual G → ℝ := fun ξ ↦ barronSymbolWeight γ s ξ * ‖f ξ‖
  let Gfn : PontryaginDual G → ℝ := fun η ↦ barronSymbolWeight γ s η * ‖g η‖
  have hwt : ∀ {u : PontryaginDual G → ℂ},
      Integrable (fun ξ ↦ (barronSymbolWeight γ s ξ : ℂ) * u ξ) ν →
      Integrable (fun ξ ↦ barronSymbolWeight γ s ξ * ‖u ξ‖) ν := fun hu ↦ hu.norm.congr
    (Filter.Eventually.of_forall fun ξ ↦ by
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (barronSymbolWeight_nonneg γ s ξ)])
  have hF_int : Integrable F ν := hwt hfw
  have hG_int : Integrable Gfn ν := hwt hgw
  have hmp : MeasurePreserving (fun p : PontryaginDual G × PontryaginDual G ↦ (p.1 / p.2, p.2))
      (ν.prod ν) (ν.prod ν) :=
    measurePreserving_div_prod ν ν
  have hp : Integrable (fun p : PontryaginDual G × PontryaginDual G ↦ F (p.1 * p.2⁻¹) * Gfn p.2)
      (ν.prod ν) := by
    have hprod := hF_int.mul_prod hG_int
    have hcomp := (hmp.integrable_comp hprod.aestronglyMeasurable).mpr hprod
    simpa only [Function.comp_def, div_eq_mul_inv] using hcomp
  have hp_fg : Integrable (fun p : PontryaginDual G × PontryaginDual G ↦
      ‖f (p.1 * p.2⁻¹)‖ * ‖g p.2‖) (ν.prod ν) := by
    have hprod := hf.norm.mul_prod hg.norm
    have hcomp := (hmp.integrable_comp hprod.aestronglyMeasurable).mpr hprod
    simpa only [Function.comp_def, div_eq_mul_inv] using hcomp
  have hdom : Integrable (fun ξ : PontryaginDual G ↦
      (2 : ℝ) ^ (s / 2) * ∫ η : PontryaginDual G, F (ξ * η⁻¹) * Gfn η ∂ν) ν :=
    hp.integral_prod_left.const_mul ((2 : ℝ) ^ (s / 2))
  have hae_fg : ∀ᵐ ξ ∂ν, Integrable (fun η : PontryaginDual G ↦ ‖f (ξ * η⁻¹)‖ * ‖g η‖) ν :=
    hp_fg.prod_right_ae
  have hconv_int := QuantumHarmonic.integrable_twistedConvolution_dual hm hirr hsq hf hg
  have hbound : ∀ᵐ ξ ∂ν,
      ‖(barronSymbolWeight γ s ξ : ℂ) *
          QuantumHarmonic.twistedConvolution ν hm.dualCocycle f g ξ‖ ≤
        (2 : ℝ) ^ (s / 2) * ∫ η : PontryaginDual G, F (ξ * η⁻¹) * Gfn η ∂ν := by
    filter_upwards [hae_fg, hp.prod_right_ae] with ξ hξ_fg hξ_FG
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (barronSymbolWeight_nonneg γ s ξ)]
    refine (mul_le_mul_of_nonneg_left
      (QuantumHarmonic.norm_twistedConvolution_le ν hm.dualCocycle f g ξ)
      (barronSymbolWeight_nonneg γ s ξ)).trans ?_
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (hξ_fg.const_mul _) (hξ_FG.const_mul _) fun η ↦ ?_
    have hpeet : barronSymbolWeight γ s ξ ≤
        (2 : ℝ) ^ (s / 2) * barronSymbolWeight γ s η * barronSymbolWeight γ s (ξ * η⁻¹) := by
      simpa only [barronSymbolWeight_apply] using
        peetre_mul_subadditive_rpow_le hγ.nonneg hγ_sub hs ξ η
    exact (mul_le_mul_of_nonneg_right hpeet (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
      (by dsimp only [F, Gfn]; ring)
  have hw_int := hdom.mono' ((hγ.aestronglyMeasurable_barronSymbolWeight_complex s).mul
    hconv_int.aestronglyMeasurable) hbound
  refine ⟨hw_int, ?_⟩
  rw [show (fun ξ ↦ barronSymbolWeight γ s ξ *
        ‖QuantumHarmonic.twistedConvolution ν hm.dualCocycle f g ξ‖) =
      fun ξ ↦ ‖(barronSymbolWeight γ s ξ : ℂ) *
        QuantumHarmonic.twistedConvolution ν hm.dualCocycle f g ξ‖ from funext fun ξ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (barronSymbolWeight_nonneg γ s ξ)]]
  refine (integral_mono_ae hw_int.norm hdom hbound).trans_eq ?_
  rw [integral_const_mul, integral_integral_swap hp]
  have hshift : ∫ η : PontryaginDual G, ∫ ξ : PontryaginDual G, F (ξ * η⁻¹) * Gfn η ∂ν ∂ν =
      ∫ η : PontryaginDual G, (∫ ξ : PontryaginDual G, F ξ ∂ν) * Gfn η ∂ν := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [integral_mul_const, integral_mul_right_eq_self F η⁻¹]
  rw [hshift, integral_const_mul, mul_assoc]

/-- **Theorem 3.8** (`qBarron_spaces.tex:308-333`, composition closure for subadditive weights):
if `s ≥ 0` and `γ` is a subadditive `IsBarronWeight` (`∀ ξ η, γ (ξ * η) ≤ γ ξ + γ η`), then
`MemSpectralBarron hm hirr hsq γ s` is closed under operator composition. -/
theorem memSpectralBarron_comp_of_subadditive (hγ : IsBarronWeight γ) {s : ℝ} (hs : 0 ≤ s)
    (hγ_sub : ∀ ξ η : PontryaginDual G, γ (ξ * η) ≤ γ ξ + γ η) {S T : H →L[ℂ] H}
    (hS : MemSpectralBarron hm hirr hsq γ s S) (hT : MemSpectralBarron hm hirr hsq γ s T) :
    MemSpectralBarron hm hirr hsq γ s (S.comp T) := by
  rw [memSpectralBarron_iff] at hS hT
  rcases hS with ⟨ψ₁, rfl, hψ₁⟩
  rcases hT with ⟨ψ₂, rfl, hψ₂⟩
  have hconv := QuantumHarmonic.integrable_twistedConvolution_dual hm hirr hsq
    (L1.integrable_coeFn ψ₁) (L1.integrable_coeFn ψ₂)
  have hw := (integrable_weighted_twistedConvolution hγ hs hγ_sub
    (L1.integrable_coeFn ψ₁) (L1.integrable_coeFn ψ₂) hψ₁ hψ₂).1
  rw [QuantumHarmonic.invQuantumFourierL1_apply, QuantumHarmonic.invQuantumFourierL1_apply,
    ← QuantumHarmonic.invQuantumFourier_twistedConvolution hm hirr hsq
      (L1.integrable_coeFn ψ₁) (L1.integrable_coeFn ψ₂) hconv]
  exact memSpectralBarron_of_integrable_weighted hconv hw

end ZeroAndWeightedOrder

section AlgebraSpaces

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace.SeparableSpace H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}
  {hU : QuantumHarmonic.IsContUnitaryProjectiveRep U m}
  (hm : hU.IsHeisenbergMultiplier) (hirr : QuantumHarmonic.IsTopIrreducible U)
  (hsq : QuantumHarmonic.IsSquareIntegrableProjRep U μ)
  (γ : PontryaginDual G → ℝ) (hγ : IsBarronWeight γ)

private lemma fourierSymbol_comp_ae {s : ℝ}
    (S T R : SpectralBarronSpace hm hirr hsq γ hγ s)
    (hR : R.toContinuousLinearMap = S.toContinuousLinearMap.comp T.toContinuousLinearMap) :
    (R.fourierSymbol : PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
      QuantumHarmonic.twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (S.fourierSymbol : PontryaginDual G → ℂ) (T.fourierSymbol : PontryaginDual G → ℂ) := by
  let ν := hm.plancherelMeasure hirr hsq
  have hconv := QuantumHarmonic.integrable_twistedConvolution_dual hm hirr hsq
    (L1.integrable_coeFn S.fourierSymbol) (L1.integrable_coeFn T.fourierSymbol)
  have heq : R.fourierSymbol = (memLp_one_iff_integrable.mpr hconv).toLp _ :=
    SpectralBarronSpace.fourierSymbol_of_invQuantumFourierL1 _ <| by
      rw [QuantumHarmonic.invQuantumFourierL1_toLp hm hirr hsq hconv,
        QuantumHarmonic.invQuantumFourier_twistedConvolution hm hirr hsq
          (L1.integrable_coeFn S.fourierSymbol) (L1.integrable_coeFn T.fourierSymbol) hconv,
        S.invQuantumFourier_fourierSymbol, T.invQuantumFourier_fourierSymbol, hR]
  rw [heq]
  exact (memLp_one_iff_integrable.mpr hconv).coeFn_toLp

/-- Unconditional Banach-algebra multiplication on `𝔟^0_γ(H)` given by operator composition. -/
def spectralBarronZeroMul (S T : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    SpectralBarronSpace hm hirr hsq γ hγ 0 :=
  ⟨S.toContinuousLinearMap.comp T.toContinuousLinearMap,
    memSpectralBarron_zero_comp S.mem_spectralBarron T.mem_spectralBarron⟩

theorem spectralBarronZeroMul_def :
    spectralBarronZeroMul hm hirr hsq γ hγ = fun S T ↦
      ⟨S.toContinuousLinearMap.comp T.toContinuousLinearMap,
        memSpectralBarron_zero_comp S.mem_spectralBarron T.mem_spectralBarron⟩ := by rfl

@[simp, grind =]
theorem toContinuousLinearMap_spectralBarronZeroMul
    (S T : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    (spectralBarronZeroMul hm hirr hsq γ hγ S T).toContinuousLinearMap =
      S.toContinuousLinearMap.comp T.toContinuousLinearMap := by rfl

theorem fourierSymbol_spectralBarronZeroMul_ae
    (S T : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    ((spectralBarronZeroMul hm hirr hsq γ hγ S T).fourierSymbol : PontryaginDual G → ℂ) =ᵐ[
      hm.plancherelMeasure hirr hsq]
      QuantumHarmonic.twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (S.fourierSymbol : PontryaginDual G → ℂ) (T.fourierSymbol : PontryaginDual G → ℂ) :=
  fourierSymbol_comp_ae hm hirr hsq γ hγ S T _ rfl

/-- Unconditional submultiplicative norm inequality `‖S ∘L T‖_{𝔟^0} ≤ ‖S‖_{𝔟^0} * ‖T‖_{𝔟^0}`. -/
theorem norm_spectralBarronZeroMul_le (S T : SpectralBarronSpace hm hirr hsq γ hγ 0) :
    ‖spectralBarronZeroMul hm hirr hsq γ hγ S T‖ ≤ ‖S‖ * ‖T‖ := by
  have : SecondCountableTopology (PontryaginDual G) :=
    hm.symplecticEquiv.symm.isInducing.secondCountableTopology
  rw [(spectralBarronZeroMul hm hirr hsq γ hγ S T).norm_eq_integral,
    S.norm_eq_integral, T.norm_eq_integral]
  simp only [barronSymbolWeight_zero, one_mul]
  exact (integral_congr_ae ((fourierSymbol_spectralBarronZeroMul_ae
    hm hirr hsq γ hγ S T).mono fun _ hξ ↦ by rw [hξ])).trans_le
    (QuantumHarmonic.integral_norm_twistedConvolution_le hm.continuous_uncurry_dualCocycle
      (L1.integrable_coeFn S.fourierSymbol) (L1.integrable_coeFn T.fourierSymbol))

/-- **Theorem 3.8** (`qBarron_spaces.tex:308-333`): operator composition on `𝔟^s_γ(H)` for
`s ≥ 0` and subadditive `γ`. -/
def spectralBarronComp (s : ℝ) (hs : 0 ≤ s)
    (hγ_sub : ∀ ξ η : PontryaginDual G, γ (ξ * η) ≤ γ ξ + γ η)
    (S T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    SpectralBarronSpace hm hirr hsq γ hγ s :=
  ⟨S.toContinuousLinearMap.comp T.toContinuousLinearMap,
    memSpectralBarron_comp_of_subadditive hγ hs hγ_sub S.mem_spectralBarron T.mem_spectralBarron⟩

theorem spectralBarronComp_def (s : ℝ) (hs : 0 ≤ s)
    (hγ_sub : ∀ ξ η : PontryaginDual G, γ (ξ * η) ≤ γ ξ + γ η) :
    spectralBarronComp hm hirr hsq γ hγ s hs hγ_sub = fun S T ↦
      ⟨S.toContinuousLinearMap.comp T.toContinuousLinearMap,
        memSpectralBarron_comp_of_subadditive hγ hs hγ_sub
          S.mem_spectralBarron T.mem_spectralBarron⟩ := by rfl

@[simp, grind =]
theorem toContinuousLinearMap_spectralBarronComp (s : ℝ) (hs : 0 ≤ s)
    (hγ_sub : ∀ ξ η : PontryaginDual G, γ (ξ * η) ≤ γ ξ + γ η)
    (S T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    (spectralBarronComp hm hirr hsq γ hγ s hs hγ_sub S T).toContinuousLinearMap =
      S.toContinuousLinearMap.comp T.toContinuousLinearMap := by rfl

theorem fourierSymbol_spectralBarronComp_ae (s : ℝ) (hs : 0 ≤ s)
    (hγ_sub : ∀ ξ η : PontryaginDual G, γ (ξ * η) ≤ γ ξ + γ η)
    (S T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    ((spectralBarronComp hm hirr hsq γ hγ s hs hγ_sub S T).fourierSymbol :
      PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
      QuantumHarmonic.twistedConvolution (hm.plancherelMeasure hirr hsq) hm.dualCocycle
        (S.fourierSymbol : PontryaginDual G → ℂ) (T.fourierSymbol : PontryaginDual G → ℂ) :=
  fourierSymbol_comp_ae hm hirr hsq γ hγ S T _ rfl

/-- **Theorem 3.8** (`qBarron_spaces.tex:308-333`, norm inequality): under subadditivity
`γ (ξ * η) ≤ γ ξ + γ η` and `s ≥ 0`, `‖S ∘L T‖_{𝔟^s} ≤ 2 ^ (s / 2) * ‖S‖_{𝔟^s} * ‖T‖_{𝔟^s}`. -/
theorem norm_spectralBarronComp_le (s : ℝ) (hs : 0 ≤ s)
    (hγ_sub : ∀ ξ η : PontryaginDual G, γ (ξ * η) ≤ γ ξ + γ η)
    (S T : SpectralBarronSpace hm hirr hsq γ hγ s) :
    ‖spectralBarronComp hm hirr hsq γ hγ s hs hγ_sub S T‖ ≤
      (2 : ℝ) ^ (s / 2) * ‖S‖ * ‖T‖ := by
  rw [(spectralBarronComp hm hirr hsq γ hγ s hs hγ_sub S T).norm_eq_integral,
    S.norm_eq_integral, T.norm_eq_integral]
  exact (integral_congr_ae ((fourierSymbol_spectralBarronComp_ae
    hm hirr hsq γ hγ s hs hγ_sub S T).mono fun _ hξ ↦ by rw [hξ])).trans_le
    (integrable_weighted_twistedConvolution hγ hs hγ_sub
      (L1.integrable_coeFn S.fourierSymbol) (L1.integrable_coeFn T.fourierSymbol)
      S.integrable_weighted_fourierSymbol T.integrable_weighted_fourierSymbol).2

end AlgebraSpaces

section ClockShiftCounterexample

/-- Canonical Plancherel–Weyl dual Haar measure for `QuantumHarmonic.clockShiftOp` on
`PontryaginDual QuantumHarmonic.FiniteWeylPhase`. -/
abbrev clockShiftDualMeasure : Measure (PontryaginDual QuantumHarmonic.FiniteWeylPhase) :=
  QuantumHarmonic.isHeisenbergMultiplier_clockShift.plancherelMeasure
    QuantumHarmonic.isTopIrreducible_clockShift QuantumHarmonic.isSquareIntegrableProjRep_clockShift

theorem clockShiftDualMeasure_def :
    clockShiftDualMeasure =
      QuantumHarmonic.isHeisenbergMultiplier_clockShift.plancherelMeasure
        QuantumHarmonic.isTopIrreducible_clockShift
        QuantumHarmonic.isSquareIntegrableProjRep_clockShift := by rfl

theorem isFiniteMeasure_clockShiftDualMeasure : IsFiniteMeasure clockShiftDualMeasure := by
  refine ⟨?_⟩
  rw [clockShiftDualMeasure_def,
    QuantumHarmonic.isHeisenbergMultiplier_clockShift.plancherelMeasure_apply]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

lemma isOpen_singleton_pontryaginDual_clockShift
    (ξ : PontryaginDual QuantumHarmonic.FiniteWeylPhase) :
    IsOpen ({ξ} : Set (PontryaginDual QuantumHarmonic.FiniteWeylPhase)) := by
  let hm := QuantumHarmonic.isHeisenbergMultiplier_clockShift
  have hpre : ({ξ} : Set (PontryaginDual QuantumHarmonic.FiniteWeylPhase)) =
      hm.symplecticEquiv.symm ⁻¹' {hm.symplecticEquiv.symm ξ} := by
    ext η
    exact ⟨fun h ↦ by subst h; rfl, fun h ↦ by
      simpa using congrArg hm.symplecticEquiv (Set.mem_singleton_iff.mp h)⟩
  rw [hpre]
  exact (isOpen_discrete _).preimage (map_continuous hm.symplecticEquiv.symm)

lemma measurableSet_singleton_pontryaginDual_clockShift
    (ξ : PontryaginDual QuantumHarmonic.FiniteWeylPhase) :
    MeasurableSet ({ξ} : Set (PontryaginDual QuantumHarmonic.FiniteWeylPhase)) :=
  (isOpen_singleton_pontryaginDual_clockShift ξ).measurableSet

lemma clockShiftDualMeasure_singleton (ξ : PontryaginDual QuantumHarmonic.FiniteWeylPhase) :
    clockShiftDualMeasure {ξ} = ENNReal.ofReal
      (QuantumHarmonic.isContUnitaryProjectiveRep_clockShift.formalDim
        QuantumHarmonic.isTopIrreducible_clockShift
        QuantumHarmonic.isSquareIntegrableProjRep_clockShift) := by
  let hm := QuantumHarmonic.isHeisenbergMultiplier_clockShift
  rw [clockShiftDualMeasure_def, hm.plancherelMeasure_apply]
  have hpre : hm.symplecticEquiv ⁻¹' {ξ} = {hm.symplecticEquiv.symm ξ} := by
    ext g
    exact ⟨fun hg ↦ by simpa using congrArg hm.symplecticEquiv.symm (Set.mem_singleton_iff.mp hg),
      fun hg ↦ by simpa using congrArg hm.symplecticEquiv (Set.mem_singleton_iff.mp hg)⟩
  rw [hpre, Measure.count_singleton, mul_one]

lemma clockShiftDualMeasure_real_singleton_pos
    (ξ : PontryaginDual QuantumHarmonic.FiniteWeylPhase) :
    0 < clockShiftDualMeasure.real {ξ} := by
  rw [Measure.real, clockShiftDualMeasure_singleton, ENNReal.toReal_ofReal
    (QuantumHarmonic.isContUnitaryProjectiveRep_clockShift.formalDim_pos
      QuantumHarmonic.isTopIrreducible_clockShift
      QuantumHarmonic.isSquareIntegrableProjRep_clockShift).le]
  exact QuantumHarmonic.isContUnitaryProjectiveRep_clockShift.formalDim_pos
    QuantumHarmonic.isTopIrreducible_clockShift QuantumHarmonic.isSquareIntegrableProjRep_clockShift

lemma clockShiftDualMeasure_singleton_lt_top
    (ξ : PontryaginDual QuantumHarmonic.FiniteWeylPhase) :
    clockShiftDualMeasure {ξ} < ⊤ := by
  rw [clockShiftDualMeasure_singleton]
  exact ENNReal.ofReal_lt_top

lemma integrable_singleton_indicator {E : Type*} [NormedAddCommGroup E]
    (ξ₀ : PontryaginDual QuantumHarmonic.FiniteWeylPhase) (c : E) :
    Integrable (Set.indicator {ξ₀} (fun _ ↦ c)) clockShiftDualMeasure := by
  rw [integrable_indicator_iff (measurableSet_singleton_pontryaginDual_clockShift ξ₀),
    integrableOn_singleton_iff]
  exact Or.inr (clockShiftDualMeasure_singleton_lt_top ξ₀)

private lemma clockShiftOp_dual_singleton_inv
    (ξ₀ : PontryaginDual QuantumHarmonic.FiniteWeylPhase) :
    QuantumHarmonic.invQuantumFourier QuantumHarmonic.isHeisenbergMultiplier_clockShift
        QuantumHarmonic.isTopIrreducible_clockShift
        QuantumHarmonic.isSquareIntegrableProjRep_clockShift
        (Set.indicator {ξ₀} (fun _ ↦ (clockShiftDualMeasure.real {ξ₀} : ℂ)⁻¹))
        (integrable_singleton_indicator ξ₀ _) =
      QuantumHarmonic.isHeisenbergMultiplier_clockShift.dualOp ξ₀ := by
  ext v
  rw [QuantumHarmonic.invQuantumFourier_apply]
  have hind : (fun ξ : PontryaginDual QuantumHarmonic.FiniteWeylPhase ↦
      (Set.indicator {ξ₀} (fun _ ↦ (clockShiftDualMeasure.real {ξ₀} : ℂ)⁻¹) ξ) •
        QuantumHarmonic.isHeisenbergMultiplier_clockShift.dualOp ξ v) =
      Set.indicator {ξ₀} (fun _ ↦ (clockShiftDualMeasure.real {ξ₀} : ℂ)⁻¹ •
        QuantumHarmonic.isHeisenbergMultiplier_clockShift.dualOp ξ₀ v) := by
    ext ξ
    by_cases h : ξ = ξ₀
    · subst h; simp
    · simp [h]
  rw [hind, integral_indicator_const _ (measurableSet_singleton_pontryaginDual_clockShift ξ₀),
    ← Complex.coe_smul, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (clockShiftDualMeasure_real_singleton_pos ξ₀).ne'),
    one_smul]

/-- Construct the spectral Barron operator corresponding to the single finite-Weyl shift
`isHeisenbergMultiplier_clockShift.dualOp ξ₀` with normalized point-mass symbol at `ξ₀`. -/
def clockShiftBarron (ξ₀ : PontryaginDual QuantumHarmonic.FiniteWeylPhase)
    (γ : PontryaginDual QuantumHarmonic.FiniteWeylPhase → ℝ) (hγ : IsBarronWeight γ) (s : ℝ) :
    SpectralBarronSpace QuantumHarmonic.isHeisenbergMultiplier_clockShift
      QuantumHarmonic.isTopIrreducible_clockShift
      QuantumHarmonic.isSquareIntegrableProjRep_clockShift γ hγ s :=
  let c : ℂ := (clockShiftDualMeasure.real {ξ₀} : ℂ)⁻¹
  SpectralBarronSpace.mkOfWeightedSymbol QuantumHarmonic.isHeisenbergMultiplier_clockShift
    QuantumHarmonic.isTopIrreducible_clockShift
    QuantumHarmonic.isSquareIntegrableProjRep_clockShift γ hγ s
    ((memLp_one_iff_integrable.mpr (integrable_singleton_indicator ξ₀ c)).toLp _)
    ((integrable_singleton_indicator ξ₀ (barronSymbolWeight γ s ξ₀ * c)).congr (by
      filter_upwards [(memLp_one_iff_integrable.mpr
        (integrable_singleton_indicator ξ₀ c)).coeFn_toLp] with ξ hξ
      rw [hξ]
      by_cases h : ξ = ξ₀
      · subst h; simp [c]
      · simp [h]))

@[simp, grind =]
theorem toContinuousLinearMap_clockShiftBarron
    (ξ₀ : PontryaginDual QuantumHarmonic.FiniteWeylPhase)
    (γ : PontryaginDual QuantumHarmonic.FiniteWeylPhase → ℝ) (hγ : IsBarronWeight γ) (s : ℝ) :
    (clockShiftBarron ξ₀ γ hγ s).toContinuousLinearMap =
      QuantumHarmonic.isHeisenbergMultiplier_clockShift.dualOp ξ₀ := by
  dsimp only [clockShiftBarron]
  rw [SpectralBarronSpace.toContinuousLinearMap_mkOfWeightedSymbol,
    QuantumHarmonic.invQuantumFourierL1_toLp _ _ _ (integrable_singleton_indicator ξ₀ _),
    clockShiftOp_dual_singleton_inv]

theorem fourierSymbol_clockShiftBarron
    (ξ₀ : PontryaginDual QuantumHarmonic.FiniteWeylPhase)
    (γ : PontryaginDual QuantumHarmonic.FiniteWeylPhase → ℝ) (hγ : IsBarronWeight γ) (s : ℝ) :
    ((clockShiftBarron ξ₀ γ hγ s).fourierSymbol :
      PontryaginDual QuantumHarmonic.FiniteWeylPhase → ℂ) =ᵐ[clockShiftDualMeasure]
      Set.indicator {ξ₀} (fun _ ↦ (clockShiftDualMeasure.real {ξ₀} : ℂ)⁻¹) := by
  dsimp only [clockShiftBarron]
  rw [SpectralBarronSpace.fourierSymbol_mkOfWeightedSymbol]
  exact (memLp_one_iff_integrable.mpr (integrable_singleton_indicator ξ₀ _)).coeFn_toLp

theorem norm_clockShiftBarron
    (ξ₀ : PontryaginDual QuantumHarmonic.FiniteWeylPhase)
    (γ : PontryaginDual QuantumHarmonic.FiniteWeylPhase → ℝ) (hγ : IsBarronWeight γ) (s : ℝ) :
    ‖clockShiftBarron ξ₀ γ hγ s‖ = (1 + γ ξ₀ ^ 2) ^ (s / 2) := by
  rw [(clockShiftBarron ξ₀ γ hγ s).norm_eq_integral]
  have hae : (fun ξ : PontryaginDual QuantumHarmonic.FiniteWeylPhase ↦
        barronSymbolWeight γ s ξ *
          ‖((clockShiftBarron ξ₀ γ hγ s).fourierSymbol :
            PontryaginDual QuantumHarmonic.FiniteWeylPhase → ℂ) ξ‖) =ᵐ[
        clockShiftDualMeasure]
      Set.indicator {ξ₀}
        (fun _ ↦ barronSymbolWeight γ s ξ₀ * (clockShiftDualMeasure.real {ξ₀})⁻¹) := by
    filter_upwards [fourierSymbol_clockShiftBarron ξ₀ γ hγ s] with ξ hξ
    rw [hξ]
    by_cases h : ξ = ξ₀
    · subst h
      simp [norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (clockShiftDualMeasure_real_singleton_pos ξ).le]
    · simp [h]
  rw [integral_congr_ae hae,
    integral_indicator_const _ (measurableSet_singleton_pontryaginDual_clockShift ξ₀),
    smul_eq_mul, mul_left_comm,
    mul_inv_cancel₀ (clockShiftDualMeasure_real_singleton_pos ξ₀).ne',
    mul_one, barronSymbolWeight_apply]

/-- Non-subadditive positive symmetric weight on `PontryaginDual QuantumHarmonic.FiniteWeylPhase`
taking value `10` at the product character `(1, 1)` and its inverse `(2, 2)`, and `1` elsewhere. -/
def nonSubadditiveClockShiftWeight
    (ξ : PontryaginDual QuantumHarmonic.FiniteWeylPhase) : ℝ :=
  let ξ₁₂ := QuantumHarmonic.isHeisenbergMultiplier_clockShift.symplecticEquiv
    (Multiplicative.ofAdd ((1 : ZMod 3), (1 : ZMod 3)))
  Set.indicator ({ξ₁₂} ∪ {ξ₁₂⁻¹}) (fun _ ↦ (9 : ℝ)) ξ + 1

theorem nonSubadditiveClockShiftWeight_def :
    nonSubadditiveClockShiftWeight =
      fun ξ : PontryaginDual QuantumHarmonic.FiniteWeylPhase ↦
        let ξ₁₂ := QuantumHarmonic.isHeisenbergMultiplier_clockShift.symplecticEquiv
          (Multiplicative.ofAdd ((1 : ZMod 3), (1 : ZMod 3)))
        Set.indicator ({ξ₁₂} ∪ {ξ₁₂⁻¹}) (fun _ ↦ (9 : ℝ)) ξ + 1 := by rfl

@[simp, grind =]
theorem nonSubadditiveClockShiftWeight_apply
    (ξ : PontryaginDual QuantumHarmonic.FiniteWeylPhase) :
    nonSubadditiveClockShiftWeight ξ =
      let ξ₁₂ := QuantumHarmonic.isHeisenbergMultiplier_clockShift.symplecticEquiv
        (Multiplicative.ofAdd ((1 : ZMod 3), (1 : ZMod 3)))
      Set.indicator ({ξ₁₂} ∪ {ξ₁₂⁻¹}) (fun _ ↦ (9 : ℝ)) ξ + 1 := by rfl

/-- `nonSubadditiveClockShiftWeight` satisfies `IsBarronWeight` (measurable and strictly positive).
-/
theorem isBarronWeight_nonSubadditiveClockShiftWeight :
    IsBarronWeight nonSubadditiveClockShiftWeight := by
  refine ⟨?_, fun ξ ↦ ?_⟩
  · let ξ₁₂ := QuantumHarmonic.isHeisenbergMultiplier_clockShift.symplecticEquiv
      (Multiplicative.ofAdd ((1 : ZMod 3), (1 : ZMod 3)))
    have hmeas : MeasurableSet ({ξ₁₂} ∪ {ξ₁₂⁻¹} :
        Set (PontryaginDual QuantumHarmonic.FiniteWeylPhase)) :=
      (measurableSet_singleton_pontryaginDual_clockShift ξ₁₂).union
        (measurableSet_singleton_pontryaginDual_clockShift ξ₁₂⁻¹)
    rw [nonSubadditiveClockShiftWeight_def]
    exact (measurable_const.indicator hmeas).add measurable_const
  · rw [nonSubadditiveClockShiftWeight_apply]
    let ξ₁₂ := QuantumHarmonic.isHeisenbergMultiplier_clockShift.symplecticEquiv
      (Multiplicative.ofAdd ((1 : ZMod 3), (1 : ZMod 3)))
    have hnn : 0 ≤ Set.indicator ({ξ₁₂} ∪ {ξ₁₂⁻¹}) (fun _ ↦ (9 : ℝ)) ξ :=
      Set.indicator_nonneg (fun _ _ ↦ by norm_num) _
    linarith

/-- **Erratum counterexample for Theorem 3.8 without subadditivity**: on
`QuantumHarmonic.FiniteWeylPhase` (`(ZMod 3)^2` acting on `EuclideanSpace ℂ (ZMod 3)` via
`clockShiftOp`) with the positive measurable symmetric weight `nonSubadditiveClockShiftWeight` and
`s = 2`, the shift operators `S = dualOp ξ₁` (`ξ₁ = symplecticEquiv (1, 0)`) and `T = dualOp ξ₂`
(`ξ₂ = symplecticEquiv (0, 1)`) satisfy `‖S‖ = 2`, `‖T‖ = 2`, and `S ∘L T = c • dualOp (ξ₁ * ξ₂)`
with `‖c‖ = 1`, whose `𝔟²_γ` norm is `101 > 8 = 2 ^ (2 / 2) * ‖S‖ * ‖T‖`. -/
theorem errata_thm_3_8_counterexample_without_subadditivity :
    let hm := QuantumHarmonic.isHeisenbergMultiplier_clockShift
    let γ := nonSubadditiveClockShiftWeight
    let hγ := isBarronWeight_nonSubadditiveClockShiftWeight
    let ξ₁ := hm.symplecticEquiv (Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3)))
    let ξ₂ := hm.symplecticEquiv (Multiplicative.ofAdd ((0 : ZMod 3), (1 : ZMod 3)))
    let S := clockShiftBarron ξ₁ γ hγ 2
    let T := clockShiftBarron ξ₂ γ hγ 2
    ∃ ST : SpectralBarronSpace hm QuantumHarmonic.isTopIrreducible_clockShift
        QuantumHarmonic.isSquareIntegrableProjRep_clockShift γ hγ 2,
      ST.toContinuousLinearMap = S.toContinuousLinearMap.comp T.toContinuousLinearMap ∧
        ¬ (‖ST‖ ≤ (2 : ℝ) ^ ((2 : ℝ) / 2) * ‖S‖ * ‖T‖) := by
  intro hm γ hγ ξ₁ ξ₂ S T
  have hprod :
      ξ₁ * ξ₂ = hm.symplecticEquiv (Multiplicative.ofAdd ((1 : ZMod 3), (1 : ZMod 3))) := by
    dsimp only [ξ₁, ξ₂]
    rw [← map_mul]
    congr 1
  have h1_ne : ξ₁ ≠ hm.symplecticEquiv (Multiplicative.ofAdd ((1 : ZMod 3), (1 : ZMod 3))) := by
    intro h
    have h' := congrArg (fun x ↦ Multiplicative.toAdd (hm.symplecticEquiv.symm x)) h
    simp only [ξ₁, ContinuousMulEquiv.symm_apply_apply, toAdd_ofAdd] at h'
    exact (by decide : ((1 : ZMod 3), (0 : ZMod 3)) ≠ (1, 1)) h'
  have h1_ne_inv :
      ξ₁ ≠ (hm.symplecticEquiv (Multiplicative.ofAdd ((1 : ZMod 3), (1 : ZMod 3))))⁻¹ := by
    intro h
    have h' := congrArg (fun x ↦ Multiplicative.toAdd (hm.symplecticEquiv.symm x)) h
    simp only [ξ₁, map_inv, ContinuousMulEquiv.symm_apply_apply, toAdd_inv, toAdd_ofAdd] at h'
    exact (by decide : ((1 : ZMod 3), (0 : ZMod 3)) ≠ -(1, 1)) h'
  have h2_ne : ξ₂ ≠ hm.symplecticEquiv (Multiplicative.ofAdd ((1 : ZMod 3), (1 : ZMod 3))) := by
    intro h
    have h' := congrArg (fun x ↦ Multiplicative.toAdd (hm.symplecticEquiv.symm x)) h
    simp only [ξ₂, ContinuousMulEquiv.symm_apply_apply, toAdd_ofAdd] at h'
    exact (by decide : ((0 : ZMod 3), (1 : ZMod 3)) ≠ (1, 1)) h'
  have h2_ne_inv :
      ξ₂ ≠ (hm.symplecticEquiv (Multiplicative.ofAdd ((1 : ZMod 3), (1 : ZMod 3))))⁻¹ := by
    intro h
    have h' := congrArg (fun x ↦ Multiplicative.toAdd (hm.symplecticEquiv.symm x)) h
    simp only [ξ₂, map_inv, ContinuousMulEquiv.symm_apply_apply, toAdd_inv, toAdd_ofAdd] at h'
    exact (by decide : ((0 : ZMod 3), (1 : ZMod 3)) ≠ -(1, 1)) h'
  refine ⟨(hm.dualCocycle ξ₁ ξ₂ : ℂ) • clockShiftBarron (ξ₁ * ξ₂) γ hγ 2, ?_, ?_⟩
  · rw [SpectralBarronSpace.toContinuousLinearMap_smul, toContinuousLinearMap_clockShiftBarron,
      toContinuousLinearMap_clockShiftBarron, toContinuousLinearMap_clockShiftBarron,
      ← ContinuousLinearMap.mul_def, hm.dualOp_mul_eq]
  · rw [norm_smul, Circle.norm_coe, one_mul, norm_clockShiftBarron, norm_clockShiftBarron,
      norm_clockShiftBarron, hprod]
    have hγ1 : γ ξ₁ = 1 := by
      simp only [γ, nonSubadditiveClockShiftWeight_apply]
      rw [Set.indicator_of_notMem (by simp [h1_ne, h1_ne_inv]), zero_add]
    have hγ2 : γ ξ₂ = 1 := by
      simp only [γ, nonSubadditiveClockShiftWeight_apply]
      rw [Set.indicator_of_notMem (by simp [h2_ne, h2_ne_inv]), zero_add]
    have hγ12 :
        γ (hm.symplecticEquiv (Multiplicative.ofAdd ((1 : ZMod 3), (1 : ZMod 3)))) = 10 := by
      simp only [γ, nonSubadditiveClockShiftWeight_apply]
      rw [Set.indicator_of_mem (by simp)]
      norm_num
    rw [hγ1, hγ2, hγ12]
    norm_num

end ClockShiftCounterexample
end AlgebraComposition

end Papers.arxiv_2509_14676
