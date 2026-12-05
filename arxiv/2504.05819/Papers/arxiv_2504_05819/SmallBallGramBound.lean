module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Jirak, Alois Kneip, Alexander
   Meister, Mario Pahl, "Nonparametric local polynomial regression for functional covariates",
   arXiv:2504.05819, https://arxiv.org/abs/2504.05819. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2504_05819.PopDesignMatrix
public import Papers.arxiv_2504_05819.RadialDisintegration
public import Papers.arxiv_2504_05819.SmallBallLogBound

/-!
# Small-Ball Inverse Population Gram Entry Bound (Lemma 3.1)

This module formalizes **Lemma 3.1** of Jirak, Kneip, Meister, and Pahl:
under the conditional radial Lebesgue density condition `HasCondRadialDensityBound` (eq. (3.4)),
the inverse population design Gram entry $u_0 = \mathbf{e}_0^\dagger \mathcal{M}_n^{-1}
\mathbf{e}_0$ satisfies
$$u_0 \le \frac{c_2 \exp(8 c_1 (K - 1)) J^{(8 c_1 + 2)(K - 1)}}{P[X_1 \in \mathcal{N}]}.$$

## Main declarations

* `Papers.arxiv_2504_05819.invDesignZeroEntry_le`: Lemma 3.1.

## Source correspondence

* Section 3, Lemma 3.1 (`main.tex`, lines 173–195) and Section 5 (`main.tex`, lines 366–401).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2504_05819

section SmallBallBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Lemma 3.1**: Under the conditional radial Lebesgue density condition
`HasCondRadialDensityBound` with constants $c_1, c_2 > 0$,
$u_0 \le c_2 \exp(8 c_1 (K - 1)) J^{(8 c_1 + 2)(K - 1)} / P[X_1 \in \mathcal{N}]$. -/
theorem invDesignZeroEntry_le [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {J K : ℕ} (hJ : 2 ≤ J) (hK : 1 ≤ K)
    (normLam : EuclideanSpace ℝ (Fin J) → ℝ)
    (hnorm_meas : Measurable normLam)
    (hnorm_zero : ∀ v, normLam v = 0 → v = 0)
    (x : H) (φ : HilbertBasis ℕ ℝ H) (δ : ℝ)
    (X₁ : Ω → H) (hX₁ : Measurable X₁)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcond : HasCondRadialDensityBound P normLam x φ δ X₁ c₁ c₂)
    (hM : (popDesignMatrix P x φ J K δ X₁).PosDef)
    (hball : 0 < P.real (X₁ ⁻¹' localBall x δ)) :
    invDesignZeroEntry P x φ J K hK δ X₁ ≤
      c₂ * Real.exp (8 * c₁ * ((K : ℝ) - 1)) * (J : ℝ) ^ ((8 * c₁ + 2) * ((K : ℝ) - 1)) /
        P.real (X₁ ⁻¹' localBall x δ) := by
  have hint := integrable_localBall_monomialVal_mul P x φ J K δ hX₁
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by positivity
  obtain ⟨α, hα0, hquad⟩ := exists_coeff_eq_inv_invDesignZeroEntry P x φ J K hK δ X₁ hM
  rw [HasCondRadialDensityBound_def] at hcond
  obtain ⟨p, hp_meas, hp_nonneg, hp_zero, hp_one, hp_disint, hp_prob⟩ := hcond
  let V : Ω → EuclideanSpace ℝ (Fin J) := fun ω ↦ normedCoordProj normLam x φ (X₁ ω)
  let R : Ω → ℝ := fun ω ↦ normLam (coordProj x φ J (X₁ ω))
  let Φ : Ω → ℝ := fun ω ↦ condSmallBallProb P normLam x φ δ X₁ ω
  let E : Set Ω := {ω | ∀ t > 0, t * p ω t ≤ c₁ * (J : ℝ)}
  have hcoord_eq : ∀ w : H, coordProj x φ J w =
      ∑ l : Fin J, ⟪w - x, φ l.val⟫_ℝ • EuclideanSpace.single l (1 : ℝ) := by
    intro w
    ext i
    rw [coordProj_apply]
    simp [Pi.single_apply]
  have hcoord_cont : Continuous (coordProj x φ J) := by
    rw [funext hcoord_eq]
    induction (Finset.univ : Finset (Fin J)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert l s hl ih =>
      simp_rw [Finset.sum_insert hl]
      exact ((Continuous.inner (𝕜 := ℝ) (continuous_id.sub continuous_const)
        continuous_const).smul continuous_const).add ih
  have hR_meas : Measurable R := hnorm_meas.comp (hcoord_cont.measurable.comp hX₁)
  have hV_meas : Measurable V := by
    simp only [V, normedCoordProj_def]
    exact Measurable.smul hR_meas.inv (hcoord_cont.measurable.comp hX₁)
  have hm₀_le : dirSigmaAlgebra normLam x φ X₁ ≤ ‹MeasurableSpace Ω› := by
    rw [dirSigmaAlgebra_def, ← BorelSpace.measurable_eq]
    exact hV_meas.comap_le
  have hE_m₀ : MeasurableSet[dirSigmaAlgebra normLam x φ X₁] E := by
    have h1 := hp_meas (measurableSet_singleton True)
    have heq : ((fun ω ↦ ∀ t > 0, t * p ω t ≤ c₁ * (J : ℝ)) ⁻¹' {True}) = E := by
      ext ω; simp [E]
    rwa [heq] at h1
  have hE_meas : MeasurableSet E := hm₀_le _ hE_m₀
  have hball_meas : MeasurableSet (X₁ ⁻¹' localBall x δ) := hX₁ (measurableSet_localBall x δ)
  have hΦ_nonneg : 0 ≤ᵐ[P] Φ := by
    dsimp only [Φ]
    rw [condSmallBallProb_def]
    exact MeasureTheory.condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
      indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  -- Step 1: disintegrate for `1_U(V ω) * 1_A(R ω)` over `ω ∈ E`
  have hdisint_rect : ∀ (U : Set (EuclideanSpace ℝ (Fin J))) (A : Set ℝ),
      MeasurableSet U → MeasurableSet A →
      (∫⁻ ω in E, ENNReal.ofReal (Φ ω) *
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p ω t) * (U ×ˢ A).indicator 1 (V ω, t)) ∂P) =
      ∫⁻ ω in E, ENNReal.ofReal ((localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X₁ ω)) *
        (U ×ˢ A).indicator 1 (V ω, R ω) ∂P := by
    intro U A hU hA
    have hVU_m₀ : MeasurableSet[dirSigmaAlgebra normLam x φ X₁] (V ⁻¹' U) := by
      rw [dirSigmaAlgebra_def, ← BorelSpace.measurable_eq]
      exact ⟨U, hU, rfl⟩
    have hB_m₀ : MeasurableSet[dirSigmaAlgebra normLam x φ X₁] (E ∩ V ⁻¹' U) := hE_m₀.inter hVU_m₀
    have hB_meas : MeasurableSet (E ∩ V ⁻¹' U) := hm₀_le _ hB_m₀
    have hf_int : Integrable (fun ω ↦ (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X₁ ω) *
        A.indicator (fun _ ↦ (1 : ℝ)) (R ω)) P := by
      refine Integrable.of_bound
        (((measurable_const.indicator (measurableSet_localBall x δ)).comp hX₁).mul
          ((measurable_const.indicator hA).comp hR_meas)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
      have h1 : (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X₁ ω) ≤ 1 := by
        by_cases hx : X₁ ω ∈ localBall x δ <;> simp [hx]
      have h2 : A.indicator (fun _ ↦ (1 : ℝ)) (R ω) ≤ 1 := by
        by_cases hR : R ω ∈ A <;> simp [hR]
      have h0a : 0 ≤ (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X₁ ω) :=
        indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have h0b : 0 ≤ A.indicator (fun _ ↦ (1 : ℝ)) (R ω) :=
        indicator_nonneg (fun _ _ ↦ zero_le_one) _
      nlinarith
    have hce := MeasureTheory.setIntegral_condExp hm₀_le hf_int hB_m₀
    have hae_set : (fun ω ↦ Φ ω * ∫ t in A, p ω t) =ᵐ[P.restrict (E ∩ V ⁻¹' U)]
        P[(fun ω ↦ (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X₁ ω) *
          A.indicator (fun _ ↦ (1 : ℝ)) (R ω)) | dirSigmaAlgebra normLam x φ X₁] :=
      ae_restrict_of_ae (hp_disint A hA)
    have hint_eq : (∫ ω in E ∩ V ⁻¹' U, Φ ω * (∫ t in A, p ω t) ∂P) =
        ∫ ω in E ∩ V ⁻¹' U, (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X₁ ω) *
          A.indicator (fun _ ↦ (1 : ℝ)) (R ω) ∂P := by
      rw [integral_congr_ae hae_set, hce]
    have h_lhs_nonneg : ∀ᵐ ω ∂P.restrict (E ∩ V ⁻¹' U), 0 ≤ Φ ω * ∫ t in A, p ω t := by
      filter_upwards [ae_restrict_of_ae hΦ_nonneg] with ω hω
      exact mul_nonneg hω (setIntegral_nonneg hA fun t _ ↦ hp_nonneg ω t)
    have h_lhs_int : IntegrableOn (fun ω ↦ Φ ω * ∫ t in A, p ω t) (E ∩ V ⁻¹' U) P :=
      integrable_condExp.integrableOn.congr_fun_ae hae_set.symm
    have h_ofReal : (∫⁻ ω in E ∩ V ⁻¹' U, ENNReal.ofReal (Φ ω * ∫ t in A, p ω t) ∂P) =
        ∫⁻ ω in E ∩ V ⁻¹' U, ENNReal.ofReal ((localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X₁ ω) *
          A.indicator (fun _ ↦ (1 : ℝ)) (R ω)) ∂P := by
      rw [← ofReal_integral_eq_lintegral_ofReal h_lhs_int h_lhs_nonneg,
        ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
          (Filter.Eventually.of_forall fun ω ↦ mul_nonneg
            (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            (indicator_nonneg (fun _ _ ↦ zero_le_one) _)), hint_eq]
    rw [← lintegral_indicator hB_meas, ← lintegral_indicator hB_meas] at h_ofReal
    rw [← lintegral_indicator hE_meas, ← lintegral_indicator hE_meas]
    refine (lintegral_congr fun ω ↦ ?_).trans (h_ofReal.trans (lintegral_congr fun ω ↦ ?_))
    · by_cases hωE : ω ∈ E
      · by_cases hωU : V ω ∈ U
        · have hmem : ω ∈ E ∩ V ⁻¹' U := ⟨hωE, hωU⟩
          simp only [hωE, hmem, indicator_of_mem]
          by_cases hΦ0 : Φ ω ≤ 0
          · simp [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hΦ0
              (setIntegral_nonneg hA fun t _ ↦ hp_nonneg ω t)), hΦ0]
          · push Not at hΦ0
            have hp_intA : IntegrableOn (p ω) A volume := by
              have hp1 := hp_one ω hΦ0
              have hp_int0 : IntegrableOn (p ω) (Ioi 0) volume := by
                by_contra hnot0; rw [integral_undef hnot0] at hp1; exact zero_ne_one hp1
              have hp_int_univ : Integrable (p ω) volume := by
                rw [← MeasureTheory.integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
                exact ((integrableOn_zero).congr_fun
                  (fun t ht ↦ (hp_zero ω t ht).symm) measurableSet_Iic).union hp_int0
              exact hp_int_univ.integrableOn
            have hA_eq : ENNReal.ofReal (∫ t in A, p ω t) =
                ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p ω t) * (U ×ˢ A).indicator 1 (V ω, t) := by
              rw [ofReal_integral_eq_lintegral_ofReal hp_intA
                (Filter.Eventually.of_forall fun t ↦ hp_nonneg ω t),
                ← lintegral_indicator hA, ← lintegral_indicator measurableSet_Ioi]
              refine lintegral_congr fun t ↦ ?_
              by_cases ht0 : 0 < t <;> by_cases htA : t ∈ A <;> simp [hωU, ht0, htA]
              simp [hp_zero ω t (not_lt.mp ht0)]
            rw [ENNReal.ofReal_mul (le_of_lt hΦ0), hA_eq]
        · have hnot : ω ∉ E ∩ V ⁻¹' U := fun h ↦ hωU h.2
          simp [hωE, hωU, hnot]
      · have hnot : ω ∉ E ∩ V ⁻¹' U := fun h ↦ hωE h.1
        simp [hωE, hnot]
    · by_cases hωE : ω ∈ E
      · by_cases hωU : V ω ∈ U
        · have hmem : ω ∈ E ∩ V ⁻¹' U := ⟨hωE, hωU⟩
          by_cases hRA : R ω ∈ A <;> simp [hωE, hmem, hωU, hRA]
        · have hnot : ω ∉ E ∩ V ⁻¹' U := fun h ↦ hωU h.2
          simp [hωE, hωU, hnot]
      · have hnot : ω ∉ E ∩ V ⁻¹' U := fun h ↦ hωE h.1
        simp [hωE, hnot]
  have haem_A : ∀ (A : Set ℝ), MeasurableSet A →
      AEMeasurable (fun ω ↦ ENNReal.ofReal (Φ ω) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p ω t) * A.indicator 1 t) (P.restrict E) := by
    intro A hA
    have hae : (fun ω ↦ ENNReal.ofReal (Φ ω) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p ω t) * A.indicator 1 t) =ᵐ[P.restrict E]
        fun ω ↦ ENNReal.ofReal
          (P[(fun ω' ↦ (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X₁ ω') *
            A.indicator (fun _ ↦ (1 : ℝ)) (R ω')) | dirSigmaAlgebra normLam x φ X₁] ω) := by
      filter_upwards [ae_restrict_of_ae hΦ_nonneg, ae_restrict_of_ae (hp_disint A hA)] with
        ω hΦ0 hdis
      simp only [Pi.zero_apply] at hΦ0
      rw [← hdis]
      rcases eq_or_lt_of_le hΦ0 with h0 | hpos
      · change ENNReal.ofReal (Φ ω) * _ = ENNReal.ofReal (Φ ω * _)
        rw [← h0, zero_mul, ENNReal.ofReal_zero, zero_mul]
      · have hp_intA : IntegrableOn (p ω) A volume := by
          have hp1 := hp_one ω hpos
          have hp_int0 : IntegrableOn (p ω) (Ioi 0) volume := by
            by_contra hnot0; rw [integral_undef hnot0] at hp1; exact zero_ne_one hp1
          have hp_int_univ : Integrable (p ω) volume := by
            rw [← MeasureTheory.integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
            exact ((integrableOn_zero).congr_fun
              (fun t ht ↦ (hp_zero ω t ht).symm) measurableSet_Iic).union hp_int0
          exact hp_int_univ.integrableOn
        rw [ENNReal.ofReal_mul hΦ0,
          ofReal_integral_eq_lintegral_ofReal hp_intA
            (Filter.Eventually.of_forall fun t ↦ hp_nonneg ω t),
          ← lintegral_indicator hA, ← lintegral_indicator measurableSet_Ioi]
        congr 1
        refine lintegral_congr fun t ↦ ?_
        by_cases ht0 : 0 < t <;> by_cases htA : t ∈ A <;> simp [ht0, htA]
        simp [hp_zero ω t (not_lt.mp ht0)]
    exact (ENNReal.measurable_ofReal.comp
      (MeasureTheory.stronglyMeasurable_condExp.mono hm₀_le).measurable).aemeasurable.congr
      hae.symm
  -- Step 2: lift to continuous non-negative `G(v, t)` via `lintegral_condDensity_continuous_ge`
  let G : EuclideanSpace ℝ (Fin J) × ℝ → ℝ := fun z ↦
    ((univariateDirPoly α (fun l ↦ z.1 l)).eval (z.2 : ℂ)).re ^ 2
  have hG_cont : Continuous G := by
    have hcoord_l_cont : ∀ l : Fin J,
        Continuous fun z : EuclideanSpace ℝ (Fin J) × ℝ ↦ z.1 l := by
      intro l
      have heq : (fun z : EuclideanSpace ℝ (Fin J) × ℝ ↦ z.1 l) =
          fun z ↦ ⟪z.1, EuclideanSpace.single l (1 : ℝ)⟫_ℝ := by
        ext z
        simp [EuclideanSpace.inner_single_right]
      rw [heq]
      exact continuous_fst.inner continuous_const
    have hprod : ∀ k : multiIndexSet J K,
        Continuous fun z : EuclideanSpace ℝ (Fin J) × ℝ ↦
          ∏ l : Fin J, (z.2 * z.1 l) ^ (k.1 l) := by
      intro k
      induction (Finset.univ : Finset (Fin J)) using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert l s hl ih =>
        simp_rw [Finset.prod_insert hl]
        exact ((continuous_snd.mul (hcoord_l_cont l)).pow (k.1 l)).mul ih
    have h1 : Continuous fun z : EuclideanSpace ℝ (Fin J) × ℝ ↦
        ∑ k ∈ (multiIndexSet J K).attach, α k * ∏ l : Fin J, (z.2 * z.1 l) ^ (k.1 l) := by
      induction (multiIndexSet J K).attach using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert k s hk ih =>
        simp_rw [Finset.sum_insert hk]
        exact (continuous_const.mul (hprod k)).add ih
    have hG_eq : G = fun z : EuclideanSpace ℝ (Fin J) × ℝ ↦
        (∑ k ∈ (multiIndexSet J K).attach, α k * ∏ l : Fin J, (z.2 * z.1 l) ^ (k.1 l)) ^ 2 := by
      ext z
      dsimp [G]
      rw [univariateDirPoly_eval_real]
      rfl
    rw [hG_eq]
    exact h1.pow 2
  have hp_aem : ∀ ω, 0 < Φ ω →
      AEMeasurable (fun t ↦ ENNReal.ofReal (p ω t)) (volume.restrict (Ioi (0 : ℝ))) := by
    intro ω hΦ0
    have hp1 := hp_one ω hΦ0
    have hp_int0 : IntegrableOn (p ω) (Ioi 0) volume := by
      by_contra hnot0; rw [integral_undef hnot0] at hp1; exact zero_ne_one hp1
    exact hp_int0.aemeasurable.ennreal_ofReal
  have hG_disint := lintegral_condDensity_continuous_ge P hE_meas hV_meas hR_meas
    ((measurable_const.indicator (measurableSet_localBall x δ)).comp hX₁)
    hp_aem hdisint_rect haem_A hG_cont
  -- Step 3: apply pointwise radial Jensen bound and integrate over `E`
  set C_low := Real.exp (2 * ((K : ℝ) - 1) * (-4 * c₁ - (4 * c₁ + 1) * Real.log J))
  have hC_low_pos : 0 < C_low := Real.exp_pos _
  have h_inner_ge : ∀ ω ∈ E, ENNReal.ofReal (Φ ω) * ENNReal.ofReal C_low ≤
      ENNReal.ofReal (Φ ω) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p ω t) * ENNReal.ofReal (G (V ω, t)) := by
    intro ω hωE
    by_cases hΦ0 : Φ ω ≤ 0
    · simp [ENNReal.ofReal_of_nonpos hΦ0]
    · push Not at hΦ0
      gcongr
      have hcongr : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p ω t) * ENNReal.ofReal (G (V ω, t))) =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (G (V ω, t) * p ω t) := by
        refine lintegral_congr fun t ↦ ?_
        rw [← ENNReal.ofReal_mul (hp_nonneg ω t), mul_comm]
      rw [hcongr]
      exact lintegral_dirPoly_sq_mul_density_ge hJ hK hc₁ hα0 (fun l ↦ (V ω) l)
        (hp_nonneg ω) (hp_one ω hΦ0) hωE
  have h_e_mass : ENNReal.ofReal (P.real (X₁ ⁻¹' localBall x δ) / c₂) ≤
      ∫⁻ ω in E, ENNReal.ofReal (Φ ω) ∂P := by
    have hind_int : Integrable ((localBall x δ).indicator (fun _ ↦ (1 : ℝ)) ∘ X₁) P := by
      refine Integrable.of_bound
        ((measurable_const.indicator (measurableSet_localBall x δ)).comp hX₁).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [Function.comp_apply, Real.norm_eq_abs]
      by_cases h : X₁ ω ∈ localBall x δ <;> simp [h]
    have hce_univ := MeasureTheory.setIntegral_condExp hm₀_le hind_int hE_m₀
    have h_eq1 : (∫ ω in E, Φ ω ∂P) = P.real ((X₁ ⁻¹' localBall x δ) ∩ E) := by
      dsimp only [Φ]
      rw [condSmallBallProb_def]
      rw [hce_univ, ← MeasureTheory.integral_indicator hE_meas,
        ← MeasureTheory.integral_indicator_one (hball_meas.inter hE_meas)]
      congr 1; ext ω
      by_cases hωE : ω ∈ E <;> by_cases hωB : X₁ ω ∈ localBall x δ <;> simp [hωE, hωB]
    have h_ofReal_E : (∫⁻ ω in E, ENNReal.ofReal (Φ ω) ∂P) = ENNReal.ofReal (∫ ω in E, Φ ω ∂P) := by
      refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_restrict_of_ae hΦ_nonneg)).symm
      dsimp only [Φ]
      rw [condSmallBallProb_def]
      exact (integrable_condExp (μ := P)).integrableOn
    rw [h_ofReal_E, h_eq1]
    exact ENNReal.ofReal_le_ofReal hp_prob
  have h_poly_eq : ∀ ω, localPolyEval x φ J K α (X₁ ω) ^ 2 = G (V ω, R ω) := by
    intro ω
    dsimp [G]
    rw [univariateDirPoly_eval_real, localPolyEval_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [monomialVal_def]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    congr 1
    by_cases hR0 : R ω = 0
    · have hcp0 : coordProj x φ J (X₁ ω) = 0 := hnorm_zero _ hR0
      have hcoord0 : ⟪X₁ ω - x, φ l.val⟫_ℝ = 0 := by
        simpa [coordProj_apply] using congr_arg (fun f : EuclideanSpace ℝ (Fin J) ↦ f l) hcp0
      simp [hR0, hcoord0]
    · simp [V, R, normedCoordProj_def, coordProj_apply, mul_inv_cancel_left₀ hR0]
  have h_quad_int : Integrable (fun ω ↦ (localBall x δ).indicator
      (fun _ ↦ localPolyEval x φ J K α (X₁ ω) ^ 2) (X₁ ω)) P := by
    have hcongr : (fun ω ↦ (localBall x δ).indicator
        (fun _ ↦ localPolyEval x φ J K α (X₁ ω) ^ 2) (X₁ ω)) =
        fun ω ↦ ∑ k : multiIndexSet J K, ∑ k' : multiIndexSet J K,
          α k * (α k' * (localBall x δ).indicator
            (fun _ ↦ monomialVal x φ J (X₁ ω) k.1 * monomialVal x φ J (X₁ ω) k'.1) (X₁ ω)) := by
      ext ω
      by_cases hω : X₁ ω ∈ localBall x δ
      · simp only [hω, indicator_of_mem, localPolyEval_def, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ by ring
      · simp [hω]
    rw [hcongr]
    exact MeasureTheory.integrable_finsetSum _ fun k _ ↦
      MeasureTheory.integrable_finsetSum _ fun k' _ ↦ ((hint k k').const_mul _).const_mul _
  have h_low_le_quad : ENNReal.ofReal ((P.real (X₁ ⁻¹' localBall x δ) / c₂) * C_low) ≤
      ENNReal.ofReal (dotProduct α (popDesignMatrix P x φ J K δ X₁ *ᵥ α)) := by
    have h1 : ENNReal.ofReal ((P.real (X₁ ⁻¹' localBall x δ) / c₂) * C_low) ≤
        ∫⁻ ω in E, ENNReal.ofReal (Φ ω) * ENNReal.ofReal C_low ∂P := by
      have hmeas_Φ : Measurable fun ω ↦ ENNReal.ofReal (Φ ω) := by
        refine ENNReal.measurable_ofReal.comp ?_
        rw [show Φ = condSmallBallProb P normLam x φ δ X₁ from rfl, condSmallBallProb_def]
        exact (MeasureTheory.stronglyMeasurable_condExp.mono hm₀_le).measurable
      rw [lintegral_mul_const _ hmeas_Φ,
        ENNReal.ofReal_mul (div_nonneg measureReal_nonneg (le_of_lt hc₂))]
      gcongr
    have h2 : (∫⁻ ω in E, ENNReal.ofReal (Φ ω) * ENNReal.ofReal C_low ∂P) ≤
        ∫⁻ ω in E, ENNReal.ofReal ((localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X₁ ω)) *
          ENNReal.ofReal (G (V ω, R ω)) ∂P :=
      (setLIntegral_mono' hE_meas h_inner_ge).trans hG_disint
    have h3 : (∫⁻ ω in E, ENNReal.ofReal ((localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (X₁ ω)) *
          ENNReal.ofReal (G (V ω, R ω)) ∂P) ≤
        ENNReal.ofReal (dotProduct α (popDesignMatrix P x φ J K δ X₁ *ᵥ α)) := by
      rw [dotProduct_popDesignMatrix_mulVec P x φ J K δ X₁ hint α α]
      simp_rw [← sq, h_poly_eq]
      rw [ofReal_integral_eq_lintegral_ofReal
        (by simpa [h_poly_eq] using h_quad_int)
        (Filter.Eventually.of_forall fun ω ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
      refine (setLIntegral_le_lintegral E _).trans (lintegral_mono fun ω ↦ ?_)
      by_cases hω : X₁ ω ∈ localBall x δ <;> simp [G, hω]
    exact h1.trans (h2.trans h3)
  have h_real_le : (P.real (X₁ ⁻¹' localBall x δ) / c₂) * C_low ≤
      (invDesignZeroEntry P x φ J K hK δ X₁)⁻¹ := by
    rw [← hquad]
    exact (ENNReal.ofReal_le_ofReal_iff (hM.dotProduct_mulVec_pos (fun h0 ↦ by
      have := congr_fun h0 ⟨0, zero_mem_multiIndexSet hK⟩; simp [hα0] at this)).le).mp h_low_le_quad
  have h_lhs_pos : 0 < (P.real (X₁ ⁻¹' localBall x δ) / c₂) * C_low :=
    mul_pos (div_pos hball hc₂) hC_low_pos
  have h_inv_le := inv_anti₀ h_lhs_pos h_real_le
  rw [inv_inv] at h_inv_le
  have hC_inv : C_low⁻¹ =
      Real.exp (8 * c₁ * ((K : ℝ) - 1)) * (J : ℝ) ^ ((8 * c₁ + 2) * ((K : ℝ) - 1)) := by
    dsimp [C_low]
    rw [← Real.exp_neg, Real.rpow_def_of_pos hJ_pos, ← Real.exp_add]
    congr 1
    ring
  calc
    invDesignZeroEntry P x φ J K hK δ X₁
      ≤ ((P.real (X₁ ⁻¹' localBall x δ) / c₂) * C_low)⁻¹ := h_inv_le
    _ = c₂ * Real.exp (8 * c₁ * ((K : ℝ) - 1)) * (J : ℝ) ^ ((8 * c₁ + 2) * ((K : ℝ) - 1)) /
          P.real (X₁ ⁻¹' localBall x δ) := by
        rw [mul_inv, inv_div, hC_inv]
        ring

end SmallBallBound

end Papers.arxiv_2504_05819
