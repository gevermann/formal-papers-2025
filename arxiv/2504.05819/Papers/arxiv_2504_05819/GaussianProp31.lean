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

public import Mathlib.Analysis.Real.Pi.Bounds
public import Papers.arxiv_2504_05819.GaussianRadialDensity

/-!
# Proposition 3.1: Conditional Radial Density Regularity and Erratum 1 Counterexample

This module proves Proposition 3.1 (`gaussianCovariate_hasCondRadialDensityBound`) for Gaussian
functional covariates under the repaired bandwidth condition $\delta \in (0, 1]$, together with its
general-$\delta$ form (`gaussianCovariate_hasCondRadialDensityBound_general`) and an explicit
counterexample on $L^2([0, 1])$ (`erratum1_prop3_1_counterexample_delta_gt_one`) demonstrating that
the unscaled bound $c_1 = 1 + 2 c_2^*$ fails when $\delta > 1$.

## Main declarations

* `Papers.arxiv_2504_05819.gaussianCovariate_hasCondRadialDensityBound_general`: Proposition 3.1
  for arbitrary $\delta > 0$.
* `Papers.arxiv_2504_05819.gaussianCovariate_hasCondRadialDensityBound`: repaired Proposition 3.1
  for $\delta \in (0, 1]$.
* `Papers.arxiv_2504_05819.erratum1_prop3_1_counterexample_delta_gt_one`: counterexample when
  $\delta > 1$.

## Source correspondence

* Section 3 (`main.tex`, lines 213–220) & Section 5 (`main.tex`, lines 403–439):
  `gaussianCovariate_hasCondRadialDensityBound`.
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology BigOperators Finset ENNReal NNReal lp

namespace Papers.arxiv_2504_05819

section Prop31

/-- Proposition 3.1 (, general $\delta > 0$): for any $\delta > 0$,
$1 \le J$, and $c_2^* > 0$ satisfying $\sup_{j \in \mathbb{N}} \langle y - x, \varphi_j \rangle^2 /
\lambda_j \le c_2^* \delta^2$, the Karhunen–Loève Gaussian covariate $X_1$ satisfies the conditional
radial density condition (3.4) with $c_1 = 1 + 2 c_2^* \max(1, \delta^2)$ and $c_2 = 1$. -/
theorem gaussianCovariate_hasCondRadialDensityBound_general {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) {J : ℕ} (hJ : 1 ≤ J)
    {δ c₂Star : ℝ} (hδ : 0 < δ) (hc₂Star : 0 < c₂Star)
    (hz : ∀ j : ℕ, ⟪G.y - x, φ j⟫_ℝ ^ 2 / G.lam j ≤ c₂Star * δ ^ 2) :
    HasCondRadialDensityBound P (gaussianWeightedNorm (J := J) G.lam) x φ δ G.X₁
      (1 + 2 * c₂Star * max 1 (δ ^ 2)) 1 := by
  let normLam := gaussianWeightedNorm (J := J) G.lam
  let F := tailCDF G x J
  let v : Ω → EuclideanSpace ℝ (Fin J) := fun ω ↦ normedCoordProj normLam x φ (G.X₁ ω)
  let p : Ω → ℝ → ℝ := fun ω t ↦
    radialDensityAt F J δ (v ω) (meanProjection G x (v ω)) t
  have hF_mono : Monotone F := fun u₁ u₂ hu ↦ by
    dsimp only [F]
    rw [tailCDF_def, tailCDF_def]
    exact measureReal_mono (fun ω hω ↦ le_trans hω hu)
  have hF_meas : Measurable F := hF_mono.measurable
  have hF0 : ∀ u, 0 ≤ F u := fun _ ↦ by
    dsimp only [F]; rw [tailCDF_def]; exact measureReal_nonneg
  have hF1 : ∀ u, F u ≤ 1 := fun u ↦ by
    dsimp only [F]
    rw [tailCDF_def, Measure.real]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (subset_univ _)).trans_eq measure_univ)).trans_eq (by simp)
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr (by omega)
  have hc1_ge1 : 1 ≤ 1 + 2 * c₂Star * max 1 (δ ^ 2) := by
    have : 0 ≤ 2 * c₂Star * max 1 (δ ^ 2) := by positivity
    linarith
  have hall_bound : ∀ ω : Ω, ∀ t > 0, t * p ω t ≤ (1 + 2 * c₂Star * max 1 (δ ^ 2)) * (J : ℝ) := by
    intro ω t ht
    dsimp only [p]
    rw [radialDensityAt_def]
    split_ifs with hZ
    · have hv_eq : v ω = dirOfStd G.lam (scaleToStd G.lam (coordProj x φ J (G.X₁ ω))) :=
        normedCoordProj_eq_dirOfStd G.lam_pos x φ (G.X₁ ω)
      have hμ : |meanProjection G x (v ω)| ≤ Real.sqrt (c₂Star * J) * δ := by
        rw [hv_eq]
        exact abs_meanProjection_dirOfStd_le G x hc₂Star hδ hz _
      rw [← mul_div_assoc]
      exact radialKernel_mul_div_le hF_mono hF_meas hF0 hF1 hJ hδ (sq_nonneg _) hc₂Star hμ hZ ht
    · have hexp_le : t * Real.exp (-t) ≤ 1 := by
        have h1 : t + 1 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
        have h2 : t ≤ Real.exp t := by linarith
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos t)]
        exact h2
      have hJ_ge1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
      have hprod_ge1 : 1 ≤ (1 + 2 * c₂Star * max 1 (δ ^ 2)) * (J : ℝ) := by nlinarith
      exact hexp_le.trans hprod_ge1
  rw [HasCondRadialDensityBound_def]
  refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have htrue : (fun ω : Ω ↦ ∀ t > 0, t * p ω t ≤ (1 + 2 * c₂Star * max 1 (δ ^ 2)) * (J : ℝ)) =
        fun _ ↦ True := by
      funext ω; exact propext ⟨fun _ ↦ trivial, fun _ ↦ hall_bound ω⟩
    rw [htrue]
    exact measurable_const
  · intro ω t
    dsimp only [p]
    rw [radialDensityAt_def]
    split_ifs with hZ ht
    · exact div_nonneg (radialKernel_nonneg hF0 _ _ _ _ _) hZ.le
    · exact (Real.exp_pos _).le
    · exact le_rfl
  · intro ω t ht
    dsimp only [p]
    rw [radialDensityAt_def, radialKernel_def]
    split_ifs with hZ ht' <;> simp [not_lt.mpr ht] at *
  · intro ω _
    dsimp only [p]
    simp_rw [radialDensityAt_def]
    split_ifs with hZ
    · rw [integral_div, ← radialNormConst_def, div_self hZ.ne']
    · have hcongr : ∫ t in Ioi (0 : ℝ), (if 0 < t then Real.exp (-t) else 0) =
          ∫ t in Ioi (0 : ℝ), Real.exp (-t) :=
        setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by simp [ht]
      rw [hcongr, integral_exp_neg_Ioi_zero]
  · intro A hA
    exact gaussian_condExp_radial_eq G x hJ hδ hA
  · have huniv : {ω : Ω | ∀ t > 0, t * p ω t ≤ (1 + 2 * c₂Star * max 1 (δ ^ 2)) * (J : ℝ)} =
        univ := by
      ext ω; exact ⟨fun _ ↦ trivial, fun _ ↦ hall_bound ω⟩
    rw [huniv, inter_univ, div_one]

/-- Proposition 3.1 (, repaired for $\delta \in (0, 1]$): under the standing
small-bandwidth condition $0 < \delta \le 1$, $1 \le J$, and
$\sup_{j \in \mathbb{N}} \langle y - x, \varphi_j \rangle^2 / \lambda_j \le c_2^* \delta^2$,
the Karhunen–Loève Gaussian functional covariate $X_1$ satisfies condition (3.4) with
$c_1 = 1 + 2 c_2^*$ and $c_2 = 1$. -/
theorem gaussianCovariate_hasCondRadialDensityBound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) {J : ℕ} (hJ : 1 ≤ J)
    {δ c₂Star : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hc₂Star : 0 < c₂Star)
    (hz : ∀ j : ℕ, ⟪G.y - x, φ j⟫_ℝ ^ 2 / G.lam j ≤ c₂Star * δ ^ 2) :
    HasCondRadialDensityBound P (gaussianWeightedNorm (J := J) G.lam) x φ δ G.X₁
      (1 + 2 * c₂Star) 1 := by
  have hmax : max 1 (δ ^ 2) = 1 := max_eq_left (by nlinarith)
  have h := gaussianCovariate_hasCondRadialDensityBound_general G x hJ hδ hc₂Star hz
  rwa [hmax, mul_one] at h

end Prop31

/-! ### Erratum 1: Counterexample to Proposition 3.1 When $\delta > 1$ -/

section Erratum1Counterexample

private def ceLam (j : ℕ) : ℝ :=
  if j = 0 then 1 else (1 / 2 : ℝ) ^ j

private theorem ceLam_pos (j : ℕ) : 0 < ceLam j := by
  dsimp only [ceLam]; split_ifs <;> positivity

private theorem ceLam_summable : Summable ceLam := by
  rw [← summable_nat_add_iff 1]
  have hs : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  exact hs.congr fun j ↦ by simp [ceLam]

private theorem integral_gaussianReal_std_Iic_zero :
    (ProbabilityTheory.gaussianReal 0 1).real (Iic 0) = 1 / 2 := by
  rw [Measure.real, gaussianReal_apply_eq_integral _ (by norm_num)]
  have hnn : 0 ≤ ∫ x in Iic (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x :=
    setIntegral_nonneg measurableSet_Iic fun x _ ↦
      ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
  rw [ENNReal.toReal_ofReal hnn]
  have hneg :
      ∫ x in Iic (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x =
        ∫ x in Ici (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x : ℝ ↦ (Iic (0 : ℝ)).indicator (ProbabilityTheory.gaussianPDFReal 0 1) x)
    rw [integral_indicator measurableSet_Iic] at hcomp
    rw [← hcomp, ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change (Iic (0 : ℝ)).indicator (ProbabilityTheory.gaussianPDFReal 0 1) (-x) =
      (Ici (0 : ℝ)).indicator (ProbabilityTheory.gaussianPDFReal 0 1) x
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (mem_Iic.mpr (neg_nonpos.mpr hx)),
        indicator_of_mem (mem_Ici.mpr hx), ProbabilityTheory.gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero, neg_sq]
    · rw [indicator_of_notMem (by simp only [mem_Iic, neg_nonpos]; exact hx),
        indicator_of_notMem (by simp only [mem_Ici]; exact hx)]
  have htot :
      (∫ x in Iic (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x) +
        (∫ x in Ici (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x) = 1 := by
    have hsplit := setIntegral_union (s := Iic (0 : ℝ)) (t := Ioi (0 : ℝ))
      (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
    rw [Iic_union_Ioi, setIntegral_univ,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one _ (by norm_num)] at hsplit
    have hIci :
        ∫ x in Ici (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x =
          ∫ x in Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x :=
      setIntegral_congr_set Ioi_ae_eq_Ici.symm
    linarith
  linarith

private def ceModel :
    (Ω : Type) ×' (_ : MeasurableSpace Ω) ×' (P : Measure Ω) ×'
      (_ : IsProbabilityMeasure P) ×' GaussianCovariateData P l2UnitIntervalBasis :=
  mkL2GaussianCovariate ((100 : ℝ) • l2UnitIntervalBasis 0) ceLam_pos ceLam_summable

private theorem ceModel_spec :
    let _ : MeasurableSpace ceModel.fst := ceModel.snd.fst
    ceModel.snd.snd.snd.snd.y = (100 : ℝ) • l2UnitIntervalBasis 0 ∧
      ceModel.snd.snd.snd.snd.lam = ceLam :=
  let _ : MeasurableSpace ceModel.fst := ceModel.snd.fst
  ⟨mkL2GaussianCovariate_y ((100 : ℝ) • l2UnitIntervalBasis 0) ceLam_pos ceLam_summable,
    mkL2GaussianCovariate_lam ((100 : ℝ) • l2UnitIntervalBasis 0) ceLam_pos ceLam_summable⟩

/-- Counterexample (Erratum 1): Proposition 3.1 fails when $\delta > 1$ is allowed without
rescaling $c_1$. On $L^2([0, 1])$ with $\lambda_0 = 1$, $\lambda_j = 2^{-j}$ ($j \ge 1$),
$y = 100 \varphi_0$, $x = 0$, $\delta = 100 > 1$, $J = 2$, and $c_2^* = 1$, condition (3.6) holds
with equality at $j = 0$, yet `HasCondRadialDensityBound` fails for $c_1 = 1 + 2 c_2^* = 3$ and
$c_2 = 1$. -/
theorem erratum1_prop3_1_counterexample_delta_gt_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (G : GaussianCovariateData P l2UnitIntervalBasis),
      (∀ j : ℕ, ⟪G.y - 0, l2UnitIntervalBasis j⟫_ℝ ^ 2 / G.lam j ≤ 1 * (100 : ℝ) ^ 2) ∧
      ¬ HasCondRadialDensityBound P (gaussianWeightedNorm (J := 2) G.lam) 0 l2UnitIntervalBasis
          100 G.X₁ (1 + 2 * 1) 1 := by
  let Ω := ceModel.fst
  let mΩ : MeasurableSpace Ω := ceModel.snd.fst
  let P : Measure Ω := ceModel.snd.snd.fst
  have hP : IsProbabilityMeasure P := ceModel.snd.snd.snd.fst
  let G : GaussianCovariateData P l2UnitIntervalBasis := ceModel.snd.snd.snd.snd
  have hyG : G.y = (100 : ℝ) • l2UnitIntervalBasis 0 := ceModel_spec.1
  have hlamG : G.lam = ceLam := ceModel_spec.2
  refine ⟨Ω, mΩ, P, hP, G, ?_, ?_⟩
  · intro j
    rw [hyG, hlamG, sub_zero, real_inner_smul_left]
    by_cases hj : j = 0
    · subst hj
      rw [real_inner_self_eq_norm_sq, l2UnitIntervalBasis.orthonormal.1 0, one_pow, mul_one]
      simp only [ceLam, ↓reduceIte]
      norm_num
    · rw [l2UnitIntervalBasis.orthonormal.2 (Ne.symm hj), mul_zero]
      norm_num
  · intro hbound
    rw [HasCondRadialDensityBound_def] at hbound
    obtain ⟨p, hp_meas, _, _, _, hp_disint, hp_prob⟩ := hbound
    let normLam := gaussianWeightedNorm (J := 2) G.lam
    let Φ := condSmallBallProb P normLam 0 l2UnitIntervalBasis 100 G.X₁
    let R : Ω → ℝ := fun ω ↦ normLam (coordProj 0 l2UnitIntervalBasis 2 (G.X₁ ω))
    let E : Set Ω := {ω | ∀ t > 0, t * p ω t ≤ (1 + 2 * 1) * (2 : ℝ)}
    let A : Set ℝ := Ioc (99 : ℝ) (1001 / 10)
    have hA : MeasurableSet A := measurableSet_Ioc
    have hcoord_meas : Measurable (coordProj (0 : L2UnitInterval) l2UnitIntervalBasis 2) := by
      have heq_cp : coordProj (0 : L2UnitInterval) l2UnitIntervalBasis 2 =
          WithLp.toLp 2 ∘ fun y : L2UnitInterval ↦ fun l : Fin 2 ↦
            ⟪y - 0, l2UnitIntervalBasis l.val⟫_ℝ := by
        ext y l
        rw [Function.comp_apply, coordProj_apply]
      rw [heq_cp]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun _ : Fin 2 ↦
          (continuous_inner.comp
            ((continuous_id.sub continuous_const).prodMk continuous_const)).measurable)
    have hnorm_meas : Measurable normLam := by
      have heq_nm : normLam = fun v : EuclideanSpace ℝ (Fin 2) ↦
          Real.sqrt (∑ l : Fin 2, ((Real.sqrt (G.lam l.val))⁻¹ * (WithLp.ofLp v) l) ^ 2) := by
        funext v
        dsimp only [normLam]
        rw [gaussianWeightedNorm_apply, weightedCoordNorm_def]
      rw [heq_nm]
      exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun l _ ↦
        (measurable_const.mul
          ((continuous_apply l).comp
            (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))).measurable).pow_const 2)
    have hR_meas : Measurable R := hnorm_meas.comp (hcoord_meas.comp G.measurable_X₁)
    have hm_le : dirSigmaAlgebra normLam 0 l2UnitIntervalBasis G.X₁ ≤ mΩ := by
      rw [dirSigmaAlgebra_def]
      have hdir : Measurable
          (fun ω : Ω ↦ normedCoordProj normLam 0 l2UnitIntervalBasis (G.X₁ ω)) := by
        have heq_ncp :
            (fun ω : Ω ↦ normedCoordProj normLam 0 l2UnitIntervalBasis (G.X₁ ω)) =
              fun ω : Ω ↦ (R ω)⁻¹ • coordProj 0 l2UnitIntervalBasis 2 (G.X₁ ω) := by
          funext ω
          exact normedCoordProj_def normLam 0 l2UnitIntervalBasis (G.X₁ ω)
        rw [heq_ncp]
        exact hR_meas.inv.smul (hcoord_meas.comp G.measurable_X₁)
      exact (BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin 2))).symm ▸ hdir.comap_le
    have hE_m : MeasurableSet[dirSigmaAlgebra normLam 0 l2UnitIntervalBasis G.X₁] E := by
      have hE_eq : E = (fun ω ↦ ∀ t > 0, t * p ω t ≤ (1 + 2 * 1) * (2 : ℕ)) ⁻¹' {True} := by
        ext ω
        simp only [E, mem_ofPred_eq, mem_preimage, mem_singleton_iff, eq_iff_iff, iff_true,
          Nat.cast_ofNat]
      exact hE_eq ▸ hp_meas (measurableSet_singleton True)
    have hE_meas : MeasurableSet E := hm_le E hE_m
    have hball_meas : MeasurableSet (G.X₁ ⁻¹' localBall 0 100) :=
      G.measurable_X₁ (measurableSet_localBall 0 100)
    have hΦ_nonneg : 0 ≤ᵐ[P] Φ := by
      dsimp only [Φ]
      rw [condSmallBallProb_def]
      exact condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
        indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    -- Step 1: On `E`, `∫ t in A, p ω t ≤ 1 / 15`, and `Φ = 0` a.e. outside `E`
    have hint_A_le : ∀ ω ∈ E, ∫ t in A, p ω t ≤ 1 / 15 := by
      intro ω hωE
      by_cases hp_int : IntegrableOn (p ω) A
      · have hpt : ∀ t ∈ A, p ω t ≤ 6 / 99 := by
          intro t ht
          have ht0 : 0 < t := lt_trans (by norm_num) ht.1
          have h1 : t * p ω t ≤ 6 := by
            have := hωE t ht0
            linarith
          have h2 : p ω t ≤ 6 / t := (le_div_iff₀' ht0).mpr h1
          exact h2.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht.1.le)
        have hA_fin : volume A ≠ ∞ := by
          dsimp only [A]
          exact measure_Ioc_lt_top.ne
        have hle := setIntegral_mono_on (f := p ω) (g := fun _ ↦ (6 / 99 : ℝ))
          hp_int (integrableOn_const (C := (6 / 99 : ℝ)) (hs := hA_fin)) hA hpt
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num),
          smul_eq_mul] at hle
        linarith
      · rw [integral_undef hp_int]
        norm_num
    have hΦ_int : Integrable Φ P := by
      dsimp only [Φ]
      rw [condSmallBallProb_def]
      exact integrable_condExp
    have h1_eq : (((localBall (0 : L2UnitInterval) 100).indicator fun _ ↦ (1 : ℝ)) ∘ G.X₁) =
        (G.X₁ ⁻¹' localBall 0 100).indicator (1 : Ω → ℝ) := by
      ext ω; by_cases h : G.X₁ ω ∈ localBall 0 100 <;> simp [h]
    have hΦ_Ec : ∫ ω in Eᶜ, Φ ω ∂P = 0 := by
      have hind_int : Integrable ((localBall (0 : L2UnitInterval) 100).indicator (fun _ ↦ (1 : ℝ)) ∘
          G.X₁) P :=
        Integrable.of_bound
          ((measurable_const.indicator (measurableSet_localBall 0 100)).comp
            G.measurable_X₁).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω ↦ by
            by_cases h : G.X₁ ω ∈ localBall 0 100 <;> simp [h])
      have hce := MeasureTheory.setIntegral_condExp hm_le hind_int hE_m.compl
      dsimp only [Φ]
      rw [condSmallBallProb_def, hce, h1_eq, ← integral_indicator hE_meas.compl,
        Set.indicator_indicator,
        MeasureTheory.integral_indicator_one (hE_meas.compl.inter hball_meas)]
      have hdiff_zero : P.real (G.X₁ ⁻¹' localBall 0 100 ∩ Eᶜ) = 0 := by
        have hpart : P.real (G.X₁ ⁻¹' localBall 0 100 ∩ E) +
            P.real (G.X₁ ⁻¹' localBall 0 100 ∩ Eᶜ) =
            P.real (G.X₁ ⁻¹' localBall 0 100) := by
          have hsdiff := measureReal_inter_add_sdiff (μ := P) (s := G.X₁ ⁻¹' localBall 0 100)
            hE_meas
          rwa [Set.sdiff_eq] at hsdiff
        have hp1 : P.real (G.X₁ ⁻¹' localBall 0 100) ≤
            P.real (G.X₁ ⁻¹' localBall 0 100 ∩ E) := by
          simpa only [div_one, Nat.cast_ofNat] using hp_prob
        have hnn : 0 ≤ P.real (G.X₁ ⁻¹' localBall 0 100 ∩ Eᶜ) := measureReal_nonneg
        linarith
      rw [inter_comm]
      exact hdiff_zero
    have hΦ_ae_Ec : ∀ᵐ ω ∂(P.restrict Eᶜ), Φ ω = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hΦ_nonneg)
        hΦ_int.integrableOn).mp hΦ_Ec
    -- Step 2: Integrate `hp_disint A` to get `P(B_ball ∩ R⁻¹ A) ≤ (1/15) P(B_ball)`
    have hmeas_ball_A :
        P.real (G.X₁ ⁻¹' localBall 0 100 ∩ R ⁻¹' A) ≤
          (1 / 15) * P.real (G.X₁ ⁻¹' localBall 0 100) := by
      have hint_dis := integral_congr_ae (hp_disint A hA)
      rw [integral_condExp hm_le] at hint_dis
      have hset_eq : (fun ω ↦
          (localBall (0 : L2UnitInterval) 100).indicator (fun _ ↦ (1 : ℝ)) (G.X₁ ω) *
            A.indicator (fun _ ↦ (1 : ℝ)) (R ω)) =
          (G.X₁ ⁻¹' localBall 0 100 ∩ R ⁻¹' A).indicator (1 : Ω → ℝ) := by
        ext ω
        by_cases h1 : G.X₁ ω ∈ localBall 0 100 <;> by_cases h2 : R ω ∈ A <;> simp [h1, h2]
      rw [hset_eq, MeasureTheory.integral_indicator_one (hball_meas.inter (hR_meas hA))] at hint_dis
      have hint_lhs : Integrable (fun ω ↦ Φ ω * ∫ t in A, p ω t) P :=
        integrable_condExp.congr (hp_disint A hA).symm
      have hint_rhs : Integrable (fun ω ↦ (1 / 15 : ℝ) * Φ ω) P :=
        hΦ_int.const_mul _
      have hae_le : (fun ω ↦ Φ ω * ∫ t in A, p ω t) ≤ᵐ[P] fun ω ↦ (1 / 15 : ℝ) * Φ ω := by
        have hae_Ec : ∀ᵐ ω ∂P, ω ∈ Eᶜ → Φ ω = 0 :=
          (ae_restrict_iff' hE_meas.compl).mp hΦ_ae_Ec
        filter_upwards [hΦ_nonneg, hae_Ec] with ω hΦ0 hEc
        by_cases hωE : ω ∈ E
        · calc
            Φ ω * ∫ t in A, p ω t ≤ Φ ω * (1 / 15) :=
              mul_le_mul_of_nonneg_left (hint_A_le ω hωE) hΦ0
            _ = (1 / 15) * Φ ω := mul_comm _ _
        · simp [hEc hωE]
      have hΦ_tot : ∫ ω, Φ ω ∂P = P.real (G.X₁ ⁻¹' localBall 0 100) := by
        dsimp only [Φ]
        rw [condSmallBallProb_def, integral_condExp hm_le, h1_eq,
          MeasureTheory.integral_indicator_one hball_meas]
      calc
        P.real (G.X₁ ⁻¹' localBall 0 100 ∩ R ⁻¹' A)
          = ∫ ω, (Φ ω * ∫ t in A, p ω t) ∂P := hint_dis.symm
        _ ≤ ∫ ω, ((1 / 15 : ℝ) * Φ ω) ∂P := integral_mono_ae hint_lhs hint_rhs hae_le
        _ = (1 / 15) * ∫ ω, Φ ω ∂P := integral_const_mul _ _
        _ = (1 / 15) * P.real (G.X₁ ⁻¹' localBall 0 100) := by rw [hΦ_tot]
    -- Step 3: Upper bound `P.real (G.X₁ ⁻¹' localBall 0 100) ≤ 1 / 2`
    have hy0 : ⟪G.y - 0, l2UnitIntervalBasis 0⟫_ℝ = 100 := by
      rw [hyG, sub_zero, real_inner_smul_left, real_inner_self_eq_norm_sq,
        l2UnitIntervalBasis.orthonormal.1 0, one_pow, mul_one]
    have hy1 : ⟪G.y - 0, l2UnitIntervalBasis 1⟫_ℝ = 0 := by
      rw [hyG, sub_zero, real_inner_smul_left,
        l2UnitIntervalBasis.orthonormal.2 (by decide : (0 : ℕ) ≠ 1), mul_zero]
    have hlam0 : G.lam 0 = 1 := by rw [hlamG]; simp only [ceLam, ↓reduceIte]
    have hlam1 : G.lam 1 = 1 / 2 := by
      rw [hlamG]; simp only [ceLam, one_ne_zero, ↓reduceIte, pow_one]
    have hball_le_half : P.real (G.X₁ ⁻¹' localBall 0 100) ≤ 1 / 2 := by
      have hsub : G.X₁ ⁻¹' localBall 0 100 ⊆ {ω | G.eta 0 ω ≤ 0} := by
        intro ω hω
        rw [mem_preimage, mem_localBall_iff] at hω
        have hsq : ‖G.X₁ ω - 0‖ ^ 2 ≤ 100 ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by norm_num)])
        rw [G.norm_sq_sub_eq_tsum 0 ω] at hsq
        have h0_le := (G.summable_coord_sq 0 ω).le_tsum 0 (fun _ _ ↦ sq_nonneg _)
        rw [hy0, hlam0, Real.sqrt_one, one_mul] at h0_le
        simp only [mem_ofPred_eq]
        nlinarith
      have hη0_meas : MeasurableSet {ω | G.eta 0 ω ≤ 0} :=
        measurableSet_le (G.eta_measurable 0) measurable_const
      calc
        P.real (G.X₁ ⁻¹' localBall 0 100)
          ≤ P.real {ω | G.eta 0 ω ≤ 0} := measureReal_mono hsub
        _ = (ProbabilityTheory.gaussianReal 0 1).real (Iic 0) := by
            rw [← (G.eta_law 0).map_eq, Measure.real, Measure.real,
              Measure.map_apply (G.eta_measurable 0) measurableSet_Iic]
            rfl
        _ = 1 / 2 := integral_gaussianReal_std_Iic_zero
    -- Step 4: Lower bound `13 / 160 ≤ P.real (G.X₁ ⁻¹' localBall 0 100 ∩ R ⁻¹' A)`
    let B0 : Set Ω := {ω | G.eta 0 ω ∈ Ioc (-1 : ℝ) (-1 / 4)}
    let B1 : Set Ω := {ω | |G.eta 1 ω| ≤ 2}
    let Btail : Set Ω := {ω | tailAfterJ G 0 2 ω ≤ 40}
    have hB0_meas : MeasurableSet B0 := (G.eta_measurable 0) measurableSet_Ioc
    have hB1_meas : MeasurableSet B1 :=
      measurableSet_le (G.eta_measurable 1).norm measurable_const
    have hBtail_meas : MeasurableSet Btail :=
      measurableSet_le (measurable_tailAfterJ G 0 2) measurable_const
    have hsub_B : B0 ∩ B1 ∩ Btail ⊆ G.X₁ ⁻¹' localBall 0 100 ∩ R ⁻¹' A := by
      intro ω ⟨⟨h0, h1⟩, htail⟩
      simp only [B0, B1, Btail, mem_ofPred_eq, mem_Ioc] at h0 h1 htail
      have hη1_sq : (G.eta 1 ω) ^ 2 ≤ 4 := by
        have hsq4 : (G.eta 1 ω) ^ 2 ≤ (2 : ℝ) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; exact h1)
        linarith
      have hR_sq : R ω ^ 2 = (100 + G.eta 0 ω) ^ 2 + (G.eta 1 ω) ^ 2 := by
        dsimp only [R, normLam]
        rw [gaussianWeightedNorm_apply, weightedCoordNorm_def,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
        simp only [coordProj_apply, G.coord_sub_eq, Fin.val_zero, Fin.val_one, hy0, hy1,
          hlam0, hlam1, Real.sqrt_one, inv_one, one_mul, zero_add]
        have hsqrt2 : (Real.sqrt (1 / 2 : ℝ))⁻¹ * Real.sqrt (1 / 2 : ℝ) = 1 :=
          inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne'
        calc
          (100 + G.eta 0 ω) ^ 2 + ((Real.sqrt (1 / 2))⁻¹ * (Real.sqrt (1 / 2) * G.eta 1 ω)) ^ 2
            = (100 + G.eta 0 ω) ^ 2 +
                (((Real.sqrt (1 / 2))⁻¹ * Real.sqrt (1 / 2)) * G.eta 1 ω) ^ 2 := by ring
          _ = (100 + G.eta 0 ω) ^ 2 + (G.eta 1 ω) ^ 2 := by rw [hsqrt2, one_mul]
      refine ⟨?_, ?_⟩
      · rw [mem_preimage, mem_localBall_iff]
        have hnorm_sq : ‖G.X₁ ω - 0‖ ^ 2 ≤ 100 ^ 2 := by
          rw [G.norm_sq_sub_eq_tsum 0 ω, ← (G.summable_coord_sq 0 ω).sum_add_tsum_nat_add 2,
            Finset.sum_range_succ, Finset.sum_range_one]
          simp_rw [add_comm _ 2, ← tailAfterJ_def G 0 2 ω]
          rw [hy0, hy1, hlam0, hlam1, Real.sqrt_one, one_mul, zero_add, mul_pow,
            Real.sq_sqrt (by norm_num)]
          nlinarith
        exact (le_abs_self _).trans ((sq_le_sq.mp hnorm_sq).trans_eq (abs_of_nonneg (by norm_num)))
      · simp only [mem_preimage, A, mem_Ioc]
        have hR_nonneg : 0 ≤ R ω := by
          dsimp only [R, normLam]
          rw [gaussianWeightedNorm_apply, weightedCoordNorm_def]
          exact Real.sqrt_nonneg _
        constructor
        · have hlt : (99 : ℝ) ^ 2 < R ω ^ 2 := by rw [hR_sq]; nlinarith [sq_nonneg (G.eta 1 ω)]
          nlinarith
        · have hle : R ω ^ 2 ≤ (1001 / 10 : ℝ) ^ 2 := by rw [hR_sq]; nlinarith
          nlinarith
    have hB0_ge : 1 / 8 ≤ P.real B0 := by
      have hmap0 : P.real B0 = (ProbabilityTheory.gaussianReal 0 1).real (Ioc (-1) (-1 / 4)) := by
        rw [← (G.eta_law 0).map_eq, Measure.real, Measure.real,
          Measure.map_apply (G.eta_measurable 0) measurableSet_Ioc]
        rfl
      rw [hmap0, Measure.real, gaussianReal_apply_eq_integral _ (by norm_num),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ ↦
          ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
      have hdens_ge : ∀ x ∈ Ioc (-1 : ℝ) (-1 / 4),
          (1 / 6 : ℝ) ≤ ProbabilityTheory.gaussianPDFReal 0 1 x := by
        intro x hx
        rw [ProbabilityTheory.gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        have hpi_le : Real.sqrt (2 * Real.pi) ≤ 3 := by
          have := Real.pi_lt_four
          nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
            Real.sqrt_nonneg (2 * Real.pi)]
        have hinv_ge : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
          rw [one_div]
          exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hpi_le
        have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-x ^ 2 / 2) := by
          have hx_sq : x ^ 2 ≤ 1 := by
            have := hx.1; have := hx.2; nlinarith
          have hinv_e : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
            linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
          exact hinv_e.trans (Real.exp_le_exp.mpr (by linarith))
        nlinarith [Real.exp_pos (-x ^ 2 / 2)]
      have hle := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
        measurableSet_Ioc hdens_ge
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at hle
      linarith
    have hB1_ge : 3 / 4 ≤ P.real B1 := by
      have hsq_int : Integrable (fun ω ↦ (G.eta 1 ω) ^ 2) P := by
        have hmeas : Measurable fun x : ℝ ↦ x ^ 2 := measurable_id.pow_const 2
        change Integrable ((fun x : ℝ ↦ x ^ 2) ∘ G.eta 1) P
        rw [← integrable_map_measure hmeas.aestronglyMeasurable (G.eta_measurable 1).aemeasurable,
          (G.eta_law 1).map_eq]
        exact (memLp_id_gaussianReal 2).integrable_sq
      have hsq_exp : ∫ ω, (G.eta 1 ω) ^ 2 ∂P = 1 := by
        have hmeas : Measurable fun x : ℝ ↦ x ^ 2 := measurable_id.pow_const 2
        have hmap :=
          integral_map (μ := P) (G.eta_measurable 1).aemeasurable hmeas.aestronglyMeasurable
        rw [(G.eta_law 1).map_eq] at hmap
        exact hmap.symm.trans integral_sq_gaussianReal_std
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun ω ↦
        sq_nonneg (G.eta 1 ω)) hsq_int (4 : ℝ)
      have hsub_c : B1ᶜ ⊆ {ω | 4 ≤ (G.eta 1 ω) ^ 2} := by
        intro ω hω
        simp only [B1, mem_compl_iff, mem_ofPred_eq, not_le] at hω ⊢
        have hsq4 : (2 : ℝ) ^ 2 ≤ (G.eta 1 ω) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; exact hω.le)
        linarith
      have hc_le : P.real B1ᶜ ≤ 1 / 4 := by
        have h1 : 4 * P.real {ω | 4 ≤ (G.eta 1 ω) ^ 2} ≤ 1 := by
          rw [Measure.real, hsq_exp] at hmarkov; exact hmarkov
        exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 4)).mpr
          ((mul_le_mul_of_nonneg_left (measureReal_mono hsub_c) (by norm_num)).trans h1)
      have htot1 : P.real B1 + P.real B1ᶜ = 1 := by
        rw [measureReal_add_measureReal_compl hB1_meas, probReal_univ]
      linarith
    have hB01_ge : 3 / 32 ≤ P.real (B0 ∩ B1) := by
      have hind := (G.eta_indep.indepFun (by decide : (0 : ℕ) ≠ 1)).comp
        measurable_id measurable_norm
      have hprod := hind.measure_inter_preimage_eq_mul (Ioc (-1 : ℝ) (-1 / 4)) (Iic (2 : ℝ))
        measurableSet_Ioc measurableSet_Iic
      have hset0 : id ∘ G.eta 0 ⁻¹' Ioc (-1 : ℝ) (-1 / 4) = B0 := rfl
      have hset1 : norm ∘ G.eta 1 ⁻¹' Iic (2 : ℝ) = B1 := rfl
      have hreal : P.real (B0 ∩ B1) = P.real B0 * P.real B1 := by
        rw [← hset0, ← hset1, Measure.real, Measure.real, Measure.real, hprod, ENNReal.toReal_mul]
      rw [hreal]
      nlinarith [measureReal_nonneg (μ := P) (s := B0), measureReal_nonneg (μ := P) (s := B1)]
    have hBtail_c_le : P.real Btailᶜ ≤ 1 / 80 := by
      have hsumm_exp : Summable fun k : ℕ ↦ ceLam (2 + k) :=
        ceLam_summable.comp_injective (add_right_injective 2)
      have htsum_eq : ∑' k : ℕ, ceLam (2 + k) = 1 / 2 := by
        have hsplit := ceLam_summable.sum_add_tsum_nat_add 2
        have hsum_ce : ∑' j : ℕ, ceLam j = 2 := by
          have hgeom : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j :=
            summable_geometric_of_lt_one (by norm_num) (by norm_num)
          have hg_tsum : ∑' j : ℕ, (1 / 2 : ℝ) ^ j = 2 := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
          have h0_split := ceLam_summable.sum_add_tsum_nat_add 1
          have hg0_split := hgeom.sum_add_tsum_nat_add 1
          have htail_eq : (∑' k : ℕ, ceLam (k + 1)) = ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) := by
            refine tsum_congr fun k ↦ ?_
            simp only [ceLam, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          simp only [Finset.sum_range_one, pow_zero] at hg0_split
          rw [Finset.sum_range_one] at h0_split
          have hce0 : ceLam 0 = 1 := by simp only [ceLam, ↓reduceIte]
          linarith
        rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
        simp_rw [add_comm _ 2] at hsplit
        have hce0 : ceLam 0 = 1 := by simp only [ceLam, ↓reduceIte]
        have hce1 : ceLam 1 = 1 / 2 := by
          simp only [ceLam, one_ne_zero, ↓reduceIte, pow_one]
        linarith
      have hexp_term : ∀ k : ℕ, ∫ ω, coordSqTerm G 0 (2 + k) ω ∂P = ceLam (2 + k) := by
        intro k
        rw [integral_coordSqTerm, hyG, hlamG, sub_zero, real_inner_smul_left,
          l2UnitIntervalBasis.orthonormal.2 (by omega : (0 : ℕ) ≠ 2 + k),
          mul_zero, sq, zero_mul, zero_add]
      have hlint_tail :
          (∫⁻ ω, ENNReal.ofReal (tailAfterJ G 0 2 ω) ∂P) = ENNReal.ofReal (1 / 2) := by
        have hfun :
            (fun ω ↦ ENNReal.ofReal (tailAfterJ G 0 2 ω)) =
              fun ω ↦ ∑' k : ℕ, ENNReal.ofReal (coordSqTerm G 0 (2 + k) ω) := by
          funext ω
          rw [tailAfterJ_def, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
            ((G.summable_coord_sq 0 ω).comp_injective (add_right_injective 2))]
          simp_rw [coordSqTerm_def]
        rw [hfun, lintegral_tsum fun k ↦
          (measurable_coordSqTerm G 0 (2 + k)).ennreal_ofReal.aemeasurable]
        have hterm_lint : ∀ k : ℕ,
            (∫⁻ ω, ENNReal.ofReal (coordSqTerm G 0 (2 + k) ω) ∂P) =
              ENNReal.ofReal (ceLam (2 + k)) := by
          intro k
          rw [← ofReal_integral_eq_lintegral_ofReal (integrable_coordSqTerm G 0 (2 + k))
            (Filter.Eventually.of_forall (coordSqTerm_nonneg G 0 (2 + k))), hexp_term k]
        simp_rw [hterm_lint, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (ceLam_pos _).le) hsumm_exp,
          htsum_eq]
      have htail_int : Integrable (tailAfterJ G 0 2) P :=
        ⟨(measurable_tailAfterJ G 0 2).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal
            (Filter.Eventually.of_forall (tailAfterJ_nonneg G 0 2))).mpr
            (hlint_tail ▸ ENNReal.ofReal_lt_top)⟩
      have htail_exp : ∫ ω, tailAfterJ G 0 2 ω ∂P = 1 / 2 := by
        rw [integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall (tailAfterJ_nonneg G 0 2))
          (measurable_tailAfterJ G 0 2).aestronglyMeasurable, hlint_tail,
          ENNReal.toReal_ofReal (by norm_num)]
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall (tailAfterJ_nonneg G 0 2)) htail_int (40 : ℝ)
      have hsub_c : Btailᶜ ⊆ {ω | 40 ≤ tailAfterJ G 0 2 ω} := by
        intro ω hω
        simp only [Btail, mem_compl_iff, mem_ofPred_eq, not_le] at hω ⊢
        exact hω.le
      have h1 : 40 * P.real {ω | 40 ≤ tailAfterJ G 0 2 ω} ≤ 1 / 2 := by
        rw [Measure.real, htail_exp] at hmarkov; exact hmarkov
      have h2 : P.real Btailᶜ ≤ (1 / 2) / 40 :=
        (le_div_iff₀' (by norm_num : (0 : ℝ) < 40)).mpr
          ((mul_le_mul_of_nonneg_left (measureReal_mono hsub_c) (by norm_num)).trans h1)
      linarith
    have hB_ge : 13 / 160 ≤ P.real (B0 ∩ B1 ∩ Btail) := by
      have hcov : B0 ∩ B1 ⊆ (B0 ∩ B1 ∩ Btail) ∪ Btailᶜ := by
        intro ω hω
        by_cases ht : ω ∈ Btail
        · exact Or.inl ⟨hω, ht⟩
        · exact Or.inr ht
      have hunion := measureReal_union_le (μ := P) (B0 ∩ B1 ∩ Btail) Btailᶜ
      have hmono := measureReal_mono (μ := P) hcov
      linarith only [hB01_ge, hBtail_c_le, hunion, hmono]
    have hstep1 : P.real (B0 ∩ B1 ∩ Btail) ≤ P.real (G.X₁ ⁻¹' localBall 0 100 ∩ R ⁻¹' A) :=
      measureReal_mono hsub_B
    have hstep2 : (1 / 15 : ℝ) * P.real (G.X₁ ⁻¹' localBall 0 100) ≤ (1 / 15) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hball_le_half (by norm_num : (0 : ℝ) ≤ 1 / 15)
    linarith only [hB_ge, hstep1, hmeas_ball_A, hstep2]

end Erratum1Counterexample

end Papers.arxiv_2504_05819
