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

public import Papers.arxiv_2504_05819.PolarGaussianIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Conditional Radial Lebesgue Density for Gaussian Covariates

This module constructs the tail distribution function `tailCDF` ($F_J$) and proves the conditional
expectation disintegration identity `gaussian_condExp_radial_eq` (eq. (3.7) in the proof of
Proposition 3.1) for the normalized radial density `radialDensityAt`.

## Main declarations

* `Papers.arxiv_2504_05819.tailCDF`: tail distribution function $F_J$ of the residual energy
  $\sum_{j \ge J} \langle X_1 - x, \varphi_j \rangle^2$.
* `Papers.arxiv_2504_05819.gaussian_condExp_radial_eq`: conditional expectation disintegration
  against $p_{J,\delta}(t; X_{1,[J]}^{*,1})$.

## Source correspondence

* Section 5 (`main.tex`, lines 403–439): Proof of Proposition 3.1.
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology BigOperators Finset ENNReal NNReal lp

namespace Papers.arxiv_2504_05819

section RadialDensity

/-- Tail distribution function $F_J(u) = P[\sum_{j \ge J} \langle X_1 - x, \varphi_j \rangle^2
\le u]$ (proof of Proposition 3.1, eq. (3.7)). -/
def tailCDF {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (J : ℕ) (u : ℝ) : ℝ :=
  P.real {ω | tailAfterJ G x J ω ≤ u}

/-- Definitional unfolding of `tailCDF`. -/
theorem tailCDF_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (J : ℕ) (u : ℝ) :
    tailCDF G x J u = P.real {ω | tailAfterJ G x J ω ≤ u} := by
  rfl

private theorem measurable_tsum_range_iSup {Ω : Type*} (m : ℕ → MeasurableSpace Ω) (J : ℕ)
    (f : ℕ → Ω → ℝ) (hf : ∀ k, Measurable[m (J + k)] (f k))
    (hsumm : ∀ ω, Summable fun k : ℕ ↦ f k ω) :
    Measurable[⨆ j ∈ range (fun k : ℕ ↦ J + k), m j] (fun ω ↦ ∑' k : ℕ, f k ω) := by
  let _ : MeasurableSpace Ω := ⨆ j ∈ range (fun k : ℕ ↦ J + k), m j
  refine measurable_of_tendsto_metrizable
    (f := fun N : ℕ ↦ fun ω : Ω ↦ ∑ k ∈ Finset.range N, f k ω)
    (fun N ↦ Finset.measurable_sum _ fun k _ ↦
      (hf k).mono (le_biSup m ⟨k, rfl⟩) le_rfl)
    ?_
  rw [tendsto_pi_nhds]
  intro ω
  exact (hsumm ω).hasSum.tendsto_sum_nat

private theorem measurable_iSup_affine {Ω : Type*} (m : ℕ → MeasurableSpace Ω)
    (S : Set ℕ) (a b c : ℝ) (j : ℕ) (hj : j ∈ S) (g : Ω → ℝ)
    (hg : Measurable[m j] g) :
    Measurable[⨆ i ∈ S, m i] (fun ω ↦ a * (b + c * g ω)) := by
  let _ : MeasurableSpace Ω := ⨆ i ∈ S, m i
  have hg' : Measurable g := hg.mono (le_biSup m hj) le_rfl
  exact measurable_const.mul (measurable_const.add (measurable_const.mul hg'))

private theorem indepFun_stdVec_tailAfterJ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (J : ℕ) :
    (fun ω ↦ scaleToStd G.lam (coordProj x φ J (G.X₁ ω))) ⟂ᵢ[P] tailAfterJ G x J := by
  let m : ℕ → MeasurableSpace Ω := fun j ↦ MeasurableSpace.comap (G.eta j) inferInstance
  let S₁ : Set ℕ := range (Fin.val : Fin J → ℕ)
  let S₂ : Set ℕ := range (fun k : ℕ ↦ J + k)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro _ ⟨l, rfl⟩ ⟨k, hk⟩
    have hl : (l : ℕ) < J := l.isLt
    dsimp only at hk
    omega
  have hind : Indep (⨆ j ∈ S₁, m j) (⨆ j ∈ S₂, m j) P :=
    ProbabilityTheory.indep_iSup_of_disjoint (fun j ↦ (G.eta_measurable j).comap_le)
      G.eta_indep hdisj
  have hm1 : Measurable[⨆ j ∈ S₁, m j]
      (fun ω ↦ scaleToStd G.lam (coordProj x φ J (G.X₁ ω))) := by
    have hcomp_eq : (fun ω ↦ scaleToStd G.lam (coordProj x φ J (G.X₁ ω))) =
        WithLp.toLp 2 ∘ fun ω (l : Fin J) ↦ (Real.sqrt (G.lam l.val))⁻¹ *
          (⟪G.y - x, φ l.val⟫_ℝ + Real.sqrt (G.lam l.val) * G.eta l.val ω) := by
      ext ω l
      rw [scaleToStd_def]
      change (Real.sqrt (G.lam l.val))⁻¹ * coordProj x φ J (G.X₁ ω) l =
        (Real.sqrt (G.lam l.val))⁻¹ *
          (⟪G.y - x, φ l.val⟫_ℝ + Real.sqrt (G.lam l.val) * G.eta l.val ω)
      rw [coordProj_apply, G.coord_sub_eq]
    rw [hcomp_eq]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin J ↦ ℝ)).measurable.comp
      (@measurable_pi_iff Ω (Fin J) (fun _ ↦ ℝ) (⨆ j ∈ S₁, m j) _ _ |>.mpr fun l : Fin J ↦ ?_)
    exact measurable_iSup_affine m S₁ _ _ _ l.val ⟨l, rfl⟩ (G.eta l.val)
      (comap_measurable (G.eta l.val))
  have hm2 : Measurable[⨆ j ∈ S₂, m j] (tailAfterJ G x J) := by
    have hfun : tailAfterJ G x J = fun ω ↦ ∑' k : ℕ,
        (⟪G.y - x, φ (J + k)⟫_ℝ + Real.sqrt (G.lam (J + k)) * G.eta (J + k) ω) ^ 2 :=
      funext (tailAfterJ_def G x J)
    rw [hfun]
    exact measurable_tsum_range_iSup m J
      (fun k ω ↦ (⟪G.y - x, φ (J + k)⟫_ℝ + Real.sqrt (G.lam (J + k)) * G.eta (J + k) ω) ^ 2)
      (fun k ↦
        ((measurable_const.add
          (measurable_const.mul (comap_measurable (G.eta (J + k))))).pow_const 2))
      (fun ω ↦ (G.summable_coord_sq x ω).comp_injective (add_right_injective J))
  exact indep_of_indep_of_le hind hm1.comap_le hm2.comap_le

private theorem mem_localBall_iff_tailAfterJ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H)
    {δ : ℝ} (hδ : 0 ≤ δ) (J : ℕ) (ω : Ω) :
    G.X₁ ω ∈ localBall x δ ↔
      tailAfterJ G x J ω ≤
        δ ^ 2 - ‖dirOfStd G.lam (scaleToStd G.lam (coordProj x φ J (G.X₁ ω)))‖ ^ 2 *
          ‖scaleToStd G.lam (coordProj x φ J (G.X₁ ω))‖ ^ 2 := by
  rw [mem_localBall_iff]
  have hsq_iff : ‖G.X₁ ω - x‖ ≤ δ ↔ ‖G.X₁ ω - x‖ ^ 2 ≤ δ ^ 2 :=
    ⟨fun h ↦ sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hδ]),
     fun h ↦ (le_abs_self _).trans ((sq_le_sq.mp h).trans_eq (abs_of_nonneg hδ))⟩
  rw [hsq_iff, G.norm_sq_sub_eq_tsum x ω,
    ← (G.summable_coord_sq x ω).sum_add_tsum_nat_add J]
  have hhead :
      (∑ l ∈ Finset.range J, (⟪G.y - x, φ l⟫_ℝ + Real.sqrt (G.lam l) * G.eta l ω) ^ 2) =
        ‖dirOfStd G.lam (scaleToStd G.lam (coordProj x φ J (G.X₁ ω)))‖ ^ 2 *
          ‖scaleToStd G.lam (coordProj x φ J (G.X₁ ω))‖ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range, ← normedCoordProj_eq_dirOfStd G.lam_pos,
      normedCoordProj_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
        (by rw [gaussianWeightedNorm_apply, weightedCoordNorm_def]; exact Real.sqrt_nonneg _)),
      norm_scaleToStd, mul_pow, inv_pow, EuclideanSpace.norm_sq_eq]
    set nrm := gaussianWeightedNorm G.lam (coordProj x φ J (G.X₁ ω))
    rcases eq_or_ne nrm 0 with hnrm0 | hnrm_ne
    · have hzero : ∀ l : Fin J,
          (⟪G.y - x, φ l.val⟫_ℝ + Real.sqrt (G.lam l.val) * G.eta l.val ω) ^ 2 = 0 := by
        intro l
        have hsum0 :
            ∑ i : Fin J, ((Real.sqrt (G.lam i.val))⁻¹ * coordProj x φ J (G.X₁ ω) i) ^ 2 =
              0 := by
          have hsqrt0 : Real.sqrt
              (∑ i : Fin J,
                ((Real.sqrt (G.lam i.val))⁻¹ * coordProj x φ J (G.X₁ ω) i) ^ 2) = 0 := by
            simpa [nrm, gaussianWeightedNorm_apply, weightedCoordNorm_def] using hnrm0
          exact (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsqrt0
        have hl0 : ((Real.sqrt (G.lam l.val))⁻¹ * coordProj x φ J (G.X₁ ω) l) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 l (Finset.mem_univ l)
        have hcoord0 : coordProj x φ J (G.X₁ ω) l = 0 := by
          have hmul0 : (Real.sqrt (G.lam l.val))⁻¹ * coordProj x φ J (G.X₁ ω) l = 0 :=
            sq_eq_zero_iff.mp hl0
          exact (mul_eq_zero.mp hmul0).resolve_left
            (inv_ne_zero (Real.sqrt_pos.mpr (G.lam_pos l.val)).ne')
        rw [coordProj_apply, G.coord_sub_eq] at hcoord0
        simp [hcoord0]
      have hcoord0' : ∀ l : Fin J, ⟪G.X₁ ω - x, φ l.val⟫_ℝ = 0 := fun l ↦ by
        rw [G.coord_sub_eq]; exact sq_eq_zero_iff.mp (hzero l)
      simp [hzero, hcoord0']
    · have hcanc : (nrm ^ 2)⁻¹ * nrm ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hnrm_ne)
      change ∑ i : Fin J,
          (⟪G.y - x, φ i.val⟫_ℝ + Real.sqrt (G.lam i.val) * G.eta i.val ω) ^ 2 =
        ((nrm ^ 2)⁻¹ * ∑ i : Fin J, ‖(coordProj x φ J (G.X₁ ω)).ofLp i‖ ^ 2) * nrm ^ 2
      rw [mul_assoc, mul_comm _ (nrm ^ 2), ← mul_assoc, hcanc, one_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      change (⟪G.y - x, φ l.val⟫_ℝ + Real.sqrt (G.lam l.val) * G.eta l.val ω) ^ 2 =
        (coordProj x φ J (G.X₁ ω) l) ^ 2
      rw [coordProj_apply, G.coord_sub_eq]
  have htail_eq :
      (∑' i : ℕ, (⟪G.y - x, φ (i + J)⟫_ℝ + Real.sqrt (G.lam (i + J)) * G.eta (i + J) ω) ^ 2) =
        tailAfterJ G x J ω := by
    rw [tailAfterJ_def]
    refine tsum_congr fun i ↦ ?_
    rw [add_comm i J]
  rw [hhead, htail_eq]
  constructor <;> intro h <;> linarith

private theorem indepFun_integral_indicator_mul {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace α] {Y : Ω → α} {Z : Ω → ℝ}
    (hind : Y ⟂ᵢ[P] Z) (hY : Measurable Y) (hZ : Measurable Z) {f : α → ℝ} {g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf_bound : ∃ C : ℝ, ∀ y, |f y| ≤ C) :
    (∫ ω, {p : α × ℝ | p.2 ≤ g p.1}.indicator (fun _ ↦ (1 : ℝ)) (Y ω, Z ω) * f (Y ω) ∂P) =
      ∫ ω, f (Y ω) * P.real {ω' | Z ω' ≤ g (Y ω)} ∂P := by
  let F : α → ℝ := fun y ↦ P.real {ω' | Z ω' ≤ g y}
  have hS : MeasurableSet {p : α × ℝ | p.2 ≤ g p.1} :=
    measurableSet_le measurable_snd (hg.comp measurable_fst)
  have hmap_pair : P.map (fun ω ↦ (Y ω, Z ω)) = (P.map Y).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).mp hind
  have hΦ_meas : Measurable (fun p : α × ℝ ↦
      {p : α × ℝ | p.2 ≤ g p.1}.indicator (fun _ ↦ (1 : ℝ)) p * f p.1) :=
    (measurable_const.indicator hS).mul (hf.comp measurable_fst)
  rcases hf_bound with ⟨C, hC⟩
  have hΦ_int : Integrable (fun p : α × ℝ ↦
      {p : α × ℝ | p.2 ≤ g p.1}.indicator (fun _ ↦ (1 : ℝ)) p * f p.1)
      ((P.map Y).prod (P.map Z)) := by
    refine Integrable.of_bound hΦ_meas.aestronglyMeasurable (max C 0)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |{p : α × ℝ | p.2 ≤ g p.1}.indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := by
      by_cases h : p ∈ {p : α × ℝ | p.2 ≤ g p.1} <;> simp [h]
    have h2 : |f p.1| ≤ max C 0 := (hC p.1).trans (le_max_left C 0)
    calc
      |{p : α × ℝ | p.2 ≤ g p.1}.indicator (fun _ ↦ (1 : ℝ)) p| * |f p.1|
        ≤ 1 * max C 0 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = max C 0 := one_mul _
  have hF_eq : ∀ y : α,
      (∫ z : ℝ,
          {p : α × ℝ | p.2 ≤ g p.1}.indicator (fun _ ↦ (1 : ℝ)) (y, z) * f y ∂(P.map Z)) =
        f y * F y := by
    intro y
    have hind_y : (fun z : ℝ ↦
        {p : α × ℝ | p.2 ≤ g p.1}.indicator (fun _ ↦ (1 : ℝ)) (y, z) * f y) =
        (Iic (g y)).indicator (fun _ ↦ f y) := by
      ext z
      by_cases hz : z ≤ g y <;> simp [hz]
    rw [hind_y, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
      mul_comm ((P.map Z).real (Iic (g y))) (f y)]
    congr 1
    dsimp only [F]
    rw [Measure.real, Measure.real, Measure.map_apply hZ measurableSet_Iic]
    rfl
  have hF_meas : Measurable F := by
    have hsec : Measurable (fun y : α ↦ ∫ z : ℝ,
        {p : α × ℝ | p.2 ≤ g p.1}.indicator (fun _ ↦ (1 : ℝ)) (y, z) ∂(P.map Z)) :=
      ((measurable_const.indicator hS).stronglyMeasurable.integral_prod_right').measurable
    have hF_eq_sec : F = fun y : α ↦ ∫ z : ℝ,
        {p : α × ℝ | p.2 ≤ g p.1}.indicator (fun _ ↦ (1 : ℝ)) (y, z) ∂(P.map Z) := by
      funext y
      have hind_y : (fun z : ℝ ↦
          {p : α × ℝ | p.2 ≤ g p.1}.indicator (fun _ ↦ (1 : ℝ)) (y, z)) =
          (Iic (g y)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext z
        by_cases hz : z ≤ g y <;> simp [hz]
      rw [hind_y, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
      dsimp only [F]
      rw [Measure.real, Measure.real, Measure.map_apply hZ measurableSet_Iic]
      rfl
    rw [hF_eq_sec]
    exact hsec
  calc
    (∫ ω,
        {p : α × ℝ | p.2 ≤ g p.1}.indicator (fun _ ↦ (1 : ℝ)) (Y ω, Z ω) * f (Y ω) ∂P)
      = ∫ p : α × ℝ, {p : α × ℝ | p.2 ≤ g p.1}.indicator (fun _ ↦ (1 : ℝ)) p * f p.1
          ∂(P.map (fun ω ↦ (Y ω, Z ω))) :=
        (integral_map (hY.prodMk hZ).aemeasurable hΦ_meas.aestronglyMeasurable).symm
    _ = ∫ p : α × ℝ, {p : α × ℝ | p.2 ≤ g p.1}.indicator (fun _ ↦ (1 : ℝ)) p * f p.1
          ∂((P.map Y).prod (P.map Z)) := by rw [hmap_pair]
    _ = ∫ y : α, ∫ z : ℝ,
          {p : α × ℝ | p.2 ≤ g p.1}.indicator (fun _ ↦ (1 : ℝ)) (y, z) * f y
          ∂(P.map Z) ∂(P.map Y) := integral_prod _ hΦ_int
    _ = ∫ y : α, f y * F y ∂(P.map Y) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ hF_eq y)
    _ = ∫ ω, f (Y ω) * F (Y ω) ∂P :=
        integral_map hY.aemeasurable (hf.mul hF_meas).aestronglyMeasurable

/-- Conditional expectation disintegration identity for the Gaussian radial density (proof of
Proposition 3.1, eq. (3.7)). -/
theorem gaussian_condExp_radial_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) {J : ℕ} (hJ : 1 ≤ J)
    {δ : ℝ} (hδ : 0 < δ) {A : Set ℝ} (hA : MeasurableSet A) :
    (fun ω ↦ condSmallBallProb P (gaussianWeightedNorm (J := J) G.lam) x φ δ G.X₁ ω *
        ∫ t in A,
          radialDensityAt (tailCDF G x J) J δ
            (normedCoordProj (gaussianWeightedNorm (J := J) G.lam) x φ (G.X₁ ω))
            (meanProjection G x
              (normedCoordProj (gaussianWeightedNorm (J := J) G.lam) x φ (G.X₁ ω))) t) =ᵐ[P]
      P[(fun ω ↦ (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (G.X₁ ω) *
          A.indicator (fun _ ↦ (1 : ℝ))
            (gaussianWeightedNorm (J := J) G.lam (coordProj x φ J (G.X₁ ω)))) |
        dirSigmaAlgebra (gaussianWeightedNorm (J := J) G.lam) x φ G.X₁] := by
  let normLam := gaussianWeightedNorm (J := J) G.lam
  let F := tailCDF G x J
  let Y : Ω → EuclideanSpace ℝ (Fin J) := fun ω ↦ scaleToStd G.lam (coordProj x φ J (G.X₁ ω))
  let v : Ω → EuclideanSpace ℝ (Fin J) := fun ω ↦ normedCoordProj normLam x φ (G.X₁ ω)
  have hF_mono : Monotone F := fun u₁ u₂ hu ↦ by
    dsimp only [F, tailCDF]
    exact measureReal_mono (fun ω hω ↦ le_trans hω hu)
  have hF_meas : Measurable F := hF_mono.measurable
  have hF0 : ∀ u, 0 ≤ F u := fun _ ↦ measureReal_nonneg
  have hF1 : ∀ u, F u ≤ 1 := fun u ↦ by
    dsimp only [F, tailCDF]; rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (subset_univ _)).trans_eq measure_univ)).trans_eq (by simp)
  have hY_meas : Measurable Y := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin J ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun l : Fin J ↦ ?_)
    have heq : (fun ω : Ω ↦ scaleToStd G.lam (coordProj x φ J (G.X₁ ω)) l) =
        fun ω : Ω ↦ (Real.sqrt (G.lam l.val))⁻¹ *
          (⟪G.y - x, φ l.val⟫_ℝ + Real.sqrt (G.lam l.val) * G.eta l.val ω) := by
      ext ω
      rw [scaleToStd_def]
      change (Real.sqrt (G.lam l.val))⁻¹ * coordProj x φ J (G.X₁ ω) l =
        (Real.sqrt (G.lam l.val))⁻¹ *
          (⟪G.y - x, φ l.val⟫_ℝ + Real.sqrt (G.lam l.val) * G.eta l.val ω)
      rw [coordProj_apply, G.coord_sub_eq]
    change Measurable (fun ω ↦ scaleToStd G.lam (coordProj x φ J (G.X₁ ω)) l)
    rw [heq]
    exact measurable_const.mul
      (measurable_const.add (measurable_const.mul (G.eta_measurable l.val)))
  have heq_ms : (WithLp.measurableSpace 2 (Fin J → ℝ)) =
      borel (EuclideanSpace ℝ (Fin J)) :=
    BorelSpace.measurable_eq
  have hv_meas_m : Measurable[dirSigmaAlgebra normLam x φ G.X₁] v := by
    rw [dirSigmaAlgebra_def, ← heq_ms]
    exact comap_measurable v
  have hdir_meas : Measurable (dirOfStd (J := J) G.lam) := by
    have hdir_eq : (dirOfStd (J := J) G.lam) =
        WithLp.toLp 2 ∘ fun y : EuclideanSpace ℝ (Fin J) ↦ fun l : Fin J ↦
          Real.sqrt (G.lam l.val) * (‖y‖⁻¹ * (WithLp.ofLp y) l) := by
      ext y l
      rw [Function.comp_apply, dirOfStd_def, scaleFromStd_def]
      rfl
    rw [hdir_eq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin J ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun l : Fin J ↦
        measurable_const.mul (measurable_norm.inv.mul
          ((continuous_apply l).comp (PiLp.continuous_ofLp 2 (fun _ : Fin J ↦ ℝ))).measurable))
  have hv_meas : Measurable v := by
    have hv_eq : v = dirOfStd G.lam ∘ Y := by
      funext ω; exact normedCoordProj_eq_dirOfStd G.lam_pos x φ (G.X₁ ω)
    rw [hv_eq]
    exact hdir_meas.comp hY_meas
  have hm_le : dirSigmaAlgebra normLam x φ G.X₁ ≤ ‹MeasurableSpace Ω› := by
    rw [dirSigmaAlgebra_def, ← heq_ms]
    exact hv_meas.comap_le
  let h_dir : EuclideanSpace ℝ (Fin J) → ℝ := fun w ↦
    ∫ t in A, radialDensityAt F J δ w (meanProjection G x w) t
  have hh_meas : Measurable h_dir := by
    have hμ_meas : Measurable (meanProjection (J := J) G x) := by
      have hμ_eq : meanProjection (J := J) G x =
          fun w ↦ ∑ l : Fin J, (⟪G.y - x, φ l.val⟫_ℝ / G.lam l.val) * w l :=
        funext fun w ↦ meanProjection_def G x w
      rw [hμ_eq]
      exact Finset.measurable_sum _ fun l _ ↦
        measurable_const.mul
          ((continuous_apply l).comp (PiLp.continuous_ofLp 2 (fun _ : Fin J ↦ ℝ))).measurable
    have hZ_meas : Measurable (fun w : EuclideanSpace ℝ (Fin J) ↦
        radialNormConst F J δ (‖w‖ ^ 2) (meanProjection G x w)) := by
      have hk_meas : Measurable (fun p : EuclideanSpace ℝ (Fin J) × ℝ ↦
          radialKernel F J δ (‖p.1‖ ^ 2) (meanProjection G x p.1) p.2) := by
        simp_rw [radialKernel_def]
        refine Measurable.ite (measurable_snd measurableSet_Ioi) ?_ measurable_const
        have harg : Measurable (fun p : EuclideanSpace ℝ (Fin J) × ℝ ↦
            δ ^ 2 - ‖p.1‖ ^ 2 * p.2 ^ 2) :=
          measurable_const.sub
            ((measurable_fst.norm.pow_const 2).mul (measurable_snd.pow_const 2))
        exact ((hF_meas.comp harg).mul (measurable_snd.pow_const _)).mul
          (Real.measurable_exp.comp
            (((measurable_snd.sub (hμ_meas.comp measurable_fst)).pow_const 2).neg.div_const 2))
      simp_rw [radialNormConst_def]
      exact hk_meas.stronglyMeasurable.integral_prod_right'.measurable
    have hd_meas : Measurable (fun p : EuclideanSpace ℝ (Fin J) × ℝ ↦
        radialDensityAt F J δ p.1 (meanProjection G x p.1) p.2) := by
      simp_rw [radialDensityAt_def]
      refine Measurable.ite (measurableSet_lt measurable_const (hZ_meas.comp measurable_fst)) ?_
        (Measurable.ite (measurable_snd measurableSet_Ioi)
          (Real.measurable_exp.comp measurable_snd.neg) measurable_const)
      have hk_meas : Measurable (fun p : EuclideanSpace ℝ (Fin J) × ℝ ↦
          radialKernel F J δ (‖p.1‖ ^ 2) (meanProjection G x p.1) p.2) := by
        simp_rw [radialKernel_def]
        refine Measurable.ite (measurable_snd measurableSet_Ioi) ?_ measurable_const
        have harg : Measurable (fun p : EuclideanSpace ℝ (Fin J) × ℝ ↦
            δ ^ 2 - ‖p.1‖ ^ 2 * p.2 ^ 2) :=
          measurable_const.sub
            ((measurable_fst.norm.pow_const 2).mul (measurable_snd.pow_const 2))
        exact ((hF_meas.comp harg).mul (measurable_snd.pow_const _)).mul
          (Real.measurable_exp.comp
            (((measurable_snd.sub (hμ_meas.comp measurable_fst)).pow_const 2).neg.div_const 2))
      exact hk_meas.div (hZ_meas.comp measurable_fst)
    exact hd_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hh_nonneg : ∀ w, 0 ≤ h_dir w := by
    intro w
    refine setIntegral_nonneg hA fun t _ ↦ ?_
    rw [radialDensityAt_def]
    split_ifs with hZ ht
    · exact div_nonneg (radialKernel_nonneg hF0 _ _ _ _ _) hZ.le
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hh_le_one : ∀ w, h_dir w ≤ 1 := by
    intro w
    have hint_dens :
        IntegrableOn (radialDensityAt F J δ w (meanProjection G x w)) (Ioi 0) volume := by
      have hfun_eq : radialDensityAt F J δ w (meanProjection G x w) = fun t ↦
          if 0 < radialNormConst F J δ (‖w‖ ^ 2) (meanProjection G x w) then
            radialKernel F J δ (‖w‖ ^ 2) (meanProjection G x w) t /
              radialNormConst F J δ (‖w‖ ^ 2) (meanProjection G x w)
          else if 0 < t then Real.exp (-t) else 0 :=
        funext fun t ↦ radialDensityAt_def _ _ _ _ _ t
      rw [hfun_eq]
      split_ifs with hZ
      · exact (integrableOn_radialKernel hF_meas hF0 hF1 J δ _ _).div_const _
      · have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) volume :=
          integrableOn_exp_neg_Ioi 0
        refine hexp_int.congr_fun (fun t (ht : 0 < t) ↦ by simp [ht]) measurableSet_Ioi
    have htot : ∫ t in Ioi (0 : ℝ), radialDensityAt F J δ w (meanProjection G x w) t = 1 := by
      simp_rw [radialDensityAt_def]
      split_ifs with hZ
      · rw [integral_div, ← radialNormConst_def]
        exact div_self hZ.ne'
      · have hcongr : ∫ t in Ioi (0 : ℝ), (if 0 < t then Real.exp (-t) else 0) =
            ∫ t in Ioi (0 : ℝ), Real.exp (-t) :=
          setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by simp [ht]
        rw [hcongr, integral_exp_neg_Ioi_zero]
    have hnonneg_t : ∀ t, 0 ≤ radialDensityAt F J δ w (meanProjection G x w) t := by
      intro t; rw [radialDensityAt_def]; split_ifs with hZ ht
      · exact div_nonneg (radialKernel_nonneg hF0 _ _ _ _ _) hZ.le
      · exact (Real.exp_pos _).le
      · exact le_rfl
    have hzero_le : ∀ t ∈ A \ Ioi (0 : ℝ),
        radialDensityAt F J δ w (meanProjection G x w) t = 0 := by
      intro t ht
      have ht' : t ≤ 0 := not_lt.mp ht.2
      rw [radialDensityAt_def, radialKernel_def]
      split_ifs with hZ hpos <;> simp [not_lt.mpr ht'] at *
    have hset_eq_inter :
        ∫ t in A, radialDensityAt F J δ w (meanProjection G x w) t =
          ∫ t in A ∩ Ioi (0 : ℝ), radialDensityAt F J δ w (meanProjection G x w) t := by
      have hsplit :
          (∫ t : ℝ, A.indicator (radialDensityAt F J δ w (meanProjection G x w)) t ∂volume) =
            ∫ t in A, radialDensityAt F J δ w (meanProjection G x w) t ∂volume :=
        integral_indicator hA
      have hsplit2 :
          (∫ t : ℝ, (A ∩ Ioi (0 : ℝ)).indicator
              (radialDensityAt F J δ w (meanProjection G x w)) t ∂volume) =
            ∫ t in A ∩ Ioi (0 : ℝ),
              radialDensityAt F J δ w (meanProjection G x w) t ∂volume :=
        integral_indicator (hA.inter measurableSet_Ioi)
      rw [← hsplit, ← hsplit2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ A
      · by_cases ht0 : 0 < t
        · simp [ht, ht0]
        · have h0 := hzero_le t ⟨ht, ht0⟩
          simp [ht, ht0, h0]
      · simp [ht]
    calc
      h_dir w = ∫ t in A ∩ Ioi (0 : ℝ), radialDensityAt F J δ w (meanProjection G x w) t :=
        hset_eq_inter
      _ ≤ ∫ t in Ioi (0 : ℝ), radialDensityAt F J δ w (meanProjection G x w) t :=
        setIntegral_mono_set hint_dens (Filter.Eventually.of_forall hnonneg_t)
          inter_subset_right.eventuallySubset
      _ = 1 := htot
  let f_rhs : Ω → ℝ := fun ω ↦
    (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (G.X₁ ω) *
      A.indicator (fun _ ↦ (1 : ℝ)) (normLam (coordProj x φ J (G.X₁ ω)))
  let g_lhs : Ω → ℝ := fun ω ↦ condSmallBallProb P normLam x φ δ G.X₁ ω * h_dir (v ω)
  have hnorm_meas : Measurable (fun ω ↦ normLam (coordProj x φ J (G.X₁ ω))) := by
    have heq : (fun ω ↦ normLam (coordProj x φ J (G.X₁ ω))) = fun ω ↦ ‖Y ω‖ := by
      ext ω; exact (norm_scaleToStd G.lam _).symm
    rw [heq]
    exact hY_meas.norm
  have hf_rhs_meas : Measurable f_rhs :=
    ((measurable_const.indicator (measurableSet_localBall x δ)).comp G.measurable_X₁).mul
      ((measurable_const.indicator hA).comp hnorm_meas)
  have hf_rhs_int : Integrable f_rhs P :=
    Integrable.of_bound hf_rhs_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |(localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (G.X₁ ω)| ≤ 1 := by
          by_cases h : G.X₁ ω ∈ localBall x δ <;> simp [h]
        have h2 : |A.indicator (fun _ ↦ (1 : ℝ)) (normLam (coordProj x φ J (G.X₁ ω)))| ≤ 1 := by
          by_cases h : normLam (coordProj x φ J (G.X₁ ω)) ∈ A <;> simp [h]
        nlinarith [abs_nonneg ((localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (G.X₁ ω)),
          abs_nonneg (A.indicator (fun _ ↦ (1 : ℝ)) (normLam (coordProj x φ J (G.X₁ ω))))])
  have hg_sm : StronglyMeasurable[dirSigmaAlgebra normLam x φ G.X₁] g_lhs := by
    dsimp only [g_lhs]
    rw [condSmallBallProb_def]
    exact stronglyMeasurable_condExp.mul (hh_meas.comp hv_meas_m).stronglyMeasurable
  have hg_int : Integrable g_lhs P := by
    have hce_int : Integrable (condSmallBallProb P normLam x φ δ G.X₁) P := by
      rw [condSmallBallProb_def]; exact integrable_condExp
    refine (hce_int.norm).mono' (hg_sm.mono hm_le).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hh_le_one _)
  change g_lhs =ᵐ[P] P[f_rhs | dirSigmaAlgebra normLam x φ G.X₁]
  refine ae_eq_condExp_of_forall_setIntegral_eq hm_le hf_rhs_int
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_)
    hg_sm.aestronglyMeasurable
  rw [dirSigmaAlgebra_def, ← heq_ms] at hs
  rcases hs with ⟨B, hB, rfl⟩
  have hpull :
      ∫ ω in v ⁻¹' B, g_lhs ω ∂P =
        ∫ ω in v ⁻¹' B,
          (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (G.X₁ ω) * h_dir (v ω) ∂P := by
    let indN : Ω → ℝ := (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) ∘ G.X₁
    have hindN_int : Integrable indN P :=
      Integrable.of_bound
        ((measurable_const.indicator (measurableSet_localBall x δ)).comp
          G.measurable_X₁).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          dsimp only [indN]
          by_cases h : G.X₁ ω ∈ localBall x δ <;> simp [h])
    have hindNh_int : Integrable (indN * fun ω ↦ h_dir (v ω)) P :=
      (hindN_int.norm).mono'
        (hindN_int.aestronglyMeasurable.mul (hh_meas.comp hv_meas).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nonneg _)]
          exact mul_le_of_le_one_right (abs_nonneg _) (hh_le_one _))
    have hce_mul : P[indN * (fun ω ↦ h_dir (v ω)) | dirSigmaAlgebra normLam x φ G.X₁] =ᵐ[P]
        P[indN | dirSigmaAlgebra normLam x φ G.X₁] * (fun ω ↦ h_dir (v ω)) :=
      condExp_mul_of_aestronglyMeasurable_right
        (hh_meas.comp hv_meas_m).stronglyMeasurable.aestronglyMeasurable hindNh_int hindN_int
    have hset_vB : MeasurableSet[dirSigmaAlgebra normLam x φ G.X₁] (v ⁻¹' B) := by
      rw [dirSigmaAlgebra_def, ← heq_ms]
      exact ⟨B, hB, rfl⟩
    have hset_int := MeasureTheory.setIntegral_condExp hm_le hindNh_int hset_vB
    rw [integral_congr_ae (ae_restrict_of_ae hce_mul)] at hset_int
    dsimp only [g_lhs]
    simp_rw [condSmallBallProb_def]
    exact hset_int
  rw [hpull]
  let dirY : EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J) := dirOfStd G.lam
  have hv_eq : v = dirY ∘ Y := by
    funext ω
    exact normedCoordProj_eq_dirOfStd G.lam_pos x φ (G.X₁ ω)
  have hdirY_meas : Measurable dirY := hdir_meas
  have h_lhs_polar :
      (∫ ω in v ⁻¹' B,
          (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (G.X₁ ω) * h_dir (v ω) ∂P) =
        ∫ e : Metric.sphere (0 : EuclideanSpace ℝ (Fin J)) 1,
          (2 * Real.pi) ^ (-(J : ℝ) / 2) *
            Real.exp (-(‖shiftVec G x J‖ ^ 2 - ⟪shiftVec G x J, e.1⟫_ℝ ^ 2) / 2) *
            ∫ r in Ioi (0 : ℝ),
              r ^ (J - 1) * Real.exp (-(r - ⟪shiftVec G x J, e.1⟫_ℝ) ^ 2 / 2) *
                (B.indicator (fun w ↦ h_dir w) (dirY (r • e.1)) *
                  F (δ ^ 2 - ‖dirY (r • e.1)‖ ^ 2 * ‖r • e.1‖ ^ 2))
                ∂volume ∂volume.toSphere := by
    let Φ_L : EuclideanSpace ℝ (Fin J) → ℝ := fun y ↦
      B.indicator (fun w ↦ h_dir w) (dirY y) * F (δ ^ 2 - ‖dirY y‖ ^ 2 * ‖y‖ ^ 2)
    have hΦ_L_meas : Measurable Φ_L :=
      ((hh_meas.indicator hB).comp hdirY_meas).mul
        (hF_meas.comp (measurable_const.sub
          (((hdirY_meas.norm.pow_const 2)).mul (measurable_norm.pow_const 2))))
    have hΦ_L_bound : ∃ C : ℝ, ∀ y, |Φ_L y| ≤ C := by
      refine ⟨1, fun y ↦ ?_⟩
      dsimp only [Φ_L]
      rw [abs_mul, abs_of_nonneg (hF0 _)]
      have hb : |B.indicator (fun w ↦ h_dir w) (dirY y)| ≤ 1 := by
        by_cases h : dirY y ∈ B
        · rw [indicator_of_mem h, abs_of_nonneg (hh_nonneg _)]; exact hh_le_one _
        · simp [h]
      exact (mul_le_mul hb (hF1 _) (hF0 _) zero_le_one).trans_eq (one_mul _)
    have hdisint :=
      indepFun_integral_indicator_mul
        (g := fun y ↦ δ ^ 2 - ‖dirY y‖ ^ 2 * ‖y‖ ^ 2)
        (indepFun_stdVec_tailAfterJ G x J) hY_meas (measurable_tailAfterJ G x J)
        ((hh_meas.indicator hB).comp hdirY_meas)
        (measurable_const.sub
          (((hdirY_meas.norm.pow_const 2)).mul (measurable_norm.pow_const 2)))
        ⟨1, fun y ↦ by
          change |B.indicator h_dir (dirY y)| ≤ 1
          by_cases h : dirY y ∈ B
          · rw [indicator_of_mem h, abs_of_nonneg (hh_nonneg _)]; exact hh_le_one _
          · simp [h]⟩
    have hv_app : ∀ ω, v ω = dirY (Y ω) := fun ω ↦ congrFun hv_eq ω
    have hrewrite_lhs :
        (∫ ω in v ⁻¹' B,
            (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (G.X₁ ω) * h_dir (v ω) ∂P) =
          ∫ ω, {p : EuclideanSpace ℝ (Fin J) × ℝ |
            p.2 ≤ δ ^ 2 - ‖dirY p.1‖ ^ 2 * ‖p.1‖ ^ 2}.indicator (fun _ ↦ (1 : ℝ))
              (Y ω, tailAfterJ G x J ω) *
            B.indicator (fun w ↦ h_dir w) (dirY (Y ω)) ∂P := by
      rw [← integral_indicator (hv_meas hB)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hmem : G.X₁ ω ∈ localBall x δ ↔
          tailAfterJ G x J ω ≤ δ ^ 2 - ‖dirY (Y ω)‖ ^ 2 * ‖Y ω‖ ^ 2 :=
        mem_localBall_iff_tailAfterJ G x hδ.le J ω
      rw [hv_eq]
      by_cases hBω : dirY (Y ω) ∈ B <;> by_cases hNω : G.X₁ ω ∈ localBall x δ
      · have hmem' := hmem.mp hNω
        simp [hBω, hNω, hmem']
      · have hmem' : ¬ (tailAfterJ G x J ω ≤ δ ^ 2 - ‖dirY (Y ω)‖ ^ 2 * ‖Y ω‖ ^ 2) :=
          fun h ↦ hNω (hmem.mpr h)
        simp [hBω, hNω, hmem']
      · simp [hBω]
      · simp [hBω]
    have hdisint' :
        (∫ ω, {p : EuclideanSpace ℝ (Fin J) × ℝ |
            p.2 ≤ δ ^ 2 - ‖dirY p.1‖ ^ 2 * ‖p.1‖ ^ 2}.indicator (fun _ ↦ (1 : ℝ))
              (Y ω, tailAfterJ G x J ω) *
            B.indicator (fun w ↦ h_dir w) (dirY (Y ω)) ∂P) =
          ∫ ω, Φ_L (Y ω) ∂P := hdisint
    rw [hrewrite_lhs, hdisint']
    exact integral_stdVec_eq_polar G x hJ Φ_L hΦ_L_meas hΦ_L_bound
  have h_rhs_polar :
      (∫ ω in v ⁻¹' B,
          (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (G.X₁ ω) *
            A.indicator (fun _ ↦ (1 : ℝ)) ‖Y ω‖ ∂P) =
        ∫ e : Metric.sphere (0 : EuclideanSpace ℝ (Fin J)) 1,
          (2 * Real.pi) ^ (-(J : ℝ) / 2) *
            Real.exp (-(‖shiftVec G x J‖ ^ 2 - ⟪shiftVec G x J, e.1⟫_ℝ ^ 2) / 2) *
            ∫ r in Ioi (0 : ℝ),
              r ^ (J - 1) * Real.exp (-(r - ⟪shiftVec G x J, e.1⟫_ℝ) ^ 2 / 2) *
                (B.indicator (fun w ↦ A.indicator (fun _ ↦ (1 : ℝ)) ‖r • e.1‖)
                    (dirY (r • e.1)) *
                  F (δ ^ 2 - ‖dirY (r • e.1)‖ ^ 2 * ‖r • e.1‖ ^ 2))
                ∂volume ∂volume.toSphere := by
    let Φ_R : EuclideanSpace ℝ (Fin J) → ℝ := fun y ↦
      B.indicator (fun _ ↦ (1 : ℝ)) (dirY y) * A.indicator (fun _ ↦ (1 : ℝ)) ‖y‖ *
        F (δ ^ 2 - ‖dirY y‖ ^ 2 * ‖y‖ ^ 2)
    have hΦ_R_meas : Measurable Φ_R :=
      (((measurable_const.indicator hB).comp hdirY_meas).mul
        ((measurable_const.indicator hA).comp measurable_norm)).mul
        (hF_meas.comp (measurable_const.sub
          (((hdirY_meas.norm.pow_const 2)).mul (measurable_norm.pow_const 2))))
    have hΦ_R_bound : ∃ C : ℝ, ∀ y, |Φ_R y| ≤ C := by
      refine ⟨1, fun y ↦ ?_⟩
      dsimp only [Φ_R]
      rw [abs_mul, abs_mul, abs_of_nonneg (hF0 _)]
      have h1 : |B.indicator (fun _ ↦ (1 : ℝ)) (dirY y)| ≤ 1 := by
        by_cases h : dirY y ∈ B <;> simp [h]
      have h2 : |A.indicator (fun _ ↦ (1 : ℝ)) ‖y‖| ≤ 1 := by
        by_cases h : ‖y‖ ∈ A <;> simp [h]
      have h12 : |B.indicator (fun _ ↦ (1 : ℝ)) (dirY y)| *
          |A.indicator (fun _ ↦ (1 : ℝ)) ‖y‖| ≤ 1 :=
        (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (mul_le_mul h12 (hF1 _) (hF0 _) zero_le_one).trans_eq (one_mul _)
    have hdisint :=
      indepFun_integral_indicator_mul
        (g := fun y ↦ δ ^ 2 - ‖dirY y‖ ^ 2 * ‖y‖ ^ 2)
        (indepFun_stdVec_tailAfterJ G x J) hY_meas (measurable_tailAfterJ G x J)
        (((measurable_const.indicator hB).comp hdirY_meas).mul
          ((measurable_const.indicator hA).comp measurable_norm))
        (measurable_const.sub
          (((hdirY_meas.norm.pow_const 2)).mul (measurable_norm.pow_const 2)))
        ⟨1, fun y ↦ by
          change
            |B.indicator (fun _ ↦ (1 : ℝ)) (dirY y) * A.indicator (fun _ ↦ (1 : ℝ)) ‖y‖| ≤ 1
          rw [abs_mul]
          have h1 : |B.indicator (fun _ ↦ (1 : ℝ)) (dirY y)| ≤ 1 := by
            by_cases h : dirY y ∈ B <;> simp [h]
          have h2 : |A.indicator (fun _ ↦ (1 : ℝ)) ‖y‖| ≤ 1 := by
            by_cases h : ‖y‖ ∈ A <;> simp [h]
          exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)⟩
    have hrewrite_rhs :
        (∫ ω in v ⁻¹' B,
            (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (G.X₁ ω) *
              A.indicator (fun _ ↦ (1 : ℝ)) ‖Y ω‖ ∂P) =
          ∫ ω, {p : EuclideanSpace ℝ (Fin J) × ℝ |
            p.2 ≤ δ ^ 2 - ‖dirY p.1‖ ^ 2 * ‖p.1‖ ^ 2}.indicator (fun _ ↦ (1 : ℝ))
              (Y ω, tailAfterJ G x J ω) *
            (B.indicator (fun _ ↦ (1 : ℝ)) (dirY (Y ω)) *
              A.indicator (fun _ ↦ (1 : ℝ)) ‖Y ω‖) ∂P := by
      rw [← integral_indicator (hv_meas hB)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hmem : G.X₁ ω ∈ localBall x δ ↔
          tailAfterJ G x J ω ≤ δ ^ 2 - ‖dirY (Y ω)‖ ^ 2 * ‖Y ω‖ ^ 2 :=
        mem_localBall_iff_tailAfterJ G x hδ.le J ω
      rw [hv_eq]
      by_cases hBω : dirY (Y ω) ∈ B <;> by_cases hNω : G.X₁ ω ∈ localBall x δ <;>
        by_cases hAω : ‖Y ω‖ ∈ A
      · have hmem' := hmem.mp hNω
        simp [hBω, hNω, hAω, hmem']
      · have hmem' := hmem.mp hNω
        simp [hBω, hNω, hAω, hmem']
      · have hmem' : ¬ (tailAfterJ G x J ω ≤ δ ^ 2 - ‖dirY (Y ω)‖ ^ 2 * ‖Y ω‖ ^ 2) :=
          fun h ↦ hNω (hmem.mpr h)
        simp [hBω, hNω, hAω, hmem']
      · have hmem' : ¬ (tailAfterJ G x J ω ≤ δ ^ 2 - ‖dirY (Y ω)‖ ^ 2 * ‖Y ω‖ ^ 2) :=
          fun h ↦ hNω (hmem.mpr h)
        simp [hBω, hNω, hAω, hmem']
      · simp [hBω, hAω]
      · simp [hBω, hAω]
      · simp [hBω, hAω]
      · simp [hBω, hAω]
    have hdisint' :
        (∫ ω, {p : EuclideanSpace ℝ (Fin J) × ℝ |
            p.2 ≤ δ ^ 2 - ‖dirY p.1‖ ^ 2 * ‖p.1‖ ^ 2}.indicator (fun _ ↦ (1 : ℝ))
              (Y ω, tailAfterJ G x J ω) *
            (B.indicator (fun _ ↦ (1 : ℝ)) (dirY (Y ω)) *
              A.indicator (fun _ ↦ (1 : ℝ)) ‖Y ω‖) ∂P) =
          ∫ ω, Φ_R (Y ω) ∂P := hdisint
    rw [hrewrite_rhs, hdisint', integral_stdVec_eq_polar G x hJ Φ_R hΦ_R_meas hΦ_R_bound]
    refine integral_congr_ae (Filter.Eventually.of_forall fun e ↦ ?_)
    dsimp only
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    dsimp only [Φ_R]
    by_cases hB_re : dirY (r • e.1) ∈ B <;> by_cases hA_re : ‖r • e.1‖ ∈ A <;>
      simp [hB_re, hA_re]
  have hrhs_match :
      (∫ ω in v ⁻¹' B, f_rhs ω ∂P) =
        ∫ ω in v ⁻¹' B,
          (localBall x δ).indicator (fun _ ↦ (1 : ℝ)) (G.X₁ ω) *
            A.indicator (fun _ ↦ (1 : ℝ)) ‖Y ω‖ ∂P := by
    refine setIntegral_congr_fun (hv_meas hB) fun ω _ ↦ ?_
    dsimp only [f_rhs, normLam, Y]
    rw [norm_scaleToStd]
  rw [hrhs_match, h_lhs_polar, h_rhs_polar]
  refine integral_congr_ae (Filter.Eventually.of_forall fun e ↦ ?_)
  dsimp only
  congr 1
  set w_e := scaleFromStd G.lam e.1
  set μ_e := meanProjection G x w_e
  set Z_e := radialNormConst F J δ (‖w_e‖ ^ 2) μ_e
  have he_norm : ‖e.1‖ = 1 := by simp
  have hcongr_lhs :
      (∫ r in Ioi (0 : ℝ),
        r ^ (J - 1) * Real.exp (-(r - ⟪shiftVec G x J, e.1⟫_ℝ) ^ 2 / 2) *
          (B.indicator (fun w ↦ h_dir w) (dirY (r • e.1)) *
            F (δ ^ 2 - ‖dirY (r • e.1)‖ ^ 2 * ‖r • e.1‖ ^ 2)) ∂volume) =
      B.indicator (fun _ ↦ 1) w_e *
        ∫ r in Ioi (0 : ℝ), radialKernel F J δ (‖w_e‖ ^ 2) μ_e r * h_dir w_e ∂volume := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hdir_re : dirY (r • e.1) = w_e := dirOfStd_smul_pos G.lam he_norm hr
    have hnorm_re : ‖r • e.1‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, he_norm, mul_one]
    have hμ_re : ⟪shiftVec G x J, e.1⟫_ℝ = μ_e := (meanProjection_scaleFromStd G x e.1).symm
    have hker_r : radialKernel F J δ (‖w_e‖ ^ 2) μ_e r =
        F (δ ^ 2 - ‖w_e‖ ^ 2 * r ^ 2) * r ^ (J - 1) * Real.exp (-(r - μ_e) ^ 2 / 2) := by
      rw [radialKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hr h]
    rw [hdir_re, hnorm_re, hμ_re, hker_r]
    by_cases hwB : w_e ∈ B <;> simp [hwB]; ring
  have hcongr_rhs :
      (∫ r in Ioi (0 : ℝ),
        r ^ (J - 1) * Real.exp (-(r - ⟪shiftVec G x J, e.1⟫_ℝ) ^ 2 / 2) *
          (B.indicator (fun w ↦ A.indicator (fun _ ↦ (1 : ℝ)) ‖r • e.1‖) (dirY (r • e.1)) *
            F (δ ^ 2 - ‖dirY (r • e.1)‖ ^ 2 * ‖r • e.1‖ ^ 2)) ∂volume) =
      B.indicator (fun _ ↦ 1) w_e *
        ∫ r in Ioi (0 : ℝ),
          radialKernel F J δ (‖w_e‖ ^ 2) μ_e r * A.indicator (fun _ ↦ (1 : ℝ)) r ∂volume := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hdir_re : dirY (r • e.1) = w_e := dirOfStd_smul_pos G.lam he_norm hr
    have hnorm_re : ‖r • e.1‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, he_norm, mul_one]
    have hμ_re : ⟪shiftVec G x J, e.1⟫_ℝ = μ_e := (meanProjection_scaleFromStd G x e.1).symm
    have hker_r : radialKernel F J δ (‖w_e‖ ^ 2) μ_e r =
        F (δ ^ 2 - ‖w_e‖ ^ 2 * r ^ 2) * r ^ (J - 1) * Real.exp (-(r - μ_e) ^ 2 / 2) := by
      rw [radialKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hr h]
    rw [hdir_re, hnorm_re, hμ_re, hker_r]
    by_cases hwB : w_e ∈ B <;> by_cases hrA : r ∈ A <;> simp [hwB, hrA]; ring
  rw [hcongr_lhs, hcongr_rhs]
  congr 1
  have hZ_eq : Z_e = ∫ s in Ioi (0 : ℝ), radialKernel F J δ (‖w_e‖ ^ 2) μ_e s :=
    radialNormConst_def _ _ _ _ _
  have hZ_nonneg : 0 ≤ Z_e := by
    rw [hZ_eq]
    exact setIntegral_nonneg measurableSet_Ioi fun r _ ↦ radialKernel_nonneg hF0 _ _ _ _ _
  rcases eq_or_lt_of_le hZ_nonneg with hZ0 | hZ_pos
  · have hae0 : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
        radialKernel F J δ (‖w_e‖ ^ 2) μ_e r = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun r ↦ radialKernel_nonneg hF0 _ _ _ _ _)
        (integrableOn_radialKernel hF_meas hF0 hF1 J δ _ _)).mp (hZ_eq ▸ hZ0.symm)
    have h1 :
        ∫ r in Ioi (0 : ℝ), radialKernel F J δ (‖w_e‖ ^ 2) μ_e r * h_dir w_e ∂volume = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae0] with r hr; simp [hr]
    have h2 : ∫ r in Ioi (0 : ℝ),
        radialKernel F J δ (‖w_e‖ ^ 2) μ_e r * A.indicator (fun _ ↦ (1 : ℝ)) r ∂volume = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae0] with r hr; simp [hr]
    rw [h1, h2]
  · have hleft :
        ∫ r in Ioi (0 : ℝ), radialKernel F J δ (‖w_e‖ ^ 2) μ_e r * h_dir w_e ∂volume =
          Z_e * h_dir w_e := by
      rw [integral_mul_const, hZ_eq]
    have hright :
        ∫ r in Ioi (0 : ℝ),
            radialKernel F J δ (‖w_e‖ ^ 2) μ_e r * A.indicator (fun _ ↦ (1 : ℝ)) r ∂volume =
          Z_e * h_dir w_e := by
      have hdir_eq : h_dir w_e =
          (∫ t in A, radialKernel F J δ (‖w_e‖ ^ 2) μ_e t) / Z_e := by
        dsimp only [h_dir]
        simp_rw [radialDensityAt_def]
        have heq_fn :
            (fun t : ℝ ↦
              if 0 < radialNormConst F J δ (‖w_e‖ ^ 2) (meanProjection G x w_e) then
                radialKernel F J δ (‖w_e‖ ^ 2) (meanProjection G x w_e) t /
                  radialNormConst F J δ (‖w_e‖ ^ 2) (meanProjection G x w_e)
              else if 0 < t then Real.exp (-t) else 0) =
              fun t : ℝ ↦ radialKernel F J δ (‖w_e‖ ^ 2) μ_e t / Z_e := by
          funext t
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hZ_pos h]
        rw [heq_fn, integral_div]
      rw [hdir_eq, mul_div_cancel₀ _ hZ_pos.ne']
      have hIoi_eq :
          (∫ r in Ioi (0 : ℝ),
              radialKernel F J δ (‖w_e‖ ^ 2) μ_e r * A.indicator (fun _ ↦ (1 : ℝ)) r ∂volume) =
            ∫ r, A.indicator (fun t ↦ radialKernel F J δ (‖w_e‖ ^ 2) μ_e t) r ∂volume := by
        rw [← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
        by_cases hr0 : 0 < r <;> by_cases hrA : r ∈ A
        · simp [hr0, hrA]
        · simp [hr0, hrA]
        · simp [radialKernel_def, hr0, hrA]
        · simp [hr0, hrA]
      rw [hIoi_eq, integral_indicator hA]
    rw [hleft, hright]

end RadialDensity

end Papers.arxiv_2504_05819
