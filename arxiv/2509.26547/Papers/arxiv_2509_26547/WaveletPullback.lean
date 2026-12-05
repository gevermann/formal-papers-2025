module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Tolsa, "Riesz transforms and the
   BAUPP and BWGL criteria for uniform rectifiability", arXiv:2509.26547v1,
   https://arxiv.org/abs/2509.26547v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26547.PlaneGeometry
public import Papers.arxiv_2509_26547.RieszOscillation

/-!
# Pullback Cylinder Wavelets and Scale-Unrestricted BMO Bounds for arXiv:2509.26547

This module develops the functional-analytic and geometric ingredients used in Section 2 of Xavier
Tolsa's paper *Riesz transforms and the BAUPP and BWGL criteria for uniform rectifiability*
(`arXiv:2509.26547`, Lemma `lemaux`, lines 566–643): orthogonal equivariance of truncated Riesz
transforms and set means, scale-unrestricted local $L^\infty \to \mathrm{BMO}$ $L^2$-oscillation,
thin-boundary cylinder collar estimates, and $L^2$ approximation of cylinder step differences by
Lipschitz zero-mean wavelets.

## Main declarations

* `Papers.«arxiv-2509.26547».cylinderWavelet`: zero-mean Lipschitz bump difference associated with
  a rotated cylinder pair $(P_t, P_b)$ at collar scale $\rho$.
* `Papers.«arxiv-2509.26547».cylinderStepDiff`: $L^2$-normalized indicator difference on
  $\Phi^{-1}(P_t)$ and $\Phi^{-1}(P_b)$.
* `Papers.«arxiv-2509.26547».integral_sq_cylinderStepDiff_sub_wavelet_le`: $L^2(\mu)$ error bound
  between `cylinderStepDiff` and `cylinderWavelet`.
* `Papers.«arxiv-2509.26547».cylinderWavelet_properties`: ball support, zero mean, and scale-aware
  Lipschitz bound for `cylinderWavelet`.

## Source correspondence

* `BAUP-BWGL.tex` (`arXiv:2509.26547`, Section 2, Lemma `lemaux`,
  lines 566–643).

-/

public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_26547

/-- Ambient Euclidean space $\mathbb{R}^{n+1}$ of codimension $1$ for $n$-ADR measures. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. Dyadic Cube Scale Helpers, Orthogonal Equivariance, and Pullback Cutoffs -/

section HelpersAndEquivariance

private lemma cube_ancestor_sideLength_eq {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} (Q : D.Cube) (j : ℕ) :
    (Q.ancestor j).sideLength = Q.sideLength * (2 : ℝ) ^ j := by
  change twoScale (Q.level - j) = twoScale Q.level * (2 : ℝ) ^ j; exact twoScale_sub_nat Q.level j

private lemma cube_sideLength_le_ancestor {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} (Q : D.Cube) (j : ℕ) :
    Q.sideLength ≤ (Q.ancestor j).sideLength := by
  rw [cube_ancestor_sideLength_eq]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two; nlinarith [Q.sideLength_pos]

lemma cube_sideLength_le_of_isDescendantOf {m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} {D : DavidSemmesLattice m E}
    {Q R : D.Cube} (hQR : Q.IsDescendantOf R) : Q.sideLength ≤ R.sideLength := by
  obtain ⟨k, hlev, _⟩ := DavidSemmesLattice.Cube.isDescendantOf_iff.mp hQR
  change twoScale Q.level ≤ twoScale R.level; exact twoScale_anti (by omega)

private lemma mem_cube_ball_iff {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} {Q : D.Cube} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ Q.ball ↔ dist x Q.center < 2 * Q.sideLength := Metric.mem_ball

private lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hx]; norm_num

lemma ball_measure_ne_top_of_growth {n : ℕ} {A r : ℝ} {μ : Measure (Euc n)}
    (hgrow : HasUpperGrowth n A μ) (x : Euc n) (hr : 0 < r) : μ (Metric.ball x r) ≠ ⊤ :=
  ((hgrow.2 x r hr).trans_lt ENNReal.ofReal_lt_top).ne

lemma memLp_indicator_one {n : ℕ} {μ : Measure (Euc n)}
    {S : Set (Euc n)} (hSm : MeasurableSet S) (hS_fin : μ S ≠ ⊤) :
    MemLp (S.indicator (1 : Euc n → ℝ)) 2 μ :=
  memLp_indicator_const 2 hSm.nullMeasurableSet (1 : ℝ) (Or.inr hS_fin)

lemma cube_sideLength_pow_le_measure {n : ℕ} {C : ℝ} {μ : Measure (Euc n)}
    (hμ : IsADRegularMeasureWith n C μ) {D : DavidSemmesLattice (n + 1) μ.support} (Q : D.Cube)
    (hQ_sc : ENNReal.ofReal (2 * Q.sideLength) ≤ Metric.ediam μ.support) :
    Q.sideLength ^ n ≤ C * (1024 : ℝ) ^ n * μ.real Q.carrier := by
  have hC := hμ.pos_constant; have hQ_lo := (cube_measure_real_bounds hμ Q hQ_sc).1
  calc Q.sideLength ^ n
      = (C * (1024 : ℝ) ^ n) * (C⁻¹ * (1 / 1024 : ℝ) ^ n * Q.sideLength ^ n) := by
        rw [one_div, inv_pow]; field_simp [hC.ne']
    _ ≤ _ := by gcongr

lemma truncatedRieszTransform_map_pullback {n : ℕ} {μ : Measure (Euc n)}
    (Φ : Euc n ≃ₗᵢ[ℝ] Euc n) {ε : ℝ} {g : Euc n → ℝ} {x : Euc n}
    (hint : IntegrableOn (fun z ↦ g (Φ z) • rieszLayerKernel n (x - z)) {z | ε < dist x z} μ) :
    truncatedRieszTransform n (Measure.map Φ μ) ε g (Φ x) =
      Φ (truncatedRieszTransform n μ ε (fun z ↦ g (Φ z)) x) := by
  let E : Set (Euc n) := {y | ε < dist (Φ x) y}
  have hpre : Φ ⁻¹' E = {z | ε < dist x z} := by
    ext z; simp only [E, mem_preimage, Set.mem_ofPred_eq, Φ.dist_map]
  have hmap_eq : Measure.map (⇑Φ) μ = Measure.map (⇑Φ.toHomeomorph.toMeasurableEquiv) μ := rfl
  have hcomm := Φ.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hint
  change ∫ z in {z | ε < dist x z}, Φ (g (Φ z) • rieszLayerKernel n (x - z)) ∂μ =
    Φ (∫ z in {z | ε < dist x z}, g (Φ z) • rieszLayerKernel n (x - z) ∂μ) at hcomm
  rw [truncatedRieszTransform_apply, truncatedRieszTransform_apply, hmap_eq,
    Φ.toHomeomorph.toMeasurableEquiv.measurableEmbedding.setIntegral_map
      (fun y ↦ g y • rieszLayerKernel n (Φ x - y)) E,
    show (⇑Φ.toHomeomorph.toMeasurableEquiv : _ → _) ⁻¹' E = {z | ε < dist x z} from hpre,
    ← hcomm]
  exact setIntegral_congr_fun
    (measurableSet_lt measurable_const (continuous_const.dist continuous_id).measurable)
    fun z _ ↦ by
      change g (Φ z) • rieszLayerKernel n (Φ x - Φ z) = Φ (g (Φ z) • rieszLayerKernel n (x - z))
      rw [← map_sub, rieszLayerKernel_isometry, map_smul]

lemma setMean_map_pullback {n : ℕ} {μ : Measure (Euc n)}
    (Φ : Euc n ≃ₗᵢ[ℝ] Euc n) {S : Set (Euc n)} (hSm : MeasurableSet S)
    (f : Euc n → Euc n) :
    setMean (Measure.map Φ μ) S f = setMean μ (Φ ⁻¹' S) (fun z ↦ f (Φ z)) := by
  have hmap_eq : Measure.map (⇑Φ) μ = Measure.map (⇑Φ.toHomeomorph.toMeasurableEquiv) μ := rfl
  rw [setMean_apply, setMean_apply, Measure.real, Measure.real,
    Measure.map_apply Φ.continuous.measurable hSm,
    hmap_eq, Φ.toHomeomorph.toMeasurableEquiv.measurableEmbedding.setIntegral_map f S]
  rfl

private noncomputable def pullbackCutoff {n : ℕ} (Φ : Euc n ≃ₗᵢ[ℝ] Euc n)
    (P : ClosedCylinder n) (ρ : ℝ) (x : Euc n) : ℝ := cylinderCutoff P ρ (Φ x)

private lemma lipschitzWith_pullbackCutoff {n : ℕ} (Φ : Euc n ≃ₗᵢ[ℝ] Euc n)
    (P : ClosedCylinder n) {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzWith (Real.toNNReal ρ⁻¹) (pullbackCutoff Φ P ρ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [pullbackCutoff, Φ.dist_map] using
      (lipschitzWith_cylinderCutoff P hρ).dist_le_mul (Φ x) (Φ y)

private lemma memLp_pullbackCutoff_of_supp {n : ℕ} {μ : Measure (Euc n)}
    (Φ : Euc n ≃ₗᵢ[ℝ] Euc n) (P : ClosedCylinder n) {ρ : ℝ} (hρ : 0 < ρ)
    {B : Set (Euc n)} (hB_fin : μ B ≠ ⊤)
    (hsupp : ∀ x, pullbackCutoff Φ P ρ x ≠ 0 → x ∈ B) : MemLp (pullbackCutoff Φ P ρ) 2 μ := by
  have haesm : AEStronglyMeasurable (pullbackCutoff Φ P ρ) μ :=
    (lipschitzWith_pullbackCutoff Φ P hρ).continuous.aestronglyMeasurable
  let B' := toMeasurable μ B
  have hB'm : MeasurableSet B' := measurableSet_toMeasurable μ B
  have hB'_fin : μ B' ≠ ⊤ := by rwa [measure_toMeasurable]
  refine (memLp_indicator_one hB'm hB'_fin).mono' haesm (ae_of_all _ fun x ↦ ?_)
  dsimp only [pullbackCutoff]
  by_cases hx : x ∈ B'
  · rw [Set.indicator_of_mem hx, Pi.one_apply,
      Real.norm_of_nonneg (cylinderCutoff_nonneg P ρ (Φ x))]
    exact cylinderCutoff_le_one P hρ (Φ x)
  · rw [Set.indicator_of_notMem hx, Real.norm_of_nonneg (cylinderCutoff_nonneg P ρ (Φ x))]
    by_contra! hgt; exact hx (subset_toMeasurable μ B (hsupp x hgt.ne'))

private lemma integral_comp_pullbackCutoff_sub_indicator {n : ℕ} {μ : Measure (Euc n)}
    (Φ : Euc n ≃ₗᵢ[ℝ] Euc n) (P : ClosedCylinder n) {ρ : ℝ} (hρ : 0 < ρ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ x, φ (pullbackCutoff Φ P ρ x - (Φ ⁻¹' P.carrier).indicator (1 : Euc n → ℝ) x) ∂μ =
      ∫ y, φ (cylinderCutoff P ρ y - P.carrier.indicator 1 y) ∂(Measure.map Φ μ) := by
  have haesm : AEStronglyMeasurable
      (fun y ↦ φ (cylinderCutoff P ρ y - P.carrier.indicator (1 : Euc n → ℝ) y))
      (Measure.map Φ μ) :=
    hφ.comp_aestronglyMeasurable
      ((lipschitzWith_cylinderCutoff P hρ).continuous.aestronglyMeasurable.sub
        ((measurable_const (a := (1 : ℝ))).indicator
          P.measurableSet_carrier).aestronglyMeasurable)
  have hpre_ind : ∀ x, (Φ ⁻¹' P.carrier).indicator (1 : Euc n → ℝ) x =
      P.carrier.indicator (1 : Euc n → ℝ) (Φ x) := fun x ↦ by
    by_cases hx : Φ x ∈ P.carrier <;> simp [hx]
  simp_rw [pullbackCutoff, hpre_ind]; exact (integral_map Φ.continuous.aemeasurable haesm).symm

private lemma integral_abs_pullbackCutoff_sub_indicator_le {n : ℕ} {μ : Measure (Euc n)}
    (Φ : Euc n ≃ₗᵢ[ℝ] Euc n) {P : ClosedCylinder n} (hP : P.carrier.Nonempty)
    {ρ : ℝ} (hρ : 0 < ρ) (hthick : μ (Φ ⁻¹' Metric.thickening ρ P.carrier) ≠ ⊤) :
    ∫ x, |pullbackCutoff Φ P ρ x - (Φ ⁻¹' P.carrier).indicator (1 : Euc n → ℝ) x| ∂μ ≤
      μ.real (Φ ⁻¹' (Metric.thickening ρ P.carrier \ P.carrier)) := by
  dsimp only [Measure.real]
  rw [integral_comp_pullbackCutoff_sub_indicator Φ P hρ continuous_abs,
    ← Measure.map_apply Φ.continuous.measurable
      (Metric.isOpen_thickening.measurableSet.diff P.measurableSet_carrier)]
  refine integral_abs_cylinderCutoff_sub_indicator_le hP hρ ?_
  rwa [Measure.map_apply Φ.continuous.measurable Metric.isOpen_thickening.measurableSet]

private lemma integral_sq_pullbackCutoff_sub_indicator_le {n : ℕ} {μ : Measure (Euc n)}
    (Φ : Euc n ≃ₗᵢ[ℝ] Euc n) {P : ClosedCylinder n} (hP : P.carrier.Nonempty)
    {ρ : ℝ} (hρ : 0 < ρ) (hthick : μ (Φ ⁻¹' Metric.thickening ρ P.carrier) ≠ ⊤) :
    ∫ x, (pullbackCutoff Φ P ρ x - (Φ ⁻¹' P.carrier).indicator (1 : Euc n → ℝ) x) ^ 2 ∂μ ≤
      μ.real (Φ ⁻¹' (Metric.thickening ρ P.carrier \ P.carrier)) := by
  dsimp only [Measure.real]
  rw [integral_comp_pullbackCutoff_sub_indicator Φ P hρ (continuous_pow 2),
    ← Measure.map_apply Φ.continuous.measurable
      (Metric.isOpen_thickening.measurableSet.diff P.measurableSet_carrier)]
  refine integral_sq_cylinderCutoff_sub_indicator_le hP hρ ?_
  rwa [Measure.map_apply Φ.continuous.measurable Metric.isOpen_thickening.measurableSet]

end HelpersAndEquivariance

/-! ### 2. Scale-Unrestricted Local $L^\infty \to \mathrm{BMO}$ Oscillation Bound -/

section ScaleUnrestrictedBMO

lemma integrableOn_smul_rieszLayerKernel_of_growth {n : ℕ} {A ε : ℝ} {μ : Measure (Euc n)}
    (hn : 1 ≤ n) (hgrow : HasUpperGrowth n A μ) (hε : 0 < ε) {f : Euc n → ℝ} (hf : MemLp f 2 μ)
    (x : Euc n) : IntegrableOn (fun y ↦ f y • rieszLayerKernel n (x - y)) {y | ε < dist x y} μ := by
  let E : Set (Euc n) := {y | ε < dist x y}
  have hEm : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_const.dist continuous_id).measurable
  let k : Euc n → ℝ := fun y ↦ ‖x - y‖ ^ (-(n : ℝ))
  have hk_memLp : MemLp k 2 (μ.restrict E) := by
    refine ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top)
      ((continuous_const.sub continuous_id).norm.measurable.pow_const
        _).aestronglyMeasurable).mpr ?_
    simp only [ENNReal.toReal_ofNat]
    have hE_sub : E ⊆ (Metric.ball x ε)ᶜ := fun y hy hb ↦ by
      rw [Metric.mem_ball, dist_comm] at hb; exact not_lt.mpr hb.le hy
    have hpt : ∀ y ∈ E,
        ‖k y‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (ε ^ (1 - (n : ℝ)) * ‖x - y‖ ^ (-(n : ℝ) - 1)) := fun y hy ↦ by
      have hxy_ge : ε ≤ ‖x - y‖ := by
        have hlt : ε < dist x y := hy; rw [dist_eq_norm] at hlt; exact hlt.le
      have hkn : 0 ≤ k y := Real.rpow_nonneg (norm_nonneg _) _
      rw [← ofReal_norm, Real.norm_of_nonneg hkn, ENNReal.rpow_two, ← ENNReal.ofReal_pow hkn 2]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show k y ^ 2 = ‖x - y‖ ^ (1 - (n : ℝ)) * ‖x - y‖ ^ (-(n : ℝ) - 1) by
        dsimp only [k]; rw [← Real.rpow_natCast (‖x - y‖ ^ (-(n : ℝ))) 2,
          ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_add (lt_of_lt_of_le hε hxy_ge)]
        congr 1; push_cast; ring]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hε hxy_ge
        (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])) (Real.rpow_nonneg (norm_nonneg _) _)
    have hlint : ∫⁻ y in E, ‖k y‖ₑ ^ (2 : ℝ) ∂μ ≤
        ENNReal.ofReal (ε ^ (1 - (n : ℝ))) * ENNReal.ofReal (2 * (2 : ℝ) ^ n * A * ε⁻¹) := by
      calc ∫⁻ y in E, ‖k y‖ₑ ^ (2 : ℝ) ∂μ
          ≤ ∫⁻ y in E, ENNReal.ofReal (ε ^ (1 - (n : ℝ)) * ‖x - y‖ ^ (-(n : ℝ) - 1)) ∂μ :=
            setLIntegral_mono' hEm hpt
        _ ≤ ∫⁻ y in (Metric.ball x ε)ᶜ,
              ENNReal.ofReal (ε ^ (1 - (n : ℝ)) * ‖x - y‖ ^ (-(n : ℝ) - 1)) ∂μ :=
            lintegral_mono_set hE_sub
        _ = ENNReal.ofReal (ε ^ (1 - (n : ℝ))) *
              ∫⁻ y in (Metric.ball x ε)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ) - 1)) ∂μ := by
            simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg hε.le _)]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (ε ^ (1 - (n : ℝ))) * ENNReal.ofReal (2 * (2 : ℝ) ^ n * A * ε⁻¹) :=
            mul_le_mul_right (setLIntegral_rpow_neg_succ_le hgrow x hε) _
    exact hlint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hcont_Ky : ContinuousOn (fun y ↦ rieszLayerKernel n (x - y)) E :=
    ((continuous_norm.continuousOn.rpow_const fun _ hz ↦
      Or.inl (norm_ne_zero_iff.mpr hz)).smul continuousOn_id).comp
      (continuous_const.sub continuous_id).continuousOn fun y hy ↦ by
        rw [Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_zero]
        rintro rfl; have hlt : ε < dist x x := hy; rw [dist_self] at hlt; linarith
  refine ((hf.restrict E).integrable_mul hk_memLp).norm.mono'
    ((hf.aestronglyMeasurable.restrict).smul (hcont_Ky.aestronglyMeasurable hEm)) ?_
  filter_upwards [ae_restrict_mem hEm] with y hy
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt : ε < dist x y := hy; rw [h, dist_self] at hlt; linarith
  rw [Pi.mul_apply, norm_smul, Real.norm_eq_abs, norm_rieszLayerKernel_of_ne_zero hxy,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

private lemma norm_truncatedRieszTransform_near_le {n : ℕ} {A ε_tr : ℝ} {μ : Measure (Euc n)}
    (hgrow : HasUpperGrowth n A μ) (hε_pos : 0 < ε_tr) {g : Euc n → ℝ}
    (hg_meas : Measurable g) (hg_bound : ∀ x, |g x| ≤ 1) (x₀ z : Euc n) :
    ‖truncatedRieszTransform n μ ε_tr ((Metric.ball x₀ (2 * ε_tr)).indicator g) z‖ ≤
      A * (2 : ℝ) ^ n := by
  let B₂ : Set (Euc n) := Metric.ball x₀ (2 * ε_tr); let E : Set (Euc n) := {y | ε_tr < dist z y}
  have hEm : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_const.dist continuous_id).measurable
  have hB₂_meas := hgrow.2 x₀ (2 * ε_tr) (by positivity)
  have hB₂_fin : μ B₂ ≠ ⊤ := (hB₂_meas.trans_lt ENNReal.ofReal_lt_top).ne
  have hpt : ∀ y ∈ E, |B₂.indicator g y| * ‖z - y‖ ^ (-(n : ℝ)) ≤
      B₂.indicator (fun _ ↦ ε_tr ^ (-(n : ℝ))) y := fun y hy ↦ by
    by_cases hyB : y ∈ B₂
    · rw [Set.indicator_of_mem hyB, Set.indicator_of_mem hyB]
      have hzy_ge : ε_tr ≤ ‖z - y‖ := by
        have hlt : ε_tr < dist z y := hy; rw [dist_eq_norm] at hlt; exact hlt.le
      calc |g y| * ‖z - y‖ ^ (-(n : ℝ)) ≤ 1 * ε_tr ^ (-(n : ℝ)) :=
            mul_le_mul (hg_bound y)
              (Real.rpow_le_rpow_of_nonpos hε_pos hzy_ge (by linarith [Nat.cast_nonneg (α := ℝ) n]))
              (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one
        _ = ε_tr ^ (-(n : ℝ)) := one_mul _
    · rw [Set.indicator_of_notMem hyB, Set.indicator_of_notMem hyB, abs_zero, zero_mul]
  have hint_rhs : IntegrableOn (B₂.indicator (fun _ ↦ ε_tr ^ (-(n : ℝ)))) E μ :=
    ((integrableOn_const hB₂_fin).integrable_indicator measurableSet_ball).integrableOn
  have haes : AEStronglyMeasurable
      (fun y ↦ |B₂.indicator g y| * ‖z - y‖ ^ (-(n : ℝ))) (μ.restrict E) :=
    ((hg_meas.indicator measurableSet_ball).norm.mul
      ((continuous_const.sub continuous_id).norm.measurable.pow_const _)).aestronglyMeasurable
  have hA_nn : 0 ≤ A := hgrow.1.le
  calc ‖truncatedRieszTransform n μ ε_tr (B₂.indicator g) z‖
      ≤ ∫ y in E, |B₂.indicator g y| * ‖z - y‖ ^ (-(n : ℝ)) ∂μ :=
        norm_truncatedRieszTransform_le hε_pos.le (B₂.indicator g) z
    _ ≤ ∫ y in E, B₂.indicator (fun _ ↦ ε_tr ^ (-(n : ℝ))) y ∂μ :=
        setIntegral_mono_ae_restrict (hint_rhs.mono' haes
          (ae_restrict_of_forall_mem hEm fun y hyE ↦ by
            rw [Real.norm_of_nonneg
              (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
            exact hpt y hyE))
          hint_rhs ((ae_restrict_mem hEm).mono hpt)
    _ ≤ ∫ y, B₂.indicator (fun _ ↦ ε_tr ^ (-(n : ℝ))) y ∂μ :=
        setIntegral_le_integral
          ((integrableOn_const hB₂_fin).integrable_indicator measurableSet_ball)
          (ae_of_all _ fun y ↦ by
            by_cases hyB : y ∈ B₂
            · rw [Set.indicator_of_mem hyB]; positivity
            · rw [Set.indicator_of_notMem hyB]; exact le_rfl)
    _ = ε_tr ^ (-(n : ℝ)) * μ.real B₂ := by
        rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ε_tr ^ (-(n : ℝ)) * (A * (2 * ε_tr) ^ n) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hε_pos.le _)
        rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ A * (2 * ε_tr) ^ n)]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hB₂_meas
    _ = A * (2 : ℝ) ^ n := by
        rw [mul_pow, ← Real.rpow_natCast ε_tr n,
          show ε_tr ^ (-(n : ℝ)) * (A * ((2 : ℝ) ^ n * ε_tr ^ (n : ℝ))) =
            A * (2 : ℝ) ^ n * (ε_tr ^ (-(n : ℝ)) * ε_tr ^ (n : ℝ)) by ring,
          ← Real.rpow_add hε_pos, neg_add_cancel, Real.rpow_zero, mul_one]

private lemma norm_truncatedRieszTransform_far_sub_le_of_mem_ball_eps {n : ℕ} {A ε_tr : ℝ}
    {μ : Measure (Euc n)} (hn : 1 ≤ n) (hgrow : HasUpperGrowth n A μ) (hε_pos : 0 < ε_tr)
    {g : Euc n → ℝ} (hg_bound : ∀ x, |g x| ≤ 1) (hg_memLp : MemLp g 2 μ)
    {x₀ x : Euc n} (hx : x ∈ Metric.ball x₀ ε_tr) :
    ‖truncatedRieszTransform n μ ε_tr ((Metric.ball x₀ (2 * ε_tr))ᶜ.indicator g) x -
      truncatedRieszTransform n μ ε_tr ((Metric.ball x₀ (2 * ε_tr))ᶜ.indicator g) x₀‖ ≤
      ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * A) := by
  let B₂ : Set (Euc n) := Metric.ball x₀ (2 * ε_tr)
  have hB₂c_m : MeasurableSet B₂ᶜ := measurableSet_ball.compl
  have hsub_x₀ : B₂ᶜ ⊆ {y | ε_tr < dist x₀ y} := fun y hy ↦ by
    rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm] at hy
    change ε_tr < dist x₀ y; linarith
  have hsub_x : B₂ᶜ ⊆ {y | ε_tr < dist x y} := fun y hy ↦ by
    rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm] at hy
    have htri := dist_triangle x₀ x y; rw [dist_comm x₀ x] at htri
    change ε_tr < dist x y; linarith [Metric.mem_ball.mp hx]
  have hrewrite : ∀ z : Euc n, B₂ᶜ ⊆ {y | ε_tr < dist z y} →
      truncatedRieszTransform n μ ε_tr (B₂ᶜ.indicator g) z =
        ∫ y in B₂ᶜ, g y • rieszLayerKernel n (z - y) ∂μ := fun z hsub ↦ by
    rw [truncatedRieszTransform_apply,
      show (fun y ↦ B₂ᶜ.indicator g y • rieszLayerKernel n (z - y)) =
        B₂ᶜ.indicator (fun y ↦ g y • rieszLayerKernel n (z - y)) from by
        ext y; by_cases hy : y ∈ B₂ᶜ <;> simp [hy],
      setIntegral_indicator hB₂c_m, Set.inter_eq_right.mpr hsub]
  rw [hrewrite x hsub_x, hrewrite x₀ hsub_x₀, ← integral_sub
    ((integrableOn_smul_rieszLayerKernel_of_growth hn hgrow hε_pos hg_memLp x).mono_set hsub_x)
    ((integrableOn_smul_rieszLayerKernel_of_growth hn hgrow hε_pos hg_memLp x₀).mono_set hsub_x₀)]
  let C_far : ℝ := ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * A)
  have hC_pos : 0 < C_far := by have := hgrow.1; positivity
  refine (ENNReal.ofReal_le_ofReal_iff hC_pos.le).mp ?_
  calc ENNReal.ofReal ‖∫ y in B₂ᶜ,
          (g y • rieszLayerKernel n (x - y) - g y • rieszLayerKernel n (x₀ - y)) ∂μ‖
      = ‖∫ y in B₂ᶜ,
          (g y • rieszLayerKernel n (x - y) - g y • rieszLayerKernel n (x₀ - y)) ∂μ‖ₑ :=
        ofReal_norm _
    _ ≤ ∫⁻ y in B₂ᶜ, ‖g y • rieszLayerKernel n (x - y) - g y • rieszLayerKernel n (x₀ - y)‖ₑ ∂μ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y in B₂ᶜ, ENNReal.ofReal
          ((((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ε_tr) * ‖x₀ - y‖ ^ (-(n : ℝ) - 1)) ∂μ := by
        refine setLIntegral_mono' hB₂c_m fun y hy ↦ ?_; rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hge : 2 * ε_tr ≤ ‖x₀ - y‖ := by
          rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy; exact hy
        have hnorm_pos : 0 < ‖x₀ - y‖ := lt_of_lt_of_le (by positivity) hge
        have hx_norm : ‖x - x₀‖ ≤ ε_tr := by
          simpa [dist_eq_norm] using (Metric.mem_ball.mp hx).le
        have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖x₀ - y‖ / 2 ≤ ‖((1 - t) • x₀ + t • x) - y‖ :=
          fun t ht ↦ by
            rw [show ((1 - t) • x₀ + t • x) - y = (x₀ - y) + t • (x - x₀) by
              simp only [sub_smul, one_smul, smul_sub]; abel]
            have htri : ‖x₀ - y‖ - ‖t • (x - x₀)‖ ≤ ‖(x₀ - y) + t • (x - x₀)‖ := by
              simpa [sub_neg_eq_add] using norm_sub_norm_le (x₀ - y) (-(t • (x - x₀)))
            rw [norm_smul, Real.norm_of_nonneg ht.1] at htri
            linarith [mul_le_of_le_one_left (norm_nonneg (x - x₀)) ht.2]
        have hmv := norm_rieszLayerKernel_sub_le_of_segment_dist (half_pos hnorm_pos) hseg
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        calc |g y| * ‖rieszLayerKernel n (x - y) - rieszLayerKernel n (x₀ - y)‖
            ≤ 1 * (((n : ℝ) + 2) * (‖x₀ - y‖ / 2) ^ (-(n : ℝ) - 1) * ‖x - x₀‖) :=
              mul_le_mul (hg_bound y) hmv (norm_nonneg _) zero_le_one
          _ ≤ 1 * (((n : ℝ) + 2) * (‖x₀ - y‖ / 2) ^ (-(n : ℝ) - 1) * ε_tr) := by gcongr
          _ = (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ε_tr) * ‖x₀ - y‖ ^ (-(n : ℝ) - 1) := by
              rw [div_eq_mul_inv, Real.mul_rpow hnorm_pos.le (by positivity),
                show (2⁻¹ : ℝ) ^ (-(n : ℝ) - 1) = (2 : ℝ) ^ (n + 1) by
                  rw [show -(n : ℝ) - 1 = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
                    Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow, inv_inv]]; ring
    _ ≤ ENNReal.ofReal C_far := by
        simp_rw [ENNReal.ofReal_mul
          (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ε_tr)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul_right (setLIntegral_rpow_neg_succ_le hgrow x₀ (by positivity)) _)
          |>.trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        dsimp only [C_far]; rw [mul_inv]; field_simp [hε_pos.ne']

/-- Uniform local $L^\infty \to \mathrm{BMO}$ $L^2$-oscillation constant for truncated Riesz
transforms on measures with upper growth. -/
noncomputable def bmoOscillationConst (n : ℕ) (A C_R c_low c_S : ℝ) : ℝ :=
  max (4 * (1 + c_S⁻¹) * (C_R ^ 2 * A * (2 : ℝ) ^ n * c_low⁻¹ +
        (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * A)) ^ 2))
    (4 * (2 * (A * (2 : ℝ) ^ n) + ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * A)) ^ 2)

lemma bmoOscillationConst_nonneg (n : ℕ) (A C_R c_low c_S : ℝ) :
    0 ≤ bmoOscillationConst n A C_R c_low c_S := by
  dsimp only [bmoOscillationConst]; exact le_max_of_le_right (by positivity)

lemma setIntegral_norm_truncatedRieszTransform_sub_setMean_sq_le_all_scale
    {n : ℕ} {A C_R c_low c_S r_B ε_tr : ℝ} {μ : Measure (Euc n)}
    (hn : 1 ≤ n) (hgrow : HasUpperGrowth n A μ) (hRiesz : HasL2BoundedRieszTransformWith n C_R μ)
    {g : Euc n → ℝ} (hg_meas : Measurable g) (hg_bound : ∀ x, |g x| ≤ 1) (hg_memLp : MemLp g 2 μ)
    (x₀ : Euc n) (hr_B : 0 < r_B) (hε_pos : 0 < ε_tr) {S : Set (Euc n)}
    (hSm : MeasurableSet S) (hS_sub : S ⊆ Metric.ball x₀ r_B) (hB_fin : μ (Metric.ball x₀ r_B) ≠ ⊤)
    (hc_low : 0 < c_low) (hlow_ball : c_low * r_B ^ n ≤ μ.real (Metric.ball x₀ r_B))
    (hc_S : 0 < c_S) (hlow_S : c_S * μ.real (Metric.ball x₀ r_B) ≤ μ.real S) :
    ∫ x in Metric.ball x₀ r_B,
        ‖truncatedRieszTransform n μ ε_tr g x -
          setMean μ S (truncatedRieszTransform n μ ε_tr g)‖ ^ 2 ∂μ ≤
      bmoOscillationConst n A C_R c_low c_S * μ.real (Metric.ball x₀ r_B) := by
  by_cases hε_lt : ε_tr < r_B
  · exact (setIntegral_norm_truncatedRieszTransform_sub_setMean_sq_le hn hgrow hRiesz hg_meas
      hg_bound hg_memLp x₀ hr_B hε_pos hε_lt hSm hS_sub hB_fin hc_low hlow_ball hc_S
      hlow_S).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg)
  · push Not at hε_lt
    let B₁ := Metric.ball x₀ r_B; let B₂ := Metric.ball x₀ (2 * ε_tr)
    let T := truncatedRieszTransform n μ ε_tr g
    let C₀ : ℝ := 2 * (A * (2 : ℝ) ^ n) + ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * A)
    have hA_pos : 0 < A := hgrow.1; have hC₀_nn : 0 ≤ C₀ := by positivity
    have hosc_pt : ∀ z ∈ Metric.ball x₀ ε_tr, ‖T z - T x₀‖ ≤ C₀ := fun z hz ↦ by
      have hsp : ∀ w, T w = truncatedRieszTransform n μ ε_tr (B₂.indicator g) w +
          truncatedRieszTransform n μ ε_tr (B₂ᶜ.indicator g) w := fun w ↦ by
        dsimp only [T]; conv_lhs => rw [← Set.indicator_self_add_compl B₂ g]
        exact truncatedRieszTransform_add
          (integrableOn_smul_rieszLayerKernel_of_growth hn hgrow hε_pos
            (hg_memLp.indicator measurableSet_ball.nullMeasurableSet) w)
          (integrableOn_smul_rieszLayerKernel_of_growth hn hgrow hε_pos
            (hg_memLp.indicator measurableSet_ball.compl.nullMeasurableSet) w)
      rw [hsp z, hsp x₀, add_sub_add_comm]
      have h1 := norm_truncatedRieszTransform_near_le hgrow hε_pos hg_meas hg_bound x₀ z
      have h2 := norm_truncatedRieszTransform_near_le hgrow hε_pos hg_meas hg_bound x₀ x₀
      have h3 := norm_truncatedRieszTransform_far_sub_le_of_mem_ball_eps
        hn hgrow hε_pos hg_bound hg_memLp hz
      calc ‖(truncatedRieszTransform n μ ε_tr (B₂.indicator g) z -
              truncatedRieszTransform n μ ε_tr (B₂.indicator g) x₀) +
              (truncatedRieszTransform n μ ε_tr (B₂ᶜ.indicator g) z -
              truncatedRieszTransform n μ ε_tr (B₂ᶜ.indicator g) x₀)‖
          ≤ (‖truncatedRieszTransform n μ ε_tr (B₂.indicator g) z‖ +
              ‖truncatedRieszTransform n μ ε_tr (B₂.indicator g) x₀‖) +
              ‖truncatedRieszTransform n μ ε_tr (B₂ᶜ.indicator g) z -
              truncatedRieszTransform n μ ε_tr (B₂ᶜ.indicator g) x₀‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ C₀ := by dsimp only [C₀]; linarith
    have hB₁_sub : B₁ ⊆ Metric.ball x₀ ε_tr := Metric.ball_subset_ball hε_lt
    have hB_pos : 0 < μ.real (Metric.ball x₀ r_B) := lt_of_lt_of_le (by positivity) hlow_ball
    have hS_pos : 0 < μ.real S := lt_of_lt_of_le (mul_pos hc_S hB_pos) hlow_S
    have : Fact (μ B₁ < ⊤) := ⟨lt_top_iff_ne_top.mpr hB_fin⟩
    have hT_int_B₁ : IntegrableOn T B₁ μ :=
      ((hRiesz.memLp hε_pos hg_memLp).restrict B₁).integrable one_le_two
    have hmean_diff : ‖setMean μ S T - T x₀‖ ≤ C₀ := by
      rw [← show setMean μ S (fun _ ↦ T x₀) = T x₀ by
          rw [setMean_apply, setIntegral_const, ← mul_smul, inv_mul_cancel₀ hS_pos.ne', one_smul],
        ← setMean_sub (hT_int_B₁.mono_set hS_sub) ((integrableOn_const hB_fin).mono_set hS_sub)]
      exact norm_setMean_le hSm hC₀_nn
        ((hT_int_B₁.mono_set hS_sub).sub ((integrableOn_const hB_fin).mono_set hS_sub))
        fun y hy ↦ hosc_pt y (hB₁_sub (hS_sub hy))
    have hosc_int : IntegrableOn (fun x ↦ ‖T x - setMean μ S T‖ ^ 2) B₁ μ :=
      (((hRiesz.memLp hε_pos hg_memLp).restrict B₁).sub
        (memLp_const (setMean μ S T))).integrable_norm_pow two_ne_zero
    calc ∫ x in B₁, ‖T x - setMean μ S T‖ ^ 2 ∂μ
        ≤ ∫ _ in B₁, (4 * C₀ ^ 2) ∂μ := by
          refine setIntegral_mono_on hosc_int (integrableOn_const hB_fin) measurableSet_ball
            fun x hx ↦ ?_
          have hnorm : ‖T x - setMean μ S T‖ ≤ 2 * C₀ := by
            calc ‖T x - setMean μ S T‖
                = ‖(T x - T x₀) - (setMean μ S T - T x₀)‖ := by congr 1; abel
              _ ≤ ‖T x - T x₀‖ + ‖setMean μ S T - T x₀‖ := norm_sub_le _ _
              _ ≤ 2 * C₀ := by linarith [hosc_pt x (hB₁_sub hx)]
          calc ‖T x - setMean μ S T‖ ^ 2
              ≤ (2 * C₀) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (T x - setMean μ S T)]) hnorm
            _ = 4 * C₀ ^ 2 := by ring
      _ = (4 * C₀ ^ 2) * μ.real B₁ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ bmoOscillationConst n A C_R c_low c_S * μ.real B₁ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg

end ScaleUnrestrictedBMO

/-! ### 3. Thin-Boundary Collar Measure and $L^2$ Wavelet Approximation -/

section CollarAndWaveletBounds

lemma preimage_thickening_subset_ball {n : ℕ} (Φ : Euc n ≃ₗᵢ[ℝ] Euc n)
    {P : ClosedCylinder n} {x_j : Euc n} {s_j ρ : ℝ}
    (hP_ball : P.carrier ⊆ Metric.ball (Φ x_j) (4 * s_j)) (hρ_le : ρ ≤ s_j) :
    Φ ⁻¹' Metric.thickening ρ P.carrier ⊆ Metric.ball x_j (5 * s_j) := by
  intro x hx; rw [mem_preimage, Metric.mem_thickening_iff] at hx
  obtain ⟨w, hwP, _⟩ := hx; rw [Metric.mem_ball, ← Φ.dist_map]
  linarith [dist_triangle (Φ x) w (Φ x_j), Metric.mem_ball.mp (hP_ball hwP)]

lemma ball_ancestor_j_five_subset_ball_Q {m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} {D : DavidSemmesLattice m E}
    (Q : D.Cube) {j b : ℕ} (hjb : j ≤ b) :
    Metric.ball (Q.ancestor j).center (5 * (Q.ancestor j).sideLength) ⊆
      Metric.ball Q.center (6 * (2 : ℝ) ^ b * Q.sideLength) := by
  intro x hx; have hs_j := cube_ancestor_sideLength_eq Q j
  have hc_mem := (Q.ancestor j).carrier_subset_ball_div_sixteen
    (Q.carrier_subset_ancestor j Q.center_mem_carrier)
  have h2_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ one_le_two hjb
  have hQ_pos := Q.sideLength_pos; have hsj_pos := (Q.ancestor j).sideLength_pos
  rw [Metric.mem_ball] at hx hc_mem ⊢; rw [dist_comm] at hc_mem
  have htri : dist x Q.center < 6 * (Q.ancestor j).sideLength := by
    linarith [dist_triangle x (Q.ancestor j).center Q.center]
  nlinarith

private lemma collar_set_subset_thin_shell_one {n : ℕ} {C : ℝ} {μ : Measure (Euc n)}
    {D : DavidSemmesLattice (n + 1) μ.support} {Q : D.Cube} {m N : ℕ} {δ ε₁ ρ : ℝ}
    (cfg : CylinderPair n C μ D Q m N δ ε₁) (hN : 3 ≤ N)
    (hρ_le_sj : ρ ≤ (Q.ancestor cfg.j).sideLength) {P : ClosedCylinder n}
    (hP_center : P.axisCenter = (cfg.Φ (Q.ancestor cfg.j).center).initCoords)
    (hP_radius : P.radius = cfg.r)
    (hP_ball : P.carrier ⊆ Metric.ball (cfg.Φ (Q.ancestor cfg.j).center)
      (4 * (Q.ancestor cfg.j).sideLength))
    (hP_z_in : ∀ y ∈ cfg.Φ '' (μ.support ∩ (Q.ancestor (cfg.j + N)).ball),
      y ∈ Metric.thickening ρ P.carrier → P.zMin ≤ y (Fin.last n) ∧ y (Fin.last n) ≤ P.zMax) :
    μ.support ∩ cfg.Φ ⁻¹' (Metric.thickening ρ P.carrier \ P.carrier) ⊆
      cfg.Φ ⁻¹' (Metric.closedBall (cfg.Φ (Q.ancestor cfg.j).center)
        (5 * (Q.ancestor cfg.j).sideLength) ∩
        {y | |dist y.initCoords (cfg.Φ (Q.ancestor cfg.j).center).initCoords - cfg.r| ≤ ρ}) := by
  set s_j : ℝ := (Q.ancestor cfg.j).sideLength; have hs_j := (Q.ancestor cfg.j).sideLength_pos
  rintro x ⟨hxS, hxT, hxnotP⟩
  have hxB5 := preimage_thickening_subset_ball cfg.Φ hP_ball hρ_le_sj hxT
  have hy_img : cfg.Φ x ∈ cfg.Φ '' (μ.support ∩ (Q.ancestor (cfg.j + N)).ball) := by
    refine ⟨x, ⟨hxS, ?_⟩, rfl⟩
    have hsub_anc : (Q.ancestor cfg.j).carrier ⊆ (Q.ancestor (cfg.j + N)).carrier := by
      simpa [DavidSemmesLattice.Cube.ancestor_add] using
        (Q.ancestor cfg.j).carrier_subset_ancestor N
    have hc := (Q.ancestor (cfg.j + N)).carrier_subset_ball_div_sixteen
      (hsub_anc (Q.ancestor cfg.j).center_mem_carrier)
    have hs : (Q.ancestor (cfg.j + N)).sideLength = s_j * (2 : ℝ) ^ N := by
      rw [← DavidSemmesLattice.Cube.ancestor_add, cube_ancestor_sideLength_eq]
    have h2N : (8 : ℝ) ≤ (2 : ℝ) ^ N :=
      (by norm_num : (8 : ℝ) ≤ (2 : ℝ) ^ 3).trans (pow_le_pow_right₀ one_le_two hN)
    rw [mem_cube_ball_iff]; rw [Metric.mem_ball] at hxB5 hc
    nlinarith [dist_triangle x (Q.ancestor cfg.j).center (Q.ancestor (cfg.j + N)).center]
  obtain ⟨w, hwP, hyw⟩ := Metric.mem_thickening_iff.mp hxT
  have hw_spec := ClosedCylinder.mem_carrier_iff.mp hwP; rw [hP_center, hP_radius] at hw_spec
  have hinit_lt :
      dist (cfg.Φ x).initCoords (cfg.Φ (Q.ancestor cfg.j).center).initCoords < cfg.r + ρ := by
    have hlip : dist (cfg.Φ x).initCoords w.initCoords ≤ dist (cfg.Φ x) w := by
      simpa using EuclideanSpace.lipschitzWith_initCoords.dist_le_mul (cfg.Φ x) w
    linarith [hlip, hyw,
      dist_triangle (cfg.Φ x).initCoords w.initCoords (cfg.Φ (Q.ancestor cfg.j).center).initCoords,
      hw_spec.1]
  have hinit_gt :
      cfg.r < dist (cfg.Φ x).initCoords (cfg.Φ (Q.ancestor cfg.j).center).initCoords := by
    by_contra! hle; apply hxnotP
    rw [ClosedCylinder.mem_carrier_iff, hP_center, hP_radius]
    exact ⟨hle, hP_z_in (cfg.Φ x) hy_img hxT⟩
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, cfg.Φ.dist_map]; exact (Metric.mem_ball.mp hxB5).le
  · rw [Set.mem_ofPred_eq, abs_le]; constructor <;> linarith

private lemma collar_set_subset_thin_shell {n : ℕ} {C : ℝ} {μ : Measure (Euc n)}
    {D : DavidSemmesLattice (n + 1) μ.support} {Q : D.Cube} {m N : ℕ} {δ ε₁ ρ : ℝ}
    (cfg : CylinderPair n C μ D Q m N δ ε₁) (hN : 3 ≤ N)
    (hρ_le_sj : ρ ≤ (Q.ancestor cfg.j).sideLength)
    (hρ_lt_gap : ρ < (5 / (6 * (bauppPlaneCountBound n C + 1 : ℝ))) * ε₁ *
      (Q.ancestor (cfg.j + N)).sideLength) :
    μ.support ∩ cfg.Φ ⁻¹' (Metric.thickening ρ cfg.P_t.carrier \ cfg.P_t.carrier) ⊆
      cfg.Φ ⁻¹' (Metric.closedBall (cfg.Φ (Q.ancestor cfg.j).center)
        (5 * (Q.ancestor cfg.j).sideLength) ∩
        {y | |dist y.initCoords (cfg.Φ (Q.ancestor cfg.j).center).initCoords - cfg.r| ≤ ρ}) ∧
    μ.support ∩ cfg.Φ ⁻¹' (Metric.thickening ρ cfg.P_b.carrier \ cfg.P_b.carrier) ⊆
      cfg.Φ ⁻¹' (Metric.closedBall (cfg.Φ (Q.ancestor cfg.j).center)
        (5 * (Q.ancestor cfg.j).sideLength) ∩
        {y | |dist y.initCoords (cfg.Φ (Q.ancestor cfg.j).center).initCoords - cfg.r| ≤ ρ}) := by
  have hz_bound : ∀ {y w : Euc n}, dist y w < ρ → |y (Fin.last n) - w (Fin.last n)| < ρ := by
    intro y w hyw
    have h1 : |y (Fin.last n) - w (Fin.last n)| ≤ dist y w := by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - w) (Fin.last n)
    exact h1.trans_lt hyw
  refine ⟨collar_set_subset_thin_shell_one cfg hN hρ_le_sj
      cfg.hP_t_center cfg.hP_t_radius cfg.hP_t_ball fun y hy hyT ↦ ?_,
    collar_set_subset_thin_shell_one cfg hN hρ_le_sj
      cfg.hP_b_center cfg.hP_b_radius cfg.hP_b_ball fun y hy hyT ↦ ?_⟩
  · obtain ⟨w, hwP, hyw⟩ := Metric.mem_thickening_iff.mp hyT
    have hw_spec := ClosedCylinder.mem_carrier_iff.mp hwP; have hgap := (cfg.hface_gap y hy).1
    have hz_ge : cfg.z_t' ≤ y (Fin.last n) := by
      by_contra! hlt
      change y.ofLp (Fin.last n) < cfg.z_t' at hlt
      have hzw : -ρ < y.ofLp (Fin.last n) - w.ofLp (Fin.last n) ∧
          y.ofLp (Fin.last n) - w.ofLp (Fin.last n) < ρ := abs_lt.mp (hz_bound hyw)
      have hwm : cfg.z_t' ≤ w.ofLp (Fin.last n) := cfg.hP_t_z.1 ▸ hw_spec.2.1
      have habs : |y.ofLp (Fin.last n) - cfg.z_t'| < ρ := by
        rw [abs_of_neg (by linarith)]; linarith [hzw.1, hzw.2, hwm]
      linarith
    exact ⟨cfg.hP_t_z.1 ▸ hz_ge, cfg.hP_t_z.2 ▸ (mem_horizontalSlab_iff.mp (cfg.hslab_supp hy)).2⟩
  · obtain ⟨w, hwP, hyw⟩ := Metric.mem_thickening_iff.mp hyT
    have hw_spec := ClosedCylinder.mem_carrier_iff.mp hwP; have hgap := (cfg.hface_gap y hy).2
    have hz_le : y (Fin.last n) ≤ cfg.z_b' := by
      by_contra! hgt
      change cfg.z_b' < y.ofLp (Fin.last n) at hgt
      have hzw : -ρ < y.ofLp (Fin.last n) - w.ofLp (Fin.last n) ∧
          y.ofLp (Fin.last n) - w.ofLp (Fin.last n) < ρ := abs_lt.mp (hz_bound hyw)
      have hwm : w.ofLp (Fin.last n) ≤ cfg.z_b' := cfg.hP_b_z.2 ▸ hw_spec.2.2
      have habs : |y.ofLp (Fin.last n) - cfg.z_b'| < ρ := by
        rw [abs_of_pos (by linarith)]; linarith [hzw.1, hzw.2, hwm]
      linarith
    exact ⟨cfg.hP_b_z.1 ▸ (mem_horizontalSlab_iff.mp (cfg.hslab_supp hy)).1, cfg.hP_b_z.2 ▸ hz_le⟩

private lemma mu_real_collar_le {n : ℕ} {C : ℝ} {μ : Measure (Euc n)}
    (hμ : IsADRegularMeasureWith n C μ) {D : DavidSemmesLattice (n + 1) μ.support} {Q : D.Cube}
    {m N : ℕ} {δ ε₀ ε₁ t_col : ℝ} (cfg : CylinderPair n C μ D Q m N δ ε₁)
    (hN : 3 ≤ N) (hε₀_pos : 0 < ε₀) (hε₁_lo : 60 * (bauppPlaneCountBound n C + 1 : ℝ) * ε₀ ≤ ε₁)
    (ht_pos : 0 < t_col) (ht_le : t_col ≤ min (1 / 2) (25 * ε₀))
    (hQ_scale : ENNReal.ofReal (2 * Q.sideLength) ≤ Metric.ediam μ.support) :
    μ.real (cfg.Φ ⁻¹' (Metric.thickening (t_col * (Q.ancestor cfg.j).sideLength)
        cfg.P_t.carrier \ cfg.P_t.carrier)) ≤
      (200 * ((8 : ℝ) ^ (n + 1) * C) * (6 : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n *
        (C * (1024 : ℝ) ^ n)) * t_col * μ.real Q.carrier ∧
    μ.real (cfg.Φ ⁻¹' (Metric.thickening (t_col * (Q.ancestor cfg.j).sideLength)
        cfg.P_b.carrier \ cfg.P_b.carrier)) ≤
      (200 * ((8 : ℝ) ^ (n + 1) * C) * (6 : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n *
        (C * (1024 : ℝ) ^ n)) * t_col * μ.real Q.carrier := by
  have hC : 0 < C := hμ.pos_constant
  set s_j : ℝ := (Q.ancestor cfg.j).sideLength
  set s_jN : ℝ := (Q.ancestor (cfg.j + N)).sideLength
  set ρ : ℝ := t_col * s_j
  have hs_j := (Q.ancestor cfg.j).sideLength_pos
  have hs_jN := (Q.ancestor (cfg.j + N)).sideLength_pos
  have hρ_pos : 0 < ρ := mul_pos ht_pos hs_j
  have ht_half : t_col ≤ 1 / 2 := ht_le.trans (min_le_left _ _)
  have ht_eps : t_col ≤ 25 * ε₀ := ht_le.trans (min_le_right _ _)
  have hρ_le_sj : ρ ≤ s_j := by dsimp only [ρ]; nlinarith
  have hsj_le_sjN : s_j ≤ s_jN := by
    dsimp only [s_j, s_jN]; rw [← DavidSemmesLattice.Cube.ancestor_add]
    exact cube_sideLength_le_ancestor _ N
  have hK1_pos : (0 : ℝ) < (bauppPlaneCountBound n C + 1 : ℝ) := by positivity
  have hρ_lt_gap : ρ < (5 / (6 * (bauppPlaneCountBound n C + 1 : ℝ))) * ε₁ * s_jN := by
    have h1 : (5 / (6 * (bauppPlaneCountBound n C + 1 : ℝ))) *
        (60 * (bauppPlaneCountBound n C + 1 : ℝ) * ε₀) = 50 * ε₀ := by
      field_simp [hK1_pos.ne']; norm_num
    have h2 : 50 * ε₀ ≤ (5 / (6 * (bauppPlaneCountBound n C + 1 : ℝ))) * ε₁ := by
      rw [← h1]; exact mul_le_mul_of_nonneg_left hε₁_lo (by positivity)
    dsimp only [ρ]; nlinarith [mul_pos hε₀_pos hs_j]
  obtain ⟨hsub_t, hsub_b⟩ := collar_set_subset_thin_shell cfg hN hρ_le_sj hρ_lt_gap
  have hQr_le := cube_sideLength_pow_le_measure hμ Q hQ_scale
  have hsj_le_Q : s_j ≤ (2 : ℝ) ^ m * Q.sideLength := by
    dsimp only [s_j]; rw [cube_ancestor_sideLength_eq Q cfg.j, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (by have := cfg.hj; omega)) Q.sideLength_nonneg
  have h_common : 200 * ((8 : ℝ) ^ (n + 1) * C) * (6 * s_j) ^ n / s_j * ρ ≤
      (200 * ((8 : ℝ) ^ (n + 1) * C) * (6 : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n *
        (C * (1024 : ℝ) ^ n)) * t_col * μ.real Q.carrier := by
    rw [show 200 * ((8 : ℝ) ^ (n + 1) * C) * (6 * s_j) ^ n / s_j * ρ =
        200 * ((8 : ℝ) ^ (n + 1) * C) * (6 : ℝ) ^ n * t_col * s_j ^ n by
      calc 200 * ((8 : ℝ) ^ (n + 1) * C) * (6 * s_j) ^ n / s_j * ρ
          = 200 * ((8 : ℝ) ^ (n + 1) * C) * (6 : ℝ) ^ n * t_col * (s_j ^ n * (s_j * s_j⁻¹)) := by
              dsimp only [ρ]; rw [mul_pow]; ring
        _ = 200 * ((8 : ℝ) ^ (n + 1) * C) * (6 : ℝ) ^ n * t_col * s_j ^ n := by
              rw [mul_inv_cancel₀ hs_j.ne', mul_one]]
    have hsjn_le : s_j ^ n ≤ ((2 : ℝ) ^ m) ^ n * (C * (1024 : ℝ) ^ n * μ.real Q.carrier) :=
      (pow_le_pow_left₀ hs_j.le hsj_le_Q n).trans (by rw [mul_pow]; gcongr)
    calc 200 * ((8 : ℝ) ^ (n + 1) * C) * (6 : ℝ) ^ n * t_col * s_j ^ n
        ≤ 200 * ((8 : ℝ) ^ (n + 1) * C) * (6 : ℝ) ^ n * t_col *
            (((2 : ℝ) ^ m) ^ n * (C * (1024 : ℝ) ^ n * μ.real Q.carrier)) := by gcongr
      _ = _ := by ring
  let Shell := Metric.closedBall (cfg.Φ (Q.ancestor cfg.j).center) (5 * s_j) ∩
    {y | |dist y.initCoords (cfg.Φ (Q.ancestor cfg.j).center).initCoords - cfg.r| ≤ ρ}
  have hShell_m : MeasurableSet Shell := Metric.isClosed_closedBall.measurableSet.inter
    (measurableSet_le (continuous_abs.comp ((EuclideanSpace.lipschitzWith_initCoords.continuous.dist
      continuous_const).sub continuous_const)).measurable measurable_const)
  have h_bound_of_sub : ∀ {E : Set (Euc n)}, MeasurableSet E →
      μ.support ∩ cfg.Φ ⁻¹' E ⊆ cfg.Φ ⁻¹' Shell →
      μ.real (cfg.Φ ⁻¹' E) ≤ (200 * ((8 : ℝ) ^ (n + 1) * C) * (6 : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n *
        (C * (1024 : ℝ) ^ n)) * t_col * μ.real Q.carrier := fun {E} hEm hsub ↦ by
    have hsplit : μ (cfg.Φ ⁻¹' E) = μ (μ.support ∩ cfg.Φ ⁻¹' E) := by
      have hunion : μ.support ∩ cfg.Φ ⁻¹' E ∪ cfg.Φ ⁻¹' E \ μ.support = cfg.Φ ⁻¹' E := by
        ext z; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
      have hdisj : Disjoint (μ.support ∩ cfg.Φ ⁻¹' E) (cfg.Φ ⁻¹' E \ μ.support) := by
        rw [Set.disjoint_left]; intro _ hz₁ hz₂; exact hz₂.2 hz₁.1
      conv_lhs => rw [← hunion]
      rw [measure_union hdisj
          ((cfg.Φ.continuous.measurable hEm).diff hμ.isClosed_support.measurableSet),
        measure_mono_null (fun _ hz ↦ (Set.mem_sdiff _).mp hz |>.2) hμ.measure_compl_support,
        add_zero]
    rw [Measure.real]
    refine ((ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq
      (ENNReal.toReal_ofReal (by positivity))).trans h_common
    rw [hsplit]; refine (measure_mono hsub).trans ?_
    rw [← Measure.map_apply cfg.Φ.continuous.measurable hShell_m]; exact cfg.hthin ρ hρ_pos
  exact ⟨h_bound_of_sub (Metric.isOpen_thickening.measurableSet.diff cfg.P_t.measurableSet_carrier)
      hsub_t,
    h_bound_of_sub (Metric.isOpen_thickening.measurableSet.diff cfg.P_b.measurableSet_carrier)
      hsub_b⟩

/-- Zero-mean Lipschitz cylinder wavelet $\psi_Q$ approximating `cylinderStepDiff` at collar ratio
$\rho$. -/
noncomputable def cylinderWavelet (n : ℕ) (μ : Measure (Euc n))
    (Φ : Euc n ≃ₗᵢ[ℝ] Euc n) (P_t P_b : ClosedCylinder n) (Q_carrier : Set (Euc n))
    (ρ : ℝ) (x : Euc n) : ℝ :=
  (μ.real Q_carrier) ^ (1 / 2 : ℝ) *
    (pullbackCutoff Φ P_t ρ x / ∫ y, pullbackCutoff Φ P_t ρ y ∂μ -
     pullbackCutoff Φ P_b ρ x / ∫ y, pullbackCutoff Φ P_b ρ y ∂μ)

/-- Normalized cylinder step difference $\eta_Q = \mu(Q)^{1/2}(\mathbf{1}_{P_t}/\mu(P_t) -
\mathbf{1}_{P_b}/\mu(P_b))$ pulled back to original coordinates. -/
@[expose] noncomputable def cylinderStepDiff (n : ℕ) (μ : Measure (Euc n))
    (Φ : Euc n ≃ₗᵢ[ℝ] Euc n) (P_t P_b : ClosedCylinder n) (Q_carrier : Set (Euc n))
    (x : Euc n) : ℝ :=
  (μ.real Q_carrier) ^ (1 / 2 : ℝ) *
    ((Φ ⁻¹' P_t.carrier).indicator (1 : Euc n → ℝ) x / μ.real (Φ ⁻¹' P_t.carrier) -
     (Φ ⁻¹' P_b.carrier).indicator (1 : Euc n → ℝ) x / μ.real (Φ ⁻¹' P_b.carrier))

lemma cylinderStepDiff_apply (n : ℕ) (μ : Measure (Euc n))
    (Φ : Euc n ≃ₗᵢ[ℝ] Euc n) (P_t P_b : ClosedCylinder n) (Q_carrier : Set (Euc n))
    (x : Euc n) :
    cylinderStepDiff n μ Φ P_t P_b Q_carrier x =
      (μ.real Q_carrier) ^ (1 / 2 : ℝ) *
        ((Φ ⁻¹' P_t.carrier).indicator (1 : Euc n → ℝ) x / μ.real (Φ ⁻¹' P_t.carrier) -
         (Φ ⁻¹' P_b.carrier).indicator (1 : Euc n → ℝ) x / μ.real (Φ ⁻¹' P_b.carrier)) := rfl

private lemma pullbackCutoff_basic_bounds {n : ℕ} {C : ℝ} {μ : Measure (Euc n)}
    (hμ : IsADRegularMeasureWith n C μ) {D : DavidSemmesLattice (n + 1) μ.support}
    {Q : D.Cube} {m : ℕ} (Φ : Euc n ≃ₗᵢ[ℝ] Euc n) (P : ClosedCylinder n) {j : ℕ} (hjm : j ≤ m)
    {r ρ : ℝ} (hr_lo : (5 / 8 : ℝ) * (Q.ancestor j).sideLength ≤ r)
    (hρ_pos : 0 < ρ) (hρ_le_sj : ρ ≤ (Q.ancestor j).sideLength)
    (hPb : P.carrier ⊆ Metric.ball (Φ (Q.ancestor j).center) (4 * (Q.ancestor j).sideLength))
    (hP_lo : C⁻¹ * (1 / 16 : ℝ) ^ n * r ^ n ≤ (Measure.map Φ μ).real P.carrier)
    (hP_pos : 0 < (Measure.map Φ μ).real P.carrier)
    (hBQ_fin : μ (Metric.ball Q.center (6 * (2 : ℝ) ^ m * Q.sideLength)) ≠ ⊤) :
    P.carrier.Nonempty ∧
    (Φ ⁻¹' Metric.thickening ρ P.carrier ⊆ Metric.ball Q.center (6 * (2 : ℝ) ^ m * Q.sideLength)) ∧
    (∀ x, pullbackCutoff Φ P ρ x ≠ 0 → x ∈ Metric.ball Q.center (6 * (2 : ℝ) ^ m * Q.sideLength)) ∧
    MemLp (pullbackCutoff Φ P ρ) 2 μ ∧
    Integrable (pullbackCutoff Φ P ρ) μ ∧
    μ.real (Φ ⁻¹' P.carrier) ≤ ∫ y, pullbackCutoff Φ P ρ y ∂μ ∧
    C⁻¹ * (5 / 128 : ℝ) ^ n * Q.sideLength ^ n ≤ μ.real (Φ ⁻¹' P.carrier) := by
  have hC : 0 < C := hμ.pos_constant
  have hP_ne : P.carrier.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty.mp hempty] at hP_pos; simp at hP_pos
  have hthick_sub :=
    (preimage_thickening_subset_ball Φ hPb hρ_le_sj).trans
      (ball_ancestor_j_five_subset_ball_Q Q hjm)
  have hsupp : ∀ x, pullbackCutoff Φ P ρ x ≠ 0 →
      x ∈ Metric.ball Q.center (6 * (2 : ℝ) ^ m * Q.sideLength) := fun x hx ↦ hthick_sub
    (by_contra fun hnot ↦ hx (cylinderCutoff_eq_zero_of_not_mem_thickening hP_ne hρ_pos hnot))
  have hχ_memLp := memLp_pullbackCutoff_of_supp Φ P hρ_pos hBQ_fin hsupp
  have hχ_int : Integrable (pullbackCutoff Φ P ρ) μ :=
    ((integrableOn_const (C := (1 : ℝ)) hBQ_fin).integrable_indicator measurableSet_ball).mono'
      hχ_memLp.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        dsimp only [pullbackCutoff]
        rw [Real.norm_eq_abs, abs_of_nonneg (cylinderCutoff_nonneg P ρ (Φ x))]
        by_cases hx : x ∈ Metric.ball Q.center (6 * (2 : ℝ) ^ m * Q.sideLength)
        · rw [Set.indicator_of_mem hx]; exact cylinderCutoff_le_one P hρ_pos (Φ x)
        · rw [Set.indicator_of_notMem hx]
          exact le_of_eq (by_contra fun hne ↦ hx (hsupp x hne)))
  let S_P := Φ ⁻¹' P.carrier
  have hSP_m : MeasurableSet S_P := Φ.continuous.measurable P.measurableSet_carrier
  have hSP_fin : μ S_P ≠ ⊤ := ne_top_of_le_ne_top hBQ_fin
    (measure_mono
      (hthick_sub.trans' (Set.preimage_mono (Metric.self_subset_thickening hρ_pos P.carrier))))
  have hIP_ge : μ.real S_P ≤ ∫ y, pullbackCutoff Φ P ρ y ∂μ := by
    rw [← show ∫ y, S_P.indicator (1 : Euc n → ℝ) y ∂μ = μ.real S_P by
      simp [integral_indicator hSP_m, Measure.real]]
    refine integral_mono ((integrableOn_const hSP_fin).integrable_indicator hSP_m) hχ_int fun x ↦ ?_
    by_cases hx : x ∈ S_P
    · rw [Set.indicator_of_mem hx, Pi.one_apply, pullbackCutoff, cylinderCutoff_eq_one_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; exact cylinderCutoff_nonneg P ρ (Φ x)
  have hr_Q : (5 / 8 : ℝ) * Q.sideLength ≤ r := by linarith [cube_sideLength_le_ancestor Q j]
  have hlo : C⁻¹ * (5 / 128 : ℝ) ^ n * Q.sideLength ^ n ≤ μ.real S_P := by
    dsimp only [Measure.real, S_P]
    rw [← Measure.map_apply Φ.continuous.measurable P.measurableSet_carrier]
    refine le_trans ?_ hP_lo
    rw [show C⁻¹ * (5 / 128 : ℝ) ^ n * Q.sideLength ^ n =
        C⁻¹ * (1 / 16 : ℝ) ^ n * ((5 / 8 : ℝ) * Q.sideLength) ^ n by
      rw [show (5 / 128 : ℝ) = (1 / 16 : ℝ) * (5 / 8 : ℝ) by norm_num, mul_pow, mul_pow]; ring]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (by norm_num) Q.sideLength_nonneg) hr_Q n)
      (mul_nonneg (inv_nonneg.mpr hC.le) (pow_nonneg (by norm_num) n))
  exact ⟨hP_ne, hthick_sub, hsupp, hχ_memLp, hχ_int, hIP_ge, hlo⟩

private lemma single_cylinder_l2_diff_le {n : ℕ} {C C_collar c_P_ratio c_P_hi t_col ρ : ℝ}
    {μ : Measure (Euc n)} (hμ : IsADRegularMeasureWith n C μ)
    {D : DavidSemmesLattice (n + 1) μ.support} {Q : D.Cube} {m : ℕ}
    (Φ : Euc n ≃ₗᵢ[ℝ] Euc n) (P : ClosedCylinder n) {j : ℕ} (hjm : j ≤ m)
    {r : ℝ} (hr_lo : (5 / 8 : ℝ) * (Q.ancestor j).sideLength ≤ r)
    (hr_hi : r ≤ (7 / 8 : ℝ) * (Q.ancestor j).sideLength)
    (hρ_pos : 0 < ρ) (hρ_le_sj : ρ ≤ (Q.ancestor j).sideLength)
    (ht_pos : 0 < t_col) (ht_one : t_col ≤ 1)
    (hQ_scale : ENNReal.ofReal (2 * Q.sideLength) ≤ Metric.ediam μ.support)
    (hBQ_fin : μ (Metric.ball Q.center (6 * (2 : ℝ) ^ m * Q.sideLength)) ≠ ⊤)
    (hPb : P.carrier ⊆ Metric.ball (Φ (Q.ancestor j).center) (4 * (Q.ancestor j).sideLength))
    (hP_lo : C⁻¹ * (1 / 16 : ℝ) ^ n * r ^ n ≤ (Measure.map Φ μ).real P.carrier)
    (hP_hi : (Measure.map Φ μ).real P.carrier ≤ (8 : ℝ) ^ (n + 1) * C * (8 * r) ^ n)
    (hP_pos : 0 < (Measure.map Φ μ).real P.carrier)
    (hcol : μ.real (Φ ⁻¹' (Metric.thickening ρ P.carrier \ P.carrier)) ≤
      C_collar * t_col * μ.real Q.carrier)
    (hc_ratio_def : c_P_ratio = (C⁻¹ * (5 / 128 : ℝ) ^ n) / (C * (2 : ℝ) ^ n))
    (hc_hi_def : c_P_hi = (8 : ℝ) ^ (n + 1) * C * (7 : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n *
      (C * (1024 : ℝ) ^ n)) (hC_collar_nn : 0 ≤ C_collar) :
    ∫ x, ((Φ ⁻¹' P.carrier).indicator (1 : Euc n → ℝ) x / μ.real (Φ ⁻¹' P.carrier) -
        pullbackCutoff Φ P ρ x / ∫ y, pullbackCutoff Φ P ρ y ∂μ) ^ 2 ∂μ ≤
      2 * (C_collar / c_P_ratio ^ 2 + c_P_hi * (C_collar / c_P_ratio ^ 2) ^ 2) *
        t_col * (μ.real Q.carrier)⁻¹ := by
  have hC : 0 < C := hμ.pos_constant
  obtain ⟨_, _, hQ_pos, _⟩ := cube_measure_real_bounds hμ Q hQ_scale
  obtain ⟨hP_ne, hthick_sub, _, hχ_memLp, hχ_int, hIP_ge, hSP_lo_raw⟩ :=
    pullbackCutoff_basic_bounds hμ Φ P hjm hr_lo hρ_pos hρ_le_sj hPb hP_lo hP_pos hBQ_fin
  let S_P := Φ ⁻¹' P.carrier; let χ := pullbackCutoff Φ P ρ
  let indP := S_P.indicator (1 : Euc n → ℝ); let I_P : ℝ := ∫ y, χ y ∂μ
  have hSP_m : MeasurableSet S_P := Φ.continuous.measurable P.measurableSet_carrier
  have hthick_fin : μ (Φ ⁻¹' Metric.thickening ρ P.carrier) ≠ ⊤ :=
    ne_top_of_le_ne_top hBQ_fin (measure_mono hthick_sub)
  have hSP_fin : μ S_P ≠ ⊤ :=
    ne_top_of_le_ne_top hthick_fin
      (measure_mono (Set.preimage_mono (Metric.self_subset_thickening hρ_pos P.carrier)))
  have hc_ratio_pos : 0 < c_P_ratio := by rw [hc_ratio_def]; positivity
  have hSP_lo : c_P_ratio * μ.real Q.carrier ≤ μ.real S_P := by
    calc c_P_ratio * μ.real Q.carrier
        ≤ c_P_ratio * (C * (2 : ℝ) ^ n * Q.sideLength ^ n) := by gcongr
      _ = C⁻¹ * (5 / 128 : ℝ) ^ n * Q.sideLength ^ n := by rw [hc_ratio_def]; field_simp [hC.ne']
      _ ≤ μ.real S_P := hSP_lo_raw
  have hSP_hi : μ.real S_P ≤ c_P_hi * μ.real Q.carrier := by
    have h8r : 8 * r ≤ 7 * ((2 : ℝ) ^ m * Q.sideLength) := by
      have hsj := cube_ancestor_sideLength_eq Q j
      have h2m : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two hjm
      nlinarith [Q.sideLength_pos]
    have hQr := cube_sideLength_pow_le_measure hμ Q hQ_scale
    have hr_pos : 0 < r :=
      lt_of_lt_of_le (mul_pos (by norm_num) (Q.ancestor j).sideLength_pos) hr_lo
    dsimp only [S_P]
    rw [Measure.real, Measure.real,
      ← Measure.map_apply Φ.continuous.measurable P.measurableSet_carrier]
    refine hP_hi.trans ?_
    calc (8 : ℝ) ^ (n + 1) * C * (8 * r) ^ n
        ≤ (8 : ℝ) ^ (n + 1) * C * (7 * ((2 : ℝ) ^ m * Q.sideLength)) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by norm_num) hr_pos.le) h8r n)
            (by positivity : 0 ≤ (8 : ℝ) ^ (n + 1) * C)
      _ = (8 : ℝ) ^ (n + 1) * C * (7 : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n * Q.sideLength ^ n := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ (8 : ℝ) ^ (n + 1) * C * (7 : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n *
            (C * (1024 : ℝ) ^ n * μ.real Q.carrier) := by gcongr
      _ = c_P_hi * μ.real Q.carrier := by rw [hc_hi_def]; ring
  have hSP_pos : 0 < μ.real S_P := lt_of_lt_of_le (by positivity) hSP_lo
  have hIP_pos : 0 < I_P := lt_of_lt_of_le hSP_pos hIP_ge
  have hindP_memLp : MemLp indP 2 μ := memLp_indicator_one hSP_m hSP_fin
  have hindP_int : Integrable indP μ := (integrableOn_const hSP_fin).integrable_indicator hSP_m
  have hIP_sub : I_P - μ.real S_P ≤ C_collar * t_col * μ.real Q.carrier := by
    rw [← show ∫ y, indP y ∂μ = μ.real S_P by simp [indP, integral_indicator hSP_m, Measure.real],
      ← integral_sub hχ_int hindP_int]
    refine (integral_mono (hχ_int.sub hindP_int) (hχ_int.sub hindP_int).abs
      fun _ ↦ le_abs_self _).trans ?_
    simpa only [Pi.sub_apply, indP, S_P] using
      (integral_abs_pullbackCutoff_sub_indicator_le Φ hP_ne hρ_pos hthick_fin).trans hcol
  let f₁ : Euc n → ℝ := fun x ↦ (χ x - indP x) * I_P⁻¹
  let f₂ : Euc n → ℝ := fun x ↦ indP x * ((μ.real S_P)⁻¹ - I_P⁻¹)
  have hf₁_sq_int : Integrable (fun x ↦ f₁ x ^ 2) μ :=
    (((hχ_memLp.sub hindP_memLp).mul_const I_P⁻¹).integrable_norm_pow two_ne_zero).congr
      (ae_of_all _ fun _ ↦ by simp [f₁, χ, mul_pow, sq_abs])
  have hf₂_sq_int : Integrable (fun x ↦ f₂ x ^ 2) μ :=
    ((hindP_memLp.mul_const ((μ.real S_P)⁻¹ - I_P⁻¹)).integrable_norm_pow two_ne_zero).congr
      (ae_of_all _ fun _ ↦ by simp [f₂, mul_pow, sq_abs])
  have hdiff_sq_int : Integrable (fun x ↦ (indP x / μ.real S_P - χ x / I_P) ^ 2) μ :=
    (((hindP_memLp.mul_const (μ.real S_P)⁻¹).sub
        (hχ_memLp.mul_const I_P⁻¹)).integrable_norm_pow two_ne_zero).congr
      (ae_of_all _ fun x ↦ by simp [χ, div_eq_mul_inv, sq_abs])
  have hinv_diff : 0 ≤ (μ.real S_P)⁻¹ - I_P⁻¹ ∧
      (μ.real S_P)⁻¹ - I_P⁻¹ ≤ (C_collar / c_P_ratio ^ 2) * t_col * (μ.real Q.carrier)⁻¹ := by
    refine ⟨sub_nonneg.mpr (inv_anti₀ hSP_pos hIP_ge), ?_⟩
    rw [show (μ.real S_P)⁻¹ - I_P⁻¹ = (I_P - μ.real S_P) / (I_P * μ.real S_P) by
      field_simp [hSP_pos.ne', hIP_pos.ne'], div_le_iff₀ (mul_pos hIP_pos hSP_pos)]
    have hdenom : (c_P_ratio * μ.real Q.carrier) ^ 2 ≤ I_P * μ.real S_P := by
      have h1 := hSP_lo.trans hIP_ge; nlinarith [mul_pos hc_ratio_pos hQ_pos]
    calc I_P - μ.real S_P ≤ C_collar * t_col * μ.real Q.carrier := hIP_sub
      _ = ((C_collar / c_P_ratio ^ 2) * t_col * (μ.real Q.carrier)⁻¹) *
            (c_P_ratio * μ.real Q.carrier) ^ 2 := by field_simp [hc_ratio_pos.ne', hQ_pos.ne']
      _ ≤ _ := by gcongr
  have hf₁_le : ∫ x, f₁ x ^ 2 ∂μ ≤ (C_collar / c_P_ratio ^ 2) * t_col * (μ.real Q.carrier)⁻¹ := by
    rw [show (fun x ↦ f₁ x ^ 2) = fun x ↦ (I_P⁻¹) ^ 2 * (χ x - indP x) ^ 2 by
      ext x; dsimp only [f₁]; rw [mul_pow, mul_comm], integral_const_mul]
    have hIP_inv_le : (I_P⁻¹) ^ 2 ≤ (c_P_ratio * μ.real Q.carrier)⁻¹ ^ 2 := by
      have h1 := inv_anti₀ (mul_pos hc_ratio_pos hQ_pos) (hSP_lo.trans hIP_ge)
      nlinarith [inv_nonneg.mpr hIP_pos.le]
    calc (I_P⁻¹) ^ 2 * ∫ x, (χ x - indP x) ^ 2 ∂μ
        ≤ (c_P_ratio * μ.real Q.carrier)⁻¹ ^ 2 *
            μ.real (Φ ⁻¹' (Metric.thickening ρ P.carrier \ P.carrier)) :=
          mul_le_mul hIP_inv_le
            (integral_sq_pullbackCutoff_sub_indicator_le Φ hP_ne hρ_pos hthick_fin)
            (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
      _ ≤ (c_P_ratio * μ.real Q.carrier)⁻¹ ^ 2 * (C_collar * t_col * μ.real Q.carrier) := by gcongr
      _ = _ := by field_simp [hc_ratio_pos.ne', hQ_pos.ne']
  have hf₂_le : ∫ x, f₂ x ^ 2 ∂μ ≤
      c_P_hi * (C_collar / c_P_ratio ^ 2) ^ 2 * t_col * (μ.real Q.carrier)⁻¹ := by
    rw [show (fun x ↦ f₂ x ^ 2) = S_P.indicator (fun _ ↦ ((μ.real S_P)⁻¹ - I_P⁻¹) ^ 2) by
      ext x; by_cases hx : x ∈ S_P <;> simp [f₂, indP, hx],
      integral_indicator hSP_m, setIntegral_const, smul_eq_mul, mul_comm]
    have hsq_diff := sq_le_sq' (by linarith [hinv_diff.1]) hinv_diff.2
    have ht_sq : t_col ^ 2 ≤ t_col := by nlinarith
    have hc_hi_nn : 0 ≤ c_P_hi := by rw [hc_hi_def]; positivity
    calc ((μ.real S_P)⁻¹ - I_P⁻¹) ^ 2 * μ.real S_P
        ≤ ((C_collar / c_P_ratio ^ 2) * t_col * (μ.real Q.carrier)⁻¹) ^ 2 *
            (c_P_hi * μ.real Q.carrier) :=
          mul_le_mul hsq_diff hSP_hi ENNReal.toReal_nonneg (sq_nonneg _)
      _ = c_P_hi * (C_collar / c_P_ratio ^ 2) ^ 2 * t_col ^ 2 * (μ.real Q.carrier)⁻¹ := by
          field_simp [hQ_pos.ne']
      _ ≤ _ := by gcongr
  calc ∫ x, (indP x / μ.real S_P - χ x / I_P) ^ 2 ∂μ
      ≤ ∫ x, (2 * f₁ x ^ 2 + 2 * f₂ x ^ 2) ∂μ :=
        integral_mono hdiff_sq_int
          ((hf₁_sq_int.const_mul 2).add (hf₂_sq_int.const_mul 2)) fun x ↦ by
            rw [show indP x / μ.real S_P - χ x / I_P = f₂ x - f₁ x by
              dsimp only [f₁, f₂]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring]
            nlinarith [sq_nonneg (f₁ x + f₂ x)]
    _ = 2 * ∫ x, f₁ x ^ 2 ∂μ + 2 * ∫ x, f₂ x ^ 2 ∂μ := by
        rw [integral_add (hf₁_sq_int.const_mul 2) (hf₂_sq_int.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * ((C_collar / c_P_ratio ^ 2) * t_col * (μ.real Q.carrier)⁻¹) +
          2 * (c_P_hi * (C_collar / c_P_ratio ^ 2) ^ 2 * t_col * (μ.real Q.carrier)⁻¹) := by gcongr
    _ = _ := by ring

/-- Collar thickness ratio $t$ chosen small enough to absorb the $L^\infty \to \mathrm{BMO}$ error
term into $\tau / 2$ in the dyadic square-sum estimate. -/
@[expose] noncomputable def auxCollarRatio (n m : ℕ) (C C_R ε₀ τ : ℝ) : ℝ :=
  let A := (8 : ℝ) ^ (n + 1) * C; let C₂ := 6 * (2 : ℝ) ^ m; let c_lo := C⁻¹ * (1 / 1024 : ℝ) ^ n
  let c_r := (C⁻¹ * (5 / 128 : ℝ) ^ n) / (C * (2 : ℝ) ^ n)
  let c_hi := A * (7 : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n * c_lo⁻¹
  let C_col := 200 * A * (6 : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n * c_lo⁻¹
  let K_diff := 8 * (C_col / c_r ^ 2 + c_hi * (C_col / c_r ^ 2) ^ 2)
  let K_bmo :=
    bmoOscillationConst n A C_R (c_lo / C₂ ^ n) (c_lo / (A * C₂ ^ n)) * (A * C₂ ^ n * c_lo⁻¹)
  min (1 / 2) (min (25 * ε₀) ((τ / (2 * ((n : ℝ) + 1))) ^ 2 / (K_diff * K_bmo + 1)))

lemma auxCollarRatio_def (n m : ℕ) (C C_R ε₀ τ : ℝ) :
    auxCollarRatio n m C C_R ε₀ τ =
      let A := (8 : ℝ) ^ (n + 1) * C; let C₂ := 6 * (2 : ℝ) ^ m
      let c_lo := C⁻¹ * (1 / 1024 : ℝ) ^ n
      let c_r := (C⁻¹ * (5 / 128 : ℝ) ^ n) / (C * (2 : ℝ) ^ n)
      let c_hi := A * (7 : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n * c_lo⁻¹
      let C_col := 200 * A * (6 : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n * c_lo⁻¹
      let K_diff := 8 * (C_col / c_r ^ 2 + c_hi * (C_col / c_r ^ 2) ^ 2)
      let K_bmo :=
        bmoOscillationConst n A C_R (c_lo / C₂ ^ n) (c_lo / (A * C₂ ^ n)) * (A * C₂ ^ n * c_lo⁻¹)
      min (1 / 2) (min (25 * ε₀) ((τ / (2 * ((n : ℝ) + 1))) ^ 2 / (K_diff * K_bmo + 1))) := rfl

lemma integral_sq_cylinderStepDiff_sub_wavelet_le {n : ℕ} {C : ℝ} {μ : Measure (Euc n)}
    (hμ : IsADRegularMeasureWith n C μ) {D : DavidSemmesLattice (n + 1) μ.support} {Q : D.Cube}
    {m N : ℕ} {δ ε₀ ε₁ t_col : ℝ} (cfg : CylinderPair n C μ D Q m N δ ε₁)
    (hN : 3 ≤ N) (hε₀_pos : 0 < ε₀) (hε₁_lo : 60 * (bauppPlaneCountBound n C + 1 : ℝ) * ε₀ ≤ ε₁)
    (ht_pos : 0 < t_col) (ht_le : t_col ≤ min (1 / 2) (25 * ε₀))
    (hQ_scale : ENNReal.ofReal (2 * Q.sideLength) ≤ Metric.ediam μ.support)
    (hA_grow : HasUpperGrowth n ((8 : ℝ) ^ (n + 1) * C) μ) :
    let C_collar := 200 * ((8 : ℝ) ^ (n + 1) * C) * (6 : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n *
      (C * (1024 : ℝ) ^ n)
    let c_P_ratio := (C⁻¹ * (5 / 128 : ℝ) ^ n) / (C * (2 : ℝ) ^ n)
    let c_P_hi := (8 : ℝ) ^ (n + 1) * C * (7 : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n *
      (C * (1024 : ℝ) ^ n)
    let K_diff := 8 * (C_collar / c_P_ratio ^ 2 + c_P_hi * (C_collar / c_P_ratio ^ 2) ^ 2)
    ∫ x, (cylinderStepDiff n μ cfg.Φ cfg.P_t cfg.P_b Q.carrier x -
        cylinderWavelet n μ cfg.Φ cfg.P_t cfg.P_b Q.carrier
          (t_col * (Q.ancestor cfg.j).sideLength) x) ^ 2 ∂μ ≤ K_diff * t_col := by
  intro C_collar c_P_ratio c_P_hi K_diff
  have hC : 0 < C := hμ.pos_constant
  have hQ_len : 0 < Q.sideLength := Q.sideLength_pos
  set ρ : ℝ := t_col * (Q.ancestor cfg.j).sideLength
  have hρ_pos : 0 < ρ := mul_pos ht_pos (Q.ancestor cfg.j).sideLength_pos
  have ht_half : t_col ≤ 1 / 2 := ht_le.trans (min_le_left _ _)
  have hρ_le_sj : ρ ≤ (Q.ancestor cfg.j).sideLength := by
    dsimp only [ρ]; nlinarith [(Q.ancestor cfg.j).sideLength_pos]
  obtain ⟨_, _, hQ_pos, _⟩ := cube_measure_real_bounds hμ Q hQ_scale
  obtain ⟨hcol_t, hcol_b⟩ := mu_real_collar_le hμ cfg hN hε₀_pos hε₁_lo ht_pos ht_le hQ_scale
  have hBQ_fin :=
    ball_measure_ne_top_of_growth hA_grow Q.center
      (by positivity : 0 < 6 * (2 : ℝ) ^ m * Q.sideLength)
  have hbd_t := single_cylinder_l2_diff_le hμ cfg.Φ cfg.P_t (by have := cfg.hj; omega)
    cfg.hr_lo cfg.hr_hi hρ_pos hρ_le_sj ht_pos (by linarith) hQ_scale hBQ_fin cfg.hP_t_ball
    cfg.hmeas_P_t.1 cfg.hmeas_P_t.2.1 cfg.hmeas_P_t.2.2.1 hcol_t rfl rfl (by positivity)
  have hbd_b := single_cylinder_l2_diff_le hμ cfg.Φ cfg.P_b (by have := cfg.hj; omega)
    cfg.hr_lo cfg.hr_hi hρ_pos hρ_le_sj ht_pos (by linarith) hQ_scale hBQ_fin cfg.hP_b_ball
    cfg.hmeas_P_b.1 cfg.hmeas_P_b.2.1 cfg.hmeas_P_b.2.2.1 hcol_b rfl rfl (by positivity)
  obtain ⟨_, hth_t, _, hχt_memLp, _, _, _⟩ := pullbackCutoff_basic_bounds hμ cfg.Φ cfg.P_t
    (by have := cfg.hj; omega) cfg.hr_lo hρ_pos hρ_le_sj cfg.hP_t_ball cfg.hmeas_P_t.1
    cfg.hmeas_P_t.2.2.1 hBQ_fin
  obtain ⟨_, hth_b, _, hχb_memLp, _, _, _⟩ := pullbackCutoff_basic_bounds hμ cfg.Φ cfg.P_b
    (by have := cfg.hj; omega) cfg.hr_lo hρ_pos hρ_le_sj cfg.hP_b_ball cfg.hmeas_P_b.1
    cfg.hmeas_P_b.2.2.1 hBQ_fin
  let dt : Euc n → ℝ := fun x ↦
    (cfg.Φ ⁻¹' cfg.P_t.carrier).indicator (1 : Euc n → ℝ) x / μ.real (cfg.Φ ⁻¹' cfg.P_t.carrier) -
      pullbackCutoff cfg.Φ cfg.P_t ρ x / ∫ y, pullbackCutoff cfg.Φ cfg.P_t ρ y ∂μ
  let db : Euc n → ℝ := fun x ↦
    (cfg.Φ ⁻¹' cfg.P_b.carrier).indicator (1 : Euc n → ℝ) x / μ.real (cfg.Φ ⁻¹' cfg.P_b.carrier) -
      pullbackCutoff cfg.Φ cfg.P_b ρ x / ∫ y, pullbackCutoff cfg.Φ cfg.P_b ρ y ∂μ
  have hdt_fin : μ (cfg.Φ ⁻¹' cfg.P_t.carrier) ≠ ⊤ :=
    ne_top_of_le_ne_top hBQ_fin
      (measure_mono
        (hth_t.trans' (Set.preimage_mono (Metric.self_subset_thickening hρ_pos cfg.P_t.carrier))))
  have hdb_fin : μ (cfg.Φ ⁻¹' cfg.P_b.carrier) ≠ ⊤ :=
    ne_top_of_le_ne_top hBQ_fin
      (measure_mono
        (hth_b.trans' (Set.preimage_mono (Metric.self_subset_thickening hρ_pos cfg.P_b.carrier))))
  have hdt_memLp : MemLp dt 2 μ :=
    ((memLp_indicator_one (cfg.Φ.continuous.measurable cfg.P_t.measurableSet_carrier)
      hdt_fin).mul_const (μ.real (cfg.Φ ⁻¹' cfg.P_t.carrier))⁻¹).sub
      (hχt_memLp.mul_const (∫ y, pullbackCutoff cfg.Φ cfg.P_t ρ y ∂μ)⁻¹)
  have hdb_memLp : MemLp db 2 μ :=
    ((memLp_indicator_one (cfg.Φ.continuous.measurable cfg.P_b.measurableSet_carrier)
      hdb_fin).mul_const (μ.real (cfg.Φ ⁻¹' cfg.P_b.carrier))⁻¹).sub
      (hχb_memLp.mul_const (∫ y, pullbackCutoff cfg.Φ cfg.P_b ρ y ∂μ)⁻¹)
  have hint_t : Integrable (fun x ↦ dt x ^ 2) μ :=
    (hdt_memLp.integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun _ ↦ by simp)
  have hint_b : Integrable (fun x ↦ db x ^ 2) μ :=
    (hdb_memLp.integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun _ ↦ by simp)
  have hdiff_sq_int : Integrable (fun x ↦ (dt x - db x) ^ 2) μ :=
    ((hdt_memLp.sub hdb_memLp).integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun _ ↦ by simp)
  have h_eq : ∀ x, (cylinderStepDiff n μ cfg.Φ cfg.P_t cfg.P_b Q.carrier x -
        cylinderWavelet n μ cfg.Φ cfg.P_t cfg.P_b Q.carrier ρ x) ^ 2 =
      μ.real Q.carrier * (dt x - db x) ^ 2 := fun x ↦ by
    rw [show cylinderStepDiff n μ cfg.Φ cfg.P_t cfg.P_b Q.carrier x -
          cylinderWavelet n μ cfg.Φ cfg.P_t cfg.P_b Q.carrier ρ x =
        (μ.real Q.carrier) ^ (1 / 2 : ℝ) * (dt x - db x) by
      dsimp only [cylinderStepDiff, cylinderWavelet, dt, db]; ring, mul_pow, rpow_half_sq hQ_pos.le]
  simp_rw [h_eq]; rw [integral_const_mul]
  calc μ.real Q.carrier * ∫ x, (dt x - db x) ^ 2 ∂μ
      ≤ μ.real Q.carrier * ∫ x, (2 * dt x ^ 2 + 2 * db x ^ 2) ∂μ :=
        mul_le_mul_of_nonneg_left (integral_mono hdiff_sq_int
          ((hint_t.const_mul 2).add (hint_b.const_mul 2))
          fun x ↦ by nlinarith [sq_nonneg (dt x + db x)]) hQ_pos.le
    _ = μ.real Q.carrier * (2 * ∫ x, dt x ^ 2 ∂μ + 2 * ∫ x, db x ^ 2 ∂μ) := by
        rw [integral_add (hint_t.const_mul 2) (hint_b.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ μ.real Q.carrier *
          (2 * (2 * (C_collar / c_P_ratio ^ 2 + c_P_hi * (C_collar / c_P_ratio ^ 2) ^ 2) *
            t_col * (μ.real Q.carrier)⁻¹) +
           2 * (2 * (C_collar / c_P_ratio ^ 2 + c_P_hi * (C_collar / c_P_ratio ^ 2) ^ 2) *
            t_col * (μ.real Q.carrier)⁻¹)) := by gcongr
    _ = K_diff * t_col := by dsimp only [K_diff]; field_simp [hQ_pos.ne']; ring

lemma cylinderWavelet_properties {n : ℕ} {C : ℝ} {μ : Measure (Euc n)}
    (hμ : IsADRegularMeasureWith n C μ) {D : DavidSemmesLattice (n + 1) μ.support}
    {Q : D.Cube} {m N : ℕ} {δ ε₁ t_col : ℝ} (cfg : CylinderPair n C μ D Q m N δ ε₁)
    (ht_pos : 0 < t_col) (ht_le : t_col ≤ 1)
    (hQ_scale : ENNReal.ofReal (2 * Q.sideLength) ≤ Metric.ediam μ.support)
    (hA_grow : HasUpperGrowth n ((8 : ℝ) ^ (n + 1) * C) μ) :
    let ρ := t_col * (Q.ancestor cfg.j).sideLength; let C₂ := 6 * (2 : ℝ) ^ m
    let C₃ := 2 * (C * (2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * (C * (128 / 5 : ℝ) ^ n) * t_col⁻¹
    (∀ x, cylinderWavelet n μ cfg.Φ cfg.P_t cfg.P_b Q.carrier ρ x ≠ 0 →
      x ∈ Metric.ball Q.center (C₂ * Q.sideLength)) ∧
    (∫ x, cylinderWavelet n μ cfg.Φ cfg.P_t cfg.P_b Q.carrier ρ x ∂μ = 0) ∧
    LipschitzWith (Real.toNNReal (C₃ * Q.sideLength ^ (-(n : ℝ) / 2 - 1)))
      (cylinderWavelet n μ cfg.Φ cfg.P_t cfg.P_b Q.carrier ρ) := by
  intro ρ C₂ C₃
  have hC : 0 < C := hμ.pos_constant
  have hQ_len : 0 < Q.sideLength := Q.sideLength_pos
  have htρ : 0 < t_col * (Q.ancestor cfg.j).sideLength :=
    mul_pos ht_pos (Q.ancestor cfg.j).sideLength_pos
  have hρ_pos : 0 < ρ := htρ
  have hρ_le_sj : ρ ≤ (Q.ancestor cfg.j).sideLength := by
    dsimp only [ρ]; nlinarith [(Q.ancestor cfg.j).sideLength_pos]
  obtain ⟨_, hQ_hi, hQ_pos, _⟩ := cube_measure_real_bounds hμ Q hQ_scale
  have hBQ_fin :=
    ball_measure_ne_top_of_growth hA_grow Q.center (by positivity : 0 < C₂ * Q.sideLength)
  obtain ⟨_, _, hsupp_t, _, hχt_int, hIP_ge_t, hlo_t⟩ :=
    pullbackCutoff_basic_bounds hμ cfg.Φ cfg.P_t
      (by have := cfg.hj; omega) cfg.hr_lo hρ_pos hρ_le_sj cfg.hP_t_ball cfg.hmeas_P_t.1
      cfg.hmeas_P_t.2.2.1 hBQ_fin
  obtain ⟨_, _, hsupp_b, _, hχb_int, hIP_ge_b, hlo_b⟩ :=
    pullbackCutoff_basic_bounds hμ cfg.Φ cfg.P_b
      (by have := cfg.hj; omega) cfg.hr_lo hρ_pos hρ_le_sj cfg.hP_b_ball cfg.hmeas_P_b.1
      cfg.hmeas_P_b.2.2.1 hBQ_fin
  have hIt_lo := hlo_t.trans hIP_ge_t; have hIb_lo := hlo_b.trans hIP_ge_b
  have hIt_pos : 0 < ∫ y, pullbackCutoff cfg.Φ cfg.P_t ρ y ∂μ :=
    lt_of_lt_of_le (by positivity) hIt_lo
  have hIb_pos : 0 < ∫ y, pullbackCutoff cfg.Φ cfg.P_b ρ y ∂μ :=
    lt_of_lt_of_le (by positivity) hIb_lo
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; by_contra hnot
    have ht0 : pullbackCutoff cfg.Φ cfg.P_t ρ x = 0 := by_contra fun h ↦ hnot (hsupp_t x h)
    have hb0 : pullbackCutoff cfg.Φ cfg.P_b ρ x = 0 := by_contra fun h ↦ hnot (hsupp_b x h)
    apply hx; simp [cylinderWavelet, ht0, hb0]
  · simp only [cylinderWavelet, integral_const_mul, div_eq_mul_inv]
    rw [integral_sub (hχt_int.mul_const _) (hχb_int.mul_const _),
      integral_mul_const, integral_mul_const, mul_inv_cancel₀ hIt_pos.ne',
      mul_inv_cancel₀ hIb_pos.ne', sub_self, mul_zero]
  · have hQ_rpow : (μ.real Q.carrier) ^ (1 / 2 : ℝ) ≤
        (C * (2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * Q.sideLength ^ ((n : ℝ) / 2) :=
      (Real.rpow_le_rpow hQ_pos.le hQ_hi (by norm_num)).trans_eq (by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast Q.sideLength n,
          ← Real.rpow_mul Q.sideLength_nonneg]; congr 2; ring)
    have hinv_I : ∀ I : ℝ, C⁻¹ * (5 / 128 : ℝ) ^ n * Q.sideLength ^ n ≤ I →
        I⁻¹ ≤ C * (128 / 5 : ℝ) ^ n * Q.sideLength ^ (-(n : ℝ)) := fun I hI ↦
      (inv_anti₀ (by positivity) hI).trans_eq (by
        rw [mul_inv, mul_inv, inv_inv, ← inv_pow, inv_div, ← Real.rpow_natCast Q.sideLength n,
          ← Real.rpow_neg Q.sideLength_nonneg])
    have hρ_inv : ρ⁻¹ ≤ t_col⁻¹ * Q.sideLength⁻¹ := by
      dsimp only [ρ]; rw [mul_inv]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ Q.sideLength_pos (cube_sideLength_le_ancestor Q cfg.j))
        (inv_nonneg.mpr ht_pos.le)
    refine LipschitzWith.of_le_add_mul' (C₃ * Q.sideLength ^ (-(n : ℝ) / 2 - 1)) fun x y ↦ ?_
    have hterm_bd : ∀ (P : ClosedCylinder n),
        C⁻¹ * (5 / 128 : ℝ) ^ n * Q.sideLength ^ n ≤ ∫ z, pullbackCutoff cfg.Φ P ρ z ∂μ →
        (μ.real Q.carrier) ^ (1 / 2 : ℝ) *
          (|pullbackCutoff cfg.Φ P ρ x - pullbackCutoff cfg.Φ P ρ y| *
            (∫ z, pullbackCutoff cfg.Φ P ρ z ∂μ)⁻¹) ≤
          (C₃ / 2) * Q.sideLength ^ (-(n : ℝ) / 2 - 1) * dist x y := fun P hI ↦ by
      have hI_pos : 0 < ∫ z, pullbackCutoff cfg.Φ P ρ z ∂μ := lt_of_lt_of_le (by positivity) hI
      have hlip_pt :
          |pullbackCutoff cfg.Φ P ρ x - pullbackCutoff cfg.Φ P ρ y| ≤ ρ⁻¹ * dist x y := by
        simpa [Real.dist_eq, Real.coe_toNNReal ρ⁻¹ (inv_nonneg.mpr hρ_pos.le)] using
          (lipschitzWith_pullbackCutoff cfg.Φ P hρ_pos).dist_le_mul x y
      calc (μ.real Q.carrier) ^ (1 / 2 : ℝ) *
              (|pullbackCutoff cfg.Φ P ρ x - pullbackCutoff cfg.Φ P ρ y| *
                (∫ z, pullbackCutoff cfg.Φ P ρ z ∂μ)⁻¹)
          ≤ ((C * (2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * Q.sideLength ^ ((n : ℝ) / 2)) *
              ((t_col⁻¹ * Q.sideLength⁻¹ * dist x y) *
                (C * (128 / 5 : ℝ) ^ n * Q.sideLength ^ (-(n : ℝ)))) :=
            mul_le_mul hQ_rpow
              (mul_le_mul (hlip_pt.trans (mul_le_mul_of_nonneg_right hρ_inv dist_nonneg))
                (hinv_I _ hI) (inv_nonneg.mpr hI_pos.le) (by positivity))
              (by positivity) (by positivity)
        _ = (C₃ / 2) * Q.sideLength ^ (-(n : ℝ) / 2 - 1) * dist x y := by
            have hpow :
                Q.sideLength ^ ((n : ℝ) / 2) * Q.sideLength ^ (-(n : ℝ)) * Q.sideLength⁻¹ =
                Q.sideLength ^ (-(n : ℝ) / 2 - 1) := by
              rw [← Real.rpow_neg_one Q.sideLength, ← Real.rpow_add Q.sideLength_pos,
                ← Real.rpow_add Q.sideLength_pos]; congr 1; ring
            calc _ = ((C * (2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * (C * (128 / 5 : ℝ) ^ n) * t_col⁻¹) *
                    (Q.sideLength ^ ((n : ℝ) / 2) * Q.sideLength ^ (-(n : ℝ)) *
                      Q.sideLength⁻¹) * dist x y := by ring
              _ = _ := by rw [hpow]; dsimp only [C₃]; ring
    have habs_diff :
        |cylinderWavelet n μ cfg.Φ cfg.P_t cfg.P_b Q.carrier ρ x -
          cylinderWavelet n μ cfg.Φ cfg.P_t cfg.P_b Q.carrier ρ y| ≤
        C₃ * Q.sideLength ^ (-(n : ℝ) / 2 - 1) * dist x y := by
      rw [show cylinderWavelet n μ cfg.Φ cfg.P_t cfg.P_b Q.carrier ρ x -
            cylinderWavelet n μ cfg.Φ cfg.P_t cfg.P_b Q.carrier ρ y =
          (μ.real Q.carrier) ^ (1 / 2 : ℝ) *
            ((pullbackCutoff cfg.Φ cfg.P_t ρ x - pullbackCutoff cfg.Φ cfg.P_t ρ y) *
                (∫ z, pullbackCutoff cfg.Φ cfg.P_t ρ z ∂μ)⁻¹ -
             (pullbackCutoff cfg.Φ cfg.P_b ρ x - pullbackCutoff cfg.Φ cfg.P_b ρ y) *
                (∫ z, pullbackCutoff cfg.Φ cfg.P_b ρ z ∂μ)⁻¹) by dsimp only [cylinderWavelet]; ring,
        abs_mul, abs_of_nonneg (Real.rpow_nonneg hQ_pos.le _)]
      have htri :
          |(pullbackCutoff cfg.Φ cfg.P_t ρ x - pullbackCutoff cfg.Φ cfg.P_t ρ y) *
              (∫ z, pullbackCutoff cfg.Φ cfg.P_t ρ z ∂μ)⁻¹ -
           (pullbackCutoff cfg.Φ cfg.P_b ρ x - pullbackCutoff cfg.Φ cfg.P_b ρ y) *
              (∫ z, pullbackCutoff cfg.Φ cfg.P_b ρ z ∂μ)⁻¹| ≤
          |pullbackCutoff cfg.Φ cfg.P_t ρ x - pullbackCutoff cfg.Φ cfg.P_t ρ y| *
              (∫ z, pullbackCutoff cfg.Φ cfg.P_t ρ z ∂μ)⁻¹ +
          |pullbackCutoff cfg.Φ cfg.P_b ρ x - pullbackCutoff cfg.Φ cfg.P_b ρ y| *
              (∫ z, pullbackCutoff cfg.Φ cfg.P_b ρ z ∂μ)⁻¹ := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hIt_pos), abs_of_pos (inv_pos.mpr hIb_pos)]
      calc (μ.real Q.carrier) ^ (1 / 2 : ℝ) * _
          ≤ (μ.real Q.carrier) ^ (1 / 2 : ℝ) * _ :=
            mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg hQ_pos.le _)
        _ ≤ (C₃ / 2) * Q.sideLength ^ (-(n : ℝ) / 2 - 1) * dist x y +
              (C₃ / 2) * Q.sideLength ^ (-(n : ℝ) / 2 - 1) * dist x y := by
            rw [mul_add]; exact add_le_add (hterm_bd cfg.P_t hIt_lo) (hterm_bd cfg.P_b hIb_lo)
        _ = C₃ * Q.sideLength ^ (-(n : ℝ) / 2 - 1) * dist x y := by ring
    linarith [(abs_le.mp habs_diff).2]

end CollarAndWaveletBounds

end Papers.arxiv_2509_26547
