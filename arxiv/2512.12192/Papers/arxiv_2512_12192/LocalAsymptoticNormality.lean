module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon van den Akker, Bas J. M. Werker, Bo
   Zhou, "Local Asymptotic Normality for Multi-Armed Bandits", arXiv:2512.12192,
   https://arxiv.org/abs/2512.12192. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12192.AsymptoticNormality

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Bandit Local Asymptotic Normality Expansion (Proposition 2, Equation (6))

Formalizes Equation (6) (`\label{eqn:LAN}`) of Proposition 2 (`\label{prop:LAN}`) of van den Akker,
Werker, and Zhou (`arXiv:2512.12192`, Section 3.2, lines 604–636):

1. **Optimal-arm zero-score reduction (`section ZeroScoreOptArm`)**:
   Under Assumption 1(b) (`HasZeroScoreInvariance`), defining $\tilde{h}[j] = 0$ when
   $\boldsymbol{J}_{\theta, k^*}[j, j] = 0$ and $\tilde{h}[j] = h[j]$ otherwise yields
   $\Lambda^{(T)}_{\theta, k^*}(a_{k^*, T}\mathbf{R}_T^{-1} h) =
   \Lambda^{(T)}_{\theta, k^*}(a_{k^*, T}\mathbf{R}_T^{-1} \tilde{h})$,
   $h^\top \boldsymbol{\Delta}_{k^*, T} = \tilde{h}^\top \boldsymbol{\Delta}_{k^*, T}$ a.s., and
   $h^\top \boldsymbol{\mathcal{Q}}_{k^*, T} h = \tilde{h}^\top \boldsymbol{\mathcal{Q}}_{k^*, T}
   \tilde{h}$, reducing $k^*$ to Proposition 1 on the constant bounded vector $\tilde{h}$.
2. **Main LAN theorem (`tendsto_measureReal_log_rnDeriv_sub_quad`, Eq. (6))**:
   Under Assumptions 1–2, for every $h \in \mathbb{R}^p$,
   $$\log \frac{\mathrm{d}\mathrm{P}^{(T)}_{\theta, h}}{\mathrm{d}\mathrm{P}^{(T)}_{\theta, 0}}
   = h^\top \boldsymbol{\Delta}_T - \frac{1}{2} h^\top \boldsymbol{\mathcal{J}} h +
   o_{\mathrm{P}}(1).$$
3. **Marginal central sequence CLT and `ProbabilityTheory.HasLAN`**:
   `tendstoInDistribution_totalCentralSeq` establishes $\boldsymbol{\Delta}_T \xrightarrow{d}
   \mathcal{N}(0, \boldsymbol{\mathcal{J}})$, `hasLAN_of_pos_fisherInfoMatrix_optArm`
   instantiates `ProbabilityTheory.HasLAN` at rate $r_T = \sqrt{T}$ when
   $\boldsymbol{J}_{\theta, k^*}[j, j] > 0$ for all $j$, and `hasLAN_of_linear` instantiates
   `ProbabilityTheory.HasLAN` at rate $r_T = \sqrt{T}$ for any linear sampling scheme without
   requiring positivity of the optimal-arm Fisher diagonal.

## Main declarations

* `Papers.«arxiv-2512.12192».optArmMaskedDir`
* `Papers.«arxiv-2512.12192».eventually_add_invRateVec_mem`
* `Papers.«arxiv-2512.12192».tendsto_measureReal_armLogLikRatio_optArm_sub_quad`
* `Papers.«arxiv-2512.12192».tendsto_measureReal_log_rnDeriv_sub_quad` (Proposition 2, Eq. (6))
* `Papers.«arxiv-2512.12192».tendstoInDistribution_totalCentralSeq`
* `Papers.«arxiv-2512.12192».hasLAN_of_pos_fisherInfoMatrix_optArm`
* `Papers.«arxiv-2512.12192».hasLAN_of_linear`

## Source correspondence

Corresponds to `banditlimit_LAN.tex` (Section 3.2, lines 604–636):
* Proposition 2 (`\label{prop:LAN}`, Equation (6), `\label{eqn:LAN}`):
  `tendsto_measureReal_log_rnDeriv_sub_quad`.
* Display (628) (optimal arm expansion via Assumption 1(b)):
  `tendsto_measureReal_armLogLikRatio_optArm_sub_quad`.

## Formalization notes

Uses the two-point local constancy formulation of Assumption 1(b) (`HasZeroScoreInvariance`) and the
corrected `limitFisherInfoMatrix` from `AsymptoticNormality.lean`.
See `## Formalization Notes` in `Papers/arxiv_2512_12192/README.md`.
-/

public section

open Filter Finset Matrix MeasureTheory Preorder ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2512_12192

/-! ### 1. Probability-Convergence Algebraic Helpers -/

section ProbHelpers

private lemma tendsto_measureReal_sub_zero {Ω : ℕ → Type*}
    {mΩ : ∀ T, MeasurableSpace (Ω T)} {P : (T : ℕ) → Measure (Ω T)}
    [∀ T, IsFiniteMeasure (P T)] {A B : (T : ℕ) → Ω T → ℝ}
    (hA : ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ |A T ω|}) atTop (𝓝 0))
    (hB : ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ |B T ω|}) atTop (𝓝 0)) :
    ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ |A T ω - B T ω|}) atTop (𝓝 0) := by
  intro η hη
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_)
    (by simpa only [add_zero] using (hA (η / 2) (half_pos hη)).add (hB (η / 2) (half_pos hη)))
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  by_contra hnot
  push Not at hnot
  linarith [abs_sub (A T ω) (B T ω), hnot.1, hnot.2]

private lemma tendsto_measureReal_add_zero {Ω : ℕ → Type*}
    {mΩ : ∀ T, MeasurableSpace (Ω T)} {P : (T : ℕ) → Measure (Ω T)}
    [∀ T, IsFiniteMeasure (P T)] {A B : (T : ℕ) → Ω T → ℝ}
    (hA : ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ |A T ω|}) atTop (𝓝 0))
    (hB : ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ |B T ω|}) atTop (𝓝 0)) :
    ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ |A T ω + B T ω|}) atTop (𝓝 0) := by
  have hnegB : ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ |-B T ω|}) atTop (𝓝 0) :=
    fun η hη ↦ (hB η hη).congr fun T ↦ by congr 1; ext ω; simp [abs_neg]
  simpa only [sub_neg_eq_add] using tendsto_measureReal_sub_zero hA hnegB

private lemma tendsto_measureReal_finset_sum_zero {ι : Type*} (s : Finset ι)
    {Ω : ℕ → Type*} {mΩ : ∀ T, MeasurableSpace (Ω T)} {P : (T : ℕ) → Measure (Ω T)}
    [∀ T, IsFiniteMeasure (P T)] {f : ι → (T : ℕ) → Ω T → ℝ}
    (hf : ∀ i ∈ s, ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ |f i T ω|}) atTop (𝓝 0)) :
    ∀ η > 0, Tendsto (fun T ↦ (P T).real {ω | η ≤ |∑ i ∈ s, f i T ω|}) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro η hη
    refine tendsto_const_nhds.congr fun T ↦ ?_
    symm
    simp only [Finset.sum_empty]
    have hemp : {ω : Ω T | η ≤ |(0 : ℝ)|} = ∅ := by ext ω; simp [not_le.mpr hη]
    rw [hemp, measureReal_empty]
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact tendsto_measureReal_add_zero (hf a (Finset.mem_insert_self a t))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_measureReal_const_mul_zero_of_tendstoInDistribution {Ω : ℕ → Type*}
    {mΩ : ∀ T, MeasurableSpace (Ω T)} {P : (T : ℕ) → Measure (Ω T)}
    [∀ T, IsProbabilityMeasure (P T)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : (T : ℕ) → Ω T → ℝ} {Z : Ω' → ℝ}
    (hXZ : TendstoInDistribution X atTop Z P P') {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun T ↦ (P T).real {ω | η ≤ |c T * X T ω|}) atTop (𝓝 0) := by
  have hc_dist :
      ∀ ε > 0, Tendsto (fun T ↦ (P T).real {ω : Ω T | ε ≤ dist (c T) 0}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc.eventually (Metric.ball_mem_nhds 0 hε)] with T hT
    symm
    have hemp : {ω : Ω T | ε ≤ dist (c T) 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      simpa [Metric.mem_ball] using hT
    rw [hemp, measureReal_empty]
  have hprod_clt :
      TendstoInDistribution (fun T ω ↦ c T * X T ω) atTop (fun _ : Ω' ↦ (0 : ℝ)) P P' := by
    have hcont : Continuous (fun q : ℝ × ℝ ↦ q.1 * q.2) := continuous_fst.mul continuous_snd
    have hcomp := hXZ.continuous_comp_prodMk_of_tendsto_measure_dist_ge
      hcont (fun _ ↦ aemeasurable_const) hc_dist
    refine hcomp.congr (fun T ↦ .of_forall fun ω ↦ mul_comm (X T ω) (c T))
      (.of_forall fun _ ↦ by simp)
  let φ : ℝ →ᵇ ℝ :=
    { toFun := fun x ↦ min 1 (|x| / η)
      continuous_toFun := continuous_const.min (continuous_abs.div_const η)
      map_bounded' := ⟨1, fun x y ↦ by
        have hx0 : 0 ≤ min 1 (|x| / η) := le_min zero_le_one (div_nonneg (abs_nonneg _) hη.le)
        have hy0 : 0 ≤ min 1 (|y| / η) := le_min zero_le_one (div_nonneg (abs_nonneg _) hη.le)
        have hx1 : min 1 (|x| / η) ≤ 1 := min_le_left _ _
        have hy1 : min 1 (|y| / η) ≤ 1 := min_le_left _ _
        rw [Real.dist_eq, abs_le]; constructor <;> linarith⟩ }
  have hφ_lim : Tendsto (fun T ↦ ∫ x, φ x ∂((P T).map (fun ω ↦ c T * X T ω)))
      atTop (𝓝 (∫ x, φ x ∂(P'.map (fun _ : Ω' ↦ (0 : ℝ))))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hprod_clt.tendsto) φ
  have hφ_zero : ∫ x, φ x ∂(P'.map (fun _ : Ω' ↦ (0 : ℝ))) = 0 := by
    rw [integral_map aemeasurable_const φ.continuous.aestronglyMeasurable]
    simp [φ]
  rw [hφ_zero] at hφ_lim
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_) hφ_lim
  have hmeas_Y : AEMeasurable (fun ω ↦ c T * X T ω) (P T) :=
    aemeasurable_const.mul (hXZ.forall_aemeasurable T)
  have hφ_int : Integrable (fun ω ↦ φ (c T * X T ω)) (P T) :=
    (integrable_map_measure φ.continuous.aestronglyMeasurable hmeas_Y).mp (φ.integrable _)
  calc (P T).real {ω | η ≤ |c T * X T ω|}
      = (P T).real {ω | 1 ≤ φ (c T * X T ω)} := by
        congr 1; ext ω
        simp only [Set.mem_ofPred_eq, φ, BoundedContinuousFunction.coe_mk, le_min_iff, le_refl,
          true_and, one_le_div hη]
    _ ≤ (1 : ℝ) * (P T).real {ω | 1 ≤ φ (c T * X T ω)} := by rw [one_mul]
    _ ≤ ∫ ω, φ (c T * X T ω) ∂(P T) :=
        mul_meas_ge_le_integral_of_nonneg
          (.of_forall fun _ ↦ le_min zero_le_one (div_nonneg (abs_nonneg _) hη.le))
          hφ_int 1
    _ = ∫ x, φ x ∂((P T).map (fun ω ↦ c T * X T ω)) :=
        (integral_map hmeas_Y φ.continuous.aestronglyMeasurable).symm

end ProbHelpers

/-! ### 2. Optimal-Arm Zero-Score Reduction (Assumption 1(b)) -/

section ZeroScoreOptArm

/-- Masked direction $\tilde{h}$ with $\tilde{h}[j] = 0$ if
$\boldsymbol{J}_{\theta, k^*}[j, j] = 0$ and $\tilde{h}[j] = h[j]$ otherwise (line 622). -/
@[expose] noncomputable def optArmMaskedDir {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (h : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j : Fin p ↦ if fisherInfoMatrix M θ score kStar j j = 0 then 0 else h j

/-- Definitional unfolding of `optArmMaskedDir`. -/
theorem optArmMaskedDir_def {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (h : EuclideanSpace ℝ (Fin p)) :
    optArmMaskedDir M θ score kStar h =
      WithLp.toLp 2 fun j : Fin p ↦
        if fisherInfoMatrix M θ score kStar j j = 0 then 0 else h j := rfl

private lemma ae_score_coord_eq_zero_of_fisherInfoMatrix_diag_eq_zero {K p : ℕ}
    (M : ArmParamModel K p) {θ : EuclideanSpace ℝ (Fin p)}
    {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    {r : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hDQM : IsDifferentiableInQuadraticMean M θ score r) (k : Fin K) (j : Fin p)
    (hJ0 : fisherInfoMatrix M θ score k j j = 0) :
    ∀ᵐ z ∂armMeasure M k θ, score k z j = 0 := by
  have hcoord_lp : MemLp (fun z ↦ score k z j) 2 (armMeasure M k θ) :=
    (show (fun z ↦ score k z j) = ⇑(innerSL ℝ (EuclideanSpace.single j 1)) ∘ score k by
      ext z; simp [EuclideanSpace.inner_single_left]) ▸
      (innerSL ℝ (EuclideanSpace.single j 1)).comp_memLp' (hDQM k).2.2.1
  have hint : Integrable (fun z ↦ score k z j * score k z j) (armMeasure M k θ) :=
    hcoord_lp.integrable_mul hcoord_lp
  have h0 : ∫ z, score k z j * score k z j ∂armMeasure M k θ = 0 := hJ0
  rw [integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ mul_self_nonneg _) hint] at h0
  exact h0.mono fun z hz ↦ mul_self_eq_zero.mp hz

private lemma fisherInfoMatrix_eq_zero_of_diag_eq_zero {K p : ℕ} (M : ArmParamModel K p)
    {θ : EuclideanSpace ℝ (Fin p)} {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    {r : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hDQM : IsDifferentiableInQuadraticMean M θ score r) (k : Fin K) {l m : Fin p}
    (h0 : fisherInfoMatrix M θ score k l l = 0 ∨ fisherInfoMatrix M θ score k m m = 0) :
    fisherInfoMatrix M θ score k l m = 0 := by
  have hae : ∀ᵐ z ∂armMeasure M k θ, score k z l * score k z m = 0 := by
    rcases h0 with hl | hm
    · exact (ae_score_coord_eq_zero_of_fisherInfoMatrix_diag_eq_zero M hDQM k l hl).mono
        fun z hz ↦ by simp [hz]
    · exact (ae_score_coord_eq_zero_of_fisherInfoMatrix_diag_eq_zero M hDQM k m hm).mono
        fun z hz ↦ by simp [hz]
  rw [fisherInfoMatrix_apply]
  exact integral_eq_zero_of_ae hae

private lemma tendsto_finset_sum' {α ι : Type*} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} {l : Filter α}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_invRateVec_zero {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) (h : EuclideanSpace ℝ (Fin p)) :
    Tendsto (invRateVec M θ score kStar regime · h) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Tendsto (fun T : ℕ ↦ ‖invRateVec M θ score kStar regime T h‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin p)))]
    refine tendsto_finset_sum' Finset.univ fun j _ ↦ ?_
    have hcoord : Tendsto (fun T : ℕ ↦ invRateVec M θ score kStar regime T h j) atTop (𝓝 0) := by
      simp only [invRateVec_def]
      have hrate : Tendsto (fun T : ℕ ↦ coordRate M θ score kStar regime j T) atTop atTop := by
        simp_rw [coordRate_def]
        split_ifs
        · exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
        · exact Real.tendsto_sqrt_atTop.comp (tendsto_rateScale_atTop regime)
      simpa using (tendsto_inv_atTop_zero.comp hrate).mul_const (h j)
    simpa only [zero_pow two_ne_zero] using hcoord.pow 2
  have hsqrt : Tendsto (fun T : ℕ ↦ Real.sqrt (‖invRateVec M θ score kStar regime T h‖ ^ 2))
      atTop (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hsq
  have hnorm_eq : (fun T : ℕ ↦ Real.sqrt (‖invRateVec M θ score kStar regime T h‖ ^ 2)) =
      fun T : ℕ ↦ ‖invRateVec M θ score kStar regime T h‖ := by
    ext T; exact Real.sqrt_sq (norm_nonneg _)
  rwa [hnorm_eq, Real.sqrt_zero] at hsqrt

/-- Since $\mathbf{R}_T^{-1} h \to 0$ and $M.\Theta$ is open with $\theta \in M.\Theta$, the
localized parameter $\theta + \mathbf{R}_T^{-1} h$ eventually lies in $M.\Theta$. -/
theorem eventually_add_invRateVec_mem {K p : ℕ} (M : ArmParamModel K p)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ)
    (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)) (kStar : Fin K)
    (regime : SamplingRegime) (h : EuclideanSpace ℝ (Fin p)) :
    ∀ᶠ T in atTop, θ + invRateVec M θ score kStar regime T h ∈ M.Θ := by
  have hlim : Tendsto (fun T : ℕ ↦ θ + invRateVec M θ score kStar regime T h) atTop (𝓝 θ) := by
    simpa using tendsto_const_nhds.add (tendsto_invRateVec_zero M θ score kStar regime h)
  exact hlim.eventually (M.isOpen_Θ.mem_nhds hθ)

private lemma armRate_smul_invRateVec_optArm_masked {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) {T : ℕ} (hT : 3 ≤ T)
    (h : EuclideanSpace ℝ (Fin p)) :
    armRate kStar regime kStar T •
      invRateVec M θ score kStar regime T (optArmMaskedDir M θ score kStar h) =
      optArmMaskedDir M θ score kStar h := by
  ext j
  simp only [PiLp.smul_apply, smul_eq_mul, invRateVec_def, optArmMaskedDir, armRate_def,
    ↓reduceIte, coordRate_def]
  by_cases hJ0 : fisherInfoMatrix M θ score kStar j j = 0
  · rw [ite_eq_left hJ0, mul_zero, mul_zero]
  · have hJpos : 0 < fisherInfoMatrix M θ score kStar j j :=
      lt_of_le_of_ne (fisherInfoMatrix_diag_nonneg M θ score kStar j) (Ne.symm hJ0)
    have hsqrt_ne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [ite_eq_left hJpos, ite_eq_right hJ0, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]

private lemma armLogLikRatio_optArm_invRateVec_eq_masked {K p : ℕ} (M : ArmParamModel K p)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ)
    {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    {r : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hDQM : IsDifferentiableInQuadraticMean M θ score r)
    (hInv : HasZeroScoreInvariance M θ score)
    (kStar : Fin K) (regime : SamplingRegime) (h : EuclideanSpace ℝ (Fin p)) :
    ∀ᶠ T in atTop,
      armLogLikRatio M θ kStar regime T kStar
          (armRate kStar regime kStar T • invRateVec M θ score kStar regime T h) =
        armLogLikRatio M θ kStar regime T kStar
          (armRate kStar regime kStar T •
            invRateVec M θ score kStar regime T (optArmMaskedDir M θ score kStar h)) := by
  obtain ⟨ε, hε_pos, hε⟩ := hInv kStar
  let htilde := optArmMaskedDir M θ score kStar h
  have hnhds : {v : EuclideanSpace ℝ (Fin p) | θ + v ∈ M.Θ ∧ ‖v‖ < ε} ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin p)) :=
    Filter.inter_mem
      ((M.isOpen_Θ.preimage (continuous_const.add continuous_id)).mem_nhds
        (by change θ + 0 ∈ M.Θ; rw [add_zero]; exact hθ))
      (by simpa [Metric.ball, dist_zero_right] using
        Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin p)) hε_pos)
  have hev1 := (tendsto_invRateVec_zero M θ score kStar regime h).eventually hnhds
  have hev2 := (tendsto_invRateVec_zero M θ score kStar regime htilde).eventually hnhds
  filter_upwards [eventually_ge_atTop 3, hev1, hev2] with T hT h1 h2
  have ha_ne : armRate kStar regime kStar T ≠ 0 := (armRate_pos kStar regime kStar hT).ne'
  have hagree : ∀ j : Fin p, (∀ᵐ z ∂armMeasure M kStar θ, score kStar z j = 0) ∨
      (θ + invRateVec M θ score kStar regime T h) j =
        (θ + invRateVec M θ score kStar regime T htilde) j := fun j ↦ by
    by_cases hJ0 : fisherInfoMatrix M θ score kStar j j = 0
    · exact Or.inl (ae_score_coord_eq_zero_of_fisherInfoMatrix_diag_eq_zero M hDQM kStar j hJ0)
    · right
      simp only [htilde, optArmMaskedDir, invRateVec_def, PiLp.add_apply]
      rw [ite_eq_right hJ0]
  have hf_eq : M.f kStar (θ + invRateVec M θ score kStar regime T h) =
      M.f kStar (θ + invRateVec M θ score kStar regime T htilde) :=
    hε (θ + invRateVec M θ score kStar regime T h) h1.1
      (θ + invRateVec M θ score kStar regime T htilde) h2.1
      (by simpa using h1.2) (by simpa using h2.2) hagree
  ext ω
  simp only [armLogLikRatio_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smul_smul, inv_mul_cancel₀ ha_ne, one_smul, smul_smul, inv_mul_cancel₀ ha_ne, one_smul, hf_eq]

private lemma inner_armCentralSeq_optArm_masked_ae {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ)
    {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    {r : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hDQM : IsDifferentiableInQuadraticMean M θ score r) (kStar : Fin K)
    (regime : SamplingRegime) (T : ℕ) (h : EuclideanSpace ℝ (Fin p)) :
    (fun ω ↦ ⟪h, armCentralSeq M θ score kStar regime T kStar ω⟫)
      =ᵐ[banditPathMeasure M π hθ T]
      fun ω ↦ ⟪optArmMaskedDir M θ score kStar h,
        armCentralSeq M θ score kStar regime T kStar ω⟫ := by
  have : IsProbabilityMeasure (banditPathMeasure M π hθ T) :=
    isProbabilityMeasure_banditPathMeasure M π hθ T
  have : IsProbabilityMeasure (armMeasure M kStar θ) :=
    isProbabilityMeasure_armMeasure M kStar hθ
  have hzero_arm (t : Fin T) (j : Fin p) (hJ0 : fisherInfoMatrix M θ score kStar j j = 0) :
      ∀ᵐ ω ∂banditPathMeasure M π hθ T,
        (if pathArm t ω = kStar then (1 : ℝ) else 0) * |score kStar (pathReward t ω) j| = 0 := by
    have habs_meas : Measurable fun z : ℝ ↦ |score kStar z j| :=
      continuous_abs.measurable.comp
        (((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 (Fin p → ℝ))).comp
          (hDQM kStar).1)
    have hcoord_lp : MemLp (fun z ↦ score kStar z j) 2 (armMeasure M kStar θ) :=
      (show (fun z ↦ score kStar z j) = ⇑(innerSL ℝ (EuclideanSpace.single j 1)) ∘ score kStar by
        ext z; simp [EuclideanSpace.inner_single_left]) ▸
        (innerSL ℝ (EuclideanSpace.single j 1)).comp_memLp' (hDQM kStar).2.2.1
    have habs_int : Integrable (fun z ↦ |score kStar z j|) (armMeasure M kStar θ) :=
      (hcoord_lp.integrable one_le_two).abs
    have hint_path : Integrable (fun ω : Fin T → Fin K × ℝ ↦
        (if pathArm t ω = kStar then (1 : ℝ) else 0) * |score kStar (pathReward t ω) j|)
        (banditPathMeasure M π hθ T) :=
      integrable_indicator_pathArm_mul_pathReward M π hθ t kStar habs_meas habs_int
    have hpull := condExp_indicator_pathArm_mul_pathReward_of_arm_ae_eq M π hθ t kStar
      habs_meas habs_int
    have hzero_int : ∫ z, |score kStar z j| ∂(armMeasure M kStar θ) = 0 := by
      have hae := ae_score_coord_eq_zero_of_fisherInfoMatrix_diag_eq_zero M hDQM kStar j hJ0
      exact integral_eq_zero_of_ae (hae.mono fun z hz ↦ by simp [hz])
    have hint_zero : ∫ ω, (if pathArm t ω = kStar then (1 : ℝ) else 0) *
        |score kStar (pathReward t ω) j| ∂(banditPathMeasure M π hθ T) = 0 := by
      calc ∫ ω, (if pathArm t ω = kStar then (1 : ℝ) else 0) *
              |score kStar (pathReward t ω) j| ∂(banditPathMeasure M π hθ T)
          = ∫ ω, ((banditPathMeasure M π hθ T)[fun ω' ↦
              (if pathArm t ω' = kStar then (1 : ℝ) else 0) * |score kStar (pathReward t ω') j| |
              pathPreFiltration K T t]) ω ∂(banditPathMeasure M π hθ T) :=
            (integral_condExp (pathPreFiltration_le t)).symm
        _ = ∫ ω, (if pathArm t ω = kStar then (1 : ℝ) else 0) *
              ∫ z, |score kStar z j| ∂(armMeasure M kStar θ) ∂(banditPathMeasure M π hθ T) :=
            integral_congr_ae hpull
        _ = 0 := by simp [hzero_int]
    rw [integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun _ ↦ mul_nonneg (by split_ifs <;> norm_num) (abs_nonneg _)) hint_path]
      at hint_zero
    exact hint_zero
  have hall : ∀ q : Fin T × Fin p, ∀ᵐ ω ∂banditPathMeasure M π hθ T,
      fisherInfoMatrix M θ score kStar q.2 q.2 = 0 →
        (if pathArm q.1 ω = kStar then (1 : ℝ) else 0) * |score kStar (pathReward q.1 ω) q.2| = 0 :=
    fun q ↦ by
      by_cases hJ0 : fisherInfoMatrix M θ score kStar q.2 q.2 = 0
      · exact (hzero_arm q.1 q.2 hJ0).mono fun _ hω _ ↦ hω
      · exact .of_forall fun _ hne ↦ absurd hne hJ0
  filter_upwards [eventually_all.mpr hall] with ω hω
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, optArmMaskedDir,
    armCentralSeq_def, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hJ0 : fisherInfoMatrix M θ score kStar j j = 0
  · rw [ite_eq_left hJ0, mul_zero]
    have hsum0 : ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ pathArm t ω = kStar),
        score kStar (pathReward t ω) j = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hk : pathArm t ω = kStar := (Finset.mem_filter.mp ht).2
      have h0 := hω (t, j) hJ0
      simp only [hk, ↓reduceIte, one_mul, abs_eq_zero] at h0
      exact h0
    simp [hsum0]
  · rw [ite_eq_right hJ0]

private lemma inner_armQuadVar_optArm_masked {K p : ℕ} (M : ArmParamModel K p)
    {θ : EuclideanSpace ℝ (Fin p)} {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    {r : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hDQM : IsDifferentiableInQuadraticMean M θ score r) (kStar : Fin K)
    (regime : SamplingRegime) (T : ℕ) (h : EuclideanSpace ℝ (Fin p))
    (ω : Fin T → Fin K × ℝ) :
    ⟪h, (armQuadVar M θ score kStar regime T kStar ω).toEuclideanLin h⟫ =
      ⟪optArmMaskedDir M θ score kStar h,
        (armQuadVar M θ score kStar regime T kStar ω).toEuclideanLin
          (optArmMaskedDir M θ score kStar h)⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, armQuadVar_def, Matrix.smul_apply,
    smul_eq_mul, optArmMaskedDir, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hl : fisherInfoMatrix M θ score kStar l l = 0
  · have hJlm :=
      fisherInfoMatrix_eq_zero_of_diag_eq_zero M hDQM kStar (l := l) (m := m) (Or.inl hl)
    rw [hJlm, ite_eq_left hl]; ring
  · by_cases hm : fisherInfoMatrix M θ score kStar m m = 0
    · have hJlm :=
        fisherInfoMatrix_eq_zero_of_diag_eq_zero M hDQM kStar (l := l) (m := m) (Or.inr hm)
      rw [hJlm, ite_eq_left hm]; ring
    · rw [ite_eq_right hl, ite_eq_right hm]

/-- **Optimal-arm quadratic expansion (display (628))**:
under Assumptions 1–2 (including Assumption 1(b), `HasZeroScoreInvariance`),
$$\Lambda^{(T)}_{\theta, k^*}(a_{k^*, T} \mathbf{R}_T^{-1} h) =
h^\top \boldsymbol{\Delta}_{k^*, T} - \frac{1}{2} h^\top \boldsymbol{\mathcal{Q}}_{k^*, T} h +
o_{\mathrm{P}}(1)$$
under $\mathrm{P}^{(T)}_{\theta, 0}$. -/
theorem tendsto_measureReal_armLogLikRatio_optArm_sub_quad {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ)
    {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    {r : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hDQM : IsDifferentiableInQuadraticMean M θ score r)
    (hInv : HasZeroScoreInvariance M θ score) (kStar : Fin K)
    {regime : SamplingRegime} {C : Fin K → ℝ}
    (hS : IsValidSamplingScheme M π hθ kStar regime C)
    (h : EuclideanSpace ℝ (Fin p)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun T : ℕ ↦ (banditPathMeasure M π hθ T).real {ω | η ≤
      |armLogLikRatio M θ kStar regime T kStar
          (armRate kStar regime kStar T • invRateVec M θ score kStar regime T h) ω -
        (⟪h, armCentralSeq M θ score kStar regime T kStar ω⟫ -
          (1 / 2 : ℝ) * ⟪h, (armQuadVar M θ score kStar regime T kStar ω).toEuclideanLin h⟫)|})
      atTop (𝓝 0) := by
  let htilde := optArmMaskedDir M θ score kStar h
  have hprop1 := tendsto_measureReal_armLogLikRatio_sub_quad M π hθ hDQM kStar hS kStar
    (u := fun _ ↦ htilde) ⟨‖htilde‖, fun _ ↦ le_rfl⟩ hη
  refine hprop1.congr' ?_
  filter_upwards [eventually_ge_atTop 3,
    armLogLikRatio_optArm_invRateVec_eq_masked M hθ hDQM hInv kStar regime h] with T hT hllr
  refine measureReal_congr ?_
  filter_upwards [inner_armCentralSeq_optArm_masked_ae M π hθ hDQM kStar regime T h] with ω hcs
  rw [hllr, armRate_smul_invRateVec_optArm_masked M θ score kStar regime hT h, hcs,
    inner_armQuadVar_optArm_masked M hDQM kStar regime T h ω]

end ZeroScoreOptArm

/-! ### 3. Main Bandit LAN Theorem (Proposition 2, Equation (6)) and `ProbabilityTheory.HasLAN` -/

section MainLANTheorem

private noncomputable def suboptLimitDir {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime)
    (h : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  match regime with
  | .linear => h
  | .logarithmic =>
    WithLp.toLp 2 fun j : Fin p ↦ if fisherInfoMatrix M θ score kStar j j = 0 then h j else 0

private lemma tendsto_armRate_smul_invRateVec_subopt {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) {k : Fin K} (hk : k ≠ kStar)
    (h : EuclideanSpace ℝ (Fin p)) :
    Tendsto (fun T : ℕ ↦
        armRate kStar regime k T • invRateVec M θ score kStar regime T h)
      atTop (𝓝 (suboptLimitDir M θ score kStar regime h)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun T : ℕ ↦
      ‖armRate kStar regime k T • invRateVec M θ score kStar regime T h -
        suboptLimitDir M θ score kStar regime h‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin p)))]
    refine tendsto_finset_sum' Finset.univ fun j _ ↦ ?_
    have hcoord : Tendsto (fun T : ℕ ↦
        (armRate kStar regime k T • invRateVec M θ score kStar regime T h) j)
        atTop (𝓝 (suboptLimitDir M θ score kStar regime h j)) := by
      simp only [PiLp.smul_apply, smul_eq_mul, invRateVec_def, armRate_def, ite_eq_right hk,
        coordRate_def, suboptLimitDir]
      cases regime with
      | linear =>
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 3] with T hT
        have hsqrt_ne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        split_ifs <;> simp [rateScale_def, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne]
      | logarithmic =>
        dsimp only
        by_cases hJpos : 0 < fisherInfoMatrix M θ score kStar j j
        · have hJne : fisherInfoMatrix M θ score kStar j j ≠ 0 := hJpos.ne'
          simp only [hJpos, ↓reduceIte, hJne]
          have hlog_div : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) / (T : ℝ)) atTop (𝓝 0) := by
            have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
            have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by simpa using h1
            exact h2.comp tendsto_natCast_atTop_atTop
          have hsqrt_lim :
              Tendsto (fun T : ℕ ↦ Real.sqrt (Real.log (T : ℝ) / (T : ℝ))) atTop (𝓝 0) := by
            have h := (Real.continuous_sqrt.tendsto 0).comp hlog_div
            rwa [Real.sqrt_zero] at h
          have hmul0 :
              Tendsto (fun T : ℕ ↦ Real.sqrt (Real.log (T : ℝ) / (T : ℝ)) * h j) atTop (𝓝 0) := by
            simpa only [zero_mul] using hsqrt_lim.mul_const (h j)
          refine hmul0.congr' ?_
          filter_upwards [eventually_ge_atTop 3] with T hT
          have hlog_nn : 0 ≤ Real.log (T : ℝ) := (rateScale_pos .logarithmic hT).le
          rw [rateScale_def, Real.sqrt_div hlog_nn, div_eq_mul_inv, mul_assoc]
        · have hJ0 : fisherInfoMatrix M θ score kStar j j = 0 :=
            le_antisymm (not_lt.mp hJpos) (fisherInfoMatrix_diag_nonneg M θ score kStar j)
          simp only [↓reduceIte, hJ0, lt_self_iff_false]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop 3] with T hT
          have hs_ne : Real.sqrt (rateScale .logarithmic T) ≠ 0 :=
            (Real.sqrt_pos.mpr (rateScale_pos .logarithmic hT)).ne'
          rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
    have hdiff : Tendsto (fun T : ℕ ↦
        (armRate kStar regime k T • invRateVec M θ score kStar regime T h -
          suboptLimitDir M θ score kStar regime h) j) atTop (𝓝 0) := by
      simpa using hcoord.sub_const (suboptLimitDir M θ score kStar regime h j)
    simpa only [zero_pow two_ne_zero] using hdiff.pow 2
  have hsqrt : Tendsto (fun T : ℕ ↦
      Real.sqrt (‖armRate kStar regime k T • invRateVec M θ score kStar regime T h -
        suboptLimitDir M θ score kStar regime h‖ ^ 2))
      atTop (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hsq
  have hnorm_eq : (fun T : ℕ ↦
      Real.sqrt (‖armRate kStar regime k T • invRateVec M θ score kStar regime T h -
        suboptLimitDir M θ score kStar regime h‖ ^ 2)) =
      fun T : ℕ ↦ ‖armRate kStar regime k T • invRateVec M θ score kStar regime T h -
        suboptLimitDir M θ score kStar regime h‖ := by
    ext T; exact Real.sqrt_sq (norm_nonneg _)
  rwa [hnorm_eq, Real.sqrt_zero] at hsqrt

private lemma norm_armRate_smul_invRateVec_subopt_le {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) {k : Fin K} (hk : k ≠ kStar)
    {T : ℕ} (hT : 3 ≤ T) (h : EuclideanSpace ℝ (Fin p)) :
    ‖armRate kStar regime k T • invRateVec M θ score kStar regime T h‖ ≤ ‖h‖ := by
  have hsq : ‖armRate kStar regime k T • invRateVec M θ score kStar regime T h‖ ^ 2 ≤ ‖h‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, PiLp.smul_apply, smul_eq_mul, invRateVec_def,
      armRate_def, ite_eq_right hk, coordRate_def, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hr_pos : 0 < Real.sqrt (rateScale regime T) :=
      Real.sqrt_pos.mpr (rateScale_pos regime hT)
    have ht_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hcoeff_le : (Real.sqrt (rateScale regime T) *
        (if 0 < fisherInfoMatrix M θ score kStar j j then Real.sqrt (T : ℝ)
          else Real.sqrt (rateScale regime T))⁻¹) ^ 2 ≤ 1 := by
      split_ifs
      · rw [mul_pow, inv_pow, Real.sq_sqrt (rateScale_pos regime hT).le,
          Real.sq_sqrt (by positivity), ← div_eq_mul_inv, div_le_one (by positivity)]
        cases regime with
        | linear => exact le_rfl
        | logarithmic => exact Real.log_le_self (by positivity)
      · rw [mul_inv_cancel₀ hr_pos.ne', one_pow]
    calc (Real.sqrt (rateScale regime T) *
            ((if 0 < fisherInfoMatrix M θ score kStar j j then Real.sqrt (T : ℝ)
              else Real.sqrt (rateScale regime T))⁻¹ * h j)) ^ 2
        = (Real.sqrt (rateScale regime T) *
            (if 0 < fisherInfoMatrix M θ score kStar j j then Real.sqrt (T : ℝ)
              else Real.sqrt (rateScale regime T))⁻¹) ^ 2 * h j ^ 2 := by ring
      _ ≤ 1 * h j ^ 2 := mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)
      _ = h j ^ 2 := one_mul _
  nlinarith [norm_nonneg (armRate kStar regime k T • invRateVec M θ score kStar regime T h),
    norm_nonneg h]

private lemma sum_inner_centralSeq_eq_inner_totalCentralSeq {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) (T : ℕ)
    (h : EuclideanSpace ℝ (Fin p)) (ω : Fin T → Fin K × ℝ) :
    ⟪h, armCentralSeq M θ score kStar regime T kStar ω⟫ +
      ∑ k ∈ Finset.univ.erase kStar,
        ⟪suboptLimitDir M θ score kStar regime h,
          armCentralSeq M θ score kStar regime T k ω⟫ =
      ⟪h, totalCentralSeq M θ score kStar regime T ω⟫ := by
  cases regime with
  | linear =>
    rw [totalCentralSeq_def]
    dsimp only [suboptLimitDir]
    rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kStar)]
  | logarithmic =>
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, suboptLimitDir,
      totalCentralSeq_def]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hJ0 : fisherInfoMatrix M θ score kStar j j = 0
    · rw [ite_eq_left hJ0, ite_eq_left hJ0, add_mul, Finset.sum_mul]
    · rw [ite_eq_right hJ0, ite_eq_right hJ0]; simp

private lemma sum_inner_fisherInfo_eq_inner_limitFisherInfoMatrix {K p : ℕ} (M : ArmParamModel K p)
    {π : BanditPolicy K} {θ : EuclideanSpace ℝ (Fin p)} {hθ : θ ∈ M.Θ}
    (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)) (kStar : Fin K)
    {regime : SamplingRegime} {C : Fin K → ℝ}
    (hS : IsValidSamplingScheme M π hθ kStar regime C)
    (h : EuclideanSpace ℝ (Fin p)) :
    ⟪h, (C kStar • fisherInfoMatrix M θ score kStar).toEuclideanLin h⟫ +
      ∑ k ∈ Finset.univ.erase kStar,
        ⟪suboptLimitDir M θ score kStar regime h,
          (C k • fisherInfoMatrix M θ score k).toEuclideanLin
            (suboptLimitDir M θ score kStar regime h)⟫ =
      ⟪h, (limitFisherInfoMatrix M θ score kStar regime C).toEuclideanLin h⟫ := by
  cases regime with
  | linear =>
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, suboptLimitDir, limitFisherInfoMatrix_def,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∑ k ∈ Finset.univ.erase kStar, ∑ l : Fin p, ∑ m : Fin p,
        C k * fisherInfoMatrix M θ score k l m * h m * h l =
        ∑ l : Fin p, ∑ m : Fin p, ∑ k ∈ Finset.univ.erase kStar,
          C k * fisherInfoMatrix M θ score k l m * h m * h l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsym : fisherInfoMatrix M θ score kStar m l = fisherInfoMatrix M θ score kStar l m := by
      simpa using congrFun (congrFun (isHermitian_fisherInfoMatrix M θ score kStar) l) m
    rw [hsym]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i : Fin K ↦ C i * fisherInfoMatrix M θ score i l m * h.ofLp m * h.ofLp l)
      (Finset.mem_univ kStar)
    linarith
  | logarithmic =>
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, suboptLimitDir, limitFisherInfoMatrix_def,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∑ k ∈ Finset.univ.erase kStar, ∑ l : Fin p, ∑ m : Fin p,
        (C k * fisherInfoMatrix M θ score k l m *
          (if fisherInfoMatrix M θ score kStar m m = 0 then h m else 0)) *
          (if fisherInfoMatrix M θ score kStar l l = 0 then h l else 0) =
        ∑ l : Fin p, ∑ m : Fin p, ∑ k ∈ Finset.univ.erase kStar,
          (C k * fisherInfoMatrix M θ score k l m *
            (if fisherInfoMatrix M θ score kStar m m = 0 then h m else 0)) *
            (if fisherInfoMatrix M θ score kStar l l = 0 then h l else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsym : fisherInfoMatrix M θ score kStar m l = fisherInfoMatrix M θ score kStar l m := by
      simpa using congrFun (congrFun (isHermitian_fisherInfoMatrix M θ score kStar) l) m
    rw [hsym]
    by_cases hl : fisherInfoMatrix M θ score kStar l l = 0 <;>
      by_cases hm : fisherInfoMatrix M θ score kStar m m = 0
    · simp only [hl, hm, ↓reduceIte, hS.1, one_mul, mul_one]
      have hsum :
          (∑ k ∈ Finset.univ.erase kStar, C k * fisherInfoMatrix M θ score k l m) *
            h.ofLp m * h.ofLp l =
          ∑ k ∈ Finset.univ.erase kStar,
            C k * fisherInfoMatrix M θ score k l m * h.ofLp m * h.ofLp l := by
        simp only [Finset.sum_mul]
      linarith
    · simp only [hl, hm, ↓reduceIte, hS.1, mul_zero, zero_mul, one_mul, Finset.sum_const_zero,
        add_zero]
      ring
    · simp only [hl, hm, ↓reduceIte, hS.1, mul_zero, zero_mul, one_mul, Finset.sum_const_zero,
        add_zero]
      ring
    · simp only [hl, hm, ↓reduceIte, hS.1, mul_zero, zero_mul, one_mul, Finset.sum_const_zero,
        add_zero]
      ring

private lemma tendsto_measureReal_quadVar_inner_sub {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ)
    (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)) (kStar : Fin K)
    {regime : SamplingRegime} {C : Fin K → ℝ}
    (hS : IsValidSamplingScheme M π hθ kStar regime C) (k : Fin K)
    {u : ℕ → EuclideanSpace ℝ (Fin p)} {u₀ : EuclideanSpace ℝ (Fin p)}
    (hu : Tendsto u atTop (𝓝 u₀)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun T : ℕ ↦ (banditPathMeasure M π hθ T).real {ω | η ≤
      |⟪u T, (armQuadVar M θ score kStar regime T k ω).toEuclideanLin (u T)⟫ -
        ⟪u₀, (C k • fisherInfoMatrix M θ score k).toEuclideanLin u₀⟫|})
      atTop (𝓝 0) := by
  have hu_coord (j : Fin p) : Tendsto (fun T : ℕ ↦ u T j) atTop (𝓝 (u₀ j)) := by
    have hnorm : Tendsto (fun T : ℕ ↦ ‖u T - u₀‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using hu.sub_const u₀)
    have hdiff : Tendsto (fun T : ℕ ↦ u T j - u₀ j) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun T ↦ PiLp.norm_apply_le (u T - u₀) j) hnorm
    simpa using hdiff.add_const (u₀ j)
  have hterm (q : Fin p × Fin p) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun T : ℕ ↦ (banditPathMeasure M π hθ T).real {ω | ε ≤
        |u T q.1 * u T q.2 * armQuadVar M θ score kStar regime T k ω q.1 q.2 -
          u₀ q.1 * u₀ q.2 * (C k * fisherInfoMatrix M θ score k q.1 q.2)|})
        atTop (𝓝 0) := by
    let B_u : ℝ := |u₀ q.1 * u₀ q.2| + 1
    have hB_pos : 0 < B_u := by positivity
    have hprod_lim : Tendsto (fun T : ℕ ↦ u T q.1 * u T q.2) atTop (𝓝 (u₀ q.1 * u₀ q.2)) :=
      (hu_coord q.1).mul (hu_coord q.2)
    have hprod_bdd : ∀ᶠ T in atTop, |u T q.1 * u T q.2| ≤ B_u := by
      filter_upwards [hprod_lim.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with T hT
      rw [Real.dist_eq] at hT
      linarith [abs_sub_abs_le_abs_sub (u T q.1 * u T q.2) (u₀ q.1 * u₀ q.2)]
    let J_0 : ℝ := |C k * fisherInfoMatrix M θ score k q.1 q.2| + 1
    have hJ_pos : 0 < J_0 := by positivity
    have hdiff_lim : Tendsto (fun T : ℕ ↦
        |(u T q.1 * u T q.2 - u₀ q.1 * u₀ q.2) * (C k * fisherInfoMatrix M θ score k q.1 q.2)|)
        atTop (𝓝 0) := by
      have hnorm0 : Tendsto (fun T : ℕ ↦ |u T q.1 * u T q.2 - u₀ q.1 * u₀ q.2|) atTop (𝓝 0) := by
        have h := tendsto_zero_iff_norm_tendsto_zero.mp
          (by simpa using hprod_lim.sub_const (u₀ q.1 * u₀ q.2))
        simpa only [Real.norm_eq_abs] using h
      simpa only [abs_mul, zero_mul] using
        hnorm0.mul_const |C k * fisherInfoMatrix M θ score k q.1 q.2|
    rw [Metric.tendsto_nhds]
    intro ζ hζ
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hQ_ev := (tendsto_measureReal_armQuadVar_entrywise M π hθ score kStar hS k q.1 q.2
      (div_pos (half_pos hε) hB_pos)).eventually (gt_mem_nhds hζ)
    filter_upwards [hprod_bdd, hdiff_lim.eventually (gt_mem_nhds (half_pos hε)), hQ_ev]
      with T hBu hdiff hQ
    refine lt_of_le_of_lt (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)) hQ
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt
    push Not at hlt
    have hid : u T q.1 * u T q.2 * armQuadVar M θ score kStar regime T k ω q.1 q.2 -
        u₀ q.1 * u₀ q.2 * (C k * fisherInfoMatrix M θ score k q.1 q.2) =
        (u T q.1 * u T q.2) *
          (armQuadVar M θ score kStar regime T k ω q.1 q.2 -
            C k * fisherInfoMatrix M θ score k q.1 q.2) +
        (u T q.1 * u T q.2 - u₀ q.1 * u₀ q.2) *
          (C k * fisherInfoMatrix M θ score k q.1 q.2) := by ring
    have h1_lt :
        |(u T q.1 * u T q.2) *
          (armQuadVar M θ score kStar regime T k ω q.1 q.2 -
            C k * fisherInfoMatrix M θ score k q.1 q.2)| < ε / 2 := by
      rw [abs_mul]
      calc |u T q.1 * u T q.2| * |armQuadVar M θ score kStar regime T k ω q.1 q.2 -
              C k * fisherInfoMatrix M θ score k q.1 q.2|
          ≤ B_u * |armQuadVar M θ score kStar regime T k ω q.1 q.2 -
              C k * fisherInfoMatrix M θ score k q.1 q.2| :=
            mul_le_mul_of_nonneg_right hBu (abs_nonneg _)
        _ < B_u * ((ε / 2) / B_u) := mul_lt_mul_of_pos_left hlt hB_pos
        _ = ε / 2 := mul_div_cancel₀ _ hB_pos.ne'
    have htri := lt_of_le_of_lt (hid ▸ abs_add_le _ _) (add_lt_add h1_lt hdiff)
    linarith
  refine (tendsto_measureReal_finset_sum_zero (Finset.univ : Finset (Fin p × Fin p))
    (fun q _ ε hε ↦ hterm q ε hε) η hη).congr fun T ↦ measureReal_congr (.of_forall fun ω ↦ ?_)
  simp only [Set.mem_ofPred_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
    smul_eq_mul, Fintype.sum_prod_type, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine iff_of_eq (congrArg (fun x ↦ η ≤ |x|) ?_)
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- **Proposition 2, Equation (6) (`\label{prop:LAN}`, `\label{eqn:LAN}`)**:
under Assumptions 1–2 (`IsDifferentiableInQuadraticMean`, `HasZeroScoreInvariance`, and
`IsValidSamplingScheme`), for every local direction $h \in \mathbb{R}^p$,
$$\log\left(\left(\frac{\mathrm{d}\mathrm{P}^{(T)}_{\theta, h}}
{\mathrm{d}\mathrm{P}^{(T)}_{\theta, 0}}\right).\mathrm{toReal}\right)
= h^\top \boldsymbol{\Delta}_T - \frac{1}{2} h^\top \boldsymbol{\mathcal{J}} h +
o_{\mathrm{P}}(1)$$
under $\mathrm{P}^{(T)}_{\theta, 0}$. -/
theorem tendsto_measureReal_log_rnDeriv_sub_quad {K p : ℕ} (M : ArmParamModel K p)
    [DecidablePred (· ∈ M.Θ)]
    (π : BanditPolicy K) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ)
    {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    {r : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hDQM : IsDifferentiableInQuadraticMean M θ score r)
    (hInv : HasZeroScoreInvariance M θ score) (kStar : Fin K)
    {regime : SamplingRegime} {C : Fin K → ℝ}
    (hS : IsValidSamplingScheme M π hθ kStar regime C)
    (h : EuclideanSpace ℝ (Fin p))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun T : ℕ ↦ (banditPathMeasure M π hθ T).real {ω | η ≤
      |(if hϑ : θ + invRateVec M θ score kStar regime T h ∈ M.Θ then
          Real.log (((banditPathMeasure M π hϑ T).rnDeriv
            (banditPathMeasure M π hθ T) ω).toReal)
        else 0) -
        (⟪h, totalCentralSeq M θ score kStar regime T ω⟫ -
          (1 / 2 : ℝ) * ⟪h, (limitFisherInfoMatrix M θ score kStar regime C).toEuclideanLin h⟫)|})
      atTop (𝓝 0) := by
  classical
  have : ∀ T : ℕ, IsProbabilityMeasure (banditPathMeasure M π hθ T) :=
    fun T ↦ isProbabilityMeasure_banditPathMeasure M π hθ T
  have hθh := eventually_add_invRateVec_mem M hθ score kStar regime h
  let T₀ : ℕ := Classical.choose (Filter.eventually_atTop.mp hθh)
  have hT₀ : ∀ T : ℕ, T₀ ≤ T → θ + invRateVec M θ score kStar regime T h ∈ M.Θ :=
    Classical.choose_spec (Filter.eventually_atTop.mp hθh)
  have hopt_rem : ∀ ε > 0, Tendsto (fun T : ℕ ↦ (banditPathMeasure M π hθ T).real {ω | ε ≤
      |(armLogLikRatio M θ kStar regime T kStar
          (armRate kStar regime kStar T • invRateVec M θ score kStar regime T h) ω) -
        (⟪h, armCentralSeq M θ score kStar regime T kStar ω⟫ -
          (1 / 2 : ℝ) *
            ⟪h, (C kStar • fisherInfoMatrix M θ score kStar).toEuclideanLin h⟫)|})
      atTop (𝓝 0) := by
    intro ε hε
    have h1 := tendsto_measureReal_armLogLikRatio_optArm_sub_quad M π hθ hDQM hInv kStar hS h
      (half_pos hε)
    have h2 := tendsto_measureReal_quadVar_inner_sub M π hθ score kStar hS kStar
      (u := fun _ ↦ h) tendsto_const_nhds (mul_pos two_pos (half_pos hε))
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_)
      (by simpa only [add_zero] using h1.add h2)
    have : IsProbabilityMeasure (banditPathMeasure M π hθ T) := this T
    refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra hnot
    push Not at hnot
    have halg : armLogLikRatio M θ kStar regime T kStar
          (armRate kStar regime kStar T • invRateVec M θ score kStar regime T h) ω -
        (⟪h, armCentralSeq M θ score kStar regime T kStar ω⟫ -
          (1 / 2 : ℝ) * ⟪h, (C kStar • fisherInfoMatrix M θ score kStar).toEuclideanLin h⟫) =
        (armLogLikRatio M θ kStar regime T kStar
            (armRate kStar regime kStar T • invRateVec M θ score kStar regime T h) ω -
          (⟪h, armCentralSeq M θ score kStar regime T kStar ω⟫ -
            (1 / 2 : ℝ) *
              ⟪h, (armQuadVar M θ score kStar regime T kStar ω).toEuclideanLin h⟫)) -
        (1 / 2 : ℝ) *
          (⟪h, (armQuadVar M θ score kStar regime T kStar ω).toEuclideanLin h⟫ -
            ⟪h, (C kStar • fisherInfoMatrix M θ score kStar).toEuclideanLin h⟫) := by ring
    have htri1 : |armLogLikRatio M θ kStar regime T kStar
          (armRate kStar regime kStar T • invRateVec M θ score kStar regime T h) ω -
        (⟪h, armCentralSeq M θ score kStar regime T kStar ω⟫ -
          (1 / 2 : ℝ) * ⟪h, (C kStar • fisherInfoMatrix M θ score kStar).toEuclideanLin h⟫)| ≤
        |armLogLikRatio M θ kStar regime T kStar
            (armRate kStar regime kStar T • invRateVec M θ score kStar regime T h) ω -
          (⟪h, armCentralSeq M θ score kStar regime T kStar ω⟫ -
            (1 / 2 : ℝ) *
              ⟪h, (armQuadVar M θ score kStar regime T kStar ω).toEuclideanLin h⟫)| +
        |(1 / 2 : ℝ) *
          (⟪h, (armQuadVar M θ score kStar regime T kStar ω).toEuclideanLin h⟫ -
            ⟪h, (C kStar • fisherInfoMatrix M θ score kStar).toEuclideanLin h⟫)| :=
      halg ▸ abs_sub _ _
    have htri2 : |(1 / 2 : ℝ) *
          (⟪h, (armQuadVar M θ score kStar regime T kStar ω).toEuclideanLin h⟫ -
            ⟪h, (C kStar • fisherInfoMatrix M θ score kStar).toEuclideanLin h⟫)| < ε / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
      linarith [hnot.2]
    linarith [hnot.1, htri1, htri2]
  have hsub_rem (k : Fin K) (hk : k ≠ kStar) : ∀ ε > 0,
      Tendsto (fun T : ℕ ↦ (banditPathMeasure M π hθ T).real {ω | ε ≤
        |armLogLikRatio M θ kStar regime T k
            (armRate kStar regime k T • invRateVec M θ score kStar regime T h) ω -
          (⟪suboptLimitDir M θ score kStar regime h,
              armCentralSeq M θ score kStar regime T k ω⟫ -
            (1 / 2 : ℝ) * ⟪suboptLimitDir M θ score kStar regime h,
              (C k • fisherInfoMatrix M θ score k).toEuclideanLin
                (suboptLimitDir M θ score kStar regime h)⟫)|})
        atTop (𝓝 0) := by
    intro ε hε
    let u₀ := suboptLimitDir M θ score kStar regime h
    let u : ℕ → EuclideanSpace ℝ (Fin p) := fun T ↦
      if 3 ≤ T then armRate kStar regime k T • invRateVec M θ score kStar regime T h else 0
    have hu_lim : Tendsto u atTop (𝓝 u₀) :=
      (tendsto_armRate_smul_invRateVec_subopt M θ score kStar regime hk h).congr'
        (by filter_upwards [eventually_ge_atTop 3] with T hT; simp [u, hT])
    have hu_bdd : ∀ T : ℕ, ‖u T‖ ≤ ‖h‖ := fun T ↦ by
      dsimp only [u]
      split_ifs with hT
      · exact norm_armRate_smul_invRateVec_subopt_le M θ score kStar regime hk hT h
      · simp
    have h1 := tendsto_measureReal_armLogLikRatio_sub_quad M π hθ hDQM kStar hS k
      ⟨‖h‖, hu_bdd⟩ (div_pos hε three_pos)
    have h2 : Tendsto (fun T : ℕ ↦ (banditPathMeasure M π hθ T).real {ω | ε / 3 ≤
        |⟪u T - u₀, armCentralSeq M θ score kStar regime T k ω⟫|}) atTop (𝓝 0) := by
      have hcoord (j : Fin p) (δ : ℝ) (hδ : 0 < δ) :
          Tendsto (fun T : ℕ ↦ (banditPathMeasure M π hθ T).real {ω | δ ≤
            |(u T j - u₀ j) * armCentralSeq M θ score kStar regime T k ω j|}) atTop (𝓝 0) := by
        have hclt := tendstoInDistribution_jointCentralSeq M π hθ hDQM kStar hS
        have hproj_cont : Continuous (fun z : EuclideanSpace ℝ (Fin K × Fin p) ↦ z (k, j)) :=
          continuous_iff_continuousAt.mpr fun z ↦
            Metric.tendsto_nhds.mpr fun δ' hδ' ↦
              Metric.eventually_nhds_iff.mpr ⟨δ', hδ', fun y hy ↦ by
                rw [Real.dist_eq]
                exact (PiLp.norm_apply_le (y - z) (k, j)).trans_lt
                  (by simpa [dist_eq_norm] using hy)⟩
        have hproj : TendstoInDistribution
            (fun T ω ↦ armCentralSeq M θ score kStar regime T k ω j) atTop
            (fun z : EuclideanSpace ℝ (Fin K × Fin p) ↦ z (k, j))
            (fun T ↦ banditPathMeasure M π hθ T)
            (multivariateGaussian 0 (blockFisherInfoMatrix M θ score C)) :=
          hclt.continuous_comp hproj_cont
        have hc_lim : Tendsto (fun T : ℕ ↦ u T j - u₀ j) atTop (𝓝 0) := by
          have hnorm : Tendsto (fun T : ℕ ↦ ‖u T - u₀‖) atTop (𝓝 0) :=
            tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using hu_lim.sub_const u₀)
          rw [tendsto_zero_iff_norm_tendsto_zero]
          exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun T ↦ PiLp.norm_apply_le (u T - u₀) j) hnorm
        exact tendsto_measureReal_const_mul_zero_of_tendstoInDistribution hproj hc_lim hδ
      refine (tendsto_measureReal_finset_sum_zero (Finset.univ : Finset (Fin p))
        (fun j _ δ hδ ↦ hcoord j δ hδ) (ε / 3) (div_pos hε three_pos)).congr
        fun T ↦ measureReal_congr (.of_forall fun ω ↦ ?_)
      simp [Set.mem_ofPred_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    have h3 := tendsto_measureReal_quadVar_inner_sub M π hθ score kStar hS k hu_lim
      (mul_pos two_pos (div_pos hε three_pos))
    have hcomb : Tendsto (fun T : ℕ ↦ (banditPathMeasure M π hθ T).real {ω | ε ≤
        |armLogLikRatio M θ kStar regime T k (u T) ω -
          (⟪u₀, armCentralSeq M θ score kStar regime T k ω⟫ -
            (1 / 2 : ℝ) * ⟪u₀, (C k • fisherInfoMatrix M θ score k).toEuclideanLin u₀⟫)|})
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ ?_)
        (by simpa only [add_zero] using (h1.add h2).add h3)
      have : IsProbabilityMeasure (banditPathMeasure M π hθ T) := this T
      refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
      by_contra hnot
      push Not at hnot
      have hinner_diff : ⟪u T, armCentralSeq M θ score kStar regime T k ω⟫ -
          ⟪u₀, armCentralSeq M θ score kStar regime T k ω⟫ =
          ⟪u T - u₀, armCentralSeq M θ score kStar regime T k ω⟫ :=
        (inner_sub_left _ _ _).symm
      have halg : armLogLikRatio M θ kStar regime T k (u T) ω -
          (⟪u₀, armCentralSeq M θ score kStar regime T k ω⟫ -
            (1 / 2 : ℝ) * ⟪u₀, (C k • fisherInfoMatrix M θ score k).toEuclideanLin u₀⟫) =
          (armLogLikRatio M θ kStar regime T k (u T) ω -
            (⟪u T, armCentralSeq M θ score kStar regime T k ω⟫ -
              (1 / 2 : ℝ) *
                ⟪u T, (armQuadVar M θ score kStar regime T k ω).toEuclideanLin (u T)⟫)) +
          ⟪u T - u₀, armCentralSeq M θ score kStar regime T k ω⟫ -
          (1 / 2 : ℝ) *
            (⟪u T, (armQuadVar M θ score kStar regime T k ω).toEuclideanLin (u T)⟫ -
              ⟪u₀, (C k • fisherInfoMatrix M θ score k).toEuclideanLin u₀⟫) := by
        linarith [hinner_diff]
      have htri1 : |armLogLikRatio M θ kStar regime T k (u T) ω -
            (⟪u₀, armCentralSeq M θ score kStar regime T k ω⟫ -
              (1 / 2 : ℝ) * ⟪u₀, (C k • fisherInfoMatrix M θ score k).toEuclideanLin u₀⟫)| ≤
          |(armLogLikRatio M θ kStar regime T k (u T) ω -
              (⟪u T, armCentralSeq M θ score kStar regime T k ω⟫ -
                (1 / 2 : ℝ) *
                  ⟪u T, (armQuadVar M θ score kStar regime T k ω).toEuclideanLin (u T)⟫)) +
            ⟪u T - u₀, armCentralSeq M θ score kStar regime T k ω⟫| +
          |(1 / 2 : ℝ) *
            (⟪u T, (armQuadVar M θ score kStar regime T k ω).toEuclideanLin (u T)⟫ -
              ⟪u₀, (C k • fisherInfoMatrix M θ score k).toEuclideanLin u₀⟫)| :=
        halg ▸ abs_sub _ _
      have htri2 := add_le_add_right (abs_add_le
        (armLogLikRatio M θ kStar regime T k (u T) ω -
          (⟪u T, armCentralSeq M θ score kStar regime T k ω⟫ -
            (1 / 2 : ℝ) *
              ⟪u T, (armQuadVar M θ score kStar regime T k ω).toEuclideanLin (u T)⟫))
        ⟪u T - u₀, armCentralSeq M θ score kStar regime T k ω⟫)
        |(1 / 2 : ℝ) *
          (⟪u T, (armQuadVar M θ score kStar regime T k ω).toEuclideanLin (u T)⟫ -
            ⟪u₀, (C k • fisherInfoMatrix M θ score k).toEuclideanLin u₀⟫)|
      have h3' :
          |(1 / 2 : ℝ) *
            (⟪u T, (armQuadVar M θ score kStar regime T k ω).toEuclideanLin (u T)⟫ -
              ⟪u₀, (C k • fisherInfoMatrix M θ score k).toEuclideanLin u₀⟫)| < ε / 3 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
        linarith [hnot.2]
      linarith [hnot.1.1, hnot.1.2, htri1, htri2, h3']
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with T hT
    dsimp only [u₀]
    simp only [u, hT, ↓reduceIte]
  have hsum_sub := tendsto_measureReal_finset_sum_zero (Finset.univ.erase kStar)
    (fun k hk ↦ hsub_rem k (Finset.mem_erase.mp hk).1) (η / 2) (half_pos hη)
  have htot := (hopt_rem (η / 2) (half_pos hη)).add hsum_sub
  rw [add_zero] at htot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htot
    (.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (max T₀ 3)] with T hT
  have : IsProbabilityMeasure (banditPathMeasure M π hθ T) := this T
  have hT_ge : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hT
  have hdecomp := log_rnDeriv_banditPathMeasure_eq_sum_armLogLikRatio M π hθ score kStar regime
    hT3 h (hT₀ T hT_ge)
  have hmeas_eq : (banditPathMeasure M π hθ T).real {ω | η ≤
      |(if hϑ : θ + invRateVec M θ score kStar regime T h ∈ M.Θ then
          Real.log (((banditPathMeasure M π hϑ T).rnDeriv
            (banditPathMeasure M π hθ T) ω).toReal)
        else 0) -
        (⟪h, totalCentralSeq M θ score kStar regime T ω⟫ -
          (1 / 2 : ℝ) *
            ⟪h, (limitFisherInfoMatrix M θ score kStar regime C).toEuclideanLin h⟫)|} =
      (banditPathMeasure M π hθ T).real {ω | η ≤
        |(armLogLikRatio M θ kStar regime T kStar
            (armRate kStar regime kStar T • invRateVec M θ score kStar regime T h) ω -
          (⟪h, armCentralSeq M θ score kStar regime T kStar ω⟫ -
            (1 / 2 : ℝ) *
              ⟪h, (C kStar • fisherInfoMatrix M θ score kStar).toEuclideanLin h⟫)) +
          ∑ k ∈ Finset.univ.erase kStar,
            (armLogLikRatio M θ kStar regime T k
                (armRate kStar regime k T • invRateVec M θ score kStar regime T h) ω -
              (⟪suboptLimitDir M θ score kStar regime h,
                  armCentralSeq M θ score kStar regime T k ω⟫ -
                (1 / 2 : ℝ) * ⟪suboptLimitDir M θ score kStar regime h,
                  (C k • fisherInfoMatrix M θ score k).toEuclideanLin
                    (suboptLimitDir M θ score kStar regime h)⟫))|} := by
    refine measureReal_congr ?_
    filter_upwards [hdecomp] with ω hω
    rw [dite_eq_left (hT₀ T hT_ge), hω,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kStar),
      ← sum_inner_centralSeq_eq_inner_totalCentralSeq M θ score kStar regime T h ω,
      ← sum_inner_fisherInfo_eq_inner_limitFisherInfoMatrix M score kStar hS h]
    refine iff_of_eq (congrArg (fun x ↦ η ≤ |x|) ?_)
    simp_rw [sub_sub_eq_add_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hmeas_eq]
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  by_contra hnot
  push Not at hnot
  linarith [abs_add_le
    (armLogLikRatio M θ kStar regime T kStar
        (armRate kStar regime kStar T • invRateVec M θ score kStar regime T h) ω -
      (⟪h, armCentralSeq M θ score kStar regime T kStar ω⟫ -
        (1 / 2 : ℝ) * ⟪h, (C kStar • fisherInfoMatrix M θ score kStar).toEuclideanLin h⟫))
    (∑ k ∈ Finset.univ.erase kStar,
      (armLogLikRatio M θ kStar regime T k
          (armRate kStar regime k T • invRateVec M θ score kStar regime T h) ω -
        (⟪suboptLimitDir M θ score kStar regime h,
            armCentralSeq M θ score kStar regime T k ω⟫ -
          (1 / 2 : ℝ) * ⟪suboptLimitDir M θ score kStar regime h,
            (C k • fisherInfoMatrix M θ score k).toEuclideanLin
              (suboptLimitDir M θ score kStar regime h)⟫))), hnot.1, hnot.2]

private noncomputable def totalCentralSeqProjMatrix {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) :
    Matrix (Fin p) (Fin K × Fin p) ℝ :=
  match regime with
  | .linear => Matrix.of fun j q ↦ if j = q.2 then 1 else 0
  | .logarithmic =>
    Matrix.of fun j q ↦
      if j = q.2 ∧ (q.1 = kStar ∨ fisherInfoMatrix M θ score kStar j j = 0) then 1 else 0

private lemma totalCentralSeqProjMatrix_mulVec_jointCentralSeq {K p : ℕ} (M : ArmParamModel K p)
    (θ : EuclideanSpace ℝ (Fin p)) (score : Fin K → ℝ → EuclideanSpace ℝ (Fin p))
    (kStar : Fin K) (regime : SamplingRegime) (T : ℕ) (ω : Fin T → Fin K × ℝ) :
    (totalCentralSeqProjMatrix M θ score kStar regime).toEuclideanLin
        (jointCentralSeq M θ score kStar regime T ω) + 0 =
      totalCentralSeq M θ score kStar regime T ω := by
  rw [add_zero]
  ext j
  rw [jointCentralSeq_def, totalCentralSeq_def]
  dsimp only [totalCentralSeqProjMatrix]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type]
  cases regime with
  | linear =>
    dsimp only
    simp_rw [Matrix.of_apply]
    simp only [Finset.sum_apply, WithLp.ofLp_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  | logarithmic =>
    dsimp only
    have hswap : ∑ k : Fin K, ∑ a : Fin p,
        Matrix.of (fun j (q : Fin K × Fin p) ↦
          if j = q.2 ∧ (q.1 = kStar ∨ fisherInfoMatrix M θ score kStar j j = 0)
          then (1 : ℝ) else 0) j (k, a) *
          (armCentralSeq M θ score kStar .logarithmic T k ω).ofLp a =
        ∑ k : Fin K,
          if k = kStar ∨ fisherInfoMatrix M θ score kStar j j = 0 then
            (armCentralSeq M θ score kStar .logarithmic T k ω).ofLp j
          else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp [Matrix.of_apply]; rfl
      · intro a _ hne; simp [Matrix.of_apply, Ne.symm hne]
      · intro h_abs; exact absurd (Finset.mem_univ _) h_abs
    rw [hswap, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kStar)]
    simp only [true_or, ↓reduceIte, add_right_inj]
    by_cases hJ0 : fisherInfoMatrix M θ score kStar j j = 0
    · simp only [hJ0, or_true, ↓reduceIte]
    · simp only [hJ0, or_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp [(Finset.mem_erase.mp hk).1]

private lemma totalCentralSeqProjMatrix_mul_block_mul_transpose {K p : ℕ} (M : ArmParamModel K p)
    {π : BanditPolicy K} {θ : EuclideanSpace ℝ (Fin p)} {hθ : θ ∈ M.Θ}
    {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)} {kStar : Fin K}
    {regime : SamplingRegime} {C : Fin K → ℝ}
    (hS : IsValidSamplingScheme M π hθ kStar regime C) :
    totalCentralSeqProjMatrix M θ score kStar regime *
        blockFisherInfoMatrix M θ score C *
        (totalCentralSeqProjMatrix M θ score kStar regime).transpose =
      limitFisherInfoMatrix M θ score kStar regime C := by
  ext l m
  rw [blockFisherInfoMatrix_def, limitFisherInfoMatrix_def]
  dsimp only [totalCentralSeqProjMatrix]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type]
  cases regime with
  | linear =>
    dsimp only
    simp_rw [Matrix.of_apply]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single k₁]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single l]
        · simp
        · intro a₂ _ hne; simp [Ne.symm hne]
        · intro h_abs; exact absurd (Finset.mem_univ _) h_abs
      · intro k₂ _ hne; simp [hne]
      · intro h_abs; exact absurd (Finset.mem_univ _) h_abs
    · intro a₁ _ hne; simp [Ne.symm hne]
    · intro h_abs; exact absurd (Finset.mem_univ _) h_abs
  | logarithmic =>
    have hCkStar : C kStar = 1 := hS.1
    dsimp only
    simp_rw [Matrix.of_apply]
    have h1 : ∑ k₁ : Fin K, ∑ a₁ : Fin p,
        (∑ k₂ : Fin K, ∑ a₂ : Fin p,
          (if l = a₂ ∧ (k₂ = kStar ∨ fisherInfoMatrix M θ score kStar l l = 0)
            then (1 : ℝ) else 0) *
            (if k₂ = k₁ then C k₂ * fisherInfoMatrix M θ score k₂ a₂ a₁ else 0)) *
          (if m = a₁ ∧ (k₁ = kStar ∨ fisherInfoMatrix M θ score kStar m m = 0)
            then (1 : ℝ) else 0) =
        ∑ k₁ : Fin K,
          (if k₁ = kStar ∨ fisherInfoMatrix M θ score kStar l l = 0 then (1 : ℝ) else 0) *
            (if k₁ = kStar ∨ fisherInfoMatrix M θ score kStar m m = 0 then (1 : ℝ) else 0) *
            (C k₁ * fisherInfoMatrix M θ score k₁ l m) := by
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_eq_single m]
      · simp only [true_and]
        rw [Finset.sum_eq_single k₁]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single l]
          · simp only [true_and]
            split_ifs <;> ring
          · intro a₂ _ hne; simp [Ne.symm hne]
          · intro h_abs; exact absurd (Finset.mem_univ _) h_abs
        · intro k₂ _ hne; simp [hne]
        · intro h_abs; exact absurd (Finset.mem_univ _) h_abs
      · intro a₁ _ hne; simp [Ne.symm hne]
      · intro h_abs; exact absurd (Finset.mem_univ _) h_abs
    rw [h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kStar)]
    simp only [true_or, ↓reduceIte, one_mul, hCkStar, add_right_inj]
    by_cases hl : fisherInfoMatrix M θ score kStar l l = 0 <;>
      by_cases hm : fisherInfoMatrix M θ score kStar m m = 0
    · simp only [hl, hm, or_true, ↓reduceIte, one_mul, Finset.mul_sum]
    · simp only [hl, hm, or_false, ↓reduceIte, mul_zero, zero_mul]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp [(Finset.mem_erase.mp hk).1]
    · simp only [hl, hm, or_false, ↓reduceIte, zero_mul]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp [(Finset.mem_erase.mp hk).1]
    · simp only [hl, hm, or_false, ↓reduceIte, zero_mul]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp [(Finset.mem_erase.mp hk).1]

private lemma tendstoInDistribution_proj_gaussian {K p : ℕ}
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {P : ∀ T, Measure (Ω T)} [∀ T, IsProbabilityMeasure (P T)]
    (X_joint : ∀ T, Ω T → EuclideanSpace ℝ (Fin K × Fin p))
    (X_tot : ∀ T, Ω T → EuclideanSpace ℝ (Fin p))
    (L : Matrix (Fin p) (Fin K × Fin p) ℝ)
    (S_block : Matrix (Fin K × Fin p) (Fin K × Fin p) ℝ)
    (S_lim : Matrix (Fin p) (Fin p) ℝ)
    (hpsd : S_block.PosSemidef)
    (hL : L * S_block * L.transpose = S_lim)
    (hproj : ∀ T ω, L.toEuclideanLin (X_joint T ω) + 0 = X_tot T ω)
    (hjoint : TendstoInDistribution X_joint atTop id P (multivariateGaussian 0 S_block)) :
    TendstoInDistribution X_tot atTop id P (multivariateGaussian 0 S_lim) := by
  let f : EuclideanSpace ℝ (Fin K × Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun x ↦ L.toEuclideanLin x + 0
  have hf_cont : Continuous f :=
    L.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const
  have hcomp : TendstoInDistribution X_tot atTop f P (multivariateGaussian 0 S_block) :=
    (hjoint.continuous_comp hf_cont).congr
      (fun T ↦ .of_forall fun ω ↦ hproj T ω) (.of_forall fun _ ↦ rfl)
  have hmap : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin K × Fin p)) S_block).map f =
      multivariateGaussian 0 S_lim := by
    dsimp only [f]
    rw [TauCeti.Probability.map_affine_multivariateGaussian 0 hpsd L 0,
      map_zero, add_zero, hL]
  refine ⟨hcomp.forall_aemeasurable, aemeasurable_id,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun φ ↦ ?_⟩
  have hφ := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hcomp.tendsto) φ
  simp only [ProbabilityMeasure.coe_mk] at hφ ⊢
  rwa [Measure.map_id, ← hmap]

/-- **Marginal asymptotic normality of the $p$-dimensional total central sequence**
(corollary of Proposition 2, Eq. (5), `\label{eqn:convCS}`):
$$\boldsymbol{\Delta}_T \xrightarrow{d} \mathcal{N}(0, \boldsymbol{\mathcal{J}})$$
under $\mathrm{P}^{(T)}_{\theta, 0}$. -/
theorem tendstoInDistribution_totalCentralSeq {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ)
    {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    {r : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hDQM : IsDifferentiableInQuadraticMean M θ score r) (kStar : Fin K)
    {regime : SamplingRegime} {C : Fin K → ℝ}
    (hS : IsValidSamplingScheme M π hθ kStar regime C) :
    TendstoInDistribution (totalCentralSeq M θ score kStar regime) atTop
      (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (fun T ↦ banditPathMeasure M π hθ T)
      (multivariateGaussian 0 (limitFisherInfoMatrix M θ score kStar regime C)) :=
  tendstoInDistribution_proj_gaussian
    (jointCentralSeq M θ score kStar regime)
    (totalCentralSeq M θ score kStar regime)
    (totalCentralSeqProjMatrix M θ score kStar regime)
    (blockFisherInfoMatrix M θ score C)
    (limitFisherInfoMatrix M θ score kStar regime C)
    (posSemidef_blockFisherInfoMatrix M π hθ hDQM kStar hS)
    (totalCentralSeqProjMatrix_mul_block_mul_transpose M (score := score) (kStar := kStar) hS)
    (totalCentralSeqProjMatrix_mulVec_jointCentralSeq M θ score kStar regime)
    (tendstoInDistribution_jointCentralSeq M π hθ hDQM kStar hS)

/-- Extension of `banditPathMeasure` to all $\vartheta \in \mathbb{R}^p$ (defaulting to the
reference law at $\theta_0$ outside the open parameter domain $M.\Theta$) so that every
horizon $T$ defines a full parametric family of probability measures as required by
`ProbabilityTheory.HasLAN`. -/
@[expose] noncomputable def banditExperimentMeasure {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ₀ : EuclideanSpace ℝ (Fin p)} (hθ₀ : θ₀ ∈ M.Θ)
    (T : ℕ) (ϑ : EuclideanSpace ℝ (Fin p)) : Measure (Fin T → Fin K × ℝ) := by
  classical
  exact if hϑ : ϑ ∈ M.Θ then banditPathMeasure M π hϑ T else banditPathMeasure M π hθ₀ T

/-- Localized log-likelihood ratio $\Lambda^{(T)}_{\theta_0}(h)$ for `banditExperimentMeasure`,
equal to $\log \prod_t f_{A_t}(Y_t \mid \theta_0 + r_T^{-1} h) / f_{A_t}(Y_t \mid \theta_0)$ when
$\theta_0 + r_T^{-1} h \in M.\Theta$ and $0$ outside $M.\Theta$. -/
@[expose] noncomputable def banditExperimentLogLikRatio {K p : ℕ} (M : ArmParamModel K p)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (T : ℕ) (h : EuclideanSpace ℝ (Fin p))
    (ω : Fin T → Fin K × ℝ) : ℝ := by
  classical
  exact if θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h ∈ M.Θ then
    Real.log (pathLikelihoodRatio M θ₀ (θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h) T ω)
  else 0

scoped instance isProbabilityMeasure_banditExperimentMeasure {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ₀ : EuclideanSpace ℝ (Fin p)} (hθ₀ : θ₀ ∈ M.Θ)
    (T : ℕ) (ϑ : EuclideanSpace ℝ (Fin p)) :
    IsProbabilityMeasure (banditExperimentMeasure M π hθ₀ T ϑ) := by
  unfold banditExperimentMeasure
  split_ifs with hϑ
  · exact isProbabilityMeasure_banditPathMeasure M π hϑ T
  · exact isProbabilityMeasure_banditPathMeasure M π hθ₀ T

private lemma measurable_armCentralSeq {K p : ℕ} (_M : ArmParamModel K p)
    (_θ : EuclideanSpace ℝ (Fin p)) {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    (hscore : ∀ k : Fin K, Measurable (score k))
    (kStar : Fin K) (regime : SamplingRegime) (T : ℕ) (k : Fin K) :
    Measurable (armCentralSeq _M _θ score kStar regime T k) := by
  have heq : armCentralSeq _M _θ score kStar regime T k =
      fun ω ↦ (armRate kStar regime k T)⁻¹ •
        ∑ t : Fin T, if pathArm t ω = k then score k (pathReward t ω) else 0 := by
    ext ω
    rw [armCentralSeq_def, Finset.sum_filter]
  rw [heq]
  exact (Finset.measurable_sum _ fun t _ ↦
    Measurable.ite
      ((MeasurableSet.singleton k).preimage (measurable_fst.comp (measurable_pi_apply t)))
      ((hscore k).comp (measurable_snd.comp (measurable_pi_apply t)))
      measurable_const).const_smul (armRate kStar regime k T)⁻¹

private lemma measurable_totalCentralSeq {K p : ℕ} (M : ArmParamModel K p)
    (_θ : EuclideanSpace ℝ (Fin p)) {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    (hscore : ∀ k : Fin K, Measurable (score k))
    (kStar : Fin K) (regime : SamplingRegime) (T : ℕ) :
    Measurable (totalCentralSeq M _θ score kStar regime T) := by
  cases regime with
  | linear =>
    have hfun : totalCentralSeq M _θ score kStar .linear T =
        fun ω ↦ ∑ k : Fin K, armCentralSeq M _θ score kStar .linear T k ω := by
      ext ω
      rw [totalCentralSeq_def]
    rw [hfun]
    exact Finset.measurable_sum _ fun k _ ↦
      measurable_armCentralSeq M _θ hscore kStar .linear T k
  | logarithmic =>
    have hfun : totalCentralSeq M _θ score kStar .logarithmic T =
        fun ω ↦ WithLp.toLp 2 fun j : Fin p ↦
          armCentralSeq M _θ score kStar .logarithmic T kStar ω j +
            if fisherInfoMatrix M _θ score kStar j j = 0 then
              ∑ k ∈ Finset.univ.erase kStar, armCentralSeq M _θ score kStar .logarithmic T k ω j
            else 0 := by
      ext ω
      rw [totalCentralSeq_def]
    rw [hfun]
    refine (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp (measurable_pi_iff.mpr fun j ↦ ?_)
    have hcoord (k : Fin K) :
        Measurable fun x : Fin T → Fin K × ℝ ↦
          (armCentralSeq M _θ score kStar .logarithmic T k x).ofLp j :=
      (measurable_pi_apply j).comp
        ((WithLp.measurable_ofLp 2 (Fin p → ℝ)).comp
          (measurable_armCentralSeq M _θ hscore kStar .logarithmic T k))
    refine (hcoord kStar).add ?_
    by_cases hJ0 : fisherInfoMatrix M _θ score kStar j j = 0
    · simp only [hJ0, ↓reduceIte]
      exact Finset.measurable_sum _ fun k _ ↦ hcoord k
    · simp only [hJ0, ↓reduceIte]
      exact measurable_const

private lemma hasLAN_of_invRateVec_eq_sqrt {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ₀ : EuclideanSpace ℝ (Fin p)} (hθ₀ : θ₀ ∈ M.Θ)
    {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    {r : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hDQM : IsDifferentiableInQuadraticMean M θ₀ score r)
    (hInv : HasZeroScoreInvariance M θ₀ score) (kStar : Fin K)
    {regime : SamplingRegime} {C : Fin K → ℝ}
    (hS : IsValidSamplingScheme M π hθ₀ kStar regime C)
    (hinv_eq : ∀ T h, invRateVec M θ₀ score kStar regime T h = (Real.sqrt (T : ℝ))⁻¹ • h) :
    HasLAN atTop (banditExperimentMeasure M π hθ₀) θ₀
      (fun T : ℕ ↦ Real.sqrt (T : ℝ))
      (totalCentralSeq M θ₀ score kStar regime)
      (banditExperimentLogLikRatio M θ₀)
      (limitFisherInfoMatrix M θ₀ score kStar regime C) := by
  classical
  have hθh_ev (h : EuclideanSpace ℝ (Fin p)) :
      ∀ᶠ T : ℕ in atTop, θ₀ + (Real.sqrt (T : ℝ))⁻¹ • h ∈ M.Θ := by
    filter_upwards [eventually_add_invRateVec_mem M hθ₀ score kStar regime h] with T hϑ
    rwa [hinv_eq] at hϑ
  have hbase (T : ℕ) : banditExperimentMeasure M π hθ₀ T θ₀ = banditPathMeasure M π hθ₀ T := by
    simp [banditExperimentMeasure, hθ₀]
  refine ⟨posSemidef_limitFisherInfoMatrix M π hθ₀ hDQM kStar hS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with T hT
    exact Real.sqrt_pos.mpr (by positivity)
  · exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  · simpa only [hbase] using tendstoInDistribution_totalCentralSeq M π hθ₀ hDQM kStar hS
  · intro _ T
    exact (measurable_totalCentralSeq M θ₀ (fun k ↦ (hDQM k).1) kStar regime T).aemeasurable
  · intro h T
    unfold banditExperimentLogLikRatio
    split_ifs with hϑ
    · exact (Real.measurable_log.comp (measurable_pathLikelihoodRatio M hθ₀ hϑ T)).aemeasurable
    · exact aemeasurable_const
  · intro h
    filter_upwards [hθh_ev h] with T hϑ
    rw [hbase]
    simp only [banditExperimentMeasure, dite_eq_left hϑ]
    exact banditPathMeasure_absolutelyContinuous M π hθ₀ hϑ T
  · intro h
    filter_upwards [hθh_ev h] with T hϑ
    rw [hbase]
    simp only [banditExperimentMeasure, banditExperimentLogLikRatio,
      dite_eq_left hϑ, ite_eq_left hϑ]
    filter_upwards [rnDeriv_banditPathMeasure_ae M π hθ₀ hϑ T] with ω hω
    rw [hω, ENNReal.toReal_ofReal (pos_pathLikelihoodRatio M hθ₀ hϑ T ω).le,
      Real.exp_log (pos_pathLikelihoodRatio M hθ₀ hϑ T ω)]
  · intro h ε hε
    have hθh' := eventually_add_invRateVec_mem M hθ₀ score kStar regime h
    have hlan := tendsto_measureReal_log_rnDeriv_sub_quad M π hθ₀ hDQM hInv kStar hS h hε
    let T₀ := Classical.choose (Filter.eventually_atTop.mp hθh')
    have hT₀ : ∀ T, T₀ ≤ T → θ₀ + invRateVec M θ₀ score kStar regime T h ∈ M.Θ :=
      Classical.choose_spec (Filter.eventually_atTop.mp hθh')
    refine hlan.congr' ?_
    filter_upwards [eventually_ge_atTop T₀, hθh_ev h] with T hT hϑ
    rw [hbase]
    refine measureReal_congr ?_
    filter_upwards [rnDeriv_banditPathMeasure_ae M π hθ₀ (hT₀ T hT) T] with ω hω
    simp only [banditExperimentLogLikRatio, ite_eq_left hϑ]
    rw [dite_eq_left (hT₀ T hT), hω,
      ENNReal.toReal_ofReal (pos_pathLikelihoodRatio M hθ₀ (hT₀ T hT) T ω).le, hinv_eq]

/-- **Instantiation of `ProbabilityTheory.HasLAN` at rate $\sqrt{T}$**:
when all diagonal entries of the optimal arm's Fisher information matrix
$\boldsymbol{J}_{\theta_0, k^*}[j, j]$ are strictly positive, $\mathbf{R}_T = \sqrt{T} \mathbf{I}_p$
and the sequential bandit experiment satisfies `ProbabilityTheory.HasLAN` at $\theta_0$ with
rate $r_T = \sqrt{T}$, central sequence $\boldsymbol{\Delta}_T$, log-likelihood ratios
`banditExperimentLogLikRatio`, and limit Fisher information matrix $\boldsymbol{\mathcal{J}}$. -/
theorem hasLAN_of_pos_fisherInfoMatrix_optArm {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ₀ : EuclideanSpace ℝ (Fin p)} (hθ₀ : θ₀ ∈ M.Θ)
    {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    {r : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hDQM : IsDifferentiableInQuadraticMean M θ₀ score r)
    (hInv : HasZeroScoreInvariance M θ₀ score) (kStar : Fin K)
    {regime : SamplingRegime} {C : Fin K → ℝ}
    (hS : IsValidSamplingScheme M π hθ₀ kStar regime C)
    (hJpos : ∀ j : Fin p, 0 < fisherInfoMatrix M θ₀ score kStar j j) :
    HasLAN atTop (banditExperimentMeasure M π hθ₀) θ₀
      (fun T : ℕ ↦ Real.sqrt (T : ℝ))
      (totalCentralSeq M θ₀ score kStar regime)
      (banditExperimentLogLikRatio M θ₀)
      (limitFisherInfoMatrix M θ₀ score kStar regime C) := by
  refine hasLAN_of_invRateVec_eq_sqrt M π hθ₀ hDQM hInv kStar hS fun T h ↦ ?_
  ext j
  simp only [invRateVec_def, coordRate_def, hJpos j, ↓reduceIte, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]

/-- **Instantiation of `ProbabilityTheory.HasLAN` at rate $\sqrt{T}$ in the linear regime**:
under any linear sampling scheme (`regime = .linear`), every coordinate rate equals $\sqrt{T}$
regardless of whether diagonal entries of $\boldsymbol{J}_{\theta_0, k^*}$ vanish, so the
sequential bandit experiment satisfies `ProbabilityTheory.HasLAN` at $\theta_0$ with rate
$r_T = \sqrt{T}$, central sequence $\boldsymbol{\Delta}_T$, log-likelihood ratios
`banditExperimentLogLikRatio`, and limit Fisher information matrix $\boldsymbol{\mathcal{J}}$. -/
theorem hasLAN_of_linear {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ₀ : EuclideanSpace ℝ (Fin p)} (hθ₀ : θ₀ ∈ M.Θ)
    {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    {r : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hDQM : IsDifferentiableInQuadraticMean M θ₀ score r)
    (hInv : HasZeroScoreInvariance M θ₀ score) (kStar : Fin K)
    {C : Fin K → ℝ}
    (hS : IsValidSamplingScheme M π hθ₀ kStar .linear C) :
    HasLAN atTop (banditExperimentMeasure M π hθ₀) θ₀
      (fun T : ℕ ↦ Real.sqrt (T : ℝ))
      (totalCentralSeq M θ₀ score kStar .linear)
      (banditExperimentLogLikRatio M θ₀)
      (limitFisherInfoMatrix M θ₀ score kStar .linear C) := by
  refine hasLAN_of_invRateVec_eq_sqrt M π hθ₀ hDQM hInv kStar hS fun T h ↦ ?_
  ext j
  simp only [invRateVec_def, coordRate_def, rateScale_def, ite_self, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul]

end MainLANTheorem

end Papers.arxiv_2512_12192
