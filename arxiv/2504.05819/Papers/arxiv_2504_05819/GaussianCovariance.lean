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

public import Papers.arxiv_2504_05819.GaussianModel

/-!
# Conditional Covariance Operator Bound for Gaussian Covariates (Proposition 3.2)

This module proves Proposition 3.2 (`inner_condCovOp_basis_le_of_gaussian`), bounding the diagonal
entries $\langle \varphi_j, \Gamma_{\mathcal{N}} \varphi_j \rangle \le \langle y - x, \varphi_j
\rangle^2 + \lambda_j$ of the conditional covariance operator $\Gamma_{\mathcal{N}}$, and deduces
the Section 4 exponential tail covariance bound (`gaussian_hasExpTailCovariance`, eq. (4.2)).

## Main declarations

* `Papers.arxiv_2504_05819.inner_condCovOp_basis_le_of_gaussian`: Proposition 3.2.
* `Papers.arxiv_2504_05819.gaussian_hasExpTailCovariance`: Section 4 exponential tail bound.

## Source correspondence

* Section 3 (`main.tex`, lines 267–272) & Section 5 (`main.tex`, lines 478–483):
  `inner_condCovOp_basis_le_of_gaussian`.
* Section 4 (`main.tex`, lines 291–293): `gaussian_hasExpTailCovariance`.
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology BigOperators Finset ENNReal NNReal lp

namespace Papers.arxiv_2504_05819

section ConditionalCovariance

private theorem setIntegral_le_integral_mul_measureReal_of_nonneg {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ} (hW_meas : Measurable W) (hW_nonneg : ∀ ω, 0 ≤ W ω)
    (hW_int : Integrable W P) (t : ℝ) :
    ∫ ω in {ω | W ω ≤ t}, W ω ∂P ≤ (∫ ω, W ω ∂P) * P.real {ω | W ω ≤ t} := by
  set A : Set Ω := {ω | W ω ≤ t}
  have hA : MeasurableSet A := measurableSet_le hW_meas measurable_const
  rcases le_or_gt t 0 with ht | ht
  · have hzero : ∫ ω in A, W ω ∂P = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ le_antisymm (le_trans hω ht) (hW_nonneg ω)
    rw [hzero]
    exact mul_nonneg (integral_nonneg hW_nonneg) measureReal_nonneg
  · have h1 : ∫ ω in A, W ω ∂P ≤ t * P.real A := by
      have hle := setIntegral_mono_on hW_int.integrableOn
        (integrableOn_const (hs := measure_ne_top P A)) hA fun ω hω ↦ hω
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using hle
    have h2 : t * P.real Aᶜ ≤ ∫ ω in Aᶜ, W ω ∂P := by
      have hle := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P Aᶜ))
        hW_int.integrableOn hA.compl fun ω hω ↦ le_of_not_ge hω
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using hle
    have hprob : P.real A + P.real Aᶜ = 1 := by
      rw [Measure.real, Measure.real,
        ← ENNReal.toReal_add (measure_ne_top P A) (measure_ne_top P Aᶜ),
        measure_add_measure_compl hA, measure_univ, ENNReal.toReal_one]
    have hint_sum : ∫ ω in A, W ω ∂P + ∫ ω in Aᶜ, W ω ∂P = ∫ ω, W ω ∂P :=
      integral_add_compl hA hW_int
    have hcross : (∫ ω in A, W ω ∂P) * P.real Aᶜ ≤ P.real A * ∫ ω in Aᶜ, W ω ∂P := by
      calc
        (∫ ω in A, W ω ∂P) * P.real Aᶜ
          ≤ (t * P.real A) * P.real Aᶜ := mul_le_mul_of_nonneg_right h1 measureReal_nonneg
        _ = P.real A * (t * P.real Aᶜ) := by ring
        _ ≤ P.real A * ∫ ω in Aᶜ, W ω ∂P := mul_le_mul_of_nonneg_left h2 measureReal_nonneg
    calc
      ∫ ω in A, W ω ∂P
        = (∫ ω in A, W ω ∂P) * (P.real A + P.real Aᶜ) := by rw [hprob, mul_one]
      _ ≤ (∫ ω in A, W ω ∂P) * P.real A + P.real A * ∫ ω in Aᶜ, W ω ∂P := by linarith
      _ = (∫ ω, W ω ∂P) * P.real A := by rw [← hint_sum]; ring

private def tailCoordSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (j : ℕ) (ω : Ω) : ℝ :=
  ∑' l : ℕ, if l = j then 0 else coordSqTerm G x l ω

private theorem measurable_tail_iSup {Ω : Type*} (m : ℕ → MeasurableSpace Ω) (j : ℕ)
    (f : ℕ → Ω → ℝ) (hf : ∀ l, Measurable[m l] (f l))
    (hf_nonneg : ∀ l ω, 0 ≤ f l ω) (hsumm : ∀ ω, Summable fun l : ℕ ↦ f l ω) :
    Measurable[⨆ l ∈ ({j}ᶜ : Set ℕ), m l] (fun ω ↦ ∑' l : ℕ, if l = j then 0 else f l ω) := by
  let _ : MeasurableSpace Ω := ⨆ l ∈ ({j}ᶜ : Set ℕ), m l
  refine measurable_of_tendsto_metrizable
    (f := fun N : ℕ ↦ fun ω : Ω ↦ ∑ l ∈ Finset.range N, if l = j then 0 else f l ω)
    (fun N ↦ Finset.measurable_sum _ fun l _ ↦ ?_)
    ?_
  · by_cases hlj : l = j
    · simp [hlj, measurable_const]
    · simp only [hlj, ↓reduceIte]
      exact (hf l).mono (le_biSup m (show l ∈ ({j}ᶜ : Set ℕ) from hlj)) le_rfl
  · rw [tendsto_pi_nhds]
    intro ω
    have hs : Summable fun l : ℕ ↦ if l = j then 0 else f l ω := by
      refine Summable.of_nonneg_of_le
        (fun l ↦ if hlj : l = j then by simp [hlj] else by simp [hlj, hf_nonneg l ω])
        (fun l ↦ if hlj : l = j then by simp only [hlj, ↓reduceIte]; exact hf_nonneg j ω
          else by simp [hlj])
        (hsumm ω)
    exact hs.hasSum.tendsto_sum_nat

private theorem measurable_tailCoordSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {φ : HilbertBasis ℕ ℝ H}
    (G : GaussianCovariateData P φ) (x : H) (j : ℕ) :
    Measurable (tailCoordSq G x j) :=
  (measurable_tail_iSup (fun _ : ℕ ↦ mΩ) j (coordSqTerm G x)
    (measurable_coordSqTerm G x) (coordSqTerm_nonneg G x)
    ((fun ω ↦ by
      simpa only [← coordSqTerm_def] using G.summable_coord_sq x ω))).mono
    (iSup₂_le fun _ _ ↦ le_rfl) le_rfl

private theorem indepFun_coordSqTerm_tailCoordSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (j : ℕ) :
    coordSqTerm G x j ⟂ᵢ[P] tailCoordSq G x j := by
  let m : ℕ → MeasurableSpace Ω := fun l ↦ MeasurableSpace.comap (G.eta l) inferInstance
  have hind : Indep (⨆ l ∈ ({j} : Set ℕ), m l) (⨆ l ∈ ({j}ᶜ : Set ℕ), m l) P :=
    ProbabilityTheory.indep_iSup_of_disjoint (fun l ↦ (G.eta_measurable l).comap_le)
      G.eta_indep disjoint_compl_right
  rw [iSup_singleton] at hind
  have hm1 : Measurable[m j] (coordSqTerm G x j) := by
    have hfun : coordSqTerm G x j =
        fun ω ↦ (⟪G.y - x, φ j⟫_ℝ + Real.sqrt (G.lam j) * G.eta j ω) ^ 2 :=
      funext (coordSqTerm_def G x j)
    rw [hfun]
    exact (measurable_const.add (measurable_const.mul (comap_measurable (G.eta j)))).pow_const 2
  have hm2 : Measurable[⨆ l ∈ ({j}ᶜ : Set ℕ), m l] (tailCoordSq G x j) :=
    measurable_tail_iSup m j (coordSqTerm G x)
      (fun l ↦ by
        have hfun : coordSqTerm G x l =
            fun ω ↦ (⟪G.y - x, φ l⟫_ℝ + Real.sqrt (G.lam l) * G.eta l ω) ^ 2 :=
          funext (coordSqTerm_def G x l)
        rw [hfun]
        exact (measurable_const.add (measurable_const.mul (comap_measurable (G.eta l)))).pow_const
          2)
      (coordSqTerm_nonneg G x)
      (fun ω ↦ by simpa only [← coordSqTerm_def] using G.summable_coord_sq x ω)
  exact indep_of_indep_of_le hind hm1.comap_le hm2.comap_le

private theorem slice_fst_indicator_integral (μ : Measure ℝ) (c s : ℝ) :
    ∫ w : ℝ, {p : ℝ × ℝ | p.1 + p.2 ≤ c}.indicator (fun p : ℝ × ℝ ↦ p.1) (w, s) ∂μ =
      ∫ w in {w : ℝ | w ≤ c - s}, w ∂μ := by
  have hslice : (fun w : ℝ ↦ {p : ℝ × ℝ | p.1 + p.2 ≤ c}.indicator (fun p ↦ p.1) (w, s)) =
      {w : ℝ | w ≤ c - s}.indicator (fun w ↦ w) := by
    ext w
    by_cases hw : w + s ≤ c
    · have hw' : w ≤ c - s := le_sub_iff_add_le.mpr hw
      simp [hw, hw']
    · have hw' : ¬ (w ≤ c - s) := by rwa [le_sub_iff_add_le]
      simp [hw, hw']
  rw [hslice, integral_indicator (by exact measurableSet_Iic : MeasurableSet {w : ℝ | w ≤ c - s})]

/-- Proposition 3.2: for the Karhunen–Loève Gaussian functional covariate $X_1$,
the diagonal entries of the conditional covariance operator $\Gamma_{\mathcal{N}}$ satisfy
$\langle \varphi_j, \Gamma_{\mathcal{N}} \varphi_j \rangle \le \langle y - x, \varphi_j
\rangle^2 + \lambda_j$ for every $j \in \mathbb{N}$ when
$P[X_1 \in \mathcal{N}(x, \delta)] > 0$. -/
theorem inner_condCovOp_basis_le_of_gaussian {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (δ : ℝ)
    (hpos : 0 < P.real (G.X₁ ⁻¹' localBall x δ)) (j : ℕ) :
    ⟪φ j, condCovOp P x δ G.X₁ (φ j)⟫_ℝ ≤ ⟪G.y - x, φ j⟫_ℝ ^ 2 + G.lam j := by
  have hδ0 : 0 ≤ δ := by
    by_contra hlt
    push Not at hlt
    have hempty : localBall x δ = ∅ := by
      ext y
      simp only [mem_localBall_iff, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hlt (norm_nonneg _)
    simp [hempty] at hpos
  rw [inner_condCovOp_basis P x δ G.measurable_X₁ φ j, inv_mul_le_iff₀ hpos]
  let Z1 := coordSqTerm G x j
  let Z2 := tailCoordSq G x j
  have hZ1_meas : Measurable Z1 := measurable_coordSqTerm G x j
  have hZ2_meas : Measurable Z2 := measurable_tailCoordSq G x j
  have hZ1_int : Integrable Z1 P := integrable_coordSqTerm G x j
  have hball_eq : G.X₁ ⁻¹' localBall x δ = {ω | Z1 ω + Z2 ω ≤ δ ^ 2} := by
    ext ω
    simp only [mem_preimage, mem_localBall_iff, mem_ofPred_eq]
    have hsq_iff : ‖G.X₁ ω - x‖ ≤ δ ↔ ‖G.X₁ ω - x‖ ^ 2 ≤ δ ^ 2 :=
      ⟨fun h ↦ sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hδ0]),
       fun h ↦ (le_abs_self _).trans ((sq_le_sq.mp h).trans_eq (abs_of_nonneg hδ0))⟩
    rw [hsq_iff, G.norm_sq_sub_eq_tsum x ω]
    have hsum_eq := (G.summable_coord_sq x ω).tsum_eq_add_tsum_ite j
    simp_rw [← coordSqTerm_def] at hsum_eq ⊢
    rw [hsum_eq]
    rfl
  have hmap_prod : P.map (fun ω ↦ (Z1 ω, Z2 ω)) = (P.map Z1).prod (P.map Z2) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ1_meas.aemeasurable hZ2_meas.aemeasurable).mp
      (indepFun_coordSqTerm_tailCoordSq G x j)
  have hprob1 : IsProbabilityMeasure (P.map Z1) :=
    ⟨by rw [Measure.map_apply hZ1_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hprob2 : IsProbabilityMeasure (P.map Z2) :=
    ⟨by rw [Measure.map_apply hZ2_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hZ1_map_int : Integrable id (P.map Z1) :=
    (integrable_map_measure aestronglyMeasurable_id hZ1_meas.aemeasurable).mpr hZ1_int
  have hset_prod : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ δ ^ 2} :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hint_ind : Integrable ({p : ℝ × ℝ | p.1 + p.2 ≤ δ ^ 2}.indicator (fun p : ℝ × ℝ ↦ p.1))
      ((P.map Z1).prod (P.map Z2)) :=
    (hZ1_map_int.comp_fst (ν := P.map Z2)).indicator hset_prod
  have h_lhs :
      ∫ ω in G.X₁ ⁻¹' localBall x δ, ⟪G.X₁ ω - x, φ j⟫_ℝ ^ 2 ∂P =
        ∫ s : ℝ, (∫ w in {w : ℝ | w ≤ δ ^ 2 - s}, w ∂(P.map Z1)) ∂(P.map Z2) := by
    have hcongr :
        ∫ ω in G.X₁ ⁻¹' localBall x δ, ⟪G.X₁ ω - x, φ j⟫_ℝ ^ 2 ∂P =
          ∫ ω in {ω | Z1 ω + Z2 ω ≤ δ ^ 2}, Z1 ω ∂P := by
      rw [hball_eq]
      refine setIntegral_congr_fun (measurableSet_le (hZ1_meas.add hZ2_meas) measurable_const)
        fun ω _ ↦ ?_
      simp [Z1, coordSqTerm_def, G.coord_sub_eq]
    rw [hcongr, show {ω | Z1 ω + Z2 ω ≤ δ ^ 2} =
        (fun ω ↦ (Z1 ω, Z2 ω)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ≤ δ ^ 2} from rfl,
      ← setIntegral_map hset_prod measurable_fst.aestronglyMeasurable
        (hZ1_meas.prodMk hZ2_meas).aemeasurable, hmap_prod,
      ← integral_indicator hset_prod, integral_prod_symm _ hint_ind]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦
      slice_fst_indicator_integral (P.map Z1) (δ ^ 2) s)
  have h_rhs :
      P.real (G.X₁ ⁻¹' localBall x δ) =
        ∫ s : ℝ, (P.map Z1).real {w : ℝ | w ≤ δ ^ 2 - s} ∂(P.map Z2) := by
    rw [hball_eq, show {ω | Z1 ω + Z2 ω ≤ δ ^ 2} =
        (fun ω ↦ (Z1 ω, Z2 ω)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ≤ δ ^ 2} from rfl,
      Measure.real_def, ← Measure.map_apply (hZ1_meas.prodMk hZ2_meas) hset_prod,
      hmap_prod, Measure.prod_apply_symm hset_prod,
      ← integral_toReal (measurable_measure_prodMk_right hset_prod).aemeasurable
        (Filter.Eventually.of_forall fun s ↦ measure_lt_top _ _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    have hpre_s : (fun w : ℝ ↦ (w, s)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ≤ δ ^ 2} =
        {w : ℝ | w ≤ δ ^ 2 - s} := by
      ext w; simp [le_sub_iff_add_le]
    dsimp only; rw [hpre_s, Measure.real]
  rw [h_lhs, h_rhs, mul_comm, ← integral_const_mul]
  have hint_left : Integrable (fun s : ℝ ↦ ∫ w in {w : ℝ | w ≤ δ ^ 2 - s}, w ∂(P.map Z1))
      (P.map Z2) :=
    hint_ind.integral_prod_right.congr (Filter.Eventually.of_forall fun s ↦
      slice_fst_indicator_integral (P.map Z1) (δ ^ 2) s)
  have hint_right : Integrable (fun s : ℝ ↦ (⟪G.y - x, φ j⟫_ℝ ^ 2 + G.lam j) *
      (P.map Z1).real {w : ℝ | w ≤ δ ^ 2 - s}) (P.map Z2) := by
    refine Integrable.const_mul ?_ _
    have hmeas_s : Measurable fun s : ℝ ↦ (P.map Z1).real {w : ℝ | w ≤ δ ^ 2 - s} := by
      have hpre_s : (fun s : ℝ ↦ (P.map Z1).real {w : ℝ | w ≤ δ ^ 2 - s}) =
          (fun s : ℝ ↦
            ((P.map Z1) ((fun w : ℝ ↦ (w, s)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ≤ δ ^ 2})).toReal) := by
        ext s
        have hsec : (fun w : ℝ ↦ (w, s)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ≤ δ ^ 2} =
            {w : ℝ | w ≤ δ ^ 2 - s} := by
          ext w; simp [le_sub_iff_add_le]
        rw [hsec, Measure.real]
      rw [hpre_s]; exact (measurable_measure_prodMk_right hset_prod).ennreal_toReal
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas_s.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg, Measure.real]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (subset_univ _)).trans_eq measure_univ)).trans_eq (by simp)
  refine integral_mono hint_left hint_right fun s ↦ ?_
  have h1d := setIntegral_le_integral_mul_measureReal_of_nonneg hZ1_meas
    (coordSqTerm_nonneg G x j) hZ1_int (δ ^ 2 - s)
  have hset_s : MeasurableSet {w : ℝ | w ≤ δ ^ 2 - s} :=
    measurableSet_le measurable_id measurable_const
  have hlhs_s : ∫ w in {w : ℝ | w ≤ δ ^ 2 - s}, w ∂(P.map Z1) =
      ∫ ω in {ω | Z1 ω ≤ δ ^ 2 - s}, Z1 ω ∂P :=
    setIntegral_map hset_s aestronglyMeasurable_id hZ1_meas.aemeasurable
  have hrhs_s : (P.map Z1).real {w : ℝ | w ≤ δ ^ 2 - s} = P.real {ω | Z1 ω ≤ δ ^ 2 - s} := by
    rw [Measure.real_def, Measure.map_apply hZ1_meas hset_s, Measure.real_def]; rfl
  rw [← hlhs_s, ← hrhs_s, integral_coordSqTerm] at h1d
  exact h1d

/-- Section 4 exponential tail covariance bound (eq. (4.2) in the Gaussian setting): if
$\langle y - x, \varphi_j \rangle^2 / \lambda_j \le c_2^* \delta^2$ and
$\sum_{j=0}^\infty \exp(C_{\Gamma, 1} (j + 1)^\gamma) \lambda_j \le C_{\Gamma, 2}^*$ with
$(1 + c_2^* \delta^2) C_{\Gamma, 2}^* \le C_{\Gamma, 2}$, then
$\sum_{j=0}^\infty \exp(C_{\Gamma, 1} (j + 1)^\gamma)
\langle \varphi_j, \Gamma_{\mathcal{N}} \varphi_j \rangle \le C_{\Gamma, 2}$. -/
theorem gaussian_hasExpTailCovariance {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : HilbertBasis ℕ ℝ H} (G : GaussianCovariateData P φ) (x : H) (δ : ℝ)
    (hpos : 0 < P.real (G.X₁ ⁻¹' localBall x δ))
    {c₂Star C_Γ1 C_Γ2Star C_Γ2 γ : ℝ} (hc₂Star : 0 ≤ c₂Star)
    (hz : ∀ j : ℕ, ⟪G.y - x, φ j⟫_ℝ ^ 2 / G.lam j ≤ c₂Star * δ ^ 2)
    (hsumm : Summable fun j : ℕ ↦ Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * G.lam j)
    (hlam_tail : ∑' j : ℕ, Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * G.lam j ≤ C_Γ2Star)
    (hconst : (1 + c₂Star * δ ^ 2) * C_Γ2Star ≤ C_Γ2) :
    ∑' j : ℕ, Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) *
        ⟪φ j, condCovOp P x δ G.X₁ (φ j)⟫_ℝ ≤ C_Γ2 := by
  have hterm : ∀ j : ℕ,
      Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * ⟪φ j, condCovOp P x δ G.X₁ (φ j)⟫_ℝ ≤
        (1 + c₂Star * δ ^ 2) * (Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * G.lam j) := by
    intro j
    have h1 := inner_condCovOp_basis_le_of_gaussian G x δ hpos j
    have h2 : ⟪G.y - x, φ j⟫_ℝ ^ 2 ≤ c₂Star * δ ^ 2 * G.lam j :=
      (div_le_iff₀ (G.lam_pos j)).mp (hz j)
    have hexp_pos : 0 ≤ Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) := (Real.exp_pos _).le
    calc
      Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * ⟪φ j, condCovOp P x δ G.X₁ (φ j)⟫_ℝ
        ≤ Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * (⟪G.y - x, φ j⟫_ℝ ^ 2 + G.lam j) :=
          mul_le_mul_of_nonneg_left h1 hexp_pos
      _ ≤ Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * (c₂Star * δ ^ 2 * G.lam j + G.lam j) := by
          gcongr
      _ = (1 + c₂Star * δ ^ 2) * (Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * G.lam j) := by ring
  have hnonneg : ∀ j : ℕ,
      0 ≤ Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * ⟪φ j, condCovOp P x δ G.X₁ (φ j)⟫_ℝ := by
    intro j
    refine mul_nonneg (Real.exp_pos _).le ?_
    rw [inner_condCovOp_basis P x δ G.measurable_X₁ φ j]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (setIntegral_nonneg (G.measurable_X₁ (measurableSet_localBall x δ)) fun ω _ ↦ sq_nonneg _)
  have hsumm_lhs : Summable fun j : ℕ ↦
      Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * ⟪φ j, condCovOp P x δ G.X₁ (φ j)⟫_ℝ :=
    Summable.of_nonneg_of_le hnonneg hterm (hsumm.mul_left _)
  calc
    ∑' j : ℕ, Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * ⟪φ j, condCovOp P x δ G.X₁ (φ j)⟫_ℝ
      ≤ ∑' j : ℕ, (1 + c₂Star * δ ^ 2) * (Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * G.lam j) :=
        hsumm_lhs.tsum_le_tsum hterm (hsumm.mul_left _)
    _ = (1 + c₂Star * δ ^ 2) * ∑' j : ℕ, Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * G.lam j :=
        tsum_mul_left
    _ ≤ (1 + c₂Star * δ ^ 2) * C_Γ2Star :=
        mul_le_mul_of_nonneg_left hlam_tail (by positivity)
    _ ≤ C_Γ2 := hconst

end ConditionalCovariance

end Papers.arxiv_2504_05819
