module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Liao, Deanna Needell, Hayden
   Schaeffer, "Cauchy Random Features for Operator Learning in Sobolev Space", arXiv:2503.00300
   (v2), https://arxiv.org/abs/2503.00300. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00300.OperatorLearningRateTheorem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Nonlinear Probabilistic Non-Vacuity Witness for Operator Learning

Constructs a concrete nonlinear Lipschitz operator `G w = (sin ‖w‖) • φ₀` on `L²([0, 1/4])` with
Cauchy random-feature encoders and decoders and proves that every hypothesis of Theorem 4.3
(`\label{OL_error}`, `probReal_norm_sub_rfOperator_rate_gt_le_on_event`) holds jointly with
rate-satisfied good-Lipschitz event probability at least `1 / 2`. Proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2503_00300.exists_nondegenerate_operatorLearning_rate_witness`

## Source correspondence

- `main.tex` (`arXiv:2503.00300v2`), Section `\ref{Sec:Operator}`,
  Theorem `\ref{OL_error}` (Eq. (22)): intended-domain joint-satisfiability and non-degeneracy
  witness.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2503_00300

/-! ### Probabilistic nonlinear non-vacuity witness -/

section NonVacuityWitness

private noncomputable def scaledKernelSpec (c : ℝ) : CauchyFeatureSpec 1 128 where
  toFun x := (c * laplaceKernel 1 128 x 0 : ℂ)
  fourierDensity ω := (c : ℂ) * (tensorCauchyPDFReal 1 128 ω : ℂ)
  measurable_fourierDensity := by fun_prop
  integrable_ratio_sq := by
    have hγ : (128 : ℝ≥0) ≠ 0 := by norm_num
    have hcongr : (fun ω : Fin 1 → ℝ ↦ ‖featureRatio 1 128
        (fun ω' ↦ (c : ℂ) * (tensorCauchyPDFReal 1 128 ω' : ℂ)) ω‖ ^ 2) =
        fun _ ↦ ‖(c : ℂ)‖ ^ 2 := funext fun ω ↦ by
      rw [featureRatio_def, mul_div_cancel_right₀ _
        (Complex.ofReal_ne_zero.mpr (tensorCauchyPDFReal_pos (d := 1) hγ ω).ne')]
    rw [hcongr]; exact integrable_const _
  repr_eq x := by
    have hγ : (128 : ℝ≥0) ≠ 0 := by norm_num
    have hcongr : (fun ω : Fin 1 → ℝ ↦ featureRatio 1 128
          (fun ω' ↦ (c : ℂ) * (tensorCauchyPDFReal 1 128 ω' : ℂ)) ω *
          Complex.exp (Complex.I * ∑ j : Fin 1, (ω j : ℂ) * (x j : ℂ))) = fun ω ↦ (c : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin 1, (ω j : ℂ) * ((x j : ℂ) - ((0 : Fin 1 → ℝ) j : ℂ))) :=
      funext fun ω ↦ by
        rw [featureRatio_def, mul_div_cancel_right₀ _
          (Complex.ofReal_ne_zero.mpr (tensorCauchyPDFReal_pos (d := 1) hγ ω).ne')]; simp
    rw [hcongr, integral_const_mul,
      integral_exp_inner_sub_tensorCauchyMeasure hγ x (0 : Fin 1 → ℝ), ← Complex.ofReal_mul]

private lemma scaledKernelSpec_apply (c : ℝ) (x : Fin 1 → ℝ) :
    scaledKernelSpec c x = (c * laplaceKernel 1 128 x 0 : ℂ) := rfl

private lemma rhoNormSq_scaledKernelSpec (c : ℝ) :
    rhoNormSq 1 128 (scaledKernelSpec c).fourierDensity = c ^ 2 := by
  have hγ : (128 : ℝ≥0) ≠ 0 := by norm_num
  have hcongr : (fun ω : Fin 1 → ℝ ↦
      ‖featureRatio 1 128 (scaledKernelSpec c).fourierDensity ω‖ ^ 2) = fun _ ↦ c ^ 2 :=
    funext fun ω ↦ by
      dsimp only [scaledKernelSpec]
      rw [featureRatio_def, mul_div_cancel_right₀ _
        (Complex.ofReal_ne_zero.mpr (tensorCauchyPDFReal_pos (d := 1) hγ ω).ne'),
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [rhoNormSq_def, hcongr, integral_const, probReal_univ, one_smul]

private lemma cauchySpecLp_scaledKernelSpec (c : ℝ) {D : Set (Fin 1 → ℝ)}
    (hD_fin : volume D ≠ ⊤) :
    cauchySpecLp (scaledKernelSpec c) hD_fin =
      (c : ℂ) • cauchySpecLp (scaledKernelSpec 1) hD_fin := by
  ext1
  filter_upwards [cauchySpecLp_coeFn (scaledKernelSpec c) hD_fin,
    Lp.coeFn_smul (c : ℂ) (cauchySpecLp (scaledKernelSpec 1) hD_fin),
    cauchySpecLp_coeFn (scaledKernelSpec 1) hD_fin] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, scaledKernelSpec_apply, scaledKernelSpec_apply]
  simp

private lemma tan_ge_self_on_Ico {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < Real.pi / 2) :
    u ≤ Real.tan u := by
  have hcos : ∀ x ∈ Set.Ico 0 (Real.pi / 2), 0 < Real.cos x :=
    fun x hx ↦ Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hmono : MonotoneOn (fun t ↦ Real.tan t - t) (Set.Ico 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 (Real.pi / 2)) ?_ ?_ ?_
    · exact fun x hx ↦ ((Real.hasDerivAt_tan (hcos x hx).ne').sub
        (hasDerivAt_id x)).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ico] at hx
      exact ((Real.hasDerivAt_tan (hcos x (Set.Ioo_subset_Ico_self hx)).ne').sub
        (hasDerivAt_id x)).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Ico] at hx
      have hc := hcos x (Set.Ioo_subset_Ico_self hx)
      have hd : HasDerivAt (fun t ↦ Real.tan t - t) ((Real.cos x ^ 2)⁻¹ - 1) x :=
        ((Real.hasDerivAt_tan hc.ne').sub (hasDerivAt_id x)).congr_deriv (by simp [one_div])
      rw [hd.deriv]
      have hle : Real.cos x ^ 2 ≤ 1 := by
        linarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x)]
      rw [← one_div]
      linarith [(one_le_div (sq_pos_of_pos hc)).mpr hle]
  have h0 := hmono ⟨le_rfl, Real.pi_div_two_pos⟩ ⟨hu0, hu1⟩ hu0
  simp only [Real.tan_zero, sub_zero] at h0; linarith

private lemma probReal_abs_gt_cauchyMeasure_le {γ : ℝ≥0} (hγ : γ ≠ 0) {R : ℝ} (hR : 0 < R) :
    (cauchyMeasure 0 γ).real {x : ℝ | R < |x|} ≤ (γ : ℝ) / R := by
  have hγpos : (0 : ℝ) < γ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ)
  let u := Real.pi / 2 - Real.arctan (R / (γ : ℝ))
  have hu_le : u ≤ (γ : ℝ) / R := by
    have htan_u : Real.tan u = (γ : ℝ) / R := by
      dsimp only [u]; rw [Real.tan_pi_div_two_sub, Real.tan_arctan, inv_div]
    exact (tan_ge_self_on_Ico (sub_nonneg.mpr (Real.arctan_lt_pi_div_two _).le)
      (sub_lt_self _ (Real.arctan_pos.mpr (div_pos hR hγpos)))).trans_eq htan_u
  have htail_pos : (cauchyMeasure 0 γ).real (Set.Iic R)ᶜ ≤ ((γ : ℝ) / R) / Real.pi := by
    rw [measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 hγ R, sub_zero,
      show 1 - (1 / 2 + Real.arctan (R / (γ : ℝ)) / Real.pi) = u / Real.pi by
        dsimp only [u]; field_simp [Real.pi_ne_zero]; ring]
    exact div_le_div_of_nonneg_right hu_le Real.pi_pos.le
  have htail_neg : (cauchyMeasure 0 γ).real (Set.Iic (-R)) ≤ ((γ : ℝ) / R) / Real.pi := by
    rw [← cdf_eq_real, TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 hγ (-R),
      sub_zero, neg_div, Real.arctan_neg,
      show 1 / 2 + -Real.arctan (R / (γ : ℝ)) / Real.pi = u / Real.pi by
        dsimp only [u]; field_simp [Real.pi_ne_zero]; ring]
    exact div_le_div_of_nonneg_right hu_le Real.pi_pos.le
  have hsub : {x : ℝ | R < |x|} ⊆ (Set.Iic R)ᶜ ∪ Set.Iic (-R) := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_Iic, not_le] at hx ⊢
    rcases le_or_gt 0 x with h | h
    · left; rwa [abs_of_nonneg h] at hx
    · right; rw [abs_of_neg h] at hx; linarith
  calc (cauchyMeasure 0 γ).real {x : ℝ | R < |x|}
      ≤ (cauchyMeasure 0 γ).real ((Set.Iic R)ᶜ ∪ Set.Iic (-R)) := measureReal_mono hsub
    _ ≤ (cauchyMeasure 0 γ).real (Set.Iic R)ᶜ + (cauchyMeasure 0 γ).real (Set.Iic (-R)) :=
        measureReal_union_le _ _
    _ ≤ ((γ : ℝ) / R) / Real.pi + ((γ : ℝ) / R) / Real.pi := add_le_add htail_pos htail_neg
    _ = ((γ : ℝ) / R) * (2 / Real.pi) := by ring
    _ ≤ ((γ : ℝ) / R) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one Real.pi_pos).mpr Real.two_le_pi) (by positivity)
    _ = (γ : ℝ) / R := mul_one _

private lemma iIndepFun_comp_measurePreserving {Ω Ω' ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {μ : Measure Ω'} {φ : Ω → Ω'}
    (hφ : MeasurePreserving φ P μ) {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {f : ∀ i, Ω' → β i} (hf_meas : ∀ i, Measurable (f i)) (hf : iIndepFun f μ) :
    iIndepFun (fun i ω ↦ f i (φ ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
  intro S sets hsets
  have hm_sets : ∀ i ∈ S, MeasurableSet (f i ⁻¹' sets i) :=
    fun i hi ↦ (hsets i hi).preimage (hf_meas i)
  let s := ⋂ i ∈ S, f i ⁻¹' sets i
  have hs_meas : MeasurableSet s := MeasurableSet.biInter S.countable_toSet hm_sets
  have hpre : (⋂ i ∈ S, (fun ω ↦ f i (φ ω)) ⁻¹' sets i) = φ ⁻¹' s := by ext ω; simp [s]
  rw [hpre, hφ.measure_preimage hs_meas.nullMeasurableSet, hf S hsets]
  exact Finset.prod_congr rfl fun i hi ↦ (hφ.measure_preimage (hm_sets i hi).nullMeasurableSet).symm

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun Prod.fst Prod.snd (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [show Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t from rfl, Measure.prod_prod,
    measurePreserving_fst.measure_preimage hs.nullMeasurableSet,
    measurePreserving_snd.measure_preimage ht.nullMeasurableSet]

private lemma probReal_not_all_coords_le_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N d : ℕ} {γ : ℝ≥0} (hγ : γ ≠ 0) {R : ℝ} (hR : 0 < R)
    {ωs : Fin N → Ω → Fin d → ℝ}
    (hlaw : ∀ k : Fin N, HasLaw (ωs k) (tensorCauchyMeasure d γ) P) :
    P.real {ω | ¬ ∀ (k : Fin N) (i : Fin d), |ωs k ω i| ≤ R} ≤
      (N : ℝ) * (d : ℝ) * ((γ : ℝ) / R) := by
  have hsub : {ω | ¬ ∀ (k : Fin N) (i : Fin d), |ωs k ω i| ≤ R} ⊆
      ⋃ p : Fin N × Fin d, {ω | R < |ωs p.1 ω p.2|} := fun ω hω ↦ by
    simpa only [Set.mem_ofPred_eq, not_forall, not_le, Set.mem_iUnion, Prod.exists] using hω
  have hpt : ∀ p : Fin N × Fin d, P.real {ω | R < |ωs p.1 ω p.2|} ≤ (γ : ℝ) / R := by
    intro ⟨k, i⟩
    have hlaw_ki : HasLaw (fun ω ↦ ωs k ω i) (cauchyMeasure 0 γ) P :=
      (measurePreserving_eval (fun _ : Fin d ↦ cauchyMeasure 0 γ) i).hasLaw.comp (hlaw k)
    have hset_meas : MeasurableSet {x : ℝ | R < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have heq : P.real {ω | R < |ωs k ω i|} = (cauchyMeasure 0 γ).real {x : ℝ | R < |x|} := by
      rw [Measure.real, Measure.real, ← hlaw_ki.map_eq,
        Measure.map_apply_of_aemeasurable hlaw_ki.aemeasurable hset_meas]; rfl
    rw [heq]; exact probReal_abs_gt_cauchyMeasure_le hγ hR
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine (Finset.sum_le_sum fun p _ ↦ hpt p).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]

private lemma continuous_matrixL2Norm {m n : ℕ} :
    Continuous (matrixL2Norm : Matrix (Fin m) (Fin n) ℂ → ℝ) := by
  rw [show (matrixL2Norm : Matrix (Fin m) (Fin n) ℂ → ℝ) =
      fun A ↦ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ from
    funext matrixL2Norm_def]
  let L : Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) :=
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
      map_add' := fun A B ↦ by ext x j; simp
      map_smul' := fun r A ↦ by ext x j; simp }
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional L)

private lemma measurableSet_gram_gt {Ω : Type*} [MeasurableSpace Ω] {d m N : ℕ} {η : ℝ}
    (xs : Fin m → Fin d → ℝ) {ωs : Fin N → Ω → Fin d → ℝ} (hωs : ∀ k, Measurable (ωs k)) :
    MeasurableSet {ω | 2 * η < matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
        (randomFeatureMatrix xs (fun k ↦ ωs k ω))ᴴ) - 1)} := by
  have hmat : Measurable (fun ω ↦ randomFeatureMatrix xs (fun k ↦ ωs k ω)) := by
    refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun k ↦ ?_
    simp_rw [randomFeatureMatrix_apply]
    refine Complex.continuous_exp.measurable.comp (measurable_const.mul (Finset.measurable_sum _
      fun r _ ↦ (Complex.measurable_ofReal.comp ((measurable_pi_apply r).comp (hωs k))).mul
        measurable_const))
  have hprod : Continuous (fun M : Matrix (Fin m) (Fin N) ℂ ↦ M * Mᴴ) :=
    continuous_id.matrix_mul continuous_id.matrix_conjTranspose
  have hsub : Continuous (fun M : Matrix (Fin m) (Fin N) ℂ ↦ (N : ℂ)⁻¹ • (M * Mᴴ) - 1) :=
    (hprod.const_smul (N : ℂ)⁻¹).sub continuous_const
  exact measurableSet_lt measurable_const ((continuous_matrixL2Norm.comp hsub).measurable.comp hmat)

private lemma measurable_matrix_inv_complex {m : ℕ} :
    Measurable (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M⁻¹) := by
  rw [show (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M⁻¹) =
      fun M ↦ Ring.inverse M.det • M.adjugate from funext Matrix.inv_def]
  simp_rw [Ring.inverse_eq_inv']
  exact (measurable_inv.comp continuous_id.matrix_det.measurable).smul
    continuous_id.matrix_adjugate.measurable

private lemma measurable_norm_rfRecoveryLp_pointEval {d n N : ℕ} {γ : ℝ≥0}
    {D : Set (Fin d → ℝ)} (hD_fin : volume D ≠ ⊤)
    (xs : Fin n → Fin d → ℝ) (u_spec : CauchyFeatureSpec d γ) :
    Measurable (fun ξ : Fin N → Fin d → ℝ ↦
      ‖rfRecoveryLp xs ξ hD_fin (pointEvalSample xs u_spec)‖) := by
  let z := pointEvalSample xs u_spec
  have h0_pt : ∀ (ξ : Fin N → Fin d → ℝ) (y : Fin d → ℝ), rfRecovery xs ξ 0 y = 0 :=
    fun ξ y ↦ by rw [rfRecovery_apply]; simp
  have h0 : ∀ ξ : Fin N → Fin d → ℝ, rfRecoveryLp xs ξ hD_fin 0 = 0 := fun ξ ↦ by
    ext1
    filter_upwards [rfRecoveryLp_coeFn xs ξ hD_fin 0,
      Lp.coeFn_zero ℂ 2 ((volume : Measure (Fin d → ℝ)).restrict D)] with y hy1 hy2
    rw [hy1, hy2, Pi.zero_apply, h0_pt]
  have hsq : ∀ ξ : Fin N → Fin d → ℝ,
      ‖rfRecoveryLp xs ξ hD_fin z‖ ^ 2 = ∫ y in D, ‖rfRecovery xs ξ z y‖ ^ 2 := fun ξ ↦ by
    have h := norm_rfRecoveryLp_sub_sq_eq xs ξ hD_fin z 0
    rwa [h0 ξ, sub_zero, show (fun y ↦ ‖rfRecovery xs ξ z y - rfRecovery xs ξ 0 y‖ ^ 2) =
      fun y ↦ ‖rfRecovery xs ξ z y‖ ^ 2 by ext y; rw [h0_pt, sub_zero]] at h
  rw [show (fun ξ : Fin N → Fin d → ℝ ↦ ‖rfRecoveryLp xs ξ hD_fin z‖) =
      fun ξ ↦ Real.sqrt (∫ y in D, ‖rfRecovery xs ξ z y‖ ^ 2) from
    funext fun ξ ↦ by rw [← hsq ξ, Real.sqrt_sq (norm_nonneg _)]]
  let μ : Measure (Fin d → ℝ) := (volume : Measure (Fin d → ℝ)).restrict D
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hD_fin.lt_top⟩
  have hrfm : Measurable (fun ξ : Fin N → Fin d → ℝ ↦ randomFeatureMatrix xs ξ) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun k ↦ by
      simp_rw [randomFeatureMatrix_apply]
      exact Complex.continuous_exp.measurable.comp (measurable_const.mul (Finset.measurable_sum _
        fun i _ ↦ (Complex.measurable_ofReal.comp
          ((measurable_pi_apply i).comp (measurable_pi_apply k))).mul measurable_const))
  have hMP : Measurable (fun ξ : Fin N → Fin d → ℝ ↦
      moorePenroseMatrix (randomFeatureMatrix xs ξ)) := by
    have hinv : Measurable (fun ξ : Fin N → Fin d → ℝ ↦
        (randomFeatureMatrix xs ξ * (randomFeatureMatrix xs ξ)ᴴ)⁻¹) :=
      measurable_matrix_inv_complex.comp
        ((continuous_id.matrix_mul continuous_id.matrix_conjTranspose).measurable.comp hrfm)
    simp_rw [moorePenroseMatrix_def]
    refine measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.measurable_sum _ fun c _ ↦
      (Complex.continuous_conj.measurable.comp
        ((measurable_pi_apply a).comp ((measurable_pi_apply c).comp hrfm))).mul
        ((measurable_pi_apply b).comp ((measurable_pi_apply c).comp hinv))
  have hjoint : StronglyMeasurable (Function.uncurry
      fun (ξ : Fin N → Fin d → ℝ) (y : Fin d → ℝ) ↦ ‖rfRecovery xs ξ z y‖ ^ 2) := by
    refine Measurable.stronglyMeasurable ?_
    change Measurable (fun p : (Fin N → Fin d → ℝ) × (Fin d → ℝ) ↦ ‖rfRecovery xs p.1 z p.2‖ ^ 2)
    simp_rw [rfRecovery_apply]
    refine (Finset.measurable_sum _ fun k _ ↦ ?_).norm.pow_const 2
    have hc : Measurable (fun p : (Fin N → Fin d → ℝ) × (Fin d → ℝ) ↦
        (moorePenroseMatrix (randomFeatureMatrix xs p.1) *ᵥ z.ofLp) k) := by
      simp_rw [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun i _ ↦
        (((measurable_pi_apply i).comp ((measurable_pi_apply k).comp hMP)).comp measurable_fst).mul
          measurable_const
    have hexp : Measurable (fun p : (Fin N → Fin d → ℝ) × (Fin d → ℝ) ↦
        Complex.exp (Complex.I * ∑ j : Fin d, (p.1 k j : ℂ) * (p.2 j : ℂ))) :=
      Complex.continuous_exp.measurable.comp (measurable_const.mul (Finset.measurable_sum _
        fun j _ ↦ (Complex.measurable_ofReal.comp
          ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp measurable_fst))).mul
          (Complex.measurable_ofReal.comp ((measurable_pi_apply j).comp measurable_snd))))
    exact hc.mul hexp
  exact hjoint.integral_prod_right.measurable.sqrt

private lemma norm_exp_I_sum_sub_exp_I_sum_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {ω : Fin d → ℝ} (hω : ∀ i : Fin d, |ω i| ≤ R) (u₁ u₂ : Fin d → ℝ) :
    ‖Complex.exp (Complex.I * ∑ i : Fin d, (ω i : ℂ) * (u₁ i : ℂ)) -
      Complex.exp (Complex.I * ∑ i : Fin d, (ω i : ℂ) * (u₂ i : ℂ))‖ ≤
      Real.sqrt d * R * euclidVecNorm (u₁ - u₂) := by
  let θ₁ : ℝ := ∑ i : Fin d, ω i * u₁ i
  let θ₂ : ℝ := ∑ i : Fin d, ω i * u₂ i
  have h1 : (∑ i : Fin d, (ω i : ℂ) * (u₁ i : ℂ)) = (θ₁ : ℂ) := by dsimp only [θ₁]; push_cast; rfl
  have h2 : (∑ i : Fin d, (ω i : ℂ) * (u₂ i : ℂ)) = (θ₂ : ℂ) := by dsimp only [θ₂]; push_cast; rfl
  rw [h1, h2]
  have hfact : Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ)) =
      Complex.exp (Complex.I * (θ₂ : ℂ)) * (Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, Complex.ofReal_sub]; ring_nf
  have hnorm1 : ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤
      |θ₁ - θ₂| := by
    rw [hfact, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ₁ - θ₂)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |u₁ i - u₂ i|)
  simp only [one_pow, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sq_abs] at hcs
  have hsum2 : ∑ i : Fin d, |u₁ i - u₂ i| ≤ Real.sqrt d * euclidVecNorm (u₁ - u₂) := by
    have hsq : (∑ i : Fin d, |u₁ i - u₂ i|) ^ 2 ≤ (Real.sqrt d * euclidVecNorm (u₁ - u₂)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), euclidVecNorm_sq, euclidVecNormSq_def]
      simpa [Pi.sub_apply] using hcs
    have hle := Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (euclidVecNorm_nonneg _))] at hle
  have hsum1 : |θ₁ - θ₂| ≤ R * ∑ i : Fin d, |u₁ i - u₂ i| := by
    dsimp only [θ₁, θ₂]; rw [← sum_sub_distrib, Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right (hω i) (abs_nonneg _)
  exact hnorm1.trans (hsum1.trans ((mul_le_mul_of_nonneg_left hsum2 hR).trans_eq (by ring)))

private lemma norm_rfSum_sub_le {d N : ℕ} {R : ℝ} (hR : 0 ≤ R) (a : Fin N → ℂ)
    (ωs : Fin N → Fin d → ℝ) (hωs : ∀ (k : Fin N) (i : Fin d), |ωs k i| ≤ R)
    (x₁ x₂ : Fin d → ℝ) :
    ‖∑ k : Fin N, a k * Complex.exp (Complex.I * ∑ j : Fin d, (ωs k j : ℂ) * (x₁ j : ℂ)) -
      ∑ k : Fin N, a k * Complex.exp (Complex.I * ∑ j : Fin d, (ωs k j : ℂ) * (x₂ j : ℂ))‖ ≤
      (∑ k : Fin N, ‖a k‖) * (Real.sqrt d * R * euclidVecNorm (x₁ - x₂)) := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_exp_I_sum_sub_exp_I_sum_le hR (hωs k) x₁ x₂) (norm_nonneg _)

private lemma norm_rfRecoveryLp_sub_le_of_gram {d m N : ℕ}
    (ys : Fin m → Fin d → ℝ) (ωs : Fin N → Fin d → ℝ) {D : Set (Fin d → ℝ)} (hD_fin : volume D ≠ ⊤)
    {η : ℝ} (hN : 0 < N) (hη1 : 2 * η < 1)
    (hgram : matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix ys ωs * (randomFeatureMatrix ys ωs).conjTranspose) - 1) ≤ 2 * η)
    (z₁ z₂ : EuclideanSpace ℂ (Fin m)) :
    ‖rfRecoveryLp ys ωs hD_fin z₁ - rfRecoveryLp ys ωs hD_fin z₂‖ ≤
      Real.sqrt (volume.real D / (1 - 2 * η)) * ‖z₁ - z₂‖ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1m2η : 0 < 1 - 2 * η := sub_pos.mpr hη1
  have hMP := matrixL2Norm_moorePenroseMatrix_sq_le hη1 hgram
  have hsq : ‖rfRecoveryLp ys ωs hD_fin z₁ - rfRecoveryLp ys ωs hD_fin z₂‖ ^ 2 ≤
      (volume.real D / (1 - 2 * η)) * ‖z₁ - z₂‖ ^ 2 := by
    rw [norm_rfRecoveryLp_sub_sq_eq ys ωs hD_fin z₁ z₂]
    refine (lintegral_norm_rfRecovery_sub_sq_le ys ωs hD_fin z₁ z₂).trans ?_
    have hfac : (N : ℝ) * volume.real D *
        matrixL2Norm (moorePenroseMatrix (randomFeatureMatrix ys ωs)) ^ 2 ≤
        volume.real D / (1 - 2 * η) := by
      calc (N : ℝ) * volume.real D *
            matrixL2Norm (moorePenroseMatrix (randomFeatureMatrix ys ωs)) ^ 2
          ≤ (N : ℝ) * volume.real D * ((N : ℝ) * (1 - 2 * η))⁻¹ :=
              mul_le_mul_of_nonneg_left hMP (by positivity)
        _ = volume.real D / (1 - 2 * η) := by field_simp [hN_pos.ne', h1m2η.ne']
    exact mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
  have hle := Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_mul (div_nonneg measureReal_nonneg h1m2η.le), Real.sqrt_sq (norm_nonneg _)] at hle

private lemma sum_norm_moorePenrose_mulVec_le {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {η M_bd : ℝ} (hN : 0 < N) (hη_le : 4 * η ≤ 1) (hM_bd : 0 ≤ M_bd)
    (hgram : matrixL2Norm ((N : ℂ)⁻¹ • (A * Aᴴ) - 1) ≤ 2 * η)
    (y : Fin M → ℂ) (hy : ∀ ℓ : Fin M, ‖y ℓ‖ ≤ M_bd) :
    ∑ k : Fin N, ‖(moorePenroseMatrix A *ᵥ y) k‖ ≤ Real.sqrt 2 * Real.sqrt M * M_bd := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hη1 : 2 * η < 1 := by linarith
  have h1m2η : 0 < 1 - 2 * η := sub_pos.mpr hη1
  have hMP := matrixL2Norm_moorePenroseMatrix_sq_le hη1 hgram
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖(moorePenroseMatrix A *ᵥ y) k‖)
  simp only [one_pow, one_mul, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hcs
  let y_vec : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 y
  have hy_sq : ‖y_vec‖ ^ 2 ≤ (M : ℝ) * M_bd ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum fun ℓ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hy ℓ) 2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmp2 : matrixL2Norm (moorePenroseMatrix A) ^ 2 ≤ 2 / (N : ℝ) := by
    refine hMP.trans ?_; rw [div_eq_mul_inv, mul_comm, mul_inv]
    exact mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ h1m2η).mpr (by linarith))
      (inv_nonneg.mpr hN_pos.le)
  have hc_sq : ∑ k : Fin N, ‖(moorePenroseMatrix A *ᵥ y) k‖ ^ 2 ≤
      2 / (N : ℝ) * (M : ℝ) * M_bd ^ 2 := by
    have hc1 : ∑ k : Fin N, ‖(moorePenroseMatrix A *ᵥ y) k‖ ^ 2 =
        ‖Matrix.toEuclideanLin (moorePenroseMatrix A) y_vec‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    calc ∑ k : Fin N, ‖(moorePenroseMatrix A *ᵥ y) k‖ ^ 2
        = ‖Matrix.toEuclideanLin (moorePenroseMatrix A) y_vec‖ ^ 2 := hc1
      _ ≤ (matrixL2Norm (moorePenroseMatrix A) * ‖y_vec‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_matrixL2Norm _ _) 2
      _ = matrixL2Norm (moorePenroseMatrix A) ^ 2 * ‖y_vec‖ ^ 2 := mul_pow _ _ 2
      _ ≤ (2 / (N : ℝ)) * ((M : ℝ) * M_bd ^ 2) :=
          mul_le_mul hmp2 hy_sq (sq_nonneg _) (by positivity)
      _ = 2 / (N : ℝ) * (M : ℝ) * M_bd ^ 2 := by ring
  have hsq : (∑ k : Fin N, ‖(moorePenroseMatrix A *ᵥ y) k‖) ^ 2 ≤
      (Real.sqrt 2 * Real.sqrt M * M_bd) ^ 2 := by
    refine hcs.trans ((mul_le_mul_of_nonneg_left hc_sq hN_pos.le).trans_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (Nat.cast_nonneg M)]
    field_simp [hN_pos.ne']
  have hle := Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_sq (by positivity)] at hle

private lemma isLipschitzOnSet_best_sub_trained_of_bound {d m N : ℕ} {γ : ℝ≥0}
    (f : CauchyFeatureSpec d γ) {B R η : ℝ} (D : Set (Fin d → ℝ))
    (hN : 0 < N) (hB : 0 ≤ B) (hR : 0 ≤ R) (hη_le : 4 * η ≤ 1)
    (hrho : rhoNormSq d γ f.fourierDensity ≤ B ^ 2)
    (xs : Fin m → Fin d → ℝ) (ωs : Fin N → Fin d → ℝ)
    (hωs : ∀ (k : Fin N) (i : Fin d), |ωs k i| ≤ R)
    (hgram : matrixL2Norm ((N : ℂ)⁻¹ •
      (randomFeatureMatrix xs ωs * (randomFeatureMatrix xs ωs).conjTranspose) - 1) ≤ 2 * η) :
    IsLipschitzOnSet D
      ((B * Real.sqrt N + Real.sqrt 2 * Real.sqrt m * B) * Real.sqrt d * R)
      (fun x ↦
        bestRFModel d γ f.fourierDensity
          (Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N) N ωs x -
        trainedRFModel ωs
          (minNormInterpolant (randomFeatureMatrix xs ωs) (fun j ↦ f (xs j))) x) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set T := Real.sqrt (rhoNormSq d γ f.fourierDensity) * Real.sqrt N
  have hT_le : T ≤ B * Real.sqrt N :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hB, hrho⟩) (Real.sqrt_nonneg N)
  have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
  set c := minNormInterpolant (randomFeatureMatrix xs ωs) (fun j ↦ f (xs j))
  have hc_sum : ∑ k : Fin N, ‖c k‖ ≤ Real.sqrt 2 * Real.sqrt m * B :=
    sum_norm_moorePenrose_mulVec_le (randomFeatureMatrix xs ωs) hN hη_le hB hgram _ fun j ↦
      (norm_cauchyFeatureSpec_le f (xs j)).trans
        (by rw [rhoNorm_def, Real.sqrt_le_iff]; exact ⟨hB, hrho⟩)
  have ha_sum : ∑ k : Fin N, ‖(N : ℂ)⁻¹ * truncLe d γ f.fourierDensity T (ωs k)‖ ≤
      B * Real.sqrt N := by
    have hsum : ∑ k : Fin N, ‖(N : ℂ)⁻¹ * truncLe d γ f.fourierDensity T (ωs k)‖ ≤
        ∑ _k : Fin N, (N : ℝ)⁻¹ * T := Finset.sum_le_sum fun k _ ↦ by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_truncLe_le_of_nonneg _ hT_nn _) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    exact hsum.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT_le (by positivity))
      (Nat.cast_nonneg N)).trans_eq (by field_simp [hN_pos.ne']))
  intro x₁ _ x₂ _
  have heuc : 0 ≤ euclidVecNorm (x₁ - x₂) := euclidVecNorm_nonneg _
  have h1 : ‖bestRFModel d γ f.fourierDensity T N ωs x₁ -
      bestRFModel d γ f.fourierDensity T N ωs x₂‖ ≤
      (B * Real.sqrt N) * (Real.sqrt d * R * euclidVecNorm (x₁ - x₂)) := by
    have hsum := norm_rfSum_sub_le hR (fun k ↦ (N : ℂ)⁻¹ * truncLe d γ f.fourierDensity T (ωs k))
      ωs hωs x₁ x₂
    simp_rw [mul_assoc, ← Finset.mul_sum, ← bestRFModel_apply] at hsum
    exact hsum.trans ((mul_le_mul_of_nonneg_right ha_sum (by positivity)).trans_eq (by ring))
  have h2 : ‖trainedRFModel ωs c x₁ - trainedRFModel ωs c x₂‖ ≤
      (Real.sqrt 2 * Real.sqrt m * B) * (Real.sqrt d * R * euclidVecNorm (x₁ - x₂)) := by
    have hsum := norm_rfSum_sub_le hR c ωs hωs x₁ x₂
    simp_rw [← trainedRFModel_apply] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_right hc_sum (by positivity))
  have htri : ‖(bestRFModel d γ f.fourierDensity T N ωs x₁ - trainedRFModel ωs c x₁) -
      (bestRFModel d γ f.fourierDensity T N ωs x₂ - trainedRFModel ωs c x₂)‖ ≤
      ‖bestRFModel d γ f.fourierDensity T N ωs x₁ - bestRFModel d γ f.fourierDensity T N ωs x₂‖ +
      ‖trainedRFModel ωs c x₁ - trainedRFModel ωs c x₂‖ := by
    simpa only [sub_sub_sub_comm] using norm_sub_le
      (bestRFModel d γ f.fourierDensity T N ωs x₁ - bestRFModel d γ f.fourierDensity T N ωs x₂)
      (trainedRFModel ωs c x₁ - trainedRFModel ωs c x₂)
  linarith [show (B * Real.sqrt N) * (Real.sqrt d * R * euclidVecNorm (x₁ - x₂)) +
      (Real.sqrt 2 * Real.sqrt m * B) * (Real.sqrt d * R * euclidVecNorm (x₁ - x₂)) =
      (B * Real.sqrt N + Real.sqrt 2 * Real.sqrt m * B) * Real.sqrt d * R *
        euclidVecNorm (x₁ - x₂) by ring]

private lemma isComponentLipschitzOnReal_vecRFModel_bar_of_bound {U : Type*} {M N n m : ℕ}
    {V : Type*} (G : U → V) (S_u : U → EuclideanSpace ℂ (Fin n))
    (S_v : V → EuclideanSpace ℂ (Fin m)) (R_u : EuclideanSpace ℂ (Fin n) → U)
    (u_train : Fin M → U) (ωs_u : Fin N → Fin n → ℝ) {R η M_bd : ℝ}
    (hN : 0 < N) (hR : 0 ≤ R) (hη_le : 4 * η ≤ 1) (hM_bd : 0 ≤ M_bd)
    (hωs : ∀ (k : Fin N) (i : Fin n), |ωs_u k i| ≤ R)
    (hgram : matrixL2Norm ((N : ℂ)⁻¹ •
      (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs_u *
        (complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs_u)ᴴ) - 1) ≤ 2 * η)
    (hbd : ∀ (ℓ : Fin M) (j : Fin m),
      ‖(reducedOperatorMap G S_v R_u (S_u (u_train ℓ))).ofLp j‖ ≤ M_bd) :
    IsComponentLipschitzOnReal (fun _ ↦ Real.sqrt 2 * Real.sqrt M * M_bd * Real.sqrt n * R)
      (vecRFModel ωs_u (barCoeffMatrix G S_u S_v R_u u_train ωs_u)) := by
  set A := complexFeatureMatrix (fun ℓ i ↦ (S_u (u_train ℓ)).ofLp i) ωs_u
  intro j u₁ u₂ hu₁ hu₂
  rw [vecRFModel_ofLp_apply, vecRFModel_ofLp_apply]
  let c := barCoeffMatrix G S_u S_v R_u u_train ωs_u j
  have hc_sum : ∑ k : Fin N, ‖c k‖ ≤ Real.sqrt 2 * Real.sqrt M * M_bd :=
    sum_norm_moorePenrose_mulVec_le A hN hη_le hM_bd hgram _ (fun ℓ ↦ hbd ℓ j)
  let r₁ : Fin n → ℝ := fun i ↦ (u₁.ofLp i).re
  let r₂ : Fin n → ℝ := fun i ↦ (u₂.ofLp i).re
  have hr₁ : ∀ i : Fin n, u₁.ofLp i = (r₁ i : ℂ) := fun i ↦ Complex.ext rfl (by simp [hu₁ i])
  have hr₂ : ∀ i : Fin n, u₂.ofLp i = (r₂ i : ℂ) := fun i ↦ Complex.ext rfl (by simp [hu₂ i])
  have hnorm_u : euclidVecNorm (r₁ - r₂) = ‖u₁ - u₂‖ := by
    rw [euclidVecNorm_def, euclidVecNormSq_def]
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp ?_
    rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Pi.sub_apply, WithLp.ofLp_sub, Pi.sub_apply, hr₁ i, hr₂ i, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsum := norm_rfSum_sub_le hR c ωs_u hωs r₁ r₂
  simp_rw [← hr₁, ← hr₂, hnorm_u] at hsum
  exact hsum.trans ((mul_le_mul_of_nonneg_right hc_sum (by positivity)).trans_eq (by ring))

/-- **Intended-domain nonlinear probabilistic non-vacuity witness for Theorem 4.3.**
Constructs a concrete nonlinear Lipschitz operator `G w = (Real.sin ‖w‖ : ℂ) • φ₀` on
`L²([0, 1/4])`, bounded linear point-evaluation projections `S_u, S_v`, and random-feature Cauchy
spaces on a 3-fold product probability space `Ω` with `N = 100000`, `n = m = M = 9`, `δ = 1/1000`,
and `η = 1/4`, verifying strict nonlinearity, non-degeneracy, every hypothesis of
`probReal_norm_sub_rfOperator_rate_gt_le_on_event`, and `1 / 2 ≤ P.real {good rate ∧ Lipschitz}`.
-/
theorem exists_nondegenerate_operatorLearning_rate_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (D_U D_V : Set (Fin 1 → ℝ)) (hDu : IsCompact D_U) (_ : MeasurableSet D_U)
      (hDv : IsCompact D_V) (_ : MeasurableSet D_V)
      (xs ys : Fin 9 → Fin 1 → ℝ)
      (ωs_x : Fin 100000 → Ω → Fin 1 → ℝ)
      (ωs_y : Fin 100000 → Ω → Fin 1 → ℝ)
      (ωs_u : Fin 100000 → Ω → Fin 9 → ℝ)
      (G : Lp ℂ 2 ((volume : Measure (Fin 1 → ℝ)).restrict D_U) →
        Lp ℂ 2 ((volume : Measure (Fin 1 → ℝ)).restrict D_V))
      (S_u : Lp ℂ 2 ((volume : Measure (Fin 1 → ℝ)).restrict D_U) → EuclideanSpace ℂ (Fin 9))
      (S_v : Lp ℂ 2 ((volume : Measure (Fin 1 → ℝ)).restrict D_V) →L[ℝ] EuclideanSpace ℂ (Fin 9))
      (u_spec : CauchyFeatureSpec 1 128)
      (v_of : (Fin 100000 → Fin 1 → ℝ) → CauchyFeatureSpec 1 128)
      (u_train_spec : Fin 9 → CauchyFeatureSpec 1 128)
      (ur : Fin 9 → Fin 9 → ℝ)
      (U_set : Set (EuclideanSpace ℂ (Fin 9)))
      (L_G L_u L_v L_tr : ℝ) (L L_bar : Fin 9 → ℝ),
      0 ≤ L_G ∧ 0 ≤ L_u ∧ 0 ≤ L_v ∧ 0 ≤ L_tr ∧ (∀ j, 0 ≤ L j) ∧ (∀ j, 0 ≤ L_bar j) ∧
      G (cauchySpecLp u_spec hDu.measure_lt_top.ne) ≠ 0 ∧
      (∃ w₁ w₂, G (w₁ + w₂) ≠ G w₁ + G w₂) ∧
      S_u (cauchySpecLp u_spec hDu.measure_lt_top.ne) ≠ 0 ∧
      S_v (G (cauchySpecLp u_spec hDu.measure_lt_top.ne)) ≠ 0 ∧
      (∀ i : Fin 9, xs i ∈ D_U) ∧ IsSeparatedPoints (1 / 32 : ℝ) xs ∧
      (∀ j : Fin 9, ys j ∈ D_V) ∧ IsSeparatedPoints (1 / 32 : ℝ) ys ∧
      (56 * (1 / 4 : ℝ)⁻¹ ^ 2 * (9 : ℝ) * Real.log (2 * (9 : ℝ) / (1 / 1000 : ℝ)) ≤
        (100000 : ℝ)) ∧
      ((1 / 32 : ℝ)⁻¹ * Real.log ((9 : ℝ) / (1 / 4 : ℝ)) ≤ ((128 : ℝ≥0) : ℝ)) ∧
      ((1 / 9 : ℝ)⁻¹ * Real.log ((9 : ℝ) / (1 / 4 : ℝ)) ≤ ((36 : ℝ≥0) : ℝ)) ∧
      iIndepFun ωs_x P ∧ (∀ k, HasLaw (ωs_x k) (tensorCauchyMeasure 1 128) P) ∧
      iIndepFun ωs_y P ∧ (∀ k, HasLaw (ωs_y k) (tensorCauchyMeasure 1 128) P) ∧
      IndepFun (fun ω k ↦ ωs_x k ω) (fun ω k ↦ ωs_y k ω) P ∧
      iIndepFun ωs_u P ∧ (∀ k, HasLaw (ωs_u k) (tensorCauchyMeasure 9 36) P) ∧
      IsLipschitzOperator L_G G ∧
      rhoNormSq 1 128 u_spec.fourierDensity ≤ (1 : ℝ) ^ 2 ∧
      S_u (cauchySpecLp u_spec hDu.measure_lt_top.ne) = pointEvalSample xs u_spec ∧
      Measurable (Function.uncurry fun ξ ω' ↦ (v_of ξ).fourierDensity ω') ∧
      (∀ ξ, rhoNormSq 1 128 (v_of ξ).fourierDensity ≤ (1 : ℝ) ^ 2) ∧
      (∀ ξ, G (rfRecoveryLp xs ξ hDu.measure_lt_top.ne (pointEvalSample xs u_spec)) =
        cauchySpecLp (v_of ξ) hDv.measure_lt_top.ne) ∧
      (∀ ξ, S_v (cauchySpecLp (v_of ξ) hDv.measure_lt_top.ne) = pointEvalSample ys (v_of ξ)) ∧
      (∀ ℓ, rhoNormSq 1 128 (u_train_spec ℓ).fourierDensity ≤ (1 : ℝ) ^ 2) ∧
      (∀ ℓ, S_u (cauchySpecLp (u_train_spec ℓ) hDu.measure_lt_top.ne) =
        pointEvalSample xs (u_train_spec ℓ)) ∧
      (∀ ℓ i, (S_u (cauchySpecLp (u_train_spec ℓ) hDu.measure_lt_top.ne)).ofLp i =
        (ur ℓ i : ℂ)) ∧
      IsSeparatedPoints (1 / 9 : ℝ) ur ∧
      IsCompact U_set ∧
      S_u (cauchySpecLp u_spec hDu.measure_lt_top.ne) ∈ U_set ∧
      (∀ i : Fin 9, ((S_u (cauchySpecLp u_spec hDu.measure_lt_top.ne)).ofLp i).im = 0) ∧
      (1 / 2 : ℝ) ≤ P.real {ω |
        ‖G (cauchySpecLp u_spec hDu.measure_lt_top.ne) -
          rfOperatorSurrogate (rfRecoveryLp ys (fun k ↦ ωs_y k ω) hDv.measure_lt_top.ne)
            (vecRFModel (fun k ↦ ωs_u k ω)
              (hatCoeffMatrix S_u S_v
                (fun ℓ ↦ cauchySpecLp (u_train_spec ℓ) hDu.measure_lt_top.ne)
                (fun ℓ ↦ G (cauchySpecLp (u_train_spec ℓ) hDu.measure_lt_top.ne))
                (fun k ↦ ωs_u k ω)))
            S_u (cauchySpecLp u_spec hDu.measure_lt_top.ne)‖ ≤
          opRateBound 1 1 9 9 9 (volume.real D_U) (volume.real D_V) 1 1 1 (1 / 1000) (1 / 4)
            L_G ‖S_v‖ L_u L_v L_tr (⨆ j : Fin 9, (L j + L_bar j)) 100000
            (fillInDistance D_U xs) (fillInDistance D_V ys)
            (euclidFillInDistance U_set
              (fun ℓ ↦ S_u (cauchySpecLp (u_train_spec ℓ) hDu.measure_lt_top.ne))) ∧
        IsComponentLipschitzOnReal L
          (reducedOperatorMap G S_v (rfRecoveryLp xs (fun k ↦ ωs_x k ω) hDu.measure_lt_top.ne)) ∧
        IsComponentLipschitzOnReal L_bar
          (vecRFModel (fun k ↦ ωs_u k ω)
            (barCoeffMatrix G S_u S_v
              (rfRecoveryLp xs (fun k ↦ ωs_x k ω) hDu.measure_lt_top.ne)
              (fun ℓ ↦ cauchySpecLp (u_train_spec ℓ) hDu.measure_lt_top.ne)
              (fun k ↦ ωs_u k ω))) ∧
        IsLipschitzOnSet D_U L_u (fun x ↦
          bestRFModel 1 128 u_spec.fourierDensity
            (Real.sqrt (rhoNormSq 1 128 u_spec.fourierDensity) * Real.sqrt 100000) 100000
            (fun k ↦ ωs_x k ω) x -
          trainedRFModel (fun k ↦ ωs_x k ω)
            (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs_x k ω))
              (fun i ↦ u_spec (xs i))) x) ∧
        IsLipschitzOnSet D_V L_v (fun y ↦
          bestRFModel 1 128 (v_of (fun k ↦ ωs_x k ω)).fourierDensity
            (Real.sqrt (rhoNormSq 1 128 (v_of (fun k ↦ ωs_x k ω)).fourierDensity) *
              Real.sqrt 100000) 100000 (fun k ↦ ωs_y k ω) y -
          trainedRFModel (fun k ↦ ωs_y k ω)
            (minNormInterpolant (randomFeatureMatrix ys (fun k ↦ ωs_y k ω))
              (fun j ↦ v_of (fun k ↦ ωs_x k ω) (ys j))) y) ∧
        ∀ ℓ : Fin 9, IsLipschitzOnSet D_U L_tr (fun x ↦
          bestRFModel 1 128 (u_train_spec ℓ).fourierDensity
            (Real.sqrt (rhoNormSq 1 128 (u_train_spec ℓ).fourierDensity) *
              Real.sqrt 100000) 100000
            (fun k ↦ ωs_x k ω) x -
          trainedRFModel (fun k ↦ ωs_x k ω)
            (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs_x k ω))
              (fun i ↦ u_train_spec ℓ (xs i))) x)} := by
  let Ω := (Fin 100000 → Fin 1 → ℝ) × (Fin 100000 → Fin 1 → ℝ) × (Fin 100000 → Fin 9 → ℝ)
  let μX : Measure (Fin 100000 → Fin 1 → ℝ) := Measure.pi (fun _ ↦ tensorCauchyMeasure 1 128)
  let μY : Measure (Fin 100000 → Fin 1 → ℝ) := Measure.pi (fun _ ↦ tensorCauchyMeasure 1 128)
  let μU : Measure (Fin 100000 → Fin 9 → ℝ) := Measure.pi (fun _ ↦ tensorCauchyMeasure 9 36)
  let P : Measure Ω := μX.prod (μY.prod μU)
  let D : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (1 / 4)
  have hD_comp : IsCompact D := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hD_meas : MeasurableSet D := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hD_vol : volume D = ENNReal.ofReal (1 / 4) := by
    change (Measure.pi (fun _ : Fin 1 ↦ (volume : Measure ℝ))) D = ENNReal.ofReal (1 / 4)
    rw [Measure.pi_pi]; simp [Real.volume_Icc]
  have hD_fin : volume D ≠ ⊤ := by rw [hD_vol]; exact ENNReal.ofReal_ne_top
  let μD : Measure (Fin 1 → ℝ) := (volume : Measure (Fin 1 → ℝ)).restrict D
  have hμD_univ : μD Set.univ = ENNReal.ofReal (1 / 4) := by
    rw [Measure.restrict_apply_univ, hD_vol]
  have : IsFiniteMeasure μD := ⟨by rw [hμD_univ]; exact ENNReal.ofReal_lt_top⟩
  have hμD_ne : μD ≠ 0 := fun h0 ↦ by
    have : μD Set.univ = 0 := by simp [h0]
    rw [hμD_univ] at this
    exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 4)).ne' this
  let xs : Fin 9 → Fin 1 → ℝ := fun j _ ↦ (j : ℝ) / 32
  have hxs_mem : ∀ i : Fin 9, xs i ∈ D := fun i _ _ ↦ by
    have hi_le : (i : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    dsimp only [xs]
    exact ⟨by positivity, by linarith⟩
  have hsep_xs : IsSeparatedPoints (1 / 32 : ℝ) xs := by
    rw [isSeparatedPoints_iff]; intro j j' hj
    rw [euclidVecNorm_def, euclidVecNormSq_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.sqrt_sq_eq_abs, xs]
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with h | h
    · have hle : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have hle : (j' : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  let ωs_x : Fin 100000 → Ω → Fin 1 → ℝ := fun k ω ↦ ω.1 k
  let ωs_y : Fin 100000 → Ω → Fin 1 → ℝ := fun k ω ↦ ω.2.1 k
  let ωs_u : Fin 100000 → Ω → Fin 9 → ℝ := fun k ω ↦ ω.2.2 k
  let u_spec := scaledKernelSpec 1
  let φ₀ : Lp ℂ 2 μD := cauchySpecLp u_spec hD_fin
  have hφ₀_le : ‖φ₀‖ ≤ 1 / 2 := by
    have hae : ∀ᵐ x ∂μD, ‖(φ₀ : (Fin 1 → ℝ) → ℂ) x‖ ≤ 1 := by
      filter_upwards [cauchySpecLp_coeFn u_spec hD_fin] with x hx
      rw [hx]
      refine (norm_cauchyFeatureSpec_le u_spec x).trans ?_
      rw [rhoNorm_def, rhoNormSq_scaledKernelSpec]; norm_num
    have hbd := Lp.norm_le_of_ae_bound zero_le_one hae
    have hμ_r : (measureUnivNNReal μD : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * 1 = 1 / 2 := by
      have h1 : (measureUnivNNReal μD : ℝ) = 1 / 4 := by
        have h2 := congr_arg ENNReal.toReal (coe_measureUnivNNReal μD)
        rwa [hμD_univ, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by norm_num)] at h2
      rw [h1, ENNReal.toReal_ofNat, mul_one]
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    exact hbd.trans_eq hμ_r
  have hφ₀_ne : φ₀ ≠ 0 := by
    intro h0
    have : (ae μD).NeBot := ae_neBot.mpr hμD_ne
    have hφ_zero : ∀ᵐ x ∂μD, (φ₀ : (Fin 1 → ℝ) → ℂ) x = 0 := by
      filter_upwards [Lp.coeFn_zero ℂ 2 μD] with x hx
      rw [h0]; exact hx
    obtain ⟨x, hx1, hx2⟩ :=
      (Filter.Eventually.and (cauchySpecLp_coeFn u_spec hD_fin) hφ_zero).exists
    have hzero : u_spec x = 0 := hx1.symm.trans hx2
    dsimp only [u_spec, scaledKernelSpec] at hzero
    rw [← Complex.ofReal_mul, one_mul, laplaceKernel_def, Complex.ofReal_eq_zero] at hzero
    exact (Real.exp_pos _).ne' hzero
  have hφ₀_pos : 0 < ‖φ₀‖ := norm_pos_iff.mpr hφ₀_ne
  let G : Lp ℂ 2 μD → Lp ℂ 2 μD := fun w ↦ (Real.sin ‖w‖ : ℂ) • φ₀
  have hG_lip : IsLipschitzOperator ‖φ₀‖ G := fun w₁ w₂ ↦ by
    dsimp only [G]
    rw [← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg φ₀)
    have hsin := Real.lipschitzWith_sin.dist_le_mul ‖w₁‖ ‖w₂‖
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hsin
    exact hsin.trans (abs_norm_sub_norm_le w₁ w₂)
  let z₀ := pointEvalSample xs u_spec
  have hz₀_0 : z₀.ofLp 0 = 1 := by
    rw [pointEvalSample_ofLp_apply, scaledKernelSpec_apply, laplaceKernel_def]
    simp [xs]
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ one_ne_zero (α := ℂ) <| by
    simpa [hz₀_0] using congr_arg (fun z : EuclideanSpace ℂ (Fin 9) ↦ z.ofLp 0) h0
  let S_lin : Lp ℂ 2 μD →ₗ[ℝ] EuclideanSpace ℂ (Fin 9) :=
    { toFun := fun w ↦ (Complex.re (@inner ℂ _ _ φ₀ w) / ‖φ₀‖ ^ 2) • z₀
      map_add' := fun w₁ w₂ ↦ by simp [inner_add_right, add_div, add_smul]
      map_smul' := fun r w ↦ by
        simp only [RingHom.id_apply]
        rw [show r • w = (r : ℂ) • w from (algebraMap_smul ℂ r w).symm, inner_smul_right,
          Complex.re_ofReal_mul, mul_div_assoc, mul_smul] }
  let S_op : Lp ℂ 2 μD →L[ℝ] EuclideanSpace ℂ (Fin 9) :=
    S_lin.mkContinuous (‖z₀‖ / ‖φ₀‖) fun w ↦ by
      dsimp only [S_lin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖φ₀‖)]
      have h1 : |Complex.re (@inner ℂ _ _ φ₀ w)| ≤ ‖φ₀‖ * ‖w‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm φ₀ w)
      have h2 := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right h1 (sq_nonneg ‖φ₀‖)) (norm_nonneg z₀)
      refine h2.trans_eq ?_; field_simp [hφ₀_pos.ne']
  have hS_scaled : ∀ c : ℝ, S_op (cauchySpecLp (scaledKernelSpec c) hD_fin) =
      pointEvalSample xs (scaledKernelSpec c) := fun c ↦ by
    rw [cauchySpecLp_scaledKernelSpec c hD_fin]
    have h1 : S_op ((c : ℂ) • φ₀) = c • z₀ := by
      change (Complex.re (@inner ℂ _ _ φ₀ ((c : ℂ) • φ₀)) / ‖φ₀‖ ^ 2) • z₀ = c • z₀
      have hre : Complex.re (@inner ℂ _ _ φ₀ ((c : ℂ) • φ₀)) = c * ‖φ₀‖ ^ 2 := by
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
        simp [sq]
      rw [hre, mul_div_cancel_right₀ _ (pow_ne_zero 2 hφ₀_pos.ne')]
    rw [h1]; ext i
    rw [WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul,
      pointEvalSample_ofLp_apply, pointEvalSample_ofLp_apply,
      scaledKernelSpec_apply, scaledKernelSpec_apply, Complex.ofReal_one, one_mul]
  let v_of : (Fin 100000 → Fin 1 → ℝ) → CauchyFeatureSpec 1 128 :=
    fun ξ ↦ scaledKernelSpec (Real.sin ‖rfRecoveryLp xs ξ hD_fin z₀‖)
  let u_train_spec : Fin 9 → CauchyFeatureSpec 1 128 :=
    fun ℓ ↦ scaledKernelSpec (((ℓ : ℝ) + 1) / 9)
  let ur : Fin 9 → Fin 9 → ℝ := fun ℓ i ↦ (((ℓ : ℝ) + 1) / 9) * laplaceKernel 1 128 (xs i) 0
  have hGu_ne : G φ₀ ≠ 0 := by
    have hsin : 0 < Real.sin ‖φ₀‖ :=
      Real.sin_pos_of_pos_of_lt_pi hφ₀_pos (by linarith [hφ₀_le, Real.two_le_pi])
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hsin.ne') hφ₀_ne
  have hG_nl : ∃ w₁ w₂, G (w₁ + w₂) ≠ G w₁ + G w₂ := ⟨φ₀, φ₀, fun h ↦ by
    have heq : (Real.sin (2 * ‖φ₀‖) : ℂ) • φ₀ = ((2 * Real.sin ‖φ₀‖ : ℝ) : ℂ) • φ₀ := by
      dsimp only [G] at h
      rwa [show φ₀ + φ₀ = (2 : ℝ) • φ₀ from (two_smul ℝ φ₀).symm, norm_smul, Real.norm_ofNat,
        ← add_smul, ← Complex.ofReal_add, ← two_mul] at h
    have hs : Real.sin (2 * ‖φ₀‖) = 2 * Real.sin ‖φ₀‖ :=
      Complex.ofReal_injective (smul_left_injective ℂ hφ₀_ne heq)
    rw [Real.sin_two_mul] at hs
    have hsin : 0 < Real.sin ‖φ₀‖ :=
      Real.sin_pos_of_pos_of_lt_pi hφ₀_pos (by linarith [hφ₀_le, Real.two_le_pi])
    have hcos : Real.cos ‖φ₀‖ = 1 := by nlinarith
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hφ₀_pos.le, by linarith [hφ₀_le, Real.two_le_pi]⟩ hφ₀_pos
    rw [Real.cos_zero, hcos] at hlt; exact lt_irrefl 1 hlt⟩
  have hSu_ne : S_op φ₀ ≠ 0 := by
    rw [hS_scaled 1]; exact hz₀_ne
  have hSvGu_ne : S_op (G φ₀) ≠ 0 := by
    have hsin : 0 < Real.sin ‖φ₀‖ :=
      Real.sin_pos_of_pos_of_lt_pi hφ₀_pos (by linarith [hφ₀_le, Real.two_le_pi])
    have h1 : G φ₀ = cauchySpecLp (scaledKernelSpec (Real.sin ‖φ₀‖)) hD_fin := by
      rw [cauchySpecLp_scaledKernelSpec _ hD_fin]
    rw [h1, hS_scaled]
    intro h0
    have h00 : (Real.sin ‖φ₀‖ : ℂ) = 0 := by
      have h0' := congr_arg (fun z : EuclideanSpace ℂ (Fin 9) ↦ z.ofLp 0) h0
      rw [pointEvalSample_ofLp_apply, scaledKernelSpec_apply, laplaceKernel_def] at h0'
      simpa [xs] using h0'
    exact hsin.ne' (Complex.ofReal_eq_zero.mp h00)
  have hcondN : 56 * (1 / 4 : ℝ)⁻¹ ^ 2 * (9 : ℝ) * Real.log (2 * (9 : ℝ) / (1 / 1000 : ℝ)) ≤
      (100000 : ℝ) := by
    have hexp : (18000 : ℝ) < Real.exp 10 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (2.7 : ℝ) ^ (10 : ℕ) < (Real.exp 1) ^ (10 : ℕ) := by gcongr
      rw [← Real.exp_nat_mul] at h2; norm_num at h2 ⊢; linarith
    have hlog := (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 18000)).mpr hexp
    norm_num; nlinarith
  have hlog36 : Real.log 36 < 4 := by
    refine (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 36)).mpr ?_
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (2.7 : ℝ) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) := by gcongr
    rw [← Real.exp_nat_mul] at h2; norm_num at h2 ⊢; linarith
  have hcondγx : (1 / 32 : ℝ)⁻¹ * Real.log ((9 : ℝ) / (1 / 4 : ℝ)) ≤ ((128 : ℝ≥0) : ℝ) := by
    norm_num at hlog36 ⊢; linarith
  have hcondγu : (1 / 9 : ℝ)⁻¹ * Real.log ((9 : ℝ) / (1 / 4 : ℝ)) ≤ ((36 : ℝ≥0) : ℝ) := by
    norm_num at hlog36 ⊢; linarith
  have hmp_x : MeasurePreserving Prod.fst P μX := measurePreserving_fst
  have hmp_y : MeasurePreserving (fun ω : Ω ↦ ω.2.1) P μY :=
    measurePreserving_fst.comp measurePreserving_snd
  have hmp_u : MeasurePreserving (fun ω : Ω ↦ ω.2.2) P μU :=
    measurePreserving_snd.comp measurePreserving_snd
  have hind_x : iIndepFun ωs_x P := iIndepFun_comp_measurePreserving hmp_x measurable_pi_apply
    (iIndepFun_pi fun _ ↦ aemeasurable_id)
  have hlaw_x : ∀ k, HasLaw (ωs_x k) (tensorCauchyMeasure 1 128) P := fun k ↦
    ⟨((measurable_pi_apply k).comp measurable_fst).aemeasurable, by
      rw [show ωs_x k = (fun ξ : Fin 100000 → Fin 1 → ℝ ↦ ξ k) ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_pi_apply k) measurable_fst, hmp_x.map_eq,
        (measurePreserving_eval (fun _ ↦ tensorCauchyMeasure 1 128) k).map_eq]⟩
  have hind_y : iIndepFun ωs_y P := iIndepFun_comp_measurePreserving hmp_y measurable_pi_apply
    (iIndepFun_pi fun _ ↦ aemeasurable_id)
  have hy_meas : Measurable (fun ω : Ω ↦ ω.2.1) := measurable_fst.comp measurable_snd
  have hlaw_y : ∀ k, HasLaw (ωs_y k) (tensorCauchyMeasure 1 128) P := fun k ↦
    ⟨((measurable_pi_apply k).comp hy_meas).aemeasurable, by
      rw [show ωs_y k = (fun ξ : Fin 100000 → Fin 1 → ℝ ↦ ξ k) ∘ (fun ω : Ω ↦ ω.2.1) from rfl,
        ← Measure.map_map (measurable_pi_apply k) hy_meas, hmp_y.map_eq,
        (measurePreserving_eval (fun _ ↦ tensorCauchyMeasure 1 128) k).map_eq]⟩
  have h_indep_xy : IndepFun (fun ω k ↦ ωs_x k ω) (fun ω k ↦ ωs_y k ω) P :=
    (indepFun_fst_snd_prod μX (μY.prod μU)).comp measurable_id measurable_fst
  have hind_u : iIndepFun ωs_u P := iIndepFun_comp_measurePreserving hmp_u measurable_pi_apply
    (iIndepFun_pi fun _ ↦ aemeasurable_id)
  have hu_meas : Measurable (fun ω : Ω ↦ ω.2.2) := measurable_snd.comp measurable_snd
  have hlaw_u : ∀ k, HasLaw (ωs_u k) (tensorCauchyMeasure 9 36) P := fun k ↦
    ⟨((measurable_pi_apply k).comp hu_meas).aemeasurable, by
      rw [show ωs_u k = (fun ξ : Fin 100000 → Fin 9 → ℝ ↦ ξ k) ∘ (fun ω : Ω ↦ ω.2.2) from rfl,
        ← Measure.map_map (measurable_pi_apply k) hu_meas, hmp_u.map_eq,
        (measurePreserving_eval (fun _ ↦ tensorCauchyMeasure 9 36) k).map_eq]⟩
  have hv_meas : Measurable (Function.uncurry fun ξ ω' ↦ (v_of ξ).fourierDensity ω') := by
    change Measurable (fun p : (Fin 100000 → Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      (Real.sin ‖rfRecoveryLp xs p.1 hD_fin z₀‖ : ℂ) * (tensorCauchyPDFReal 1 128 p.2 : ℂ))
    exact (Complex.continuous_ofReal.measurable.comp (Real.continuous_sin.measurable.comp
      ((measurable_norm_rfRecoveryLp_pointEval hD_fin xs u_spec).comp measurable_fst))).mul
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_tensorCauchyPDFReal 1 128).comp measurable_snd))
  have hv_B : ∀ ξ, rhoNormSq 1 128 (v_of ξ).fourierDensity ≤ (1 : ℝ) ^ 2 := fun ξ ↦ by
    rw [rhoNormSq_scaledKernelSpec, one_pow]; exact Real.sin_sq_le_one _
  have hv_eq : ∀ ξ, G (rfRecoveryLp xs ξ hD_fin z₀) = cauchySpecLp (v_of ξ) hD_fin := fun ξ ↦ by
    dsimp only [G, v_of]; rw [cauchySpecLp_scaledKernelSpec _ hD_fin]
  have htr_B : ∀ ℓ, rhoNormSq 1 128 (u_train_spec ℓ).fourierDensity ≤ (1 : ℝ) ^ 2 := fun ℓ ↦ by
    rw [rhoNormSq_scaledKernelSpec, one_pow]
    have h0 : 0 ≤ (((ℓ : ℝ) + 1) / 9) := by positivity
    have h1 : (((ℓ : ℝ) + 1) / 9) ≤ 1 := by
      have : (ℓ : ℝ) + 1 ≤ 9 := by exact_mod_cast ℓ.isLt
      linarith
    nlinarith
  have hur_eq : ∀ (ℓ : Fin 9) (i : Fin 9),
      (S_op (cauchySpecLp (u_train_spec ℓ) hD_fin)).ofLp i = (ur ℓ i : ℂ) := fun ℓ i ↦ by
    rw [hS_scaled, pointEvalSample_ofLp_apply, scaledKernelSpec_apply, Complex.ofReal_mul]
  have hsep_ur : IsSeparatedPoints (1 / 9 : ℝ) ur := by
    rw [isSeparatedPoints_iff]; intro ℓ ℓ' hne
    have hk0 : |ur ℓ 0 - ur ℓ' 0| ≤ euclidVecNorm (fun r ↦ ur ℓ r - ur ℓ' r) := by
      rw [euclidVecNorm_def, euclidVecNormSq_def]
      refine (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt ?_)
      exact Finset.single_le_sum (f := fun j : Fin 9 ↦ (ur ℓ j - ur ℓ' j) ^ 2)
        (fun r _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 9))
    have hval0 : ∀ k : Fin 9, ur k 0 = ((k : ℝ) + 1) / 9 := fun k ↦ by
      dsimp only [ur]; rw [laplaceKernel_def]; simp [xs]
    refine le_trans ?_ hk0
    rw [hval0 ℓ, hval0 ℓ']
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have hle : (ℓ : ℝ) + 1 ≤ ℓ' := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have hle : (ℓ' : ℝ) + 1 ≤ ℓ := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  let L_u : ℝ :=
    (1 * Real.sqrt 100000 + Real.sqrt 2 * Real.sqrt 9 * 1) * Real.sqrt 1 * 1000000000
  let L : Fin 9 → ℝ := fun _ ↦ ‖S_op‖ * ‖φ₀‖ * Real.sqrt (volume.real D / (1 - 2 * (1 / 4 : ℝ)))
  let L_bar : Fin 9 → ℝ :=
    fun _ ↦ Real.sqrt 2 * Real.sqrt 9 * (‖S_op‖ * ‖φ₀‖) * Real.sqrt 9 * 1000000000
  have hLu_nn : 0 ≤ L_u := by positivity
  have hL_nn : ∀ j, 0 ≤ L j := fun _ ↦ by positivity
  have hL_bar_nn : ∀ j, 0 ≤ L_bar j := fun _ ↦ by positivity
  let B_gx : Set Ω := {ω | 2 * (1 / 4 : ℝ) < matrixL2Norm ((100000 : ℂ)⁻¹ •
    (randomFeatureMatrix xs (fun k ↦ ωs_x k ω) *
      (randomFeatureMatrix xs (fun k ↦ ωs_x k ω))ᴴ) - 1)}
  let B_gy : Set Ω := {ω | 2 * (1 / 4 : ℝ) < matrixL2Norm ((100000 : ℂ)⁻¹ •
    (randomFeatureMatrix xs (fun k ↦ ωs_y k ω) *
      (randomFeatureMatrix xs (fun k ↦ ωs_y k ω))ᴴ) - 1)}
  let B_gu : Set Ω := {ω | 2 * (1 / 4 : ℝ) < matrixL2Norm ((100000 : ℂ)⁻¹ •
    (randomFeatureMatrix ur (fun k ↦ ωs_u k ω) *
      (randomFeatureMatrix ur (fun k ↦ ωs_u k ω))ᴴ) - 1)}
  let B_cx : Set Ω := {ω | ¬ ∀ (k : Fin 100000) (i : Fin 1), |ωs_x k ω i| ≤ 1000000000}
  let B_cy : Set Ω := {ω | ¬ ∀ (k : Fin 100000) (i : Fin 1), |ωs_y k ω i| ≤ 1000000000}
  let B_cu : Set Ω := {ω | ¬ ∀ (k : Fin 100000) (i : Fin 9), |ωs_u k ω i| ≤ 1000000000}
  let E_bad : Set Ω := B_gx ∪ (B_gy ∪ (B_gu ∪ (B_cx ∪ (B_cy ∪ B_cu))))
  have hωx_m : ∀ k, Measurable (ωs_x k) := fun k ↦ (measurable_pi_apply k).comp measurable_fst
  have hωy_m : ∀ k, Measurable (ωs_y k) :=
    fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  have hωu_m : ∀ k, Measurable (ωs_u k) :=
    fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
  have hBc_m : ∀ {d : ℕ} (ωs : Fin 100000 → Ω → Fin d → ℝ), (∀ k, Measurable (ωs k)) →
      MeasurableSet {ω | ¬ ∀ (k : Fin 100000) (i : Fin d), |ωs k ω i| ≤ (1000000000 : ℝ)} :=
    fun ωs hωs ↦ by
      rw [show {ω | ¬ ∀ (k : Fin 100000) (i : Fin _), |ωs k ω i| ≤ (1000000000 : ℝ)} =
          (⋂ k, ⋂ i, {ω | |ωs k ω i| ≤ (1000000000 : ℝ)})ᶜ by ext ω; simp]
      exact (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun i ↦ measurableSet_le
        (continuous_abs.measurable.comp ((measurable_pi_apply i).comp (hωs k)))
        measurable_const).compl
  have hE_bad_m : MeasurableSet E_bad :=
    (measurableSet_gram_gt xs hωx_m).union ((measurableSet_gram_gt xs hωy_m).union
      ((measurableSet_gram_gt ur hωu_m).union ((hBc_m ωs_x hωx_m).union
        ((hBc_m ωs_y hωy_m).union (hBc_m ωs_u hωu_m)))))
  have hP_gx : P.real B_gx ≤ 1 / 1000 :=
    probReal_randomFeatureGram_sub_one_gt_le_of_fiftySix (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsep_xs hcondN hcondγx hind_x hlaw_x
  have hP_gy : P.real B_gy ≤ 1 / 1000 :=
    probReal_randomFeatureGram_sub_one_gt_le_of_fiftySix (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsep_xs hcondN hcondγx hind_y hlaw_y
  have hP_gu : P.real B_gu ≤ 1 / 1000 :=
    probReal_randomFeatureGram_sub_one_gt_le_of_fiftySix (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsep_ur hcondN hcondγu hind_u hlaw_u
  have hP_cx : P.real B_cx ≤ (100000 : ℝ) * 1 * (128 / 1000000000) :=
    (probReal_not_all_coords_le_le (γ := 128) (R := 1000000000)
      (by norm_num) (by norm_num) hlaw_x).trans_eq (by norm_num)
  have hP_cy : P.real B_cy ≤ (100000 : ℝ) * 1 * (128 / 1000000000) :=
    (probReal_not_all_coords_le_le (γ := 128) (R := 1000000000)
      (by norm_num) (by norm_num) hlaw_y).trans_eq (by norm_num)
  have hP_cu : P.real B_cu ≤ (100000 : ℝ) * 9 * (36 / 1000000000) :=
    (probReal_not_all_coords_le_le (γ := 36) (R := 1000000000)
      (by norm_num) (by norm_num) hlaw_u).trans_eq (by norm_num)
  have hP_bad : P.real E_bad ≤ 61 / 1000 := by
    have h1 := measureReal_union_le (μ := P) B_gx (B_gy ∪ (B_gu ∪ (B_cx ∪ (B_cy ∪ B_cu))))
    have h2 := measureReal_union_le (μ := P) B_gy (B_gu ∪ (B_cx ∪ (B_cy ∪ B_cu)))
    have h3 := measureReal_union_le (μ := P) B_gu (B_cx ∪ (B_cy ∪ B_cu))
    have h4 := measureReal_union_le (μ := P) B_cx (B_cy ∪ B_cu)
    have h5 := measureReal_union_le (μ := P) B_cy B_cu
    linarith
  have hP_good_compl : 939 / 1000 ≤ P.real E_badᶜ := by
    rw [measureReal_compl hE_bad_m, probReal_univ]; linarith
  let S_good : Set Ω := {ω |
      ‖G φ₀ -
        rfOperatorSurrogate (rfRecoveryLp xs (fun k ↦ ωs_y k ω) hD_fin)
          (vecRFModel (fun k ↦ ωs_u k ω)
            (hatCoeffMatrix S_op S_op (fun ℓ ↦ cauchySpecLp (u_train_spec ℓ) hD_fin)
              (fun ℓ ↦ G (cauchySpecLp (u_train_spec ℓ) hD_fin)) (fun k ↦ ωs_u k ω)))
          S_op φ₀‖ ≤
        opRateBound 1 1 9 9 9 (volume.real D) (volume.real D) 1 1 1 (1 / 1000) (1 / 4)
          ‖φ₀‖ ‖S_op‖ L_u L_u L_u (⨆ j : Fin 9, (L j + L_bar j)) 100000
          (fillInDistance D xs) (fillInDistance D xs)
          (euclidFillInDistance {S_op φ₀} (fun ℓ ↦ S_op (cauchySpecLp (u_train_spec ℓ) hD_fin))) ∧
      IsComponentLipschitzOnReal L
        (reducedOperatorMap G S_op (rfRecoveryLp xs (fun k ↦ ωs_x k ω) hD_fin)) ∧
      IsComponentLipschitzOnReal L_bar
        (vecRFModel (fun k ↦ ωs_u k ω)
          (barCoeffMatrix G S_op S_op (rfRecoveryLp xs (fun k ↦ ωs_x k ω) hD_fin)
            (fun ℓ ↦ cauchySpecLp (u_train_spec ℓ) hD_fin) (fun k ↦ ωs_u k ω))) ∧
      IsLipschitzOnSet D L_u (fun x ↦
        bestRFModel 1 128 u_spec.fourierDensity
          (Real.sqrt (rhoNormSq 1 128 u_spec.fourierDensity) * Real.sqrt 100000) 100000
          (fun k ↦ ωs_x k ω) x -
        trainedRFModel (fun k ↦ ωs_x k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs_x k ω))
            (fun i ↦ u_spec (xs i))) x) ∧
      IsLipschitzOnSet D L_u (fun y ↦
        bestRFModel 1 128 (v_of (fun k ↦ ωs_x k ω)).fourierDensity
          (Real.sqrt (rhoNormSq 1 128 (v_of (fun k ↦ ωs_x k ω)).fourierDensity) *
            Real.sqrt 100000) 100000 (fun k ↦ ωs_y k ω) y -
        trainedRFModel (fun k ↦ ωs_y k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs_y k ω))
            (fun j ↦ v_of (fun k ↦ ωs_x k ω) (xs j))) y) ∧
      ∀ ℓ : Fin 9, IsLipschitzOnSet D L_u (fun x ↦
        bestRFModel 1 128 (u_train_spec ℓ).fourierDensity
          (Real.sqrt (rhoNormSq 1 128 (u_train_spec ℓ).fourierDensity) *
            Real.sqrt 100000) 100000
          (fun k ↦ ωs_x k ω) x -
        trainedRFModel (fun k ↦ ωs_x k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs_x k ω))
            (fun i ↦ u_train_spec ℓ (xs i))) x)}
  let S_fail : Set Ω := {ω |
      opRateBound 1 1 9 9 9 (volume.real D) (volume.real D) 1 1 1 (1 / 1000) (1 / 4)
        ‖φ₀‖ ‖S_op‖ L_u L_u L_u (⨆ j : Fin 9, (L j + L_bar j)) 100000
        (fillInDistance D xs) (fillInDistance D xs)
        (euclidFillInDistance {S_op φ₀} (fun ℓ ↦ S_op (cauchySpecLp (u_train_spec ℓ) hD_fin))) <
      ‖G φ₀ -
        rfOperatorSurrogate (rfRecoveryLp xs (fun k ↦ ωs_y k ω) hD_fin)
          (vecRFModel (fun k ↦ ωs_u k ω)
            (hatCoeffMatrix S_op S_op (fun ℓ ↦ cauchySpecLp (u_train_spec ℓ) hD_fin)
              (fun ℓ ↦ G (cauchySpecLp (u_train_spec ℓ) hD_fin)) (fun k ↦ ωs_u k ω)))
          S_op φ₀‖ ∧
      IsComponentLipschitzOnReal L
        (reducedOperatorMap G S_op (rfRecoveryLp xs (fun k ↦ ωs_x k ω) hD_fin)) ∧
      IsComponentLipschitzOnReal L_bar
        (vecRFModel (fun k ↦ ωs_u k ω)
          (barCoeffMatrix G S_op S_op (rfRecoveryLp xs (fun k ↦ ωs_x k ω) hD_fin)
            (fun ℓ ↦ cauchySpecLp (u_train_spec ℓ) hD_fin) (fun k ↦ ωs_u k ω))) ∧
      IsLipschitzOnSet D L_u (fun x ↦
        bestRFModel 1 128 u_spec.fourierDensity
          (Real.sqrt (rhoNormSq 1 128 u_spec.fourierDensity) * Real.sqrt 100000) 100000
          (fun k ↦ ωs_x k ω) x -
        trainedRFModel (fun k ↦ ωs_x k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs_x k ω))
            (fun i ↦ u_spec (xs i))) x) ∧
      IsLipschitzOnSet D L_u (fun y ↦
        bestRFModel 1 128 (v_of (fun k ↦ ωs_x k ω)).fourierDensity
          (Real.sqrt (rhoNormSq 1 128 (v_of (fun k ↦ ωs_x k ω)).fourierDensity) *
            Real.sqrt 100000) 100000 (fun k ↦ ωs_y k ω) y -
        trainedRFModel (fun k ↦ ωs_y k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs_y k ω))
            (fun j ↦ v_of (fun k ↦ ωs_x k ω) (xs j))) y) ∧
      ∀ ℓ : Fin 9, IsLipschitzOnSet D L_u (fun x ↦
        bestRFModel 1 128 (u_train_spec ℓ).fourierDensity
          (Real.sqrt (rhoNormSq 1 128 (u_train_spec ℓ).fourierDensity) *
            Real.sqrt 100000) 100000
          (fun k ↦ ωs_x k ω) x -
        trainedRFModel (fun k ↦ ωs_x k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs_x k ω))
            (fun i ↦ u_train_spec ℓ (xs i))) x)}
  have hP_fail : P.real S_fail ≤ 6 * (1 / 1000) :=
    probReal_norm_sub_rfOperator_rate_gt_le_on_event hD_comp hD_meas hD_comp hD_meas (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (norm_nonneg φ₀) hLu_nn hLu_nn hLu_nn xs hxs_mem hsep_xs xs hxs_mem hsep_xs
      hcondN hcondγx hcondN hcondγx hcondN hcondγu hind_x hlaw_x hind_y hlaw_y h_indep_xy hind_u
      hlaw_u hG_lip S_op S_op u_spec (by rw [rhoNormSq_scaledKernelSpec]) (hS_scaled 1) v_of
      hv_meas hv_B hv_eq (fun ξ ↦ hS_scaled _) u_train_spec htr_B (fun ℓ ↦ hS_scaled _) ur hur_eq
      hsep_ur isCompact_singleton rfl (fun i ↦ by
        rw [hS_scaled, pointEvalSample_ofLp_apply, scaledKernelSpec_apply, ← Complex.ofReal_mul,
          Complex.ofReal_im])
      hL_nn hL_bar_nn
  have hsub_compl : E_badᶜ ⊆ S_good ∪ S_fail := by
    intro ω hω
    simp only [Set.mem_compl_iff, E_bad, Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt,
      not_not, B_gx, B_gy, B_gu, B_cx, B_cy, B_cu] at hω
    rcases hω with ⟨hgx, hgy, hgu, hcx, hcy, hcu⟩
    have hL1 : IsComponentLipschitzOnReal L
        (reducedOperatorMap G S_op (rfRecoveryLp xs (fun k ↦ ωs_x k ω) hD_fin)) := by
      intro j u₁ u₂ _ _
      rw [reducedOperatorMap_apply, reducedOperatorMap_apply, ← Pi.sub_apply, ← WithLp.ofLp_sub]
      refine (PiLp.norm_apply_le _ j).trans ?_
      rw [← map_sub S_op]
      refine (S_op.le_opNorm _).trans ?_
      have hG_b := hG_lip (rfRecoveryLp xs (fun k ↦ ωs_x k ω) hD_fin u₁)
        (rfRecoveryLp xs (fun k ↦ ωs_x k ω) hD_fin u₂)
      have hR_b := norm_rfRecoveryLp_sub_le_of_gram xs (fun k ↦ ωs_x k ω) hD_fin
        (by norm_num) (by norm_num) hgx u₁ u₂
      exact (mul_le_mul_of_nonneg_left (hG_b.trans (mul_le_mul_of_nonneg_left hR_b
        (norm_nonneg φ₀))) (norm_nonneg S_op)).trans_eq (by ring)
    have hL2 : IsComponentLipschitzOnReal L_bar (vecRFModel (fun k ↦ ωs_u k ω)
        (barCoeffMatrix G S_op S_op (rfRecoveryLp xs (fun k ↦ ωs_x k ω) hD_fin)
          (fun ℓ ↦ cauchySpecLp (u_train_spec ℓ) hD_fin) (fun k ↦ ωs_u k ω))) := by
      have hgu' : matrixL2Norm ((100000 : ℂ)⁻¹ • (complexFeatureMatrix
          (fun ℓ i ↦ (S_op (cauchySpecLp (u_train_spec ℓ) hD_fin)).ofLp i) (fun k ↦ ωs_u k ω) *
          (complexFeatureMatrix (fun ℓ i ↦ (S_op (cauchySpecLp (u_train_spec ℓ) hD_fin)).ofLp i)
            (fun k ↦ ωs_u k ω))ᴴ) - 1) ≤ 2 * (1 / 4 : ℝ) := by
        simpa only [show (fun ℓ i ↦ (S_op (cauchySpecLp (u_train_spec ℓ) hD_fin)).ofLp i) =
          fun ℓ i ↦ (ur ℓ i : ℂ) from funext fun ℓ ↦ funext fun i ↦ hur_eq ℓ i,
          complexFeatureMatrix_ofReal] using hgu
      refine isComponentLipschitzOnReal_vecRFModel_bar_of_bound G S_op S_op
        (rfRecoveryLp xs (fun k ↦ ωs_x k ω) hD_fin) (fun ℓ ↦ cauchySpecLp (u_train_spec ℓ) hD_fin)
        (fun k ↦ ωs_u k ω) (by norm_num) (by norm_num) (by norm_num)
        (by positivity) hcu hgu' fun ℓ j ↦ ?_
      rw [reducedOperatorMap_apply]
      refine (PiLp.norm_apply_le _ j).trans ((S_op.le_opNorm _).trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg S_op)
      dsimp only [G]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg φ₀) (Real.abs_sin_le_one _)
    have hL3 : IsLipschitzOnSet D L_u (fun x ↦
        bestRFModel 1 128 u_spec.fourierDensity
          (Real.sqrt (rhoNormSq 1 128 u_spec.fourierDensity) * Real.sqrt 100000) 100000
          (fun k ↦ ωs_x k ω) x -
        trainedRFModel (fun k ↦ ωs_x k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs_x k ω))
            (fun i ↦ u_spec (xs i))) x) := by
      simpa only [Nat.cast_ofNat, Nat.cast_one] using
        isLipschitzOnSet_best_sub_trained_of_bound u_spec D (by norm_num) zero_le_one
          (by norm_num) (by norm_num) (by rw [rhoNormSq_scaledKernelSpec])
          xs (fun k ↦ ωs_x k ω) hcx hgx
    have hL4 : IsLipschitzOnSet D L_u (fun y ↦
        bestRFModel 1 128 (v_of (fun k ↦ ωs_x k ω)).fourierDensity
          (Real.sqrt (rhoNormSq 1 128 (v_of (fun k ↦ ωs_x k ω)).fourierDensity) *
            Real.sqrt 100000) 100000 (fun k ↦ ωs_y k ω) y -
        trainedRFModel (fun k ↦ ωs_y k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs_y k ω))
            (fun j ↦ v_of (fun k ↦ ωs_x k ω) (xs j))) y) := by
      simpa only [Nat.cast_ofNat, Nat.cast_one] using
        isLipschitzOnSet_best_sub_trained_of_bound (v_of (fun k ↦ ωs_x k ω)) D
          (by norm_num) zero_le_one (by norm_num) (by norm_num)
          (hv_B (fun k ↦ ωs_x k ω)) xs (fun k ↦ ωs_y k ω) hcy hgy
    have hL5 : ∀ ℓ : Fin 9, IsLipschitzOnSet D L_u (fun x ↦
        bestRFModel 1 128 (u_train_spec ℓ).fourierDensity
          (Real.sqrt (rhoNormSq 1 128 (u_train_spec ℓ).fourierDensity) *
            Real.sqrt 100000) 100000
          (fun k ↦ ωs_x k ω) x -
        trainedRFModel (fun k ↦ ωs_x k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs_x k ω))
            (fun i ↦ u_train_spec ℓ (xs i))) x) := fun ℓ ↦ by
      simpa only [Nat.cast_ofNat, Nat.cast_one] using
        isLipschitzOnSet_best_sub_trained_of_bound (u_train_spec ℓ) D
          (by norm_num) zero_le_one (by norm_num) (by norm_num) (htr_B ℓ)
          xs (fun k ↦ ωs_x k ω) hcx hgx
    by_cases hle : ‖G φ₀ -
        rfOperatorSurrogate (rfRecoveryLp xs (fun k ↦ ωs_y k ω) hD_fin)
          (vecRFModel (fun k ↦ ωs_u k ω)
            (hatCoeffMatrix S_op S_op (fun ℓ ↦ cauchySpecLp (u_train_spec ℓ) hD_fin)
              (fun ℓ ↦ G (cauchySpecLp (u_train_spec ℓ) hD_fin)) (fun k ↦ ωs_u k ω)))
          S_op φ₀‖ ≤
        opRateBound 1 1 9 9 9 (volume.real D) (volume.real D) 1 1 1 (1 / 1000) (1 / 4)
          ‖φ₀‖ ‖S_op‖ L_u L_u L_u (⨆ j : Fin 9, (L j + L_bar j)) 100000
          (fillInDistance D xs) (fillInDistance D xs)
          (euclidFillInDistance {S_op φ₀} (fun ℓ ↦ S_op (cauchySpecLp (u_train_spec ℓ) hD_fin)))
    · exact Or.inl ⟨hle, hL1, hL2, hL3, hL4, hL5⟩
    · exact Or.inr ⟨lt_of_not_ge hle, hL1, hL2, hL3, hL4, hL5⟩
  have hP_good : (1 / 2 : ℝ) ≤ P.real S_good := by
    have h1 := measureReal_mono (μ := P) hsub_compl
    have h2 := measureReal_union_le (μ := P) S_good S_fail
    linarith
  exact ⟨Ω, inferInstance, P, D, D, hD_comp, hD_meas, hD_comp, hD_meas, xs, xs, ωs_x, ωs_y, ωs_u,
    G, S_op, S_op, u_spec, v_of, u_train_spec, ur, {S_op φ₀}, ‖φ₀‖, L_u, L_u, L_u, L, L_bar,
    norm_nonneg φ₀, hLu_nn, hLu_nn, hLu_nn, hL_nn, hL_bar_nn, hGu_ne, hG_nl, hSu_ne, hSvGu_ne,
    hxs_mem, hsep_xs, hxs_mem, hsep_xs, hcondN, hcondγx, hcondγu,
    hind_x, hlaw_x, hind_y, hlaw_y, h_indep_xy, hind_u, hlaw_u, hG_lip,
    by rw [rhoNormSq_scaledKernelSpec], hS_scaled 1, hv_meas, hv_B, hv_eq,
    fun ξ ↦ hS_scaled _, htr_B, fun ℓ ↦ hS_scaled _, hur_eq, hsep_ur, isCompact_singleton, rfl,
    fun i ↦ by rw [hS_scaled, pointEvalSample_ofLp_apply, scaledKernelSpec_apply,
      ← Complex.ofReal_mul, Complex.ofReal_im], hP_good⟩

end NonVacuityWitness

end Papers.arxiv_2503_00300
