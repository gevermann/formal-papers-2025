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

public import Papers.arxiv_2503_00300.EstimationAndGeneralization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Probabilistic Non-Vacuity Witness for Function Generalization

Constructs a concrete non-zero target function `f x = laplaceKernel 1 128 x 0` in the Cauchy
random-feature space `F(ρ)` on `D = [0, 1/4]` with `m = 9` separated collocation points and
`N = 100000` i.i.d. tensor Cauchy features, proving that every hypothesis of Theorems 3.6 and 3.1
(`_on_event` forms in `EstimationAndGeneralization`) holds jointly with high-probability (`≥ 1/2`)
simultaneous satisfaction of the Lipschitz condition and all three error bounds. Proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2503_00300.exists_nondegenerate_functionGeneralization_witness`

## Source correspondence

- `main.tex` (`arXiv:2503.00300v2`), Section `\ref{Sec:RF}`,
  Theorem `\ref{main_RF}` and Theorem `\ref{rf_term2}`: intended-domain joint-satisfiability and
  non-degeneracy witness.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2503_00300

/-! ### Probabilistic function-generalization non-vacuity witness -/

section FunctionWitness

private noncomputable def laplaceKernelSpec : CauchyFeatureSpec 1 128 where
  toFun x := (laplaceKernel 1 128 x 0 : ℂ)
  fourierDensity ω := (tensorCauchyPDFReal 1 128 ω : ℂ)
  measurable_fourierDensity := by fun_prop
  integrable_ratio_sq := by
    have hγ : (128 : ℝ≥0) ≠ 0 := by norm_num
    have hcongr : (fun ω : Fin 1 → ℝ ↦ ‖featureRatio 1 128
        (fun ω' ↦ (tensorCauchyPDFReal 1 128 ω' : ℂ)) ω‖ ^ 2) = fun _ ↦ 1 :=
      funext fun ω ↦ by
        rw [featureRatio_def, div_self
          (Complex.ofReal_ne_zero.mpr (tensorCauchyPDFReal_pos (d := 1) hγ ω).ne'),
          norm_one, one_pow]
    rw [hcongr]; exact integrable_const _
  repr_eq x := by
    have hγ : (128 : ℝ≥0) ≠ 0 := by norm_num
    have hcongr : (fun ω : Fin 1 → ℝ ↦ featureRatio 1 128
          (fun ω' ↦ (tensorCauchyPDFReal 1 128 ω' : ℂ)) ω *
          Complex.exp (Complex.I * ∑ j : Fin 1, (ω j : ℂ) * (x j : ℂ))) = fun ω ↦
        Complex.exp (Complex.I * ∑ j : Fin 1, (ω j : ℂ) * ((x j : ℂ) - ((0 : Fin 1 → ℝ) j : ℂ))) :=
      funext fun ω ↦ by
        rw [featureRatio_def, div_self
          (Complex.ofReal_ne_zero.mpr (tensorCauchyPDFReal_pos (d := 1) hγ ω).ne'), one_mul]
        simp
    rw [hcongr, integral_exp_inner_sub_tensorCauchyMeasure hγ x (0 : Fin 1 → ℝ)]

private lemma laplaceKernelSpec_apply (x : Fin 1 → ℝ) :
    laplaceKernelSpec x = (laplaceKernel 1 128 x 0 : ℂ) := rfl

private lemma rhoNormSq_laplaceKernelSpec :
    rhoNormSq 1 128 laplaceKernelSpec.fourierDensity = 1 := by
  have hγ : (128 : ℝ≥0) ≠ 0 := by norm_num
  have hcongr : (fun ω : Fin 1 → ℝ ↦
      ‖featureRatio 1 128 laplaceKernelSpec.fourierDensity ω‖ ^ 2) = fun _ ↦ 1 :=
    funext fun ω ↦ by
      dsimp only [laplaceKernelSpec]
      rw [featureRatio_def, div_self
        (Complex.ofReal_ne_zero.mpr (tensorCauchyPDFReal_pos (d := 1) hγ ω).ne'),
        norm_one, one_pow]
  rw [rhoNormSq_def, hcongr, integral_const, probReal_univ, one_smul]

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
      rw [← one_div]; linarith [(one_le_div (sq_pos_of_pos hc)).mpr hle]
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
    dsimp only [θ₁, θ₂]
    rw [← sum_sub_distrib, Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hω i) (abs_nonneg _)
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
    refine hMP.trans ?_
    rw [div_eq_mul_inv, mul_comm, mul_inv]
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
    (xs : Fin m → Fin d → ℝ) (hfy : ∀ j : Fin m, ‖f (xs j)‖ ≤ B) (ωs : Fin N → Fin d → ℝ)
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
    sum_norm_moorePenrose_mulVec_le (randomFeatureMatrix xs ωs) hN hη_le hB hgram _ hfy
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
    rw [sub_sub_sub_comm]; exact norm_sub_le _ _
  linarith [show (B * Real.sqrt N) * (Real.sqrt d * R * euclidVecNorm (x₁ - x₂)) +
      (Real.sqrt 2 * Real.sqrt m * B) * (Real.sqrt d * R * euclidVecNorm (x₁ - x₂)) =
      (B * Real.sqrt N + Real.sqrt 2 * Real.sqrt m * B) * Real.sqrt d * R *
        euclidVecNorm (x₁ - x₂) by ring]

/-- **Intended-domain probabilistic non-vacuity witness for Theorems 3.6 and 3.1.**
Constructs `D = [0, 1/4]`, `m = 9` separated collocation points `xs j = j / 32`, a non-zero target
`f x = laplaceKernel 1 128 x 0` in `CauchyFeatureSpec 1 128`, and `N = 100000` i.i.d. tensor
Cauchy features, verifying that all hypotheses of
`probReal_lintegral_norm_sub_minNorm_sq_gt_le_on_event`,
`probReal_lintegral_norm_sub_minNorm_sq_gt_le_simplified_on_event`, and
`probReal_lintegral_norm_bestRFModel_sub_minNorm_sq_gt_le_on_event` hold jointly with simultaneous
bound-and-Lipschitz event probability at least `1 / 2`. -/
theorem exists_nondegenerate_functionGeneralization_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (D : Set (Fin 1 → ℝ)) (_ : IsCompact D) (_ : MeasurableSet D)
      (xs : Fin 9 → Fin 1 → ℝ) (f : CauchyFeatureSpec 1 128)
      (ωs : Fin 100000 → Ω → Fin 1 → ℝ) (L_f : ℝ),
      let T := Real.sqrt (rhoNormSq 1 128 f.fourierDensity) * Real.sqrt 100000
      let I₁ := approxErrBound (rhoNormSq 1 128 f.fourierDensity) T 100000 (1 / 1000)
      let I₂ := coeffDecayBound (rhoNormSq 1 128 f.fourierDensity) T 100000 (1 / 1000)
      let I₁s := 96 * rhoNormSq 1 128 f.fourierDensity *
        Real.log (2 / (1 / 1000 : ℝ)) ^ 2 / (100000 : ℝ)
      let I₂s := 12 * Real.log (2 / (1 / 1000 : ℝ)) * rhoNormSq 1 128 f.fourierDensity
      0 < volume.real D ∧ 0 < rhoNormSq 1 128 f.fourierDensity ∧
      (f : (Fin 1 → ℝ) → ℂ) ≠ 0 ∧ (∀ j : Fin 9, f (xs j) ≠ 0) ∧
      0 ≤ L_f ∧ (∀ j : Fin 9, xs j ∈ D) ∧ IsSeparatedPoints (1 / 32 : ℝ) xs ∧
      56 * (1 / 4 : ℝ)⁻¹ ^ 2 * (9 : ℝ) * Real.log (2 * (9 : ℝ) / (1 / 1000 : ℝ)) ≤
        (100000 : ℝ) ∧
      (1 / 32 : ℝ)⁻¹ * Real.log ((9 : ℝ) / (1 / 4 : ℝ)) ≤ ((128 : ℝ≥0) : ℝ) ∧
      iIndepFun ωs P ∧ (∀ k : Fin 100000, HasLaw (ωs k) (tensorCauchyMeasure 1 128) P) ∧
      (1 / 2 : ℝ) ≤ P.real {ω |
        (∫ x in D, ‖bestRFModel 1 128 f.fourierDensity T 100000 (fun k ↦ ωs k ω) x -
          trainedRFModel (fun k ↦ ωs k ω)
            (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
              (fun j ↦ f (xs j))) x‖ ^ 2 ≤
          2 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
            (2 * euclideanUnitBallVol 1) * fillInDistance D xs ^ 1 * (1 + 2 * (1 / 4 : ℝ)) *
              (2 * (9 : ℝ) / (1 - 2 * (1 / 4 : ℝ)) * I₁ + 2 * I₂)) ∧
        (∫ x in D, ‖f x - trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
            (fun j ↦ f (xs j))) x‖ ^ 2 ≤
          2 * volume.real D * I₁ +
            4 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
            2 * (2 * euclideanUnitBallVol 1) * fillInDistance D xs ^ 1 * (1 + 2 * (1 / 4 : ℝ)) *
              (2 * (9 : ℝ) / (1 - 2 * (1 / 4 : ℝ)) * I₁ + 2 * I₂)) ∧
        (∫ x in D, ‖f x - trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
            (fun j ↦ f (xs j))) x‖ ^ 2 ≤
          2 * volume.real D * I₁s +
            4 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
            2 * (2 * euclideanUnitBallVol 1) * fillInDistance D xs ^ 1 * (1 + 2 * (1 / 4 : ℝ)) *
              (2 * (9 : ℝ) / (1 - 2 * (1 / 4 : ℝ)) * I₁s + 2 * I₂s)) ∧
        IsLipschitzOnSet D L_f (fun x ↦
          bestRFModel 1 128 f.fourierDensity
            (Real.sqrt (rhoNormSq 1 128 f.fourierDensity) * Real.sqrt 100000) 100000
            (fun k ↦ ωs k ω) x -
          trainedRFModel (fun k ↦ ωs k ω)
            (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
              (fun j ↦ f (xs j))) x)} := by
  let Ω := Fin 100000 → Fin 1 → ℝ
  let P : Measure Ω := Measure.pi (fun _ : Fin 100000 ↦ tensorCauchyMeasure 1 128)
  let D : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) (1 / 4)
  have hD_comp : IsCompact D := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hD_meas : MeasurableSet D := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hD_vol : volume D = ENNReal.ofReal (1 / 4) := by
    change (Measure.pi (fun _ : Fin 1 ↦ (volume : Measure ℝ))) D = ENNReal.ofReal (1 / 4)
    rw [Measure.pi_pi]; simp [Real.volume_Icc]
  have hD_pos : 0 < volume.real D := by
    rw [Measure.real, hD_vol, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  let xs : Fin 9 → Fin 1 → ℝ := fun j _ ↦ (j : ℝ) / 32
  have hxs_mem : ∀ j : Fin 9, xs j ∈ D := fun j _ _ ↦ by
    have hj_le : (j : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    dsimp only [xs]; exact ⟨by positivity, by linarith⟩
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
  let f : CauchyFeatureSpec 1 128 := laplaceKernelSpec
  have hrho_eq : rhoNormSq 1 128 f.fourierDensity = 1 := rhoNormSq_laplaceKernelSpec
  have hrho_pos : 0 < rhoNormSq 1 128 f.fourierDensity := by rw [hrho_eq]; exact zero_lt_one
  have hf_xs_ne : ∀ j : Fin 9, f (xs j) ≠ 0 := fun j ↦ by
    rw [laplaceKernelSpec_apply, laplaceKernel_def, Complex.ofReal_ne_zero]
    exact (Real.exp_pos _).ne'
  have hf_ne : (f : (Fin 1 → ℝ) → ℂ) ≠ 0 := fun h0 ↦
    hf_xs_ne 0 (by simpa using congr_fun h0 (xs 0))
  have hf_xs_le : ∀ j : Fin 9, ‖f (xs j)‖ ≤ 1 := fun j ↦ by
    rw [laplaceKernelSpec_apply, laplaceKernel_def, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr
      (mul_nonneg (NNReal.coe_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  let ωs : Fin 100000 → Ω → Fin 1 → ℝ := fun k ω ↦ ω k
  have hind : iIndepFun ωs P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ k : Fin 100000, HasLaw (ωs k) (tensorCauchyMeasure 1 128) P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 100000 ↦ tensorCauchyMeasure 1 128) k).map_eq⟩
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hcondN : 56 * (1 / 4 : ℝ)⁻¹ ^ 2 * (9 : ℝ) * Real.log (2 * (9 : ℝ) / (1 / 1000 : ℝ)) ≤
      (100000 : ℝ) := by
    have hexp : (18000 : ℝ) < Real.exp 10 := by
      have h2 : (2.7 : ℝ) ^ (10 : ℕ) < (Real.exp 1) ^ (10 : ℕ) := by gcongr
      rw [← Real.exp_nat_mul] at h2; norm_num at h2 ⊢; linarith
    have hlog := (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 18000)).mpr hexp
    norm_num; nlinarith
  have hcondγ : (1 / 32 : ℝ)⁻¹ * Real.log ((9 : ℝ) / (1 / 4 : ℝ)) ≤ ((128 : ℝ≥0) : ℝ) := by
    have hexp : (36 : ℝ) < Real.exp 4 := by
      have h2 : (2.7 : ℝ) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) := by gcongr
      rw [← Real.exp_nat_mul] at h2; norm_num at h2 ⊢; linarith
    have hlog := (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 36)).mpr hexp
    norm_num at hlog ⊢; linarith
  let L_f : ℝ :=
    (Real.sqrt 1 * Real.sqrt 100000 + Real.sqrt 2 * Real.sqrt 9 * 1) * Real.sqrt 1 * 1000000000
  have hLf_nn : 0 ≤ L_f := by positivity
  let T := Real.sqrt (rhoNormSq 1 128 f.fourierDensity) * Real.sqrt 100000
  let I₁ := approxErrBound (rhoNormSq 1 128 f.fourierDensity) T 100000 (1 / 1000)
  let I₂ := coeffDecayBound (rhoNormSq 1 128 f.fourierDensity) T 100000 (1 / 1000)
  let I₁s := 96 * rhoNormSq 1 128 f.fourierDensity *
    Real.log (2 / (1 / 1000 : ℝ)) ^ 2 / (100000 : ℝ)
  let I₂s := 12 * Real.log (2 / (1 / 1000 : ℝ)) * rhoNormSq 1 128 f.fourierDensity
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  let B_gx : Set Ω := {ω | 2 * (1 / 4 : ℝ) < matrixL2Norm ((100000 : ℂ)⁻¹ •
    (randomFeatureMatrix xs (fun k ↦ ωs k ω) *
      (randomFeatureMatrix xs (fun k ↦ ωs k ω))ᴴ) - 1)}
  let B_cx : Set Ω := {ω | ¬ ∀ (k : Fin 100000) (i : Fin 1), |ωs k ω i| ≤ 1000000000}
  let E_bad : Set Ω := B_gx ∪ B_cx
  have hω_m : ∀ k, Measurable (ωs k) := fun k ↦ measurable_pi_apply k
  have hBcx_m : MeasurableSet B_cx := by
    rw [show B_cx = (⋂ k, ⋂ i, {ω | |ωs k ω i| ≤ (1000000000 : ℝ)})ᶜ by ext ω; simp [B_cx]]
    exact (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun i ↦ measurableSet_le
      (continuous_abs.measurable.comp ((measurable_pi_apply i).comp (hω_m k)))
      measurable_const).compl
  have hE_bad_m : MeasurableSet E_bad := (measurableSet_gram_gt xs hω_m).union hBcx_m
  have hP_gx : P.real B_gx ≤ 1 / 1000 :=
    probReal_randomFeatureGram_sub_one_gt_le_of_fiftySix (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hsep_xs hcondN hcondγ hind hlaw
  have hP_cx : P.real B_cx ≤ (100000 : ℝ) * 1 * (128 / 1000000000) :=
    (probReal_not_all_coords_le_le (γ := 128) (R := 1000000000)
      (by norm_num) (by norm_num) hlaw).trans_eq (by norm_num)
  have hP_bad : P.real E_bad ≤ 138 / 10000 := by
    have hu := measureReal_union_le (μ := P) B_gx B_cx
    linarith
  have hP_good_compl : 9862 / 10000 ≤ P.real E_badᶜ := by
    rw [measureReal_compl hE_bad_m, probReal_univ]
    linarith
  let estBd : ℝ := 2 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
    (2 * euclideanUnitBallVol 1) * fillInDistance D xs ^ 1 * (1 + 2 * (1 / 4 : ℝ)) *
      (2 * (9 : ℝ) / (1 - 2 * (1 / 4 : ℝ)) * I₁ + 2 * I₂)
  let exactBd : ℝ := 2 * volume.real D * I₁ +
    4 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
    2 * (2 * euclideanUnitBallVol 1) * fillInDistance D xs ^ 1 * (1 + 2 * (1 / 4 : ℝ)) *
      (2 * (9 : ℝ) / (1 - 2 * (1 / 4 : ℝ)) * I₁ + 2 * I₂)
  let simpBd : ℝ := 2 * volume.real D * I₁s +
    4 * L_f ^ 2 * fillInDistance D xs ^ 2 * volume.real D +
    2 * (2 * euclideanUnitBallVol 1) * fillInDistance D xs ^ 1 * (1 + 2 * (1 / 4 : ℝ)) *
      (2 * (9 : ℝ) / (1 - 2 * (1 / 4 : ℝ)) * I₁s + 2 * I₂s)
  let S_good : Set Ω := {ω |
    (∫ x in D, ‖bestRFModel 1 128 f.fourierDensity T 100000 (fun k ↦ ωs k ω) x -
      trainedRFModel (fun k ↦ ωs k ω)
        (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω)) (fun j ↦ f (xs j))) x‖ ^ 2 ≤
      estBd) ∧
    (∫ x in D, ‖f x - trainedRFModel (fun k ↦ ωs k ω)
      (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω)) (fun j ↦ f (xs j))) x‖ ^ 2 ≤
      exactBd) ∧
    (∫ x in D, ‖f x - trainedRFModel (fun k ↦ ωs k ω)
      (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω)) (fun j ↦ f (xs j))) x‖ ^ 2 ≤
      simpBd) ∧
    IsLipschitzOnSet D L_f (fun x ↦
      bestRFModel 1 128 f.fourierDensity T 100000 (fun k ↦ ωs k ω) x -
      trainedRFModel (fun k ↦ ωs k ω)
        (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω)) (fun j ↦ f (xs j))) x)}
  let S_fail_est : Set Ω := {ω |
    estBd < ∫ x in D, ‖bestRFModel 1 128 f.fourierDensity T 100000 (fun k ↦ ωs k ω) x -
      trainedRFModel (fun k ↦ ωs k ω)
        (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω)) (fun j ↦ f (xs j))) x‖ ^ 2 ∧
    IsLipschitzOnSet D L_f (fun x ↦
      bestRFModel 1 128 f.fourierDensity T 100000 (fun k ↦ ωs k ω) x -
      trainedRFModel (fun k ↦ ωs k ω)
        (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω)) (fun j ↦ f (xs j))) x)}
  let S_fail_exact : Set Ω := {ω |
    exactBd < ∫ x in D, ‖f x - trainedRFModel (fun k ↦ ωs k ω)
      (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω)) (fun j ↦ f (xs j))) x‖ ^ 2 ∧
    IsLipschitzOnSet D L_f (fun x ↦
      bestRFModel 1 128 f.fourierDensity T 100000 (fun k ↦ ωs k ω) x -
      trainedRFModel (fun k ↦ ωs k ω)
        (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω)) (fun j ↦ f (xs j))) x)}
  let S_fail_simp : Set Ω := {ω |
    simpBd < ∫ x in D, ‖f x - trainedRFModel (fun k ↦ ωs k ω)
      (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω)) (fun j ↦ f (xs j))) x‖ ^ 2 ∧
    IsLipschitzOnSet D L_f (fun x ↦
      bestRFModel 1 128 f.fourierDensity T 100000 (fun k ↦ ωs k ω) x -
      trainedRFModel (fun k ↦ ωs k ω)
        (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω)) (fun j ↦ f (xs j))) x)}
  have hP_fail_est : P.real S_fail_est ≤ 3 * (1 / 1000) :=
    probReal_lintegral_norm_bestRFModel_sub_minNorm_sq_gt_le_on_event f hD_comp hD_meas
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hLf_nn xs hxs_mem hsep_xs hcondN hcondγ hind hlaw
  have hP_fail_exact : P.real S_fail_exact ≤ 4 * (1 / 1000) :=
    probReal_lintegral_norm_sub_minNorm_sq_gt_le_on_event f hD_comp hD_meas
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hLf_nn xs hxs_mem hsep_xs hcondN hcondγ hind hlaw
  have hP_fail_simp : P.real S_fail_simp ≤ 4 * (1 / 1000) :=
    probReal_lintegral_norm_sub_minNorm_sq_gt_le_simplified_on_event f hD_comp hD_meas
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hLf_nn xs hxs_mem hsep_xs hcondN hcondγ hind hlaw
  have hsub_compl : E_badᶜ ⊆ S_good ∪ (S_fail_est ∪ (S_fail_exact ∪ S_fail_simp)) := by
    intro ω hω
    simp only [Set.mem_compl_iff, E_bad, Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt,
      not_not, B_gx, B_cx] at hω
    rcases hω with ⟨hgx, hcx⟩
    have hlip : IsLipschitzOnSet D L_f (fun x ↦
        bestRFModel 1 128 f.fourierDensity T 100000 (fun k ↦ ωs k ω) x -
        trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω)) (fun j ↦ f (xs j))) x) := by
      simpa only [L_f, Real.sqrt_one, Nat.cast_ofNat, Nat.cast_one] using
        isLipschitzOnSet_best_sub_trained_of_bound f D (by norm_num) zero_le_one (by norm_num)
          (by norm_num) (by rw [hrho_eq]; norm_num) xs hf_xs_le (fun k ↦ ωs k ω) hcx hgx
    rcases le_or_gt (∫ x in D, ‖bestRFModel 1 128 f.fourierDensity T 100000 (fun k ↦ ωs k ω) x -
        trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω)) (fun j ↦ f (xs j))) x‖ ^ 2)
        estBd with h1 | h1
    · rcases le_or_gt (∫ x in D, ‖f x - trainedRFModel (fun k ↦ ωs k ω)
          (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω)) (fun j ↦ f (xs j))) x‖ ^ 2)
          exactBd with h2 | h2
      · rcases le_or_gt (∫ x in D, ‖f x - trainedRFModel (fun k ↦ ωs k ω)
            (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
              (fun j ↦ f (xs j))) x‖ ^ 2) simpBd with h3 | h3
        · exact Or.inl ⟨h1, h2, h3, hlip⟩
        · exact Or.inr (Or.inr (Or.inr ⟨h3, hlip⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h2, hlip⟩))
    · exact Or.inr (Or.inl ⟨h1, hlip⟩)
  have hP_good : (1 / 2 : ℝ) ≤ P.real S_good := by
    have hm1 := measureReal_mono (μ := P) hsub_compl
    have hu1 := measureReal_union_le (μ := P) S_good (S_fail_est ∪ (S_fail_exact ∪ S_fail_simp))
    have hu2 := measureReal_union_le (μ := P) S_fail_est (S_fail_exact ∪ S_fail_simp)
    have hu3 := measureReal_union_le (μ := P) S_fail_exact S_fail_simp
    linarith
  exact ⟨Ω, inferInstance, P, D, hD_comp, hD_meas, xs, f, ωs, L_f,
    hD_pos, hrho_pos, hf_ne, hf_xs_ne, hLf_nn, hxs_mem, hsep_xs, hcondN, hcondγ,
    hind, hlaw, hP_good⟩

end FunctionWitness

end Papers.arxiv_2503_00300
