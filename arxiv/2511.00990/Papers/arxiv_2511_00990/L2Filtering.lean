module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Dubovets'ka, Mykhailo Moklyachuk,
   "Filtering of periodically correlated processes", arXiv:2511.00990,
   https://arxiv.org/abs/2511.00990. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00990.SpectralParseval

/-!
# General `L₂⁻(f + g)` Hardy-Space Filtering and Stochastic `L₂(P)` Isometry

General Hilbert-space formulation of Theorem 3.1 over the closed causal Hardy
subspace `L₂⁻(f + g)` without `ℓ₁` summability assumptions, together with the stochastic `L₂(P)`
isometry connecting time-domain causal linear estimates to frequency-domain
mean-square error, for Section 3 of Iryna Dubovets'ka and Mykhailo Moklyachuk,
*Filtering of periodically correlated processes* (`arXiv:2511.00990`).

## Source correspondence

- Frequency-domain `L₂⁻(f + g)` Hardy subspace and orthogonal projection (`Section 3`, lines
  219–225): `freqMeasure`, `hardySubspace`, `hardySubspace_isClosed`, `hardyProj`,
  `IsCausalL2Filter`, `optimalMSEL2`.
- `\label{thm1}` (`\label{eq12}`–`\label{eq16}`) in general `L₂⁻(f + g)` without `ℓ₁` assumptions:
  `theorem_3_1_l2_signal`, `theorem_3_1_l2_noise`, `theorem_3_1_l2_signal_witness`.
- `\label{eq10}`–`\label{eq11}` stochastic `L₂(P)` isometry: `stochasticCausalEstimate`,
  `stochasticCausalEstimate_norm_sq_eq_spectralIntegral`, `stochastic_mse_eq_meanSquareError`,
  `stochastic_mse_witness`.

All results are proved under standard Lean axioms.
-/

public section

open scoped ComplexConjugate ENNReal
open MeasureTheory

namespace Papers.arxiv_2511_00990

/-! ### 1. Frequency Measure, Hardy Subspace, and General `L₂` Filtering -/

/-- Lebesgue measure restricted to the fundamental frequency interval `(-π, π]`. -/
@[expose] noncomputable def freqMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (-Real.pi) Real.pi)

lemma freqMeasure_def :
    freqMeasure = volume.restrict (Set.Ioc (-Real.pi) Real.pi) := rfl

private lemma freqMeasure_univ :
    freqMeasure Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [freqMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioc]
  congr 1; ring

private lemma isFiniteMeasure_freqMeasure : IsFiniteMeasure freqMeasure :=
  ⟨by rw [freqMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegral_eq_freqMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ lam in (-Real.pi)..Real.pi, f lam) = ∫ lam, f lam ∂freqMeasure := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), freqMeasure_def]

private lemma intervalIntegrable_iff_freqMeasure {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) :
    IntervalIntegrable f volume (-Real.pi) Real.pi ↔ Integrable f freqMeasure := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos]),
    IntegrableOn, freqMeasure_def]

private lemma integrable_finset_sum_aux {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_aux {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum_aux s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma Lp_norm_sq_eq_freqIntegral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (F : MeasureTheory.Lp E 2 freqMeasure) :
    ‖F‖ ^ 2 = ∫ lam, ‖F lam‖ ^ 2 ∂freqMeasure := by
  have hinner : (inner ℂ F F).re = ‖F‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [← hinner, MeasureTheory.L2.inner_def, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner F F)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun lam ↦ ?_)
  change (inner ℂ (F lam) (F lam)).re = ‖F lam‖ ^ 2
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

private lemma integral_exp_I_int_pi (m : ℤ) :
    (∫ lam in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ))) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast; ring
  · have hmC : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun lam ↦
      (Complex.I * (m : ℂ))⁻¹ * Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ))
    have hderiv : ∀ lam ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ))) lam := fun lam _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (m : ℂ) * (x : ℂ))
          (Complex.I * (m : ℂ)) lam := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
          (Complex.ofRealCLM.hasDerivAt (x := lam)).const_mul (Complex.I * (m : ℂ))
      have h2 := h1.cexp.const_mul (Complex.I * (m : ℂ))⁻¹
      convert h2 using 1
      field_simp [hmC]
    have hint : IntervalIntegrable
        (fun lam : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)))
        volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    have hexp :
        Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
          Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff :
          Complex.I * (m : ℂ) * (Real.pi : ℂ) =
            Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) +
              (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [← mul_sub, hexp, sub_self, mul_zero]

/-- Frequency-domain mean-square error functional `Δ(H; f, g)` for general spectral
characteristics `A, H : ℝ → ℓ₂(ℂ)`. -/
@[expose] noncomputable def meanSquareErrorFun (f g : ℝ → (SeqL2 →L[ℂ] SeqL2))
    (A H : ℝ → SeqL2) : ℝ :=
  ((2 * Real.pi)⁻¹) *
      (∫ lam in (-Real.pi)..Real.pi, spectralQuadForm f (fun l ↦ A l - H l) lam) +
    ((2 * Real.pi)⁻¹) *
      (∫ lam in (-Real.pi)..Real.pi, spectralQuadForm g H lam)

lemma meanSquareErrorFun_def (f g : ℝ → (SeqL2 →L[ℂ] SeqL2)) (A H : ℝ → SeqL2) :
    meanSquareErrorFun f g A H =
      ((2 * Real.pi)⁻¹) *
          (∫ lam in (-Real.pi)..Real.pi, spectralQuadForm f (fun l ↦ A l - H l) lam) +
        ((2 * Real.pi)⁻¹) *
          (∫ lam in (-Real.pi)..Real.pi, spectralQuadForm g H lam) := rfl

lemma meanSquareErrorFun_causalSpecEval (f g : ℝ → (SeqL2 →L[ℂ] SeqL2))
    (a h : ℕ → SeqL2) :
    meanSquareErrorFun f g (causalSpecEval a) (causalSpecEval h) =
      meanSquareError f g a h := rfl

private lemma integrable_exp_neg_I_smul_Lp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (m : ℕ) (F : MeasureTheory.Lp E 2 freqMeasure) :
    Integrable
      (fun lam : ℝ ↦ Complex.exp (-Complex.I * ((m + 1 : ℕ) : ℂ) * (lam : ℂ)) • F lam)
      freqMeasure := by
  have : IsFiniteMeasure freqMeasure := isFiniteMeasure_freqMeasure
  have hmeas : AEStronglyMeasurable
      (fun lam : ℝ ↦ Complex.exp (-Complex.I * ((m + 1 : ℕ) : ℂ) * (lam : ℂ)) • F lam)
      freqMeasure :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable F)
  exact ((Lp.memLp F).integrable one_le_two).mono hmeas
    (Filter.Eventually.of_forall fun lam ↦ by rw [norm_exp_neg_I_smul])

private lemma integral_norm_Lp_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (F : MeasureTheory.Lp E 2 freqMeasure) :
    (∫ lam, ‖F lam‖ ∂freqMeasure) ≤ ((1 + 2 * Real.pi) / 2) * ‖F‖ := by
  have : IsFiniteMeasure freqMeasure := isFiniteMeasure_freqMeasure
  by_cases hF : ‖F‖ = 0
  · have hF0 : F = 0 := norm_eq_zero.mp hF; subst hF0
    have hzero : (fun lam : ℝ ↦ ‖(0 : MeasureTheory.Lp E 2 freqMeasure) lam‖) =ᵐ[freqMeasure]
        fun _ ↦ (0 : ℝ) :=
      (Lp.coeFn_zero E 2 freqMeasure).mono fun lam hlam ↦ by simp only [hlam, Pi.zero_apply,
        norm_zero]
    rw [integral_congr_ae hzero, integral_zero, norm_zero, mul_zero]
  · have hFpos : 0 < ‖F‖ := lt_of_le_of_ne (norm_nonneg F) (Ne.symm hF)
    have hF_int : Integrable (fun lam : ℝ ↦ ‖F lam‖) freqMeasure :=
      ((Lp.memLp F).integrable one_le_two).norm
    have hF2_int : Integrable (fun lam : ℝ ↦ ‖F lam‖ ^ 2) freqMeasure :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
    have hsum_int : Integrable (fun lam : ℝ ↦ ‖F lam‖ ^ 2 + ‖F‖ ^ 2) freqMeasure :=
      hF2_int.add (integrable_const (‖F‖ ^ 2))
    have hint := integral_mono (hF_int.const_mul (2 * ‖F‖)) hsum_int
      fun lam ↦ by nlinarith [sq_nonneg (‖F lam‖ - ‖F‖)]
    rw [integral_const_mul, integral_add hF2_int (integrable_const _), integral_const,
      smul_eq_mul, Measure.real, freqMeasure_univ, ENNReal.toReal_ofReal (by positivity),
      ← Lp_norm_sq_eq_freqIntegral F] at hint
    nlinarith

private noncomputable def posFreqMoment (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (m : ℕ) :
    MeasureTheory.Lp E 2 freqMeasure →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ ∫ lam in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * ((m + 1 : ℕ) : ℂ) * (lam : ℂ)) • F lam
      map_add' := fun F G ↦ by
        simp only [intervalIntegral_eq_freqMeasure]
        have hae : (fun lam : ℝ ↦
              Complex.exp (-Complex.I * ((m + 1 : ℕ) : ℂ) * (lam : ℂ)) • (F + G) lam)
              =ᵐ[freqMeasure] fun lam : ℝ ↦
              Complex.exp (-Complex.I * ((m + 1 : ℕ) : ℂ) * (lam : ℂ)) • F lam +
                Complex.exp (-Complex.I * ((m + 1 : ℕ) : ℂ) * (lam : ℂ)) • G lam :=
          (Lp.coeFn_add F G).mono fun lam hlam ↦ by dsimp only; rw [hlam, Pi.add_apply, smul_add]
        rw [integral_congr_ae hae,
          integral_add (integrable_exp_neg_I_smul_Lp m F) (integrable_exp_neg_I_smul_Lp m G)]
      map_smul' := fun c F ↦ by
        simp only [RingHom.id_apply, intervalIntegral_eq_freqMeasure]
        have hae : (fun lam : ℝ ↦
              Complex.exp (-Complex.I * ((m + 1 : ℕ) : ℂ) * (lam : ℂ)) • (c • F) lam)
              =ᵐ[freqMeasure] fun lam : ℝ ↦
              c • (Complex.exp (-Complex.I * ((m + 1 : ℕ) : ℂ) * (lam : ℂ)) • F lam) :=
          (Lp.coeFn_smul c F).mono fun lam hlam ↦ by dsimp only; rw [hlam, Pi.smul_apply, smul_comm]
        rw [integral_congr_ae hae, integral_smul] }
    ((1 + 2 * Real.pi) / 2) fun F ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, intervalIntegral_eq_freqMeasure]
      calc ‖∫ lam : ℝ, Complex.exp (-Complex.I * ((m + 1 : ℕ) : ℂ) * (lam : ℂ)) • F lam
              ∂freqMeasure‖
          ≤ ∫ lam : ℝ, ‖Complex.exp (-Complex.I * ((m + 1 : ℕ) : ℂ) * (lam : ℂ)) • F lam‖
              ∂freqMeasure := norm_integral_le_integral_norm _
        _ = ∫ lam : ℝ, ‖F lam‖ ∂freqMeasure :=
            integral_congr_ae (Filter.Eventually.of_forall fun lam ↦
              norm_exp_neg_I_smul (m + 1) lam (F lam))
        _ ≤ ((1 + 2 * Real.pi) / 2) * ‖F‖ := integral_norm_Lp_le F

/-- The causal Hardy subspace `H₂⁻(E) ⊆ L₂((-π, π]; E)` consisting of square-integrable
functions whose positive-frequency Fourier coefficients vanish (`Section 3`). -/
noncomputable def hardySubspace (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] :
    Submodule ℂ (MeasureTheory.Lp E 2 freqMeasure) where
  carrier := {F | ∀ m : ℕ,
    ∫ lam in (-Real.pi)..Real.pi,
      Complex.exp (-Complex.I * ((m + 1 : ℕ) : ℂ) * (lam : ℂ)) • F lam = 0}
  zero_mem' m := (posFreqMoment E m).map_zero
  add_mem' {F G} hF hG m := by
    change posFreqMoment E m (F + G) = 0
    rw [map_add]
    exact (congrArg₂ (· + ·) (hF m) (hG m)).trans (add_zero 0)
  smul_mem' c {F} hF m := by
    change posFreqMoment E m (c • F) = 0
    rw [map_smul]
    exact (congrArg (c • ·) (hF m)).trans (smul_zero c)

@[simp]
lemma mem_hardySubspace_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E]
    {F : MeasureTheory.Lp E 2 freqMeasure} :
    F ∈ hardySubspace E ↔
      ∀ m : ℕ,
        ∫ lam in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * ((m + 1 : ℕ) : ℂ) * (lam : ℂ)) • F lam = 0 := Iff.rfl

/-- The causal Hardy subspace `hardySubspace E` is closed in `L₂((-π, π]; E)`. -/
theorem hardySubspace_isClosed (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] :
    IsClosed (hardySubspace E : Set (MeasureTheory.Lp E 2 freqMeasure)) := by
  have heq : (hardySubspace E : Set (MeasureTheory.Lp E 2 freqMeasure)) =
      ⋂ m : ℕ, (posFreqMoment E m) ⁻¹' {0} := by
    ext F
    simp only [SetLike.mem_coe, mem_hardySubspace_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
    rfl
  rw [heq]
  exact isClosed_iInter fun m ↦ isClosed_singleton.preimage (posFreqMoment E m).continuous

/-- Orthogonal projection from `L₂((-π, π]; E)` onto the closed causal Hardy subspace
`hardySubspace E` (`Section 3`). -/
noncomputable def hardyProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] :
    MeasureTheory.Lp E 2 freqMeasure →L[ℂ] hardySubspace E :=
  have : CompleteSpace (hardySubspace E) := (hardySubspace_isClosed E).completeSpace_coe
  (hardySubspace E).orthogonalProjectionOnto

lemma hardyProj_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : MeasureTheory.Lp E 2 freqMeasure) :
    (hardyProj F : MeasureTheory.Lp E 2 freqMeasure) ∈ hardySubspace E :=
  (hardyProj F).2

lemma sub_hardyProj_mem_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : MeasureTheory.Lp E 2 freqMeasure) :
    F - (hardyProj F : MeasureTheory.Lp E 2 freqMeasure) ∈ (hardySubspace E)ᗮ := by
  have : CompleteSpace (hardySubspace E) := (hardySubspace_isClosed E).completeSpace_coe
  exact Submodule.sub_starProjection_mem_orthogonal F

lemma hardyProj_eq_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : MeasureTheory.Lp E 2 freqMeasure} (hF : F ∈ hardySubspace E) :
    (hardyProj F : MeasureTheory.Lp E 2 freqMeasure) = F := by
  have : CompleteSpace (hardySubspace E) := (hardySubspace_isClosed E).completeSpace_coe
  exact Submodule.starProjection_eq_self_iff.mpr hF

/-- Admissibility of a frequency-domain spectral characteristic `H : ℝ → ℓ₂(ℂ)` in the causal
weighted space `L₂⁻(f + g)` with canonical factor `D` (`Section 3`). -/
def IsCausalL2Filter {M : ℕ} (DLam : ℝ → (InnovSpace M →L[ℂ] SeqL2))
    (H : ℝ → SeqL2) : Prop :=
  ∃ (hmem : MemLp (fun lam ↦ opTranspose (DLam lam) (H lam)) 2 freqMeasure),
    hmem.toLp _ ∈ hardySubspace (InnovSpace M)

lemma isCausalL2Filter_iff {M : ℕ} (DLam : ℝ → (InnovSpace M →L[ℂ] SeqL2))
    (H : ℝ → SeqL2) :
    IsCausalL2Filter DLam H ↔
      ∃ (hmem : MemLp (fun lam ↦ opTranspose (DLam lam) (H lam)) 2 freqMeasure),
        hmem.toLp _ ∈ hardySubspace (InnovSpace M) := Iff.rfl

/-- Minimum mean-square error `Δ(f, g) = inf_{H ∈ L₂⁻(f + g)} Δ(H; f, g)` over all causal
`L₂⁻(f + g)` spectral characteristics. -/
noncomputable def optimalMSEL2 {M : ℕ} (f g : ℝ → (SeqL2 →L[ℂ] SeqL2))
    (DLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)) (A : ℝ → SeqL2) : ℝ :=
  sInf {meanSquareErrorFun f g A H | (H : ℝ → SeqL2) (_ : IsCausalL2Filter DLam H)}

lemma optimalMSEL2_def {M : ℕ} (f g : ℝ → (SeqL2 →L[ℂ] SeqL2))
    (DLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)) (A : ℝ → SeqL2) :
    optimalMSEL2 f g DLam A =
      sInf {meanSquareErrorFun f g A H | (H : ℝ → SeqL2) (_ : IsCausalL2Filter DLam H)} := by
  delta optimalMSEL2
  rfl

private lemma opTranspose_comp_dom {M : ℕ}
    (D Phi : InnovSpace M →L[ℂ] SeqL2) (B : SeqL2 →L[ℂ] InnovSpace M)
    (hdom : D.comp (B.comp Phi) = Phi) (x : SeqL2) :
    opTranspose Phi x = opTranspose Phi (invOpTranspose B (opTranspose D x)) := by
  have hadj : ContinuousLinearMap.adjoint (D.comp (B.comp Phi)) =
      ContinuousLinearMap.adjoint Phi := congrArg ContinuousLinearMap.adjoint hdom
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at hadj
  have hx := congrArg (fun T ↦ conjInnov (T (conjSeqL2 x))) hadj
  simpa only [ContinuousLinearMap.comp_apply, opTranspose_apply, invOpTranspose_apply,
    conjSeqL2_conjSeqL2, conjInnov_conjInnov] using hx.symm

private lemma inner_opTranspose_dom {M : ℕ}
    (D Phi : InnovSpace M →L[ℂ] SeqL2) (B : SeqL2 →L[ℂ] InnovSpace M)
    (hdom : D.comp (B.comp Phi) = Phi) (u : InnovSpace M) (x : SeqL2) :
    inner ℂ u (opTranspose Phi x) =
      inner ℂ (invOpConj B (opConj Phi u)) (opTranspose D x) := by
  rw [opTranspose_comp_dom D Phi B hdom x,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_opTranspose,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_invOpTranspose]

/-- Hilbert-space completing-the-square identity in `L₂⁻(f + g)` for the signal factorization
`f = Φ Φ^*` and `f + g = D D^*` (`Section 3`). -/
theorem mse_l2_complete_square_signal {M : ℕ}
    (f g : ℝ → (SeqL2 →L[ℂ] SeqL2))
    (DLam PhiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2))
    (BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M))
    (A : ℝ → SeqL2)
    (hfg : ∀ lam, f lam + g lam = (DLam lam).comp (ContinuousLinearMap.adjoint (DLam lam)))
    (hf : ∀ lam, f lam = (PhiLam lam).comp (ContinuousLinearMap.adjoint (PhiLam lam)))
    (hg_psd : ∀ lam x, 0 ≤ (inner ℂ x (g lam x)).re)
    (hdom : ∀ lam, (DLam lam).comp ((BLam lam).comp (PhiLam lam)) = PhiLam lam)
    (hmeas_PB : AEStronglyMeasurable
      (fun lam ↦ (opTranspose (PhiLam lam)).comp (invOpTranspose (BLam lam))) freqMeasure)
    (hA_mem : MemLp (fun lam ↦ opTranspose (PhiLam lam) (A lam)) 2 freqMeasure)
    (hw_mem : MemLp
      (fun lam ↦ invOpConj (BLam lam)
        (opConj (PhiLam lam) (opTranspose (PhiLam lam) (A lam)))) 2 freqMeasure)
    (H : ℝ → SeqL2)
    (hH_mem : MemLp (fun lam ↦ opTranspose (DLam lam) (H lam)) 2 freqMeasure)
    (hH_hardy : hH_mem.toLp _ ∈ hardySubspace (InnovSpace M)) :
    let Sf : MeasureTheory.Lp (InnovSpace M) 2 freqMeasure := hardyProj (hw_mem.toLp _)
    meanSquareErrorFun f g A H =
      ((2 * Real.pi)⁻¹) * (‖hA_mem.toLp _‖ ^ 2 - ‖Sf‖ ^ 2) +
        ((2 * Real.pi)⁻¹) * ‖hH_mem.toLp _ - Sf‖ ^ 2 := by
  intro Sf
  set PhiA : MeasureTheory.Lp (InnovSpace M) 2 freqMeasure := hA_mem.toLp _
  set wLp : MeasureTheory.Lp (InnovSpace M) 2 freqMeasure := hw_mem.toLp _
  set DH : MeasureTheory.Lp (InnovSpace M) 2 freqMeasure := hH_mem.toLp _
  have hPhiH_meas : AEStronglyMeasurable (fun lam ↦ opTranspose (PhiLam lam) (H lam))
      freqMeasure := by
    have heq : (fun lam ↦ opTranspose (PhiLam lam) (H lam)) =
        fun lam ↦
          ((opTranspose (PhiLam lam)).comp (invOpTranspose (BLam lam)))
            (opTranspose (DLam lam) (H lam)) :=
      funext fun lam ↦ opTranspose_comp_dom (DLam lam) (PhiLam lam) (BLam lam) (hdom lam) (H lam)
    rw [heq]
    exact (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := InnovSpace M)
      (F := InnovSpace M)).continuous.comp_aestronglyMeasurable
      (hmeas_PB.prodMk hH_mem.aestronglyMeasurable)
  have hPhiH_mem : MemLp (fun lam ↦ opTranspose (PhiLam lam) (H lam)) 2 freqMeasure :=
    hH_mem.norm.mono' hPhiH_meas (Filter.Eventually.of_forall fun lam ↦ by
      have hsq : ‖opTranspose (PhiLam lam) (H lam)‖ ^ 2 ≤ ‖opTranspose (DLam lam) (H lam)‖ ^ 2 := by
        rw [← spectralQuadForm_factor_eq_norm_sq (hf lam) H,
          ← spectralQuadForm_factor_eq_norm_sq (f := fun l ↦ f l + g l) (hfg lam) H,
          spectralQuadForm_add_right]
        have hg0 := hg_psd lam (conjSeqL2 (H lam))
        rw [← spectralQuadForm_def g H lam] at hg0
        linarith
      nlinarith [norm_nonneg (opTranspose (PhiLam lam) (H lam)),
        norm_nonneg (opTranspose (DLam lam) (H lam))])
  have hPhiH_sq := (memLp_two_iff_integrable_sq_norm hPhiH_mem.aestronglyMeasurable).mp hPhiH_mem
  have hDH_sq := (memLp_two_iff_integrable_sq_norm hH_mem.aestronglyMeasurable).mp hH_mem
  have hPhiA_sq := (memLp_two_iff_integrable_sq_norm hA_mem.aestronglyMeasurable).mp hA_mem
  have hint_f : Integrable (fun lam ↦ spectralQuadForm f (fun l ↦ A l - H l) lam) freqMeasure := by
    have heq : (fun lam ↦ spectralQuadForm f (fun l ↦ A l - H l) lam) =
        fun lam ↦ ‖opTranspose (PhiLam lam) (A lam) - opTranspose (PhiLam lam) (H lam)‖ ^ 2 :=
      funext fun lam ↦ by rw [spectralQuadForm_factor_eq_norm_sq (hf lam), map_sub]
    rw [heq]
    have hsub := hA_mem.sub hPhiH_mem
    exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub
  have hint_g : Integrable (fun lam ↦ spectralQuadForm g H lam) freqMeasure := by
    have heq : (fun lam ↦ spectralQuadForm g H lam) =
        fun lam ↦ ‖opTranspose (DLam lam) (H lam)‖ ^ 2 - ‖opTranspose (PhiLam lam) (H lam)‖ ^ 2 :=
      funext fun lam ↦ by
        have h1 := spectralQuadForm_factor_eq_norm_sq (f := fun l ↦ f l + g l) (hfg lam) H
        have h2 := spectralQuadForm_factor_eq_norm_sq (hf lam) H
        have h3 := spectralQuadForm_add_right f g H lam
        linarith
    rw [heq]; exact hDH_sq.sub hPhiH_sq
  have hpoint : ∀ lam : ℝ,
      spectralQuadForm f (fun l ↦ A l - H l) lam + spectralQuadForm g H lam =
        ‖opTranspose (PhiLam lam) (A lam)‖ ^ 2 + ‖opTranspose (DLam lam) (H lam)‖ ^ 2 -
          2 * (inner ℂ
            (invOpConj (BLam lam) (opConj (PhiLam lam) (opTranspose (PhiLam lam) (A lam))))
            (opTranspose (DLam lam) (H lam))).re := fun lam ↦ by
    have hf_ah := spectralQuadForm_factor_eq_norm_sq (hf lam) (fun l ↦ A l - H l)
    have hf_h := spectralQuadForm_factor_eq_norm_sq (hf lam) H
    have hfg_h := spectralQuadForm_factor_eq_norm_sq (f := fun l ↦ f l + g l) (hfg lam) H
    have hadd := spectralQuadForm_add_right f g H lam
    rw [hf_ah, map_sub, norm_sub_sq (𝕜 := ℂ)]
    simp only [RCLike.re_to_complex]
    rw [inner_opTranspose_dom (DLam lam) (PhiLam lam) (BLam lam) (hdom lam)]
    linarith
  have h1 : Integrable (fun lam ↦ ‖PhiA lam‖ ^ 2) freqMeasure :=
    hPhiA_sq.congr (hA_mem.coeFn_toLp.mono fun lam hlam ↦ by dsimp only; rw [hlam])
  have h2 : Integrable (fun lam ↦ ‖DH lam‖ ^ 2) freqMeasure :=
    hDH_sq.congr (hH_mem.coeFn_toLp.mono fun lam hlam ↦ by dsimp only; rw [hlam])
  have h12 : Integrable (fun lam ↦ ‖PhiA lam‖ ^ 2 + ‖DH lam‖ ^ 2) freqMeasure := h1.add h2
  have hinner_int : Integrable (fun lam ↦ (inner ℂ (wLp lam) (DH lam)).re) freqMeasure :=
    Complex.reCLM.integrable_comp (MeasureTheory.L2.integrable_inner wLp DH)
  have hcomb_ae :
      (fun lam ↦ spectralQuadForm f (fun l ↦ A l - H l) lam + spectralQuadForm g H lam)
        =ᵐ[freqMeasure]
      fun lam ↦ ‖PhiA lam‖ ^ 2 + ‖DH lam‖ ^ 2 - 2 * (inner ℂ (wLp lam) (DH lam)).re := by
    filter_upwards [hA_mem.coeFn_toLp, hH_mem.coeFn_toLp, hw_mem.coeFn_toLp] with lam hA hH hw
    rw [hpoint lam, hA, hH, hw]
  have hsum_int :
      (∫ lam, (spectralQuadForm f (fun l ↦ A l - H l) lam + spectralQuadForm g H lam)
          ∂freqMeasure) =
        ‖PhiA‖ ^ 2 + ‖DH‖ ^ 2 - 2 * (inner ℂ wLp DH).re := by
    rw [integral_congr_ae hcomb_ae, integral_sub h12 (hinner_int.const_mul 2),
      integral_add h1 h2, integral_const_mul,
      ← Lp_norm_sq_eq_freqIntegral PhiA, ← Lp_norm_sq_eq_freqIntegral DH,
      MeasureTheory.L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner wLp DH)]
    rfl
  have horth : inner ℂ DH (wLp - Sf) = 0 :=
    (Submodule.mem_orthogonal (hardySubspace (InnovSpace M)) (wLp - Sf)).mp
      (sub_hardyProj_mem_orthogonal wLp) DH hH_hardy
  have hinner_eq : (inner ℂ wLp DH).re = (inner ℂ DH Sf).re := by
    rw [inner_sub_right] at horth
    have hEq : inner ℂ DH wLp = inner ℂ DH Sf := sub_eq_zero.mp horth
    rw [← inner_conj_symm wLp DH, Complex.conj_re, hEq]
  have hnorm_sub : ‖DH - Sf‖ ^ 2 = ‖DH‖ ^ 2 - 2 * (inner ℂ DH Sf).re + ‖Sf‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ) DH Sf]; simp only [RCLike.re_to_complex]
  rw [meanSquareErrorFun_def, ← mul_add, intervalIntegral_eq_freqMeasure,
    intervalIntegral_eq_freqMeasure, ← integral_add hint_f hint_g, hsum_int, hinner_eq, ← mul_add]
  congr 1; linarith

/-- **Theorem 3.1 (General `L₂⁻(f + g)` signal-factorization form)**:
Without any `ℓ₁` summability assumptions on `d, φ, b, h`, the optimal causal spectral
characteristic in `L₂⁻(f + g)` is `H_opt(λ) = b(λ)ᵀ S_f(λ)` where `S_f = P_{H₂⁻}(w)` is the
Hilbert-space orthogonal projection of `w(λ) = conj(b(λ)) conj(Φ(λ)) Φ(λ)ᵀ A(λ)` onto the closed
Hardy subspace `hardySubspace`, and the minimum mean-square error is
`(2π)^{-1} (‖Φᵀ A‖₂² - ‖S_f‖₂²)`. -/
theorem theorem_3_1_l2_signal {M : ℕ}
    (f g : ℝ → (SeqL2 →L[ℂ] SeqL2))
    (DLam PhiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2))
    (BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M))
    (A : ℝ → SeqL2)
    (hfg : ∀ lam, f lam + g lam = (DLam lam).comp (ContinuousLinearMap.adjoint (DLam lam)))
    (hf : ∀ lam, f lam = (PhiLam lam).comp (ContinuousLinearMap.adjoint (PhiLam lam)))
    (hg_psd : ∀ lam x, 0 ≤ (inner ℂ x (g lam x)).re)
    (hb : ∀ lam, (BLam lam).comp (DLam lam) = ContinuousLinearMap.id ℂ (InnovSpace M))
    (hdom : ∀ lam, (DLam lam).comp ((BLam lam).comp (PhiLam lam)) = PhiLam lam)
    (hmeas_PB : AEStronglyMeasurable
      (fun lam ↦ (opTranspose (PhiLam lam)).comp (invOpTranspose (BLam lam))) freqMeasure)
    (hA_mem : MemLp (fun lam ↦ opTranspose (PhiLam lam) (A lam)) 2 freqMeasure)
    (hw_mem : MemLp
      (fun lam ↦ invOpConj (BLam lam)
        (opConj (PhiLam lam) (opTranspose (PhiLam lam) (A lam)))) 2 freqMeasure) :
    let Sf : MeasureTheory.Lp (InnovSpace M) 2 freqMeasure := hardyProj (hw_mem.toLp _)
    let Hopt : ℝ → SeqL2 := fun lam ↦ invOpTranspose (BLam lam) (Sf lam)
    let optVal : ℝ := ((2 * Real.pi)⁻¹) * (‖hA_mem.toLp _‖ ^ 2 - ‖Sf‖ ^ 2)
    IsCausalL2Filter DLam Hopt ∧
    (∀ H : ℝ → SeqL2, IsCausalL2Filter DLam H →
      optVal ≤ meanSquareErrorFun f g A H ∧
      (meanSquareErrorFun f g A H = optVal ↔
        (fun lam ↦ opTranspose (DLam lam) (H lam)) =ᵐ[freqMeasure] Sf)) ∧
    meanSquareErrorFun f g A Hopt = optVal ∧
    optimalMSEL2 f g DLam A = optVal := by
  intro Sf Hopt optVal
  have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hDHopt_fn : (fun lam ↦ opTranspose (DLam lam) (Hopt lam)) = fun lam ↦ Sf lam :=
    funext fun lam ↦ by
      have hcomp := opTranspose_comp_invOpTranspose (DLam lam) (BLam lam) (hb lam)
      simpa [Hopt, ContinuousLinearMap.comp_apply] using congrArg (fun T ↦ T (Sf lam)) hcomp
  have hmem_opt : MemLp (fun lam ↦ opTranspose (DLam lam) (Hopt lam)) 2 freqMeasure := by
    rw [hDHopt_fn]; exact Lp.memLp Sf
  have htoLp_opt : hmem_opt.toLp _ = Sf := by
    refine Lp.ext (Filter.EventuallyEq.trans hmem_opt.coeFn_toLp ?_)
    rw [hDHopt_fn]
  have hopt_causal : IsCausalL2Filter DLam Hopt :=
    ⟨hmem_opt, htoLp_opt.symm ▸ hardyProj_mem (hw_mem.toLp _)⟩
  have hlower : ∀ H : ℝ → SeqL2, IsCausalL2Filter DLam H →
      optVal ≤ meanSquareErrorFun f g A H ∧
      (meanSquareErrorFun f g A H = optVal ↔
        (fun lam ↦ opTranspose (DLam lam) (H lam)) =ᵐ[freqMeasure] Sf) := by
    rintro H ⟨hH_mem, hH_hardy⟩
    have hcs := mse_l2_complete_square_signal f g DLam PhiLam BLam A
      hfg hf hg_psd hdom hmeas_PB hA_mem hw_mem H hH_mem hH_hardy
    refine ⟨?_, ?_⟩
    · rw [hcs]
      have hnn : 0 ≤ ((2 * Real.pi)⁻¹) * ‖hH_mem.toLp _ - Sf‖ ^ 2 := by positivity
      linarith
    · rw [hcs]
      constructor
      · intro heq
        have hzero : ‖hH_mem.toLp _ - Sf‖ ^ 2 = 0 := by nlinarith
        have hLp_eq : hH_mem.toLp _ = Sf :=
          sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
        exact hH_mem.coeFn_toLp.symm.trans (by rw [hLp_eq])
      · intro hae
        have hLp_eq : hH_mem.toLp _ = Sf := Lp.ext (hH_mem.coeFn_toLp.trans hae)
        rw [hLp_eq, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
  have hopt_val : meanSquareErrorFun f g A Hopt = optVal :=
    (hlower Hopt hopt_causal).2.mpr (by rw [hDHopt_fn])
  have hopt_inf : optimalMSEL2 f g DLam A = optVal := by
    rw [optimalMSEL2_def]
    refine le_antisymm
      (csInf_le ⟨optVal, by rintro _ ⟨H, hH, rfl⟩; exact (hlower H hH).1⟩
        ⟨Hopt, hopt_causal, hopt_val⟩)
      (le_csInf ⟨optVal, ⟨Hopt, hopt_causal, hopt_val⟩⟩
        (by rintro _ ⟨H, hH, rfl⟩; exact (hlower H hH).1))
  exact ⟨hopt_causal, hlower, hopt_val, hopt_inf⟩

private lemma meanSquareErrorFun_swap (f g : ℝ → (SeqL2 →L[ℂ] SeqL2))
    (A H : ℝ → SeqL2) :
    meanSquareErrorFun f g A H = meanSquareErrorFun g f A (fun lam ↦ A lam - H lam) := by
  rw [meanSquareErrorFun_def, meanSquareErrorFun_def, add_comm]
  congr 2
  refine intervalIntegral.integral_congr fun lam _ ↦ ?_
  congr 1; exact funext fun l ↦ (sub_sub_cancel (A l) (H l)).symm

private lemma isCausalL2Filter_sub_iff {M : ℕ}
    (DLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)) (A H : ℝ → SeqL2)
    (hA : IsCausalL2Filter DLam A) :
    IsCausalL2Filter DLam H ↔ IsCausalL2Filter DLam (fun lam ↦ A lam - H lam) := by
  rcases hA with ⟨hA_mem, hA_hardy⟩
  have hdir : ∀ X : ℝ → SeqL2, IsCausalL2Filter DLam X →
      IsCausalL2Filter DLam (fun lam ↦ A lam - X lam) := by
    rintro X ⟨hX_mem, hX_hardy⟩
    have hsub_fn : (fun lam ↦ opTranspose (DLam lam) (A lam - X lam)) =
        fun lam ↦ opTranspose (DLam lam) (A lam) - opTranspose (DLam lam) (X lam) :=
      funext fun lam ↦ map_sub (opTranspose (DLam lam)) (A lam) (X lam)
    have hsub_mem : MemLp (fun lam ↦ opTranspose (DLam lam) (A lam - X lam)) 2 freqMeasure := by
      rw [hsub_fn]; exact hA_mem.sub hX_mem
    have htoLp : hsub_mem.toLp _ = hA_mem.toLp _ - hX_mem.toLp _ := Lp.ext (by
      filter_upwards [hsub_mem.coeFn_toLp, Lp.coeFn_sub (hA_mem.toLp _) (hX_mem.toLp _),
        hA_mem.coeFn_toLp, hX_mem.coeFn_toLp] with lam h1 h2 h3 h4
      rw [h1, h2, Pi.sub_apply, h3, h4, map_sub])
    exact ⟨hsub_mem, by rw [htoLp]; exact (hardySubspace (InnovSpace M)).sub_mem hA_hardy hX_hardy⟩
  refine ⟨hdir H, fun hsub ↦ ?_⟩
  have hback := hdir (fun lam ↦ A lam - H lam) hsub
  rwa [show (fun lam ↦ A lam - (A lam - H lam)) = H from
    funext fun lam ↦ sub_sub_cancel (A lam) (H lam)] at hback

/-- **Theorem 3.1 (General `L₂⁻(f + g)` noise-factorization form)**:
Without any `ℓ₁` summability assumptions, when `f + g = D D^*` and `g = Ψ Ψ^*` with causal `A`,
the optimal causal spectral characteristic in `L₂⁻(f + g)` is `H_opt(λ) = A(λ) - b(λ)ᵀ S_g(λ)`
where `S_g = P_{H₂⁻}(conj(b) conj(Ψ) Ψᵀ A)`, achieving minimum MSE
`(2π)^{-1} (‖Ψᵀ A‖₂² - ‖S_g‖₂²)`. -/
theorem theorem_3_1_l2_noise {M : ℕ}
    (f g : ℝ → (SeqL2 →L[ℂ] SeqL2))
    (DLam PsiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2))
    (BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M))
    (A : ℝ → SeqL2)
    (hfg : ∀ lam, f lam + g lam = (DLam lam).comp (ContinuousLinearMap.adjoint (DLam lam)))
    (hg : ∀ lam, g lam = (PsiLam lam).comp (ContinuousLinearMap.adjoint (PsiLam lam)))
    (hf_psd : ∀ lam x, 0 ≤ (inner ℂ x (f lam x)).re)
    (hb : ∀ lam, (BLam lam).comp (DLam lam) = ContinuousLinearMap.id ℂ (InnovSpace M))
    (hdom_psi : ∀ lam, (DLam lam).comp ((BLam lam).comp (PsiLam lam)) = PsiLam lam)
    (hmeas_PsiB : AEStronglyMeasurable
      (fun lam ↦ (opTranspose (PsiLam lam)).comp (invOpTranspose (BLam lam))) freqMeasure)
    (hA_D_causal : IsCausalL2Filter DLam A)
    (hA_psi_mem : MemLp (fun lam ↦ opTranspose (PsiLam lam) (A lam)) 2 freqMeasure)
    (hw_psi_mem : MemLp
      (fun lam ↦ invOpConj (BLam lam)
        (opConj (PsiLam lam) (opTranspose (PsiLam lam) (A lam)))) 2 freqMeasure) :
    let Sg : MeasureTheory.Lp (InnovSpace M) 2 freqMeasure := hardyProj (hw_psi_mem.toLp _)
    let Hopt : ℝ → SeqL2 := fun lam ↦ A lam - invOpTranspose (BLam lam) (Sg lam)
    let optVal : ℝ := ((2 * Real.pi)⁻¹) * (‖hA_psi_mem.toLp _‖ ^ 2 - ‖Sg‖ ^ 2)
    IsCausalL2Filter DLam Hopt ∧
    (∀ H : ℝ → SeqL2, IsCausalL2Filter DLam H →
      optVal ≤ meanSquareErrorFun f g A H ∧
      (meanSquareErrorFun f g A H = optVal ↔
        (fun lam ↦ opTranspose (DLam lam) (A lam - H lam)) =ᵐ[freqMeasure] Sg)) ∧
    meanSquareErrorFun f g A Hopt = optVal ∧
    optimalMSEL2 f g DLam A = optVal := by
  intro Sg Hopt optVal
  have hgf : ∀ lam, g lam + f lam = (DLam lam).comp (ContinuousLinearMap.adjoint (DLam lam)) :=
    fun lam ↦ by rw [add_comm, hfg lam]
  rcases theorem_3_1_l2_signal g f DLam PsiLam BLam A
      hgf hg hf_psd hb hdom_psi hmeas_PsiB hA_psi_mem hw_psi_mem with
    ⟨hKopt_causal, hK_lower, hKopt_val, hKopt_inf⟩
  have hHopt_sub : (fun lam ↦ A lam - Hopt lam) = fun lam ↦ invOpTranspose (BLam lam) (Sg lam) :=
    funext fun lam ↦ sub_sub_cancel (A lam) _
  have hset_eq :
      {meanSquareErrorFun f g A H | (H : ℝ → SeqL2) (_ : IsCausalL2Filter DLam H)} =
        {meanSquareErrorFun g f A K | (K : ℝ → SeqL2) (_ : IsCausalL2Filter DLam K)} := by
    ext r; constructor
    · rintro ⟨H, hH, rfl⟩
      exact ⟨fun lam ↦ A lam - H lam, (isCausalL2Filter_sub_iff DLam A H hA_D_causal).mp hH,
        (meanSquareErrorFun_swap f g A H).symm⟩
    · rintro ⟨K, hK, rfl⟩
      refine ⟨fun lam ↦ A lam - K lam, (isCausalL2Filter_sub_iff DLam A K hA_D_causal).mp hK, ?_⟩
      rw [meanSquareErrorFun_swap f g A (fun lam ↦ A lam - K lam),
        show (fun lam ↦ A lam - (A lam - K lam)) = K from
          funext fun lam ↦ sub_sub_cancel (A lam) (K lam)]
  exact ⟨(isCausalL2Filter_sub_iff DLam A Hopt hA_D_causal).mpr (hHopt_sub ▸ hKopt_causal),
    fun H hH ↦ by
      rw [meanSquareErrorFun_swap f g A H]
      exact hK_lower (fun lam ↦ A lam -
        H lam) ((isCausalL2Filter_sub_iff DLam A H hA_D_causal).mp hH),
    by rw [meanSquareErrorFun_swap f g A Hopt, hHopt_sub]; exact hKopt_val,
    by rw [optimalMSEL2_def, hset_eq, ← optimalMSEL2_def, hKopt_inf]⟩

private lemma adjoint_rankOneOp {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (u : E₁) (v : E₂) :
    ContinuousLinearMap.adjoint (rankOneOp u v) = rankOneOp v u := by
  ext x : 1
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, rankOneOp_apply, rankOneOp_apply,
    inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

private lemma const_mem_hardySubspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (c : E)
    (hmem : MemLp (fun _ : ℝ ↦ c) 2 freqMeasure) :
    hmem.toLp _ ∈ hardySubspace E := by
  rw [mem_hardySubspace_iff]
  intro m
  have hae :
      (fun lam : ℝ ↦
          Complex.exp (-Complex.I * ((m + 1 : ℕ) : ℂ) * (lam : ℂ)) • (hmem.toLp _) lam)
        =ᵐ[freqMeasure]
      fun lam : ℝ ↦ Complex.exp (-Complex.I * ((m + 1 : ℕ) : ℂ) * (lam : ℂ)) • c :=
    hmem.coeFn_toLp.mono fun lam hlam ↦ by dsimp only; rw [hlam]
  rw [intervalIntegral_eq_freqMeasure, integral_congr_ae hae, ← intervalIntegral_eq_freqMeasure,
    intervalIntegral.integral_smul_const]
  have hexp :
      (fun lam : ℝ ↦ Complex.exp (-Complex.I * ((m + 1 : ℕ) : ℂ) * (lam : ℂ))) =
        fun lam : ℝ ↦ Complex.exp (Complex.I * ((-((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (lam : ℂ)) :=
    funext fun lam ↦ by congr 1; push_cast; ring
  rw [hexp, integral_exp_I_int_pi]
  have hne : (-((m + 1 : ℕ) : ℤ)) ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_smul]

/-- Non-vacuity witness for `theorem_3_1_l2_signal`: with `M = 1`, `f = g = e₀ e₀^*`, and
constant `A(λ) = e₀`, all hypotheses hold and `optimalMSEL2 = 1 / 2 > 0`. -/
theorem theorem_3_1_l2_signal_witness :
    let e0 : SeqL2 := seqBasis 0
    let u0 : InnovSpace 1 := EuclideanSpace.single 0 (1 : ℂ)
    let f : ℝ → (SeqL2 →L[ℂ] SeqL2) := fun _ ↦ rankOneOp e0 e0
    let g : ℝ → (SeqL2 →L[ℂ] SeqL2) := fun _ ↦ rankOneOp e0 e0
    let DLam : ℝ → (InnovSpace 1 →L[ℂ] SeqL2) := fun _ ↦ (Real.sqrt 2 : ℂ) • rankOneOp e0 u0
    let A : ℝ → SeqL2 := fun _ ↦ e0
    optimalMSEL2 f g DLam A = 1 / 2 ∧ 0 < optimalMSEL2 f g DLam A := by
  intro e0 u0 f g DLam A
  have : IsFiniteMeasure freqMeasure := isFiniteMeasure_freqMeasure
  let PhiLam : ℝ → (InnovSpace 1 →L[ℂ] SeqL2) := fun _ ↦ rankOneOp e0 u0
  let BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace 1) := fun _ ↦ ((Real.sqrt 2 : ℂ)⁻¹) • rankOneOp u0 e0
  have hu0_norm : ‖u0‖ = 1 := by simp [u0]
  have hu0_inner : inner ℂ u0 u0 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu0_norm]; norm_num
  have he0_inner : inner ℂ e0 e0 = 1 := by simp [e0]
  have hu0_conj : conjInnov u0 = u0 := by
    ext i; fin_cases i; simp [u0, EuclideanSpace.single]
  have he0_conj : conjSeqL2 e0 = e0 := by
    ext k; simp only [conjSeqL2_apply, e0, seqBasis_apply]; split_ifs <;> simp
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hf : ∀ lam, f lam = (PhiLam lam).comp (ContinuousLinearMap.adjoint (PhiLam lam)) := by
    intro lam; ext x : 1
    simp only [f, PhiLam, ContinuousLinearMap.comp_apply, adjoint_rankOneOp, rankOneOp_apply,
      inner_smul_right, hu0_inner, mul_one]
  have hfg : ∀ lam, f lam + g lam = (DLam lam).comp (ContinuousLinearMap.adjoint (DLam lam)) := by
    intro lam; ext x : 1
    dsimp only [f, g, DLam]
    rw [add_apply, ContinuousLinearMap.comp_apply, smul_apply, map_smulₛₗ, Complex.conj_ofReal,
      adjoint_rankOneOp, smul_apply, rankOneOp_apply, rankOneOp_apply, rankOneOp_apply,
      inner_smul_right, inner_smul_right, hu0_inner, mul_one, smul_smul,
      ← mul_assoc, hsqrt2_sq, two_mul, add_smul]
  have hg_psd : ∀ lam x, 0 ≤ (inner ℂ x (g lam x)).re := by
    intro lam x
    simp only [g, rankOneOp_apply, inner_smul_right]
    rw [← inner_conj_symm e0 x, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _
  have hb : ∀ lam, (BLam lam).comp (DLam lam) = ContinuousLinearMap.id ℂ (InnovSpace 1) := by
    intro lam; ext v : 1
    simp only [BLam, DLam, ContinuousLinearMap.comp_apply, smul_apply, rankOneOp_apply,
      inner_smul_right, he0_inner, mul_one, smul_smul, ContinuousLinearMap.id_apply]
    rw [← mul_assoc, inv_mul_cancel₀ hsqrt2_ne, one_mul]
    ext i; fin_cases i
    simp [u0, EuclideanSpace.inner_single_left, EuclideanSpace.single]
  have hdom : ∀ lam, (DLam lam).comp ((BLam lam).comp (PhiLam lam)) = PhiLam lam := by
    intro lam; ext v : 1
    simp only [DLam, BLam, PhiLam, ContinuousLinearMap.comp_apply, smul_apply, rankOneOp_apply,
      inner_smul_right, he0_inner, hu0_inner, mul_one, smul_smul]
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt2_ne, one_mul]
  have hmeas_PB : AEStronglyMeasurable
      (fun lam ↦ (opTranspose (PhiLam lam)).comp (invOpTranspose (BLam lam))) freqMeasure := by
    dsimp only [PhiLam, BLam]; exact aestronglyMeasurable_const
  have hPhiA_eq : (fun lam ↦ opTranspose (PhiLam lam) (A lam)) = fun _ ↦ u0 :=
    funext fun lam ↦ by
      simp [PhiLam, A, opTranspose_apply, adjoint_rankOneOp, he0_conj, hu0_conj, e0]
  have hw_eq :
      (fun lam ↦ invOpConj (BLam lam)
        (opConj (PhiLam lam) (opTranspose (PhiLam lam) (A lam)))) =
        fun _ ↦ ((Real.sqrt 2 : ℂ)⁻¹) • u0 :=
    funext fun lam ↦ by
      rw [congrFun hPhiA_eq lam]
      simp [PhiLam, BLam, opConj_apply, invOpConj_apply, hu0_conj, he0_conj, hu0_norm, e0]
  have hA_mem : MemLp (fun lam ↦ opTranspose (PhiLam lam) (A lam)) 2 freqMeasure := by
    rw [hPhiA_eq]; exact memLp_const u0
  have hw_mem : MemLp
      (fun lam ↦ invOpConj (BLam lam)
        (opConj (PhiLam lam) (opTranspose (PhiLam lam) (A lam)))) 2 freqMeasure := by
    rw [hw_eq]; exact memLp_const _
  have hres := theorem_3_1_l2_signal f g DLam PhiLam BLam A
    hfg hf hg_psd hb hdom hmeas_PB hA_mem hw_mem
  have hw_hardy : hw_mem.toLp _ ∈ hardySubspace (InnovSpace 1) := by
    have hcm : MemLp (fun _ : ℝ ↦ ((Real.sqrt 2 : ℂ)⁻¹) • u0) 2 freqMeasure := memLp_const _
    have hEq : hw_mem.toLp _ = hcm.toLp _ := Lp.ext (by
      filter_upwards [hw_mem.coeFn_toLp, hcm.coeFn_toLp] with lam h1 h2
      rw [h1, h2, congrFun hw_eq lam])
    rw [hEq]; exact const_mem_hardySubspace _ hcm
  have hnorm_A : ‖hA_mem.toLp _‖ ^ 2 = 2 * Real.pi := by
    rw [Lp_norm_sq_eq_freqIntegral]
    have hae : (fun lam ↦ ‖(hA_mem.toLp _) lam‖ ^ 2) =ᵐ[freqMeasure] fun _ ↦ (1 : ℝ) :=
      hA_mem.coeFn_toLp.mono fun lam hlam ↦ by
        dsimp only at hlam ⊢; rw [hlam, congrFun hPhiA_eq lam, hu0_norm, one_pow]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, Measure.real,
      freqMeasure_univ, ENNReal.toReal_ofReal (by positivity)]
  have hnorm_w : ‖hw_mem.toLp _‖ ^ 2 = Real.pi := by
    rw [Lp_norm_sq_eq_freqIntegral]
    have hnc : ‖((Real.sqrt 2 : ℂ)⁻¹) • u0‖ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [norm_smul, hu0_norm, mul_one, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hae : (fun lam ↦ ‖(hw_mem.toLp _) lam‖ ^ 2) =ᵐ[freqMeasure] fun _ ↦ (2 : ℝ)⁻¹ :=
      hw_mem.coeFn_toLp.mono fun lam hlam ↦ by
        dsimp only at hlam ⊢; rw [hlam, congrFun hw_eq lam, hnc]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, Measure.real, freqMeasure_univ,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  have hval : optimalMSEL2 f g DLam A = 1 / 2 := by
    rw [hres.2.2.2, hardyProj_eq_self hw_hardy, hnorm_A, hnorm_w]
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi_ne]; ring
  exact ⟨hval, by linarith⟩

/-! ### 2. Stochastic `L₂(P)` Isometry from Equation (10) -/

/-- Causal linear estimate `Â(Y; h) = ∑_{j=0}^∞ ∑_{k=0}^∞ h_{jk} Y_{k,-j}` in
`L₂(Ω, ℱ, P; ℂ)` from past observations at `t ≤ 0`. -/
@[expose] noncomputable def stochasticCausalEstimate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (Y : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P) (h : ℕ → SeqL2) :
    MeasureTheory.Lp ℂ 2 P :=
  ∑' j : ℕ, ∑' k : ℕ, (h j k) • Y k (-(j : ℤ))

lemma stochasticCausalEstimate_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Y : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P) (h : ℕ → SeqL2) :
    stochasticCausalEstimate Y h = ∑' j : ℕ, ∑' k : ℕ, (h j k) • Y k (-(j : ℤ)) := rfl

private lemma seqL2_trunc_tendsto (x : SeqL2) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (x k) • seqBasis k)
      Filter.atTop (nhds x) := by
  have hsum : HasSum (fun k : ℕ ↦ (x k) • seqBasis k) x := by
    refine (lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) x).congr_fun fun k ↦ ?_
    ext n
    simp only [lp.coeFn_smul, Pi.smul_apply, seqBasis_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    by_cases h : n = k
    · subst h; simp
    · simp [lp.single_apply, h]
  exact hsum.tendsto_sum_nat

private lemma norm_seqL2_trunc_le (x : SeqL2) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, (x k) • seqBasis k‖ ≤ ‖x‖ := by
  set y : SeqL2 := ∑ k ∈ Finset.range N, (x k) • seqBasis k
  have hy_apply : ∀ n : ℕ, y n = if n < N then x n else 0 := fun n ↦ by
    have heval : y n = ∑ k ∈ Finset.range N, ((x k) • seqBasis k) n := by
      change (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n) y = _
      exact map_sum _ _ _
    rw [heval]
    simp only [lp.coeFn_smul, Pi.smul_apply, seqBasis_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    by_cases hn : n < N
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h), Finset.sum_ite_eq (Finset.range N) n]
      simp [Finset.mem_range.mpr hn]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : n ≠ k := by have := Finset.mem_range.mp hk; omega
      simp [hne]
  have hy2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) y
  have hx2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  norm_num at hy2 hx2
  have hle : (∑' n : ℕ, ‖y n‖ ^ 2) ≤ ∑' n : ℕ, ‖x n‖ ^ 2 := by
    have hy_sum : Summable (fun n : ℕ ↦ ‖y n‖ ^ 2) := by
      simpa using (memℓp_gen_iff (by norm_num)).mp y.2
    have hx_sum : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
      simpa using (memℓp_gen_iff (by norm_num)).mp x.2
    refine hy_sum.tsum_le_tsum (fun n ↦ ?_) hx_sum
    rw [hy_apply n]
    split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
  nlinarith [norm_nonneg y, norm_nonneg x]

private lemma spectralDensity_inner_fourier
    {R : ℤ → (SeqL2 →L[ℂ] SeqL2)} {f : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hspec : HasSpectralDensity R f)
    (hf_bdd : ∃ C : ℝ, ∀ lam : ℝ, ‖f lam‖ ≤ C)
    (m : ℤ) (u w : SeqL2) :
    Integrable (fun lam : ℝ ↦
        Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) * inner ℂ u (f lam w)) freqMeasure ∧
      inner ℂ u (R m w) =
        ((2 * Real.pi : ℂ)⁻¹) *
          ∫ lam in (-Real.pi)..Real.pi,
            Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) * inner ℂ u (f lam w) := by
  have : IsFiniteMeasure freqMeasure := isFiniteMeasure_freqMeasure
  rcases hf_bdd with ⟨C, hC⟩
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
  let uN : ℕ → SeqL2 := fun N ↦ ∑ k ∈ Finset.range N, (u k) • seqBasis k
  let wN : ℕ → SeqL2 := fun N ↦ ∑ n ∈ Finset.range N, (w n) • seqBasis n
  have hint_kn : ∀ k n : ℕ,
      Integrable (fun lam : ℝ ↦
        Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) *
          inner ℂ (seqBasis k) (f lam (seqBasis n))) freqMeasure := fun k n ↦ by
    have hentry : Integrable (fun lam ↦ inner ℂ (seqBasis k) (f lam (seqBasis n))) freqMeasure :=
      (intervalIntegrable_iff_freqMeasure _).mp (hspec.integrable_entry n k)
    have hmeas : AEStronglyMeasurable
        (fun lam : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) *
          inner ℂ (seqBasis k) (f lam (seqBasis n))) freqMeasure :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul
        hentry.aestronglyMeasurable
    refine hentry.mono hmeas (Filter.Eventually.of_forall fun lam ↦ ?_)
    have hnorm1 := norm_exp_I_int_smul m lam (inner ℂ (seqBasis k) (f lam (seqBasis n)))
    simpa only [smul_eq_mul] using hnorm1.le
  have hsum_eq : ∀ N : ℕ,
      (fun lam : ℝ ↦
        Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) * inner ℂ (uN N) (f lam (wN N))) =
      fun lam : ℝ ↦
        ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (starRingEnd ℂ (u k) * w n) *
            (Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) *
              inner ℂ (seqBasis k) (f lam (seqBasis n))) := fun N ↦
    funext fun lam ↦ by
      simp only [uN, wN, map_sum, sum_inner, inner_sum, map_smul, inner_smul_left,
        inner_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
  have hfin_int : ∀ N : ℕ,
      Integrable (fun lam : ℝ ↦
        Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) * inner ℂ (uN N) (f lam (wN N)))
        freqMeasure := fun N ↦ by
    rw [hsum_eq N]
    exact integrable_finset_sum_aux _ _ fun n _ ↦
      integrable_finset_sum_aux _ _ fun k _ ↦ (hint_kn k n).const_mul _
  have hfin_eq : ∀ N : ℕ,
      inner ℂ (uN N) (R m (wN N)) =
        ((2 * Real.pi : ℂ)⁻¹) *
          ∫ lam, Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) *
            inner ℂ (uN N) (f lam (wN N)) ∂freqMeasure := fun N ↦ by
    rw [hsum_eq N, integral_finset_sum_aux _ _ fun n _ ↦
      integrable_finset_sum_aux _ _ fun k _ ↦ (hint_kn k n).const_mul _]
    simp_rw [integral_finset_sum_aux _ _ fun k _ ↦ (hint_kn k _).const_mul _,
      integral_const_mul, Finset.mul_sum]
    simp only [uN, wN, map_sum, sum_inner, inner_sum, map_smul, inner_smul_left, inner_smul_right]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hspec.fourier_repr m n k, intervalIntegral_eq_freqMeasure]
    ring
  have hpt : ∀ lam : ℝ,
      Filter.Tendsto
        (fun N : ℕ ↦ Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) *
          inner ℂ (uN N) (f lam (wN N)))
        Filter.atTop
        (nhds (Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) * inner ℂ u (f lam w))) :=
    fun lam ↦ tendsto_const_nhds.mul
      ((seqL2_trunc_tendsto u).inner ((f lam).continuous.tendsto w |>.comp (seqL2_trunc_tendsto w)))
  have hbound : ∀ N : ℕ, ∀ lam : ℝ,
      ‖Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) * inner ℂ (uN N) (f lam (wN N))‖ ≤
        ‖u‖ * (C * ‖w‖) := fun N lam ↦ by
    have hnorm1 := norm_exp_I_int_smul m lam (inner ℂ (uN N) (f lam (wN N)))
    rw [smul_eq_mul] at hnorm1; rw [hnorm1]
    calc
      ‖inner ℂ (uN N) (f lam (wN N))‖
          ≤ ‖uN N‖ * ‖f lam (wN N)‖ := norm_inner_le_norm _ _
      _ ≤ ‖uN N‖ * (‖f lam‖ * ‖wN N‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖u‖ * (C * ‖w‖) := by
          gcongr
          · exact norm_seqL2_trunc_le u N
          · exact hC lam
          · exact norm_seqL2_trunc_le w N
  have hmeas_lim : AEStronglyMeasurable
      (fun lam : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) * inner ℂ u (f lam w))
      freqMeasure :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop (fun N ↦ (hfin_int N).aestronglyMeasurable)
      (Filter.Eventually.of_forall hpt)
  have hint_lim : Integrable
      (fun lam : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) * inner ℂ u (f lam w))
      freqMeasure := by
    refine Integrable.mono' (integrable_const (‖u‖ * (C * ‖w‖))) hmeas_lim
      (Filter.Eventually.of_forall fun lam ↦ ?_)
    have hnorm1 := norm_exp_I_int_smul m lam (inner ℂ u (f lam w))
    rw [smul_eq_mul] at hnorm1; rw [hnorm1]
    calc
      ‖inner ℂ u (f lam w)‖ ≤ ‖u‖ * ‖f lam w‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖f lam‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖u‖ * (C * ‖w‖) := by gcongr; exact hC lam
  have htend_rhs :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ ‖u‖ * (C * ‖w‖))
      (fun N ↦ (hfin_int N).aestronglyMeasurable) (integrable_const _)
      (fun N ↦ Filter.Eventually.of_forall (hbound N)) (Filter.Eventually.of_forall hpt)
  have htend_lhs :
      Filter.Tendsto (fun N : ℕ ↦ inner ℂ (uN N) (R m (wN N)))
        Filter.atTop (nhds (inner ℂ u (R m w))) :=
    (seqL2_trunc_tendsto u).inner ((R m).continuous.tendsto w |>.comp (seqL2_trunc_tendsto w))
  have htend_lhs' :
      Filter.Tendsto (fun N : ℕ ↦ inner ℂ (uN N) (R m (wN N))) Filter.atTop
        (nhds (((2 * Real.pi : ℂ)⁻¹) *
          ∫ lam, Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) *
            inner ℂ u (f lam w) ∂freqMeasure)) := by
    rw [show (fun N : ℕ ↦ inner ℂ (uN N) (R m (wN N))) = _ from funext hfin_eq]
    exact tendsto_const_nhds.mul htend_rhs
  exact ⟨hint_lim, by
    rw [intervalIntegral_eq_freqMeasure]
    exact tendsto_nhds_unique htend_lhs htend_lhs'⟩

private lemma stochastic_coord_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ζ : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P}
    {R : ℤ → (SeqL2 →L[ℂ] SeqL2)} {f : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hcorr : ∀ (l j : ℤ) (k n : ℕ),
      inner ℂ (ζ n j) (ζ k l) = inner ℂ (seqBasis k) (R (l - j) (seqBasis n)))
    (hspec : HasSpectralDensity R f) (k : ℕ) (j : ℤ) :
    ‖ζ k j‖ ^ 2 =
      ((2 * Real.pi : ℝ)⁻¹) *
        ∫ lam in (-Real.pi)..Real.pi, (inner ℂ (seqBasis k) (f lam (seqBasis k))).re := by
  have hnorm : ‖ζ k j‖ ^ 2 = (inner ℂ (ζ k j) (ζ k j)).re := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hnorm, hcorr j j k k, sub_self, hspec.fourier_repr 0 k k]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  have hc : ((2 * Real.pi : ℂ)⁻¹) = (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul, intervalIntegral_eq_freqMeasure,
    intervalIntegral_eq_freqMeasure, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm
      ((intervalIntegrable_iff_freqMeasure _).mp (hspec.integrable_entry k k))]
  rfl

private lemma summable_stochastic_inner_and_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ζ : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P}
    {R : ℤ → (SeqL2 →L[ℂ] SeqL2)} {f : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hcorr : ∀ (l j : ℤ) (k n : ℕ),
      inner ℂ (ζ n j) (ζ k l) = inner ℂ (seqBasis k) (R (l - j) (seqBasis n)))
    (hspec : HasSpectralDensity R f)
    (v : SeqL2) (j : ℤ) :
    Summable (fun k : ℕ ↦ ‖(v k) • ζ k j‖) ∧
      ‖∑' k : ℕ, (v k) • ζ k j‖ ≤
        ((1 + ∑' k : ℕ, ((2 * Real.pi : ℝ)⁻¹) *
          ∫ lam in (-Real.pi)..Real.pi, (inner ℂ (seqBasis k) (f lam (seqBasis k))).re) / 2) *
          ‖v‖ := by
  have hζ_eq : (fun k : ℕ ↦ ‖ζ k j‖ ^ 2) = fun k : ℕ ↦ ((2 * Real.pi : ℝ)⁻¹) *
      ∫ lam in (-Real.pi)..Real.pi, (inner ℂ (seqBasis k) (f lam (seqBasis k))).re :=
    funext fun k ↦ stochastic_coord_norm_sq hcorr hspec k j
  have hζ_sq : Summable (fun k : ℕ ↦ ‖ζ k j‖ ^ 2) := by rw [hζ_eq]; exact hspec.trace_summable
  have hv_sq : Summable (fun k : ℕ ↦ ‖v k‖ ^ 2) := by
    simpa using (memℓp_gen_iff (by norm_num)).mp v.2
  have hsum_norm : Summable (fun k : ℕ ↦ ‖(v k) • ζ k j‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((hv_sq.add hζ_sq).div_const 2)
    rw [norm_smul]
    nlinarith [sq_nonneg (‖v k‖ - ‖ζ k j‖)]
  refine ⟨hsum_norm, ?_⟩
  by_cases hv0 : ‖v‖ = 0
  · have hv_eq : v = 0 := norm_eq_zero.mp hv0; subst hv_eq; simp
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    have hv_norm_sq : (∑' k : ℕ, ‖v k‖ ^ 2) = ‖v‖ ^ 2 := by
      have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
      norm_num at h2; exact h2.symm
    have hle_sum :
        2 * ‖v‖ * (∑' k : ℕ, ‖(v k) • ζ k j‖) ≤ (1 + ∑' k : ℕ, ‖ζ k j‖ ^ 2) * ‖v‖ ^ 2 := by
      have hterm : ∀ k : ℕ, 2 * ‖v‖ * ‖(v k) • ζ k j‖ ≤ ‖v k‖ ^ 2 + ‖v‖ ^ 2 * ‖ζ k j‖ ^ 2 :=
        fun k ↦ by rw [norm_smul]; nlinarith [sq_nonneg (‖v k‖ - ‖v‖ * ‖ζ k j‖)]
      have htsum := (hsum_norm.mul_left (2 * ‖v‖)).tsum_le_tsum hterm
        (hv_sq.add (hζ_sq.mul_left (‖v‖ ^ 2)))
      rw [tsum_mul_left, hv_sq.tsum_add (hζ_sq.mul_left (‖v‖ ^ 2)), tsum_mul_left,
        hv_norm_sq] at htsum
      linarith
    rw [← hζ_eq]
    have hnorm_tsum : ‖∑' k : ℕ, (v k) • ζ k j‖ ≤ ∑' k : ℕ, ‖(v k) • ζ k j‖ :=
      norm_tsum_le_tsum_norm hsum_norm
    nlinarith

private lemma summable_stochastic_outer
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ζ : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P}
    {R : ℤ → (SeqL2 →L[ℂ] SeqL2)} {f : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hcorr : ∀ (l j : ℤ) (k n : ℕ),
      inner ℂ (ζ n j) (ζ k l) = inner ℂ (seqBasis k) (R (l - j) (seqBasis n)))
    (hspec : HasSpectralDensity R f)
    {v : ℕ → SeqL2} (hv : Summable (fun j : ℕ ↦ ‖v j‖)) :
    Summable (fun j : ℕ ↦ ∑' k : ℕ, (v j k) • ζ k (-(j : ℤ))) := by
  set B : ℝ := (1 + ∑' k : ℕ, ((2 * Real.pi : ℝ)⁻¹) *
    ∫ lam in (-Real.pi)..Real.pi, (inner ℂ (seqBasis k) (f lam (seqBasis k))).re) / 2
  exact Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun j ↦ (summable_stochastic_inner_and_bound hcorr hspec (v j) (-(j : ℤ))).2)
    (hv.mul_left B))

private lemma inner_stochastic_row_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ζ : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P}
    {R : ℤ → (SeqL2 →L[ℂ] SeqL2)} {f : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    (hcorr : ∀ (l j : ℤ) (k n : ℕ),
      inner ℂ (ζ n j) (ζ k l) = inner ℂ (seqBasis k) (R (l - j) (seqBasis n)))
    (hspec : HasSpectralDensity R f)
    (hf_bdd : ∃ C : ℝ, ∀ lam : ℝ, ‖f lam‖ ≤ C)
    (v : ℕ → SeqL2) (j l : ℕ) :
    inner ℂ (∑' n : ℕ, (v j n) • ζ n (-(j : ℤ)))
        (∑' k : ℕ, (v l k) • ζ k (-(l : ℤ))) =
      ((2 * Real.pi : ℂ)⁻¹) *
        ∫ lam in (-Real.pi)..Real.pi,
          Complex.exp (Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (lam : ℂ)) *
            inner ℂ (conjSeqL2 (v l)) (f lam (conjSeqL2 (v j))) := by
  have hsum_j : Summable (fun n : ℕ ↦ (v j n) • ζ n (-(j : ℤ))) :=
    Summable.of_norm (summable_stochastic_inner_and_bound hcorr hspec (v j) (-(j : ℤ))).1
  have hsum_l : Summable (fun k : ℕ ↦ (v l k) • ζ k (-(l : ℤ))) :=
    Summable.of_norm (summable_stochastic_inner_and_bound hcorr hspec (v l) (-(l : ℤ))).1
  let Xj : ℕ → MeasureTheory.Lp ℂ 2 P := fun N ↦ ∑ n ∈ Finset.range N, (v j n) • ζ n (-(j : ℤ))
  let Xl : ℕ → MeasureTheory.Lp ℂ 2 P := fun N ↦ ∑ k ∈ Finset.range N, (v l k) • ζ k (-(l : ℤ))
  let uN : ℕ → SeqL2 := fun N ↦ ∑ k ∈ Finset.range N, (conjSeqL2 (v l) k) • seqBasis k
  let wN : ℕ → SeqL2 := fun N ↦ ∑ n ∈ Finset.range N, (conjSeqL2 (v j) n) • seqBasis n
  have hfin : ∀ N : ℕ,
      inner ℂ (Xj N) (Xl N) = inner ℂ (uN N) (R ((j : ℤ) - (l : ℤ)) (wN N)) := fun N ↦ by
    simp only [Xj, Xl, uN, wN, map_sum, sum_inner, inner_sum, map_smul, inner_smul_left,
      inner_smul_right, conjSeqL2_apply, RingHomCompTriple.comp_apply, RingHom.id_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hcorr (-(l : ℤ)) (-(j : ℤ)) n k]
    have hsub : (-(l : ℤ)) - (-(j : ℤ)) = (j : ℤ) - (l : ℤ) := by omega
    rw [hsub]; ring
  have hlim1 : Filter.Tendsto (fun N ↦ inner ℂ (Xj N) (Xl N)) Filter.atTop
      (nhds (inner ℂ (∑' n : ℕ, (v j n) • ζ n (-(j : ℤ)))
        (∑' k : ℕ, (v l k) • ζ k (-(l : ℤ))))) :=
    (hsum_j.hasSum.tendsto_sum_nat).inner (hsum_l.hasSum.tendsto_sum_nat)
  have hlim2 : Filter.Tendsto (fun N ↦ inner ℂ (uN N) (R ((j : ℤ) - (l : ℤ)) (wN N))) Filter.atTop
      (nhds (inner ℂ (conjSeqL2 (v l)) (R ((j : ℤ) - (l : ℤ)) (conjSeqL2 (v j))))) :=
    (seqL2_trunc_tendsto (conjSeqL2 (v l))).inner
      ((R ((j : ℤ) - (l : ℤ))).continuous.tendsto _ |>.comp (seqL2_trunc_tendsto (conjSeqL2 (v j))))
  have hlim1' : Filter.Tendsto (fun N ↦ inner ℂ (Xj N) (Xl N)) Filter.atTop
      (nhds (inner ℂ (conjSeqL2 (v l)) (R ((j : ℤ) - (l : ℤ)) (conjSeqL2 (v j))))) := by
    simpa only [hfin] using hlim2
  rw [tendsto_nhds_unique hlim1 hlim1']
  exact (spectralDensity_inner_fourier hspec hf_bdd ((j : ℤ) - (l : ℤ))
    (conjSeqL2 (v l)) (conjSeqL2 (v j))).2

/-- **Stochastic `L₂(P)` Spectral Isometry**:
For any stationary `L₂(P)` sequence `ζ` with correlation operators `R` and bounded spectral
density `f`, the `L₂(P)` squared norm of `stochasticCausalEstimate ζ v` equals the frequency-domain
spectral quadratic-form integral `(2π)^{-1} ∫_{-π}^{π} v(e^{iλ})ᵀ f(λ) conj(v(e^{iλ})) dλ`. -/
theorem stochasticCausalEstimate_norm_sq_eq_spectralIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ζ : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P)
    (R : ℤ → (SeqL2 →L[ℂ] SeqL2))
    (f : ℝ → (SeqL2 →L[ℂ] SeqL2))
    (hcorr : ∀ (l j : ℤ) (k n : ℕ),
      inner ℂ (ζ n j) (ζ k l) = inner ℂ (seqBasis k) (R (l - j) (seqBasis n)))
    (hspec : HasSpectralDensity R f)
    (hf_bdd : ∃ C : ℝ, ∀ lam : ℝ, ‖f lam‖ ≤ C)
    {v : ℕ → SeqL2} (hv : Summable (fun j : ℕ ↦ ‖v j‖)) :
    ‖stochasticCausalEstimate ζ v‖ ^ 2 =
      ((2 * Real.pi)⁻¹) *
        ∫ lam in (-Real.pi)..Real.pi, spectralQuadForm f (causalSpecEval v) lam := by
  have : IsFiniteMeasure freqMeasure := isFiniteMeasure_freqMeasure
  rcases hf_bdd with ⟨C, hC⟩
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
  let X : ℕ → MeasureTheory.Lp ℂ 2 P := fun j ↦ ∑' k : ℕ, (v j k) • ζ k (-(j : ℤ))
  have hX_sum : Summable X := summable_stochastic_outer hcorr hspec hv
  let SN : ℕ → MeasureTheory.Lp ℂ 2 P := fun N ↦ ∑ j ∈ Finset.range N, X j
  let VN : ℕ → ℝ → SeqL2 := fun N lam ↦
    ∑ j ∈ Finset.range N, Complex.exp (-Complex.I * (j : ℂ) * (lam : ℂ)) • v j
  have hVN_conj : ∀ N lam,
      conjSeqL2 (VN N lam) =
        ∑ j ∈ Finset.range N, Complex.exp (Complex.I * (j : ℂ) * (lam : ℂ)) • conjSeqL2 (v j) := by
    intro N lam; ext k
    have hsum1 : (VN N lam) k =
        ∑ j ∈ Finset.range N, Complex.exp (-Complex.I * (j : ℂ) * (lam : ℂ)) * v j k := by
      change (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 k) (VN N lam) = _
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]; rfl
    have hsum2 : (∑ j ∈ Finset.range N,
        Complex.exp (Complex.I * (j : ℂ) * (lam : ℂ)) • conjSeqL2 (v j)) k =
        ∑ j ∈ Finset.range N,
          Complex.exp (Complex.I * (j : ℂ) * (lam : ℂ)) * starRingEnd ℂ (v j k) := by
      change (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 k) _ = _
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]; rfl
    rw [conjSeqL2_apply, hsum1, hsum2, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, ← Complex.exp_conj]; congr 2; simp
  have hint_jl : ∀ j l : ℕ,
      Integrable (fun lam : ℝ ↦
        Complex.exp (Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (lam : ℂ)) *
          inner ℂ (conjSeqL2 (v l)) (f lam (conjSeqL2 (v j)))) freqMeasure := fun j l ↦
    (spectralDensity_inner_fourier hspec ⟨C, hC⟩ ((j : ℤ) - (l : ℤ))
      (conjSeqL2 (v l)) (conjSeqL2 (v j))).1
  have hsum_eq : ∀ N : ℕ,
      (fun lam : ℝ ↦ inner ℂ (conjSeqL2 (VN N lam)) (f lam (conjSeqL2 (VN N lam)))) =
      fun lam : ℝ ↦
        ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
          Complex.exp (Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (lam : ℂ)) *
            inner ℂ (conjSeqL2 (v l)) (f lam (conjSeqL2 (v j))) := fun N ↦
    funext fun lam ↦ by
      rw [hVN_conj N lam]
      simp only [map_sum, sum_inner, inner_sum, map_smul, inner_smul_left, inner_smul_right]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [map_mul, Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal]
      push_cast; ring
  have hfin_int : ∀ N : ℕ,
      Integrable (fun lam : ℝ ↦ inner ℂ (conjSeqL2 (VN N lam)) (f lam (conjSeqL2 (VN N lam))))
        freqMeasure := fun N ↦ by
    rw [hsum_eq N]
    exact integrable_finset_sum_aux _ _ fun j _ ↦
      integrable_finset_sum_aux _ _ fun l _ ↦ hint_jl j l
  have hfin_eq : ∀ N : ℕ,
      ((‖SN N‖ ^ 2 : ℝ) : ℂ) =
        ((2 * Real.pi : ℂ)⁻¹) *
          ∫ lam, inner ℂ (conjSeqL2 (VN N lam)) (f lam (conjSeqL2 (VN N lam))) ∂freqMeasure := by
    intro N
    have hnormC : ((‖SN N‖ ^ 2 : ℝ) : ℂ) = inner ℂ (SN N) (SN N) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hnormC]; simp only [SN, sum_inner, inner_sum]; rw [Finset.sum_comm]
    have hterm : ∀ j l : ℕ,
        inner ℂ (X j) (X l) =
          ((2 * Real.pi : ℂ)⁻¹) *
            ∫ lam, Complex.exp (Complex.I * (((j : ℤ) - (l : ℤ) : ℤ) : ℂ) * (lam : ℂ)) *
              inner ℂ (conjSeqL2 (v l)) (f lam (conjSeqL2 (v j))) ∂freqMeasure := fun j l ↦ by
      rw [← intervalIntegral_eq_freqMeasure]
      exact inner_stochastic_row_eq hcorr hspec ⟨C, hC⟩ v j l
    simp_rw [hterm, ← Finset.mul_sum]; congr 1
    rw [hsum_eq N, integral_finset_sum_aux _ _ fun j _ ↦
      integrable_finset_sum_aux _ _ fun l _ ↦ hint_jl j l]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_finset_sum_aux _ _ fun l _ ↦ hint_jl j l).symm
  have hVN_tend : ∀ lam : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ conjSeqL2 (VN N lam)) Filter.atTop
        (nhds (conjSeqL2 (causalSpecEval v lam))) := fun lam ↦ by
    have hconj_cont : Continuous conjSeqL2 := by
      rw [Metric.continuous_iff]
      exact fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
        simpa only [dist_eq_norm, ← conjSeqL2_sub, norm_conjSeqL2] using hy⟩
    exact (hconj_cont.tendsto _).comp (summable_exp_neg_I_smul hv lam).hasSum.tendsto_sum_nat
  have hpt : ∀ lam : ℝ,
      Filter.Tendsto (fun N : ℕ ↦ inner ℂ (conjSeqL2 (VN N lam)) (f lam (conjSeqL2 (VN N lam))))
        Filter.atTop
        (nhds (inner ℂ (conjSeqL2 (causalSpecEval v lam))
          (f lam (conjSeqL2 (causalSpecEval v lam))))) := fun lam ↦
    (hVN_tend lam).inner ((f lam).continuous.tendsto _ |>.comp (hVN_tend lam))
  set Mv : ℝ := ∑' j : ℕ, ‖v j‖
  have hMv0 : 0 ≤ Mv := tsum_nonneg fun _ ↦ norm_nonneg _
  have hquad_bound : ∀ (lam : ℝ) (w : SeqL2), ‖w‖ ≤ Mv →
      ‖inner ℂ (conjSeqL2 w) (f lam (conjSeqL2 w))‖ ≤ Mv * (C * Mv) := fun lam w hw ↦ by
    have hcw : ‖conjSeqL2 w‖ ≤ Mv := by rwa [norm_conjSeqL2]
    calc
      ‖inner ℂ (conjSeqL2 w) (f lam (conjSeqL2 w))‖
          ≤ ‖conjSeqL2 w‖ * ‖f lam (conjSeqL2 w)‖ := norm_inner_le_norm _ _
      _ ≤ ‖conjSeqL2 w‖ * (‖f lam‖ * ‖conjSeqL2 w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ Mv * (C * Mv) := by gcongr; exact hC lam
  have hVN_norm : ∀ N lam, ‖VN N lam‖ ≤ Mv := fun N lam ↦
    calc
      ‖VN N lam‖ ≤ ∑ j ∈ Finset.range N, ‖Complex.exp (-Complex.I * (j : ℂ) * (lam : ℂ)) • v j‖ :=
        norm_sum_le _ _
      _ = ∑ j ∈ Finset.range N, ‖v j‖ :=
          Finset.sum_congr rfl fun j _ ↦ norm_exp_neg_I_smul j lam (v j)
      _ ≤ Mv := hv.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _)
  have htend_rhs :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ Mv * (C * Mv))
      (fun N ↦ (hfin_int N).aestronglyMeasurable) (integrable_const _)
      (fun N ↦ Filter.Eventually.of_forall fun lam ↦ hquad_bound lam (VN N lam) (hVN_norm N lam))
      (Filter.Eventually.of_forall hpt)
  have hint_lim : Integrable
      (fun lam ↦ inner ℂ (conjSeqL2 (causalSpecEval v lam))
        (f lam (conjSeqL2 (causalSpecEval v lam)))) freqMeasure := by
    refine Integrable.mono' (integrable_const (Mv * (C * Mv)))
      (aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (fun N ↦ (hfin_int N).aestronglyMeasurable) (Filter.Eventually.of_forall hpt))
      (Filter.Eventually.of_forall fun lam ↦ hquad_bound lam (causalSpecEval v lam) ?_)
    rw [causalSpecEval_def]
    calc
      ‖∑' j : ℕ, Complex.exp (-Complex.I * (j : ℂ) * (lam : ℂ)) • v j‖
          ≤ ∑' j : ℕ, ‖Complex.exp (-Complex.I * (j : ℂ) * (lam : ℂ)) • v j‖ :=
            norm_tsum_le_tsum_norm (by simpa only [norm_exp_neg_I_smul] using hv)
      _ = Mv := by simp only [norm_exp_neg_I_smul, Mv]
  have hSN_tend : Filter.Tendsto (fun N : ℕ ↦ ((‖SN N‖ ^ 2 : ℝ) : ℂ)) Filter.atTop
      (nhds ((‖stochasticCausalEstimate ζ v‖ ^ 2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      (((continuous_norm.pow 2).tendsto _).comp hX_sum.hasSum.tendsto_sum_nat)
  have hSN_tend' : Filter.Tendsto (fun N : ℕ ↦ ((‖SN N‖ ^ 2 : ℝ) : ℂ)) Filter.atTop
      (nhds (((2 * Real.pi : ℂ)⁻¹) *
        ∫ lam, inner ℂ (conjSeqL2 (causalSpecEval v lam))
          (f lam (conjSeqL2 (causalSpecEval v lam))) ∂freqMeasure)) := by
    rw [show (fun N : ℕ ↦ ((‖SN N‖ ^ 2 : ℝ) : ℂ)) = _ from funext hfin_eq]
    exact tendsto_const_nhds.mul htend_rhs
  have hEqR := congrArg Complex.re (tendsto_nhds_unique hSN_tend hSN_tend')
  have hc : ((2 * Real.pi : ℂ)⁻¹) = (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [Complex.ofReal_re, hc, Complex.re_ofReal_mul, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm hint_lim, ← intervalIntegral_eq_freqMeasure] at hEqR
  exact hEqR

/-- **Stochastic Mean-Square Error Identity (`\label{eq10}`–`\label{eq11}`)**:
For uncorrelated stationary `L₂(P)` sequences `ζ, θ` with correlation operators `R_ζ, R_θ` and
bounded spectral densities `f, g`, the `L₂(P)` squared filtering error of `stochasticCausalEstimate`
equals `meanSquareError f g a h` identically. -/
theorem stochastic_mse_eq_meanSquareError
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ζ θ : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P)
    (R_ζ R_θ : ℤ → (SeqL2 →L[ℂ] SeqL2))
    (f g : ℝ → (SeqL2 →L[ℂ] SeqL2))
    (huncorr : ∀ (l j : ℤ) (k n : ℕ), inner ℂ (θ n j) (ζ k l) = 0)
    (hcorr_ζ : ∀ (l j : ℤ) (k n : ℕ),
      inner ℂ (ζ n j) (ζ k l) = inner ℂ (seqBasis k) (R_ζ (l - j) (seqBasis n)))
    (hcorr_θ : ∀ (l j : ℤ) (k n : ℕ),
      inner ℂ (θ n j) (θ k l) = inner ℂ (seqBasis k) (R_θ (l - j) (seqBasis n)))
    (hspec_ζ : HasSpectralDensity R_ζ f)
    (hspec_θ : HasSpectralDensity R_θ g)
    (hf_bdd : ∃ C : ℝ, ∀ lam : ℝ, ‖f lam‖ ≤ C)
    (hg_bdd : ∃ C : ℝ, ∀ lam : ℝ, ‖g lam‖ ≤ C)
    {a h : ℕ → SeqL2}
    (ha_l1 : Summable (fun j : ℕ ↦ ‖a j‖))
    (hh_l1 : Summable (fun j : ℕ ↦ ‖h j‖)) :
    ‖stochasticCausalEstimate ζ a -
        stochasticCausalEstimate (fun k j ↦ ζ k j + θ k j) h‖ ^ 2 =
      meanSquareError f g a h := by
  have hadd_est :
      stochasticCausalEstimate (fun k j ↦ ζ k j + θ k j) h =
        stochasticCausalEstimate ζ h + stochasticCausalEstimate θ h := by
    rw [stochasticCausalEstimate_def, stochasticCausalEstimate_def, stochasticCausalEstimate_def]
    have hrow : ∀ j : ℕ,
        (∑' k : ℕ, (h j k) • (ζ k (-(j : ℤ)) + θ k (-(j : ℤ)))) =
          (∑' k : ℕ, (h j k) • ζ k (-(j : ℤ))) + (∑' k : ℕ, (h j k) • θ k (-(j : ℤ))) :=
      fun j ↦ by
        simp_rw [smul_add]
        exact (Summable.of_norm (summable_stochastic_inner_and_bound hcorr_ζ hspec_ζ (h j)
          (-(j : ℤ))).1).tsum_add
          (Summable.of_norm (summable_stochastic_inner_and_bound hcorr_θ hspec_θ (h j)
            (-(j : ℤ))).1)
    simp_rw [hrow]
    exact (summable_stochastic_outer hcorr_ζ hspec_ζ hh_l1).tsum_add
      (summable_stochastic_outer hcorr_θ hspec_θ hh_l1)
  have hsub_est :
      stochasticCausalEstimate ζ a - stochasticCausalEstimate ζ h =
        stochasticCausalEstimate ζ (fun j ↦ a j - h j) := by
    rw [stochasticCausalEstimate_def, stochasticCausalEstimate_def, stochasticCausalEstimate_def,
      ← (summable_stochastic_outer hcorr_ζ hspec_ζ ha_l1).tsum_sub
        (summable_stochastic_outer hcorr_ζ hspec_ζ hh_l1)]
    refine tsum_congr fun j ↦ ?_
    rw [← (Summable.of_norm (summable_stochastic_inner_and_bound hcorr_ζ hspec_ζ (a j)
      (-(j : ℤ))).1).tsum_sub
      (Summable.of_norm (summable_stochastic_inner_and_bound hcorr_ζ hspec_ζ (h j)
        (-(j : ℤ))).1)]
    exact tsum_congr fun k ↦ (sub_smul (a j k) (h j k) (ζ k (-(j : ℤ)))).symm
  have hah_l1 : Summable (fun j : ℕ ↦ ‖a j - h j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ norm_sub_le _ _) (ha_l1.add hh_l1)
  have horth :
      inner ℂ (stochasticCausalEstimate θ h)
        (stochasticCausalEstimate ζ (fun j ↦ a j - h j)) = 0 := by
    have hrow_orth : ∀ j l : ℕ,
        inner ℂ (∑' n : ℕ, (h j n) • θ n (-(j : ℤ)))
          (∑' k : ℕ, ((a l - h l) k) • ζ k (-(l : ℤ))) = 0 := fun j l ↦ by
      have h1 : Summable (fun n : ℕ ↦ (h j n) • θ n (-(j : ℤ))) :=
        Summable.of_norm (summable_stochastic_inner_and_bound hcorr_θ hspec_θ (h j) (-(j : ℤ))).1
      have h2 : Summable (fun k : ℕ ↦ ((a l - h l) k) • ζ k (-(l : ℤ))) :=
        Summable.of_norm
          (summable_stochastic_inner_and_bound hcorr_ζ hspec_ζ (a l - h l) (-(l : ℤ))).1
      have hlim := Filter.Tendsto.inner (𝕜 := ℂ) h1.hasSum.tendsto_sum_nat h2.hasSum.tendsto_sum_nat
      have hzero : (fun N : ℕ ↦
          inner ℂ (∑ n ∈ Finset.range N, (h j n) • θ n (-(j : ℤ)))
            (∑ k ∈ Finset.range N, ((a l - h l) k) • ζ k (-(l : ℤ)))) = fun _ ↦ (0 : ℂ) :=
        funext fun N ↦ by
          rw [sum_inner]; refine Finset.sum_eq_zero fun n _ ↦ ?_
          rw [inner_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp only [inner_smul_left, inner_smul_right, huncorr (-(l : ℤ)) (-(j : ℤ)) k n, mul_zero]
      rw [hzero] at hlim; exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hlim := Filter.Tendsto.inner (𝕜 := ℂ)
      (summable_stochastic_outer hcorr_θ hspec_θ hh_l1).hasSum.tendsto_sum_nat
      (summable_stochastic_outer hcorr_ζ hspec_ζ hah_l1).hasSum.tendsto_sum_nat
    have hzero : (fun N : ℕ ↦
        inner ℂ (∑ j ∈ Finset.range N, ∑' n : ℕ, (h j n) • θ n (-(j : ℤ)))
          (∑ l ∈ Finset.range N, ∑' k : ℕ, ((a l - h l) k) • ζ k (-(l : ℤ)))) =
        fun _ ↦ (0 : ℂ) :=
      funext fun N ↦ by
        rw [sum_inner]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [inner_sum]; exact Finset.sum_eq_zero fun l _ ↦ hrow_orth j l
    rw [hzero] at hlim; exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hdiff :
      stochasticCausalEstimate ζ a - stochasticCausalEstimate (fun k j ↦ ζ k j + θ k j) h =
        stochasticCausalEstimate ζ (fun j ↦ a j - h j) - stochasticCausalEstimate θ h := by
    rw [hadd_est, ← sub_sub, hsub_est]
  rw [hdiff, norm_sub_sq (𝕜 := ℂ)]
  simp only [RCLike.re_to_complex]
  rw [← inner_conj_symm (stochasticCausalEstimate ζ (fun j ↦ a j - h j))
      (stochasticCausalEstimate θ h),
    horth, map_zero, Complex.zero_re, mul_zero, sub_zero,
    stochasticCausalEstimate_norm_sq_eq_spectralIntegral ζ R_ζ f hcorr_ζ hspec_ζ hf_bdd hah_l1,
    stochasticCausalEstimate_norm_sq_eq_spectralIntegral θ R_θ g hcorr_θ hspec_θ hg_bdd hh_l1,
    meanSquareError_def]
  have hsub_eval : causalSpecEval (fun j ↦ a j - h j) =
      fun lam ↦ causalSpecEval a lam - causalSpecEval h lam :=
    funext fun lam ↦ by
      rw [causalSpecEval_def, causalSpecEval_def, causalSpecEval_def]
      simp_rw [smul_sub]
      exact (summable_exp_neg_I_smul ha_l1 lam).tsum_sub (summable_exp_neg_I_smul hh_l1 lam)
  rw [hsub_eval]

/-- Non-vacuity witness for `stochastic_mse_eq_meanSquareError`: on the uniform probability space
`((-π, π], (2π)⁻¹ dλ)` with orthogonal Fourier modes forming single-coordinate white-noise
sequences `ζ, θ`, the `L₂(P)` squared filtering error equals `meanSquareError f g a h = 1 / 2 > 0`.
-/
theorem stochastic_mse_witness :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (ζ θ : ℕ → ℤ → MeasureTheory.Lp ℂ 2 P)
      (R_ζ R_θ : ℤ → (SeqL2 →L[ℂ] SeqL2))
      (f g : ℝ → (SeqL2 →L[ℂ] SeqL2))
      (a h : ℕ → SeqL2),
      (∀ (l j : ℤ) (k n : ℕ), inner ℂ (θ n j) (ζ k l) = 0) ∧
      (∀ (l j : ℤ) (k n : ℕ),
        inner ℂ (ζ n j) (ζ k l) = inner ℂ (seqBasis k) (R_ζ (l - j) (seqBasis n))) ∧
      (∀ (l j : ℤ) (k n : ℕ),
        inner ℂ (θ n j) (θ k l) = inner ℂ (seqBasis k) (R_θ (l - j) (seqBasis n))) ∧
      HasSpectralDensity R_ζ f ∧
      HasSpectralDensity R_θ g ∧
      ‖stochasticCausalEstimate ζ a -
          stochasticCausalEstimate (fun k j ↦ ζ k j + θ k j) h‖ ^ 2 =
        meanSquareError f g a h ∧
      meanSquareError f g a h = 1 / 2 ∧
      0 < meanSquareError f g a h := by
  let P : Measure ℝ := (ENNReal.ofReal (2 * Real.pi))⁻¹ • freqMeasure
  have hP_prob : IsProbabilityMeasure P := ⟨by
    change (ENNReal.ofReal (2 * Real.pi))⁻¹ * freqMeasure Set.univ = 1
    rw [freqMeasure_univ]
    exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top⟩
  have hmode_mem : ∀ m : ℤ,
      MemLp (fun ω : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (ω : ℂ))) 2 P := fun m ↦
    MemLp.of_bound
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        simpa only [smul_eq_mul, mul_one, norm_one] using (norm_exp_I_int_smul m ω (1 : ℂ)).le)
  let mode : ℤ → MeasureTheory.Lp ℂ 2 P := fun m ↦ (hmode_mem m).toLp _
  have hmode_inner : ∀ m n : ℤ, inner ℂ (mode m) (mode n) = if n = m then 1 else 0 := fun m n ↦ by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun ω : ℝ ↦ inner ℂ (mode m ω) (mode n ω)) =ᵐ[P]
        fun ω : ℝ ↦ Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (ω : ℂ)) := by
      filter_upwards [(hmode_mem m).coeFn_toLp, (hmode_mem n).coeFn_toLp] with ω hm hn
      rw [hm, hn, RCLike.inner_apply, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]
      push_cast; ring
    rw [integral_congr_ae hae, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity), ← intervalIntegral_eq_freqMeasure,
      integral_exp_I_int_pi (n - m)]
    split_ifs with h1 h2
    · have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      rw [Complex.real_smul]; push_cast; field_simp [hpi_ne]
    · omega
    · omega
    · simp
  let e0 : SeqL2 := seqBasis 0
  let R : ℤ → (SeqL2 →L[ℂ] SeqL2) := fun m ↦ if m = 0 then rankOneOp e0 e0 else 0
  let f : ℝ → (SeqL2 →L[ℂ] SeqL2) := fun _ ↦ rankOneOp e0 e0
  let mkSeq : ℤ → ℕ → ℤ → MeasureTheory.Lp ℂ 2 P :=
    fun s k j ↦ if k = 0 then mode (2 * j + s) else 0
  have hmk_corr : ∀ (s : ℤ) (l j : ℤ) (k n : ℕ),
      inner ℂ (mkSeq s n j) (mkSeq s k l) = inner ℂ (seqBasis k) (R (l - j) (seqBasis n)) := by
    intro s l j k n; dsimp only [mkSeq, R, e0]
    by_cases hk : k = 0 <;> by_cases hn : n = 0
    · subst hk hn; simp only [↓reduceIte, hmode_inner]
      by_cases hlj : l - j = 0
      · simp [hlj, show 2 * l + s = 2 * j + s by omega]
      · simp [hlj, show 2 * l + s ≠ 2 * j + s by omega]
    · subst hk; simp only [hn, ↓reduceIte, inner_zero_left]; split_ifs <;> simp [seqBasis_apply, hn]
    · subst hn; simp only [hk, ↓reduceIte, inner_zero_right]
      split_ifs <;> simp [seqBasis_apply, Ne.symm hk]
    · simp only [hn, ↓reduceIte, inner_zero_left]; split_ifs <;> simp [seqBasis_apply, hn]
  have huncorr : ∀ (l j : ℤ) (k n : ℕ), inner ℂ (mkSeq 1 n j) (mkSeq 0 k l) = 0 := fun l j k n ↦ by
    dsimp only [mkSeq]; split_ifs
    · rw [hmode_inner]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    all_goals simp
  have hspec : HasSpectralDensity R f :=
    { periodic := fun _ ↦ rfl
      integrable_entry := fun _ _ ↦ by dsimp only [f]; exact intervalIntegrable_const
      positive_semidefinite := fun _ x ↦ by
        simp only [f, rankOneOp_apply, inner_smul_right]
        rw [← inner_conj_symm e0 x, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨sq_nonneg _, rfl⟩
      fourier_repr := fun j k n ↦ by
        dsimp only [R, f]
        rw [intervalIntegral.integral_mul_const, integral_exp_I_int_pi j]
        split_ifs with hj
        · have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
            exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
          field_simp [hpi_ne]
        · simp
      trace_summable := by
        have heq : (fun k : ℕ ↦ ((2 * Real.pi : ℝ)⁻¹) *
            ∫ lam in (-Real.pi)..Real.pi, (inner ℂ (seqBasis k) (f lam (seqBasis k))).re) =
            fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0 := funext fun k ↦ by
          by_cases hk : k = 0
          · subst hk
            simp only [f, e0, rankOneOp_apply, inner_smul_right, inner_seqBasis_left,
              seqBasis_apply, ↓reduceIte, mul_one, Complex.one_re,
              intervalIntegral.integral_const, smul_eq_mul]
            have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
            rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]; field_simp [hpi_ne]
          · simp [f, e0, rankOneOp_apply, seqBasis_apply, hk]
        rw [heq]
        exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
          simp [Finset.mem_singleton.not.mp hk] }
  let a : ℕ → SeqL2 := Pi.single 0 e0
  let h : ℕ → SeqL2 := Pi.single 0 ((1 / 2 : ℂ) • e0)
  have hsingle_l1 : ∀ v : SeqL2, Summable (fun j : ℕ ↦ ‖(Pi.single 0 v : ℕ → SeqL2) j‖) :=
    fun v ↦ summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by
      simp [Pi.single_eq_of_ne (Finset.mem_singleton.not.mp hj)]
  have hmse_eq := stochastic_mse_eq_meanSquareError (mkSeq 0) (mkSeq 1) R R f f huncorr
    (hmk_corr 0) (hmk_corr 1) hspec hspec ⟨‖rankOneOp e0 e0‖, fun _ ↦ le_rfl⟩
    ⟨‖rankOneOp e0 e0‖, fun _ ↦ le_rfl⟩ (hsingle_l1 e0) (hsingle_l1 ((1 / 2 : ℂ) • e0))
  have heval_single : ∀ (v : SeqL2) (lam : ℝ), causalSpecEval (Pi.single 0 v) lam = v :=
    fun v lam ↦ by
      rw [causalSpecEval_def]; dsimp only
      exact (tsum_eq_single 0 fun j hj ↦ by simp [Pi.single_eq_of_ne hj]).trans (by simp)
  have he0_conj : conjSeqL2 e0 = e0 := by
    ext k; simp only [conjSeqL2_apply, e0, seqBasis_apply]; split_ifs <;> simp
  have hmse_val : meanSquareError f f a h = 1 / 2 := by
    rw [meanSquareError_def]
    have hq2 : ∀ lam : ℝ, spectralQuadForm f (causalSpecEval h) lam = 1 / 4 := fun lam ↦ by
      rw [spectralQuadForm_def, heval_single, conjSeqL2_smul, he0_conj]
      simp only [f, rankOneOp_apply, inner_smul_right, inner_smul_left, star_div₀, star_one,
        star_ofNat, e0, inner_seqBasis_left, seqBasis_apply, ↓reduceIte]; norm_num
    have hq1 : ∀ lam : ℝ,
        spectralQuadForm f (fun l ↦ causalSpecEval a l - causalSpecEval h l) lam = 1 / 4 :=
      fun lam ↦ by
        have hsub : causalSpecEval a lam - causalSpecEval h lam = causalSpecEval h lam := by
          rw [heval_single, heval_single, sub_eq_iff_eq_add, ← add_smul]; norm_num
        rw [spectralQuadForm_def, hsub, ← spectralQuadForm_def, hq2 lam]
    simp_rw [hq1, hq2, intervalIntegral.integral_const, smul_eq_mul]
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]; field_simp [hpi_ne]; ring
  exact ⟨P, hP_prob, mkSeq 0, mkSeq 1, R, R, f, f, a, h, huncorr, hmk_corr 0, hmk_corr 1,
    hspec, hspec, hmse_eq, hmse_val, by linarith⟩

end Papers.arxiv_2511_00990
