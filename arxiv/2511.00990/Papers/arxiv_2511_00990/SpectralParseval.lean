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

public import Papers.arxiv_2511_00990.Defs

/-!
# Frequency-Domain Parseval Identities and Factorized MSE Decompositions

Spectral quadratic-form identities, causal convolution Fourier-series convergence, frequency-domain
Parseval identities (`parseval_causalConv`), and factorized mean-square error decompositions
(`mse_factorized_signal`, `mse_factorized_noise`) for Section 3 of Iryna Dubovets'ka and
Mykhailo Moklyachuk, *Filtering of periodically correlated processes* (`arXiv:2511.00990`).

## Source correspondence

- Spectral quadratic-form properties (`Section 3`, lines 231–267):
  `spectralQuadForm_add_right`, `spectralQuadForm_factor_eq_norm_sq`.
- Causal convolution spectral evaluation and Parseval identity (`Section 3`):
  `HasCausalConvSpec`, `summable_exp_neg_I_smul`, `parseval_causalConv`,
  `hasCausalConvSpec_of_summable_norm`.
- Factorized MSE identities (`Section 3`, lines 231–234 and 261–267):
  `mse_factorized_signal`, `mse_factorized_noise`.
-/

@[expose] public section

open scoped ComplexConjugate ENNReal
open MeasureTheory

namespace Papers.arxiv_2511_00990

/-! ### 1. Quadratic Forms and Frequency-Domain Parseval Identities -/

/-- Additivity of the spectral quadratic form in the operator-valued density (`Section 3`). -/
lemma spectralQuadForm_add_right (f g : ℝ → (SeqL2 →L[ℂ] SeqL2))
    (v : ℝ → SeqL2) (lam : ℝ) :
    spectralQuadForm (fun l ↦ f l + g l) v lam =
      spectralQuadForm f v lam + spectralQuadForm g v lam := by
  simp only [spectralQuadForm_def, add_apply, inner_add_right, Complex.add_re]

/-- Factorized spectral quadratic form `v(λ)ᵀ Φ(λ) Φ(λ)^* conj(v(λ)) = ‖Φ(λ)ᵀ v(λ)‖²`
(`Section 3`). -/
lemma spectralQuadForm_factor_eq_norm_sq {M : ℕ}
    {f : ℝ → (SeqL2 →L[ℂ] SeqL2)} {PhiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {lam : ℝ}
    (hfac : f lam = (PhiLam lam).comp (ContinuousLinearMap.adjoint (PhiLam lam)))
    (v : ℝ → SeqL2) :
    spectralQuadForm f v lam = ‖opTranspose (PhiLam lam) (v lam)‖ ^ 2 := by
  rw [spectralQuadForm_def, hfac, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, opTranspose_apply, norm_conjInnov]
  have hre : (inner ℂ (ContinuousLinearMap.adjoint (PhiLam lam) (conjSeqL2 (v lam)))
      (ContinuousLinearMap.adjoint (PhiLam lam) (conjSeqL2 (v lam)))).re =
      ‖ContinuousLinearMap.adjoint (PhiLam lam) (conjSeqL2 (v lam))‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  exact hre

/-- Convergence of the causal convolution Fourier series `∑_{q=0}^∞ (Φ v)_q e^{-i q λ}` to
`Φ(λ)ᵀ v(e^{iλ})` with `ℓ₁`-summable coefficients (`Section 3`). -/
def HasCausalConvSpec {M : ℕ} (phi : ℕ → (InnovSpace M →L[ℂ] SeqL2))
    (PhiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)) (v : ℕ → SeqL2) : Prop :=
  (∀ lam : ℝ,
    HasSum (fun q : ℕ ↦ Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • causalConv phi v q)
      (opTranspose (PhiLam lam) (causalSpecEval v lam))) ∧
  Summable (fun q : ℕ ↦ ‖causalConv phi v q‖)

lemma HasCausalConvSpec.summable {M : ℕ} {phi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {PhiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)} {v : ℕ → SeqL2}
    (hv : HasCausalConvSpec phi PhiLam v) :
    Summable (fun q : ℕ ↦ ‖causalConv phi v q‖) := hv.2

/-- Unimodular scalar phase scaling preserves norm in any complex normed space. -/
lemma norm_exp_I_int_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℤ) (lam : ℝ) (x : E) :
    ‖Complex.exp (Complex.I * (n : ℂ) * (lam : ℂ)) • x‖ = ‖x‖ := by
  rw [norm_smul, Complex.norm_exp]
  have hre : (Complex.I * (n : ℂ) * (lam : ℂ)).re = 0 := by simp [Complex.mul_re]
  rw [hre, Real.exp_zero, one_mul]

/-- Unimodular negative-frequency phase scaling preserves norm in any complex normed space. -/
lemma norm_exp_neg_I_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : ℕ) (lam : ℝ) (x : E) :
    ‖Complex.exp (-Complex.I * (k : ℂ) * (lam : ℂ)) • x‖ = ‖x‖ := by
  have h : -Complex.I * (k : ℂ) * (lam : ℂ) = Complex.I * ((-(k : ℤ) : ℤ) : ℂ) * (lam : ℂ) := by
    push_cast
    ring
  rw [h, norm_exp_I_int_smul]

/-- Summability of `e^{-i q λ} w_q` from `ℓ₁` norm summability. -/
lemma summable_exp_neg_I_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {w : ℕ → E} (hw : Summable (fun q : ℕ ↦ ‖w q‖)) (lam : ℝ) :
    Summable (fun q : ℕ ↦ Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w q) :=
  Summable.of_norm (by simpa only [norm_exp_neg_I_smul] using hw)

/-- Pointwise product of two nonnegative summable sequences on `ℕ` is summable. -/
lemma summable_mul_ptwise {f g : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) (hf : Summable f) (hg : Summable g) :
    Summable (fun q : ℕ ↦ f q * g q) :=
  Summable.of_nonneg_of_le (fun q ↦ mul_nonneg (hf0 q) (hg0 q))
    (fun q ↦ mul_le_mul_of_nonneg_left (hg.le_tsum q fun _ _ ↦ hg0 _) (hf0 q))
    (hf.mul_right (∑' n, g n))

/-- `ℓ₁` norm summability implies `ℓ₂` squared-norm summability. -/
lemma summable_sq_norm {E : Type*} [NormedAddCommGroup E] {w : ℕ → E}
    (hw : Summable (fun q : ℕ ↦ ‖w q‖)) : Summable (fun q : ℕ ↦ ‖w q‖ ^ 2) := by
  simpa only [sq] using
    summable_mul_ptwise (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hw hw

/-- Operator norm bound for `opTranspose`. -/
lemma opTranspose_norm_le {M : ℕ} (T : InnovSpace M →L[ℂ] SeqL2) :
    ‖opTranspose T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
  rw [opTranspose_apply, norm_conjInnov]
  exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by simp)

/-- Norm bound for `opConj T v`. -/
lemma norm_opConj_apply {M : ℕ} (T : InnovSpace M →L[ℂ] SeqL2) (v : InnovSpace M) :
    ‖opConj T v‖ ≤ ‖T‖ * ‖v‖ := by
  rw [opConj_apply, norm_conjSeqL2]
  exact (ContinuousLinearMap.le_opNorm T _).trans_eq (by rw [norm_conjInnov])

/-- Norm bound for `invOpConj B x`. -/
lemma norm_invOpConj_apply {M : ℕ} (B : SeqL2 →L[ℂ] InnovSpace M) (x : SeqL2) :
    ‖invOpConj B x‖ ≤ ‖B‖ * ‖x‖ := by
  rw [invOpConj_apply, norm_conjInnov]
  exact (ContinuousLinearMap.le_opNorm B _).trans_eq (by rw [norm_conjSeqL2])

private def sigmaAntidiagEquiv : (Σ q : ℕ, Finset.antidiagonal q) ≃ ℕ × ℕ where
  toFun s := s.2.1
  invFun p := ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
  left_inv := by
    rintro ⟨q, ⟨p, hp⟩⟩
    rw [Finset.mem_antidiagonal] at hp
    subst hp
    rfl
  right_inv _ := rfl

/-- Cauchy-product summability of nonnegative summable sequences on `ℕ`. -/
lemma summable_antidiagonal_mul {f g : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) (hf : Summable f) (hg : Summable g) :
    Summable (fun q : ℕ ↦ ∑ p ∈ Finset.antidiagonal q, f p.1 * g p.2) := by
  have hsig : Summable (fun s : Σ q : ℕ, Finset.antidiagonal q ↦ f s.2.1.1 * g s.2.1.2) :=
    sigmaAntidiagEquiv.summable_iff.mpr (hf.mul_of_nonneg hg hf0 hg0)
  exact hsig.sigma.congr fun q ↦
    Finset.tsum_subtype' (Finset.antidiagonal q) (fun p ↦ f p.1 * g p.2)

/-- Cauchy-product `HasSum` for continuous bilinear maps under `ℓ₁` norm summability. -/
lemma hasSum_antidiagonal_clm {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (B : E →L[ℂ] F →L[ℂ] G) {a : ℕ → E} {b : ℕ → F} {x : E} {y : F}
    (ha : HasSum a x) (hb : HasSum b y)
    (ha_norm : Summable (fun u : ℕ ↦ ‖a u‖)) (hb_norm : Summable (fun v : ℕ ↦ ‖b v‖)) :
    HasSum (fun q : ℕ ↦ ∑ p ∈ Finset.antidiagonal q, B (a p.1) (b p.2)) (B x y) := by
  have hprod : Summable (fun p : ℕ × ℕ ↦ B (a p.1) (b p.2)) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ (B.le_opNorm₂ (a p.1) (b p.2)).trans_eq (by ring))
      ((ha_norm.mul_left ‖B‖).mul_of_nonneg hb_norm
        (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun _ ↦ norm_nonneg _)))
  have htsum_eq : ∑' p : ℕ × ℕ, B (a p.1) (b p.2) = B x y := by
    rw [hprod.tsum_prod]
    have hinner : (fun u : ℕ ↦ ∑' v : ℕ, B (a u) (b v)) = fun u : ℕ ↦ B (a u) y := by
      ext u
      rw [← (B (a u)).map_tsum hb.summable, hb.tsum_eq]
    rw [hinner]
    have hsum_B : Summable (fun u : ℕ ↦ B (a u)) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun u ↦ B.le_opNorm (a u)) (ha_norm.mul_left ‖B‖))
    have heval : (fun u : ℕ ↦ B (a u) y) =
        fun u : ℕ ↦ (ContinuousLinearMap.apply ℂ G y) (B (a u)) := rfl
    rw [heval, ← (ContinuousLinearMap.apply ℂ G y).map_tsum hsum_B, ← B.map_tsum ha.summable,
      ha.tsum_eq, ContinuousLinearMap.apply_apply]
  have hsig : HasSum (fun s : Σ q : ℕ, Finset.antidiagonal q ↦ B (a s.2.1.1) (b s.2.1.2)) (B x y) :=
    htsum_eq ▸ (sigmaAntidiagEquiv.hasSum_iff.mpr hprod.hasSum)
  have hsum_q :=
    hsig.summable.sigma.hasSum_iff.mpr (hsig.summable.tsum_sigma.symm.trans hsig.tsum_eq)
  exact hsum_q.congr_fun fun q ↦
    (Finset.tsum_subtype' (Finset.antidiagonal q) (fun p ↦ B (a p.1) (b p.2))).symm

private lemma continuous_tsum_innov {M : ℕ} {w : ℕ → InnovSpace M}
    (hw : Summable (fun q : ℕ ↦ ‖w q‖)) :
    Continuous (fun lam : ℝ ↦ ∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w q) :=
  continuous_tsum
    (fun q ↦ (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).smul continuous_const)
    hw fun q lam ↦ by rw [norm_exp_neg_I_smul]

private lemma fourier_neg_nat_eq (q : ℕ) (lam : ℝ) :
    fourier (T := Real.pi - (-Real.pi)) (-(q : ℤ))
      (lam : AddCircle (Real.pi - (-Real.pi))) =
      Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hT : ((Real.pi - (-Real.pi) : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by
    push_cast
    ring
  rw [hT]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  push_cast
  ring

private lemma not_mem_range_neg_nat {i : ℤ}
    (hi : i ∉ Set.range (fun k : ℕ ↦ -(k : ℤ))) : ¬ i ≤ 0 := by
  intro h
  refine hi ⟨(-i).toNat, ?_⟩
  dsimp only
  have h1 : (↑((-i).toNat) : ℤ) = -i := Int.toNat_of_nonneg (by omega)
  omega

/-- Uniqueness of `ℓ₁`-summable causal one-sided Fourier series coefficients on `ℝ`. -/
lemma scalar_causal_fourier_coeff_unique {f g : ℕ → ℂ}
    (hf : Summable (fun k : ℕ ↦ ‖f k‖)) (hg : Summable (fun k : ℕ ↦ ‖g k‖))
    (heq : ∀ lam : ℝ,
      (∑' k : ℕ, Complex.exp (-Complex.I * (k : ℂ) * (lam : ℂ)) * f k) =
        (∑' k : ℕ, Complex.exp (-Complex.I * (k : ℂ) * (lam : ℂ)) * g k)) :
    f = g := by
  let T : ℝ := Real.pi - (-Real.pi)
  have hT : Fact (0 < T) := ⟨by
    dsimp [T]
    linarith [Real.pi_pos]⟩
  have hinj : Function.Injective (fun k : ℕ ↦ -(k : ℤ)) := by
    intro a b h
    dsimp at h
    omega
  have mk_seq (u : ℕ → ℂ) (hu : Summable (fun k : ℕ ↦ ‖u k‖)) :
      ∃ c : ℤ → ℂ, (∀ k : ℕ, c (-(k : ℤ)) = u k) ∧ Summable (fun i : ℤ ↦ ‖c i‖) ∧
        ∀ lam : ℝ,
          (∑' i : ℤ, fourier (T := T) i (lam : AddCircle T) • c i) =
            ∑' k : ℕ, Complex.exp (-Complex.I * (k : ℂ) * (lam : ℂ)) * u k := by
    let c : ℤ → ℂ := fun i ↦ if i ≤ 0 then u (-i).toNat else 0
    refine ⟨c, fun k ↦ by simp [c], ?_, fun lam ↦ ?_⟩
    · rw [← hinj.summable_iff (fun i hi ↦ by
        simp only [c, not_mem_range_neg_nat hi, ↓reduceIte, norm_zero])]
      have hcomp : (fun k : ℕ ↦ ‖c (-(k : ℤ))‖) = fun k : ℕ ↦ ‖u k‖ := by
        ext k
        simp [c]
      simpa only [Function.comp_def, hcomp] using hu
    · rw [← hinj.tsum_eq (fun i hi ↦ by
        by_contra hni
        exact hi (by simp [c, not_mem_range_neg_nat hni]))]
      refine tsum_congr fun k ↦ ?_
      have hck : c (-(k : ℤ)) = u k := by simp [c]
      rw [fourier_neg_nat_eq, hck, smul_eq_mul]
  rcases mk_seq f hf with ⟨cf, hcf_neg, hcf_norm, hcf_sum⟩
  rcases mk_seq g hg with ⟨cg, hcg_neg, hcg_norm, hcg_sum⟩
  ext q
  have h1 := congrFun (fourierCoeff_tsum_fourier_smul (T := T) hcf_norm) (-(q : ℤ))
  have h2 := congrFun (fourierCoeff_tsum_fourier_smul (T := T) hcg_norm) (-(q : ℤ))
  have hfn :
      (fun x : AddCircle T ↦ ∑' i : ℤ, fourier (T := T) i x • cf i) =
        (fun x : AddCircle T ↦ ∑' i : ℤ, fourier (T := T) i x • cg i) := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H lam => rw [hcf_sum lam, hcg_sum lam, heq lam]
  rw [hfn] at h1
  rw [← hcf_neg q, ← h1, h2, hcg_neg q]

private lemma parseval_causalSpec_coord {M : ℕ} (w : ℕ → InnovSpace M)
    (hw : Summable (fun q : ℕ ↦ ‖w q‖)) (m : Fin M) :
    ((2 * Real.pi)⁻¹) *
        ∫ lam in (-Real.pi)..Real.pi,
          ‖(∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w q) m‖ ^ 2 =
      ∑' q : ℕ, ‖w q m‖ ^ 2 := by
  have hab : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  let T : ℝ := Real.pi - (-Real.pi)
  have hT : Fact (0 < T) := ⟨by
    dsimp [T]
    linarith [Real.pi_pos]⟩
  have hT2 : Real.pi - (-Real.pi) = 2 * Real.pi := by ring
  have hwm : Summable (fun q : ℕ ↦ ‖w q m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ PiLp.norm_apply_le (w q) m) hw
  let c : ℤ → ℂ := fun i ↦ if i ≤ 0 then w (-i).toNat m else 0
  have hc_neg : ∀ q : ℕ, c (-(q : ℤ)) = w q m := fun q ↦ by simp [c]
  have hinj : Function.Injective (fun q : ℕ ↦ -(q : ℤ)) := by
    intro a b h
    dsimp at h
    omega
  have hc_norm : Summable (fun i : ℤ ↦ ‖c i‖) := by
    rw [← hinj.summable_iff (fun i hi ↦ by
      simp only [c, not_mem_range_neg_nat hi, ↓reduceIte, norm_zero])]
    simpa only [Function.comp_def, hc_neg] using hwm
  let g : AddCircle T → ℂ := fun x ↦ ∑' i : ℤ, fourier (T := T) i x • c i
  have hg_coe : ∀ lam : ℝ,
      g (lam : AddCircle T) =
        (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w q) m := by
    intro lam
    dsimp only [g]
    rw [← hinj.tsum_eq (fun i hi ↦ by
      by_contra hni
      exact hi (by simp [c, not_mem_range_neg_nat hni]))]
    have hproj :
        (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w q).ofLp m =
          ∑' q : ℕ, (Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w q).ofLp m :=
      (EuclideanSpace.proj m).map_tsum (summable_exp_neg_I_smul hw lam)
    rw [hproj]
    refine tsum_congr fun q ↦ ?_
    rw [fourier_neg_nat_eq, hc_neg]
    simp [smul_eq_mul]
  have hfcoeffOn : ∀ i : ℤ,
      fourierCoeffOn hab
        (fun lam ↦ (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w q) m) i = c i := by
    intro i
    rw [fourierCoeffOn_eq_integral]
    have h1 := congrFun (fourierCoeff_tsum_fourier_smul (T := T) hc_norm) i
    have hadd_pi : -Real.pi + T = Real.pi := by
      dsimp [T]
      ring
    rw [fourierCoeff_eq_intervalIntegral g i (-Real.pi), hadd_pi] at h1
    rw [← h1]
    congr 1
    exact intervalIntegral.integral_congr fun lam _ ↦ by rw [hg_coe]
  have hcont : Continuous
      (fun lam : ℝ ↦ (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w q) m) :=
    (EuclideanSpace.proj m).continuous.comp (continuous_tsum_innov hw)
  have hL2 : MemLp
      (fun lam : ℝ ↦ (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w q) m)
      2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
      (hcont.norm.pow 2).integrableOn_Ioc
  have hparseval := tsum_sq_fourierCoeffOn hab hL2
  simp only [hfcoeffOn, smul_eq_mul] at hparseval
  rw [hT2] at hparseval
  have htsum_c : ∑' i : ℤ, ‖c i‖ ^ 2 = ∑' q : ℕ, ‖w q m‖ ^ 2 := by
    refine (hinj.tsum_eq ?_).symm.trans (by simp [hc_neg])
    intro i hi
    by_contra hni
    exact hi (by simp [c, not_mem_range_neg_nat hni])
  rw [← hparseval, htsum_c]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have hint_sum : ∀ t : Finset ι,
      (∀ i ∈ t, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun x ↦ ∑ j ∈ t, f j x) volume a b := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      exact intervalIntegrable_const
    | insert j t hj iht =>
      intro ht
      simp only [Finset.sum_insert hj]
      exact (ht j (Finset.mem_insert_self j t)).add
        (iht fun k hk ↦ ht k (Finset.mem_insert_of_mem hk))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add
        (hf i (Finset.mem_insert_self i s))
        (hint_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma parseval_causalSpec {M : ℕ} (w : ℕ → InnovSpace M)
    (hw : Summable (fun q : ℕ ↦ ‖w q‖)) :
    ((2 * Real.pi)⁻¹) *
        ∫ lam in (-Real.pi)..Real.pi,
          ‖∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w q‖ ^ 2 =
      seqNormSq w := by
  have hcoord : ∀ lam : ℝ,
      ‖∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w q‖ ^ 2 =
        ∑ m : Fin M,
          ‖(∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w q) m‖ ^ 2 := fun lam ↦ by
    simpa using EuclideanSpace.norm_sq_eq
      (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w q)
  have hint_m : ∀ m : Fin M,
      IntervalIntegrable
        (fun lam : ℝ ↦
          ‖(∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w q) m‖ ^ 2)
        volume (-Real.pi) Real.pi := fun m ↦
    (((EuclideanSpace.proj m).continuous.comp
      (continuous_tsum_innov hw)).norm.pow 2).intervalIntegrable _ _
  simp_rw [hcoord]
  rw [intervalIntegral_finset_sum Finset.univ _ (-Real.pi) Real.pi (fun m _ ↦ hint_m m),
    Finset.mul_sum]
  simp_rw [parseval_causalSpec_coord w hw]
  have hsum_m : ∀ m : Fin M, Summable (fun q : ℕ ↦ ‖w q m‖ ^ 2) := fun m ↦
    summable_sq_norm
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ PiLp.norm_apply_le (w q) m) hw)
  rw [← Summable.tsum_finsetSum (fun m _ ↦ hsum_m m), seqNormSq_def]
  exact tsum_congr fun q ↦ by simpa using (EuclideanSpace.norm_sq_eq (w q)).symm

private lemma parseval_causalSpec_inner {M : ℕ} (w₁ w₂ : ℕ → InnovSpace M)
    (hw₁ : Summable (fun q : ℕ ↦ ‖w₁ q‖)) (hw₂ : Summable (fun q : ℕ ↦ ‖w₂ q‖)) :
    ((2 * Real.pi)⁻¹) *
        ∫ lam in (-Real.pi)..Real.pi,
          (inner ℂ
            (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w₂ q)
            (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w₁ q)).re =
      (seqInner w₁ w₂).re := by
  have hw_add : Summable (fun q : ℕ ↦ ‖w₁ q + w₂ q‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ norm_add_le _ _) (hw₁.add hw₂)
  have hw_sub : Summable (fun q : ℕ ↦ ‖w₁ q - w₂ q‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ norm_sub_le _ _) (hw₁.add hw₂)
  have hp1 := parseval_causalSpec (fun q ↦ w₁ q + w₂ q) hw_add
  have hp2 := parseval_causalSpec (fun q ↦ w₁ q - w₂ q) hw_sub
  have htsum_add : ∀ lam : ℝ,
      (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • (w₁ q + w₂ q)) =
        (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w₁ q) +
          (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w₂ q) := fun lam ↦ by
    simp_rw [smul_add]
    exact (summable_exp_neg_I_smul hw₁ lam).tsum_add (summable_exp_neg_I_smul hw₂ lam)
  have htsum_sub : ∀ lam : ℝ,
      (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • (w₁ q - w₂ q)) =
        (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w₁ q) -
          (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w₂ q) := fun lam ↦ by
    simp_rw [smul_sub]
    exact (summable_exp_neg_I_smul hw₁ lam).tsum_sub (summable_exp_neg_I_smul hw₂ lam)
  simp_rw [htsum_add] at hp1
  simp_rw [htsum_sub] at hp2
  have hint1 : IntervalIntegrable
      (fun lam : ℝ ↦
        ‖(∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w₁ q) +
          (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w₂ q)‖ ^ 2)
      volume (-Real.pi) Real.pi :=
    (((continuous_tsum_innov hw₁).add (continuous_tsum_innov hw₂)).norm.pow 2).intervalIntegrable
      _ _
  have hint2 : IntervalIntegrable
      (fun lam : ℝ ↦
        ‖(∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w₁ q) -
          (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • w₂ q)‖ ^ 2)
      volume (-Real.pi) Real.pi :=
    (((continuous_tsum_innov hw₁).sub (continuous_tsum_innov hw₂)).norm.pow 2).intervalIntegrable
      _ _
  have hdiff := congrArg₂ (· - ·) hp1 hp2
  rw [← mul_sub, ← intervalIntegral.integral_sub hint1 hint2] at hdiff
  have hpol : ∀ u v : InnovSpace M, ‖u + v‖ ^ 2 - ‖u - v‖ ^ 2 = 4 * (inner ℂ v u).re := by
    intro u v
    rw [norm_add_sq (𝕜 := ℂ) u v, norm_sub_sq (𝕜 := ℂ) u v]
    simp only [RCLike.re_to_complex]
    rw [← inner_conj_symm v u, Complex.conj_re]
    ring
  simp_rw [hpol] at hdiff
  rw [intervalIntegral.integral_const_mul] at hdiff
  have hinner_sum : Summable (fun q : ℕ ↦ inner ℂ (w₂ q) (w₁ q)) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun q ↦ norm_inner_le_norm _ _)
      (summable_mul_ptwise (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hw₂ hw₁))
  have hseq_sub :
      seqNormSq (fun q ↦ w₁ q + w₂ q) - seqNormSq (fun q ↦ w₁ q - w₂ q) =
        4 * (seqInner w₁ w₂).re := by
    rw [seqNormSq_def, seqNormSq_def,
      ← (summable_sq_norm hw_add).tsum_sub (summable_sq_norm hw_sub)]
    simp_rw [hpol]
    rw [tsum_mul_left, seqInner_def, Complex.re_tsum hinner_sum]
  rw [hseq_sub] at hdiff
  linarith

/-- Frequency-domain Parseval identity for causal moving-average convolutions (`Section 3`). -/
theorem parseval_causalConv {M : ℕ}
    {g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {psi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {PsiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    (hfac : AdmitsCanonicalFactorization g psi PsiLam)
    {v : ℕ → SeqL2} (hv : HasCausalConvSpec psi PsiLam v) :
    ((2 * Real.pi)⁻¹) *
        ∫ lam in (-Real.pi)..Real.pi, spectralQuadForm g (causalSpecEval v) lam =
      seqNormSq (causalConv psi v) := by
  have hint : ∀ lam : ℝ,
      spectralQuadForm g (causalSpecEval v) lam =
        ‖∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • causalConv psi v q‖ ^ 2 :=
    fun lam ↦ by rw [spectralQuadForm_factor_eq_norm_sq (hfac.factor_eq lam), (hv.1 lam).tsum_eq]
  simp_rw [hint]
  exact parseval_causalSpec (causalConv psi v) hv.2

/-- Sufficient `ℓ₁`-summability condition guaranteeing `HasCausalConvSpec` (`Section 3`). -/
theorem hasCausalConvSpec_of_summable_norm {M : ℕ}
    {g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {psi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {PsiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    (hfac : AdmitsCanonicalFactorization g psi PsiLam)
    (hpsi_l1 : Summable (fun u : ℕ ↦ ‖psi u‖))
    {v : ℕ → SeqL2} (hv_l1 : Summable (fun j : ℕ ↦ ‖v j‖)) :
    HasCausalConvSpec psi PsiLam v := by
  let opT : (InnovSpace M →L[ℂ] SeqL2) →L[ℂ] (SeqL2 →L[ℂ] InnovSpace M) :=
    LinearMap.mkContinuous
      { toFun := opTranspose
        map_add' := fun S T ↦ by
          ext x : 1
          simp [opTranspose_apply]
        map_smul' := fun c T ↦ by
          ext x : 1
          simp [opTranspose_apply, ContinuousLinearMap.adjoint.map_smulₛₗ] }
      1 fun T ↦ by simpa using opTranspose_norm_le T
  refine ⟨fun lam ↦ ?_, ?_⟩
  · have hsum_psi :
        HasSum (fun u : ℕ ↦ Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • opTranspose (psi u))
          (opTranspose (PsiLam lam)) := by
      have hop : ∀ u : ℕ,
          Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • opTranspose (psi u) =
            opT (Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • psi u) := fun u ↦ by simp [opT]
      simp_rw [hop]
      exact opT.hasSum (hfac.hasSum_freq lam)
    have hnorm_psi :
        Summable (fun u : ℕ ↦
          ‖Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • opTranspose (psi u)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun u ↦ by
          rw [norm_exp_neg_I_smul]
          exact opTranspose_norm_le _) hpsi_l1
    have hv_sum :
        HasSum (fun l : ℕ ↦ Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) • v l)
          (causalSpecEval v lam) := by
      rw [causalSpecEval_def]
      exact (summable_exp_neg_I_smul hv_l1 lam).hasSum
    have hprod :=
      hasSum_antidiagonal_clm (ContinuousLinearMap.apply ℂ (InnovSpace M)).flip
        hsum_psi hv_sum
        hnorm_psi (by simpa only [norm_exp_neg_I_smul] using hv_l1)
    refine hprod.congr_fun fun q ↦ ?_
    rw [← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    have hrange := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun l u ↦
        ((ContinuousLinearMap.apply ℂ (InnovSpace M)).flip
            (Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • opTranspose (psi u)))
          (Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) • v l)) q
    rw [hrange, causalConv_apply psi v q, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply,
      smul_apply, map_smul, smul_smul]
    have hql : ((q - l : ℕ) : ℂ) + (l : ℂ) = (q : ℂ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
    have hexp :
        Complex.exp (-Complex.I * ((q - l : ℕ) : ℂ) * (lam : ℂ)) *
          Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) =
        Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      linear_combination -Complex.I * (lam : ℂ) * hql
    rw [mul_comm (Complex.exp _), hexp]
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
      (summable_antidiagonal_mul
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hpsi_l1 hv_l1)
    rw [causalConv_apply, ← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    have hrange :=
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun l u : ℕ ↦ (‖psi u‖ * ‖v l‖ : ℝ)) q
    rw [hrange]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (opTranspose_norm_le _) (norm_nonneg _)))

/-! ### 2. Factorized Mean-Square Error Identities (Lines 231–267) -/

private lemma intervalIntegrable_quad_of_conv {M : ℕ}
    {f : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {phi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {PhiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    (hfac : AdmitsCanonicalFactorization f phi PhiLam)
    {v : ℕ → SeqL2} (hv : HasCausalConvSpec phi PhiLam v) :
    IntervalIntegrable (fun lam : ℝ ↦ spectralQuadForm f (causalSpecEval v) lam)
      volume (-Real.pi) Real.pi := by
  have heq : ∀ lam : ℝ,
      spectralQuadForm f (causalSpecEval v) lam =
        ‖∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • causalConv phi v q‖ ^ 2 :=
    fun lam ↦ by rw [spectralQuadForm_factor_eq_norm_sq (hfac.factor_eq lam), (hv.1 lam).tsum_eq]
  simp_rw [heq]
  exact ((continuous_tsum_innov hv.2).norm.pow 2).intervalIntegrable _ _

/-- Entrywise complex conjugation on `ℓ₂(ℂ)` is continuous (in fact an isometry). -/
lemma continuous_conjSeqL2 : Continuous conjSeqL2 := by
  refine Isometry.continuous (Isometry.of_dist_eq fun x y ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm, ← conjSeqL2_sub, norm_conjSeqL2]

/-- An `ℓ₁`-summable causal sequence has a continuous frequency-domain evaluation `h(e^{iλ})`. -/
lemma continuous_causalSpecEval {h : ℕ → SeqL2} (hh : Summable (fun j : ℕ ↦ ‖h j‖)) :
    Continuous (causalSpecEval h) := by
  rw [causalSpecEval_def]
  exact continuous_tsum
    (fun j ↦ (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).smul continuous_const)
    hh fun j lam ↦ by rw [norm_exp_neg_I_smul]

/-- Under an `ℓ₁`-summable canonical factorization of `f + g`, every `ℓ₁`-summable causal sequence
`h` belongs to the admissible class `L₂⁻(f + g)` (`Section 3`). -/
lemma isCausalAdmissible_of_canonicalFactorization {M : ℕ}
    {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {DLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    (hfg : AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hd_l1 : Summable (fun u : ℕ ↦ ‖d u‖))
    {h : ℕ → SeqL2} (hh : Summable (fun j : ℕ ↦ ‖h j‖)) :
    IsCausalAdmissible (fun lam ↦ f lam + g lam) h :=
  ⟨hh, intervalIntegrable_quad_of_conv hfg (hasCausalConvSpec_of_summable_norm hfg hd_l1 hh)⟩

/-- Reduction of `meanSquareError` to the normalized sum of the signal and noise spectral
integrals. -/
lemma meanSquareError_eq_sum_integrals (f g : ℝ → (SeqL2 →L[ℂ] SeqL2)) (a h : ℕ → SeqL2) :
    meanSquareError f g a h =
      ((2 * Real.pi)⁻¹) *
        ((∫ lam in (-Real.pi)..Real.pi,
            spectralQuadForm f (fun l ↦ causalSpecEval a l - causalSpecEval h l) lam) +
          (∫ lam in (-Real.pi)..Real.pi,
            spectralQuadForm g (causalSpecEval h) lam)) := by
  rw [meanSquareError_def, mul_add]

/-- Factorized MSE identity using the signal canonical factorization `f = φ φ^*` and total
factorization `f + g = d d^*` (`Section 3`, lines 261–267). -/
theorem mse_factorized_signal {M : ℕ}
    {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d phi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {DLam PhiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    (hfg : AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hf : AdmitsCanonicalFactorization f phi PhiLam)
    {a h : ℕ → SeqL2}
    (ha : HasCausalConvSpec phi PhiLam a)
    (hh_phi : HasCausalConvSpec phi PhiLam h)
    (hh_d : HasCausalConvSpec d DLam h) :
    meanSquareError f g a h =
      seqNormSq (causalConv phi a) +
        seqNormSq (causalConv d h) -
        2 * (seqInner (causalConv phi h) (causalConv phi a)).re := by
  have hp_d := parseval_causalConv hfg hh_d
  have hp_a := parseval_causalConv hf ha
  have hp_inner :=
    parseval_causalSpec_inner (causalConv phi h) (causalConv phi a) hh_phi.2 ha.2
  have hpoint : ∀ lam : ℝ,
      spectralQuadForm f (fun l ↦ causalSpecEval a l - causalSpecEval h l) lam +
          spectralQuadForm g (causalSpecEval h) lam =
        spectralQuadForm (fun l ↦ f l + g l) (causalSpecEval h) lam +
          spectralQuadForm f (causalSpecEval a) lam -
          2 * (inner ℂ
            (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • causalConv phi a q)
            (∑' q : ℕ,
              Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • causalConv phi h q)).re := by
    intro lam
    have hadd := spectralQuadForm_add_right f g (causalSpecEval h) lam
    have hf_ah := spectralQuadForm_factor_eq_norm_sq (hf.factor_eq lam)
      (fun l ↦ causalSpecEval a l - causalSpecEval h l)
    have hf_h :=
      spectralQuadForm_factor_eq_norm_sq (hf.factor_eq lam) (causalSpecEval h)
    have hf_a := spectralQuadForm_factor_eq_norm_sq (hf.factor_eq lam) (causalSpecEval a)
    rw [hf_ah, map_sub, norm_sub_sq (𝕜 := ℂ), ← hf_a, ← hf_h,
      (ha.1 lam).tsum_eq, (hh_phi.1 lam).tsum_eq]
    simp only [RCLike.re_to_complex]
    linarith
  have hint_fg := intervalIntegrable_quad_of_conv hfg hh_d
  have hint_fh := intervalIntegrable_quad_of_conv hf hh_phi
  have hint_g : IntervalIntegrable
      (fun lam : ℝ ↦ spectralQuadForm g (causalSpecEval h) lam) volume (-Real.pi) Real.pi := by
    have hsub_fn :
        (fun lam : ℝ ↦ spectralQuadForm g (causalSpecEval h) lam) =
          fun lam : ℝ ↦
            spectralQuadForm (fun l ↦ f l + g l) (causalSpecEval h) lam -
              spectralQuadForm f (causalSpecEval h) lam := by
      ext lam
      linarith [spectralQuadForm_add_right f g (causalSpecEval h) lam]
    rw [hsub_fn]
    exact hint_fg.sub hint_fh
  have hint_f : IntervalIntegrable
      (fun lam : ℝ ↦ spectralQuadForm f (fun l ↦ causalSpecEval a l - causalSpecEval h l) lam)
      volume (-Real.pi) Real.pi := by
    have heq : ∀ lam : ℝ,
        spectralQuadForm f (fun l ↦ causalSpecEval a l - causalSpecEval h l) lam =
          ‖(∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • causalConv phi a q) -
            (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • causalConv phi h q)‖ ^ 2 :=
      fun lam ↦ by
        rw [spectralQuadForm_factor_eq_norm_sq (hf.factor_eq lam), map_sub,
          (ha.1 lam).tsum_eq, (hh_phi.1 lam).tsum_eq]
    simp_rw [heq]
    exact (((continuous_tsum_innov ha.2).sub (continuous_tsum_innov hh_phi.2)).norm.pow
      2).intervalIntegrable _ _
  have hint_in : IntervalIntegrable
      (fun lam : ℝ ↦
        (inner ℂ
          (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • causalConv phi a q)
          (∑' q : ℕ, Complex.exp (-Complex.I * (q : ℂ) * (lam : ℂ)) • causalConv phi h q)).re)
      volume (-Real.pi) Real.pi :=
    (Complex.continuous_re.comp
      ((continuous_tsum_innov ha.2).inner (continuous_tsum_innov hh_phi.2))).intervalIntegrable _ _
  rw [meanSquareError_eq_sum_integrals f g a h,
    ← intervalIntegral.integral_add hint_f hint_g]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_sub (hint_fg.add (intervalIntegrable_quad_of_conv hf ha))
      (hint_in.const_mul 2),
    intervalIntegral.integral_add hint_fg (intervalIntegrable_quad_of_conv hf ha),
    intervalIntegral.integral_const_mul]
  linarith

/-- Factorized MSE identity using the noise canonical factorization `g = ψ ψ^*` and total
factorization `f + g = d d^*` (`Section 3`, lines 231–234). -/
theorem mse_factorized_noise {M : ℕ}
    {f g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d psi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {DLam PsiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    (hfg : AdmitsCanonicalFactorization (fun lam ↦ f lam + g lam) d DLam)
    (hg : AdmitsCanonicalFactorization g psi PsiLam)
    {a h : ℕ → SeqL2}
    (ha : HasCausalConvSpec psi PsiLam a)
    (hah_psi : HasCausalConvSpec psi PsiLam (fun j ↦ a j - h j))
    (hah_d : HasCausalConvSpec d DLam (fun j ↦ a j - h j))
    (hsub : ∀ lam : ℝ, causalSpecEval (fun j ↦ a j - h j) lam =
      causalSpecEval a lam - causalSpecEval h lam) :
    meanSquareError f g a h =
      seqNormSq (causalConv psi a) +
        seqNormSq (causalConv d (fun j ↦ a j - h j)) -
        2 * (seqInner (causalConv psi (fun j ↦ a j - h j)) (causalConv psi a)).re := by
  have hgf : AdmitsCanonicalFactorization (fun lam ↦ g lam + f lam) d DLam := by
    simpa only [add_comm] using hfg
  have hsub_fn :
      causalSpecEval (fun j ↦ a j - h j) = fun l ↦ causalSpecEval a l - causalSpecEval h l :=
    funext hsub
  have hswap : meanSquareError f g a h = meanSquareError g f a (fun j ↦ a j - h j) := by
    rw [meanSquareError_eq_sum_integrals f g a h,
      meanSquareError_eq_sum_integrals g f a (fun j ↦ a j - h j), add_comm]
    congr 2
    · refine intervalIntegral.integral_congr fun lam _ ↦ ?_
      rw [hsub_fn]
      congr 1
      funext l
      exact (sub_sub_self (causalSpecEval a l) (causalSpecEval h l)).symm
    · refine intervalIntegral.integral_congr fun lam _ ↦ ?_
      rw [hsub_fn]
  rw [hswap]
  exact mse_factorized_signal hgf hg ha hah_psi hah_d

end Papers.arxiv_2511_00990
