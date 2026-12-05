module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour G. Al Hassanieh, Alex H. Barnett,
   Leslie Greengard, "Truncated kernel windowed Fourier projection: a fast algorithm for the 3D
   free-space wave equation", arXiv:2511.20824 (v1), https://arxiv.org/abs/2511.20824. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Fourier Decay of Pointwise Products on the Real Line

This module develops the one-dimensional angular forward Fourier transform
$$\hat{f}(\omega) = \int_{\mathbb{R}} e^{i \omega t} f(t)\,dt$$
on $L^1(\mathbb{R}) \cup L^2(\mathbb{R})$, its Plancherel norm identity and $L^2$ convolution
formula for pointwise products $h(t) = f(t) g(t)$, $L^1$ norm bounds for Fourier transforms with
quadratic high-frequency tails, and the quantitative quadratic high-frequency decay estimate for
$\widehat{fg}$ when $\hat{f}$ and $\hat{g}$ decay as $O(\epsilon \omega^{-2})$ beyond frequency
cutoffs $K_1$ and $K_2$.

## Main declarations

* `Papers.arxiv_2511_20824.angularFourier`: the 1D angular forward Fourier transform on
  $L^1(\mathbb{R}) \cup L^2(\mathbb{R})$, defined by the Lebesgue integral on $L^1(\mathbb{R})$
  and via the unitary $L^2$ Fourier transform at $-(2\pi)^{-1}\omega$ on $L^2(\mathbb{R})$.
* `Papers.arxiv_2511_20824.angularFourier_ae_eq_fourier_toLp`: almost-everywhere agreement of
  `angularFourier f` with $\omega \mapsto (\mathcal{F} f)(-(2\pi)^{-1}\omega)$ for $f \in L^2$.
* `Papers.arxiv_2511_20824.integral_norm_sq_angularFourier`: Plancherel identity
  $\|\hat{f}\|_2^2 = 2\pi \|f\|_2^2$ for $f \in L^2(\mathbb{R})$.
* `Papers.arxiv_2511_20824.integrable_mul_of_memLp_two`: Hölder integrability of $f \cdot g$
  for $f, g \in L^2(\mathbb{R})$.
* `Papers.arxiv_2511_20824.angularFourier_mul_eq`: Plancherel convolution theorem
  $\widehat{fg}(\omega) = (2\pi)^{-1} \int_{\mathbb{R}} \hat{f}(\xi) \hat{g}(\omega - \xi)\,d\xi$
  for $f, g \in L^2(\mathbb{R})$.
* `Papers.arxiv_2511_20824.setIntegral_one_div_sq_abs_gt` and
  `Papers.arxiv_2511_20824.setIntegral_one_div_sq_abs_ge`: evaluation of the two-sided inverse
  square tail integral $\int_{|\omega| > K} \omega^{-2}\,d\omega = 2 / K$ for $K > 0$.
* `Papers.arxiv_2511_20824.integrable_angularFourier_of_tail_le` and
  `Papers.arxiv_2511_20824.integral_norm_angularFourier_le_l2`: $L^1$ integrability and
  Cauchy–Schwarz plus tail bound $\|\hat{f}\|_1 \le \sqrt{2 K_1}\,\|\hat{f}\|_2 + 2 M_1 / K_1$.
* `Papers.arxiv_2511_20824.integral_norm_angularFourier_le_of_integrable`: $L^1$ Fourier bound
  $\|\hat{f}\|_1 \le 2 K_0 \|f\|_1 + 2 M_0 / K_0$ for $f \in L^1(\mathbb{R})$.
* `Papers.arxiv_2511_20824.productFourierDecayConst`: the explicit decay constant $\tilde{C}$
  for the Fourier transform of a pointwise product.
* `Papers.arxiv_2511_20824.norm_angularFourier_mul_le` and
  `Papers.arxiv_2511_20824.norm_angularFourier_mul_lt`: non-strict ($\epsilon \le 1$) and strict
  ($\epsilon < 1$) $O(\epsilon \omega^{-2})$ decay bounds for $\widehat{fg}(\omega)$ when
  $|\omega| \ge K_1 + K_2$.
* `Papers.arxiv_2511_20824.nonvacuous_productFourierDecay_witness`: concrete two-sided
  exponential benchmark instantiating `norm_angularFourier_mul_lt` under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2511.20824v1`), Appendix B:
  * Lemma B.1: `productFourierDecayConst`,
    `norm_angularFourier_mul_le`, `norm_angularFourier_mul_lt`.
  * Convolution identity (eq. B.4): `angularFourier_mul_eq`.
  * Remark B.1: `integrable_angularFourier_of_tail_le`,
    `integral_norm_angularFourier_le_l2`.
  * $L^1$ Fourier norm bounds:
    `integral_norm_angularFourier_le_of_integrable`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal FourierTransform InnerProductSpace

namespace Papers.arxiv_2511_20824

/-! ### 1. One-dimensional angular forward Fourier transform -/

/-- The one-dimensional angular forward Fourier transform
$\hat{f}(\omega) = \int_{\mathbb{R}} f(t) e^{i \omega t}\,dt$ on
$L^1(\mathbb{R}) \cup L^2(\mathbb{R})$, agreeing with the Lebesgue integral on $L^1(\mathbb{R})$
and extended to $L^2(\mathbb{R})$ via the unitary $L^2$ Fourier transform evaluated at
$-(2\pi)^{-1}\omega$. Outside $L^1(\mathbb{R}) \cup L^2(\mathbb{R})$ it defaults to $0$. -/
def angularFourier (f : ℝ → ℂ) : ℝ → ℂ := by
  classical
  exact if Integrable f MeasureTheory.volume then
    fun ω ↦ ∫ t : ℝ, f t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  else if hf : MeasureTheory.MemLp f 2 MeasureTheory.volume then
    fun ω ↦ (FourierTransform.fourier (hf.toLp f) :
      MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (-(2 * Real.pi)⁻¹ * ω)
  else 0

/-- Explicit piecewise unfolding of `angularFourier` on $L^1(\mathbb{R})$,
$L^2(\mathbb{R}) \setminus L^1(\mathbb{R})$, and their complement. -/
theorem angularFourier_def (f : ℝ → ℂ) :
    angularFourier f =
      @ite (ℝ → ℂ) (Integrable f volume) (Classical.propDecidable _)
        (fun ω ↦ ∫ t : ℝ, f t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
        (@dite (ℝ → ℂ) (MemLp f 2 volume) (Classical.propDecidable _)
          (fun hf ↦ fun ω ↦
            (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) (-(2 * Real.pi)⁻¹ * ω))
          (fun _ ↦ 0)) := by
  unfold angularFourier
  rfl

/-- For an integrable function $f \in L^1(\mathbb{R})$, `angularFourier f ω` equals the explicit
oscillatory integral $\int_{\mathbb{R}} f(t) e^{i \omega t}\,dt$. -/
theorem angularFourier_of_integrable {f : ℝ → ℂ} (hf : Integrable f volume) (ω : ℝ) :
    angularFourier f ω = ∫ t : ℝ, f t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
  unfold angularFourier
  split_ifs
  rfl

private lemma norm_exp_I_mul_ofReal_mul_ofReal (ω t : ℝ) :
    ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma integrable_mul_exp_I {f : ℝ → ℂ} (hf : Integrable f volume) (ω : ℝ) :
    Integrable (fun t : ℝ ↦ f t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) volume :=
  hf.norm.mono' (hf.aestronglyMeasurable.mul (by fun_prop)) (.of_forall fun t ↦ by
    rw [norm_mul, norm_exp_I_mul_ofReal_mul_ofReal, mul_one])

private lemma fourier_neg_inv_two_pi_mul_eq (f : ℝ → ℂ) (ω : ℝ) :
    𝓕 f (-(2 * Real.pi)⁻¹ * ω) =
      ∫ t : ℝ, f t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hexp : (-2 * Real.pi * t * (-(2 * Real.pi)⁻¹ * ω) : ℝ) = ω * t := by field_simp [hpi]
  rw [smul_eq_mul, mul_comm, hexp]
  congr 2; push_cast; ring

private lemma quasiMeasurePreserving_neg_inv_two_pi_mul :
    QuasiMeasurePreserving (fun ω : ℝ ↦ -(2 * Real.pi)⁻¹ * ω) volume volume := by
  have hc : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 :=
    neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  simpa only [smul_eq_mul] using Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc

/-- For $f \in L^1(\mathbb{R})$, `angularFourier f` is continuous on $\mathbb{R}$. -/
theorem continuous_angularFourier_of_integrable {f : ℝ → ℂ} (hf : Integrable f volume) :
    Continuous (angularFourier f) := by
  have heq : angularFourier f = fun ω : ℝ ↦ 𝓕 f (-(2 * Real.pi)⁻¹ * ω) := by
    ext ω; rw [angularFourier_of_integrable hf, fourier_neg_inv_two_pi_mul_eq]
  rw [heq]
  exact hf.continuous_fourier.comp (continuous_const.mul continuous_id)

/-- For $f \in L^2(\mathbb{R})$, `angularFourier f` agrees almost everywhere with the unitary
$L^2$ Fourier transform evaluated at $-(2\pi)^{-1}\omega$. -/
theorem angularFourier_ae_eq_fourier_toLp {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    angularFourier f =ᵐ[volume]
      fun ω : ℝ ↦ (𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) (-(2 * Real.pi)⁻¹ * ω) := by
  unfold angularFourier
  split_ifs with hi
  · exact Filter.EventuallyEq.trans (.of_forall fun ω ↦ (fourier_neg_inv_two_pi_mul_eq f ω).symm)
      (quasiMeasurePreserving_neg_inv_two_pi_mul.ae_eq_comp (hi.coeFn_fourier_toLp hf).symm)
  · rfl

private lemma integral_norm_sq_lp_eq (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, ‖u x‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [(inner_self_eq_norm_sq (𝕜 := ℂ) u).symm, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
  exact integral_congr_ae (.of_forall fun x ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (u x)).symm)

/-- If $f \in L^2(\mathbb{R})$, then `angularFourier f` belongs to $L^2(\mathbb{R})$. -/
theorem memLp_two_angularFourier {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    MemLp (angularFourier f) 2 volume := by
  set u : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hf.toLp f)
  have hc : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hfun : (fun ω : ℝ ↦ u (-(2 * Real.pi)⁻¹ * ω)) =
      fun ω : ℝ ↦ u ((-(2 * Real.pi))⁻¹ • ω) := by ext ω; rw [neg_inv, smul_eq_mul]
  have heLp : eLpNorm (fun ω : ℝ ↦ u (-(2 * Real.pi)⁻¹ * ω)) 2 volume < ⊤ := by
    rw [hfun, Measure.eLpNorm_comp_inv_smul volume u hc 2]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top u)
  exact (memLp_iff.mpr heLp).ae_eq (angularFourier_ae_eq_fourier_toLp hf).symm

/-- **Plancherel's theorem for `angularFourier`**: for $f \in L^2(\mathbb{R})$,
$\int_{\mathbb{R}} |\hat{f}(\omega)|^2\,d\omega = 2\pi \int_{\mathbb{R}} |f(t)|^2\,dt$. -/
theorem integral_norm_sq_angularFourier {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    ∫ ω : ℝ, ‖angularFourier f ω‖ ^ 2 = 2 * Real.pi * ∫ t : ℝ, ‖f t‖ ^ 2 := by
  set u : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hf.toLp f)
  have hae : (fun ω : ℝ ↦ ‖angularFourier f ω‖ ^ 2) =ᵐ[volume]
      fun ω : ℝ ↦ ‖u ((-(2 * Real.pi))⁻¹ • ω)‖ ^ 2 := by
    filter_upwards [angularFourier_ae_eq_fourier_toLp hf] with ω hω
    rw [hω, neg_inv, smul_eq_mul]
  rw [integral_congr_ae hae,
    Measure.integral_comp_inv_smul volume (fun η : ℝ ↦ ‖u η‖ ^ 2) (-(2 * Real.pi))]
  have hjac : |(-(2 * Real.pi)) ^ Module.finrank ℝ ℝ| = 2 * Real.pi := by
    rw [Module.finrank_self, pow_one, abs_neg, abs_of_pos Real.two_pi_pos]
  rw [hjac, smul_eq_mul, integral_norm_sq_lp_eq u, Lp.norm_fourier_eq,
    ← integral_norm_sq_lp_eq (hf.toLp f)]
  exact congrArg (2 * Real.pi * ·)
    (integral_congr_ae (hf.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht]))

/-- Pointwise $L^1 \to L^\infty$ bound $|\hat{f}(\omega)| \le \int_{\mathbb{R}} |f(t)|\,dt$ for
$f \in L^1(\mathbb{R})$. -/
theorem norm_angularFourier_le_integral_norm {f : ℝ → ℂ} (hf : Integrable f volume) (ω : ℝ) :
    ‖angularFourier f ω‖ ≤ ∫ t : ℝ, ‖f t‖ := by
  rw [angularFourier_of_integrable hf]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun t ↦ ?_))
  dsimp only; rw [norm_mul, norm_exp_I_mul_ofReal_mul_ofReal, mul_one]

private lemma integrable_finset_sum_aux {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ j ∈ s, Integrable (F j) volume) :
    Integrable (fun t ↦ ∑ j ∈ s, F j t) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s' hb ih =>
    have heq : (fun t ↦ ∑ j ∈ insert b s', F j t) = fun t ↦ F b t + ∑ j ∈ s', F j t :=
      funext fun _ ↦ Finset.sum_insert hb
    rw [heq]
    exact (hF b (Finset.mem_insert_self b s')).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- Finite-sum linearity of `angularFourier` on $L^1(\mathbb{R})$. -/
theorem angularFourier_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ j ∈ s, Integrable (F j) volume) (ω : ℝ) :
    angularFourier (fun t ↦ ∑ j ∈ s, F j t) ω = ∑ j ∈ s, angularFourier (F j) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : Integrable (fun _ : ℝ ↦ (0 : ℂ)) volume := by simp
    simp only [Finset.sum_empty]; rw [angularFourier_of_integrable h0]; simp
  | insert a s ha ih =>
    have hf_rest : ∀ j ∈ s, Integrable (F j) volume :=
      fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    have hf_a : Integrable (F a) volume := hF a (Finset.mem_insert_self a s)
    have hf_s : Integrable (fun t ↦ ∑ j ∈ s, F j t) volume :=
      integrable_finset_sum_aux s F hf_rest
    have h_ins : (fun t ↦ ∑ j ∈ insert a s, F j t) = fun t ↦ F a t + ∑ j ∈ s, F j t :=
      funext fun _ ↦ Finset.sum_insert ha
    have hf_add : Integrable (fun t ↦ F a t + ∑ j ∈ s, F j t) volume := hf_a.add hf_s
    rw [h_ins, angularFourier_of_integrable hf_add, Finset.sum_insert ha,
      ← ih hf_rest, angularFourier_of_integrable hf_a, angularFourier_of_integrable hf_s,
      ← integral_add (integrable_mul_exp_I hf_a ω) (integrable_mul_exp_I hf_s ω)]
    exact integral_congr_ae (.of_forall fun t ↦ add_mul (F a t) _ _)

/-- Scalar linearity of `angularFourier` on $L^1(\mathbb{R})$. -/
theorem angularFourier_const_mul {f : ℝ → ℂ} (hf : Integrable f volume) (c : ℂ) (ω : ℝ) :
    angularFourier (fun t ↦ c * f t) ω = c * angularFourier f ω := by
  rw [angularFourier_of_integrable (hf.const_mul c), angularFourier_of_integrable hf,
    ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun t ↦ mul_assoc c (f t) _)

/-- Time-reflection and shift rule for `angularFourier` on $L^1(\mathbb{R})$: the transform of
$\tau \mapsto f(t_0 - \tau)$ at $\omega$ equals $e^{i \omega t_0} \hat{f}(-\omega)$. -/
theorem angularFourier_sub_arg {f : ℝ → ℂ} (hf : Integrable f volume) (t₀ ω : ℝ) :
    angularFourier (fun τ ↦ f (t₀ - τ)) ω =
      Complex.exp (Complex.I * (ω : ℂ) * (t₀ : ℂ)) * angularFourier f (-ω) := by
  rw [angularFourier_of_integrable (hf.comp_sub_left t₀), angularFourier_of_integrable hf]
  have hcov := integral_sub_left_eq_self
    (fun u : ℝ ↦ f u * Complex.exp (Complex.I * (ω : ℂ) * ((t₀ - u : ℝ) : ℂ))) volume t₀
  simp only [sub_sub_cancel] at hcov
  rw [hcov, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  have hexp : Complex.I * (ω : ℂ) * ((t₀ - u : ℝ) : ℂ) =
      Complex.I * (ω : ℂ) * (t₀ : ℂ) + Complex.I * ((-ω : ℝ) : ℂ) * (u : ℂ) := by
    push_cast; ring
  rw [hexp, Complex.exp_add]; ring

/-- Taking $\tau \mapsto f(t_0 - \tau)$ reflects the modulus of `angularFourier` for
$f \in L^1(\mathbb{R})$. -/
theorem norm_angularFourier_sub_arg {f : ℝ → ℂ} (hf : Integrable f volume) (t₀ ω : ℝ) :
    ‖angularFourier (fun τ ↦ f (t₀ - τ)) ω‖ = ‖angularFourier f (-ω)‖ := by
  rw [angularFourier_sub_arg hf, norm_mul, norm_exp_I_mul_ofReal_mul_ofReal, one_mul]

/-- Taking $\tau \mapsto f(t_0 - \tau)$ preserves the $L^1$ norm of `angularFourier` for
$f \in L^1(\mathbb{R})$. -/
theorem integral_norm_angularFourier_sub_arg {f : ℝ → ℂ} (hf : Integrable f volume) (t₀ : ℝ) :
    ∫ ω : ℝ, ‖angularFourier (fun τ ↦ f (t₀ - τ)) ω‖ = ∫ ω : ℝ, ‖angularFourier f ω‖ := by
  simp_rw [norm_angularFourier_sub_arg hf]
  exact integral_neg_eq_self (fun ω : ℝ ↦ ‖angularFourier f ω‖) volume

/-- For a real-valued integrable function $g : \mathbb{R} \to \mathbb{R}$, the modulus of
`angularFourier` is even: $|\hat{g}(-\omega)| = |\hat{g}(\omega)|$. -/
theorem norm_angularFourier_ofReal_neg {g : ℝ → ℝ}
    (hf : Integrable (fun t : ℝ ↦ (g t : ℂ)) volume) (ω : ℝ) :
    ‖angularFourier (fun t : ℝ ↦ (g t : ℂ)) (-ω)‖ =
      ‖angularFourier (fun t : ℝ ↦ (g t : ℂ)) ω‖ := by
  have hconj : starRingEnd ℂ (angularFourier (fun t : ℝ ↦ (g t : ℂ)) ω) =
      angularFourier (fun t : ℝ ↦ (g t : ℂ)) (-ω) := by
    rw [angularFourier_of_integrable hf, angularFourier_of_integrable hf, ← integral_conj]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2; push_cast; simp [mul_assoc]
  rw [← hconj, RCLike.norm_conj]

/-! ### 2. Plancherel convolution theorem for pointwise products on $L^2(\mathbb{R})$ -/

/-- The pointwise product of two square-integrable functions $f, g \in L^2(\mathbb{R})$ is
integrable on $\mathbb{R}$. -/
theorem integrable_mul_of_memLp_two {f g : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun t : ℝ ↦ f t * g t) volume :=
  (hf.star.integrable_inner (𝕜 := ℂ) hg).congr
    (.of_forall fun t ↦ by dsimp only; simp [RCLike.inner_apply, mul_comm])

/-- For $f, g \in L^2(\mathbb{R})$ and every $\omega \in \mathbb{R}$, the convolution integrand
$\xi \mapsto \hat{f}(\xi) \hat{g}(\omega - \xi)$ is integrable on $\mathbb{R}$. -/
theorem integrable_angularFourier_mul_shift {f g : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (ω : ℝ) :
    Integrable (fun ξ : ℝ ↦ angularFourier f ξ * angularFourier g (ω - ξ)) volume :=
  integrable_mul_of_memLp_two (memLp_two_angularFourier hf)
    ((memLp_two_angularFourier hg).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume ω))

private lemma memLp_modConj (ω : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun t : ℝ ↦ star (v t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))) 2 volume :=
  (Lp.memLp v).norm.mono' (((Lp.aestronglyMeasurable v).mul (by fun_prop)).star)
    (.of_forall fun t ↦ by rw [norm_star, norm_mul, norm_exp_I_mul_ofReal_mul_ofReal, mul_one])

/-- Modulated conjugation $v \mapsto (t \mapsto \overline{v(t) e^{i\omega t}})$ as a continuous
real-linear operator on $L^2(\mathbb{R}, \mathbb{C})$. -/
private def modConjCLM (ω : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun v := (memLp_modConj ω v).toLp _
      map_add' u v := Lp.ext <| by
        filter_upwards [(memLp_modConj ω (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_modConj ω u).toLp _) ((memLp_modConj ω v).toLp _),
          (memLp_modConj ω u).coeFn_toLp, (memLp_modConj ω v).coeFn_toLp,
          Lp.coeFn_add u v] with t h₁ h₂ h₃ h₄ huv
        rw [h₁, h₂, Pi.add_apply, h₃, h₄, huv, Pi.add_apply, add_mul, star_add]
      map_smul' c v := Lp.ext <| by
        filter_upwards [(memLp_modConj ω (c • v)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_modConj ω v).toLp _),
          (memLp_modConj ω v).coeFn_toLp, Lp.coeFn_smul c v] with t h₁ h₂ h₃ hv
        rw [h₁, RingHom.id_apply, h₂, Pi.smul_apply, h₃, hv, Pi.smul_apply]
        simp [Complex.real_smul, mul_assoc] }
    1 fun v ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def, Lp.norm_def]
      refine le_of_eq (congrArg ENNReal.toReal
        (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable v) ?_))
      filter_upwards [(memLp_modConj ω v).coeFn_toLp] with t ht
      rw [ht, norm_star, norm_mul, norm_exp_I_mul_ofReal_mul_ofReal, mul_one]

private lemma coeFn_modConjCLM (ω : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(modConjCLM ω v) =ᵐ[volume]
      fun t : ℝ ↦ star (v t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) :=
  (memLp_modConj ω v).coeFn_toLp

private lemma memLp_reflShiftConj (ω : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun η : ℝ ↦ star (u (-(2 * Real.pi)⁻¹ * ω - η))) 2 volume :=
  ((Lp.memLp u).comp_measurePreserving
    (Measure.measurePreserving_sub_left volume (-(2 * Real.pi)⁻¹ * ω))).star

/-- Reflected frequency shift and conjugation
$u \mapsto (\eta \mapsto \overline{u(-(2\pi)^{-1}\omega - \eta)})$ as a continuous real-linear
operator on $L^2(\mathbb{R}, \mathbb{C})$. -/
private def reflShiftConjCLM (ω : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  let c : ℝ := -(2 * Real.pi)⁻¹ * ω
  LinearMap.mkContinuous
    { toFun u := (memLp_reflShiftConj ω u).toLp _
      map_add' u v := Lp.ext <| by
        have hmp :=
          (Measure.measurePreserving_sub_left (volume : Measure ℝ) c).quasiMeasurePreserving
        filter_upwards [(memLp_reflShiftConj ω (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_reflShiftConj ω u).toLp _) ((memLp_reflShiftConj ω v).toLp _),
          (memLp_reflShiftConj ω u).coeFn_toLp, (memLp_reflShiftConj ω v).coeFn_toLp,
          hmp.ae_eq_comp (Lp.coeFn_add u v)] with η h₁ h₂ h₃ h₄ huv
        simp only [Function.comp_apply, Pi.add_apply] at huv
        rw [h₁, h₂, Pi.add_apply, h₃, h₄, huv, star_add]
      map_smul' r u := Lp.ext <| by
        have hmp :=
          (Measure.measurePreserving_sub_left (volume : Measure ℝ) c).quasiMeasurePreserving
        filter_upwards [(memLp_reflShiftConj ω (r • u)).coeFn_toLp,
          Lp.coeFn_smul r ((memLp_reflShiftConj ω u).toLp _),
          (memLp_reflShiftConj ω u).coeFn_toLp,
          hmp.ae_eq_comp (Lp.coeFn_smul r u)] with η h₁ h₂ h₃ hu
        simp only [Function.comp_apply, Pi.smul_apply] at hu
        rw [RingHom.id_apply, h₁, h₂, Pi.smul_apply, h₃]
        change star ((r • u : Lp ℂ 2 volume) (c - η)) = r • star (u (c - η))
        rw [hu, Complex.real_smul, Complex.real_smul, RCLike.star_def, map_mul,
          Complex.conj_ofReal] }
    1 fun u ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def, Lp.norm_def]
      refine le_of_eq (congrArg ENNReal.toReal ?_)
      have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) c
      have hemb : MeasurableEmbedding (fun η : ℝ ↦ c - η) :=
        (Homeomorph.subLeft c).measurableEmbedding
      rw [eLpNorm_congr_ae (memLp_reflShiftConj ω u).coeFn_toLp]
      have haesm_sub : AEStronglyMeasurable (u ∘ fun η : ℝ ↦ c - η) volume :=
        (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
      have hnorm : eLpNorm (fun η : ℝ ↦ star (u (c - η))) 2 volume =
          eLpNorm (u ∘ fun η : ℝ ↦ c - η) 2 volume :=
        eLpNorm_congr_norm_ae haesm_sub.star haesm_sub (.of_forall fun η ↦ norm_star _)
      rw [hnorm, ← hemb.eLpNorm_map_measure, hmp.map_eq]

private lemma coeFn_reflShiftConjCLM (ω : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(reflShiftConjCLM ω u) =ᵐ[volume]
      fun η : ℝ ↦ star (u (-(2 * Real.pi)⁻¹ * ω - η)) :=
  (memLp_reflShiftConj ω u).coeFn_toLp

private lemma fourier_modConjCLM_eq (ω : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (modConjCLM ω v) = reflShiftConjCLM ω (𝓕 v) := by
  let p : Lp ℂ 2 (volume : Measure ℝ) → Prop :=
    fun w ↦ 𝓕 (modConjCLM ω w) = reflShiftConjCLM ω (𝓕 w)
  apply DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) v
  · exact isClosed_eq
      ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp (modConjCLM ω).continuous)
      ((reflShiftConjCLM ω).continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous)
  · intro ψ
    dsimp only [p]; rw [SchwartzMap.toLpCLM_apply]
    set ψm : ℝ → ℂ := fun t ↦ star (ψ t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
    have hψ₁ : Integrable (ψ : ℝ → ℂ) volume := ψ.integrable
    have hψ₂ : MemLp (ψ : ℝ → ℂ) 2 volume := ψ.memLp 2
    have hψm₁ : Integrable ψm volume :=
      hψ₁.norm.mono' (((hψ₁.aestronglyMeasurable.mul (by fun_prop))).star)
        (.of_forall fun t ↦ by rw [norm_star, norm_mul, norm_exp_I_mul_ofReal_mul_ofReal, mul_one])
    have hψm₂ : MemLp ψm 2 volume :=
      hψ₂.norm.mono' (((hψ₂.aestronglyMeasurable.mul (by fun_prop))).star)
        (.of_forall fun t ↦ by rw [norm_star, norm_mul, norm_exp_I_mul_ofReal_mul_ofReal, mul_one])
    have hmod_eq : modConjCLM ω (ψ.toLp 2 volume) = hψm₂.toLp ψm := Lp.ext <| by
      filter_upwards [coeFn_modConjCLM ω (ψ.toLp 2 volume),
        SchwartzMap.coeFn_toLp ψ 2 volume, hψm₂.coeFn_toLp] with t h₁ h₂ h₃
      rw [h₁, h₂, h₃]
    have htoLp_eq : ψ.toLp 2 volume = hψ₂.toLp ψ := Lp.ext <| by
      filter_upwards [SchwartzMap.coeFn_toLp ψ 2 volume, hψ₂.coeFn_toLp] with t h₁ h₂
      rw [h₁, h₂]
    rw [hmod_eq, htoLp_eq]
    apply Lp.ext
    have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ)
      (-(2 * Real.pi)⁻¹ * ω)).quasiMeasurePreserving
    filter_upwards [hψm₁.coeFn_fourier_toLp hψm₂, coeFn_reflShiftConjCLM ω (𝓕 (hψ₂.toLp ψ)),
      hmp.ae_eq_comp (hψ₁.coeFn_fourier_toLp hψ₂)] with η hL hR₁ hR₂
    simp only [Function.comp_apply] at hR₂
    rw [hL, hR₁, hR₂, Real.fourier_real_eq_integral_exp_smul,
      Real.fourier_real_eq_integral_exp_smul]
    change (∫ t : ℝ, Complex.exp (↑(-2 * Real.pi * t * η) * Complex.I) • ψm t) =
      starRingEnd ℂ (∫ t : ℝ,
        Complex.exp (↑(-2 * Real.pi * t * (-(2 * Real.pi)⁻¹ * ω - η)) * Complex.I) • ψ t)
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hexp : (-2 * Real.pi * t * (-(2 * Real.pi)⁻¹ * ω - η) : ℝ) =
        ω * t + 2 * Real.pi * t * η := by field_simp [hpi]; ring
    simp only [ψm, smul_eq_mul, RCLike.star_def, hexp]
    rw [map_mul, map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
    have harg : (starRingEnd ℂ) (↑(ω * t + 2 * Real.pi * t * η) * Complex.I) =
        ↑(-2 * Real.pi * t * η) * Complex.I +
          (starRingEnd ℂ) (Complex.I * (ω : ℂ) * (t : ℂ)) := by
      push_cast; simp only [map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [harg, Complex.exp_add]; ring

/-- **Plancherel convolution theorem for `angularFourier` on $L^2(\mathbb{R})$**: for
$f, g \in L^2(\mathbb{R})$ and every $\omega \in \mathbb{R}$,
$\widehat{fg}(\omega) = \frac{1}{2\pi} \int_{\mathbb{R}} \hat{f}(\xi) \hat{g}(\omega - \xi)\,d\xi$.
-/
theorem angularFourier_mul_eq {f g : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (ω : ℝ) :
    angularFourier (fun t : ℝ ↦ f t * g t) ω =
      (1 / (2 * Real.pi) : ℂ) * ∫ ξ : ℝ, angularFourier f ξ * angularFourier g (ω - ξ) := by
  rw [angularFourier_of_integrable (integrable_mul_of_memLp_two hf hg) ω]
  have hinner_lhs : (∫ t : ℝ, (f t * g t) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      ⟪modConjCLM ω (hg.toLp g), hf.toLp f⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_modConjCLM ω (hg.toLp g), hg.coeFn_toLp, hf.coeFn_toLp]
      with t hmod hgt hft
    rw [RCLike.inner_apply, hmod, hgt, hft]
    change (f t * g t) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) =
      f t * star (star (g t * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))))
    rw [star_star, mul_assoc]
  rw [hinner_lhs, ← Lp.inner_fourier_eq, fourier_modConjCLM_eq ω (hg.toLp g), L2.inner_def]
  set uf : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hf.toLp f)
  set ug : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hg.toLp g)
  have hinner_rhs : (∫ η : ℝ, ⟪reflShiftConjCLM ω ug η, uf η⟫_ℂ) =
      ∫ η : ℝ, uf η * ug (-(2 * Real.pi)⁻¹ * ω - η) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_reflShiftConjCLM ω ug] with η hη
    rw [RCLike.inner_apply, hη]
    change uf η * star (star (ug (-(2 * Real.pi)⁻¹ * ω - η))) = _
    rw [star_star]
  rw [hinner_rhs]
  have hcov := Measure.integral_comp_inv_smul (volume : Measure ℝ)
    (fun η : ℝ ↦ uf η * ug (-(2 * Real.pi)⁻¹ * ω - η)) (-(2 * Real.pi))
  have hjac : |(-(2 * Real.pi)) ^ Module.finrank ℝ ℝ| = 2 * Real.pi := by
    rw [Module.finrank_self, pow_one, abs_neg, abs_of_pos Real.two_pi_pos]
  rw [hjac, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat] at hcov
  have hint_eq : (∫ ξ : ℝ, angularFourier f ξ * angularFourier g (ω - ξ)) =
      ∫ ξ : ℝ, uf ((-(2 * Real.pi))⁻¹ • ξ) *
        ug (-(2 * Real.pi)⁻¹ * ω - (-(2 * Real.pi))⁻¹ • ξ) := by
    refine integral_congr_ae ?_
    have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) ω).quasiMeasurePreserving
    filter_upwards [angularFourier_ae_eq_fourier_toLp hf,
      hmp.ae_eq_comp (angularFourier_ae_eq_fourier_toLp hg)] with ξ hξ₁ hξ₂
    simp only [Function.comp_apply] at hξ₂
    rw [hξ₁, hξ₂, neg_inv, smul_eq_mul]
    congr 2
    ring
  rw [hint_eq, hcov]
  have hpi : (2 * (Real.pi : ℂ) : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [hpi]

/-! ### 3. Inverse-square tail integrals and $L^1$ Fourier norm bounds -/

private lemma integrableOn_one_div_sq_Ioi {K : ℝ} (hK : 0 < K) :
    IntegrableOn (fun ω : ℝ ↦ 1 / ω ^ 2) (Ioi K) volume := by
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hK).congr_fun
    (fun ω hω ↦ ?_) measurableSet_Ioi
  dsimp only
  have hpos : 0 < ω := hK.trans (mem_Ioi.mp hω)
  rw [Real.rpow_neg hpos.le, Real.rpow_two, one_div]

private lemma setIntegral_one_div_sq_Ioi {K : ℝ} (hK : 0 < K) :
    ∫ ω : ℝ in Ioi K, (1 / ω ^ 2) = 1 / K := by
  have heq : EqOn (fun ω : ℝ ↦ 1 / ω ^ 2) (fun ω : ℝ ↦ ω ^ (-2 : ℝ)) (Ioi K) := by
    intro ω hω
    dsimp only
    have hpos : 0 < ω := hK.trans (mem_Ioi.mp hω)
    rw [Real.rpow_neg hpos.le, Real.rpow_two, one_div]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hK]
  have hpow : K ^ ((-2 : ℝ) + 1) = K⁻¹ := by
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  rw [hpow]
  ring

private lemma integrableOn_one_div_sq_Iic_neg {K : ℝ} (hK : 0 < K) :
    IntegrableOn (fun ω : ℝ ↦ 1 / ω ^ 2) (Iic (-K)) volume := by
  refine Iff.mpr integrableOn_Iic_iff_integrableOn_Iio ?_
  have hpos : IntegrableOn (fun ω : ℝ ↦ 1 / ω ^ 2) (Ioi (- -K)) volume := by
    simpa only [neg_neg] using integrableOn_one_div_sq_Ioi hK
  refine hpos.comp_neg_Iio.congr_fun (fun ω _ ↦ ?_) measurableSet_Iio
  dsimp only
  rw [neg_sq]

private lemma setIntegral_one_div_sq_Iic_neg {K : ℝ} (hK : 0 < K) :
    ∫ ω : ℝ in Iic (-K), (1 / ω ^ 2) = 1 / K := by
  have heq : (fun ω : ℝ ↦ 1 / ω ^ 2) = fun ω : ℝ ↦ 1 / (-ω) ^ 2 := by
    ext ω
    rw [neg_sq]
  rw [heq, integral_comp_neg_Iic (-K) (fun ω : ℝ ↦ 1 / ω ^ 2), neg_neg]
  exact setIntegral_one_div_sq_Ioi hK

private lemma integrableOn_one_div_sq_abs_gt {K : ℝ} (hK : 0 < K) :
    IntegrableOn (fun ω : ℝ ↦ 1 / ω ^ 2) {ω : ℝ | K < |ω|} volume := by
  have hset : {ω : ℝ | K < |ω|} = Iio (-K) ∪ Ioi K := by
    ext ω
    simp only [mem_ofPred_eq, lt_abs, mem_union, mem_Iio, mem_Ioi, lt_neg]
    tauto
  rw [hset]
  exact (Iff.mp integrableOn_Iic_iff_integrableOn_Iio
    (integrableOn_one_div_sq_Iic_neg hK)).union (integrableOn_one_div_sq_Ioi hK)

private lemma integrableOn_one_div_sq_abs_ge {K : ℝ} (hK : 0 < K) :
    IntegrableOn (fun ω : ℝ ↦ 1 / ω ^ 2) {ω : ℝ | K ≤ |ω|} volume := by
  have hset : {ω : ℝ | K ≤ |ω|} = Iic (-K) ∪ Ici K := by
    ext ω
    simp only [mem_ofPred_eq, le_abs, mem_union, mem_Iic, mem_Ici, le_neg]
    tauto
  rw [hset]
  exact (integrableOn_one_div_sq_Iic_neg hK).union
    (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_one_div_sq_Ioi hK))

/-- For $K > 0$, the two-sided strict tail integral of $\omega^{-2}$ evaluates to
$\int_{|\omega| > K} \omega^{-2}\,d\omega = 2 / K$. -/
theorem setIntegral_one_div_sq_abs_gt {K : ℝ} (hK : 0 < K) :
    ∫ ω : ℝ in {ω : ℝ | K < |ω|}, (1 / ω ^ 2) = 2 / K := by
  have hset : {ω : ℝ | K < |ω|} = Iio (-K) ∪ Ioi K := by
    ext ω
    simp only [mem_ofPred_eq, lt_abs, mem_union, mem_Iio, mem_Ioi, lt_neg]
    tauto
  have hdisj : Disjoint (Iio (-K)) (Ioi K) :=
    Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by linarith [mem_Iio.mp h₁, mem_Ioi.mp h₂]
  rw [hset, setIntegral_union hdisj measurableSet_Ioi
    (Iff.mp integrableOn_Iic_iff_integrableOn_Iio
      (integrableOn_one_div_sq_Iic_neg hK))
    (integrableOn_one_div_sq_Ioi hK),
    ← integral_Iic_eq_integral_Iio, setIntegral_one_div_sq_Iic_neg hK,
    setIntegral_one_div_sq_Ioi hK]
  ring

/-- For $K > 0$, the two-sided closed tail integral of $\omega^{-2}$ evaluates to
$\int_{|\omega| \ge K} \omega^{-2}\,d\omega = 2 / K$. -/
theorem setIntegral_one_div_sq_abs_ge {K : ℝ} (hK : 0 < K) :
    ∫ ω : ℝ in {ω : ℝ | K ≤ |ω|}, (1 / ω ^ 2) = 2 / K := by
  have hset : {ω : ℝ | K ≤ |ω|} = Iic (-K) ∪ Ici K := by
    ext ω
    simp only [mem_ofPred_eq, le_abs, mem_union, mem_Iic, mem_Ici, le_neg]
    tauto
  have hdisj : Disjoint (Iic (-K)) (Ici K) :=
    Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by linarith [mem_Iic.mp h₁, mem_Ici.mp h₂]
  rw [hset, setIntegral_union hdisj measurableSet_Ici (integrableOn_one_div_sq_Iic_neg hK)
    (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_one_div_sq_Ioi hK)),
    setIntegral_one_div_sq_Iic_neg hK, integral_Ici_eq_integral_Ioi,
    setIntegral_one_div_sq_Ioi hK]
  ring

private lemma ae_abs_ge_imp_of_forall_abs_gt {K : ℝ} {P : ℝ → Prop}
    (h : ∀ ω : ℝ, K < |ω| → P ω) :
    ∀ᵐ ω : ℝ ∂volume, K ≤ |ω| → P ω := by
  have hnull : volume ({-K, K} : Set ℝ) = 0 :=
    ((Set.finite_singleton K).insert (-K)).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω hle
  refine h ω (lt_of_le_of_ne hle fun heq ↦ hω ?_)
  simp only [mem_insert_iff, mem_singleton_iff]
  rcases le_or_gt 0 ω with h0 | h0
  · right
    linarith [abs_of_nonneg h0]
  · left
    linarith [abs_of_neg h0]

/-- If $f \in L^2(\mathbb{R})$ satisfies $|\hat{f}(\omega)| \le M_1 / \omega^2$ almost everywhere
for $|\omega| \ge K_1 > 0$ (with $M_1 \ge 0$), then $\hat{f} \in L^1(\mathbb{R})$. -/
theorem integrable_angularFourier_of_tail_le {f : ℝ → ℂ} {K₁ M₁ : ℝ}
    (hf : MemLp f 2 volume) (hK₁ : 0 < K₁) (hM₁ : 0 ≤ M₁)
    (htail : ∀ᵐ ω : ℝ ∂volume, K₁ ≤ |ω| → ‖angularFourier f ω‖ ≤ M₁ / ω ^ 2) :
    Integrable (angularFourier f) volume := by
  have hF₂ : MemLp (angularFourier f) 2 volume := memLp_two_angularFourier hf
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (-K₁) K₁)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hint_S₁ : IntegrableOn (angularFourier f) (Ioo (-K₁) K₁) volume :=
    (hF₂.restrict (Ioo (-K₁) K₁)).integrable one_le_two
  have hmeas_S₂ : MeasurableSet {ω : ℝ | K₁ ≤ |ω|} :=
    isClosed_le continuous_const continuous_abs |>.measurableSet
  have hint_S₂ : IntegrableOn (angularFourier f) {ω : ℝ | K₁ ≤ |ω|} volume := by
    refine ((integrableOn_one_div_sq_abs_ge hK₁).const_mul M₁).mono'
      hF₂.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hmeas_S₂, ae_restrict_of_ae htail] with ω hω hle
    have := hM₁
    simpa only [mul_one_div] using hle hω
  have huniv : Ioo (-K₁) K₁ ∪ {ω : ℝ | K₁ ≤ |ω|} = Set.univ := by
    ext ω
    simp only [mem_Ioo, mem_union, mem_ofPred_eq, mem_univ, iff_true, ← abs_lt]
    exact lt_or_ge |ω| K₁
  rw [← integrableOn_univ, ← huniv]
  exact hint_S₁.union hint_S₂

/-- **Cauchy–Schwarz and tail $L^1$ bound for `angularFourier`**: if $f \in L^2(\mathbb{R})$
satisfies $|\hat{f}(\omega)| \le M_1 / \omega^2$ almost everywhere for $|\omega| \ge K_1 > 0$
(with $M_1 \ge 0$), then
$\int_{\mathbb{R}} |\hat{f}(\omega)|\,d\omega \le
\sqrt{2 K_1} \sqrt{\int_{\mathbb{R}} |\hat{f}(\omega)|^2\,d\omega} + \frac{2 M_1}{K_1}$. -/
theorem integral_norm_angularFourier_le_l2 {f : ℝ → ℂ} {K₁ M₁ : ℝ}
    (hf : MemLp f 2 volume) (hK₁ : 0 < K₁) (hM₁ : 0 ≤ M₁)
    (htail : ∀ᵐ ω : ℝ ∂volume, K₁ ≤ |ω| → ‖angularFourier f ω‖ ≤ M₁ / ω ^ 2) :
    ∫ ω : ℝ, ‖angularFourier f ω‖ ≤
      Real.sqrt (2 * K₁) * Real.sqrt (∫ ω : ℝ, ‖angularFourier f ω‖ ^ 2) + 2 * M₁ / K₁ := by
  have hF_int : Integrable (angularFourier f) volume :=
    integrable_angularFourier_of_tail_le hf hK₁ hM₁ htail
  have hF₂ : MemLp (angularFourier f) 2 volume := memLp_two_angularFourier hf
  set S₁ : Set ℝ := Ioo (-K₁) K₁
  set S₂ : Set ℝ := {ω : ℝ | K₁ ≤ |ω|}
  have hmeas_S₂ : MeasurableSet S₂ :=
    isClosed_le continuous_const continuous_abs |>.measurableSet
  have huniv : S₁ ∪ S₂ = Set.univ := by
    ext ω
    simp only [S₁, S₂, mem_Ioo, mem_union, mem_ofPred_eq, mem_univ, iff_true, ← abs_lt]
    exact lt_or_ge |ω| K₁
  have hdisj : Disjoint S₁ S₂ := by
    refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ ?_
    change ω ∈ Ioo (-K₁) K₁ at h₁
    rw [mem_Ioo, ← abs_lt] at h₁
    exact not_le_of_gt h₁ h₂
  have hsplit : (∫ ω : ℝ, ‖angularFourier f ω‖) =
      (∫ ω : ℝ in S₁, ‖angularFourier f ω‖) + ∫ ω : ℝ in S₂, ‖angularFourier f ω‖ := by
    rw [← setIntegral_univ, ← huniv,
      setIntegral_union hdisj hmeas_S₂ hF_int.norm.integrableOn hF_int.norm.integrableOn]
  have hS₁_fin : volume S₁ ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  set ind₁ : Lp ℝ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 measurableSet_Ioo hS₁_fin (1 : ℝ)
  set v : Lp ℝ 2 (volume : Measure ℝ) := hF₂.norm.toLp (fun ω ↦ ‖angularFourier f ω‖)
  have hinner_S₁ : (∫ ω : ℝ in S₁, ‖angularFourier f ω‖) = ⟪ind₁, v⟫_ℝ := by
    rw [L2.inner_indicatorConstLp_one measurableSet_Ioo hS₁_fin v]
    exact setIntegral_congr_ae measurableSet_Ioo
      (hF₂.norm.coeFn_toLp.mono fun ω hω _ ↦ hω.symm)
  have hnorm_ind₁ : ‖ind₁‖ = Real.sqrt (2 * K₁) := by
    have hsq : ‖ind₁‖ ^ 2 = 2 * K₁ := by
      rw [← real_inner_self_eq_norm_sq ind₁,
        L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioo
          measurableSet_Ioo hS₁_fin hS₁_fin,
        Set.inter_self, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [← Real.sqrt_sq (norm_nonneg ind₁), hsq]
  have hnorm_v : ‖v‖ = Real.sqrt (∫ ω : ℝ, ‖angularFourier f ω‖ ^ 2) := by
    have hsq : ‖v‖ ^ 2 = ∫ ω : ℝ, ‖angularFourier f ω‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq v, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hF₂.norm.coeFn_toLp] with ω hω
      rw [real_inner_self_eq_norm_sq, hω, Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_sq (norm_nonneg v), hsq]
  have hbound_S₁ : (∫ ω : ℝ in S₁, ‖angularFourier f ω‖) ≤
      Real.sqrt (2 * K₁) * Real.sqrt (∫ ω : ℝ, ‖angularFourier f ω‖ ^ 2) := by
    rw [hinner_S₁, ← hnorm_ind₁, ← hnorm_v]
    exact real_inner_le_norm ind₁ v
  have hbound_S₂ : (∫ ω : ℝ in S₂, ‖angularFourier f ω‖) ≤ 2 * M₁ / K₁ := by
    calc
      (∫ ω : ℝ in S₂, ‖angularFourier f ω‖)
          ≤ ∫ ω : ℝ in S₂, M₁ * (1 / ω ^ 2) := by
            refine integral_mono_ae hF_int.norm.integrableOn
              ((integrableOn_one_div_sq_abs_ge hK₁).const_mul M₁) ?_
            filter_upwards [ae_restrict_mem hmeas_S₂, ae_restrict_of_ae htail] with ω hω hle
            simpa only [mul_one_div] using hle hω
      _ = M₁ * ∫ ω : ℝ in S₂, (1 / ω ^ 2) := integral_const_mul M₁ _
      _ = 2 * M₁ / K₁ := by
            rw [setIntegral_one_div_sq_abs_ge hK₁]
            ring
  linarith [hM₁]

/-- Pointwise-tail specialization of `integral_norm_angularFourier_le_l2` for strict cutoff
$|\omega| > K_1$. -/
theorem integral_norm_angularFourier_le_l2_of_forall {f : ℝ → ℂ} {K₁ M₁ : ℝ}
    (hf : MemLp f 2 volume) (hK₁ : 0 < K₁) (hM₁ : 0 ≤ M₁)
    (htail : ∀ ω : ℝ, K₁ < |ω| → ‖angularFourier f ω‖ ≤ M₁ / ω ^ 2) :
    ∫ ω : ℝ, ‖angularFourier f ω‖ ≤
      Real.sqrt (2 * K₁) * Real.sqrt (∫ ω : ℝ, ‖angularFourier f ω‖ ^ 2) + 2 * M₁ / K₁ :=
  integral_norm_angularFourier_le_l2 hf hK₁ hM₁ (ae_abs_ge_imp_of_forall_abs_gt htail)

/-- If $f \in L^1(\mathbb{R})$ satisfies $|\hat{f}(\omega)| \le M_0 / \omega^2$ for all
$|\omega| > K_0 > 0$ (with $M_0 \ge 0$), then $\hat{f} \in L^1(\mathbb{R})$. -/
theorem integrable_angularFourier_of_integrable {f : ℝ → ℂ} {K₀ M₀ : ℝ}
    (hf : Integrable f volume) (hK₀ : 0 < K₀) (hM₀ : 0 ≤ M₀)
    (htail : ∀ ω : ℝ, K₀ < |ω| → ‖angularFourier f ω‖ ≤ M₀ / ω ^ 2) :
    Integrable (angularFourier f) volume := by
  have hcont : Continuous (angularFourier f) := continuous_angularFourier_of_integrable hf
  have hint_Icc : IntegrableOn (angularFourier f) (Icc (-K₀) K₀) volume :=
    hcont.integrableOn_Icc
  have hint_tail : IntegrableOn (angularFourier f) {ω : ℝ | K₀ < |ω|} volume := by
    have hmeas : MeasurableSet {ω : ℝ | K₀ < |ω|} :=
      isOpen_lt continuous_const continuous_abs |>.measurableSet
    refine ((integrableOn_one_div_sq_abs_gt hK₀).const_mul M₀).mono'
      hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hmeas] with ω hω
    have := hM₀
    simpa only [mul_one_div] using htail ω hω
  have huniv : Icc (-K₀) K₀ ∪ {ω : ℝ | K₀ < |ω|} = Set.univ := by
    ext ω
    simp only [mem_Icc, mem_union, mem_ofPred_eq, mem_univ, iff_true, ← abs_le]
    exact le_or_gt |ω| K₀
  rw [← integrableOn_univ, ← huniv]
  exact hint_Icc.union hint_tail

/-- **$L^1$ Fourier norm bound from time-domain $L^1$ norm and quadratic tail**: if
$f \in L^1(\mathbb{R})$ satisfies $|\hat{f}(\omega)| \le M_0 / \omega^2$ for all
$|\omega| > K_0 > 0$ (with $M_0 \ge 0$), then
$\int_{\mathbb{R}} |\hat{f}(\omega)|\,d\omega \le
2 K_0 \int_{\mathbb{R}} |f(t)|\,dt + \frac{2 M_0}{K_0}$. -/
theorem integral_norm_angularFourier_le_of_integrable {f : ℝ → ℂ} {K₀ M₀ : ℝ}
    (hf : Integrable f volume) (hK₀ : 0 < K₀) (hM₀ : 0 ≤ M₀)
    (htail : ∀ ω : ℝ, K₀ < |ω| → ‖angularFourier f ω‖ ≤ M₀ / ω ^ 2) :
    ∫ ω : ℝ, ‖angularFourier f ω‖ ≤ 2 * K₀ * (∫ t : ℝ, ‖f t‖) + 2 * M₀ / K₀ := by
  have hF_int : Integrable (angularFourier f) volume :=
    integrable_angularFourier_of_integrable hf hK₀ hM₀ htail
  set S₁ : Set ℝ := Icc (-K₀) K₀
  set S₂ : Set ℝ := {ω : ℝ | K₀ < |ω|}
  have hmeas_S₂ : MeasurableSet S₂ :=
    isOpen_lt continuous_const continuous_abs |>.measurableSet
  have huniv : S₁ ∪ S₂ = Set.univ := by
    ext ω
    simp only [S₁, S₂, mem_Icc, mem_union, mem_ofPred_eq, mem_univ, iff_true, ← abs_le]
    exact le_or_gt |ω| K₀
  have hdisj : Disjoint S₁ S₂ := by
    refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ ?_
    change ω ∈ Icc (-K₀) K₀ at h₁
    rw [mem_Icc, ← abs_le] at h₁
    exact not_lt_of_ge h₁ h₂
  rw [← setIntegral_univ, ← huniv,
    setIntegral_union hdisj hmeas_S₂ hF_int.norm.integrableOn hF_int.norm.integrableOn]
  have hS₁_fin : volume S₁ < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hbound_S₁ : (∫ ω : ℝ in S₁, ‖angularFourier f ω‖) ≤ 2 * K₀ * (∫ t : ℝ, ‖f t‖) := by
    calc
      (∫ ω : ℝ in S₁, ‖angularFourier f ω‖)
          ≤ ∫ _ : ℝ in S₁, (∫ t : ℝ, ‖f t‖) := by
            refine setIntegral_mono_on hF_int.norm.integrableOn
              (integrableOn_const hS₁_fin.ne) measurableSet_Icc fun ω _ ↦
              norm_angularFourier_le_integral_norm hf ω
      _ = volume.real S₁ * (∫ t : ℝ, ‖f t‖) := setIntegral_const _
      _ = 2 * K₀ * (∫ t : ℝ, ‖f t‖) := by
            rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
            ring
  have hbound_S₂ : (∫ ω : ℝ in S₂, ‖angularFourier f ω‖) ≤ 2 * M₀ / K₀ := by
    calc
      (∫ ω : ℝ in S₂, ‖angularFourier f ω‖)
          ≤ ∫ ω : ℝ in S₂, M₀ * (1 / ω ^ 2) := by
            refine setIntegral_mono_on hF_int.norm.integrableOn
              ((integrableOn_one_div_sq_abs_gt hK₀).const_mul M₀) hmeas_S₂ fun ω hω ↦ ?_
            simpa only [mul_one_div] using htail ω hω
      _ = M₀ * ∫ ω : ℝ in S₂, (1 / ω ^ 2) := integral_const_mul M₀ _
      _ = 2 * M₀ / K₀ := by
            rw [setIntegral_one_div_sq_abs_gt hK₀]
            ring
  linarith [hM₀]

/-! ### 4. High-frequency decay of the Fourier transform of a pointwise product -/

/-- Explicit high-frequency decay constant $\tilde{C}$ for the angular Fourier transform of a
pointwise product $f \cdot g$:
$$\tilde{C} = \frac{1}{2\pi}\left[
  C_2 \|\hat{f}\|_1 \left(1 + \frac{K_1}{K_2}\right)^2 +
  C_1 \|\hat{g}\|_1 \left(1 + \frac{K_2}{K_1}\right)^2 +
  8 C_1 C_2 \left(\frac{1}{K_1} + \frac{1}{K_2}\right)
\right].$$ -/
def productFourierDecayConst (f g : ℝ → ℂ) (C₁ K₁ C₂ K₂ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (
    C₂ * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * (1 + K₁ / K₂) ^ 2 +
    C₁ * (∫ ξ : ℝ, ‖angularFourier g ξ‖) * (1 + K₂ / K₁) ^ 2 +
    8 * C₁ * C₂ * (1 / K₁ + 1 / K₂))

/-- Definitional unfolding of `productFourierDecayConst`. -/
theorem productFourierDecayConst_def (f g : ℝ → ℂ) (C₁ K₁ C₂ K₂ : ℝ) :
    productFourierDecayConst f g C₁ K₁ C₂ K₂ =
      (1 / (2 * Real.pi)) * (
        C₂ * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * (1 + K₁ / K₂) ^ 2 +
        C₁ * (∫ ξ : ℝ, ‖angularFourier g ξ‖) * (1 + K₂ / K₁) ^ 2 +
        8 * C₁ * C₂ * (1 / K₁ + 1 / K₂)) := by
  unfold productFourierDecayConst
  rfl

private lemma inv_sub_sq_le_one_add_div_sq_div_sq {K₁ K₂ ω : ℝ}
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hω : K₁ + K₂ ≤ |ω|) :
    1 / (|ω| - K₁) ^ 2 ≤ (1 + K₁ / K₂) ^ 2 / ω ^ 2 := by
  have hsub_pos : 0 < |ω| - K₁ := by linarith
  have hω_pos : 0 < |ω| := by linarith
  have hprod : |ω| ≤ (1 + K₁ / K₂) * (|ω| - K₁) := by
    have h1 : K₂ * |ω| ≤ (K₂ + K₁) * (|ω| - K₁) := by nlinarith
    have h2 : 1 + K₁ / K₂ = (K₂ + K₁) / K₂ := by
      field_simp [hK₂.ne']
    rw [h2, div_mul_eq_mul_div, le_div_iff₀ hK₂]
    linarith
  have hsq : ω ^ 2 ≤ (1 + K₁ / K₂) ^ 2 * (|ω| - K₁) ^ 2 := by
    calc
      ω ^ 2 = |ω| ^ 2 := (sq_abs ω).symm
      _ ≤ ((1 + K₁ / K₂) * (|ω| - K₁)) ^ 2 :=
            pow_le_pow_left₀ hω_pos.le hprod 2
      _ = (1 + K₁ / K₂) ^ 2 * (|ω| - K₁) ^ 2 := mul_pow _ _ 2
  have hω_sq_pos : 0 < ω ^ 2 := by
    rw [← sq_abs]
    exact sq_pos_of_pos hω_pos
  rw [div_le_div_iff₀ (sq_pos_of_pos hsub_pos) hω_sq_pos, one_mul]
  exact hsq

private lemma convRegion_R1_bound {f g : ℝ → ℂ} {C₂ K₁ K₂ ε ω : ℝ}
    (hΦ_int : Integrable (fun ξ : ℝ ↦ ‖angularFourier f ξ‖ * ‖angularFourier g (ω - ξ)‖) volume)
    (hf_int : Integrable (angularFourier f) volume)
    (hC₂ : 0 ≤ C₂) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hε : 0 ≤ ε)
    (hg_shift : ∀ᵐ ξ : ℝ ∂volume, K₂ ≤ |ω - ξ| →
      ‖angularFourier g (ω - ξ)‖ ≤ C₂ * ε / (ω - ξ) ^ 2)
    (hω : K₁ + K₂ ≤ |ω|) :
    (∫ ξ : ℝ in {ξ : ℝ | |ξ| ≤ K₁}, ‖angularFourier f ξ‖ * ‖angularFourier g (ω - ξ)‖) ≤
      C₂ * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * (1 + K₁ / K₂) ^ 2 * ε / ω ^ 2 := by
  set R₁ : Set ℝ := {ξ : ℝ | |ξ| ≤ K₁}
  have hm_R₁ : MeasurableSet R₁ := (isClosed_le continuous_abs continuous_const).measurableSet
  have hsub_pos : 0 < |ω| - K₁ := by linarith
  have step1 : (∫ ξ : ℝ in R₁, ‖angularFourier f ξ‖ * ‖angularFourier g (ω - ξ)‖) ≤
      (C₂ * ε / (|ω| - K₁) ^ 2) * ∫ ξ : ℝ, ‖angularFourier f ξ‖ := by
    calc
      (∫ ξ : ℝ in R₁, ‖angularFourier f ξ‖ * ‖angularFourier g (ω - ξ)‖)
          ≤ ∫ ξ : ℝ in R₁, (C₂ * ε / (|ω| - K₁) ^ 2) * ‖angularFourier f ξ‖ := by
            refine integral_mono_ae hΦ_int.integrableOn
              (hf_int.norm.integrableOn.const_mul _) ?_
            filter_upwards [ae_restrict_mem hm_R₁, ae_restrict_of_ae hg_shift] with ξ hξ hgξ
            have hξ_le : |ξ| ≤ K₁ := hξ
            have hdiff : |ω| - K₁ ≤ |ω - ξ| := by
              linarith [abs_sub_abs_le_abs_sub ω ξ]
            have hsq_le : (|ω| - K₁) ^ 2 ≤ (ω - ξ) ^ 2 := by
              rw [← sq_abs (ω - ξ)]; exact pow_le_pow_left₀ hsub_pos.le hdiff 2
            have hdiv_le : C₂ * ε / (ω - ξ) ^ 2 ≤ C₂ * ε / (|ω| - K₁) ^ 2 :=
              div_le_div_of_nonneg_left (mul_nonneg hC₂ hε) (sq_pos_of_pos hsub_pos) hsq_le
            calc
              ‖angularFourier f ξ‖ * ‖angularFourier g (ω - ξ)‖
                  ≤ ‖angularFourier f ξ‖ * (C₂ * ε / (ω - ξ) ^ 2) :=
                    mul_le_mul_of_nonneg_left (hgξ (by linarith)) (norm_nonneg _)
              _ ≤ (C₂ * ε / (|ω| - K₁) ^ 2) * ‖angularFourier f ξ‖ := by
                    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)
      _ = (C₂ * ε / (|ω| - K₁) ^ 2) * ∫ ξ : ℝ in R₁, ‖angularFourier f ξ‖ :=
            integral_const_mul _ _
      _ ≤ (C₂ * ε / (|ω| - K₁) ^ 2) * ∫ ξ : ℝ, ‖angularFourier f ξ‖ :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hf_int.norm (.of_forall fun _ ↦ norm_nonneg _))
              (by positivity)
  have halg := inv_sub_sq_le_one_add_div_sq_div_sq hK₁ hK₂ hω
  have hf_nn : 0 ≤ ∫ ξ : ℝ, ‖angularFourier f ξ‖ := integral_nonneg fun _ ↦ norm_nonneg _
  calc
    (∫ ξ : ℝ in R₁, ‖angularFourier f ξ‖ * ‖angularFourier g (ω - ξ)‖)
        ≤ C₂ * ε * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * (1 / (|ω| - K₁) ^ 2) := by
          linarith [step1, show (C₂ * ε / (|ω| - K₁) ^ 2) * ∫ ξ : ℝ, ‖angularFourier f ξ‖ =
            C₂ * ε * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * (1 / (|ω| - K₁) ^ 2) by ring]
    _ ≤ C₂ * ε * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * ((1 + K₁ / K₂) ^ 2 / ω ^ 2) :=
          mul_le_mul_of_nonneg_left halg (by positivity)
    _ = C₂ * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * (1 + K₁ / K₂) ^ 2 * ε / ω ^ 2 := by ring

private lemma convRegion_R3_bound {f g : ℝ → ℂ} {C₁ K₁ K₂ ε ω : ℝ}
    (hΦ_int : Integrable (fun ξ : ℝ ↦ ‖angularFourier f ξ‖ * ‖angularFourier g (ω - ξ)‖) volume)
    (hg_int : Integrable (angularFourier g) volume)
    (hC₁ : 0 ≤ C₁) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hε : 0 ≤ ε)
    (hf_decay : ∀ᵐ ξ : ℝ ∂volume, K₁ ≤ |ξ| → ‖angularFourier f ξ‖ ≤ C₁ * ε / ξ ^ 2)
    (hω : K₁ + K₂ ≤ |ω|) :
    (∫ ξ : ℝ in {ξ : ℝ | K₁ < |ξ| ∧ |ω - ξ| < K₂},
      ‖angularFourier f ξ‖ * ‖angularFourier g (ω - ξ)‖) ≤
      C₁ * (∫ ξ : ℝ, ‖angularFourier g ξ‖) * (1 + K₂ / K₁) ^ 2 * ε / ω ^ 2 := by
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) ω
  have hemb : MeasurableEmbedding (fun ξ : ℝ ↦ ω - ξ) := (Homeomorph.subLeft ω).measurableEmbedding
  have hΨ_int : Integrable (fun η : ℝ ↦ ‖angularFourier g η‖ * ‖angularFourier f (ω - η)‖)
      volume := by
    refine (hΦ_int.comp_sub_left ω).congr (.of_forall fun η ↦ ?_)
    dsimp only; rw [sub_sub_cancel, mul_comm]
  have hf_shift : ∀ᵐ η : ℝ ∂volume, K₁ ≤ |ω - η| →
      ‖angularFourier f (ω - η)‖ ≤ C₁ * ε / (ω - η) ^ 2 :=
    hmp.quasiMeasurePreserving.ae hf_decay
  have hsub : {ξ : ℝ | K₁ < |ξ| ∧ |ω - ξ| < K₂} ⊆
      (fun ξ : ℝ ↦ ω - ξ) ⁻¹' {η : ℝ | |η| ≤ K₂} := fun ξ hξ ↦ hξ.2.le
  have hint_pre : IntegrableOn (fun ξ : ℝ ↦ ‖angularFourier f ξ‖ * ‖angularFourier g (ω - ξ)‖)
      ((fun ξ : ℝ ↦ ω - ξ) ⁻¹' {η : ℝ | |η| ≤ K₂}) volume := hΦ_int.integrableOn
  have hcov : (∫ ξ : ℝ in (fun ξ : ℝ ↦ ω - ξ) ⁻¹' {η : ℝ | |η| ≤ K₂},
      ‖angularFourier f ξ‖ * ‖angularFourier g (ω - ξ)‖) =
      ∫ η : ℝ in {η : ℝ | |η| ≤ K₂}, ‖angularFourier g η‖ * ‖angularFourier f (ω - η)‖ := by
    have hmap := hemb.setIntegral_map (μ := volume)
      (fun η : ℝ ↦ ‖angularFourier g η‖ * ‖angularFourier f (ω - η)‖) {η : ℝ | |η| ≤ K₂}
    rw [hmp.map_eq] at hmap
    refine (setIntegral_congr_fun
      (hemb.measurable (isClosed_le continuous_abs continuous_const).measurableSet) fun ξ _ ↦ ?_
      ).trans hmap.symm
    rw [sub_sub_cancel, mul_comm]
  exact (setIntegral_mono_set hint_pre
    (.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hsub.eventuallySubset).trans
    (hcov.le.trans (convRegion_R1_bound hΨ_int hg_int hC₁ hK₂ hK₁ hε hf_shift (by linarith)))

private lemma convRegion_R21_bound {f g : ℝ → ℂ} {C₁ K₁ C₂ K₂ ε ω : ℝ}
    (hΦ_int : Integrable (fun ξ : ℝ ↦ ‖angularFourier f ξ‖ * ‖angularFourier g (ω - ξ)‖) volume)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK₁ : 0 < K₁) (hε : 0 ≤ ε) (hω_pos : 0 < |ω|)
    (hf_decay : ∀ᵐ ξ : ℝ ∂volume, K₁ ≤ |ξ| → ‖angularFourier f ξ‖ ≤ C₁ * ε / ξ ^ 2)
    (hg_shift : ∀ᵐ ξ : ℝ ∂volume, K₂ ≤ |ω - ξ| →
      ‖angularFourier g (ω - ξ)‖ ≤ C₂ * ε / (ω - ξ) ^ 2) :
    (∫ ξ : ℝ in {ξ : ℝ | K₁ < |ξ| ∧ K₂ ≤ |ω - ξ| ∧ |ξ| ≤ |ω| / 2},
      ‖angularFourier f ξ‖ * ‖angularFourier g (ω - ξ)‖) ≤
      8 * C₁ * C₂ * (1 / K₁) * ε ^ 2 / ω ^ 2 := by
  set R₂₁ : Set ℝ := {ξ : ℝ | K₁ < |ξ| ∧ K₂ ≤ |ω - ξ| ∧ |ξ| ≤ |ω| / 2}
  have hm_R₂₁ : MeasurableSet R₂₁ :=
    (isOpen_lt continuous_const continuous_abs).measurableSet.inter
      ((isClosed_le continuous_const
          (continuous_abs.comp (continuous_const.sub continuous_id))).measurableSet.inter
        (isClosed_le continuous_abs continuous_const).measurableSet)
  have hω_sq_pos : 0 < ω ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos hω_pos
  have hsub_set : R₂₁ ⊆ {ξ : ℝ | K₁ < |ξ|} := fun ξ hξ ↦ hξ.1
  have hint_inv : IntegrableOn (fun ξ : ℝ ↦ 1 / ξ ^ 2) R₂₁ volume :=
    (integrableOn_one_div_sq_abs_gt hK₁).mono_set hsub_set
  calc
    (∫ ξ : ℝ in R₂₁, ‖angularFourier f ξ‖ * ‖angularFourier g (ω - ξ)‖)
        ≤ ∫ ξ : ℝ in R₂₁, (C₁ * C₂ * ε ^ 2 * (4 / ω ^ 2)) * (1 / ξ ^ 2) := by
          refine integral_mono_ae hΦ_int.integrableOn (hint_inv.const_mul _) ?_
          filter_upwards [ae_restrict_mem hm_R₂₁, ae_restrict_of_ae hf_decay,
            ae_restrict_of_ae hg_shift] with ξ hξ hfξ hgξ
          have hhalf : |ω| / 2 ≤ |ω - ξ| := by
            linarith [abs_sub_abs_le_abs_sub ω ξ, hξ.2.2]
          have hsq_ge : ω ^ 2 / 4 ≤ (ω - ξ) ^ 2 := by
            calc
              ω ^ 2 / 4 = (|ω| / 2) ^ 2 := by rw [div_pow, sq_abs]; norm_num
              _ ≤ |ω - ξ| ^ 2 := pow_le_pow_left₀ (by positivity) hhalf 2
              _ = (ω - ξ) ^ 2 := sq_abs (ω - ξ)
          have hdiv4 : 1 / (ω - ξ) ^ 2 ≤ 4 / ω ^ 2 := by
            rw [div_le_div_iff₀ (by linarith) hω_sq_pos]; linarith
          calc
            ‖angularFourier f ξ‖ * ‖angularFourier g (ω - ξ)‖
                ≤ (C₁ * ε / ξ ^ 2) * (C₂ * ε / (ω - ξ) ^ 2) :=
                  mul_le_mul (hfξ hξ.1.le) (hgξ hξ.2.1) (norm_nonneg _) (by positivity)
            _ = (C₁ * C₂ * ε ^ 2 * (1 / ξ ^ 2)) * (1 / (ω - ξ) ^ 2) := by ring
            _ ≤ (C₁ * C₂ * ε ^ 2 * (1 / ξ ^ 2)) * (4 / ω ^ 2) :=
                  mul_le_mul_of_nonneg_left hdiv4 (by positivity)
            _ = (C₁ * C₂ * ε ^ 2 * (4 / ω ^ 2)) * (1 / ξ ^ 2) := by ring
    _ = (C₁ * C₂ * ε ^ 2 * (4 / ω ^ 2)) * ∫ ξ : ℝ in R₂₁, (1 / ξ ^ 2) :=
          integral_const_mul _ _
    _ ≤ (C₁ * C₂ * ε ^ 2 * (4 / ω ^ 2)) * ∫ ξ : ℝ in {ξ : ℝ | K₁ < |ξ|}, (1 / ξ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set (integrableOn_one_div_sq_abs_gt hK₁)
              (.of_forall fun _ ↦ by positivity) hsub_set.eventuallySubset) (by positivity)
    _ = 8 * C₁ * C₂ * (1 / K₁) * ε ^ 2 / ω ^ 2 := by
          rw [setIntegral_one_div_sq_abs_gt hK₁]; ring

private lemma convRegion_R22_bound {f g : ℝ → ℂ} {C₁ K₁ C₂ K₂ ε ω : ℝ}
    (hΦ_int : Integrable (fun ξ : ℝ ↦ ‖angularFourier f ξ‖ * ‖angularFourier g (ω - ξ)‖) volume)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK₂ : 0 < K₂) (hε : 0 ≤ ε) (hω_pos : 0 < |ω|)
    (hf_decay : ∀ᵐ ξ : ℝ ∂volume, K₁ ≤ |ξ| → ‖angularFourier f ξ‖ ≤ C₁ * ε / ξ ^ 2)
    (hg_decay : ∀ᵐ ξ : ℝ ∂volume, K₂ ≤ |ξ| → ‖angularFourier g ξ‖ ≤ C₂ * ε / ξ ^ 2) :
    (∫ ξ : ℝ in {ξ : ℝ | K₁ < |ξ| ∧ K₂ ≤ |ω - ξ| ∧ |ω| / 2 < |ξ|},
      ‖angularFourier f ξ‖ * ‖angularFourier g (ω - ξ)‖) ≤
      8 * C₁ * C₂ * (1 / K₂) * ε ^ 2 / ω ^ 2 := by
  set R₂₂ : Set ℝ := {ξ : ℝ | K₁ < |ξ| ∧ K₂ ≤ |ω - ξ| ∧ |ω| / 2 < |ξ|}
  set T₂ : Set ℝ := {ξ : ℝ | K₂ ≤ |ω - ξ|}
  have hm_R₂₂ : MeasurableSet R₂₂ :=
    (isOpen_lt continuous_const continuous_abs).measurableSet.inter
      ((isClosed_le continuous_const
          (continuous_abs.comp (continuous_const.sub continuous_id))).measurableSet.inter
        (isOpen_lt continuous_const continuous_abs).measurableSet)
  have hω_sq_pos : 0 < ω ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos hω_pos
  have hsub_set : R₂₂ ⊆ T₂ := fun _ hξ ↦ hξ.2.1
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) ω
  have hg_shift : ∀ᵐ ξ : ℝ ∂volume, K₂ ≤ |ω - ξ| →
      ‖angularFourier g (ω - ξ)‖ ≤ C₂ * ε / (ω - ξ) ^ 2 :=
    hmp.quasiMeasurePreserving.ae hg_decay
  have hemb : MeasurableEmbedding (fun ξ : ℝ ↦ ω - ξ) := (Homeomorph.subLeft ω).measurableEmbedding
  have hint_T₂ : IntegrableOn (fun ξ : ℝ ↦ 1 / (ω - ξ) ^ 2) T₂ volume :=
    (hmp.integrableOn_comp_preimage hemb).mpr (integrableOn_one_div_sq_abs_ge hK₂)
  have hval_T₂ : (∫ ξ : ℝ in T₂, (1 / (ω - ξ) ^ 2)) = 2 / K₂ := by
    have hmap := hemb.setIntegral_map (μ := volume) (fun η : ℝ ↦ 1 / η ^ 2) {η : ℝ | K₂ ≤ |η|}
    rw [hmp.map_eq, setIntegral_one_div_sq_abs_ge hK₂] at hmap
    exact hmap.symm
  calc
    (∫ ξ : ℝ in R₂₂, ‖angularFourier f ξ‖ * ‖angularFourier g (ω - ξ)‖)
        ≤ ∫ ξ : ℝ in R₂₂, (C₁ * C₂ * ε ^ 2 * (4 / ω ^ 2)) * (1 / (ω - ξ) ^ 2) := by
          refine integral_mono_ae hΦ_int.integrableOn ((hint_T₂.mono_set hsub_set).const_mul _) ?_
          filter_upwards [ae_restrict_mem hm_R₂₂, ae_restrict_of_ae hf_decay,
            ae_restrict_of_ae hg_shift] with ξ hξ hfξ hgξ
          have hsq_ge : ω ^ 2 / 4 ≤ ξ ^ 2 := by
            calc
              ω ^ 2 / 4 = (|ω| / 2) ^ 2 := by rw [div_pow, sq_abs]; norm_num
              _ ≤ |ξ| ^ 2 := pow_le_pow_left₀ (by positivity) hξ.2.2.le 2
              _ = ξ ^ 2 := sq_abs ξ
          have hdiv4 : 1 / ξ ^ 2 ≤ 4 / ω ^ 2 := by
            rw [div_le_div_iff₀ (by linarith) hω_sq_pos]; linarith
          calc
            ‖angularFourier f ξ‖ * ‖angularFourier g (ω - ξ)‖
                ≤ (C₁ * ε / ξ ^ 2) * (C₂ * ε / (ω - ξ) ^ 2) :=
                  mul_le_mul (hfξ hξ.1.le) (hgξ hξ.2.1) (norm_nonneg _) (by positivity)
            _ = (C₁ * C₂ * ε ^ 2 * (1 / (ω - ξ) ^ 2)) * (1 / ξ ^ 2) := by ring
            _ ≤ (C₁ * C₂ * ε ^ 2 * (1 / (ω - ξ) ^ 2)) * (4 / ω ^ 2) :=
                  mul_le_mul_of_nonneg_left hdiv4 (by positivity)
            _ = (C₁ * C₂ * ε ^ 2 * (4 / ω ^ 2)) * (1 / (ω - ξ) ^ 2) := by ring
    _ = (C₁ * C₂ * ε ^ 2 * (4 / ω ^ 2)) * ∫ ξ : ℝ in R₂₂, (1 / (ω - ξ) ^ 2) :=
          integral_const_mul _ _
    _ ≤ (C₁ * C₂ * ε ^ 2 * (4 / ω ^ 2)) * ∫ ξ : ℝ in T₂, (1 / (ω - ξ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hint_T₂ (.of_forall fun _ ↦ by positivity)
              hsub_set.eventuallySubset) (by positivity)
    _ = 8 * C₁ * C₂ * (1 / K₂) * ε ^ 2 / ω ^ 2 := by rw [hval_T₂]; ring

private lemma norm_angularFourier_mul_le_explicit {f g : ℝ → ℂ} {C₁ K₁ C₂ K₂ ε ω : ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hε : 0 ≤ ε)
    (hf_decay : ∀ᵐ ξ : ℝ ∂volume, K₁ ≤ |ξ| → ‖angularFourier f ξ‖ ≤ C₁ * ε / ξ ^ 2)
    (hg_decay : ∀ᵐ ξ : ℝ ∂volume, K₂ ≤ |ξ| → ‖angularFourier g ξ‖ ≤ C₂ * ε / ξ ^ 2)
    (hω : K₁ + K₂ ≤ |ω|) :
    ‖angularFourier (fun t : ℝ ↦ f t * g t) ω‖ ≤
      (1 / (2 * Real.pi)) * (
        C₂ * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * (1 + K₁ / K₂) ^ 2 * ε +
        C₁ * (∫ ξ : ℝ, ‖angularFourier g ξ‖) * (1 + K₂ / K₁) ^ 2 * ε +
        8 * C₁ * C₂ * (1 / K₁ + 1 / K₂) * ε ^ 2) / ω ^ 2 := by
  have hω_pos : 0 < |ω| := by linarith
  have hf_int : Integrable (angularFourier f) volume :=
    integrable_angularFourier_of_tail_le hf hK₁ (mul_nonneg hC₁ hε) hf_decay
  have hg_int : Integrable (angularFourier g) volume :=
    integrable_angularFourier_of_tail_le hg hK₂ (mul_nonneg hC₂ hε) hg_decay
  have hg_shift : ∀ᵐ ξ : ℝ ∂volume, K₂ ≤ |ω - ξ| →
      ‖angularFourier g (ω - ξ)‖ ≤ C₂ * ε / (ω - ξ) ^ 2 :=
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) ω).quasiMeasurePreserving.ae hg_decay
  set Φ : ℝ → ℝ := fun ξ ↦ ‖angularFourier f ξ‖ * ‖angularFourier g (ω - ξ)‖
  have hΦ_int : Integrable Φ volume := by
    simpa only [Φ, norm_mul] using (integrable_angularFourier_mul_shift hf hg ω).norm
  set R₁ : Set ℝ := {ξ : ℝ | |ξ| ≤ K₁}
  set R₂₁ : Set ℝ := {ξ : ℝ | K₁ < |ξ| ∧ K₂ ≤ |ω - ξ| ∧ |ξ| ≤ |ω| / 2}
  set R₂₂ : Set ℝ := {ξ : ℝ | K₁ < |ξ| ∧ K₂ ≤ |ω - ξ| ∧ |ω| / 2 < |ξ|}
  set R₃ : Set ℝ := {ξ : ℝ | K₁ < |ξ| ∧ |ω - ξ| < K₂}
  have hm_gtK₁ : MeasurableSet {ξ : ℝ | K₁ < |ξ|} :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  have hm_geK₂ : MeasurableSet {ξ : ℝ | K₂ ≤ |ω - ξ|} :=
    (isClosed_le continuous_const
      (continuous_abs.comp (continuous_const.sub continuous_id))).measurableSet
  have hm_R₂₁ : MeasurableSet R₂₁ :=
    hm_gtK₁.inter (hm_geK₂.inter (isClosed_le continuous_abs continuous_const).measurableSet)
  have hm_R₂₂ : MeasurableSet R₂₂ :=
    hm_gtK₁.inter (hm_geK₂.inter (isOpen_lt continuous_const continuous_abs).measurableSet)
  have hm_R₃ : MeasurableSet R₃ :=
    hm_gtK₁.inter (isOpen_lt (continuous_abs.comp (continuous_const.sub continuous_id))
      continuous_const).measurableSet
  have hdisj_21_22 : Disjoint R₂₁ R₂₂ :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge h₁.2.2 h₂.2.2
  have hdisj_2_3 : Disjoint (R₂₁ ∪ R₂₂) R₃ := by
    refine Set.disjoint_left.mpr fun _ h₁ h₃ ↦ ?_
    rcases h₁ with h₁ | h₁ <;> exact not_lt_of_ge h₁.2.1 h₃.2
  have hdisj_1_rest : Disjoint R₁ ((R₂₁ ∪ R₂₂) ∪ R₃) := by
    refine Set.disjoint_left.mpr fun _ h₁ hrest ↦ ?_
    rcases hrest with (h₂ | h₂) | h₃ <;> exact not_lt_of_ge h₁ (by first | exact h₂.1 | exact h₃.1)
  have huniv : R₁ ∪ ((R₂₁ ∪ R₂₂) ∪ R₃) = Set.univ := by
    ext ξ; simp only [R₁, R₂₁, R₂₂, R₃, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    rcases le_or_gt |ξ| K₁ with h₁ | h₁
    · exact Or.inl h₁
    · rcases le_or_gt K₂ |ω - ξ| with h₂ | h₂
      · rcases le_or_gt |ξ| (|ω| / 2) with h₃ | h₃
        · exact Or.inr (Or.inl (Or.inl ⟨h₁, h₂, h₃⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨h₁, h₂, h₃⟩))
      · exact Or.inr (Or.inr ⟨h₁, h₂⟩)
  have hpart : (∫ ξ : ℝ, Φ ξ) =
      (∫ ξ : ℝ in R₁, Φ ξ) + (∫ ξ : ℝ in R₂₁, Φ ξ) +
        (∫ ξ : ℝ in R₂₂, Φ ξ) + (∫ ξ : ℝ in R₃, Φ ξ) := by
    rw [← setIntegral_univ, ← huniv,
      setIntegral_union hdisj_1_rest ((hm_R₂₁.union hm_R₂₂).union hm_R₃)
        hΦ_int.integrableOn hΦ_int.integrableOn,
      setIntegral_union hdisj_2_3 hm_R₃ hΦ_int.integrableOn hΦ_int.integrableOn,
      setIntegral_union hdisj_21_22 hm_R₂₂ hΦ_int.integrableOn hΦ_int.integrableOn]
    ring
  have hB₁ := convRegion_R1_bound hΦ_int hf_int hC₂ hK₁ hK₂ hε hg_shift hω
  have hB₃ := convRegion_R3_bound hΦ_int hg_int hC₁ hK₁ hK₂ hε hf_decay hω
  have hB₂₁ := convRegion_R21_bound hΦ_int hC₁ hC₂ hK₁ hε hω_pos hf_decay hg_shift
  have hB₂₂ := convRegion_R22_bound hΦ_int hC₁ hC₂ hK₂ hε hω_pos hf_decay hg_decay
  have hconv : ‖angularFourier (fun t : ℝ ↦ f t * g t) ω‖ ≤
      (1 / (2 * Real.pi)) * ∫ ξ : ℝ, Φ ξ := by
    rw [angularFourier_mul_eq hf hg ω, norm_mul]
    have hnorm_c : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm_c]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (.of_forall fun ξ ↦ norm_mul _ _))
  have hsum_le : (∫ ξ : ℝ, Φ ξ) ≤
      (C₂ * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * (1 + K₁ / K₂) ^ 2 * ε +
        C₁ * (∫ ξ : ℝ, ‖angularFourier g ξ‖) * (1 + K₂ / K₁) ^ 2 * ε +
        8 * C₁ * C₂ * (1 / K₁ + 1 / K₂) * ε ^ 2) / ω ^ 2 := by
    rw [hpart]
    have hident :
        C₂ * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * (1 + K₁ / K₂) ^ 2 * ε / ω ^ 2 +
          8 * C₁ * C₂ * (1 / K₁) * ε ^ 2 / ω ^ 2 +
          8 * C₁ * C₂ * (1 / K₂) * ε ^ 2 / ω ^ 2 +
          C₁ * (∫ ξ : ℝ, ‖angularFourier g ξ‖) * (1 + K₂ / K₁) ^ 2 * ε / ω ^ 2 =
        (C₂ * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * (1 + K₁ / K₂) ^ 2 * ε +
          C₁ * (∫ ξ : ℝ, ‖angularFourier g ξ‖) * (1 + K₂ / K₁) ^ 2 * ε +
          8 * C₁ * C₂ * (1 / K₁ + 1 / K₂) * ε ^ 2) / ω ^ 2 := by ring
    linarith [hB₁, hB₂₁, hB₂₂, hB₃, hident]
  calc
    ‖angularFourier (fun t : ℝ ↦ f t * g t) ω‖
        ≤ (1 / (2 * Real.pi)) * ∫ ξ : ℝ, Φ ξ := hconv
    _ ≤ (1 / (2 * Real.pi)) *
          ((C₂ * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * (1 + K₁ / K₂) ^ 2 * ε +
            C₁ * (∫ ξ : ℝ, ‖angularFourier g ξ‖) * (1 + K₂ / K₁) ^ 2 * ε +
            8 * C₁ * C₂ * (1 / K₁ + 1 / K₂) * ε ^ 2) / ω ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = _ := by ring

/-- **Non-strict high-frequency Fourier decay of a pointwise product**: if
$f, g \in L^2(\mathbb{R})$ satisfy $|\hat{f}(\omega)| \le C_1 \epsilon / \omega^2$ a.e. for
$|\omega| \ge K_1$ and $|\hat{g}(\omega)| \le C_2 \epsilon / \omega^2$ a.e. for
$|\omega| \ge K_2$, with $C_1, C_2 \ge 0$, $K_1, K_2 > 0$, and $0 < \epsilon \le 1$, then for all
$|\omega| \ge K_1 + K_2$,
$|\widehat{fg}(\omega)| \le \tilde{C} \epsilon / \omega^2$. -/
theorem norm_angularFourier_mul_le {f g : ℝ → ℂ} {C₁ K₁ C₂ K₂ ε ω : ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hf_decay : ∀ᵐ ξ : ℝ ∂volume, K₁ ≤ |ξ| → ‖angularFourier f ξ‖ ≤ C₁ * ε / ξ ^ 2)
    (hg_decay : ∀ᵐ ξ : ℝ ∂volume, K₂ ≤ |ξ| → ‖angularFourier g ξ‖ ≤ C₂ * ε / ξ ^ 2)
    (hω : K₁ + K₂ ≤ |ω|) :
    ‖angularFourier (fun t : ℝ ↦ f t * g t) ω‖ ≤
      productFourierDecayConst f g C₁ K₁ C₂ K₂ * ε / ω ^ 2 := by
  have hexp := norm_angularFourier_mul_le_explicit hf hg hC₁ hC₂ hK₁ hK₂ hε₀.le
    hf_decay hg_decay hω
  have hterm : 8 * C₁ * C₂ * (1 / K₁ + 1 / K₂) * ε ^ 2 ≤
      8 * C₁ * C₂ * (1 / K₁ + 1 / K₂) * ε :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  refine hexp.trans ?_
  rw [productFourierDecayConst_def]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg ω)
  have h1pi : 0 ≤ 1 / (2 * Real.pi) := by positivity
  nlinarith [hterm, h1pi]

/-- Pointwise-tail specialization of `norm_angularFourier_mul_le` for strict cutoffs
$|\omega| > K_1$ and $|\omega| > K_2$. -/
theorem norm_angularFourier_mul_le_of_forall {f g : ℝ → ℂ} {C₁ K₁ C₂ K₂ ε ω : ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hf_decay : ∀ ξ : ℝ, K₁ < |ξ| → ‖angularFourier f ξ‖ ≤ C₁ * ε / ξ ^ 2)
    (hg_decay : ∀ ξ : ℝ, K₂ < |ξ| → ‖angularFourier g ξ‖ ≤ C₂ * ε / ξ ^ 2)
    (hω : K₁ + K₂ ≤ |ω|) :
    ‖angularFourier (fun t : ℝ ↦ f t * g t) ω‖ ≤
      productFourierDecayConst f g C₁ K₁ C₂ K₂ * ε / ω ^ 2 :=
  norm_angularFourier_mul_le hf hg hC₁ hC₂ hK₁ hK₂ hε₀ hε₁
    (ae_abs_ge_imp_of_forall_abs_gt hf_decay) (ae_abs_ge_imp_of_forall_abs_gt hg_decay) hω

/-- **Strict high-frequency Fourier decay of a pointwise product**: if $f, g \in L^2(\mathbb{R})$
satisfy $|\hat{f}(\omega)| \le C_1 \epsilon / \omega^2$ a.e. for $|\omega| \ge K_1$ and
$|\hat{g}(\omega)| \le C_2 \epsilon / \omega^2$ a.e. for $|\omega| \ge K_2$, with
$C_1, C_2, K_1, K_2 > 0$ and $0 < \epsilon < 1$, then for all $|\omega| \ge K_1 + K_2$,
$|\widehat{fg}(\omega)| < \tilde{C} \epsilon / \omega^2$. -/
theorem norm_angularFourier_mul_lt {f g : ℝ → ℂ} {C₁ K₁ C₂ K₂ ε ω : ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hf_decay : ∀ᵐ ξ : ℝ ∂volume, K₁ ≤ |ξ| → ‖angularFourier f ξ‖ ≤ C₁ * ε / ξ ^ 2)
    (hg_decay : ∀ᵐ ξ : ℝ ∂volume, K₂ ≤ |ξ| → ‖angularFourier g ξ‖ ≤ C₂ * ε / ξ ^ 2)
    (hω : K₁ + K₂ ≤ |ω|) :
    ‖angularFourier (fun t : ℝ ↦ f t * g t) ω‖ <
      productFourierDecayConst f g C₁ K₁ C₂ K₂ * ε / ω ^ 2 := by
  have hexp := norm_angularFourier_mul_le_explicit hf hg hC₁.le hC₂.le hK₁ hK₂ hε₀.le
    hf_decay hg_decay hω
  have hω_sq_pos : 0 < ω ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos (by linarith)
  have hterm : 8 * C₁ * C₂ * (1 / K₁ + 1 / K₂) * ε ^ 2 <
      8 * C₁ * C₂ * (1 / K₁ + 1 / K₂) * ε :=
    mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
  refine hexp.trans_lt ?_
  rw [productFourierDecayConst_def]
  refine div_lt_div_of_pos_right ?_ hω_sq_pos
  have h1pi : 0 < 1 / (2 * Real.pi) := by positivity
  have hlin :
      C₂ * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * (1 + K₁ / K₂) ^ 2 * ε +
        C₁ * (∫ ξ : ℝ, ‖angularFourier g ξ‖) * (1 + K₂ / K₁) ^ 2 * ε +
        8 * C₁ * C₂ * (1 / K₁ + 1 / K₂) * ε ^ 2 <
      (C₂ * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * (1 + K₁ / K₂) ^ 2 +
        C₁ * (∫ ξ : ℝ, ‖angularFourier g ξ‖) * (1 + K₂ / K₁) ^ 2 +
        8 * C₁ * C₂ * (1 / K₁ + 1 / K₂)) * ε := by linarith
  calc
    (1 / (2 * Real.pi)) * (
        C₂ * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * (1 + K₁ / K₂) ^ 2 * ε +
        C₁ * (∫ ξ : ℝ, ‖angularFourier g ξ‖) * (1 + K₂ / K₁) ^ 2 * ε +
        8 * C₁ * C₂ * (1 / K₁ + 1 / K₂) * ε ^ 2)
        < (1 / (2 * Real.pi)) * ((
            C₂ * (∫ ξ : ℝ, ‖angularFourier f ξ‖) * (1 + K₁ / K₂) ^ 2 +
            C₁ * (∫ ξ : ℝ, ‖angularFourier g ξ‖) * (1 + K₂ / K₁) ^ 2 +
            8 * C₁ * C₂ * (1 / K₁ + 1 / K₂)) * ε) := mul_lt_mul_of_pos_left hlin h1pi
    _ = _ := by ring

/-- Pointwise-tail specialization of `norm_angularFourier_mul_lt` for strict cutoffs
$|\omega| > K_1$ and $|\omega| > K_2$. -/
theorem norm_angularFourier_mul_lt_of_forall {f g : ℝ → ℂ} {C₁ K₁ C₂ K₂ ε ω : ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hf_decay : ∀ ξ : ℝ, K₁ < |ξ| → ‖angularFourier f ξ‖ ≤ C₁ * ε / ξ ^ 2)
    (hg_decay : ∀ ξ : ℝ, K₂ < |ξ| → ‖angularFourier g ξ‖ ≤ C₂ * ε / ξ ^ 2)
    (hω : K₁ + K₂ ≤ |ω|) :
    ‖angularFourier (fun t : ℝ ↦ f t * g t) ω‖ <
      productFourierDecayConst f g C₁ K₁ C₂ K₂ * ε / ω ^ 2 :=
  norm_angularFourier_mul_lt hf hg hC₁ hC₂ hK₁ hK₂ hε₀ hε₁
    (ae_abs_ge_imp_of_forall_abs_gt hf_decay) (ae_abs_ge_imp_of_forall_abs_gt hg_decay) hω

/-- Concrete non-vacuity benchmark instantiating `norm_angularFourier_mul_lt` on the nonzero
two-sided exponential pulse $f(t) = g(t) = e^{-|t|} \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$
with Lorentzian transform $\hat{f}(\omega) = 2 / (1 + \omega^2)$. -/
theorem nonvacuous_productFourierDecay_witness :
    let e : ℝ → ℂ := fun t ↦ (Real.exp (-|t|) : ℂ)
    Integrable e volume ∧
      MemLp e 2 volume ∧
      e 0 ≠ 0 ∧
      ∀ ω : ℝ, 2 ≤ |ω| →
        0 < ‖angularFourier (fun t : ℝ ↦ e t * e t) ω‖ ∧
          ‖angularFourier (fun t : ℝ ↦ e t * e t) ω‖ <
            productFourierDecayConst e e 4 1 4 1 * (1 / 2) / ω ^ 2 := by
  intro e
  have he_int : Integrable e volume :=
    ((TauCeti.integrable_exp_neg_mul_abs zero_lt_one).ofReal (𝕜 := ℂ)).congr
      (.of_forall fun t ↦ by simp [e])
  have he_l2 : MemLp e 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm he_int.aestronglyMeasurable]
    refine (TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 2)).congr
      (.of_forall fun t ↦ ?_)
    dsimp only [e]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]
    congr 1; ring
  have he_ft (ξ : ℝ) : angularFourier e ξ = ((2 / (1 + ξ ^ 2) : ℝ) : ℂ) := by
    rw [angularFourier_of_integrable he_int]
    have hswap : (fun t : ℝ ↦ e t * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp ((ξ : ℂ) * (t : ℂ) * Complex.I) *
          (Real.exp (-(1 * |t|)) : ℂ) := by
      ext t; simp only [e, one_mul]; rw [mul_comm]; congr 1; congr 1; ring
    rw [hswap, TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs zero_lt_one ξ]; norm_num
  have he_decay : ∀ᵐ ξ : ℝ ∂volume, (1 : ℝ) ≤ |ξ| →
      ‖angularFourier e ξ‖ ≤ 4 * (1 / 2) / ξ ^ 2 := by
    refine .of_forall fun ξ hξ ↦ ?_
    have hξ_pos : 0 < ξ ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hξ)
    rw [he_ft ξ, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [div_le_div_of_nonneg_left zero_le_two hξ_pos (by linarith : ξ ^ 2 ≤ 1 + ξ ^ 2)]
  refine ⟨he_int, he_l2, by simp [e], fun ω hω ↦ ⟨?_, ?_⟩⟩
  · have hprod_eq : (fun t : ℝ ↦ e t * e t) = fun t : ℝ ↦ (Real.exp (-(2 * |t|)) : ℂ) := by
      ext t; simp only [e, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    have he2_int : Integrable (fun t : ℝ ↦ (Real.exp (-(2 * |t|)) : ℂ)) volume := by
      simpa only [hprod_eq] using integrable_mul_of_memLp_two he_l2 he_l2
    rw [hprod_eq, angularFourier_of_integrable he2_int]
    have hswap : (fun t : ℝ ↦ (Real.exp (-(2 * |t|)) : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I) *
          (Real.exp (-(2 * |t|)) : ℂ) := by
      ext t; rw [mul_comm]; congr 1; congr 1; ring
    rw [hswap, TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 2) ω,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    positivity
  · exact norm_angularFourier_mul_lt he_l2 he_l2 (by norm_num) (by norm_num)
      zero_lt_one zero_lt_one (by norm_num) (by norm_num) he_decay he_decay (by linarith)

end Papers.arxiv_2511_20824
