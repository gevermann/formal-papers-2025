module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu, Qing Huo Liu, Qiwei Zhan,
   Eric T. Chung, Changqing Ye, "MatExPre: A matrix exponential preconditioner for the
   high-frequency Helmholtz equation", arXiv:2506.03617,
   https://arxiv.org/abs/2506.03617. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See
   Papers/arxiv_2506_03617/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Time-Domain Helmholtz Solver from the Schrödinger Equation (Section 2.1)

Formalization of Section 2.1 of Shubin Fu, Qing Huo Liu, Qiwei Zhan, Eric T. Chung, and
Changqing Ye, *MatExPre: A matrix exponential preconditioner for the high-frequency Helmholtz
equation* (`arXiv:2506.03617`), developing the modal, spectral, and complex Banach-space
operator variation-of-constants formulas for the time-scaled Schrödinger reformulation of the
Helmholtz equation, the limiting amplitude principle, and fixed-point convergence of the
time-domain solver $\mathcal{S}_{T,g}$ (`thm:fixed-point-ver-1`). (Section 2.2, covering the
time-averaged solver $\mathcal{G}_{T,g}$ and the resolvent eigenvalue lower bound, is formalized
in `Papers.arxiv_2506_03617.TimeAveragedSolver`.)

## Main declarations

- **Modal & spectral Schrödinger propagation**:
  - `Papers.arxiv_2506_03617.schrodingerModeSol`,
    `Papers.arxiv_2506_03617.schrodingerModeSol_eq_exp`,
    `Papers.arxiv_2506_03617.schrodingerModeSol_eq_resonant`,
    `Papers.arxiv_2506_03617.hasDerivAt_schrodingerModeSol`.
  - `Papers.arxiv_2506_03617.schrodingerSpectralSol`,
    `Papers.arxiv_2506_03617.hasDerivAt_schrodingerSpectralSol`,
    `Papers.arxiv_2506_03617.helmholtz_spectral_solution`.
- **Banach-space operator variation-of-constants propagation**:
  - `Papers.arxiv_2506_03617.schrodingerOpSol`,
    `Papers.arxiv_2506_03617.hasDerivAt_schrodingerOpSol`,
    `Papers.arxiv_2506_03617.hasDerivAt_unscaledSchrodingerOpSol`,
    `Papers.arxiv_2506_03617.unscaledSchrodingerOpSol_eq`,
    `Papers.arxiv_2506_03617.schrodingerOpSol_eq_schrodingerSpectralSol`.
- **Limiting amplitude principle**:
  - `Papers.arxiv_2506_03617.tendsto_exp_mul_schrodingerModeSol_atTop`,
    `Papers.arxiv_2506_03617.tendsto_exp_smul_schrodingerSpectralSol_atTop`,
    `Papers.arxiv_2506_03617.tendsto_exp_smul_schrodingerOpSol_atTop`.
- **First time-domain solver $\mathcal{S}_{T,g}$ (`thm:fixed-point-ver-1`)**:
  - `Papers.arxiv_2506_03617.schrodingerStepMode`,
    `Papers.arxiv_2506_03617.schrodingerStep`,
    `Papers.arxiv_2506_03617.norm_schrodingerStepMode_sub`,
    `Papers.arxiv_2506_03617.norm_schrodingerStepMode_sub_le`,
    `Papers.arxiv_2506_03617.schrodingerStepMode_eq_self_iff`,
    `Papers.arxiv_2506_03617.schrodingerStep_fixedPoint_convergence`,
    `Papers.arxiv_2506_03617.schrodingerStep_fixedPoint_convergence_of_inf_pos`.
  - `Papers.arxiv_2506_03617.schrodingerOpStep`,
    `Papers.arxiv_2506_03617.schrodingerOpStep_eq_spectral`,
    `Papers.arxiv_2506_03617.schrodingerOpStep_iterate_eq_spectral`,
    `Papers.arxiv_2506_03617.schrodingerOpStep_fixedPoint_convergence`,
    `Papers.arxiv_2506_03617.schrodingerOpStep_fixedPoint_convergence_of_inf_pos`.

## Source correspondence

- Equations `\label{eq:helmholtz-absorbing}`, and limiting amplitude analysis
  (`main-text.tex`, Section 2.1, lines 94–151, 189–193).
- Fixed-point convergence of $\mathcal{S}_{T,g}$ (`\label{thm:fixed-point-ver-1}`,
  `main-text.tex`, Section 2.1, lines 195–207).
-/

public section

namespace Papers.arxiv_2506_03617

open Filter Topology MeasureTheory

/-! ### Private analytic helpers -/

private lemma hasDerivAt_ofReal (t : ℝ) : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (c * τ)) (c * Complex.exp (c * t)) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ c * (τ : ℂ)) c t := by
    simpa [mul_one] using (hasDerivAt_ofReal t).const_mul c
  simpa [mul_comm] using hlin.cexp

private lemma integral_cexp_const_mul {c : ℂ} (hc : c ≠ 0) (t : ℝ) :
    (∫ τ in (0 : ℝ)..t, Complex.exp (c * τ)) = (Complex.exp (c * t) - 1) / c := by
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (c * s) / c) (Complex.exp (c * τ)) τ := by
    intro τ _
    have h := (hasDerivAt_cexp_const_mul c τ).div_const c
    rwa [mul_div_cancel_left₀ _ hc] at h
  have hcont : Continuous fun τ : ℝ ↦ Complex.exp (c * τ) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
  simp [sub_div]

private lemma norm_cexp_I_mul_shift (ω t : ℝ) (lam : ℂ) :
    ‖Complex.exp (Complex.I * t * (lam + (ω : ℂ) ^ 2))‖ = Real.exp (-lam.im * t) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, sq]
  ring

private lemma shift_ne_zero_of_im_pos {ω : ℝ} {lam : ℂ} (hIm : 0 < lam.im) :
    lam + (ω : ℂ) ^ 2 ≠ 0 := by
  intro h
  have him : (lam + (ω : ℂ) ^ 2).im = 0 := by rw [h, Complex.zero_im]
  have hω : ((ω : ℂ) ^ 2).im = 0 := by simp [sq]
  linarith [Complex.add_im lam ((ω : ℂ) ^ 2)]

private lemma tendsto_finset_sum_nhds {α β ι : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} {s : Finset ι} {f : ι → α → β} {a : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (s : Finset ι) (f : ι → ℝ → X) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ τ in a..b, ∑ i ∈ s, f i τ) = ∑ i ∈ s, ∫ τ in a..b, f i τ := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun τ : ℝ ↦ ∑ i ∈ t, f i τ) volume a b := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact (continuous_const : Continuous (fun _ : ℝ ↦ (0 : X))).intervalIntegrable a b
    | insert i t hi ih =>
      intro ht
      simp_rw [Finset.sum_insert hi]
      exact (ht i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hi_int := hf i (Finset.mem_insert_self i s)
    have hs_hf : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add hi_int (hint s hs_hf), ih hs_hf]

private lemma tendsto_iterate_of_contraction {F : ℂ → ℂ} {zStar : ℂ} {r : ℝ}
    (hFix : F zStar = zStar) (hr_lt : r < 1)
    (hContract : ∀ v' v'', ‖F v' - F v''‖ ≤ r * ‖v' - v''‖) (z₀ : ℂ) :
    Tendsto (fun n : ℕ ↦ F^[n] z₀) atTop (nhds zStar) := by
  have hr_nonneg : 0 ≤ max r 0 := le_max_right r 0
  have hr'_lt : max r 0 < 1 := max_lt hr_lt zero_lt_one
  have hBound : ∀ n : ℕ, ‖F^[n] z₀ - zStar‖ ≤ (max r 0) ^ n * ‖z₀ - zStar‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      calc
        ‖F^[n + 1] z₀ - zStar‖ = ‖F (F^[n] z₀) - F zStar‖ := by
          rw [Function.iterate_succ_apply', hFix]
        _ ≤ r * ‖F^[n] z₀ - zStar‖ := hContract _ _
        _ ≤ max r 0 * ‖F^[n] z₀ - zStar‖ :=
          mul_le_mul_of_nonneg_right (le_max_left r 0) (norm_nonneg _)
        _ ≤ max r 0 * ((max r 0) ^ n * ‖z₀ - zStar‖) :=
          mul_le_mul_of_nonneg_left ih hr_nonneg
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hBound ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr'_lt).mul_const ‖z₀ - zStar‖

private lemma hasDerivAt_exp_I_smul_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (H : X →L[ℂ] X) (x : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((Complex.I * (s : ℂ)) • H) x)
      (Complex.I • H (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) x)) t := by
  have hexp :
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((Complex.I * (s : ℂ)) • H))
        ((Complex.I • H) * NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) t := by
    have h0 := ((hasDerivAt_exp_smul_const' (Complex.I • H) (t : ℂ)).hasFDerivAt).restrictScalars ℝ
    have h1 := (h0.comp t (hasDerivAt_ofReal t).hasFDerivAt).hasDerivAt
    have hcomp :
        ((fun u : ℂ ↦ NormedSpace.exp (u • (Complex.I • H))) ∘ fun s : ℝ ↦ (s : ℂ)) =
          fun s : ℝ ↦ NormedSpace.exp ((Complex.I * (s : ℂ)) • H) := by
      ext s
      simp only [Function.comp_apply]
      rw [← mul_smul, mul_comm]
    rw [hcomp, ← mul_smul, mul_comm (t : ℂ) Complex.I] at h1
    simpa using h1
  have happly :=
    (((ContinuousLinearMap.apply ℂ X x).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t hexp
  have hder :
      ((ContinuousLinearMap.apply ℂ X x).restrictScalars ℝ)
          ((Complex.I • H) * NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) =
        Complex.I • H (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) x) := by
    simp [mul_apply_eq_comp]
  rwa [hder] at happly

private lemma exp_smul_apply_of_eigenvec {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (H : X →L[ℂ] X) {v : X} {lam : ℂ}
    (hv : H v = lam • v) (z : ℂ) :
    NormedSpace.exp (z • H) v = Complex.exp (z * lam) • v := by
  have hpow : ∀ n : ℕ, ((z • H) ^ n) v = (z * lam) ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, smul_apply, map_smul, hv, smul_smul, smul_smul,
        pow_succ']
      congr 1
      ring
  have hsum_op :=
    (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (z • H)).map
      (ContinuousLinearMap.apply ℂ X v) (ContinuousLinearMap.continuous _)
  have hsum_vec := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (z * lam)).smul_const v
  have hterm :
      ((ContinuousLinearMap.apply ℂ X v) ∘
          fun n : ℕ ↦ (NormedSpace.expSeries ℂ (X →L[ℂ] X) n) fun _ ↦ z • H) =
        fun n : ℕ ↦ ((NormedSpace.expSeries ℂ ℂ n) fun _ ↦ z * lam) • v := by
    ext n
    simp only [Function.comp_apply, ContinuousLinearMap.apply_apply,
      NormedSpace.expSeries_apply_eq (𝕂 := ℂ) (z • H) n,
      NormedSpace.expSeries_apply_eq (𝕂 := ℂ) (z * lam) n, smul_apply, hpow n, smul_assoc]
  rw [hterm] at hsum_op
  rw [Complex.exp_eq_exp_ℂ]
  exact hsum_op.unique hsum_vec

/-! ### 1. Modal and spectral Schrödinger propagation -/

/-- Variation-of-constants modal trajectory $\tilde{u}_k(t)$ solving the time-scaled Schrödinger
equation $\partial_t \tilde{u}_k - \mathrm{i}\lambda_k \tilde{u}_k =
  \mathrm{i} g_k e^{-\mathrm{i}\omega^2 t}$ with initial value $v_0$. -/
noncomputable def schrodingerModeSol (ω : ℝ) (lam g₀ v₀ : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * t * lam) * v₀ +
    Complex.I * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t) *
      ∫ τ in (0 : ℝ)..t,
        Complex.exp (Complex.I * (ω : ℂ) ^ 2 * τ) * Complex.exp (Complex.I * τ * lam) * g₀

/-- Unfolding formula for `schrodingerModeSol`. -/
theorem schrodingerModeSol_def (ω : ℝ) (lam g₀ v₀ : ℂ) (t : ℝ) :
    schrodingerModeSol ω lam g₀ v₀ t =
      Complex.exp (Complex.I * t * lam) * v₀ +
        Complex.I * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t) *
          ∫ τ in (0 : ℝ)..t,
            Complex.exp (Complex.I * (ω : ℂ) ^ 2 * τ) *
              Complex.exp (Complex.I * τ * lam) * g₀ := by
  rfl

/-- Initial-value evaluation of `schrodingerModeSol` at $t = 0$. -/
@[simp]
theorem schrodingerModeSol_zero (ω : ℝ) (lam g₀ v₀ : ℂ) :
    schrodingerModeSol ω lam g₀ v₀ 0 = v₀ := by
  simp [schrodingerModeSol]

/-- Closed-form spectral mode formula for `schrodingerModeSol` when the mode is non-resonant
($\lambda + \omega^2 \ne 0$). -/
theorem schrodingerModeSol_eq_exp (ω : ℝ) {lam : ℂ} (g₀ v₀ : ℂ) (t : ℝ)
    (h : lam + (ω : ℂ) ^ 2 ≠ 0) :
    schrodingerModeSol ω lam g₀ v₀ t =
      Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t) *
        (Complex.exp (Complex.I * t * (lam + (ω : ℂ) ^ 2)) * v₀ -
          (1 - Complex.exp (Complex.I * t * (lam + (ω : ℂ) ^ 2))) /
            (lam + (ω : ℂ) ^ 2) * g₀) := by
  rw [schrodingerModeSol_def]
  have hcongr :
      (fun τ : ℝ ↦
          Complex.exp (Complex.I * (ω : ℂ) ^ 2 * τ) * Complex.exp (Complex.I * τ * lam) * g₀) =
        fun τ : ℝ ↦ Complex.exp ((Complex.I * (lam + (ω : ℂ) ^ 2)) * τ) * g₀ := by
    ext τ
    rw [← Complex.exp_add]
    congr 2
    ring
  have hc : Complex.I * (lam + (ω : ℂ) ^ 2) ≠ 0 := mul_ne_zero Complex.I_ne_zero h
  rw [hcongr, intervalIntegral.integral_mul_const, integral_cexp_const_mul hc t]
  have hexp : (Complex.I * (lam + (ω : ℂ) ^ 2)) * (t : ℂ) =
      Complex.I * t * (lam + (ω : ℂ) ^ 2) := by ring
  have hSplit :
      Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t) *
          Complex.exp (Complex.I * t * (lam + (ω : ℂ) ^ 2)) =
        Complex.exp (Complex.I * t * lam) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hexp, ← hSplit]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI, h]
  ring

/-- Degenerate resonant formula for `schrodingerModeSol` when $\lambda + \omega^2 = 0$, exhibiting
secular linear growth in $t$. -/
theorem schrodingerModeSol_eq_resonant (ω : ℝ) {lam : ℂ} (g₀ v₀ : ℂ) (t : ℝ)
    (h : lam + (ω : ℂ) ^ 2 = 0) :
    schrodingerModeSol ω lam g₀ v₀ t =
      Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t) * (v₀ + Complex.I * (t : ℂ) * g₀) := by
  have hlam : lam = -(ω : ℂ) ^ 2 := eq_neg_of_add_eq_zero_left h
  rw [schrodingerModeSol_def, hlam]
  have hcongr :
      (fun τ : ℝ ↦
          Complex.exp (Complex.I * (ω : ℂ) ^ 2 * τ) *
            Complex.exp (Complex.I * τ * -(ω : ℂ) ^ 2) * g₀) =
        fun _ : ℝ ↦ g₀ := by
    ext τ
    rw [← Complex.exp_add]
    have hz : Complex.I * (ω : ℂ) ^ 2 * (τ : ℂ) + Complex.I * (τ : ℂ) * -(ω : ℂ) ^ 2 = 0 := by
      ring
    rw [hz, Complex.exp_zero, one_mul]
  rw [hcongr, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  have hexp : Complex.I * (t : ℂ) * -(ω : ℂ) ^ 2 = -Complex.I * (ω : ℂ) ^ 2 * t := by ring
  rw [hexp]
  ring

/-- The modal variation-of-constants formula `schrodingerModeSol` solves the scalar ODE
$\partial_t \tilde{u}(t) =
  \mathrm{i}\lambda \tilde{u}(t) + \mathrm{i} g_0 e^{-\mathrm{i}\omega^2 t}$
for every $\lambda \in \mathbb{C}$, including the resonant case $\lambda + \omega^2 = 0$. -/
theorem hasDerivAt_schrodingerModeSol (ω : ℝ) (lam g₀ v₀ : ℂ) (t : ℝ) :
    HasDerivAt (schrodingerModeSol ω lam g₀ v₀)
      (Complex.I * lam * schrodingerModeSol ω lam g₀ v₀ t +
        Complex.I * g₀ * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t)) t := by
  by_cases h : lam + (ω : ℂ) ^ 2 = 0
  · have hfun : schrodingerModeSol ω lam g₀ v₀ =
        fun s : ℝ ↦
          Complex.exp ((-Complex.I * (ω : ℂ) ^ 2) * s) * (v₀ + Complex.I * (s : ℂ) * g₀) := by
      ext s
      exact schrodingerModeSol_eq_resonant ω g₀ v₀ s h
    rw [hfun]
    have h1 := hasDerivAt_cexp_const_mul (-Complex.I * (ω : ℂ) ^ 2) t
    have h2 : HasDerivAt (fun s : ℝ ↦ v₀ + Complex.I * (s : ℂ) * g₀) (Complex.I * g₀) t := by
      simpa [mul_one] using (((hasDerivAt_ofReal t).const_mul Complex.I).mul_const g₀).const_add v₀
    have hlam : lam = -(ω : ℂ) ^ 2 := eq_neg_of_add_eq_zero_left h
    convert h1.mul h2 using 1
    rw [hlam]
    ring
  · have hfun : schrodingerModeSol ω lam g₀ v₀ =
        fun s : ℝ ↦
          Complex.exp ((Complex.I * lam) * s) * (v₀ + g₀ / (lam + (ω : ℂ) ^ 2)) -
            Complex.exp ((-Complex.I * (ω : ℂ) ^ 2) * s) * (g₀ / (lam + (ω : ℂ) ^ 2)) := by
      ext s
      rw [schrodingerModeSol_eq_exp ω g₀ v₀ s h]
      have hSplit :
          Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * s) *
              Complex.exp (Complex.I * s * (lam + (ω : ℂ) ^ 2)) =
            Complex.exp ((Complex.I * lam) * s) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      calc
        Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * s) *
            (Complex.exp (Complex.I * s * (lam + (ω : ℂ) ^ 2)) * v₀ -
              (1 - Complex.exp (Complex.I * s * (lam + (ω : ℂ) ^ 2))) /
                (lam + (ω : ℂ) ^ 2) * g₀)
          = Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * s) *
              Complex.exp (Complex.I * s * (lam + (ω : ℂ) ^ 2)) *
              (v₀ + g₀ / (lam + (ω : ℂ) ^ 2)) -
            Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * s) * (g₀ / (lam + (ω : ℂ) ^ 2)) := by ring
        _ = Complex.exp ((Complex.I * lam) * s) * (v₀ + g₀ / (lam + (ω : ℂ) ^ 2)) -
            Complex.exp ((-Complex.I * (ω : ℂ) ^ 2) * s) * (g₀ / (lam + (ω : ℂ) ^ 2)) := by
          rw [hSplit]
    rw [hfun]
    have h1 :=
      (hasDerivAt_cexp_const_mul (Complex.I * lam) t).mul_const (v₀ + g₀ / (lam + (ω : ℂ) ^ 2))
    have h2 :=
      (hasDerivAt_cexp_const_mul (-Complex.I * (ω : ℂ) ^ 2) t).mul_const
        (g₀ / (lam + (ω : ℂ) ^ 2))
    convert h1.sub h2 using 1
    field_simp [h]
    ring

/-- Finite spectral superposition $\tilde{u}(t) = \sum_k \tilde{u}_k(t) \Phi_k$ on a complex
module $X$ associated with mode vectors $\Phi_k$, eigenvalues $\lambda_k$, source coefficients
$g_k$, and initial coefficients $v_k$. -/
noncomputable def schrodingerSpectralSol {ι : Type*} [Fintype ι] {X : Type*}
    [AddCommMonoid X] [Module ℂ X] (ω : ℝ) (Φ : ι → X) (lam gCoeff vCoeff : ι → ℂ)
    (t : ℝ) : X :=
  ∑ k, schrodingerModeSol ω (lam k) (gCoeff k) (vCoeff k) t • Φ k

/-- Unfolding formula for `schrodingerSpectralSol`. -/
theorem schrodingerSpectralSol_def {ι : Type*} [Fintype ι] {X : Type*}
    [AddCommMonoid X] [Module ℂ X] (ω : ℝ) (Φ : ι → X) (lam gCoeff vCoeff : ι → ℂ)
    (t : ℝ) :
    schrodingerSpectralSol ω Φ lam gCoeff vCoeff t =
      ∑ k, schrodingerModeSol ω (lam k) (gCoeff k) (vCoeff k) t • Φ k := by
  rfl

/-- Initial-value evaluation of `schrodingerSpectralSol` at $t = 0$. -/
@[simp]
theorem schrodingerSpectralSol_zero {ι : Type*} [Fintype ι] {X : Type*}
    [AddCommMonoid X] [Module ℂ X] (ω : ℝ) (Φ : ι → X) (lam gCoeff vCoeff : ι → ℂ) :
    schrodingerSpectralSol ω Φ lam gCoeff vCoeff 0 = ∑ k, vCoeff k • Φ k := by
  simp [schrodingerSpectralSol]

/-- When each $\Phi_k$ is an eigenvector of $H$ with eigenvalue $\lambda_k$,
`schrodingerSpectralSol` solves the abstract Schrödinger propagation equation
$\partial_t \tilde{v}(t) =
  \mathrm{i} H \tilde{v}(t) + \mathrm{i} e^{-\mathrm{i}\omega^2 t} \sum_k g_k \Phi_k$
on the normed complex vector space $X$. -/
theorem hasDerivAt_schrodingerSpectralSol {ι : Type*} [Fintype ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {H : X →ₗ[ℂ] X} {Φ : ι → X}
    {lam : ι → ℂ} (ω : ℝ) (gCoeff vCoeff : ι → ℂ) (hΦ : ∀ k, H (Φ k) = lam k • Φ k)
    (t : ℝ) :
    HasDerivAt (schrodingerSpectralSol ω Φ lam gCoeff vCoeff)
      (Complex.I • H (schrodingerSpectralSol ω Φ lam gCoeff vCoeff t) +
        (Complex.I * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t)) •
          (∑ k, gCoeff k • Φ k)) t := by
  have hsum :
      HasDerivAt (fun s : ℝ ↦ ∑ k, schrodingerModeSol ω (lam k) (gCoeff k) (vCoeff k) s • Φ k)
        (∑ k,
          (Complex.I * lam k * schrodingerModeSol ω (lam k) (gCoeff k) (vCoeff k) t +
              Complex.I * gCoeff k * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t)) •
            Φ k) t :=
    HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_schrodingerModeSol ω (lam k) (gCoeff k) (vCoeff k) t).smul_const (Φ k)
  have hfun : schrodingerSpectralSol ω Φ lam gCoeff vCoeff =
      fun s : ℝ ↦ ∑ k, schrodingerModeSol ω (lam k) (gCoeff k) (vCoeff k) s • Φ k := by
    ext s
    exact schrodingerSpectralSol_def ω Φ lam gCoeff vCoeff s
  have hval :
      Complex.I • H (schrodingerSpectralSol ω Φ lam gCoeff vCoeff t) +
          (Complex.I * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t)) • (∑ k, gCoeff k • Φ k) =
        ∑ k,
          (Complex.I * lam k * schrodingerModeSol ω (lam k) (gCoeff k) (vCoeff k) t +
              Complex.I * gCoeff k * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t)) •
            Φ k := by
    rw [schrodingerSpectralSol_def, map_sum, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hΦ k, smul_smul, smul_smul, smul_smul, add_smul]
    congr 2 <;> ring
  rwa [hval, hfun]

/-- Finite spectral solution formula for the Helmholtz equation $\omega^2 u + H u = -g$: if
$H \Phi_k = \lambda_k \Phi_k$ with $\lambda_k + \omega^2 \ne 0$ and $g = \sum_k g_k \Phi_k$,
then $u = \sum_k (-g_k / (\lambda_k + \omega^2)) \Phi_k$ satisfies $\omega^2 u + H u = -g$. -/
theorem helmholtz_spectral_solution {ι : Type*} [Fintype ι] {X : Type*}
    [AddCommGroup X] [Module ℂ X] {H : X →ₗ[ℂ] X} {Φ : ι → X} {lam gCoeff : ι → ℂ}
    {g : X} {ω : ℝ} (hlam : ∀ k, lam k + (ω : ℂ) ^ 2 ≠ 0)
    (hΦ : ∀ k, H (Φ k) = lam k • Φ k) (hg : g = ∑ k, gCoeff k • Φ k) :
    (ω : ℂ) ^ 2 • (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) +
      H (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) = -g := by
  rw [hg, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, hΦ k, smul_smul, smul_smul, ← add_smul, ← neg_smul]
  congr 1
  have hk := hlam k
  field_simp [hk]
  ring

/-! ### 2. Complex Banach-space operator variation-of-constants propagation -/

/-- Variation-of-constants operator propagator on a normed complex space $X$:
$\tilde{u}(t) = \exp(\mathrm{i} t \mathcal{H}) v_0 +
  \mathrm{i}\exp(-\mathrm{i}\omega^2 t)
    \int_0^t \exp(\mathrm{i}\omega^2 \tau)\exp(\mathrm{i}\tau\mathcal{H}) g\,\mathrm{d}\tau$. -/
noncomputable def schrodingerOpSol {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (H : X →L[ℂ] X) (ω : ℝ) (g v₀ : X) (t : ℝ) : X :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • H) v₀ +
    (Complex.I * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t)) •
      ∫ τ in (0 : ℝ)..t,
        Complex.exp (Complex.I * (ω : ℂ) ^ 2 * τ) •
          NormedSpace.exp ((Complex.I * (τ : ℂ)) • H) g

/-- Unfolding formula for `schrodingerOpSol`. -/
theorem schrodingerOpSol_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (H : X →L[ℂ] X) (ω : ℝ) (g v₀ : X) (t : ℝ) :
    schrodingerOpSol H ω g v₀ t =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H) v₀ +
        (Complex.I * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t)) •
          ∫ τ in (0 : ℝ)..t,
            Complex.exp (Complex.I * (ω : ℂ) ^ 2 * τ) •
              NormedSpace.exp ((Complex.I * (τ : ℂ)) • H) g := by
  rfl

/-- Initial-value evaluation of `schrodingerOpSol` at $t = 0$. -/
@[simp]
theorem schrodingerOpSol_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (H : X →L[ℂ] X) (ω : ℝ) (g v₀ : X) :
    schrodingerOpSol H ω g v₀ 0 = v₀ := by
  simp [schrodingerOpSol]

/-- Differentiating `schrodingerOpSol` with respect to $t$ verifies the time-scaled Schrödinger
equation $\partial_t \tilde{u}(t) = \mathrm{i}\mathcal{H}\tilde{u}(t) +
  \mathrm{i} e^{-\mathrm{i}\omega^2 t} g$ on any complete normed complex space $X$. -/
theorem hasDerivAt_schrodingerOpSol {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (H : X →L[ℂ] X) (ω : ℝ) (g v₀ : X) (t : ℝ) :
    HasDerivAt (schrodingerOpSol H ω g v₀)
      (Complex.I • H (schrodingerOpSol H ω g v₀ t) +
        (Complex.I * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t)) • g) t := by
  let φ : ℝ → X := fun τ ↦
    Complex.exp (Complex.I * (ω : ℂ) ^ 2 * τ) •
      NormedSpace.exp ((Complex.I * (τ : ℂ)) • H) g
  have hφ_deriv : ∀ τ : ℝ,
      HasDerivAt φ
        ((Complex.I * (ω : ℂ) ^ 2) • φ τ + Complex.I • H (φ τ)) τ := by
    intro τ
    have h1 := hasDerivAt_cexp_const_mul (Complex.I * (ω : ℂ) ^ 2) τ
    have h2 := hasDerivAt_exp_I_smul_apply H g τ
    convert h1.smul h2 using 1
    dsimp [φ]
    rw [map_smul, smul_smul, smul_smul, smul_smul, add_comm]
    congr 2; ring
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hφ_deriv τ).continuousAt
  have hInt_deriv : HasDerivAt (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, φ τ) (φ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 t)
      (hφ_cont.stronglyMeasurableAtFilter _ _) hφ_cont.continuousAt
  let c : ℝ → ℂ := fun s ↦ Complex.I * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * s)
  have hc_deriv :
      HasDerivAt c
        ((ω : ℂ) ^ 2 * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t)) t := by
    have h1 := (hasDerivAt_cexp_const_mul (-Complex.I * (ω : ℂ) ^ 2) t).const_mul Complex.I
    convert h1 using 1
    symm
    calc
      Complex.I * (-Complex.I * (ω : ℂ) ^ 2 * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t))
        = -(Complex.I * Complex.I) * (ω : ℂ) ^ 2 * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t) := by
            ring
      _ = (ω : ℂ) ^ 2 * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t) := by
            rw [Complex.I_mul_I]
            ring
  have hterm1 := hasDerivAt_exp_I_smul_apply H v₀ t
  have hterm2 := hc_deriv.smul hInt_deriv
  have hφ_int : IntervalIntegrable φ volume 0 t := hφ_cont.intervalIntegrable 0 t
  have hHφ_cont : Continuous (fun τ : ℝ ↦ H (φ τ)) := H.continuous.comp hφ_cont
  have hHφ_int : IntervalIntegrable (fun τ : ℝ ↦ H (φ τ)) volume 0 t :=
    hHφ_cont.intervalIntegrable 0 t
  have hftc :
      φ t - φ 0 =
        (Complex.I * (ω : ℂ) ^ 2) • (∫ τ in (0 : ℝ)..t, φ τ) +
          Complex.I • H (∫ τ in (0 : ℝ)..t, φ τ) := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hφ_deriv τ)
      ((hφ_int.smul (Complex.I * (ω : ℂ) ^ 2)).add (hHφ_int.smul Complex.I))
    have hlin :
        (∫ τ in (0 : ℝ)..t, (Complex.I * (ω : ℂ) ^ 2) • φ τ + Complex.I • H (φ τ)) =
          (Complex.I * (ω : ℂ) ^ 2) • (∫ τ in (0 : ℝ)..t, φ τ) +
            Complex.I • H (∫ τ in (0 : ℝ)..t, φ τ) := by
      have hadd := intervalIntegral.integral_add
        (hφ_int.smul (Complex.I * (ω : ℂ) ^ 2)) (hHφ_int.smul Complex.I)
      simpa [intervalIntegral.integral_smul, H.intervalIntegral_comp_comm hφ_int] using hadd
    exact hsub.symm.trans hlin
  have hφ0 : φ 0 = g := by simp [φ]
  have hcφ : c t • φ t = Complex.I • NormedSpace.exp ((Complex.I * (t : ℂ)) • H) g := by
    dsimp [c, φ]
    rw [smul_smul, mul_assoc, ← Complex.exp_add]
    have hz : -Complex.I * (ω : ℂ) ^ 2 * (t : ℂ) + Complex.I * (ω : ℂ) ^ 2 * (t : ℂ) = 0 := by
      ring
    rw [hz, Complex.exp_zero, mul_one]
  have hsum :
      Complex.I • H (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) v₀) +
          (c t • φ t +
            ((ω : ℂ) ^ 2 * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t)) •
              ∫ τ in (0 : ℝ)..t, φ τ) =
        Complex.I • H (schrodingerOpSol H ω g v₀ t) +
          (Complex.I * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t)) • g := by
    have hcomm :
        Complex.I • H (c t • ∫ τ in (0 : ℝ)..t, φ τ) =
          c t • (Complex.I • H (∫ τ in (0 : ℝ)..t, φ τ)) := by
      rw [map_smul, smul_smul, smul_smul, mul_comm]
    have hI_ftc :
        Complex.I • H (∫ τ in (0 : ℝ)..t, φ τ) =
          φ t - g - (Complex.I * (ω : ℂ) ^ 2) • (∫ τ in (0 : ℝ)..t, φ τ) := by
      rw [← hφ0]
      exact eq_sub_of_add_eq' hftc.symm
    have hcoeff :
        (-c t) * (Complex.I * (ω : ℂ) ^ 2) =
          (ω : ℂ) ^ 2 * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t) := by
      dsimp [c]
      calc
        (-(Complex.I * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t))) * (Complex.I * (ω : ℂ) ^ 2)
          = -(Complex.I * Complex.I) * (ω : ℂ) ^ 2 * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t)
            := by
              ring
        _ = (ω : ℂ) ^ 2 * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t) := by
              rw [Complex.I_mul_I]
              ring
    have hrhs :
        Complex.I • H (schrodingerOpSol H ω g v₀ t) +
            (Complex.I * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t)) • g =
          Complex.I • H (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) v₀) +
            (c t • φ t +
              ((ω : ℂ) ^ 2 * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t)) •
                ∫ τ in (0 : ℝ)..t, φ τ) := by
      calc
        Complex.I • H (schrodingerOpSol H ω g v₀ t) +
              (Complex.I * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t)) • g
          = Complex.I • H (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) v₀) +
              c t • (Complex.I • H (∫ τ in (0 : ℝ)..t, φ τ)) + c t • g := by
                rw [schrodingerOpSol_def, map_add, smul_add, hcomm]
        _ = Complex.I • H (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) v₀) +
              (c t • φ t - c t • g -
                (c t * (Complex.I * (ω : ℂ) ^ 2)) • ∫ τ in (0 : ℝ)..t, φ τ) + c t • g := by
              rw [hI_ftc, smul_sub, smul_sub]
              simp only [smul_smul]
        _ = Complex.I • H (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) v₀) +
              (c t • φ t +
                ((-c t) * (Complex.I * (ω : ℂ) ^ 2)) • ∫ τ in (0 : ℝ)..t, φ τ) := by
              rw [neg_mul, neg_smul]
              abel
        _ = Complex.I • H (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) v₀) +
              (c t • φ t +
                ((ω : ℂ) ^ 2 * Complex.exp (-Complex.I * (ω : ℂ) ^ 2 * t)) •
                  ∫ τ in (0 : ℝ)..t, φ τ) := by
              rw [hcoeff]
    exact hrhs.symm
  have hcomb := hterm1.add hterm2
  change HasDerivAt (schrodingerOpSol H ω g v₀) _ t at hcomb
  rwa [hsum] at hcomb

/-- Unscaled time-domain Schrödinger equation (`eq:Sch-form`): for $\omega \ne 0$, setting
$w(t) = \tilde{u}(t / \omega)$ gives
$\mathrm{i}\omega w'(t) + \mathcal{H} w(t) = -e^{-\mathrm{i}\omega t} g$. -/
theorem hasDerivAt_unscaledSchrodingerOpSol {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (H : X →L[ℂ] X) {ω : ℝ} (hω : ω ≠ 0)
    (g v₀ : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ schrodingerOpSol H ω g v₀ (s / ω))
      ((Complex.I * (ω : ℂ))⁻¹ •
        (-H (schrodingerOpSol H ω g v₀ (t / ω)) -
          Complex.exp (-Complex.I * (ω : ℂ) * t) • g)) t := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / ω) ω⁻¹ t := by
    simpa [one_div] using (hasDerivAt_id t).div_const ω
  have hcomp := (hasDerivAt_schrodingerOpSol H ω g v₀ (t / ω)).scomp t hdiv
  change HasDerivAt (fun s : ℝ ↦ schrodingerOpSol H ω g v₀ (s / ω)) _ t at hcomp
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hexp :
      -Complex.I * (ω : ℂ) ^ 2 * ((t / ω : ℝ) : ℂ) = -Complex.I * (ω : ℂ) * (t : ℂ) := by
    push_cast
    field_simp [hωc]
  have hIinv : ((ω⁻¹ : ℝ) : ℂ) * Complex.I = -(Complex.I * (ω : ℂ))⁻¹ := by
    push_cast
    rw [mul_inv, Complex.inv_I]
    ring
  have hsmul : ∀ (r : ℝ) (x : X), r • x = (r : ℂ) • x := fun r x ↦ by
    rw [← algebraMap_smul ℂ r x]
    rfl
  convert hcomp using 1
  symm
  rw [hexp, hsmul, smul_add, smul_smul, smul_smul, ← mul_assoc, hIinv]
  simp only [neg_mul, neg_smul, sub_eq_add_neg, smul_add, smul_neg, smul_smul]

/-- Operator-equation form of `hasDerivAt_unscaledSchrodingerOpSol` (`eq:Sch-form`):
$\mathrm{i}\omega w'(t) + \mathcal{H} w(t) = -e^{-\mathrm{i}\omega t} g$ for
$w(t) = \tilde{u}(t / \omega)$. -/
theorem unscaledSchrodingerOpSol_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (H : X →L[ℂ] X) {ω : ℝ} (hω : ω ≠ 0)
    (g v₀ : X) (t : ℝ) :
    ∃ w' : X,
      HasDerivAt (fun s : ℝ ↦ schrodingerOpSol H ω g v₀ (s / ω)) w' t ∧
      (Complex.I * (ω : ℂ)) • w' + H (schrodingerOpSol H ω g v₀ (t / ω)) =
        -Complex.exp (-Complex.I * (ω : ℂ) * t) • g := by
  refine ⟨_, hasDerivAt_unscaledSchrodingerOpSol H hω g v₀ t, ?_⟩
  have hne : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  simp only [neg_smul, sub_eq_add_neg]
  abel

/-- On any finite eigenvector expansion $v_0 = \sum_k v_k \Phi_k$, $g = \sum_k g_k \Phi_k$ with
$H \Phi_k = \lambda_k \Phi_k$, the Banach-space variation-of-constants propagator
`schrodingerOpSol` agrees identically with the spectral superposition `schrodingerSpectralSol`. -/
theorem schrodingerOpSol_eq_schrodingerSpectralSol {ι : Type*} [Fintype ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (H : X →L[ℂ] X) (ω : ℝ)
    (Φ : ι → X) (lam gCoeff vCoeff : ι → ℂ) {g v₀ : X}
    (hΦ : ∀ k, H (Φ k) = lam k • Φ k) (hg : g = ∑ k, gCoeff k • Φ k)
    (hv₀ : v₀ = ∑ k, vCoeff k • Φ k) (t : ℝ) :
    schrodingerOpSol H ω g v₀ t = schrodingerSpectralSol ω Φ lam gCoeff vCoeff t := by
  rw [schrodingerOpSol_def, schrodingerSpectralSol_def, hv₀, hg, map_sum]
  have hterm1 :
      (∑ k, NormedSpace.exp ((Complex.I * (t : ℂ)) • H) (vCoeff k • Φ k)) =
        ∑ k, (Complex.exp (Complex.I * t * lam k) * vCoeff k) • Φ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, exp_smul_apply_of_eigenvec H (hΦ k), smul_smul, mul_comm (vCoeff k)]
  have hint_congr :
      (fun τ : ℝ ↦
          Complex.exp (Complex.I * (ω : ℂ) ^ 2 * τ) •
            NormedSpace.exp ((Complex.I * (τ : ℂ)) • H) (∑ k, gCoeff k • Φ k)) =
        fun τ : ℝ ↦
          ∑ k,
            (Complex.exp (Complex.I * (ω : ℂ) ^ 2 * τ) *
              Complex.exp (Complex.I * τ * lam k) * gCoeff k) • Φ k := by
    ext τ
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, exp_smul_apply_of_eigenvec H (hΦ k), smul_smul, smul_smul]
    congr 1
    ring
  have hterm_int : ∀ k : ι,
      IntervalIntegrable
        (fun τ : ℝ ↦
          (Complex.exp (Complex.I * (ω : ℂ) ^ 2 * τ) *
            Complex.exp (Complex.I * τ * lam k) * gCoeff k) • Φ k)
        volume 0 t := by
    intro k
    have hcont : Continuous (fun τ : ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) ^ 2 * τ) *
          Complex.exp (Complex.I * τ * lam k) * gCoeff k) :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).mul
        continuous_const
    exact (hcont.smul continuous_const).intervalIntegrable 0 t
  have hint_sum :
      (∫ τ in (0 : ℝ)..t,
          ∑ k,
            (Complex.exp (Complex.I * (ω : ℂ) ^ 2 * τ) *
              Complex.exp (Complex.I * τ * lam k) * gCoeff k) • Φ k) =
        ∑ k,
          (∫ τ in (0 : ℝ)..t,
            Complex.exp (Complex.I * (ω : ℂ) ^ 2 * τ) *
              Complex.exp (Complex.I * τ * lam k) * gCoeff k) • Φ k := by
    rw [intervalIntegral_finset_sum Finset.univ _ 0 t (fun k _ ↦ hterm_int k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact intervalIntegral.integral_smul_const _ _
  rw [hterm1, hint_congr, hint_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [schrodingerModeSol_def, smul_smul, add_smul]

/-! ### 3. Limiting amplitude principle -/

/-- Modal limiting amplitude principle: when $\mathrm{Im}(\lambda) > 0$, the frequency-modulated
trajectory $e^{\mathrm{i}\omega^2 t} \tilde{u}(t)$ converges as $t \to \infty$ to the Helmholtz
modal amplitude $-g_0 / (\lambda + \omega^2)$. -/
theorem tendsto_exp_mul_schrodingerModeSol_atTop (ω : ℝ) {lam : ℂ} (g₀ v₀ : ℂ)
    (hIm : 0 < lam.im) :
    Tendsto (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) *
        schrodingerModeSol ω lam g₀ v₀ t)
      atTop (nhds (-g₀ / (lam + (ω : ℂ) ^ 2))) := by
  have hne : lam + (ω : ℂ) ^ 2 ≠ 0 := shift_ne_zero_of_im_pos hIm
  have hfun :
      (fun t : ℝ ↦
          Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) * schrodingerModeSol ω lam g₀ v₀ t) =
        fun t : ℝ ↦
          Complex.exp (Complex.I * t * (lam + (ω : ℂ) ^ 2)) * v₀ -
            (1 - Complex.exp (Complex.I * t * (lam + (ω : ℂ) ^ 2))) /
              (lam + (ω : ℂ) ^ 2) * g₀ := by
    ext t
    rw [schrodingerModeSol_eq_exp ω g₀ v₀ t hne, ← mul_assoc, ← Complex.exp_add]
    have hz : Complex.I * (ω : ℂ) ^ 2 * (t : ℂ) + -Complex.I * (ω : ℂ) ^ 2 * (t : ℂ) = 0 := by
      ring
    rw [hz, Complex.exp_zero, one_mul]
  rw [hfun]
  have hExpZero :
      Tendsto (fun t : ℝ ↦ Complex.exp (Complex.I * t * (lam + (ω : ℂ) ^ 2)))
        atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_cexp_I_mul_shift]
    exact Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hIm) tendsto_id)
  have hOne : Tendsto (fun _ : ℝ ↦ (1 : ℂ)) atTop (nhds 1) := tendsto_const_nhds
  have hlim :=
    (hExpZero.mul_const v₀).sub
      (((hOne.sub hExpZero).div_const (lam + (ω : ℂ) ^ 2)).mul_const g₀)
  convert hlim using 2
  ring

/-- Spectral limiting amplitude principle on $X$: when every eigenmode satisfies
$\mathrm{Im}(\lambda_k) > 0$, $e^{\mathrm{i}\omega^2 t} \tilde{u}(t)$ converges as $t \to \infty$
to $u = \sum_k (-g_k / (\lambda_k + \omega^2)) \Phi_k$, which solves $\omega^2 u + H u = -g$. -/
theorem tendsto_exp_smul_schrodingerSpectralSol_atTop {ι : Type*} [Fintype ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {H : X →ₗ[ℂ] X} {Φ : ι → X}
    {lam gCoeff vCoeff : ι → ℂ} {g : X} {ω : ℝ} (hIm : ∀ k, 0 < (lam k).im)
    (hΦ : ∀ k, H (Φ k) = lam k • Φ k) (hg : g = ∑ k, gCoeff k • Φ k) :
    Tendsto (fun t : ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) •
          schrodingerSpectralSol ω Φ lam gCoeff vCoeff t)
      atTop (nhds (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k)) ∧
      (ω : ℂ) ^ 2 • (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) +
        H (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) = -g := by
  refine ⟨?_, helmholtz_spectral_solution (fun k ↦ shift_ne_zero_of_im_pos (hIm k)) hΦ hg⟩
  have hfun :
      (fun t : ℝ ↦
          Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) •
            schrodingerSpectralSol ω Φ lam gCoeff vCoeff t) =
        fun t : ℝ ↦
          ∑ k,
            (Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) *
                schrodingerModeSol ω (lam k) (gCoeff k) (vCoeff k) t) •
              Φ k := by
    ext t
    simp [schrodingerSpectralSol_def, Finset.smul_sum, smul_smul]
  rw [hfun]
  exact tendsto_finset_sum_nhds fun k _ ↦
    (tendsto_exp_mul_schrodingerModeSol_atTop ω (gCoeff k) (vCoeff k) (hIm k)).smul_const (Φ k)

/-- Operator limiting amplitude principle on a complete normed complex space $X$: when
$g = \sum_k g_k \Phi_k$, $v_0 = \sum_k v_k \Phi_k$, $H \Phi_k = \lambda_k \Phi_k$, and
$\mathrm{Im}(\lambda_k) > 0$, $e^{\mathrm{i}\omega^2 t} \tilde{u}(t)$ converges as $t \to \infty$
to the Helmholtz solution $u = \sum_k (-g_k / (\lambda_k + \omega^2)) \Phi_k$. -/
theorem tendsto_exp_smul_schrodingerOpSol_atTop {ι : Type*} [Fintype ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {H : X →L[ℂ] X}
    {Φ : ι → X} {lam gCoeff vCoeff : ι → ℂ} {g v₀ : X} {ω : ℝ}
    (hIm : ∀ k, 0 < (lam k).im) (hΦ : ∀ k, H (Φ k) = lam k • Φ k)
    (hg : g = ∑ k, gCoeff k • Φ k) (hv₀ : v₀ = ∑ k, vCoeff k • Φ k) :
    Tendsto (fun t : ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) • schrodingerOpSol H ω g v₀ t)
      atTop (nhds (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k)) ∧
      (ω : ℂ) ^ 2 • (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) +
        H (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) = -g := by
  simp_rw [schrodingerOpSol_eq_schrodingerSpectralSol H ω Φ lam gCoeff vCoeff hΦ hg hv₀]
  exact tendsto_exp_smul_schrodingerSpectralSol_atTop (H := H.toLinearMap) hIm hΦ hg

/-! ### 4. First time-domain solver $\mathcal{S}_{T,g}$ (`thm:fixed-point-ver-1`) -/

/-- Single-mode time-domain propagation step
$(\mathcal{S}_{T,g} v)_k = \exp(\mathrm{i}\omega^2 T)\,\tilde{v}_k(T)$. -/
noncomputable def schrodingerStepMode (ω T : ℝ) (lam g₀ v : ℂ) : ℂ :=
  Complex.exp (Complex.I * (ω : ℂ) ^ 2 * T) * schrodingerModeSol ω lam g₀ v T

/-- Unfolding formula for `schrodingerStepMode`. -/
theorem schrodingerStepMode_def (ω T : ℝ) (lam g₀ v : ℂ) :
    schrodingerStepMode ω T lam g₀ v =
      Complex.exp (Complex.I * (ω : ℂ) ^ 2 * T) * schrodingerModeSol ω lam g₀ v T := by
  rfl

/-- At zero horizon $T = 0$, `schrodingerStepMode` acts as the identity on $v$. -/
@[simp]
theorem schrodingerStepMode_zero_horizon (ω : ℝ) (lam g₀ v : ℂ) :
    schrodingerStepMode ω 0 lam g₀ v = v := by
  simp [schrodingerStepMode]

/-- Coordinatewise spectral operator $\mathcal{S}_{T,g}$ acting on modal coefficient vectors. -/
noncomputable def schrodingerStep {ι : Type*} (ω T : ℝ) (lam gCoeff vCoeff : ι → ℂ)
    (k : ι) : ℂ :=
  schrodingerStepMode ω T (lam k) (gCoeff k) (vCoeff k)

/-- Unfolding formula for `schrodingerStep`. -/
theorem schrodingerStep_def {ι : Type*} (ω T : ℝ) (lam gCoeff vCoeff : ι → ℂ) (k : ι) :
    schrodingerStep ω T lam gCoeff vCoeff k =
      schrodingerStepMode ω T (lam k) (gCoeff k) (vCoeff k) := by
  rfl

private lemma exp_mul_schrodingerModeSol_sub (ω t : ℝ) (lam g₀ v' v'' : ℂ) :
    Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) * schrodingerModeSol ω lam g₀ v' t -
        Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) * schrodingerModeSol ω lam g₀ v'' t =
      Complex.exp (Complex.I * t * (lam + (ω : ℂ) ^ 2)) * (v' - v'') := by
  rw [schrodingerModeSol_def, schrodingerModeSol_def]
  have hprod :
      Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) * Complex.exp (Complex.I * t * lam) =
        Complex.exp (Complex.I * t * (lam + (ω : ℂ) ^ 2)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [← hprod]
  ring

private lemma exp_mul_schrodingerModeSol_fixedPoint (ω t : ℝ) {lam : ℂ} (g₀ : ℂ)
    (hlam : lam + (ω : ℂ) ^ 2 ≠ 0) :
    Complex.exp (Complex.I * (ω : ℂ) ^ 2 * t) *
        schrodingerModeSol ω lam g₀ (-g₀ / (lam + (ω : ℂ) ^ 2)) t =
      -g₀ / (lam + (ω : ℂ) ^ 2) := by
  rw [schrodingerModeSol_eq_exp ω g₀ _ t hlam, ← mul_assoc, ← Complex.exp_add]
  have hz :
      Complex.I * (ω : ℂ) ^ 2 * (t : ℂ) + -Complex.I * (ω : ℂ) ^ 2 * (t : ℂ) = 0 := by
    ring
  rw [hz, Complex.exp_zero, one_mul]
  field_simp [hlam]
  ring

/-- Exact modal Lipschitz identity for `schrodingerStepMode`:
$\|(\mathcal{S}_{T,g} v') - (\mathcal{S}_{T,g} v'')\| =
  \exp(-\mathrm{Im}(\lambda) T)\|v' - v''\|$. -/
theorem norm_schrodingerStepMode_sub (ω T : ℝ) (lam g₀ v' v'' : ℂ) :
    ‖schrodingerStepMode ω T lam g₀ v' - schrodingerStepMode ω T lam g₀ v''‖ =
      Real.exp (-lam.im * T) * ‖v' - v''‖ := by
  rw [schrodingerStepMode_def, schrodingerStepMode_def, exp_mul_schrodingerModeSol_sub,
    norm_mul, norm_cexp_I_mul_shift]

/-- Uniform modal contraction bound for `schrodingerStepMode` when $T \ge 0$ and
$\mathrm{Im}(\lambda) \ge \lambda^*$. -/
theorem norm_schrodingerStepMode_sub_le {ω T lamStar : ℝ} {lam : ℂ} (g₀ v' v'' : ℂ)
    (hT : 0 ≤ T) (hIm : lamStar ≤ lam.im) :
    ‖schrodingerStepMode ω T lam g₀ v' - schrodingerStepMode ω T lam g₀ v''‖ ≤
      Real.exp (-lamStar * T) * ‖v' - v''‖ := by
  rw [norm_schrodingerStepMode_sub]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hIm) hT

/-- Fixed-point characterization for `schrodingerStepMode`: when $T > 0$ and
$\mathrm{Im}(\lambda) > 0$, $v$ is a fixed point if and only if
$v = -g_0 / (\lambda + \omega^2)$. -/
theorem schrodingerStepMode_eq_self_iff {ω T : ℝ} {lam : ℂ} (g₀ v : ℂ)
    (hT : 0 < T) (hIm : 0 < lam.im) :
    schrodingerStepMode ω T lam g₀ v = v ↔ v = -g₀ / (lam + (ω : ℂ) ^ 2) := by
  have hlam : lam + (ω : ℂ) ^ 2 ≠ 0 := shift_ne_zero_of_im_pos hIm
  have hFix :
      schrodingerStepMode ω T lam g₀ (-g₀ / (lam + (ω : ℂ) ^ 2)) =
        -g₀ / (lam + (ω : ℂ) ^ 2) :=
    exp_mul_schrodingerModeSol_fixedPoint ω T g₀ hlam
  constructor
  · intro hv
    have hnorm :
        ‖v - (-g₀ / (lam + (ω : ℂ) ^ 2))‖ ≤
          Real.exp (-lam.im * T) * ‖v - (-g₀ / (lam + (ω : ℂ) ^ 2))‖ := by
      have hsub := norm_schrodingerStepMode_sub ω T lam g₀ v (-g₀ / (lam + (ω : ℂ) ^ 2))
      rw [hv, hFix] at hsub
      exact hsub.le
    have hexp_lt : Real.exp (-lam.im * T) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hIm) hT)
    have hzero : ‖v - (-g₀ / (lam + (ω : ℂ) ^ 2))‖ = 0 := by
      nlinarith [norm_nonneg (v - (-g₀ / (lam + (ω : ℂ) ^ 2)))]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · rintro rfl
    exact hFix

private lemma schrodingerStep_iterate_apply {ι : Type*} (ω T : ℝ) (lam gCoeff v₀ : ι → ℂ)
    (n : ℕ) (k : ι) :
    ((schrodingerStep ω T lam gCoeff)^[n] v₀) k =
      (schrodingerStepMode ω T (lam k) (gCoeff k))^[n] (v₀ k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', schrodingerStep_def, ih]

/-- Convergence of the first time-domain solver $\mathcal{S}_{T,g}$: when $T > 0$,
$\lambda^* > 0$, $\mathrm{Im}(\lambda_k) \ge \lambda^*$ for all $k$, $H \Phi_k = \lambda_k \Phi_k$,
and $g = \sum_k g_k \Phi_k$, the fixed-point iteration starting from $0$ converges to
$u = \sum_k (-g_k / (\lambda_k + \omega^2)) \Phi_k$, whose modal coefficient vector is a fixed
point of `schrodingerStep` and which solves the Helmholtz equation $\omega^2 u + H u = -g$. -/
theorem schrodingerStep_fixedPoint_convergence {ι : Type*} [Fintype ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {H : X →ₗ[ℂ] X} {Φ : ι → X}
    {lam gCoeff : ι → ℂ} {g : X} {ω T lamStar : ℝ} (hT : 0 < T) (hlamStar : 0 < lamStar)
    (hIm : ∀ k, lamStar ≤ (lam k).im) (hΦ : ∀ k, H (Φ k) = lam k • Φ k)
    (hg : g = ∑ k, gCoeff k • Φ k) :
    Tendsto (fun n : ℕ ↦ ∑ k, ((schrodingerStep ω T lam gCoeff)^[n] 0 k) • Φ k)
        atTop (nhds (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k)) ∧
      schrodingerStep ω T lam gCoeff (fun k ↦ -gCoeff k / (lam k + (ω : ℂ) ^ 2)) =
        (fun k ↦ -gCoeff k / (lam k + (ω : ℂ) ^ 2)) ∧
      (ω : ℂ) ^ 2 • (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) +
        H (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) = -g := by
  have hImPos : ∀ k, 0 < (lam k).im := fun k ↦ lt_of_lt_of_le hlamStar (hIm k)
  have hFixMode : ∀ k,
      schrodingerStepMode ω T (lam k) (gCoeff k) (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) =
        -gCoeff k / (lam k + (ω : ℂ) ^ 2) := fun k ↦
    (schrodingerStepMode_eq_self_iff (gCoeff k) _ hT (hImPos k)).mpr rfl
  have hr_lt : Real.exp (-lamStar * T) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hlamStar) hT)
  refine ⟨?_, ?_, helmholtz_spectral_solution (fun k ↦ shift_ne_zero_of_im_pos (hImPos k)) hΦ hg⟩
  · refine tendsto_finset_sum_nhds fun k _ ↦ ?_
    simp_rw [schrodingerStep_iterate_apply]
    exact (tendsto_iterate_of_contraction (hFixMode k) hr_lt
      (fun v' v'' ↦ norm_schrodingerStepMode_sub_le (gCoeff k) v' v'' hT.le (hIm k))
      0).smul_const (Φ k)
  · ext k
    exact hFixMode k

/-- Specialization of `schrodingerStep_fixedPoint_convergence` with $\lambda^* = \min_k
\mathrm{Im}(\lambda_k) > 0$ over a nonempty finite index set. -/
theorem schrodingerStep_fixedPoint_convergence_of_inf_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {H : X →ₗ[ℂ] X} {Φ : ι → X}
    {lam gCoeff : ι → ℂ} {g : X} {ω T : ℝ} (hT : 0 < T)
    (hInf : 0 < Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (lam k).im))
    (hΦ : ∀ k, H (Φ k) = lam k • Φ k) (hg : g = ∑ k, gCoeff k • Φ k) :
    Tendsto (fun n : ℕ ↦ ∑ k, ((schrodingerStep ω T lam gCoeff)^[n] 0 k) • Φ k)
        atTop (nhds (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k)) ∧
      schrodingerStep ω T lam gCoeff (fun k ↦ -gCoeff k / (lam k + (ω : ℂ) ^ 2)) =
        (fun k ↦ -gCoeff k / (lam k + (ω : ℂ) ^ 2)) ∧
      (ω : ℂ) ^ 2 • (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) +
        H (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) = -g :=
  schrodingerStep_fixedPoint_convergence hT hInf
    (fun k ↦ Finset.inf'_le (fun j ↦ (lam j).im) (Finset.mem_univ k)) hΦ hg

/-- Banach-space time-domain solver operator
$\mathcal{S}_{T,g} v = \exp(\mathrm{i}\omega^2 T)\,\tilde{v}(T)$ defined directly via
`schrodingerOpSol`. -/
noncomputable def schrodingerOpStep {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (H : X →L[ℂ] X) (ω T : ℝ) (g v : X) : X :=
  Complex.exp (Complex.I * (ω : ℂ) ^ 2 * T) • schrodingerOpSol H ω g v T

/-- Unfolding formula for `schrodingerOpStep`. -/
theorem schrodingerOpStep_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (H : X →L[ℂ] X) (ω T : ℝ) (g v : X) :
    schrodingerOpStep H ω T g v =
      Complex.exp (Complex.I * (ω : ℂ) ^ 2 * T) • schrodingerOpSol H ω g v T := by
  rfl

/-- At zero horizon $T = 0$, `schrodingerOpStep` acts as the identity on $v$. -/
@[simp]
theorem schrodingerOpStep_zero_horizon {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (H : X →L[ℂ] X) (ω : ℝ) (g v : X) :
    schrodingerOpStep H ω 0 g v = v := by
  simp [schrodingerOpStep]

/-- Spectral action of `schrodingerOpStep` on finite eigenvector expansions. -/
theorem schrodingerOpStep_eq_spectral {ι : Type*} [Fintype ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (H : X →L[ℂ] X)
    (ω T : ℝ) (Φ : ι → X) (lam gCoeff vCoeff : ι → ℂ) {g v : X}
    (hΦ : ∀ k, H (Φ k) = lam k • Φ k) (hg : g = ∑ k, gCoeff k • Φ k)
    (hv : v = ∑ k, vCoeff k • Φ k) :
    schrodingerOpStep H ω T g v =
      ∑ k, schrodingerStep ω T lam gCoeff vCoeff k • Φ k := by
  rw [schrodingerOpStep_def,
    schrodingerOpSol_eq_schrodingerSpectralSol H ω Φ lam gCoeff vCoeff hΦ hg hv,
    schrodingerSpectralSol_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [schrodingerStep_def, schrodingerStepMode_def, smul_smul]

/-- Iterated spectral action of `(schrodingerOpStep H ω T g)^[n]` on finite eigenvector
expansions. -/
theorem schrodingerOpStep_iterate_eq_spectral {ι : Type*} [Fintype ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (H : X →L[ℂ] X)
    (ω T : ℝ) (Φ : ι → X) (lam gCoeff vCoeff : ι → ℂ) {g v₀ : X}
    (hΦ : ∀ k, H (Φ k) = lam k • Φ k) (hg : g = ∑ k, gCoeff k • Φ k)
    (hv₀ : v₀ = ∑ k, vCoeff k • Φ k) (n : ℕ) :
    (schrodingerOpStep H ω T g)^[n] v₀ =
      ∑ k, ((schrodingerStep ω T lam gCoeff)^[n] vCoeff k) • Φ k := by
  induction n with
  | zero => simpa using hv₀
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact schrodingerOpStep_eq_spectral H ω T Φ lam gCoeff _ hΦ hg rfl

/-- Operator-level fixed-point convergence of $\mathcal{S}_{T,g}$ (`thm:fixed-point-ver-1`):
when $T > 0$, $\lambda^* > 0$, $\mathrm{Im}(\lambda_k) \ge \lambda^*$,
$H \Phi_k = \lambda_k \Phi_k$, and $g = \sum_k g_k \Phi_k$, the Banach-space iterates
`(schrodingerOpStep H ω T g)^[n] 0` converge to $u = \sum_k (-g_k / (\lambda_k + \omega^2)) \Phi_k$,
which is a fixed point of `schrodingerOpStep H ω T g` and solves $\omega^2 u + H u = -g$. -/
theorem schrodingerOpStep_fixedPoint_convergence {ι : Type*} [Fintype ι] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {H : X →L[ℂ] X}
    {Φ : ι → X} {lam gCoeff : ι → ℂ} {g : X} {ω T lamStar : ℝ} (hT : 0 < T)
    (hlamStar : 0 < lamStar) (hIm : ∀ k, lamStar ≤ (lam k).im)
    (hΦ : ∀ k, H (Φ k) = lam k • Φ k) (hg : g = ∑ k, gCoeff k • Φ k) :
    Tendsto (fun n : ℕ ↦ (schrodingerOpStep H ω T g)^[n] 0)
        atTop (nhds (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k)) ∧
      schrodingerOpStep H ω T g (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) =
        ∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k ∧
      (ω : ℂ) ^ 2 • (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) +
        H (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) = -g := by
  have h0 : (0 : X) = ∑ k, (0 : ℂ) • Φ k := by simp
  have hspec :=
    @schrodingerStep_fixedPoint_convergence _ _ _ _ _ H.toLinearMap Φ lam gCoeff g ω T lamStar
      hT hlamStar hIm hΦ hg
  refine ⟨?_, ?_, hspec.2.2⟩
  · have hiter :
        (fun n : ℕ ↦ (schrodingerOpStep H ω T g)^[n] 0) =
          fun n : ℕ ↦ ∑ k, ((schrodingerStep ω T lam gCoeff)^[n] 0 k) • Φ k := by
      ext n
      exact schrodingerOpStep_iterate_eq_spectral H ω T Φ lam gCoeff 0 hΦ hg h0 n
    rw [hiter]
    exact hspec.1
  · rw [schrodingerOpStep_eq_spectral H ω T Φ lam gCoeff
      (fun k ↦ -gCoeff k / (lam k + (ω : ℂ) ^ 2)) hΦ hg rfl]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [congr_fun hspec.2.1 k]

/-- Specialization of `schrodingerOpStep_fixedPoint_convergence` with $\lambda^* = \min_k
\mathrm{Im}(\lambda_k) > 0$ over a nonempty finite index set. -/
theorem schrodingerOpStep_fixedPoint_convergence_of_inf_pos {ι : Type*} [Fintype ι]
    [Nonempty ι] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {H : X →L[ℂ] X} {Φ : ι → X} {lam gCoeff : ι → ℂ} {g : X} {ω T : ℝ} (hT : 0 < T)
    (hInf : 0 < Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (lam k).im))
    (hΦ : ∀ k, H (Φ k) = lam k • Φ k) (hg : g = ∑ k, gCoeff k • Φ k) :
    Tendsto (fun n : ℕ ↦ (schrodingerOpStep H ω T g)^[n] 0)
        atTop (nhds (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k)) ∧
      schrodingerOpStep H ω T g (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) =
        ∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k ∧
      (ω : ℂ) ^ 2 • (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) +
        H (∑ k, (-gCoeff k / (lam k + (ω : ℂ) ^ 2)) • Φ k) = -g :=
  schrodingerOpStep_fixedPoint_convergence hT hInf
    (fun k ↦ Finset.inf'_le (fun j ↦ (lam j).im) (Finset.mem_univ k)) hΦ hg

end Papers.arxiv_2506_03617
