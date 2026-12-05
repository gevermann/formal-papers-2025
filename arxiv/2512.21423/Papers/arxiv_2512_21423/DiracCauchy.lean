module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabir Narayanan, Abigail Perryman, A. Shadi
   Tahvildar-Zadeh, "Asymptotic Momentum of Dirac Particles in One Space Dimension",
   arXiv:2512.21423 (v2), https://arxiv.org/abs/2512.21423v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2512_21423.Defs

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Classical Dirac Cauchy Theory, Light-Cone Energy, and Exact Bessel Solutions

Classical Cauchy theory, macroscopic rescaling, backward light-cone energy estimates, and exact
Bessel integral solutions for `arXiv:2512.21423v2` (§2 `\label{eq:DirEl}`–`\label{eq:guiding}`,
§2.4 `\label{init}`/`\label{thm:main}`, §3 `\label{eq:DirElnat}`–`\label{sol:psiminus}`) under
standard Lean axioms:
1. Equivalence of `IsDiracSolution`, `IsMacroDiracSolution`, and null-derivative component forms,
   plus $L^2$ norm, PDE, and guiding-ODE covariance under `macroRescaleWave`.
2. Subluminal current/velocity bounds, continuity equation `dirac_continuity_eq`, backward
   light-cone energy derivative `hasDerivAt_coneEnergy`, finite propagation speed
   `dirac_finite_propagation_speed`, and global Cauchy uniqueness `dirac_cauchy_unique`.
3. Smooth reduced-Bessel propagator `diracBesselSmooth`, forward-cone agreement
   `diracBesselSol_eq_diracBesselSmooth`, classical PDE solution
   `isMacroDiracSolution_diracBesselSmooth`, initial-data regularity (`contDiff_gaussianAmp`,
   `contDiff_gaussianComplexPacket`, `contDiff_psiComplexInit`, `contDiff_psiSingleInit`), and
   single-component evaluations `diracBesselSol_psiSingleInit_zero` and
   `diracBesselSol_psiSingleInit_one`.
-/

public noncomputable section

namespace Papers.arxiv_2512_21423

open Complex Filter MeasureTheory Real Set
open scoped ContDiff Interval Matrix Real Topology

/-! ### 1. Dirac Equation Forms and Macroscopic Rescaling -/

lemma isDiracSolution_def (hbar m : ℝ) (ψ : ℝ → ℝ → Fin 2 → ℂ) :
    IsDiracSolution hbar m ψ ↔ ContDiff ℝ 1 (Function.uncurry ψ) ∧ ∀ t s : ℝ,
      (-I * (hbar : ℂ)) • (gamma0.mulVec (fun i ↦ deriv (fun t' ↦ ψ t' s i) t) +
        gamma1.mulVec (fun i ↦ deriv (fun s' ↦ ψ t s' i) s)) + (m : ℂ) • ψ t s = 0 := Iff.rfl

lemma isMacroDiracSolution_def (w : ℝ) (ψ : ℝ → ℝ → Fin 2 → ℂ) :
    IsMacroDiracSolution w ψ ↔ ContDiff ℝ 1 (Function.uncurry ψ) ∧ ∀ t s : ℝ,
      I • (fun i ↦ deriv (fun t' ↦ ψ t' s i) t) = (-I) • alphaMat.mulVec
        (fun i ↦ deriv (fun s' ↦ ψ t s' i) s) + (w : ℂ) • betaMat.mulVec (ψ t s) := Iff.rfl

@[simp, grind =] lemma macroRescaleWave_apply (L : ℝ) (ψ : ℝ → ℝ → Fin 2 → ℂ) (t' s' : ℝ)
    (i : Fin 2) : macroRescaleWave L ψ t' s' i = (Real.sqrt L : ℂ) * ψ (L * t') (L * s') i := rfl

private lemma mulVec_diracMats (u : Fin 2 → ℂ) : gamma0.mulVec u 0 = u 1 ∧ gamma0.mulVec u 1 = u 0 ∧
    gamma1.mulVec u 0 = -u 1 ∧ gamma1.mulVec u 1 = u 0 ∧ alphaMat.mulVec u 0 = u 0 ∧
    alphaMat.mulVec u 1 = -u 1 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mul_I_eq_iff (a b : ℂ) : I * a = b ↔ a = -I * b :=
  ⟨fun h ↦ by rw [← h, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul],
   fun h ↦ by rw [h, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]⟩

/-- Componentwise null-derivative characterization of `IsMacroDiracSolution`. -/
theorem isMacroDiracSolution_iff_components (w : ℝ) (ψ : ℝ → ℝ → Fin 2 → ℂ) :
    IsMacroDiracSolution w ψ ↔ ContDiff ℝ 1 (Function.uncurry ψ) ∧ ∀ t s : ℝ,
      deriv (fun t' ↦ ψ t' s 0) t + deriv (fun s' ↦ ψ t s' 0) s = -I * (w : ℂ) * ψ t s 1 ∧
        deriv (fun t' ↦ ψ t' s 1) t - deriv (fun s' ↦ ψ t s' 1) s = -I * (w : ℂ) * ψ t s 0 := by
  rw [isMacroDiracSolution_def]; refine and_congr_right' (forall₂_congr fun t s ↦ ?_)
  have hm := mulVec_diracMats (fun i ↦ deriv (ψ t · i) s); have hb := mulVec_diracMats (ψ t s)
  rw [funext_iff, Fin.forall_fin_two]; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    betaMat_eq_gamma0, hm.2.2.2.2.1, hm.2.2.2.2.2, hb.1, hb.2.1, mul_I_eq_iff]
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0 + Complex.I_mul_I * deriv (ψ t · 0) s,
      by linear_combination h1 - Complex.I_mul_I * deriv (ψ t · 1) s⟩,
    fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0 - Complex.I_mul_I * deriv (ψ t · 0) s,
      by linear_combination h1 + Complex.I_mul_I * deriv (ψ t · 1) s⟩⟩

lemma IsMacroDiracSolution.contDiff {w : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) : ContDiff ℝ 1 (Function.uncurry ψ) :=
  (isMacroDiracSolution_iff_components w ψ |>.mp hψ).1

lemma IsMacroDiracSolution.deriv_zero {w : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) (t s : ℝ) :
    deriv (fun t' ↦ ψ t' s 0) t + deriv (fun s' ↦ ψ t s' 0) s = -I * (w : ℂ) * ψ t s 1 :=
  ((isMacroDiracSolution_iff_components w ψ |>.mp hψ).2 t s).1

lemma IsMacroDiracSolution.deriv_one {w : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) (t s : ℝ) :
    deriv (fun t' ↦ ψ t' s 1) t - deriv (fun s' ↦ ψ t s' 1) s = -I * (w : ℂ) * ψ t s 0 :=
  ((isMacroDiracSolution_iff_components w ψ |>.mp hψ).2 t s).2

lemma contDiff_slice_time {ψ : ℝ → ℝ → Fin 2 → ℂ} (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (s : ℝ) (i : Fin 2) : ContDiff ℝ 1 (fun t' ↦ ψ t' s i) :=
  (contDiff_pi.mp hψ i).comp (contDiff_id.prodMk contDiff_const)

lemma contDiff_slice_space {ψ : ℝ → ℝ → Fin 2 → ℂ} (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (t : ℝ) (i : Fin 2) : ContDiff ℝ 1 (fun s' ↦ ψ t s' i) :=
  (contDiff_pi.mp hψ i).comp (contDiff_const.prodMk contDiff_id)

/-- Difference of two solutions of `IsMacroDiracSolution w` is again a solution. -/
theorem IsMacroDiracSolution.sub {w : ℝ} {ψ₁ ψ₂ : ℝ → ℝ → Fin 2 → ℂ}
    (h₁ : IsMacroDiracSolution w ψ₁) (h₂ : IsMacroDiracSolution w ψ₂) :
    IsMacroDiracSolution w (ψ₁ - ψ₂) := by
  rw [isMacroDiracSolution_iff_components]; refine ⟨h₁.contDiff.sub h₂.contDiff, fun t s ↦ ?_⟩
  have ht (i : Fin 2) : deriv (fun t' ↦ ψ₁ t' s i - ψ₂ t' s i) t =
      deriv (ψ₁ · s i) t - deriv (ψ₂ · s i) t :=
    (((contDiff_slice_time h₁.contDiff s i).differentiable one_ne_zero t).hasDerivAt.sub
      ((contDiff_slice_time h₂.contDiff s i).differentiable one_ne_zero t).hasDerivAt).deriv
  have hs (i : Fin 2) : deriv (fun s' ↦ ψ₁ t s' i - ψ₂ t s' i) s =
      deriv (ψ₁ t · i) s - deriv (ψ₂ t · i) s :=
    (((contDiff_slice_space h₁.contDiff t i).differentiable one_ne_zero s).hasDerivAt.sub
      ((contDiff_slice_space h₂.contDiff t i).differentiable one_ne_zero s).hasDerivAt).deriv
  simp only [Pi.sub_apply, ht 0, hs 0, ht 1, hs 1]
  exact ⟨by linear_combination h₁.deriv_zero t s - h₂.deriv_zero t s,
    by linear_combination h₁.deriv_one t s - h₂.deriv_one t s⟩

/-- Equivalence of `IsDiracSolution hbar m` ($\hbar \ne 0$) and `IsMacroDiracSolution`. -/
theorem isDiracSolution_iff_isMacroDiracSolution {hbar : ℝ} (hhbar : hbar ≠ 0) (m : ℝ)
    (ψ : ℝ → ℝ → Fin 2 → ℂ) : IsDiracSolution hbar m ψ ↔ IsMacroDiracSolution (m / hbar) ψ := by
  have hiff {h : ℂ} (hh : h ≠ 0) (a b c : ℂ) : (-I * h) * a + c * b = 0 ↔ a = -I * (c / h) * b :=
    ⟨fun heq ↦ mul_right_cancel₀ hh (by
      rw [show -I * (c / h) * b * h = -I * (c / h * h) * b by ring, div_mul_cancel₀ c hh]
      linear_combination I * heq + Complex.I_mul_I * a * h),
     fun heq ↦ by rw [heq, show (-I * h) * (-I * (c / h) * b) = I * I * (c / h * h) * b by ring,
        div_mul_cancel₀ c hh, Complex.I_mul_I]; ring⟩
  rw [isDiracSolution_def, isMacroDiracSolution_iff_components]
  refine and_congr_right' (forall₂_congr fun t s ↦ ?_); rw [funext_iff, Fin.forall_fin_two]
  have hm0 := mulVec_diracMats (fun i ↦ deriv (ψ · s i) t)
  have hm1 := mulVec_diracMats (fun i ↦ deriv (ψ t · i) s)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hm0.1, hm0.2.1, hm1.2.2.1,
    hm1.2.2.2.1, ← sub_eq_add_neg, Complex.ofReal_div, hiff (Complex.ofReal_ne_zero.mpr hhbar)]
  exact and_comm

/-- Pointwise scaling of `diracDensity` under `macroRescaleWave`. -/
theorem diracDensity_macroRescaleWave {L : ℝ} (hL : 0 ≤ L) (ψ : ℝ → ℝ → Fin 2 → ℂ) (t' s' : ℝ) :
    diracDensity (macroRescaleWave L ψ t' s') = L * diracDensity (ψ (L * t') (L * s')) := by
  simp only [diracDensity_def, macroRescaleWave_apply, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L), mul_pow, Real.sq_sqrt hL]; ring

/-- Preservation of spatial $L^2$ probability mass under macroscopic rescaling ($L > 0$). -/
theorem integral_diracDensity_macroRescaleWave {L : ℝ} (hL : 0 < L) (ψ : ℝ → ℝ → Fin 2 → ℂ)
    (t' : ℝ) : (∫ s' : ℝ, diracDensity (macroRescaleWave L ψ t' s')) =
      ∫ s : ℝ, diracDensity (ψ (L * t') s) := by
  simp_rw [diracDensity_macroRescaleWave hL.le, MeasureTheory.integral_const_mul,
    Measure.integral_comp_mul_left (fun s ↦ diracDensity (ψ (L * t') s)) L,
    abs_inv, abs_of_pos hL, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

/-- Scale invariance of `bohmVelocity` under macroscopic rescaling ($L > 0$). -/
theorem bohmVelocity_macroRescaleWave {L : ℝ} (hL : 0 < L) (ψ : ℝ → ℝ → Fin 2 → ℂ) (t' s' : ℝ) :
    bohmVelocity (macroRescaleWave L ψ t' s') = bohmVelocity (ψ (L * t') (L * s')) := by
  simp only [bohmVelocity_def, macroRescaleWave_apply, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L), mul_pow, Real.sq_sqrt hL.le]
  field_simp [hL.ne']

/-- Macroscopic rescaling maps `IsMacroDiracSolution w₀` to `IsMacroDiracSolution (L * w₀)`. -/
theorem isMacroDiracSolution_macroRescaleWave (L : ℝ) {w₀ : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w₀ ψ) : IsMacroDiracSolution (L * w₀) (macroRescaleWave L ψ) := by
  rw [isMacroDiracSolution_iff_components]; refine ⟨contDiff_pi.mpr fun i ↦ contDiff_const.mul
    ((contDiff_pi.mp hψ.contDiff i).comp ((contDiff_const.mul contDiff_fst).prodMk
      (contDiff_const.mul contDiff_snd))), fun t' s' ↦ ?_⟩
  have hlin (x : ℝ) : HasDerivAt (fun y : ℝ ↦ L * y) L x :=
    ((hasDerivAt_id' x).const_mul L).congr_deriv (mul_one L)
  have ht (i : Fin 2) : deriv (fun τ ↦ macroRescaleWave L ψ τ s' i) t' =
      (Real.sqrt L : ℂ) * ((L : ℂ) * deriv (ψ · (L * s') i) (L * t')) :=
    ((((contDiff_slice_time hψ.contDiff (L * s') i).differentiable one_ne_zero (L * t')).hasDerivAt
      |>.scomp t' (hlin t')).const_mul (Real.sqrt L : ℂ)
      |>.congr_deriv (by simp [Complex.real_smul])).deriv
  have hs (i : Fin 2) : deriv (fun σ ↦ macroRescaleWave L ψ t' σ i) s' =
      (Real.sqrt L : ℂ) * ((L : ℂ) * deriv (ψ (L * t') · i) (L * s')) :=
    ((((contDiff_slice_space hψ.contDiff (L * t') i).differentiable one_ne_zero (L * s')).hasDerivAt
      |>.scomp s' (hlin s')).const_mul (Real.sqrt L : ℂ)
      |>.congr_deriv (by simp [Complex.real_smul])).deriv
  rw [ht 0, hs 0, ht 1, hs 1]; simp only [macroRescaleWave_apply, Complex.ofReal_mul]
  exact ⟨by linear_combination (Real.sqrt L : ℂ) * (L : ℂ) * hψ.deriv_zero (L * t') (L * s'),
    by linear_combination (Real.sqrt L : ℂ) * (L : ℂ) * hψ.deriv_one (L * t') (L * s')⟩

/-- Macroscopic covariance of the Bohmian guiding ODE ($L > 0$). -/
theorem hasDerivAt_macroRescaleTrajectory {L : ℝ} (hL : 0 < L) {ψ : ℝ → ℝ → Fin 2 → ℂ} {Q : ℝ → ℝ}
    {t' : ℝ} (hQ : HasDerivAt Q (bohmVelocity (ψ (L * t') (Q (L * t')))) (L * t')) :
    HasDerivAt (fun τ ↦ Q (L * τ) / L) (bohmVelocity (macroRescaleWave L ψ t' (Q (L * t') / L)))
      t' := ((hQ.comp t' (((hasDerivAt_id' t').const_mul L).congr_deriv
  (mul_one L))).div_const L).congr_deriv (by
    rw [bohmVelocity_macroRescaleWave hL, mul_div_cancel₀ _ hL.ne', mul_div_cancel_right₀ _ hL.ne'])

/-! ### 2. Continuity Equation, Backward Light-Cone Energy, and Hyperbolicity -/

theorem diracDensity_nonneg (v : Fin 2 → ℂ) : 0 ≤ diracDensity v := by
  rw [diracDensity_def]; positivity

@[simp, grind =] theorem diracDensity_eq_zero_iff (v : Fin 2 → ℂ) : diracDensity v = 0 ↔ v = 0 := by
  rw [diracDensity_def, funext_iff, Fin.forall_fin_two]; simp only [Pi.zero_apply]; exact ⟨fun h ↦
    ⟨norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖, norm_nonneg (v 0)]),
     norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖, norm_nonneg (v 1)])⟩,
    fun ⟨h0, h1⟩ ↦ by simp [h0, h1]⟩

/-- Relativistic current bound $|J(v)| \le \rho(v)$ for every spinor $v \in \mathbb{C}^2$. -/
theorem abs_diracCurrent_le_diracDensity (v : Fin 2 → ℂ) : |diracCurrent v| ≤ diracDensity v := by
  rw [diracCurrent_def, diracDensity_def, abs_le]
  exact ⟨by nlinarith [sq_nonneg ‖v 0‖], by nlinarith [sq_nonneg ‖v 1‖]⟩

/-- Subluminal bound $|v^{(\psi)}| \le 1$ for the 1D Dirac Bohmian velocity field. -/
theorem abs_bohmVelocity_le_one (v : Fin 2 → ℂ) : |bohmVelocity v| ≤ 1 := by
  rw [bohmVelocity_def, ← diracCurrent_def, ← diracDensity_def, abs_div,
    abs_of_nonneg (diracDensity_nonneg v)]
  rcases eq_or_lt_of_le (diracDensity_nonneg v) with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hpos).mpr (abs_diracCurrent_le_diracDensity v)

private lemma hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ ‖f y‖ ^ 2) (2 * (starRingEnd ℂ (f x) * f').re) x := by
  have hsq : HasDerivAt (fun y ↦ (f y).re ^ 2 + (f y).im ^ 2)
      (2 * (f x).re * f'.re + 2 * (f x).im * f'.im) x :=
    (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf).pow 2).add
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf).pow 2)).congr_deriv
      (by dsimp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]; ring)
  refine (hsq.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv
    (by simp [Complex.mul_re]; ring)
  dsimp only; rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma hasDerivAt_diracCurrent_space {w : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) (t s : ℝ) : HasDerivAt (fun s' ↦ diracCurrent (ψ t s'))
      (2 * (starRingEnd ℂ (ψ t s 0) * deriv (ψ t · 0) s).re -
        2 * (starRingEnd ℂ (ψ t s 1) * deriv (ψ t · 1) s).re) s :=
  (hasDerivAt_norm_sq_complex ((contDiff_slice_space hψ.contDiff t 0).differentiable
    one_ne_zero s).hasDerivAt).sub (hasDerivAt_norm_sq_complex
    ((contDiff_slice_space hψ.contDiff t 1).differentiable one_ne_zero s).hasDerivAt)

lemma hasDerivAt_diracDensity_time {w : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) (t s : ℝ) : HasDerivAt (fun t' ↦ diracDensity (ψ t' s))
      (-(2 * (starRingEnd ℂ (ψ t s 0) * deriv (ψ t · 0) s).re -
        2 * (starRingEnd ℂ (ψ t s 1) * deriv (ψ t · 1) s).re)) t := by
  refine ((hasDerivAt_norm_sq_complex ((contDiff_slice_time hψ.contDiff s 0).differentiable
    one_ne_zero t).hasDerivAt).add (hasDerivAt_norm_sq_complex
    ((contDiff_slice_time hψ.contDiff s 1).differentiable one_ne_zero t).hasDerivAt)).congr_deriv ?_
  have hd0 : deriv (ψ · s 0) t = -deriv (ψ t · 0) s - I * (w : ℂ) * ψ t s 1 := by
    linear_combination hψ.deriv_zero t s
  have hd1 : deriv (ψ · s 1) t = deriv (ψ t · 1) s - I * (w : ℂ) * ψ t s 0 := by
    linear_combination hψ.deriv_one t s
  rw [hd0, hd1]; simp [Complex.mul_re, Complex.sub_re, Complex.neg_re]; ring

/-- Local Dirac probability conservation law $\partial_t \rho + \partial_s J = 0$. -/
theorem dirac_continuity_eq {w : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ} (hψ : IsMacroDiracSolution w ψ)
    (t s : ℝ) :
    deriv (fun t' ↦ diracDensity (ψ t' s)) t + deriv (fun s' ↦ diracCurrent (ψ t s')) s = 0 := by
  rw [(hasDerivAt_diracDensity_time hψ t s).deriv, (hasDerivAt_diracCurrent_space hψ t s).deriv]
  ring

/-- Leibniz rule for a moving-boundary interval integral with globally continuous integrand. -/
lemma hasDerivAt_moving_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G Gt : ℝ → ℝ → E} {r u : ℝ → ℝ} {r' u' t₀ : ℝ}
    (hG : Continuous (Function.uncurry G)) (hGt : Continuous (Function.uncurry Gt))
    (hd : ∀ x τ, HasDerivAt (fun τ' ↦ G x τ') (Gt x τ) τ)
    (hr : HasDerivAt r r' t₀) (hu : HasDerivAt u u' t₀) : HasDerivAt
      (fun τ ↦ ∫ x in (r τ)..(u τ), G x τ)
      (u' • G (u t₀) t₀ - r' • G (r t₀) t₀ + ∫ x in (r t₀)..(u t₀), Gt x t₀) t₀ := by
  let a := min (r t₀) (u t₀) - 1; let b := max (r t₀) (u t₀) + 1
  exact intervalIntegral.hasDerivAt_integral_smul_of_continuousOn one_pos hG.continuousOn
    hGt.continuousOn (fun x _ τ _ ↦ hd x τ)
    (hr.continuousAt.eventually (Icc_mem_nhds (a := a) (b := b)
      (by linarith [min_le_left (r t₀) (u t₀)]) (by linarith [le_max_left (r t₀) (u t₀)])))
    (hu.continuousAt.eventually (Icc_mem_nhds (a := a) (b := b)
      (by linarith [min_le_right (r t₀) (u t₀)]) (by linarith [le_max_right (r t₀) (u t₀)]))) hr hu

/-- Backward light-cone $L^2$ energy functional on $[s_0 - (t_0 - t), s_0 + (t_0 - t)]$. -/
@[expose] def coneEnergy (ψ : ℝ → ℝ → Fin 2 → ℂ) (s₀ t₀ t : ℝ) : ℝ :=
  ∫ s in (s₀ - (t₀ - t))..(s₀ + (t₀ - t)), diracDensity (ψ t s)

@[simp, grind =] lemma coneEnergy_self (ψ : ℝ → ℝ → Fin 2 → ℂ) (s₀ t₀ : ℝ) :
    coneEnergy ψ s₀ t₀ t₀ = 0 := by simp [coneEnergy]

private lemma continuous_deriv_space_psi {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (i : Fin 2) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s' ↦ ψ p.1 s' i) p.2) := by
  have hf : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Function.uncurry ψ p i) := contDiff_pi.mp hψ i
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s' ↦ ψ p.1 s' i) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ Function.uncurry ψ q i) p (0, 1) := by
    ext ⟨t, s⟩; exact ((((hf.differentiable one_ne_zero (t, s)).hasFDerivAt.comp s
      (hasFDerivAt_prodMk_right t s)).hasDerivAt).congr_deriv (by simp)).deriv
  rw [heq]; exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Exact time derivative of the backward light-cone energy along a classical Dirac solution. -/
theorem hasDerivAt_coneEnergy {w : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ} (hψ : IsMacroDiracSolution w ψ)
    (s₀ t₀ t : ℝ) : HasDerivAt (coneEnergy ψ s₀ t₀)
      (-2 * ‖ψ t (s₀ + t₀ - t) 0‖ ^ 2 - 2 * ‖ψ t (s₀ - t₀ + t) 1‖ ^ 2) t := by
  let F (s τ : ℝ) : ℝ := diracDensity (ψ τ s)
  let Ft (s τ : ℝ) : ℝ := -(2 * (starRingEnd ℂ (ψ τ s 0) * deriv (ψ τ · 0) s).re -
    2 * (starRingEnd ℂ (ψ τ s 1) * deriv (ψ τ · 1) s).re)
  have hc (i : Fin 2) : Continuous (fun p : ℝ × ℝ ↦ Function.uncurry ψ p i) :=
    (contDiff_pi.mp hψ.contDiff i).continuous
  have hsw : Continuous fun p : ℝ × ℝ ↦ (p.2, p.1) := continuous_snd.prodMk continuous_fst
  have hF_c : Continuous (Function.uncurry F) :=
    (((hc 0).comp hsw).norm.pow 2).add (((hc 1).comp hsw).norm.pow 2)
  have hterm (i : Fin 2) := (continuous_const (y := (2 : ℝ))).mul (Complex.continuous_re.comp
    ((continuous_star.comp (hc i)).mul (continuous_deriv_space_psi hψ.contDiff i)))
  have hFt_c : Continuous (Function.uncurry Ft) := (((hterm 0).sub (hterm 1)).comp hsw).neg
  have hr : HasDerivAt (fun τ ↦ s₀ - (t₀ - τ)) 1 t :=
    (((hasDerivAt_const t t₀).sub (hasDerivAt_id' t)).const_sub s₀).congr_deriv (by ring)
  have hu : HasDerivAt (fun τ ↦ s₀ + (t₀ - τ)) (-1) t :=
    (((hasDerivAt_const t t₀).sub (hasDerivAt_id' t)).const_add s₀).congr_deriv (by ring)
  refine (hasDerivAt_moving_integral hF_c hFt_c (fun s τ ↦ hasDerivAt_diracDensity_time hψ τ s)
    hr hu).congr_deriv ?_
  have hftc : (∫ s in (s₀ - (t₀ - t))..(s₀ + (t₀ - t)), Ft s t) =
      diracCurrent (ψ t (s₀ - (t₀ - t))) - diracCurrent (ψ t (s₀ + (t₀ - t))) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ -diracCurrent (ψ t u))
      (fun s _ ↦ (hasDerivAt_diracCurrent_space hψ t s).neg)
      ((hFt_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]; ring
  rw [hftc]; dsimp only [F]; simp only [smul_eq_mul, diracDensity_def, diracCurrent_def]
  rw [show s₀ + (t₀ - t) = s₀ + t₀ - t by ring, show s₀ - (t₀ - t) = s₀ - t₀ + t by ring]; ring

/-- Global antitonicity of the backward light-cone energy along a classical Dirac solution. -/
theorem coneEnergy_antitone {w : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ} (hψ : IsMacroDiracSolution w ψ)
    (s₀ t₀ : ℝ) : Antitone (coneEnergy ψ s₀ t₀) :=
  antitone_of_deriv_nonpos (fun t ↦ (hasDerivAt_coneEnergy hψ s₀ t₀ t).differentiableAt) fun t ↦ by
    rw [(hasDerivAt_coneEnergy hψ s₀ t₀ t).deriv]
    nlinarith [sq_nonneg ‖ψ t (s₀ + t₀ - t) 0‖, sq_nonneg ‖ψ t (s₀ - t₀ + t) 1‖]

/-- Antitonicity of `coneEnergy` on $[0, t_0]$ along a classical Dirac solution. -/
theorem coneEnergy_antitoneOn {w : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ} (hψ : IsMacroDiracSolution w ψ)
    (s₀ t₀ : ℝ) : AntitoneOn (coneEnergy ψ s₀ t₀) (Icc 0 t₀) :=
  (coneEnergy_antitone hψ s₀ t₀).antitoneOn (Icc 0 t₀)

private lemma eq_zero_of_coneEnergy_zero {w : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) {s₀ t₀ a b : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Icc a b)
    (hEa : coneEnergy ψ s₀ t₀ a = 0) (hEb : coneEnergy ψ s₀ t₀ b = 0) : ψ t₀ s₀ = 0 := by
  have hEt : ∀ τ ∈ Icc a b, coneEnergy ψ s₀ t₀ τ = 0 := fun τ hτ ↦ by
    linarith [coneEnergy_antitone hψ s₀ t₀ hτ.1, coneEnergy_antitone hψ s₀ t₀ hτ.2]
  have hu := uniqueDiffOn_Icc hab t₀ ht₀
  have heq := ((hasDerivAt_coneEnergy hψ s₀ t₀ t₀).hasDerivWithinAt.derivWithin hu).symm.trans
    (((hasDerivWithinAt_const t₀ (Icc a b) (0 : ℝ)).congr hEt (hEt t₀ ht₀)).derivWithin hu)
  rw [show s₀ + t₀ - t₀ = s₀ by ring, show s₀ - t₀ + t₀ = s₀ by ring] at heq
  rw [← diracDensity_eq_zero_iff, diracDensity_def]; linarith

/-- Finite propagation speed ($c = 1$) for the 1D Dirac equation. -/
theorem dirac_finite_propagation_speed {w : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) {s₀ t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h0 : ∀ s ∈ Icc (s₀ - t₀) (s₀ + t₀), ψ 0 s = 0) : ψ t₀ s₀ = 0 := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht_pos; · exact h0 s₀ ⟨by linarith, by linarith⟩
  refine eq_zero_of_coneEnergy_zero hψ ht_pos ⟨ht₀, le_rfl⟩ ?_ (coneEnergy_self ψ s₀ t₀)
  rw [coneEnergy, sub_zero, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
    rw [uIcc_of_le (by linarith)] at hs; simp [h0 s hs], intervalIntegral.integral_zero]

/-- Support propagation bound: if $\psi(0, s) = 0$ for $|s| \ge R$, then $\psi(t, s) = 0$ for
$t \ge 0$ and $|s| \ge R + t$. -/
theorem dirac_support_propagation {w R : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) (h0 : ∀ s : ℝ, R ≤ |s| → ψ 0 s = 0)
    {t s : ℝ} (ht : 0 ≤ t) (hs : R + t ≤ |s|) : ψ t s = 0 :=
  dirac_finite_propagation_speed hψ ht fun σ hσ ↦ h0 σ <| by
    have hsub : |s - σ| ≤ t := abs_le.mpr ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    linarith [abs_sub_abs_le_abs_sub s σ]

/-- Global uniqueness for the 1D Dirac Cauchy problem on $\mathbb{R}_t \times \mathbb{R}_s$. -/
theorem dirac_cauchy_unique {w : ℝ} {ψ₁ ψ₂ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ₁ : IsMacroDiracSolution w ψ₁) (hψ₂ : IsMacroDiracSolution w ψ₂)
    (h0 : ψ₁ 0 = ψ₂ 0) (t s : ℝ) : ψ₁ t s = ψ₂ t s := by
  let δψ := ψ₁ - ψ₂; have hδ : IsMacroDiracSolution w δψ := hψ₁.sub hψ₂
  suffices hzero : δψ t s = 0 from sub_eq_zero.mp hzero
  have hδ0 (σ : ℝ) : δψ 0 σ = 0 := sub_eq_zero.mpr (congrFun h0 σ)
  rcases le_or_gt 0 t with ht | ht; · exact dirac_finite_propagation_speed hδ ht fun σ _ ↦ hδ0 σ
  refine eq_zero_of_coneEnergy_zero hδ ht ⟨le_rfl, ht.le⟩ (coneEnergy_self δψ s t) ?_
  rw [coneEnergy, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
    fun σ _ ↦ by simp [hδ0 σ], intervalIntegral.integral_zero]

/-! ### 3. Smooth Reduced-Bessel Representation and Initial-Data Regularity -/

/-- Chiral component of the globally smooth reduced-Bessel propagator on $\mathbb{R}^2$. -/
@[expose] def diracBesselSmoothComp (w ε : ℝ) (u v : ℝ → ℂ) (t s : ℝ) : ℂ :=
  u (s - ε * t) - ((w ^ 2 / 4 : ℝ) : ℂ) * (∫ σ in (s - t)..(s + t),
      ((Real.besselJReduced 1 (w ^ 2 * (t ^ 2 - (s - σ) ^ 2)) * (t + ε * (s - σ)) : ℝ) : ℂ) * u σ) -
    (I * (w : ℂ) / 2) * ∫ σ in (s - t)..(s + t),
      (Real.besselJReduced 0 (w ^ 2 * (t ^ 2 - (s - σ) ^ 2)) : ℂ) * v σ

lemma diracBesselSmoothComp_def (w ε : ℝ) (u v : ℝ → ℂ) (t s : ℝ) :
    diracBesselSmoothComp w ε u v t s =
      u (s - ε * t) - ((w ^ 2 / 4 : ℝ) : ℂ) * (∫ σ in (s - t)..(s + t),
        ((Real.besselJReduced 1 (w ^ 2 * (t ^ 2 - (s - σ) ^ 2)) * (t + ε * (s - σ)) : ℝ) : ℂ) *
          u σ) -
      (I * (w : ℂ) / 2) * ∫ σ in (s - t)..(s + t),
        (Real.besselJReduced 0 (w ^ 2 * (t ^ 2 - (s - σ) ^ 2)) : ℂ) * v σ := rfl

/-- Globally smooth reduced-Bessel representation of the 1D Dirac solution on $\mathbb{R}^2$. -/
@[expose] def diracBesselSmooth (w : ℝ) (ψ₀ : ℝ → Fin 2 → ℂ) (t s : ℝ) : Fin 2 → ℂ
  | 0 => diracBesselSmoothComp w 1 (fun x ↦ ψ₀ x 0) (fun x ↦ ψ₀ x 1) t s
  | 1 => diracBesselSmoothComp w (-1) (fun x ↦ ψ₀ x 1) (fun x ↦ ψ₀ x 0) t s

lemma diracBesselSmooth_apply_zero (w : ℝ) (ψ₀ : ℝ → Fin 2 → ℂ) (t s : ℝ) :
    diracBesselSmooth w ψ₀ t s 0 =
      diracBesselSmoothComp w 1 (fun x ↦ ψ₀ x 0) (fun x ↦ ψ₀ x 1) t s := rfl

lemma diracBesselSmooth_apply_one (w : ℝ) (ψ₀ : ℝ → Fin 2 → ℂ) (t s : ℝ) :
    diracBesselSmooth w ψ₀ t s 1 =
      diracBesselSmoothComp w (-1) (fun x ↦ ψ₀ x 1) (fun x ↦ ψ₀ x 0) t s := rfl

private abbrev j0Cone (w t s σ : ℝ) : ℝ := Real.besselJ 0 (w * Real.sqrt (t ^ 2 - (s - σ) ^ 2))

private abbrev j1Cone (w t s σ : ℝ) : ℝ :=
  Real.besselJ 1 (w * Real.sqrt (t ^ 2 - (s - σ) ^ 2)) / Real.sqrt (t ^ 2 - (s - σ) ^ 2)

private abbrev redCone (n : ℕ) (w t s σ : ℝ) : ℝ :=
  Real.besselJReduced n (w ^ 2 * (t ^ 2 - (s - σ) ^ 2))

private lemma diracBesselSol_0 (w : ℝ) (ψ₀ : ℝ → Fin 2 → ℂ) (t s : ℝ) :
    diracBesselSol w ψ₀ t s 0 = ψ₀ (s - t) 0 - ((w / 2 : ℝ) : ℂ) *
      (∫ σ in (s - t)..(s + t), ((j1Cone w t s σ * (t + (s - σ)) : ℝ) : ℂ) * ψ₀ σ 0) -
      (I * (w : ℂ) / 2) * ∫ σ in (s - t)..(s + t), (j0Cone w t s σ : ℂ) * ψ₀ σ 1 := rfl

private lemma diracBesselSol_1 (w : ℝ) (ψ₀ : ℝ → Fin 2 → ℂ) (t s : ℝ) :
    diracBesselSol w ψ₀ t s 1 = ψ₀ (s + t) 1 - ((w / 2 : ℝ) : ℂ) *
      (∫ σ in (s - t)..(s + t), ((j1Cone w t s σ * (t - (s - σ)) : ℝ) : ℂ) * ψ₀ σ 1) -
      (I * (w : ℂ) / 2) * ∫ σ in (s - t)..(s + t), (j0Cone w t s σ : ℂ) * ψ₀ σ 0 := rfl

@[simp, grind =] theorem diracBesselSmooth_zero (w : ℝ) (ψ₀ : ℝ → Fin 2 → ℂ) (s : ℝ) :
    diracBesselSmooth w ψ₀ 0 s = ψ₀ s := funext <| Fin.forall_fin_two.mpr
  ⟨by simp [diracBesselSmooth, diracBesselSmoothComp],
   by simp [diracBesselSmooth, diracBesselSmoothComp]⟩

@[simp, grind =] theorem diracBesselSol_zero (w : ℝ) (ψ₀ : ℝ → Fin 2 → ℂ) (s : ℝ) :
    diracBesselSol w ψ₀ 0 s = ψ₀ s :=
  funext <| Fin.forall_fin_two.mpr ⟨by simp [diracBesselSol_0], by simp [diracBesselSol_1]⟩

private lemma besselJ_cone_eq (w t s σ : ℝ) (hσ : σ ∈ Ioo (s - t) (s + t)) :
    j0Cone w t s σ = redCone 0 w t s σ ∧ j1Cone w t s σ = (w / 2) * redCone 1 w t s σ := by
  have hpos : 0 < t ^ 2 - (s - σ) ^ 2 := by nlinarith [hσ.1, hσ.2]
  have hb0 := Real.besselJ_natCast_eq_pow_mul_besselJReduced 0 (w * Real.sqrt (t ^ 2 - (s - σ) ^ 2))
  have hb1 := Real.besselJ_natCast_eq_pow_mul_besselJReduced 1 (w * Real.sqrt (t ^ 2 - (s - σ) ^ 2))
  refine ⟨by simpa [mul_pow, Real.sq_sqrt hpos.le] using hb0, ?_⟩
  rw [Nat.cast_one, pow_one, mul_pow, Real.sq_sqrt hpos.le] at hb1
  dsimp only [j1Cone, redCone]; rw [hb1]; field_simp [(Real.sqrt_pos.mpr hpos).ne']

private lemma integral_j0Cone_eq (w : ℝ) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) (c : ℝ → ℂ) :
    (∫ σ in (s - t)..(s + t), (j0Cone w t s σ : ℂ) * c σ) =
      ∫ σ in (s - t)..(s + t), (redCone 0 w t s σ : ℂ) * c σ :=
  intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun σ hσ ↦ by
    rw [(besselJ_cone_eq w t s σ hσ).1]

private lemma integral_j1Cone_eq (w : ℝ) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) (P : ℝ → ℝ) (u : ℝ → ℂ) :
    (∫ σ in (s - t)..(s + t), ((j1Cone w t s σ * P σ : ℝ) : ℂ) * u σ) = ((w / 2 : ℝ) : ℂ) *
      ∫ σ in (s - t)..(s + t), ((redCone 1 w t s σ * P σ : ℝ) : ℂ) * u σ := by
  rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr_Ioo_of_le
    (by linarith) fun σ hσ ↦ by rw [(besselJ_cone_eq w t s σ hσ).2]; push_cast; ring

/-- Agreement of `diracBesselSol` and `diracBesselSmooth` for $t \ge 0$ and $s \in \mathbb{R}$. -/
theorem diracBesselSol_eq_diracBesselSmooth (w : ℝ) (ψ₀ : ℝ → Fin 2 → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (s : ℝ) : diracBesselSol w ψ₀ t s = diracBesselSmooth w ψ₀ t s :=
  funext <| Fin.forall_fin_two.mpr
    ⟨by rw [diracBesselSol_0, integral_j1Cone_eq w ht, integral_j0Cone_eq w ht]
        simp only [diracBesselSmooth, diracBesselSmoothComp, redCone, one_mul]; push_cast; ring,
     by rw [diracBesselSol_1, integral_j1Cone_eq w ht, integral_j0Cone_eq w ht]
        simp only [diracBesselSmooth, diracBesselSmoothComp, redCone, neg_one_mul, sub_neg_eq_add,
          ← sub_eq_add_neg]; push_cast; ring⟩

private lemma hasDerivAt_besselJReduced (n : ℕ) (u : ℝ) :
    HasDerivAt (Real.besselJReduced n) (-Real.besselJReduced (n + 1) u / 4) u := by
  have hc := (Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re ((n : ℝ) + 1)
    (-u / 4)).comp u (((hasDerivAt_id' u).neg).div_const 4)
  refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · dsimp only [Function.comp_apply, Pi.neg_apply]
    rw [Real.besselJReduced_def, show (((n : ℝ) + 1 : ℝ) : ℂ) = (n : ℂ) + 1 by push_cast; ring,
      show ((-y / 4 : ℝ) : ℂ) = -(y : ℂ) / 4 by push_cast; ring]
  · rw [Real.besselJReduced_def,
      show (((n : ℝ) + 1 : ℝ) : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
      show ((-u / 4 : ℝ) : ℂ) = -(u : ℂ) / 4 by push_cast; ring]; ring

private lemma mul_deriv_besselJReduced_one_add (u : ℝ) :
    u * deriv (Real.besselJReduced 1) u + Real.besselJReduced 1 u = Real.besselJReduced 0 u := by
  rw [(hasDerivAt_besselJReduced 1 u).deriv]; have hc := congrArg Complex.re
    (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (1 : ℂ) (-(u : ℂ) / 4))
  rw [Complex.add_re, one_mul, show (-(u : ℂ) / 4) = ((-u / 4 : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul] at hc
  have hred (n : ℕ) : Real.besselJReduced n u =
      (Complex.regularizedHGFun 0 {(n : ℂ) + 1} ((-u / 4 : ℝ) : ℂ)).re := by
    rw [Real.besselJReduced_def, show ((-u / 4 : ℝ) : ℂ) = -(u : ℂ) / 4 by push_cast; ring]
  rw [hred 0, hred 1, hred 2]; norm_num at hc ⊢; linarith

private lemma contDiff_cone_integral {F : ℝ × ℝ → ℝ} {g : ℝ → ℂ}
    (hF : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      ∫ σ in (p.2 - p.1)..(p.2 + p.1), (F (p.1, p.2 - σ) : ℂ) * g σ) := by
  have heq : (fun p : ℝ × ℝ ↦ ∫ σ in (p.2 - p.1)..(p.2 + p.1), (F (p.1, p.2 - σ) : ℂ) * g σ) =
      fun p : ℝ × ℝ ↦ p.1 • ∫ u in (-1 : ℝ)..1, (F (p.1, -p.1 * u) : ℂ) * g (p.1 * u + p.2) := by
    ext ⟨t, s⟩; have hsmul := intervalIntegral.smul_integral_comp_mul_add (a := -1) (b := 1)
      (f := fun σ ↦ (F (t, s - σ) : ℂ) * g σ) t s
    rw [show t * (-1) + s = s - t by ring, show t * 1 + s = s + t by ring] at hsmul
    exact hsmul.symm.trans (congrArg (t • ·) <| intervalIntegral.integral_congr fun u _ ↦ by
      rw [show s - (t * u + s) = -t * u by ring])
  have hFc : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ F (q.1.1, -q.1.1 * q.2)) := by fun_prop
  have hgc : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ g (q.1.1 * q.2 + q.1.2)) := by fun_prop
  rw [heq]; exact contDiff_fst.smul
    ((Complex.ofRealCLM.contDiff.comp hFc).mul hgc).parametric_intervalIntegral

private lemma contDiff_diracBesselSmoothComp (w ε : ℝ) {u v : ℝ → ℂ} (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) : ContDiff ℝ 1 (Function.uncurry (diracBesselSmoothComp w ε u v)) := by
  have hB0 : ContDiff ℝ 1 _ := (Real.contDiff_besselJReduced 0).of_le (by simp)
  have hB1 : ContDiff ℝ 1 _ := (Real.contDiff_besselJReduced 1).of_le (by simp)
  have hK₀ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Real.besselJReduced 0 (w ^ 2 * (p.1 ^ 2 - p.2 ^ 2))) :=
    by fun_prop
  have hKε : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      Real.besselJReduced 1 (w ^ 2 * (p.1 ^ 2 - p.2 ^ 2)) * (p.1 + ε * p.2)) := by fun_prop
  exact ((hu.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst))).sub
    (contDiff_const.mul (contDiff_cone_integral hKε hu))).sub
    (contDiff_const.mul (contDiff_cone_integral hK₀ hv))

private lemma deriv_null_of_contDiff {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (ε t s : ℝ) {d : ℂ}
    (hd : HasDerivAt (fun r : ℝ ↦ f (t + r, s + ε * r)) d 0) :
    deriv (fun τ ↦ f (τ, s)) t + (ε : ℂ) * deriv (fun s' ↦ f (t, s')) s = d := by
  have hdf := (hf.differentiable one_ne_zero (t, s)).hasFDerivAt
  have ht : deriv (fun τ ↦ f (τ, s)) t = fderiv ℝ f (t, s) (1, 0) :=
    ((hdf.comp t (hasFDerivAt_prodMk_left t s)).hasDerivAt.congr_deriv (by simp)).deriv
  have hs : deriv (fun s' ↦ f (t, s')) s = fderiv ℝ f (t, s) (0, 1) :=
    ((hdf.comp s (hasFDerivAt_prodMk_right t s)).hasDerivAt.congr_deriv (by simp)).deriv
  have hγ : HasDerivAt (fun r : ℝ ↦ (t + r, s + ε * r)) (1, ε) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_add t).prodMk
      ((((hasDerivAt_id' (0 : ℝ)).const_mul ε).const_add s).congr_deriv (mul_one ε))
  have hF0 : HasFDerivAt f (fderiv ℝ f (t, s)) (t + 0, s + ε * 0) := by simpa using hdf
  have hlin := (fderiv ℝ f (t, s)).map_add (1, 0) (ε • (0, 1))
  rw [(fderiv ℝ f (t, s)).map_smul, Complex.real_smul] at hlin
  rw [ht, hs, ← (hF0.comp_hasDerivAt 0 hγ).unique hd]; simpa [Prod.smul_mk] using hlin.symm

private lemma diracBesselSmoothComp_null_deriv (w : ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {u v : ℝ → ℂ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (t s : ℝ) :
    deriv (fun τ ↦ diracBesselSmoothComp w ε u v τ s) t +
        (ε : ℂ) * deriv (fun s' ↦ diracBesselSmoothComp w ε u v t s') s =
      -I * (w : ℂ) * diracBesselSmoothComp w (-ε) v u t s := by
  refine deriv_null_of_contDiff (contDiff_diracBesselSmoothComp w ε hu hv) ε t s ?_
  have hB (n : ℕ) := (Real.contDiff_besselJReduced n).continuous
  have huc := hu.continuous; have hvc := hv.continuous
  let q₀ (σ : ℝ) : ℝ := w ^ 2 * (t ^ 2 - (s - σ) ^ 2)
  let dq (σ : ℝ) : ℝ := 2 * w ^ 2 * (t - ε * (s - σ))
  have ha : HasDerivAt (fun r : ℝ ↦ s + ε * r - (t + r)) (ε - 1) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).const_mul ε).const_add s).sub
      ((hasDerivAt_id' (0 : ℝ)).const_add t)).congr_deriv (by ring)
  have hb : HasDerivAt (fun r : ℝ ↦ s + ε * r + (t + r)) (ε + 1) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).const_mul ε).const_add s).add
      ((hasDerivAt_id' (0 : ℝ)).const_add t)).congr_deriv (by ring)
  let G₁ (σ r : ℝ) : ℂ := ((Real.besselJReduced 1 (q₀ σ + dq σ * r) *
    ((t + ε * (s - σ)) + 2 * r) : ℝ) : ℂ) * u σ
  let Gt₁ (σ r : ℝ) : ℂ := (((-Real.besselJReduced 2 (q₀ σ + dq σ * r) / 4 * dq σ *
    ((t + ε * (s - σ)) + 2 * r) + 2 * Real.besselJReduced 1 (q₀ σ + dq σ * r)) : ℝ) : ℂ) * u σ
  let G₀ (σ r : ℝ) : ℂ := (Real.besselJReduced 0 (q₀ σ + dq σ * r) : ℂ) * v σ
  let Gt₀ (σ r : ℝ) : ℂ := ((-Real.besselJReduced 1 (q₀ σ + dq σ * r) / 4 * dq σ : ℝ) : ℂ) * v σ
  have hq (σ r : ℝ) : HasDerivAt (fun r' : ℝ ↦ q₀ σ + dq σ * r') (dq σ) r :=
    (((hasDerivAt_id' r).const_mul (dq σ)).const_add (q₀ σ)).congr_deriv (mul_one (dq σ))
  have hbq (n : ℕ) (σ r : ℝ) := (hasDerivAt_besselJReduced n (q₀ σ + dq σ * r)).comp r (hq σ r)
  have hd₁ (σ r : ℝ) : HasDerivAt (fun r' ↦ G₁ σ r') (Gt₁ σ r) r := by
    have hl : HasDerivAt (fun r' : ℝ ↦ (t + ε * (s - σ)) + 2 * r') 2 r :=
      (((hasDerivAt_id' r).const_mul 2).const_add _).congr_deriv (mul_one 2)
    have h1 : HasDerivAt
        (fun r' ↦ Real.besselJReduced 1 (q₀ σ + dq σ * r') * ((t + ε * (s - σ)) + 2 * r'))
        (-Real.besselJReduced 2 (q₀ σ + dq σ * r) / 4 * dq σ * ((t + ε * (s - σ)) + 2 * r) +
          2 * Real.besselJReduced 1 (q₀ σ + dq σ * r)) r :=
      ((hbq 1 σ r).mul hl).congr_deriv (by dsimp only [Function.comp_apply]; ring)
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r h1).mul_const (u σ)
  have hd₀ (σ r : ℝ) : HasDerivAt (fun r' ↦ G₀ σ r') (Gt₀ σ r) r :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hbq 0 σ r)).mul_const (v σ)
  have hI₁ := hasDerivAt_moving_integral (by dsimp [Function.uncurry, G₁, q₀, dq]; fun_prop)
    (by dsimp [Function.uncurry, Gt₁, q₀, dq]; fun_prop) hd₁ ha hb
  have hI₀ := hasDerivAt_moving_integral (by dsimp [Function.uncurry, G₀, q₀, dq]; fun_prop)
    (by dsimp [Function.uncurry, Gt₀, q₀, dq]; fun_prop) hd₀ ha hb
  have hchar (r : ℝ) : Function.uncurry (diracBesselSmoothComp w ε u v) (t + r, s + ε * r) =
      u (s - ε * t) - ((w ^ 2 / 4 : ℝ) : ℂ) *
        (∫ σ in (s + ε * r - (t + r))..(s + ε * r + (t + r)), G₁ σ r) -
      (I * (w : ℂ) / 2) * ∫ σ in (s + ε * r - (t + r))..(s + ε * r + (t + r)), G₀ σ r := by
    dsimp only [Function.uncurry, diracBesselSmoothComp, G₁, G₀]
    rw [show s + ε * r - ε * (t + r) = s - ε * t by rcases hε with rfl | rfl <;> ring]
    simp_rw [show ∀ σ, w ^ 2 * ((t + r) ^ 2 - (s + ε * r - σ) ^ 2) = q₀ σ + dq σ * r from
        fun σ ↦ by rcases hε with rfl | rfl <;> (dsimp only [q₀, dq]; ring),
      show ∀ σ, t + r + ε * (s + ε * r - σ) = (t + ε * (s - σ)) + 2 * r from
        fun σ ↦ by rcases hε with rfl | rfl <;> ring]
  refine ((((hasDerivAt_const (0 : ℝ) (u (s - ε * t))).sub
    (hI₁.const_mul ((w ^ 2 / 4 : ℝ) : ℂ))).sub
      (hI₀.const_mul (I * (w : ℂ) / 2))).congr_of_eventuallyEq
      (Eventually.of_forall hchar)).congr_deriv ?_
  simp only [mul_zero, add_zero, Complex.real_smul]
  have hb₁ : ((ε + 1 : ℝ) : ℂ) * G₁ (s + t) 0 - ((ε - 1 : ℝ) : ℂ) * G₁ (s - t) 0 = 0 := by
    rcases hε with rfl | rfl <;> simp [G₁, q₀]
  have hb₀ : ((ε + 1 : ℝ) : ℂ) * G₀ (s + t) 0 - ((ε - 1 : ℝ) : ℂ) * G₀ (s - t) 0 =
      2 * v (s - -ε * t) := by rcases hε with rfl | rfl <;> simp [G₀, q₀] <;> norm_num
  have hint₁ : (∫ σ in (s - t)..(s + t), Gt₁ σ 0) =
      2 * ∫ σ in (s - t)..(s + t), (redCone 0 w t s σ : ℂ) * u σ := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    have hrec := mul_deriv_besselJReduced_one_add (q₀ σ)
    rw [(hasDerivAt_besselJReduced 1 _).deriv] at hrec
    have hs : -Real.besselJReduced 2 (q₀ σ) / 4 * dq σ * (t + ε * (s - σ)) +
        2 * Real.besselJReduced 1 (q₀ σ) = 2 * redCone 0 w t s σ := by
      rcases hε with rfl | rfl <;>
        (dsimp only [q₀, dq, redCone] at hrec ⊢; linear_combination 2 * hrec)
    dsimp only [Gt₁]; simp only [mul_zero, add_zero]; rw [hs]; push_cast; ring
  have hint₀ : (∫ σ in (s - t)..(s + t), Gt₀ σ 0) = -((w ^ 2 / 2 : ℝ) : ℂ) *
      ∫ σ in (s - t)..(s + t), ((redCone 1 w t s σ * (t + -ε * (s - σ)) : ℝ) : ℂ) * v σ := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    dsimp only [Gt₀, q₀, dq, redCone]; simp only [mul_zero, add_zero]; push_cast; ring
  dsimp only [diracBesselSmoothComp, redCone] at hint₁ hint₀ ⊢; push_cast at hb₁ hb₀ hint₁ hint₀ ⊢
  linear_combination -((w : ℂ) ^ 2 / 4) * (hb₁ + hint₁) - (I * (w : ℂ) / 2) * (hb₀ + hint₀) -
    Complex.I_mul_I * ((w : ℂ) ^ 2 / 2) *
      (∫ σ in (s - t)..(s + t), (Real.besselJReduced 0 (w ^ 2 * (t ^ 2 - (s - σ) ^ 2)) : ℂ) * u σ)

/-- For $C^1$ initial data $\psi_0$, `diracBesselSmooth w ψ₀` solves `IsMacroDiracSolution w`. -/
theorem isMacroDiracSolution_diracBesselSmooth (w : ℝ) {ψ₀ : ℝ → Fin 2 → ℂ}
    (hψ₀ : ContDiff ℝ 1 ψ₀) : IsMacroDiracSolution w (diracBesselSmooth w ψ₀) := by
  have h0 : ContDiff ℝ 1 (fun u ↦ ψ₀ u 0) := contDiff_pi.mp hψ₀ 0
  have h1 : ContDiff ℝ 1 (fun u ↦ ψ₀ u 1) := contDiff_pi.mp hψ₀ 1
  rw [isMacroDiracSolution_iff_components]
  refine ⟨contDiff_pi.mpr (Fin.forall_fin_two.mpr ⟨contDiff_diracBesselSmoothComp w 1 h0 h1,
    contDiff_diracBesselSmoothComp w (-1) h1 h0⟩), fun t s ↦ ?_⟩
  have hd0 := diracBesselSmoothComp_null_deriv w (Or.inl rfl) h0 h1 t s
  have hd1 := diracBesselSmoothComp_null_deriv w (Or.inr rfl) h1 h0 t s
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_one_mul, neg_neg,
    ← sub_eq_add_neg] at hd0 hd1; exact ⟨hd0, hd1⟩

/-- Every solution of `IsMacroDiracSolution w` coincides for $t \ge 0$ with `diracBesselSol`. -/
theorem eq_diracBesselSol_of_isMacroDiracSolution {w : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    ψ t s = diracBesselSol w (ψ 0) t s := by
  have hψ₀ : ContDiff ℝ 1 (ψ 0) := contDiff_pi.mpr fun i ↦ contDiff_slice_space hψ.contDiff 0 i
  rw [diracBesselSol_eq_diracBesselSmooth w (ψ 0) ht s]
  exact dirac_cauchy_unique hψ (isMacroDiracSolution_diracBesselSmooth w hψ₀)
    (funext fun σ ↦ (diracBesselSmooth_zero w (ψ 0) σ).symm) t s

/-- Smoothness (`C^n`) of `gaussianAmp σ` on $\mathbb{R}$. -/
theorem contDiff_gaussianAmp {n : WithTop ℕ∞} (σ : ℝ) : ContDiff ℝ n (gaussianAmp σ) := by
  rw [funext (gaussianAmp_def σ)]; fun_prop

/-- Smoothness (`C^n`) of `gaussianComplexPacket aMinus aPlus σ k₀` on $\mathbb{R}$. -/
theorem contDiff_gaussianComplexPacket {n : WithTop ℕ∞} (aMinus aPlus : ℂ) (σ k₀ : ℝ) :
    ContDiff ℝ n (gaussianComplexPacket aMinus aPlus σ k₀) := by
  refine contDiff_pi.mpr <| Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp_rw [gaussianComplexPacket_zero]
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_gaussianAmp σ))).mul
      (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
  · simp_rw [gaussianComplexPacket_one]
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_gaussianAmp σ))).mul
      (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))

/-- Smoothness (`C^n`) of `psiComplexInit aMinus aPlus w p₀ σ` on $\mathbb{R}$. -/
theorem contDiff_psiComplexInit {n : WithTop ℕ∞} (aMinus aPlus : ℂ) (w p₀ σ : ℝ) :
    ContDiff ℝ n (psiComplexInit aMinus aPlus w p₀ σ) :=
  contDiff_gaussianComplexPacket aMinus aPlus σ (w * p₀)

/-- Smoothness (`C^n`) of `psiSingleInit w p₀ σ` on $\mathbb{R}$. -/
theorem contDiff_psiSingleInit {n : WithTop ℕ∞} (w p₀ σ : ℝ) :
    ContDiff ℝ n (psiSingleInit w p₀ σ) := contDiff_pi.mpr <| Fin.forall_fin_two.mpr
  ⟨contDiff_const, by simp only [psiSingleInit_one]; exact (Complex.ofRealCLM.contDiff.comp
    (contDiff_gaussianAmp σ)).mul (Complex.contDiff_exp.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff))⟩

private lemma psiSingleInit_one_eq (w p₀ σ x : ℝ) : psiSingleInit w p₀ σ x 1 =
    (gaussianAmp σ x : ℂ) * Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * (x : ℂ)) := by
  rw [psiSingleInit_one]; congr 2; ring

/-- Top component of `diracBesselSol` for `psiSingleInit` equals `psiMinus`. -/
@[simp, grind =] theorem diracBesselSol_psiSingleInit_zero (w p₀ σ t s : ℝ) :
    diracBesselSol w (psiSingleInit w p₀ σ) t s 0 = psiMinus w p₀ σ t s := by
  have hp : psiMinus w p₀ σ t s = -(I * (w : ℂ) / 2) * ∫ σ' in (s - t)..(s + t),
      (j0Cone w t s σ' : ℂ) * (gaussianAmp σ σ' : ℂ) *
        Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * (σ' : ℂ)) := rfl
  rw [diracBesselSol_0, hp]; simp only [psiSingleInit_zero, psiSingleInit_one_eq, mul_zero,
    intervalIntegral.integral_zero, sub_zero, zero_sub, neg_mul, mul_assoc]

/-- Bottom component of `diracBesselSol` for `psiSingleInit` equals `psiPlus`. -/
@[simp, grind =] theorem diracBesselSol_psiSingleInit_one (w p₀ σ t s : ℝ) :
    diracBesselSol w (psiSingleInit w p₀ σ) t s 1 = psiPlus w p₀ σ t s := by
  have hp : psiPlus w p₀ σ t s = Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * ((s + t : ℝ) : ℂ)) *
      (gaussianAmp σ (s + t) : ℂ) - ((w / 2 : ℝ) : ℂ) * ∫ σ' in (s - t)..(s + t),
        ((j1Cone w t s σ' * (t - (s - σ')) : ℝ) : ℂ) * (gaussianAmp σ σ' : ℂ) *
          Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * (σ' : ℂ)) := rfl
  rw [diracBesselSol_1, hp]; simp only [psiSingleInit_zero, psiSingleInit_one_eq, mul_zero,
    intervalIntegral.integral_zero, sub_zero, mul_assoc]
  rw [mul_comm (gaussianAmp σ (s + t) : ℂ)]

end Papers.arxiv_2512_21423
