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

public import Papers.arxiv_2512_21423.Defs
public import Papers.arxiv_2512_21423.DiracCauchy

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2512_21423.BlochAndPackets

/-!
# Dirac Continuity Identity and All-Time Conservation Laws (§2.2 & §2.4)

Exact $L^2(\mathbb{R}, \mathbb{C}^2)$, momentum, and Hamiltonian expectation conservation laws and
remaining §2.2/§2.4 claims from `arXiv:2512.21423v2`:
1. `bohmMomentumAngle_eq_relMomentum_iff`: Cayley–Klein Bohmian momentum matches relativistic
   momentum iff $\cos \Omega = 1$ (§2.2, eq. `\label{eq:BohmPandE}`).
2. Polarized Dirac continuity identity (`dirac_inner_continuity_eq`), global $L^2$-pairing
   conservation (`spinorL2Inner_const_of_isMacroDiracSolution`), and Gaussian spatial decay
   propagation (`norm_diracBesselSmooth_le_exp`).
3. $C^2$ regularity (`contDiff_diracBesselSmooth_two`) and commutator identities
   (`momentumOpSpinor_diracBesselSmooth`, `diracHamiltonianOp_diracBesselSmooth`) along
   `diracBesselSmooth`.
4. All-time conservation of $L^2$ norm, expected momentum, and expected Hamiltonian along
   `diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ)`
   (`spinorL2Inner_diracBesselSmooth_psiComplexInit_self`,
   `spinorL2Inner_momentumOpSpinor_diracBesselSmooth_psiComplexInit`,
   `spinorL2Inner_diracHamiltonianOp_diracBesselSmooth_psiComplexInit`), along
   `diracBesselSmooth w (psiMixedInit ϑ w p₀ σ)`, and specializations to `energyPacketPos` and
   `energyPacketNeg`.
-/

public noncomputable section

namespace Papers.arxiv_2512_21423

open Complex (I)
open Filter MeasureTheory Real Set
open scoped ContDiff Interval Real Topology

/-! ### 1. Cayley–Klein Bohmian Momentum Matching (§2.2) -/

private lemma lorentzGamma_cos_eq {Θ : ℝ} (hΘ : Θ ∈ Ioo 0 Real.pi) :
    lorentzGamma (Real.cos Θ) = (Real.sin Θ)⁻¹ := by
  change (Real.sqrt (1 - Real.cos Θ ^ 2))⁻¹ = (Real.sin Θ)⁻¹
  rw [show 1 - Real.cos Θ ^ 2 = Real.sin Θ ^ 2 by linarith [Real.sin_sq_add_cos_sq Θ],
    Real.sqrt_sq (Real.sin_pos_of_mem_Ioo hΘ).le]

/-- For $m \neq 0$, $\Theta \in (0, \pi)$, $\cos \Theta \neq 0$, and $\cos \Omega \neq 0$,
`bohmMomentumAngle m Θ Ω` equals `relMomentum m (Real.cos Θ)` iff $\cos \Omega = 1$. -/
theorem bohmMomentumAngle_eq_relMomentum_iff {m Θ Ω : ℝ} (hm : m ≠ 0) (hΘ : Θ ∈ Ioo 0 Real.pi)
    (hcos : Real.cos Θ ≠ 0) (hΩ : Real.cos Ω ≠ 0) :
    bohmMomentumAngle m Θ Ω = relMomentum m (Real.cos Θ) ↔ Real.cos Ω = 1 := by
  change m * (Real.cos Θ / Real.sin Θ) * (Real.cos Ω)⁻¹ =
      lorentzGamma (Real.cos Θ) * m * Real.cos Θ ↔ Real.cos Ω = 1
  rw [lorentzGamma_cos_eq hΘ]
  have hcoef : m * (Real.cos Θ / Real.sin Θ) ≠ 0 :=
    mul_ne_zero hm (div_ne_zero hcos (Real.sin_pos_of_mem_Ioo hΘ).ne')
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, inv_one, mul_one]; ring⟩
  have hmul : m * (Real.cos Θ / Real.sin Θ) * (Real.cos Ω)⁻¹ * Real.cos Ω =
      (Real.sin Θ)⁻¹ * m * Real.cos Θ * Real.cos Ω := congrArg (· * Real.cos Ω) h
  rw [inv_mul_cancel_right₀ hΩ] at hmul
  exact (mul_left_cancel₀ hcoef (by linear_combination hmul :
    m * (Real.cos Θ / Real.sin Θ) * 1 = m * (Real.cos Θ / Real.sin Θ) * Real.cos Ω)).symm

/-! ### 2. Polarized Continuity Equation and Global $L^2$ Inner Product Conservation -/

private lemma hasDerivAt_conj_mul {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ starRingEnd ℂ (f y) * g y)
      (starRingEnd ℂ f' * g x + starRingEnd ℂ (f x) * g') x :=
  (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hf).mul hg

private lemma hasDerivAt_inner_density_time {w : ℝ} {ψ φ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) (hφ : IsMacroDiracSolution w φ) (t s : ℝ) :
    HasDerivAt (fun t' ↦ starRingEnd ℂ (ψ t' s 0) * φ t' s 0 + starRingEnd ℂ (ψ t' s 1) * φ t' s 1)
      (-(starRingEnd ℂ (deriv (ψ t · 0) s) * φ t s 0 + starRingEnd ℂ (ψ t s 0) * deriv (φ t · 0) s -
        (starRingEnd ℂ (deriv (ψ t · 1) s) * φ t s 1 +
          starRingEnd ℂ (ψ t s 1) * deriv (φ t · 1) s))) t := by
  have hψ0 := ((contDiff_slice_time hψ.contDiff s 0).differentiable one_ne_zero t).hasDerivAt
  have hψ1 := ((contDiff_slice_time hψ.contDiff s 1).differentiable one_ne_zero t).hasDerivAt
  have hφ0 := ((contDiff_slice_time hφ.contDiff s 0).differentiable one_ne_zero t).hasDerivAt
  have hφ1 := ((contDiff_slice_time hφ.contDiff s 1).differentiable one_ne_zero t).hasDerivAt
  refine ((hasDerivAt_conj_mul hψ0 hφ0).add (hasDerivAt_conj_mul hψ1 hφ1)).congr_deriv ?_
  have hψd0 : deriv (ψ · s 0) t = -deriv (ψ t · 0) s - I * (w : ℂ) * ψ t s 1 := by
    linear_combination hψ.deriv_zero t s
  have hψd1 : deriv (ψ · s 1) t = deriv (ψ t · 1) s - I * (w : ℂ) * ψ t s 0 := by
    linear_combination hψ.deriv_one t s
  have hφd0 : deriv (φ · s 0) t = -deriv (φ t · 0) s - I * (w : ℂ) * φ t s 1 := by
    linear_combination hφ.deriv_zero t s
  have hφd1 : deriv (φ · s 1) t = deriv (φ t · 1) s - I * (w : ℂ) * φ t s 0 := by
    linear_combination hφ.deriv_one t s
  rw [hψd0, hψd1, hφd0, hφd1]
  simp only [map_sub, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

private lemma hasDerivAt_inner_current_space {w : ℝ} {ψ φ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) (hφ : IsMacroDiracSolution w φ) (t s : ℝ) :
    HasDerivAt (fun s' ↦ starRingEnd ℂ (ψ t s' 0) * φ t s' 0 - starRingEnd ℂ (ψ t s' 1) * φ t s' 1)
      (starRingEnd ℂ (deriv (ψ t · 0) s) * φ t s 0 + starRingEnd ℂ (ψ t s 0) * deriv (φ t · 0) s -
        (starRingEnd ℂ (deriv (ψ t · 1) s) * φ t s 1 +
          starRingEnd ℂ (ψ t s 1) * deriv (φ t · 1) s)) s :=
  (hasDerivAt_conj_mul
    ((contDiff_slice_space hψ.contDiff t 0).differentiable one_ne_zero s).hasDerivAt
    ((contDiff_slice_space hφ.contDiff t 0).differentiable one_ne_zero s).hasDerivAt).sub
    (hasDerivAt_conj_mul
      ((contDiff_slice_space hψ.contDiff t 1).differentiable one_ne_zero s).hasDerivAt
      ((contDiff_slice_space hφ.contDiff t 1).differentiable one_ne_zero s).hasDerivAt)

/-- Polarized local Dirac continuity identity: for any two solutions `ψ, φ` of
`IsMacroDiracSolution w`, $\partial_t (\overline{\psi_-}\varphi_- + \overline{\psi_+}\varphi_+) +
\partial_s (\overline{\psi_-}\varphi_- - \overline{\psi_+}\varphi_+) = 0$. -/
theorem dirac_inner_continuity_eq {w : ℝ} {ψ φ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) (hφ : IsMacroDiracSolution w φ) (t s : ℝ) :
    deriv (fun t' ↦ starRingEnd ℂ (ψ t' s 0) * φ t' s 0 +
        starRingEnd ℂ (ψ t' s 1) * φ t' s 1) t +
      deriv (fun s' ↦ starRingEnd ℂ (ψ t s' 0) * φ t s' 0 -
        starRingEnd ℂ (ψ t s' 1) * φ t s' 1) s = 0 := by
  rw [(hasDerivAt_inner_density_time hψ hφ t s).deriv,
    (hasDerivAt_inner_current_space hψ hφ t s).deriv]; ring

private lemma continuous_deriv_space_comp {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) (i : Fin 2) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s' ↦ ψ p.1 s' i) p.2) := by
  have hf : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Function.uncurry ψ p i) := contDiff_pi.mp hψ i
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s' ↦ ψ p.1 s' i) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ Function.uncurry ψ q i) p (0, 1) := by
    ext ⟨t, s⟩; exact ((((hf.differentiable one_ne_zero (t, s)).hasFDerivAt.comp s
      (hasFDerivAt_prodMk_right t s)).hasDerivAt).congr_deriv (by simp)).deriv
  rw [heq]; exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Global conservation of `spinorL2Inner (ψ t) (φ t)` for two classical Dirac solutions with
uniform Gaussian spatial decay on `[0, t]`. -/
theorem spinorL2Inner_const_of_isMacroDiracSolution {w : ℝ} {ψ φ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) (hφ : IsMacroDiracSolution w φ) {t b C : ℝ}
    (hb : 0 < b) (hC : 0 < C)
    (hψ_bd : ∀ τ ∈ Set.uIcc 0 t, ∀ s : ℝ, ∀ i : Fin 2, ‖ψ τ s i‖ ≤ C * Real.exp (-b * s ^ 2))
    (hφ_bd : ∀ τ ∈ Set.uIcc 0 t, ∀ s : ℝ, ∀ i : Fin 2, ‖φ τ s i‖ ≤ C * Real.exp (-b * s ^ 2)) :
    spinorL2Inner (ψ t) (φ t) = spinorL2Inner (ψ 0) (φ 0) := by
  let ρ (τ s : ℝ) : ℂ := starRingEnd ℂ (ψ τ s 0) * φ τ s 0 + starRingEnd ℂ (ψ τ s 1) * φ τ s 1
  let J (τ s : ℝ) : ℂ := starRingEnd ℂ (ψ τ s 0) * φ τ s 0 - starRingEnd ℂ (ψ τ s 1) * φ τ s 1
  let ρt (s τ : ℝ) : ℂ :=
    -(starRingEnd ℂ (deriv (ψ τ · 0) s) * φ τ s 0 + starRingEnd ℂ (ψ τ s 0) * deriv (φ τ · 0) s -
      (starRingEnd ℂ (deriv (ψ τ · 1) s) * φ τ s 1 + starRingEnd ℂ (ψ τ s 1) * deriv (φ τ · 1) s))
  have hcψ (i : Fin 2) := (contDiff_pi.mp hψ.contDiff i).continuous
  have hcφ (i : Fin 2) := (contDiff_pi.mp hφ.contDiff i).continuous
  have hsw : Continuous fun p : ℝ × ℝ ↦ (p.2, p.1) := continuous_snd.prodMk continuous_fst
  have hρ_cont : Continuous (Function.uncurry (fun s τ ↦ ρ τ s)) :=
    (((continuous_star.comp (hcψ 0)).mul (hcφ 0)).add
      ((continuous_star.comp (hcψ 1)).mul (hcφ 1))).comp hsw
  have hρt_cont : Continuous (Function.uncurry ρt) :=
    (((((continuous_star.comp (continuous_deriv_space_comp hψ.contDiff 0)).mul (hcφ 0)).add
      ((continuous_star.comp (hcψ 0)).mul (continuous_deriv_space_comp hφ.contDiff 0))).sub
      (((continuous_star.comp (continuous_deriv_space_comp hψ.contDiff 1)).mul (hcφ 1)).add
        ((continuous_star.comp (hcψ 1)).mul
          (continuous_deriv_space_comp hφ.contDiff 1)))).comp hsw).neg
  have hJ_cont (s : ℝ) : Continuous (fun τ ↦ J τ s) :=
    (((continuous_star.comp ((hcψ 0).comp (continuous_id.prodMk continuous_const))).mul
      ((hcφ 0).comp (continuous_id.prodMk continuous_const))).sub
      ((continuous_star.comp ((hcψ 1).comp (continuous_id.prodMk continuous_const))).mul
        ((hcφ 1).comp (continuous_id.prodMk continuous_const))))
  have hcomp_bd : ∀ τ ∈ uIcc 0 t, ∀ (s : ℝ) (i : Fin 2),
      ‖starRingEnd ℂ (ψ τ s i) * φ τ s i‖ ≤ C ^ 2 * Real.exp (-2 * b * s ^ 2) := fun τ hτ s i ↦ by
    rw [norm_mul, Complex.norm_conj]
    calc ‖ψ τ s i‖ * ‖φ τ s i‖
        ≤ (C * Real.exp (-b * s ^ 2)) * (C * Real.exp (-b * s ^ 2)) :=
          mul_le_mul (hψ_bd τ hτ s i) (hφ_bd τ hτ s i) (norm_nonneg _) (by positivity)
      _ = C ^ 2 * Real.exp (-2 * b * s ^ 2) := by
          rw [show (C * Real.exp (-b * s ^ 2)) * (C * Real.exp (-b * s ^ 2)) =
              C ^ 2 * (Real.exp (-b * s ^ 2) * Real.exp (-b * s ^ 2)) by ring,
            ← Real.exp_add, show -b * s ^ 2 + -b * s ^ 2 = -2 * b * s ^ 2 by ring]
  have hdiff_R (R : ℝ) :
      ‖(∫ s in (-R)..R, ρ t s) - (∫ s in (-R)..R, ρ 0 s)‖ ≤
        |t| * (4 * C ^ 2 * Real.exp ((-2 * b) * R ^ 2)) := by
    have hder (τ : ℝ) : HasDerivAt (fun τ' ↦ ∫ s in (-R)..R, ρ τ' s) (J τ (-R) - J τ R) τ := by
      refine (hasDerivAt_moving_integral hρ_cont hρt_cont
        (fun s τ' ↦ hasDerivAt_inner_density_time hψ hφ τ' s)
        (hasDerivAt_const τ (-R)) (hasDerivAt_const τ R)).congr_deriv ?_
      have hftc : (∫ s in (-R)..R, ρt s τ) = J τ (-R) - J τ R := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ -J τ s)
          (fun s _ ↦ (hasDerivAt_inner_current_space hψ hφ τ s).neg)
          ((hρt_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]; ring
      simpa using hftc
    have hJ_bd : ∀ τ ∈ uIcc 0 t,
        ‖J τ (-R) - J τ R‖ ≤ 4 * C ^ 2 * Real.exp ((-2 * b) * R ^ 2) := fun τ hτ ↦ by
      have hJs (s : ℝ) : ‖J τ s‖ ≤ 2 * C ^ 2 * Real.exp (-2 * b * s ^ 2) :=
        (norm_sub_le _ _).trans (by linarith [hcomp_bd τ hτ s 0, hcomp_bd τ hτ s 1])
      have h1 := hJs (-R); rw [neg_sq] at h1
      rw [show (-2 * b) * R ^ 2 = -2 * b * R ^ 2 by ring]
      exact (norm_sub_le (J τ (-R)) (J τ R)).trans (by linarith [hJs R])
    rw [(intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hder τ)
      (((hJ_cont (-R)).sub (hJ_cont R)).intervalIntegrable 0 t)).symm]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (fun τ hτ ↦
      hJ_bd τ (uIoc_subset_uIcc hτ))).trans_eq (by rw [sub_zero]; ring)
  have hint (τ : ℝ) (hτ : τ ∈ uIcc 0 t) : Integrable (fun s ↦ ρ τ s) := by
    have hdom : Integrable (fun s : ℝ ↦ (2 * C ^ 2) * Real.exp (-(2 * b) * s ^ 2)) :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * b)).const_mul (2 * C ^ 2)
    refine hdom.mono' (hρ_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun s ↦ ?_)
    rw [show -(2 * b) * s ^ 2 = -2 * b * s ^ 2 by ring]
    exact (norm_add_le _ _).trans (by linarith [hcomp_bd τ hτ s 0, hcomp_bd τ hτ s 1])
  have htend_t := intervalIntegral_tendsto_integral (hint t right_mem_uIcc)
    tendsto_neg_atTop_atBot tendsto_id
  have htend_0 := intervalIntegral_tendsto_integral (hint 0 left_mem_uIcc)
    tendsto_neg_atTop_atBot tendsto_id
  have htend_zero : Tendsto (fun R : ℝ ↦ (∫ s in (-R)..R, ρ t s) - ∫ s in (-R)..R, ρ 0 s)
      atTop (𝓝 0) := by
    have hbd_lim : Tendsto (fun R : ℝ ↦ |t| * (4 * C ^ 2 * Real.exp ((-2 * b) * R ^ 2)))
        atTop (𝓝 0) := by
      have hpow : Tendsto (fun R : ℝ ↦ (-2 * b) * R ^ 2) atTop atBot :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop_of_neg (by linarith)
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hpow))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_R hbd_lim)
  exact sub_eq_zero.mp (tendsto_nhds_unique (htend_t.sub htend_0) htend_zero)

/-! ### 3. Gaussian Decay Propagation and $C^2$ / Commutator Identities along `diracBesselSmooth` -/

private lemma abs_sub_le_of_mem_uIcc {s τ T σ : ℝ} (hτ : |τ| ≤ T)
    (hσ : σ ∈ uIcc (s - τ) (s + τ)) : |s - σ| ≤ T := by
  rcases abs_le.mp hτ with ⟨h1, h2⟩
  rcases Set.mem_uIcc.mp hσ with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;>
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma cone_arg_mem_Icc {w τ T s σ : ℝ} (hT : 0 ≤ T) (hτ : |τ| ≤ T) (hσ : |s - σ| ≤ T) :
    w ^ 2 * (τ ^ 2 - (s - σ) ^ 2) ∈ Icc (-(w ^ 2 * T ^ 2)) (w ^ 2 * T ^ 2) := by
  have ht2 : τ ^ 2 ≤ T ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hT])
  have hs2 : (s - σ) ^ 2 ≤ T ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hT])
  constructor <;> nlinarith [sq_nonneg w, sq_nonneg τ, sq_nonneg (s - σ)]

/-- Propagation of Gaussian spatial decay along `diracBesselSmooth` on $|t| \le T$. -/
theorem norm_diracBesselSmooth_le_exp (w : ℝ) {ψ₀ : ℝ → Fin 2 → ℂ} {b C : ℝ} (hb : 0 < b)
    (hψ₀ : ∀ s : ℝ, ∀ i : Fin 2, ‖ψ₀ s i‖ ≤ C * Real.exp (-b * s ^ 2)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C' > 0, ∀ τ : ℝ, |τ| ≤ T → ∀ s : ℝ, ∀ i : Fin 2,
      ‖diracBesselSmooth w ψ₀ τ s i‖ ≤ C' * Real.exp (-(b / 2) * s ^ 2) := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg (ψ₀ 0 0)).trans (hψ₀ 0 0)
  have hK (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ Icc (-(w ^ 2 * T ^ 2)) (w ^ 2 * T ^ 2), ‖Real.besselJReduced n u‖ ≤ M := by
    have hc : ContinuousOn (fun x ↦ ‖Real.besselJReduced n x‖)
        (Icc (-(w ^ 2 * T ^ 2)) (w ^ 2 * T ^ 2)) :=
      (Real.contDiff_besselJReduced n).continuous.norm.continuousOn
    obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, by nlinarith [sq_nonneg w, sq_nonneg T], by nlinarith [sq_nonneg w, sq_nonneg T]⟩ hc
    exact ⟨max ‖Real.besselJReduced n u₀‖ 0, le_max_right _ _,
      fun u hu ↦ (isMaxOn_iff.mp hu₀ u hu).trans (le_max_left _ _)⟩
  obtain ⟨M₀, hM₀, hB₀⟩ := hK 0; obtain ⟨M₁, hM₁, hB₁⟩ := hK 1
  let K : ℝ := (C + 1) * Real.exp (b * T ^ 2) *
    (1 + (w ^ 2 / 4) * M₁ * (2 * T) * (2 * T) + (|w| / 2) * M₀ * (2 * T))
  refine ⟨K, by positivity, fun τ hτ s i ↦ ?_⟩
  have hshift : ∀ x : ℝ, |s - x| ≤ T → Real.exp (-b * x ^ 2) ≤
      Real.exp (b * T ^ 2) * Real.exp (-(b / 2) * s ^ 2) := fun x hx ↦ by
    have h1 : (s - x) ^ 2 ≤ T ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hT])
    have hs2 : s ^ 2 ≤ 2 * x ^ 2 + 2 * T ^ 2 := by nlinarith [sq_nonneg (s - 2 * x)]
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hcomp : ∀ (ε : ℝ) (_ : ε = 1 ∨ ε = -1) (u v : ℝ → ℂ)
      (hu : ∀ x, ‖u x‖ ≤ C * Real.exp (-b * x ^ 2))
      (hv : ∀ x, ‖v x‖ ≤ C * Real.exp (-b * x ^ 2)),
      ‖diracBesselSmoothComp w ε u v τ s‖ ≤ K * Real.exp (-(b / 2) * s ^ 2) :=
    fun ε hε u v hu hv ↦ by
    have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
    have hbd_lead : ‖u (s - ε * τ)‖ ≤ C * Real.exp (b * T ^ 2) * Real.exp (-(b / 2) * s ^ 2) :=
      (hu (s - ε * τ)).trans <| by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (hshift _ (by simpa [sub_sub_cancel, abs_mul, hε_abs] using hτ)) hC0
    have hlen : |(s + τ) - (s - τ)| ≤ 2 * T := by
      rw [show (s + τ) - (s - τ) = 2 * τ by ring, abs_mul, abs_of_pos two_pos]; linarith
    have hu_cone : ∀ σ ∈ Ι (s - τ) (s + τ),
        ‖((Real.besselJReduced 1 (w ^ 2 * (τ ^ 2 - (s - σ) ^ 2)) * (τ + ε * (s - σ)) : ℝ) : ℂ) *
          u σ‖ ≤ M₁ * (2 * T) * (C * Real.exp (b * T ^ 2) * Real.exp (-(b / 2) * s ^ 2)) :=
      fun σ hσ ↦ by
        have hσ_abs := abs_sub_le_of_mem_uIcc hτ (uIoc_subset_uIcc hσ)
        have hlin : |τ + ε * (s - σ)| ≤ 2 * T :=
          (abs_add_le _ _).trans (by rw [abs_mul, hε_abs, one_mul]; linarith)
        have huσ : ‖u σ‖ ≤ C * Real.exp (b * T ^ 2) * Real.exp (-(b / 2) * s ^ 2) :=
          (hu σ).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hshift σ hσ_abs) hC0)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (mul_le_mul (hB₁ _ (cone_arg_mem_Icc hT hτ hσ_abs)) hlin
          (abs_nonneg _) hM₁) huσ (norm_nonneg _) (by positivity)
    have hv_cone : ∀ σ ∈ Ι (s - τ) (s + τ),
        ‖(Real.besselJReduced 0 (w ^ 2 * (τ ^ 2 - (s - σ) ^ 2)) : ℂ) * v σ‖ ≤
          M₀ * (C * Real.exp (b * T ^ 2) * Real.exp (-(b / 2) * s ^ 2)) := fun σ hσ ↦ by
      have hσ_abs := abs_sub_le_of_mem_uIcc hτ (uIoc_subset_uIcc hσ)
      have hvσ : ‖v σ‖ ≤ C * Real.exp (b * T ^ 2) * Real.exp (-(b / 2) * s ^ 2) :=
        (hv σ).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hshift σ hσ_abs) hC0)
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hB₀ _ (cone_arg_mem_Icc hT hτ hσ_abs)) hvσ (norm_nonneg _) hM₀
    have hI₁ := (intervalIntegral.norm_integral_le_of_norm_le_const hu_cone).trans
      (mul_le_mul_of_nonneg_left hlen (by positivity))
    have hI₀ := (intervalIntegral.norm_integral_le_of_norm_le_const hv_cone).trans
      (mul_le_mul_of_nonneg_left hlen (by positivity))
    have hnw1 : ‖((w ^ 2 / 4 : ℝ) : ℂ)‖ = w ^ 2 / 4 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnw0 : ‖I * (w : ℂ) / 2‖ = |w| / 2 := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_ofNat]
    have htri : ‖diracBesselSmoothComp w ε u v τ s‖ ≤ ‖u (s - ε * τ)‖ +
        ‖((w ^ 2 / 4 : ℝ) : ℂ)‖ * ‖∫ σ in (s - τ)..(s + τ),
          ((Real.besselJReduced 1 (w ^ 2 * (τ ^ 2 - (s - σ) ^ 2)) * (τ + ε * (s - σ)) : ℝ) : ℂ) *
            u σ‖ +
        ‖I * (w : ℂ) / 2‖ * ‖∫ σ in (s - τ)..(s + τ),
          (Real.besselJReduced 0 (w ^ 2 * (τ ^ 2 - (s - σ) ^ 2)) : ℂ) * v σ‖ := by
      rw [diracBesselSmoothComp_def]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_) <;> rw [norm_mul]
    have hC_le : C ≤ C + 1 := by linarith
    refine htri.trans ?_; rw [hnw1, hnw0]
    calc ‖u (s - ε * τ)‖ + (w ^ 2 / 4) * ‖_‖ + (|w| / 2) * ‖_‖
        ≤ C * Real.exp (b * T ^ 2) * Real.exp (-(b / 2) * s ^ 2) +
            (w ^ 2 / 4) * (M₁ * (2 * T) *
              (C * Real.exp (b * T ^ 2) * Real.exp (-(b / 2) * s ^ 2)) * (2 * T)) +
            (|w| / 2) * (M₀ * (C * Real.exp (b * T ^ 2) * Real.exp (-(b / 2) * s ^ 2)) *
              (2 * T)) :=
          add_le_add (add_le_add hbd_lead (mul_le_mul_of_nonneg_left hI₁ (by positivity)))
            (mul_le_mul_of_nonneg_left hI₀ (by positivity))
      _ = C * Real.exp (b * T ^ 2) *
            (1 + (w ^ 2 / 4) * M₁ * (2 * T) * (2 * T) + (|w| / 2) * M₀ * (2 * T)) *
            Real.exp (-(b / 2) * s ^ 2) := by ring
      _ ≤ K * Real.exp (-(b / 2) * s ^ 2) := by dsimp only [K]; gcongr
  fin_cases i
  · exact hcomp 1 (Or.inl rfl) (ψ₀ · 0) (ψ₀ · 1) (hψ₀ · 0) (hψ₀ · 1)
  · exact hcomp (-1) (Or.inr rfl) (ψ₀ · 1) (ψ₀ · 0) (hψ₀ · 1) (hψ₀ · 0)

private lemma contDiff_cone_integral_two {F : ℝ × ℝ → ℝ} {g : ℝ → ℂ}
    (hF : ContDiff ℝ 2 F) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
      ∫ σ in (p.2 - p.1)..(p.2 + p.1), (F (p.1, p.2 - σ) : ℂ) * g σ) := by
  have heq : (fun p : ℝ × ℝ ↦ ∫ σ in (p.2 - p.1)..(p.2 + p.1), (F (p.1, p.2 - σ) : ℂ) * g σ) =
      fun p : ℝ × ℝ ↦ p.1 • ∫ u in (-1 : ℝ)..1, (F (p.1, -p.1 * u) : ℂ) * g (p.1 * u + p.2) := by
    ext ⟨t, s⟩
    have hsmul := intervalIntegral.smul_integral_comp_mul_add (a := -1) (b := 1)
      (f := fun σ ↦ (F (t, s - σ) : ℂ) * g σ) t s
    rw [show t * (-1) + s = s - t by ring, show t * 1 + s = s + t by ring] at hsmul
    exact hsmul.symm.trans (congrArg (t • ·) <| intervalIntegral.integral_congr fun u _ ↦ by
      rw [show s - (t * u + s) = -t * u by ring])
  have hFc : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ ↦ F (q.1.1, -q.1.1 * q.2)) := by fun_prop
  have hgc : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ ↦ g (q.1.1 * q.2 + q.1.2)) := by fun_prop
  rw [heq]; exact contDiff_fst.smul
    ((Complex.ofRealCLM.contDiff.comp hFc).mul hgc).parametric_intervalIntegral

/-- If $\psi_0 \in C^2(\mathbb{R}, \mathbb{C}^2)$, then `diracBesselSmooth w ψ₀` is globally
$C^2$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_diracBesselSmooth_two (w : ℝ) {ψ₀ : ℝ → Fin 2 → ℂ} (hψ₀ : ContDiff ℝ 2 ψ₀) :
    ContDiff ℝ 2 (Function.uncurry (diracBesselSmooth w ψ₀)) := by
  have hcomp (ε : ℝ) {u v : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
      ContDiff ℝ 2 (Function.uncurry (diracBesselSmoothComp w ε u v)) := by
    have hB0 : ContDiff ℝ 2 (Real.besselJReduced 0) :=
      (Real.contDiff_besselJReduced 0).of_le (by simp)
    have hB1 : ContDiff ℝ 2 (Real.besselJReduced 1) :=
      (Real.contDiff_besselJReduced 1).of_le (by simp)
    have hK₀ : ContDiff ℝ 2
        (fun p : ℝ × ℝ ↦ Real.besselJReduced 0 (w ^ 2 * (p.1 ^ 2 - p.2 ^ 2))) := by fun_prop
    have hKε : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
        Real.besselJReduced 1 (w ^ 2 * (p.1 ^ 2 - p.2 ^ 2)) * (p.1 + ε * p.2)) := by fun_prop
    exact ((hu.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst))).sub
      (contDiff_const.mul (contDiff_cone_integral_two hKε hu))).sub
      (contDiff_const.mul (contDiff_cone_integral_two hK₀ hv))
  exact contDiff_pi.mpr (Fin.forall_fin_two.mpr
    ⟨hcomp 1 (contDiff_pi.mp hψ₀ 0) (contDiff_pi.mp hψ₀ 1),
     hcomp (-1) (contDiff_pi.mp hψ₀ 1) (contDiff_pi.mp hψ₀ 0)⟩)

private lemma contDiff_partial_time_one {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ f (τ, p.2)) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ f (τ, p.2)) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ f p (1, 0) := by
    ext ⟨t, s⟩; exact ((((hf.differentiable (by decide) (t, s)).hasFDerivAt.comp t
      (hasFDerivAt_prodMk_left t s)).hasDerivAt).congr_deriv (by simp)).deriv
  rw [heq]; exact (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

private lemma contDiff_partial_space_one {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun σ ↦ f (p.1, σ)) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun σ ↦ f (p.1, σ)) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1) := by
    ext ⟨t, s⟩; exact ((((hf.differentiable (by decide) (t, s)).hasFDerivAt.comp s
      (hasFDerivAt_prodMk_right t s)).hasDerivAt).congr_deriv (by simp)).deriv
  rw [heq]; exact (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

private lemma deriv_time_space_eq_space_time {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f) (t s : ℝ) :
    deriv (fun τ ↦ deriv (fun σ ↦ f (τ, σ)) s) t =
      deriv (fun σ ↦ deriv (fun τ ↦ f (τ, σ)) t) s := by
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h1 : ∀ y : ℝ × ℝ, HasFDerivAt f (fderiv ℝ f y) y :=
    fun y ↦ (hf.differentiable (by decide) y).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (t, s)) (t, s) :=
    (hDf.differentiable one_ne_zero (t, s)).hasFDerivAt
  have hts : HasDerivAt (fun τ ↦ deriv (fun σ ↦ f (τ, σ)) s)
      (fderiv ℝ (fderiv ℝ f) (t, s) (1, 0) (0, 1)) t := by
    refine (((ContinuousLinearMap.apply ℝ ℂ (0, 1)).hasFDerivAt.comp_hasDerivAt t
      ((h2.comp t (hasFDerivAt_prodMk_left t s)).hasDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ ?_)).congr_deriv (by simp)
    have hd : HasDerivAt (fun σ ↦ f (τ, σ)) (fderiv ℝ f (τ, s) (0, 1)) s :=
      (((h1 (τ, s)).comp s (hasFDerivAt_prodMk_right τ s)).hasDerivAt).congr_deriv (by simp)
    simpa only [Function.comp_apply, ContinuousLinearMap.apply_apply] using hd.deriv
  have hst : HasDerivAt (fun σ ↦ deriv (fun τ ↦ f (τ, σ)) t)
      (fderiv ℝ (fderiv ℝ f) (t, s) (0, 1) (1, 0)) s := by
    refine (((ContinuousLinearMap.apply ℝ ℂ (1, 0)).hasFDerivAt.comp_hasDerivAt s
      ((h2.comp s (hasFDerivAt_prodMk_right t s)).hasDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun σ ↦ ?_)).congr_deriv (by simp)
    have hd : HasDerivAt (fun τ ↦ f (τ, σ)) (fderiv ℝ f (t, σ) (1, 0)) t :=
      (((h1 (t, σ)).comp t (hasFDerivAt_prodMk_left t σ)).hasDerivAt).congr_deriv (by simp)
    simpa only [Function.comp_apply, ContinuousLinearMap.apply_apply] using hd.deriv
  rw [hts.deriv, hst.deriv, second_derivative_symmetric h1 h2 (1, 0) (0, 1)]

private lemma isMacroDiracSolution_momentumOpSpinor {w : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) (hψ2 : ContDiff ℝ 2 (Function.uncurry ψ)) :
    IsMacroDiracSolution w (fun t s ↦ momentumOpSpinor 1 (ψ t) s) := by
  have hf (i : Fin 2) : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ψ p.1 p.2 i) := contDiff_pi.mp hψ2 i
  have hcont : ContDiff ℝ 1 (Function.uncurry (fun t s ↦ momentumOpSpinor 1 (ψ t) s)) := by
    refine contDiff_pi.mpr fun i ↦ ?_; dsimp only [Function.uncurry]
    have heq : (fun p : ℝ × ℝ ↦ momentumOpSpinor 1 (ψ p.1) p.2 i) =
        fun p : ℝ × ℝ ↦ (-I) * deriv (fun σ ↦ ψ p.1 σ i) p.2 := by
      ext p; simp only [momentumOpSpinor_apply, momentumOp_def, Complex.ofReal_one, mul_one]
    rw [heq]; exact contDiff_const.mul (contDiff_partial_space_one (hf i))
  rw [isMacroDiracSolution_iff_components]; refine ⟨hcont, fun t s ↦ ?_⟩
  have hdt (i : Fin 2) : HasDerivAt (fun τ ↦ deriv (ψ τ · i) s)
      (deriv (fun τ ↦ deriv (ψ τ · i) s) t) t :=
    ((contDiff_partial_space_one (hf i)).comp (contDiff_id.prodMk contDiff_const)
      |>.differentiable one_ne_zero t).hasDerivAt
  have hds (i : Fin 2) : HasDerivAt (fun σ ↦ deriv (ψ t · i) σ)
      (deriv (fun σ ↦ deriv (ψ t · i) σ) s) s :=
    ((contDiff_partial_space_one (hf i)).comp (contDiff_const.prodMk contDiff_id)
      |>.differentiable one_ne_zero s).hasDerivAt
  have hd0 : HasDerivAt
      (fun σ ↦ deriv (fun τ ↦ ψ (τ, σ).1 (τ, σ).2 0) t + deriv (fun x ↦ ψ t x 0) σ)
      (deriv (fun σ ↦ deriv (fun τ ↦ ψ (τ, σ).1 (τ, σ).2 0) t) s +
        deriv (fun σ ↦ deriv (fun x ↦ ψ t x 0) σ) s) s :=
    (((contDiff_partial_time_one (hf 0)).comp (contDiff_const.prodMk contDiff_id)
      |>.differentiable one_ne_zero s).hasDerivAt).add (hds 0)
  have hd1 : HasDerivAt
      (fun σ ↦ deriv (fun τ ↦ ψ (τ, σ).1 (τ, σ).2 1) t - deriv (fun x ↦ ψ t x 1) σ)
      (deriv (fun σ ↦ deriv (fun τ ↦ ψ (τ, σ).1 (τ, σ).2 1) t) s -
        deriv (fun σ ↦ deriv (fun x ↦ ψ t x 1) σ) s) s :=
    (((contDiff_partial_time_one (hf 1)).comp (contDiff_const.prodMk contDiff_id)
      |>.differentiable one_ne_zero s).hasDerivAt).sub (hds 1)
  have hrel0 := (hd0.congr_of_eventuallyEq (Eventually.of_forall fun σ ↦
    (hψ.deriv_zero t σ).symm)).unique
    (((contDiff_slice_space hψ.contDiff t 1).differentiable one_ne_zero s).hasDerivAt.const_mul _)
  have hrel1 := (hd1.congr_of_eventuallyEq (Eventually.of_forall fun σ ↦
    (hψ.deriv_one t σ).symm)).unique
    (((contDiff_slice_space hψ.contDiff t 0).differentiable one_ne_zero s).hasDerivAt.const_mul _)
  rw [← deriv_time_space_eq_space_time (hf 0) t s] at hrel0
  rw [← deriv_time_space_eq_space_time (hf 1) t s] at hrel1
  simp only [momentumOpSpinor_apply, momentumOp_def, Complex.ofReal_one, mul_one]
  rw [((hdt 0).const_mul (-I)).deriv, ((hds 0).const_mul (-I)).deriv,
    ((hdt 1).const_mul (-I)).deriv, ((hds 1).const_mul (-I)).deriv]
  exact ⟨by linear_combination -I * hrel0, by linear_combination -I * hrel1⟩

private lemma isMacroDiracSolution_time_deriv {w : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) (hψ2 : ContDiff ℝ 2 (Function.uncurry ψ)) :
    IsMacroDiracSolution w (fun t s i ↦ I * deriv (fun t' ↦ ψ t' s i) t) := by
  have hf (i : Fin 2) : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ψ p.1 p.2 i) := contDiff_pi.mp hψ2 i
  have hcont : ContDiff ℝ 1 (Function.uncurry (fun t s i ↦ I * deriv (ψ · s i) t)) :=
    contDiff_pi.mpr fun i ↦ contDiff_const.mul (contDiff_partial_time_one (hf i))
  rw [isMacroDiracSolution_iff_components]; refine ⟨hcont, fun t s ↦ ?_⟩
  have hdt (i : Fin 2) : HasDerivAt (fun τ ↦ deriv (ψ τ · i) s)
      (deriv (fun τ ↦ deriv (ψ τ · i) s) t) t :=
    ((contDiff_partial_space_one (hf i)).comp (contDiff_id.prodMk contDiff_const)
      |>.differentiable one_ne_zero t).hasDerivAt
  have hdt' (i : Fin 2) : HasDerivAt (fun τ ↦ deriv (ψ · s i) τ)
      (deriv (fun τ ↦ deriv (ψ · s i) τ) t) t :=
    ((contDiff_partial_time_one (hf i)).comp (contDiff_id.prodMk contDiff_const)
      |>.differentiable one_ne_zero t).hasDerivAt
  have hds' (i : Fin 2) : HasDerivAt (fun σ ↦ deriv (ψ · σ i) t)
      (deriv (fun σ ↦ deriv (ψ · σ i) t) s) s :=
    ((contDiff_partial_time_one (hf i)).comp (contDiff_const.prodMk contDiff_id)
      |>.differentiable one_ne_zero s).hasDerivAt
  have hrel0 := (((hdt' 0).add (hdt 0)).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ (hψ.deriv_zero τ s).symm)).unique
    (((contDiff_slice_time hψ.contDiff s 1).differentiable one_ne_zero t).hasDerivAt.const_mul _)
  have hrel1 := (((hdt' 1).sub (hdt 1)).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ (hψ.deriv_one τ s).symm)).unique
    (((contDiff_slice_time hψ.contDiff s 0).differentiable one_ne_zero t).hasDerivAt.const_mul _)
  rw [deriv_time_space_eq_space_time (hf 0) t s] at hrel0
  rw [deriv_time_space_eq_space_time (hf 1) t s] at hrel1
  rw [((hdt' 0).const_mul I).deriv, ((hds' 0).const_mul I).deriv,
    ((hdt' 1).const_mul I).deriv, ((hds' 1).const_mul I).deriv]
  exact ⟨by linear_combination I * hrel0, by linear_combination I * hrel1⟩

private lemma contDiff_momentumOpSpinor_one {ψ₀ : ℝ → Fin 2 → ℂ} (hψ₀ : ContDiff ℝ 2 ψ₀) :
    ContDiff ℝ 1 (momentumOpSpinor 1 ψ₀) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have hderiv : ContDiff ℝ 1 (deriv (fun s ↦ ψ₀ s i)) := by
    rw [show deriv (fun s ↦ ψ₀ s i) = fun s ↦ fderiv ℝ (fun s' ↦ ψ₀ s' i) s 1 from rfl]
    exact ((contDiff_pi.mp hψ₀ i).fderiv_right (by norm_num)).clm_apply contDiff_const
  have heq : (fun x ↦ momentumOpSpinor 1 ψ₀ x i) = fun x ↦ (-I) * deriv (fun s ↦ ψ₀ s i) x :=
    funext fun x ↦ by simp only [momentumOpSpinor_apply, momentumOp_def, Complex.ofReal_one,
      mul_one]
  rw [heq]
  exact contDiff_const.mul hderiv

private lemma contDiff_diracHamiltonianOp_one (w : ℝ) {ψ₀ : ℝ → Fin 2 → ℂ}
    (hψ₀ : ContDiff ℝ 2 ψ₀) : ContDiff ℝ 1 (diracHamiltonianOp 1 w ψ₀) := by
  have hm := contDiff_momentumOpSpinor_one hψ₀
  refine contDiff_pi.mpr (Fin.forall_fin_two.mpr
    ⟨(contDiff_pi.mp hm 0).add (contDiff_const.mul ((contDiff_pi.mp hψ₀ 1).of_le (by simp))),
     (contDiff_const.mul ((contDiff_pi.mp hψ₀ 0).of_le (by simp))).sub (contDiff_pi.mp hm 1)⟩)

private lemma diracHamiltonianOp_eq_I_mul_deriv_time {w : ℝ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsMacroDiracSolution w ψ) (t s : ℝ) :
    diracHamiltonianOp 1 w (ψ t) s = fun i ↦ I * deriv (fun t' ↦ ψ t' s i) t := by
  ext i; fin_cases i
  · have hz := congrArg (I * ·) (hψ.deriv_zero t s)
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_neg, Complex.I_mul_I] at hz
    change -I * (1 : ℂ) * deriv (ψ t · 0) s + (w : ℂ) * ψ t s 1 = I * deriv (ψ · s 0) t
    linear_combination -hz
  · have hz := congrArg (I * ·) (hψ.deriv_one t s)
    rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_neg, Complex.I_mul_I] at hz
    change (w : ℂ) * ψ t s 0 - (-I * (1 : ℂ) * deriv (ψ t · 1) s) = I * deriv (ψ · s 1) t
    linear_combination -hz

/-- Commutation of `momentumOpSpinor 1` with the smooth Dirac propagator `diracBesselSmooth w`. -/
theorem momentumOpSpinor_diracBesselSmooth (w : ℝ) {ψ₀ : ℝ → Fin 2 → ℂ} (hψ₀ : ContDiff ℝ 2 ψ₀)
    (t s : ℝ) :
    momentumOpSpinor 1 (diracBesselSmooth w ψ₀ t) s =
      diracBesselSmooth w (momentumOpSpinor 1 ψ₀) t s := by
  have hψ := isMacroDiracSolution_diracBesselSmooth w (hψ₀.of_le (by simp))
  have hsol1 := isMacroDiracSolution_momentumOpSpinor hψ (contDiff_diracBesselSmooth_two w hψ₀)
  have hsol2 := isMacroDiracSolution_diracBesselSmooth w (contDiff_momentumOpSpinor_one hψ₀)
  have h0 : (fun σ ↦ momentumOpSpinor 1 (diracBesselSmooth w ψ₀ 0) σ) =
      diracBesselSmooth w (momentumOpSpinor 1 ψ₀) 0 := by
    have hinit : diracBesselSmooth w ψ₀ 0 = ψ₀ := funext (diracBesselSmooth_zero w ψ₀)
    ext σ; rw [hinit, diracBesselSmooth_zero]
  exact dirac_cauchy_unique hsol1 hsol2 h0 t s

/-- Commutation of `diracHamiltonianOp 1 w` with the smooth Dirac propagator
`diracBesselSmooth w`. -/
theorem diracHamiltonianOp_diracBesselSmooth (w : ℝ) {ψ₀ : ℝ → Fin 2 → ℂ} (hψ₀ : ContDiff ℝ 2 ψ₀)
    (t s : ℝ) :
    diracHamiltonianOp 1 w (diracBesselSmooth w ψ₀ t) s =
      diracBesselSmooth w (diracHamiltonianOp 1 w ψ₀) t s := by
  have hψ := isMacroDiracSolution_diracBesselSmooth w (hψ₀.of_le (by simp))
  have hψ2 := contDiff_diracBesselSmooth_two w hψ₀
  have hsol1 :
      IsMacroDiracSolution w (fun τ σ ↦ diracHamiltonianOp 1 w (diracBesselSmooth w ψ₀ τ) σ) := by
    have heq : (fun τ σ ↦ diracHamiltonianOp 1 w (diracBesselSmooth w ψ₀ τ) σ) =
        fun τ σ i ↦ I * deriv (fun τ' ↦ diracBesselSmooth w ψ₀ τ' σ i) τ := by
      ext τ σ i; exact congrFun (diracHamiltonianOp_eq_I_mul_deriv_time hψ τ σ) i
    rw [heq]; exact isMacroDiracSolution_time_deriv hψ hψ2
  have hsol2 := isMacroDiracSolution_diracBesselSmooth w (contDiff_diracHamiltonianOp_one w hψ₀)
  have h0 : (fun σ ↦ diracHamiltonianOp 1 w (diracBesselSmooth w ψ₀ 0) σ) =
      diracBesselSmooth w (diracHamiltonianOp 1 w ψ₀) 0 := by
    have hinit : diracBesselSmooth w ψ₀ 0 = ψ₀ := funext (diracBesselSmooth_zero w ψ₀)
    ext σ; rw [hinit, diracBesselSmooth_zero]
  exact dirac_cauchy_unique hsol1 hsol2 h0 t s

/-! ### 4. All-Time Conservation of Norm, Expected Momentum, and Expected Energy -/

private def scalarGaussianPacket' (σ k₀ s : ℝ) : ℂ :=
  (gaussianAmp σ s : ℂ) * Complex.exp (I * (k₀ : ℂ) * (s : ℂ))

private lemma abs_le_abs_of_mem_uIcc {t τ : ℝ} (hτ : τ ∈ uIcc 0 t) : |τ| ≤ |t| := by
  rcases le_total 0 t with ht | ht <;> [rw [uIcc_of_le ht] at hτ; rw [uIcc_of_ge ht] at hτ] <;>
    exact abs_le.mpr ⟨by linarith [hτ.1, neg_abs_le t, abs_nonneg t],
      by linarith [hτ.2, le_abs_self t, abs_nonneg t]⟩

private lemma norm_scalarGaussianPacket'_le (σ k₀ s : ℝ) :
    ‖scalarGaussianPacket' σ k₀ s‖ ≤
      (2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 4) * Real.exp (-(1 / (4 * σ ^ 2)) * s ^ 2) := by
  have hexp : ‖Complex.exp (I * (k₀ : ℂ) * (s : ℂ))‖ = 1 := by
    rw [show I * (k₀ : ℂ) * (s : ℂ) = ((k₀ * s : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [scalarGaussianPacket', norm_mul, hexp, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by rw [gaussianAmp_def]; positivity), gaussianAmp_def,
    show -(1 / (4 * σ ^ 2)) * s ^ 2 = -s ^ 2 / (4 * σ ^ 2) by ring]

private lemma norm_momentumOp_scalarGaussianPacket'_le {σ : ℝ} (hσ : 0 < σ) (k₀ s : ℝ) :
    ‖momentumOp 1 (scalarGaussianPacket' σ k₀) s‖ ≤
      ((|k₀| + (1 + 8 * σ ^ 2) / (2 * σ ^ 2)) * (2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 4)) *
        Real.exp (-(1 / (8 * σ ^ 2)) * s ^ 2) := by
  have hamp : HasDerivAt (gaussianAmp σ) (-(s / (2 * σ ^ 2)) * gaussianAmp σ s) s := by
    have hq : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (4 * σ ^ 2)) (-(s / (2 * σ ^ 2))) s := by
      convert (hasDerivAt_pow 2 s).neg.div_const (4 * σ ^ 2) using 1; field_simp [hσ.ne']; ring
    rw [show gaussianAmp σ = fun x : ℝ ↦
        (2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 4) * Real.exp (-x ^ 2 / (4 * σ ^ 2)) from
      funext (gaussianAmp_def σ)]
    exact (hq.exp.const_mul _).congr_deriv (by dsimp only; ring)
  have hlin : HasDerivAt (fun x : ℝ ↦ I * (k₀ : ℂ) * (x : ℂ)) (I * (k₀ : ℂ)) s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (I * (k₀ : ℂ))
  have hprod : HasDerivAt (scalarGaussianPacket' σ k₀) _ s := hamp.ofReal_comp.mul hlin.cexp
  have hmom : momentumOp 1 (scalarGaussianPacket' σ k₀) s =
      ((k₀ : ℂ) + I * ((s / (2 * σ ^ 2) : ℝ) : ℂ)) * scalarGaussianPacket' σ k₀ s := by
    rw [momentumOp_def, Complex.ofReal_one, hprod.deriv, scalarGaussianPacket']
    simp only [Complex.ofReal_neg, Complex.ofReal_mul]
    linear_combination -(Complex.exp (I * (k₀ : ℂ) * (s : ℂ)) * (gaussianAmp σ s : ℂ) *
      (k₀ : ℂ)) * Complex.I_mul_I
  have hpoly : |s| * Real.exp (-(1 / (8 * σ ^ 2)) * s ^ 2) ≤ 1 + 8 * σ ^ 2 := by
    have hexp_ge := Real.add_one_le_exp ((1 / (8 * σ ^ 2)) * s ^ 2)
    have hs_le : |s| ≤ 1 + s ^ 2 := by
      rcases le_or_gt |s| 1 with h | h
      · linarith [sq_nonneg s]
      · have : |s| ≤ |s| * |s| := le_mul_of_one_le_right (abs_nonneg s) h.le
        rw [← sq, sq_abs] at this; linarith
    have hs2_le : s ^ 2 ≤ 8 * σ ^ 2 * Real.exp ((1 / (8 * σ ^ 2)) * s ^ 2) := by
      calc s ^ 2 = 8 * σ ^ 2 * ((1 / (8 * σ ^ 2)) * s ^ 2) := by field_simp [hσ.ne']
        _ ≤ 8 * σ ^ 2 * Real.exp ((1 / (8 * σ ^ 2)) * s ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hexp_ge1 : 1 ≤ Real.exp ((1 / (8 * σ ^ 2)) * s ^ 2) := Real.one_le_exp (by positivity)
    have hcomb : |s| ≤ (1 + 8 * σ ^ 2) * Real.exp ((1 / (8 * σ ^ 2)) * s ^ 2) := by nlinarith
    exact (mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le).trans_eq (by
      rw [mul_assoc, ← Real.exp_add, show (1 / (8 * σ ^ 2)) * s ^ 2 +
        -(1 / (8 * σ ^ 2)) * s ^ 2 = 0 by ring, Real.exp_zero, mul_one])
  rw [hmom, norm_mul]
  have h1 : ‖(k₀ : ℂ) + I * ((s / (2 * σ ^ 2) : ℝ) : ℂ)‖ ≤ |k₀| + |s| / (2 * σ ^ 2) :=
    (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real, Real.norm_eq_abs])
      (by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (by positivity : 0 < 2 * σ ^ 2)]))
  have hsplit : Real.exp (-(1 / (4 * σ ^ 2)) * s ^ 2) =
      Real.exp (-(1 / (8 * σ ^ 2)) * s ^ 2) * Real.exp (-(1 / (8 * σ ^ 2)) * s ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : |k₀| * Real.exp (-(1 / (8 * σ ^ 2)) * s ^ 2) ≤ |k₀| :=
    mul_le_of_le_one_right (abs_nonneg k₀) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg s)))
  have hnorm_le : (|k₀| + |s| / (2 * σ ^ 2)) * Real.exp (-(1 / (8 * σ ^ 2)) * s ^ 2) ≤
      |k₀| + (1 + 8 * σ ^ 2) / (2 * σ ^ 2) := by
    rw [add_mul, div_mul_eq_mul_div]
    exact add_le_add h3 (div_le_div_of_nonneg_right hpoly (by positivity))
  calc ‖(k₀ : ℂ) + I * ((s / (2 * σ ^ 2) : ℝ) : ℂ)‖ * ‖scalarGaussianPacket' σ k₀ s‖
      ≤ (|k₀| + |s| / (2 * σ ^ 2)) *
          ((2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 4) * Real.exp (-(1 / (4 * σ ^ 2)) * s ^ 2)) :=
        mul_le_mul h1 (norm_scalarGaussianPacket'_le σ k₀ s) (norm_nonneg _) (by positivity)
    _ = ((|k₀| + |s| / (2 * σ ^ 2)) * Real.exp (-(1 / (8 * σ ^ 2)) * s ^ 2)) *
          (2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 4) * Real.exp (-(1 / (8 * σ ^ 2)) * s ^ 2) := by
        rw [hsplit]; ring
    _ ≤ (|k₀| + (1 + 8 * σ ^ 2) / (2 * σ ^ 2)) *
          (2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 4) * Real.exp (-(1 / (8 * σ ^ 2)) * s ^ 2) := by
        gcongr

private lemma spinorL2Inner_diracBesselSmooth_constSpinor_conserve (w : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (k₀ : ℝ) (c : Fin 2 → ℂ) (t : ℝ) :
    let ψ₀ : ℝ → Fin 2 → ℂ := fun s i ↦ c i * scalarGaussianPacket' σ k₀ s
    let ψ := diracBesselSmooth w ψ₀
    spinorL2Inner (ψ t) (ψ t) = spinorL2Inner ψ₀ ψ₀ ∧
      spinorL2Inner (ψ t) (momentumOpSpinor 1 (ψ t)) = spinorL2Inner ψ₀ (momentumOpSpinor 1 ψ₀) ∧
      spinorL2Inner (ψ t) (diracHamiltonianOp 1 w (ψ t)) =
        spinorL2Inner ψ₀ (diracHamiltonianOp 1 w ψ₀) := by
  intro ψ₀ ψ
  have hψ₀2 : ContDiff ℝ 2 ψ₀ := contDiff_pi.mpr fun i ↦ contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_gaussianAmp σ)).mul
      (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)))
  have hsol_ψ := isMacroDiracSolution_diracBesselSmooth w (hψ₀2.of_le (by simp))
  have hb : 0 < 1 / (8 * σ ^ 2) := by positivity
  let A : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 4); let M : ℝ := max ‖c 0‖ ‖c 1‖
  have hψ₀_bd : ∀ s : ℝ, ∀ i : Fin 2, ‖ψ₀ s i‖ ≤ (M * A) * Real.exp (-(1 / (8 * σ ^ 2)) * s ^ 2) :=
    fun s i ↦ by
      have hi : ‖c i‖ ≤ M := by fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
      have hrate : -(1 / (4 * σ ^ 2)) ≤ -(1 / (8 * σ ^ 2)) := by
        rw [neg_le_neg_iff]; exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by nlinarith)
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrate (sq_nonneg s))
      rw [show ψ₀ s i = c i * scalarGaussianPacket' σ k₀ s from rfl, norm_mul]
      exact (mul_le_mul hi ((norm_scalarGaussianPacket'_le σ k₀ s).trans
        (mul_le_mul_of_nonneg_left hexp (by positivity))) (norm_nonneg _) (by positivity)).trans_eq
        (by ring)
  obtain ⟨C₁, hC₁, hψ_bd⟩ := norm_diracBesselSmooth_le_exp w hb hψ₀_bd (abs_nonneg t)
  have h0 : ψ 0 = ψ₀ := funext (diracBesselSmooth_zero w ψ₀)
  have hconserve : ∀ (φ₀ : ℝ → Fin 2 → ℂ), ContDiff ℝ 1 φ₀ →
      (∃ C', ∀ s i, ‖φ₀ s i‖ ≤ C' * Real.exp (-(1 / (8 * σ ^ 2)) * s ^ 2)) →
      spinorL2Inner (ψ t) (diracBesselSmooth w φ₀ t) = spinorL2Inner ψ₀ φ₀ := by
    rintro φ₀ hφ₀1 ⟨C', hφ₀_bd⟩
    obtain ⟨C₂, _, hφ_bd⟩ := norm_diracBesselSmooth_le_exp w hb hφ₀_bd (abs_nonneg t)
    have hsol_φ := isMacroDiracSolution_diracBesselSmooth w hφ₀1
    have h := spinorL2Inner_const_of_isMacroDiracSolution hsol_ψ hsol_φ (t := t)
      (by positivity : 0 < 1 / (8 * σ ^ 2) / 2) (lt_of_lt_of_le hC₁ (le_max_left C₁ C₂))
      (fun τ hτ s i ↦ (hψ_bd τ (abs_le_abs_of_mem_uIcc hτ) s i).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.exp_pos _).le))
      (fun τ hτ s i ↦ (hφ_bd τ (abs_le_abs_of_mem_uIcc hτ) s i).trans
        (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.exp_pos _).le))
    change spinorL2Inner (ψ t) (diracBesselSmooth w φ₀ t) =
      spinorL2Inner (ψ 0) (diracBesselSmooth w φ₀ 0) at h
    rwa [h0, show diracBesselSmooth w φ₀ 0 = φ₀ from funext (diracBesselSmooth_zero w _)] at h
  have hmom_bd : ∀ s : ℝ, ∀ i : Fin 2, ‖momentumOpSpinor 1 ψ₀ s i‖ ≤
      (M * ((|k₀| + (1 + 8 * σ ^ 2) / (2 * σ ^ 2)) * A)) *
        Real.exp (-(1 / (8 * σ ^ 2)) * s ^ 2) := fun s i ↦ by
    have hi : ‖c i‖ ≤ M := by fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
    have hlin : momentumOp 1 (fun x ↦ ψ₀ x i) s =
      c i * momentumOp 1 (scalarGaussianPacket' σ k₀) s := by
      simp only [momentumOp_def, ψ₀, deriv_const_mul_field]; ring
    rw [momentumOpSpinor_apply, hlin, norm_mul]
    exact (mul_le_mul hi (norm_momentumOp_scalarGaussianPacket'_le hσ k₀ s) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hham_bd : ∀ s : ℝ, ∀ i : Fin 2, ‖diracHamiltonianOp 1 w ψ₀ s i‖ ≤
      (M * ((|k₀| + (1 + 8 * σ ^ 2) / (2 * σ ^ 2)) * A) + |w| * (M * A)) *
        Real.exp (-(1 / (8 * σ ^ 2)) * s ^ 2) := fun s i ↦ by
    have hm0 := hmom_bd s 0; have hm1 := hmom_bd s 1
    rw [momentumOpSpinor_apply] at hm0 hm1
    have hmul_bd (j : Fin 2) : ‖(w : ℂ) * ψ₀ s j‖ ≤
        (|w| * (M * A)) * Real.exp (-(1 / (8 * σ ^ 2)) * s ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hψ₀_bd s j) (abs_nonneg w)
    fin_cases i
    · rw [Fin.zero_eta, diracHamiltonianOp_zero]
      exact (norm_add_le _ _).trans (by linarith [hm0, hmul_bd 1])
    · rw [Fin.mk_one, diracHamiltonianOp_one]
      exact (norm_sub_le _ _).trans (by linarith [hm1, hmul_bd 0])
  refine ⟨hconserve ψ₀ (hψ₀2.of_le (by simp)) ⟨_, hψ₀_bd⟩, ?_, ?_⟩
  · rw [show momentumOpSpinor 1 (ψ t) = diracBesselSmooth w (momentumOpSpinor 1 ψ₀) t from
      funext fun s ↦ momentumOpSpinor_diracBesselSmooth w hψ₀2 t s]
    exact hconserve _ (contDiff_momentumOpSpinor_one hψ₀2) ⟨_, hmom_bd⟩
  · rw [show diracHamiltonianOp 1 w (ψ t) = diracBesselSmooth w (diracHamiltonianOp 1 w ψ₀) t from
      funext fun s ↦ diracHamiltonianOp_diracBesselSmooth w hψ₀2 t s]
    exact hconserve _ (contDiff_diracHamiltonianOp_one w hψ₀2) ⟨_, hham_bd⟩

private lemma psiComplexInit_eq_constSpinor (aMinus aPlus : ℂ) (w p₀ σ : ℝ) :
    psiComplexInit aMinus aPlus w p₀ σ =
      fun s i ↦ (if i = 0 then aMinus else aPlus) * scalarGaussianPacket' σ (w * p₀) s := by
  ext s i; fin_cases i
  · simp only [Fin.zero_eta, psiComplexInit_zero, scalarGaussianPacket', ↓reduceIte,
      Complex.ofReal_mul, mul_assoc]
  · simp only [Fin.mk_one, psiComplexInit_one, scalarGaussianPacket', Fin.reduceEq, ↓reduceIte,
      Complex.ofReal_mul, mul_assoc]

/-- Exact all-time $L^2(\mathbb{R}, \mathbb{C}^2)$ norm conservation for `diracBesselSmooth w
(psiComplexInit aMinus aPlus w p₀ σ)`. -/
theorem spinorL2Inner_diracBesselSmooth_psiComplexInit_self (aMinus aPlus : ℂ) {σ : ℝ}
    (hσ : 0 < σ) (w p₀ t : ℝ) :
    spinorL2Inner (diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ) t)
      (diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ) t) =
      ((‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2 : ℝ) : ℂ) := by
  rw [psiComplexInit_eq_constSpinor,
    (spinorL2Inner_diracBesselSmooth_constSpinor_conserve w hσ (w * p₀) _ t).1,
    ← psiComplexInit_eq_constSpinor]
  exact spinorL2Inner_psiComplexInit_self aMinus aPlus hσ w p₀

/-- Exact all-time momentum expectation conservation for `diracBesselSmooth w
(psiComplexInit aMinus aPlus w p₀ σ)`. -/
theorem spinorL2Inner_momentumOpSpinor_diracBesselSmooth_psiComplexInit (aMinus aPlus : ℂ) {σ : ℝ}
    (hσ : 0 < σ) (w p₀ t : ℝ) :
    spinorL2Inner (diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ) t)
      (momentumOpSpinor 1 (diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ) t)) =
      (((‖aMinus‖ ^ 2 + ‖aPlus‖ ^ 2) * (w * p₀) : ℝ) : ℂ) := by
  rw [psiComplexInit_eq_constSpinor,
    (spinorL2Inner_diracBesselSmooth_constSpinor_conserve w hσ (w * p₀) _ t).2.1,
    ← psiComplexInit_eq_constSpinor]
  exact spinorL2Inner_momentumOpSpinor_psiComplexInit aMinus aPlus hσ w p₀

/-- Exact all-time Dirac Hamiltonian expectation conservation for `diracBesselSmooth w
(psiComplexInit aMinus aPlus w p₀ σ)`. -/
theorem spinorL2Inner_diracHamiltonianOp_diracBesselSmooth_psiComplexInit (aMinus aPlus : ℂ)
    {σ : ℝ} (hσ : 0 < σ) (w p₀ t : ℝ) :
    spinorL2Inner (diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ) t)
      (diracHamiltonianOp 1 w (diracBesselSmooth w (psiComplexInit aMinus aPlus w p₀ σ) t)) =
      (((‖aMinus‖ ^ 2 - ‖aPlus‖ ^ 2) * (w * p₀) +
        2 * w * (aMinus * starRingEnd ℂ aPlus).re : ℝ) : ℂ) := by
  rw [psiComplexInit_eq_constSpinor,
    (spinorL2Inner_diracBesselSmooth_constSpinor_conserve w hσ (w * p₀) _ t).2.2,
    ← psiComplexInit_eq_constSpinor]
  exact spinorL2Inner_diracHamiltonianOp_psiComplexInit aMinus aPlus hσ w p₀

private lemma psiMixedInit_eq_gaussianSpinorPacket (ϑ w p₀ σ : ℝ) :
    psiMixedInit ϑ w p₀ σ = gaussianSpinorPacket ϑ 0 σ (w * p₀) := by
  ext s i; fin_cases i
  · simp only [Fin.zero_eta, psiMixedInit_zero, gaussianSpinorPacket_zero, Complex.ofReal_zero,
      mul_zero, zero_div, Complex.exp_zero, mul_one, Complex.ofReal_mul, mul_assoc]
  · simp only [Fin.mk_one, psiMixedInit_one, gaussianSpinorPacket_one, Complex.ofReal_zero,
      mul_zero, zero_div, Complex.exp_zero, mul_one, Complex.ofReal_mul, mul_assoc]

private lemma gaussianSpinorPacket_eq_constSpinor (Θ₀ Ω₀ σ k₀ : ℝ) :
    gaussianSpinorPacket Θ₀ Ω₀ σ k₀ =
      fun s i ↦ (if i = 0 then (Real.cos (Θ₀ / 2) : ℂ) * Complex.exp (I * (Ω₀ : ℂ) / 2)
        else (Real.sin (Θ₀ / 2) : ℂ) * Complex.exp (-I * (Ω₀ : ℂ) / 2)) *
        scalarGaussianPacket' σ k₀ s := by
  ext s i; fin_cases i
  · simp only [Fin.zero_eta, gaussianSpinorPacket_zero, scalarGaussianPacket', ↓reduceIte,
      mul_assoc]
  · simp only [Fin.mk_one, gaussianSpinorPacket_one, scalarGaussianPacket', Fin.reduceEq,
      ↓reduceIte, mul_assoc]

/-- Exact all-time $L^2(\mathbb{R}, \mathbb{C}^2)$ norm conservation for `diracBesselSmooth w
(psiMixedInit ϑ w p₀ σ)`. -/
theorem spinorL2Inner_diracBesselSmooth_psiMixedInit_self {σ : ℝ} (hσ : 0 < σ) (ϑ w p₀ t : ℝ) :
    spinorL2Inner (diracBesselSmooth w (psiMixedInit ϑ w p₀ σ) t)
      (diracBesselSmooth w (psiMixedInit ϑ w p₀ σ) t) = 1 := by
  rw [psiMixedInit_eq_gaussianSpinorPacket, gaussianSpinorPacket_eq_constSpinor,
    (spinorL2Inner_diracBesselSmooth_constSpinor_conserve w hσ (w * p₀) _ t).1,
    ← gaussianSpinorPacket_eq_constSpinor]
  exact spinorL2Inner_gaussianSpinorPacket_self ϑ 0 hσ (w * p₀)

/-- Exact all-time momentum expectation conservation for `diracBesselSmooth w
(psiMixedInit ϑ w p₀ σ)`. -/
theorem spinorL2Inner_momentumOpSpinor_diracBesselSmooth_psiMixedInit {σ : ℝ} (hσ : 0 < σ)
    (ϑ w p₀ t : ℝ) :
    spinorL2Inner (diracBesselSmooth w (psiMixedInit ϑ w p₀ σ) t)
      (momentumOpSpinor 1 (diracBesselSmooth w (psiMixedInit ϑ w p₀ σ) t)) =
        ((w * p₀ : ℝ) : ℂ) := by
  rw [psiMixedInit_eq_gaussianSpinorPacket, gaussianSpinorPacket_eq_constSpinor,
    (spinorL2Inner_diracBesselSmooth_constSpinor_conserve w hσ (w * p₀) _ t).2.1,
    ← gaussianSpinorPacket_eq_constSpinor]
  exact spinorL2Inner_momentumOpSpinor_gaussianSpinorPacket ϑ 0 hσ (w * p₀)

/-- Exact all-time Dirac Hamiltonian expectation conservation for `diracBesselSmooth w
(psiMixedInit ϑ w p₀ σ)`. -/
theorem spinorL2Inner_diracHamiltonianOp_diracBesselSmooth_psiMixedInit {σ : ℝ} (hσ : 0 < σ)
    (ϑ w p₀ t : ℝ) :
    spinorL2Inner (diracBesselSmooth w (psiMixedInit ϑ w p₀ σ) t)
      (diracHamiltonianOp 1 w (diracBesselSmooth w (psiMixedInit ϑ w p₀ σ) t)) =
      ((w * p₀ * Real.cos ϑ + w * Real.sin ϑ : ℝ) : ℂ) := by
  rw [psiMixedInit_eq_gaussianSpinorPacket, gaussianSpinorPacket_eq_constSpinor,
    (spinorL2Inner_diracBesselSmooth_constSpinor_conserve w hσ (w * p₀) _ t).2.2,
    ← gaussianSpinorPacket_eq_constSpinor]
  simpa [Real.cos_zero] using
    spinorL2Inner_diracHamiltonianOp_gaussianSpinorPacket ϑ 0 hσ w (w * p₀)

/-- Exact all-time Hamiltonian expectation $+\sqrt{(w p_0)^2 + w^2}$ for `energyPacketPos`. -/
theorem spinorL2Inner_diracHamiltonianOp_diracBesselSmooth_energyPacketPos {w σ : ℝ} (hw : 0 < w)
    (hσ : 0 < σ) (p₀ t : ℝ) :
    spinorL2Inner (diracBesselSmooth w (energyPacketPos w (w * p₀) σ) t)
      (diracHamiltonianOp 1 w (diracBesselSmooth w (energyPacketPos w (w * p₀) σ) t)) =
      (Real.sqrt ((w * p₀) ^ 2 + w ^ 2) : ℂ) := by
  have heq : energyPacketPos w (w * p₀) σ =
      gaussianSpinorPacket (thetaPos w (w * p₀)) 0 σ (w * p₀) := by
    ext s i; fin_cases i
    · simp only [Fin.zero_eta, energyPacketPos_apply, energyPlaneWavePos_zero,
        gaussianSpinorPacket_zero, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero,
        mul_one]; ring
    · simp only [Fin.mk_one, energyPacketPos_apply, energyPlaneWavePos_one,
        gaussianSpinorPacket_one, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero,
        mul_one]; ring
  rw [heq, gaussianSpinorPacket_eq_constSpinor,
    (spinorL2Inner_diracBesselSmooth_constSpinor_conserve w hσ (w * p₀) _ t).2.2,
    ← gaussianSpinorPacket_eq_constSpinor, ← heq]
  exact spinorL2Inner_diracHamiltonianOp_energyPacketPos hw hσ (w * p₀)

/-- Exact all-time Hamiltonian expectation $-\sqrt{(w p_0)^2 + w^2}$ for `energyPacketNeg`. -/
theorem spinorL2Inner_diracHamiltonianOp_diracBesselSmooth_energyPacketNeg {w σ : ℝ} (hw : 0 < w)
    (hσ : 0 < σ) (p₀ t : ℝ) :
    spinorL2Inner (diracBesselSmooth w (energyPacketNeg w (w * p₀) σ) t)
      (diracHamiltonianOp 1 w (diracBesselSmooth w (energyPacketNeg w (w * p₀) σ) t)) =
      -(Real.sqrt ((w * p₀) ^ 2 + w ^ 2) : ℂ) := by
  have hexp_pos : Complex.exp (I * (Real.pi : ℂ) / 2) = I := by
    rw [show I * (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]; simp
  have hexp_neg : Complex.exp (-I * (Real.pi : ℂ) / 2) = -I := by
    rw [show -I * (Real.pi : ℂ) / 2 = ((-(Real.pi / 2) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have heq : energyPacketNeg w (w * p₀) σ =
      gaussianSpinorPacket (thetaNeg w (w * p₀)) Real.pi σ (w * p₀) := by
    ext s i; fin_cases i
    · simp only [Fin.zero_eta, energyPacketNeg_apply, energyPlaneWaveNeg_zero,
        gaussianSpinorPacket_zero, hexp_pos]; ring
    · simp only [Fin.mk_one, energyPacketNeg_apply, energyPlaneWaveNeg_one,
        gaussianSpinorPacket_one]
      rw [show -I * (Real.pi : ℂ) / 2 = -(I * (Real.pi : ℂ) / 2) by ring]
      rw [show -(I * (Real.pi : ℂ) / 2) = -I * (Real.pi : ℂ) / 2 by ring, hexp_neg]; ring
  rw [heq, gaussianSpinorPacket_eq_constSpinor,
    (spinorL2Inner_diracBesselSmooth_constSpinor_conserve w hσ (w * p₀) _ t).2.2,
    ← gaussianSpinorPacket_eq_constSpinor, ← heq]
  exact spinorL2Inner_diracHamiltonianOp_energyPacketNeg hw hσ (w * p₀)

end Papers.arxiv_2512_21423
