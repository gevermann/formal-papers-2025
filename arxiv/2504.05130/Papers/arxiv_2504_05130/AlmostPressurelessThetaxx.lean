module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, "Viscous pressureless flows with
   free boundary in one space dimension: The constant viscosity case", arXiv:2504.05130,
   https://arxiv.org/abs/2504.05130. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_05130.AlmostPressurelessHigherReg

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Almost-Pressureless Navier–Stokes–Fourier Flow: Threshold $M_0$ & $\Theta_{xx}$ Decay

Formalization of Theorem 2 and Section 3.3 of
Xin Liu, *Viscous pressureless flows with free boundary in one space dimension: The constant
viscosity case*, `arXiv:2504.05130`.

## Main Definitions and Theorems

- `LagrangianNSFSol.nsfThresholdM` and `LagrangianNSFSol.exists_nsfThresholdM`: Explicit threshold
  $M_0(\mu, \kappa, \text{initial data}) \ge 1$ such that every $M \ge M_0$ closes the global
  *a priori* temperature hypothesis and uniform energy ceiling.
- `NSFLagrangianTrajectoryMap.Thetaxx_l2_exp_decay`: Exponential decay of
  $\|\Theta_{xx}(t)\|_{L^2(-1, 1)}^2$ at rate $\mathfrak{c}_1$.
- `NSFLagrangianTrajectoryMap.thm_almost_pressureless` (see `AlmostPressurelessTheorem`):
  **Theorem 2**.
  $|\Omega(t)| < C_{\mathrm{len}}$ and the global Eulerian energy and dissipation bound
  $< C(\mathfrak{E}_0 + \mathfrak{E}_1 + \mathfrak{E}_0^3 + \mathfrak{E}_1^3)$ for $M \ge M_0$.
- `coldUniformEulerianNSFSol` and `coldUniformNSFBridge`: Concrete global moving-boundary
  solution of the compressible Navier–Stokes–Fourier system `\eqref{sys:NSF-flow}` on
  $\Omega(t) = (-1 + u_c t, 1 + u_c t)$.
-/

open Filter MeasureTheory Topology

namespace Papers.arxiv_2504_05130

public section

noncomputable section

private lemma intIccTh {f : ℝ → ℝ} {α β : ℝ} (hab : α ≤ β)
    (hf : ContinuousOn f (Set.Icc α β)) :
    IntervalIntegrable f volume α β := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma sliceTh {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ f x t) (Set.Icc (-1) 1) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩

private lemma slice_dom_th {f : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    (hf : ContinuousOn f.uncurry {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.1 ∈ Set.Icc (a p.2) (b p.2)})
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ f x t) (Set.Icc (a t) (b t)) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨ht, hx⟩

private lemma sup_bound_Icc_th {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ M := by
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne hf.norm
  refine ⟨|f x₀|, abs_nonneg _, fun x hx ↦ ?_⟩
  simpa using hx₀ hx

/-! ### 1. Large-Parameter Threshold $M_0(\mu, \kappa, \text{initial data})$ -/

namespace LagrangianNSFSol

variable {μ κ M : ℝ} {ρ₀ v₀ Θ₀ : ℝ → ℝ} (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀)

/-- Explicit threshold $M_0(\mu, \kappa, \text{initial data}) \ge 1$ guaranteeing closure of the
global *a priori* temperature bound and uniform energy ceiling for all $M \ge M_0$. -/
@[expose] def nsfThresholdM (μ κ : ℝ) : ℝ :=
  max 1 (max (4 * sol.nsfMasterRemainderFactor μ κ (sol.nsfEnergyBound μ κ))
    (4 * sol.maxDensity *
      Real.sqrt (2 * (sol.initialTempGradEnergy +
        (sol.nsfDecayRate μ κ + 1) * sol.nsfEnergyBound μ κ)) /
      (μ * sol.nsfDecayRate μ κ)))

theorem one_le_nsfThresholdM (μ κ : ℝ) : 1 ≤ sol.nsfThresholdM μ κ :=
  le_max_left _ _

theorem nsfThresholdM_pos (μ κ : ℝ) : 0 < sol.nsfThresholdM μ κ :=
  lt_of_lt_of_le zero_lt_one (sol.one_le_nsfThresholdM μ κ)

/-- Any $M \ge M_0(\mu, \kappa)$ satisfies all smallness/largeness hypotheses required by
`nsf_global_apriori_and_energy`. -/
theorem exists_nsfThresholdM (hM : sol.nsfThresholdM μ κ ≤ M) :
    1 ≤ M ∧
    4 * sol.nsfMasterRemainderFactor μ κ (sol.nsfEnergyBound μ κ) ≤ M ^ 4 ∧
    4 * sol.maxDensity *
      Real.sqrt (2 * (sol.initialTempGradEnergy +
        (sol.nsfDecayRate μ κ + 1) * sol.nsfEnergyBound μ κ)) /
      (μ * sol.nsfDecayRate μ κ) ≤ M ^ 2 := by
  have h1 : 1 ≤ M := (sol.one_le_nsfThresholdM μ κ).trans hM
  have hrem_le : 4 * sol.nsfMasterRemainderFactor μ κ (sol.nsfEnergyBound μ κ) ≤ M :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hap_le : 4 * sol.maxDensity *
      Real.sqrt (2 * (sol.initialTempGradEnergy +
        (sol.nsfDecayRate μ κ + 1) * sol.nsfEnergyBound μ κ)) /
      (μ * sol.nsfDecayRate μ κ) ≤ M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM_le_sq : M ≤ M ^ 2 := by nlinarith
  have hM_sq_le_four : M ^ 2 ≤ M ^ 4 := by nlinarith [sq_nonneg M]
  exact ⟨h1, hrem_le.trans (hM_le_sq.trans hM_sq_le_four), hap_le.trans hM_le_sq⟩

end LagrangianNSFSol

/-! ### 2. Exponential $L^2$ Decay of $\Theta_{xx}(t)$ -/

namespace NSFLagrangianTrajectoryMap

variable {μ κ M : ℝ} {a b : ℝ → ℝ} {ρ u θ : ℝ → ℝ → ℝ}
  {sol : EulerianNSFSol μ κ M a b ρ u θ} (tr : NSFLagrangianTrajectoryMap sol)

/-- Explicit prefactor `thetaxSupConstNSF` for $|\Theta_x(x, t)|$ given energy ceiling $B \ge 0$. -/
@[expose] def thetaxSupConstNSF (hμ : 0 < μ) (κ B : ℝ) : ℝ :=
  let lsol := tr.toLagrangianNSFSol hμ
  let c₃ := lsol.nsfJacobianBound μ
  let c₁ := lsol.nsfDecayRate μ κ
  let K_Θx := lsol.initialTempGradEnergy + (c₁ + 1) * B
  let K_vx := lsol.vxSupCoeff μ * (B + K_Θx)
  (2 * c₃ / κ) * (Real.sqrt (2 * lsol.maxDensity * B) +
    2 * lsol.maxDensity * c₃ * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx +
    2 * μ * c₃ * K_vx)

/-- Explicit pointwise exponential decay of $|\Theta_x(x, t)|$ at rate $\mathfrak{c}_1 / 2$ on
$[-1, 1]$ given $B \ge 0$. -/
theorem thetax_sup_exp_decay_explicit (hμ : 0 < μ) (hκ : 0 < κ) (hM : 1 ≤ M)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hap : ∀ {T : ℝ}, 0 ≤ T → (tr.toLagrangianNSFSol hμ).AprioriTempBound T)
    (hE_le : ∀ {t : ℝ}, 0 ≤ t → (tr.toLagrangianNSFSol hμ).nsfTotalEnergy μ κ t ≤ B)
    {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(tr.toLagrangianNSFSol hμ).Θx x t| ≤
      tr.thetaxSupConstNSF hμ κ B *
        Real.exp (-((tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ / 2) * t) := by
  let lsol := tr.toLagrangianNSFSol hμ
  let c₃ := lsol.nsfJacobianBound μ
  let c₁ := lsol.nsfDecayRate μ κ
  have hc₃_pos : 0 < c₃ := lsol.nsfJacobianBound_pos hμ
  have hc₁_pos : 0 < c₁ := lsol.nsfDecayRate_pos hμ hκ
  have hM_pos : 0 < M := by linarith
  have hM2_ge : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hsub0 : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
  let K_vx : ℝ := lsol.vxSupCoeff μ * (B + (lsol.initialTempGradEnergy + (c₁ + 1) * B))
  let K_Θx : ℝ := lsol.initialTempGradEnergy + (c₁ + 1) * B
  have hK_vx_nn : 0 ≤ K_vx := by
    have := lsol.vxSupCoeff_pos hμ; have := lsol.initialTempGradEnergy_nonneg; positivity
  have hK_Θx_nn : 0 ≤ K_Θx := by
    have := lsol.initialTempGradEnergy_nonneg; positivity
  let C_flux : ℝ := Real.sqrt (2 * lsol.maxDensity * B) +
    2 * lsol.maxDensity * c₃ * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx +
    2 * μ * c₃ * K_vx
  let C_Θx_sup : ℝ := tr.thetaxSupConstNSF hμ κ B
  have hE_t := hE_le ht
  have hexp_pos := Real.exp_pos (c₁ * t)
  have hexp_inv : (Real.exp (c₁ * t))⁻¹ = Real.exp (-c₁ * t) := by
    rw [← Real.exp_neg]; ring_nf
  have hexp_half_le : Real.exp (-c₁ * t) ≤ Real.exp (-(c₁ / 2) * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp_half_le1 : Real.exp (-(c₁ / 2) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hΘx_int_t : ∫ y in (-1 : ℝ)..1, lsol.Θx y t ^ 2 ≤ K_Θx * Real.exp (-c₁ * t) := by
    have hΘx_bd := lsol.exp_thetax_l2_le_nsfTotalEnergy_of_le hμ hκ ht le_rfl
    rw [← hexp_inv, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]
    dsimp only [K_Θx, lsol, c₁] at hE_t hΘx_bd ⊢
    nlinarith
  have hvt_int_t : ∫ y in (-1 : ℝ)..1, ρ y 0 * lsol.vt y t ^ 2 ≤ B * Real.exp (-c₁ * t) := by
    rw [← hexp_inv, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]
    dsimp only [lsol, c₁] at hE_t ⊢
    rw [LagrangianNSFSol.nsfTotalEnergy_def] at hE_t
    simp only [toLagrangianNSFSol_v_apply, toLagrangianNSFSol_vt_apply,
      toLagrangianNSFSol_Θ_apply, toLagrangianNSFSol_Θt_apply, toLagrangianNSFSol_vx_apply,
      toLagrangianNSFSol_vxt_apply, toLagrangianNSFSol_Θx_apply,
      toLagrangianNSFSol_Θxt_apply] at hE_t ⊢
    have p1 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * u (tr.η y t) t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
    have p2 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * θ (tr.η y t) t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
    have p3 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * tr.Θt y t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
    have p4 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
        ((∫ y in (-1 : ℝ)..1, (sol.uy (tr.η y s) s * tr.ηx y s) ^ 2) +
          (∫ y in (-1 : ℝ)..1, tr.vxt y s ^ 2)) :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
    have p5 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
        ((∫ y in (-1 : ℝ)..1, (sol.θy (tr.η y s) s * tr.ηx y s) ^ 2) +
          (∫ y in (-1 : ℝ)..1, tr.Θxt y s ^ 2)) :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
    linarith
  have hΘt_int_t : ∫ y in (-1 : ℝ)..1, ρ y 0 * tr.Θt y t ^ 2 ≤ B * Real.exp (-c₁ * t) := by
    rw [← hexp_inv, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]
    dsimp only [lsol, c₁] at hE_t ⊢
    rw [LagrangianNSFSol.nsfTotalEnergy_def] at hE_t
    simp only [toLagrangianNSFSol_v_apply, toLagrangianNSFSol_vt_apply,
      toLagrangianNSFSol_Θ_apply, toLagrangianNSFSol_Θt_apply, toLagrangianNSFSol_vx_apply,
      toLagrangianNSFSol_vxt_apply, toLagrangianNSFSol_Θx_apply,
      toLagrangianNSFSol_Θxt_apply] at hE_t ⊢
    have p1 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * u (tr.η y t) t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
    have p2 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * tr.vt y t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
    have p3 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * θ (tr.η y t) t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
    have p4 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
        ((∫ y in (-1 : ℝ)..1, (sol.uy (tr.η y s) s * tr.ηx y s) ^ 2) +
          (∫ y in (-1 : ℝ)..1, tr.vxt y s ^ 2)) :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
    have p5 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
        ((∫ y in (-1 : ℝ)..1, (sol.θy (tr.η y s) s * tr.ηx y s) ^ 2) +
          (∫ y in (-1 : ℝ)..1, tr.Θxt y s ^ 2)) :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
    linarith
  have hvx_sup : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      lsol.vx y t ^ 2 ≤ K_vx * Real.exp (-c₁ * t) := by
    intro y hy
    have h1 := lsol.vx_sq_le_vxSupBound hμ hκ (hap ht) hy ⟨ht, le_rfl⟩
    rw [LagrangianNSFSol.vxSupBound_def] at h1
    have hM4_le : 1 / M ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hM
    have hΘx_nn : 0 ≤ ∫ z in (-1 : ℝ)..1, lsol.Θx z t ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hcoeff_ne : lsol.vxSupCoeff μ ≠ 0 := (lsol.vxSupCoeff_pos hμ).ne'
    have hK_div : K_vx / lsol.vxSupCoeff μ = B + K_Θx := by
      dsimp only [K_vx, K_Θx]; field_simp
    have hsum_bd :
        (∫ z in (-1 : ℝ)..1, ρ z 0 * lsol.vt z t ^ 2) +
          (1 / M ^ 4) * (∫ z in (-1 : ℝ)..1, lsol.Θx z t ^ 2) ≤
          (K_vx / lsol.vxSupCoeff μ) * Real.exp (-c₁ * t) := by
      rw [hK_div]
      nlinarith [hvt_int_t, hΘx_int_t,
        show (B + K_Θx) * Real.exp (-c₁ * t) =
          B * Real.exp (-c₁ * t) + K_Θx * Real.exp (-c₁ * t) by ring]
    have hmul := mul_le_mul_of_nonneg_left hsum_bd (lsol.vxSupCoeff_pos hμ).le
    have hrhs : lsol.vxSupCoeff μ * ((K_vx / lsol.vxSupCoeff μ) * Real.exp (-c₁ * t)) =
        K_vx * Real.exp (-c₁ * t) := by field_simp
    linarith
  have hvx_abs : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |lsol.vx y t| ≤ Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t) := by
    intro y hy
    have hsq1 : lsol.vx y t ^ 2 ≤ (Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK_vx_nn,
        show Real.exp (-(c₁ / 2) * t) ^ 2 = Real.exp (-c₁ * t) by
          rw [sq, ← Real.exp_add]; congr 1; ring]
      exact hvx_sup y hy
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq1 (by positivity))
  have hΘ_sup : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |lsol.Θ y t| ≤ Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t) := by
    intro y hy
    have hsup := dirichlet_sup_sq_le_two_mul_integral_deriv_sq
      (fun _ hz ↦ lsol.hasDerivAt_Θ_x ht hz) (sliceTh lsol.Θx_cont ht)
      (lsol.Θ_bc_left ht) hy
    have hsq : lsol.Θ y t ^ 2 ≤ (Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity),
        show Real.exp (-(c₁ / 2) * t) ^ 2 = Real.exp (-c₁ * t) by
          rw [sq, ← Real.exp_add]; congr 1; ring]
      linarith [hΘx_int_t]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
  -- Rolle's theorem on $\Theta(\cdot, t)$ gives $x_0 \in (-1, 1)$ with $\Theta_x(x_0, t) = 0$.
  obtain ⟨x₀, hx₀_open, hderiv0⟩ := exists_deriv_eq_zero (by norm_num : (-1 : ℝ) < 1)
    (sliceTh lsol.Θ_cont ht) ((lsol.Θ_bc_left ht).trans (lsol.Θ_bc_right ht).symm)
  have hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx₀_open.1.le, hx₀_open.2.le⟩
  have hΘx_x₀ : lsol.Θx x₀ t = 0 := by
    rw [← (lsol.hasDerivAt_Θ_x ht hx₀).deriv]; exact hderiv0
  let flux : ℝ → ℝ := fun ξ ↦ κ * (lsol.Θx ξ t / lsol.ηx ξ t)
  let rhs : ℝ → ℝ := fun ξ ↦
    ρ ξ 0 * lsol.Θt ξ t +
      (1 / M ^ 2) * ρ ξ 0 * lsol.Θ ξ t * (lsol.vx ξ t / lsol.ηx ξ t) -
      μ * (lsol.vx ξ t ^ 2 / lsol.ηx ξ t)
  have hrhs_cont : ContinuousOn rhs (Set.Icc (-1 : ℝ) 1) :=
    ((lsol.ρ₀_cont.mul (sliceTh lsol.Θt_cont ht)).add
      (((continuousOn_const.mul lsol.ρ₀_cont).mul (sliceTh lsol.Θ_cont ht)).mul
        ((sliceTh lsol.vx_cont ht).div (sliceTh lsol.ηx_cont ht)
          fun _ hy ↦ (lsol.ηx_pos hy ht).ne'))).sub
      (continuousOn_const.mul (((sliceTh lsol.vx_cont ht).pow 2).div (sliceTh lsol.ηx_cont ht)
        fun _ hy ↦ (lsol.ηx_pos hy ht).ne'))
  have hflux_ftc : flux x = ∫ ξ in x₀..x, rhs ξ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ξ hξ ↦ by
        have hξ1 : ξ ∈ Set.Icc (-1 : ℝ) 1 := by
          rcases le_total x₀ x with hle | hle
          · rw [Set.uIcc_of_le hle] at hξ; exact ⟨hx₀.1.trans hξ.1, hξ.2.trans hx.2⟩
          · rw [Set.uIcc_of_ge hle] at hξ; exact ⟨hx.1.trans hξ.1, hξ.2.trans hx₀.2⟩
        exact lsol.pde_Θ hξ1 ht)
      (by
        rcases le_total x₀ x with hle | hle
        · exact intIccTh hle (hrhs_cont.mono fun _ h ↦ ⟨hx₀.1.trans h.1, h.2.trans hx.2⟩)
        · exact (intIccTh hle (hrhs_cont.mono fun _ h ↦ ⟨hx.1.trans h.1, h.2.trans hx₀.2⟩)).symm)
    have hflux0 : flux x₀ = 0 := by dsimp only [flux]; rw [hΘx_x₀]; ring
    linarith
  have hflux_abs : |flux x| ≤ ∫ ξ in (-1 : ℝ)..1, |rhs ξ| := by
    rw [hflux_ftc]
    rcases le_total x₀ x with hle | hle
    · calc
        |∫ ξ in x₀..x, rhs ξ| ≤ ∫ ξ in x₀..x, |rhs ξ| :=
          intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ ξ in (-1 : ℝ)..1, |rhs ξ| :=
          intervalIntegral.integral_mono_interval hx₀.1 hle hx.2
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (intIccTh (by norm_num) hrhs_cont.abs)
    · rw [intervalIntegral.integral_symm, abs_neg]
      calc
        |∫ ξ in x..x₀, rhs ξ| ≤ ∫ ξ in x..x₀, |rhs ξ| :=
          intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ ξ in (-1 : ℝ)..1, |rhs ξ| :=
          intervalIntegral.integral_mono_interval hx.1 hle hx₀.2
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (intIccTh (by norm_num) hrhs_cont.abs)
  have hint_t1 : ∫ ξ in (-1 : ℝ)..1, ρ ξ 0 * |tr.Θt ξ t| ≤
      Real.sqrt (2 * lsol.maxDensity * B) * Real.exp (-(c₁ / 2) * t) := by
    have hρ₀_sqrt : ContinuousOn (fun ξ ↦ Real.sqrt (ρ ξ 0)) (Set.Icc (-1 : ℝ) 1) :=
      Real.continuous_sqrt.comp_continuousOn lsol.ρ₀_cont
    have hΘt_sqrt : ContinuousOn (fun ξ ↦ Real.sqrt (ρ ξ 0) * |tr.Θt ξ t|) (Set.Icc (-1 : ℝ) 1) :=
      hρ₀_sqrt.mul (sliceTh tr.Θt_cont ht).abs
    have hcs := sq_integral_mul_le_integral_sq_mul (by norm_num : (-1 : ℝ) ≤ 1) hρ₀_sqrt hΘt_sqrt
    have hcongr_l : ∫ ξ in (-1 : ℝ)..1, Real.sqrt (ρ ξ 0) * (Real.sqrt (ρ ξ 0) * |tr.Θt ξ t|) =
        ∫ ξ in (-1 : ℝ)..1, ρ ξ 0 * |tr.Θt ξ t| := by
      apply intervalIntegral.integral_congr; intro ξ hξ
      rw [Set.uIcc_of_le (by norm_num)] at hξ
      dsimp only
      calc
        Real.sqrt (ρ ξ 0) * (Real.sqrt (ρ ξ 0) * |tr.Θt ξ t|)
            = (Real.sqrt (ρ ξ 0) ^ 2) * |tr.Θt ξ t| := by ring
        _ = ρ ξ 0 * |tr.Θt ξ t| := by rw [Real.sq_sqrt (lsol.ρ₀_pos hξ).le]
    have hcongr_r1 : ∫ ξ in (-1 : ℝ)..1, Real.sqrt (ρ ξ 0) ^ 2 = ∫ ξ in (-1 : ℝ)..1, ρ ξ 0 := by
      apply intervalIntegral.integral_congr; intro ξ hξ
      rw [Set.uIcc_of_le (by norm_num)] at hξ
      dsimp only; rw [Real.sq_sqrt (lsol.ρ₀_pos hξ).le]
    have hcongr_r2 : ∫ ξ in (-1 : ℝ)..1, (Real.sqrt (ρ ξ 0) * |tr.Θt ξ t|) ^ 2 =
        ∫ ξ in (-1 : ℝ)..1, ρ ξ 0 * tr.Θt ξ t ^ 2 := by
      apply intervalIntegral.integral_congr; intro ξ hξ
      rw [Set.uIcc_of_le (by norm_num)] at hξ
      dsimp only; rw [mul_pow, Real.sq_sqrt (lsol.ρ₀_pos hξ).le, sq_abs]
    rw [hcongr_l, hcongr_r1, hcongr_r2] at hcs
    have hmass_le : ∫ ξ in (-1 : ℝ)..1, ρ ξ 0 ≤ 2 * lsol.maxDensity := by
      have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        (intIccTh (by norm_num) lsol.ρ₀_cont) intervalIntegrable_const
        (fun ξ hξ ↦ lsol.le_maxDensity hξ)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    have hprod_le : (∫ ξ in (-1 : ℝ)..1, ρ ξ 0 * |tr.Θt ξ t|) ^ 2 ≤
        (Real.sqrt (2 * lsol.maxDensity * B) * Real.exp (-(c₁ / 2) * t)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by have := lsol.maxDensity_pos; positivity),
        show Real.exp (-(c₁ / 2) * t) ^ 2 = Real.exp (-c₁ * t) by
          rw [sq, ← Real.exp_add]; congr 1; ring]
      have h0_nn : 0 ≤ ∫ ξ in (-1 : ℝ)..1, ρ ξ 0 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦ (lsol.ρ₀_pos hy).le
      have hΘt_nn : 0 ≤ ∫ ξ in (-1 : ℝ)..1, ρ ξ 0 * tr.Θt ξ t ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
          mul_nonneg (lsol.ρ₀_pos hy).le (sq_nonneg _)
      have hm := mul_le_mul hmass_le hΘt_int_t hΘt_nn (by have := lsol.maxDensity_pos; positivity)
      linarith [show (2 * lsol.maxDensity) * (B * Real.exp (-c₁ * t)) =
        2 * lsol.maxDensity * B * Real.exp (-c₁ * t) by ring]
    have hlhs_nn : 0 ≤ ∫ ξ in (-1 : ℝ)..1, ρ ξ 0 * |tr.Θt ξ t| :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (lsol.ρ₀_pos hy).le (abs_nonneg _)
    exact (abs_le_of_sq_le_sq' hprod_le (by positivity)).2
  have hint_rhs : ∫ ξ in (-1 : ℝ)..1, |rhs ξ| ≤ C_flux * Real.exp (-(c₁ / 2) * t) := by
    let g1 : ℝ → ℝ := fun ξ ↦ ρ ξ 0 * |tr.Θt ξ t|
    let g2 : ℝ → ℝ := fun _ ↦
      (lsol.maxDensity * c₃ * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx + μ * c₃ * K_vx) *
        Real.exp (-(c₁ / 2) * t)
    have hpt : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, |rhs ξ| ≤ g1 ξ + g2 ξ := by
      intro ξ hξ
      obtain ⟨_, _, _, hinv_x⟩ := lsol.jacobian_bounds_of_apriori hμ hκ (hap ht) hξ ⟨ht, le_rfl⟩
      have hη_pos : 0 < lsol.ηx ξ t := tr.ηx_pos hξ ht
      have hρ_nn := (lsol.ρ₀_pos hξ).le
      have h1M : 1 / M ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hM2_ge
      have hterm1 : |ρ ξ 0 * lsol.Θt ξ t| = ρ ξ 0 * |tr.Θt ξ t| := by
        rw [abs_mul, abs_of_nonneg hρ_nn]; rfl
      have hterm2 : |(1 / M ^ 2) * ρ ξ 0 * lsol.Θ ξ t * (lsol.vx ξ t / lsol.ηx ξ t)| ≤
          (lsol.maxDensity * c₃ * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx) *
            Real.exp (-(c₁ / 2) * t) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / M ^ 2),
          abs_of_nonneg hρ_nn, abs_div, abs_of_pos hη_pos, div_eq_mul_inv]
        have hm1 : |lsol.Θ ξ t| * (|lsol.vx ξ t| * (tr.ηx ξ t)⁻¹) ≤
            (Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t)) * (Real.sqrt K_vx * c₃) := by
          have hv1 : |lsol.vx ξ t| ≤ Real.sqrt K_vx := by
            have := hvx_abs ξ hξ
            have hm := mul_le_mul_of_nonneg_left hexp_half_le1 (Real.sqrt_nonneg K_vx)
            linarith [mul_one (Real.sqrt K_vx)]
          exact mul_le_mul (hΘ_sup ξ hξ)
            (mul_le_mul hv1 hinv_x (inv_nonneg.mpr hη_pos.le) (Real.sqrt_nonneg K_vx))
            (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hη_pos.le))
            (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
        have hm2 : (1 / M ^ 2) * ρ ξ 0 ≤ 1 * lsol.maxDensity :=
          mul_le_mul h1M (lsol.le_maxDensity hξ) hρ_nn zero_le_one
        have hm3 : (1 / M ^ 2) * ρ ξ 0 * (|lsol.Θ ξ t| * (|lsol.vx ξ t| * (lsol.ηx ξ t)⁻¹)) ≤
            1 * lsol.maxDensity *
              (Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t) * (Real.sqrt K_vx * c₃)) :=
          mul_le_mul hm2 hm1
            (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hη_pos.le)))
            (by have := lsol.maxDensity_pos; positivity)
        have h_lhs_eq : 1 * (M ^ 2)⁻¹ * ρ ξ 0 * |lsol.Θ ξ t| * (|lsol.vx ξ t| / lsol.ηx ξ t) =
            (1 / M ^ 2) * ρ ξ 0 * (|lsol.Θ ξ t| * (|lsol.vx ξ t| * (lsol.ηx ξ t)⁻¹)) := by
          rw [one_div, div_eq_mul_inv]; ring
        have h_rhs_eq : 1 * lsol.maxDensity *
            (Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t) * (Real.sqrt K_vx * c₃)) =
            (lsol.maxDensity * c₃ * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx) *
              Real.exp (-(c₁ / 2) * t) := by ring
        linarith
      have hterm3 : |μ * (lsol.vx ξ t ^ 2 / lsol.ηx ξ t)| ≤
          (μ * c₃ * K_vx) * Real.exp (-(c₁ / 2) * t) := by
        rw [abs_mul, abs_of_pos hμ, abs_div, abs_pow, abs_of_pos hη_pos, div_eq_mul_inv]
        have hv2 : |lsol.vx ξ t| ^ 2 ≤ K_vx * Real.exp (-(c₁ / 2) * t) := by
          rw [sq_abs]
          exact (hvx_sup ξ hξ).trans (mul_le_mul_of_nonneg_left hexp_half_le hK_vx_nn)
        have hm := mul_le_mul_of_nonneg_left
          (mul_le_mul hv2 hinv_x (inv_nonneg.mpr hη_pos.le) (by positivity)) hμ.le
        linarith [show μ * (K_vx * Real.exp (-(c₁ / 2) * t) * c₃) =
          (μ * c₃ * K_vx) * Real.exp (-(c₁ / 2) * t) by ring]
      have htri : |rhs ξ| ≤ |ρ ξ 0 * lsol.Θt ξ t| +
          |(1 / M ^ 2) * ρ ξ 0 * lsol.Θ ξ t * (lsol.vx ξ t / lsol.ηx ξ t)| +
          |μ * (lsol.vx ξ t ^ 2 / lsol.ηx ξ t)| := by
        dsimp only [rhs]
        exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      dsimp only [g1, g2]
      linarith
    have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (intIccTh (by norm_num) hrhs_cont.abs)
      (intIccTh (by norm_num)
        ((lsol.ρ₀_cont.mul (sliceTh tr.Θt_cont ht).abs).add continuousOn_const))
      hpt
    have hadd := intervalIntegral.integral_add
      (intIccTh (by norm_num) (lsol.ρ₀_cont.mul (sliceTh tr.Θt_cont ht).abs))
      (intervalIntegrable_const (c :=
        (lsol.maxDensity * c₃ * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx + μ * c₃ * K_vx) *
          Real.exp (-(c₁ / 2) * t)))
    dsimp only [g1, g2, Pi.add_apply, Pi.mul_apply] at hm hadd
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hadd
    dsimp only [C_flux]
    linarith [show (1 - (-1 : ℝ)) *
        ((lsol.maxDensity * c₃ * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx + μ * c₃ * K_vx) *
          Real.exp (-(c₁ / 2) * t)) =
        (2 * lsol.maxDensity * c₃ * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx +
          2 * μ * c₃ * K_vx) * Real.exp (-(c₁ / 2) * t) by ring,
      show (Real.sqrt (2 * lsol.maxDensity * B) +
        2 * lsol.maxDensity * c₃ * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx +
        2 * μ * c₃ * K_vx) * Real.exp (-(c₁ / 2) * t) =
        Real.sqrt (2 * lsol.maxDensity * B) * Real.exp (-(c₁ / 2) * t) +
        (2 * lsol.maxDensity * c₃ * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx +
          2 * μ * c₃ * K_vx) * Real.exp (-(c₁ / 2) * t) by ring]
  obtain ⟨_, hη_x_hi, _, _⟩ := lsol.jacobian_bounds_of_apriori hμ hκ (hap ht) hx ⟨ht, le_rfl⟩
  have hη_pos := tr.ηx_pos hx ht
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hΘx_eq : |lsol.Θx x t| = (tr.ηx x t / κ) * |flux x| := by
    dsimp only [flux, lsol]
    simp only [toLagrangianNSFSol_ηx_apply]
    rw [abs_mul, abs_of_pos hκ, abs_div, abs_of_pos hη_pos]
    field_simp
  rw [hΘx_eq]
  have hratio : tr.ηx x t / κ ≤ 2 * c₃ / κ := div_le_div_of_nonneg_right hη_x_hi hκ.le
  have hprod := mul_le_mul hratio (hflux_abs.trans hint_rhs) (abs_nonneg _) (by positivity)
  dsimp only [C_Θx_sup, thetaxSupConstNSF, C_flux, lsol, c₃, c₁, K_vx, K_Θx] at hprod ⊢
  linarith [show (2 * c₃ / κ) * (C_flux * Real.exp (-(c₁ / 2) * t)) =
    ((2 * c₃ / κ) * C_flux) * Real.exp (-(c₁ / 2) * t) by ring]

/-- Pointwise exponential decay of $|\Theta_x(x, t)|$ at rate $\mathfrak{c}_1 / 2$ on $[-1, 1]$. -/
theorem thetax_sup_exp_decay (hμ : 0 < μ) (hκ : 0 < κ) (hM : 1 ≤ M)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hap : ∀ {T : ℝ}, 0 ≤ T → (tr.toLagrangianNSFSol hμ).AprioriTempBound T)
    (hE_le : ∀ {t : ℝ}, 0 ≤ t → (tr.toLagrangianNSFSol hμ).nsfTotalEnergy μ κ t ≤ B) :
    ∃ C_Θx_sup : ℝ, 0 ≤ C_Θx_sup ∧ ∀ {t : ℝ}, 0 ≤ t → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(tr.toLagrangianNSFSol hμ).Θx x t| ≤
        C_Θx_sup * Real.exp (-((tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ / 2) * t) := by
  let lsol := tr.toLagrangianNSFSol hμ
  have hc₃_pos : 0 < lsol.nsfJacobianBound μ := lsol.nsfJacobianBound_pos hμ
  have hc₁_pos : 0 < lsol.nsfDecayRate μ κ := lsol.nsfDecayRate_pos hμ hκ
  have hmd_pos : 0 < lsol.maxDensity := lsol.maxDensity_pos
  have hvx_pos : 0 < lsol.vxSupCoeff μ := lsol.vxSupCoeff_pos hμ
  have hG0_nn : 0 ≤ lsol.initialTempGradEnergy := lsol.initialTempGradEnergy_nonneg
  have hC_nn : 0 ≤ tr.thetaxSupConstNSF hμ κ B := by
    dsimp only [thetaxSupConstNSF]; positivity
  exact ⟨tr.thetaxSupConstNSF hμ κ B, hC_nn,
    fun ht _ hx ↦ tr.thetax_sup_exp_decay_explicit hμ hκ hM hB_nn hap hE_le ht hx⟩

/-- Explicit prefactor `ThetaxxDecayConstNSF` for $\|\Theta_{xx}(t)\|_{L^2(-1, 1)}^2$ parameterized
by $B \ge 0$ and $|\rho_y(\cdot, 0)| \le M_{\rho_y}$. -/
@[expose] def ThetaxxDecayConstNSF (hμ : 0 < μ) (κ B M_ρy : ℝ) : ℝ :=
  let lsol := tr.toLagrangianNSFSol hμ
  let c₃ := lsol.nsfJacobianBound μ
  let c₁ := lsol.nsfDecayRate μ κ
  let K_Θx := lsol.initialTempGradEnergy + (c₁ + 1) * B
  let K_vx := lsol.vxSupCoeff μ * (B + K_Θx)
  let C_eta := tr.etaxxBoundConstNSF hμ κ B M_ρy
  let C_Θx_sup := tr.thetaxSupConstNSF hμ κ B
  (2 * (κ * c₃ * C_Θx_sup) ^ 2 * C_eta ^ 2 +
    24 * c₃ ^ 2 * lsol.maxDensity * B +
    48 * c₃ ^ 2 * (lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx * c₃) ^ 2 +
    48 * c₃ ^ 2 * (μ * K_vx * c₃) ^ 2) / κ ^ 2

/-- **Explicit exponential $L^2(-1, 1)$ decay of $\Theta_{xx}(t)$** parameterized by $B \ge 0$ and
$|\rho_y(\cdot, 0)| \le M_{\rho_y}$. -/
theorem Thetaxx_l2_exp_decay_of_rhoy_le (hμ : 0 < μ) (hκ : 0 < κ) (hM : 1 ≤ M)
    {B : ℝ} (hB_nn : 0 ≤ B)
    {M_ρy : ℝ} (hM_ρy_nn : 0 ≤ M_ρy)
    (hM_ρy_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |sol.ρy x 0| ≤ M_ρy)
    (hap : ∀ {T : ℝ}, 0 ≤ T → (tr.toLagrangianNSFSol hμ).AprioriTempBound T)
    (hE_le : ∀ {t : ℝ}, 0 ≤ t → (tr.toLagrangianNSFSol hμ).nsfTotalEnergy μ κ t ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (-1 : ℝ)..1, (tr.toLagrangianNSFSol hμ).Θxx x t ^ 2 ≤
      tr.ThetaxxDecayConstNSF hμ κ B M_ρy *
        Real.exp (-(tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ * t) := by
  let lsol := tr.toLagrangianNSFSol hμ
  let c₃ := lsol.nsfJacobianBound μ
  let c₁ := lsol.nsfDecayRate μ κ
  have hc₃_pos : 0 < c₃ := lsol.nsfJacobianBound_pos hμ
  have hc₁_pos : 0 < c₁ := lsol.nsfDecayRate_pos hμ hκ
  have hM_pos : 0 < M := by linarith
  have hM2_ge : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hsub0 : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
  let C_eta := tr.etaxxBoundConstNSF hμ κ B M_ρy
  have hC_eta_bd : ∀ {s : ℝ}, 0 ≤ s → ∫ x in (-1 : ℝ)..1, tr.ηxx x s ^ 2 ≤ C_eta ^ 2 :=
    fun hs ↦ tr.etaxx_l2_bound_of_rhoy_le hμ hκ hM hB_nn hM_ρy_nn hM_ρy_bd hap hE_le hs
  let C_Θx_sup := tr.thetaxSupConstNSF hμ κ B
  have hC_Θx_sup_nn : 0 ≤ C_Θx_sup := by
    have := lsol.maxDensity_pos; have := lsol.vxSupCoeff_pos hμ
    have := lsol.initialTempGradEnergy_nonneg
    dsimp only [C_Θx_sup, thetaxSupConstNSF]; positivity
  have hΘx_sup_bd : ∀ {s : ℝ}, 0 ≤ s → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |lsol.Θx x s| ≤ C_Θx_sup * Real.exp (-(c₁ / 2) * s) :=
    fun hs _ hx ↦ tr.thetax_sup_exp_decay_explicit hμ hκ hM hB_nn hap hE_le hs hx
  let K_vx : ℝ := lsol.vxSupCoeff μ * (B + (lsol.initialTempGradEnergy + (c₁ + 1) * B))
  let K_Θx : ℝ := lsol.initialTempGradEnergy + (c₁ + 1) * B
  have hK_vx_nn : 0 ≤ K_vx := by
    have := lsol.vxSupCoeff_pos hμ; have := lsol.initialTempGradEnergy_nonneg; positivity
  have hK_Θx_nn : 0 ≤ K_Θx := by
    have := lsol.initialTempGradEnergy_nonneg; positivity
  let C_Thetaxx : ℝ := tr.ThetaxxDecayConstNSF hμ κ B M_ρy
  have hE_t := hE_le ht
  have hexp_pos := Real.exp_pos (c₁ * t)
  have hexp_inv : (Real.exp (c₁ * t))⁻¹ = Real.exp (-c₁ * t) := by
    rw [← Real.exp_neg]; ring_nf
  have hexp_2_le_1 : Real.exp (-2 * c₁ * t) ≤ Real.exp (-c₁ * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hΘx_int_t : ∫ y in (-1 : ℝ)..1, lsol.Θx y t ^ 2 ≤ K_Θx * Real.exp (-c₁ * t) := by
    have hΘx_bd := lsol.exp_thetax_l2_le_nsfTotalEnergy_of_le hμ hκ ht le_rfl
    rw [← hexp_inv, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]
    dsimp only [K_Θx, lsol, c₁] at hE_t hΘx_bd ⊢
    nlinarith
  have hvt_int_t : ∫ y in (-1 : ℝ)..1, ρ y 0 * lsol.vt y t ^ 2 ≤ B * Real.exp (-c₁ * t) := by
    rw [← hexp_inv, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]
    dsimp only [lsol, c₁] at hE_t ⊢
    rw [LagrangianNSFSol.nsfTotalEnergy_def] at hE_t
    simp only [toLagrangianNSFSol_v_apply, toLagrangianNSFSol_vt_apply,
      toLagrangianNSFSol_Θ_apply, toLagrangianNSFSol_Θt_apply, toLagrangianNSFSol_vx_apply,
      toLagrangianNSFSol_vxt_apply, toLagrangianNSFSol_Θx_apply,
      toLagrangianNSFSol_Θxt_apply] at hE_t ⊢
    have p1 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * u (tr.η y t) t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
    have p2 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * θ (tr.η y t) t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
    have p3 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * tr.Θt y t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
    have p4 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
        ((∫ y in (-1 : ℝ)..1, (sol.uy (tr.η y s) s * tr.ηx y s) ^ 2) +
          (∫ y in (-1 : ℝ)..1, tr.vxt y s ^ 2)) :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
    have p5 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
        ((∫ y in (-1 : ℝ)..1, (sol.θy (tr.η y s) s * tr.ηx y s) ^ 2) +
          (∫ y in (-1 : ℝ)..1, tr.Θxt y s ^ 2)) :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
    linarith
  have hΘt_int_t : ∫ y in (-1 : ℝ)..1, ρ y 0 * tr.Θt y t ^ 2 ≤ B * Real.exp (-c₁ * t) := by
    rw [← hexp_inv, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]
    dsimp only [lsol, c₁] at hE_t ⊢
    rw [LagrangianNSFSol.nsfTotalEnergy_def] at hE_t
    simp only [toLagrangianNSFSol_v_apply, toLagrangianNSFSol_vt_apply,
      toLagrangianNSFSol_Θ_apply, toLagrangianNSFSol_Θt_apply, toLagrangianNSFSol_vx_apply,
      toLagrangianNSFSol_vxt_apply, toLagrangianNSFSol_Θx_apply,
      toLagrangianNSFSol_Θxt_apply] at hE_t ⊢
    have p1 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * u (tr.η y t) t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
    have p2 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * tr.vt y t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
    have p3 : 0 ≤ Real.exp (lsol.nsfDecayRate μ κ * t) *
        ∫ y in (-1 : ℝ)..1, ρ y 0 * θ (tr.η y t) t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
        mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _))
    have p4 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
        ((∫ y in (-1 : ℝ)..1, (sol.uy (tr.η y s) s * tr.ηx y s) ^ 2) +
          (∫ y in (-1 : ℝ)..1, tr.vxt y s ^ 2)) :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
    have p5 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (lsol.nsfDecayRate μ κ * s) *
        ((∫ y in (-1 : ℝ)..1, (sol.θy (tr.η y s) s * tr.ηx y s) ^ 2) +
          (∫ y in (-1 : ℝ)..1, tr.Θxt y s ^ 2)) :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
    linarith
  have hvx_sup : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      lsol.vx y t ^ 2 ≤ K_vx * Real.exp (-c₁ * t) := by
    intro y hy
    have h1 := lsol.vx_sq_le_vxSupBound hμ hκ (hap ht) hy ⟨ht, le_rfl⟩
    rw [LagrangianNSFSol.vxSupBound_def] at h1
    have hM4_le : 1 / M ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hM
    have hΘx_nn : 0 ≤ ∫ z in (-1 : ℝ)..1, lsol.Θx z t ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hcoeff_ne : lsol.vxSupCoeff μ ≠ 0 := (lsol.vxSupCoeff_pos hμ).ne'
    have hK_div : K_vx / lsol.vxSupCoeff μ = B + K_Θx := by
      dsimp only [K_vx, K_Θx]; field_simp
    have hsum_bd :
        (∫ z in (-1 : ℝ)..1, ρ z 0 * lsol.vt z t ^ 2) +
          (1 / M ^ 4) * (∫ z in (-1 : ℝ)..1, lsol.Θx z t ^ 2) ≤
          (K_vx / lsol.vxSupCoeff μ) * Real.exp (-c₁ * t) := by
      rw [hK_div]
      nlinarith [hvt_int_t, hΘx_int_t,
        show (B + K_Θx) * Real.exp (-c₁ * t) =
          B * Real.exp (-c₁ * t) + K_Θx * Real.exp (-c₁ * t) by ring]
    have hmul := mul_le_mul_of_nonneg_left hsum_bd (lsol.vxSupCoeff_pos hμ).le
    have hrhs : lsol.vxSupCoeff μ * ((K_vx / lsol.vxSupCoeff μ) * Real.exp (-c₁ * t)) =
        K_vx * Real.exp (-c₁ * t) := by field_simp
    linarith
  have hvx_abs : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |lsol.vx y t| ≤ Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t) := by
    intro y hy
    have hsq1 : lsol.vx y t ^ 2 ≤ (Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK_vx_nn,
        show Real.exp (-(c₁ / 2) * t) ^ 2 = Real.exp (-c₁ * t) by
          rw [sq, ← Real.exp_add]; congr 1; ring]
      exact hvx_sup y hy
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq1 (by positivity))
  have hΘ_sup : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |lsol.Θ y t| ≤ Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t) := by
    intro y hy
    have hsup := dirichlet_sup_sq_le_two_mul_integral_deriv_sq
      (fun _ hz ↦ lsol.hasDerivAt_Θ_x ht hz) (sliceTh lsol.Θx_cont ht)
      (lsol.Θ_bc_left ht) hy
    have hsq : lsol.Θ y t ^ 2 ≤ (Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity),
        show Real.exp (-(c₁ / 2) * t) ^ 2 = Real.exp (-c₁ * t) by
          rw [sq, ← Real.exp_add]; congr 1; ring]
      linarith [hΘx_int_t]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
  have hpt : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      (κ * lsol.Θxx y t) ^ 2 ≤
        (2 * (κ * c₃ * C_Θx_sup) ^ 2 * Real.exp (-c₁ * t)) * tr.ηxx y t ^ 2 +
        (24 * c₃ ^ 2 * lsol.maxDensity) * (ρ y 0 * tr.Θt y t ^ 2) +
        (24 * c₃ ^ 2 * (lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx * c₃) ^ 2 +
          24 * c₃ ^ 2 * (μ * K_vx * c₃) ^ 2) * Real.exp (-c₁ * t) := by
    intro y hy
    obtain ⟨_, hη_x_hi, _, hinv_x⟩ := lsol.jacobian_bounds_of_apriori hμ hκ (hap ht) hy ⟨ht, le_rfl⟩
    have hη_pos := tr.ηx_pos hy ht
    have hρ_nn := (lsol.ρ₀_pos hy).le
    have h1M : 1 / M ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hM2_ge
    have hcoef_sq : (κ * (lsol.Θx y t / tr.ηx y t)) ^ 2 ≤
        (κ * c₃ * C_Θx_sup) ^ 2 * Real.exp (-c₁ * t) := by
      rw [← sq_abs]
      have habs : |κ * (lsol.Θx y t / tr.ηx y t)| ≤
          (κ * c₃ * C_Θx_sup) * Real.exp (-(c₁ / 2) * t) := by
        rw [abs_mul, abs_of_pos hκ, abs_div, abs_of_pos hη_pos, div_eq_mul_inv]
        have hm := mul_le_mul_of_nonneg_left
          (mul_le_mul (hΘx_sup_bd ht y hy) hinv_x (inv_nonneg.mpr hη_pos.le) (by positivity)) hκ.le
        dsimp only [c₁, c₃, lsol] at hm ⊢
        simp only [toLagrangianNSFSol_ηx_apply] at hm
        linarith [show κ * (C_Θx_sup *
            Real.exp (-((tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ / 2) * t) *
            (tr.toLagrangianNSFSol hμ).nsfJacobianBound μ) =
          (κ * (tr.toLagrangianNSFSol hμ).nsfJacobianBound μ * C_Θx_sup) *
            Real.exp (-((tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ / 2) * t) by ring]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [mul_pow, show Real.exp (-(c₁ / 2) * t) ^ 2 = Real.exp (-c₁ * t) by
        rw [sq, ← Real.exp_add]; congr 1; ring] at hsq
      exact hsq
    have ht_a : (ρ y 0 * tr.Θt y t) ^ 2 ≤ lsol.maxDensity * (ρ y 0 * tr.Θt y t ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right (lsol.le_maxDensity hy)
        (mul_nonneg hρ_nn (sq_nonneg (tr.Θt y t)))
      linarith [show (ρ y 0 * tr.Θt y t) ^ 2 = ρ y 0 * (ρ y 0 * tr.Θt y t ^ 2) by ring]
    have ht_b : ((1 / M ^ 2) * ρ y 0 * lsol.Θ y t * (lsol.vx y t / tr.ηx y t)) ^ 2 ≤
        (lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx * c₃) ^ 2 *
          Real.exp (-c₁ * t) := by
      rw [← sq_abs]
      have habs : |(1 / M ^ 2) * ρ y 0 * lsol.Θ y t * (lsol.vx y t / tr.ηx y t)| ≤
          (lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx * c₃) *
            Real.exp (-c₁ * t) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / M ^ 2),
          abs_of_nonneg hρ_nn, abs_div, abs_of_pos hη_pos, div_eq_mul_inv]
        have hm1 : |lsol.Θ y t| * (|lsol.vx y t| * (tr.ηx y t)⁻¹) ≤
            (Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t)) *
              ((Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t)) * c₃) :=
          mul_le_mul (hΘ_sup y hy)
            (mul_le_mul (hvx_abs y hy) hinv_x (inv_nonneg.mpr hη_pos.le) (by positivity))
            (by positivity) (by positivity)
        have hm2 := mul_le_mul (mul_le_mul h1M (lsol.le_maxDensity hy) hρ_nn zero_le_one)
          hm1 (by positivity) (by have := lsol.maxDensity_pos; positivity)
        rw [one_div] at hm2
        have heq_r : 1 * lsol.maxDensity *
            ((Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t)) *
              ((Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t)) * c₃)) =
            (lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx * c₃) *
              Real.exp (-c₁ * t) := by
          have hexp2 : Real.exp (-(c₁ / 2) * t) * Real.exp (-(c₁ / 2) * t) =
              Real.exp (-c₁ * t) := by
            rw [← Real.exp_add]; congr 1; ring
          calc
            1 * lsol.maxDensity *
                ((Real.sqrt (2 * K_Θx) * Real.exp (-(c₁ / 2) * t)) *
                  ((Real.sqrt K_vx * Real.exp (-(c₁ / 2) * t)) * c₃))
                = (lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx * c₃) *
                    (Real.exp (-(c₁ / 2) * t) * Real.exp (-(c₁ / 2) * t)) := by ring
            _ = (lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx * c₃) *
                  Real.exp (-c₁ * t) := by rw [hexp2]
        linarith [show 1 * (M ^ 2)⁻¹ * ρ y 0 * |lsol.Θ y t| * (|lsol.vx y t| / tr.ηx y t) =
          1 * (M ^ 2)⁻¹ * ρ y 0 * (|lsol.Θ y t| * (|lsol.vx y t| * (tr.ηx y t)⁻¹)) by ring]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [mul_pow, show Real.exp (-c₁ * t) ^ 2 = Real.exp (-2 * c₁ * t) by
        rw [sq, ← Real.exp_add]; congr 1; ring] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_left hexp_2_le_1 (sq_nonneg _))
    have ht_c : (μ * (lsol.vx y t ^ 2 / tr.ηx y t)) ^ 2 ≤
        (μ * K_vx * c₃) ^ 2 * Real.exp (-c₁ * t) := by
      rw [← sq_abs]
      have habs : |μ * (lsol.vx y t ^ 2 / tr.ηx y t)| ≤ (μ * K_vx * c₃) * Real.exp (-c₁ * t) := by
        rw [abs_mul, abs_of_pos hμ, abs_div, abs_pow, sq_abs, abs_of_pos hη_pos, div_eq_mul_inv]
        have hm := mul_le_mul_of_nonneg_left
          (mul_le_mul (hvx_sup y hy) hinv_x (inv_nonneg.mpr hη_pos.le) (by positivity)) hμ.le
        dsimp only [c₃, lsol] at hm ⊢
        simp only [toLagrangianNSFSol_ηx_apply] at hm
        linarith [show μ * (K_vx * Real.exp (-c₁ * t) *
            (tr.toLagrangianNSFSol hμ).nsfJacobianBound μ) =
          (μ * K_vx * (tr.toLagrangianNSFSol hμ).nsfJacobianBound μ) * Real.exp (-c₁ * t) by ring]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [mul_pow, show Real.exp (-c₁ * t) ^ 2 = Real.exp (-2 * c₁ * t) by
        rw [sq, ← Real.exp_add]; congr 1; ring] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_left hexp_2_le_1 (sq_nonneg _))
    rw [tr.kappa_Thetaxx_eq hμ hy ht]
    set p := κ * (lsol.Θx y t / tr.ηx y t) * tr.ηxx y t
    set a1 := ρ y 0 * tr.Θt y t
    set a2 := (1 / M ^ 2) * ρ y 0 * lsol.Θ y t * (lsol.vx y t / tr.ηx y t)
    set a3 := μ * (lsol.vx y t ^ 2 / tr.ηx y t)
    have hη_sq : tr.ηx y t ^ 2 ≤ 4 * c₃ ^ 2 := by
      have := pow_le_pow_left₀ hη_pos.le hη_x_hi 2
      linarith [show (2 * c₃) ^ 2 = 4 * c₃ ^ 2 by ring]
    have hsplit_sq : (p + tr.ηx y t * (a1 + a2 - a3)) ^ 2 ≤
        2 * p ^ 2 + 2 * (4 * c₃ ^ 2) * (3 * a1 ^ 2 + 3 * a2 ^ 2 + 3 * a3 ^ 2) := by
      have h1 : (p + tr.ηx y t * (a1 + a2 - a3)) ^ 2 ≤
          2 * p ^ 2 + 2 * (tr.ηx y t ^ 2 * (a1 + a2 - a3) ^ 2) := by
        linarith [sq_nonneg (p - tr.ηx y t * (a1 + a2 - a3)),
          show (p + tr.ηx y t * (a1 + a2 - a3)) ^ 2 + (p - tr.ηx y t * (a1 + a2 - a3)) ^ 2 =
            2 * p ^ 2 + 2 * (tr.ηx y t ^ 2 * (a1 + a2 - a3) ^ 2) by ring]
      have h2 : (a1 + a2 - a3) ^ 2 ≤ 3 * a1 ^ 2 + 3 * a2 ^ 2 + 3 * a3 ^ 2 := by
        linarith [sq_nonneg (a1 - a2), sq_nonneg (a1 + a3), sq_nonneg (a2 + a3),
          show (a1 + a2 - a3) ^ 2 + (a1 - a2) ^ 2 + (a1 + a3) ^ 2 + (a2 + a3) ^ 2 =
            3 * a1 ^ 2 + 3 * a2 ^ 2 + 3 * a3 ^ 2 by ring]
      have h3 : tr.ηx y t ^ 2 * (a1 + a2 - a3) ^ 2 ≤
          (4 * c₃ ^ 2) * (3 * a1 ^ 2 + 3 * a2 ^ 2 + 3 * a3 ^ 2) :=
        mul_le_mul hη_sq h2 (sq_nonneg _) (by positivity)
      linarith
    have hp_sq : p ^ 2 ≤ (κ * c₃ * C_Θx_sup) ^ 2 * Real.exp (-c₁ * t) * tr.ηxx y t ^ 2 := by
      dsimp only [p]; rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hcoef_sq (sq_nonneg _)
    have h24_mul := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht_a (by norm_num : (0 : ℝ) ≤ 3))
        (mul_le_mul_of_nonneg_left ht_b (by norm_num : (0 : ℝ) ≤ 3)))
        (mul_le_mul_of_nonneg_left ht_c (by norm_num : (0 : ℝ) ≤ 3)))
      (by positivity : 0 ≤ 2 * (4 * c₃ ^ 2))
    linarith [h24_mul, show 2 * (4 * c₃ ^ 2) *
        (3 * (lsol.maxDensity * (ρ y 0 * tr.Θt y t ^ 2)) +
          3 * ((lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx * c₃) ^ 2 *
            Real.exp (-c₁ * t)) +
          3 * ((μ * K_vx * c₃) ^ 2 * Real.exp (-c₁ * t))) =
        (24 * c₃ ^ 2 * lsol.maxDensity) * (ρ y 0 * tr.Θt y t ^ 2) +
        (24 * c₃ ^ 2 * (lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx * c₃) ^ 2 +
          24 * c₃ ^ 2 * (μ * K_vx * c₃) ^ 2) * Real.exp (-c₁ * t) by ring]
  have hint_mono := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    (intIccTh (by norm_num) ((continuousOn_const.mul (sliceTh lsol.Θxx_cont ht)).pow 2))
    (intIccTh (by norm_num)
      (((continuousOn_const.mul ((sliceTh tr.ηxx_cont ht).pow 2)).add
        (continuousOn_const.mul (lsol.ρ₀_cont.mul ((sliceTh tr.Θt_cont ht).pow 2)))).add
        continuousOn_const))
    hpt
  have hadd1 := intervalIntegral.integral_add
    (intIccTh (by norm_num)
      (((continuousOn_const (c := 2 * (κ * c₃ * C_Θx_sup) ^ 2 * Real.exp (-c₁ * t))).mul
        ((sliceTh tr.ηxx_cont ht).pow 2)).add
      ((continuousOn_const (c := 24 * c₃ ^ 2 * lsol.maxDensity)).mul
        (lsol.ρ₀_cont.mul ((sliceTh tr.Θt_cont ht).pow 2)))))
    (intervalIntegrable_const (c :=
      (24 * c₃ ^ 2 * (lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx * c₃) ^ 2 +
        24 * c₃ ^ 2 * (μ * K_vx * c₃) ^ 2) * Real.exp (-c₁ * t)))
  have hadd2 := intervalIntegral.integral_add
    (intIccTh (by norm_num)
      ((continuousOn_const (c := 2 * (κ * c₃ * C_Θx_sup) ^ 2 * Real.exp (-c₁ * t))).mul
        ((sliceTh tr.ηxx_cont ht).pow 2)))
    (intIccTh (by norm_num)
      ((continuousOn_const (c := 24 * c₃ ^ 2 * lsol.maxDensity)).mul
        (lsol.ρ₀_cont.mul ((sliceTh tr.Θt_cont ht).pow 2))))
  dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at hint_mono hadd1 hadd2
  rw [hadd1, hadd2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    at hint_mono
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hint_mono
  have hb1 := mul_le_mul_of_nonneg_left (hC_eta_bd ht)
    (by positivity : 0 ≤ 2 * (κ * c₃ * C_Θx_sup) ^ 2 * Real.exp (-c₁ * t))
  have hb2 := mul_le_mul_of_nonneg_left hΘt_int_t
    (by have := lsol.maxDensity_pos; positivity : 0 ≤ 24 * c₃ ^ 2 * lsol.maxDensity)
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hΘxx_eq : ∫ y in (-1 : ℝ)..1, lsol.Θxx y t ^ 2 =
      (1 / κ ^ 2) * ∫ y in (-1 : ℝ)..1, (κ * lsol.Θxx y t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro y _; field_simp
  rw [hΘxx_eq]
  have hmul_κ := mul_le_mul_of_nonneg_left
    (by linarith [show (2 * (κ * c₃ * C_Θx_sup) ^ 2 * Real.exp (-c₁ * t)) * C_eta ^ 2 +
        (24 * c₃ ^ 2 * lsol.maxDensity) * (B * Real.exp (-c₁ * t)) +
        (1 - (-1 : ℝ)) *
          ((24 * c₃ ^ 2 * (lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx * c₃) ^ 2 +
            24 * c₃ ^ 2 * (μ * K_vx * c₃) ^ 2) * Real.exp (-c₁ * t)) =
        (2 * (κ * c₃ * C_Θx_sup) ^ 2 * C_eta ^ 2 +
          24 * c₃ ^ 2 * lsol.maxDensity * B +
          48 * c₃ ^ 2 * (lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx * c₃) ^ 2 +
          48 * c₃ ^ 2 * (μ * K_vx * c₃) ^ 2) * Real.exp (-c₁ * t) by ring] :
      ∫ y in (-1 : ℝ)..1, (κ * lsol.Θxx y t) ^ 2 ≤
        (2 * (κ * c₃ * C_Θx_sup) ^ 2 * C_eta ^ 2 +
          24 * c₃ ^ 2 * lsol.maxDensity * B +
          48 * c₃ ^ 2 * (lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx * c₃) ^ 2 +
          48 * c₃ ^ 2 * (μ * K_vx * c₃) ^ 2) * Real.exp (-c₁ * t))
    (by positivity : 0 ≤ 1 / κ ^ 2)
  dsimp only [C_Thetaxx, ThetaxxDecayConstNSF, lsol, c₁, c₃, K_vx, K_Θx, C_eta, C_Θx_sup]
    at hmul_κ ⊢
  linarith [show (1 / κ ^ 2) *
      ((2 * (κ * c₃ * C_Θx_sup) ^ 2 * C_eta ^ 2 +
        24 * c₃ ^ 2 * lsol.maxDensity * B +
        48 * c₃ ^ 2 * (lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx * c₃) ^ 2 +
        48 * c₃ ^ 2 * (μ * K_vx * c₃) ^ 2) *
        Real.exp (-lsol.nsfDecayRate μ κ * t)) =
      ((2 * (κ * c₃ * C_Θx_sup) ^ 2 * C_eta ^ 2 +
        24 * c₃ ^ 2 * lsol.maxDensity * B +
        48 * c₃ ^ 2 * (lsol.maxDensity * Real.sqrt (2 * K_Θx) * Real.sqrt K_vx * c₃) ^ 2 +
        48 * c₃ ^ 2 * (μ * K_vx * c₃) ^ 2) / κ ^ 2) *
        Real.exp (-lsol.nsfDecayRate μ κ * t) by ring]

/-- **Exponential $L^2(-1, 1)$ decay of $\Theta_{xx}(t)$**: under the global *a priori*
temperature bound and uniform energy ceiling $B \ge 0$ with $M \ge 1$, there exists
$C_{\Theta_{xx}} \ge 0$ such that $\int_{-1}^1 \Theta_{xx}(x, t)^2\,dx \le
C_{\Theta_{xx}}\,e^{-\mathfrak{c}_1 t}$ for all $t \ge 0$. -/
theorem Thetaxx_l2_exp_decay (hμ : 0 < μ) (hκ : 0 < κ) (hM : 1 ≤ M)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hap : ∀ {T : ℝ}, 0 ≤ T → (tr.toLagrangianNSFSol hμ).AprioriTempBound T)
    (hE_le : ∀ {t : ℝ}, 0 ≤ t → (tr.toLagrangianNSFSol hμ).nsfTotalEnergy μ κ t ≤ B) :
    ∃ C_Thetaxx : ℝ, 0 ≤ C_Thetaxx ∧ ∀ {t : ℝ}, 0 ≤ t →
      ∫ x in (-1 : ℝ)..1, (tr.toLagrangianNSFSol hμ).Θxx x t ^ 2 ≤
        C_Thetaxx * Real.exp (-(tr.toLagrangianNSFSol hμ).nsfDecayRate μ κ * t) := by
  have hsub0 : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
  obtain ⟨M_ρy, hM_ρy_nn, hM_ρy_bd⟩ :=
    sup_bound_Icc_th ((slice_dom_th sol.ρy_cont le_rfl).mono hsub0)
  let lsol := tr.toLagrangianNSFSol hμ
  have hc₃_pos : 0 < lsol.nsfJacobianBound μ := lsol.nsfJacobianBound_pos hμ
  have hc₁_pos : 0 < lsol.nsfDecayRate μ κ := lsol.nsfDecayRate_pos hμ hκ
  have hmd_pos : 0 < lsol.maxDensity := lsol.maxDensity_pos
  have hvx_pos : 0 < lsol.vxSupCoeff μ := lsol.vxSupCoeff_pos hμ
  have hG0_nn : 0 ≤ lsol.initialTempGradEnergy := lsol.initialTempGradEnergy_nonneg
  have hC_nn : 0 ≤ tr.ThetaxxDecayConstNSF hμ κ B M_ρy := by
    dsimp only [ThetaxxDecayConstNSF]; positivity
  exact ⟨tr.ThetaxxDecayConstNSF hμ κ B M_ρy, hC_nn,
    fun ht ↦ tr.Thetaxx_l2_exp_decay_of_rhoy_le hμ hκ hM hB_nn hM_ρy_nn hM_ρy_bd hap hE_le ht⟩

/-! ### 3. Main Global Theorem for Almost-Pressureless Flow -/

/-- Explicit polynomial prefactor $C_B(M_{u_y}, M_{\theta_y}) > 0$ bounding
$B_{\mathcal{E}}(\mu, \kappa) \le C_B\,(\mathfrak{E}_0 + \mathfrak{E}_1 + \mathfrak{E}_0^3 +
\mathfrak{E}_1^3)$ with zero division by $\mathfrak{E}_0$ or $\mathfrak{E}_1$. -/
@[expose] def nsfEnergyPolyConst (hμ : 0 < μ) (κ M_uy0 M_θy0 : ℝ) : ℝ :=
  let K_init : ℝ := 3 + 2 * M_uy0 ^ 2 + 2 * M_θy0 ^ 2
  2 * (tr.toLagrangianNSFSol hμ).nsfMasterBaseCoeff μ κ * (K_init + 4 * K_init ^ 3)

/-- Domination of `basicInitialEnergy` and `nsfInitialEnergy` by Eulerian initial energies
$\mathfrak{E}_0, \mathfrak{E}_1$ given $|u_y(\cdot, 0)| \le M_{u_y}$ and
$|\theta_y(\cdot, 0)| \le M_{\theta_y}$. -/
theorem nsfInitialEnergy_and_basic_le (hμ : 0 < μ)
    {M_uy0 M_θy0 : ℝ}
    (hMuy0_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |sol.uy x 0| ≤ M_uy0)
    (hMθy0_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |sol.θy x 0| ≤ M_θy0)
    {E₀ : ℝ}
    (hE₀ : (∫ y in (-1 : ℝ)..1, ρ y 0) + (∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 ^ 2) +
      (∫ y in (-1 : ℝ)..1, ρ y 0 * sol.ut y 0 ^ 2) ≤ E₀)
    {E₁ : ℝ}
    (hE₁ : (∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0) + (∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0 ^ 2) +
      (∫ y in (-1 : ℝ)..1, ρ y 0 * sol.θt y 0 ^ 2) ≤ E₁) :
    0 ≤ E₀ ∧ 0 ≤ E₁ ∧
    (tr.toLagrangianNSFSol hμ).basicInitialEnergy ≤ E₀ + E₁ ∧
    (tr.toLagrangianNSFSol hμ).nsfInitialEnergy ≤
      (3 + 2 * M_uy0 ^ 2 + 2 * M_θy0 ^ 2) * (E₀ + E₁) := by
  let lsol := tr.toLagrangianNSFSol hμ
  have hsub0 : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
  have h0_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ y 0 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦ (sol.ρ_pos le_rfl (hsub0 hy)).le
  have h1_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
      mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _)
  have h2_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ y 0 * sol.ut y 0 ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
      mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _)
  have h3_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
      mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sol.θ_nonneg le_rfl (hsub0 hy))
  have h4_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0 ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
      mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _)
  have h5_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ y 0 * sol.θt y 0 ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
      mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _)
  have hE₀_nn : 0 ≤ E₀ := by linarith
  have hE₁_nn : 0 ≤ E₁ := by linarith
  have hk_le : lsol.initialKineticEnergy ≤ E₀ := by
    have hdef : lsol.initialKineticEnergy = ∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 ^ 2 := rfl
    linarith
  have hth1_le : lsol.initialThermalEnergy ≤ E₁ := by
    have hdef : lsol.initialThermalEnergy = ∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0 := rfl
    linarith
  have hth_le : lsol.initialThermalSqEnergy ≤ E₁ := by
    have hdef : lsol.initialThermalSqEnergy = ∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0 ^ 2 := rfl
    linarith
  have hbas_le : lsol.basicInitialEnergy ≤ E₀ + E₁ := by
    change (1 / 2) * lsol.initialKineticEnergy + lsol.initialThermalEnergy ≤ E₀ + E₁
    linarith [lsol.initialKineticEnergy_nonneg]
  have hacc_le : lsol.initialAccelEnergy ≤ (2 + 2 * M_uy0 ^ 2) * E₀ := by
    have hdef : lsol.initialAccelEnergy = ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x 0 ^ 2 := rfl
    rw [hdef]
    have hsum : (2 * ∫ x in (-1 : ℝ)..1, ρ x 0 * sol.ut x 0 ^ 2) +
        (2 * M_uy0 ^ 2) * ∫ x in (-1 : ℝ)..1, ρ x 0 * u x 0 ^ 2 =
        ∫ x in (-1 : ℝ)..1, (2 * (ρ x 0 * sol.ut x 0 ^ 2) +
          (2 * M_uy0 ^ 2) * (ρ x 0 * u x 0 ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      have hadd := intervalIntegral.integral_add
        (intIccTh (by norm_num) ((continuousOn_const (c := (2 : ℝ))).mul
          (((slice_dom_th sol.ρ_cont le_rfl).mono hsub0).mul
            (((slice_dom_th sol.ut_cont le_rfl).mono hsub0).pow 2))))
        (intIccTh (by norm_num) ((continuousOn_const (c := 2 * M_uy0 ^ 2)).mul
          (((slice_dom_th sol.ρ_cont le_rfl).mono hsub0).mul
            (((slice_dom_th sol.u_cont le_rfl).mono hsub0).pow 2))))
      dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at hadd
      exact hadd.symm
    have hint_le : ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.vt x 0 ^ 2 ≤
        (2 * ∫ x in (-1 : ℝ)..1, ρ x 0 * sol.ut x 0 ^ 2) +
          (2 * M_uy0 ^ 2) * ∫ x in (-1 : ℝ)..1, ρ x 0 * u x 0 ^ 2 := by
      rw [hsum]
      apply intervalIntegral.integral_mono_on (by norm_num)
        (intIccTh (by norm_num) (lsol.ρ₀_cont.mul ((sliceTh tr.vt_cont le_rfl).pow 2)))
        (intIccTh (by norm_num) (((continuousOn_const (c := (2 : ℝ))).mul
          (((slice_dom_th sol.ρ_cont le_rfl).mono hsub0).mul
            (((slice_dom_th sol.ut_cont le_rfl).mono hsub0).pow 2))).add
          ((continuousOn_const (c := 2 * M_uy0 ^ 2)).mul
            (((slice_dom_th sol.ρ_cont le_rfl).mono hsub0).mul
              (((slice_dom_th sol.u_cont le_rfl).mono hsub0).pow 2)))))
      intro x hx
      simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
      have hvt0 := tr.vt_eq_material hx le_rfl
      rw [tr.η_init hx] at hvt0
      have huy_sq : sol.uy x 0 ^ 2 ≤ M_uy0 ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMuy0_bd x hx) 2
      have hvt_sq : tr.vt x 0 ^ 2 ≤ 2 * sol.ut x 0 ^ 2 + 2 * M_uy0 ^ 2 * u x 0 ^ 2 := by
        rw [hvt0]
        have h1 : (sol.ut x 0 + sol.uy x 0 * u x 0) ^ 2 ≤
            2 * sol.ut x 0 ^ 2 + 2 * (sol.uy x 0 ^ 2 * u x 0 ^ 2) := by
          nlinarith [sq_nonneg (sol.ut x 0 - sol.uy x 0 * u x 0)]
        nlinarith [sq_nonneg (u x 0)]
      calc
        ρ x 0 * tr.vt x 0 ^ 2
            ≤ ρ x 0 * (2 * sol.ut x 0 ^ 2 + 2 * M_uy0 ^ 2 * u x 0 ^ 2) :=
              mul_le_mul_of_nonneg_left hvt_sq (lsol.ρ₀_pos hx).le
        _ = 2 * (ρ x 0 * sol.ut x 0 ^ 2) + (2 * M_uy0 ^ 2) * (ρ x 0 * u x 0 ^ 2) := by ring
    nlinarith [sq_nonneg M_uy0]
  have hthd_le : lsol.initialTempDerivEnergy ≤ 2 * E₁ + 2 * M_θy0 ^ 2 * E₀ := by
    have hdef : lsol.initialTempDerivEnergy = ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.Θt x 0 ^ 2 := rfl
    rw [hdef]
    have hsum : (2 * ∫ x in (-1 : ℝ)..1, ρ x 0 * sol.θt x 0 ^ 2) +
        (2 * M_θy0 ^ 2) * ∫ x in (-1 : ℝ)..1, ρ x 0 * u x 0 ^ 2 =
        ∫ x in (-1 : ℝ)..1, (2 * (ρ x 0 * sol.θt x 0 ^ 2) +
          (2 * M_θy0 ^ 2) * (ρ x 0 * u x 0 ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      have hadd := intervalIntegral.integral_add
        (intIccTh (by norm_num) ((continuousOn_const (c := (2 : ℝ))).mul
          (((slice_dom_th sol.ρ_cont le_rfl).mono hsub0).mul
            (((slice_dom_th sol.θt_cont le_rfl).mono hsub0).pow 2))))
        (intIccTh (by norm_num) ((continuousOn_const (c := 2 * M_θy0 ^ 2)).mul
          (((slice_dom_th sol.ρ_cont le_rfl).mono hsub0).mul
            (((slice_dom_th sol.u_cont le_rfl).mono hsub0).pow 2))))
      dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at hadd
      exact hadd.symm
    have hint_le : ∫ x in (-1 : ℝ)..1, ρ x 0 * tr.Θt x 0 ^ 2 ≤
        (2 * ∫ x in (-1 : ℝ)..1, ρ x 0 * sol.θt x 0 ^ 2) +
          (2 * M_θy0 ^ 2) * ∫ x in (-1 : ℝ)..1, ρ x 0 * u x 0 ^ 2 := by
      rw [hsum]
      apply intervalIntegral.integral_mono_on (by norm_num)
        (intIccTh (by norm_num) (lsol.ρ₀_cont.mul ((sliceTh tr.Θt_cont le_rfl).pow 2)))
        (intIccTh (by norm_num) (((continuousOn_const (c := (2 : ℝ))).mul
          (((slice_dom_th sol.ρ_cont le_rfl).mono hsub0).mul
            (((slice_dom_th sol.θt_cont le_rfl).mono hsub0).pow 2))).add
          ((continuousOn_const (c := 2 * M_θy0 ^ 2)).mul
            (((slice_dom_th sol.ρ_cont le_rfl).mono hsub0).mul
              (((slice_dom_th sol.u_cont le_rfl).mono hsub0).pow 2)))))
      intro x hx
      simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]
      have hΘt0 := tr.Θt_eq_material hx le_rfl
      rw [tr.η_init hx] at hΘt0
      have hθy_sq : sol.θy x 0 ^ 2 ≤ M_θy0 ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMθy0_bd x hx) 2
      have hΘt_sq : tr.Θt x 0 ^ 2 ≤ 2 * sol.θt x 0 ^ 2 + 2 * M_θy0 ^ 2 * u x 0 ^ 2 := by
        rw [hΘt0]
        have h1 : (sol.θt x 0 + sol.θy x 0 * u x 0) ^ 2 ≤
            2 * sol.θt x 0 ^ 2 + 2 * (sol.θy x 0 ^ 2 * u x 0 ^ 2) := by
          nlinarith [sq_nonneg (sol.θt x 0 - sol.θy x 0 * u x 0)]
        nlinarith [sq_nonneg (u x 0)]
      calc
        ρ x 0 * tr.Θt x 0 ^ 2
            ≤ ρ x 0 * (2 * sol.θt x 0 ^ 2 + 2 * M_θy0 ^ 2 * u x 0 ^ 2) :=
              mul_le_mul_of_nonneg_left hΘt_sq (lsol.ρ₀_pos hx).le
        _ = 2 * (ρ x 0 * sol.θt x 0 ^ 2) + (2 * M_θy0 ^ 2) * (ρ x 0 * u x 0 ^ 2) := by ring
    nlinarith [sq_nonneg M_θy0]
  have hEinit_le : lsol.nsfInitialEnergy ≤ (3 + 2 * M_uy0 ^ 2 + 2 * M_θy0 ^ 2) * (E₀ + E₁) := by
    rw [LagrangianNSFSol.nsfInitialEnergy_def]
    nlinarith [sq_nonneg M_uy0, sq_nonneg M_θy0]
  exact ⟨hE₀_nn, hE₁_nn, hbas_le, hEinit_le⟩

/-- Explicit polynomial domination of $B_{\mathcal{E}}(\mu, \kappa)$ given $|u_y(\cdot, 0)| \le
M_{u_y}$ and $|\theta_y(\cdot, 0)| \le M_{\theta_y}$, valid for all $\mathfrak{E}_0 \ge 0$ and
$\mathfrak{E}_1 \ge 0$ (including cold flows $\mathfrak{E}_1 = 0$). -/
theorem nsfEnergyBound_le_initial_poly_of_grad_le (hμ : 0 < μ) (hκ : 0 < κ)
    {M_uy0 M_θy0 : ℝ} (_hMuy0_nn : 0 ≤ M_uy0) (_hMθy0_nn : 0 ≤ M_θy0)
    (hMuy0_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |sol.uy x 0| ≤ M_uy0)
    (hMθy0_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |sol.θy x 0| ≤ M_θy0)
    {E₀ : ℝ}
    (hE₀ : (∫ y in (-1 : ℝ)..1, ρ y 0) + (∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 ^ 2) +
      (∫ y in (-1 : ℝ)..1, ρ y 0 * sol.ut y 0 ^ 2) ≤ E₀)
    {E₁ : ℝ}
    (hE₁ : (∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0) + (∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0 ^ 2) +
      (∫ y in (-1 : ℝ)..1, ρ y 0 * sol.θt y 0 ^ 2) ≤ E₁) :
    (tr.toLagrangianNSFSol hμ).nsfEnergyBound μ κ ≤
      tr.nsfEnergyPolyConst hμ κ M_uy0 M_θy0 * (E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3) := by
  let lsol := tr.toLagrangianNSFSol hμ
  obtain ⟨hE₀_nn, hE₁_nn, _, hEinit_le⟩ :=
    tr.nsfInitialEnergy_and_basic_le hμ hMuy0_bd hMθy0_bd hE₀ hE₁
  let K_init : ℝ := 3 + 2 * M_uy0 ^ 2 + 2 * M_θy0 ^ 2
  have hK_init_pos : 0 < K_init := by positivity
  have hEinit_le' : lsol.nsfInitialEnergy ≤ K_init * (E₀ + E₁) := hEinit_le
  have hEinit3_le : lsol.nsfInitialEnergy ^ 3 ≤ 4 * K_init ^ 3 * (E₀ ^ 3 + E₁ ^ 3) := by
    have hpow := pow_le_pow_left₀ lsol.nsfInitialEnergy_nonneg hEinit_le' 3
    have hcube : (E₀ + E₁) ^ 3 ≤ 4 * (E₀ ^ 3 + E₁ ^ 3) := by
      nlinarith [sq_nonneg (E₀ - E₁)]
    have hm := mul_le_mul_of_nonneg_left hcube (pow_nonneg hK_init_pos.le 3)
    linarith [show (K_init * (E₀ + E₁)) ^ 3 = K_init ^ 3 * (E₀ + E₁) ^ 3 by ring,
      show K_init ^ 3 * (4 * (E₀ ^ 3 + E₁ ^ 3)) = 4 * K_init ^ 3 * (E₀ ^ 3 + E₁ ^ 3) by ring]
  let C_master := lsol.nsfMasterBaseCoeff μ κ
  have hCm_pos : 0 < C_master := lsol.nsfMasterBaseCoeff_pos hμ hκ
  rw [LagrangianNSFSol.nsfEnergyBound_def] at *
  dsimp only [nsfEnergyPolyConst, C_master, lsol] at *
  have hsum_le : (tr.toLagrangianNSFSol hμ).nsfInitialEnergy +
      (tr.toLagrangianNSFSol hμ).nsfInitialEnergy ^ 3 ≤
      (K_init + 4 * K_init ^ 3) * (E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3) := by
    have hK_nn : 0 ≤ K_init := hK_init_pos.le
    have hK3_nn : 0 ≤ 4 * K_init ^ 3 := by positivity
    have hc3_nn : 0 ≤ E₀ ^ 3 + E₁ ^ 3 := by positivity
    have hp1 : K_init * (E₀ + E₁) ≤ K_init * (E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith) hK_nn
    have hp2 : 4 * K_init ^ 3 * (E₀ ^ 3 + E₁ ^ 3) ≤
        (4 * K_init ^ 3) * (E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith) hK3_nn
    linarith [show K_init * (E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3) +
        (4 * K_init ^ 3) * (E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3) =
      (K_init + 4 * K_init ^ 3) * (E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3) by ring]
  have hmul_cm := mul_le_mul_of_nonneg_left hsum_le
    (by positivity : 0 ≤ 2 * (tr.toLagrangianNSFSol hμ).nsfMasterBaseCoeff μ κ)
  linarith [show 2 * (tr.toLagrangianNSFSol hμ).nsfMasterBaseCoeff μ κ *
      (K_init + 4 * K_init ^ 3) * (E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3) =
    2 * (tr.toLagrangianNSFSol hμ).nsfMasterBaseCoeff μ κ *
      ((K_init + 4 * K_init ^ 3) * (E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3)) by ring]

/-- Polynomial domination of the uniform energy ceiling $B_{\mathcal{E}}(\mu, \kappa)$ by
$C_B(\mathfrak{E}_0 + \mathfrak{E}_1 + \mathfrak{E}_0^3 + \mathfrak{E}_1^3)$, valid for all
$\mathfrak{E}_0 \ge 0$ and $\mathfrak{E}_1 \ge 0$. -/
theorem nsfEnergyBound_le_initial_poly (hμ : 0 < μ) (hκ : 0 < κ)
    {E₀ : ℝ}
    (hE₀ : (∫ y in (-1 : ℝ)..1, ρ y 0) + (∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 ^ 2) +
      (∫ y in (-1 : ℝ)..1, ρ y 0 * sol.ut y 0 ^ 2) ≤ E₀)
    {E₁ : ℝ}
    (hE₁ : (∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0) + (∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0 ^ 2) +
      (∫ y in (-1 : ℝ)..1, ρ y 0 * sol.θt y 0 ^ 2) ≤ E₁) :
    ∃ C_B : ℝ, 0 < C_B ∧
      (tr.toLagrangianNSFSol hμ).nsfEnergyBound μ κ ≤
        C_B * (E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3) := by
  have hsub0 : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
  obtain ⟨M_uy0, hMuy0_nn, hMuy0_bd⟩ :=
    sup_bound_Icc_th ((slice_dom_th sol.uy_cont le_rfl).mono hsub0)
  obtain ⟨M_θy0, hMθy0_nn, hMθy0_bd⟩ :=
    sup_bound_Icc_th ((slice_dom_th sol.θy_cont le_rfl).mono hsub0)
  have hCm_pos : 0 < (tr.toLagrangianNSFSol hμ).nsfMasterBaseCoeff μ κ :=
    (tr.toLagrangianNSFSol hμ).nsfMasterBaseCoeff_pos hμ hκ
  have hCB_pos : 0 < tr.nsfEnergyPolyConst hμ κ M_uy0 M_θy0 := by
    dsimp only [nsfEnergyPolyConst]; positivity
  exact ⟨tr.nsfEnergyPolyConst hμ κ M_uy0 M_θy0, hCB_pos,
    tr.nsfEnergyBound_le_initial_poly_of_grad_le hμ hκ hMuy0_nn hMθy0_nn hMuy0_bd hMθy0_bd hE₀ hE₁⟩

end NSFLagrangianTrajectoryMap

end
end

end Papers.arxiv_2504_05130
