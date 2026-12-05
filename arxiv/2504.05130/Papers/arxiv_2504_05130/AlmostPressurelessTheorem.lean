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
public import Papers.arxiv_2504_05130.AlmostPressurelessDissipation
public import Papers.arxiv_2504_05130.AlmostPressurelessSublevel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Almost-Pressureless Navier–Stokes–Fourier Flow: Main Global Theorem & Concrete Witness

Formalization of Theorem 2 and Section 3.3 of
Xin Liu, *Viscous pressureless flows with free boundary in one space dimension: The constant
viscosity case*, `arXiv:2504.05130`.

## Main Definitions and Theorems

- `thm_almost_pressureless_uniform`: **Theorem 2 — Sublevel-Uniform Global Estimate**, establishing
  constants $M_0 \ge 1$, $C_{\mathrm{len}} > 0$, and $C_{\mathrm{ene}} > 0$ quantified uniformly
  over bounded initial-data sublevel sets (including cold flows $\mathfrak{E}_1 = 0$).
- `NSFLagrangianTrajectoryMap.thm_almost_pressureless`: Per-solution corollary for any
  $M \ge \mathrm{nsfThresholdM}(\mu, \kappa)$ and $\mathfrak{E}_0, \mathfrak{E}_1 \ge 0$.
- `EulerianNSFSol.thm_almost_pressureless_general`: General-momentum Remark 1(ii) corollary via
  `EulerianNSFSol.galileanShift`.
- `inhomogeneousTranslatingNSF_satisfies_thm2`: Moving-boundary, spatially inhomogeneous,
  time-dependent witness instantiating Theorem 2 (including cold flows $\mathfrak{E}_1 = 0$).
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

private lemma slice_domTh {a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (movingDomain a b)) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun y ↦ f y t) (Set.Icc (a t) (b t)) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hy ↦ ⟨ht, hy⟩


/-- **Theorem 2 — Sublevel-Uniform Global Estimate**:
for $\mu > 0$, $\kappa > 0$, positive density bounds $0 < \rho_{\min} \le \rho_{\max}$,
initial-energy ceiling $E_{\max} \ge 0$, and initial spatial-gradient bounds
$M_{\rho_y}, M_{u_y}, M_{\theta_y} \ge 0$, there exist explicit constants
$M_0 \ge 1$, $C_{\mathrm{len}} > 0$, and $C_{\mathrm{ene}} > 0$ depending **only** on
$(\mu, \kappa, \rho_{\min}, \rho_{\max}, E_{\max}, M_{\rho_y}, M_{u_y}, M_{\theta_y})$ —
uniformly across all $M \ge M_0$, all global strong solutions $(\rho, u, \theta)$ in the
sublevel class, and all initial energy bounds $\mathfrak{E}_0, \mathfrak{E}_1 \le E_{\max}$
(including cold flows $\mathfrak{E}_1 = 0$) — such that $b(t) - a(t) < C_{\mathrm{len}}$ for all
$t \ge 0$ and the combined instantaneous Eulerian energy at $t \ge 0$ plus integrated dissipation
on $[0, T]$ ($T \ge 0$) is strictly bounded by
$C_{\mathrm{ene}}\,(\mathfrak{E}_0 + \mathfrak{E}_1 + \mathfrak{E}_0^3 + \mathfrak{E}_1^3)$. -/
theorem thm_almost_pressureless_uniform
    {μ κ ρ_min ρ_max E_max M_ρy0 M_uy0 M_θy0 : ℝ}
    (hμ : 0 < μ) (hκ : 0 < κ)
    (hρ_min : 0 < ρ_min) (hρ_le : ρ_min ≤ ρ_max) (hE_max : 0 ≤ E_max)
    (hMρy0_nn : 0 ≤ M_ρy0) (hMuy0_nn : 0 ≤ M_uy0) (hMθy0_nn : 0 ≤ M_θy0) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∃ C_len : ℝ, 0 < C_len ∧ ∃ C_ene : ℝ, 0 < C_ene ∧
      ∀ {M : ℝ} {a b : ℝ → ℝ} {ρ u θ : ℝ → ℝ → ℝ}
        (sol : EulerianNSFSol μ κ M a b ρ u θ),
        NSFLagrangianTrajectoryMap sol →
        ∀ {E₀ E₁ : ℝ},
          M₀ ≤ M →
          (∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 = 0) →
          (∀ x ∈ Set.Icc (-1 : ℝ) 1, ρ_min ≤ ρ x 0 ∧ ρ x 0 ≤ ρ_max) →
          (∀ x ∈ Set.Icc (-1 : ℝ) 1, |sol.ρy x 0| ≤ M_ρy0) →
          (∀ x ∈ Set.Icc (-1 : ℝ) 1, |sol.uy x 0| ≤ M_uy0) →
          (∀ x ∈ Set.Icc (-1 : ℝ) 1, |sol.θy x 0| ≤ M_θy0) →
          (∫ y in (-1 : ℝ)..1, ρ y 0) + (∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 ^ 2) +
            (∫ y in (-1 : ℝ)..1, ρ y 0 * sol.ut y 0 ^ 2) ≤ E₀ →
          E₀ ≤ E_max →
          (∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0) + (∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0 ^ 2) +
            (∫ y in (-1 : ℝ)..1, ρ y 0 * sol.θt y 0 ^ 2) ≤ E₁ →
          E₁ ≤ E_max →
          (∀ {t : ℝ}, 0 ≤ t → b t - a t < C_len) ∧
          (∀ {t T : ℝ}, 0 ≤ t → 0 ≤ T →
            (∫ y in (a t)..(b t), ρ y t * u y t ^ 2) +
              (∫ y in (a t)..(b t), ρ y t * sol.ut y t ^ 2) +
              (∫ y in (a t)..(b t), ρ y t * θ y t) +
              (∫ y in (a t)..(b t), ρ y t * θ y t ^ 2) +
              (∫ y in (a t)..(b t), ρ y t * sol.θt y t ^ 2) +
            (∫ s in (0 : ℝ)..T,
              ((∫ y in (a s)..(b s), sol.uy y s ^ 2) +
                (∫ y in (a s)..(b s), sol.uyt y s ^ 2) +
                (∫ y in (a s)..(b s), sol.θy y s ^ 2) +
                (∫ y in (a s)..(b s), sol.θyt y s ^ 2))) <
            C_ene * (E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3)) := by
  have hρ_max : 0 < ρ_max := hρ_min.trans_le hρ_le
  set M₀ := nsfSublevelThresholdM μ κ ρ_max E_max M_uy0 M_θy0
  set c₃_bar := nsfSublevelJacBound μ ρ_max E_max
  set c₁_min := nsfSublevelDecayMin μ κ ρ_max E_max
  set Cvx_bar := nsfSublevelVxSupCoeff μ ρ_max E_max
  set CB_bar := nsfSublevelPolyConst μ κ ρ_max E_max M_uy0 M_θy0
  set B_bar := nsfSublevelEnergyMax μ κ ρ_max E_max M_uy0 M_θy0
  set K_Θx_bar := 2 * M_θy0 ^ 2 + (μ / 4 + 1) * B_bar
  set K_vx_bar := Cvx_bar * (B_bar + K_Θx_bar)
  set V_sup_bar := B_bar / ρ_min + 8 * K_vx_bar
  set C_eta_bar := nsfSublevelEtaxxConst μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0
  set C_vxx_bar := nsfSublevelVxxConst μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0
  set C_Θx_bar := nsfSublevelThetaxSupConst μ κ ρ_max E_max M_uy0 M_θy0
  set C_Thetaxx_bar := nsfSublevelThetaxxConst μ κ ρ_max E_max M_ρy0 M_uy0 M_θy0
  have hc₃_bar_pos : 0 < c₃_bar := zero_lt_one.trans (one_lt_nsfSublevelJacBound μ ρ_max E_max)
  have hc₁_min_pos : 0 < c₁_min := nsfSublevelDecayMin_pos hμ hκ hρ_max
  have hCvx_bar_pos : 0 < Cvx_bar := nsfSublevelVxSupCoeff_pos hμ hρ_max
  have hCB_bar_pos : 0 < CB_bar := nsfSublevelPolyConst_pos hμ hκ hρ_max
  have hB_bar_nn : 0 ≤ B_bar := nsfSublevelEnergyMax_nonneg hμ hκ hρ_max hE_max
  have hK_Θx_bar_nn : 0 ≤ K_Θx_bar := by positivity
  have hK_vx_bar_nn : 0 ≤ K_vx_bar := by positivity
  have hV_sup_bar_nn : 0 ≤ V_sup_bar := by positivity
  have hC_eta_bar_nn : 0 ≤ C_eta_bar := nsfSublevelEtaxxConst_nonneg hμ hκ hρ_max hMρy0_nn
  have hC_vxx_bar_nn : 0 ≤ C_vxx_bar := nsfSublevelVxxConst_nonneg hμ hκ hρ_max hE_max
  have hC_Θx_bar_nn : 0 ≤ C_Θx_bar := nsfSublevelThetaxSupConst_nonneg hμ hκ hρ_max hE_max
  have hC_Thetaxx_bar_nn : 0 ≤ C_Thetaxx_bar :=
    nsfSublevelThetaxxConst_nonneg hμ hκ hρ_max hE_max
  set K_inst := 4 + 2 * c₃_bar ^ 2 * K_vx_bar + 2 * c₃_bar ^ 2 * C_Θx_bar ^ 2
  set K_diss1 := 2 * c₃_bar + 8 * c₃_bar + 4 * c₃_bar ^ 3 * K_vx_bar + 4 * c₃_bar ^ 3 * C_Θx_bar ^ 2
  set K_diss2 := (4 * c₃_bar ^ 3 * V_sup_bar * C_vxx_bar +
    4 * c₃_bar ^ 5 * V_sup_bar * K_vx_bar * C_eta_bar ^ 2 +
    4 * c₃_bar ^ 3 * V_sup_bar * C_Thetaxx_bar +
    4 * c₃_bar ^ 5 * V_sup_bar * C_Θx_bar ^ 2 * C_eta_bar ^ 2) * (1 / c₁_min)
  set C_len := 4 * c₃_bar + 1
  set C_ene := (K_inst * CB_bar + 1) + K_diss1 * CB_bar + (K_diss2 + 1) / (2 * ρ_min)
  have hK_diss2_nn : 0 ≤ K_diss2 := by positivity
  refine ⟨M₀, one_le_nsfSublevelThresholdM _ _ _ _ _ _, C_len, by positivity, C_ene, by positivity,
    fun {M a b ρ u θ} sol tr {E₀ E₁} hM hmom hρ_bd hMρy_bd hMuy_bd hMθy_bd
      hE₀ hE₀_max hE₁ hE₁_max ↦ ?_⟩
  let lsol := tr.toLagrangianNSFSol hμ
  obtain ⟨hc₃_le, hc₁_ge, hc₁_ub, hCvx_le, hG₀_le, hCB_le, hM₀_le⟩ :=
    tr.nsfSublevel_base_bounds hμ hκ hρ_max hE_max hMuy0_nn hMθy0_nn
      (fun x hx ↦ (hρ_bd x hx).2) hMuy_bd hMθy_bd hE₀ hE₀_max hE₁ hE₁_max
  obtain ⟨hC_eta_le, hC_vxx_le, hC_Θx_le, hC_Thetaxx_le⟩ :=
    tr.nsfSublevel_higher_bounds hμ hκ hρ_max hE_max hMρy0_nn hMuy0_nn hMθy0_nn
      (fun x hx ↦ (hρ_bd x hx).2) hMuy_bd hMθy_bd hE₀ hE₀_max hE₁ hE₁_max
  obtain ⟨hE₀_nn, hE₁_nn, hbas_le, _⟩ :=
    tr.nsfInitialEnergy_and_basic_le hμ hMuy_bd hMθy_bd hE₀ hE₁
  obtain ⟨hM1, hM_rem, hM_ap⟩ := lsol.exists_nsfThresholdM (hM₀_le.trans hM)
  obtain ⟨hap, hE_le⟩ := lsol.nsf_global_apriori_and_energy hμ hκ hM1 hM_rem hM_ap hmom
  refine ⟨fun {t} ht ↦ ?_, fun {t T} ht hT ↦ ?_⟩
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ by rw [Set.uIcc_of_le (by norm_num)] at hx; exact tr.hasDerivAt_η_x ht hx)
      (intIccTh (by norm_num) (sliceTh tr.ηx_cont ht))
    rw [tr.η_right ht, tr.η_left ht] at hftc
    have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (intIccTh (by norm_num) (sliceTh tr.ηx_cont ht))
      (intervalIntegrable_const (μ := volume) (c := 2 * lsol.nsfJacobianBound μ))
      fun x hx ↦ (lsol.jacobian_bounds_of_apriori hμ hκ (hap ht) hx ⟨ht, le_rfl⟩).2.1
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
    dsimp only [C_len]
    linarith [hc₃_le]
  · set B := lsol.nsfEnergyBound μ κ
    have hB_nn : 0 ≤ B := lsol.nsfEnergyBound_nonneg hμ hκ
    have hB_poly : B ≤ CB_bar * (E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3) :=
      (tr.nsfEnergyBound_le_initial_poly_of_grad_le hμ hκ hMuy0_nn hMθy0_nn
        hMuy_bd hMθy_bd hE₀ hE₁).trans
        (mul_le_mul_of_nonneg_right hCB_le (by positivity))
    have hB_le_bar : B ≤ B_bar := by
      have hc0 := pow_le_pow_left₀ hE₀_nn hE₀_max 3
      have hc1 := pow_le_pow_left₀ hE₁_nn hE₁_max 3
      exact hB_poly.trans (mul_le_mul_of_nonneg_left (by linarith) hCB_bar_pos.le)
    have hc₃_pos := lsol.nsfJacobianBound_pos hμ
    have hc₁_pos := lsol.nsfDecayRate_pos hμ hκ
    set K_Θx := lsol.initialTempGradEnergy + (lsol.nsfDecayRate μ κ + 1) * B
    set K_vx := lsol.vxSupCoeff μ * (B + K_Θx)
    have hK_Θx_le : K_Θx ≤ K_Θx_bar :=
      add_le_add hG₀_le (mul_le_mul (by linarith [hc₁_ub]) hB_le_bar hB_nn (by positivity))
    have hK_vx_nn : 0 ≤ K_vx := by
      have := lsol.vxSupCoeff_pos hμ; have := lsol.initialTempGradEnergy_nonneg; positivity
    have hK_vx_le : K_vx ≤ K_vx_bar :=
      mul_le_mul hCvx_le (add_le_add hB_le_bar hK_Θx_le)
        (by have := lsol.initialTempGradEnergy_nonneg; positivity) hCvx_bar_pos.le
    have hC_eta_bd : ∀ {s : ℝ}, 0 ≤ s → ∫ x in (-1 : ℝ)..1, tr.ηxx x s ^ 2 ≤ C_eta_bar ^ 2 :=
      fun hs ↦ (tr.etaxx_l2_bound_of_rhoy_le hμ hκ hM1 hB_nn hMρy0_nn hMρy_bd hap hE_le hs).trans
        (pow_le_pow_left₀ (by
          let C_β := 2 * (2 * lsol.nsfJacobianBound μ * Real.sqrt (lsol.maxDensity * B) +
            M_ρy0 * Real.sqrt (4 * K_Θx) + lsol.maxDensity * Real.sqrt K_Θx)
          change 0 ≤ ((1 / μ) * (C_β * (2 / lsol.nsfDecayRate μ κ))) * Real.exp _
          have := lsol.maxDensity_pos; have := lsol.initialTempGradEnergy_nonneg
          positivity) hC_eta_le 2)
    have hC_vxx_bd : ∀ {s : ℝ}, 0 ≤ s →
        ∫ x in (-1 : ℝ)..1, lsol.vxx x s ^ 2 ≤
          C_vxx_bar * Real.exp (-lsol.nsfDecayRate μ κ * s) :=
      fun hs ↦ (tr.vxx_l2_exp_decay_of_rhoy_le hμ hκ hM1 hB_nn hMρy0_nn hMρy_bd hap hE_le hs).trans
        (mul_le_mul_of_nonneg_right hC_vxx_le (Real.exp_pos _).le)
    have hC_Thetaxx_bd : ∀ {s : ℝ}, 0 ≤ s →
        ∫ x in (-1 : ℝ)..1, lsol.Θxx x s ^ 2 ≤
          C_Thetaxx_bar * Real.exp (-lsol.nsfDecayRate μ κ * s) :=
      fun hs ↦ (tr.Thetaxx_l2_exp_decay_of_rhoy_le hμ hκ hM1 hB_nn hMρy0_nn
        hMρy_bd hap hE_le hs).trans
        (mul_le_mul_of_nonneg_right hC_Thetaxx_le (Real.exp_pos _).le)
    have hΘx_sup_bd : ∀ {s : ℝ}, 0 ≤ s → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        |lsol.Θx x s| ≤ C_Θx_bar * Real.exp (-(lsol.nsfDecayRate μ κ / 2) * s) :=
      fun hs _ hx ↦ (tr.thetax_sup_exp_decay_explicit hμ hκ hM1 hB_nn hap hE_le hs hx).trans
        (mul_le_mul_of_nonneg_right hC_Θx_le (Real.exp_pos _).le)
    have hv_sup_bd : ∀ {s : ℝ}, 0 ≤ s → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        u (tr.η x s) s ^ 2 ≤ V_sup_bar := fun hs _ hx ↦
      (tr.u_sq_le_velSupSq hμ hκ hM1 hap hE_le hρ_min (fun z hz ↦ (hρ_bd z hz).1) hs hx).trans
        (add_le_add (div_le_div_of_nonneg_right hB_le_bar hρ_min.le)
          (mul_le_mul_of_nonneg_left hK_vx_le (by norm_num)))
    have hinst := tr.thm_almost_pressureless_instantaneous hμ hκ hM1 hap hE_le
      hC_Θx_bar_nn hΘx_sup_bd ht
    have hdiss := tr.thm_almost_pressureless_dissipation hμ hκ hM1 hap hE_le
      hC_eta_bd hC_vxx_bar_nn hC_vxx_bd hC_Thetaxx_bar_nn hC_Thetaxx_bd
      hΘx_sup_bd hV_sup_bar_nn hv_sup_bd hT
    set P := E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3
    have hP_ge : 2 * ρ_min ≤ P := by
      have hsub0 : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
      have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        (intervalIntegrable_const (μ := volume) (c := ρ_min))
        (intIccTh (by norm_num) lsol.ρ₀_cont) fun x hx ↦ (hρ_bd x hx).1
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
      have h1_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
          mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _)
      have h2_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ y 0 * sol.ut y 0 ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
          mul_nonneg (sol.ρ_pos le_rfl (hsub0 hy)).le (sq_nonneg _)
      have hc_nn : 0 ≤ E₀ ^ 3 + E₁ ^ 3 := by positivity
      dsimp only [P]; linarith
    have hc₃_2 := pow_le_pow_left₀ hc₃_pos.le hc₃_le 2
    have hc₃_3 := pow_le_pow_left₀ hc₃_pos.le hc₃_le 3
    have hc₃_5 := pow_le_pow_left₀ hc₃_pos.le hc₃_le 5
    have hinst_le : (4 + 2 * lsol.nsfJacobianBound μ ^ 2 * K_vx +
          2 * lsol.nsfJacobianBound μ ^ 2 * C_Θx_bar ^ 2) * B + lsol.basicInitialEnergy ≤
        (K_inst * CB_bar + 1) * P := by
      have hk : 4 + 2 * lsol.nsfJacobianBound μ ^ 2 * K_vx +
          2 * lsol.nsfJacobianBound μ ^ 2 * C_Θx_bar ^ 2 ≤ K_inst :=
        add_le_add (add_le_add le_rfl
          (mul_le_mul (mul_le_mul_of_nonneg_left hc₃_2 zero_le_two) hK_vx_le hK_vx_nn
            (by positivity)))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₃_2 zero_le_two)
            (sq_nonneg C_Θx_bar))
      have hm := (mul_le_mul hk hB_poly hB_nn (by positivity)).trans_eq
        (show K_inst * (CB_bar * P) = (K_inst * CB_bar) * P by ring)
      have hb : lsol.basicInitialEnergy ≤ 1 * P := by
        have hc_nn : 0 ≤ E₀ ^ 3 + E₁ ^ 3 := by positivity
        dsimp only [P]; linarith [hbas_le]
      linarith [show (K_inst * CB_bar + 1) * P = (K_inst * CB_bar) * P + 1 * P by ring]
    have hdiss1_le : (2 * lsol.nsfJacobianBound μ + 8 * lsol.nsfJacobianBound μ +
          4 * lsol.nsfJacobianBound μ ^ 3 * K_vx +
          4 * lsol.nsfJacobianBound μ ^ 3 * C_Θx_bar ^ 2) * B ≤ (K_diss1 * CB_bar) * P := by
      have hk : 2 * lsol.nsfJacobianBound μ + 8 * lsol.nsfJacobianBound μ +
          4 * lsol.nsfJacobianBound μ ^ 3 * K_vx +
          4 * lsol.nsfJacobianBound μ ^ 3 * C_Θx_bar ^ 2 ≤ K_diss1 :=
        add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hc₃_le zero_le_two)
          (mul_le_mul_of_nonneg_left hc₃_le (by norm_num)))
          (mul_le_mul (mul_le_mul_of_nonneg_left hc₃_3 (by norm_num)) hK_vx_le hK_vx_nn
            (by positivity)))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₃_3 (by norm_num))
            (sq_nonneg C_Θx_bar))
      exact (mul_le_mul hk hB_poly hB_nn (by positivity)).trans_eq (by ring)
    have hdiss2_le : (4 * lsol.nsfJacobianBound μ ^ 3 * V_sup_bar * C_vxx_bar +
          4 * lsol.nsfJacobianBound μ ^ 5 * V_sup_bar * K_vx * C_eta_bar ^ 2 +
          4 * lsol.nsfJacobianBound μ ^ 3 * V_sup_bar * C_Thetaxx_bar +
          4 * lsol.nsfJacobianBound μ ^ 5 * V_sup_bar * C_Θx_bar ^ 2 * C_eta_bar ^ 2) *
          (1 / lsol.nsfDecayRate μ κ) ≤ K_diss2 := by
      have t1 : 4 * lsol.nsfJacobianBound μ ^ 3 * V_sup_bar * C_vxx_bar ≤
          4 * c₃_bar ^ 3 * V_sup_bar * C_vxx_bar :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc₃_3 (by norm_num)) hV_sup_bar_nn) hC_vxx_bar_nn
      have t2 : 4 * lsol.nsfJacobianBound μ ^ 5 * V_sup_bar * K_vx * C_eta_bar ^ 2 ≤
          4 * c₃_bar ^ 5 * V_sup_bar * K_vx_bar * C_eta_bar ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hc₃_5 (by norm_num)) hV_sup_bar_nn)
            hK_vx_le hK_vx_nn (by positivity)) (sq_nonneg C_eta_bar)
      have t3 : 4 * lsol.nsfJacobianBound μ ^ 3 * V_sup_bar * C_Thetaxx_bar ≤
          4 * c₃_bar ^ 3 * V_sup_bar * C_Thetaxx_bar :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc₃_3 (by norm_num)) hV_sup_bar_nn) hC_Thetaxx_bar_nn
      have t4 : 4 * lsol.nsfJacobianBound μ ^ 5 * V_sup_bar * C_Θx_bar ^ 2 * C_eta_bar ^ 2 ≤
          4 * c₃_bar ^ 5 * V_sup_bar * C_Θx_bar ^ 2 * C_eta_bar ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₃_5 (by norm_num))
            hV_sup_bar_nn) (sq_nonneg C_Θx_bar)) (sq_nonneg C_eta_bar)
      exact mul_le_mul (add_le_add (add_le_add (add_le_add t1 t2) t3) t4)
        (div_le_div_of_nonneg_left zero_le_one hc₁_min_pos hc₁_ge)
        (by positivity) (by positivity)
    have hrem_lt : K_diss2 < ((K_diss2 + 1) / (2 * ρ_min)) * P := by
      have hm : ((K_diss2 + 1) / (2 * ρ_min)) * (2 * ρ_min) ≤
          ((K_diss2 + 1) / (2 * ρ_min)) * P :=
        mul_le_mul_of_nonneg_left hP_ge
          (div_nonneg (by positivity : 0 ≤ K_diss2 + 1) (by positivity))
      rw [div_mul_cancel₀ (K_diss2 + 1) (by positivity : (2 * ρ_min) ≠ 0)] at hm
      exact (lt_add_one K_diss2).trans_le hm
    have hC_eq : C_ene * P =
        (K_inst * CB_bar + 1) * P + (K_diss1 * CB_bar) * P +
          ((K_diss2 + 1) / (2 * ρ_min)) * P := by
      dsimp only [C_ene]; ring
    linarith [hinst, hdiss, hinst_le, hdiss1_le, hdiss2_le, hrem_lt, hC_eq]

namespace NSFLagrangianTrajectoryMap

variable {μ κ M : ℝ} {a b : ℝ → ℝ} {ρ u θ : ℝ → ℝ → ℝ}
  {sol : EulerianNSFSol μ κ M a b ρ u θ} (tr : NSFLagrangianTrajectoryMap sol)

include tr in
/-- **Theorem 2**:
for constant viscosity $\mu > 0$, thermal conductivity $\kappa > 0$, zero initial momentum
$\int_{-1}^1 \rho_0(y)\,u_0(y)\,dy = 0$ (`\eqref{eq:initial-momentum}`), finite initial energy
bounds $\mathfrak{E}_0, \mathfrak{E}_1$ (including cold flows $\mathfrak{E}_1 = 0$), and any
$M \ge \mathrm{nsfThresholdM}(\mu, \kappa)$, there exist $C_{\mathrm{len}} > 0$ and
$C_{\mathrm{ene}} > 0$ independent of $t, T \ge 0$ such that $b(t) - a(t) < C_{\mathrm{len}}$
and both the instantaneous Eulerian energy and integrated dissipation are strictly bounded by
$C_{\mathrm{ene}}\,(\mathfrak{E}_0 + \mathfrak{E}_1 + \mathfrak{E}_0^3 + \mathfrak{E}_1^3)$. -/
theorem thm_almost_pressureless (hμ : 0 < μ) (hκ : 0 < κ)
    (hM : (tr.toLagrangianNSFSol hμ).nsfThresholdM μ κ ≤ M)
    (hmom : ∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 = 0)
    {E₀ : ℝ}
    (hE₀ : (∫ y in (-1 : ℝ)..1, ρ y 0) + (∫ y in (-1 : ℝ)..1, ρ y 0 * u y 0 ^ 2) +
      (∫ y in (-1 : ℝ)..1, ρ y 0 * sol.ut y 0 ^ 2) ≤ E₀)
    {E₁ : ℝ}
    (hE₁ : (∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0) + (∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0 ^ 2) +
      (∫ y in (-1 : ℝ)..1, ρ y 0 * sol.θt y 0 ^ 2) ≤ E₁) :
    (∃ C_len : ℝ, 0 < C_len ∧ ∀ {t : ℝ}, 0 ≤ t → b t - a t < C_len) ∧
    (∃ C_ene : ℝ, 0 < C_ene ∧
      (∀ {t : ℝ}, 0 ≤ t →
        (∫ y in (a t)..(b t), ρ y t * u y t ^ 2) +
          (∫ y in (a t)..(b t), ρ y t * sol.ut y t ^ 2) +
          (∫ y in (a t)..(b t), ρ y t * θ y t) +
          (∫ y in (a t)..(b t), ρ y t * θ y t ^ 2) +
          (∫ y in (a t)..(b t), ρ y t * sol.θt y t ^ 2) <
        C_ene * (E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3)) ∧
      (∀ {T : ℝ}, 0 ≤ T →
        ∫ t in (0 : ℝ)..T,
          ((∫ y in (a t)..(b t), sol.uy y t ^ 2) +
            (∫ y in (a t)..(b t), sol.uyt y t ^ 2) +
            (∫ y in (a t)..(b t), sol.θy y t ^ 2) +
            (∫ y in (a t)..(b t), sol.θyt y t ^ 2)) <
        C_ene * (E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3))) := by
  let lsol := tr.toLagrangianNSFSol hμ
  obtain ⟨hM1, hM_rem, hM_ap⟩ := lsol.exists_nsfThresholdM hM
  obtain ⟨hap, hE_le⟩ := lsol.nsf_global_apriori_and_energy hμ hκ hM1 hM_rem hM_ap hmom
  let B := lsol.nsfEnergyBound μ κ
  let c₃ := lsol.nsfJacobianBound μ
  let c₁ := lsol.nsfDecayRate μ κ
  have hB_nn : 0 ≤ B := lsol.nsfEnergyBound_nonneg hμ hκ
  have hc₃_pos : 0 < c₃ := lsol.nsfJacobianBound_pos hμ
  have hc₁_pos : 0 < c₁ := lsol.nsfDecayRate_pos hμ hκ
  have hsub0 : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (a 0) (b 0) := by rw [tr.a_init, tr.b_init]
  obtain ⟨C_eta, hC_eta_nn, hC_eta_bd⟩ := tr.etaxx_l2_bound hμ hκ hM1 hB_nn hap hE_le
  obtain ⟨C_vxx, hC_vxx_nn, hC_vxx_bd⟩ := tr.vxx_l2_exp_decay hμ hκ hM1 hB_nn hap hE_le
  obtain ⟨C_Thetaxx, hC_Thetaxx_nn, hC_Thetaxx_bd⟩ :=
    tr.Thetaxx_l2_exp_decay hμ hκ hM1 hB_nn hap hE_le
  obtain ⟨C_Θx_sup, hC_Θx_sup_nn, hΘx_sup_bd⟩ :=
    tr.thetax_sup_exp_decay hμ hκ hM1 hB_nn hap hE_le
  refine ⟨⟨4 * c₃ + 1, by positivity, fun {t} ht ↦ ?_⟩, ?_⟩
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ by rw [Set.uIcc_of_le (by norm_num)] at hx; exact tr.hasDerivAt_η_x ht hx)
      (intIccTh (by norm_num) (sliceTh tr.ηx_cont ht))
    rw [tr.η_right ht, tr.η_left ht] at hftc
    have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (intIccTh (by norm_num) (sliceTh tr.ηx_cont ht))
      (intervalIntegrable_const (μ := volume) (c := 2 * c₃))
      fun x hx ↦ (lsol.jacobian_bounds_of_apriori hμ hκ (hap ht) hx ⟨ht, le_rfl⟩).2.1
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  obtain ⟨x₀, hx₀, hx₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), by norm_num⟩
    ((slice_domTh sol.ρ_cont le_rfl).mono hsub0)
  let ρ_min := ρ x₀ 0
  have hρ_min_pos : 0 < ρ_min := sol.ρ_pos le_rfl (hsub0 hx₀)
  let K_Θx := lsol.initialTempGradEnergy + (c₁ + 1) * B
  let K_vx := lsol.vxSupCoeff μ * (B + K_Θx)
  have hK_vx_nn : 0 ≤ K_vx := by
    have := lsol.vxSupCoeff_pos hμ; have := lsol.initialTempGradEnergy_nonneg; positivity
  let V_sup_sq := B / ρ_min + 8 * K_vx
  have hV_sup_nn : 0 ≤ V_sup_sq := by positivity
  have hv_sup_bd : ∀ {t : ℝ}, 0 ≤ t → ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      u (tr.η x t) t ^ 2 ≤ V_sup_sq :=
    fun ht _ hx ↦ tr.u_sq_le_velSupSq hμ hκ hM1 hap hE_le hρ_min_pos (fun _ hy ↦ hx₀_min hy) ht hx
  let C_inst := (4 + 2 * c₃ ^ 2 * K_vx + 2 * c₃ ^ 2 * C_Θx_sup ^ 2) * B + lsol.basicInitialEnergy
  let C_diss := (2 * c₃ + 8 * c₃ + 4 * c₃ ^ 3 * K_vx + 4 * c₃ ^ 3 * C_Θx_sup ^ 2) * B +
    (4 * c₃ ^ 3 * V_sup_sq * C_vxx + 4 * c₃ ^ 5 * V_sup_sq * K_vx * C_eta ^ 2 +
      4 * c₃ ^ 3 * V_sup_sq * C_Thetaxx + 4 * c₃ ^ 5 * V_sup_sq * C_Θx_sup ^ 2 * C_eta ^ 2) *
      (1 / c₁)
  have hC_inst_nn : 0 ≤ C_inst := by
    have := lsol.basicInitialEnergy_nonneg; positivity
  have hC_diss_nn : 0 ≤ C_diss := by positivity
  have hP_ge : 2 * ρ_min ≤ E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3 := by
    have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (intervalIntegrable_const (μ := volume) (c := ρ_min))
      (intIccTh (by norm_num) lsol.ρ₀_cont) fun _ hy ↦ hx₀_min hy
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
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
    have hc_nn : 0 ≤ E₀ ^ 3 + E₁ ^ 3 := by positivity
    linarith
  let C_ene := (C_inst + C_diss + 1) / (2 * ρ_min)
  have hstrict : C_inst + C_diss < C_ene * (E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3) := by
    have hm := mul_le_mul_of_nonneg_left hP_ge (by positivity : 0 ≤ C_ene)
    have hcancel : C_ene * (2 * ρ_min) = C_inst + C_diss + 1 :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨C_ene, by positivity, fun {t} ht ↦ ?_, fun {T} hT ↦ ?_⟩
  · exact (tr.thm_almost_pressureless_instantaneous hμ hκ hM1 hap hE_le
      hC_Θx_sup_nn hΘx_sup_bd ht).trans_lt (by linarith)
  · exact (tr.thm_almost_pressureless_dissipation hμ hκ hM1 hap hE_le
      hC_eta_bd hC_vxx_nn hC_vxx_bd hC_Thetaxx_nn hC_Thetaxx_bd
      hΘx_sup_bd hV_sup_nn hv_sup_bd hT).trans_lt (by linarith)

end NSFLagrangianTrajectoryMap

/-- **General-momentum Theorem 2 via Galilean invariance (Remark 1(ii))**: for any global strong
solution `sol` of `\eqref{sys:NSF-flow}` with $\Omega(0) = (-1, 1)$, center-of-mass velocity
$U_0 = \frac{\int_{-1}^1 \rho_0 u_0}{\int_{-1}^1 \rho_0}$, and trajectory bridge `tr_U` in the
Galilean frame `sol.galileanShift U₀` with $M \ge \mathrm{nsfThresholdM}(\mu, \kappa)$, the lab
domain length $b(t) - a(t)$ is uniformly bounded and the Galilean-frame Eulerian energy and
dissipation satisfy Theorem 2. -/
theorem EulerianNSFSol.thm_almost_pressureless_general {μ κ M : ℝ} {a b : ℝ → ℝ}
    {ρ u θ : ℝ → ℝ → ℝ} (sol : EulerianNSFSol μ κ M a b ρ u θ) (hμ : 0 < μ) (hκ : 0 < κ)
    (U₀ : ℝ) (hU₀ : U₀ = (∫ y in (a 0)..(b 0), ρ y 0 * u y 0) / ∫ y in (a 0)..(b 0), ρ y 0)
    (tr_U : NSFLagrangianTrajectoryMap (sol.galileanShift U₀))
    (hM : (tr_U.toLagrangianNSFSol hμ).nsfThresholdM μ κ ≤ M)
    {E₀ E₁ : ℝ}
    (hE₀ : (∫ y in (-1 : ℝ)..1, ρ y 0) + (∫ y in (-1 : ℝ)..1, ρ y 0 * (u y 0 - U₀) ^ 2) +
      (∫ y in (-1 : ℝ)..1, ρ y 0 * (sol.ut y 0 + U₀ * sol.uy y 0) ^ 2) ≤ E₀)
    (hE₁ : (∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0) + (∫ y in (-1 : ℝ)..1, ρ y 0 * θ y 0 ^ 2) +
      (∫ y in (-1 : ℝ)..1, ρ y 0 * (sol.θt y 0 + U₀ * sol.θy y 0) ^ 2) ≤ E₁) :
    (∃ C_len : ℝ, 0 < C_len ∧ ∀ {t : ℝ}, 0 ≤ t → b t - a t < C_len) ∧
    (∃ C_ene : ℝ, 0 < C_ene ∧
      ∀ {t T : ℝ}, 0 ≤ t → 0 ≤ T →
        (∫ y in (a t - U₀ * t)..(b t - U₀ * t),
          ρ (y + U₀ * t) t * (u (y + U₀ * t) t - U₀) ^ 2) +
        (∫ y in (a t - U₀ * t)..(b t - U₀ * t),
          ρ (y + U₀ * t) t * (sol.ut (y + U₀ * t) t + U₀ * sol.uy (y + U₀ * t) t) ^ 2) +
        (∫ y in (a t - U₀ * t)..(b t - U₀ * t), ρ (y + U₀ * t) t * θ (y + U₀ * t) t) +
        (∫ y in (a t - U₀ * t)..(b t - U₀ * t), ρ (y + U₀ * t) t * θ (y + U₀ * t) t ^ 2) +
        (∫ y in (a t - U₀ * t)..(b t - U₀ * t),
          ρ (y + U₀ * t) t * (sol.θt (y + U₀ * t) t + U₀ * sol.θy (y + U₀ * t) t) ^ 2) <
        C_ene * (E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3) ∧
        ∫ s in (0 : ℝ)..T,
          ((∫ y in (a s - U₀ * s)..(b s - U₀ * s), sol.uy (y + U₀ * s) s ^ 2) +
            (∫ y in (a s - U₀ * s)..(b s - U₀ * s),
              (sol.uyt (y + U₀ * s) s + U₀ * sol.uyy (y + U₀ * s) s) ^ 2) +
            (∫ y in (a s - U₀ * s)..(b s - U₀ * s), sol.θy (y + U₀ * s) s ^ 2) +
            (∫ y in (a s - U₀ * s)..(b s - U₀ * s),
              (sol.θyt (y + U₀ * s) s + U₀ * sol.θyy (y + U₀ * s) s) ^ 2)) <
        C_ene * (E₀ + E₁ + E₀ ^ 3 + E₁ ^ 3)) := by
  have ha0 : a 0 = -1 := by simpa [galileanLeft_apply] using tr_U.a_init
  have hb0 : b 0 = 1 := by simpa [galileanRight_apply] using tr_U.b_init
  have hmom_U : ∫ y in (-1 : ℝ)..1, galileanRho ρ U₀ y 0 * galileanVel u U₀ y 0 = 0 := by
    have h0 := sol.galileanShift_zero_momentum
    dsimp only at h0
    rw [← hU₀] at h0
    simpa [galileanLeft_apply, galileanRight_apply, ha0, hb0] using h0
  have hE₀_U : (∫ y in (-1 : ℝ)..1, galileanRho ρ U₀ y 0) +
      (∫ y in (-1 : ℝ)..1, galileanRho ρ U₀ y 0 * galileanVel u U₀ y 0 ^ 2) +
      (∫ y in (-1 : ℝ)..1, galileanRho ρ U₀ y 0 * (sol.galileanShift U₀).ut y 0 ^ 2) ≤ E₀ := by
    simpa [galileanRho_apply, galileanVel_apply, EulerianNSFSol.galileanShift_ut_apply] using hE₀
  have hE₁_U : (∫ y in (-1 : ℝ)..1, galileanRho ρ U₀ y 0 * galileanRho θ U₀ y 0) +
      (∫ y in (-1 : ℝ)..1, galileanRho ρ U₀ y 0 * galileanRho θ U₀ y 0 ^ 2) +
      (∫ y in (-1 : ℝ)..1, galileanRho ρ U₀ y 0 * (sol.galileanShift U₀).θt y 0 ^ 2) ≤ E₁ := by
    simpa [galileanRho_apply, EulerianNSFSol.galileanShift_θt_apply] using hE₁
  obtain ⟨⟨C_len, hClen_pos, hlen⟩, ⟨C_ene, hCene_pos, hinst, hdiss⟩⟩ :=
    tr_U.thm_almost_pressureless hμ hκ hM hmom_U hE₀_U hE₁_U
  refine ⟨⟨C_len, hClen_pos, fun {t} ht ↦ ?_⟩,
    ⟨C_ene, hCene_pos, fun {t T} ht hT ↦ ⟨?_, ?_⟩⟩⟩
  · have h := hlen ht
    simp only [galileanLeft_apply, galileanRight_apply] at h
    linarith
  · simpa [galileanLeft_apply, galileanRight_apply, galileanRho_apply, galileanVel_apply,
      EulerianNSFSol.galileanShift_ut_apply, EulerianNSFSol.galileanShift_θt_apply] using hinst ht
  · simpa [galileanLeft_apply, galileanRight_apply, EulerianNSFSol.galileanShift_uy_apply,
      EulerianNSFSol.galileanShift_uyt_apply, EulerianNSFSol.galileanShift_θy_apply,
      EulerianNSFSol.galileanShift_θyt_apply] using hdiss hT

/-- **Non-vacuity & moving-boundary instantiation of Theorem 2**: for any $\mu > 0$, $\kappa > 0$,
$\rho_c > 0$, $\delta > 0$, and $u_c \ne 0$, the spatially inhomogeneous, time-dependent,
moving-boundary flow `inhomogeneousTranslatingNSFSol μ κ M ρ_c δ u_c` ($\rho_y \not\equiv 0$,
$\rho_t \not\equiv 0$, $\dot a = \dot b = u_c \ne 0$) satisfies all hypotheses of Theorem 2 in its
zero-momentum Galilean frame (including cold-flow scaling $\mathfrak{E}_1 = 0$) for every
$M \ge M_0$. -/
theorem inhomogeneousTranslatingNSF_satisfies_thm2 {μ κ ρ_c δ u_c : ℝ}
    (hμ : 0 < μ) (hκ : 0 < κ) (hρ : 0 < ρ_c) (hδ : 0 < δ) (huc : u_c ≠ 0) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∃ C_len : ℝ, 0 < C_len ∧ ∃ C_ene : ℝ, 0 < C_ene ∧
      ∀ {M : ℝ}, M₀ ≤ M →
        let sol := inhomogeneousTranslatingNSFSol μ κ M ρ_c δ 0 hρ hδ.le
        (inhomogeneousTranslatingNSFSol μ κ M ρ_c δ u_c hρ hδ.le).ρy (1 / 2) 0 ≠ 0 ∧
        (inhomogeneousTranslatingNSFSol μ κ M ρ_c δ u_c hρ hδ.le).ρt (1 / 2) 0 ≠ 0 ∧
        (∀ {t : ℝ}, 0 ≤ t → (1 + u_c * t) - (-1 + u_c * t) < C_len) ∧
        (∀ {t T : ℝ}, 0 ≤ t → 0 ≤ T →
          (∫ y in (-1 : ℝ)..1, inhomogeneousDensity ρ_c δ 0 y t * (0 : ℝ) ^ 2) +
            (∫ y in (-1 : ℝ)..1, inhomogeneousDensity ρ_c δ 0 y t * sol.ut y t ^ 2) +
            (∫ y in (-1 : ℝ)..1, inhomogeneousDensity ρ_c δ 0 y t * (0 : ℝ)) +
            (∫ y in (-1 : ℝ)..1, inhomogeneousDensity ρ_c δ 0 y t * (0 : ℝ) ^ 2) +
            (∫ y in (-1 : ℝ)..1, inhomogeneousDensity ρ_c δ 0 y t * sol.θt y t ^ 2) +
          (∫ s in (0 : ℝ)..T,
            ((∫ y in (-1 : ℝ)..1, sol.uy y s ^ 2) +
              (∫ y in (-1 : ℝ)..1, sol.uyt y s ^ 2) +
              (∫ y in (-1 : ℝ)..1, sol.θy y s ^ 2) +
              (∫ y in (-1 : ℝ)..1, sol.θyt y s ^ 2))) <
          C_ene * (2 * (ρ_c + δ) + 0 + (2 * (ρ_c + δ)) ^ 3 + (0 : ℝ) ^ 3)) := by
  obtain ⟨M₀, hM₀, C_len, hClen, C_ene, hCene, hunif⟩ :=
    thm_almost_pressureless_uniform hμ hκ hρ (by linarith : ρ_c ≤ ρ_c + δ)
      (by positivity : 0 ≤ 2 * (ρ_c + δ)) (by positivity : 0 ≤ 4 * δ) le_rfl le_rfl
  refine ⟨M₀, hM₀, C_len, hClen, C_ene, hCene, fun {M} hM ↦ ?_⟩
  let sol := inhomogeneousTranslatingNSFSol μ κ M ρ_c δ 0 hρ hδ.le
  let tr := inhomogeneousTranslatingNSFBridge μ κ M ρ_c δ 0 hρ hδ.le
  have hρy_ne : (inhomogeneousTranslatingNSFSol μ κ M ρ_c δ u_c hρ hδ.le).ρy (1 / 2) 0 ≠ 0 := by
    simp only [inhomogeneousTranslatingNSFSol_ρy_apply]
    intro h; linarith [show -4 * δ * (1 / 2 - u_c * 0) * (1 - (1 / 2 - u_c * 0) ^ 2) =
      -(3 / 2) * δ by ring]
  have hρt_ne : (inhomogeneousTranslatingNSFSol μ κ M ρ_c δ u_c hρ hδ.le).ρt (1 / 2) 0 ≠ 0 := by
    simp only [inhomogeneousTranslatingNSFSol_ρt_apply]
    have hrew : 4 * δ * u_c * (1 / 2 - u_c * 0) * (1 - (1 / 2 - u_c * 0) ^ 2) =
        (3 / 2) * δ * u_c := by ring
    rw [hrew]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hδ.ne') huc
  have hρ_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ρ_c ≤ inhomogeneousDensity ρ_c δ 0 x 0 ∧ inhomogeneousDensity ρ_c δ 0 x 0 ≤ ρ_c + δ :=
    fun x hx ↦ by
      simp only [inhomogeneousDensity_apply]
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have h1 : (1 - (x - 0 * 0) ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
      exact ⟨by nlinarith [sq_nonneg (1 - (x - 0 * 0) ^ 2)], by nlinarith⟩
  have hρy_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |sol.ρy x 0| ≤ 4 * δ := fun x hx ↦ by
    dsimp only [sol]
    simp only [inhomogeneousTranslatingNSFSol_ρy_apply]
    have hx_abs : |x| ≤ 1 := abs_le.mpr hx
    have h1_abs : |1 - x ^ 2| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [hx.1, hx.2], by nlinarith [sq_nonneg x]⟩
    rw [show -4 * δ * (x - 0 * 0) * (1 - (x - 0 * 0) ^ 2) = (4 * δ) * -(x * (1 - x ^ 2)) by ring,
      abs_mul, abs_of_pos (by positivity : 0 < 4 * δ), abs_neg, abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hx_abs h1_abs (abs_nonneg _) zero_le_one)
      (by positivity)).trans_eq (by ring)
  have hE₀ : (∫ y in (-1 : ℝ)..1, inhomogeneousDensity ρ_c δ 0 y 0) +
      (∫ y in (-1 : ℝ)..1, inhomogeneousDensity ρ_c δ 0 y 0 * (0 : ℝ) ^ 2) +
      (∫ y in (-1 : ℝ)..1, inhomogeneousDensity ρ_c δ 0 y 0 * sol.ut y 0 ^ 2) ≤
      2 * (ρ_c + δ) := by
    have hm := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      (intIccTh (by norm_num) (by
        have hc : Continuous (fun y : ℝ ↦ inhomogeneousDensity ρ_c δ 0 y 0) := by
          simp only [inhomogeneousDensity_apply]; fun_prop
        exact hc.continuousOn))
      (intervalIntegrable_const (μ := volume) (c := ρ_c + δ)) fun x hx ↦ (hρ_bd x hx).2
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
    dsimp only [sol]
    simp only [inhomogeneousTranslatingNSFSol_ut_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero,
      intervalIntegral.integral_zero, add_zero]
    linarith
  have hE₁ : (∫ y in (-1 : ℝ)..1, inhomogeneousDensity ρ_c δ 0 y 0 * (0 : ℝ)) +
      (∫ y in (-1 : ℝ)..1, inhomogeneousDensity ρ_c δ 0 y 0 * (0 : ℝ) ^ 2) +
      (∫ y in (-1 : ℝ)..1, inhomogeneousDensity ρ_c δ 0 y 0 * sol.θt y 0 ^ 2) ≤ 0 := by
    dsimp only [sol]; simp
  obtain ⟨hlen, hene⟩ := hunif sol tr hM (by simp) hρ_bd hρy_bd
    (fun _ _ ↦ by dsimp only [sol]; simp)
    (fun _ _ ↦ by dsimp only [sol]; simp)
    hE₀ le_rfl hE₁ (by positivity)
  refine ⟨hρy_ne, hρt_ne, fun {t} ht ↦ ?_, fun {t T} ht hT ↦ ?_⟩
  · have h0 := hlen ht
    linarith
  · have hh := hene ht hT
    dsimp only [sol] at hh
    simpa only [zero_mul, add_zero] using hh

end
end

end Papers.arxiv_2504_05130
