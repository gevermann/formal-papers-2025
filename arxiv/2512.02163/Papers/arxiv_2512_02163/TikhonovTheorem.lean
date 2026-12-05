module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brandon Bao, Jorge Cortes, Sonia Martinez,
   "Distributed Time-Varying Coverage Control via Singular Perturbations", arXiv:2512.02163,
   https://arxiv.org/abs/2512.02163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.ODE.GlobalRay
public import Papers.arxiv_2512_02163.ContinuousControl

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Quantitative Tikhonov Singular Perturbation Theorem
Formalization of `th:Tikhonov` (`arxiv.tex` lines 345–370) with `y₀ = u₀ - h(p₀, t₀)` and time
shift `(t - t₀) / ε`, consisting of the trajectory-conditional lemma
`tikhonov_singularPerturbation` and the trajectory-free existence/uniqueness theorem
`tikhonov_singularPerturbation_existsUnique` (with `C¹` slow manifold `h` via `hh_fderiv` and
uniform one-sided coercivity `hslow`, `hfast`). -/

public section

open Filter Matrix MeasureTheory Metric Real Set
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2512_02163

section TikhonovTheorem

private lemma norm_upperRightDini_of_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {w : ℝ → H} {w' : H} {s r : ℝ}
    (hw : HasDerivWithinAt w w' (Ici 0) s) (hs : s ∈ Ici (0 : ℝ))
    (h0 : w s = 0 → ‖w'‖ ≤ r) (hne : w s ≠ 0 → ⟪w s, w'⟫ ≤ r * ‖w s‖) :
    upperRightDini (fun τ ↦ ‖w τ‖) s ≤ (r : EReal) := by
  have hsub : Ioi s ⊆ Ici s \ {s} := fun _ (ht : s < _) ↦ ⟨ht.le, ne_of_gt ht⟩
  refine (EReal.tendsto_coe.mpr ((hasDerivWithinAt_iff_tendsto_slope.mp (ODE.hasDerivWithinAt_norm
    (hw.mono (Set.Ici_subset_Ici.mpr hs)))).mono_left (nhdsWithin_mono s hsub))).limsup_eq.le.trans
    (EReal.coe_le_coe_iff.mpr ?_)
  by_cases hw0 : w s = 0
  · simpa [hw0, NormedSpace.normTangentPos_zero_left] using h0 hw0
  · rw [ODE.normTangentPos_eq_inner_div_norm hw0, div_le_iff₀ (norm_pos_iff.mpr hw0)]; exact hne hw0

private lemma shift_deriv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {γ γ' : ℝ → H}
    {t₀ : ℝ} (hγ : ∀ t ∈ Ici t₀, HasDerivWithinAt γ (γ' t) (Ici t₀) t) :
    ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ ↦ γ (t₀ + τ)) (γ' (t₀ + s)) (Ici 0) s :=
  fun s hs ↦ by
    have hm : MapsTo (fun τ : ℝ ↦ t₀ + τ) (Ici 0) (Ici t₀) := fun _ hτ ↦ le_add_of_nonneg_right hτ
    simpa [Function.comp_def] using
      (hγ (t₀ + s) (hm hs)).scomp s ((hasDerivAt_id s).const_add t₀).hasDerivWithinAt hm

private lemma dini_bound_Icc {δ : ℝ → ℝ} {T d lam A B : ℝ} (hd : 0 < d) (hlam : 0 ≤ lam)
    (hne : d ≠ lam) (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ_cont : ContinuousOn δ (Icc 0 T))
    (hδ0 : δ 0 ≤ 0) (hδ_dini : ∀ s ∈ Ico (0 : ℝ) T,
      upperRightDini δ s ≤ ((-d * δ s + A * exp (-lam * s) + B : ℝ) : EReal)) :
    ∀ s ∈ Icc (0 : ℝ) T, δ s ≤ A / |d - lam| + B / d := fun s hs ↦ by
  let g : ℝ → ℝ := fun u ↦ A * exp (-lam * u) + B
  have hle := ODE.le_exp_neg_integral_mul_add_integral_of_liminf_slope_right_le hδ_cont
    (continuousOn_const : ContinuousOn (fun _ ↦ d) (Icc 0 T))
    (by fun_prop : Continuous g).continuousOn (fun t ht r hr ↦ ((Filter.eventually_lt_of_limsup_lt
      ((hδ_dini t ht).trans_lt (EReal.coe_lt_coe_iff.mpr (by dsimp [g] at hr; linarith)))
      (by isBoundedDefault)).mono fun _ h ↦ EReal.coe_lt_coe_iff.mp h).frequently) s hs
  have hint_rhs : ∫ u in (0 : ℝ)..s, exp (d * u) * g u =
      (A / (d - lam)) * (exp ((d - lam) * s) - 1) + (B / d) * (exp (d * s) - 1) := by
    let F : ℝ → ℝ := fun u ↦ (A / (d - lam)) * exp ((d - lam) * u) + (B / d) * exp (d * u)
    have hF_d : ∀ u ∈ uIcc 0 s, HasDerivAt F (exp (d * u) * g u) u := fun u _ ↦
      ((((hasDerivAt_id u).const_mul (d - lam)).exp.const_mul (A / (d - lam))).add
        (((hasDerivAt_id u).const_mul d).exp.const_mul (B / d))).congr_deriv (by
          have hexp : exp (d * u) * exp (-(lam * u)) = exp ((d - lam) * u) := by
            rw [← Real.exp_add]; congr 1; ring
          dsimp [g]; field_simp [sub_ne_zero.mpr hne, hd.ne']
          rw [mul_add, ← mul_assoc, mul_comm (exp (d * u)) A, mul_assoc, hexp]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
    simp only [F, mul_zero, Real.exp_zero]; ring
  simp_rw [(fun u : ℝ ↦ by simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm] :
    ∀ u : ℝ, ∫ _ in (0 : ℝ)..u, d = d * u)] at hle; rw [hint_rhs] at hle
  have hA_le : (A / (d - lam)) * (exp (-lam * s) - exp (-(d * s))) ≤ A / |d - lam| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub, show (A / (d - lam)) * (exp (-lam * s) -
        exp (-(d * s))) = (A / (lam - d)) * (exp (-(d * s)) - exp (-lam * s)) by
        rw [show d - lam = -(lam - d) by ring, div_neg]; ring]
      exact mul_le_of_le_one_right (div_nonneg hA (sub_pos.mpr hlt).le)
        (by linarith [Real.exp_pos (-lam * s),
          Real.exp_le_one_iff.mpr (by nlinarith [hs.1] : -(d * s) ≤ 0)])
    · rw [abs_of_pos (sub_pos.mpr hgt)]
      exact mul_le_of_le_one_right (div_nonneg hA (sub_pos.mpr hgt).le)
        (by linarith [Real.exp_pos (-(d * s)),
          Real.exp_le_one_iff.mpr (by nlinarith [hs.1] : -lam * s ≤ 0)])
  have e1 : exp (-(d * s)) * exp ((d - lam) * s) = exp (-lam * s) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : exp (-(d * s)) * exp (d * s) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hrew : exp (-(d * s)) * (δ 0 + ((A / (d - lam)) * (exp ((d - lam) * s) - 1) +
      (B / d) * (exp (d * s) - 1))) = δ 0 * exp (-(d * s)) + (A / (d - lam)) *
      (exp (-lam * s) - exp (-(d * s))) + (B / d) * (1 - exp (-(d * s))) := by
    linear_combination (A / (d - lam)) * e1 + (B / d) * e2
  rw [hrew] at hle
  linarith [mul_nonpos_of_nonpos_of_nonneg hδ0 (Real.exp_pos (-(d * s))).le,
    mul_le_of_le_one_right (div_nonneg hB hd.le)
      (by linarith [Real.exp_pos (-(d * s))] : 1 - exp (-(d * s)) ≤ 1)]

private lemma tikhonov_psi_bound {E F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {g : E → F → ℝ → F} {h : E → ℝ → F}
    {p_s : ℝ → E} {u_s dh_s : ℝ → F} {t₀ c_fast L_h B_hdot ε rate_d : ℝ}
    (hε : 0 < ε) (hrate : 0 < rate_d) (hrate_eq : rate_d = c_fast / ε - L_h) (hB : 0 ≤ B_hdot)
    (hg_root : ∀ p t, g p (h p t) t = 0) (hfast : ∀ p t, t ∈ Ici t₀ → ∀ u₁ u₂,
      ⟪g p u₁ t - g p u₂ t, u₁ - u₂⟫ ≤ -(c_fast * ‖u₁ - u₂‖ ^ 2))
    (hu_sd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u_s (ε⁻¹ • g (p_s s) (u_s s) (t₀ + s))
      (Ici 0) s) (hhp_sd : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ h (p_s τ) (t₀ + τ)) (dh_s s) (Ici 0) s)
    (hdh_bd : ∀ s ∈ Ici (0 : ℝ), ‖dh_s s‖ ≤ L_h * ‖u_s s - h (p_s s) (t₀ + s)‖ + B_hdot)
    (hshift : ∀ s ∈ Ici (0 : ℝ), t₀ + s ∈ Ici t₀) : ∀ s ≥ (0 : ℝ),
    ‖u_s s - h (p_s s) (t₀ + s)‖ ≤ ‖u_s 0 - h (p_s 0) (t₀ + 0)‖ * exp (-rate_d * s) +
      B_hdot / rate_d := fun s hs ↦ by
  let y_s : ℝ → F := fun τ ↦ u_s τ - h (p_s τ) (t₀ + τ); let ψ : ℝ → ℝ := fun τ ↦ ‖y_s τ‖
  have hψ_dini : ∀ τ ∈ Ici (0 : ℝ),
      upperRightDini ψ τ ≤ ((-rate_d * ψ τ + B_hdot : ℝ) : EReal) := fun τ hτ ↦ by
    have hdh_τ : ‖dh_s τ‖ ≤ L_h * ψ τ + B_hdot := by simpa [ψ, y_s] using hdh_bd τ hτ
    refine norm_upperRightDini_of_inner ((hu_sd τ hτ).sub (hhp_sd τ hτ)) hτ
      (fun h0 ↦ by simp [sub_eq_zero.mp h0, hg_root, h0, ψ] at hdh_τ ⊢; linarith) (fun _ ↦ ?_)
    have hfast_τ := hfast (p_s τ) (t₀ + τ) (hshift τ hτ) (u_s τ) (h (p_s τ) (t₀ + τ))
    rw [hg_root, sub_zero, real_inner_comm] at hfast_τ
    have hcs : -⟪y_s τ, dh_s τ⟫ ≤ ‖dh_s τ‖ * ψ τ := by
      simpa [ψ, inner_neg_right, norm_neg, real_inner_comm] using
        real_inner_le_norm (dh_s τ) (-(y_s τ))
    have hinner : ⟪y_s τ, ε⁻¹ • g (p_s τ) (u_s τ) (t₀ + τ) - dh_s τ⟫ ≤
        -(c_fast / ε) * ψ τ ^ 2 + ‖dh_s τ‖ * ψ τ := by
      rw [inner_sub_right, inner_smul_right]
      have h1 := mul_le_mul_of_nonneg_left hfast_τ (inv_nonneg.mpr hε.le)
      rw [show ε⁻¹ * -(c_fast * ‖u_s τ - h (p_s τ) (t₀ + τ)‖ ^ 2) = -(c_fast / ε) * ψ τ ^ 2 by
        dsimp [ψ, y_s]; field_simp [hε.ne']] at h1; linarith
    have hdiff : (-rate_d * ψ τ + B_hdot) * ψ τ - (-(c_fast / ε) * ψ τ ^ 2 + ‖dh_s τ‖ * ψ τ) =
        (L_h * ψ τ + B_hdot - ‖dh_s τ‖) * ψ τ := by rw [hrate_eq]; ring
    dsimp [ψ] at hinner hdiff ⊢; nlinarith [norm_nonneg (y_s τ)]
  have h1 := ODE.le_exp_add_exp_of_upperRightDini_le (lam := 0) (d := rate_d) (A := B_hdot) hrate
    (fun τ hτ ↦ ((hu_sd τ hτ).continuousWithinAt.sub (hhp_sd τ hτ).continuousWithinAt).norm)
    (fun τ hτ ↦ by simpa using hψ_dini τ hτ) hs
  rw [sub_zero, neg_zero, zero_mul, Real.exp_zero] at h1; dsimp only [Pi.sub_apply] at h1
  linarith [mul_le_of_le_one_right (div_nonneg hB hrate.le)
    (by linarith [Real.exp_pos (-rate_d * s)] : 1 - exp (-rate_d * s) ≤ 1)]

private lemma tikhonov_phi_bound {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] {f : E → F → ℝ → E} {h : E → ℝ → F} {p_s p_bar_s : ℝ → E}
    {u_s : ℝ → F} {t₀ c_slow L_f B_hdot rate_d ψ₀ : ℝ} (hc_slow : 0 < c_slow) (hL_f : 0 ≤ L_f)
    (hB : 0 ≤ B_hdot) (hrate : 0 < rate_d) (hd_gt : c_slow < rate_d) (hψ₀ : 0 ≤ ψ₀)
    (hp0_eq : p_s 0 = p_bar_s 0) (hf_lip : ∀ t ∈ Ici t₀, ∀ p₁ p₂ u₁ u₂,
      ‖f p₁ u₁ t - f p₂ u₂ t‖ ≤ L_f * (‖p₁ - p₂‖ + ‖u₁ - u₂‖)) (hslow : ∀ t ∈ Ici t₀,
      ∀ p₁ p₂, ⟪f p₁ (h p₁ t) t - f p₂ (h p₂ t) t, p₁ - p₂⟫ ≤ -(c_slow * ‖p₁ - p₂‖ ^ 2))
    (hp_sd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt p_s (f (p_s s) (u_s s) (t₀ + s))
      (Ici 0) s) (hpbar_sd : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt p_bar_s (f (p_bar_s s) (h (p_bar_s s) (t₀ + s)) (t₀ + s)) (Ici 0) s)
    (hψ_bd : ∀ s ≥ (0 : ℝ), ‖u_s s - h (p_s s) (t₀ + s)‖ ≤ ψ₀ * exp (-rate_d * s) +
      B_hdot / rate_d) (hshift : ∀ s ∈ Ici (0 : ℝ), t₀ + s ∈ Ici t₀) :
    ∀ s ≥ (0 : ℝ), ‖p_s s - p_bar_s s‖ ≤
      (L_f * ψ₀) / (rate_d - c_slow) + (L_f * (B_hdot / rate_d)) / c_slow := fun s hs ↦ by
  let φ : ℝ → ℝ := fun τ ↦ ‖p_s τ - p_bar_s τ‖; let ψ : ℝ → ℝ :=
    fun τ ↦ ‖u_s τ - h (p_s τ) (t₀ + τ)‖
  have hφ_dini : ∀ τ ∈ Ici (0 : ℝ),
      upperRightDini φ τ ≤ ((-c_slow * φ τ + L_f * ψ τ : ℝ) : EReal) := fun τ hτ ↦ by
    have hf_u_bd : ‖f (p_s τ) (u_s τ) (t₀ + τ) - f (p_s τ) (h (p_s τ) (t₀ + τ)) (t₀ + τ)‖ ≤
        L_f * ψ τ := by
      have h1 := hf_lip (t₀ + τ) (hshift τ hτ) (p_s τ) (p_s τ) (u_s τ) (h (p_s τ) (t₀ + τ))
      simpa [ψ, sub_self, norm_zero, zero_add] using h1
    refine norm_upperRightDini_of_inner ((hp_sd τ hτ).sub (hpbar_sd τ hτ)) hτ (fun h0 ↦ by
      have h_eq := sub_eq_zero.mp h0
      rw [show φ τ = 0 by simp [φ, h0], mul_zero, zero_add, h_eq]; rwa [← h_eq]) (fun _ ↦ by
      rw [show f (p_s τ) (u_s τ) (t₀ + τ) - f (p_bar_s τ) (h (p_bar_s τ) (t₀ + τ)) (t₀ + τ) =
        (f (p_s τ) (h (p_s τ) (t₀ + τ)) (t₀ + τ) - f (p_bar_s τ) (h (p_bar_s τ) (t₀ + τ)) (t₀ + τ))
        + (f (p_s τ) (u_s τ) (t₀ + τ) - f (p_s τ) (h (p_s τ) (t₀ + τ)) (t₀ + τ)) by abel,
        inner_add_right]
      have h1 := hslow (t₀ + τ) (hshift τ hτ) (p_s τ) (p_bar_s τ); rw [real_inner_comm] at h1
      have h2 := (real_inner_le_norm (p_s τ - p_bar_s τ) _).trans
        (mul_le_mul_of_nonneg_left hf_u_bd (norm_nonneg _))
      dsimp [φ] at h1 h2 ⊢; nlinarith [norm_nonneg (p_s τ - p_bar_s τ)])
  have hbound := dini_bound_Icc hc_slow hrate.le hd_gt.ne (mul_nonneg hL_f hψ₀)
    (mul_nonneg hL_f (div_nonneg hB hrate.le)) (fun τ hτ ↦ (((hp_sd τ hτ.1).continuousWithinAt.sub
      (hpbar_sd τ hτ.1).continuousWithinAt).norm).mono Icc_subset_Ici_self) (by simp [hp0_eq])
    (fun τ hτ ↦ (hφ_dini τ hτ.1).trans (EReal.coe_le_coe_iff.mpr
      (by have := mul_le_mul_of_nonneg_left (hψ_bd τ hτ.1) hL_f; dsimp [φ, ψ] at this ⊢; linarith)))
    s ⟨hs, le_rfl⟩
  rwa [abs_of_neg (sub_neg.mpr hd_gt), neg_sub] at hbound

private lemma tikhonov_yhat_bound {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : E → F → ℝ → F} {h : E → ℝ → F} {y_hat : ℝ → F} {p₀ : E} {u₀ : F} {t₀ c_fast ε : ℝ}
    (hε : 0 < ε) (hg_root : ∀ p t, g p (h p t) t = 0) (hfast : ∀ p t, t ∈ Ici t₀ → ∀ u₁ u₂,
      ⟪g p u₁ t - g p u₂ t, u₁ - u₂⟫ ≤ -(c_fast * ‖u₁ - u₂‖ ^ 2)) (hy0 : y_hat 0 = u₀ - h p₀ t₀)
    (hy_d : ∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt y_hat (g p₀ (y_hat η + h p₀ t₀) t₀) (Ici 0) η) :
    ∀ s ≥ (0 : ℝ), ‖y_hat (s / ε)‖ ≤ ‖u₀ - h p₀ t₀‖ * exp (-c_fast * s / ε) := fun s hs ↦ by
  have hη_le := ODE.le_mul_exp_of_upperRightDini_le (fun η hη ↦ (hy_d η hη).continuousWithinAt.norm)
    (fun η hη ↦ norm_upperRightDini_of_inner (hy_d η hη) hη (fun h0 ↦ by simp [h0, hg_root])
      (fun _ ↦ by
        have h1 := hfast p₀ t₀ le_rfl (y_hat η + h p₀ t₀) (h p₀ t₀)
        rw [hg_root, sub_zero, add_sub_cancel_right, real_inner_comm] at h1; nlinarith))
    (div_nonneg hs hε.le)
  rw [hy0] at hη_le; exact hη_le.trans_eq (by congr 2; ring)

private lemma tikhonov_delta_small {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {g : E → F → ℝ → F} {h : E → ℝ → F} {p_s : ℝ → E}
    {u_s z_s dh_s : ℝ → F} {p₀ : E} {t₀ c_fast L_h L_gp B_hdot M_p ε ε_star C_u ψ₀ : ℝ}
    (hc_fast : 0 < c_fast) (hL_gp : 0 ≤ L_gp) (hε : 0 < ε) (hε_lt : ε < ε_star) (hC_u : 0 ≤ C_u)
    (hψ₀ : 0 ≤ ψ₀) (hM_p : 0 ≤ M_p) (hL_h : 0 ≤ L_h) (hB : 0 ≤ B_hdot) (hfast : ∀ p t,
      t ∈ Ici t₀ → ∀ u₁ u₂, ⟪g p u₁ t - g p u₂ t, u₁ - u₂⟫ ≤ -(c_fast * ‖u₁ - u₂‖ ^ 2))
    (hg_var : ∀ p₁ p₂ t₁ t₂ y,
      ‖g p₁ (y + h p₁ t₁) t₁ - g p₂ (y + h p₂ t₂) t₂‖ ≤ L_gp * (‖p₁ - p₂‖ + |t₁ - t₂|) * ‖y‖)
    (hu_sd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u_s (ε⁻¹ • g (p_s s) (u_s s) (t₀ + s))
      (Ici 0) s) (hhp_sd : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ h (p_s τ) (t₀ + τ)) (dh_s s) (Ici 0) s)
    (hz_sd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt z_s (ε⁻¹ • g p₀ (z_s s + h p₀ t₀) t₀)
      (Ici 0) s) (hyz0 : u_s 0 - h (p_s 0) (t₀ + 0) - z_s 0 = 0)
    (hp_grow : ∀ s ∈ Ici (0 : ℝ), ‖p_s s - p₀‖ ≤ M_p * s)
    (hdh_bd : ∀ s ∈ Ici (0 : ℝ), ‖dh_s s‖ ≤ L_h * ‖u_s s - h (p_s s) (t₀ + s)‖ + B_hdot)
    (hψ_bd : ∀ s ≥ (0 : ℝ), ‖u_s s - h (p_s s) (t₀ + s)‖ ≤
      ψ₀ * exp (-(c_fast / (2 * ε)) * s) + C_u * ε) :
    let A_δ : ℝ := 4 * L_gp * (M_p + 1) * ψ₀ / c_fast + L_h * ψ₀
    let B_δ : ℝ := L_gp * (M_p + 1) * C_u + L_h * C_u * ε_star + B_hdot
    ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(u_s s - h (p_s s) (t₀ + s)) - z_s s‖ ≤ (4 * A_δ / (3 * c_fast) + B_δ / c_fast) * ε := by
  intro A_δ B_δ s hs; have hε_star : 0 ≤ ε_star := (hε.trans hε_lt).le
  let y_s : ℝ → F := fun τ ↦ u_s τ - h (p_s τ) (t₀ + τ)
  let ψ : ℝ → ℝ := fun τ ↦ ‖y_s τ‖; let δ : ℝ → ℝ := fun τ ↦ ‖y_s τ - z_s τ‖
  let d_δ : ℝ := c_fast / ε; let lam_δ : ℝ := c_fast / (4 * ε)
  have hlam_lt : lam_δ < d_δ := div_lt_div_of_pos_left hc_fast (by positivity) (by linarith)
  have hδ_dini : ∀ τ ∈ Ico (0 : ℝ) 1, upperRightDini δ τ ≤
      ((-d_δ * δ τ + A_δ * exp (-lam_δ * τ) + B_δ : ℝ) : EReal) := fun τ hτ ↦ by
    let w_δ : F := ε⁻¹ • (g (p_s τ) (u_s τ) (t₀ + τ) - g p₀ (z_s τ + h p₀ t₀) t₀) - dh_s τ
    have hvar_bd : ‖g (p_s τ) (u_s τ) (t₀ + τ) - g p₀ (y_s τ + h p₀ t₀) t₀‖ ≤
        L_gp * (M_p + 1) * τ * ψ τ := by
      rw [show u_s τ = y_s τ + h (p_s τ) (t₀ + τ) by dsimp [y_s]; abel]
      have hpt : ‖p_s τ - p₀‖ + |(t₀ + τ) - t₀| ≤ (M_p + 1) * τ := by
        have := hp_grow τ hτ.1; rw [show (t₀ + τ) - t₀ = τ by ring, abs_of_nonneg hτ.1]; linarith
      exact (hg_var (p_s τ) p₀ (t₀ + τ) t₀ (y_s τ)).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpt hL_gp) (norm_nonneg _)).trans_eq (by ring))
    have hsexp : τ * exp (-(c_fast / (2 * ε)) * τ) ≤ (4 * ε / c_fast) * exp (-lam_δ * τ) := by
      have hprod : (lam_δ * τ) * exp (-(lam_δ * τ)) ≤ 1 := by
        rw [Real.exp_neg,
          mul_inv_le_iff₀ (Real.exp_pos _)]; linarith [Real.add_one_le_exp (lam_δ * τ)]
      have h2 : τ * exp (-lam_δ * τ) ≤ 4 * ε / c_fast :=
        (show τ * exp (-lam_δ * τ) = (4 * ε / c_fast) * ((lam_δ * τ) * exp (-(lam_δ * τ))) by
          dsimp [lam_δ]; rw [neg_mul]; field_simp [hc_fast.ne', hε.ne']) ▸
          (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (mul_one _)
      rw [show exp (-(c_fast / (2 * ε)) * τ) = exp (-lam_δ * τ) * exp (-lam_δ * τ) by
        rw [← Real.exp_add]; congr 1; dsimp [lam_δ]; field_simp [hε.ne']; ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    have hforce_bd : ε⁻¹ * (L_gp * (M_p + 1) * τ * ψ τ) + ‖dh_s τ‖ ≤
        A_δ * exp (-lam_δ * τ) + B_δ := by
      have hmul : τ * ψ τ ≤ ψ₀ * ((4 * ε / c_fast) * exp (-lam_δ * τ)) + C_u * ε := by
        have := mul_le_mul_of_nonneg_left (hψ_bd τ hτ.1) hτ.1
        have := mul_le_mul_of_nonneg_right hτ.2.le (by positivity : 0 ≤ C_u * ε)
        have := mul_le_mul_of_nonneg_left hsexp hψ₀; linarith
      have h1 : ε⁻¹ * (L_gp * (M_p + 1) * τ * ψ τ) ≤
          (4 * L_gp * (M_p + 1) * ψ₀ / c_fast) * exp (-lam_δ * τ) + L_gp * (M_p + 1) * C_u :=
        (show ε⁻¹ * (L_gp * (M_p + 1) * τ * ψ τ) = (ε⁻¹ * (L_gp * (M_p + 1))) * (τ * ψ τ) by
          ring).symm ▸ (mul_le_mul_of_nonneg_left hmul (by positivity)).trans_eq
          (by simp only [neg_mul]; field_simp [hc_fast.ne', hε.ne'])
      have hexp_le : exp (-(c_fast / (2 * ε)) * τ) ≤ exp (-lam_δ * τ) := Real.exp_le_exp.mpr
        (by have := div_le_div_of_nonneg_left hc_fast.le (by positivity) (by linarith : 2 * ε ≤
          4 * ε)
            nlinarith [hτ.1])
      have hdh_τ : ‖dh_s τ‖ ≤ L_h * ψ τ + B_hdot := by simpa [ψ, y_s] using hdh_bd τ hτ.1
      have h2 : ‖dh_s τ‖ ≤ L_h * ψ₀ * exp (-lam_δ * τ) + (L_h * C_u * ε_star + B_hdot) := by
        have := hψ_bd τ hτ.1; have := mul_le_mul_of_nonneg_left hε_lt.le hC_u
        have : L_h * (ψ₀ * exp (-(c_fast / (2 * ε)) * τ) + C_u * ε) ≤
            L_h * (ψ₀ * exp (-lam_δ * τ) + C_u * ε_star) := by gcongr
        nlinarith
      linarith [show A_δ * exp (-lam_δ * τ) + B_δ = ((4 * L_gp * (M_p + 1) * ψ₀ / c_fast) *
        exp (-lam_δ * τ) + L_gp * (M_p + 1) * C_u) + (L_h * ψ₀ * exp (-lam_δ * τ) +
        (L_h * C_u * ε_star + B_hdot)) by dsimp [A_δ, B_δ]; ring]
    have hw_sd : HasDerivWithinAt (fun τ ↦ y_s τ - z_s τ) w_δ (Ici 0) τ :=
      (((hu_sd τ hτ.1).sub (hhp_sd τ hτ.1)).sub (hz_sd τ hτ.1)).congr_deriv (by dsimp [w_δ]; module)
    refine norm_upperRightDini_of_inner (r := -d_δ * δ τ + A_δ * exp (-lam_δ * τ) + B_δ)
      hw_sd hτ.1 (fun h0 ↦ ?_) (fun _ ↦ ?_)
    · have hw_eq : w_δ =
          ε⁻¹ • (g (p_s τ) (u_s τ) (t₀ + τ) - g p₀ (y_s τ + h p₀ t₀) t₀) - dh_s τ := by
        dsimp [w_δ]; rw [sub_eq_zero.mp h0]
      rw [show δ τ = 0 by simp [δ, h0], mul_zero, zero_add, hw_eq]
      have hsmul_le : ‖ε⁻¹ • (g (p_s τ) (u_s τ) (t₀ + τ) - g p₀ (y_s τ + h p₀ t₀) t₀)‖ ≤
          ε⁻¹ * (L_gp * (M_p + 1) * τ * ψ τ) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
        exact mul_le_mul_of_nonneg_left hvar_bd (inv_nonneg.mpr hε.le)
      exact (norm_sub_le (ε⁻¹ • (g (p_s τ) (u_s τ) (t₀ + τ) - g p₀ (y_s τ + h p₀ t₀) t₀))
        (dh_s τ)).trans ((add_le_add hsmul_le le_rfl).trans hforce_bd)
    · have hinner_fast : ⟪y_s τ - z_s τ,
          g p₀ (y_s τ + h p₀ t₀) t₀ - g p₀ (z_s τ + h p₀ t₀) t₀⟫ ≤ -(c_fast * δ τ ^ 2) := by
        have h1 := hfast p₀ t₀ le_rfl (y_s τ + h p₀ t₀) (z_s τ + h p₀ t₀)
        rw [show (y_s τ + h p₀ t₀) - (z_s τ + h p₀ t₀) = y_s τ - z_s τ by abel, real_inner_comm]
          at h1; simpa [δ] using h1
      have hcs1 : ⟪y_s τ - z_s τ, g (p_s τ) (u_s τ) (t₀ + τ) - g p₀ (y_s τ + h p₀ t₀) t₀⟫ ≤
          (L_gp * (M_p + 1) * τ * ψ τ) * δ τ :=
        (real_inner_le_norm (y_s τ - z_s τ) _).trans
          ((mul_le_mul_of_nonneg_left hvar_bd (norm_nonneg (y_s τ - z_s τ))).trans_eq
            (by dsimp [δ]; ring))
      have hcs2 : -⟪y_s τ - z_s τ, dh_s τ⟫ ≤ ‖dh_s τ‖ * δ τ := by
        have h1 := real_inner_le_norm (dh_s τ) (-(y_s τ - z_s τ))
        rw [inner_neg_right, norm_neg, real_inner_comm] at h1; simpa [δ] using h1
      have hinner : ⟪y_s τ - z_s τ, w_δ⟫ ≤
          (-d_δ * δ τ + ε⁻¹ * (L_gp * (M_p + 1) * τ * ψ τ) + ‖dh_s τ‖) * δ τ := by
        dsimp [w_δ]; rw [inner_sub_right, inner_smul_right,
          show g (p_s τ) (u_s τ) (t₀ + τ) - g p₀ (z_s τ + h p₀ t₀) t₀ =
            (g p₀ (y_s τ + h p₀ t₀) t₀ - g p₀ (z_s τ + h p₀ t₀) t₀) +
            (g (p_s τ) (u_s τ) (t₀ + τ) - g p₀ (y_s τ + h p₀ t₀) t₀) by abel, inner_add_right]
        have hmul_fast := mul_le_mul_of_nonneg_left hinner_fast (inv_nonneg.mpr hε.le)
        rw [show ε⁻¹ * -(c_fast * δ τ ^ 2) = -(d_δ * δ τ ^ 2) by
          dsimp [d_δ]; field_simp [hε.ne']] at hmul_fast
        have hmul_var := mul_le_mul_of_nonneg_left hcs1 (inv_nonneg.mpr hε.le); nlinarith
      exact hinner.trans (mul_le_mul_of_nonneg_right (by linarith only [hforce_bd]) (norm_nonneg _))
  have h1 := dini_bound_Icc (by positivity : 0 < d_δ) (by positivity : 0 ≤ lam_δ) hlam_lt.ne'
    (by dsimp [A_δ]; positivity) (by dsimp [B_δ]; positivity) (fun τ hτ ↦ ((((hu_sd τ
      hτ.1).continuousWithinAt.sub (hhp_sd τ hτ.1).continuousWithinAt).sub
      (hz_sd τ hτ.1).continuousWithinAt).norm).mono Icc_subset_Ici_self)
    (by simp [show u_s 0 - h (p_s 0) t₀ - z_s 0 = 0 by simpa using hyz0]) hδ_dini s hs
  rw [abs_of_pos (sub_pos.mpr hlam_lt)] at h1
  rwa [show A_δ / (d_δ - lam_δ) + B_δ / d_δ = (4 * A_δ / (3 * c_fast) + B_δ / c_fast) * ε by
    dsimp [d_δ, lam_δ]; field_simp [hc_fast.ne', hε.ne']; ring] at h1

private lemma tikhonov_delta_large {F : Type*} [NormedAddCommGroup F]
    {y_s z_s : ℝ → F} {c_fast ε C_u ψ₀ : ℝ} (hc_fast : 0 < c_fast) (hε : 0 < ε) (hψ₀ : 0 ≤ ψ₀)
    (hψ_bd : ∀ s ≥ (0 : ℝ), ‖y_s s‖ ≤ ψ₀ * exp (-(c_fast / (2 * ε)) * s) + C_u * ε)
    (hz_bd : ∀ s ≥ (0 : ℝ), ‖z_s s‖ ≤ ψ₀ * exp (-c_fast * s / ε)) :
    ∀ s ≥ (1 : ℝ), ‖y_s s - z_s s‖ ≤ (3 * ψ₀ / c_fast + C_u) * ε := fun s hs ↦ by
  have hexp_inv : ∀ a : ℝ, 0 < a → exp (-a) ≤ a⁻¹ := fun a ha ↦ by
    rw [Real.exp_neg]; exact inv_anti₀ ha (by linarith [Real.add_one_le_exp a])
  have hexp1 : exp (-(c_fast / (2 * ε)) * s) ≤ (2 / c_fast) * ε :=
    (Real.exp_le_exp.mpr (by nlinarith [show 0 < c_fast / (2 * ε) by positivity])).trans
      ((hexp_inv (c_fast / (2 * ε)) (by positivity)).trans_eq (by field_simp [hc_fast.ne', hε.ne']))
  have hexp2 : exp (-c_fast * s / ε) ≤ (1 / c_fast) * ε := (Real.exp_le_exp.mpr (by
      have := (div_le_div_iff_of_pos_right hε).mpr (le_mul_of_one_le_right hc_fast.le hs)
      rw [show -c_fast * s / ε = -(c_fast * s / ε) by ring]; linarith)).trans
      ((hexp_inv (c_fast / ε) (by positivity)).trans_eq (by field_simp [hc_fast.ne', hε.ne']))
  have h1 := (norm_sub_le (y_s s) (z_s s)).trans
    (add_le_add (hψ_bd s (zero_le_one.trans hs)) (hz_bd s (zero_le_one.trans hs)))
  have h2 : ψ₀ * exp (-(c_fast / (2 * ε)) * s) ≤ ψ₀ * ((2 / c_fast) * ε) := by gcongr
  have h3 : ψ₀ * exp (-c_fast * s / ε) ≤ ψ₀ * ((1 / c_fast) * ε) := by gcongr
  linarith [show ψ₀ * ((2 / c_fast) * ε) + C_u * ε + ψ₀ * ((1 / c_fast) * ε) =
    (3 * ψ₀ / c_fast + C_u) * ε by ring]

/-- Trajectory-conditional quantitative Tikhonov singular perturbation lemma (`th:Tikhonov`,
`arxiv.tex` L345–370) with `y₀ = u₀ - h p₀ t₀` and time shift `(t - t₀) / ε` on `Ici t₀`:
assumes given trajectories `p, p_bar, u, y_hat` together with trajectory growth `hp_grow` and
manifold derivative `dh` bounds; see `tikhonov_singularPerturbation_existsUnique` for the
trajectory-free existence/uniqueness theorem. -/
theorem tikhonov_singularPerturbation
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F → ℝ → E} {g : E → F → ℝ → F} {h : E → ℝ → F}
    {c_slow c_fast L_f L_h L_gp : ℝ} (hc_slow : 0 < c_slow)
    (hc_fast : 0 < c_fast) (hL_f : 0 ≤ L_f) (hL_h : 0 ≤ L_h) (hL_gp : 0 ≤ L_gp)
    (hg_root : ∀ p t, g p (h p t) t = 0)
    (hf_lip : ∀ t ∈ Ici (0 : ℝ), ∀ p₁ p₂ u₁ u₂, ‖f p₁ u₁ t - f p₂ u₂ t‖ ≤ L_f * (‖p₁ - p₂‖ +
      ‖u₁ - u₂‖)) (hslow : ∀ t ∈ Ici (0 : ℝ), ∀ p₁ p₂, ⟪f p₁ (h p₁ t) t - f p₂ (h p₂ t) t,
      p₁ - p₂⟫ ≤ -(c_slow * ‖p₁ - p₂‖ ^ 2)) (hfast : ∀ p t, t ∈ Ici (0 : ℝ) → ∀ u₁ u₂,
      ⟪g p u₁ t - g p u₂ t, u₁ - u₂⟫ ≤ -(c_fast * ‖u₁ - u₂‖ ^ 2))
    (hg_var : ∀ p₁ p₂ t₁ t₂ y, ‖g p₁ (y + h p₁ t₁) t₁ - g p₂ (y + h p₂ t₂) t₂‖ ≤
      L_gp * (‖p₁ - p₂‖ + |t₁ - t₂|) * ‖y‖)
    (hh_lip : ∀ t ∈ Ici (0 : ℝ), ∀ p₁ p₂, ‖h p₁ t - h p₂ t‖ ≤ L_h * ‖p₁ - p₂‖) :
    ∃ ε_star > (0 : ℝ), ∀ {B_hdot M_p : ℝ}, 0 ≤ B_hdot → 0 ≤ M_p →
      ∀ t₀ ≥ (0 : ℝ), ∀ (p₀ : E) (u₀ : F),
        ∃ C_p ≥ (0 : ℝ), ∃ C_y ≥ (0 : ℝ), ∃ C_u ≥ (0 : ℝ),
          ∀ ε ∈ Ioo (0 : ℝ) ε_star, ∀ (p p_bar : ℝ → E) (u y_hat : ℝ → F),
            p t₀ = p₀ → u t₀ = u₀ →
            (∀ t ∈ Ici t₀, HasDerivWithinAt p (f (p t) (u t) t) (Ici t₀) t) →
            (∀ t ∈ Ici t₀, HasDerivWithinAt u (ε⁻¹ • g (p t) (u t) t) (Ici t₀) t) →
            p_bar t₀ = p₀ →
            (∀ t ∈ Ici t₀, HasDerivWithinAt p_bar (f (p_bar t) (h (p_bar t) t) t) (Ici t₀) t) →
            y_hat 0 = u₀ - h p₀ t₀ →
            (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt y_hat (g p₀ (y_hat η + h p₀ t₀) t₀) (Ici 0) η) →
            (∀ t ∈ Ici t₀, ‖p t - p₀‖ ≤ M_p * (t - t₀)) →
            (∃ dh : ℝ → F, ∀ t ∈ Ici t₀, HasDerivWithinAt (fun s ↦ h (p s) s) (dh t) (Ici t₀) t
              ∧ ‖dh t‖ ≤ L_h * ‖u t - h (p t) t‖ + B_hdot) →
            (∀ t ≥ t₀, ‖p t - p_bar t‖ ≤ C_p * ε) ∧
            (∀ t ≥ t₀, ‖u t - h (p_bar t) t - y_hat ((t - t₀) / ε)‖ ≤ C_y * ε) ∧
            (∀ t_b > t₀, ∀ t ≥ t_b, ‖u t - h (p_bar t) t‖ ≤
              ((2 * ‖u₀ - h p₀ t₀‖) / (c_fast * (t_b - t₀)) + C_u + L_h * C_p) * ε) := by
  let denom : ℝ := 2 * (L_h + c_slow + 1); let ε_star : ℝ := c_fast / denom
  refine ⟨ε_star, by positivity, fun {B_hdot M_p} hB_hdot hM_p t₀ ht₀ p₀ u₀ ↦ ?_⟩
  have hsub : Ici t₀ ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr ht₀
  have hf_lip_t₀ := fun t ht ↦ hf_lip t (hsub ht)
  have hslow_t₀ := fun t ht ↦ hslow t (hsub ht)
  have hfast_t₀ := fun p t ht ↦ hfast p t (hsub ht)
  have hh_lip_t₀ := fun t ht ↦ hh_lip t (hsub ht)
  let ψ₀ : ℝ := ‖u₀ - h p₀ t₀‖; have hψ₀ : 0 ≤ ψ₀ := norm_nonneg _; let C_u := 2 * B_hdot / c_fast
  let C_p : ℝ := 2 * L_f * ψ₀ / c_fast + 2 * L_f * B_hdot / (c_slow * c_fast)
  let A_δ : ℝ := 4 * L_gp * (M_p + 1) * ψ₀ / c_fast + L_h * ψ₀
  let B_δ : ℝ := L_gp * (M_p + 1) * C_u + L_h * C_u * ε_star + B_hdot
  let C_y : ℝ := max (4 * A_δ / (3 * c_fast) + B_δ / c_fast) (3 * ψ₀ / c_fast + C_u) + L_h * C_p
  refine ⟨C_p, by positivity, C_y, by positivity, C_u, by positivity,
    fun ε hε p p_bar u y_hat hp0 hu0 hp_d hu_d hpbar0 hpbar_d hy0 hy_d hp_grow ⟨dh, hdh⟩ ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1; let rate_d : ℝ := c_fast / ε - L_h
  have hhalf_gt : L_h + c_slow + 1 < c_fast / (2 * ε) := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < denom)).mp hε.2
    rw [lt_div_iff₀ (by positivity)]; dsimp [denom] at h1; linarith
  have hsplit_c : c_fast / ε = c_fast / (2 * ε) + c_fast / (2 * ε) := by
    field_simp [hε_pos.ne']; ring
  have hd_ge_half : c_fast / (2 * ε) ≤ rate_d := by dsimp [rate_d]; rw [hsplit_c]; linarith
  have hd_pos : 0 < rate_d := lt_of_lt_of_le (by positivity) hd_ge_half
  have hd_gt_cslow : c_slow < rate_d := by dsimp [rate_d]; linarith
  have hd_sub_ge : c_fast / (2 * ε) ≤ rate_d - c_slow := by dsimp [rate_d]; rw [hsplit_c]; linarith
  have inv_le : ∀ {r : ℝ}, c_fast / (2 * ε) ≤ r → r⁻¹ ≤ 2 * ε / c_fast := fun {r} hr ↦
    (inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by positivity) hr)).mpr ((show (1 : ℝ) =
      (2 * ε / c_fast) * (c_fast / (2 * ε)) by field_simp [hc_fast.ne', hε_pos.ne']) ▸
      mul_le_mul_of_nonneg_left hr (by positivity))
  have hinv_d_le := inv_le hd_ge_half; have hinv_dsub_le := inv_le hd_sub_ge
  let p_s : ℝ → E := fun s ↦ p (t₀ + s); let p_bar_s : ℝ → E := fun s ↦ p_bar (t₀ + s)
  let u_s : ℝ → F := fun s ↦ u (t₀ + s); let z_s : ℝ → F := fun s ↦ y_hat (s / ε)
  have hshift_mem : ∀ s ∈ Ici (0 : ℝ), t₀ + s ∈ Ici t₀ := fun _ ↦ le_add_of_nonneg_right
  have hz_sd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt z_s (ε⁻¹ • g p₀ (z_s s + h p₀ t₀) t₀)
      (Ici 0) s := fun s hs ↦ by
    simpa [z_s, Function.comp_def] using (hy_d (s / ε) (div_nonneg hs hε_pos.le)).scomp s
      ((hasDerivAt_id s).div_const ε).hasDerivWithinAt (fun _ hτ ↦ div_nonneg hτ hε_pos.le)
  have hψ_exp : ∀ s ≥ (0 : ℝ),
      ‖u_s s - h (p_s s) (t₀ + s)‖ ≤ ψ₀ * exp (-rate_d * s) + B_hdot / rate_d := by
    simpa only [show ‖u_s 0 - h (p_s 0) (t₀ + 0)‖ = ψ₀ by dsimp [u_s, p_s, ψ₀]; rw [add_zero, hp0,
      hu0]] using tikhonov_psi_bound (p_s := p_s) (u_s := u_s) hε_pos hd_pos rfl hB_hdot
      hg_root hfast_t₀ (shift_deriv hu_d) (shift_deriv fun t ht ↦ (hdh t ht).1)
      (fun s hs ↦ (hdh (t₀ + s) (hshift_mem s hs)).2) hshift_mem
  have hψ_bd : ∀ s ≥ (0 : ℝ),
      ‖u_s s - h (p_s s) (t₀ + s)‖ ≤ ψ₀ * exp (-(c_fast / (2 * ε)) * s) + C_u * ε :=
    fun s hs ↦ (hψ_exp s hs).trans (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hd_ge_half) hs)) hψ₀) (by
        rw [div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_left hinv_d_le hB_hdot).trans_eq (by dsimp [C_u]; ring)))
  have hφ_bd : ∀ s ≥ (0 : ℝ), ‖p_s s - p_bar_s s‖ ≤ C_p * ε := fun s hs ↦ by
    have h1 := tikhonov_phi_bound hc_slow hL_f hB_hdot hd_pos hd_gt_cslow hψ₀ (by rw [add_zero, hp0,
      hpbar0]) hf_lip_t₀ hslow_t₀ (shift_deriv hp_d) (shift_deriv hpbar_d) hψ_exp hshift_mem s hs
    have ht1 : (L_f * ψ₀) / (rate_d - c_slow) ≤ (2 * L_f * ψ₀ / c_fast) * ε := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hinv_dsub_le (mul_nonneg hL_f hψ₀)).trans_eq (by ring)
    have ht2 : (L_f * (B_hdot / rate_d)) / c_slow ≤ (2 * L_f * B_hdot / (c_slow * c_fast)) * ε := by
      rw [show (L_f * (B_hdot / rate_d)) / c_slow = (L_f * B_hdot / c_slow) * rate_d⁻¹ by ring]
      exact (mul_le_mul_of_nonneg_left hinv_d_le (by positivity)).trans_eq (by ring)
    exact h1.trans ((add_le_add ht1 ht2).trans_eq (by dsimp [C_p]; ring))
  have h1_out : ∀ t ≥ t₀, ‖p t - p_bar t‖ ≤ C_p * ε := fun t ht ↦ by
    simpa [p_s, p_bar_s] using hφ_bd (t - t₀) (sub_nonneg.mpr ht)
  have hδ_small := tikhonov_delta_small hc_fast hL_gp hε_pos hε.2 (by positivity) hψ₀ hM_p hL_h
    hB_hdot hfast_t₀ hg_var (shift_deriv hu_d) (shift_deriv fun t ht ↦ (hdh t ht).1) hz_sd
    (by dsimp [z_s]; rw [add_zero, zero_div, hp0, hu0, hy0, sub_self])
    (fun s hs ↦ by simpa [p_s] using hp_grow (t₀ + s) (hshift_mem s hs))
    (fun s hs ↦ (hdh (t₀ + s) (hshift_mem s hs)).2) hψ_bd
  have hδ_large := tikhonov_delta_large hc_fast hε_pos hψ₀ hψ_bd
    (tikhonov_yhat_bound hε_pos hg_root hfast_t₀ hy0 hy_d)
  refine ⟨h1_out, fun t ht ↦ ?_, fun t_b ht_b t ht ↦ ?_⟩
  · let s : ℝ := t - t₀
    have hδs : ‖(u_s s - h (p_s s) (t₀ + s)) - z_s s‖ ≤
        max (4 * A_δ / (3 * c_fast) + B_δ / c_fast) (3 * ψ₀ / c_fast + C_u) * ε := by
      rcases le_or_gt s 1 with hs1 | hs1
      · exact (hδ_small s ⟨sub_nonneg.mpr ht, hs1⟩).trans (mul_le_mul_of_nonneg_right
          (le_max_left _ _) hε_pos.le)
      · exact (hδ_large s hs1.le).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε_pos.le)
    have h_eq : u t - h (p_bar t) t - y_hat ((t - t₀) / ε) =
        ((u_s s - h (p_s s) (t₀ + s)) - z_s s) + (h (p t) t - h (p_bar t) t) := by
      dsimp [z_s, u_s, p_s, s]; rw [add_sub_cancel]; abel
    have h_sum := add_le_add hδs ((hh_lip_t₀ t ht (p t) (p_bar t)).trans
      (mul_le_mul_of_nonneg_left (h1_out t ht) hL_h))
    exact (h_eq ▸ norm_add_le _ _).trans (h_sum.trans_eq (by dsimp [C_y]; ring))
  · let s : ℝ := t - t₀; have hs0 : 0 ≤ s := sub_nonneg.mpr (ht_b.le.trans ht)
    have htri : ‖u t - h (p_bar t) t‖ ≤
      ‖u_s s - h (p_s s) (t₀ + s)‖ + L_h * ‖p_s s - p_bar_s s‖ := by
      rw [show u t - h (p_bar t) t = (u_s s - h (p_s s) (t₀ + s)) + (h (p t) t - h (p_bar t) t) by
        dsimp [u_s, p_s, s]; rw [add_sub_cancel]; abel]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      dsimp [p_s, p_bar_s]; rw [show t₀ + s = t by dsimp [s]; ring]
      exact hh_lip_t₀ t (ht_b.le.trans ht) (p t) (p_bar t)
    have hexp_tb : exp (-(c_fast / (2 * ε)) * s) ≤ (2 * ε) / (c_fast * (t_b - t₀)) := by
      let x : ℝ := (c_fast / (2 * ε)) * (t_b - t₀)
      have h1 : exp (-(c_fast / (2 * ε)) * s) ≤ exp (-x) := Real.exp_le_exp.mpr
        (by have := mul_le_mul_of_nonneg_left (sub_le_sub_right ht t₀)
              (by positivity : 0 ≤ c_fast / (2 * ε)); dsimp [x]; linarith)
      have h2 : exp (-x) ≤ x⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])
      exact h1.trans (h2.trans_eq (by dsimp [x]; field_simp [hc_fast.ne', hε_pos.ne',
        (sub_pos.mpr ht_b).ne']))
    have h_exp_prod : ψ₀ * exp (-(c_fast / (2 * ε)) * s) ≤
        ψ₀ * ((2 * ε) / (c_fast * (t_b - t₀))) := by gcongr
    have h_sum := add_le_add (hψ_bd s hs0) (mul_le_mul_of_nonneg_left (hφ_bd s hs0) hL_h)
    linarith [show ψ₀ * ((2 * ε) / (c_fast * (t_b - t₀))) + C_u * ε + L_h * (C_p * ε) =
      ((2 * ‖u₀ - h p₀ t₀‖) / (c_fast * (t_b - t₀)) + C_u + L_h * C_p) * ε by dsimp [ψ₀]; ring]

private lemma normTangentPos_le_of_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y : H} {r : ℝ}
    (h0 : x = 0 → ‖y‖ ≤ r) (hne : x ≠ 0 → ⟪x, y⟫ ≤ r * ‖x‖) :
    NormedSpace.normTangentPos x y ≤ r := by
  by_cases hx : x = 0
  · simpa [hx, NormedSpace.normTangentPos_zero_left] using h0 hx
  · rw [ODE.normTangentPos_eq_inner_div_norm hx, div_le_iff₀ (norm_pos_iff.mpr hx)]; exact hne hx

private lemma h_lipschitz_of_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E → ℝ → F} {L_hp B_ht : ℝ} (hB_ht : 0 ≤ B_ht)
    (hh_fderiv : ∀ p t, ∃ (hp : E →L[ℝ] F) (ht : F),
      HasFDerivAt (fun q : E × ℝ ↦ h q.1 q.2)
        (hp.coprod (ContinuousLinearMap.toSpanSingleton ℝ ht)) (p, t) ∧
        ‖hp‖ ≤ L_hp ∧ ‖ht‖ ≤ B_ht) :
    Continuous (fun q : E × ℝ ↦ h q.1 q.2) ∧
      (∀ t p₁ p₂, ‖h p₁ t - h p₂ t‖ ≤ L_hp * ‖p₁ - p₂‖) ∧
      (∀ p t₁ t₂, ‖h p t₁ - h p t₂‖ ≤ B_ht * |t₁ - t₂|) := by
  choose hp ht hfd hhp hht using hh_fderiv
  refine ⟨continuous_iff_continuousAt.mpr fun ⟨p, t⟩ ↦ (hfd p t).continuousAt,
    fun t p₁ p₂ ↦ ?_, fun p t₁ t₂ ↦ ?_⟩
  · refine convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun p ↦ h p t)
      (fun p _ ↦ (HasFDerivAt.comp (g := fun q : E × ℝ ↦ h q.1 q.2) p (hfd p t)
        ((hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const (𝕜 := ℝ) t p))).congr_fderiv
        (ContinuousLinearMap.ext fun dx ↦ by simp) |>.hasFDerivWithinAt)
      (fun p _ ↦ hhp p t) (mem_univ p₂) (mem_univ p₁)
  · refine (convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun t ↦ h p t)
      (fun t _ ↦ (HasFDerivAt.comp (g := fun q : E × ℝ ↦ h q.1 q.2) t (hfd p t)
        ((hasFDerivAt_const (𝕜 := ℝ) p t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t))).hasFDerivWithinAt)
      (fun t _ ↦ ContinuousLinearMap.opNorm_le_bound _ hB_ht fun dt ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
          zero_apply, map_zero, zero_add, ContinuousLinearMap.id_apply,
          norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hht p t) (abs_nonneg dt)).trans_eq (mul_comm _ _))
      (mem_univ t₂) (mem_univ t₁)).trans_eq (by simp [Real.norm_eq_abs])

private lemma continuousOn_comp_lip {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {F : X → ℝ → Y} {γ : ℝ → X} {s : Set ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hF_cont : ∀ x, ContinuousOn (F x) s)
    (hF_lip : ∀ t ∈ s, ∀ x₁ x₂, ‖F x₁ t - F x₂ t‖ ≤ C * ‖x₁ - x₂‖) (hγ : ContinuousOn γ s) :
    ContinuousOn (fun t ↦ F (γ t) t) s := by
  rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousOn_iff.mp (hF_cont (γ t₀)) t₀ ht₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousOn_iff.mp hγ t₀ ht₀ ((ε / 2) / (C + 1)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hdist ↦ ?_⟩
  have hlt1 := h1 t ht (hdist.trans_le (min_le_left _ _))
  have hlt2 := h2 t ht (hdist.trans_le (min_le_right _ _))
  have hlip : dist (F (γ t) t) (F (γ t₀) t) ≤ C * dist (γ t) (γ t₀) := by
    simpa only [dist_eq_norm] using hF_lip t ht (γ t) (γ t₀)
  have hmul : C * dist (γ t) (γ t₀) < (C + 1) * ((ε / 2) / (C + 1)) := by
    have hnn : 0 ≤ dist (γ t) (γ t₀) := dist_nonneg; nlinarith only [hlt2, hnn, hC]
  have hcancel : (C + 1) * ((ε / 2) / (C + 1)) = ε / 2 := by
    field_simp [show C + 1 ≠ 0 by positivity]
  linarith only [dist_triangle (F (γ t) t) (F (γ t₀) t) (F (γ t₀) t₀), hlip, hmul, hcancel, hlt1]

private lemma shiftedODE_of_Ici0 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {t₀ : ℝ} {F : ℝ → X → X} {x₀ : X}
    (h0 : ∃ x_s : ℝ → X, ODE.IsGlobalODESolutionIci (fun s x ↦ F (t₀ + s) x) x₀ x_s ∧
      ∀ y_s : ℝ → X, ODE.IsGlobalODESolutionIci (fun s x ↦ F (t₀ + s) x) x₀ y_s →
        EqOn y_s x_s (Ici 0)) :
    ∃ x : ℝ → X, ContinuousOn x (Ici t₀) ∧ x t₀ = x₀ ∧
      (∀ t ∈ Ici t₀, HasDerivWithinAt x (F t (x t)) (Ici t₀) t) ∧
      ∀ y : ℝ → X, ContinuousOn y (Ici t₀) → y t₀ = x₀ →
        (∀ t ∈ Ici t₀, HasDerivWithinAt y (F t (y t)) (Ici t₀) t) → EqOn y x (Ici t₀) := by
  obtain ⟨x_s, hx_sol, hx_uniq⟩ := h0
  have hm0 : MapsTo (fun s : ℝ ↦ t₀ + s) (Ici 0) (Ici t₀) := fun _ hs ↦ le_add_of_nonneg_right hs
  have hm1 : MapsTo (fun t : ℝ ↦ t - t₀) (Ici t₀) (Ici 0) := fun _ ht ↦ sub_nonneg.mpr ht
  refine ⟨fun t ↦ x_s (t - t₀),
    hx_sol.continuousOn.comp (continuous_id.sub continuous_const).continuousOn hm1,
    by simp [hx_sol.apply_zero], fun t ht ↦ ?_, fun y hy_cont hy0 hy_d t ht ↦ ?_⟩
  · simpa [Function.comp_def, add_sub_cancel] using (hx_sol.hasDerivWithinAt (hm1 ht)).scomp t
      ((hasDerivAt_id t).sub_const t₀).hasDerivWithinAt hm1
  · have heq := hx_uniq (fun s ↦ y (t₀ + s))
      ⟨hy_cont.comp (continuous_const.add continuous_id).continuousOn hm0,
        by simp [hy0], shift_deriv hy_d⟩ (hm1 ht)
    simpa [add_sub_cancel] using heq

private lemma pbar_existsUnique_and_norm_le {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    {f : E → F → ℝ → E} {h : E → ℝ → F} {t₀ c_slow L_f L_hp : ℝ}
    (hc_slow : 0 < c_slow) (hL_f : 0 ≤ L_f)
    (hf_eq : ∀ t ∈ Ici t₀, f 0 (h 0 t) t = 0)
    (hf_cont : ∀ p u, ContinuousOn (fun t ↦ f p u t) (Ici t₀))
    (hf_lip : ∀ t ∈ Ici t₀, ∀ p₁ p₂ u₁ u₂,
      ‖f p₁ u₁ t - f p₂ u₂ t‖ ≤ L_f * (‖p₁ - p₂‖ + ‖u₁ - u₂‖))
    (hslow : ∀ t ∈ Ici t₀, ∀ p₁ p₂,
      ⟪f p₁ (h p₁ t) t - f p₂ (h p₂ t) t, p₁ - p₂⟫ ≤ -(c_slow * ‖p₁ - p₂‖ ^ 2))
    (hh_cont : Continuous (fun q : E × ℝ ↦ h q.1 q.2))
    (hh_lip_p : ∀ t p₁ p₂, ‖h p₁ t - h p₂ t‖ ≤ L_hp * ‖p₁ - p₂‖) (p₀ : E) :
    ∃ p_bar : ℝ → E, ContinuousOn p_bar (Ici t₀) ∧ p_bar t₀ = p₀ ∧
      (∀ t ∈ Ici t₀, HasDerivWithinAt p_bar (f (p_bar t) (h (p_bar t) t) t) (Ici t₀) t) ∧
      (∀ p_bar' : ℝ → E, ContinuousOn p_bar' (Ici t₀) → p_bar' t₀ = p₀ →
        (∀ t ∈ Ici t₀, HasDerivWithinAt p_bar' (f (p_bar' t) (h (p_bar' t) t) t) (Ici t₀) t) →
        EqOn p_bar' p_bar (Ici t₀)) ∧
      (∀ t ≥ t₀, ‖p_bar t‖ ≤ ‖p₀‖) := by
  have hm0 : MapsTo (fun s : ℝ ↦ t₀ + s) (Ici 0) (Ici t₀) := fun _ hs ↦ le_add_of_nonneg_right hs
  have hcont_bar : ∀ p : E, ContinuousOn (fun t ↦ f p (h p t) t) (Ici t₀) := fun p ↦
    continuousOn_comp_lip (F := fun u t ↦ f p u t) hL_f (fun u ↦ hf_cont p u)
      (fun t ht u₁ u₂ ↦ by simpa using hf_lip t ht p p u₁ u₂)
      (hh_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hlip_bar : ∀ t ∈ Ici t₀, ∀ p₁ p₂ : E,
      ‖f p₁ (h p₁ t) t - f p₂ (h p₂ t) t‖ ≤ (L_f * (1 + L_hp)) * ‖p₁ - p₂‖ :=
    fun t ht p₁ p₂ ↦ (hf_lip t ht p₁ p₂ (h p₁ t) (h p₂ t)).trans
      ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (hh_lip_p t p₁ p₂)) hL_f).trans_eq (by ring))
  obtain ⟨p_bar, hpbar_cont, hpbar0, hpbar_d, hpbar_uniq⟩ :=
    shiftedODE_of_Ici0 (F := fun t p ↦ f p (h p t) t)
      (ODE.existsUnique_isGlobalODESolutionIci (f := fun s p ↦ f p (h p (t₀ + s)) (t₀ + s))
        (L := fun _ ↦ L_f * (1 + L_hp)) continuousOn_const
        (fun p ↦ (hcont_bar p).comp (continuous_const.add continuous_id).continuousOn hm0)
        (fun s hs ↦ hlip_bar (t₀ + s) (hm0 hs)) p₀)
  let p_bar_s : ℝ → E := fun s ↦ p_bar (t₀ + s)
  have hdini : ∀ s ∈ Ici (0 : ℝ),
      upperRightDini (fun τ ↦ ‖p_bar_s τ‖) s ≤ ((-(0 : ℝ) * ‖p_bar_s s‖ : ℝ) : EReal) :=
    fun s hs ↦ norm_upperRightDini_of_inner (shift_deriv hpbar_d s hs) hs
      (fun h0 ↦ by
        dsimp [p_bar_s] at h0; rw [h0, hf_eq (t₀ + s) (hm0 hs), norm_zero, neg_zero, zero_mul])
      (fun _ ↦ (hslow (t₀ + s) (hm0 hs) (p_bar_s s) 0).trans_eq' (by
        rw [hf_eq (t₀ + s) (hm0 hs), sub_zero, sub_zero, real_inner_comm]) |>.trans
        (by have hnn : 0 ≤ c_slow * ‖p_bar_s s - 0‖ ^ 2 := by positivity
            linarith only [hnn]))
  have hpbar_s_cont : ContinuousOn (fun τ ↦ ‖p_bar_s τ‖) (Ici 0) :=
    (hpbar_cont.comp (continuous_const.add continuous_id).continuousOn hm0).norm
  have hle_s : ∀ s ≥ (0 : ℝ), ‖p_bar_s s‖ ≤ ‖p₀‖ := fun s hs ↦ by
    simpa [p_bar_s, hpbar0] using ODE.le_mul_exp_of_upperRightDini_le hpbar_s_cont hdini hs
  exact ⟨p_bar, hpbar_cont, hpbar0, hpbar_d, hpbar_uniq,
    fun t ht ↦ by simpa [p_bar_s] using hle_s (t - t₀) (sub_nonneg.mpr ht)⟩

private lemma yhat_existsUnique {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : E → F → ℝ → F} {h : E → ℝ → F} {t₀ L_gu : ℝ}
    (hg_lip_u : ∀ t ∈ Ici t₀, ∀ p u₁ u₂, ‖g p u₁ t - g p u₂ t‖ ≤ L_gu * ‖u₁ - u₂‖)
    (p₀ : E) (u₀ : F) :
    ∃ y_hat : ℝ → F, ContinuousOn y_hat (Ici 0) ∧ y_hat 0 = u₀ - h p₀ t₀ ∧
      (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt y_hat (g p₀ (y_hat η + h p₀ t₀) t₀) (Ici 0) η) ∧
      ∀ y_hat' : ℝ → F, ContinuousOn y_hat' (Ici 0) → y_hat' 0 = u₀ - h p₀ t₀ →
        (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt y_hat' (g p₀ (y_hat' η + h p₀ t₀) t₀) (Ici 0) η) →
        EqOn y_hat' y_hat (Ici 0) := by
  obtain ⟨y_hat, hy_sol, hy_uniq⟩ := ODE.existsUnique_isGlobalODESolutionIci
    (f := fun _ y ↦ g p₀ (y + h p₀ t₀) t₀) (L := fun _ ↦ L_gu) continuousOn_const
    (fun _ ↦ continuousOn_const) (fun _ _ y₁ y₂ ↦ by
      simpa only [add_sub_add_right_eq_sub] using
        hg_lip_u t₀ le_rfl p₀ (y₁ + h p₀ t₀) (y₂ + h p₀ t₀)) (u₀ - h p₀ t₀)
  exact ⟨y_hat, hy_sol.continuousOn, hy_sol.apply_zero, fun η hη ↦ hy_sol.hasDerivWithinAt hη,
    fun y_hat' hy'_c hy'0 hy'_d ↦ hy_uniq y_hat' ⟨hy'_c, hy'0, hy'_d⟩⟩

private lemma withLp_fst_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (z : WithLp 2 (E × F)) : ‖(WithLp.ofLp z).1‖ ≤ ‖z‖ :=
  le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _))
    (norm_nonneg _)

private lemma withLp_snd_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (z : WithLp 2 (E × F)) : ‖(WithLp.ofLp z).2‖ ≤ ‖z‖ :=
  le_of_sq_le_sq (by rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _))
    (norm_nonneg _)

private lemma withLp_pair_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (a : E) (b : F) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ :=
  le_of_sq_le_sq (by
    rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2
    nlinarith only [norm_nonneg a, norm_nonneg b]) (by positivity)

private lemma tikhonov_coupled_sol_existsUnique {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f : E → F → ℝ → E} {g : E → F → ℝ → F} {h : E → ℝ → F}
    {t₀ L_f L_gu L_hp B_ht L_gp ε : ℝ} (hL_f : 0 ≤ L_f) (hL_gu : 0 ≤ L_gu) (hL_hp : 0 ≤ L_hp)
    (hB_ht : 0 ≤ B_ht) (hL_gp : 0 ≤ L_gp) (hε : 0 < ε)
    (hg_root : ∀ p t, g p (h p t) t = 0) (hf_eq : ∀ t ∈ Ici t₀, f 0 (h 0 t) t = 0)
    (hf_cont : ∀ p u, ContinuousOn (fun t ↦ f p u t) (Ici t₀))
    (hf_lip : ∀ t ∈ Ici t₀, ∀ p₁ p₂ u₁ u₂,
      ‖f p₁ u₁ t - f p₂ u₂ t‖ ≤ L_f * (‖p₁ - p₂‖ + ‖u₁ - u₂‖))
    (hg_cont : ∀ p u, ContinuousOn (fun t ↦ g p u t) (Ici t₀))
    (hg_lip_u : ∀ t ∈ Ici t₀, ∀ p u₁ u₂, ‖g p u₁ t - g p u₂ t‖ ≤ L_gu * ‖u₁ - u₂‖)
    (hg_var : ∀ p₁ p₂ t₁ t₂ y,
      ‖g p₁ (y + h p₁ t₁) t₁ - g p₂ (y + h p₂ t₂) t₂‖ ≤ L_gp * (‖p₁ - p₂‖ + |t₁ - t₂|) * ‖y‖)
    (hh_lip_p : ∀ t p₁ p₂, ‖h p₁ t - h p₂ t‖ ≤ L_hp * ‖p₁ - p₂‖)
    (hh_lip_t : ∀ p t₁ t₂, ‖h p t₁ - h p t₂‖ ≤ B_ht * |t₁ - t₂|) (p₀ : E) (u₀ : F) :
    ∃ (p : ℝ → E) (u : ℝ → F), ContinuousOn p (Ici t₀) ∧ ContinuousOn u (Ici t₀) ∧
      p t₀ = p₀ ∧ u t₀ = u₀ ∧
      (∀ t ∈ Ici t₀, HasDerivWithinAt p (f (p t) (u t) t) (Ici t₀) t) ∧
      (∀ t ∈ Ici t₀, HasDerivWithinAt u (ε⁻¹ • g (p t) (u t) t) (Ici t₀) t) ∧
      ∀ (p' : ℝ → E) (u' : ℝ → F), ContinuousOn p' (Ici t₀) → ContinuousOn u' (Ici t₀) →
        p' t₀ = p₀ → u' t₀ = u₀ →
        (∀ t ∈ Ici t₀, HasDerivWithinAt p' (f (p' t) (u' t) t) (Ici t₀) t) →
        (∀ t ∈ Ici t₀, HasDerivWithinAt u' (ε⁻¹ • g (p' t) (u' t) t) (Ici t₀) t) →
        EqOn p' p (Ici t₀) ∧ EqOn u' u (Ici t₀) := by
  let Z := WithLp 2 (E × F); let e := WithLp.prodContinuousLinearEquiv 2 ℝ E F
  let F_ε : ℝ → Z → Z := fun t z ↦
    WithLp.toLp 2 (f (WithLp.ofLp z).1 (WithLp.ofLp z).2 t,
      ε⁻¹ • g (WithLp.ofLp z).1 (WithLp.ofLp z).2 t)
  have hm0 : MapsTo (fun s : ℝ ↦ t₀ + s) (Ici 0) (Ici t₀) := fun _ hs ↦ le_add_of_nonneg_right hs
  have hh_bd : ∀ t ≥ t₀, ∀ p : E, ‖h p t‖ ≤ L_hp * ‖p‖ + B_ht * (t - t₀) + ‖h 0 t₀‖ :=
    fun t ht p ↦ by
      have ha : ‖h p t - h 0 t‖ ≤ L_hp * ‖p‖ := by simpa [sub_zero] using hh_lip_p t p 0
      have hb : ‖h 0 t - h 0 t₀‖ ≤ B_ht * (t - t₀) := by
        simpa [abs_of_nonneg (sub_nonneg.mpr ht)] using hh_lip_t 0 t t₀
      have hb' : ‖h 0 t‖ ≤ B_ht * (t - t₀) + ‖h 0 t₀‖ := by
        have h2 := (norm_add_le (h 0 t - h 0 t₀) (h 0 t₀)).trans (add_le_add hb le_rfl)
        rwa [sub_add_cancel] at h2
      have h1 := (norm_add_le (h p t - h 0 t) (h 0 t)).trans (add_le_add ha hb')
      rw [sub_add_cancel] at h1; linarith only [h1]
  have hF_lip : ∀ T ≥ (0 : ℝ), ∀ R ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ), ∀ t ∈ Icc t₀ (t₀ + T),
      ∀ z₁ ∈ closedBall (0 : Z) R, ∀ z₂ ∈ closedBall (0 : Z) R,
        ‖F_ε t z₁ - F_ε t z₂‖ ≤ L * ‖z₁ - z₂‖ := fun T hT R hR ↦ by
    let K_y : ℝ := R + L_hp * R + B_ht * T + ‖h 0 t₀‖; have hK_y : 0 ≤ K_y := by positivity
    refine ⟨2 * L_f + ε⁻¹ * (L_gp * K_y + L_gu * (1 + L_hp)), by positivity,
      fun t ht z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    let p₁ := (WithLp.ofLp z₁).1; let u₁ := (WithLp.ofLp z₁).2
    let p₂ := (WithLp.ofLp z₂).1; let u₂ := (WithLp.ofLp z₂).2
    have hp₁ : ‖p₁‖ ≤ R := (withLp_fst_le z₁).trans (mem_closedBall_zero_iff.mp hz₁)
    have hu₁ : ‖u₁‖ ≤ R := (withLp_snd_le z₁).trans (mem_closedBall_zero_iff.mp hz₁)
    have hp_d : ‖p₁ - p₂‖ ≤ ‖z₁ - z₂‖ := withLp_fst_le (z₁ - z₂)
    have hu_d : ‖u₁ - u₂‖ ≤ ‖z₁ - z₂‖ := withLp_snd_le (z₁ - z₂)
    let y₁ : F := u₁ - h p₁ t
    have hy₁ : ‖y₁‖ ≤ K_y := by
      have ht_diff : t - t₀ ≤ T := by have h2 : t ≤ t₀ + T := ht.2; linarith only [h2]
      have hsub := (norm_sub_le u₁ (h p₁ t)).trans (add_le_add hu₁ ((hh_bd t ht.1 p₁).trans
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp₁ hL_hp)
          (mul_le_mul_of_nonneg_left ht_diff hB_ht)) le_rfl)))
      dsimp [K_y, y₁]; linarith only [hsub]
    have hg1 : ‖g p₁ (y₁ + h p₁ t) t - g p₂ (y₁ + h p₂ t) t‖ ≤ L_gp * K_y * ‖z₁ - z₂‖ := by
      have hv := hg_var p₁ p₂ t t y₁; rw [sub_self, abs_zero, add_zero] at hv
      have hm1 : L_gp * ‖p₁ - p₂‖ * ‖y₁‖ ≤ L_gp * K_y * ‖p₁ - p₂‖ := by
        rw [mul_comm (L_gp * ‖p₁ - p₂‖) ‖y₁‖, ← mul_assoc, mul_comm ‖y₁‖ L_gp]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy₁ hL_gp) (norm_nonneg _)
      exact hv.trans (hm1.trans (mul_le_mul_of_nonneg_left hp_d (by positivity)))
    have hg2 : ‖g p₂ (y₁ + h p₂ t) t - g p₂ u₂ t‖ ≤ L_gu * (1 + L_hp) * ‖z₁ - z₂‖ := by
      have hdy : ‖(y₁ + h p₂ t) - u₂‖ ≤ (1 + L_hp) * ‖z₁ - z₂‖ := by
        rw [show (y₁ + h p₂ t) - u₂ = (u₁ - u₂) - (h p₁ t - h p₂ t) by dsimp [y₁]; abel]
        linarith only [(norm_sub_le _ _).trans (add_le_add hu_d ((hh_lip_p t p₁ p₂).trans
          (mul_le_mul_of_nonneg_left hp_d hL_hp)))]
      exact (hg_lip_u t ht.1 p₂ (y₁ + h p₂ t) u₂).trans
        ((mul_le_mul_of_nonneg_left hdy hL_gu).trans_eq (by ring))
    have hg_bd : ‖g p₁ u₁ t - g p₂ u₂ t‖ ≤ (L_gp * K_y + L_gu * (1 + L_hp)) * ‖z₁ - z₂‖ := by
      have hrew : g p₁ u₁ t - g p₂ u₂ t =
          (g p₁ (y₁ + h p₁ t) t - g p₂ (y₁ + h p₂ t) t) + (g p₂ (y₁ + h p₂ t) t - g p₂ u₂ t) := by
        dsimp [y₁]; rw [sub_add_cancel]; abel
      linarith only [(hrew ▸ norm_add_le _ _).trans (add_le_add hg1 hg2)]
    have hf_bd : ‖f p₁ u₁ t - f p₂ u₂ t‖ ≤ 2 * L_f * ‖z₁ - z₂‖ :=
      (hf_lip t ht.1 p₁ p₂ u₁ u₂).trans
        ((mul_le_mul_of_nonneg_left (add_le_add hp_d hu_d) hL_f).trans_eq (by ring))
    have hsub_eq : F_ε t z₁ - F_ε t z₂ =
        WithLp.toLp 2 (f p₁ u₁ t - f p₂ u₂ t, ε⁻¹ • (g p₁ u₁ t - g p₂ u₂ t)) := by
      dsimp only [F_ε, p₁, u₁, p₂, u₂]
      rw [← WithLp.toLp_sub, Prod.mk_sub_mk, smul_sub]
    rw [hsub_eq]; have hsub :=
      withLp_pair_le (f p₁ u₁ t - f p₂ u₂ t) (ε⁻¹ • (g p₁ u₁ t - g p₂ u₂ t))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)] at hsub
    linarith only [hsub, hf_bd, mul_le_mul_of_nonneg_left hg_bd (inv_nonneg.mpr hε.le)]
  have hF_growth : ∃ a b : ℝ → ℝ, ContinuousOn a (Ici t₀) ∧ ContinuousOn b (Ici t₀) ∧
      (∀ t ∈ Ici t₀, 0 ≤ a t ∧ 0 ≤ b t) ∧ ∀ t ∈ Ici t₀, ∀ z : Z, ‖F_ε t z‖ ≤ a t * ‖z‖ + b t := by
    refine ⟨fun _ ↦ 2 * L_f + ε⁻¹ * L_gu * (1 + L_hp),
      fun t ↦ (L_f + ε⁻¹ * L_gu) * (B_ht * (t - t₀) + ‖h 0 t₀‖), continuousOn_const,
      (continuous_const.mul ((continuous_const.mul (continuous_id.sub continuous_const)).add
        continuous_const)).continuousOn, fun t ht ↦ ⟨by positivity, mul_nonneg (by positivity)
        (add_nonneg (mul_nonneg hB_ht (sub_nonneg.mpr ht)) (norm_nonneg _))⟩, fun t ht z ↦ ?_⟩
    let p := (WithLp.ofLp z).1; let u := (WithLp.ofLp z).2
    have hh0 : ‖h 0 t‖ ≤ B_ht * (t - t₀) + ‖h 0 t₀‖ := by simpa using hh_bd t ht 0
    have hf_z : ‖f p u t‖ ≤ 2 * L_f * ‖z‖ + L_f * (B_ht * (t - t₀) + ‖h 0 t₀‖) := by
      have h1 := hf_lip t ht p 0 u (h 0 t); rw [hf_eq t ht, sub_zero, sub_zero] at h1
      have h2 : ‖p‖ + ‖u - h 0 t‖ ≤ 2 * ‖z‖ + (B_ht * (t - t₀) + ‖h 0 t₀‖) := by
        linarith only [withLp_fst_le z, withLp_snd_le z, norm_sub_le u (h 0 t), hh0]
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 hL_f).trans_eq (by ring))
    have h1 := hg_lip_u t ht p u (h p t); rw [hg_root, sub_zero] at h1
    have hhp := (hh_bd t ht p).trans (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (withLp_fst_le z) hL_hp) le_rfl) le_rfl)
    have h2 : ‖u - h p t‖ ≤ (1 + L_hp) * ‖z‖ + (B_ht * (t - t₀) + ‖h 0 t₀‖) := by
      linarith only [norm_sub_le u (h p t), withLp_snd_le z, hhp]
    have hg_z : ‖g p u t‖ ≤ L_gu * (1 + L_hp) * ‖z‖ + L_gu * (B_ht * (t - t₀) + ‖h 0 t₀‖) :=
      h1.trans ((mul_le_mul_of_nonneg_left h2 hL_gu).trans_eq (by ring))
    have hsub := withLp_pair_le (f p u t) (ε⁻¹ • g p u t)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)] at hsub
    have hz_eq : F_ε t z = WithLp.toLp 2 (f p u t, ε⁻¹ • g p u t) := rfl
    rw [hz_eq]; linarith only [hsub, hf_z, mul_le_mul_of_nonneg_left hg_z (inv_nonneg.mpr hε.le)]
  rcases hF_growth with ⟨a, b, ha_cont, hb_cont, hab_nn, hgrowth⟩
  obtain ⟨z, hz_c, hz0, hz_d, hz_uniq⟩ := shiftedODE_of_Ici0
    (existsUnique_isGlobalODESolutionIci_of_locallyLipschitz (f := fun s z ↦ F_ε (t₀ + s) z)
      (fun z ↦ (e.symm.continuous.comp_continuousOn ((hf_cont _ _).prodMk
        ((hg_cont _ _).const_smul ε⁻¹))).comp (continuous_const.add continuous_id).continuousOn hm0)
      (fun T hT R hR ↦ by obtain ⟨L, hL_nn, hL_bd⟩ := hF_lip T hT R hR
                          exact ⟨L, hL_nn, fun s hs ↦ hL_bd (t₀ +
                            s) ⟨hm0 hs.1, add_le_add_right hs.2 t₀⟩⟩)
      ⟨fun s ↦ a (t₀ + s), fun s ↦ b (t₀ + s),
        ha_cont.comp (continuous_const.add continuous_id).continuousOn hm0,
        hb_cont.comp (continuous_const.add continuous_id).continuousOn hm0,
        fun s hs ↦ hab_nn (t₀ + s) (hm0 hs), fun s hs z ↦ hgrowth (t₀ + s) (hm0 hs) z⟩
      (WithLp.toLp 2 (p₀, u₀)))
  let p : ℝ → E := fun t ↦ (WithLp.ofLp (z t)).1; let u : ℝ → F := fun t ↦ (WithLp.ofLp (z t)).2
  have hz_prod := e.continuous.comp_continuousOn hz_c
  have hz0_eq : (p t₀, u t₀) = (p₀, u₀) := congrArg WithLp.ofLp hz0
  refine ⟨p, u, continuous_fst.comp_continuousOn hz_prod, continuous_snd.comp_continuousOn hz_prod,
    congrArg Prod.fst hz0_eq, congrArg Prod.snd hz0_eq,
    fun t ht ↦ (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t
      (e.hasFDerivAt.comp_hasDerivWithinAt t (hz_d t ht)),
    fun t ht ↦ (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt t
      (e.hasFDerivAt.comp_hasDerivWithinAt t (hz_d t ht)),
    fun p' u' hp'_c hu'_c hp'0 hu'0 hp'_d hu'_d ↦ ?_⟩
  have hw_eq := hz_uniq (fun t ↦ WithLp.toLp 2 (p' t, u' t))
    (e.symm.continuous.comp_continuousOn (hp'_c.prodMk hu'_c)) (by simp [hp'0, hu'0])
    fun t ht ↦ e.symm.hasFDerivAt.comp_hasDerivWithinAt t ((hp'_d t ht).prodMk (hu'_d t ht))
  exact ⟨fun t ht ↦ congrArg (fun v ↦ (WithLp.ofLp v).1) (hw_eq ht),
    fun t ht ↦ congrArg (fun v ↦ (WithLp.ofLp v).2) (hw_eq ht)⟩

private lemma tikhonov_coupled_apriori_bound {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F → ℝ → E} {g : E → F → ℝ → F} {h : E → ℝ → F}
    {c_slow c_fast L_f L_hp B_ht : ℝ} (hc_slow : 0 < c_slow) (hc_fast : 0 < c_fast)
    (hL_f : 0 ≤ L_f) (hL_hp : 0 ≤ L_hp) (hB_ht : 0 ≤ B_ht)
    (hg_root : ∀ p t, g p (h p t) t = 0) (hf_eq : ∀ t ∈ Ici (0 : ℝ), f 0 (h 0 t) t = 0)
    (hf_lip : ∀ t ∈ Ici (0 : ℝ), ∀ p₁ p₂ u₁ u₂,
      ‖f p₁ u₁ t - f p₂ u₂ t‖ ≤ L_f * (‖p₁ - p₂‖ + ‖u₁ - u₂‖))
    (hslow : ∀ t ∈ Ici (0 : ℝ), ∀ p₁ p₂,
      ⟪f p₁ (h p₁ t) t - f p₂ (h p₂ t) t, p₁ - p₂⟫ ≤ -(c_slow * ‖p₁ - p₂‖ ^ 2))
    (hfast : ∀ p t, t ∈ Ici (0 : ℝ) → ∀ u₁ u₂,
      ⟪g p u₁ t - g p u₂ t, u₁ - u₂⟫ ≤ -(c_fast * ‖u₁ - u₂‖ ^ 2))
    (hh_lip_p : ∀ t p₁ p₂, ‖h p₁ t - h p₂ t‖ ≤ L_hp * ‖p₁ - p₂‖)
    (hh_fderiv : ∀ p t, ∃ (hp : E →L[ℝ] F) (ht : F),
      HasFDerivAt (fun q : E × ℝ ↦ h q.1 q.2)
        (hp.coprod (ContinuousLinearMap.toSpanSingleton ℝ ht)) (p, t) ∧
        ‖hp‖ ≤ L_hp ∧ ‖ht‖ ≤ B_ht) :
    ∃ ε_star₀ > (0 : ℝ), ∀ t₀ ≥ (0 : ℝ), ∀ (p₀ : E) (u₀ : F) (p_bar : ℝ → E),
      p_bar t₀ = p₀ →
      (∀ t ∈ Ici t₀, HasDerivWithinAt p_bar (f (p_bar t) (h (p_bar t) t) t) (Ici t₀) t) →
      (∀ t ≥ t₀, ‖p_bar t‖ ≤ ‖p₀‖) →
      ∃ M_p ≥ (0 : ℝ), ∃ B_hdot ≥ (0 : ℝ),
        ∀ ε ∈ Ioo (0 : ℝ) ε_star₀, ∀ (p : ℝ → E) (u : ℝ → F), p t₀ = p₀ → u t₀ = u₀ →
          (∀ t ∈ Ici t₀, HasDerivWithinAt p (f (p t) (u t) t) (Ici t₀) t) →
          (∀ t ∈ Ici t₀, HasDerivWithinAt u (ε⁻¹ • g (p t) (u t) t) (Ici t₀) t) →
          (∀ t ∈ Ici t₀, ‖p t - p₀‖ ≤ M_p * (t - t₀)) ∧
          (∃ dh : ℝ → F, ∀ t ∈ Ici t₀, HasDerivWithinAt (fun s ↦ h (p s) s) (dh t) (Ici t₀) t ∧
            ‖dh t‖ ≤ L_hp * ‖u t - h (p t) t‖ + B_hdot) := by
  let L_h1 := L_hp * L_f; let L_h2 := L_hp * L_f * (1 + L_hp)
  let η := c_slow / (2 * (L_h2 + 1)); have hη : 0 < η := by positivity
  let ε_star₀ := c_fast / (L_h1 + c_slow / 2 + L_f / η + 1)
  refine ⟨ε_star₀, by positivity, fun t₀ ht₀ p₀ u₀ p_bar hpbar0 hpbar_d hpbar_norm ↦ ?_⟩
  have hsub : Ici t₀ ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr ht₀
  let ψ₀ := ‖u₀ - h p₀ t₀‖; have hψ₀ : 0 ≤ ψ₀ := norm_nonneg _
  let B₀ := L_h2 * ‖p₀‖ + B_ht; have hB₀ : 0 ≤ B₀ := by positivity
  let M_ψ := ψ₀ + 2 * B₀ / c_slow; have hM_ψ : 0 ≤ M_ψ := by positivity
  let M_φ := η * M_ψ; have hM_φ : 0 ≤ M_φ := by positivity
  let M_p := L_f * M_ψ + L_f * (1 + L_hp) * M_φ + L_f * (1 + L_hp) * ‖p₀‖
  let B_hdot := L_hp * M_p + B_ht
  refine ⟨M_p, by positivity, B_hdot, by positivity,
    fun ε hε p u hp0 hu0 hp_d hu_d ↦ ?_⟩
  choose hp_fn ht_fn hfd_fn hhp_fn hht_fn using hh_fderiv
  let dh : ℝ → F := fun t ↦ hp_fn (p t) t (f (p t) (u t) t) + ht_fn (p t) t
  have hdh_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt (fun τ ↦ h (p τ) τ) (dh t) (Ici t₀) t :=
    fun t ht ↦ by
      have hpair : HasDerivWithinAt (fun τ ↦ (p τ, τ)) (f (p t) (u t) t, (1 : ℝ)) (Ici t₀) t :=
        (hp_d t ht).prodMk (hasDerivWithinAt_id t (Ici t₀))
      have hcomp := (hfd_fn (p t) t).comp_hasDerivWithinAt (f := fun τ ↦ (p τ, τ)) t hpair
      rwa [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul] at hcomp
  have hdh_norm : ∀ t : ℝ, ‖dh t‖ ≤ L_hp * ‖f (p t) (u t) t‖ + B_ht := fun t ↦
    (norm_add_le _ _).trans (add_le_add (((hp_fn (p t) t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hhp_fn (p t) t) (norm_nonneg _))) (hht_fn (p t) t))
  let p_s : ℝ → E := fun s ↦ p (t₀ + s); let p_bar_s : ℝ → E := fun s ↦ p_bar (t₀ + s)
  let u_s : ℝ → F := fun s ↦ u (t₀ + s); let dh_s : ℝ → F := fun s ↦ dh (t₀ + s)
  let w₁ : ℝ → E := fun τ ↦ p_s τ - p_bar_s τ; let w₂ : ℝ → F := fun τ ↦ u_s τ - h (p_s τ) (t₀ + τ)
  let φ : ℝ → ℝ := fun τ ↦ ‖w₁ τ‖; let ψ : ℝ → ℝ := fun τ ↦ ‖w₂ τ‖
  let V : ℝ → ℝ := fun τ ↦ φ τ + η * ψ τ
  have hm0 : MapsTo (fun s : ℝ ↦ t₀ + s) (Ici 0) (Ici t₀) := fun _ hs ↦ le_add_of_nonneg_right hs
  have hp_sd := shift_deriv hp_d; have hpbar_sd := shift_deriv hpbar_d
  have hu_sd := shift_deriv hu_d; have hhp_sd := shift_deriv hdh_deriv
  have hf_s_bd : ∀ s ∈ Ici (0 : ℝ), ‖f (p_s s) (u_s s) (t₀ + s)‖ ≤
      L_f * ψ s + L_f * (1 + L_hp) * φ s + L_f * (1 + L_hp) * ‖p₀‖ := fun s hs ↦ by
    let t := t₀ + s; have ht : t ∈ Ici t₀ := hm0 hs
    have hrew : f (p_s s) (u_s s) t = (f (p_s s) (u_s s) t - f (p_s s) (h (p_s s) t) t) +
        (f (p_s s) (h (p_s s) t) t - f 0 (h 0 t) t) := by rw [hf_eq t (hsub ht)]; abel
    have h1 : ‖f (p_s s) (u_s s) t - f (p_s s) (h (p_s s) t) t‖ ≤ L_f * ψ s := by
      have h' := hf_lip t (hsub ht) (p_s s) (p_s s) (u_s s) (h (p_s s) t)
      simpa [ψ, w₂, sub_self, norm_zero, zero_add] using h'
    have h2 : ‖f (p_s s) (h (p_s s) t) t - f 0 (h 0 t) t‖ ≤ L_f * (1 + L_hp) * ‖p_s s‖ := by
      have hlip := hf_lip t (hsub ht) (p_s s) 0 (h (p_s s) t) (h 0 t)
      have hh := hh_lip_p t (p_s s) 0; rw [sub_zero] at hlip hh
      exact hlip.trans ((mul_le_mul_of_nonneg_left (by linarith only [hh] :
        ‖p_s s‖ + ‖h (p_s s) t - h 0 t‖ ≤ (1 + L_hp) * ‖p_s s‖) hL_f).trans_eq (by ring))
    have hp_norm : ‖p_s s‖ ≤ φ s + ‖p₀‖ := by
      have htri := (norm_add_le (p_s s - p_bar_s s) (p_bar_s s)).trans
        (add_le_add le_rfl (hpbar_norm t ht))
      rw [sub_add_cancel] at htri; exact htri
    linarith only [(hrew ▸ norm_add_le _ _).trans (add_le_add h1 h2),
      mul_le_mul_of_nonneg_left hp_norm (by positivity : 0 ≤ L_f * (1 + L_hp))]
  have hdh_s_bd : ∀ s ∈ Ici (0 : ℝ), ‖dh_s s‖ ≤ L_h1 * ψ s + L_h2 * φ s + B₀ := fun s hs ↦
    (hdh_norm (t₀ + s)).trans ((add_le_add (mul_le_mul_of_nonneg_left (hf_s_bd s hs) hL_hp)
      le_rfl).trans_eq (by dsimp [dh_s, L_h1, L_h2, B₀]; ring))
  have hV_dini : ∀ s ∈ Ici (0 : ℝ),
      upperRightDini V s ≤ ((-(c_slow / 2) * V s + η * B₀ : ℝ) : EReal) := fun s hs ↦ by
    let t := t₀ + s; have ht : t ∈ Ici t₀ := hm0 hs
    let w₁' : E := f (p_s s) (u_s s) t - f (p_bar_s s) (h (p_bar_s s) t) t
    let w₂' : F := ε⁻¹ • g (p_s s) (u_s s) t - dh_s s
    have hw₁_sd := (hp_sd s hs).sub (hpbar_sd s hs)
    have hw₂_sd := (hu_sd s hs).sub (hhp_sd s hs)
    have hnt1 : NormedSpace.normTangentPos (w₁ s) w₁' ≤ -c_slow * φ s + L_f * ψ s := by
      refine normTangentPos_le_of_inner (fun h0 ↦ ?_) (fun _ ↦ ?_)
      · have heq : p_s s = p_bar_s s := sub_eq_zero.mp h0
        rw [show φ s = 0 by simp [φ, h0], mul_zero, zero_add]
        have h' := hf_lip t (hsub ht) (p_bar_s s) (p_bar_s s) (u_s s) (h (p_bar_s s) t)
        simpa [w₁', heq, ψ, w₂, sub_self, norm_zero, zero_add] using h'
      · have h1 := hslow t (hsub ht) (p_s s) (p_bar_s s); rw [real_inner_comm] at h1
        have hlip_u : ‖f (p_s s) (u_s s) t - f (p_s s) (h (p_s s) t) t‖ ≤ L_f * ψ s := by
          have h' := hf_lip t (hsub ht) (p_s s) (p_s s) (u_s s) (h (p_s s) t)
          simpa [ψ, w₂, sub_self, norm_zero, zero_add] using h'
        have h2 : ⟪w₁ s, f (p_s s) (u_s s) t - f (p_s s) (h (p_s s) t) t⟫ ≤ (L_f * ψ s) * φ s :=
          (real_inner_le_norm (w₁ s) _).trans
            ((mul_le_mul_of_nonneg_left hlip_u (norm_nonneg (w₁ s))).trans_eq (by dsimp [φ]; ring))
        rw [show w₁' = (f (p_s s) (h (p_s s) t) t - f (p_bar_s s) (h (p_bar_s s) t) t) +
          (f (p_s s) (u_s s) t - f (p_s s) (h (p_s s) t) t) by dsimp [w₁']; abel, inner_add_right]
        have h3 : -(c_slow * φ s ^ 2) + (L_f * ψ s) * φ s = (-c_slow * φ s + L_f * ψ s) * φ s := by
          dsimp [φ]; ring
        dsimp [φ, w₁] at h1 h3; linarith only [h1, h2, h3]
    let rate_d : ℝ := c_fast / ε - L_h1
    have hnt2 : NormedSpace.normTangentPos (w₂ s) w₂' ≤ -rate_d * ψ s + L_h2 * φ s + B₀ := by
      have hdh_bd := hdh_s_bd s hs
      refine normTangentPos_le_of_inner (fun h0 ↦ ?_) (fun _ ↦ ?_)
      · have heq : u_s s = h (p_s s) t := sub_eq_zero.mp h0
        have hdh0 : ‖dh_s s‖ ≤ L_h2 * φ s + B₀ := by simpa [t, ψ, w₂, h0] using hdh_bd
        rw [show ψ s = 0 by simp [ψ, h0], mul_zero, zero_add]; simpa [w₂', heq, hg_root] using hdh0
      · have hfast_s := hfast (p_s s) t (hsub ht) (u_s s) (h (p_s s) t)
        rw [hg_root, sub_zero, real_inner_comm] at hfast_s
        have hmul_fast := mul_le_mul_of_nonneg_left hfast_s (inv_nonneg.mpr hε.1.le)
        rw [show ε⁻¹ * -(c_fast * ‖u_s s - h (p_s s) t‖ ^ 2) = -(c_fast / ε) * ψ s ^ 2 by
          dsimp [ψ, w₂, t]; field_simp [hε.1.ne']] at hmul_fast
        have hcs : -⟪w₂ s, dh_s s⟫ ≤ ‖dh_s s‖ * ψ s := by
          simpa [ψ, inner_neg_right, norm_neg, real_inner_comm] using
            real_inner_le_norm (dh_s s) (-(w₂ s))
        have hmul_dh := mul_le_mul_of_nonneg_right hdh_bd (norm_nonneg (w₂ s))
        have hring : -(c_fast / ε) * ψ s ^ 2 + (L_h1 * ψ s + L_h2 * φ s + B₀) * ψ s =
            (-rate_d * ψ s + L_h2 * φ s + B₀) * ψ s := by dsimp [rate_d]; ring
        rw [show w₂' = ε⁻¹ • g (p_s s) (u_s s) t - dh_s s by rfl, inner_sub_right, inner_smul_right]
        dsimp [ψ, w₂, t] at hmul_fast hcs hmul_dh hring ⊢; linarith only [hmul_fast, hcs, hmul_dh,
          hring]
    have hsub : Ioi s ⊆ Ici s \ {s} := fun _ (hτ : s < _) ↦ ⟨hτ.le, ne_of_gt hτ⟩
    have ht1 := (hasDerivWithinAt_iff_tendsto_slope.mp
      (ODE.hasDerivWithinAt_norm (hw₁_sd.mono (Ici_subset_Ici.mpr hs)))).mono_left
      (nhdsWithin_mono s hsub)
    have ht2 := (hasDerivWithinAt_iff_tendsto_slope.mp
      (ODE.hasDerivWithinAt_norm (hw₂_sd.mono (Ici_subset_Ici.mpr hs)))).mono_left
      (nhdsWithin_mono s hsub)
    have hslope_eq : slope V s = fun x ↦ slope φ s x + η * slope ψ s x := by
      ext x; simp only [V, slope_def_field]; ring
    have htV : Tendsto (slope V s) (𝓝[>] s)
        (𝓝 (NormedSpace.normTangentPos (w₁ s) w₁' +
          η * NormedSpace.normTangentPos (w₂ s) w₂')) := by
      rw [hslope_eq]; exact ht1.add (ht2.const_mul η)
    refine (EReal.tendsto_coe.mpr htV).limsup_eq.le.trans (EReal.coe_le_coe_iff.mpr ?_)
    have hcomb : NormedSpace.normTangentPos (w₁ s) w₁' + η * NormedSpace.normTangentPos (w₂ s) w₂' ≤
        (-c_slow + η * L_h2) * φ s + (L_f - η * rate_d) * ψ s + η * B₀ := by
      linarith only [hnt1, mul_le_mul_of_nonneg_left hnt2 hη.le]
    have hphi_coeff : -c_slow + η * L_h2 ≤ -(c_slow / 2) := by
      have hdiv : L_h2 / (L_h2 + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith only : L_h2 ≤ L_h2 + 1) (by positivity)
      have hmul1 := mul_le_mul_of_nonneg_left hdiv (half_pos hc_slow).le
      have hden : L_h2 + 1 ≠ 0 := by positivity
      have heq : η * L_h2 = (c_slow / 2) * (L_h2 / (L_h2 + 1)) := by
        dsimp [η] at hden ⊢; field_simp [hden]
      rw [mul_one, ← heq] at hmul1; linarith only [hmul1]
    have hpsi_coeff : L_f - η * rate_d ≤ -(c_slow / 2) * η := by
      have hden_pos : 0 < L_h1 + c_slow / 2 + L_f / η + 1 := by positivity
      have hlt1 : L_h1 + c_slow / 2 + L_f / η + 1 < c_fast / ε := by
        rw [lt_div_iff₀ hε.1]; have := (lt_div_iff₀ hden_pos).mp hε.2; linarith only [this]
      have hcancel : η * (L_h1 + c_slow / 2 + L_f / η + 1) =
          η * L_h1 + η * (c_slow / 2) + L_f + η := by field_simp [hη.ne']
      dsimp [rate_d]; linarith only [mul_lt_mul_of_pos_left hlt1 hη, hcancel, hη]
    have h1_le := mul_le_mul_of_nonneg_right hphi_coeff (norm_nonneg (w₁ s))
    have h2_le := mul_le_mul_of_nonneg_right hpsi_coeff (norm_nonneg (w₂ s))
    dsimp [V]; linarith only [hcomb, h1_le, h2_le]
  have hV_cont : ContinuousOn V (Ici 0) :=
    ((ContinuousOn.sub (fun s hs ↦ (hp_sd s hs).continuousWithinAt)
      (fun s hs ↦ (hpbar_sd s hs).continuousWithinAt)).norm).add (continuousOn_const.mul
      (ContinuousOn.sub (fun s hs ↦ (hu_sd s hs).continuousWithinAt)
        (fun s hs ↦ (hhp_sd s hs).continuousWithinAt)).norm)
  have hV_bd : ∀ s ≥ (0 : ℝ), V s ≤ η * M_ψ := fun s hs ↦ by
    have h1 := (ODE.le_exp_add_exp_of_upperRightDini_le (lam := 0) (d := c_slow / 2)
      (A := η * B₀) (half_pos hc_slow) hV_cont (fun τ hτ ↦ by simpa using hV_dini τ hτ) hs :
      V s ≤ V 0 * exp (-(c_slow / 2) * s) +
        ((η * B₀) / (c_slow / 2 - 0)) * (exp (-0 * s) - exp (-(c_slow / 2) * s)))
    rw [sub_zero, neg_zero, zero_mul, Real.exp_zero] at h1
    have hV0_nn : 0 ≤ V 0 := add_nonneg (norm_nonneg _) (mul_nonneg hη.le (norm_nonneg _))
    have hterm1 := mul_le_of_le_one_right hV0_nn
      (Real.exp_le_one_iff.mpr (by nlinarith only [half_pos hc_slow, hs] : -(c_slow / 2) * s ≤ 0))
    have hterm2 := mul_le_of_le_one_right (by positivity : 0 ≤ (η * B₀) / (c_slow / 2))
      (by linarith only [Real.exp_pos (-(c_slow / 2) * s)] : 1 - exp (-(c_slow / 2) * s) ≤ 1)
    have hV0_eq : V 0 = η * ψ₀ := by
      simp [V, φ, ψ, w₁, w₂, p_s, p_bar_s, u_s, hp0, hpbar0, hu0, ψ₀]
    have hrhs_eq : η * ψ₀ + (η * B₀) / (c_slow / 2) = η * M_ψ := by
      dsimp [M_ψ]; field_simp [hc_slow.ne']
    linarith only [h1, hterm1, hterm2, hV0_eq, hrhs_eq]
  have hφ_bd : ∀ s ≥ (0 : ℝ), φ s ≤ M_φ := fun s hs ↦
    (le_add_of_nonneg_right (mul_nonneg hη.le (norm_nonneg _))).trans (hV_bd s hs)
  have hψ_bd : ∀ s ≥ (0 : ℝ), ψ s ≤ M_ψ := fun s hs ↦
    le_of_mul_le_mul_left ((le_add_of_nonneg_left (norm_nonneg _)).trans (hV_bd s hs)) hη
  have hf_t_bd : ∀ t ∈ Ici t₀, ‖f (p t) (u t) t‖ ≤ M_p := fun t ht ↦ by
    let s := t - t₀; have hs : 0 ≤ s := sub_nonneg.mpr ht
    have h1 : ‖f (p t) (u t) t‖ ≤ L_f * ψ s + L_f * (1 + L_hp) * φ s + L_f * (1 + L_hp) * ‖p₀‖ :=
      by simpa [p_s, u_s, show t₀ + s = t by dsimp [s]; ring] using hf_s_bd s hs
    have hm1 := mul_le_mul_of_nonneg_left (hψ_bd s hs) hL_f
    have hm2 := mul_le_mul_of_nonneg_left (hφ_bd s hs) (by positivity : 0 ≤ L_f * (1 + L_hp))
    dsimp [M_p]; linarith only [h1, hm1, hm2]
  have hp_grow : ∀ t ∈ Ici t₀, ‖p t - p₀‖ ≤ M_p * (t - t₀) := fun t ht ↦ by
    have hmvt := (convex_Ici t₀).norm_image_sub_le_of_norm_hasDerivWithin_le hp_d hf_t_bd
      self_mem_Ici ht
    rwa [hp0, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)] at hmvt
  have hdh_fin : ∀ t ∈ Ici t₀, ‖dh t‖ ≤ L_hp * ‖u t - h (p t) t‖ + B_hdot := fun t ht ↦ by
    have h1 := (hdh_norm t).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hf_t_bd t ht) hL_hp) le_rfl)
    dsimp [B_hdot]; linarith only [h1, mul_nonneg hL_hp (norm_nonneg (u t - h (p t) t))]
  exact ⟨hp_grow, dh, fun t ht ↦ ⟨hdh_deriv t ht, hdh_fin t ht⟩⟩

/-- Trajectory-free quantitative Tikhonov singular perturbation theorem (`th:Tikhonov`,
`arxiv.tex` L345–370): under global Lipschitz, uniform one-sided coercivity (`hslow`, `hfast`),
fast-variation (`hg_var`), and `C¹`-bound (`hh_fderiv`) hypotheses on `Ici 0`, proves global
existence and uniqueness on `Ici t₀` for the reduced slow solution `p_bar`, the boundary-layer
solution `y_hat` on `Ici 0`, and the coupled two-timescale solution `(p, u)` on `Ici t₀` for
all `t₀ ≥ 0`, `p₀`, `u₀`, and `0 < ε < ε_star` (with `ε_star` independent of `t₀, p₀, u₀`),
together with all three uniform `O(ε)` approximation bounds (strengthening the trajectory-
conditional lemma `tikhonov_singularPerturbation`). -/
theorem tikhonov_singularPerturbation_existsUnique
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : E → F → ℝ → E} {g : E → F → ℝ → F} {h : E → ℝ → F}
    {c_slow c_fast L_f L_gu L_hp B_ht L_gp : ℝ} (hc_slow : 0 < c_slow) (hc_fast : 0 < c_fast)
    (hL_f : 0 ≤ L_f) (hL_gu : 0 ≤ L_gu) (hL_hp : 0 ≤ L_hp) (hB_ht : 0 ≤ B_ht) (hL_gp : 0 ≤ L_gp)
    (hg_root : ∀ p t, g p (h p t) t = 0) (hf_eq : ∀ t ∈ Ici (0 : ℝ), f 0 (h 0 t) t = 0)
    (hf_cont : ∀ p u, ContinuousOn (fun t ↦ f p u t) (Ici 0))
    (hf_lip : ∀ t ∈ Ici (0 : ℝ), ∀ p₁ p₂ u₁ u₂,
      ‖f p₁ u₁ t - f p₂ u₂ t‖ ≤ L_f * (‖p₁ - p₂‖ + ‖u₁ - u₂‖))
    (hslow : ∀ t ∈ Ici (0 : ℝ), ∀ p₁ p₂,
      ⟪f p₁ (h p₁ t) t - f p₂ (h p₂ t) t, p₁ - p₂⟫ ≤ -(c_slow * ‖p₁ - p₂‖ ^ 2))
    (hg_cont : ∀ p u, ContinuousOn (fun t ↦ g p u t) (Ici 0))
    (hg_lip_u : ∀ t ∈ Ici (0 : ℝ), ∀ p u₁ u₂, ‖g p u₁ t - g p u₂ t‖ ≤ L_gu * ‖u₁ - u₂‖)
    (hfast : ∀ p t, t ∈ Ici (0 : ℝ) → ∀ u₁ u₂,
      ⟪g p u₁ t - g p u₂ t, u₁ - u₂⟫ ≤ -(c_fast * ‖u₁ - u₂‖ ^ 2))
    (hg_var : ∀ p₁ p₂ t₁ t₂ y,
      ‖g p₁ (y + h p₁ t₁) t₁ - g p₂ (y + h p₂ t₂) t₂‖ ≤ L_gp * (‖p₁ - p₂‖ + |t₁ - t₂|) * ‖y‖)
    (hh_fderiv : ∀ p t, ∃ (hp : E →L[ℝ] F) (ht : F),
      HasFDerivAt (fun q : E × ℝ ↦ h q.1 q.2)
        (hp.coprod (ContinuousLinearMap.toSpanSingleton ℝ ht)) (p, t) ∧
        ‖hp‖ ≤ L_hp ∧ ‖ht‖ ≤ B_ht) :
    ∃ ε_star > (0 : ℝ), ∀ t₀ ≥ (0 : ℝ), ∀ (p₀ : E) (u₀ : F),
      ∃ p_bar : ℝ → E, ContinuousOn p_bar (Ici t₀) ∧ p_bar t₀ = p₀ ∧
        (∀ t ∈ Ici t₀, HasDerivWithinAt p_bar (f (p_bar t) (h (p_bar t) t) t) (Ici t₀) t) ∧
        (∀ p_bar' : ℝ → E, ContinuousOn p_bar' (Ici t₀) → p_bar' t₀ = p₀ →
          (∀ t ∈ Ici t₀, HasDerivWithinAt p_bar' (f (p_bar' t) (h (p_bar' t) t) t) (Ici t₀) t) →
          EqOn p_bar' p_bar (Ici t₀)) ∧
      ∃ y_hat : ℝ → F, ContinuousOn y_hat (Ici 0) ∧ y_hat 0 = u₀ - h p₀ t₀ ∧
        (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt y_hat (g p₀ (y_hat η + h p₀ t₀) t₀) (Ici 0) η) ∧
        (∀ y_hat' : ℝ → F, ContinuousOn y_hat' (Ici 0) → y_hat' 0 = u₀ - h p₀ t₀ →
          (∀ η ∈ Ici (0 : ℝ), HasDerivWithinAt y_hat' (g p₀ (y_hat' η + h p₀ t₀) t₀) (Ici 0) η) →
          EqOn y_hat' y_hat (Ici 0)) ∧
      ∃ C_p ≥ (0 : ℝ), ∃ C_y ≥ (0 : ℝ), ∃ C_u ≥ (0 : ℝ),
        ∀ ε ∈ Ioo (0 : ℝ) ε_star, ∃ (p : ℝ → E) (u : ℝ → F),
          ContinuousOn p (Ici t₀) ∧ ContinuousOn u (Ici t₀) ∧ p t₀ = p₀ ∧ u t₀ = u₀ ∧
          (∀ t ∈ Ici t₀, HasDerivWithinAt p (f (p t) (u t) t) (Ici t₀) t) ∧
          (∀ t ∈ Ici t₀, HasDerivWithinAt u (ε⁻¹ • g (p t) (u t) t) (Ici t₀) t) ∧
          (∀ (p' : ℝ → E) (u' : ℝ → F), ContinuousOn p' (Ici t₀) → ContinuousOn u' (Ici t₀) →
            p' t₀ = p₀ → u' t₀ = u₀ →
            (∀ t ∈ Ici t₀, HasDerivWithinAt p' (f (p' t) (u' t) t) (Ici t₀) t) →
            (∀ t ∈ Ici t₀, HasDerivWithinAt u' (ε⁻¹ • g (p' t) (u' t) t) (Ici t₀) t) →
            EqOn p' p (Ici t₀) ∧ EqOn u' u (Ici t₀)) ∧
          (∀ t ≥ t₀, ‖p t - p_bar t‖ ≤ C_p * ε) ∧
          (∀ t ≥ t₀, ‖u t - h (p_bar t) t - y_hat ((t - t₀) / ε)‖ ≤ C_y * ε) ∧
          (∀ t_b > t₀, ∀ t ≥ t_b, ‖u t - h (p_bar t) t‖ ≤
            ((2 * ‖u₀ - h p₀ t₀‖) / (c_fast * (t_b - t₀)) + C_u + L_hp * C_p) * ε) := by
  obtain ⟨hh_cont, hh_lip_p, hh_lip_t⟩ := h_lipschitz_of_fderiv hB_ht hh_fderiv
  obtain ⟨ε_star₀, hε_star₀, hapriori_all⟩ :=
    tikhonov_coupled_apriori_bound hc_slow hc_fast hL_f hL_hp hB_ht hg_root hf_eq hf_lip hslow
      hfast hh_lip_p hh_fderiv
  obtain ⟨ε_star₁, hε_star₁, htikh_all⟩ :=
    tikhonov_singularPerturbation hc_slow hc_fast hL_f hL_hp hL_gp hg_root hf_lip
      hslow hfast hg_var (fun t _ p₁ p₂ ↦ hh_lip_p t p₁ p₂)
  refine ⟨min ε_star₀ ε_star₁, lt_min hε_star₀ hε_star₁, fun t₀ ht₀ p₀ u₀ ↦ ?_⟩
  have hsub : Ici t₀ ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr ht₀
  obtain ⟨p_bar, hpbar_c, hpbar0, hpbar_d, hpbar_uniq, hpbar_norm⟩ :=
    pbar_existsUnique_and_norm_le hc_slow hL_f (fun t ht ↦ hf_eq t (hsub ht))
      (fun p u ↦ (hf_cont p u).mono hsub) (fun t ht ↦ hf_lip t (hsub ht))
      (fun t ht ↦ hslow t (hsub ht)) hh_cont hh_lip_p p₀
  obtain ⟨y_hat, hy_c, hy0, hy_d, hy_uniq⟩ :=
    yhat_existsUnique (fun t ht ↦ hg_lip_u t (hsub ht)) p₀ u₀
  obtain ⟨M_p, hM_p, B_hdot, hB_hdot, hapriori⟩ :=
    hapriori_all t₀ ht₀ p₀ u₀ p_bar hpbar0 hpbar_d hpbar_norm
  obtain ⟨C_p, hC_p, C_y, hC_y, C_u, hC_u, htikh⟩ := htikh_all hB_hdot hM_p t₀ ht₀ p₀ u₀
  refine ⟨p_bar, hpbar_c, hpbar0, hpbar_d, hpbar_uniq, y_hat, hy_c, hy0, hy_d, hy_uniq,
    C_p, hC_p, C_y, hC_y, C_u, hC_u, fun ε hε ↦ ?_⟩
  have hε₀ : ε ∈ Ioo (0 : ℝ) ε_star₀ := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hε₁ : ε ∈ Ioo (0 : ℝ) ε_star₁ := ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  obtain ⟨p, u, hp_c, hu_c, hp0, hu0, hp_d, hu_d, hpu_uniq⟩ :=
    tikhonov_coupled_sol_existsUnique hL_f hL_gu hL_hp hB_ht hL_gp hε.1 hg_root
      (fun t ht ↦ hf_eq t (hsub ht)) (fun p u ↦ (hf_cont p u).mono hsub)
      (fun t ht ↦ hf_lip t (hsub ht)) (fun p u ↦ (hg_cont p u).mono hsub)
      (fun t ht ↦ hg_lip_u t (hsub ht)) hg_var hh_lip_p hh_lip_t p₀ u₀
  obtain ⟨hp_grow, hdh⟩ := hapriori ε hε₀ p u hp0 hu0 hp_d hu_d
  obtain ⟨hbd_p, hbd_u, hbd_tb⟩ :=
    htikh ε hε₁ p p_bar u y_hat hp0 hu0 hp_d hu_d hpbar0 hpbar_d hy0 hy_d hp_grow hdh
  exact ⟨p, u, hp_c, hu_c, hp0, hu0, hp_d, hu_d, hpu_uniq, hbd_p, hbd_u, hbd_tb⟩

end TikhonovTheorem

end Papers.arxiv_2512_02163
