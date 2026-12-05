module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Towards
   Understanding Gradient Flow Dynamics of Homogeneous Neural Networks Beyond the Origin",
   arXiv:2502.15952 (v1), https://arxiv.org/abs/2502.15952. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15952.ConeMonotonicity
public import Papers.arxiv_2502_15952.FlowEstimates
public import Papers.arxiv_2502_15952.NCFRates

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cone Comparison and Norm Bounds for Two-Homogeneous Gradient Flows

Core cone-tube comparison theorem and global exponential norm growth bound for `gfSol` in
2-homogeneous neural networks near a $\Delta$-second-order positive KKT point `w_*`.

## Main declarations

* `gfSol_norm_le_of_two`: global exponential norm bound `‖gfSol w₀ t‖ ≤ ‖w₀‖ * exp(2 * μ * t)`
  for any 2-homogeneous network and `t ≥ 0`.
* `twoHomog_cone_comparison`: double-barrier cone invariance and exponential approximation tube
  against `‖a‖ * exp(2 * t * N(w_*)) • w_*` on `[0, T_cap]`.

## Source correspondence

* `sample.tex`:
  - Shared cone/tube comparison used across `\label{init_dl3_2hm}`, and
    `\label{init_align_2hm}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section TwoHomogCore

variable {d k n : ℕ}

/-- Global exponential norm bound `‖gfSol H x y ℓ w₀ t‖ ≤ ‖w₀‖ * exp(2 * μ * t)` for all
`t ≥ 0` in a 2-homogeneous network. -/
theorem gfSol_norm_le_of_two
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ μ ≥ (0 : ℝ), ∀ (w₀ : EuclideanSpace ℝ (Fin k)) {t : ℝ}, 0 ≤ t →
      ‖gfSol H x y ℓ w₀ t‖ ≤ ‖w₀‖ * Real.exp (2 * μ * t) := by
  obtain ⟨μ, hμ, hN_bdd⟩ := neuralCorrelation_abs_le_mul_rpow hH x y ℓ
  refine ⟨μ, hμ, fun w₀ {t} ht ↦ ?_⟩
  let z := gfSol H x y ℓ w₀
  have hmax : gfMaxTime H x y ℓ w₀ = ⊤ := gfMaxTime_eq_top_of_two hH hℓ x w₀
  have hloc := gfSol_isLocalForwardODESol hH hℓ x w₀ ht (hmax ▸ WithTop.coe_lt_top t)
  have hcont : ContinuousOn (fun s ↦ ‖z s‖ ^ 2) (Icc 0 t) := hloc.continuousOn.norm.pow 2
  have hd : ∀ s ∈ Ico 0 t, HasDerivWithinAt (fun s ↦ ‖z s‖ ^ 2)
      (2 * ⟪z s, -trainingLossGrad H x y ℓ (z s)⟫_ℝ) (Ici s) s := fun s hs ↦
    ODE.hasDerivWithinAt_norm_sq (hloc.hasDerivWithinAt_Ici hs)
  have hle_rhs : ∀ s ∈ Ico 0 t,
      2 * ⟪z s, -trainingLossGrad H x y ℓ (z s)⟫_ℝ ≤ -(-4 * μ) * ‖z s‖ ^ 2 := fun s _ ↦ by
    have hrad := inner_neg_trainingLossGrad_le hH hℓ x (z s)
    have hN : |neuralCorrelation H x y ℓ (z s)| ≤ μ * ‖z s‖ ^ 2 := by
      simpa only [Real.rpow_two] using hN_bdd (z s)
    linarith [(abs_le.mp hN).2]
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hcont hd hle_rhs ⟨ht, le_rfl⟩
  have hz0 : z 0 = w₀ := gfSol_zero H x y ℓ w₀
  rw [hz0, sub_zero] at hgron
  simp only [neg_mul, neg_neg] at hgron
  have hsq : ‖z t‖ ^ 2 ≤ (‖w₀‖ * Real.exp (2 * μ * t)) ^ 2 := by
    have hexp : Real.exp (4 * μ * t) = (Real.exp (2 * μ * t)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [mul_pow, ← hexp]
    exact hgron
  have hrhs_nn : 0 ≤ ‖w₀‖ * Real.exp (2 * μ * t) :=
    mul_nonneg (norm_nonneg w₀) (Real.exp_pos _).le
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg (z t)]

private lemma le_of_continuousOn_Ico {f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (h0 : f 0 ≤ g 0) (hico : ∀ s ∈ Ico 0 T, f s ≤ g s) :
    ∀ s ∈ Icc 0 T, f s ≤ g s := fun s hs ↦ by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · have hs0 : s = 0 := le_antisymm hs.2 hs.1
    simpa only [hs0] using h0
  · rcases eq_or_lt_of_le hs.2 with hst | hlt
    · rw [hst]
      have hmem_lt : Icc 0 T ∈ 𝓝[<] T :=
        mem_of_superset (Ico_mem_nhdsLT hT_pos) Ico_subset_Icc_self
      have hle_nhds : 𝓝[<] T ≤ 𝓝[Icc 0 T] T :=
        le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem_lt)
      exact le_of_tendsto_of_tendsto
        ((hf.continuousWithinAt ⟨hT_pos.le, le_rfl⟩).mono_left hle_nhds)
        ((hg.continuousWithinAt ⟨hT_pos.le, le_rfl⟩).mono_left hle_nhds)
        (mem_of_superset (Ico_mem_nhdsLT hT_pos) hico)
    · exact hico s ⟨hs.1, hlt⟩

/-- Double-barrier cone invariance and exponential tube estimate for 2-homogeneous gradient flow
trajectories `gfSol H x y ℓ a t` near a $\Delta$-second-order positive KKT point `wstar` over
`[0, T_cap]`. -/
theorem twoHomog_cone_comparison
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {γ : ℝ} (hγ : 0 < γ)
    (hN_cone : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      neuralCorrelation H x y ℓ u ≤ neuralCorrelation H x y ℓ wstar)
    (hinn_cone : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 2 * t₁ →
        ⟪∇ (neuralCorrelation H x y ℓ) (t₁ • u) -
            ∇ (neuralCorrelation H x y ℓ) (t₂ • wstar),
          t₁ • u - t₂ • wstar⟫_ℝ ≤
          2 * neuralCorrelation H x y ℓ wstar * ‖t₁ • u - t₂ • wstar‖ ^ 2)
    {β : ℝ} (hβ : 0 < β) (hβ_bd : ∀ w, ‖lossResidual H x y ℓ w‖ ≤ β * ‖w‖ ^ 3)
    {a : EuclideanSpace ℝ (Fin k)} (ha : a ≠ 0) {T_cap : ℝ} (hT : 0 ≤ T_cap)
    (hsmall : ‖‖a‖⁻¹ • a - wstar‖ +
        (β / (4 * neuralCorrelation H x y ℓ wstar)) * ‖a‖ ^ 2 *
          Real.exp (4 * T_cap * neuralCorrelation H x y ℓ wstar) <
      min (1 / 2 : ℝ) γ) :
    ∀ t ∈ Icc 0 T_cap,
      1 - γ < ⟪wstar, ‖gfSol H x y ℓ a t‖⁻¹ • gfSol H x y ℓ a t⟫_ℝ ∧
        ‖gfSol H x y ℓ a t‖ ≤ ‖a‖ * Real.exp (2 * t * neuralCorrelation H x y ℓ wstar) ∧
        (1 / 2 : ℝ) * Real.exp (2 * t * neuralCorrelation H x y ℓ wstar) ≤
          ‖a‖⁻¹ * ‖gfSol H x y ℓ a t‖ ∧
        ‖‖a‖⁻¹ • gfSol H x y ℓ a t -
            Real.exp (2 * t * neuralCorrelation H x y ℓ wstar) • wstar‖ ≤
          Real.exp (2 * t * neuralCorrelation H x y ℓ wstar) *
            (‖‖a‖⁻¹ • a - wstar‖ +
              (β / (4 * neuralCorrelation H x y ℓ wstar)) * ‖a‖ ^ 2 *
                Real.exp (4 * t * neuralCorrelation H x y ℓ wstar)) := by
  let N := neuralCorrelation H x y ℓ
  have hN_hom := neuralCorrelation_isPosHomog hH x y ℓ
  have hwstar : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
  let q := gfSol H x y ℓ a
  let q₀ : ℝ := ‖a‖
  have hq₀_pos : 0 < q₀ := norm_pos_iff.mpr ha
  let u₀ : EuclideanSpace ℝ (Fin k) := q₀⁻¹ • a
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp [u₀, q₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq₀_pos.le), inv_mul_cancel₀ hq₀_pos.ne']
  let z : ℝ → EuclideanSpace ℝ (Fin k) := fun t ↦ Real.exp (2 * t * N wstar) • wstar
  let e : ℝ → EuclideanSpace ℝ (Fin k) := fun t ↦ q₀⁻¹ • q t - z t
  have hmax : gfMaxTime H x y ℓ a = ⊤ := gfMaxTime_eq_top_of_two hH hℓ x a
  have hq_ne : ∀ t : ℝ, 0 ≤ t → q t ≠ 0 := fun t ht ↦
    gfSol_ne_zero hH hℓ x ha ht (hmax ▸ WithTop.coe_lt_top t)
  have hloc := gfSol_isLocalForwardODESol hH hℓ x a hT (hmax ▸ WithTop.coe_lt_top T_cap)
  have hu_cont : ContinuousOn (fun t ↦ ‖q t‖⁻¹ • q t) (Icc 0 T_cap) :=
    (ContinuousOn.inv₀ hloc.continuousOn.norm fun t ht ↦
      norm_ne_zero_iff.mpr (hq_ne t ht.1)).smul hloc.continuousOn
  have hz_cont : Continuous z :=
    (Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul continuous_const)).smul
      continuous_const
  have he_cont : ContinuousOn e (Icc 0 T_cap) :=
    (hloc.continuousOn.const_smul q₀⁻¹).sub hz_cont.continuousOn
  have hgrad_wstar : ∇ N wstar = (2 * N wstar) • wstar :=
    secondOrderKKT_gradient_eq hN_hom (hkkt.1.differentiableAt (by norm_num)) hkkt.toFirstOrderKKT
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (∇ N (z s)) s := fun s ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * τ * N wstar) (2 * N wstar) s := by
      have h1 := ((hasDerivAt_id' s).const_mul (2 : ℝ)).mul_const (N wstar)
      simpa using h1
    have hd := ((Real.hasDerivAt_exp _).comp s hlin).smul_const wstar
    refine hd.congr_deriv ?_
    have hexp_pos : 0 < Real.exp (2 * s * N wstar) := Real.exp_pos _
    have hg := euler_gradient_smul hN_hom hexp_pos wstar
    dsimp [z]
    rw [hg, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hgrad_wstar, smul_smul]
  have hsub : ∀ {T₁ : ℝ}, T₁ ∈ Icc 0 T_cap →
      (∀ s ∈ Ico 0 T₁, 1 - γ < ⟪wstar, ‖q s‖⁻¹ • q s⟫_ℝ ∧
        ‖e s‖ < (1 / 2 : ℝ) * Real.exp (2 * s * N wstar)) →
      1 - γ ≤ ⟪wstar, u₀⟫_ℝ →
      ‖e 0‖ ≤ (1 / 2 : ℝ) * Real.exp (2 * 0 * N wstar) →
      (∀ s ∈ Icc 0 T₁,
        1 - γ ≤ ⟪wstar, ‖q s‖⁻¹ • q s⟫_ℝ ∧
        ‖q s‖ ≤ q₀ * Real.exp (2 * s * N wstar) ∧
        ‖e s‖ ≤ (1 / 2 : ℝ) * Real.exp (2 * s * N wstar) ∧
        (1 / 2 : ℝ) * Real.exp (2 * s * N wstar) ≤ q₀⁻¹ * ‖q s‖ ∧
        ‖e s‖ ≤ Real.exp (2 * s * N wstar) *
          (‖u₀ - wstar‖ + (β / (4 * N wstar)) * q₀ ^ 2 * Real.exp (4 * s * N wstar))) := by
    intro T₁ hT₁ hstrict h0_cone h0_tube
    have hsub_icc : Icc 0 T₁ ⊆ Icc 0 T_cap := Icc_subset_Icc_right hT₁.2
    have hcone_clo : ∀ s ∈ Icc 0 T₁, 1 - γ ≤ ⟪wstar, ‖q s‖⁻¹ • q s⟫_ℝ :=
      le_of_continuousOn_Ico hT₁.1 continuousOn_const
        (continuousOn_const.inner (hu_cont.mono hsub_icc))
        (by simpa only [q, gfSol_zero] using h0_cone)
        (fun s hs ↦ (hstrict s hs).1.le)
    have htube_clo : ∀ s ∈ Icc 0 T₁, ‖e s‖ ≤ (1 / 2 : ℝ) * Real.exp (2 * s * N wstar) :=
      le_of_continuousOn_Ico hT₁.1 (he_cont.mono hsub_icc).norm
        ((continuous_const.mul (Real.continuous_exp.comp
          ((continuous_const.mul continuous_id).mul continuous_const))).continuousOn)
        h0_tube (fun s hs ↦ (hstrict s hs).2.le)
    have hq_norm_le : ∀ t ∈ Icc 0 T₁, ‖q t‖ ≤ q₀ * Real.exp (2 * t * N wstar) := fun t ht ↦ by
      have hloc_t := (hloc.restrict_Icc ht.1 (ht.2.trans hT₁.2)).to_isLocalODESolIcc
      have hV_cont : ContinuousOn (fun s ↦ ‖q s‖ ^ 2) (Icc 0 t) :=
        hloc_t.continuousOn.norm.pow 2
      have hV_d : ∀ s ∈ Ico 0 t, HasDerivWithinAt (fun s ↦ ‖q s‖ ^ 2)
          (2 * ⟪q s, -trainingLossGrad H x y ℓ (q s)⟫_ℝ) (Ici s) s := fun s hs ↦
        ODE.hasDerivWithinAt_norm_sq (hloc_t.hasDerivWithinAt_Ici hs)
      have hV_le : ∀ s ∈ Ico 0 t,
          2 * ⟪q s, -trainingLossGrad H x y ℓ (q s)⟫_ℝ ≤ -(-4 * N wstar) * ‖q s‖ ^ 2 :=
        fun s hs ↦ by
          have hsT : s ∈ Icc 0 T₁ := ⟨hs.1, hs.2.le.trans ht.2⟩
          have hqs_ne := hq_ne s hs.1
          have hqs_pos : 0 < ‖q s‖ := norm_pos_iff.mpr hqs_ne
          let u_s : EuclideanSpace ℝ (Fin k) := ‖q s‖⁻¹ • q s
          have hu_s : ‖u_s‖ = 1 := by
            dsimp [u_s]
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqs_pos.le),
              inv_mul_cancel₀ hqs_pos.ne']
          have hN_us : N u_s ≤ N wstar :=
            hN_cone u_s hu_s (by rw [real_inner_comm]; exact hcone_clo s hsT)
          have hq_eq : q s = ‖q s‖ • u_s := by
            dsimp [u_s]; rw [smul_smul, mul_inv_cancel₀ hqs_pos.ne', one_smul]
          have hNw : N (q s) = ‖q s‖ ^ 2 * N u_s := by
            have hh := hN_hom hqs_pos u_s
            dsimp only [N]; rw [← hq_eq] at hh; rw [hh, Real.rpow_two]
          have hrad := inner_neg_trainingLossGrad_le hH hℓ x (q s)
          have hN_le : N (q s) ≤ N wstar * ‖q s‖ ^ 2 := by
            rw [hNw, mul_comm]; exact mul_le_mul_of_nonneg_right hN_us (sq_nonneg _)
          linarith
      have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_d hV_le
        ⟨ht.1, le_rfl⟩
      have hq0 : q 0 = a := gfSol_zero H x y ℓ a
      rw [hq0, sub_zero] at hgron
      simp only [neg_mul, neg_neg] at hgron
      have hsq : ‖q t‖ ^ 2 ≤ (q₀ * Real.exp (2 * t * N wstar)) ^ 2 := by
        have hexp : Real.exp (4 * N wstar * t) = (Real.exp (2 * t * N wstar)) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [mul_pow, ← hexp]
        exact hgron
      have hrhs_nn : 0 ≤ q₀ * Real.exp (2 * t * N wstar) :=
        mul_nonneg hq₀_pos.le (Real.exp_pos _).le
      by_contra hlt; push Not at hlt; nlinarith [norm_nonneg (q t)]
    have hq_low : ∀ t ∈ Icc 0 T₁,
        (1 / 2 : ℝ) * Real.exp (2 * t * N wstar) ≤ q₀⁻¹ * ‖q t‖ := fun t ht ↦ by
      have hz_norm : ‖z t‖ = Real.exp (2 * t * N wstar) := by
        dsimp [z]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hwstar, mul_one]
      have hrev : ‖z t‖ - ‖q₀⁻¹ • q t‖ ≤ ‖e t‖ := by
        dsimp [e]; rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      have hq_smul : ‖q₀⁻¹ • q t‖ = q₀⁻¹ * ‖q t‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq₀_pos.le)]
      linarith [htube_clo t ht]
    let V : ℝ → ℝ := fun s ↦ ‖e s‖
    let g_fn : ℝ → ℝ := fun _ ↦ 2 * N wstar
    let h_fn : ℝ → ℝ := fun s ↦ β * q₀ ^ 2 * Real.exp (6 * s * N wstar)
    have hV_cont : ContinuousOn V (Icc 0 T₁) := (he_cont.mono hsub_icc).norm
    have hV_d : ∀ s ∈ Ico 0 T₁, HasDerivWithinAt V
        (NormedSpace.normTangentPos (e s)
          (∇ N (q₀⁻¹ • q s) - ∇ N (z s) - q₀⁻¹ • lossResidual H x y ℓ (q s)))
        (Ici s) s := fun s hs ↦ by
      have hsT : s ∈ Ico 0 T_cap := ⟨hs.1, hs.2.trans_le hT₁.2⟩
      have hqd := (hloc.hasDerivWithinAt_Ici hsT).const_smul q₀⁻¹
      have he_d := hqd.sub (hz_deriv s).hasDerivWithinAt
      have he_d' : HasDerivWithinAt e
          (∇ N (q₀⁻¹ • q s) - ∇ N (z s) - q₀⁻¹ • lossResidual H x y ℓ (q s)) (Ici s) s := by
        refine he_d.congr_deriv ?_
        rw [neg_trainingLossGrad_eq_grad_ncf_sub_lossResidual hH x y ℓ (q s), smul_sub]
        have hgrad_smul : ∇ N (q₀⁻¹ • q s) = q₀⁻¹ • ∇ N (q s) := by
          have hg := euler_gradient_smul hN_hom (inv_pos.mpr hq₀_pos) (q s)
          dsimp only [N]
          rwa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hg
        rw [hgrad_smul]; abel
      exact ODE.hasDerivWithinAt_norm he_d'
    have hV_le : ∀ s ∈ Ico 0 T₁,
        NormedSpace.normTangentPos (e s)
            (∇ N (q₀⁻¹ • q s) - ∇ N (z s) - q₀⁻¹ • lossResidual H x y ℓ (q s)) ≤
          g_fn s * V s + h_fn s := fun s hs ↦ by
      have hsT : s ∈ Icc 0 T₁ := Ico_subset_Icc_self hs
      have hres : q₀⁻¹ * ‖lossResidual H x y ℓ (q s)‖ ≤ h_fn s := by
        have hq_bd := hq_norm_le s hsT
        have hpow3 : ‖q s‖ ^ 3 ≤ (q₀ * Real.exp (2 * s * N wstar)) ^ 3 :=
          pow_le_pow_left₀ (norm_nonneg _) hq_bd 3
        have hexp3 : (Real.exp (2 * s * N wstar)) ^ 3 = Real.exp (6 * s * N wstar) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hq_pow : q₀⁻¹ * q₀ ^ 3 = q₀ ^ 2 := by field_simp [hq₀_pos.ne']
        calc q₀⁻¹ * ‖lossResidual H x y ℓ (q s)‖
            ≤ q₀⁻¹ * (β * ‖q s‖ ^ 3) :=
              mul_le_mul_of_nonneg_left (hβ_bd _) (inv_nonneg.mpr hq₀_pos.le)
          _ ≤ q₀⁻¹ * (β * (q₀ * Real.exp (2 * s * N wstar)) ^ 3) := by gcongr
          _ = β * (q₀⁻¹ * q₀ ^ 3) * (Real.exp (2 * s * N wstar)) ^ 3 := by ring
          _ = β * q₀ ^ 2 * Real.exp (6 * s * N wstar) := by rw [hexp3, hq_pow]
      by_cases he0 : e s = 0
      · have hqz : q₀⁻¹ • q s = z s := sub_eq_zero.mp he0
        rw [he0, NormedSpace.normTangentPos_zero_left, hqz, sub_self, zero_sub, norm_neg,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq₀_pos.le)]
        dsimp [V]
        rw [he0, norm_zero, mul_zero, zero_add]
        exact hres
      · rw [ODE.normTangentPos_eq_inner_div_norm he0 _]
        have hqs_ne := hq_ne s hs.1
        have hqs_pos : 0 < ‖q s‖ := norm_pos_iff.mpr hqs_ne
        let u_s : EuclideanSpace ℝ (Fin k) := ‖q s‖⁻¹ • q s
        have hu_s : ‖u_s‖ = 1 := by
          dsimp [u_s]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqs_pos.le),
            inv_mul_cancel₀ hqs_pos.ne']
        have hinner_u : 1 - γ ≤ ⟪u_s, wstar⟫_ℝ := by
          rw [real_inner_comm]; exact hcone_clo s hsT
        let t₁ : ℝ := q₀⁻¹ * ‖q s‖
        let t₂ : ℝ := Real.exp (2 * s * N wstar)
        have ht₁_nn : 0 ≤ t₁ := by positivity
        have ht₁₂ : t₁ ≤ t₂ := by
          dsimp [t₁, t₂]
          calc q₀⁻¹ * ‖q s‖ ≤ q₀⁻¹ * (q₀ * Real.exp (2 * s * N wstar)) :=
                mul_le_mul_of_nonneg_left (hq_norm_le s hsT) (inv_nonneg.mpr hq₀_pos.le)
            _ = Real.exp (2 * s * N wstar) := by field_simp [hq₀_pos.ne']
        have ht₂M : t₂ ≤ 2 * t₁ := by linarith [hq_low s hsT]
        have hcone_s := hinn_cone u_s hu_s hinner_u t₁ t₂ ht₁_nn ht₁₂ ht₂M
        have htu_eq : t₁ • u_s = q₀⁻¹ • q s := by
          dsimp [t₁, u_s]; rw [smul_smul]; congr 1
          field_simp [hqs_pos.ne']
        have htw_eq : t₂ • wstar = z s := rfl
        rw [htu_eq, htw_eq] at hcone_s
        have hcs : -⟪e s, q₀⁻¹ • lossResidual H x y ℓ (q s)⟫_ℝ ≤
            ‖e s‖ * (q₀⁻¹ * ‖lossResidual H x y ℓ (q s)‖) := by
          have h1 := neg_le_abs (⟪e s, q₀⁻¹ • lossResidual H x y ℓ (q s)⟫_ℝ)
          have h2 := abs_real_inner_le_norm (e s) (q₀⁻¹ • lossResidual H x y ℓ (q s))
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq₀_pos.le)] at h2
          exact h1.trans h2
        have hcs' : -⟪e s, q₀⁻¹ • lossResidual H x y ℓ (q s)⟫_ℝ ≤ ‖e s‖ * h_fn s :=
          hcs.trans (mul_le_mul_of_nonneg_left hres (norm_nonneg _))
        have hleft : ⟪e s, ∇ N (q₀⁻¹ • q s) - ∇ N (z s)⟫_ℝ ≤ 2 * N wstar * ‖e s‖ ^ 2 := by
          rw [real_inner_comm]; exact hcone_s
        have hnum : ⟪e s, ∇ N (q₀⁻¹ • q s) - ∇ N (z s) -
              q₀⁻¹ • lossResidual H x y ℓ (q s)⟫_ℝ ≤
            ‖e s‖ * (g_fn s * V s + h_fn s) := by
          calc ⟪e s, ∇ N (q₀⁻¹ • q s) - ∇ N (z s) - q₀⁻¹ • lossResidual H x y ℓ (q s)⟫_ℝ
              = ⟪e s, ∇ N (q₀⁻¹ • q s) - ∇ N (z s)⟫_ℝ +
                  (-⟪e s, q₀⁻¹ • lossResidual H x y ℓ (q s)⟫_ℝ) := by
                  rw [inner_sub_right]; ring
            _ ≤ 2 * N wstar * ‖e s‖ ^ 2 + ‖e s‖ * h_fn s := add_le_add hleft hcs'
            _ = ‖e s‖ * (g_fn s * V s + h_fn s) := by dsimp [g_fn, V]; ring
        have he_pos : 0 < ‖e s‖ := norm_pos_iff.mpr he0
        exact (div_le_iff₀ he_pos).mpr (by rw [mul_comm] at hnum; exact hnum)
    have hgron := gronwall_linear_inhomog hT₁.1 hV_cont hV_d continuousOn_const
      ((continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).mul continuous_const))).continuousOn) hV_le
    refine fun s hs ↦ ⟨hcone_clo s hs, hq_norm_le s hs, htube_clo s hs, hq_low s hs, ?_⟩
    have hgs := hgron s hs
    dsimp only at hgs
    have hP_eq : ∀ r : ℝ, Real.exp (-∫ τ in (0 : ℝ)..r, g_fn τ) = Real.exp (-2 * r * N wstar) :=
      fun r ↦ by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        congr 1; ring
    have hP_inv : (Real.exp (-∫ τ in (0 : ℝ)..s, g_fn τ))⁻¹ = Real.exp (2 * s * N wstar) := by
      rw [hP_eq s, ← Real.exp_neg]; congr 1; ring
    have hint_bd : ∫ r in (0 : ℝ)..s, Real.exp (-∫ τ in (0 : ℝ)..r, g_fn τ) * h_fn r ≤
        (β / (4 * N wstar)) * q₀ ^ 2 * Real.exp (4 * s * N wstar) := by
      have heq_int : (fun r ↦ Real.exp (-∫ τ in (0 : ℝ)..r, g_fn τ) * h_fn r) =
          fun r ↦ β * q₀ ^ 2 * Real.exp (4 * r * N wstar) := by
        funext r
        rw [hP_eq r]
        dsimp [h_fn]
        rw [mul_left_comm, ← Real.exp_add]
        congr 2; ring
      rw [heq_int, intervalIntegral.integral_const_mul]
      let G : ℝ → ℝ := fun r ↦ Real.exp (4 * r * N wstar) / (4 * N wstar)
      have hG : ∀ r ∈ uIcc (0 : ℝ) s, HasDerivAt G (Real.exp (4 * r * N wstar)) r := fun r _ ↦ by
        have hlin : HasDerivAt (fun τ : ℝ ↦ 4 * τ * N wstar) (4 * N wstar) r := by
          have h1 := ((hasDerivAt_id' r).const_mul (4 : ℝ)).mul_const (N wstar)
          simpa using h1
        have hd := ((Real.hasDerivAt_exp _).comp r hlin).div_const (4 * N wstar)
        refine hd.congr_deriv ?_
        exact mul_div_cancel_right₀ _ (by positivity)
      have hexp_int : IntervalIntegrable (fun r ↦ Real.exp (4 * r * N wstar)) volume 0 s :=
        (Real.continuous_exp.comp
          ((continuous_const.mul continuous_id).mul continuous_const)).intervalIntegrable _ _
      have hG_int := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hexp_int
      rw [hG_int]
      dsimp [G]
      rw [mul_zero, zero_mul, Real.exp_zero]
      have hle_exp : (Real.exp (4 * s * N wstar) - 1) / (4 * N wstar) ≤
          Real.exp (4 * s * N wstar) / (4 * N wstar) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      calc β * q₀ ^ 2 * (Real.exp (4 * s * N wstar) / (4 * N wstar) - 1 / (4 * N wstar))
          = β * q₀ ^ 2 * ((Real.exp (4 * s * N wstar) - 1) / (4 * N wstar)) := by ring
        _ ≤ β * q₀ ^ 2 * (Real.exp (4 * s * N wstar) / (4 * N wstar)) :=
            mul_le_mul_of_nonneg_left hle_exp (by positivity)
        _ = (β / (4 * N wstar)) * q₀ ^ 2 * Real.exp (4 * s * N wstar) := by ring
    have he0_eq : V 0 = ‖u₀ - wstar‖ := by
      dsimp [V, e, z, u₀, q]
      rw [gfSol_zero, mul_zero, zero_mul, Real.exp_zero, one_smul]
    calc ‖e s‖ = V s := rfl
      _ ≤ (Real.exp (-∫ τ in (0 : ℝ)..s, g_fn τ))⁻¹ *
            (V 0 + ∫ r in (0 : ℝ)..s, Real.exp (-∫ τ in (0 : ℝ)..r, g_fn τ) * h_fn r) := hgs
      _ ≤ Real.exp (2 * s * N wstar) *
            (‖u₀ - wstar‖ + (β / (4 * N wstar)) * q₀ ^ 2 * Real.exp (4 * s * N wstar)) := by
          rw [hP_inv, he0_eq]
          gcongr
  have hu₀_lt_min : ‖u₀ - wstar‖ < min (1 / 2 : ℝ) γ := by
    have hr_nn : 0 ≤ (β / (4 * N wstar)) * q₀ ^ 2 * Real.exp (4 * T_cap * N wstar) := by
      positivity
    linarith
  have h0_tube_lt : ‖e 0‖ < (1 / 2 : ℝ) * Real.exp (2 * 0 * N wstar) := by
    have he0_eq : ‖e 0‖ = ‖u₀ - wstar‖ := by
      dsimp [e, z, u₀, q]
      rw [gfSol_zero, mul_zero, zero_mul, Real.exp_zero, one_smul]
    rw [he0_eq, mul_zero, zero_mul, Real.exp_zero, mul_one]
    exact hu₀_lt_min.trans_le (min_le_left _ _)
  have h0_cone_lt : 1 - γ < ⟪wstar, u₀⟫_ℝ := by
    have hid := one_sub_inner_unit_eq hu₀_norm hwstar
    have hlt_half : ‖u₀ - wstar‖ < 1 / 2 := hu₀_lt_min.trans_le (min_le_left _ _)
    have hlt_γ : ‖u₀ - wstar‖ < γ := hu₀_lt_min.trans_le (min_le_right _ _)
    have hsq_lt : ‖u₀ - wstar‖ ^ 2 / 2 < γ := by
      have h1 : ‖u₀ - wstar‖ ^ 2 ≤ ‖u₀ - wstar‖ := by nlinarith [norm_nonneg (u₀ - wstar)]
      linarith
    rw [real_inner_comm] at hid
    linarith
  let S : Set ℝ := {t ∈ Icc 0 T_cap |
    ⟪wstar, ‖q t‖⁻¹ • q t⟫_ℝ ≤ 1 - γ ∨ (1 / 2 : ℝ) * Real.exp (2 * t * N wstar) ≤ ‖e t‖}
  have hS_empty : S = ∅ := by
    by_contra hne
    obtain ⟨t', ht'⟩ := nonempty_iff_ne_empty.mpr hne
    have hS_closed : IsClosed S := by
      have hS1 : IsClosed {t ∈ Icc 0 T_cap | ⟪wstar, ‖q t‖⁻¹ • q t⟫_ℝ ≤ 1 - γ} :=
        (continuousOn_const.inner hu_cont).preimage_isClosed_of_isClosed isClosed_Icc
          (isClosed_Iic (a := 1 - γ))
      have hS2 : IsClosed {t ∈ Icc 0 T_cap |
          0 ≤ ‖e t‖ - (1 / 2 : ℝ) * Real.exp (2 * t * N wstar)} := by
        have hcont_sub : ContinuousOn (fun t ↦ ‖e t‖ - (1 / 2 : ℝ) * Real.exp (2 * t * N wstar))
            (Icc 0 T_cap) :=
          he_cont.norm.sub ((continuous_const.mul (Real.continuous_exp.comp
            ((continuous_const.mul continuous_id).mul continuous_const))).continuousOn)
        exact hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
      have heq : S = {t ∈ Icc 0 T_cap | ⟪wstar, ‖q t‖⁻¹ • q t⟫_ℝ ≤ 1 - γ} ∪
          {t ∈ Icc 0 T_cap | 0 ≤ ‖e t‖ - (1 / 2 : ℝ) * Real.exp (2 * t * N wstar)} := by
        ext t; simp [S, sub_nonneg]
      rw [heq]
      exact hS1.union hS2
    let Tbar := sInf S
    have hmem : Tbar ∈ S := hS_closed.csInf_mem ⟨t', ht'⟩ ⟨0, fun _ h ↦ h.1.1⟩
    have hstrict_Tbar : ∀ s ∈ Ico 0 Tbar, 1 - γ < ⟪wstar, ‖q s‖⁻¹ • q s⟫_ℝ ∧
        ‖e s‖ < (1 / 2 : ℝ) * Real.exp (2 * s * N wstar) := fun s hs ↦ by
      by_contra hnot
      rw [not_and_or, not_lt, not_lt] at hnot
      have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hnot⟩
      exact (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hsS)
    have hres := (hsub hmem.1 hstrict_Tbar h0_cone_lt.le h0_tube_lt.le) Tbar ⟨hmem.1.1, le_rfl⟩
    let C_rhs : ℝ := ‖u₀ - wstar‖ +
      (β / (4 * N wstar)) * q₀ ^ 2 * Real.exp (4 * T_cap * N wstar)
    have hC_lt : C_rhs < min (1 / 2 : ℝ) γ := hsmall
    have hexp_le : Real.exp (4 * Tbar * N wstar) ≤ Real.exp (4 * T_cap * N wstar) :=
      Real.exp_le_exp.mpr (by nlinarith [hmem.1.2, hNpos.le])
    have he_lt_rhs : ‖e Tbar‖ ≤ Real.exp (2 * Tbar * N wstar) * C_rhs := by
      refine hres.2.2.2.2.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      dsimp [C_rhs]; gcongr
    have htube_contra : ‖e Tbar‖ < (1 / 2 : ℝ) * Real.exp (2 * Tbar * N wstar) := by
      have hC_half : C_rhs < 1 / 2 := hC_lt.trans_le (min_le_left _ _)
      calc ‖e Tbar‖ ≤ Real.exp (2 * Tbar * N wstar) * C_rhs := he_lt_rhs
        _ < Real.exp (2 * Tbar * N wstar) * (1 / 2 : ℝ) :=
            mul_lt_mul_of_pos_left hC_half (Real.exp_pos _)
        _ = (1 / 2 : ℝ) * Real.exp (2 * Tbar * N wstar) := mul_comm _ _
    have hcone_contra : 1 - γ < ⟪wstar, ‖q Tbar‖⁻¹ • q Tbar⟫_ℝ := by
      have hC_half : C_rhs < 1 / 2 := hC_lt.trans_le (min_le_left _ _)
      have hC_γ : C_rhs < γ := hC_lt.trans_le (min_le_right _ _)
      have hinner_e : |⟪wstar, e Tbar⟫_ℝ| ≤ ‖e Tbar‖ := by
        simpa only [hwstar, one_mul] using abs_real_inner_le_norm wstar (e Tbar)
      have hinner_q0 : Real.exp (2 * Tbar * N wstar) * (1 - C_rhs) ≤ ⟪wstar, q₀⁻¹ • q Tbar⟫_ℝ := by
        have hid : q₀⁻¹ • q Tbar = z Tbar + e Tbar := by dsimp [e]; abel
        rw [hid, inner_add_right]
        have hzw : ⟪wstar, z Tbar⟫_ℝ = Real.exp (2 * Tbar * N wstar) := by
          dsimp [z]
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hwstar, one_pow, mul_one]
        have hle := (abs_le.mp hinner_e).1
        linarith
      have hnum_pos : 0 ≤ Real.exp (2 * Tbar * N wstar) * (1 - C_rhs) :=
        mul_nonneg (Real.exp_pos _).le (by linarith)
      have hden_pos : 0 < q₀⁻¹ * ‖q Tbar‖ :=
        mul_pos (inv_pos.mpr hq₀_pos) (norm_pos_iff.mpr (hq_ne Tbar hmem.1.1))
      have hden_le : q₀⁻¹ * ‖q Tbar‖ ≤ Real.exp (2 * Tbar * N wstar) := by
        have := mul_le_mul_of_nonneg_left hres.2.1 (inv_nonneg.mpr hq₀_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hq₀_pos.ne', one_mul] at this
      have hratio_eq : ⟪wstar, ‖q Tbar‖⁻¹ • q Tbar⟫_ℝ =
          ⟪wstar, q₀⁻¹ • q Tbar⟫_ℝ / (q₀⁻¹ * ‖q Tbar‖) := by
        rw [real_inner_smul_right, real_inner_smul_right]
        field_simp [hq₀_pos.ne', (norm_pos_iff.mpr (hq_ne Tbar hmem.1.1)).ne']
      rw [hratio_eq]
      calc 1 - γ < 1 - C_rhs := by linarith
        _ = (Real.exp (2 * Tbar * N wstar) * (1 - C_rhs)) / Real.exp (2 * Tbar * N wstar) := by
            field_simp [(Real.exp_pos _).ne']
        _ ≤ ⟪wstar, q₀⁻¹ • q Tbar⟫_ℝ / (q₀⁻¹ * ‖q Tbar‖) :=
            div_le_div₀ (hnum_pos.trans hinner_q0) hinner_q0 hden_pos hden_le
    rcases hmem.2 with h1 | h2
    · exact (not_le_of_gt hcone_contra) h1
    · exact (not_le_of_gt htube_contra) h2
  have hstrict_all : ∀ s ∈ Ico 0 T_cap, 1 - γ < ⟪wstar, ‖q s‖⁻¹ • q s⟫_ℝ ∧
      ‖e s‖ < (1 / 2 : ℝ) * Real.exp (2 * s * N wstar) := fun s hs ↦ by
    by_contra hnot
    rw [not_and_or, not_lt, not_lt] at hnot
    have hsS : s ∈ S := ⟨Ico_subset_Icc_self hs, hnot⟩
    rw [hS_empty] at hsS
    exact hsS
  have hres := hsub ⟨hT, le_rfl⟩ hstrict_all h0_cone_lt.le h0_tube_lt.le
  intro t ht
  have hnotS : t ∉ S := by rw [hS_empty]; exact notMem_empty t
  have hcone_lt : 1 - γ < ⟪wstar, ‖q t‖⁻¹ • q t⟫_ℝ := by
    by_contra hle
    exact hnotS ⟨ht, Or.inl (not_lt.mp hle)⟩
  exact ⟨hcone_lt, (hres t ht).2.1, (hres t ht).2.2.2.1, (hres t ht).2.2.2.2⟩

end TwoHomogCore

end Papers.arxiv_2502_15952
