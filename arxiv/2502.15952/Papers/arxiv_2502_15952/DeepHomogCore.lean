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
public import Papers.arxiv_2502_15952.DeepNCFRates

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cone Comparison and Rescaled Tube Estimates for Deep Homogeneous Flows (`L > 2`)

Core cone invariance and rescaled blowup-profile approximation theorem for `gfSol` in deep
$L$-positively homogeneous neural networks ($L > 2$) near a $\Delta$-second-order positive KKT
point `w_*`.

## Main declarations

* `deepHomog_cone_comparison`: cone invariance and rescaled tube estimate comparing
  `s_q(t) = δ⁻¹ • gfSol H x y ℓ a (t / δ ^ (L - 2))` against the radial blowup solution
  `z(t) = (η / (1 - t * η * L * (L - 2) * N(w_*))) ^ (1 / (L - 2)) • w_*` on `[0, T_cap]`.

## Source correspondence

* `sample.tex`:
  - Shared rescaled cone and Grönwall comparison used in `\label{init_dl3_Lhm}` and
    `\label{lim_exists_Lhm}`.

## Formalization Notes

* Equation `\label{diff_s_z}` in line 1860 writes `\delta_2^L` instead of `\delta^L`, and line
  1826 references `inn_pd_2hm` instead of Lemma `\label{inn_pd_ineq}`; `deepHomog_cone_comparison`
  formalizes the intended $\delta^L$ estimate via `ncf_cone_one_sided_lipschitz_gt_two`.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section DeepHomogCore

variable {d k n : ℕ}

private lemma le_of_continuousOn_Ico_deep {f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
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

/-- Cone invariance and rescaled finite-time blowup approximation for deep $L$-homogeneous gradient
flows ($L > 2$) on `[0, T_cap]` with `T_cap < (η * L * (L - 2) * N(w_*))⁻¹`:
with `s_q t := δ⁻¹ • gfSol H x y ℓ a (t / δ ^ (L - 2))` and
`z t := (η / (1 - t * η * L * (L - 2) * N(w_*))) ^ (1 / (L - 2)) • w_*`, whenever
`1 - γ < ⟪w_*, ‖a‖⁻¹ • a⟫_ℝ`, `‖a‖ ≤ δ * η ^ (1 / (L - 2))`, and the initial+residual error
satisfies the cone smallness threshold at `T_cap`, on `[0, T_cap]` the flow remains inside the cone
`1 - γ < ⟪w_*, ‖s_q t‖⁻¹ • s_q t⟫_ℝ`, satisfies `‖s_q t‖ ≤ ‖z t‖`, and obeys the sharp polynomial
tube bound `‖s_q t - z t‖ ≤ C_err / (1 - t * η * L * (L - 2) * N(w_*)) ^ ((L + 1) / (L - 2))`. -/
theorem deepHomog_cone_comparison
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (hL : 2 < L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar)
    {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hN_cone : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      neuralCorrelation H x y ℓ u ≤ neuralCorrelation H x y ℓ wstar)
    (hinn_cone : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 → 1 - γ ≤ ⟪u, wstar⟫_ℝ →
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
        ⟪∇ (neuralCorrelation H x y ℓ) (t₁ • u) -
            ∇ (neuralCorrelation H x y ℓ) (t₂ • wstar),
          t₁ • u - t₂ • wstar⟫_ℝ ≤
          L * (L - 1) * neuralCorrelation H x y ℓ wstar * t₂ ^ (L - 2) *
            ‖t₁ • u - t₂ • wstar‖ ^ 2)
    {β : ℝ} (hβ : 0 < β) (hβ_bd : ∀ w, ‖lossResidual H x y ℓ w‖ ≤ β * ‖w‖ ^ (2 * L - 1))
    {a : EuclideanSpace ℝ (Fin k)} (ha : a ≠ 0) {δ η T_cap : ℝ}
    (hδ : 0 < δ) (hη : 1 ≤ η) (hT_nn : 0 ≤ T_cap)
    (hT_lt : T_cap * (η * L * (L - 2) * neuralCorrelation H x y ℓ wstar) < 1)
    (htmax : ((T_cap / δ ^ (L - 2) : ℝ) : WithTop ℝ) < gfMaxTime H x y ℓ a)
    (ha_cone : 1 - γ < ⟪wstar, ‖a‖⁻¹ • a⟫_ℝ)
    (ha_norm : ‖a‖ ≤ δ * η ^ (1 / (L - 2)))
    (hsmall :
      (‖δ⁻¹ • a - η ^ (1 / (L - 2)) • wstar‖ +
          β * η ^ ((L + 1) / (L - 2)) / (2 * L * neuralCorrelation H x y ℓ wstar) * δ ^ L) <
        γ * η ^ (1 / (L - 2)) *
          (1 - T_cap * (η * L * (L - 2) * neuralCorrelation H x y ℓ wstar)) ^ (L / (L - 2))) :
    let N := neuralCorrelation H x y ℓ
    let r := η * L * (L - 2) * N wstar
    let s_q : ℝ → EuclideanSpace ℝ (Fin k) :=
      fun t ↦ δ⁻¹ • gfSol H x y ℓ a (t / δ ^ (L - 2))
    let z : ℝ → EuclideanSpace ℝ (Fin k) :=
      fun t ↦ (η / (1 - t * r)) ^ (1 / (L - 2)) • wstar
    ∀ t ∈ Icc 0 T_cap,
      1 - γ < ⟪wstar, ‖s_q t‖⁻¹ • s_q t⟫_ℝ ∧
        ‖s_q t‖ ≤ (η / (1 - t * r)) ^ (1 / (L - 2)) ∧
        ‖s_q t - z t‖ ≤
          (‖δ⁻¹ • a - η ^ (1 / (L - 2)) • wstar‖ +
            β * η ^ ((L + 1) / (L - 2)) / (2 * L * N wstar) * δ ^ L) /
            (1 - t * r) ^ ((L + 1) / (L - 2)) := by
  intro N r s_q z
  have hN_hom := neuralCorrelation_isPosHomog hH x y ℓ
  have hwstar : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
  have hL_pos : 0 < L := by linarith only [hL]
  have hLm1_pos : 0 < L - 1 := by linarith only [hL]
  have hLm2_pos : 0 < L - 2 := sub_pos.mpr hL
  have hη_pos : 0 < η := zero_lt_one.trans_le hη
  have hr_pos : 0 < r := by positivity
  have hδLm2_pos : 0 < δ ^ (L - 2) := Real.rpow_pos_of_pos hδ _
  let q := gfSol H x y ℓ a
  have hT_res_nn : 0 ≤ T_cap / δ ^ (L - 2) := div_nonneg hT_nn hδLm2_pos.le
  have hq_loc := gfSol_isLocalForwardODESol hH hℓ x a hT_res_nn htmax
  have hq_ne : ∀ t ∈ Icc 0 T_cap, q (t / δ ^ (L - 2)) ≠ 0 := fun t ht ↦ by
    have ht_res_nn : 0 ≤ t / δ ^ (L - 2) := div_nonneg ht.1 hδLm2_pos.le
    have ht_max : ((t / δ ^ (L - 2) : ℝ) : WithTop ℝ) < gfMaxTime H x y ℓ a :=
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr (div_le_div_of_nonneg_right ht.2 hδLm2_pos.le))
        htmax
    exact gfSol_ne_zero hH hℓ x ha ht_res_nn ht_max
  have hsq_ne : ∀ t ∈ Icc 0 T_cap, s_q t ≠ 0 := fun t ht ↦
    smul_ne_zero (inv_pos.mpr hδ).ne' (hq_ne t ht)
  have hmaps : MapsTo (fun t : ℝ ↦ t / δ ^ (L - 2)) (Icc 0 T_cap) (Icc 0 (T_cap / δ ^ (L - 2))) :=
    fun t ht ↦ ⟨div_nonneg ht.1 hδLm2_pos.le, div_le_div_of_nonneg_right ht.2 hδLm2_pos.le⟩
  have hsq_cont : ContinuousOn s_q (Icc 0 T_cap) :=
    (hq_loc.continuousOn.comp (continuousOn_id.div_const _) hmaps).const_smul δ⁻¹
  have hu_cont : ContinuousOn (fun t ↦ ‖s_q t‖⁻¹ • s_q t) (Icc 0 T_cap) :=
    (ContinuousOn.inv₀ hsq_cont.norm fun t ht ↦ norm_ne_zero_iff.mpr (hsq_ne t ht)).smul
      hsq_cont
  have hden_pos : ∀ t ∈ Icc 0 T_cap, 0 < 1 - t * r := fun t ht ↦ by
    have hmul : t * r ≤ T_cap * r := mul_le_mul_of_nonneg_right ht.2 hr_pos.le
    linarith only [hmul, hT_lt]
  have hden_le1 : ∀ t ∈ Icc 0 T_cap, 1 - t * r ≤ 1 := fun t ht ↦ by
    linarith only [mul_nonneg ht.1 hr_pos.le]
  let g_rad : ℝ → ℝ := fun t ↦ (η / (1 - t * r)) ^ (1 / (L - 2))
  have hg_rad_eq : ∀ s ∈ Icc 0 T_cap,
      g_rad s = η ^ (1 / (L - 2)) * (1 - s * r) ^ (-(1 / (L - 2))) := fun s hs ↦ by
    dsimp [g_rad]
    rw [Real.div_rpow hη_pos.le (hden_pos s hs).le, Real.rpow_neg (hden_pos s hs).le,
      div_eq_mul_inv]
  have hg_cont : ContinuousOn g_rad (Icc 0 T_cap) := by
    refine ContinuousOn.rpow_const ?_ fun t ht ↦ Or.inl (div_pos hη_pos (hden_pos t ht)).ne'
    exact continuousOn_const.div (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
      fun t ht ↦ (hden_pos t ht).ne'
  have hz_cont : ContinuousOn z (Icc 0 T_cap) := hg_cont.smul continuousOn_const
  have he_cont : ContinuousOn (fun t ↦ s_q t - z t) (Icc 0 T_cap) := hsq_cont.sub hz_cont
  have hgrad_wstar : ∇ N wstar = (L * N wstar) • wstar :=
    secondOrderKKT_gradient_eq hN_hom (hkkt.1.differentiableAt (by norm_num)) hkkt.toFirstOrderKKT
  have hsq_deriv : ∀ s ∈ Ico 0 T_cap,
      HasDerivWithinAt s_q
        (∇ N (s_q s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s)) (Ici s) s :=
    fun s hs ↦ by
      have hs_res : s / δ ^ (L - 2) ∈ Ico 0 (T_cap / δ ^ (L - 2)) :=
        ⟨div_nonneg hs.1 hδLm2_pos.le, div_lt_div_of_pos_right hs.2 hδLm2_pos⟩
      have hq_d := hq_loc.hasDerivWithinAt_Ici hs_res
      have hdiv : HasDerivWithinAt (fun t : ℝ ↦ t / δ ^ (L - 2)) (δ ^ (-(L - 2))) (Ici s) s := by
        have h1 := ((hasDerivAt_id' s).div_const (δ ^ (L - 2))).hasDerivWithinAt (s := Ici s)
        refine h1.congr_deriv ?_
        rw [one_div, Real.rpow_neg hδ.le]
      have hmaps_s : MapsTo (fun t : ℝ ↦ t / δ ^ (L - 2)) (Ici s) (Ici (s / δ ^ (L - 2))) :=
        fun t ht ↦ div_le_div_of_nonneg_right ht hδLm2_pos.le
      have hcomp := (hq_d.scomp s hdiv hmaps_s).const_smul δ⁻¹
      refine hcomp.congr_deriv ?_
      have hscale_c : δ⁻¹ * δ ^ (-(L - 2)) = δ ^ (-(L - 1)) := by
        rw [← Real.rpow_neg_one δ, ← Real.rpow_add hδ]; congr 1; ring
      have hqs_eq : gfSol H x y ℓ a (s / δ ^ (L - 2)) = δ • s_q s := by
        dsimp [s_q]; rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
      have hgrad_eq : ∇ N (gfSol H x y ℓ a (s / δ ^ (L - 2))) = δ ^ (L - 1) • ∇ N (s_q s) := by
        rw [hqs_eq, euler_gradient_smul hN_hom hδ (s_q s)]
      rw [smul_smul, hscale_c, neg_trainingLossGrad_eq_grad_ncf_sub_lossResidual hH x y ℓ _,
        smul_sub, hgrad_eq, smul_smul, ← Real.rpow_add hδ,
        show -(L - 1) + (L - 1) = 0 by ring, Real.rpow_zero, one_smul, hqs_eq]
  have hz_deriv : ∀ s ∈ Ico 0 T_cap, HasDerivWithinAt z (∇ N (z s)) (Ici s) s := fun s hs ↦ by
    have hs_icc := Ico_subset_Icc_self hs
    have hden_s : 0 < 1 - s * r := hden_pos s hs_icc
    let g_aux : ℝ → ℝ := fun t ↦ η ^ (1 / (L - 2)) * (1 - t * r) ^ (-(1 / (L - 2)))
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t * r) (-r) s := by
      have h1 := ((hasDerivAt_id' s).mul_const r).const_sub (1 : ℝ)
      simpa only [one_mul, zero_sub] using h1
    have hrp := (Real.hasDerivAt_rpow_const (x := 1 - s * r) (p := -(1 / (L - 2)))
      (Or.inl hden_s.ne')).comp s hlin
    have hg_aux_d : HasDerivAt g_aux (L * N wstar * g_rad s ^ (L - 1)) s := by
      refine (hrp.const_mul (η ^ (1 / (L - 2)))).congr_deriv ?_
      have hden_pow : (1 - s * r) ^ (-(1 / (L - 2)) - 1) =
          ((1 - s * r) ^ (-(1 / (L - 2)))) ^ (L - 1) := by
        rw [← Real.rpow_mul hden_s.le]; congr 1; field_simp [hLm2_pos.ne']; ring
      have hη_pow : η ^ (1 / (L - 2)) * (r / (L - 2)) =
          (η ^ (1 / (L - 2))) ^ (L - 1) * (L * N wstar) := by
        rw [← Real.rpow_mul hη_pos.le]
        have hr_div : r / (L - 2) = η * (L * N wstar) := by
          dsimp [r]; field_simp [hLm2_pos.ne']
        have hη_exp : η ^ (1 / (L - 2)) * η = η ^ ((1 / (L - 2)) * (L - 1)) := by
          conv_lhs => rhs; rw [← Real.rpow_one η]
          rw [← Real.rpow_add hη_pos]
          congr 1; field_simp [hLm2_pos.ne']; ring
        rw [hr_div, ← mul_assoc, hη_exp]
      rw [hg_rad_eq s hs_icc, Real.mul_rpow (Real.rpow_nonneg hη_pos.le _)
        (Real.rpow_nonneg hden_s.le _), hden_pow]
      calc η ^ (1 / (L - 2)) * (-(1 / (L - 2)) * ((1 - s * r) ^ (-(1 / (L - 2)))) ^ (L - 1) * -r)
          = (η ^ (1 / (L - 2)) * (r / (L - 2))) *
              ((1 - s * r) ^ (-(1 / (L - 2)))) ^ (L - 1) := by ring
        _ = ((η ^ (1 / (L - 2))) ^ (L - 1) * (L * N wstar)) *
              ((1 - s * r) ^ (-(1 / (L - 2)))) ^ (L - 1) := by rw [hη_pow]
        _ = L * N wstar *
              ((η ^ (1 / (L - 2))) ^ (L - 1) *
                ((1 - s * r) ^ (-(1 / (L - 2)))) ^ (L - 1)) := by ring
    have hz_d : HasDerivWithinAt (fun t ↦ g_aux t • wstar)
        ((L * N wstar * g_rad s ^ (L - 1)) • wstar) (Ici s) s :=
      (hg_aux_d.smul_const wstar).hasDerivWithinAt
    have hmem_nhds : Icc 0 T_cap ∈ 𝓝[Ici s] s :=
      mem_of_superset (Ico_mem_nhdsGE hs.2) fun τ hτ ↦ ⟨hs.1.trans hτ.1, hτ.2.le⟩
    have hz_eq : z =ᶠ[𝓝[Ici s] s] (fun t ↦ g_aux t • wstar) := by
      refine eventually_of_mem hmem_nhds fun τ hτ ↦ ?_
      change g_rad τ • wstar = g_aux τ • wstar
      rw [hg_rad_eq τ hτ]
    have hz_s : z s = g_aux s • wstar := by
      change g_rad s • wstar = g_aux s • wstar
      rw [hg_rad_eq s hs_icc]
    refine (hz_d.congr_of_eventuallyEq hz_eq hz_s).congr_deriv ?_
    have hg_pos : 0 < g_rad s := Real.rpow_pos_of_pos (div_pos hη_pos hden_s) _
    change (L * N wstar * g_rad s ^ (L - 1)) • wstar = ∇ N (g_rad s • wstar)
    rw [euler_gradient_smul hN_hom hg_pos wstar, hgrad_wstar, smul_smul]
    congr 1; ring
  let C_err : ℝ :=
    ‖δ⁻¹ • a - η ^ (1 / (L - 2)) • wstar‖ +
      β * η ^ ((L + 1) / (L - 2)) / (2 * L * N wstar) * δ ^ L
  have hsub : ∀ {T₁ : ℝ}, T₁ ∈ Icc 0 T_cap →
      (∀ s ∈ Ico 0 T₁, 1 - γ < ⟪wstar, ‖s_q s‖⁻¹ • s_q s⟫_ℝ) →
      1 - γ ≤ ⟪wstar, ‖s_q 0‖⁻¹ • s_q 0⟫_ℝ →
      (∀ s ∈ Icc 0 T₁,
        1 - γ ≤ ⟪wstar, ‖s_q s‖⁻¹ • s_q s⟫_ℝ ∧
        ‖s_q s‖ ≤ g_rad s ∧
        ‖s_q s - z s‖ ≤ C_err / (1 - s * r) ^ ((L + 1) / (L - 2))) := by
    intro T₁ hT₁ hstrict h0_cone
    have hsub_icc : Icc 0 T₁ ⊆ Icc 0 T_cap := Icc_subset_Icc_right hT₁.2
    have hcone_clo : ∀ s ∈ Icc 0 T₁, 1 - γ ≤ ⟪wstar, ‖s_q s‖⁻¹ • s_q s⟫_ℝ :=
      le_of_continuousOn_Ico_deep hT₁.1 continuousOn_const
        (continuousOn_const.inner (hu_cont.mono hsub_icc)) h0_cone
        (fun s hs ↦ (hstrict s hs).le)
    have hsq_norm_le : ∀ t ∈ Icc 0 T₁, ‖s_q t‖ ≤ g_rad t := fun t ht ↦ by
      have ht_icc := hsub_icc ht
      have hden_t : 0 < 1 - t * r := hden_pos t ht_icc
      let φ : ℝ → ℝ := fun s ↦ (‖s_q s‖ ^ 2) ^ (-((L - 2) / 2))
      have hsq_pos : ∀ s ∈ Icc 0 t, 0 < ‖s_q s‖ := fun s hs ↦
        norm_pos_iff.mpr (hsq_ne s (hsub_icc ⟨hs.1, hs.2.trans ht.2⟩))
      have hφ_eq : ∀ s ∈ Icc 0 t, φ s = ‖s_q s‖ ^ (-(L - 2)) := fun s hs ↦ by
        dsimp [φ]
        rw [← Real.rpow_natCast ‖s_q s‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      have hφ_cont : ContinuousOn φ (Icc 0 t) :=
        ((hsq_cont.mono (hsub_icc.trans' (Icc_subset_Icc_right ht.2))).norm.pow 2).rpow_const
          fun s hs ↦ Or.inl (pow_pos (hsq_pos s hs) 2).ne'
      have hφ_d : ∀ s ∈ Ico 0 t, HasDerivWithinAt φ
          (-(L - 2) * ‖s_q s‖ ^ (-L) *
            ⟪s_q s, ∇ N (s_q s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s)⟫_ℝ)
          (Ici s) s := fun s hs ↦ by
        have hs_icc := Ico_subset_Icc_self hs
        have hnsq_d := ODE.hasDerivWithinAt_norm_sq
          (hsq_deriv s ⟨hs.1, hs.2.trans_le (ht.2.trans hT₁.2)⟩)
        have hpos_sq : ‖s_q s‖ ^ 2 ≠ 0 := (pow_pos (hsq_pos s hs_icc) 2).ne'
        have hrp := (Real.hasDerivAt_rpow_const (x := ‖s_q s‖ ^ 2) (p := -((L - 2) / 2))
          (Or.inl hpos_sq)).comp_hasDerivWithinAt s hnsq_d
        refine hrp.congr_deriv ?_
        have hpow_simp : (‖s_q s‖ ^ 2) ^ (-((L - 2) / 2) - 1) = ‖s_q s‖ ^ (-L) := by
          rw [← Real.rpow_natCast ‖s_q s‖ 2, ← Real.rpow_mul (norm_nonneg _)]
          congr 1; ring
        rw [hpow_simp]; ring
      let lb : ℝ → ℝ := fun s ↦ φ 0 - s * (L * (L - 2) * N wstar)
      have hlb_cont : ContinuousOn lb (Icc 0 t) :=
        continuousOn_const.sub (continuousOn_id.mul continuousOn_const)
      have hlb_d : ∀ s ∈ Ico 0 t, HasDerivWithinAt lb (-(L * (L - 2) * N wstar)) (Ici s) s :=
        fun s _ ↦ by
          have hd := ((hasDerivAt_id' s).mul_const (L * (L - 2) * N wstar)).const_sub (φ 0)
          exact hd.hasDerivWithinAt.congr_deriv (by ring)
      have hderiv_le : ∀ s ∈ Ico 0 t,
          -(L * (L - 2) * N wstar) ≤ -(L - 2) * ‖s_q s‖ ^ (-L) *
            ⟪s_q s, ∇ N (s_q s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s)⟫_ℝ :=
        fun s hs ↦ by
          have hs_T₁ : s ∈ Icc 0 T₁ := ⟨hs.1, hs.2.le.trans ht.2⟩
          have hsq_p : 0 < ‖s_q s‖ := hsq_pos s (Ico_subset_Icc_self hs)
          let u_s : EuclideanSpace ℝ (Fin k) := ‖s_q s‖⁻¹ • s_q s
          have hu_s : ‖u_s‖ = 1 := by
            dsimp [u_s]
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsq_p.le),
              inv_mul_cancel₀ hsq_p.ne']
          have hN_us : N u_s ≤ N wstar :=
            hN_cone u_s hu_s (by rw [real_inner_comm]; exact hcone_clo s hs_T₁)
          have hsq_eq : s_q s = ‖s_q s‖ • u_s := by
            dsimp [u_s]; rw [smul_smul, mul_inv_cancel₀ hsq_p.ne', one_smul]
          have hN_sq : N (s_q s) = ‖s_q s‖ ^ L * N u_s := by
            have hh := hN_hom hsq_p u_s
            dsimp only [N]; rw [← hsq_eq] at hh; exact hh
          have hinner_eq :
              ⟪s_q s, ∇ N (s_q s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s)⟫_ℝ =
                δ ^ (-L) * ⟪δ • s_q s, -trainingLossGrad H x y ℓ (δ • s_q s)⟫_ℝ := by
            have hinv_cancel : δ ^ (-L) * (δ * δ ^ (L - 1)) = 1 := by
              calc δ ^ (-L) * (δ * δ ^ (L - 1))
                  = δ ^ (-L) * (δ ^ (1 : ℝ) * δ ^ (L - 1)) := by rw [Real.rpow_one]
                _ = δ ^ (-L) * δ ^ (1 + (L - 1)) := by rw [← Real.rpow_add hδ]
                _ = δ ^ (-L + (1 + (L - 1))) := by rw [← Real.rpow_add hδ]
                _ = 1 := by rw [show -L + (1 + (L - 1)) = 0 by ring, Real.rpow_zero]
            have hpow2 : δ ^ (-L) * δ = δ ^ (-(L - 1)) := by
              calc δ ^ (-L) * δ = δ ^ (-L) * δ ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = δ ^ (-L + 1) := by rw [← Real.rpow_add hδ]
                _ = δ ^ (-(L - 1)) := by congr 1; ring
            rw [neg_trainingLossGrad_eq_grad_ncf_sub_lossResidual hH x y ℓ (δ • s_q s)]
            dsimp only [N]
            rw [euler_gradient_smul hN_hom hδ (s_q s)]
            conv_lhs => rw [inner_sub_right, real_inner_smul_right]
            conv_rhs =>
              rw [inner_sub_right, real_inner_smul_right,
                real_inner_smul_left (x := s_q s) (r := δ),
                real_inner_smul_left (x := s_q s) (r := δ)]
            calc ⟪s_q s, ∇ (neuralCorrelation H x y ℓ) (s_q s)⟫_ℝ -
                    δ ^ (-(L - 1)) * ⟪s_q s, lossResidual H x y ℓ (δ • s_q s)⟫_ℝ
                = (δ ^ (-L) * (δ * δ ^ (L - 1))) *
                      ⟪s_q s, ∇ (neuralCorrelation H x y ℓ) (s_q s)⟫_ℝ -
                    (δ ^ (-L) * δ) * ⟪s_q s, lossResidual H x y ℓ (δ • s_q s)⟫_ℝ := by
                  rw [hinv_cancel, one_mul, hpow2]
              _ = δ ^ (-L) *
                    (δ ^ (L - 1) * (δ * ⟪s_q s, ∇ (neuralCorrelation H x y ℓ) (s_q s)⟫_ℝ) -
                      δ * ⟪s_q s, lossResidual H x y ℓ (δ • s_q s)⟫_ℝ) := by ring
          have hrad_le : ⟪δ • s_q s, -trainingLossGrad H x y ℓ (δ • s_q s)⟫_ℝ ≤
              L * N (δ • s_q s) :=
            inner_neg_trainingLossGrad_le hH hℓ x (δ • s_q s)
          have hinner_le :
              ⟪s_q s, ∇ N (s_q s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s)⟫_ℝ ≤
                L * N wstar * ‖s_q s‖ ^ L := by
            have hN_scale : N (δ • s_q s) = δ ^ L * N (s_q s) := hN_hom hδ (s_q s)
            have hN_le : N (s_q s) ≤ N wstar * ‖s_q s‖ ^ L := by
              rw [hN_sq, mul_comm]
              exact mul_le_mul_of_nonneg_right hN_us (Real.rpow_nonneg hsq_p.le _)
            have h1 : δ ^ (-L) * (L * N (δ • s_q s)) = L * N (s_q s) := by
              calc δ ^ (-L) * (L * N (δ • s_q s))
                  = δ ^ (-L) * (L * (δ ^ L * N (s_q s))) := by rw [hN_scale]
                _ = (δ ^ (-L) * δ ^ L) * (L * N (s_q s)) := by ring
                _ = 1 * (L * N (s_q s)) := by
                    rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
                _ = L * N (s_q s) := one_mul _
            calc ⟪s_q s, ∇ N (s_q s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s)⟫_ℝ
                = δ ^ (-L) * ⟪δ • s_q s, -trainingLossGrad H x y ℓ (δ • s_q s)⟫_ℝ := hinner_eq
              _ ≤ δ ^ (-L) * (L * N (δ • s_q s)) :=
                  mul_le_mul_of_nonneg_left hrad_le (Real.rpow_nonneg hδ.le _)
              _ = L * N (s_q s) := h1
              _ ≤ L * (N wstar * ‖s_q s‖ ^ L) := mul_le_mul_of_nonneg_left hN_le hL_pos.le
              _ = L * N wstar * ‖s_q s‖ ^ L := by ring
          have hmul_le := mul_le_mul_of_nonneg_right hinner_le
            (Real.rpow_nonneg hsq_p.le (-L))
          have hpow_negL : ‖s_q s‖ ^ L * ‖s_q s‖ ^ (-L) = 1 := by
            rw [← Real.rpow_add hsq_p, add_neg_cancel, Real.rpow_zero]
          have h2 : ‖s_q s‖ ^ (-L) *
              ⟪s_q s, ∇ N (s_q s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s)⟫_ℝ ≤
              L * N wstar := by
            calc ‖s_q s‖ ^ (-L) *
                  ⟪s_q s, ∇ N (s_q s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s)⟫_ℝ
                = ⟪s_q s, ∇ N (s_q s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s)⟫_ℝ *
                    ‖s_q s‖ ^ (-L) := mul_comm _ _
              _ ≤ (L * N wstar * ‖s_q s‖ ^ L) * ‖s_q s‖ ^ (-L) := hmul_le
              _ = L * N wstar * (‖s_q s‖ ^ L * ‖s_q s‖ ^ (-L)) := by ring
              _ = L * N wstar := by rw [hpow_negL, mul_one]
          have h3 := mul_le_mul_of_nonneg_left h2 hLm2_pos.le
          nlinarith only [h3]
      have hcmp := image_le_of_deriv_right_le_deriv_boundary hlb_cont hlb_d
        (by simp [lb]) hφ_cont hφ_d hderiv_le ⟨ht.1, le_rfl⟩
      have hφ0_ge : η⁻¹ ≤ φ 0 := by
        rw [hφ_eq 0 ⟨le_rfl, ht.1⟩]
        have hsq0_eq : ‖s_q 0‖ = δ⁻¹ * ‖a‖ := by
          dsimp [s_q, q]
          rw [zero_div, gfSol_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
        have hsq0_pos : 0 < ‖s_q 0‖ := hsq_pos 0 ⟨le_rfl, ht.1⟩
        have hsq0_le : ‖s_q 0‖ ≤ η ^ (1 / (L - 2)) := by
          rw [hsq0_eq]
          calc δ⁻¹ * ‖a‖ ≤ δ⁻¹ * (δ * η ^ (1 / (L - 2))) :=
                mul_le_mul_of_nonneg_left ha_norm (inv_nonneg.mpr hδ.le)
            _ = η ^ (1 / (L - 2)) := by field_simp [hδ.ne']
        have hpow_le : ‖s_q 0‖ ^ (L - 2) ≤ η := by
          have h1 := Real.rpow_le_rpow hsq0_pos.le hsq0_le hLm2_pos.le
          rwa [← Real.rpow_mul hη_pos.le, one_div_mul_cancel hLm2_pos.ne', Real.rpow_one] at h1
        rw [Real.rpow_neg hsq0_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hsq0_pos _) hpow_le
      have hlow : (1 - t * r) / η ≤ ‖s_q t‖ ^ (-(L - 2)) := by
        have h1 : (1 - t * r) / η = η⁻¹ - t * (L * (L - 2) * N wstar) := by
          dsimp [r]; field_simp [hη_pos.ne']
        rw [← hφ_eq t ⟨ht.1, le_rfl⟩]
        dsimp [lb] at hcmp
        linarith only [h1, hφ0_ge, hcmp]
      have hsqt_pos : 0 < ‖s_q t‖ := hsq_pos t ⟨ht.1, le_rfl⟩
      have hinv : ‖s_q t‖ ^ (L - 2) ≤ η / (1 - t * r) := by
        have hinv_eq : ((1 - t * r) / η)⁻¹ = η / (1 - t * r) := by field_simp
        have hneg_eq : (‖s_q t‖ ^ (-(L - 2)))⁻¹ = ‖s_q t‖ ^ (L - 2) := by
          rw [Real.rpow_neg hsqt_pos.le, inv_inv]
        rw [← hneg_eq, ← hinv_eq]
        exact inv_anti₀ (div_pos hden_t hη_pos) hlow
      have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hsqt_pos.le _) hinv
        (one_div_pos.mpr hLm2_pos).le
      rwa [← Real.rpow_mul hsqt_pos.le, mul_one_div_cancel hLm2_pos.ne', Real.rpow_one] at hrp
    let e : ℝ → EuclideanSpace ℝ (Fin k) := fun s ↦ s_q s - z s
    let V : ℝ → ℝ := fun s ↦ ‖e s‖
    let b_c : ℝ := η * L * (L - 1) * N wstar
    let g_fn : ℝ → ℝ := fun s ↦ b_c / (1 - s * r)
    let h_fn : ℝ → ℝ := fun s ↦ β * δ ^ L * g_rad s ^ (2 * L - 1)
    have hV_cont : ContinuousOn V (Icc 0 T₁) := (he_cont.mono hsub_icc).norm
    have hV_d : ∀ s ∈ Ico 0 T₁, HasDerivWithinAt V
        (NormedSpace.normTangentPos (e s)
          (∇ N (s_q s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s) - ∇ N (z s)))
        (Ici s) s := fun s hs ↦ by
      have hsT : s ∈ Ico 0 T_cap := ⟨hs.1, hs.2.trans_le hT₁.2⟩
      exact ODE.hasDerivWithinAt_norm ((hsq_deriv s hsT).sub (hz_deriv s hsT))
    have hg_fn_cont : ContinuousOn g_fn (Icc 0 T₁) :=
      continuousOn_const.div (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
        fun s hs ↦ (hden_pos s (hsub_icc hs)).ne'
    have hh_fn_cont : ContinuousOn h_fn (Icc 0 T₁) := by
      refine continuousOn_const.mul ((hg_cont.mono hsub_icc).rpow_const fun s hs ↦ Or.inl ?_)
      exact (Real.rpow_pos_of_pos (div_pos hη_pos (hden_pos s (hsub_icc hs))) _).ne'
    have hV_le : ∀ s ∈ Ico 0 T₁,
        NormedSpace.normTangentPos (e s)
            (∇ N (s_q s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s) - ∇ N (z s)) ≤
          g_fn s * V s + h_fn s := fun s hs ↦ by
      have hsT : s ∈ Icc 0 T₁ := Ico_subset_Icc_self hs
      have hs_cap : s ∈ Icc 0 T_cap := hsub_icc hsT
      have hden_s : 0 < 1 - s * r := hden_pos s hs_cap
      have hg_s_pos : 0 < g_rad s := Real.rpow_pos_of_pos (div_pos hη_pos hden_s) _
      have hres : ‖δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s)‖ ≤ h_fn s := by
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _)]
        have hsq_bd := hsq_norm_le s hsT
        have h2Lm1_nn : 0 ≤ 2 * L - 1 := by linarith only [hL]
        have hnorm_mul : ‖δ • s_q s‖ = δ * ‖s_q s‖ := by
          rw [norm_smul, Real.norm_of_nonneg hδ.le]
        have hpow_le : (δ * ‖s_q s‖) ^ (2 * L - 1) ≤ (δ * g_rad s) ^ (2 * L - 1) :=
          Real.rpow_le_rpow (mul_nonneg hδ.le (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hsq_bd hδ.le) h2Lm1_nn
        have hδ_exp : δ ^ (-(L - 1)) * δ ^ (2 * L - 1) = δ ^ L := by
          rw [← Real.rpow_add hδ]; congr 1; ring
        calc δ ^ (-(L - 1)) * ‖lossResidual H x y ℓ (δ • s_q s)‖
            ≤ δ ^ (-(L - 1)) * (β * ‖δ • s_q s‖ ^ (2 * L - 1)) :=
              mul_le_mul_of_nonneg_left (hβ_bd _) (Real.rpow_nonneg hδ.le _)
          _ ≤ δ ^ (-(L - 1)) * (β * (δ * g_rad s) ^ (2 * L - 1)) := by
              rw [hnorm_mul]; gcongr
          _ = β * (δ ^ (-(L - 1)) * δ ^ (2 * L - 1)) * g_rad s ^ (2 * L - 1) := by
              rw [Real.mul_rpow hδ.le hg_s_pos.le]; ring
          _ = h_fn s := by rw [hδ_exp]
      by_cases he0 : e s = 0
      · have hqz : s_q s = z s := sub_eq_zero.mp he0
        have hdiff_eq :
            ∇ N (s_q s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s) - ∇ N (z s) =
              -(δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s)) := by
          rw [hqz]; abel
        rw [he0, NormedSpace.normTangentPos_zero_left, hdiff_eq, norm_neg]
        dsimp [V]; rw [he0, norm_zero, mul_zero, zero_add]; exact hres
      · rw [ODE.normTangentPos_eq_inner_div_norm he0 _]
        have hsq_ne_s := hsq_ne s hs_cap
        have hsq_pos : 0 < ‖s_q s‖ := norm_pos_iff.mpr hsq_ne_s
        let u_s : EuclideanSpace ℝ (Fin k) := ‖s_q s‖⁻¹ • s_q s
        have hu_s : ‖u_s‖ = 1 := by
          dsimp [u_s]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsq_pos.le),
            inv_mul_cancel₀ hsq_pos.ne']
        have hinner_u : 1 - γ ≤ ⟪u_s, wstar⟫_ℝ := by
          rw [real_inner_comm]; exact hcone_clo s hsT
        have hcone_s := hinn_cone u_s hu_s hinner_u ‖s_q s‖ (g_rad s) (norm_nonneg _)
          (hsq_norm_le s hsT)
        have htu_eq : ‖s_q s‖ • u_s = s_q s := by
          dsimp [u_s]; rw [smul_smul, mul_inv_cancel₀ hsq_pos.ne', one_smul]
        have htw_eq : g_rad s • wstar = z s := rfl
        rw [htu_eq, htw_eq] at hcone_s
        have hg_Lm2 : g_rad s ^ (L - 2) = η / (1 - s * r) := by
          dsimp [g_rad]
          rw [← Real.rpow_mul (div_pos hη_pos hden_s).le, one_div_mul_cancel hLm2_pos.ne',
            Real.rpow_one]
        have hcoef_eq : L * (L - 1) * N wstar * g_rad s ^ (L - 2) = g_fn s := by
          rw [hg_Lm2]; dsimp [g_fn, b_c]; ring
        have hleft : ⟪e s, ∇ N (s_q s) - ∇ N (z s)⟫_ℝ ≤ g_fn s * ‖e s‖ ^ 2 := by
          rw [real_inner_comm, ← hcoef_eq]; exact hcone_s
        have hcs : -⟪e s, δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s)⟫_ℝ ≤
            ‖e s‖ * h_fn s := by
          have h1 := neg_le_abs (⟪e s, δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s)⟫_ℝ)
          have h2 := abs_real_inner_le_norm (e s)
            (δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s))
          exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left hres (norm_nonneg _))
        have hsplit_vf :
            ∇ N (s_q s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s) - ∇ N (z s) =
              (∇ N (s_q s) - ∇ N (z s)) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s) := by
          abel
        have hnum : ⟪e s, ∇ N (s_q s) - δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s) -
              ∇ N (z s)⟫_ℝ ≤
            ‖e s‖ * (g_fn s * V s + h_fn s) := by
          rw [hsplit_vf, inner_sub_right]
          calc ⟪e s, ∇ N (s_q s) - ∇ N (z s)⟫_ℝ -
                  ⟪e s, δ ^ (-(L - 1)) • lossResidual H x y ℓ (δ • s_q s)⟫_ℝ
              ≤ g_fn s * ‖e s‖ ^ 2 + ‖e s‖ * h_fn s := by linarith only [hleft, hcs]
            _ = ‖e s‖ * (g_fn s * V s + h_fn s) := by dsimp [V]; ring
        have he_pos : 0 < ‖e s‖ := norm_pos_iff.mpr he0
        exact (div_le_iff₀ he_pos).mpr (by rw [mul_comm] at hnum; exact hnum)
    have hgron := gronwall_linear_inhomog hT₁.1 hV_cont hV_d hg_fn_cont hh_fn_cont hV_le
    refine fun t ht ↦ ⟨hcone_clo t ht, hsq_norm_le t ht, ?_⟩
    have hgt := hgron t ht
    dsimp only at hgt
    have ht_cap : t ∈ Icc 0 T_cap := hsub_icc ht
    have hP_eq : ∀ τ ∈ Icc 0 t,
        Real.exp (-∫ x in (0 : ℝ)..τ, g_fn x) = (1 - τ * r) ^ ((L - 1) / (L - 2)) :=
      fun τ hτ ↦ by
        have hτ_lt : τ < 1 / r := by
          have hτ_cap : τ ∈ Icc 0 T_cap := ⟨hτ.1, hτ.2.trans ht_cap.2⟩
          rw [lt_div_iff₀ hr_pos]
          linarith only [hden_pos τ hτ_cap]
        have heq_g : (fun x ↦ g_fn x) = fun x ↦ b_c / (1 - r * x) := by
          funext x; dsimp [g_fn]; ring
        rw [heq_g, exp_neg_integral_div_one_sub hr_pos b_c ⟨hτ.1, hτ_lt⟩]
        have hbr : b_c / r = (L - 1) / (L - 2) := by
          have hN_ne : N wstar ≠ 0 := hNpos.ne'
          dsimp [b_c, r]; field_simp [hη_pos.ne', hL_pos.ne', hLm2_pos.ne', hN_ne]
        rw [hbr, mul_comm τ r]
    have hint_bd : ∫ τ in (0 : ℝ)..t, Real.exp (-∫ x in (0 : ℝ)..τ, g_fn x) * h_fn τ ≤
        (β * η ^ ((2 * L - 1) / (L - 2)) * δ ^ L) *
          ((1 / (2 * r)) * (L - 2) * (1 - t * r) ^ (-(2 / (L - 2)))) := by
      let c_int : ℝ := β * η ^ ((2 * L - 1) / (L - 2)) * δ ^ L
      have hc_nn : 0 ≤ c_int := by positivity
      have heq_integrand : EqOn (fun τ ↦ Real.exp (-∫ x in (0 : ℝ)..τ, g_fn x) * h_fn τ)
          (fun τ ↦ c_int * (1 - τ * r) ^ (-(L / (L - 2)))) (uIcc 0 t) := fun τ hτ ↦ by
        rw [uIcc_of_le ht.1] at hτ
        have hτ_cap : τ ∈ Icc 0 T_cap := ⟨hτ.1, hτ.2.trans ht_cap.2⟩
        have hden_τ : 0 < 1 - τ * r := hden_pos τ hτ_cap
        dsimp only
        rw [hP_eq τ hτ]
        dsimp [h_fn]
        rw [hg_rad_eq τ hτ_cap, Real.mul_rpow (Real.rpow_nonneg hη_pos.le _)
          (Real.rpow_nonneg hden_τ.le _), ← Real.rpow_mul hη_pos.le,
          ← Real.rpow_mul hden_τ.le]
        have hpow_comb : (1 - τ * r) ^ ((L - 1) / (L - 2)) *
            (1 - τ * r) ^ (-(1 / (L - 2)) * (2 * L - 1)) =
            (1 - τ * r) ^ (-(L / (L - 2))) := by
          rw [← Real.rpow_add hden_τ]
          congr 1; field_simp [hLm2_pos.ne']; ring
        have hη_exp : 1 / (L - 2) * (2 * L - 1) = (2 * L - 1) / (L - 2) := by ring
        rw [hη_exp]
        calc (1 - τ * r) ^ ((L - 1) / (L - 2)) *
              (β * δ ^ L * (η ^ ((2 * L - 1) / (L - 2)) *
                (1 - τ * r) ^ (-(1 / (L - 2)) * (2 * L - 1))))
            = c_int * ((1 - τ * r) ^ ((L - 1) / (L - 2)) *
                (1 - τ * r) ^ (-(1 / (L - 2)) * (2 * L - 1))) := by dsimp [c_int]; ring
          _ = c_int * (1 - τ * r) ^ (-(L / (L - 2))) := by rw [hpow_comb]
      rw [intervalIntegral.integral_congr heq_integrand, intervalIntegral.integral_const_mul]
      let F : ℝ → ℝ := fun τ ↦ ((L - 2) / (2 * r)) * (1 - τ * r) ^ (-(2 / (L - 2)))
      have hF : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt F ((1 - τ * r) ^ (-(L / (L - 2)))) τ :=
        fun τ hτ ↦ by
          rw [uIcc_of_le ht.1] at hτ
          have hden_τ : 0 < 1 - τ * r := hden_pos τ ⟨hτ.1, hτ.2.trans ht_cap.2⟩
          have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x * r) (-r) τ := by
            have h1 := ((hasDerivAt_id' τ).mul_const r).const_sub (1 : ℝ)
            simpa only [one_mul, zero_sub] using h1
          have hrp := (Real.hasDerivAt_rpow_const (x := 1 - τ * r) (p := -(2 / (L - 2)))
            (Or.inl hden_τ.ne')).comp τ hlin
          refine (hrp.const_mul ((L - 2) / (2 * r))).congr_deriv ?_
          have hexp : -(2 / (L - 2)) - 1 = -(L / (L - 2)) := by
            field_simp [hLm2_pos.ne']; ring
          rw [hexp]
          have hcoeff : (L - 2) / (2 * r) * (-(2 / (L - 2)) * -r) = 1 := by
            field_simp [hr_pos.ne', hLm2_pos.ne']
          calc ((L - 2) / (2 * r)) *
                  (-(2 / (L - 2)) * (1 - τ * r) ^ (-(L / (L - 2))) * -r)
              = ((L - 2) / (2 * r) * (-(2 / (L - 2)) * -r)) *
                  (1 - τ * r) ^ (-(L / (L - 2))) := by ring
            _ = (1 - τ * r) ^ (-(L / (L - 2))) := by rw [hcoeff, one_mul]
      have hint_cont : ContinuousOn (fun τ ↦ (1 - τ * r) ^ (-(L / (L - 2)))) (uIcc 0 t) := by
        rw [uIcc_of_le ht.1]
        exact (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).rpow_const
          fun τ hτ ↦ Or.inl (hden_pos τ ⟨hτ.1, hτ.2.trans ht_cap.2⟩).ne'
      have hF_int := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (hint_cont.intervalIntegrable)
      rw [hF_int]
      have hF0 : 0 ≤ F 0 := by
        dsimp [F]; rw [zero_mul, sub_zero, Real.one_rpow, mul_one]; positivity
      have hFt : F t - F 0 ≤ (1 / (2 * r)) * (L - 2) * (1 - t * r) ^ (-(2 / (L - 2))) := by
        dsimp [F] at hF0 ⊢
        calc ((L - 2) / (2 * r)) * (1 - t * r) ^ (-(2 / (L - 2))) - F 0
            ≤ ((L - 2) / (2 * r)) * (1 - t * r) ^ (-(2 / (L - 2))) := sub_le_self _ hF0
          _ = (1 / (2 * r)) * (L - 2) * (1 - t * r) ^ (-(2 / (L - 2))) := by ring
      exact mul_le_mul_of_nonneg_left hFt hc_nn
    have hden_t : 0 < 1 - t * r := hden_pos t ht_cap
    have hden_t1 : 1 - t * r ≤ 1 := hden_le1 t ht_cap
    have hPt_inv : (Real.exp (-∫ x in (0 : ℝ)..t, g_fn x))⁻¹ =
        (1 - t * r) ^ (-((L - 1) / (L - 2))) := by
      rw [hP_eq t ⟨ht.1, le_rfl⟩, Real.rpow_neg hden_t.le]
    have hpow_le_L1 : (1 - t * r) ^ (-((L - 1) / (L - 2))) ≤
        (1 - t * r) ^ (-((L + 1) / (L - 2))) := by
      refine Real.rpow_le_rpow_of_exponent_ge hden_t hden_t1 ?_
      have h1 : (L - 1) / (L - 2) ≤ (L + 1) / (L - 2) :=
        div_le_div_of_nonneg_right (by linarith only) hLm2_pos.le
      linarith only [h1]
    have hpow_prod : (1 - t * r) ^ (-((L - 1) / (L - 2))) * (1 - t * r) ^ (-(2 / (L - 2))) =
        (1 - t * r) ^ (-((L + 1) / (L - 2))) := by
      rw [← Real.rpow_add hden_t]
      congr 1; field_simp [hLm2_pos.ne']; ring
    have hη_cancel : (β * η ^ ((2 * L - 1) / (L - 2)) * δ ^ L) * ((1 / (2 * r)) * (L - 2)) =
        β * η ^ ((L + 1) / (L - 2)) / (2 * L * N wstar) * δ ^ L := by
      have hη_eq : η ^ ((2 * L - 1) / (L - 2)) * η⁻¹ = η ^ ((L + 1) / (L - 2)) := by
        rw [← Real.rpow_neg_one η, ← Real.rpow_add hη_pos]
        congr 1; field_simp [hLm2_pos.ne']; ring
      dsimp [r, N]
      calc (β * η ^ ((2 * L - 1) / (L - 2)) * δ ^ L) *
              (1 / (2 * (η * L * (L - 2) * neuralCorrelation H x y ℓ wstar)) * (L - 2))
          = β * (η ^ ((2 * L - 1) / (L - 2)) * η⁻¹) /
              (2 * L * neuralCorrelation H x y ℓ wstar) * δ ^ L := by
              field_simp [hη_pos.ne', hL_pos.ne', hLm2_pos.ne', hNpos.ne']
        _ = β * η ^ ((L + 1) / (L - 2)) / (2 * L * neuralCorrelation H x y ℓ wstar) * δ ^ L := by
            rw [hη_eq]
    have hV0_eq : V 0 = ‖δ⁻¹ • a - η ^ (1 / (L - 2)) • wstar‖ := by
      dsimp [V, e, s_q, z, q]
      rw [zero_div, gfSol_zero, zero_mul, sub_zero, div_one]
    have hmul_V0 : (1 - t * r) ^ (-((L - 1) / (L - 2))) * V 0 ≤
        (1 - t * r) ^ (-((L + 1) / (L - 2))) * V 0 :=
      mul_le_mul_of_nonneg_right hpow_le_L1 (norm_nonneg _)
    have hmul_int : (1 - t * r) ^ (-((L - 1) / (L - 2))) *
          ∫ τ in (0 : ℝ)..t, Real.exp (-∫ x in (0 : ℝ)..τ, g_fn x) * h_fn τ ≤
        (1 - t * r) ^ (-((L + 1) / (L - 2))) *
          (β * η ^ ((L + 1) / (L - 2)) / (2 * L * N wstar) * δ ^ L) := by
      calc (1 - t * r) ^ (-((L - 1) / (L - 2))) *
              ∫ τ in (0 : ℝ)..t, Real.exp (-∫ x in (0 : ℝ)..τ, g_fn x) * h_fn τ
          ≤ (1 - t * r) ^ (-((L - 1) / (L - 2))) *
              ((β * η ^ ((2 * L - 1) / (L - 2)) * δ ^ L) *
                ((1 / (2 * r)) * (L - 2) * (1 - t * r) ^ (-(2 / (L - 2))))) :=
            mul_le_mul_of_nonneg_left hint_bd (Real.rpow_nonneg hden_t.le _)
        _ = ((1 - t * r) ^ (-((L - 1) / (L - 2))) * (1 - t * r) ^ (-(2 / (L - 2)))) *
              ((β * η ^ ((2 * L - 1) / (L - 2)) * δ ^ L) * ((1 / (2 * r)) * (L - 2))) := by ring
        _ = (1 - t * r) ^ (-((L + 1) / (L - 2))) *
              (β * η ^ ((L + 1) / (L - 2)) / (2 * L * N wstar) * δ ^ L) := by
            rw [hpow_prod, hη_cancel]
    calc ‖s_q t - z t‖ = V t := rfl
      _ ≤ (Real.exp (-∫ x in (0 : ℝ)..t, g_fn x))⁻¹ *
            (V 0 + ∫ τ in (0 : ℝ)..t, Real.exp (-∫ x in (0 : ℝ)..τ, g_fn x) * h_fn τ) := hgt
      _ = (1 - t * r) ^ (-((L - 1) / (L - 2))) * V 0 +
            (1 - t * r) ^ (-((L - 1) / (L - 2))) *
              ∫ τ in (0 : ℝ)..t, Real.exp (-∫ x in (0 : ℝ)..τ, g_fn x) * h_fn τ := by
          rw [hPt_inv, mul_add]
      _ ≤ (1 - t * r) ^ (-((L + 1) / (L - 2))) * V 0 +
            (1 - t * r) ^ (-((L + 1) / (L - 2))) *
              (β * η ^ ((L + 1) / (L - 2)) / (2 * L * N wstar) * δ ^ L) :=
          add_le_add hmul_V0 hmul_int
      _ = C_err / (1 - t * r) ^ ((L + 1) / (L - 2)) := by
          rw [hV0_eq, Real.rpow_neg hden_t.le]
          calc ((1 - t * r) ^ ((L + 1) / (L - 2)))⁻¹ *
                  ‖δ⁻¹ • a - η ^ (1 / (L - 2)) • wstar‖ +
                ((1 - t * r) ^ ((L + 1) / (L - 2)))⁻¹ *
                  (β * η ^ ((L + 1) / (L - 2)) / (2 * L * N wstar) * δ ^ L)
              = C_err * ((1 - t * r) ^ ((L + 1) / (L - 2)))⁻¹ := by dsimp [C_err, N]; ring
            _ = C_err / (1 - t * r) ^ ((L + 1) / (L - 2)) := (div_eq_mul_inv _ _).symm
  have h0_cone_eq : ‖s_q 0‖⁻¹ • s_q 0 = ‖a‖⁻¹ • a := by
    dsimp [s_q, q]
    rw [zero_div, gfSol_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), smul_smul]
    congr 1; field_simp [hδ.ne', (norm_pos_iff.mpr ha).ne']
  have h0_cone_lt : 1 - γ < ⟪wstar, ‖s_q 0‖⁻¹ • s_q 0⟫_ℝ := by rwa [h0_cone_eq]
  let S : Set ℝ := {t ∈ Icc 0 T_cap | ⟪wstar, ‖s_q t‖⁻¹ • s_q t⟫_ℝ ≤ 1 - γ}
  have hS_empty : S = ∅ := by
    by_contra hne
    obtain ⟨t', ht'⟩ := nonempty_iff_ne_empty.mpr hne
    have hS_closed : IsClosed S :=
      (continuousOn_const.inner hu_cont).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Iic (a := 1 - γ))
    let Tbar := sInf S
    have hmem : Tbar ∈ S := hS_closed.csInf_mem ⟨t', ht'⟩ ⟨0, fun _ h ↦ h.1.1⟩
    have hstrict_Tbar : ∀ s ∈ Ico 0 Tbar, 1 - γ < ⟪wstar, ‖s_q s‖⁻¹ • s_q s⟫_ℝ :=
      fun s hs ↦ by
        by_contra hnot
        have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnot⟩
        exact (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hsS)
    have hres := hsub hmem.1 hstrict_Tbar h0_cone_lt.le Tbar ⟨hmem.1.1, le_rfl⟩
    have hden_bar : 0 < 1 - Tbar * r := hden_pos Tbar hmem.1
    have hden_le_cap : 1 - T_cap * r ≤ 1 - Tbar * r := by
      have hmul : Tbar * r ≤ T_cap * r := mul_le_mul_of_nonneg_right hmem.1.2 hr_pos.le
      linarith only [hmul]
    have hpow_bar : (1 - T_cap * r) ^ (L / (L - 2)) ≤ (1 - Tbar * r) ^ (L / (L - 2)) :=
      Real.rpow_le_rpow (hden_pos T_cap ⟨hT_nn, le_rfl⟩).le hden_le_cap (by positivity)
    have herr_lt : C_err < γ * η ^ (1 / (L - 2)) * (1 - Tbar * r) ^ (L / (L - 2)) := by
      calc C_err < γ * η ^ (1 / (L - 2)) * (1 - T_cap * r) ^ (L / (L - 2)) := hsmall
        _ ≤ γ * η ^ (1 / (L - 2)) * (1 - Tbar * r) ^ (L / (L - 2)) := by gcongr
    have he_lt : ‖s_q Tbar - z Tbar‖ < γ * g_rad Tbar := by
      have hdiv_lt : C_err / (1 - Tbar * r) ^ ((L + 1) / (L - 2)) <
          γ * η ^ (1 / (L - 2)) * (1 - Tbar * r) ^ (L / (L - 2)) /
            (1 - Tbar * r) ^ ((L + 1) / (L - 2)) :=
        div_lt_div_of_pos_right herr_lt (Real.rpow_pos_of_pos hden_bar _)
      have hrhs_eq : γ * η ^ (1 / (L - 2)) * (1 - Tbar * r) ^ (L / (L - 2)) /
            (1 - Tbar * r) ^ ((L + 1) / (L - 2)) =
          γ * g_rad Tbar := by
        calc γ * η ^ (1 / (L - 2)) * (1 - Tbar * r) ^ (L / (L - 2)) /
              (1 - Tbar * r) ^ ((L + 1) / (L - 2))
            = γ * η ^ (1 / (L - 2)) * ((1 - Tbar * r) ^ (L / (L - 2)) *
                (1 - Tbar * r) ^ (-((L + 1) / (L - 2)))) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg hden_bar.le]; ring
          _ = γ * η ^ (1 / (L - 2)) * (1 - Tbar * r) ^ (-(1 / (L - 2))) := by
              rw [← Real.rpow_add hden_bar]; congr 2; field_simp [hLm2_pos.ne']; ring
          _ = γ * g_rad Tbar := by rw [hg_rad_eq Tbar hmem.1]; ring
      exact hres.2.2.trans_lt (hrhs_eq ▸ hdiv_lt)
    have hinner_e : |⟪wstar, s_q Tbar - z Tbar⟫_ℝ| ≤ ‖s_q Tbar - z Tbar‖ := by
      simpa only [hwstar, one_mul] using abs_real_inner_le_norm wstar (s_q Tbar - z Tbar)
    have hinner_z : ⟪wstar, z Tbar⟫_ℝ = g_rad Tbar := by
      dsimp [z]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hwstar, one_pow, mul_one]
    have hinner_sq : (1 - γ) * g_rad Tbar < ⟪wstar, s_q Tbar⟫_ℝ := by
      have hid : s_q Tbar = z Tbar + (s_q Tbar - z Tbar) := by abel
      rw [hid, inner_add_right, hinner_z]
      have h1 := (abs_le.mp hinner_e).1
      linarith only [he_lt, h1]
    have h1mg_nn : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
    have hsq_pos_bar : 0 < ‖s_q Tbar‖ := norm_pos_iff.mpr (hsq_ne Tbar hmem.1)
    have hnum_gt : (1 - γ) * ‖s_q Tbar‖ < ⟪wstar, s_q Tbar⟫_ℝ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hres.2.1 h1mg_nn) hinner_sq
    have hratio : 1 - γ < ⟪wstar, ‖s_q Tbar‖⁻¹ • s_q Tbar⟫_ℝ := by
      rw [real_inner_smul_right, inv_mul_eq_div, lt_div_iff₀ hsq_pos_bar]
      exact hnum_gt
    exact (not_le_of_gt hratio) hmem.2
  have hstrict_all : ∀ s ∈ Ico 0 T_cap, 1 - γ < ⟪wstar, ‖s_q s‖⁻¹ • s_q s⟫_ℝ :=
    fun s hs ↦ by
      by_contra hle
      have hsS : s ∈ S := ⟨Ico_subset_Icc_self hs, not_lt.mp hle⟩
      rw [hS_empty] at hsS
      exact hsS
  have hres := hsub ⟨hT_nn, le_rfl⟩ hstrict_all h0_cone_lt.le
  intro t ht
  have hnotS : t ∉ S := by rw [hS_empty]; exact notMem_empty t
  have hcone_lt : 1 - γ < ⟪wstar, ‖s_q t‖⁻¹ • s_q t⟫_ℝ := by
    by_contra hle
    exact hnotS ⟨ht, not_lt.mp hle⟩
  exact ⟨hcone_lt, (hres t ht).2.1, (hres t ht).2.2⟩

end DeepHomogCore

end Papers.arxiv_2502_15952
