module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junde Wu, Hao Xu, Yuehong Zhuang, "Analysis
   of a nonlinear free boundary problem modeling the radial growth of two-layer tumors",
   arXiv:2501.04212, https://arxiv.org/abs/2501.04212v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04212.AuxShootingVariation

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Auxiliary `K`-Variation, Rescaled Linearized BVP `(4.13)`–`(4.15)`, and Monotonicity in `K`

Formalizes the rescaled auxiliary BVP `(4.13)`, the one-sided (`K = 0`) and two-sided (`K > 0`)
`K`-derivatives of `auxEta` and `auxScaledProfile`, joint `(K, s)` continuity of `∂_K 𝒰`, the
linearized variation problem `(4.14)`–`(4.15)` (`aux_K_variation`, including Erratum 5 at `K = 0`
where `∂_K 𝒰 ≡ 0` on `[η, 1]` and `∂_K 𝒰 < 0` on `(η, 1)` for `K > 0`), and strict monotonicity
of `auxCoreRadius` and `auxEta` in `K` for `arXiv:2501.04212v1`.

## Source correspondence

- `main.tex`, Section 4 (`(4.13)`–`(4.15)` in Lemma 4.2 proof).

## Formalization Notes

- At `K = 0`, `(4.15)` still asserts `v(s) = ∂𝒰/∂K < 0` on `(η, 1)`; in fact `(4.14)` gives
  `v(η) = -0 · R² η ζ = 0` and `v(1) = 0`, so `v ≡ 0` identically on `[η, 1]` (`aux_K_variation`).
  Strict negativity `v(s) < 0` on `(η, 1)` holds for all `K ∈ (0, f(σ̂) / 3)`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff NNReal Interval

namespace Papers.arxiv_2501_04212

/-! ### 1. Rescaled Auxiliary BVP `(4.13)` -/

/-- Rescaled auxiliary proliferating-layer BVP `(4.13)` on `[η, 1]` for `R > R_c` and
`K ∈ [0, f(σ̂) / 3)`. -/
theorem auxScaledProfile_ode_and_bc {f : ℝ → ℝ} {σ₀ σHat σBar R K : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hR : criticalRadius f σ₀ σHat σBar < R) (hK0 : 0 ≤ K)
    (hK_lt : K < (1 / 3 : ℝ) * f σHat) :
    let η := auxEta f σ₀ σHat σBar R K
    let U := auxScaledProfile f σ₀ σHat σBar R K
    η ∈ Ioo (0 : ℝ) 1 ∧ ContDiffOn ℝ 2 U (Ici η) ∧ U 1 = σBar ∧ U η = σHat ∧
      HasDerivAt U (K * R ^ 2 * η) η ∧ deriv U η = K * R ^ 2 * η ∧
      ∀ s ∈ Ioo η 1, radialLaplacian U s = R ^ 2 * f (U s) := by
  dsimp only
  set ρ := auxCoreRadius f σ₀ σHat σBar R K
  set η := auxEta f σ₀ σHat σBar R K
  set U := auxScaledProfile f σ₀ σHat σBar R K
  have hη := auxEta_mem_Ioo hf h0Hat hHatBar hK0 hK_lt hR
  have hR_pos := (criticalRadius_pos hf h0Hat hHatBar).trans hR
  have hρ_pos := auxCoreRadius_pos_of_gt hf h0Hat hHatBar hK0 hK_lt hR
  have hηR := auxEta_mul_radius hf h0Hat hHatBar hR.le (K := K)
  have hU_eq : U = fun s ↦ shellFlow f σ₀ σHat ρ (K * ρ) (s * R) := by
    ext s; dsimp [U]
    rw [auxScaledProfile_eq_auxProfile, auxProfile_def, shellIVP_of_pos f σ₀ σHat hρ_pos]
  have hU_c2_ioi : ContDiffOn ℝ 2 U (Ioi 0) := by
    rw [hU_eq]
    exact (contDiffOn_shellFlow_Ioi hf σHat hρ_pos (K * ρ)).comp
      (contDiff_id.mul contDiff_const).contDiffOn fun s (hs : 0 < s) ↦ mul_pos hs hR_pos
  have hmul : HasDerivAt (fun s : ℝ ↦ s * R) R η := by
    simpa using (hasDerivAt_id' η).mul_const R
  have hd_eta : HasDerivAt U (K * R ^ 2 * η) η := by
    have hfl := (hasDerivAt_shellFlow hf σHat hρ_pos (mul_pos hη.1 hR_pos) (K * ρ)).comp η hmul
    have hfl' : HasDerivAt (fun s ↦ shellFlow f σ₀ σHat ρ (K * ρ) (s * R))
        (R * (shellFlowVec f σ₀ σHat ρ (K * ρ) (η * R)).2) η :=
      hfl.congr_deriv (mul_comm _ R)
    rw [hU_eq]
    refine hfl'.congr_deriv ?_
    rw [show η * R = ρ from hηR, shellFlowVec_snd_at_rho f σ₀ σHat hρ_pos (K * ρ),
      show ρ = η * R from hηR.symm]
    ring
  refine ⟨hη, hU_c2_ioi.mono (Ici_subset_Ioi.mpr hη.1),
    auxScaledProfile_at_one hf h0Hat hHatBar hK0 hK_lt hR.le,
    auxScaledProfile_at_eta hf h0Hat hHatBar hK0 hK_lt hR.le,
    hd_eta, hd_eta.deriv, fun s hs ↦ ?_⟩
  have hs0 : 0 < s := hη.1.trans hs.1
  have hsr0 : 0 < s * R := mul_pos hs0 hR_pos
  have hge : σ₀ ≤ U s :=
    h0Hat.le.trans (auxScaledProfile_ge_sigmaHat hf h0Hat hHatBar hK0 hK_lt hR.le hs.1.le)
  have h1 : ∀ t > 0, HasDerivAt U (R * (shellFlowVec f σ₀ σHat ρ (K * ρ) (t * R)).2) t := by
    intro t ht
    have hm : HasDerivAt (fun x : ℝ ↦ x * R) R t := by
      simpa using (hasDerivAt_id' t).mul_const R
    have hfl := (hasDerivAt_shellFlow hf σHat hρ_pos (mul_pos ht hR_pos) (K * ρ)).comp t hm
    change HasDerivAt (fun x ↦ shellFlow f σ₀ σHat ρ (K * ρ) (x * R))
      ((shellFlowVec f σ₀ σHat ρ (K * ρ) (t * R)).2 * R) t at hfl
    rw [hU_eq]; exact hfl.congr_deriv (mul_comm _ R)
  have h2_snd : HasDerivAt (fun x ↦ (shellFlowVec f σ₀ σHat ρ (K * ρ) x).2)
      (fExt f σ₀ (shellFlow f σ₀ σHat ρ (K * ρ) (s * R)) -
        (2 / (s * R)) * (shellFlowVec f σ₀ σHat ρ (K * ρ) (s * R)).2) (s * R) := by
    simpa [Function.comp_def, shellVec_def, shellFlow_def] using
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
        (p := shellFlowVec f σ₀ σHat ρ (K * ρ) (s * R))).comp_hasDerivAt (s * R)
        (hasDerivAt_shellFlowVec hf σHat hρ_pos hsr0 (K * ρ))
  have hms : HasDerivAt (fun t : ℝ ↦ t * R) R s := by
    simpa using (hasDerivAt_id' s).mul_const R
  have hd2 : HasDerivAt (deriv U)
      (R * ((fExt f σ₀ (shellFlow f σ₀ σHat ρ (K * ρ) (s * R)) -
        (2 / (s * R)) * (shellFlowVec f σ₀ σHat ρ (K * ρ) (s * R)).2) * R)) s := by
    have h_ev : deriv U =ᶠ[𝓝 s] fun t ↦ R * (shellFlowVec f σ₀ σHat ρ (K * ρ) (t * R)).2 :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs0) fun t ht ↦ (h1 t ht).deriv
    have hcomp := (h2_snd.comp s hms).const_mul R
    change HasDerivAt (fun t ↦ R * (shellFlowVec f σ₀ σHat ρ (K * ρ) (t * R)).2) _ s at hcomp
    exact hcomp.congr_of_eventuallyEq h_ev
  have hU_s : shellFlow f σ₀ σHat ρ (K * ρ) (s * R) = U s := congrFun hU_eq.symm s
  rw [radialLaplacian_def, hd2.deriv, (h1 s hs0).deriv, hU_s, fExt_eq_of_ge hge]
  field_simp [hs0.ne', hR_pos.ne']
  ring

/-! ### 2. Local Smooth `K`-Extensions and `K`-Differentiability -/

private lemma local_K_extension {f : ℝ → ℝ} {σ₀ σHat σBar R₀ K₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hR₀ : criticalRadius f σ₀ σHat σBar < R₀) (hK₀ : K₀ ∈ Ico 0 ((1 / 3 : ℝ) * f σHat)) :
    ∃ ρ_ext : ℝ → ℝ, ∃ δ > 0,
      ContDiffOn ℝ 1 ρ_ext (Ioo (K₀ - δ) (K₀ + δ)) ∧
      (∀ K ∈ Ioo (K₀ - δ) (K₀ + δ), 0 < ρ_ext K) ∧
      (∀ K ∈ Ioo (K₀ - δ) (K₀ + δ) ∩ Ici 0,
        auxCoreRadius f σ₀ σHat σBar R₀ K = ρ_ext K ∧
        auxEta f σ₀ σHat σBar R₀ K = ρ_ext K / R₀ ∧
        ∀ s > 0, auxScaledProfile f σ₀ σHat σBar R₀ K s =
          shellFlow f σ₀ σHat (ρ_ext K) (K * ρ_ext K) (s * R₀)) ∧
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
        (shellFlowVec f σ₀ σHat (ρ_ext p.1) (p.1 * ρ_ext p.1) (p.2 * R₀)).1)
        (Ioo (K₀ - δ) (K₀ + δ) ×ˢ Ioi 0) ∧
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
        R₀ * (shellFlowVec f σ₀ σHat (ρ_ext p.1) (p.1 * ρ_ext p.1) (p.2 * R₀)).2)
        (Ioo (K₀ - δ) (K₀ + δ) ×ˢ Ioi 0) := by
  set Rc := criticalRadius f σ₀ σHat σBar
  have hR₀_pos := (criticalRadius_pos hf h0Hat hHatBar).trans hR₀
  obtain ⟨φ, hφ_c1, hφ_eq⟩ := exists_contDiffAt_auxCoreRadius_eq hf h0Hat hHatBar hR₀ hK₀
  let ρ_ext : ℝ → ℝ := fun K ↦ φ (R₀, K)
  have hρ_c1 : ContDiffAt ℝ 1 ρ_ext K₀ :=
    hφ_c1.comp K₀ ((contDiffAt_const (c := R₀)).prodMk contDiffAt_id)
  have h_tend_K : Tendsto (fun K ↦ (R₀, K)) (𝓝[Ici 0] K₀) (𝓝[Ioi Rc ×ˢ Ici 0] (R₀, K₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousAt_const.prodMk continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun K hK ↦ ⟨hR₀, hK⟩)
  have h_ev_eq : (fun K ↦ auxCoreRadius f σ₀ σHat σBar R₀ K) =ᶠ[𝓝[Ici 0] K₀] ρ_ext :=
    h_tend_K.eventually hφ_eq
  have hρ_ext0 : 0 < ρ_ext K₀ := by
    rw [← h_ev_eq.self_of_nhdsWithin hK₀.1]
    exact auxCoreRadius_pos_of_gt hf h0Hat hHatBar hK₀.1 hK₀.2 hR₀
  obtain ⟨W, hW_mem, hW_c1⟩ := hρ_c1.contDiffOn le_rfl (by simp)
  have h_all : ∀ᶠ K in 𝓝 K₀, K ∈ W ∧ 0 < ρ_ext K ∧ (0 ≤ K → auxCoreRadius f σ₀ σHat σBar R₀ K =
      ρ_ext K) :=
    Filter.Eventually.and (show ∀ᶠ K in 𝓝 K₀, K ∈ W from hW_mem)
      ((hρ_c1.continuousAt.eventually (lt_mem_nhds hρ_ext0)).and
        (eventually_nhdsWithin_iff.mp h_ev_eq))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h_all
  have hdist_of_mem : ∀ {K}, K ∈ Ioo (K₀ - δ) (K₀ + δ) → dist K K₀ < δ := fun hK ↦ by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hK.1, hK.2]
  have hρ_on : ContDiffOn ℝ 1 ρ_ext (Ioo (K₀ - δ) (K₀ + δ)) :=
    hW_c1.mono fun K hK ↦ (hball (hdist_of_mem hK)).1
  have hV_on : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
      shellFlowVec f σ₀ σHat (ρ_ext p.1) (p.1 * ρ_ext p.1) (p.2 * R₀))
      (Ioo (K₀ - δ) (K₀ + δ) ×ˢ Ioi 0) :=
    (contDiffOn_shellFlowVec hf).comp (contDiffOn_const.prodMk
      ((hρ_on.comp contDiff_fst.contDiffOn
          fun (p : ℝ × ℝ) (hp : p ∈ Ioo (K₀ - δ) (K₀ + δ) ×ˢ Ioi 0) ↦ hp.1).prodMk
        ((contDiff_fst.contDiffOn.mul
          (hρ_on.comp contDiff_fst.contDiffOn
            fun (p : ℝ × ℝ) (hp : p ∈ Ioo (K₀ - δ) (K₀ + δ) ×ˢ Ioi 0) ↦ hp.1)).prodMk
          (contDiff_snd.contDiffOn.mul contDiffOn_const))))
      fun (p : ℝ × ℝ) hp ↦ ⟨mem_univ _, (hball (hdist_of_mem hp.1)).2.1,
        mem_univ _, mul_pos hp.2 hR₀_pos⟩
  refine ⟨ρ_ext, δ, hδ, hρ_on,
    fun K hK ↦ (hball (hdist_of_mem hK)).2.1,
    fun K ⟨hK, hK0⟩ ↦ ?_,
    contDiff_fst.comp_contDiffOn hV_on, contDiffOn_const.mul (contDiff_snd.comp_contDiffOn hV_on)⟩
  have hρK := (hball (hdist_of_mem hK)).2.2 hK0
  refine ⟨hρK, ?_, fun s _ ↦ ?_⟩
  · rw [auxEta_def, shootEta_def, ← auxCoreRadius_def, hρK]
  · have hρ_pos := (hball (hdist_of_mem hK)).2.1
    rw [auxScaledProfile_eq_auxProfile, auxProfile_def, hρK,
      shellIVP_of_pos f σ₀ σHat (hρK ▸ hρ_pos)]

/-- `K`-differentiability and strict positivity of `∂_K η(R₀, K)` on `[0, f(σ̂) / 3)`. -/
theorem hasDerivWithinAt_auxEta_K {f : ℝ → ℝ} {σ₀ σHat σBar R₀ K₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hR₀ : criticalRadius f σ₀ σHat σBar < R₀) (hK₀ : K₀ ∈ Ico 0 ((1 / 3 : ℝ) * f σHat)) :
    HasDerivWithinAt (fun K ↦ auxEta f σ₀ σHat σBar R₀ K)
      (derivWithin (fun K ↦ auxEta f σ₀ σHat σBar R₀ K) (Ici 0) K₀) (Ici 0) K₀ ∧
    0 < derivWithin (fun K ↦ auxEta f σ₀ σHat σBar R₀ K) (Ici 0) K₀ ∧
    (0 < K₀ →
      HasDerivAt (fun K ↦ auxEta f σ₀ σHat σBar R₀ K)
        (deriv (fun K ↦ auxEta f σ₀ σHat σBar R₀ K) K₀) K₀ ∧
      0 < deriv (fun K ↦ auxEta f σ₀ σHat σBar R₀ K) K₀) := by
  have hR₀_pos := (criticalRadius_pos hf h0Hat hHatBar).trans hR₀
  obtain ⟨_, _, hρ_dw, hρ_dpos, hρ_open⟩ :=
    auxCoreRadius_deriv_R_and_K_pos hf h0Hat hHatBar hR₀ hK₀
  have heq : (fun K ↦ auxEta f σ₀ σHat σBar R₀ K) =
      fun K ↦ auxCoreRadius f σ₀ σHat σBar R₀ K / R₀ := by
    ext K; rw [auxEta_def, shootEta_def, ← auxCoreRadius_def]
  have hη_dw : HasDerivWithinAt (fun K ↦ auxEta f σ₀ σHat σBar R₀ K)
      (derivWithin (fun K ↦ auxCoreRadius f σ₀ σHat σBar R₀ K) (Ici 0) K₀ / R₀) (Ici 0) K₀ := by
    rw [heq]; exact hρ_dw.div_const R₀
  have hdw_eq := hη_dw.derivWithin (uniqueDiffOn_Ici 0 K₀ hK₀.1)
  refine ⟨hdw_eq ▸ hη_dw, hdw_eq ▸ div_pos hρ_dpos hR₀_pos, fun hK₀_pos ↦ ?_⟩
  obtain ⟨hρ_da, hρ_pos⟩ := hρ_open hK₀_pos
  have hη_da : HasDerivAt (fun K ↦ auxEta f σ₀ σHat σBar R₀ K)
      (deriv (fun K ↦ auxCoreRadius f σ₀ σHat σBar R₀ K) K₀ / R₀) K₀ := by
    rw [heq]; exact hρ_da.div_const R₀
  exact ⟨hη_da.deriv ▸ hη_da, hη_da.deriv ▸ div_pos hρ_pos hR₀_pos⟩

/-- Continuity of `K ↦ ∂_K η(R₀, K)` on `[0, f(σ̂) / 3)` at fixed `R₀ > R_c`. -/
theorem continuousOn_derivWithin_auxEta_K {f : ℝ → ℝ} {σ₀ σHat σBar R₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hR₀ : criticalRadius f σ₀ σHat σBar < R₀) :
    ContinuousOn (fun K ↦ derivWithin (fun K' ↦ auxEta f σ₀ σHat σBar R₀ K') (Ici 0) K)
      (Ico 0 ((1 / 3 : ℝ) * f σHat)) := by
  intro K₀ hK₀
  obtain ⟨ρ_ext, δ, hδ, hρ_c1, _, h_ext, _, _⟩ := local_K_extension hf h0Hat hHatBar hR₀ hK₀
  have hd_cont : ContinuousOn (fun K ↦ deriv ρ_ext K / R₀) (Ioo (K₀ - δ) (K₀ + δ)) :=
    (hρ_c1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).div_const R₀
  have heq :
      (fun K ↦ derivWithin (fun K' ↦ auxEta f σ₀ σHat σBar R₀ K') (Ici 0) K) =ᶠ[𝓝[Ici 0] K₀]
      fun K ↦ deriv ρ_ext K / R₀ := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (Ioo_mem_nhds (a := K₀ - δ) (b := K₀ + δ) (by linarith) (by linarith)),
      self_mem_nhdsWithin] with K hK hK0
    have hsub_nhds : (fun K' ↦ auxEta f σ₀ σHat σBar R₀ K') =ᶠ[𝓝[Ici 0] K]
        fun K' ↦ ρ_ext K' / R₀ := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (isOpen_Ioo.mem_nhds hK), self_mem_nhdsWithin] with K' hK' hK'0
      exact (h_ext K' ⟨hK', hK'0⟩).2.1
    have hd_ext : HasDerivWithinAt (fun K' ↦ ρ_ext K' / R₀) (deriv ρ_ext K / R₀) (Ici 0) K :=
      (((hρ_c1.contDiffAt (isOpen_Ioo.mem_nhds hK)).differentiableAt
        one_ne_zero).hasDerivAt.div_const R₀).hasDerivWithinAt
    exact (hd_ext.congr_of_eventuallyEq hsub_nhds (h_ext K ⟨hK, hK0⟩).2.1).derivWithin
      (uniqueDiffOn_Ici 0 K hK0)
  have hc_nhds : ContinuousWithinAt (fun K ↦ deriv ρ_ext K / R₀) (Ici 0) K₀ :=
    (hd_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)).continuousWithinAt
  exact (hc_nhds.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hK₀.1)).mono
    fun _ h ↦ h.1

private lemma hasDerivAt_fst_slice {F : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hF : ContDiffOn ℝ 1 F s) (hs : IsOpen s) {x y : ℝ} (hxy : (x, y) ∈ s) :
    HasDerivAt (fun t ↦ F (t, y)) (fderiv ℝ F (x, y) ((1 : ℝ), (0 : ℝ))) x := by
  have hfd := ((hF.contDiffAt (hs.mem_nhds hxy)).differentiableAt one_ne_zero).hasFDerivAt
  have hm : HasFDerivAt (fun t : ℝ ↦ (t, y))
      (((ContinuousLinearMap.id ℝ ℝ).prod 0) : ℝ →L[ℝ] ℝ × ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have hc := (hfd.comp x hm).hasDerivAt
  simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using hc

private lemma hasDerivAt_fst_slice_deriv {F : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hF : ContDiffOn ℝ 1 F s) (hs : IsOpen s) {x y : ℝ} (hxy : (x, y) ∈ s) :
    HasDerivAt (fun t ↦ F (t, y)) (deriv (fun t ↦ F (t, y)) x) x :=
  have hd := hasDerivAt_fst_slice hF hs hxy
  hd.deriv ▸ hd

/-- `K`-differentiability of `auxScaledProfile` at `R₀ > R_c`, `s₀ > 0`, including `K₀ = 0`. -/
theorem hasDerivWithinAt_auxScaledProfile_K {f : ℝ → ℝ} {σ₀ σHat σBar R₀ K₀ s₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hR₀ : criticalRadius f σ₀ σHat σBar < R₀) (hK₀ : K₀ ∈ Ico 0 ((1 / 3 : ℝ) * f σHat))
    (hs₀ : 0 < s₀) :
    HasDerivWithinAt (fun K ↦ auxScaledProfile f σ₀ σHat σBar R₀ K s₀)
      (derivWithin (fun K ↦ auxScaledProfile f σ₀ σHat σBar R₀ K s₀) (Ici 0) K₀) (Ici 0) K₀ ∧
    (0 < K₀ →
      HasDerivAt (fun K ↦ auxScaledProfile f σ₀ σHat σBar R₀ K s₀)
        (deriv (fun K ↦ auxScaledProfile f σ₀ σHat σBar R₀ K s₀) K₀) K₀) := by
  obtain ⟨ρ_ext, δ, hδ, _, _, h_ext, hU1_c1, _⟩ := local_K_extension hf h0Hat hHatBar hR₀ hK₀
  let U1 : ℝ × ℝ → ℝ :=
    fun p ↦ (shellFlowVec f σ₀ σHat (ρ_ext p.1) (p.1 * ρ_ext p.1) (p.2 * R₀)).1
  have hmem0 : (K₀, s₀) ∈ Ioo (K₀ - δ) (K₀ + δ) ×ˢ Ioi 0 := ⟨⟨by linarith, by linarith⟩, hs₀⟩
  have hd_ext : HasDerivAt (fun K ↦ U1 (K, s₀)) (deriv (fun K ↦ U1 (K, s₀)) K₀) K₀ :=
    hasDerivAt_fst_slice_deriv hU1_c1 (isOpen_Ioo.prod isOpen_Ioi) hmem0
  have hev : (fun K ↦ auxScaledProfile f σ₀ σHat σBar R₀ K s₀) =ᶠ[𝓝[Ici 0] K₀]
      fun K ↦ U1 (K, s₀) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (Ioo_mem_nhds (a := K₀ - δ) (b := K₀ + δ) (by linarith) (by linarith)),
      self_mem_nhdsWithin] with K hK hK0
    exact (h_ext K ⟨hK, hK0⟩).2.2 s₀ hs₀
  have hdw := hd_ext.hasDerivWithinAt.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hK₀.1)
  have hdw_eq := hdw.derivWithin (uniqueDiffOn_Ici 0 K₀ hK₀.1)
  refine ⟨hdw_eq ▸ hdw, fun hK₀_pos ↦ ?_⟩
  have hda := (hdw_eq ▸ hdw).hasDerivAt (Ici_mem_nhds hK₀_pos)
  exact hda.deriv ▸ hda

/-- Joint `(K, s)` continuity of `∂_K 𝒰(s, R₀, K)` on `[0, f(σ̂) / 3) × (0, +∞)`. -/
theorem continuousOn_derivWithin_auxScaledProfile_K {f : ℝ → ℝ} {σ₀ σHat σBar R₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hR₀ : criticalRadius f σ₀ σHat σBar < R₀) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ derivWithin (fun K ↦ auxScaledProfile f σ₀ σHat σBar R₀ K p.2) (Ici 0) p.1)
      (Ico 0 ((1 / 3 : ℝ) * f σHat) ×ˢ Ioi 0) := by
  intro ⟨K₀, s₀⟩ ⟨hK₀, hs₀⟩
  obtain ⟨ρ_ext, δ, hδ, _, _, h_ext, hU1_c1, _⟩ := local_K_extension hf h0Hat hHatBar hR₀ hK₀
  let U1 : ℝ × ℝ → ℝ :=
    fun p ↦ (shellFlowVec f σ₀ σHat (ρ_ext p.1) (p.1 * ρ_ext p.1) (p.2 * R₀)).1
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ U1 p ((1 : ℝ), (0 : ℝ)))
      (Ioo (K₀ - δ) (K₀ + δ) ×ˢ Ioi 0) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      (hU1_c1.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioi) le_rfl)
  have heq : (fun p : ℝ × ℝ ↦ derivWithin (fun K ↦ auxScaledProfile f σ₀ σHat σBar R₀ K p.2)
      (Ici 0) p.1) =ᶠ[𝓝[Ico 0 ((1 / 3 : ℝ) * f σHat) ×ˢ Ioi 0] (K₀, s₀)]
      fun p : ℝ × ℝ ↦ fderiv ℝ U1 p ((1 : ℝ), (0 : ℝ)) := by
    have hnh : Ioo (K₀ - δ) (K₀ + δ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (K₀, s₀) :=
      (isOpen_Ioo.prod isOpen_Ioi).mem_nhds ⟨⟨by linarith, by linarith⟩, hs₀⟩
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hnh, self_mem_nhdsWithin]
      with ⟨K, s⟩ hmem hp_dom
    have hK_ev : (fun K' ↦ auxScaledProfile f σ₀ σHat σBar R₀ K' s) =ᶠ[𝓝[Ici 0] K]
        fun K' ↦ U1 (K', s) := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (isOpen_Ioo.mem_nhds hmem.1), self_mem_nhdsWithin] with K' hK' hK'0
      exact (h_ext K' ⟨hK', hK'0⟩).2.2 s hmem.2
    have hmem' : (K, s) ∈ Ioo (K₀ - δ) (K₀ + δ) ×ˢ Ioi 0 := hmem
    have hd_U1 : HasDerivAt (fun K' ↦ U1 (K', s)) (fderiv ℝ U1 (K, s) ((1 : ℝ), (0 : ℝ))) K :=
      hasDerivAt_fst_slice hU1_c1 (isOpen_Ioo.prod isOpen_Ioi) hmem'
    exact (hd_U1.hasDerivWithinAt.congr_of_eventuallyEq hK_ev
      ((h_ext K ⟨hmem.1, hp_dom.1.1⟩).2.2 s hmem.2)).derivWithin (uniqueDiffOn_Ici 0 K hp_dom.1.1)
  have hc_at : ContinuousAt (fun p : ℝ × ℝ ↦ fderiv ℝ U1 p ((1 : ℝ), (0 : ℝ))) (K₀, s₀) :=
    hf_cont.continuousAt ((isOpen_Ioo.prod isOpen_Ioi).mem_nhds ⟨⟨by linarith, by linarith⟩, hs₀⟩)
  exact hc_at.continuousWithinAt.congr_of_eventuallyEq heq
    (heq.self_of_nhdsWithin ⟨hK₀, hs₀⟩)

/-! ### 3. Linearized `K`-Variation ODE `(4.14)`–`(4.15)` and Erratum 5 -/

private lemma linear_radial_dirichlet_zero {v v' coeff : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hv_cont : ContinuousOn v (Icc a b)) (hv'_cont : ContinuousOn v' (Icc a b))
    (hc_cont : ContinuousOn coeff (Icc a b)) (hc_nn : ∀ s ∈ Icc a b, 0 ≤ coeff s)
    (hv_da : ∀ s ∈ Ioo a b, HasDerivAt v (v' s) s)
    (hv'_da : ∀ s ∈ Ioo a b, HasDerivAt (fun t ↦ t ^ 2 * v' t) (coeff s * v s) s)
    (hva : v a = 0) (hvb : v b = 0) : ∀ s ∈ Icc a b, v s = 0 ∧ v' s = 0 := by
  let E : ℝ → ℝ := fun s ↦ s ^ 2 * v s * v' s
  let I : ℝ → ℝ := fun s ↦ s ^ 2 * (v' s) ^ 2 + coeff s * (v s) ^ 2
  have hE_cont : ContinuousOn E (Icc a b) := ((continuousOn_pow 2).mul hv_cont).mul hv'_cont
  have hI_cont : ContinuousOn I (Icc a b) :=
    ((continuousOn_pow 2).mul (hv'_cont.pow 2)).add (hc_cont.mul (hv_cont.pow 2))
  have hE_da : ∀ s ∈ Ioo a b, HasDerivAt E (I s) s := fun s hs ↦ by
    have h_eq : (fun t ↦ v t * (t ^ 2 * v' t)) = E := by ext t; dsimp [E]; ring
    rw [← h_eq]
    convert (hv_da s hs).mul (hv'_da s hs) using 1
    dsimp [I]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hE_cont hE_da
    (hI_cont.intervalIntegrable_of_Icc hab.le)
  have hEa : E a = 0 := by dsimp [E]; rw [hva, mul_zero, zero_mul]
  have hEb : E b = 0 := by dsimp [E]; rw [hvb, mul_zero, zero_mul]
  have hint_zero : ∫ s in a..b, I s = 0 := by linarith
  have hI_nn : ∀ s ∈ Icc a b, 0 ≤ I s := fun s hs ↦
    add_nonneg (mul_nonneg (sq_nonneg s) (sq_nonneg _)) (mul_nonneg (hc_nn s hs) (sq_nonneg _))
  have hI_zero : ∀ s ∈ Icc a b, I s = 0 := fun s hs ↦ by
    by_contra hne
    have hpos : 0 < I s := lt_of_le_of_ne (hI_nn s hs) (Ne.symm hne)
    have hint_pos := intervalIntegral.integral_pos hab hI_cont
      (fun x hx ↦ hI_nn x ⟨hx.1.le, hx.2⟩) ⟨s, hs, hpos⟩
    linarith
  have hv'_zero : ∀ s ∈ Icc a b, v' s = 0 := fun s hs ↦ by
    have hs0 : 0 < s := ha.trans_le hs.1
    have h1 := hI_zero s hs
    have h2 : 0 ≤ coeff s * (v s) ^ 2 := mul_nonneg (hc_nn s hs) (sq_nonneg _)
    have h3 : s ^ 2 * (v' s) ^ 2 ≤ 0 := by dsimp [I] at h1; linarith
    have h4 : (v' s) ^ 2 ≤ 0 := (mul_nonpos_iff.mp h3).elim
      (fun ⟨_, h⟩ ↦ h) fun ⟨h, _⟩ ↦ absurd (sq_pos_of_pos hs0) h.not_gt
    exact sq_eq_zero_iff.mp (le_antisymm h4 (sq_nonneg _))
  have hv_zero : ∀ s ∈ Icc a b, v s = 0 := fun s hs ↦ by
    have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := v) (f' := fun _ ↦ (0 : ℝ)) (C := 0) (fun x hx ↦ by
        rcases eq_or_lt_of_le hx.1 with hax_eq | hax
        · rw [← hax_eq]
          exact (hasDerivWithinAt_iff_tendsto_slope.mpr <| by
            have h0 : ∀ᶠ y in 𝓝[Icc a b \ {a}] a, slope v a y = 0 := by
              filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hab),
                self_mem_nhdsWithin] with y hy_lt hy_mem
              have hy_Icc : y ∈ Icc a b := hy_mem.1
              have hya : a < y := lt_of_le_of_ne hy_Icc.1 (Ne.symm hy_mem.2)
              obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope v v' hya
                (hv_cont.mono (Icc_subset_Icc_right hy_Icc.2))
                fun z hz ↦ hv_da z ⟨hz.1, hz.2.trans_le hy_Icc.2⟩
              rw [slope_def_field, ← hcs, hv'_zero c ⟨hc.1.le, hc.2.le.trans hy_Icc.2⟩]
            exact tendsto_const_nhds.congr' (h0.mono fun _ hy ↦ hy.symm))
        · rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
          · rw [hxb_eq]
            exact (hasDerivWithinAt_iff_tendsto_slope.mpr <| by
              have h0 : ∀ᶠ y in 𝓝[Icc a b \ {b}] b, slope v b y = 0 := by
                filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hab),
                  self_mem_nhdsWithin] with y _ hy_mem
                have hy_Icc : y ∈ Icc a b := hy_mem.1
                have hyb : y < b := lt_of_le_of_ne hy_Icc.2 hy_mem.2
                obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope v v' hyb
                  (hv_cont.mono (Icc_subset_Icc_left hy_Icc.1))
                  fun z hz ↦ hv_da z ⟨hy_Icc.1.trans_lt hz.1, hz.2⟩
                rw [slope_comm v b y, slope_def_field, ← hcs,
                  hv'_zero c ⟨hy_Icc.1.trans hc.1.le, hc.2.le⟩]
              exact tendsto_const_nhds.congr' (h0.mono fun _ hy ↦ hy.symm))
          · exact ((hv_da x ⟨hax, hxb⟩).congr_deriv (hv'_zero x hx)).hasDerivWithinAt)
      (fun _ _ ↦ by simp) (left_mem_Icc.mpr hab.le) hs
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
    exact hmvt.trans hva
  exact fun s hs ↦ ⟨hv_zero s hs, hv'_zero s hs⟩

private lemma linear_radial_ivp_zero {v v' coeff : ℝ → ℝ} {a b t₀ : ℝ} (ha : 0 < a)
    (_hab : a ≤ b) (ht₀ : t₀ ∈ Icc a b) (hv_cont : ContinuousOn v (Icc a b))
    (hv'_cont : ContinuousOn v' (Icc a b)) (hc_cont : ContinuousOn coeff (Icc a b))
    (hv_da : ∀ s ∈ Ioo a b, HasDerivAt v (v' s) s)
    (hv'_da : ∀ s ∈ Ioo a b, HasDerivAt (fun t ↦ t ^ 2 * v' t) (coeff s * v s) s)
    (hvt₀ : v t₀ = 0) (hv't₀ : v' t₀ = 0) : ∀ s ∈ Icc a b, v s = 0 ∧ v' s = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
  let K : ℝ := max (max M 0) (1 / a ^ 2)
  have hK0 : 0 ≤ K := le_trans (le_max_right M 0) (le_max_left _ _)
  let Y : ℝ → ℝ × ℝ := fun s ↦ (v s, s ^ 2 * v' s)
  let Y' : ℝ → ℝ × ℝ := fun s ↦ (v' s, coeff s * v s)
  have hY_cont : ContinuousOn Y (Icc a b) := hv_cont.prodMk ((continuousOn_pow 2).mul hv'_cont)
  have hY_da : ∀ s ∈ Ioo a b, HasDerivAt Y (Y' s) s :=
    fun s hs ↦ (hv_da s hs).prodMk (hv'_da s hs)
  have hbound : ∀ s ∈ Ioo a b, ‖Y' s‖ ≤ K * ‖Y s‖ + 0 := fun s hs ↦ by
    rw [add_zero, Prod.norm_def]
    have hs0 : a < s := hs.1
    have h1 : ‖(Y' s).1‖ ≤ K * ‖Y s‖ := by
      change |v' s| ≤ K * ‖Y s‖
      rw [show v' s = (s ^ 2 * v' s) / s ^ 2 by field_simp [(ha.trans hs0).ne'],
        abs_div, abs_of_pos (sq_pos_of_pos (ha.trans hs0)), div_eq_mul_inv, mul_comm]
      calc (s ^ 2)⁻¹ * |s ^ 2 * v' s|
          ≤ (a ^ 2)⁻¹ * |s ^ 2 * v' s| :=
            mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos ha) (by nlinarith [ha, hs0]))
              (abs_nonneg _)
        _ ≤ K * ‖Y s‖ := by
            rw [← one_div]
            exact mul_le_mul (le_max_right (max M 0) (1 / a ^ 2)) (norm_snd_le (Y s))
              (abs_nonneg _) hK0
    have h2 : ‖(Y' s).2‖ ≤ K * ‖Y s‖ := by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hM s (Ioo_subset_Icc_self hs)).trans
        ((le_max_left M 0).trans (le_max_left _ _)))
        (norm_fst_le (Y s)) (abs_nonneg _) hK0
    exact max_le h1 h2
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (δ := 0) (ht₀ := ht₀) hY_cont hY_da
    (by simp [Y, hvt₀, hv't₀]) hbound
  intro s hs
  have hYs := hgr s hs
  rw [gronwallBound_ε0_δ0, norm_le_zero_iff] at hYs
  have h1 := congr_arg Prod.fst hYs; have h2 := congr_arg Prod.snd hYs
  dsimp [Y] at h1 h2
  exact ⟨h1, (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 (ha.trans_le hs.1).ne')⟩

private lemma aux_scaled_shell_ds {f : ℝ → ℝ} (σ₀ σHat R₀ : ℝ) (hf : IsConsumptionRate f σ₀)
    (hR₀ : 0 < R₀) {ρ S s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) :
    HasDerivAt (fun t ↦ (shellFlowVec f σ₀ σHat ρ S (t * R₀)).1)
      (R₀ * (shellFlowVec f σ₀ σHat ρ S (s * R₀)).2) s ∧
    HasDerivAt (fun t ↦ t ^ 2 * (R₀ * (shellFlowVec f σ₀ σHat ρ S (t * R₀)).2))
      (s ^ 2 * R₀ ^ 2 * fExt f σ₀ (shellFlowVec f σ₀ σHat ρ S (s * R₀)).1) s := by
  have hm : HasDerivAt (fun t : ℝ ↦ t * R₀) R₀ s := by
    simpa using (hasDerivAt_id' s).mul_const R₀
  have h1 : HasDerivAt (fun t ↦ (shellFlowVec f σ₀ σHat ρ S (t * R₀)).1)
      (R₀ * (shellFlowVec f σ₀ σHat ρ S (s * R₀)).2) s := by
    have hv := (hasDerivAt_shellFlow hf σHat hρ (mul_pos hs hR₀) S).comp s hm
    change HasDerivAt (fun t ↦ (shellFlowVec f σ₀ σHat ρ S (t * R₀)).1)
      ((shellFlowVec f σ₀ σHat ρ S (s * R₀)).2 * R₀) s at hv
    exact hv.congr_deriv (mul_comm _ R₀)
  have h2_snd : HasDerivAt (fun x ↦ (shellFlowVec f σ₀ σHat ρ S x).2)
      (fExt f σ₀ (shellFlowVec f σ₀ σHat ρ S (s * R₀)).1 -
        (2 / (s * R₀)) * (shellFlowVec f σ₀ σHat ρ S (s * R₀)).2) (s * R₀) := by
    simpa [Function.comp_def, shellVec_def] using
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
        (p := shellFlowVec f σ₀ σHat ρ S (s * R₀))).comp_hasDerivAt (s * R₀)
        (hasDerivAt_shellFlowVec hf σHat hρ (mul_pos hs hR₀) S)
  have h2 : HasDerivAt (fun t ↦ R₀ * (shellFlowVec f σ₀ σHat ρ S (t * R₀)).2)
      (R₀ ^ 2 * fExt f σ₀ (shellFlowVec f σ₀ σHat ρ S (s * R₀)).1 -
        (2 / s) * (R₀ * (shellFlowVec f σ₀ σHat ρ S (s * R₀)).2)) s := by
    have hcomp := (h2_snd.comp s hm).const_mul R₀
    change HasDerivAt (fun t ↦ R₀ * (shellFlowVec f σ₀ σHat ρ S (t * R₀)).2) _ s at hcomp
    refine hcomp.congr_deriv ?_
    field_simp [hs.ne', hR₀.ne']
  refine ⟨h1, ?_⟩
  convert ((hasDerivAt_pow 2 s).mul h2) using 1
  field_simp [hs.ne']; ring

/-- Linearized `K`-variation equations `(4.14)`–`(4.15)` (+ Erratum 5): for `R₀ > R_c` and
`K₀ ∈ [0, f(σ̂) / 3)`, setting `ζ = ∂_K η(R₀, K₀)` and `v(s) = ∂_K 𝒰(s, R₀, K₀)`:
- `v ∈ C²([η, 1])` solves `v'' + (2 / s) v' = R₀² f'(𝒰) v` on `(η, 1)`;
- `v(1) = 0`, `v(η) = -K₀ R₀² η ζ`, and `v'(η) = R₀² η + R₀² ζ (3 K₀ - f(σ̂))`;
- `ζ > 0` for all `K₀ ∈ [0, f(σ̂) / 3)`;
- when `K₀ = 0`, `v(s) = 0` identically for all `s ∈ [η, 1]` (and `ζ = η / f(σ̂)`);
- when `0 < K₀ < f(σ̂) / 3`, `v(s) < 0` for all `s ∈ (η, 1)`. -/
theorem aux_K_variation {f : ℝ → ℝ} {σ₀ σHat σBar R₀ K₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hR₀ : criticalRadius f σ₀ σHat σBar < R₀) (hK₀ : K₀ ∈ Ico 0 ((1 / 3 : ℝ) * f σHat)) :
    let η := auxEta f σ₀ σHat σBar R₀ K₀
    let U := auxScaledProfile f σ₀ σHat σBar R₀ K₀
    let ζ := derivWithin (fun K ↦ auxEta f σ₀ σHat σBar R₀ K) (Ici 0) K₀
    let v : ℝ → ℝ := fun s ↦ derivWithin (fun K ↦ auxScaledProfile f σ₀ σHat σBar R₀ K s)
      (Ici 0) K₀
    0 < ζ ∧ ContDiffOn ℝ 2 v (Ici η) ∧ v 1 = 0 ∧ v η = -K₀ * R₀ ^ 2 * η * ζ ∧
      HasDerivAt v (R₀ ^ 2 * η + R₀ ^ 2 * ζ * (3 * K₀ - f σHat)) η ∧
      deriv v η = R₀ ^ 2 * η + R₀ ^ 2 * ζ * (3 * K₀ - f σHat) ∧
      (∀ s ∈ Ioo η 1, radialLaplacian v s = R₀ ^ 2 * derivWithin f (Ici σ₀) (U s) * v s) ∧
      (K₀ = 0 → (∀ s ∈ Icc η 1, v s = 0) ∧ ζ = η / f σHat) ∧
      (0 < K₀ → ∀ s ∈ Ioo η 1, v s < 0) := by
  dsimp only
  set η := auxEta f σ₀ σHat σBar R₀ K₀
  set U := auxScaledProfile f σ₀ σHat σBar R₀ K₀
  set ζ := derivWithin (fun K ↦ auxEta f σ₀ σHat σBar R₀ K) (Ici 0) K₀
  set v : ℝ → ℝ := fun s ↦ derivWithin (fun K ↦ auxScaledProfile f σ₀ σHat σBar R₀ K s) (Ici 0) K₀
  have hR₀_pos := (criticalRadius_pos hf h0Hat hHatBar).trans hR₀
  have hη_mem := auxEta_mem_Ioo hf h0Hat hHatBar hK₀.1 hK₀.2 hR₀
  obtain ⟨_, hζ_pos, _⟩ := hasDerivWithinAt_auxEta_K hf h0Hat hHatBar hR₀ hK₀
  obtain ⟨ρ_ext, δ₀, hδ₀, hρ_on, hρ_pos_on, h_ext, hU1_c1, hU2_c1⟩ :=
    local_K_extension hf h0Hat hHatBar hR₀ hK₀
  set δ := min δ₀ (((1 / 3 : ℝ) * f σHat - K₀) / 2)
  have hδ : 0 < δ := lt_min hδ₀ (half_pos (sub_pos.mpr hK₀.2))
  let U1 : ℝ × ℝ → ℝ :=
    fun p ↦ (shellFlowVec f σ₀ σHat (ρ_ext p.1) (p.1 * ρ_ext p.1) (p.2 * R₀)).1
  let U2 : ℝ × ℝ → ℝ :=
    fun p ↦ R₀ * (shellFlowVec f σ₀ σHat (ρ_ext p.1) (p.1 * ρ_ext p.1) (p.2 * R₀)).2
  have hK_mem : ∀ {K}, K ∈ Ioo (K₀ - δ) (K₀ + δ) → K ∈ Ioo (K₀ - δ₀) (K₀ + δ₀) := fun hK ↦
    ⟨by linarith [hK.1, min_le_left δ₀ (((1 / 3 : ℝ) * f σHat - K₀) / 2)],
     by linarith [hK.2, min_le_left δ₀ (((1 / 3 : ℝ) * f σHat - K₀) / 2)]⟩
  have hU1_sub : ContDiffOn ℝ 1 U1 (Ioo (K₀ - δ) (K₀ + δ) ×ˢ Ioi 0) :=
    hU1_c1.mono (prod_mono (fun _ h ↦ hK_mem h) Subset.rfl)
  have hU2_sub : ContDiffOn ℝ 1 U2 (Ioo (K₀ - δ) (K₀ + δ) ×ˢ Ioi 0) :=
    hU2_c1.mono (prod_mono (fun _ h ↦ hK_mem h) Subset.rfl)
  let v_ext : ℝ → ℝ := fun s ↦ deriv (fun K ↦ U1 (K, s)) K₀
  let q_ext : ℝ → ℝ := fun s ↦ deriv (fun K ↦ U2 (K, s)) K₀
  have hK₀_in : K₀ ∈ Ioo (K₀ - δ) (K₀ + δ) := ⟨by linarith, by linarith⟩
  have hK₀_nh : Ioo (K₀ - δ) (K₀ + δ) ∈ 𝓝 K₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hv_eq_ext : ∀ s > 0, v s = v_ext s := fun s hs ↦ by
    have hev : (fun K ↦ auxScaledProfile f σ₀ σHat σBar R₀ K s) =ᶠ[𝓝[Ici 0] K₀]
        fun K ↦ U1 (K, s) := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hK₀_nh,
        self_mem_nhdsWithin] with K hK hK0
      exact (h_ext K ⟨hK_mem hK, hK0⟩).2.2 s hs
    have hd : HasDerivAt (fun K ↦ U1 (K, s)) (v_ext s) K₀ :=
      hasDerivAt_fst_slice_deriv hU1_sub (isOpen_Ioo.prod isOpen_Ioi) ⟨hK₀_in, hs⟩
    exact (hd.hasDerivWithinAt.congr_of_eventuallyEq hev
      (hev.self_of_nhdsWithin hK₀.1)).derivWithin (uniqueDiffOn_Ici 0 K₀ hK₀.1)
  have hv_cont_ioi : ContinuousOn v_ext (Ioi 0) := by
    refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      ((hU1_sub.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioi) le_rfl).comp
        (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hK₀_in, hs⟩)).congr
      fun s hs ↦ ?_
    dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply, id_eq]
    exact (hasDerivAt_fst_slice hU1_sub (isOpen_Ioo.prod isOpen_Ioi) ⟨hK₀_in, hs⟩).deriv
  have hq_cont_ioi : ContinuousOn q_ext (Ioi 0) := by
    refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      ((hU2_sub.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioi) le_rfl).comp
        (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hK₀_in, hs⟩)).congr
      fun s hs ↦ ?_
    dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply, id_eq]
    exact (hasDerivAt_fst_slice hU2_sub (isOpen_Ioo.prod isOpen_Ioi) ⟨hK₀_in, hs⟩).deriv
  have h_hasF : ∀ a b : ℝ, 0 < a → a ≤ b →
      (v_ext b - v_ext a = ∫ x in a..b, q_ext x) ∧
      (b ^ 2 * q_ext b - a ^ 2 * q_ext a =
        ∫ x in a..b, x ^ 2 * R₀ ^ 2 * deriv (fExt f σ₀) (U1 (K₀, x)) * v_ext x) := by
    intro a b ha hab
    have hsub : ∀ p ∈ Icc a b ×ˢ Icc (K₀ - δ / 2) (K₀ + δ / 2),
        (p.2, p.1) ∈ Ioo (K₀ - δ) (K₀ + δ) ×ˢ Ioi 0 := fun p hp ↦
      ⟨⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩, ha.trans_le hp.1.1⟩
    have h_ds : ∀ K ∈ Ioo (K₀ - δ) (K₀ + δ), ∀ s > 0,
        HasDerivAt (fun t ↦ U1 (K, t)) (U2 (K, s)) s ∧
        HasDerivAt (fun t ↦ t ^ 2 * U2 (K, t)) (s ^ 2 * R₀ ^ 2 * fExt f σ₀ (U1 (K, s))) s :=
      fun K hK s hs ↦ by
        dsimp [U1, U2]
        exact aux_scaled_shell_ds σ₀ σHat R₀ hf hR₀_pos (hρ_pos_on K (hK_mem hK)) hs
    have hFt_U2 : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun K ↦ U2 (K, p.1)) p.2)
        (Icc a b ×ˢ Icc (K₀ - δ / 2) (K₀ + δ / 2)) := by
      refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
        ((hU2_sub.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioi) le_rfl).comp
          (continuousOn_snd.prodMk continuousOn_fst) hsub)).congr fun p hp ↦ ?_
      dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply]
      exact (hasDerivAt_fst_slice hU2_sub (isOpen_Ioo.prod isOpen_Ioi) (hsub p hp)).deriv
    have hU2_da_K : ∀ x ∈ Icc a b, ∀ K ∈ Icc (K₀ - δ / 2) (K₀ + δ / 2),
        HasDerivAt (fun τ ↦ U2 (τ, x)) (deriv (fun τ ↦ U2 (τ, x)) K) K := fun x hx K hK ↦
      hasDerivAt_fst_slice_deriv hU2_sub (isOpen_Ioo.prod isOpen_Ioi) (hsub (x, K) ⟨hx, hK⟩)
    have hfd1 := intervalIntegral.hasDerivAt_integral_lower_of_continuousOn
      (F := fun s K ↦ U2 (K, s)) (Ft := fun s K ↦ deriv (fun τ ↦ U2 (τ, s)) K) (b := b)
      (half_pos hδ) (hU2_sub.continuousOn.comp (continuousOn_snd.prodMk continuousOn_fst) hsub)
      hFt_U2 hU2_da_K ⟨hab, le_rfl⟩ (Eventually.of_forall fun _ ↦ ⟨le_rfl, hab⟩)
      (hasDerivAt_const K₀ a)
    have hEq1 : ∀ᶠ K in 𝓝 K₀, U1 (K, b) - U1 (K, a) = ∫ x in a..b, U2 (K, x) :=
      Filter.eventually_of_mem hK₀_nh fun K hK ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ (h_ds K hK x (ha.trans_le (uIcc_of_le hab ▸ hx).1)).1)
        ((hU2_sub.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun x hx ↦ ⟨hK, ha.trans_le (uIcc_of_le hab ▸ hx).1⟩).intervalIntegrable)).symm
    have h1_da : HasDerivAt (fun K ↦ U1 (K, b)) (v_ext b) K₀ :=
      hasDerivAt_fst_slice_deriv hU1_sub (isOpen_Ioo.prod isOpen_Ioi) ⟨hK₀_in, ha.trans_le hab⟩
    have h2_da : HasDerivAt (fun K ↦ U1 (K, a)) (v_ext a) K₀ :=
      hasDerivAt_fst_slice_deriv hU1_sub (isOpen_Ioo.prod isOpen_Ioi) ⟨hK₀_in, ha⟩
    have hv_diff_int := (h1_da.sub h2_da).unique (hfd1.congr_of_eventuallyEq hEq1)
    simp only [mul_zero, zero_add] at hv_diff_int
    let G : ℝ → ℝ → ℝ := fun K x ↦ x ^ 2 * R₀ ^ 2 * fExt f σ₀ (U1 (K, x))
    have hG_c1 : ContDiffOn ℝ 1 G.uncurry (Ioo (K₀ - δ) (K₀ + δ) ×ˢ Ioi 0) :=
      ((contDiffOn_snd.pow 2).mul contDiffOn_const).mul
        ((contDiff_fExt hf).comp_contDiffOn hU1_sub)
    have hGt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun K ↦ G K p.1) p.2)
        (Icc a b ×ˢ Icc (K₀ - δ / 2) (K₀ + δ / 2)) := by
      refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
        ((hG_c1.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioi) le_rfl).comp
          (continuousOn_snd.prodMk continuousOn_fst) hsub)).congr fun p hp ↦ ?_
      dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply]
      exact (hasDerivAt_fst_slice hG_c1 (isOpen_Ioo.prod isOpen_Ioi) (hsub p hp)).deriv
    have hG_da_K : ∀ x ∈ Icc a b, ∀ K ∈ Icc (K₀ - δ / 2) (K₀ + δ / 2),
        HasDerivAt (fun τ ↦ G τ x) (deriv (fun τ ↦ G τ x) K) K := fun x hx K hK ↦
      hasDerivAt_fst_slice_deriv hG_c1 (isOpen_Ioo.prod isOpen_Ioi) (hsub (x, K) ⟨hx, hK⟩)
    have hfd2 := intervalIntegral.hasDerivAt_integral_lower_of_continuousOn
      (F := fun s K ↦ G K s) (Ft := fun s K ↦ deriv (fun τ ↦ G τ s) K) (b := b)
      (half_pos hδ) (hG_c1.continuousOn.comp (continuousOn_snd.prodMk continuousOn_fst) hsub)
      hGt_cont hG_da_K ⟨hab, le_rfl⟩ (Eventually.of_forall fun _ ↦ ⟨le_rfl, hab⟩)
      (hasDerivAt_const K₀ a)
    have hEq2 : ∀ᶠ K in 𝓝 K₀, b ^ 2 * U2 (K, b) - a ^ 2 * U2 (K, a) = ∫ x in a..b, G K x :=
      Filter.eventually_of_mem hK₀_nh fun K hK ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ (h_ds K hK x (ha.trans_le (uIcc_of_le hab ▸ hx).1)).2)
        ((hG_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun x hx ↦ ⟨hK, ha.trans_le (uIcc_of_le hab ▸ hx).1⟩).intervalIntegrable)).symm
    have h1q : HasDerivAt (fun K ↦ U2 (K, b)) (q_ext b) K₀ :=
      hasDerivAt_fst_slice_deriv hU2_sub (isOpen_Ioo.prod isOpen_Ioi) ⟨hK₀_in, ha.trans_le hab⟩
    have h2q : HasDerivAt (fun K ↦ U2 (K, a)) (q_ext a) K₀ :=
      hasDerivAt_fst_slice_deriv hU2_sub (isOpen_Ioo.prod isOpen_Ioi) ⟨hK₀_in, ha⟩
    have hq_diff_int := ((h1q.const_mul (b ^ 2)).sub (h2q.const_mul (a ^ 2))).unique
      (hfd2.congr_of_eventuallyEq hEq2)
    simp only [mul_zero, zero_add] at hq_diff_int
    have hG_int_eq : ∫ x in a..b, deriv (fun K ↦ G K x) K₀ =
        ∫ x in a..b, x ^ 2 * R₀ ^ 2 * deriv (fExt f σ₀) (U1 (K₀, x)) * v_ext x :=
      intervalIntegral.integral_congr fun x hx ↦ by
        have hx0 := ha.trans_le (uIcc_of_le hab ▸ hx).1
        have h1x : HasDerivAt (fun K ↦ U1 (K, x)) (v_ext x) K₀ :=
          hasDerivAt_fst_slice_deriv hU1_sub (isOpen_Ioo.prod isOpen_Ioi) ⟨hK₀_in, hx0⟩
        have hGd : HasDerivAt (fun K ↦ G K x)
            (x ^ 2 * R₀ ^ 2 * (deriv (fExt f σ₀) (U1 (K₀, x)) * v_ext x)) K₀ :=
          ((hasDerivAt_fExt hf _).differentiableAt.hasDerivAt.comp K₀ h1x).const_mul _
        rw [hGd.deriv]; ring
    exact ⟨hv_diff_int, hq_diff_int.trans hG_int_eq⟩
  have hv_da_ioi : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt v (q_ext s) s := fun s (hs : 0 < s) ↦ by
    have ha_pos : 0 < s / 2 := half_pos hs
    have hd_ev : v =ᶠ[𝓝 s] fun t ↦ v_ext (s / 2) + ∫ x in (s / 2)..t, q_ext x := by
      filter_upwards [Ioi_mem_nhds (half_lt_self hs)] with t ht
      rw [hv_eq_ext t (ha_pos.trans ht)]; linarith [(h_hasF (s / 2) t ha_pos ht.le).1]
    have h_int_da := (intervalIntegral.integral_hasDerivAt_right
      ((hq_cont_ioi.mono fun x (hx : x ∈ uIcc (s / 2) s) ↦
        ha_pos.trans_le (uIcc_of_le (half_lt_self hs).le ▸ hx).1).intervalIntegrable)
      (hq_cont_ioi.stronglyMeasurableAtFilter isOpen_Ioi s hs)
      (hq_cont_ioi.continuousAt (isOpen_Ioi.mem_nhds hs))).const_add (v_ext (s / 2))
    exact h_int_da.congr_of_eventuallyEq hd_ev
  have hsq_q_da : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun t ↦ t ^ 2 * q_ext t)
      (s ^ 2 * R₀ ^ 2 * deriv (fExt f σ₀) (U1 (K₀, s)) * v s) s := fun s (hs : 0 < s) ↦ by
    have ha_pos : 0 < s / 2 := half_pos hs
    let H : ℝ → ℝ := fun x ↦ x ^ 2 * R₀ ^ 2 * deriv (fExt f σ₀) (U1 (K₀, x)) * v_ext x
    have hH_cont : ContinuousOn H (Ioi 0) :=
      (((continuousOn_pow 2).mul continuousOn_const).mul
        (((contDiff_fExt hf).continuous_deriv le_rfl).comp_continuousOn
          (hU1_sub.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
            fun x hx ↦ ⟨hK₀_in, hx⟩))).mul hv_cont_ioi
    have hd_ev : (fun t ↦ t ^ 2 * q_ext t) =ᶠ[𝓝 s]
        fun t ↦ (s / 2) ^ 2 * q_ext (s / 2) + ∫ x in (s / 2)..t, H x := by
      filter_upwards [Ioi_mem_nhds (half_lt_self hs)] with t ht
      linarith [(h_hasF (s / 2) t ha_pos ht.le).2]
    have h_int_da := (intervalIntegral.integral_hasDerivAt_right
      ((hH_cont.mono fun x (hx : x ∈ uIcc (s / 2) s) ↦
        ha_pos.trans_le (uIcc_of_le (half_lt_self hs).le ▸ hx).1).intervalIntegrable)
      (hH_cont.stronglyMeasurableAtFilter isOpen_Ioi s hs)
      (hH_cont.continuousAt (isOpen_Ioi.mem_nhds hs))).const_add ((s / 2) ^ 2 * q_ext (s / 2))
    rw [hv_eq_ext s hs]
    exact h_int_da.congr_of_eventuallyEq hd_ev
  have hv_c2 : ContDiffOn ℝ 2 v (Ici η) := by
    have hsq_c1 : ContDiffOn ℝ 1 (fun t ↦ t ^ 2 * q_ext t) (Ioi 0) := by
      rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
      refine ⟨fun s hs ↦ (hsq_q_da s hs).differentiableAt.differentiableWithinAt, ?_⟩
      have hH_cont : ContinuousOn
          (fun s ↦ s ^ 2 * R₀ ^ 2 * deriv (fExt f σ₀) (U1 (K₀, s)) * v s) (Ioi 0) :=
        (((continuousOn_pow 2).mul continuousOn_const).mul
          (((contDiff_fExt hf).continuous_deriv le_rfl).comp_continuousOn
            (hU1_sub.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
              fun x hx ↦ ⟨hK₀_in, hx⟩))).mul
          (hv_cont_ioi.congr fun x hx ↦ hv_eq_ext x hx)
      exact hH_cont.congr fun s hs ↦ by
        rw [derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hs), (hsq_q_da s hs).deriv]
    have hq_c1 : ContDiffOn ℝ 1 q_ext (Ioi 0) :=
      ((hsq_c1.div (contDiffOn_id.pow 2) fun s (hs : 0 < s) ↦ pow_ne_zero 2 hs.ne').congr
        fun s (hs : 0 < s) ↦ by simp only [Pi.div_apply, id_eq]; field_simp [hs.ne'])
    have hv_c2_ioi : ContDiffOn ℝ 2 v (Ioi 0) := by
      rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun s hs ↦ (hv_da_ioi s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact hq_c1.congr fun s hs ↦ (hv_da_ioi s hs).deriv
    exact hv_c2_ioi.mono (Ici_subset_Ioi.mpr hη_mem.1)
  have hv_ode : ∀ s ∈ Ici η,
      radialLaplacian v s = R₀ ^ 2 * derivWithin f (Ici σ₀) (U s) * v s := fun s hs ↦ by
    have hs0 := hη_mem.1.trans_le hs
    have hU1_eq : U1 (K₀, s) = U s :=
      ((h_ext K₀ ⟨hK_mem hK₀_in, hK₀.1⟩).2.2 s hs0).symm
    have hU_gt : σ₀ < U s :=
      h0Hat.trans_le (auxScaledProfile_ge_sigmaHat hf h0Hat hHatBar hK₀.1 hK₀.2 hR₀.le hs)
    have hf_d : deriv (fExt f σ₀) (U1 (K₀, s)) = derivWithin f (Ici σ₀) (U s) := by
      rw [hU1_eq]
      have h_nh : Ioi σ₀ ∈ 𝓝 (U s) := Ioi_mem_nhds hU_gt
      have h1 : fExt f σ₀ =ᶠ[𝓝 (U s)] f :=
        Filter.eventually_of_mem h_nh fun y hy ↦ fExt_eq_of_ge hy.le
      rw [h1.deriv_eq, derivWithin_of_mem_nhds (Filter.mem_of_superset h_nh Ioi_subset_Ici_self)]
    have hdv_ev : deriv v =ᶠ[𝓝 s] q_ext :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs0) fun t ht ↦ (hv_da_ioi t ht).deriv
    have hq_da : HasDerivAt q_ext
        (R₀ ^ 2 * derivWithin f (Ici σ₀) (U s) * v s - (2 / s) * q_ext s) s := by
      have hinv := (hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs0.ne')
      have hprod := (hsq_q_da s hs0).mul hinv
      have hsimp : q_ext =ᶠ[𝓝 s] fun t ↦ (t ^ 2 * q_ext t) * (t ^ 2)⁻¹ :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs0) fun t (ht : 0 < t) ↦ by
          field_simp [ht.ne']
      refine (hprod.congr_of_eventuallyEq hsimp).congr_deriv ?_
      rw [hf_d]; simp only [Pi.inv_apply]; field_simp [hs0.ne']; ring
    rw [radialLaplacian_def, (hq_da.congr_of_eventuallyEq hdv_ev).deriv, (hv_da_ioi s hs0).deriv]
    ring
  have hv_one : v 1 = 0 := by
    have hev : (fun K ↦ U1 (K, 1)) =ᶠ[𝓝[Ici K₀] K₀] fun _ ↦ σBar := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hK₀_nh,
        self_mem_nhdsWithin] with K hK hK_ge
      have hK_mem' : K ∈ Ico 0 ((1 / 3 : ℝ) * f σHat) := ⟨hK₀.1.trans hK_ge, by
        linarith [hK.2, min_le_right δ₀ (((1 / 3 : ℝ) * f σHat - K₀) / 2)]⟩
      dsimp [U1]
      rw [← shellFlow_def, ← (h_ext K ⟨hK_mem hK, hK_mem'.1⟩).2.2 1 one_pos,
        auxScaledProfile_at_one hf h0Hat hHatBar hK_mem'.1 hK_mem'.2 hR₀.le]
    have h_da : HasDerivAt (fun K ↦ U1 (K, (1 : ℝ))) (v_ext 1) K₀ :=
      hasDerivAt_fst_slice_deriv hU1_sub (isOpen_Ioo.prod isOpen_Ioi) ⟨hK₀_in, one_pos⟩
    have hdw := (h_da.hasDerivWithinAt (s := Ici K₀)).congr_of_eventuallyEq hev.symm
      (hev.self_of_nhdsWithin le_rfl).symm
    have h0 := ((hasDerivAt_const K₀ σBar).hasDerivWithinAt (s := Ici K₀)).derivWithin
      (uniqueDiffOn_Ici K₀ K₀ self_mem_Ici)
    have h1 := hdw.derivWithin (uniqueDiffOn_Ici K₀ K₀ self_mem_Ici)
    rw [hv_eq_ext 1 one_pos]; exact (h0.symm.trans h1).symm
  let η_ext : ℝ → ℝ := fun K ↦ ρ_ext K / R₀
  have hη_ext_at : η_ext K₀ = η := by
    symm; exact (h_ext K₀ ⟨hK_mem hK₀_in, hK₀.1⟩).2.1
  have hη_ext_da : HasDerivAt η_ext ζ K₀ := by
    have hev : (fun K ↦ auxEta f σ₀ σHat σBar R₀ K) =ᶠ[𝓝[Ici 0] K₀] η_ext := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hK₀_nh,
        self_mem_nhdsWithin] with K hK hK0
      exact (h_ext K ⟨hK_mem hK, hK0⟩).2.1
    have hρ_at : HasDerivAt ρ_ext (deriv ρ_ext K₀) K₀ :=
      ((hρ_on.contDiffAt (isOpen_Ioo.mem_nhds (hK_mem hK₀_in))).differentiableAt
        one_ne_zero).hasDerivAt
    have hη_at : HasDerivAt η_ext (deriv ρ_ext K₀ / R₀) K₀ := hρ_at.div_const R₀
    have hdw := (hη_at.hasDerivWithinAt (s := Ici 0)).congr_of_eventuallyEq hev
      (hev.self_of_nhdsWithin hK₀.1)
    have hζ_eq : ζ = deriv ρ_ext K₀ / R₀ := hdw.derivWithin (uniqueDiffOn_Ici 0 K₀ hK₀.1)
    rwa [← hζ_eq] at hη_at
  have hU1_fderiv : HasFDerivAt U1 (fderiv ℝ U1 (K₀, η_ext K₀)) (K₀, η_ext K₀) :=
    hη_ext_at.symm ▸ ((hU1_sub.contDiffAt ((isOpen_Ioo.prod isOpen_Ioi).mem_nhds
      (show (K₀, η) ∈ _ from ⟨hK₀_in, hη_mem.1⟩))).differentiableAt one_ne_zero).hasFDerivAt
  have hU2_fderiv : HasFDerivAt U2 (fderiv ℝ U2 (K₀, η_ext K₀)) (K₀, η_ext K₀) :=
    hη_ext_at.symm ▸ ((hU2_sub.contDiffAt ((isOpen_Ioo.prod isOpen_Ioi).mem_nhds
      (show (K₀, η) ∈ _ from ⟨hK₀_in, hη_mem.1⟩))).differentiableAt one_ne_zero).hasFDerivAt
  have hU1_ds_at : deriv (fun s ↦ U1 (K₀, s)) η = K₀ * R₀ ^ 2 * η := by
    have hfl := (aux_scaled_shell_ds σ₀ σHat R₀ hf hR₀_pos (S := K₀ * ρ_ext K₀)
      (hρ_pos_on K₀ (hK_mem hK₀_in)) hη_mem.1).1
    have hρK₀ : ρ_ext K₀ = auxCoreRadius f σ₀ σHat σBar R₀ K₀ :=
      (h_ext K₀ ⟨hK_mem hK₀_in, hK₀.1⟩).1.symm
    have hprod : η * R₀ = ρ_ext K₀ := by
      rw [hρK₀]; exact auxEta_mul_radius hf h0Hat hHatBar hR₀.le
    rw [hfl.deriv, hprod, shellFlowVec_snd_at_rho f σ₀ σHat (hρ_pos_on K₀ (hK_mem hK₀_in)),
      show ρ_ext K₀ = η * R₀ from hprod.symm]; ring
  have hU2_ds_at : deriv (fun s ↦ U2 (K₀, s)) η = R₀ ^ 2 * f σHat - 2 * K₀ * R₀ ^ 2 := by
    have hρ₀_pos := hρ_pos_on K₀ (hK_mem hK₀_in)
    have hρK₀ : ρ_ext K₀ = auxCoreRadius f σ₀ σHat σBar R₀ K₀ :=
      (h_ext K₀ ⟨hK_mem hK₀_in, hK₀.1⟩).1.symm
    have hprod : η * R₀ = ρ_ext K₀ := by
      rw [hρK₀]; exact auxEta_mul_radius hf h0Hat hHatBar hR₀.le
    have hm : HasDerivAt (fun s : ℝ ↦ s * R₀) R₀ η := by
      simpa using (hasDerivAt_id' η).mul_const R₀
    have h2_snd : HasDerivAt (fun x ↦ (shellFlowVec f σ₀ σHat (ρ_ext K₀) (K₀ * ρ_ext K₀) x).2)
        (fExt f σ₀ (shellFlowVec f σ₀ σHat (ρ_ext K₀) (K₀ * ρ_ext K₀) (η * R₀)).1 -
          (2 / (η * R₀)) *
            (shellFlowVec f σ₀ σHat (ρ_ext K₀) (K₀ * ρ_ext K₀) (η * R₀)).2) (η * R₀) := by
      simpa [Function.comp_def, shellVec_def] using
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
          (p := shellFlowVec f σ₀ σHat (ρ_ext K₀) (K₀ * ρ_ext K₀) (η * R₀))).comp_hasDerivAt
          (η * R₀) (hasDerivAt_shellFlowVec hf σHat hρ₀_pos (mul_pos hη_mem.1 hR₀_pos)
            (K₀ * ρ_ext K₀))
    have hcomp := (h2_snd.comp η hm).const_mul R₀
    change HasDerivAt (fun s ↦ U2 (K₀, s)) _ η at hcomp
    have hη_ne : η ≠ 0 := hη_mem.1.ne'
    have hR₀_ne : R₀ ≠ 0 := hR₀_pos.ne'
    have hcancel : 2 / (η * R₀) * (K₀ * (η * R₀)) = 2 * K₀ := by field_simp [hη_ne, hR₀_ne]
    rw [hcomp.deriv, hprod, ← shellFlow_def, shellFlow_at_rho f σ₀ σHat hρ₀_pos,
      shellFlowVec_snd_at_rho f σ₀ σHat hρ₀_pos, show ρ_ext K₀ = η * R₀ from hprod.symm,
      fExt_eq_of_ge h0Hat.le, hcancel]
    ring
  have hv_eta : v η = -K₀ * R₀ ^ 2 * η * ζ := by
    have hchain := (hU1_fderiv.comp K₀ ((hasFDerivAt_id K₀).prodMk hη_ext_da.hasFDerivAt)
      ).hasDerivAt
    have hp1 : deriv (fun K ↦ U1 (K, η)) K₀ = fderiv ℝ U1 (K₀, η) ((1 : ℝ), (0 : ℝ)) :=
      (hasDerivAt_fst_slice hU1_sub (isOpen_Ioo.prod isOpen_Ioi) ⟨hK₀_in, hη_mem.1⟩).deriv
    have hp2 : deriv (fun s ↦ U1 (K₀, s)) η = fderiv ℝ U1 (K₀, η) ((0 : ℝ), (1 : ℝ)) := by
      have hfd := ((hU1_sub.contDiffAt ((isOpen_Ioo.prod isOpen_Ioi).mem_nhds
        (show (K₀, η) ∈ _ from ⟨hK₀_in, hη_mem.1⟩))).differentiableAt one_ne_zero).hasFDerivAt
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using (hfd.comp η
        ((hasFDerivAt_const K₀ η).prodMk (hasFDerivAt_id η))).hasDerivAt.deriv
    have hvec : ((1 : ℝ), ζ) = ((1 : ℝ), (0 : ℝ)) + ζ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hcomb : HasDerivAt (fun K ↦ U1 (K, η_ext K))
        (v_ext η + ζ * deriv (fun s ↦ U1 (K₀, s)) η) K₀ := by
      refine hchain.congr_deriv ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.id_apply, one_smul]
      rw [hη_ext_at, hvec, map_add, map_smul, smul_eq_mul, ← hp1, ← hp2]
    have hev : (fun K ↦ U1 (K, η_ext K)) =ᶠ[𝓝[Ici K₀] K₀] fun _ ↦ σHat := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hK₀_nh,
        self_mem_nhdsWithin] with K hK hK_ge
      have hK_mem' : K ∈ Ico 0 ((1 / 3 : ℝ) * f σHat) := ⟨hK₀.1.trans hK_ge, by
        linarith [hK.2, min_le_right δ₀ (((1 / 3 : ℝ) * f σHat - K₀) / 2)]⟩
      have hη_K_pos : 0 < auxEta f σ₀ σHat σBar R₀ K :=
        (auxEta_mem_Ioo hf h0Hat hHatBar hK_mem'.1 hK_mem'.2 hR₀).1
      have h1 := (h_ext K ⟨hK_mem hK, hK_mem'.1⟩).2.1
      have h2 := (h_ext K ⟨hK_mem hK, hK_mem'.1⟩).2.2 (auxEta f σ₀ σHat σBar R₀ K) hη_K_pos
      dsimp [U1, η_ext]; rw [← h1, ← shellFlow_def, ← h2]
      exact auxScaledProfile_at_eta hf h0Hat hHatBar hK_mem'.1 hK_mem'.2 hR₀.le
    have h0 := ((hasDerivAt_const K₀ σHat).hasDerivWithinAt (s := Ici K₀)).derivWithin
      (uniqueDiffOn_Ici K₀ K₀ self_mem_Ici)
    have h1 := ((hcomb.hasDerivWithinAt (s := Ici K₀)).congr_of_eventuallyEq hev.symm
      (hev.self_of_nhdsWithin le_rfl).symm).derivWithin (uniqueDiffOn_Ici K₀ K₀ self_mem_Ici)
    have h_eq : v_ext η + ζ * deriv (fun s ↦ U1 (K₀, s)) η = 0 := h1.symm.trans h0
    rw [hU1_ds_at] at h_eq; rw [hv_eq_ext η hη_mem.1]; linarith
  have hq_eta : q_ext η = R₀ ^ 2 * η + R₀ ^ 2 * ζ * (3 * K₀ - f σHat) := by
    have hchain := (hU2_fderiv.comp K₀ ((hasFDerivAt_id K₀).prodMk hη_ext_da.hasFDerivAt)
      ).hasDerivAt
    have hp1 : deriv (fun K ↦ U2 (K, η)) K₀ = fderiv ℝ U2 (K₀, η) ((1 : ℝ), (0 : ℝ)) :=
      (hasDerivAt_fst_slice hU2_sub (isOpen_Ioo.prod isOpen_Ioi) ⟨hK₀_in, hη_mem.1⟩).deriv
    have hp2 : deriv (fun s ↦ U2 (K₀, s)) η = fderiv ℝ U2 (K₀, η) ((0 : ℝ), (1 : ℝ)) := by
      have hfd := ((hU2_sub.contDiffAt ((isOpen_Ioo.prod isOpen_Ioi).mem_nhds
        (show (K₀, η) ∈ _ from ⟨hK₀_in, hη_mem.1⟩))).differentiableAt one_ne_zero).hasFDerivAt
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using (hfd.comp η
        ((hasFDerivAt_const K₀ η).prodMk (hasFDerivAt_id η))).hasDerivAt.deriv
    have hvec : ((1 : ℝ), ζ) = ((1 : ℝ), (0 : ℝ)) + ζ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hcomb : HasDerivAt (fun K ↦ U2 (K, η_ext K))
        (q_ext η + ζ * deriv (fun s ↦ U2 (K₀, s)) η) K₀ := by
      refine hchain.congr_deriv ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.id_apply, one_smul]
      rw [hη_ext_at, hvec, map_add, map_smul, smul_eq_mul, ← hp1, ← hp2]
    have hev : (fun K ↦ U2 (K, η_ext K)) =ᶠ[𝓝[Ici K₀] K₀] fun K ↦ K * R₀ ^ 2 * η_ext K := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hK₀_nh,
        self_mem_nhdsWithin] with K hK _
      have hρ_pos := hρ_pos_on K (hK_mem hK)
      have hprod : η_ext K * R₀ = ρ_ext K := div_mul_cancel₀ _ hR₀_pos.ne'
      dsimp [U2]
      rw [hprod, shellFlowVec_snd_at_rho f σ₀ σHat hρ_pos,
        show ρ_ext K = η_ext K * R₀ from hprod.symm]; ring
    have hrhs_da : HasDerivAt (fun K ↦ K * R₀ ^ 2 * η_ext K)
        (R₀ ^ 2 * η + K₀ * R₀ ^ 2 * ζ) K₀ := by
      have h1 : HasDerivAt (fun K : ℝ ↦ K * R₀ ^ 2) (R₀ ^ 2) K₀ := by
        simpa using (hasDerivAt_id' K₀).mul_const (R₀ ^ 2)
      convert h1.mul hη_ext_da using 1; rw [hη_ext_at]
    have h0 := (hrhs_da.hasDerivWithinAt (s := Ici K₀)).derivWithin
      (uniqueDiffOn_Ici K₀ K₀ self_mem_Ici)
    have h1 := ((hcomb.hasDerivWithinAt (s := Ici K₀)).congr_of_eventuallyEq hev.symm
      (hev.self_of_nhdsWithin le_rfl).symm).derivWithin (uniqueDiffOn_Ici K₀ K₀ self_mem_Ici)
    have h_eq : q_ext η + ζ * deriv (fun s ↦ U2 (K₀, s)) η = R₀ ^ 2 * η + K₀ * R₀ ^ 2 * ζ :=
      h1.symm.trans h0
    rw [hU2_ds_at] at h_eq; linarith
  have hv'_eta_da : HasDerivAt v (R₀ ^ 2 * η + R₀ ^ 2 * ζ * (3 * K₀ - f σHat)) η := by
    rw [← hq_eta]; exact hv_da_ioi η hη_mem.1
  let coeff : ℝ → ℝ := fun s ↦ s ^ 2 * R₀ ^ 2 * deriv (fExt f σ₀) (U1 (K₀, s))
  have hc_cont : ContinuousOn coeff (Icc η 1) :=
    ((continuousOn_pow 2).mul continuousOn_const).mul
      (((contDiff_fExt hf).continuous_deriv le_rfl).comp_continuousOn
        (hU1_sub.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs ↦ ⟨hK₀_in, hη_mem.1.trans_le hs.1⟩))
  have hc_nn : ∀ s ∈ Icc η 1, 0 ≤ coeff s := fun s hs ↦
    mul_nonneg (mul_nonneg (sq_nonneg s) (sq_nonneg R₀)) (deriv_fExt_nonneg hf _)
  have hv_cont_icc : ContinuousOn v (Icc η 1) :=
    (hv_cont_ioi.congr fun s hs ↦ hv_eq_ext s hs).mono fun s hs ↦ hη_mem.1.trans_le hs.1
  have hq_cont_icc : ContinuousOn q_ext (Icc η 1) :=
    hq_cont_ioi.mono fun s hs ↦ hη_mem.1.trans_le hs.1
  have hK_zero : K₀ = 0 → (∀ s ∈ Icc η 1, v s = 0) ∧ ζ = η / f σHat := fun hK0 ↦ by
    have hv_eta0 : v η = 0 := by rw [hv_eta, hK0]; ring
    have hall := linear_radial_dirichlet_zero hη_mem.1 hη_mem.2 hv_cont_icc hq_cont_icc hc_cont
      hc_nn (fun s hs ↦ hv_da_ioi s (hη_mem.1.trans hs.1))
      (fun s hs ↦ hsq_q_da s (hη_mem.1.trans hs.1)) hv_eta0 hv_one
    have hq_eta0 : q_ext η = 0 := (hall η (left_mem_Icc.mpr hη_mem.2.le)).2
    have hζ_eq : ζ = η / f σHat := by
      have h1 : R₀ ^ 2 * η + R₀ ^ 2 * ζ * (3 * K₀ - f σHat) = 0 := by
        rw [← hq_eta]; exact hq_eta0
      rw [hK0] at h1
      have h2 : η - ζ * f σHat = 0 :=
        mul_left_cancel₀ (pow_ne_zero 2 hR₀_pos.ne') (by linarith [h1])
      rw [eq_div_iff (hf.pos h0Hat).ne']; linarith
    exact ⟨fun s hs ↦ (hall s hs).1, hζ_eq⟩
  have hK_pos : 0 < K₀ → ∀ s ∈ Ioo η 1, v s < 0 := fun hK0_pos s hs ↦ by
    have hv_eta_neg : v η < 0 := by
      have hη_pos : 0 < η := hη_mem.1
      rw [hv_eta]
      have h1 : 0 < K₀ * R₀ ^ 2 * η * ζ := by positivity
      linarith
    by_contra hge; push Not at hge
    obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc hs.1.le
      (hv_cont_icc.mono (Icc_subset_Icc_right hs.2.le)) ⟨hv_eta_neg.le, hge⟩
    have ha_gt : η < a := lt_of_le_of_ne ha_mem.1 fun h ↦ by linarith [h ▸ ha_eq]
    have ha_lt : a < 1 := ha_mem.2.trans_lt hs.2
    have hdir := linear_radial_dirichlet_zero (hη_mem.1.trans ha_gt) ha_lt
      (hv_cont_icc.mono (Icc_subset_Icc_left ha_gt.le))
      (hq_cont_icc.mono (Icc_subset_Icc_left ha_gt.le))
      (hc_cont.mono (Icc_subset_Icc_left ha_gt.le))
      (fun x hx ↦ hc_nn x ⟨ha_gt.le.trans hx.1, hx.2⟩)
      (fun x hx ↦ hv_da_ioi x (hη_mem.1.trans (ha_gt.trans hx.1)))
      (fun x hx ↦ hsq_q_da x (hη_mem.1.trans (ha_gt.trans hx.1))) ha_eq hv_one
    have hivp := linear_radial_ivp_zero hη_mem.1 hη_mem.2.le ⟨ha_gt.le, ha_lt.le⟩
      hv_cont_icc hq_cont_icc hc_cont
      (fun x hx ↦ hv_da_ioi x (hη_mem.1.trans hx.1))
      (fun x hx ↦ hsq_q_da x (hη_mem.1.trans hx.1))
      (hdir a (left_mem_Icc.mpr ha_lt.le)).1 (hdir a (left_mem_Icc.mpr ha_lt.le)).2
    linarith [(hivp η (left_mem_Icc.mpr hη_mem.2.le)).1]
  refine ⟨hζ_pos, hv_c2, hv_one, hv_eta, hv'_eta_da, hv'_eta_da.deriv,
    fun s hs ↦ hv_ode s hs.1.le, hK_zero, hK_pos⟩

/-! ### 4. Strict Monotonicity of `auxCoreRadius` and `auxEta` in `K` -/

/-- Strict monotonicity of `K ↦ auxCoreRadius f σ₀ σHat σBar R K` on `[0, f(σ̂) / 3)`. -/
theorem strictMonoOn_auxCoreRadius_K {f : ℝ → ℝ} {σ₀ σHat σBar R : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hR : criticalRadius f σ₀ σHat σBar < R) :
    StrictMonoOn (fun K ↦ auxCoreRadius f σ₀ σHat σBar R K) (Ico 0 ((1 / 3 : ℝ) * f σHat)) :=
  (auxCoreRadius_props hf h0Hat hHatBar).2.2.1 R hR

/-- Strict monotonicity of `K ↦ auxEta f σ₀ σHat σBar R K` on `[0, f(σ̂) / 3)`. -/
theorem strictMonoOn_auxEta_K {f : ℝ → ℝ} {σ₀ σHat σBar R : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hR : criticalRadius f σ₀ σHat σBar < R) :
    StrictMonoOn (fun K ↦ auxEta f σ₀ σHat σBar R K) (Ico 0 ((1 / 3 : ℝ) * f σHat)) := by
  have hR_pos := (criticalRadius_pos hf h0Hat hHatBar).trans hR
  intro K₁ hK₁ K₂ hK₂ h12
  simp_rw [auxEta_def, shootEta_def, ← auxCoreRadius_def]
  exact div_lt_div_of_pos_right (strictMonoOn_auxCoreRadius_K hf h0Hat hHatBar hR hK₁ hK₂ h12)
    hR_pos

end Papers.arxiv_2501_04212
