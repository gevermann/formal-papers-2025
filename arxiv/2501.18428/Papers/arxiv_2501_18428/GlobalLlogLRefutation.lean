module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18428.InfinitePeriodLimit
public import Papers.arxiv_2501_18428.PhysicalWitnesses

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Refutation of Global `v ∈ C(0, T; L log L(ℝ))` in Proposition 1 (`\label{prop.PMinfty}`)

This module formalizes the counterexample / refutation for the global spatial `L log L(ℝ)`
claim in Proposition 1 (`main.tex` line 414) of `arXiv:2501.18428` under standard Lean axioms:

1. `not_memLlogL_of_isDistributionalTransportSolution`: for any `T > 0`, `K ∈ L¹(ℝ)`, and initial
   datum `v₀` bounded below by `c₀ > 0` on a right half-line `[a, ∞)`, **no** continuous bounded
   distributional solution `(v, vx)` with `vx ∈ L¹(ℝ × (0, T))` can satisfy
   `v(·, t) ∈ L log L(ℝ)` at any `t ∈ [0, T]` (because `v(·, t) ∈ L log L(ℝ)` forces
   `v(·, t) ∈ L¹(ℝ)`, whereas `∫_ℝ v(x, t) ρ_n(x) dx = ∫_ℝ v₀(x) ρ_n(x) dx + o(1) ≥ c₀ - o(1)`
   for translating unit-mass smooth bumps `ρ_n` supported on `[a + n, ∞)`).
2. `prop_PMinfty_global_llogL_refutation_of_isKernelH2`,
   `prop_PMinfty_global_llogL_refutation`, and
   `prop_PMinfty_global_llogL_refutation_h2Prime`: instantiations on Section 6's `(H1)` datum
   `section6InitialData` (`v₀(x) = (2 / π) arctan(x) + 1 ≥ 1` on `[0, ∞)`) with both Section 6's
   Peierls–Nabarro `(H2)` kernel and the `(H2) ∧ (H2)'` kernel `gaussianSecondDerivKernel`,
   confirming that Proposition 1's repaired local `L log L([-R, R])` conclusion holds while global
   `v(·, t) ∈ L log L(ℝ)` fails for every `t ∈ [0, T]`.

## Source correspondence

`main.tex` (`arXiv:2501.18428`):
* Section 2.3, Proposition 1 (`\label{prop.PMinfty}`, `main.tex` lines 411–417) and Section 6
  (`main.tex` lines 1301–1310): `not_memLlogL_of_isDistributionalTransportSolution`,
  `section6InitialData_ge_one_of_nonneg`, `prop_PMinfty_global_llogL_refutation_of_isKernelH2`,
  `prop_PMinfty_global_llogL_refutation`, `prop_PMinfty_global_llogL_refutation_h2Prime`.

## Formalization notes

* `main.tex` line 414 states `v ∈ C(0, T; L log L(ℝ))`. Since `(H1)` only assumes `v₀ ∈ L^∞(ℝ)` and
  `∂_x v₀ ∈ L¹(ℝ) ∩ L log L(ℝ)` (for instance, Section 6's `v₀(x) = (2 / π) arctan(x) + 1`),
  `v₀` need not lie in `L¹(ℝ)` and `v(·, t)` cannot lie in `L log L(ℝ)` at any `t ∈ [0, T]`
  whenever `vx ∈ L¹(ℝ × (0, T))` (`not_memLlogL_of_isDistributionalTransportSolution`). The sharp
  repaired statement proven in `prop_PMinfty` (`InfinitePeriodLimit.lean`) is
  `v ∈ L^∞(ℝ × (0, T)) ∩ C(ℝ × [0, T])` and `∀ R : ℝ, t ↦ v(·, t) ∈ C([0, T]; L log L([-R, R]))`,
  together with `∂_x v ∈ L^∞(0, T; L log L(ℝ))`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2501_18428

private lemma exists_mem_Ioo_of_ae_vol {p : ℝ → Prop} (hp : ∀ᵐ y ∂volume, p y) {a b : ℝ}
    (hab : a < b) : ∃ y ∈ Ioo a b, p y := by
  by_contra hnone
  push Not at hnone
  have hnull : volume (Ioo a b) = 0 := measure_mono_null (fun y hy ↦ hnone y hy) (ae_iff.1 hp)
  rw [Real.volume_Ioo] at hnull
  linarith [ENNReal.ofReal_eq_zero.1 hnull]

private lemma eq_zero_of_ae_eq_zero_Ioo {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Continuous f) (hae : ∀ᵐ t ∂volume, t ∈ Ioo a b → f t = 0) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) : f t₀ = 0 := by
  have hIoo : EqOn f (fun _ ↦ 0) (Ioo a b) := fun x hx ↦ by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1 hf.continuousAt ε hε
    let u : ℝ := max (x - δ) a
    let v : ℝ := min (x + δ) b
    have hu : u < x := max_lt (by linarith) hx.1
    have hv : x < v := lt_min (by linarith) hx.2
    obtain ⟨y, hy, hy0⟩ := exists_mem_Ioo_of_ae_vol hae (hu.trans hv)
    have hy_Ioo : y ∈ Ioo a b :=
      ⟨(le_max_right _ _).trans_lt hy.1, hy.2.trans_le (min_le_right _ _)⟩
    have hy_dist : dist y x < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_left (x - δ) a).trans_lt hy.1],
        by linarith [hy.2.trans_le (min_le_left (x + δ) b)]⟩
    have h1 := hclose hy_dist
    rw [hy0 hy_Ioo, dist_comm] at h1
    exact h1.le
  have h1 : Ioo a b ⊆ f ⁻¹' {(0 : ℝ)} := fun x hx ↦ hIoo hx
  have hclos : closure (Ioo a b) ⊆ f ⁻¹' {(0 : ℝ)} :=
    closure_minimal h1 (isClosed_singleton.preimage hf)
  rw [closure_Ioo hab.ne] at hclos
  exact hclos ht₀

private lemma continuous_weakDeriv_t_eq_primitive {T : ℝ} (hT : 0 < T)
    {W g : ℝ → ℝ} (hW_cont : Continuous W) (hg_int : IntegrableOn g (Ioo 0 T) volume)
    (hwd : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo 0 T →
      ∫ t in Ioo 0 T, W t * deriv η t = - ∫ t in Ioo 0 T, g t * η t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) :
    W t₀ - W 0 = ∫ t in (0 : ℝ)..t₀, g t := by
  let g₀ : ℝ → ℝ := (Ioo 0 T).indicator g
  have hg₀_int : Integrable g₀ volume := hg_int.integrable_indicator measurableSet_Ioo
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g₀ s
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hg₀_int.intervalIntegrable) 0
  have hG_eq : ∀ t ∈ Icc 0 T, G t = ∫ s in (0 : ℝ)..t, g s := fun t ht ↦ by
    dsimp only [G]
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      dsimp only [g₀]
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
      exact indicator_of_mem hsT g
  have hG_ibp : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo 0 T →
      ∫ t in Ioo 0 T, G t * deriv η t = - ∫ t in Ioo 0 T, g t * η t := by
    intro η hη hη_supp hη_sub
    have hibp := intervalIntegral_primitive_mul_deriv hT.le hg₀_int.integrableOn
      (hη.of_le (WithTop.coe_le_coe.2 le_top))
    have hηT : η T = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ (hη_sub hmem).2.ne rfl
    rw [hηT, mul_zero, zero_sub] at hibp
    have hlhs : ∫ t in (0 : ℝ)..T, G t * deriv η t = ∫ t in Ioo 0 T, G t * deriv η t := by
      rw [intervalIntegral.integral_of_le hT.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hrhs : ∫ t in (0 : ℝ)..T, g₀ t * η t = ∫ t in Ioo 0 T, g t * η t := by
      rw [intervalIntegral.integral_of_le hT.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        dsimp only [g₀]; rw [indicator_of_mem ht]
    rw [← hlhs, ← hrhs]
    exact hibp
  let D : ℝ → ℝ := fun t ↦ W t - G t
  have hD_cont : Continuous D := hW_cont.sub hG_cont
  have hD_wd : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo 0 T → ∫ t in Ioo 0 T, D t * deriv η t = 0 := by
    intro η hη hη_supp hη_sub
    have hd_cont : Continuous (deriv η) := hη.continuous_deriv (WithTop.coe_le_coe.2 le_top)
    have hint1 : IntegrableOn (fun t ↦ W t * deriv η t) (Ioo 0 T) volume :=
      ((hW_cont.mul hd_cont).integrable_of_hasCompactSupport hη_supp.deriv.mul_left).integrableOn
    have hint2 : IntegrableOn (fun t ↦ G t * deriv η t) (Ioo 0 T) volume :=
      ((hG_cont.mul hd_cont).integrable_of_hasCompactSupport hη_supp.deriv.mul_left).integrableOn
    have hsplit : (fun t ↦ D t * deriv η t) = fun t ↦ W t * deriv η t - G t * deriv η t := by
      ext t; dsimp only [D]; ring
    rw [hsplit, integral_sub hint1 hint2, hwd η hη hη_supp hη_sub,
      hG_ibp η hη hη_supp hη_sub, sub_self]
  let Bχ : ContDiffBump (T / 2) := ⟨T / 4, T / 3, by positivity, by linarith⟩
  let χ₀ : ℝ → ℝ := Bχ.normed volume
  have hχ₀_sm : ContDiff ℝ (⊤ : ℕ∞) χ₀ := Bχ.contDiff_normed
  have hχ₀_supp : HasCompactSupport χ₀ := Bχ.hasCompactSupport_normed
  have hχ₀_sub : tsupport χ₀ ⊆ Ioo 0 T := by
    rw [Bχ.tsupport_normed_eq]
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    dsimp only [Bχ] at ht
    exact ⟨by linarith, by linarith⟩
  have hχ₀_int : ∫ t in Ioo 0 T, χ₀ t = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hχ₀_sub hm)]
    exact Bχ.integral_normed
  let c : ℝ := ∫ t in Ioo 0 T, D t * χ₀ t
  have hDc_cont : Continuous (fun s ↦ D s - c) := hD_cont.sub continuous_const
  have hD_ae : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → (fun s ↦ D s - c) t = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hDc_cont.locallyIntegrable.locallyIntegrableOn (Ioo 0 T))
      fun ψ hψ hψ_supp hψ_sub ↦ ?_
    let Iψ : ℝ := ∫ t in Ioo 0 T, ψ t
    let ξ : ℝ → ℝ := fun t ↦ ψ t - Iψ * χ₀ t
    have hξ_sm : ContDiff ℝ (⊤ : ℕ∞) ξ := hψ.sub (contDiff_const.mul hχ₀_sm)
    let K : Set ℝ := tsupport ψ ∪ tsupport χ₀
    have hK_comp : IsCompact K := hψ_supp.isCompact.union hχ₀_supp.isCompact
    have hK_ne : K.Nonempty := ⟨T / 2, Or.inr (by
      rw [Bχ.tsupport_normed_eq, Metric.mem_closedBall, dist_self]
      linarith [Bχ.rOut_pos])⟩
    have hK_sub : K ⊆ Ioo 0 T := union_subset hψ_sub hχ₀_sub
    have hξ_out : ∀ t, t ∉ K → ξ t = 0 := fun t ht ↦ by
      have h1 : t ∉ tsupport ψ := fun hm ↦ ht (Or.inl hm)
      have h2 : t ∉ tsupport χ₀ := fun hm ↦ ht (Or.inr hm)
      dsimp only [ξ]
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2, mul_zero,
        sub_zero]
    have hξ_supp : HasCompactSupport ξ :=
      HasCompactSupport.of_support_subset_isCompact hK_comp fun t ht ↦ by
        by_contra hnot
        exact ht (hξ_out t hnot)
    have hξ_int_Ioo : ∫ t in Ioo 0 T, ξ t = 0 := by
      have h1 : IntegrableOn ψ (Ioo 0 T) volume :=
        (hψ.continuous.integrable_of_hasCompactSupport hψ_supp).integrableOn
      have h2 : IntegrableOn (fun t ↦ Iψ * χ₀ t) (Ioo 0 T) volume :=
        (hχ₀_sm.continuous.integrable_of_hasCompactSupport hχ₀_supp).integrableOn.const_mul Iψ
      change ∫ t in Ioo 0 T, (ψ t - Iψ * χ₀ t) = 0
      rw [integral_sub h1 h2, integral_const_mul, hχ₀_int, mul_one]
      exact sub_self Iψ
    have hξ_int_all : ∫ t, ξ t = 0 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
        hξ_out t fun hm ↦ ht (hK_sub hm)]
      exact hξ_int_Ioo
    obtain ⟨tMin, htMin_mem, htMin_le⟩ := hK_comp.exists_isMinOn hK_ne continuousOn_id
    obtain ⟨tMax, htMax_mem, htMax_ge⟩ := hK_comp.exists_isMaxOn hK_ne continuousOn_id
    have htMin_ioo : tMin ∈ Ioo 0 T := hK_sub htMin_mem
    have htMax_ioo : tMax ∈ Ioo 0 T := hK_sub htMax_mem
    let a₁ : ℝ := tMin / 2
    let b₁ : ℝ := (tMax + T) / 2
    have ha₁_pos : 0 < a₁ := by dsimp [a₁]; linarith [htMin_ioo.1]
    have ha₁_lt : a₁ < tMin := by dsimp [a₁]; linarith [htMin_ioo.1]
    have hb₁_gt : tMax < b₁ := by dsimp [b₁]; linarith [htMax_ioo.2]
    have hb₁_lt : b₁ < T := by dsimp [b₁]; linarith [htMax_ioo.2]
    let η : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ξ s
    have hη_deriv : ∀ t, HasDerivAt η (ξ t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right (hξ_sm.continuous.intervalIntegrable 0 t)
        (hξ_sm.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) hξ_sm.continuous.continuousAt
    have hderiv_η : deriv η = ξ := funext fun t ↦ (hη_deriv t).deriv
    have hη_sm : ContDiff ℝ (⊤ : ℕ∞) η :=
      contDiff_succ_iff_deriv.2 ⟨fun t ↦ (hη_deriv t).differentiableAt, by simp,
        hderiv_η ▸ hξ_sm⟩
    have hη_out : ∀ t, t ∉ Icc a₁ b₁ → η t = 0 := fun t ht ↦ by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · dsimp only [η]
        rcases le_or_gt 0 t with h0t | ht0
        · rw [intervalIntegral.integral_of_le h0t]
          exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
            hξ_out s fun hm ↦ by linarith [show tMin ≤ s from htMin_le hm, hs.2]
        · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht0.le,
            setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
              hξ_out s fun hm ↦ by
                linarith [show tMin ≤ s from htMin_le hm, hs.2, ht0], neg_zero]
      · dsimp only [η]
        have htot : ∫ s in (0 : ℝ)..t, ξ s = ∫ s, ξ s := by
          rw [intervalIntegral.integral_of_le
            (by linarith [ha₁_pos, show tMin ≤ tMax from htMin_le htMax_mem, hb₁_gt])]
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
          rw [mem_Ioc, not_and_or, not_lt, not_le] at hs
          exact hξ_out s fun hm ↦ by
            rcases hs with hs0 | hst
            · linarith [(hK_sub hm).1]
            · linarith [show s ≤ tMax from htMax_ge hm]
        rw [htot, hξ_int_all]
    have hη_supp : HasCompactSupport η :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a₁) (b := b₁))
        fun t ht ↦ by by_contra hnot; exact ht (hη_out t hnot)
    have hη_sub : tsupport η ⊆ Ioo 0 T :=
      (closure_minimal (fun t ht ↦ by by_contra hnot; exact ht (hη_out t hnot))
        isClosed_Icc).trans (Icc_subset_Ioo ha₁_pos hb₁_lt)
    have htest := hD_wd η hη_sm hη_supp hη_sub
    rw [hderiv_η] at htest
    have hDψ : IntegrableOn (fun t ↦ D t * ψ t) (Ioo 0 T) volume :=
      ((hD_cont.mul hψ.continuous).integrable_of_hasCompactSupport hψ_supp.mul_left).integrableOn
    have hDχ : IntegrableOn (fun t ↦ D t * χ₀ t) (Ioo 0 T) volume :=
      ((hD_cont.mul hχ₀_sm.continuous).integrable_of_hasCompactSupport
        hχ₀_supp.mul_left).integrableOn
    have hsplit : (fun t ↦ D t * ξ t) = fun t ↦ D t * ψ t - Iψ * (D t * χ₀ t) := by
      ext t; dsimp only [ξ]; ring
    rw [hsplit, integral_sub hDψ (hDχ.const_mul Iψ), integral_const_mul] at htest
    have hgoal_eq : (fun t ↦ ψ t • (D t - c)) = fun t ↦ D t * ψ t - c * ψ t := by
      ext t; simp only [smul_eq_mul]; ring
    have hψ_int : IntegrableOn ψ (Ioo 0 T) volume :=
      (hψ.continuous.integrable_of_hasCompactSupport hψ_supp).integrableOn
    have hsub_all : ∫ t, ψ t • (D t - c) = ∫ t in Ioo 0 T, ψ t • (D t - c) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hψ_sub hm), zero_smul]).symm
    rw [hsub_all, hgoal_eq, integral_sub hDψ (hψ_int.const_mul c), integral_const_mul]
    dsimp only [Iψ, c] at htest ⊢
    linarith
  have hD_t₀ := eq_zero_of_ae_eq_zero_Ioo hT (hD_cont.sub continuous_const) hD_ae ht₀
  have hD_0 := eq_zero_of_ae_eq_zero_Ioo hT (hD_cont.sub continuous_const) hD_ae ⟨le_rfl, hT.le⟩
  dsimp only [Pi.sub_apply, D] at hD_t₀ hD_0
  have hG_0 : G 0 = 0 := by dsimp only [G]; rw [intervalIntegral.integral_same]
  rw [hG_0, sub_zero] at hD_0
  rw [hG_eq t₀ ht₀] at hD_t₀
  linarith

/-- **Refutation of global spatial `L log L(ℝ)` membership** for distributional transport solutions:
if `0 < T`, `K ∈ L¹(ℝ)`, `v₀(x) ≥ c₀ > 0` for all `x ≥ a`, `v` is continuous and bounded on
`ℝ × ℝ`, `vx ∈ L¹(ℝ × (0, T))`, and `(v, vx)` solves `\label{non periodic equation}`
(`IsDistributionalTransportSolution T K v₀ v vx`), then `v(·, t) ∉ L log L(ℝ)` for **every**
`t ∈ [0, T]`. -/
theorem not_memLlogL_of_isDistributionalTransportSolution
    {T a c₀ α : ℝ} (hT : 0 < T) (hc₀ : 0 < c₀)
    {K v₀ : ℝ → ℝ} (hK : Integrable K volume) (hv₀_ge : ∀ x, a ≤ x → c₀ ≤ v₀ x)
    {v vx : ℝ × ℝ → ℝ} (hv_cont : Continuous v) (hv_linf : ∀ x t, |v (x, t)| ≤ α)
    (hvx_int : IntegrableOn vx (univ ×ˢ Ioo 0 T) volume)
    (hpde : IsDistributionalTransportSolution T K v₀ v vx) :
    ∀ t ∈ Icc 0 T, ¬ MemLlogL (fun x ↦ v (x, t)) volume := by
  intro t₀ ht₀ ht₀_llogL
  have hv_t₀_int : Integrable (fun x ↦ v (x, t₀)) volume := ht₀_llogL.integrable
  let B : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let ρ₀ : ℝ → ℝ := B.normed volume
  let ρ : ℕ → ℝ → ℝ := fun n x ↦ ρ₀ (x - (a + (n : ℝ) + 1))
  have hρ_sm : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ρ n) := fun n ↦
    B.contDiff_normed.comp (contDiff_id.sub contDiff_const)
  have hρ_nn : ∀ n x, 0 ≤ ρ n x := fun n x ↦ B.nonneg_normed _
  have hρ_supp_sub : ∀ (n : ℕ) (x : ℝ),
      x ∉ Icc (a + (n : ℝ) + 1 / 2) (a + (n : ℝ) + 3 / 2) → ρ n x = 0 := fun n x hx ↦ by
    dsimp only [ρ, ρ₀]
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ hx ?_
    rw [B.tsupport_normed_eq, Metric.mem_closedBall, Real.dist_0_eq_abs, abs_le] at hm
    dsimp only [B] at hm
    exact ⟨by linarith, by linarith⟩
  have hρ_zero_lt : ∀ (n : ℕ) (x : ℝ), x < a + (n : ℝ) → ρ n x = 0 := fun n x hx ↦
    hρ_supp_sub n x fun hm ↦ by linarith [hm.1]
  have hρ_int : ∀ n, Integrable (ρ n) volume := fun n ↦
    (B.integrable_normed (μ := volume)).comp_sub_right (a + (n : ℝ) + 1)
  have hρ_integral : ∀ n, ∫ x, ρ n x = 1 := fun n ↦ by
    dsimp only [ρ]
    rw [integral_sub_right_eq_self ρ₀ (a + (n : ℝ) + 1)]
    exact B.integral_normed
  obtain ⟨Mρ, hMρ⟩ := B.hasCompactSupport_normed (μ := volume).exists_bound_of_continuous
    B.continuous_normed
  let Mρ₀ : ℝ := max Mρ 0
  have hMρ₀_nn : 0 ≤ Mρ₀ := le_max_right Mρ 0
  have hρ_le : ∀ n x, ρ n x ≤ Mρ₀ := fun n x ↦
    ((Real.norm_eq_abs _).symm.trans_le (hMρ (x - (a + (n : ℝ) + 1)))).trans'
      (le_abs_self _) |>.trans (le_max_left Mρ 0)
  have hα_nn : 0 ≤ max α 0 := le_max_right α 0
  let vel : ℝ × ℝ → ℝ := fun p ↦ nonlocalConv K (fun z ↦ v (z, p.2)) p.1
  have hvel_cont : Continuous vel := continuous_nonlocalConv hK hv_cont hv_linf
  have hvel_bd : ∀ p : ℝ × ℝ, |vel p| ≤ l1NormReal K * max α 0 := fun p ↦ by
    have hK_sub : Integrable (fun z ↦ K (p.1 - z)) volume := hK.comp_sub_left p.1
    have hint : Integrable (fun z ↦ K (p.1 - z) * v (z, p.2)) volume := by
      refine (hK_sub.norm.mul_const (max α 0)).mono'
        (hK_sub.aestronglyMeasurable.mul
          ((hv_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable))
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hv_linf z p.2).trans (le_max_left α 0)) (abs_nonneg _)
    have hnorm := norm_integral_le_integral_norm (fun z ↦ K (p.1 - z) * v (z, p.2)) (μ := volume)
    rw [Real.norm_eq_abs] at hnorm
    have hmono := integral_mono hint.norm (hK_sub.abs.mul_const (max α 0)) fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hv_linf z p.2).trans (le_max_left α 0)) (abs_nonneg _)
    rw [integral_mul_const, integral_sub_left_eq_self (fun z ↦ |K z|) volume p.1,
      ← l1NormReal_def] at hmono
    dsimp only [vel]
    rw [nonlocalConv_def]
    exact hnorm.trans hmono
  let Ω : Set (ℝ × ℝ) := univ ×ˢ Ioo 0 T
  let F : ℝ × ℝ → ℝ := fun p ↦ vel p * vx p
  have hF_int : IntegrableOn F Ω volume := by
    refine (hvx_int.norm.const_mul (l1NormReal K * max α 0)).mono'
      (hvel_cont.aestronglyMeasurable.mul hvx_int.aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hvel_bd p) (abs_nonneg _)
  let μI : Measure ℝ := volume
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  have hμΩ : (volume.restrict Ω : Measure (ℝ × ℝ)) = μI.prod μT := by
    dsimp only [Ω, μI, μT]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hF_prod : Integrable F (μI.prod μT) := by rwa [← hμΩ]
  let W : ℕ → ℝ → ℝ := fun n t ↦ ∫ x, v (x, t) * ρ n x
  let g : ℕ → ℝ → ℝ := fun n t ↦ ∫ x, F (x, t) * ρ n x
  have hW_cont : ∀ n, Continuous (W n) := fun n ↦
    MeasureTheory.continuous_of_dominated
      (F := fun (t : ℝ) (x : ℝ) ↦ v (x, t) * ρ n x)
      (bound := fun x ↦ max α 0 * |ρ n x|)
      (fun t ↦ ((hv_cont.comp (continuous_id.prodMk continuous_const)).mul
        (hρ_sm n).continuous).aestronglyMeasurable)
      (fun t ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right ((hv_linf x t).trans (le_max_left α 0)) (abs_nonneg _))
      ((hρ_int n).abs.const_mul (max α 0))
      (Eventually.of_forall fun x ↦
        (hv_cont.comp (continuous_const.prodMk continuous_id)).mul continuous_const)
  have hFρ_int : ∀ n, Integrable (fun p : ℝ × ℝ ↦ F p * ρ n p.1) (μI.prod μT) := fun n ↦ by
    refine (hF_prod.norm.const_mul Mρ₀).mono'
      (hF_prod.aestronglyMeasurable.mul
        ((hρ_sm n).continuous.comp continuous_fst).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn n p.1), Real.norm_eq_abs, mul_comm Mρ₀]
    exact mul_le_mul_of_nonneg_left (hρ_le n p.1) (abs_nonneg _)
  have hg_int : ∀ n, IntegrableOn (g n) (Ioo 0 T) volume := fun n ↦ by
    change Integrable (fun t ↦ ∫ x, F (x, t) * ρ n x ∂μI) μT
    exact (hFρ_int n).integral_prod_right
  have hwd_t : ∀ n, ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo 0 T → ∫ t in Ioo 0 T, W n t * deriv η t = - ∫ t in Ioo 0 T, g n t * η t :=
    fun n η hη_sm hη_supp hη_sub ↦ by
      let φ : ℝ × ℝ → ℝ := fun p ↦ ρ n p.1 * η p.2
      have hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ :=
        ((hρ_sm n).comp contDiff_fst).mul (hη_sm.comp contDiff_snd)
      have hφ_supp : HasCompactSupport φ :=
        HasCompactSupport.of_support_subset_isCompact
          ((isCompact_Icc (a := a + (n : ℝ) + 1 / 2) (b := a + (n : ℝ) + 3 / 2)).prod
            hη_supp.isCompact) fun p hp ↦ by
            by_contra hnot
            apply hp
            dsimp only [φ]
            rw [mem_prod, not_and_or] at hnot
            rcases hnot with h1 | h2
            · rw [hρ_supp_sub n p.1 h1, zero_mul]
            · rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]
      have hφ_sub : tsupport φ ⊆ Ω := by
        have hsub : Function.support φ ⊆
            Icc (a + (n : ℝ) + 1 / 2) (a + (n : ℝ) + 3 / 2) ×ˢ tsupport η := fun p hp ↦ by
          by_contra hnot
          apply hp
          dsimp only [φ]
          rw [mem_prod, not_and_or] at hnot
          rcases hnot with h1 | h2
          · rw [hρ_supp_sub n p.1 h1, zero_mul]
          · rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]
        exact (closure_minimal hsub (isClosed_Icc.prod (isClosed_tsupport η))).trans
          (prod_mono (subset_univ _) hη_sub)
      have hpde_test := hpde.pde φ hφ_sm hφ_supp hφ_sub
      have hd_eq : ∀ p : ℝ × ℝ, deriv (fun t ↦ φ (p.1, t)) p.2 = ρ n p.1 * deriv η p.2 := fun p ↦
        ((hη_sm.differentiable (by simp) p.2).hasDerivAt.const_mul (ρ n p.1)).deriv
      have hdη_cont : Continuous (deriv η) := hη_sm.continuous_deriv (WithTop.coe_le_coe.2 le_top)
      have hvρdη_int : Integrable (fun p : ℝ × ℝ ↦ v p * (ρ n p.1 * deriv η p.2))
          (μI.prod μT) := by
        have hm : Integrable (fun p : ℝ × ℝ ↦ (max α 0 * |ρ n p.1|) * |deriv η p.2|)
            (μI.prod μT) :=
          ((hρ_int n).abs.const_mul (max α 0)).mul_prod
            ((hdη_cont.integrable_of_hasCompactSupport hη_supp.deriv).abs.integrableOn)
        refine hm.mono'
          ((hv_cont.aestronglyMeasurable).mul
            (((hρ_sm n).continuous.comp continuous_fst).mul
              (hdη_cont.comp continuous_snd)).aestronglyMeasurable)
          (Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((hv_linf p.1 p.2).trans (le_max_left α 0)) (abs_nonneg _))
          (abs_nonneg _)
      obtain ⟨Bη, hBη⟩ := hη_supp.exists_bound_of_continuous hη_sm.continuous
      have hrhs_int : Integrable (fun p : ℝ × ℝ ↦ F p * (ρ n p.1 * η p.2)) (μI.prod μT) := by
        refine ((hFρ_int n).norm.const_mul (max Bη 0)).mono'
          (hF_prod.aestronglyMeasurable.mul
            (((hρ_sm n).continuous.comp continuous_fst).mul
              (hη_sm.continuous.comp continuous_snd)).aestronglyMeasurable)
          (Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, show F p * (ρ n p.1 * η p.2) = η p.2 * (F p * ρ n p.1) by ring,
          abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (((Real.norm_eq_abs _).symm.trans_le (hBη p.2)).trans (le_max_left Bη 0))
          (abs_nonneg _)
      have hlhs_fub : ∫ p in Ω, v p * deriv (fun t ↦ φ (p.1, t)) p.2 =
          ∫ t in Ioo 0 T, W n t * deriv η t := by
        have hcongr : ∫ p in Ω, v p * deriv (fun t ↦ φ (p.1, t)) p.2 =
            ∫ p, v p * (ρ n p.1 * deriv η p.2) ∂(μI.prod μT) := by
          rw [hμΩ]; exact integral_congr_ae (Eventually.of_forall fun p ↦ by
            dsimp only; rw [hd_eq p])
        rw [hcongr, integral_prod_symm _ hvρdη_int]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only [W]
        rw [← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      have hrhs_fub : ∫ p in Ω, F p * φ p = ∫ t in Ioo 0 T, g n t * η t := by
        have hcongr : ∫ p in Ω, F p * φ p = ∫ p, F p * (ρ n p.1 * η p.2) ∂(μI.prod μT) := by
          rw [hμΩ]
        rw [hcongr, integral_prod_symm _ hrhs_int]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only [g]
        rw [← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      rw [hlhs_fub, hrhs_fub] at hpde_test
      linarith
  have h_ftc : ∀ n, W n t₀ - W n 0 = ∫ t in (0 : ℝ)..t₀, g n t := fun n ↦
    continuous_weakDeriv_t_eq_primitive hT (hW_cont n) (hg_int n) (hwd_t n) ht₀
  have hv₀_cont : Continuous v₀ := by
    have heq : v₀ = fun x ↦ v (x, 0) := funext fun x ↦ (hpde.init x).symm
    rw [heq]; exact hv_cont.comp (continuous_id.prodMk continuous_const)
  have hW0_ge : ∀ n, c₀ ≤ W n 0 := fun n ↦ by
    have h_v₀ : W n 0 = ∫ x, v₀ x * ρ n x := by
      dsimp only [W]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hpde.init x])
    have hc₀_eq : c₀ = ∫ x, c₀ * ρ n x := by rw [integral_const_mul, hρ_integral n, mul_one]
    have hv₀_int : Integrable (fun x ↦ v₀ x * ρ n x) volume :=
      ((hv₀_cont.mul (hρ_sm n).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := a + (n : ℝ) + 1 / 2) (b := a + (n : ℝ) + 3 / 2)) fun x hx ↦ by
            by_contra hnot; apply hx; dsimp only [Pi.mul_apply]
            rw [hρ_supp_sub n x hnot, mul_zero]))
    rw [h_v₀, hc₀_eq]
    refine integral_mono ((hρ_int n).const_mul c₀) hv₀_int fun x ↦ ?_
    by_cases hx : x < a + (n : ℝ)
    · rw [hρ_zero_lt n x hx, mul_zero, mul_zero]
    · have hax : a ≤ x := by linarith [not_lt.1 hx, Nat.cast_nonneg (α := ℝ) n]
      exact mul_le_mul_of_nonneg_right (hv₀_ge x hax) (hρ_nn n x)
  have hWt₀_le : ∀ n, |W n t₀| ≤ Mρ₀ * ∫ x, (Ici (a + (n : ℝ))).indicator (fun z ↦ |v (z, t₀)|) x :=
    fun n ↦ by
      have hnorm := norm_integral_le_integral_norm (fun x ↦ v (x, t₀) * ρ n x) (μ := volume)
      rw [Real.norm_eq_abs] at hnorm
      have hint1 : Integrable (fun x ↦ ‖v (x, t₀) * ρ n x‖) volume := by
        refine (hv_t₀_int.norm.const_mul Mρ₀).mono'
          (((hv_cont.comp (continuous_id.prodMk continuous_const)).mul
            (hρ_sm n).continuous).norm.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ ?_)
        rw [norm_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn n x),
          mul_comm Mρ₀]
        exact mul_le_mul_of_nonneg_left (hρ_le n x) (abs_nonneg _)
      have hint2 : Integrable (fun x ↦ Mρ₀ * (Ici (a + (n : ℝ))).indicator (fun z ↦ |v (z, t₀)|) x)
          volume := (hv_t₀_int.abs.indicator measurableSet_Ici).const_mul Mρ₀
      have hmono := integral_mono hint1 hint2 fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn n x)]
        by_cases hx : x ∈ Ici (a + (n : ℝ))
        · rw [indicator_of_mem hx, mul_comm Mρ₀]
          exact mul_le_mul_of_nonneg_left (hρ_le n x) (abs_nonneg _)
        · rw [hρ_zero_lt n x (not_le.1 hx), mul_zero, indicator_of_notMem hx, mul_zero]
      rw [integral_const_mul] at hmono
      exact hnorm.trans hmono
  have hWt₀_tend : Tendsto (fun n ↦ W n t₀) atTop (𝓝 0) := by
    have htail_tend : Tendsto (fun n : ℕ ↦
        ∫ x, (Ici (a + (n : ℝ))).indicator (fun z ↦ |v (z, t₀)|) x) atTop (𝓝 0) := by
      have hlim := tendsto_integral_of_dominated_convergence
        (F := fun n z ↦ (Ici (a + (n : ℝ))).indicator (fun w ↦ |v (w, t₀)|) z)
        (f := fun _ ↦ (0 : ℝ))
        (fun z ↦ |v (z, t₀)|)
        (fun n ↦ (hv_t₀_int.abs.aestronglyMeasurable).indicator measurableSet_Ici)
        hv_t₀_int.abs
        (fun n ↦ Eventually.of_forall fun z ↦ by
          by_cases hz : z ∈ Ici (a + (n : ℝ))
          · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_abs]
          · rw [indicator_of_notMem hz, norm_zero]; exact abs_nonneg _)
        (Eventually.of_forall fun z ↦ by
          obtain ⟨N, hN⟩ := exists_nat_gt (z - a)
          refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
          have hzn : z < a + (n : ℝ) := by
            have : (N : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          dsimp only
          rw [indicator_of_notMem (not_le.2 hzn)])
      simpa only [integral_zero] using hlim
    refine squeeze_zero_norm hWt₀_le ?_
    simpa only [mul_zero] using htail_tend.const_mul Mρ₀
  have hgt_le : ∀ n, |∫ t in (0 : ℝ)..t₀, g n t| ≤
      Mρ₀ * ∫ p, (Ici (a + (n : ℝ)) ×ˢ Ioo 0 T).indicator (fun q ↦ |F q|) p ∂(μI.prod μT) :=
    fun n ↦ by
      have h1 : |∫ t in (0 : ℝ)..t₀, g n t| ≤ ∫ t in Ioc 0 T, |g n t| := by
        rw [intervalIntegral.integral_of_le ht₀.1]
        have hnorm := norm_integral_le_integral_norm (g n) (μ := volume.restrict (Ioc 0 t₀))
        rw [Real.norm_eq_abs] at hnorm
        have hIoc_int : IntegrableOn (g n) (Ioc 0 T) volume :=
          (hg_int n).congr_set_ae Ioo_ae_eq_Ioc.symm
        exact hnorm.trans (setIntegral_mono_set hIoc_int.abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Eventually.of_forall (Ioc_subset_Ioc_right ht₀.2)))
      have h2 : ∫ t in Ioc 0 T, |g n t| = ∫ t, |g n t| ∂μT := by
        dsimp only [μT]; exact setIntegral_congr_set Ioo_ae_eq_Ioc.symm
      have hS_int : Integrable ((Ici (a + (n : ℝ)) ×ˢ Ioo 0 T).indicator (fun q ↦ |F q|))
          (μI.prod μT) :=
        hF_prod.abs.indicator (measurableSet_Ici.prod measurableSet_Ioo)
      have hpt_ae : ∀ᵐ t ∂μT, |g n t| ≤ Mρ₀ *
          ∫ x, (Ici (a + (n : ℝ)) ×ˢ Ioo 0 T).indicator (fun q ↦ |F q|) (x, t) ∂μI := by
        filter_upwards [hF_prod.prod_left_ae, ae_restrict_mem measurableSet_Ioo]
          with t ht_int ht_ioo
        dsimp only [g]
        have hnorm := norm_integral_le_integral_norm (fun x ↦ F (x, t) * ρ n x) (μ := μI)
        rw [Real.norm_eq_abs] at hnorm
        have hint1 : Integrable (fun x ↦ ‖F (x, t) * ρ n x‖) μI := by
          refine (ht_int.norm.const_mul Mρ₀).mono'
            ((ht_int.aestronglyMeasurable.mul (hρ_sm n).continuous.aestronglyMeasurable).norm)
            (Eventually.of_forall fun x ↦ ?_)
          rw [norm_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn n x),
            mul_comm Mρ₀]
          exact mul_le_mul_of_nonneg_left (hρ_le n x) (abs_nonneg _)
        have hint2 : Integrable
            (fun x ↦ Mρ₀ * (Ici (a + (n : ℝ)) ×ˢ Ioo 0 T).indicator (fun q ↦ |F q|) (x, t))
            μI := ((ht_int.abs.indicator measurableSet_Ici).congr (Eventually.of_forall fun x ↦ by
              by_cases hx : x ∈ Ici (a + (n : ℝ))
              · have hmem : (x, t) ∈ Ici (a + (n : ℝ)) ×ˢ Ioo 0 T := ⟨hx, ht_ioo⟩
                rw [indicator_of_mem hx, indicator_of_mem hmem]
              · have hnot : (x, t) ∉ Ici (a + (n : ℝ)) ×ˢ Ioo 0 T := fun hm ↦ hx hm.1
                rw [indicator_of_notMem hx, indicator_of_notMem hnot])).const_mul Mρ₀
        have hmono := integral_mono hint1 hint2 fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn n x)]
          by_cases hx : x ∈ Ici (a + (n : ℝ))
          · have hmem : (x, t) ∈ Ici (a + (n : ℝ)) ×ˢ Ioo 0 T := ⟨hx, ht_ioo⟩
            rw [indicator_of_mem hmem, mul_comm Mρ₀]
            exact mul_le_mul_of_nonneg_left (hρ_le n x) (abs_nonneg _)
          · have hnot : (x, t) ∉ Ici (a + (n : ℝ)) ×ˢ Ioo 0 T := fun hm ↦ hx hm.1
            rw [hρ_zero_lt n x (not_le.1 hx), mul_zero, indicator_of_notMem hnot, mul_zero]
        rw [integral_const_mul] at hmono
        exact hnorm.trans hmono
      have hint_abs : Integrable (fun t ↦ |g n t|) μT := (hg_int n).abs
      have hint_rhs : Integrable (fun t ↦ Mρ₀ *
          ∫ x, (Ici (a + (n : ℝ)) ×ˢ Ioo 0 T).indicator (fun q ↦ |F q|) (x, t) ∂μI) μT :=
        hS_int.integral_prod_right.const_mul Mρ₀
      have h3 := integral_mono_ae hint_abs hint_rhs hpt_ae
      rw [integral_const_mul, ← integral_prod_symm _ hS_int] at h3
      exact h1.trans (h2 ▸ h3)
  have hgt_tend : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..t₀, g n t) atTop (𝓝 0) := by
    have htail_tend : Tendsto (fun n : ℕ ↦
        ∫ p, (Ici (a + (n : ℝ)) ×ˢ Ioo 0 T).indicator (fun q ↦ |F q|) p ∂(μI.prod μT))
        atTop (𝓝 0) := by
      have hlim := tendsto_integral_of_dominated_convergence
        (F := fun n q ↦ (Ici (a + (n : ℝ)) ×ˢ Ioo 0 T).indicator (fun w ↦ |F w|) q)
        (f := fun _ ↦ (0 : ℝ))
        (fun q ↦ |F q|)
        (fun n ↦ hF_prod.abs.aestronglyMeasurable.indicator
          (measurableSet_Ici.prod measurableSet_Ioo))
        hF_prod.abs
        (fun n ↦ Eventually.of_forall fun q ↦ by
          by_cases hq : q ∈ Ici (a + (n : ℝ)) ×ˢ Ioo 0 T
          · rw [indicator_of_mem hq, Real.norm_eq_abs, abs_abs]
          · rw [indicator_of_notMem hq, norm_zero]; exact abs_nonneg _)
        (Eventually.of_forall fun q ↦ by
          obtain ⟨N, hN⟩ := exists_nat_gt (q.1 - a)
          refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
          have hqn : q.1 < a + (n : ℝ) := by
            have : (N : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          have hnot : q ∉ Ici (a + (n : ℝ)) ×ˢ Ioo 0 T := fun hm ↦ not_le.2 hqn hm.1
          exact (indicator_of_notMem hnot (fun w ↦ |F w|)).symm)
      simpa only [integral_zero] using hlim
    refine squeeze_zero_norm hgt_le ?_
    simpa only [mul_zero] using htail_tend.const_mul Mρ₀
  have hW0_tend : Tendsto (fun n ↦ W n 0) atTop (𝓝 0) := by
    have heq : (fun n ↦ W n 0) = fun n ↦ W n t₀ - ∫ t in (0 : ℝ)..t₀, g n t :=
      funext fun n ↦ by linarith [h_ftc n]
    rw [heq]
    simpa only [sub_zero] using hWt₀_tend.sub hgt_tend
  have hc₀_le : c₀ ≤ 0 := ge_of_tendsto hW0_tend (Eventually.of_forall hW0_ge)
  linarith

/-- Lower bound `1 ≤ section6InitialData x` for all `x ≥ 0`. -/
theorem section6InitialData_ge_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ section6InitialData x := by
  rw [section6InitialData_apply]
  have h1 : 0 ≤ (2 / Real.pi) * Real.arctan x :=
    mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) (Real.arctan_nonneg.2 hx)
  linarith

/-- Refutation of global `L log L(ℝ)` membership in Proposition 1 (`\label{prop.PMinfty}`) for
Section 6 initial data `section6InitialData` and **any** `(H2)` kernel `K`: `prop_PMinfty` produces
a convergent `(P_k, M_ℓ)` family and limit `(v, vx)` satisfying every repaired conclusion of
Proposition 1 (uniform convergence on compact boxes, `v ∈ L^∞ ∩ C`, local
`C([0, T]; L log L([-R, R]))` continuity, logarithmic modulus, `vx ∈ L^∞(0, T; L log L(ℝ))`, and
the transport/eikonal PDEs), yet `v(·, t) ∉ L log L(ℝ)` for **every** `t ∈ [0, T]`. -/
theorem prop_PMinfty_global_llogL_refutation_of_isKernelH2
    {T : ℝ} {K : ℝ → ℝ} (hK : IsKernelH2 K) (hT : 0 < T)
    {M : ℕ → ℕ} (hM_pos : ∀ ℓ, 0 < M ℓ) (hM_tend : Tendsto M atTop atTop)
    {P : ℕ → ℝ} (hP_one : 1 ≤ P 0) (hP_mono : Monotone P) (hP_tend : Tendsto P atTop atTop) :
    ∃ (uSeq uxSeq utSeq : ℕ → ℕ → ℝ × ℝ → ℝ),
      (∀ k ℓ, IsPeriodicLimitRegularity (P k) (periodicSlopeLP section6InitialData (P k)) T
        (unifAlpha T K section6InitialData)
        (unifGEBoundDx T K section6InitialData section6InitialDeriv)
        (unifGEBoundDt T K section6InitialData section6InitialDeriv)
        (unifGEBoundC T K section6InitialData section6InitialDeriv)
        (periodicInitialData section6InitialData (P k))
        (uSeq k ℓ) (uxSeq k ℓ) (utSeq k ℓ)) ∧
      (∀ k ℓ, IsDistributionalPeriodicSolution (P k) (periodicSlopeLP section6InitialData (P k)) T
        (M ℓ) K (periodicInitialData section6InitialData (P k)) (uSeq k ℓ) (uxSeq k ℓ)) ∧
      ∃ (ψ : ℕ → ℕ → ℕ) (φ : ℕ → ℕ) (u : ℕ → ℝ × ℝ → ℝ) (v vx : ℝ × ℝ → ℝ),
        (∀ k, StrictMono (ψ k)) ∧
        StrictMono φ ∧
        (∀ k, TendstoUniformly (fun j p ↦ uSeq k (ψ k j) p) (u k) atTop) ∧
        (∀ R : ℝ, TendstoUniformlyOn (fun m p ↦ u (φ m) p) v atTop
          (Icc (-R) R ×ˢ Icc 0 T)) ∧
        Continuous v ∧
        (∀ x t, |v (x, t)| ≤ unifAlpha T K section6InitialData) ∧
        (∀ R : ℝ, ∀ t : ℝ, MemLlogL (fun x ↦ v (x, t)) (volume.restrict (Icc (-R) R))) ∧
        (∀ R : ℝ, ∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦
          llogLNorm (fun x ↦ v (x, t) - v (x, t₀)) (volume.restrict (Icc (-R) R)))
          (𝓝[Icc 0 T] t₀) (𝓝 0)) ∧
        IsDistributionalTransportSolution T K section6InitialData v vx ∧
        IsDistributionalEikonalSolution T K section6InitialData v vx ∧
        (∀ t ∈ Icc 0 T, ¬ MemLlogL (fun x ↦ v (x, t)) volume) := by
  obtain ⟨uSeq, uxSeq, utSeq, hreg, hpde, ψ, φ, u, v, vx, hψ, hφ, hu_unif, hv_unif,
    hv_cont, _, _, hv_linf, _, _, _, hv_llogL_mem, hv_llogL_cont, _, hvx_int, _, _,
    hpde_trans, hpde_eik⟩ :=
    prop_PMinfty isInitialDataH1_section6InitialData hK hT hM_pos hM_tend hP_one hP_mono hP_tend
  have hnot : ∀ t ∈ Icc 0 T, ¬ MemLlogL (fun x ↦ v (x, t)) volume :=
    not_memLlogL_of_isDistributionalTransportSolution hT zero_lt_one hK.integrable
      (fun _ hx ↦ section6InitialData_ge_one_of_nonneg hx) hv_cont hv_linf hvx_int hpde_trans
  exact ⟨uSeq, uxSeq, utSeq, hreg, hpde, ψ, φ, u, v, vx, hψ, hφ, hu_unif, hv_unif, hv_cont,
    hv_linf, hv_llogL_mem, hv_llogL_cont, hpde_trans, hpde_eik, hnot⟩

/-- Concrete Section 6 counterexample refuting the unguarded global `v ∈ C(0, T; L log L(ℝ))` claim
in Proposition 1 (`\label{prop.PMinfty}`, `main.tex` line 414) using `section6InitialData` and
the Peierls–Nabarro kernel `peierlsNabarroKernel 1 1` (`main.tex` lines 1303–1310). -/
theorem prop_PMinfty_global_llogL_refutation :
    ∃ (T : ℝ) (K v₀ dv₀ : ℝ → ℝ),
      0 < T ∧
      IsInitialDataH1 v₀ dv₀ ∧
      IsKernelH2 K ∧
      ∃ (v vx : ℝ × ℝ → ℝ),
        Continuous v ∧
        (∀ x t, |v (x, t)| ≤ unifAlpha T K v₀) ∧
        (∀ R : ℝ, ∀ t : ℝ, MemLlogL (fun x ↦ v (x, t)) (volume.restrict (Icc (-R) R))) ∧
        (∀ R : ℝ, ∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦
          llogLNorm (fun x ↦ v (x, t) - v (x, t₀)) (volume.restrict (Icc (-R) R)))
          (𝓝[Icc 0 T] t₀) (𝓝 0)) ∧
        IsDistributionalTransportSolution T K v₀ v vx ∧
        IsDistributionalEikonalSolution T K v₀ v vx ∧
        (∀ t ∈ Icc 0 T, ¬ MemLlogL (fun x ↦ v (x, t)) volume) := by
  obtain ⟨_, _, _, _, _, _, _, _, v, vx, _, _, _, _, hv_cont, hv_linf,
    hv_llogL_mem, hv_llogL_cont, hpde_trans, hpde_eik, hnot⟩ :=
    prop_PMinfty_global_llogL_refutation_of_isKernelH2 (T := 1)
      (isKernelH2_peierlsNabarroKernel (c := 1) (ζ := 1) zero_lt_one one_ne_zero) zero_lt_one
      (M := fun ℓ ↦ ℓ + 1) (fun _ ↦ Nat.succ_pos _)
      (tendsto_add_atTop_nat 1)
      (P := fun k ↦ (k : ℝ) + 1) (by norm_num)
      (fun _ _ h ↦ by dsimp only; exact add_le_add (Nat.cast_le.2 h) le_rfl)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  exact ⟨1, peierlsNabarroKernel 1 1, section6InitialData, section6InitialDeriv, zero_lt_one,
    isInitialDataH1_section6InitialData, isKernelH2_peierlsNabarroKernel zero_lt_one one_ne_zero,
    v, vx, hv_cont, hv_linf, hv_llogL_mem, hv_llogL_cont, hpde_trans, hpde_eik, hnot⟩

/-- Strengthened counterexample refuting global `v ∈ C(0, T; L log L(ℝ))` even when `(H2)'`
(`IsKernelH2Prime K`) holds simultaneously with `(H1)` and `(H2)`, using
`gaussianSecondDerivKernel` and `section6InitialData`. -/
theorem prop_PMinfty_global_llogL_refutation_h2Prime :
    ∃ (T : ℝ) (K v₀ dv₀ : ℝ → ℝ),
      0 < T ∧
      IsInitialDataH1 v₀ dv₀ ∧
      IsKernelH2 K ∧
      IsKernelH2Prime K ∧
      ∃ (v vx : ℝ × ℝ → ℝ),
        Continuous v ∧
        (∀ x t, |v (x, t)| ≤ unifAlpha T K v₀) ∧
        (∀ R : ℝ, ∀ t : ℝ, MemLlogL (fun x ↦ v (x, t)) (volume.restrict (Icc (-R) R))) ∧
        (∀ R : ℝ, ∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦
          llogLNorm (fun x ↦ v (x, t) - v (x, t₀)) (volume.restrict (Icc (-R) R)))
          (𝓝[Icc 0 T] t₀) (𝓝 0)) ∧
        IsDistributionalTransportSolution T K v₀ v vx ∧
        IsDistributionalEikonalSolution T K v₀ v vx ∧
        (∀ t ∈ Icc 0 T, ¬ MemLlogL (fun x ↦ v (x, t)) volume) := by
  obtain ⟨_, _, _, _, _, _, _, _, v, vx, _, _, _, _, hv_cont, hv_linf,
    hv_llogL_mem, hv_llogL_cont, hpde_trans, hpde_eik, hnot⟩ :=
    prop_PMinfty_global_llogL_refutation_of_isKernelH2 (T := 1)
      isKernelH2_gaussianSecondDerivKernel zero_lt_one
      (M := fun ℓ ↦ ℓ + 1) (fun _ ↦ Nat.succ_pos _)
      (tendsto_add_atTop_nat 1)
      (P := fun k ↦ (k : ℝ) + 1) (by norm_num)
      (fun _ _ h ↦ by dsimp only; exact add_le_add (Nat.cast_le.2 h) le_rfl)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  exact ⟨1, gaussianSecondDerivKernel, section6InitialData, section6InitialDeriv, zero_lt_one,
    isInitialDataH1_section6InitialData, isKernelH2_gaussianSecondDerivKernel,
    isKernelH2Prime_gaussianSecondDerivKernel,
    v, vx, hv_cont, hv_linf, hv_llogL_mem, hv_llogL_cont, hpde_trans, hpde_eik, hnot⟩

/-- Nontrivial joint witness proving `(H2) ∧ (H3) ∧ (H4)` and the CFL conditions
`SatisfiesCFLTime` and `SatisfiesCFLRatio` are simultaneously satisfied on
`peierlsNabarroKernel 1 1` and `periodicInitialData section6InitialData 1`
(non-vacuity of `thm_scheme` and `convergence_in_periodic_of_h4`). -/
theorem exists_joint_scheme_hypotheses_witness :
    ∃ (T P LP : ℝ) (K u₀ du₀ : ℝ → ℝ) (M N NT : ℕ),
      IsKernelH2 K ∧
      IsPeriodicParamsH3 P M ∧
      IsPeriodicInitialDataH4 P LP u₀ du₀ ∧
      M ≤ N ∧
      0 < T ∧
      0 < NT ∧
      SatisfiesCFLTime T P LP K u₀ NT ∧
      SatisfiesCFLRatio T P LP K u₀ N NT := by
  have hK : IsKernelH2 (peierlsNabarroKernel 1 1) :=
    isKernelH2_peierlsNabarroKernel zero_lt_one one_ne_zero
  have h3 : IsPeriodicParamsH3 1 2 :=
    (isPeriodicParamsH3_iff 1 2).2 ⟨zero_lt_one, by omega⟩
  obtain ⟨h4, _, _⟩ :=
    isPeriodicInitialDataH4_periodicInitialData isInitialDataH1_section6InitialData le_rfl
  obtain ⟨N, NT, hMN, hNT, _, _, hcflT, hcflR⟩ :=
    exists_refining_mesh_seq zero_lt_one zero_lt_one (peierlsNabarroKernel 1 1)
      (periodicInitialData section6InitialData 1) (by omega : 0 < 2) h4.LP_nonneg
  exact ⟨1, 1, periodicSlopeLP section6InitialData 1, peierlsNabarroKernel 1 1,
    periodicInitialData section6InitialData 1,
    periodicInitialDeriv section6InitialData section6InitialDeriv 1,
    2, N 0, NT 0, hK, h3, h4, hMN 0, zero_lt_one, hNT 0, hcflT 0, hcflR 0⟩

end Papers.arxiv_2501_18428
