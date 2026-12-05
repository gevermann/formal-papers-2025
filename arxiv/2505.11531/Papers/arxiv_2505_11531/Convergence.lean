/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, Wei-Shih Du,
   "Control of semilinear differential equations with moving singularities", arXiv:2505.11531
   (v1), https://arxiv.org/abs/2505.11531v1, DOI: https://doi.org/10.3390/fractalfract9040198.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11531.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous Dependence of Solutions and Cut-Off Integrals on the Control Parameter

This module formalizes Section 2.1 of Precup, Stan, and Du (`arXiv:2505.11531v1`), establishing
uniform convergence of solutions `u_{λ_k}` on cut-off compact intervals `[0, θ(λ*) - ε]` via the
Bielecki weighted norm and Arzelà–Ascoli (Lemma 2.1), continuous Grönwall upper bounds `τ_ε` on
`B_ε = θ⁻¹([2ε, ∞))` (Lemma 2.2), and continuity of the truncated integral functional
`ξ(λ) = ∫_0^{θ(λ) - ε} u_λ(s) ds` on `B_ε` (Theorem 2.3).

## Main declarations

* `Papers.arxiv_2505_11531.bieleckiNorm`: Bielecki exponentially weighted supremum norm on
  `[0, T]`.
* `Papers.arxiv_2505_11531.tendstoUniformlyOn_singularIVPSol`: uniform convergence of
  `u_{λ_k}` to `u_{λ*}` on `[0, θ(λ*) - ε]` (Lemma 2.1).
* `Papers.arxiv_2505_11531.cutoffDomain`: cut-off parameter domain `B_ε = {λ > 0 : θ(λ) ≥ 2ε}`.
* `Papers.arxiv_2505_11531.exists_continuousOn_bound_singularIVPSol`: continuous Grönwall bound
  `τ_ε : B_ε → (0, ∞)` (Lemma 2.2).
* `Papers.arxiv_2505_11531.continuousOn_cutoffIntegral`: continuity of
  `λ ↦ ∫_0^{θ(λ) - ε} u_λ(s) ds` on `B_ε` (Theorem 2.3).

## Source correspondence (`main.tex`)

* Bielecki norm (eq. (2.2)): `bieleckiNorm`.
* Lemma 2.1: `tendstoUniformlyOn_singularIVPSol`.
* Cut-off domain `B_ε` (eq. (2.6)): `cutoffDomain`.
* Lemma 2.2: `exists_continuousOn_bound_singularIVPSol`.
* Theorem 2.3: `continuousOn_cutoffIntegral`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_11531

open Filter MeasureTheory Metric Set Topology

/-! ### Bielecki Weighted Norm on `[0, T]` -/

/-- Bielecki exponentially weighted supremum norm `|u|_ρ = sup_{t ∈ [0, T]} e^{-t ρ} |u(t)|` on
`[0, T]` (eq. (2.2)). -/
noncomputable def bieleckiNorm (T ρ : ℝ) (u : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ Real.exp (-t * ρ) * |u t|) '' Icc 0 T)

theorem bieleckiNorm_def (T ρ : ℝ) (u : ℝ → ℝ) :
    bieleckiNorm T ρ u = sSup ((fun t ↦ Real.exp (-t * ρ) * |u t|) '' Icc 0 T) :=
  rfl

theorem bddAbove_bielecki_image {T ρ : ℝ} {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 T)) :
    BddAbove ((fun t ↦ Real.exp (-t * ρ) * |u t|) '' Icc 0 T) := by
  have hcont : ContinuousOn (fun t ↦ Real.exp (-t * ρ) * |u t|) (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousOn.mul
      (continuous_abs.comp_continuousOn hu)
  exact (isCompact_Icc.image_of_continuousOn hcont).bddAbove

theorem bieleckiNorm_nonneg {T ρ : ℝ} (hT : 0 ≤ T) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 T)) :
    0 ≤ bieleckiNorm T ρ u := by
  have hmem : Real.exp (-0 * ρ) * |u 0| ∈ (fun t ↦ Real.exp (-t * ρ) * |u t|) '' Icc 0 T :=
    ⟨0, ⟨le_rfl, hT⟩, rfl⟩
  exact le_trans (by positivity) (le_csSup (bddAbove_bielecki_image hu) hmem)

theorem exp_neg_mul_abs_le_bieleckiNorm {T ρ : ℝ} {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Real.exp (-t * ρ) * |u t| ≤ bieleckiNorm T ρ u :=
  le_csSup (bddAbove_bielecki_image hu) ⟨t, ht, rfl⟩

theorem abs_le_bieleckiNorm_mul_exp {T ρ : ℝ} {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |u t| ≤ bieleckiNorm T ρ u * Real.exp (t * ρ) := by
  have h1 := exp_neg_mul_abs_le_bieleckiNorm (ρ := ρ) hu ht
  have hexp : 0 < Real.exp (t * ρ) := Real.exp_pos _
  calc |u t| = (Real.exp (-t * ρ) * |u t|) * Real.exp (t * ρ) := by
        rw [mul_comm (Real.exp (-t * ρ)), mul_assoc, ← Real.exp_add]
        simp
    _ ≤ bieleckiNorm T ρ u * Real.exp (t * ρ) :=
        mul_le_mul_of_nonneg_right h1 hexp.le

theorem bieleckiNorm_le {T ρ M : ℝ} (hT : 0 ≤ T) {u : ℝ → ℝ}
    (hle : ∀ t ∈ Icc 0 T, Real.exp (-t * ρ) * |u t| ≤ M) :
    bieleckiNorm T ρ u ≤ M := by
  refine csSup_le ⟨Real.exp (-0 * ρ) * |u 0|, 0, ⟨le_rfl, hT⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hle t ht

theorem bieleckiNorm_eq_zero_iff {T ρ : ℝ} (hT : 0 ≤ T) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) :
    bieleckiNorm T ρ u = 0 ↔ ∀ t ∈ Icc 0 T, u t = 0 := by
  constructor
  · intro h0 t ht
    have hle := abs_le_bieleckiNorm_mul_exp (ρ := ρ) hu ht
    rw [h0, zero_mul] at hle
    exact abs_nonpos_iff.mp hle
  · intro hall
    refine le_antisymm (bieleckiNorm_le hT fun t ht ↦ ?_) (bieleckiNorm_nonneg hT hu)
    simp [hall t ht]

theorem integral_abs_le_bieleckiNorm_mul {T ρ : ℝ} (hT : 0 ≤ T) (hρ : 0 < ρ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, |u s| ≤ (Real.exp (t * ρ) / ρ) * bieleckiNorm T ρ u := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hint_u : IntervalIntegrable (fun s ↦ |u s|) volume 0 t :=
    ((continuous_abs.comp_continuousOn hu).mono hsub).intervalIntegrable_of_Icc ht.1
  have hint_exp :
      IntervalIntegrable (fun s ↦ bieleckiNorm T ρ u * Real.exp (s * ρ)) volume 0 t := by
    have hc : Continuous (fun s ↦ bieleckiNorm T ρ u * Real.exp (s * ρ)) := by fun_prop
    exact hc.intervalIntegrable 0 t
  have hmono : ∫ s in (0 : ℝ)..t, |u s| ≤
      ∫ s in (0 : ℝ)..t, bieleckiNorm T ρ u * Real.exp (s * ρ) :=
    intervalIntegral.integral_mono_on ht.1 hint_u hint_exp fun s hs ↦
      abs_le_bieleckiNorm_mul_exp hu (hsub hs)
  have heval : ∫ s in (0 : ℝ)..t, Real.exp (s * ρ) = (Real.exp (t * ρ) - 1) / ρ := by
    have hderiv : ∀ s ∈ uIcc 0 t,
        HasDerivAt (fun x ↦ Real.exp (x * ρ) / ρ) (Real.exp (s * ρ)) s := by
      intro s _
      have hd : HasDerivAt (fun x ↦ Real.exp (x * ρ)) (Real.exp (s * ρ) * ρ) s := by
        simpa using ((hasDerivAt_id s).mul_const ρ).exp
      convert hd.div_const ρ using 1
      field_simp [ne_of_gt hρ]
    have hint' : IntervalIntegrable (fun s ↦ Real.exp (s * ρ)) volume 0 t :=
      (Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint']
    simp [sub_div]
  rw [intervalIntegral.integral_const_mul, heval] at hmono
  have hbn : 0 ≤ bieleckiNorm T ρ u := bieleckiNorm_nonneg hT hu
  have hexp_le : (Real.exp (t * ρ) - 1) / ρ ≤ Real.exp (t * ρ) / ρ :=
    div_le_div_of_nonneg_right (by linarith) hρ.le
  calc ∫ s in (0 : ℝ)..t, |u s|
      ≤ bieleckiNorm T ρ u * ((Real.exp (t * ρ) - 1) / ρ) := hmono
    _ ≤ bieleckiNorm T ρ u * (Real.exp (t * ρ) / ρ) :=
        mul_le_mul_of_nonneg_left hexp_le hbn
    _ = (Real.exp (t * ρ) / ρ) * bieleckiNorm T ρ u := mul_comm _ _

/-! ### Lemma 2.1: Uniform Convergence on Cut-Off Compact Intervals -/

/-- **Lemma 2.1**: under `(h1)`–`(h2)`, if `λ_k > 0` converges to `λ* > 0` and
`0 < ε < min {inf_k θ(λ_k), θ(λ*)}`, then `(u_{λ_k})` converges uniformly to `u_{λ*}` on
`[0, θ(λ*) - ε]`. -/
theorem tendstoUniformlyOn_singularIVPSol {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (hf : MovingSingularityHyp f θ u₀) {lam : ℕ → ℝ} {lamStar ε : ℝ}
    (hlam_pos : ∀ k : ℕ, 0 < lam k) (hlam_tendsto : Tendsto lam atTop (𝓝 lamStar))
    (hlamStar : 0 < lamStar) (hε_pos : 0 < ε) (hε_lt_star : ε < θ lamStar)
    (hε_lt_inf : ε < ⨅ k : ℕ, θ (lam k)) :
    TendstoUniformlyOn (fun k ↦ singularIVPSol f θ u₀ (lam k))
      (singularIVPSol f θ u₀ lamStar) atTop (Icc 0 (θ lamStar - ε)) := by
  let T : ℝ := θ lamStar - ε
  have hT_pos : 0 < T := sub_pos.mpr hε_lt_star
  have hθ_bdd : BddBelow (range (θ ∘ lam)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (hf.theta_pos (hlam_pos k)).le⟩
  have hε_lt_k : ∀ k : ℕ, ε < θ (lam k) := fun k ↦
    lt_of_lt_of_le hε_lt_inf (ciInf_le hθ_bdd k)
  have hθ_tendsto : Tendsto (fun k ↦ θ (lam k)) atTop (𝓝 (θ lamStar)) :=
    (hf.continuousOn_theta.continuousAt (Ioi_mem_nhds hlamStar)).tendsto.comp hlam_tendsto
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp hθ_tendsto).1 (θ lamStar - ε / 2) (by linarith))
  have hT_le_k : ∀ k ≥ k₀, T ≤ θ (lam k) - ε / 2 := fun k hk ↦ by
    have := hk₀ k hk
    dsimp [T]
    linarith
  obtain ⟨L, hL_cont, hL_lip⟩ := hf.2.2.2.2
  have hL_tendsto : Tendsto (fun k ↦ L (lam k) (ε / 2)) atTop (𝓝 (L lamStar (ε / 2))) :=
    ((hL_cont (half_pos hε_pos)).continuousAt (Ioi_mem_nhds hlamStar)).tendsto.comp hlam_tendsto
  obtain ⟨L₀, hL₀⟩ := hL_tendsto.isBoundedUnder_le
  rw [eventually_map, eventually_atTop] at hL₀
  obtain ⟨k₁, hk₁⟩ := hL₀
  let Lbar : ℝ := max (max L₀ (Finset.sup' (Finset.range (k₁ + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun k ↦ L (lam k) (ε / 2))) 1
  have hLbar_pos : 0 < Lbar := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL_le_Lbar : ∀ k : ℕ, L (lam k) (ε / 2) ≤ Lbar := by
    intro k
    by_cases hk : k₁ ≤ k
    · exact (hk₁ k hk).trans ((le_max_left _ _).trans (le_max_left _ _))
    · push Not at hk
      have hmem : k ∈ Finset.range (k₁ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)
      exact (Finset.le_sup' (fun j ↦ L (lam j) (ε / 2)) hmem).trans
        ((le_max_right _ _).trans (le_max_left _ _))
  let ρ : ℝ := 2 * Lbar
  have hρ_pos : 0 < ρ := by positivity
  have hLbar_div_ρ : Lbar / ρ = 1 / 2 := by
    simp only [ρ]
    field_simp [ne_of_gt hLbar_pos]
  let lamShift : ℕ → ℝ := fun n ↦ lam (k₀ + n)
  have hlamShift_tendsto : Tendsto lamShift atTop (𝓝 lamStar) :=
    hlam_tendsto.comp ((tendsto_add_atTop_nat k₀).congr fun n ↦ Nat.add_comm n k₀)
  let K_lam : Set ℝ := insert lamStar (range lamShift)
  have hK_lam_compact : IsCompact K_lam := hlamShift_tendsto.isCompact_insert_range
  have hK_lam_mem : ∀ l ∈ K_lam, 0 < l ∧ T < θ l := by
    rintro l (rfl | ⟨n, rfl⟩)
    · exact ⟨hlamStar, by dsimp [T]; linarith⟩
    · refine ⟨hlam_pos (k₀ + n), ?_⟩
      have := hT_le_k (k₀ + n) (Nat.le_add_right k₀ n)
      linarith
  have hf0_cont : ContinuousOn (fun p : ℝ × ℝ ↦ |f p.1 0 p.2|) (Icc 0 T ×ˢ K_lam) := by
    have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, (0 : ℝ), p.2)) (Icc 0 T ×ˢ K_lam) :=
      continuousOn_fst.prodMk (continuousOn_const.prodMk continuousOn_snd)
    refine continuous_abs.comp_continuousOn (hf.continuousOn_f.comp hcomp fun p hp ↦ ?_)
    obtain ⟨hl0, hTl⟩ := hK_lam_mem p.2 hp.2
    exact ⟨hl0, hp.1.1, lt_of_le_of_lt hp.1.2 hTl⟩
  obtain ⟨Cf0, hCf0⟩ := (isCompact_Icc.prod hK_lam_compact).exists_bound_of_continuousOn hf0_cont
  have hu0_cont : ContinuousOn (fun l ↦ |u₀ l|) K_lam :=
    continuous_abs.comp_continuousOn (hf.continuousOn_u₀.mono fun l hl ↦ (hK_lam_mem l hl).1)
  obtain ⟨Cu0, hCu0⟩ := hK_lam_compact.exists_bound_of_continuousOn hu0_cont
  let M : ℝ := max Cu0 0 + T * max Cf0 0
  have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
  have hM_bound : ∀ l ∈ K_lam, |u₀ l| + ∫ s in (0 : ℝ)..T, |f s 0 l| ≤ M := by
    intro l hl
    have hu0_le : |u₀ l| ≤ max Cu0 0 :=
      (by simpa [Real.norm_eq_abs] using hCu0 l hl : |u₀ l| ≤ Cu0).trans (le_max_left _ _)
    have hint_le : ∫ s in (0 : ℝ)..T, |f s 0 l| ≤ T * max Cf0 0 := by
      have hf0_l : ContinuousOn (fun s ↦ |f s 0 l|) (Icc 0 T) :=
        hf0_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hl⟩
      have h1 := intervalIntegral.integral_mono_on hT_pos.le
        (hf0_l.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hT_pos.le)
        (intervalIntegrable_const (c := max Cf0 0))
        fun s hs ↦ (by simpa [Real.norm_eq_abs] using hCf0 (s, l) ⟨hs, hl⟩ : |f s 0 l| ≤ Cf0).trans
          (le_max_left _ _)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      exact h1
    exact add_le_add hu0_le hint_le
  let D : ℝ := (2 * M) * Real.exp (T * ρ)
  have hD_nonneg : 0 ≤ D := by dsimp [D]; positivity
  have hsol_cont_T : ∀ l ∈ K_lam, ContinuousOn (singularIVPSol f θ u₀ l) (Icc 0 T) := by
    intro l hl
    obtain ⟨hl0, hTl⟩ := hK_lam_mem l hl
    exact (continuousOn_singularIVPSol hf hl0).mono fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hTl⟩
  have hbn_le_2M : ∀ n : ℕ, bieleckiNorm T ρ (singularIVPSol f θ u₀ (lamShift n)) ≤ 2 * M := by
    intro n
    let k := k₀ + n
    have hk_ge : k₀ ≤ k := Nat.le_add_right k₀ n
    have hlk : lamShift n ∈ K_lam := Or.inr ⟨n, rfl⟩
    have hlk_pos : 0 < lam k := hlam_pos k
    have hlk_T : T < θ (lam k) := (hK_lam_mem (lamShift n) hlk).2
    have hcont_k : ContinuousOn (singularIVPSol f θ u₀ (lam k)) (Icc 0 T) := hsol_cont_T _ hlk
    have hbn_step : bieleckiNorm T ρ (singularIVPSol f θ u₀ (lam k)) ≤
        M + (1 / 2) * bieleckiNorm T ρ (singularIVPSol f θ u₀ (lam k)) := by
      refine bieleckiNorm_le hT_pos.le fun t ht ↦ ?_
      have ht_θ : t ∈ Ico 0 (θ (lam k)) := ⟨ht.1, lt_of_le_of_lt ht.2 hlk_T⟩
      have heq := singularIVPSol_integral_eq hf hlk_pos ht_θ
      have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
      have hsub_θ : Icc 0 t ⊆ Ico 0 (θ (lam k)) :=
        fun s hs ↦ ⟨hs.1, lt_of_le_of_lt (hsub_t hs).2 hlk_T⟩
      have hf1_cont : ContinuousOn (fun s ↦ f s (singularIVPSol f θ u₀ (lam k) s) (lam k))
          (Icc 0 t) :=
        hf.continuousOn_f.comp (continuousOn_id.prodMk ((hcont_k.mono hsub_t).prodMk
          continuousOn_const)) fun s hs ↦ ⟨hlk_pos, hsub_θ hs⟩
      have hf0_cont_t : ContinuousOn (fun s ↦ f s 0 (lam k)) (Icc 0 t) :=
        hf.continuousOn_f.comp (continuousOn_id.prodMk (continuousOn_const.prodMk
          continuousOn_const)) fun s hs ↦ ⟨hlk_pos, hsub_θ hs⟩
      have habs_f1_int : IntervalIntegrable
          (fun s ↦ |f s (singularIVPSol f θ u₀ (lam k) s) (lam k)|) MeasureTheory.volume 0 t :=
        (continuous_abs.comp_continuousOn hf1_cont).intervalIntegrable_of_Icc ht.1
      have habs_diff_int : IntervalIntegrable
          (fun s ↦ |f s (singularIVPSol f θ u₀ (lam k) s) (lam k) - f s 0 (lam k)|)
          MeasureTheory.volume 0 t :=
        (continuous_abs.comp_continuousOn (hf1_cont.sub hf0_cont_t)).intervalIntegrable_of_Icc ht.1
      have habs_f0_int : IntervalIntegrable (fun s ↦ |f s 0 (lam k)|) MeasureTheory.volume 0 t :=
        (continuous_abs.comp_continuousOn hf0_cont_t).intervalIntegrable_of_Icc ht.1
      have htri : |singularIVPSol f θ u₀ (lam k) t| ≤
          |u₀ (lam k)| +
            (∫ s in (0 : ℝ)..t, |f s (singularIVPSol f θ u₀ (lam k) s) (lam k) - f s 0 (lam k)|) +
            ∫ s in (0 : ℝ)..t, |f s 0 (lam k)| := by
        rw [heq]
        have h1 : |u₀ (lam k) + ∫ s in (0 : ℝ)..t, f s (singularIVPSol f θ u₀ (lam k) s) (lam k)| ≤
            |u₀ (lam k)| + |∫ s in (0 : ℝ)..t, f s (singularIVPSol f θ u₀ (lam k) s) (lam k)| :=
          abs_add_le _ _
        have h2 : |∫ s in (0 : ℝ)..t, f s (singularIVPSol f θ u₀ (lam k) s) (lam k)| ≤
            ∫ s in (0 : ℝ)..t, |f s (singularIVPSol f θ u₀ (lam k) s) (lam k)| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
        have h3 : ∫ s in (0 : ℝ)..t, |f s (singularIVPSol f θ u₀ (lam k) s) (lam k)| ≤
            ∫ s in (0 : ℝ)..t,
              (|f s (singularIVPSol f θ u₀ (lam k) s) (lam k) - f s 0 (lam k)| + |f s 0 (lam k)|) :=
          intervalIntegral.integral_mono_on ht.1 habs_f1_int (habs_diff_int.add habs_f0_int)
            fun s _ ↦ by
              simpa using abs_add_le
                (f s (singularIVPSol f θ u₀ (lam k) s) (lam k) - f s 0 (lam k)) (f s 0 (lam k))
        rw [intervalIntegral.integral_add habs_diff_int habs_f0_int] at h3
        linarith
      have hlip_t : ∫ s in (0 : ℝ)..t,
          |f s (singularIVPSol f θ u₀ (lam k) s) (lam k) - f s 0 (lam k)| ≤
          Lbar * ∫ s in (0 : ℝ)..t, |singularIVPSol f θ u₀ (lam k) s| := by
        have hLbar_u_int : IntervalIntegrable
            (fun s ↦ Lbar * |singularIVPSol f θ u₀ (lam k) s|) MeasureTheory.volume 0 t :=
          (continuousOn_const.mul
            (continuous_abs.comp_continuousOn (hcont_k.mono hsub_t))).intervalIntegrable_of_Icc ht.1
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on ht.1 habs_diff_int hLbar_u_int fun s hs ↦ ?_
        have hs_eps : s ∈ Icc 0 (θ (lam k) - ε / 2) :=
          ⟨hs.1, le_trans hs.2 (le_trans ht.2 (hT_le_k k hk_ge))⟩
        have hε2 : ε / 2 < θ (lam k) := lt_of_lt_of_le (by linarith) (hε_lt_k k).le
        have hlip_s :=
          hL_lip hlk_pos (half_pos hε_pos) hε2 hs_eps (singularIVPSol f θ u₀ (lam k) s) 0
        rw [sub_zero] at hlip_s
        exact hlip_s.trans (mul_le_mul_of_nonneg_right (hL_le_Lbar k) (abs_nonneg _))
      have hint0_T : ∫ s in (0 : ℝ)..t, |f s 0 (lam k)| ≤ ∫ s in (0 : ℝ)..T, |f s 0 (lam k)| := by
        have hf0_T : ContinuousOn (fun s ↦ |f s 0 (lam k)|) (Icc 0 T) :=
          continuous_abs.comp_continuousOn (hf.continuousOn_f.comp
            (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
            fun s hs ↦ ⟨hlk_pos, hs.1, lt_of_le_of_lt hs.2 hlk_T⟩)
        exact intervalIntegral.integral_mono_interval (a := 0) (b := t) (c := 0) (d := T)
          le_rfl ht.1 ht.2 (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hf0_T.intervalIntegrable_of_Icc hT_pos.le)
      have hint_bn := integral_abs_le_bieleckiNorm_mul hT_pos.le hρ_pos hcont_k ht
      have htot : |singularIVPSol f θ u₀ (lam k) t| ≤
          M + (1 / 2) * bieleckiNorm T ρ (singularIVPSol f θ u₀ (lam k)) * Real.exp (t * ρ) := by
        have hM_k := hM_bound (lam k) hlk
        have hmul : Lbar * ∫ s in (0 : ℝ)..t, |singularIVPSol f θ u₀ (lam k) s| ≤
            (1 / 2) * bieleckiNorm T ρ (singularIVPSol f θ u₀ (lam k)) * Real.exp (t * ρ) := by
          calc Lbar * ∫ s in (0 : ℝ)..t, |singularIVPSol f θ u₀ (lam k) s|
              ≤ Lbar * ((Real.exp (t * ρ) / ρ) *
                  bieleckiNorm T ρ (singularIVPSol f θ u₀ (lam k))) :=
                mul_le_mul_of_nonneg_left hint_bn hLbar_pos.le
            _ = (Lbar / ρ) *
                  bieleckiNorm T ρ (singularIVPSol f θ u₀ (lam k)) * Real.exp (t * ρ) := by
                ring
            _ = (1 / 2) * bieleckiNorm T ρ (singularIVPSol f θ u₀ (lam k)) * Real.exp (t * ρ) := by
                rw [hLbar_div_ρ]
        linarith
      have hexp_neg_le_one : Real.exp (-t * ρ) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [ht.1]
      have hexp_cancel : Real.exp (-t * ρ) * Real.exp (t * ρ) = 1 := by
        rw [← Real.exp_add]; simp
      calc Real.exp (-t * ρ) * |singularIVPSol f θ u₀ (lam k) t|
          ≤ Real.exp (-t * ρ) *
              (M + (1 / 2) * bieleckiNorm T ρ (singularIVPSol f θ u₀ (lam k)) * Real.exp (t * ρ)) :=
            mul_le_mul_of_nonneg_left htot (Real.exp_pos _).le
        _ = Real.exp (-t * ρ) * M +
              (1 / 2) * bieleckiNorm T ρ (singularIVPSol f θ u₀ (lam k)) *
                (Real.exp (-t * ρ) * Real.exp (t * ρ)) := by ring
        _ ≤ 1 * M + (1 / 2) * bieleckiNorm T ρ (singularIVPSol f θ u₀ (lam k)) * 1 := by
            rw [hexp_cancel]
            gcongr
        _ = M + (1 / 2) * bieleckiNorm T ρ (singularIVPSol f θ u₀ (lam k)) := by ring
    dsimp [lamShift]
    linarith
  have hbdd_D : ∀ n : ℕ, ∀ t ∈ Icc 0 T, |singularIVPSol f θ u₀ (lamShift n) t| ≤ D := by
    intro n t ht
    have hcont_n := hsol_cont_T (lamShift n) (Or.inr ⟨n, rfl⟩)
    have hexp_mono : Real.exp (t * ρ) ≤ Real.exp (T * ρ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hρ_pos.le)
    calc |singularIVPSol f θ u₀ (lamShift n) t|
        ≤ bieleckiNorm T ρ (singularIVPSol f θ u₀ (lamShift n)) * Real.exp (t * ρ) :=
          abs_le_bieleckiNorm_mul_exp hcont_n ht
      _ ≤ (2 * M) * Real.exp (T * ρ) :=
          mul_le_mul (hbn_le_2M n) hexp_mono (Real.exp_pos _).le (by positivity)
  have hf_box_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ |f p.1 p.2.1 p.2.2|)
      (Icc 0 T ×ˢ (Icc (-D) D ×ˢ K_lam)) := by
    refine continuous_abs.comp_continuousOn (hf.continuousOn_f.mono fun p hp ↦ ?_)
    obtain ⟨hl0, hTl⟩ := hK_lam_mem p.2.2 hp.2.2
    exact ⟨hl0, hp.1.1, lt_of_le_of_lt hp.1.2 hTl⟩
  obtain ⟨Cf_box, hCf_box⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod hK_lam_compact)).exists_bound_of_continuousOn
      hf_box_cont
  let Mbar : ℝ := max Cf_box 1
  have hMbar_pos : 0 < Mbar := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hequi : ∀ η > 0, ∃ δ > 0, ∀ n : ℕ, ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T,
      |x - y| ≤ δ →
        |singularIVPSol f θ u₀ (lamShift n) x - singularIVPSol f θ u₀ (lamShift n) y| ≤ η := by
    intro η hη
    refine ⟨η / Mbar, div_pos hη hMbar_pos, fun n x hx y hy hxy ↦ ?_⟩
    have hlk : lamShift n ∈ K_lam := Or.inr ⟨n, rfl⟩
    have hlk_pos : 0 < lamShift n := hlam_pos (k₀ + n)
    have hlk_T : T < θ (lamShift n) := (hK_lam_mem _ hlk).2
    have hcont_n := hsol_cont_T _ hlk
    have hint_eq : singularIVPSol f θ u₀ (lamShift n) x - singularIVPSol f θ u₀ (lamShift n) y =
        ∫ s in y..x, f s (singularIVPSol f θ u₀ (lamShift n) s) (lamShift n) := by
      have hx_eq := singularIVPSol_integral_eq hf hlk_pos
        ⟨hx.1, lt_of_le_of_lt hx.2 hlk_T⟩
      have hy_eq := singularIVPSol_integral_eq hf hlk_pos
        ⟨hy.1, lt_of_le_of_lt hy.2 hlk_T⟩
      have hf_int_T : IntervalIntegrable
          (fun s ↦ f s (singularIVPSol f θ u₀ (lamShift n) s) (lamShift n)) volume 0 T := by
        have hc : ContinuousOn (fun s ↦ f s (singularIVPSol f θ u₀ (lamShift n) s) (lamShift n))
            (Icc 0 T) :=
          hf.continuousOn_f.comp (continuousOn_id.prodMk (hcont_n.prodMk continuousOn_const))
            fun s hs ↦ ⟨hlk_pos, hs.1, lt_of_le_of_lt hs.2 hlk_T⟩
        exact hc.intervalIntegrable_of_Icc hT_pos.le
      rw [hx_eq, hy_eq, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left
          (hf_int_T.mono_set (uIcc_subset_Icc left_mem_uIcc (Icc_subset_uIcc hx)))
          (hf_int_T.mono_set (uIcc_subset_Icc left_mem_uIcc (Icc_subset_uIcc hy)))]
    have hbound_s : ∀ s ∈ uIcc y x,
        |f s (singularIVPSol f θ u₀ (lamShift n) s) (lamShift n)| ≤ Mbar := by
      intro s hs
      have hsT : s ∈ Icc 0 T := uIcc_subset_Icc hy hx hs
      have hmem_box : (s, singularIVPSol f θ u₀ (lamShift n) s, lamShift n) ∈
          Icc 0 T ×ˢ (Icc (-D) D ×ˢ K_lam) :=
        ⟨hsT, abs_le.mp (hbdd_D n s hsT), hlk⟩
      exact (by simpa [Real.norm_eq_abs] using hCf_box _ hmem_box :
        |f s (singularIVPSol f θ u₀ (lamShift n) s) (lamShift n)| ≤ Cf_box).trans (le_max_left _ _)
    rw [hint_eq]
    calc |∫ s in y..x, f s (singularIVPSol f θ u₀ (lamShift n) s) (lamShift n)|
        ≤ Mbar * |x - y| := by
          have h := intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun s ↦ f s (singularIVPSol f θ u₀ (lamShift n) s) (lamShift n)) (C := Mbar)
            fun s hs ↦ by
              rw [Real.norm_eq_abs]
              exact hbound_s s (uIoc_subset_uIcc hs)
          rwa [Real.norm_eq_abs] at h
      _ ≤ Mbar * (η / Mbar) := mul_le_mul_of_nonneg_left hxy hMbar_pos.le
      _ = η := mul_div_cancel₀ η (ne_of_gt hMbar_pos)
  let seqC : ℕ → C(Icc 0 T, ℝ) := fun n ↦
    ⟨(Icc 0 T).domRestrict (singularIVPSol f θ u₀ (lamShift n)),
      (hsol_cont_T _ (Or.inr ⟨n, rfl⟩)).domRestrict⟩
  let limC : C(Icc 0 T, ℝ) :=
    ⟨(Icc 0 T).domRestrict (singularIVPSol f θ u₀ lamStar),
      (hsol_cont_T _ (Or.inl rfl)).domRestrict⟩
  have hseqC_tendsto : Tendsto seqC atTop (𝓝 limC) := by
    refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
    obtain ⟨uStar, ψ, huStar_cont, hψ, hsub_unif⟩ :=
      arzela_ascoli_subseq_of_uniformBounded_equicontinuous hT_pos.le
        (fun m ↦ hsol_cont_T _ (Or.inr ⟨φ m, rfl⟩))
        (fun m t ht ↦ hbdd_D (φ m) t ht)
        (fun η hη ↦ by
          obtain ⟨δ, hδ, hδ_b⟩ := hequi η hη
          exact ⟨δ, hδ, fun m x hx y hy hxy ↦ hδ_b (φ m) x hx y hy hxy⟩)
    have huStar_eq : EqOn uStar (singularIVPSol f θ u₀ lamStar) (Icc 0 T) := by
      suffices hbn0 : bieleckiNorm T ρ (fun t ↦ uStar t - singularIVPSol f θ u₀ lamStar t) = 0 by
        intro t ht
        exact sub_eq_zero.mp ((bieleckiNorm_eq_zero_iff hT_pos.le
          (huStar_cont.sub (hsol_cont_T _ (Or.inl rfl)))).mp hbn0 t ht)
      have hbn_le_half :
          bieleckiNorm T ρ (fun t ↦ uStar t - singularIVPSol f θ u₀ lamStar t) ≤
            (1 / 2) * bieleckiNorm T ρ (fun t ↦ uStar t - singularIVPSol f θ u₀ lamStar t) := by
        refine le_of_forall_pos_le_add fun η hη ↦ ?_
        let idx : ℕ → ℕ := fun m ↦ φ (ψ m)
        have hidx_tendsto : Tendsto (fun m ↦ lamShift (idx m)) atTop (𝓝 lamStar) :=
          hlamShift_tendsto.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
        have hu0_diff_tendsto :
            Tendsto (fun m ↦ |u₀ (lamShift (idx m)) - u₀ lamStar|) atTop (𝓝 0) := by
          have hc := ((hf.continuousOn_u₀.continuousAt (Ioi_mem_nhds hlamStar)).tendsto.comp
            hidx_tendsto).sub_const (u₀ lamStar)
          simpa using hc.abs
        have hf_star_unif : TendstoUniformlyOn
            (fun m s ↦ f s (singularIVPSol f θ u₀ lamStar s) (lamShift (idx m)))
            (fun s ↦ f s (singularIVPSol f θ u₀ lamStar s) lamStar) atTop (Icc 0 T) := by
          let g : ℝ × ℝ → ℝ := fun p ↦ f p.1 (singularIVPSol f θ u₀ lamStar p.1) p.2
          have hg_cont : ContinuousOn g (Icc 0 T ×ˢ K_lam) := by
            have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦
                (p.1, singularIVPSol f θ u₀ lamStar p.1, p.2)) (Icc 0 T ×ˢ K_lam) :=
              continuousOn_fst.prodMk
                (((hsol_cont_T _ (Or.inl rfl)).comp
                  (continuousOn_fst (s := Icc 0 T ×ˢ K_lam)) fun _ hp ↦ hp.1).prodMk
                  continuousOn_snd)
            exact hf.continuousOn_f.comp hcomp fun p hp ↦
              ⟨(hK_lam_mem p.2 hp.2).1, hp.1.1, lt_of_le_of_lt hp.1.2 (hK_lam_mem p.2 hp.2).2⟩
          have hg_uc : UniformContinuousOn g (Icc 0 T ×ˢ K_lam) :=
            (isCompact_Icc.prod hK_lam_compact).uniformContinuousOn_of_continuous hg_cont
          rw [Metric.uniformContinuousOn_iff] at hg_uc
          rw [Metric.tendstoUniformlyOn_iff]
          intro δ hδ
          obtain ⟨r, hr, hr_bound⟩ := hg_uc δ hδ
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hidx_tendsto r hr
          refine eventually_atTop.mpr ⟨N, fun m hm s hs ↦ ?_⟩
          rw [Real.dist_eq, abs_sub_comm, ← Real.dist_eq]
          refine hr_bound (s, lamShift (idx m)) ⟨hs, Or.inr ⟨idx m, rfl⟩⟩
            (s, lamStar) ⟨hs, Or.inl rfl⟩ ?_
          rw [Prod.dist_eq]
          exact max_lt (by simpa using hr) (hN m hm)
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
          ((tendsto_order.mp hu0_diff_tendsto).2 ((η / 2) / 3) (by linarith))
        obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
          (Metric.tendstoUniformlyOn_iff.mp hsub_unif ((η / 2) / 3) (by linarith))
        obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
          (Metric.tendstoUniformlyOn_iff.mp hf_star_unif ((η / 2) / (3 * (T + 1))) (by positivity))
        have hbn_m : Tendsto (fun m ↦ bieleckiNorm T ρ
            (fun s ↦ singularIVPSol f θ u₀ (lamShift (idx m)) s -
              singularIVPSol f θ u₀ lamStar s))
            atTop (𝓝 (bieleckiNorm T ρ (fun s ↦ uStar s - singularIVPSol f θ u₀ lamStar s))) := by
          rw [Metric.tendsto_atTop]
          intro δ hδ
          obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
            (Metric.tendstoUniformlyOn_iff.mp hsub_unif (δ / 2) (half_pos hδ))
          refine ⟨M₀, fun m hm ↦ ?_⟩
          rw [Real.dist_eq]
          have hdiff_bn :
              |bieleckiNorm T ρ (fun s ↦ singularIVPSol f θ u₀ (lamShift (idx m)) s -
                  singularIVPSol f θ u₀ lamStar s) -
                bieleckiNorm T ρ (fun s ↦ uStar s - singularIVPSol f θ u₀ lamStar s)| ≤
              bieleckiNorm T ρ (fun s ↦ singularIVPSol f θ u₀ (lamShift (idx m)) s - uStar s) := by
            have htri1 : bieleckiNorm T ρ (fun s ↦ singularIVPSol f θ u₀ (lamShift (idx m)) s -
                singularIVPSol f θ u₀ lamStar s) ≤
                bieleckiNorm T ρ (fun s ↦ singularIVPSol f θ u₀ (lamShift (idx m)) s - uStar s) +
                bieleckiNorm T ρ (fun s ↦ uStar s - singularIVPSol f θ u₀ lamStar s) := by
              refine bieleckiNorm_le hT_pos.le fun s hs ↦ ?_
              have h1 := exp_neg_mul_abs_le_bieleckiNorm (ρ := ρ)
                ((hsol_cont_T _ (Or.inr ⟨idx m, rfl⟩)).sub huStar_cont) hs
              have h2 := exp_neg_mul_abs_le_bieleckiNorm (ρ := ρ)
                (huStar_cont.sub (hsol_cont_T _ (Or.inl rfl))) hs
              have habs : |singularIVPSol f θ u₀ (lamShift (idx m)) s -
                  singularIVPSol f θ u₀ lamStar s| ≤
                  |singularIVPSol f θ u₀ (lamShift (idx m)) s - uStar s| +
                  |uStar s - singularIVPSol f θ u₀ lamStar s| := by
                simpa using abs_add_le
                  (singularIVPSol f θ u₀ (lamShift (idx m)) s - uStar s)
                  (uStar s - singularIVPSol f θ u₀ lamStar s)
              calc Real.exp (-s * ρ) * |singularIVPSol f θ u₀ (lamShift (idx m)) s -
                      singularIVPSol f θ u₀ lamStar s|
                  ≤ Real.exp (-s * ρ) * (|singularIVPSol f θ u₀ (lamShift (idx m)) s - uStar s| +
                      |uStar s - singularIVPSol f θ u₀ lamStar s|) :=
                    mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
                _ = Real.exp (-s * ρ) * |singularIVPSol f θ u₀ (lamShift (idx m)) s - uStar s| +
                      Real.exp (-s * ρ) * |uStar s - singularIVPSol f θ u₀ lamStar s| := by ring
                _ ≤ _ := add_le_add h1 h2
            have htri2 : bieleckiNorm T ρ (fun s ↦ uStar s - singularIVPSol f θ u₀ lamStar s) ≤
                bieleckiNorm T ρ (fun s ↦ singularIVPSol f θ u₀ (lamShift (idx m)) s - uStar s) +
                bieleckiNorm T ρ (fun s ↦ singularIVPSol f θ u₀ (lamShift (idx m)) s -
                  singularIVPSol f θ u₀ lamStar s) := by
              refine bieleckiNorm_le hT_pos.le fun s hs ↦ ?_
              have h1 := exp_neg_mul_abs_le_bieleckiNorm (ρ := ρ)
                ((hsol_cont_T _ (Or.inr ⟨idx m, rfl⟩)).sub huStar_cont) hs
              have h2 := exp_neg_mul_abs_le_bieleckiNorm (ρ := ρ)
                ((hsol_cont_T _ (Or.inr ⟨idx m, rfl⟩)).sub (hsol_cont_T _ (Or.inl rfl))) hs
              have habs : |uStar s - singularIVPSol f θ u₀ lamStar s| ≤
                  |singularIVPSol f θ u₀ (lamShift (idx m)) s - uStar s| +
                  |singularIVPSol f θ u₀ (lamShift (idx m)) s -
                    singularIVPSol f θ u₀ lamStar s| := by
                rw [abs_sub_comm (singularIVPSol f θ u₀ (lamShift (idx m)) s) (uStar s)]
                simpa using abs_add_le
                  (uStar s - singularIVPSol f θ u₀ (lamShift (idx m)) s)
                  (singularIVPSol f θ u₀ (lamShift (idx m)) s - singularIVPSol f θ u₀ lamStar s)
              calc Real.exp (-s * ρ) * |uStar s - singularIVPSol f θ u₀ lamStar s|
                  ≤ Real.exp (-s * ρ) * (|singularIVPSol f θ u₀ (lamShift (idx m)) s - uStar s| +
                      |singularIVPSol f θ u₀ (lamShift (idx m)) s -
                        singularIVPSol f θ u₀ lamStar s|) :=
                    mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
                _ = Real.exp (-s * ρ) * |singularIVPSol f θ u₀ (lamShift (idx m)) s - uStar s| +
                      Real.exp (-s * ρ) * |singularIVPSol f θ u₀ (lamShift (idx m)) s -
                        singularIVPSol f θ u₀ lamStar s| := by ring
                _ ≤ _ := add_le_add h1 h2
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hbn_small : bieleckiNorm T ρ
              (fun s ↦ singularIVPSol f θ u₀ (lamShift (idx m)) s - uStar s) ≤ δ / 2 := by
            refine bieleckiNorm_le hT_pos.le fun s hs ↦ ?_
            have hexp1 : Real.exp (-s * ρ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
            have hdist : |singularIVPSol f θ u₀ (lamShift (idx m)) s - uStar s| ≤ δ / 2 := by
              rw [abs_sub_comm, ← Real.dist_eq]
              exact (hM₀ m hm s hs).le
            calc Real.exp (-s * ρ) * |singularIVPSol f θ u₀ (lamShift (idx m)) s - uStar s|
                ≤ 1 * (δ / 2) := mul_le_mul hexp1 hdist (abs_nonneg _) zero_le_one
              _ = δ / 2 := one_mul _
          linarith
        obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp ((tendsto_order.mp hbn_m).2
          (bieleckiNorm T ρ (fun s ↦ uStar s - singularIVPSol f θ u₀ lamStar s) + 2 * (η / 2) / 3)
          (by linarith))
        let m := max (max N₁ N₂) (max N₃ N₄)
        have hm1 : N₁ ≤ m := (le_max_left _ _).trans (le_max_left _ _)
        have hm2 : N₂ ≤ m := (le_max_right _ _).trans (le_max_left _ _)
        have hm3 : N₃ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
        have hm4 : N₄ ≤ m := (le_max_right _ _).trans (le_max_right _ _)
        refine bieleckiNorm_le hT_pos.le fun t ht ↦ ?_
        have hlk : lamShift (idx m) ∈ K_lam := Or.inr ⟨idx m, rfl⟩
        have hlk_pos : 0 < lamShift (idx m) := hlam_pos (k₀ + idx m)
        have hk_ge : k₀ ≤ k₀ + idx m := Nat.le_add_right k₀ (idx m)
        have heq_m := singularIVPSol_integral_eq hf hlk_pos
          ⟨ht.1, lt_of_le_of_lt ht.2 (hK_lam_mem _ hlk).2⟩
        have heq_s := singularIVPSol_integral_eq hf hlamStar
          ⟨ht.1, lt_of_le_of_lt ht.2 (hK_lam_mem _ (Or.inl rfl)).2⟩
        have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
        have hcont_m := hsol_cont_T _ hlk
        have hcont_s := hsol_cont_T _ (Or.inl rfl)
        have hf_mm : ContinuousOn
            (fun s ↦ f s (singularIVPSol f θ u₀ (lamShift (idx m)) s) (lamShift (idx m)))
            (Icc 0 t) :=
          hf.continuousOn_f.comp
            (continuousOn_id.prodMk ((hcont_m.mono hsub_t).prodMk continuousOn_const))
            fun s hs ↦ ⟨hlk_pos, (hsub_t hs).1, lt_of_le_of_lt (hsub_t hs).2 (hK_lam_mem _ hlk).2⟩
        have hf_ms : ContinuousOn
            (fun s ↦ f s (singularIVPSol f θ u₀ lamStar s) (lamShift (idx m))) (Icc 0 t) :=
          hf.continuousOn_f.comp
            (continuousOn_id.prodMk ((hcont_s.mono hsub_t).prodMk continuousOn_const))
            fun s hs ↦ ⟨hlk_pos, (hsub_t hs).1, lt_of_le_of_lt (hsub_t hs).2 (hK_lam_mem _ hlk).2⟩
        have hf_ss : ContinuousOn
            (fun s ↦ f s (singularIVPSol f θ u₀ lamStar s) lamStar) (Icc 0 t) :=
          hf.continuousOn_f.comp
            (continuousOn_id.prodMk ((hcont_s.mono hsub_t).prodMk continuousOn_const))
            fun s hs ↦
              ⟨hlamStar, (hsub_t hs).1, lt_of_le_of_lt (hsub_t hs).2 (hK_lam_mem _ (Or.inl rfl)).2⟩
        have hpt_bound : |uStar t - singularIVPSol f θ u₀ lamStar t| ≤
            |singularIVPSol f θ u₀ (lamShift (idx m)) t - uStar t| +
            |u₀ (lamShift (idx m)) - u₀ lamStar| +
            (∫ s in (0 : ℝ)..t,
              |f s (singularIVPSol f θ u₀ (lamShift (idx m)) s) (lamShift (idx m)) -
              f s (singularIVPSol f θ u₀ lamStar s) (lamShift (idx m))|) +
            ∫ s in (0 : ℝ)..t, |f s (singularIVPSol f θ u₀ lamStar s) (lamShift (idx m)) -
              f s (singularIVPSol f θ u₀ lamStar s) lamStar| := by
          have h1 : |uStar t - singularIVPSol f θ u₀ lamStar t| ≤
              |singularIVPSol f θ u₀ (lamShift (idx m)) t - uStar t| +
              |singularIVPSol f θ u₀ (lamShift (idx m)) t - singularIVPSol f θ u₀ lamStar t| := by
            rw [abs_sub_comm (singularIVPSol f θ u₀ (lamShift (idx m)) t) (uStar t)]
            simpa using abs_add_le (uStar t - singularIVPSol f θ u₀ (lamShift (idx m)) t)
              (singularIVPSol f θ u₀ (lamShift (idx m)) t - singularIVPSol f θ u₀ lamStar t)
          have h2 : |singularIVPSol f θ u₀ (lamShift (idx m)) t - singularIVPSol f θ u₀ lamStar t| ≤
              |u₀ (lamShift (idx m)) - u₀ lamStar| +
              |∫ s in (0 : ℝ)..t,
                (f s (singularIVPSol f θ u₀ (lamShift (idx m)) s) (lamShift (idx m)) -
                f s (singularIVPSol f θ u₀ lamStar s) lamStar)| := by
            rw [heq_m, heq_s]
            have hrearr : u₀ (lamShift (idx m)) +
                (∫ s in (0 : ℝ)..t,
                  f s (singularIVPSol f θ u₀ (lamShift (idx m)) s) (lamShift (idx m))) -
                (u₀ lamStar + ∫ s in (0 : ℝ)..t, f s (singularIVPSol f θ u₀ lamStar s) lamStar) =
                (u₀ (lamShift (idx m)) - u₀ lamStar) +
                ((∫ s in (0 : ℝ)..t,
                    f s (singularIVPSol f θ u₀ (lamShift (idx m)) s) (lamShift (idx m))) -
                  ∫ s in (0 : ℝ)..t, f s (singularIVPSol f θ u₀ lamStar s) lamStar) := by ring
            rw [hrearr, ← intervalIntegral.integral_sub
              (hf_mm.intervalIntegrable_of_Icc ht.1) (hf_ss.intervalIntegrable_of_Icc ht.1)]
            exact abs_add_le _ _
          have h3 : |∫ s in (0 : ℝ)..t,
              (f s (singularIVPSol f θ u₀ (lamShift (idx m)) s) (lamShift (idx m)) -
                f s (singularIVPSol f θ u₀ lamStar s) lamStar)| ≤
              (∫ s in (0 : ℝ)..t,
                |f s (singularIVPSol f θ u₀ (lamShift (idx m)) s) (lamShift (idx m)) -
                f s (singularIVPSol f θ u₀ lamStar s) (lamShift (idx m))|) +
              ∫ s in (0 : ℝ)..t, |f s (singularIVPSol f θ u₀ lamStar s) (lamShift (idx m)) -
                f s (singularIVPSol f θ u₀ lamStar s) lamStar| := by
            refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
            have h_mm_ss : IntervalIntegrable
                (fun s ↦ |f s (singularIVPSol f θ u₀ (lamShift (idx m)) s) (lamShift (idx m)) -
                  f s (singularIVPSol f θ u₀ lamStar s) lamStar|) MeasureTheory.volume 0 t :=
              (continuous_abs.comp_continuousOn (hf_mm.sub hf_ss)).intervalIntegrable_of_Icc ht.1
            have h_mm_ms : IntervalIntegrable
                (fun s ↦ |f s (singularIVPSol f θ u₀ (lamShift (idx m)) s) (lamShift (idx m)) -
                  f s (singularIVPSol f θ u₀ lamStar s) (lamShift (idx m))|)
                MeasureTheory.volume 0 t :=
              (continuous_abs.comp_continuousOn (hf_mm.sub hf_ms)).intervalIntegrable_of_Icc ht.1
            have h_ms_ss : IntervalIntegrable
                (fun s ↦ |f s (singularIVPSol f θ u₀ lamStar s) (lamShift (idx m)) -
                  f s (singularIVPSol f θ u₀ lamStar s) lamStar|) MeasureTheory.volume 0 t :=
              (continuous_abs.comp_continuousOn (hf_ms.sub hf_ss)).intervalIntegrable_of_Icc ht.1
            have htri_s := intervalIntegral.integral_mono_on ht.1 h_mm_ss (h_mm_ms.add h_ms_ss)
              fun s _ ↦ by
                simpa using abs_add_le
                  (f s (singularIVPSol f θ u₀ (lamShift (idx m)) s) (lamShift (idx m)) -
                    f s (singularIVPSol f θ u₀ lamStar s) (lamShift (idx m)))
                  (f s (singularIVPSol f θ u₀ lamStar s) (lamShift (idx m)) -
                    f s (singularIVPSol f θ u₀ lamStar s) lamStar)
            rwa [intervalIntegral.integral_add h_mm_ms h_ms_ss] at htri_s
          linarith
        have hlip_diff : ∫ s in (0 : ℝ)..t,
            |f s (singularIVPSol f θ u₀ (lamShift (idx m)) s) (lamShift (idx m)) -
              f s (singularIVPSol f θ u₀ lamStar s) (lamShift (idx m))| ≤
            (1 / 2) * bieleckiNorm T ρ (fun s ↦ singularIVPSol f θ u₀ (lamShift (idx m)) s -
              singularIVPSol f θ u₀ lamStar s) * Real.exp (t * ρ) := by
          have h1 : ∫ s in (0 : ℝ)..t,
              |f s (singularIVPSol f θ u₀ (lamShift (idx m)) s) (lamShift (idx m)) -
                f s (singularIVPSol f θ u₀ lamStar s) (lamShift (idx m))| ≤
              Lbar * ∫ s in (0 : ℝ)..t, |singularIVPSol f θ u₀ (lamShift (idx m)) s -
                singularIVPSol f θ u₀ lamStar s| := by
            have h_lhs : IntervalIntegrable
                (fun s ↦ |f s (singularIVPSol f θ u₀ (lamShift (idx m)) s) (lamShift (idx m)) -
                  f s (singularIVPSol f θ u₀ lamStar s) (lamShift (idx m))|)
                MeasureTheory.volume 0 t :=
              (continuous_abs.comp_continuousOn (hf_mm.sub hf_ms)).intervalIntegrable_of_Icc ht.1
            have h_rhs : IntervalIntegrable
                (fun s ↦ Lbar * |singularIVPSol f θ u₀ (lamShift (idx m)) s -
                  singularIVPSol f θ u₀ lamStar s|) MeasureTheory.volume 0 t :=
              (continuousOn_const.mul
                (continuous_abs.comp_continuousOn
                  ((hcont_m.sub hcont_s).mono hsub_t))).intervalIntegrable_of_Icc ht.1
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_mono_on ht.1 h_lhs h_rhs fun s hs ↦ ?_
            have hs_eps : s ∈ Icc 0 (θ (lamShift (idx m)) - ε / 2) :=
              ⟨hs.1, le_trans hs.2 (le_trans ht.2 (hT_le_k (k₀ + idx m) hk_ge))⟩
            have hε2 : ε / 2 < θ (lamShift (idx m)) :=
              lt_of_lt_of_le (by linarith) (hε_lt_k (k₀ + idx m)).le
            exact (hL_lip hlk_pos (half_pos hε_pos) hε2 hs_eps _ _).trans
              (mul_le_mul_of_nonneg_right (hL_le_Lbar (k₀ + idx m)) (abs_nonneg _))
          have h2 := integral_abs_le_bieleckiNorm_mul hT_pos.le hρ_pos (hcont_m.sub hcont_s) ht
          have h3 : Lbar * ∫ s in (0 : ℝ)..t, |singularIVPSol f θ u₀ (lamShift (idx m)) s -
                singularIVPSol f θ u₀ lamStar s| ≤
              Lbar * ((Real.exp (t * ρ) / ρ) * bieleckiNorm T ρ
                (fun s ↦ singularIVPSol f θ u₀ (lamShift (idx m)) s -
                  singularIVPSol f θ u₀ lamStar s)) :=
            mul_le_mul_of_nonneg_left h2 hLbar_pos.le
          calc ∫ s in (0 : ℝ)..t,
              |f s (singularIVPSol f θ u₀ (lamShift (idx m)) s) (lamShift (idx m)) -
                f s (singularIVPSol f θ u₀ lamStar s) (lamShift (idx m))|
              ≤ Lbar * ((Real.exp (t * ρ) / ρ) * bieleckiNorm T ρ
                  (fun s ↦ singularIVPSol f θ u₀ (lamShift (idx m)) s -
                    singularIVPSol f θ u₀ lamStar s)) := h1.trans h3
            _ = (Lbar / ρ) * bieleckiNorm T ρ (fun s ↦ singularIVPSol f θ u₀ (lamShift (idx m)) s -
                  singularIVPSol f θ u₀ lamStar s) * Real.exp (t * ρ) := by ring
            _ = (1 / 2) * bieleckiNorm T ρ (fun s ↦ singularIVPSol f θ u₀ (lamShift (idx m)) s -
                  singularIVPSol f θ u₀ lamStar s) * Real.exp (t * ρ) := by rw [hLbar_div_ρ]
        have hf_star_int : ∫ s in (0 : ℝ)..t,
            |f s (singularIVPSol f θ u₀ lamStar s) (lamShift (idx m)) -
              f s (singularIVPSol f θ u₀ lamStar s) lamStar| ≤ (η / 2) / 3 := by
          have hle_s : ∀ s ∈ Icc 0 t,
              |f s (singularIVPSol f θ u₀ lamStar s) (lamShift (idx m)) -
                f s (singularIVPSol f θ u₀ lamStar s) lamStar| ≤ (η / 2) / (3 * (T + 1)) := by
            intro s hs
            rw [abs_sub_comm, ← Real.dist_eq]
            exact (hN₃ m hm3 s (hsub_t hs)).le
          have h_ms_ss : IntervalIntegrable
              (fun s ↦ |f s (singularIVPSol f θ u₀ lamStar s) (lamShift (idx m)) -
                f s (singularIVPSol f θ u₀ lamStar s) lamStar|) MeasureTheory.volume 0 t :=
            (continuous_abs.comp_continuousOn (hf_ms.sub hf_ss)).intervalIntegrable_of_Icc ht.1
          have h1 := intervalIntegral.integral_mono_on ht.1 h_ms_ss
            (intervalIntegrable_const (c := (η / 2) / (3 * (T + 1)))) hle_s
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
          have h2 : t * ((η / 2) / (3 * (T + 1))) ≤ (T + 1) * ((η / 2) / (3 * (T + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith [ht.2]) (by positivity)
          have h3 : (T + 1) * ((η / 2) / (3 * (T + 1))) = (η / 2) / 3 := by
            field_simp [show T + 1 ≠ 0 by linarith]
          linarith
        have h1_small : |singularIVPSol f θ u₀ (lamShift (idx m)) t - uStar t| ≤ (η / 2) / 3 := by
          rw [abs_sub_comm, ← Real.dist_eq]
          exact (hN₂ m hm2 t ht).le
        have h2_small : |u₀ (lamShift (idx m)) - u₀ lamStar| ≤ (η / 2) / 3 := (hN₁ m hm1).le
        have hexp_neg_le_one : Real.exp (-t * ρ) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
        have hexp_cancel : Real.exp (-t * ρ) * Real.exp (t * ρ) = 1 := by
          rw [← Real.exp_add]; simp
        have h4_bound := hN₄ m hm4
        calc Real.exp (-t * ρ) * |uStar t - singularIVPSol f θ u₀ lamStar t|
            ≤ Real.exp (-t * ρ) *
                ((1 / 2) * bieleckiNorm T ρ (fun s ↦ singularIVPSol f θ u₀ (lamShift (idx m)) s -
                    singularIVPSol f θ u₀ lamStar s) * Real.exp (t * ρ) + (η / 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              linarith
          _ = (1 / 2) * bieleckiNorm T ρ (fun s ↦ singularIVPSol f θ u₀ (lamShift (idx m)) s -
                  singularIVPSol f θ u₀ lamStar s) * (Real.exp (-t * ρ) * Real.exp (t * ρ)) +
                Real.exp (-t * ρ) * (η / 2) := by ring
          _ ≤ (1 / 2) * (bieleckiNorm T ρ (fun s ↦ uStar s - singularIVPSol f θ u₀ lamStar s) +
                  2 * (η / 2) / 3) * 1 + 1 * (η / 2) := by
              rw [hexp_cancel]
              gcongr
          _ ≤ (1 / 2) * bieleckiNorm T ρ
                (fun s ↦ uStar s - singularIVPSol f θ u₀ lamStar s) + η := by
              linarith
      have hnn : 0 ≤ bieleckiNorm T ρ (fun t ↦ uStar t - singularIVPSol f θ u₀ lamStar t) :=
        bieleckiNorm_nonneg (ρ := ρ) hT_pos.le (huStar_cont.sub (hsol_cont_T _ (Or.inl rfl)))
      linarith
    refine ⟨ψ, hψ, ?_⟩
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hsub_unif (δ / 2) (half_pos hδ))
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [ContinuousMap.dist_lt_iff hδ]
    intro x
    change dist (singularIVPSol f θ u₀ (lamShift (φ (ψ m))) x.1)
      (singularIVPSol f θ u₀ lamStar x.1) < δ
    rw [← huStar_eq x.2, dist_comm]
    exact lt_trans (hN m hm x.1 x.2) (half_lt_self hδ)
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseqC_tendsto δ hδ
  refine eventually_atTop.mpr ⟨k₀ + N, fun k hk t ht ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_right_le hk)
  have hmN : N ≤ m := by omega
  have hdist := ContinuousMap.dist_apply_le_dist (f := seqC m) (g := limC) ⟨t, ht⟩
  rw [dist_comm]
  exact lt_of_le_of_lt hdist (hN m hmN)

/-! ### Cut-Off Domain `B_ε`, Lemma 2.2, and Theorem 2.3 -/

/-- Cut-off parameter domain `B_ε := θ⁻¹([2ε, ∞)) = {λ > 0 : θ(λ) ≥ 2ε}` (eq. (2.6)). -/
def cutoffDomain (θ : ℝ → ℝ) (ε : ℝ) : Set ℝ :=
  {lam : ℝ | 0 < lam ∧ 2 * ε ≤ θ lam}

@[simp]
theorem mem_cutoffDomain_iff {θ : ℝ → ℝ} {ε lam : ℝ} :
    lam ∈ cutoffDomain θ ε ↔ 0 < lam ∧ 2 * ε ≤ θ lam :=
  Iff.rfl

section CutoffContinuity

private lemma continuousOn_param_integral_zero_to_b {S : Set ℝ} {b : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hb_cont : ContinuousOn b S) (hb_nonneg : ∀ lam ∈ S, 0 ≤ b lam)
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ S ∧ p.2 ∈ Icc 0 (b p.1)}) :
    ContinuousOn (fun lam ↦ ∫ s in (0 : ℝ)..(b lam), g lam s) S := by
  have hrewrite : EqOn (fun lam ↦ ∫ s in (0 : ℝ)..(b lam), g lam s)
      (fun lam ↦ b lam * ∫ u in (0 : ℝ)..(1 : ℝ), g lam (b lam * u)) S := by
    intro lam hlam
    dsimp only
    rcases eq_or_lt_of_le (hb_nonneg lam hlam) with hb0 | hbpos
    · simp [← hb0]
    · have hcomp := intervalIntegral.integral_comp_mul_left (fun s ↦ g lam s) (ne_of_gt hbpos)
        (a := (0 : ℝ)) (b := (1 : ℝ))
      simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hbpos), one_mul]
  refine ContinuousOn.congr ?_ hrewrite
  refine hb_cont.mul ?_
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro lamSeq lamStar hlam_tendsto
  let K_p : Set (S × ℝ) := insert lamStar (range lamSeq) ×ˢ Icc (0 : ℝ) 1
  have hK_p_compact : IsCompact K_p := hlam_tendsto.isCompact_insert_range.prod isCompact_Icc
  let h : (S × ℝ) → ℝ := fun p ↦ g (p.1 : ℝ) (b (p.1 : ℝ) * p.2)
  have hh_cont : ContinuousOn h K_p := by
    have hmap : ContinuousOn (fun p : (S × ℝ) ↦ ((p.1 : ℝ), b (p.1 : ℝ) * p.2)) K_p :=
      (continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
        (((hb_cont.domRestrict).comp continuous_fst).continuousOn.mul continuousOn_snd)
    refine hg_cont.comp hmap fun p hp ↦ ⟨p.1.2, ?_, ?_⟩
    · exact mul_nonneg (hb_nonneg _ p.1.2) hp.2.1
    · calc b (p.1 : ℝ) * p.2 ≤ b (p.1 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hp.2.2 (hb_nonneg _ p.1.2)
        _ = b (p.1 : ℝ) := mul_one _
  obtain ⟨M, hM⟩ := hK_p_compact.exists_bound_of_continuousOn hh_cont
  let M₀ : ℝ := max M 0
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M₀)
    (Eventually.of_forall fun n ↦ ?_)
    (Eventually.of_forall fun n ↦ ?_)
    intervalIntegrable_const ?_
  · have hc : ContinuousOn (fun u ↦ g (lamSeq n : ℝ) (b (lamSeq n : ℝ) * u)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hh_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun u hu ↦ ⟨Or.inr ⟨n, rfl⟩, hu⟩
    exact (hc.aestronglyMeasurable measurableSet_uIcc).mono_set uIoc_subset_uIcc
  · refine Eventually.of_forall fun u hu ↦ ?_
    rw [uIoc_of_le zero_le_one] at hu
    exact (hM (lamSeq n, u) ⟨Or.inr ⟨n, rfl⟩, Ioc_subset_Icc_self hu⟩).trans (le_max_left _ _)
  · refine Eventually.of_forall fun u hu ↦ ?_
    rw [uIoc_of_le zero_le_one] at hu
    have hu_icc : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hu
    have hc1 : ContinuousOn (fun x : S ↦ g (x : ℝ) (b (x : ℝ) * u))
        (insert lamStar (range lamSeq)) :=
      hh_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hu_icc⟩
    have hwithin : Tendsto lamSeq atTop (𝓝[insert lamStar (range lamSeq)] lamStar) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlam_tendsto
        (Eventually.of_forall fun n ↦ Or.inr ⟨n, rfl⟩)
    exact (hc1 lamStar (Or.inl rfl)).tendsto.comp hwithin

end CutoffContinuity

/-- **Lemma 2.2**: under `(h1)`–`(h2)`, for each `ε > 0`, there exists a
continuous positive function `τ_ε : B_ε → (0, ∞)` bounding `|u_λ(t)| ≤ τ_ε(λ)` for all
`λ ∈ B_ε` and `t ∈ [0, θ(λ) - ε]`. -/
theorem exists_continuousOn_bound_singularIVPSol {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (hf : MovingSingularityHyp f θ u₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (cutoffDomain θ ε) ∧
      (∀ lam ∈ cutoffDomain θ ε, 0 < τ lam) ∧
      ∀ lam ∈ cutoffDomain θ ε, ∀ t ∈ Icc 0 (θ lam - ε),
        |singularIVPSol f θ u₀ lam t| ≤ τ lam := by
  obtain ⟨L, hL_cont, hL_lip⟩ := hf.2.2.2.2
  let M₁ : ℝ → ℝ := fun lam ↦ |u₀ lam| + ∫ s in (0 : ℝ)..(θ lam - ε), |f s 0 lam|
  let τ : ℝ → ℝ := fun lam ↦ (M₁ lam + 1) * Real.exp ((θ lam - ε) * max (L lam ε) 0)
  have hsub_Ioi : cutoffDomain θ ε ⊆ Ioi 0 := fun _ h ↦ h.1
  have hb_cont : ContinuousOn (fun lam ↦ θ lam - ε) (cutoffDomain θ ε) :=
    (hf.continuousOn_theta.mono hsub_Ioi).sub continuousOn_const
  have hb_nonneg : ∀ lam ∈ cutoffDomain θ ε, 0 ≤ θ lam - ε := fun _ h ↦ by linarith [h.2]
  have hf0_cont : ContinuousOn (fun p : ℝ × ℝ ↦ |f p.2 0 p.1|)
      {p : ℝ × ℝ | p.1 ∈ cutoffDomain θ ε ∧ p.2 ∈ Icc 0 (θ p.1 - ε)} := by
    have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, (0 : ℝ), p.1))
        {p : ℝ × ℝ | p.1 ∈ cutoffDomain θ ε ∧ p.2 ∈ Icc 0 (θ p.1 - ε)} :=
      continuousOn_snd.prodMk (continuousOn_const.prodMk continuousOn_fst)
    refine continuous_abs.comp_continuousOn (hf.continuousOn_f.comp hcomp fun p hp ↦ ?_)
    exact ⟨hp.1.1, hp.2.1, by linarith [hp.2.2]⟩
  have hM₁_cont : ContinuousOn M₁ (cutoffDomain θ ε) :=
    (continuous_abs.comp_continuousOn (hf.continuousOn_u₀.mono hsub_Ioi)).add
      (continuousOn_param_integral_zero_to_b hb_cont hb_nonneg hf0_cont)
  refine ⟨τ, ?_, ?_, ?_⟩
  · refine (hM₁_cont.add continuousOn_const).mul ?_
    exact Real.continuous_exp.comp_continuousOn
      (hb_cont.mul (ContinuousOn.sup ((hL_cont hε).mono hsub_Ioi) continuousOn_const))
  · intro lam hlam
    have hM₁_nonneg : 0 ≤ M₁ lam := by
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..(θ lam - ε), |f s 0 lam| :=
        intervalIntegral.integral_nonneg (hb_nonneg lam hlam) fun _ _ ↦ abs_nonneg _
      dsimp [M₁]
      positivity
    dsimp [τ]
    positivity
  · intro lam hlam t ht
    have hlam_pos : 0 < lam := hlam.1
    have hθ_ge : 2 * ε ≤ θ lam := hlam.2
    have hεθ : ε < θ lam := by linarith
    have hb_nn : 0 ≤ θ lam - ε := by linarith
    have hsub_θ : Icc 0 (θ lam - ε) ⊆ Ico 0 (θ lam) := fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩
    have hcont_u : ContinuousOn (singularIVPSol f θ u₀ lam) (Icc 0 (θ lam - ε)) :=
      (continuousOn_singularIVPSol hf hlam_pos).mono hsub_θ
    have hM₁_nonneg : 0 ≤ M₁ lam := by
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..(θ lam - ε), |f s 0 lam| :=
        intervalIntegral.integral_nonneg hb_nn fun _ _ ↦ abs_nonneg _
      dsimp [M₁]
      positivity
    have hgron : ∀ r ∈ Icc 0 (θ lam - ε),
        |singularIVPSol f θ u₀ lam r| ≤
          (M₁ lam + 1) + ∫ s in (0 : ℝ)..r, |singularIVPSol f θ u₀ lam s| * |max (L lam ε) 0| := by
      intro r hr
      have hr_θ : r ∈ Ico 0 (θ lam) := hsub_θ hr
      have heq := singularIVPSol_integral_eq hf hlam_pos hr_θ
      have hsub_r : Icc 0 r ⊆ Icc 0 (θ lam - ε) := Icc_subset_Icc_right hr.2
      have hf1_cont : ContinuousOn (fun s ↦ f s (singularIVPSol f θ u₀ lam s) lam) (Icc 0 r) :=
        hf.continuousOn_f.comp (continuousOn_id.prodMk ((hcont_u.mono hsub_r).prodMk
          continuousOn_const)) fun s hs ↦ ⟨hlam_pos, hsub_θ (hsub_r hs)⟩
      have hf0_cont_r : ContinuousOn (fun s ↦ f s 0 lam) (Icc 0 r) :=
        hf.continuousOn_f.comp (continuousOn_id.prodMk (continuousOn_const.prodMk
          continuousOn_const)) fun s hs ↦ ⟨hlam_pos, hsub_θ (hsub_r hs)⟩
      have hf0_cont_b : ContinuousOn (fun s ↦ |f s 0 lam|) (Icc 0 (θ lam - ε)) :=
        continuous_abs.comp_continuousOn (hf.continuousOn_f.comp
          (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
          fun s hs ↦ ⟨hlam_pos, hsub_θ hs⟩)
      have habs_f1_int : IntervalIntegrable (fun s ↦ |f s (singularIVPSol f θ u₀ lam s) lam|)
          MeasureTheory.volume 0 r :=
        (continuous_abs.comp_continuousOn hf1_cont).intervalIntegrable_of_Icc hr.1
      have habs_diff_int : IntervalIntegrable
          (fun s ↦ |f s (singularIVPSol f θ u₀ lam s) lam - f s 0 lam|)
          MeasureTheory.volume 0 r :=
        (continuous_abs.comp_continuousOn (hf1_cont.sub hf0_cont_r)).intervalIntegrable_of_Icc hr.1
      have habs_f0_int : IntervalIntegrable (fun s ↦ |f s 0 lam|) MeasureTheory.volume 0 r :=
        (continuous_abs.comp_continuousOn hf0_cont_r).intervalIntegrable_of_Icc hr.1
      have htri : |singularIVPSol f θ u₀ lam r| ≤
          |u₀ lam| +
            (∫ s in (0 : ℝ)..r, |f s (singularIVPSol f θ u₀ lam s) lam - f s 0 lam|) +
            ∫ s in (0 : ℝ)..r, |f s 0 lam| := by
        rw [heq]
        have h1 : |u₀ lam + ∫ s in (0 : ℝ)..r, f s (singularIVPSol f θ u₀ lam s) lam| ≤
            |u₀ lam| + |∫ s in (0 : ℝ)..r, f s (singularIVPSol f θ u₀ lam s) lam| :=
          abs_add_le _ _
        have h2 : |∫ s in (0 : ℝ)..r, f s (singularIVPSol f θ u₀ lam s) lam| ≤
            ∫ s in (0 : ℝ)..r, |f s (singularIVPSol f θ u₀ lam s) lam| :=
          intervalIntegral.abs_integral_le_integral_abs hr.1
        have h3 : ∫ s in (0 : ℝ)..r, |f s (singularIVPSol f θ u₀ lam s) lam| ≤
            ∫ s in (0 : ℝ)..r,
              (|f s (singularIVPSol f θ u₀ lam s) lam - f s 0 lam| + |f s 0 lam|) :=
          intervalIntegral.integral_mono_on hr.1 habs_f1_int (habs_diff_int.add habs_f0_int)
            fun s _ ↦ by
              simpa using abs_add_le (f s (singularIVPSol f θ u₀ lam s) lam - f s 0 lam) (f s 0 lam)
        rw [intervalIntegral.integral_add habs_diff_int habs_f0_int] at h3
        linarith
      have hlip_r : ∫ s in (0 : ℝ)..r, |f s (singularIVPSol f θ u₀ lam s) lam - f s 0 lam| ≤
          ∫ s in (0 : ℝ)..r, |singularIVPSol f θ u₀ lam s| * |max (L lam ε) 0| := by
        have hrhs_int : IntervalIntegrable
            (fun s ↦ |singularIVPSol f θ u₀ lam s| * |max (L lam ε) 0|)
            MeasureTheory.volume 0 r :=
          ((continuous_abs.comp_continuousOn (hcont_u.mono hsub_r)).mul
            continuousOn_const).intervalIntegrable_of_Icc hr.1
        refine intervalIntegral.integral_mono_on hr.1 habs_diff_int hrhs_int fun s hs ↦ ?_
        have hlip_s := hL_lip hlam_pos hε hεθ (hsub_r hs) (singularIVPSol f θ u₀ lam s) 0
        rw [sub_zero] at hlip_s
        have hmax : L lam ε ≤ |max (L lam ε) 0| :=
          (le_max_left _ _).trans (le_abs_self _)
        calc |f s (singularIVPSol f θ u₀ lam s) lam - f s 0 lam|
            ≤ L lam ε * |singularIVPSol f θ u₀ lam s| := hlip_s
          _ ≤ |max (L lam ε) 0| * |singularIVPSol f θ u₀ lam s| :=
              mul_le_mul_of_nonneg_right hmax (abs_nonneg _)
          _ = |singularIVPSol f θ u₀ lam s| * |max (L lam ε) 0| := mul_comm _ _
      have hint_mono : ∫ s in (0 : ℝ)..r, |f s 0 lam| ≤ ∫ s in (0 : ℝ)..(θ lam - ε), |f s 0 lam| :=
        intervalIntegral.integral_mono_interval (a := 0) (b := r) (c := 0) (d := θ lam - ε)
          le_rfl hr.1 hr.2 (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hf0_cont_b.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hb_nn)
      dsimp [M₁]
      linarith
    have hbound := gronwall_ineq_continuous hcont_u continuousOn_const (by positivity) hgron t ht
    have heval_int : ∫ s in (0 : ℝ)..t, |max (L lam ε) 0| = t * max (L lam ε) 0 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, abs_of_nonneg (le_max_right _ _)]
    rw [heval_int] at hbound
    have hexp_mono : Real.exp (t * max (L lam ε) 0) ≤ Real.exp ((θ lam - ε) * max (L lam ε) 0) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 (le_max_right _ _))
    exact hbound.trans (mul_le_mul_of_nonneg_left hexp_mono (by positivity))

/-- **Theorem 2.3**: under `(h1)`–`(h2)`, for every `ε > 0`, the cut-off integral functional
`ξ(λ) := ∫_0^{θ(λ) - ε} u_λ(s) ds` is continuous on `B_ε`. -/
theorem continuousOn_cutoffIntegral {f : ℝ → ℝ → ℝ → ℝ} {θ u₀ : ℝ → ℝ}
    (hf : MovingSingularityHyp f θ u₀) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun lam ↦ ∫ s in (0 : ℝ)..(θ lam - ε), singularIVPSol f θ u₀ lam s)
      (cutoffDomain θ ε) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro lamSeq lamStar hlam_tendsto
  let lam : ℕ → ℝ := fun k ↦ (lamSeq k : ℝ)
  have hlam_val_tendsto : Tendsto lam atTop (𝓝 (lamStar : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hlam_tendsto
  have hlamStar_pos : 0 < (lamStar : ℝ) := lamStar.2.1
  have hθ_star_ge : 2 * ε ≤ θ (lamStar : ℝ) := lamStar.2.2
  have hε2_pos : 0 < ε / 2 := half_pos hε
  have hε2_lt_star : ε / 2 < θ (lamStar : ℝ) := by linarith
  have hε2_lt_inf : ε / 2 < ⨅ k : ℕ, θ (lam k) := by
    have hbdd : BddBelow (range (θ ∘ lam)) :=
      ⟨2 * ε, by rintro _ ⟨k, rfl⟩; exact (lamSeq k).2.2⟩
    have hle_inf : 2 * ε ≤ ⨅ k : ℕ, θ (lam k) := le_ciInf fun k ↦ (lamSeq k).2.2
    linarith
  have hunif := tendstoUniformlyOn_singularIVPSol hf (fun k ↦ (lamSeq k).2.1)
    hlam_val_tendsto hlamStar_pos hε2_pos hε2_lt_star hε2_lt_inf
  have hsub_half : cutoffDomain θ ε ⊆ cutoffDomain θ (ε / 2) :=
    fun _ h ↦ ⟨h.1, by linarith [h.2]⟩
  obtain ⟨τ, hτ_cont, _, hτ_bound⟩ := exists_continuousOn_bound_singularIVPSol hf hε2_pos
  have hθ_tendsto : Tendsto (fun k ↦ θ (lam k)) atTop (𝓝 (θ (lamStar : ℝ))) :=
    (hf.continuousOn_theta.continuousAt (Ioi_mem_nhds hlamStar_pos)).tendsto.comp hlam_val_tendsto
  have hτ_tendsto : Tendsto (fun k ↦ τ (lam k)) atTop (𝓝 (τ (lamStar : ℝ))) :=
    ((hτ_cont.mono hsub_half).domRestrict.continuousAt.tendsto).comp hlam_tendsto
  obtain ⟨Cτ, hCτ⟩ := hτ_tendsto.isBoundedUnder_le
  rw [eventually_map, eventually_atTop] at hCτ
  obtain ⟨k₁, hk₁⟩ := hCτ
  let Mτ : ℝ := max (max Cτ (Finset.sup' (Finset.range (k₁ + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun k ↦ τ (lam k))) 1
  have hMτ_pos : 0 < Mτ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hτ_le_Mτ : ∀ k : ℕ, τ (lam k) ≤ Mτ := by
    intro k
    by_cases hk : k₁ ≤ k
    · exact (hk₁ k hk).trans ((le_max_left _ _).trans (le_max_left _ _))
    · push Not at hk
      have hmem : k ∈ Finset.range (k₁ + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)
      exact (Finset.le_sup' (fun j ↦ τ (lam j)) hmem).trans
        ((le_max_right _ _).trans (le_max_left _ _))
  let bStar : ℝ := θ (lamStar : ℝ) - ε
  have hbStar_pos : 0 < bStar := by dsimp [bStar]; linarith
  let bBig : ℝ := θ (lamStar : ℝ) - ε / 2
  have hbStar_lt_bBig : bStar < bBig := by dsimp [bStar, bBig]; linarith
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp hθ_tendsto).1 (θ (lamStar : ℝ) - ε / 4) (by linarith))
  obtain ⟨k₀', hk₀'⟩ := eventually_atTop.mp
    ((tendsto_order.mp hθ_tendsto).2 (θ (lamStar : ℝ) + ε / 2) (by linarith))
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hunif (η / (2 * (bStar + 1))) (by positivity))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hθ_tendsto (η / (2 * Mτ)) (by positivity)
  refine ⟨max (max k₀ k₀') (max N₁ N₂), fun k hk ↦ ?_⟩
  have hk_k0 : k₀ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk_k0' : k₀' ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hk_N1 : N₁ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk_N2 : N₂ ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  let bk : ℝ := θ (lam k) - ε
  have hbk_nn : 0 ≤ bk := by dsimp [bk]; linarith [(lamSeq k).2.2]
  have hbk_le_bBig : bk ≤ bBig := by
    have := hk₀' k hk_k0'
    dsimp [bk, bBig]
    linarith
  have hsub_star : Icc 0 bStar ⊆ Icc 0 bBig := Icc_subset_Icc_right hbStar_lt_bBig.le
  have hsub_bBig : Icc 0 bBig ⊆ Ico 0 (θ (lam k)) := by
    intro s hs
    have hlt := hk₀ k hk_k0
    exact ⟨hs.1, by dsimp [bBig] at hs; linarith [hs.2]⟩
  have hu_k_cont : ContinuousOn (singularIVPSol f θ u₀ (lam k)) (Icc 0 bBig) :=
    (continuousOn_singularIVPSol hf (lamSeq k).2.1).mono hsub_bBig
  have hu_star_cont : ContinuousOn (singularIVPSol f θ u₀ (lamStar : ℝ)) (Icc 0 bStar) :=
    (continuousOn_singularIVPSol hf hlamStar_pos).mono fun s hs ↦
      ⟨hs.1, by dsimp [bStar] at hs; linarith [hs.2]⟩
  have hint_split :
      (∫ s in (0 : ℝ)..bk, singularIVPSol f θ u₀ (lam k) s) -
        (∫ s in (0 : ℝ)..bStar, singularIVPSol f θ u₀ (lamStar : ℝ) s) =
      (∫ s in (0 : ℝ)..bStar,
          (singularIVPSol f θ u₀ (lam k) s - singularIVPSol f θ u₀ (lamStar : ℝ) s)) +
        ∫ s in bStar..bk, singularIVPSol f θ u₀ (lam k) s := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hu_k_cont.mono hsub_star).intervalIntegrable_of_Icc hbStar_pos.le)
      ((hu_k_cont.mono (uIcc_subset_Icc ⟨hbStar_pos.le, hbStar_lt_bBig.le⟩
        ⟨hbk_nn, hbk_le_bBig⟩)).intervalIntegrable (μ := MeasureTheory.volume))
    have h2 := intervalIntegral.integral_sub
      ((hu_k_cont.mono hsub_star).intervalIntegrable_of_Icc hbStar_pos.le)
      (hu_star_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hbStar_pos.le)
    linarith
  have hterm1 : |∫ s in (0 : ℝ)..bStar,
      (singularIVPSol f θ u₀ (lam k) s - singularIVPSol f θ u₀ (lamStar : ℝ) s)| < η / 2 := by
    have hle_s : ∀ s ∈ Icc 0 bStar,
        |singularIVPSol f θ u₀ (lam k) s - singularIVPSol f θ u₀ (lamStar : ℝ) s| ≤
          η / (2 * (bStar + 1)) := by
      intro s hs
      rw [abs_sub_comm, ← Real.dist_eq]
      exact (hN₁ k hk_N1 s (hsub_star hs)).le
    have h_diff_int : IntervalIntegrable
        (fun s ↦ |singularIVPSol f θ u₀ (lam k) s - singularIVPSol f θ u₀ (lamStar : ℝ) s|)
        MeasureTheory.volume 0 bStar :=
      (continuous_abs.comp_continuousOn
        ((hu_k_cont.mono hsub_star).sub hu_star_cont)).intervalIntegrable_of_Icc hbStar_pos.le
    have h1 := intervalIntegral.integral_mono_on hbStar_pos.le h_diff_int
      (intervalIntegrable_const (c := η / (2 * (bStar + 1)))) hle_s
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    have h2 : |∫ s in (0 : ℝ)..bStar,
        (singularIVPSol f θ u₀ (lam k) s - singularIVPSol f θ u₀ (lamStar : ℝ) s)| ≤
        ∫ s in (0 : ℝ)..bStar,
          |singularIVPSol f θ u₀ (lam k) s - singularIVPSol f θ u₀ (lamStar : ℝ) s| :=
      intervalIntegral.abs_integral_le_integral_abs hbStar_pos.le
    have h3 : bStar * (η / (2 * (bStar + 1))) < (bStar + 1) * (η / (2 * (bStar + 1))) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    have h4 : (bStar + 1) * (η / (2 * (bStar + 1))) = η / 2 := by
      field_simp [show bStar + 1 ≠ 0 by linarith]
    linarith
  have hterm2 : |∫ s in bStar..bk, singularIVPSol f θ u₀ (lam k) s| < η / 2 := by
    have hle_s : ∀ s ∈ uIcc bStar bk, |singularIVPSol f θ u₀ (lam k) s| ≤ Mτ := by
      intro s hs
      have hlt := hk₀ k hk_k0
      have hstar_half : bStar ≤ θ (lam k) - ε / 2 := by dsimp [bStar]; linarith
      have hbk_half : bk ≤ θ (lam k) - ε / 2 := by dsimp [bk]; linarith
      have hs_max : s ≤ max bStar bk := (mem_uIcc.mp hs).elim
        (fun h ↦ h.2.trans (le_max_right _ _)) (fun h ↦ h.2.trans (le_max_left _ _))
      have hs_half : s ∈ Icc 0 (θ (lam k) - ε / 2) :=
        ⟨(uIcc_subset_Icc ⟨hbStar_pos.le, hbStar_lt_bBig.le⟩ ⟨hbk_nn, hbk_le_bBig⟩ hs).1,
          hs_max.trans (max_le hstar_half hbk_half)⟩
      exact (hτ_bound (lam k) (hsub_half (lamSeq k).2) s hs_half).trans (hτ_le_Mτ k)
    have h1 : |∫ s in bStar..bk, singularIVPSol f θ u₀ (lam k) s| ≤ Mτ * |bk - bStar| := by
      rcases le_total bStar bk with hle | hle
      · have h_int : IntervalIntegrable
            (fun s ↦ |singularIVPSol f θ u₀ (lam k) s|) MeasureTheory.volume bStar bk :=
          (continuous_abs.comp_continuousOn
            (hu_k_cont.mono (uIcc_subset_Icc ⟨hbStar_pos.le, hbStar_lt_bBig.le⟩
              ⟨hbk_nn, hbk_le_bBig⟩))).intervalIntegrable (μ := MeasureTheory.volume)
        have h_mono := intervalIntegral.integral_mono_on hle h_int
          (intervalIntegrable_const (c := Mτ)) (fun s hs ↦ hle_s s (Icc_subset_uIcc hs))
        rw [intervalIntegral.integral_const, smul_eq_mul] at h_mono
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact (intervalIntegral.abs_integral_le_integral_abs hle).trans
          (by linarith)
      · rw [intervalIntegral.integral_symm, abs_neg]
        have h_int : IntervalIntegrable
            (fun s ↦ |singularIVPSol f θ u₀ (lam k) s|) MeasureTheory.volume bk bStar :=
          (continuous_abs.comp_continuousOn
            (hu_k_cont.mono (uIcc_subset_Icc ⟨hbk_nn, hbk_le_bBig⟩
              ⟨hbStar_pos.le, hbStar_lt_bBig.le⟩))).intervalIntegrable (μ := MeasureTheory.volume)
        have h_mono := intervalIntegral.integral_mono_on hle h_int
          (intervalIntegrable_const (c := Mτ))
          (fun s hs ↦ hle_s s (uIcc_comm bk bStar ▸ Icc_subset_uIcc hs))
        rw [intervalIntegral.integral_const, smul_eq_mul] at h_mono
        have habs_sub : |bk - bStar| = bStar - bk := by
          rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        rw [habs_sub]
        exact (intervalIntegral.abs_integral_le_integral_abs hle).trans
          (by linarith)
    have hdiff : |bk - bStar| < η / (2 * Mτ) := by
      have hsub : bk - bStar = θ (lam k) - θ (lamStar : ℝ) := by dsimp [bk, bStar]; ring
      rw [hsub, ← Real.dist_eq]
      exact hN₂ k hk_N2
    calc |∫ s in bStar..bk, singularIVPSol f θ u₀ (lam k) s|
        ≤ Mτ * |bk - bStar| := h1
      _ < Mτ * (η / (2 * Mτ)) := mul_lt_mul_of_pos_left hdiff hMτ_pos
      _ = η / 2 := by field_simp [ne_of_gt hMτ_pos]
  rw [Real.dist_eq]
  dsimp only [Function.comp_apply, Set.domRestrict_apply]
  dsimp only [bk, bStar] at hint_split hterm1 hterm2
  rw [hint_split]
  have habs := abs_add_le
    (∫ s in (0 : ℝ)..(θ (lamStar : ℝ) - ε),
      (singularIVPSol f θ u₀ (lam k) s - singularIVPSol f θ u₀ (lamStar : ℝ) s))
    (∫ s in (θ (lamStar : ℝ) - ε)..(θ (lam k) - ε), singularIVPSol f θ u₀ (lam k) s)
  linarith

end Papers.arxiv_2505_11531
