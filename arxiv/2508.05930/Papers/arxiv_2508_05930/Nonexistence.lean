module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigifredo Herrón, Emer Lopera, and Diana
   Sánchez, "Nonexistence of positive radial solutions for semipositone φ-Laplacian problems with
   superlinear reaction term", arXiv:2508.05930 (HLS_Nonexistence-phi-Laplace.tex),
   https://arxiv.org/abs/2508.05930. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2508_05930.Energy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quantitative Level-Crossing Lemmas and Main Nonexistence Theorem

This module formalizes the two large-$\lambda$ level-crossing estimates (Lemmas 2 and 3), the
strict radial decay $u'(r) < 0$ on $(0, 1)$, and the main nonexistence theorem (Theorem 1) for
positive radial solutions of the semipositone $\varphi$-Laplacian Dirichlet problem
$-\Delta_\phi u = \lambda f(u)$ on $B_1(0) \subset \mathbb{R}^N$ ($N > 1$).

## Main declarations

* `PhiLaplace.exists_pos_exists_mem_Ioc_eq_midpoint`: Lemma 2 (`\label{lemma2}`), showing that
  for $\lambda > \lambda_1$ every positive radial ODE solution crosses $(u_0 + U_0) / 2$ in
  $(0, 1/2]$.
* `PhiLaplace.exists_pos_exists_mem_Ico_eq_div`: Lemma 3 (`\label{lema3}`), showing that for
  $\lambda > \lambda_2$ every positive radial ODE solution crosses $u_0 / c$ in $[3/4, 1)$
  uniformly over $c > 2$.
* `PhiLaplace.IsPositiveRadialODESol.deriv_neg_of_mem_Ioo`: strict negativity $u'(r) < 0$ on
  $(0, 1)$ for every positive radial ODE solution when $\lambda > 0$.
* `PhiLaplace.exists_pos_no_positiveRadialODESol`: radial ODE form of Theorem 1
  (`\label{no-positive}`).
* `PhiLaplace.exists_pos_no_positiveRadialPDESol`: main PDE nonexistence result, Theorem 1
  (`\label{no-positive}`), on `EuclideanSpace ℝ (Fin N)`.

## Source correspondence

* `HLS_Nonexistence-phi-Laplace.tex`:
  * Lemma `\ref{lemma2}` and `\eqref{u'<u}`, `\eqref{u>lam}`:
    `PhiLaplace.exists_pos_exists_mem_Ioc_eq_midpoint`.
  * Lemma `\ref{lema3}`: `PhiLaplace.exists_pos_exists_mem_Ico_eq_div`.
  * Strict monotonicity claim in Proof of Theorem `\ref{no-positive}`:
    `PhiLaplace.IsPositiveRadialODESol.deriv_neg_of_mem_Ioo`.
  * Theorem `\ref{no-positive}`: `PhiLaplace.exists_pos_no_positiveRadialODESol`,
    `PhiLaplace.exists_pos_no_positiveRadialPDESol`.

-/

@[expose] public section

namespace Papers.arxiv_2508_05930.PhiLaplace

open scoped Topology

/-! ### Upper-Region Crossing Estimate -/

private lemma antitoneOn_half_of_gt_midpoint {N : ℕ} {p c₁ c₂ α u₀ k : ℝ} {ϕ f : ℝ → ℝ}
    {lam : ℝ} {u : ℝ → ℝ} (hN : 1 < N) (hϕ : IsPhiWeight p c₁ c₂ ϕ)
    (hf₁ : IsSemipositoneF1 f u₀) (hlam : 0 < lam) (hu : IsPositiveRadialODESol N ϕ f lam u)
    (hk_pos : 0 < k) (hα_pos : 0 < α)
    (hk_bound : ∀ t, (u₀ + energyZero f) / 2 ≤ t → k * t ^ α ≤ f t)
    (hu_gt_m : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), (u₀ + energyZero f) / 2 < u r) :
    AntitoneOn u (Set.Icc 0 (1 / 2)) := by
  let m : ℝ := (u₀ + energyZero f) / 2
  have hm_pos : 0 < m := by
    dsimp only [m]
    linarith [hf₁.u₀_pos, u0_lt_energyZero hf₁]
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (1 / 2))
    (hu.toODESol.continuousOn.mono (Set.Icc_subset_Icc_right (by norm_num)))
    (f' := deriv u) ?_ ?_
  · intro r hr
    rw [interior_Icc] at hr
    exact (hu.toODESol.hasDerivAt_of_mem_Ioo ⟨hr.1, lt_trans hr.2 (by norm_num)⟩).hasDerivWithinAt
  · intro r hr
    rw [interior_Icc] at hr
    have hr_oo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, lt_trans hr.2 (by norm_num)⟩
    have hr_ioc : r ∈ Set.Ioc (0 : ℝ) 1 := ⟨hr.1, hr_oo.2.le⟩
    rw [← hu.toODESol.derivWithin_eq_deriv_of_mem_Ioo hr_oo,
      hu.derivWithin_eq_neg_phiProdInv_integral hN hϕ hf₁.continuousOn hr_ioc, neg_nonpos,
      phiProdInv_nonneg_iff hϕ]
    have hpow_pos : 0 < (r ^ (N - 1))⁻¹ := inv_pos.mpr (pow_pos hr.1 _)
    refine mul_nonneg hpow_pos.le (intervalIntegral.integral_nonneg hr.1.le fun t ht ↦ ?_)
    have ht_icc : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht.1, le_trans ht.2 hr.2.le⟩
    have hut_ge : m ≤ u t := (hu_gt_m t ht_icc).le
    have hpow_le : m ^ α ≤ u t ^ α := Real.rpow_le_rpow hm_pos.le hut_ge hα_pos.le
    have hft_pos : 0 < f (u t) :=
      lt_of_lt_of_le (mul_pos hk_pos (Real.rpow_pos_of_pos hm_pos α))
        (le_trans (mul_le_mul_of_nonneg_left hpow_le hk_pos.le) (hk_bound (u t) hut_ge))
    exact mul_nonneg (mul_nonneg hlam.le (pow_nonneg ht.1 _)) hft_pos.le

private lemma neg_derivWithin_ge_of_gt_midpoint {N : ℕ} {p c₁ c₂ α u₀ k : ℝ} {ϕ f : ℝ → ℝ}
    {lam : ℝ} {u : ℝ → ℝ} (hN : 1 < N) (hϕ : IsPhiWeight p c₁ c₂ ϕ)
    (hf₁ : IsSemipositoneF1 f u₀) (hlam : 0 < lam) (hu : IsPositiveRadialODESol N ϕ f lam u)
    (hk_pos : 0 < k) (hα_pos : 0 < α)
    (hk_bound : ∀ t, (u₀ + energyZero f) / 2 ≤ t → k * t ^ α ≤ f t)
    (hu_gt_m : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), (u₀ + energyZero f) / 2 < u r)
    (hu_anti : AntitoneOn u (Set.Icc 0 (1 / 2))) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (c₁ ^ (1 / (1 - p)) * (k / (N : ℝ)) ^ (1 / (p - 1))) *
        lam ^ (1 / (p - 1)) * r ^ (1 / (p - 1)) * u r ^ (α * (1 / (p - 1))) ≤
      -derivWithin u (Set.Icc 0 1) r := by
  let m : ℝ := (u₀ + energyZero f) / 2
  let q : ℝ := 1 / (p - 1)
  have hm_pos : 0 < m := by
    dsimp only [m]
    linarith [hf₁.u₀_pos, u0_lt_energyZero hf₁]
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one (Nat.one_lt_cast.mpr hN)
  have hr_icc : r ∈ Set.Icc (0 : ℝ) (1 / 2) := Set.Ioc_subset_Icc_self hr
  have hr_ioc : r ∈ Set.Ioc (0 : ℝ) 1 := ⟨hr.1, le_trans hr.2 (by norm_num)⟩
  have hur_pos : 0 < u r := lt_trans hm_pos (hu_gt_m r hr_icc)
  have hid := hu.rpow_mul_phiProd_deriv_eq_neg_integral hN hϕ.continuous hf₁.continuousOn hr_ioc
  have hneg_id : r ^ (N - 1) * phiProd ϕ (-derivWithin u (Set.Icc 0 1) r) =
      ∫ t in (0 : ℝ)..r, lam * t ^ (N - 1) * f (u t) := by
    rw [phiProd_neg hϕ, mul_neg, hid, neg_neg]
  have hlow_int : lam * (k * u r ^ α) * (r ^ N / (N : ℝ)) ≤
      ∫ t in (0 : ℝ)..r, lam * t ^ (N - 1) * f (u t) := by
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ lam * (k * u r ^ α) * t ^ (N - 1))
        MeasureTheory.volume 0 r :=
      (continuous_const.mul (continuous_pow (N - 1))).intervalIntegrable 0 r
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ lam * t ^ (N - 1) * f (u t))
        MeasureTheory.volume 0 r :=
      ((continuous_const.mul (continuous_pow (N - 1))).continuousOn.mul
        ((hf₁.continuousOn.comp hu.toODESol.continuousOn
          (fun _ hs ↦ hu.nonneg_of_mem_Icc hs)).mono
            (Set.Icc_subset_Icc_right hr_ioc.2))).intervalIntegrable_of_Icc hr.1.le
    have hmono := intervalIntegral.integral_mono_on hr.1.le hint1 hint2 fun t ht ↦ by
      have ht_icc : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht.1, le_trans ht.2 hr.2⟩
      have hut_ge : u r ≤ u t := hu_anti ht_icc hr_icc ht.2
      have hpow_le : u r ^ α ≤ u t ^ α := Real.rpow_le_rpow hur_pos.le hut_ge hα_pos.le
      have hft_ge : k * u r ^ α ≤ f (u t) :=
        le_trans (mul_le_mul_of_nonneg_left hpow_le hk_pos.le)
          (hk_bound (u t) (lt_of_lt_of_le (hu_gt_m r hr_icc) hut_ge).le)
      have hcoeff_nn : 0 ≤ lam * t ^ (N - 1) := mul_nonneg hlam.le (pow_nonneg ht.1 _)
      calc lam * (k * u r ^ α) * t ^ (N - 1)
          = (lam * t ^ (N - 1)) * (k * u r ^ α) := by ring
        _ ≤ (lam * t ^ (N - 1)) * f (u t) := mul_le_mul_of_nonneg_left hft_ge hcoeff_nn
        _ = lam * t ^ (N - 1) * f (u t) := by ring
    have heval : ∫ t in (0 : ℝ)..r, lam * (k * u r ^ α) * t ^ (N - 1) =
        lam * (k * u r ^ α) * (r ^ N / (N : ℝ)) := by
      have hN1_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        rw [Nat.cast_sub hN.le, Nat.cast_one]
        ring
      rw [intervalIntegral.integral_const_mul, integral_pow, Nat.sub_add_cancel hN.le,
        hN1_cast, zero_pow (by omega), sub_zero]
    linarith
  have hrpow_pos : 0 < r ^ (N - 1) := pow_pos hr.1 _
  have hpow_div : r ^ N / r ^ (N - 1) = r := by
    have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN.le
    conv_lhs => rw [← hN1, pow_succ]
    exact mul_div_cancel_left₀ r hrpow_pos.ne'
  have hT_le : lam * (k / (N : ℝ)) * r * u r ^ α ≤
      phiProd ϕ (-derivWithin u (Set.Icc 0 1) r) := by
    have h1 : lam * (k * u r ^ α) * (r ^ N / (N : ℝ)) ≤
        r ^ (N - 1) * phiProd ϕ (-derivWithin u (Set.Icc 0 1) r) :=
      hlow_int.trans_eq hneg_id.symm
    have h2 := div_le_div_of_nonneg_right h1 hrpow_pos.le
    rw [mul_div_cancel_left₀ _ hrpow_pos.ne'] at h2
    refine le_trans ?_ h2
    have heq : lam * (k / (N : ℝ)) * r * u r ^ α =
        (lam * (k * u r ^ α) * (r ^ N / (N : ℝ))) / r ^ (N - 1) := by
      calc lam * (k / (N : ℝ)) * r * u r ^ α
          = lam * (k * u r ^ α) * ((r ^ N / r ^ (N - 1)) / (N : ℝ)) := by rw [hpow_div]; ring
        _ = (lam * (k * u r ^ α) * (r ^ N / (N : ℝ))) / r ^ (N - 1) := by ring
    rw [heq]
  let T : ℝ := lam * (k / (N : ℝ)) * r * u r ^ α
  have hT_nonneg : 0 ≤ T :=
    mul_nonneg (mul_nonneg (mul_nonneg hlam.le (div_nonneg hk_pos.le hN_pos.le)) hr.1.le)
      (Real.rpow_nonneg hur_pos.le _)
  have hinv_mono : phiProdInv hϕ T ≤ -derivWithin u (Set.Icc 0 1) r := by
    have hsm := (strictMono_phiProdInv hϕ).monotone hT_le
    rwa [phiProdInv_phiProd hϕ] at hsm
  have hinv_low := (phiProdInv_bounds hϕ hT_nonneg).1
  have hT_rpow : T ^ q = (k / (N : ℝ)) ^ q * lam ^ q * r ^ q * u r ^ (α * q) := by
    have h1 : T = (k / (N : ℝ)) * lam * r * u r ^ α := by dsimp only [T]; ring
    rw [h1, Real.mul_rpow (mul_nonneg (mul_nonneg (div_nonneg hk_pos.le hN_pos.le)
      hlam.le) hr.1.le) (Real.rpow_nonneg hur_pos.le _),
      Real.mul_rpow (mul_nonneg (div_nonneg hk_pos.le hN_pos.le) hlam.le) hr.1.le,
      Real.mul_rpow (div_nonneg hk_pos.le hN_pos.le) hlam.le,
      ← Real.rpow_mul hur_pos.le]
  calc (c₁ ^ (1 / (1 - p)) * (k / (N : ℝ)) ^ q) * lam ^ q * r ^ q * u r ^ (α * q)
      = c₁ ^ (1 / (1 - p)) * ((k / (N : ℝ)) ^ q * lam ^ q * r ^ q * u r ^ (α * q)) := by ring
    _ = c₁ ^ (1 / (1 - p)) * T ^ q := by rw [hT_rpow]
    _ ≤ phiProdInv hϕ T := hinv_low
    _ ≤ -derivWithin u (Set.Icc 0 1) r := hinv_mono

private lemma rpow_neg_quarter_lower_of_gt_midpoint {N : ℕ} {p c₁ c₂ α u₀ k : ℝ} {ϕ f : ℝ → ℝ}
    {lam : ℝ} {u : ℝ → ℝ} (hN : 1 < N) (hϕ : IsPhiWeight p c₁ c₂ ϕ)
    (hf₁ : IsSemipositoneF1 f u₀) (hf₂ : IsSuperlinearF2 N p α f) (hlam : 0 < lam)
    (hu : IsPositiveRadialODESol N ϕ f lam u) (hk_pos : 0 < k)
    (hk_bound : ∀ t, (u₀ + energyZero f) / 2 ≤ t → k * t ^ α ≤ f t)
    (hu_gt_m : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), (u₀ + energyZero f) / 2 < u r) :
    (α * (1 / (p - 1)) - 1) *
        ((c₁ ^ (1 / (1 - p)) * (k / (N : ℝ)) ^ (1 / (p - 1))) *
          ((1 / 4 : ℝ) ^ (1 / (p - 1) + 1) / (1 / (p - 1) + 1))) *
        lam ^ (1 / (p - 1)) ≤
      u (1 / 4) ^ (-(α * (1 / (p - 1)) - 1)) - u 0 ^ (-(α * (1 / (p - 1)) - 1)) := by
  let m : ℝ := (u₀ + energyZero f) / 2
  have hm_pos : 0 < m := by
    dsimp only [m]
    linarith [hf₁.u₀_pos, u0_lt_energyZero hf₁]
  have hp1 : 0 < p - 1 := sub_pos.mpr hϕ.one_lt_p
  let q : ℝ := 1 / (p - 1)
  have hq_pos : 0 < q := one_div_pos.mpr hp1
  let β : ℝ := α * q - 1
  have hβ_pos : 0 < β := by
    have hlt : 1 < α * q := by
      dsimp only [q]
      rw [mul_one_div, lt_div_iff₀ hp1, one_mul]
      exact hf₂.sub_one_lt_alpha
    linarith
  have hα_pos : 0 < α := by linarith [hf₂.sub_one_lt_alpha]
  let C₀ : ℝ := c₁ ^ (1 / (1 - p)) * (k / (N : ℝ)) ^ q
  let C₁ : ℝ := C₀ * ((1 / 4 : ℝ) ^ (q + 1) / (q + 1))
  have hu_anti := antitoneOn_half_of_gt_midpoint hN hϕ hf₁ hlam hu hk_pos hα_pos hk_bound hu_gt_m
  let g : ℝ → ℝ := fun r ↦ -(u r ^ (-β)) / β
  let g' : ℝ → ℝ := fun r ↦ u r ^ (-(α * q)) * derivWithin u (Set.Icc 0 1) r
  have hIcc_sub : Set.Icc (0 : ℝ) (1 / 4) ⊆ Set.Icc 0 (1 / 2) :=
    Set.Icc_subset_Icc_right (by norm_num)
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 4)) := by
    have hu_pos_on : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 4), u r ≠ 0 := fun r hr ↦
      (lt_trans hm_pos (hu_gt_m r (hIcc_sub hr))).ne'
    have hrpow_cont : ContinuousOn (fun r ↦ u r ^ (-β)) (Set.Icc 0 (1 / 4)) :=
      (hu.toODESol.continuousOn.mono (Set.Icc_subset_Icc_right (by norm_num))).rpow_const
        fun r hr ↦ Or.inl (hu_pos_on r hr)
    exact (hrpow_cont.neg).div_const β
  have hg_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 4), HasDerivAt g (g' r) r := by
    intro r hr
    have hr_icc : r ∈ Set.Icc (0 : ℝ) (1 / 4) := Set.Ioo_subset_Icc_self hr
    have hur_pos : 0 < u r := lt_trans hm_pos (hu_gt_m r (hIcc_sub hr_icc))
    have hu_at := hu.toODESol.hasDerivAt_of_mem_Ioo ⟨hr.1, lt_trans hr.2 (by norm_num)⟩
    have hrpow_at : HasDerivAt (fun x : ℝ ↦ x ^ (-β)) ((-β) * (u r) ^ (-β - 1)) (u r) :=
      Real.hasDerivAt_rpow_const (Or.inl hur_pos.ne')
    have hcomp := ((hrpow_at.comp r hu_at).neg).div_const β
    refine hcomp.congr_deriv ?_
    have hexp : -β - 1 = -(α * q) := by dsimp only [β]; ring
    have hdw := hu.toODESol.derivWithin_eq_deriv_of_mem_Ioo ⟨hr.1, lt_trans hr.2 (by norm_num)⟩
    dsimp only [g']
    rw [hexp, hdw]
    field_simp [hβ_pos.ne']
  have hg'_int : IntervalIntegrable g' MeasureTheory.volume 0 (1 / 4) := by
    have hu_pos_on : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 4), u r ≠ 0 := fun r hr ↦
      (lt_trans hm_pos (hu_gt_m r (hIcc_sub hr))).ne'
    have hrpow_cont : ContinuousOn (fun r ↦ u r ^ (-(α * q))) (Set.Icc 0 (1 / 4)) :=
      (hu.toODESol.continuousOn.mono (Set.Icc_subset_Icc_right (by norm_num))).rpow_const
        fun r hr ↦ Or.inl (hu_pos_on r hr)
    have hdu_cont : ContinuousOn (derivWithin u (Set.Icc 0 1)) (Set.Icc 0 (1 / 4)) :=
      hu.toODESol.continuousOn_derivWithin.mono (Set.Icc_subset_Icc_right (by norm_num))
    exact (hrpow_cont.mul hdu_cont).intervalIntegrable_of_Icc (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hg_cont hg_deriv
    hg'_int
  have hlow_int2 : C₁ * lam ^ q ≤ ∫ r in (0 : ℝ)..(1 / 4), -g' r := by
    have hint_lhs : IntervalIntegrable (fun r : ℝ ↦ C₀ * lam ^ q * r ^ q)
        MeasureTheory.volume 0 (1 / 4) :=
      (continuousOn_const.mul (continuousOn_id.rpow_const
        fun _ _ ↦ Or.inr (by linarith))).intervalIntegrable_of_Icc (by norm_num)
    have hmono := intervalIntegral.integral_mono_on (by norm_num) hint_lhs hg'_int.neg fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hr0
      · have hzero : (0 : ℝ) ^ q = 0 := Real.zero_rpow hq_pos.ne'
        change C₀ * lam ^ q * (0 : ℝ) ^ q ≤ -(u 0 ^ (-(α * q)) * derivWithin u (Set.Icc 0 1) 0)
        rw [hzero, mul_zero, hu.toODESol.derivWithin_zero, mul_zero, neg_zero]
      · have hr_ioc : r ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hr0, le_trans hr.2 (by norm_num)⟩
        have hur_pos : 0 < u r := lt_trans hm_pos (hu_gt_m r (Set.Ioc_subset_Icc_self hr_ioc))
        have hd := neg_derivWithin_ge_of_gt_midpoint hN hϕ hf₁ hlam hu hk_pos hα_pos hk_bound
          hu_gt_m hu_anti hr_ioc
        have hmul := mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hur_pos.le (-(α * q)))
        have hpow_cancel : u r ^ (-(α * q)) * u r ^ (α * q) = 1 := by
          rw [← Real.rpow_add hur_pos, neg_add_cancel, Real.rpow_zero]
        have hlhs_eq : u r ^ (-(α * q)) * (C₀ * lam ^ q * r ^ q * u r ^ (α * q)) =
            C₀ * lam ^ q * r ^ q := by
          calc u r ^ (-(α * q)) * (C₀ * lam ^ q * r ^ q * u r ^ (α * q))
              = (C₀ * lam ^ q * r ^ q) * (u r ^ (-(α * q)) * u r ^ (α * q)) := by ring
            _ = C₀ * lam ^ q * r ^ q := by rw [hpow_cancel, mul_one]
        change C₀ * lam ^ q * r ^ q ≤ -(u r ^ (-(α * q)) * derivWithin u (Set.Icc 0 1) r)
        linarith
    have heval_lhs : ∫ r in (0 : ℝ)..(1 / 4), C₀ * lam ^ q * r ^ q = C₁ * lam ^ q := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith), sub_zero]
      dsimp only [C₁]
      ring
    exact heval_lhs.symm.trans_le hmono
  have hg_diff_eq : ∫ r in (0 : ℝ)..(1 / 4), -g' r = (u (1 / 4) ^ (-β) - u 0 ^ (-β)) / β := by
    rw [intervalIntegral.integral_neg, hftc]
    dsimp only [g]
    ring
  have hmul := mul_le_mul_of_nonneg_left (hlow_int2.trans_eq hg_diff_eq) hβ_pos.le
  rw [mul_div_cancel₀ _ hβ_pos.ne'] at hmul
  simpa only [β, q, C₀, C₁, mul_assoc] using hmul

/-- Under `1 < N`, `IsPhiWeight p c₁ c₂ ϕ`, `IsSemipositoneF1 f u₀`, and `IsSuperlinearF2 N p α f`,
there exists `λ₁ > 0` such that for every `λ > λ₁` and every positive radial ODE solution `u`,
there exists `r₁ ∈ (0, 1 / 2]` with `u r₁ = (u₀ + energyZero f) / 2`. -/
theorem exists_pos_exists_mem_Ioc_eq_midpoint
    {N : ℕ} {p c₁ c₂ α u₀ : ℝ} {ϕ f : ℝ → ℝ}
    (hN : 1 < N) (hϕ : IsPhiWeight p c₁ c₂ ϕ)
    (hf₁ : IsSemipositoneF1 f u₀) (hf₂ : IsSuperlinearF2 N p α f) :
    ∃ lam₁ > 0, ∀ lam > lam₁, ∀ u : ℝ → ℝ, IsPositiveRadialODESol N ϕ f lam u →
      ∃ r₁ ∈ Set.Ioc (0 : ℝ) (1 / 2), u r₁ = (u₀ + energyZero f) / 2 := by
  obtain ⟨k, hk_pos, hk_bound⟩ := exists_pos_mul_rpow_le_f hf₁ hf₂
  let m : ℝ := (u₀ + energyZero f) / 2
  have hu0U0 : u₀ < energyZero f := u0_lt_energyZero hf₁
  have hm_pos : 0 < m := by
    dsimp only [m]
    linarith [hf₁.u₀_pos]
  have hm_lt_U0 : m < energyZero f := by
    dsimp only [m]
    linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hϕ.one_lt_p
  let q : ℝ := 1 / (p - 1)
  have hq_pos : 0 < q := one_div_pos.mpr hp1
  let β : ℝ := α * q - 1
  have hβ_pos : 0 < β := by
    have hlt : 1 < α * q := by
      dsimp only [q]
      rw [mul_one_div, lt_div_iff₀ hp1, one_mul]
      exact hf₂.sub_one_lt_alpha
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one (Nat.one_lt_cast.mpr hN)
  let C₀ : ℝ := c₁ ^ (1 / (1 - p)) * (k / (N : ℝ)) ^ q
  have hC₀_pos : 0 < C₀ :=
    mul_pos (Real.rpow_pos_of_pos hϕ.c₁_pos _) (Real.rpow_pos_of_pos (div_pos hk_pos hN_pos) _)
  let C₁ : ℝ := C₀ * ((1 / 4 : ℝ) ^ (q + 1) / (q + 1))
  have hC₁_pos : 0 < C₁ :=
    mul_pos hC₀_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by linarith))
  let lam₁ : ℝ := ((m ^ (-β) + 1) / (β * C₁)) ^ (p - 1) + 1
  have hlam₁_pos : 0 < lam₁ := by
    have hnum : 0 < m ^ (-β) + 1 := add_pos (Real.rpow_pos_of_pos hm_pos _) one_pos
    have hden : 0 < β * C₁ := mul_pos hβ_pos hC₁_pos
    exact add_pos (Real.rpow_pos_of_pos (div_pos hnum hden) _) one_pos
  refine ⟨lam₁, hlam₁_pos, fun lam hlam u hu ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_trans hlam₁_pos hlam
  by_contra hno
  have hu0_ge : energyZero f ≤ u 0 := energyZero_le_eval_zero hN hϕ hf₁ hlam_pos hu
  have hm_lt_u0 : m < u 0 := lt_of_lt_of_le hm_lt_U0 hu0_ge
  have hu_gt_m : ∀ r ∈ Set.Icc (0 : ℝ) (1 / 2), m < u r := by
    intro r hr
    by_contra hle
    have hmem_m : m ∈ Set.Icc (u r) (u 0) := ⟨le_of_not_gt hle, hm_lt_u0.le⟩
    have hcont_r : ContinuousOn u (Set.Icc 0 r) :=
      hu.toODESol.continuousOn.mono (Set.Icc_subset_Icc_right (le_trans hr.2 (by norm_num)))
    obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Icc' hr.1 hcont_r hmem_m
    have hr₁_ne0 : r₁ ≠ 0 := by
      intro h0
      rw [h0] at hr₁_eq
      linarith
    exact hno ⟨r₁, ⟨lt_of_le_of_ne hr₁_mem.1 hr₁_ne0.symm, le_trans hr₁_mem.2 hr.2⟩, hr₁_eq⟩
  have hmain : m ^ (-β) < u (1 / 4) ^ (-β) := by
    have h1 : β * C₁ * lam ^ q ≤ u (1 / 4) ^ (-β) - u 0 ^ (-β) := by
      simpa only [β, q, C₀, C₁, mul_assoc] using
        rpow_neg_quarter_lower_of_gt_midpoint hN hϕ hf₁ hf₂ hlam_pos hu hk_pos hk_bound hu_gt_m
    have hlam_pow : lam₁ ^ q < lam ^ q := Real.rpow_lt_rpow hlam₁_pos.le hlam hq_pos
    have hlam₁_eval : m ^ (-β) < β * C₁ * lam₁ ^ q := by
      have hbase_pos : 0 < (m ^ (-β) + 1) / (β * C₁) :=
        div_pos (add_pos (Real.rpow_pos_of_pos hm_pos _) one_pos) (mul_pos hβ_pos hC₁_pos)
      have hrpow_lt : (((m ^ (-β) + 1) / (β * C₁)) ^ (p - 1)) ^ q < lam₁ ^ q :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hbase_pos.le _) (lt_add_one _) hq_pos
      have hcancel : (((m ^ (-β) + 1) / (β * C₁)) ^ (p - 1)) ^ q =
          (m ^ (-β) + 1) / (β * C₁) := by
        rw [← Real.rpow_mul hbase_pos.le]
        dsimp only [q]
        rw [mul_one_div_cancel hp1.ne', Real.rpow_one]
      rw [hcancel] at hrpow_lt
      have hmul := mul_lt_mul_of_pos_left hrpow_lt (mul_pos hβ_pos hC₁_pos)
      rw [mul_div_cancel₀ _ (mul_pos hβ_pos hC₁_pos).ne'] at hmul
      linarith [Real.rpow_pos_of_pos hm_pos (-β)]
    have hu0_rpow_pos : 0 < u 0 ^ (-β) :=
      Real.rpow_pos_of_pos (lt_trans hm_pos hm_lt_u0) _
    have h2 : m ^ (-β) < β * C₁ * lam ^ q :=
      lt_trans hlam₁_eval (mul_lt_mul_of_pos_left hlam_pow (mul_pos hβ_pos hC₁_pos))
    linarith
  have hle : u (1 / 4) ^ (-β) ≤ m ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos hm_pos (hu_gt_m (1 / 4) (by norm_num)).le (by linarith)
  linarith

/-! ### Lower-Region Crossing Estimate -/

private lemma neg_derivWithin_ge_of_lt_half {N : ℕ} {p c₁ c₂ u₀ : ℝ} {ϕ f : ℝ → ℝ}
    {lam : ℝ} {u : ℝ → ℝ} (hN : 1 < N) (hϕ : IsPhiWeight p c₁ c₂ ϕ)
    (hf₁ : IsSemipositoneF1 f u₀) (hlam : 0 < lam) (hu : IsPositiveRadialODESol N ϕ f lam u)
    (hu_lt_half : ∀ r ∈ Set.Icc (3 / 4 : ℝ) 1, u r < u₀ / 2)
    {r : ℝ} (hr : r ∈ Set.Ico (3 / 4 : ℝ) 1) :
    (c₁ ^ (1 / (1 - p)) * (-f (u₀ / 2) / (N : ℝ)) ^ (1 / (p - 1))) *
        lam ^ (1 / (p - 1)) * (1 - r) ^ (1 / (p - 1)) ≤
      -derivWithin u (Set.Icc 0 1) r := by
  have hf_half_neg : f (u₀ / 2) < 0 :=
    hf₁.neg_of_mem_Ico (by linarith [hf₁.u₀_pos]) (by linarith [hf₁.u₀_pos])
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one (Nat.one_lt_cast.mpr hN)
  let a : ℝ := -f (u₀ / 2) / (N : ℝ)
  have ha_pos : 0 < a := div_pos (neg_pos.mpr hf_half_neg) hN_pos
  let q : ℝ := 1 / (p - 1)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have hr_ioc : r ∈ Set.Ioc (0 : ℝ) 1 := ⟨hr_pos, hr.2.le⟩
  have hid_r := hu.rpow_mul_phiProd_deriv_eq_neg_integral hN hϕ.continuous hf₁.continuousOn hr_ioc
  have hid_1 := hu.rpow_mul_phiProd_deriv_eq_neg_integral hN hϕ.continuous hf₁.continuousOn
    ⟨zero_lt_one, le_rfl⟩
  rw [one_pow, one_mul] at hid_1
  have hf_cont_u : ContinuousOn (fun t : ℝ ↦ lam * t ^ (N - 1) * f (u t)) (Set.Icc 0 1) :=
    (continuous_const.mul (continuous_pow (N - 1))).continuousOn.mul
      (hf₁.continuousOn.comp hu.toODESol.continuousOn fun _ hs ↦ hu.nonneg_of_mem_Icc hs)
  have hint_r : IntervalIntegrable (fun t : ℝ ↦ lam * t ^ (N - 1) * f (u t))
      MeasureTheory.volume 0 r :=
    (hf_cont_u.mono (Set.Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr_pos.le
  have hint_1 : IntervalIntegrable (fun t : ℝ ↦ lam * t ^ (N - 1) * f (u t))
      MeasureTheory.volume 0 1 :=
    hf_cont_u.intervalIntegrable_of_Icc zero_le_one
  have hsub_int : (∫ t in (0 : ℝ)..1, lam * t ^ (N - 1) * f (u t)) -
      (∫ t in (0 : ℝ)..r, lam * t ^ (N - 1) * f (u t)) =
      ∫ t in r..1, lam * t ^ (N - 1) * f (u t) :=
    intervalIntegral.integral_interval_sub_left hint_1 hint_r
  have hrpow_id : r ^ (N - 1) * phiProd ϕ (derivWithin u (Set.Icc 0 1) r) =
      (∫ t in r..1, lam * t ^ (N - 1) * f (u t)) +
        phiProd ϕ (derivWithin u (Set.Icc 0 1) 1) := by
    linarith
  have hphi_1_nonpos : phiProd ϕ (derivWithin u (Set.Icc 0 1) 1) ≤ 0 := by
    have hle := (strictMono_phiProd hϕ).monotone hu.derivWithin_one_nonpos
    rwa [phiProd_zero] at hle
  have hint_upper : ∫ t in r..1, lam * t ^ (N - 1) * f (u t) ≤
      lam * f (u₀ / 2) * ((1 - r ^ N) / (N : ℝ)) := by
    have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ lam * t ^ (N - 1) * f (u t))
        MeasureTheory.volume r 1 :=
      (hf_cont_u.mono (Set.Icc_subset_Icc_left hr_pos.le)).intervalIntegrable_of_Icc hr.2.le
    have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ lam * f (u₀ / 2) * t ^ (N - 1))
        MeasureTheory.volume r 1 :=
      (continuous_const.mul (continuous_pow (N - 1))).intervalIntegrable r 1
    have hmono := intervalIntegral.integral_mono_on hr.2.le hint_lhs hint_rhs fun t ht ↦ by
      have ht_icc : t ∈ Set.Icc (3 / 4 : ℝ) 1 := ⟨le_trans hr.1 ht.1, ht.2⟩
      have hut_nn : 0 ≤ u t := hu.nonneg_of_mem_Icc ⟨le_trans hr_pos.le ht.1, ht.2⟩
      have hft_le : f (u t) ≤ f (u₀ / 2) :=
        hf₁.monotoneOn hut_nn (Set.mem_Ici.mpr (by linarith [hf₁.u₀_pos]))
          (hu_lt_half t ht_icc).le
      have hcoeff_nn : 0 ≤ lam * t ^ (N - 1) :=
        mul_nonneg hlam.le (pow_nonneg (le_trans hr_pos.le ht.1) _)
      calc lam * t ^ (N - 1) * f (u t)
          = (lam * t ^ (N - 1)) * f (u t) := by ring
        _ ≤ (lam * t ^ (N - 1)) * f (u₀ / 2) := mul_le_mul_of_nonneg_left hft_le hcoeff_nn
        _ = lam * f (u₀ / 2) * t ^ (N - 1) := by ring
    have heval : ∫ t in r..1, lam * f (u₀ / 2) * t ^ (N - 1) =
        lam * f (u₀ / 2) * ((1 - r ^ N) / (N : ℝ)) := by
      have hN1_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        rw [Nat.cast_sub hN.le, Nat.cast_one]
        ring
      rw [intervalIntegral.integral_const_mul, integral_pow, Nat.sub_add_cancel hN.le,
        hN1_cast, one_pow]
    linarith
  have hrpow_pos : 0 < r ^ (N - 1) := pow_pos hr_pos _
  have hrpow_le_one : r ^ (N - 1) ≤ 1 := pow_le_one₀ hr_pos.le hr.2.le
  have hpow_div : r ^ N / r ^ (N - 1) = r := by
    have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN.le
    conv_lhs => rw [← hN1, pow_succ]
    exact mul_div_cancel_left₀ r hrpow_pos.ne'
  have hgeo : 1 - r ≤ (1 - r ^ N) / r ^ (N - 1) := by
    have h1 : 1 ≤ 1 / r ^ (N - 1) := one_le_one_div hrpow_pos hrpow_le_one
    calc 1 - r ≤ 1 / r ^ (N - 1) - r := by linarith
      _ = (1 - r ^ N) / r ^ (N - 1) := by rw [sub_div, hpow_div, one_div]
  have hphi_neg_ge : lam * a * (1 - r) ≤ phiProd ϕ (-derivWithin u (Set.Icc 0 1) r) := by
    have h1 : r ^ (N - 1) * phiProd ϕ (derivWithin u (Set.Icc 0 1) r) ≤
        lam * f (u₀ / 2) * ((1 - r ^ N) / (N : ℝ)) := by linarith
    have h2 := div_le_div_of_nonneg_right h1 hrpow_pos.le
    rw [mul_div_cancel_left₀ _ hrpow_pos.ne'] at h2
    have h3 : phiProd ϕ (derivWithin u (Set.Icc 0 1) r) ≤
        (-lam * a) * ((1 - r ^ N) / r ^ (N - 1)) := by
      refine h2.trans_eq ?_
      dsimp only [a]
      ring
    have h4 : (-lam * a) * ((1 - r ^ N) / r ^ (N - 1)) ≤ (-lam * a) * (1 - r) :=
      mul_le_mul_of_nonpos_left hgeo (by nlinarith)
    have h5 : phiProd ϕ (derivWithin u (Set.Icc 0 1) r) ≤ -lam * a * (1 - r) :=
      (h3.trans h4).trans_eq (by ring)
    rw [phiProd_neg hϕ]
    linarith
  let T : ℝ := lam * a * (1 - r)
  have hT_nonneg : 0 ≤ T := mul_nonneg (mul_nonneg hlam.le ha_pos.le) (sub_nonneg.mpr hr.2.le)
  have hinv_mono : phiProdInv hϕ T ≤ -derivWithin u (Set.Icc 0 1) r := by
    have hsm := (strictMono_phiProdInv hϕ).monotone hphi_neg_ge
    rwa [phiProdInv_phiProd hϕ] at hsm
  have hinv_low := (phiProdInv_bounds hϕ hT_nonneg).1
  have hT_rpow : T ^ q = a ^ q * lam ^ q * (1 - r) ^ q := by
    have h1 : T = a * lam * (1 - r) := by dsimp only [T]; ring
    rw [h1, Real.mul_rpow (mul_nonneg ha_pos.le hlam.le) (sub_nonneg.mpr hr.2.le),
      Real.mul_rpow ha_pos.le hlam.le]
  calc (c₁ ^ (1 / (1 - p)) * a ^ q) * lam ^ q * (1 - r) ^ q
      = c₁ ^ (1 / (1 - p)) * (a ^ q * lam ^ q * (1 - r) ^ q) := by ring
    _ = c₁ ^ (1 / (1 - p)) * T ^ q := by rw [hT_rpow]
    _ ≤ phiProdInv hϕ T := hinv_low
    _ ≤ -derivWithin u (Set.Icc 0 1) r := hinv_mono

private lemma eval_four_fifths_ge_of_lt_half {N : ℕ} {p c₁ c₂ u₀ : ℝ} {ϕ f : ℝ → ℝ}
    {lam : ℝ} {u : ℝ → ℝ} (hN : 1 < N) (hϕ : IsPhiWeight p c₁ c₂ ϕ)
    (hf₁ : IsSemipositoneF1 f u₀) (hlam : 0 < lam) (hu : IsPositiveRadialODESol N ϕ f lam u)
    (hu_lt_half : ∀ r ∈ Set.Icc (3 / 4 : ℝ) 1, u r < u₀ / 2) :
    ((c₁ ^ (1 / (1 - p)) * (-f (u₀ / 2) / (N : ℝ)) ^ (1 / (p - 1))) *
        ((1 / 5 : ℝ) ^ (1 / (p - 1) + 1) / (1 / (p - 1) + 1))) *
        lam ^ (1 / (p - 1)) ≤
      u (4 / 5) := by
  let q : ℝ := 1 / (p - 1)
  have hq_pos : 0 < q := one_div_pos.mpr (sub_pos.mpr hϕ.one_lt_p)
  let C₀ : ℝ := c₁ ^ (1 / (1 - p)) * (-f (u₀ / 2) / (N : ℝ)) ^ q
  let C₁ : ℝ := C₀ * ((1 / 5 : ℝ) ^ (q + 1) / (q + 1))
  have hsub_icc : Set.Icc (4 / 5 : ℝ) 1 ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_left (by norm_num)
  have hdu_int : IntervalIntegrable (derivWithin u (Set.Icc 0 1))
      MeasureTheory.volume (4 / 5) 1 :=
    (hu.toODESol.continuousOn_derivWithin.mono hsub_icc).intervalIntegrable_of_Icc (by norm_num)
  have hu_deriv : ∀ t ∈ Set.Ioo (4 / 5 : ℝ) 1,
      HasDerivAt u (derivWithin u (Set.Icc 0 1) t) t := by
    intro t ht
    have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans (by norm_num) ht.1, ht.2⟩
    rw [hu.toODESol.derivWithin_eq_deriv_of_mem_Ioo ht_oo]
    exact hu.toODESol.hasDerivAt_of_mem_Ioo ht_oo
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    (hu.toODESol.continuousOn.mono hsub_icc) hu_deriv hdu_int
  have hu45_eq : u (4 / 5) = ∫ t in (4 / 5 : ℝ)..1, -derivWithin u (Set.Icc 0 1) t := by
    rw [intervalIntegral.integral_neg, hftc, hu.toODESol.eval_one, zero_sub, neg_neg]
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ C₀ * lam ^ q * (1 - t) ^ q)
      MeasureTheory.volume (4 / 5) 1 :=
    (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
      fun _ _ ↦ Or.inr (by linarith))).intervalIntegrable_of_Icc (by norm_num)
  have hmono := intervalIntegral.integral_mono_on (by norm_num) hint_lhs hdu_int.neg fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · have hzero : (1 - (1 : ℝ)) ^ q = 0 := by rw [sub_self, Real.zero_rpow hq_pos.ne']
      change C₀ * lam ^ q * (1 - (1 : ℝ)) ^ q ≤ -derivWithin u (Set.Icc 0 1) 1
      rw [hzero, mul_zero, neg_nonneg]
      exact hu.derivWithin_one_nonpos
    · exact neg_derivWithin_ge_of_lt_half hN hϕ hf₁ hlam hu hu_lt_half
        ⟨le_trans (by norm_num) ht.1, ht1⟩
  have heval_lhs : ∫ t in (4 / 5 : ℝ)..1, C₀ * lam ^ q * (1 - t) ^ q = C₁ * lam ^ q := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ q) (1 : ℝ),
      show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 4 / 5 = 1 / 5 by norm_num,
      integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero]
    dsimp only [C₁]
    ring
  exact (heval_lhs.symm.trans_le hmono).trans_eq hu45_eq.symm

/-- Under `1 < N`, `IsPhiWeight p c₁ c₂ ϕ`, and `IsSemipositoneF1 f u₀`, there exists `λ₂ > 0`
such that for every `λ > λ₂`, every positive radial ODE solution `u`, and every `c > 2`, there
exists `r₂ ∈ [3 / 4, 1)` with `u r₂ = u₀ / c`. -/
theorem exists_pos_exists_mem_Ico_eq_div
    {N : ℕ} {p c₁ c₂ u₀ : ℝ} {ϕ f : ℝ → ℝ}
    (hN : 1 < N) (hϕ : IsPhiWeight p c₁ c₂ ϕ) (hf₁ : IsSemipositoneF1 f u₀) :
    ∃ lam₂ > 0, ∀ lam > lam₂, ∀ u : ℝ → ℝ, IsPositiveRadialODESol N ϕ f lam u →
      ∀ c > (2 : ℝ), ∃ r₂ ∈ Set.Ico (3 / 4 : ℝ) 1, u r₂ = u₀ / c := by
  have hf_half_neg : f (u₀ / 2) < 0 :=
    hf₁.neg_of_mem_Ico (by linarith [hf₁.u₀_pos]) (by linarith [hf₁.u₀_pos])
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one (Nat.one_lt_cast.mpr hN)
  let a : ℝ := -f (u₀ / 2) / (N : ℝ)
  have ha_pos : 0 < a := div_pos (neg_pos.mpr hf_half_neg) hN_pos
  have hp1 : 0 < p - 1 := sub_pos.mpr hϕ.one_lt_p
  let q : ℝ := 1 / (p - 1)
  have hq_pos : 0 < q := one_div_pos.mpr hp1
  let C₀ : ℝ := c₁ ^ (1 / (1 - p)) * a ^ q
  have hC₀_pos : 0 < C₀ :=
    mul_pos (Real.rpow_pos_of_pos hϕ.c₁_pos _) (Real.rpow_pos_of_pos ha_pos _)
  let C₁ : ℝ := C₀ * ((1 / 5 : ℝ) ^ (q + 1) / (q + 1))
  have hC₁_pos : 0 < C₁ :=
    mul_pos hC₀_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by linarith))
  let lam₂ : ℝ := ((u₀ / 2 + 1) / C₁) ^ (p - 1) + 1
  have hlam₂_pos : 0 < lam₂ := by
    have hnum : 0 < u₀ / 2 + 1 := by linarith [hf₁.u₀_pos]
    exact add_pos (Real.rpow_pos_of_pos (div_pos hnum hC₁_pos) _) one_pos
  refine ⟨lam₂, hlam₂_pos, fun lam hlam u hu c hc ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_trans hlam₂_pos hlam
  by_contra hno
  have hc_pos : 0 < c := by linarith
  have htarget_pos : 0 < u₀ / c := div_pos hf₁.u₀_pos hc_pos
  have hu_lt_target : ∀ r ∈ Set.Icc (3 / 4 : ℝ) 1, u r < u₀ / c := by
    intro r hr
    by_contra hge
    have hmem : u₀ / c ∈ Set.Icc (u 1) (u r) := by
      rw [hu.toODESol.eval_one]
      exact ⟨htarget_pos.le, le_of_not_gt hge⟩
    have hcont_r : ContinuousOn u (Set.Icc r 1) :=
      hu.toODESol.continuousOn.mono (Set.Icc_subset_Icc_left (le_trans (by norm_num) hr.1))
    obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc' hr.2 hcont_r hmem
    have hr₂_ne1 : r₂ ≠ 1 := by
      intro h1
      rw [h1, hu.toODESol.eval_one] at hr₂_eq
      linarith
    exact hno ⟨r₂, ⟨le_trans hr.1 hr₂_mem.1, lt_of_le_of_ne hr₂_mem.2 hr₂_ne1⟩, hr₂_eq⟩
  have hu_lt_half : ∀ r ∈ Set.Icc (3 / 4 : ℝ) 1, u r < u₀ / 2 := fun r hr ↦
    lt_trans (hu_lt_target r hr) (div_lt_div_of_pos_left hf₁.u₀_pos zero_lt_two hc)
  have hu45_ge : C₁ * lam ^ q ≤ u (4 / 5) :=
    eval_four_fifths_ge_of_lt_half hN hϕ hf₁ hlam_pos hu hu_lt_half
  have hlam_big : u₀ / 2 < C₁ * lam ^ q := by
    have hlam_pow : lam₂ ^ q < lam ^ q := Real.rpow_lt_rpow hlam₂_pos.le hlam hq_pos
    have hbase_pos : 0 < (u₀ / 2 + 1) / C₁ := div_pos (by linarith [hf₁.u₀_pos]) hC₁_pos
    have hrpow_lt : (((u₀ / 2 + 1) / C₁) ^ (p - 1)) ^ q < lam₂ ^ q :=
      Real.rpow_lt_rpow (Real.rpow_nonneg hbase_pos.le _) (lt_add_one _) hq_pos
    have hcancel : (((u₀ / 2 + 1) / C₁) ^ (p - 1)) ^ q = (u₀ / 2 + 1) / C₁ := by
      rw [← Real.rpow_mul hbase_pos.le]
      dsimp only [q]
      rw [mul_one_div_cancel hp1.ne', Real.rpow_one]
    rw [hcancel] at hrpow_lt
    have hmul := mul_lt_mul_of_pos_left (lt_trans hrpow_lt hlam_pow) hC₁_pos
    rw [mul_div_cancel₀ _ hC₁_pos.ne'] at hmul
    linarith
  have hu45_lt : u (4 / 5) < u₀ / 2 := hu_lt_half (4 / 5) (by norm_num)
  linarith

/-! ### Strict Radial Decay and Main Nonexistence Theorem -/

/-- For `1 < N`, `IsPhiWeight p c₁ c₂ ϕ`, `IsSemipositoneF1 f u₀`, and `λ > 0`, any positive
radial ODE solution `u` satisfies `deriv u r < 0` for every `r ∈ (0, 1)`. -/
theorem IsPositiveRadialODESol.deriv_neg_of_mem_Ioo
    {N : ℕ} {p c₁ c₂ u₀ : ℝ} {ϕ f : ℝ → ℝ} {lam : ℝ} {u : ℝ → ℝ}
    (hu : IsPositiveRadialODESol N ϕ f lam u) (hN : 1 < N)
    (hϕ : IsPhiWeight p c₁ c₂ ϕ) (hf₁ : IsSemipositoneF1 f u₀)
    (hlam : 0 < lam) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    deriv u r < 0 := by
  have hu0_gt : u₀ < u 0 :=
    lt_of_lt_of_le (u0_lt_energyZero hf₁) (energyZero_le_eval_zero hN hϕ hf₁ hlam hu)
  let S₀ : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ u ⁻¹' {u₀}
  have hS₀_closed : IsClosed S₀ :=
    hu.toODESol.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hS₀_compact : IsCompact S₀ := isCompact_Icc.of_isClosed_subset hS₀_closed fun _ ht ↦ ht.1
  have hS₀_ne : S₀.Nonempty := by
    have hmem : u₀ ∈ Set.Icc (u 1) (u 0) := by
      rw [hu.toODESol.eval_one]
      exact ⟨hf₁.u₀_pos.le, hu0_gt.le⟩
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' zero_le_one hu.toODESol.continuousOn hmem
    exact ⟨t, ht_mem, ht_eq⟩
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hS₀_compact.exists_isMinOn hS₀_ne continuousOn_id
  have ht₀_eq : u t₀ = u₀ := ht₀_mem.2
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ ?_
    rw [← h0] at ht₀_eq
    linarith
  have ht₀_lt1 : t₀ < 1 := by
    refine lt_of_le_of_ne ht₀_mem.1.2 fun h1 ↦ ?_
    rw [h1, hu.toODESol.eval_one] at ht₀_eq
    linarith [hf₁.u₀_pos]
  have hu_gt_u0 : ∀ s ∈ Set.Ico (0 : ℝ) t₀, u₀ < u s := by
    intro s hs
    by_contra hle
    have hmem : u₀ ∈ Set.Icc (u s) (u 0) := ⟨le_of_not_gt hle, hu0_gt.le⟩
    have hcont_s : ContinuousOn u (Set.Icc 0 s) :=
      hu.toODESol.continuousOn.mono (Set.Icc_subset_Icc_right (le_trans hs.2.le ht₀_mem.1.2))
    obtain ⟨t', ht'_mem, ht'_eq⟩ := intermediate_value_Icc' hs.1 hcont_s hmem
    have ht'_S₀ : t' ∈ S₀ :=
      ⟨⟨ht'_mem.1, le_trans ht'_mem.2 (le_trans hs.2.le ht₀_mem.1.2)⟩, ht'_eq⟩
    have ht₀_le : t₀ ≤ t' := ht₀_min ht'_S₀
    linarith [ht'_mem.2, hs.2]
  have hneg_Ioc : ∀ t ∈ Set.Ioc (0 : ℝ) t₀, deriv u t < 0 := by
    intro t ht
    have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_lt ht.2 ht₀_lt1⟩
    rw [hu.deriv_eq_neg_phiProdInv_integral hN hϕ hf₁.continuousOn ht_oo, neg_lt_zero,
      phiProdInv_pos_iff hϕ]
    have hpow_pos : 0 < (t ^ (N - 1))⁻¹ := inv_pos.mpr (pow_pos ht.1 _)
    refine mul_pos hpow_pos ?_
    have hcont_int : ContinuousOn (fun s : ℝ ↦ lam * s ^ (N - 1) * f (u s)) (Set.Icc 0 t) :=
      (continuous_const.mul (continuous_pow (N - 1))).continuousOn.mul
        ((hf₁.continuousOn.comp hu.toODESol.continuousOn
          (fun _ hs ↦ hu.nonneg_of_mem_Icc hs)).mono
            (Set.Icc_subset_Icc_right ht_oo.2.le))
    have hnn_int : ∀ s ∈ Set.Ioc (0 : ℝ) t, 0 ≤ lam * s ^ (N - 1) * f (u s) := by
      intro s hs
      have hus_ge : u₀ ≤ u s := by
        rcases eq_or_lt_of_le (le_trans hs.2 ht.2) with h_eq | h_lt
        · rw [h_eq, ht₀_eq]
        · exact (hu_gt_u0 s ⟨hs.1.le, h_lt⟩).le
      have hus_nn : 0 ≤ u s := le_trans hf₁.u₀_pos.le hus_ge
      have hfs_nn : 0 ≤ f (u s) := by
        rw [← hf₁.eq_zero_u₀]
        exact hf₁.monotoneOn hf₁.u₀_pos.le hus_nn hus_ge
      exact mul_nonneg (mul_nonneg hlam.le (pow_nonneg hs.1.le _)) hfs_nn
    have hmid : t / 2 ∈ Set.Icc (0 : ℝ) t := ⟨by linarith [ht.1], by linarith [ht.1]⟩
    have hmid_lt : t / 2 < t₀ := lt_of_lt_of_le (by linarith [ht.1]) ht.2
    have hfmid_pos : 0 < f (u (t / 2)) :=
      hf₁.pos_of_lt (hu_gt_u0 (t / 2) ⟨by linarith [ht.1], hmid_lt⟩)
    exact intervalIntegral.integral_pos ht.1 hcont_int hnn_int
      ⟨t / 2, hmid, mul_pos (mul_pos hlam (pow_pos (by linarith [ht.1]) _)) hfmid_pos⟩
  rcases le_or_gt r t₀ with hr_le | ht₀_lt
  · exact hneg_Ioc r ⟨hr.1, hr_le⟩
  · by_contra hge
    have hdr_nn : 0 ≤ deriv u r := le_of_not_gt hge
    let S₁ : Set ℝ := Set.Icc t₀ r ∩ derivWithin u (Set.Icc 0 1) ⁻¹' Set.Ici 0
    have hS₁_closed : IsClosed S₁ :=
      (hu.toODESol.continuousOn_derivWithin.mono
        (Set.Icc_subset_Icc ht₀_mem.1.1 hr.2.le)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have hS₁_compact : IsCompact S₁ := isCompact_Icc.of_isClosed_subset hS₁_closed fun _ ht ↦ ht.1
    have hS₁_ne : S₁.Nonempty := by
      refine ⟨r, ⟨ht₀_lt.le, le_rfl⟩, ?_⟩
      rw [Set.mem_preimage, Set.mem_Ici, hu.toODESol.derivWithin_eq_deriv_of_mem_Ioo hr]
      exact hdr_nn
    obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := hS₁_compact.exists_isMinOn hS₁_ne continuousOn_id
    have ht₁_gt : t₀ < t₁ := by
      refine lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ ?_
      have hneg0 := hneg_Ioc t₀ ⟨ht₀_pos, le_rfl⟩
      rw [← hu.toODESol.derivWithin_eq_deriv_of_mem_Ioo ⟨ht₀_pos, ht₀_lt1⟩, h0] at hneg0
      exact absurd ht₁_mem.2 (not_le.mpr hneg0)
    have ht₁_lt1 : t₁ < 1 := lt_of_le_of_lt ht₁_mem.1.2 hr.2
    have ht₁_oo : t₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans ht₀_pos ht₁_gt, ht₁_lt1⟩
    have hdu_lt_on : ∀ s ∈ Set.Ico t₀ t₁, derivWithin u (Set.Icc 0 1) s < 0 := by
      intro s hs
      by_contra hs_nn
      have hs_S₁ : s ∈ S₁ := ⟨⟨hs.1, le_trans hs.2.le ht₁_mem.1.2⟩, le_of_not_gt hs_nn⟩
      have ht₁_le : t₁ ≤ s := ht₁_min hs_S₁
      linarith [hs.2]
    have hdu_le_t₁ : derivWithin u (Set.Icc 0 1) t₁ ≤ 0 := by
      have hcont_du := hu.toODESol.continuousOn_derivWithin t₁ (Set.Ioo_subset_Icc_self ht₁_oo)
      have hsub : Set.Ico t₀ t₁ ⊆ Set.Icc 0 1 :=
        fun s hs ↦ ⟨le_trans ht₀_mem.1.1 hs.1, (lt_trans hs.2 ht₁_lt1).le⟩
      have hne : (𝓝[Set.Ico t₀ t₁] t₁).NeBot := by
        rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ico ht₁_gt.ne]
        exact Set.right_mem_Icc.mpr ht₁_gt.le
      have htend := hcont_du.tendsto.mono_left (nhdsWithin_mono t₁ hsub)
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with s hs using (hdu_lt_on s hs).le
    have hdu_eq0 : derivWithin u (Set.Icc 0 1) t₁ = 0 := le_antisymm hdu_le_t₁ ht₁_mem.2
    have hu_anti_t₁ : AntitoneOn u (Set.Icc t₀ t₁) := by
      have hsub_icc : Set.Icc t₀ t₁ ⊆ Set.Icc 0 1 :=
        Set.Icc_subset_Icc ht₀_mem.1.1 ht₁_lt1.le
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁)
        (hu.toODESol.continuousOn.mono hsub_icc) (f' := deriv u) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        have hs_oo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans ht₀_pos hs.1, lt_trans hs.2 ht₁_lt1⟩
        exact (hu.toODESol.hasDerivAt_of_mem_Ioo hs_oo).hasDerivWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs_oo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans ht₀_pos hs.1, lt_trans hs.2 ht₁_lt1⟩
        rw [← hu.toODESol.derivWithin_eq_deriv_of_mem_Ioo hs_oo]
        exact (hdu_lt_on s ⟨hs.1.le, hs.2⟩).le
    have hut₁_le : u t₁ ≤ u₀ := by
      rw [← ht₀_eq]
      exact hu_anti_t₁ (Set.left_mem_Icc.mpr ht₁_gt.le) (Set.right_mem_Icc.mpr ht₁_gt.le)
        ht₁_gt.le
    have hut₁_pos : 0 < u t₁ := hu.pos_of_mem_Ico ⟨ht₁_oo.1.le, ht₁_lt1⟩
    have hFt₁_neg : reactionPrimitive f (u t₁) < 0 :=
      reactionPrimitive_neg_of_mem_Ioo hf₁ ⟨hut₁_pos, lt_of_le_of_lt hut₁_le (u0_lt_energyZero hf₁)⟩
    have hEt₁_neg : radialEnergy ϕ f lam u t₁ < 0 := by
      rw [radialEnergy_def, hdu_eq0, phiProd_zero, zero_mul, phiPrimitive_zero, add_zero, sub_zero]
      exact mul_neg_of_pos_of_neg hlam hFt₁_neg
    have hEt₁_nonneg : 0 ≤ radialEnergy ϕ f lam u t₁ :=
      radialEnergy_nonneg hN hϕ hf₁.continuousOn hu.toODESol
        (fun _ hs ↦ hu.nonneg_of_mem_Icc hs) (Set.Ioo_subset_Icc_self ht₁_oo)
    linarith

/-- Under `1 < N`, `IsPhiWeight p c₁ c₂ ϕ`, `IsSemipositoneF1 f u₀`, and
`IsSuperlinearF2 N p α f`, there exists `λ₀ > 0` such that for all `λ > λ₀`, the radial ODE
Dirichlet problem on `[0, 1]` has no positive solution. -/
theorem exists_pos_no_positiveRadialODESol
    {N : ℕ} {p c₁ c₂ α u₀ : ℝ} {ϕ f : ℝ → ℝ}
    (hN : 1 < N) (hϕ : IsPhiWeight p c₁ c₂ ϕ)
    (hf₁ : IsSemipositoneF1 f u₀) (hf₂ : IsSuperlinearF2 N p α f) :
    ∃ lam₀ > 0, ∀ lam > lam₀, ∀ u : ℝ → ℝ, ¬IsPositiveRadialODESol N ϕ f lam u := by
  obtain ⟨lam₁, hlam₁_pos, hlem2⟩ := exists_pos_exists_mem_Ioc_eq_midpoint hN hϕ hf₁ hf₂
  obtain ⟨lam₂, hlam₂_pos, hlem3⟩ := exists_pos_exists_mem_Ico_eq_div hN hϕ hf₁
  let a : ℝ := u₀ / 3
  let b : ℝ := (u₀ + energyZero f) / 2
  have ha_pos : 0 < a := by
    dsimp only [a]
    linarith [hf₁.u₀_pos]
  have hab : a ≤ b := by
    dsimp only [a, b]
    linarith [u0_lt_energyZero hf₁, hf₁.u₀_pos]
  have hb_lt : b < energyZero f := by
    dsimp only [b]
    linarith [u0_lt_energyZero hf₁]
  have hcont_F : ContinuousOn (reactionPrimitive f) (Set.Icc a b) :=
    (continuousOn_reactionPrimitive hf₁.continuousOn).mono
      (fun _ hs ↦ le_trans ha_pos.le hs.1)
  obtain ⟨uMax, huMax_mem, huMax_isMax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hcont_F
  let M : ℝ := reactionPrimitive f uMax
  have hM_neg : M < 0 :=
    reactionPrimitive_neg_of_mem_Ioo hf₁
      ⟨lt_of_lt_of_le ha_pos huMax_mem.1, lt_of_le_of_lt huMax_mem.2 hb_lt⟩
  let lam₀ : ℝ := max (max lam₁ lam₂) ((c₁ * (6 * energyZero f) ^ p) / (-M) + 1)
  have hlam₀_pos : 0 < lam₀ :=
    lt_of_lt_of_le hlam₁_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨lam₀, hlam₀_pos, fun lam hlam u hu ↦ ?_⟩
  have hlam1 : lam₁ < lam :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hlam
  have hlam2 : lam₂ < lam :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlam
  have hlam_pos : 0 < lam := lt_trans hlam₁_pos hlam1
  obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := hlem2 lam hlam1 u hu
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := hlem3 lam hlam2 u hu 3 (by norm_num)
  have hr₁₂ : r₁ < r₂ := by linarith [hr₁_mem.2, hr₂_mem.1]
  have hgap : (1 / 4 : ℝ) ≤ r₂ - r₁ := by linarith [hr₁_mem.2, hr₂_mem.1]
  have hsub_icc : Set.Icc r₁ r₂ ⊆ Set.Icc 0 1 :=
    Set.Icc_subset_Icc hr₁_mem.1.le hr₂_mem.2.le
  have hderiv_r12 : ∀ r ∈ Set.Ioo r₁ r₂, HasDerivAt u (deriv u r) r := fun r hr ↦
    hu.toODESol.hasDerivAt_of_mem_Ioo ⟨lt_trans hr₁_mem.1 hr.1, lt_trans hr.2 hr₂_mem.2⟩
  obtain ⟨r₃, hr₃_mem, hr₃_slope⟩ :=
    exists_hasDerivAt_eq_slope u (deriv u) hr₁₂ (hu.toODESol.continuousOn.mono hsub_icc) hderiv_r12
  have hr₃_oo : r₃ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_trans hr₁_mem.1 hr₃_mem.1, lt_trans hr₃_mem.2 hr₂_mem.2⟩
  have hr₃_icc : r₃ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr₃_oo
  have hu_anti : AntitoneOn u (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hu.toODESol.continuousOn
      (f' := deriv u) ?_ ?_
    · intro r hr
      rw [interior_Icc] at hr
      exact (hu.toODESol.hasDerivAt_of_mem_Ioo hr).hasDerivWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      exact (hu.deriv_neg_of_mem_Ioo hN hϕ hf₁ hlam_pos hr).le
  have hur₃_mem : u r₃ ∈ Set.Icc a b := by
    have hlow : a ≤ u r₃ := by
      dsimp only [a]
      rw [← hr₂_eq]
      exact hu_anti hr₃_icc (Set.Ioo_subset_Icc_self ⟨lt_of_lt_of_le (by norm_num) hr₂_mem.1,
        hr₂_mem.2⟩) hr₃_mem.2.le
    have hupp : u r₃ ≤ b := by
      dsimp only [b]
      rw [← hr₁_eq]
      exact hu_anti (Set.Ioc_subset_Icc_self ⟨hr₁_mem.1, le_trans hr₁_mem.2 (by norm_num)⟩)
        hr₃_icc hr₃_mem.1.le
    exact ⟨hlow, hupp⟩
  have hF_le_M : reactionPrimitive f (u r₃) ≤ M := huMax_isMax hur₃_mem
  have hderiv_bound : |deriv u r₃| ≤ 6 * energyZero f := by
    have hdiff_abs : |u r₂ - u r₁| ≤ (3 / 2 : ℝ) * energyZero f := by
      rw [hr₂_eq, hr₁_eq]
      have hu0U0 : u₀ < energyZero f := u0_lt_energyZero hf₁
      have hu0_pos : 0 < u₀ := hf₁.u₀_pos
      have hneg : u₀ / 3 - (u₀ + energyZero f) / 2 < 0 := by linarith
      rw [abs_of_neg hneg]
      linarith
    rw [hr₃_slope, abs_div, abs_of_pos (sub_pos.mpr hr₁₂)]
    calc |u r₂ - u r₁| / (r₂ - r₁)
        ≤ ((3 / 2 : ℝ) * energyZero f) / (1 / 4 : ℝ) :=
          div_le_div₀ (mul_nonneg (by norm_num) (energyZero_pos hf₁).le)
            hdiff_abs (by norm_num) hgap
      _ = 6 * energyZero f := by ring
  have hkin_bound : phiProd ϕ (deriv u r₃) * deriv u r₃ ≤ c₁ * (6 * energyZero f) ^ p := by
    have hquad_abs : phiProd ϕ (deriv u r₃) * deriv u r₃ =
        phiProd ϕ |deriv u r₃| * |deriv u r₃| := by
      rcases le_total 0 (deriv u r₃) with hpos | hneg
      · rw [abs_of_nonneg hpos]
      · rw [abs_of_nonpos hneg, phiProd_neg hϕ]; ring
    have hp_pos : 0 < p := lt_trans zero_lt_one hϕ.one_lt_p
    have hpow_le : |deriv u r₃| ^ p ≤ (6 * energyZero f) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) hderiv_bound hp_pos.le
    have hupper := hϕ.upper_bound (abs_nonneg (deriv u r₃))
    calc phiProd ϕ (deriv u r₃) * deriv u r₃
        = phiProd ϕ |deriv u r₃| * |deriv u r₃| := hquad_abs
      _ ≤ (c₁ * |deriv u r₃| ^ (p - 1)) * |deriv u r₃| :=
          mul_le_mul_of_nonneg_right hupper (abs_nonneg _)
      _ = c₁ * (|deriv u r₃| ^ (p - 1) * |deriv u r₃| ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = c₁ * |deriv u r₃| ^ p := by
          rcases eq_or_ne |deriv u r₃| 0 with h0 | hne
          · simp [h0, Real.zero_rpow hp_pos.ne', Real.zero_rpow (sub_pos.mpr hϕ.one_lt_p).ne']
          · rw [← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) hne.symm), sub_add_cancel]
      _ ≤ c₁ * (6 * energyZero f) ^ p := mul_le_mul_of_nonneg_left hpow_le hϕ.c₁_pos.le
  have hE_neg : radialEnergy ϕ f lam u r₃ < 0 := by
    rw [radialEnergy_eq_of_mem_Ioo hu.toODESol hr₃_oo]
    have hΦ_nn : 0 ≤ phiPrimitive ϕ (deriv u r₃) := phiPrimitive_nonneg hϕ _
    have hF_mul : lam * reactionPrimitive f (u r₃) ≤ lam * M :=
      mul_le_mul_of_nonneg_left hF_le_M hlam_pos.le
    have hlam_bound : (c₁ * (6 * energyZero f) ^ p) / (-M) + 1 < lam :=
      lt_of_le_of_lt (le_max_right _ _) hlam
    have hM_pos : 0 < -M := neg_pos.mpr hM_neg
    have hmul_neg := mul_lt_mul_of_pos_right hlam_bound hM_pos
    rw [add_mul, div_mul_cancel₀ _ hM_pos.ne'] at hmul_neg
    linarith
  have hE_nn : 0 ≤ radialEnergy ϕ f lam u r₃ :=
    radialEnergy_nonneg hN hϕ hf₁.continuousOn hu.toODESol
      (fun _ hs ↦ hu.nonneg_of_mem_Icc hs) hr₃_icc
  linarith

/-- Under `1 < N`, `IsPhiWeight p c₁ c₂ ϕ`, `IsSemipositoneF1 f u₀`, and
`IsSuperlinearF2 N p α f`, there exists `λ₀ > 0` such that for all `λ > λ₀`, the Dirichlet
problem `-\Delta_\phi U = \lambda f(U)` on the unit ball in `EuclideanSpace ℝ (Fin N)` has no
positive radially symmetric solution. -/
theorem exists_pos_no_positiveRadialPDESol
    {N : ℕ} {p c₁ c₂ α u₀ : ℝ} {ϕ f : ℝ → ℝ}
    (hN : 1 < N) (hϕ : IsPhiWeight p c₁ c₂ ϕ)
    (hf₁ : IsSemipositoneF1 f u₀) (hf₂ : IsSuperlinearF2 N p α f) :
    ∃ lam₀ > 0, ∀ lam > lam₀, ∀ U : EuclideanSpace ℝ (Fin N) → ℝ,
      ¬IsPositiveRadialPDESol N ϕ f lam U := by
  obtain ⟨lam₀, hlam₀_pos, hode_no⟩ := exists_pos_no_positiveRadialODESol hN hϕ hf₁ hf₂
  exact ⟨lam₀, hlam₀_pos, fun lam hlam U hU ↦
    hode_no lam hlam (fun r ↦ U (r • unitVec N hN)) (hU.toODE hN hϕ hf₁.continuousOn)⟩

end Papers.arxiv_2508_05930.PhiLaplace
