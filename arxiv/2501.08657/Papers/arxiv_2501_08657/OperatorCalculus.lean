module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08657.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrability, Global Comparison, and Calculus for Fractional Truncated Laplacians

Establishes the analytic operator calculus on `MemGrowthSpaceOn s Ω`: second-difference bounds for
$C^2$ functions, Lebesgue integrability of `secondDiffIntegrand`, uniform directional bounds and
continuity on $\mathbb{S}^{N-1}$, the global comparison property (`\eqref{well}`), scaling,
translation, subadditivity of $\mathcal{I}^+_k$, superadditivity of $\mathcal{I}^-_k$, attainment
of extrema over `TauCeti.finiteOrthonormalFrame`, and the classical-to-viscosity criterion.

## Main declarations

* `Papers.«arxiv-2501.08657».hasQuadDiffAt_of_contDiffAt`: $C^2$ quadratic second-difference bound.
* `Papers.«arxiv-2501.08657».integrableOn_secondDiffIntegrand`: integrability of the directional
  kernel on $(0, \infty)$.
* `Papers.«arxiv-2501.08657».truncFracOp_mono_at`: monotonicity / global comparison for
  $\mathcal{I}^\pm_k$.
* `Papers.«arxiv-2501.08657».truncFracOp_translate`,
  `Papers.«arxiv-2501.08657».truncFracOp_rescale`: translation and scaling invariance.
* `Papers.«arxiv-2501.08657».truncFracOpMax_add_le`,
  `Papers.«arxiv-2501.08657».le_truncFracOpMin_add`: subadditivity/superadditivity.
* `Papers.«arxiv-2501.08657».exists_frame_eq_truncFracOpMin`,
  `Papers.«arxiv-2501.08657».isViscositySupersol_of_classical`: frame attainment and classical
  criterion.

## Source correspondence

Corresponds to `arXiv:2501.08657` (`main.tex`): Section 1 (`\eqref{well}`), Remark `\ref{RemarkS}`,
and Section 2 scaling/translation/extremal frame calculus.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Second-difference bounds and integrability -/

section Integrability

theorem hasQuadDiffAt_of_contDiffAt {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 2 u x) :
    ∃ r M, HasQuadDiffAt u x r M := by
  obtain ⟨U, hUx, hUcd⟩ := hu.contDiffOn le_rfl (by simp)
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.1 hUx
  have hB : ContDiffOn ℝ 2 u (Metric.ball x R) := hUcd.mono hRU
  have hcb_sub : Metric.closedBall x (R / 2) ⊆ Metric.ball x R :=
    Metric.closedBall_subset_ball (by linarith)
  have hu_c2 : ∀ y ∈ Metric.ball x R, ContDiffAt ℝ 2 u y :=
    fun y hy ↦ (hB y hy).contDiffAt (isOpen_ball.mem_nhds hy)
  have hfd_c1 : ∀ y ∈ Metric.ball x R, ContDiffAt ℝ 1 (fderiv ℝ u) y :=
    fun y hy ↦ (hu_c2 y hy).fderiv_right_succ
  have hcont2 : ContinuousOn (fun y ↦ ‖fderiv ℝ (fderiv ℝ u) y‖) (Metric.closedBall x (R / 2)) :=
    fun y hy ↦
      (((hfd_c1 y (hcb_sub hy)).fderiv_right (m := 0)
        (by norm_num)).continuousAt.norm).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x (R / 2)).exists_bound_of_continuousOn hcont2
  set M := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bd : ∀ y ∈ Metric.closedBall x (R / 2), ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M := fun y hy ↦ by
    have hy' : ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M₀ := by simpa using hM₀ y hy
    exact hy'.trans (le_max_left _ _)
  have hfd_diff : ∀ y ∈ Metric.closedBall x (R / 2), DifferentiableAt ℝ (fderiv ℝ u) y :=
    fun y hy ↦ (hfd_c1 y (hcb_sub hy)).differentiableAt one_ne_zero
  have hu_diff : ∀ y ∈ Metric.ball x R, DifferentiableAt ℝ u y :=
    fun y hy ↦ (hu_c2 y hy).differentiableAt (by norm_num)
  refine ⟨R / 2, 2 * M, half_pos hR, by positivity, fun h hh ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ u (x + t • h) + u (x - t • h) - 2 * u x
  let g' : ℝ → ℝ := fun t ↦ (fderiv ℝ u (x + t • h) - fderiv ℝ u (x - t • h)) h
  have hball_pt : ∀ t ∈ Icc (0 : ℝ) 1,
      x + t • h ∈ Metric.closedBall x (R / 2) ∧ x - t • h ∈ Metric.closedBall x (R / 2) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans hh.le
    · rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans hh.le
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hp := hball_pt t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h2 : HasDerivAt (fun s : ℝ ↦ x - s • h) (-h) t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_sub x
    have hu1 : HasDerivAt (fun s : ℝ ↦ u (x + s • h)) (fderiv ℝ u (x + t • h) h) t :=
      (hu_diff _ (hcb_sub hp.1)).hasFDerivAt.comp_hasDerivAt t h1
    have hu2 : HasDerivAt (fun s : ℝ ↦ u (x - s • h)) (-(fderiv ℝ u (x - t • h) h)) t := by
      simpa [Function.comp_def] using
        (hu_diff _ (hcb_sub hp.2)).hasFDerivAt.comp_hasDerivAt t h2
    simpa [g, g', sub_eq_add_neg] using (hu1.add hu2).sub_const (2 * u x)
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * M * ‖h‖ ^ 2 := fun t ht ↦ by
    have hp := hball_pt t ht
    have hmv := (convex_closedBall x (R / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ hfd_diff y hy) hM_bd hp.2 hp.1
    have hdist : ‖(x + t • h) - (x - t • h)‖ ≤ 2 * ‖h‖ := by
      have heq : (x + t • h) - (x - t • h) = (2 * t) • h := by
        calc (x + t • h) - (x - t • h) = t • h + t • h := by abel
          _ = (2 * t) • h := by rw [← add_smul]; ring_nf
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
      nlinarith [ht.2, norm_nonneg h]
    calc ‖g' t‖ ≤ ‖fderiv ℝ u (x + t • h) - fderiv ℝ u (x - t • h)‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ h
      _ ≤ (M * ‖(x + t • h) - (x - t • h)‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hmv (norm_nonneg h)
      _ ≤ (M * (2 * ‖h‖)) * ‖h‖ := by gcongr
      _ = 2 * M * ‖h‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hdiff t ht).hasDerivWithinAt) hbd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]; ring
  have hg1 : g 1 = u (x + h) + u (x - h) - 2 * u x := by simp [g]
  rw [hg1, hg0, sub_zero, Real.norm_eq_abs] at hmvt
  simpa using hmvt

/-- Uniform integrable radial majorant for `secondDiffIntegrand` on `(0, ∞)`. -/
private theorem integrableOn_radial_majorant {s r M α C xnorm : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hr : 0 < r)
    (hα₀ : 0 ≤ α) (hα₂ : α < 2 * s) (hC : 0 < C) (hx : 0 ≤ xnorm) :
    IntegrableOn (fun τ : ℝ ↦
      if τ < r then M * τ ^ (1 - 2 * s)
      else (2 * C * (1 + xnorm + τ) ^ α + 2 * (C * (1 + xnorm) ^ α)) / τ ^ (1 + 2 * s))
      (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun τ : ℝ ↦ M * τ ^ (1 - 2 * s)) (Set.Ioc 0 r) := by
    have hpow : IntegrableOn (fun τ : ℝ ↦ τ ^ (1 - 2 * s)) (Set.Ioc 0 r) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) (by linarith)).1
    exact hpow.const_mul M
  have h1' : IntegrableOn (fun τ : ℝ ↦ M * τ ^ (1 - 2 * s)) (Set.Ioo 0 r) :=
    h1.mono_set Ioo_subset_Ioc_self
  have h2a : IntegrableOn (fun τ : ℝ ↦ (2 * C * (1 + xnorm + 1) ^ α) * τ ^ (α - (1 + 2 * s)))
      (Set.Ici r) :=
    ((integrableOn_Ioi_rpow_of_lt (a := α - (1 + 2 * s)) (by linarith) hr).congr_set_ae
      Ioi_ae_eq_Ici.symm).const_mul _
  have h2b : IntegrableOn (fun τ : ℝ ↦ (2 * (C * (1 + xnorm) ^ α)) * τ ^ (-(1 + 2 * s)))
      (Set.Ici r) :=
    ((integrableOn_Ioi_rpow_of_lt (a := -(1 + 2 * s)) (by linarith) hr).congr_set_ae
      Ioi_ae_eq_Ici.symm).const_mul _
  have hr1 : IntegrableOn (fun τ : ℝ ↦
      (2 * C * (1 + xnorm + τ) ^ α + 2 * (C * (1 + xnorm) ^ α)) / τ ^ (1 + 2 * s))
      (Set.Ici (max r 1)) := by
    have hsplit : IntegrableOn (fun τ : ℝ ↦
        (2 * C * (1 + xnorm + 1) ^ α) * τ ^ (α - (1 + 2 * s)) +
        (2 * (C * (1 + xnorm) ^ α)) * τ ^ (-(1 + 2 * s))) (Set.Ici (max r 1)) :=
      (h2a.mono_set (Set.Ici_subset_Ici.mpr (le_max_left r 1))).add
        (h2b.mono_set (Set.Ici_subset_Ici.mpr (le_max_left r 1)))
    refine hsplit.mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact ((((measurable_const.add measurable_id).pow_const _).const_mul _).add
        measurable_const).div (measurable_id.pow_const _)
    · refine ae_restrict_of_forall_mem measurableSet_Ici fun τ hτ ↦ ?_
      have hτ1 : 1 ≤ τ := (le_max_right r 1).trans hτ
      have hτ0 : 0 < τ := lt_of_lt_of_le zero_lt_one hτ1
      have htri : 1 + xnorm + τ ≤ (1 + xnorm + 1) * τ := by nlinarith
      have hpow : (1 + xnorm + τ) ^ α ≤ (1 + xnorm + 1) ^ α * τ ^ α := by
        rw [← Real.mul_rpow (by linarith) hτ0.le]
        exact Real.rpow_le_rpow (by linarith) htri hα₀
      have hnum_nn : 0 ≤ 2 * C * (1 + xnorm + τ) ^ α + 2 * (C * (1 + xnorm) ^ α) := by positivity
      rw [Real.norm_of_nonneg (div_nonneg hnum_nn (Real.rpow_nonneg hτ0.le _)), div_eq_mul_inv,
        ← Real.rpow_neg hτ0.le]
      calc (2 * C * (1 + xnorm + τ) ^ α + 2 * (C * (1 + xnorm) ^ α)) * τ ^ (-(1 + 2 * s))
          ≤ (2 * C * ((1 + xnorm + 1) ^ α * τ ^ α) + 2 * (C * (1 + xnorm) ^ α)) *
              τ ^ (-(1 + 2 * s)) := by gcongr
        _ = (2 * C * (1 + xnorm + 1) ^ α) * (τ ^ α * τ ^ (-(1 + 2 * s))) +
              (2 * (C * (1 + xnorm) ^ α)) * τ ^ (-(1 + 2 * s)) := by ring
        _ = (2 * C * (1 + xnorm + 1) ^ α) * τ ^ (α - (1 + 2 * s)) +
              (2 * (C * (1 + xnorm) ^ α)) * τ ^ (-(1 + 2 * s)) := by
            rw [← Real.rpow_add hτ0, sub_eq_add_neg]
  have hmid : IntegrableOn (fun τ : ℝ ↦
      (2 * C * (1 + xnorm + τ) ^ α + 2 * (C * (1 + xnorm) ^ α)) / τ ^ (1 + 2 * s))
      (Set.Icc r (max r 1)) := by
    refine ContinuousOn.integrableOn_Icc ?_
    refine ContinuousOn.div ?_ ?_ fun τ hτ ↦
      (Real.rpow_pos_of_pos (lt_of_lt_of_le hr hτ.1) _).ne'
    · exact ((continuous_const.add continuous_id).rpow_const (fun _ ↦ Or.inr hα₀) |>.const_mul
        (2 * C)).add continuous_const |>.continuousOn
    · exact continuousOn_id.rpow_const fun τ hτ ↦ Or.inl (lt_of_lt_of_le hr hτ.1).ne'
  have htail : IntegrableOn (fun τ : ℝ ↦
      (2 * C * (1 + xnorm + τ) ^ α + 2 * (C * (1 + xnorm) ^ α)) / τ ^ (1 + 2 * s))
      (Set.Ici r) := by
    have hunion : Set.Ici r = Set.Icc r (max r 1) ∪ Set.Ici (max r 1) := by
      ext τ; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
      constructor
      · intro hτ
        rcases le_or_gt τ (max r 1) with h | h <;> [exact Or.inl ⟨hτ, h⟩; exact Or.inr h.le]
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · exact (le_max_left r 1).trans h2
    rw [hunion]
    exact hmid.union hr1
  have hIoi : Set.Ioi (0 : ℝ) = Set.Ioo 0 r ∪ Set.Ici r := by
    ext τ; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    constructor
    · intro hτ; rcases lt_or_ge τ r with h | h <;> [exact Or.inl ⟨hτ, h⟩; exact Or.inr h]
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact lt_of_lt_of_le hr h2
  rw [hIoi]
  refine IntegrableOn.union ?_ ?_
  · exact h1'.congr_fun (fun τ hτ ↦ by simp [hτ.2]) measurableSet_Ioo
  · exact htail.congr_fun (fun τ hτ ↦ by simp [not_lt_of_ge hτ]) measurableSet_Ici

private lemma norm_secondDiffIntegrand_le {N : ℕ} {s r M α C : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x ξ : EuclideanSpace ℝ (Fin N)}
    (hξ : ‖ξ‖ = 1)
    (hquad : ∀ h : EuclideanSpace ℝ (Fin N), ‖h‖ < r →
      |u (x + h) + u (x - h) - 2 * u x| ≤ M * ‖h‖ ^ 2)
    (hα₀ : 0 ≤ α) (hC : 0 < C) (hbd : ∀ y, |u y| ≤ C * (1 + ‖y‖) ^ α)
    {τ : ℝ} (hτ : 0 < τ) :
    ‖secondDiffIntegrand s ξ u x τ‖ ≤
      if τ < r then M * τ ^ (1 - 2 * s)
      else (2 * C * (1 + ‖x‖ + τ) ^ α + 2 * (C * (1 + ‖x‖) ^ α)) / τ ^ (1 + 2 * s) := by
  rw [Real.norm_eq_abs, secondDiffIntegrand_def, abs_div,
    abs_of_pos (Real.rpow_pos_of_pos hτ _)]
  split_ifs with hτr
  · have hnorm : ‖τ • ξ‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg hτ.le, hξ, mul_one]; exact hτr
    have hqτ := hquad (τ • ξ) hnorm
    rw [norm_smul, Real.norm_of_nonneg hτ.le, hξ, mul_one] at hqτ
    have hτ_pow : 0 ≤ τ ^ (1 + 2 * s) := Real.rpow_nonneg hτ.le _
    calc |u (x + τ • ξ) + u (x - τ • ξ) - 2 * u x| / τ ^ (1 + 2 * s)
        ≤ (M * τ ^ 2) / τ ^ (1 + 2 * s) := div_le_div_of_nonneg_right hqτ hτ_pow
      _ = M * τ ^ (1 - 2 * s) := by
          rw [mul_div_assoc, ← Real.rpow_natCast τ 2, ← Real.rpow_sub hτ]
          congr 2; ring
  · have hp : |u (x + τ • ξ)| ≤ C * (1 + ‖x‖ + τ) ^ α := by
      have htri : 1 + ‖x + τ • ξ‖ ≤ 1 + ‖x‖ + τ := by
        have := norm_add_le x (τ • ξ)
        rw [norm_smul, Real.norm_of_nonneg hτ.le, hξ, mul_one] at this; linarith
      exact (hbd _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) htri hα₀) hC.le)
    have hm : |u (x - τ • ξ)| ≤ C * (1 + ‖x‖ + τ) ^ α := by
      have htri : 1 + ‖x - τ • ξ‖ ≤ 1 + ‖x‖ + τ := by
        have := norm_sub_le x (τ • ξ)
        rw [norm_smul, Real.norm_of_nonneg hτ.le, hξ, mul_one] at this; linarith
      exact (hbd _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) htri hα₀) hC.le)
    have h0 : |2 * u x| ≤ 2 * (C * (1 + ‖x‖) ^ α) := by
      rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (hbd x) zero_le_two
    have hnum : |u (x + τ • ξ) + u (x - τ • ξ) - 2 * u x| ≤
        2 * C * (1 + ‖x‖ + τ) ^ α + 2 * (C * (1 + ‖x‖) ^ α) := by
      calc |u (x + τ • ξ) + u (x - τ • ξ) - 2 * u x|
          ≤ |u (x + τ • ξ) + u (x - τ • ξ)| + |2 * u x| := abs_sub _ _
        _ ≤ |u (x + τ • ξ)| + |u (x - τ • ξ)| + |2 * u x| := by gcongr; exact abs_add_le _ _
        _ ≤ 2 * C * (1 + ‖x‖ + τ) ^ α + 2 * (C * (1 + ‖x‖) ^ α) := by linarith
    exact div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hτ.le _)

theorem integrableOn_secondDiffIntegrand {N : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemGrowthSpaceOn s Ω u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {r M : ℝ} (hq : HasQuadDiffAt u x r M)
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ‖ξ‖ = 1) :
    IntegrableOn (secondDiffIntegrand s ξ u x) (Set.Ioi 0) := by
  have hr := hq.1
  have hquad := hq.2.2
  rcases hu.2 with ⟨α, hα, C, hC, hbd⟩
  have hmaj := integrableOn_radial_majorant (M := M) hs₀ hs₁ hr hα.1 hα.2 hC (norm_nonneg x)
  refine hmaj.mono' ?_ ?_
  · have hm : Measurable (fun τ : ℝ ↦ u (x + τ • ξ)) := hu.1 x hx ξ hξ
    have hm_neg : Measurable (fun τ : ℝ ↦ u (x - τ • ξ)) := by
      have : (fun τ : ℝ ↦ u (x - τ • ξ)) = fun τ : ℝ ↦ u (x + (-τ) • ξ) := by
        ext τ; simp [sub_eq_add_neg, neg_smul]
      rw [this]
      exact hm.comp measurable_neg
    exact ((hm.add hm_neg).sub measurable_const |>.div
      (measurable_id.pow_const _)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
    exact norm_secondDiffIntegrand_le hξ hquad hα.1 hC hbd hτ

end Integrability

/-! ### Algebraic properties, comparison, and extremal attainment -/

section OperatorCalculus

theorem dirFracOp_neg_dir {N : ℕ} (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    dirFracOp s (-ξ) u x = dirFracOp s ξ u x := by
  simp only [dirFracOp_def, secondDiffIntegrand_def, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  rw [add_comm (u (x - τ • ξ)) (u (x + τ • ξ))]

theorem dirFracOp_const {N : ℕ} (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    dirFracOp s ξ (fun _ ↦ c) x = 0 := by
  have hzero : secondDiffIntegrand s ξ (fun _ ↦ c) x = 0 := by
    ext τ
    simp only [Pi.zero_apply, secondDiffIntegrand_def]
    rw [show c + c - 2 * c = 0 by ring, zero_div]
  simp [dirFracOp_def, hzero]

theorem dirFracOp_add_const {N : ℕ} (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (c : ℝ) :
    dirFracOp s ξ (fun y ↦ u y + c) x = dirFracOp s ξ u x := by
  simp only [dirFracOp_def, secondDiffIntegrand_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  ring

theorem dirFracOp_smul {N : ℕ} (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N)) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    dirFracOp s ξ (fun y ↦ c * u y) x = c * dirFracOp s ξ u x := by
  simp only [dirFracOp_def, secondDiffIntegrand_def]
  have heq : (fun τ : ℝ ↦ (c * u (x + τ • ξ) + c * u (x - τ • ξ) - 2 * (c * u x)) /
      τ ^ (1 + 2 * s)) = fun τ : ℝ ↦ c * ((u (x + τ • ξ) + u (x - τ • ξ) - 2 * u x) /
      τ ^ (1 + 2 * s)) := by
    ext τ; ring
  rw [heq, integral_const_mul]
  ring

theorem dirFracOp_add {N : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemGrowthSpaceOn s Ω u) (hv : MemGrowthSpaceOn s Ω v)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {r₁ M₁ r₂ M₂ : ℝ} (hqu : HasQuadDiffAt u x r₁ M₁) (hqv : HasQuadDiffAt v x r₂ M₂)
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ‖ξ‖ = 1) :
    dirFracOp s ξ (u + v) x = dirFracOp s ξ u x + dirFracOp s ξ v x := by
  have hiu := integrableOn_secondDiffIntegrand hs₀ hs₁ hu hx hqu hξ
  have hiv := integrableOn_secondDiffIntegrand hs₀ hs₁ hv hx hqv hξ
  simp only [dirFracOp_def]
  have heq : (fun τ : ℝ ↦ secondDiffIntegrand s ξ (u + v) x τ) = fun τ : ℝ ↦
      secondDiffIntegrand s ξ u x τ + secondDiffIntegrand s ξ v x τ := by
    ext τ
    simp only [secondDiffIntegrand_def, Pi.add_apply]
    ring
  rw [heq, integral_add hiu hiv, mul_add]

theorem dirFracOp_mono_at {N : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemGrowthSpaceOn s Ω u) (hv : MemGrowthSpaceOn s Ω v)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {r₁ M₁ r₂ M₂ : ℝ} (hqu : HasQuadDiffAt u x r₁ M₁) (hqv : HasQuadDiffAt v x r₂ M₂)
    (hle : ∀ y, u y ≤ v y) (heq : u x = v x)
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ‖ξ‖ = 1) :
    dirFracOp s ξ u x ≤ dirFracOp s ξ v x := by
  have hiu := integrableOn_secondDiffIntegrand hs₀ hs₁ hu hx hqu hξ
  have hiv := integrableOn_secondDiffIntegrand hs₀ hs₁ hv hx hqv hξ
  rw [dirFracOp_def, dirFracOp_def]
  refine mul_le_mul_of_nonneg_left ?_ (fracConst_pos hs₀ hs₁).le
  refine setIntegral_mono_on hiu hiv measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
  rw [secondDiffIntegrand_def, secondDiffIntegrand_def]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hτ _).le
  linarith [hle (x + τ • ξ), hle (x - τ • ξ)]

theorem dirFracOp_translate {N : ℕ} (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x v : EuclideanSpace ℝ (Fin N)) :
    dirFracOp s ξ (fun y ↦ u (y + v)) x = dirFracOp s ξ u (x + v) := by
  simp only [dirFracOp_def, secondDiffIntegrand_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  have h1 : x + τ • ξ + v = x + v + τ • ξ := add_right_comm x (τ • ξ) v
  have h2 : x - τ • ξ + v = x + v - τ • ξ := by abel
  rw [h1, h2]

theorem dirFracOp_rescale {N : ℕ} (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    {c : ℝ} (hc : 0 < c) (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    dirFracOp s ξ (fun y ↦ u (c • y)) x = c ^ (2 * s) * dirFracOp s ξ u (c • x) := by
  simp only [dirFracOp_def, secondDiffIntegrand_def]
  have hcongr : Set.EqOn
      (fun τ : ℝ ↦ (u (c • (x + τ • ξ)) + u (c • (x - τ • ξ)) - 2 * u (c • x)) /
        τ ^ (1 + 2 * s))
      (fun τ : ℝ ↦ c ^ (1 + 2 * s) *
        ((u (c • x + (c * τ) • ξ) + u (c • x - (c * τ) • ξ) - 2 * u (c • x)) /
          (c * τ) ^ (1 + 2 * s)))
      (Set.Ioi 0) := by
    intro τ (hτ : 0 < τ)
    dsimp only
    have h1 : c • (x + τ • ξ) = c • x + (c * τ) • ξ := by rw [smul_add, mul_smul]
    have h2 : c • (x - τ • ξ) = c • x - (c * τ) • ξ := by rw [smul_sub, mul_smul]
    rw [h1, h2, Real.mul_rpow hc.le hτ.le]
    have hcp : c ^ (1 + 2 * s) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    field_simp [hcp]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ (u (c • x + t • ξ) + u (c • x - t • ξ) - 2 * u (c • x)) / t ^ (1 + 2 * s))
    0 hc
  simp only [mul_zero] at hsub
  rw [hsub, smul_eq_mul]
  have hpow : c ^ (1 + 2 * s) * c⁻¹ = c ^ (2 * s) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hc]
    congr 1; ring
  calc fracConst s * (c ^ (1 + 2 * s) * (c⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          (u (c • x + t • ξ) + u (c • x - t • ξ) - 2 * u (c • x)) / t ^ (1 + 2 * s)))
      = fracConst s * ((c ^ (1 + 2 * s) * c⁻¹) *
        ∫ t in Set.Ioi (0 : ℝ),
          (u (c • x + t • ξ) + u (c • x - t • ξ) - 2 * u (c • x)) / t ^ (1 + 2 * s)) := by ring
    _ = c ^ (2 * s) * (fracConst s *
        ∫ t in Set.Ioi (0 : ℝ),
          (u (c • x + t • ξ) + u (c • x - t • ξ) - 2 * u (c • x)) / t ^ (1 + 2 * s)) := by
        rw [hpow]; ring

theorem bddBelow_range_dirFracOp {N : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemGrowthSpaceOn s Ω u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {r M : ℝ} (hq : HasQuadDiffAt u x r M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ = 1 → |dirFracOp s ξ u x| ≤ B := by
  rcases hq with ⟨hr, hM, hquad⟩
  rcases hu.2 with ⟨α, hα, C, hC, hbd⟩
  have hmaj := integrableOn_radial_majorant (M := M) hs₀ hs₁ hr hα.1 hα.2 hC (norm_nonneg x)
  set I₀ := ∫ τ in Set.Ioi (0 : ℝ),
    if τ < r then M * τ ^ (1 - 2 * s)
    else (2 * C * (1 + ‖x‖ + τ) ^ α + 2 * (C * (1 + ‖x‖) ^ α)) / τ ^ (1 + 2 * s)
  have hI₀ : 0 ≤ I₀ := by
    refine setIntegral_nonneg measurableSet_Ioi fun τ (_ : 0 < τ) ↦ ?_
    split_ifs
    · exact mul_nonneg hM (Real.rpow_nonneg (by positivity) _)
    · positivity
  refine ⟨fracConst s * I₀, mul_nonneg (fracConst_pos hs₀ hs₁).le hI₀, fun ξ hξ ↦ ?_⟩
  rw [dirFracOp_def, abs_mul, abs_of_pos (fracConst_pos hs₀ hs₁)]
  refine mul_le_mul_of_nonneg_left ?_ (fracConst_pos hs₀ hs₁).le
  calc |∫ τ in Set.Ioi (0 : ℝ), secondDiffIntegrand s ξ u x τ|
      ≤ ∫ τ in Set.Ioi (0 : ℝ), |secondDiffIntegrand s ξ u x τ| := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun τ ↦ secondDiffIntegrand s ξ u x τ)
    _ ≤ I₀ := by
        refine setIntegral_mono_on ?_ hmaj measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
        · exact (integrableOn_secondDiffIntegrand hs₀ hs₁ hu hx ⟨hr, hM, hquad⟩ hξ).abs
        · simpa [Real.norm_eq_abs] using
            norm_secondDiffIntegrand_le (s := s) hξ hquad hα.1 hC hbd hτ

theorem bdd_range_frameSumOp {k N : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemGrowthSpaceOn s Ω u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {r M : ℝ} (hq : HasQuadDiffAt u x r M) :
    BddBelow (Set.range fun ξ : TauCeti.finiteOrthonormalFrame ℝ k N ↦ frameSumOp s ξ u x) ∧
    BddAbove (Set.range fun ξ : TauCeti.finiteOrthonormalFrame ℝ k N ↦ frameSumOp s ξ u x) := by
  obtain ⟨B, _, hbd⟩ := bddBelow_range_dirFracOp hs₀ hs₁ hu hx hq
  refine ⟨⟨-(k * B), ?_⟩, ⟨k * B, ?_⟩⟩
  · rintro _ ⟨ξ, rfl⟩
    dsimp only
    rw [frameSumOp_def]
    have hsum : |∑ i : Fin k, dirFracOp s (frameVec ξ i) u x| ≤ (k : ℝ) * B := by
      calc |∑ i : Fin k, dirFracOp s (frameVec ξ i) u x|
          ≤ ∑ i : Fin k, |dirFracOp s (frameVec ξ i) u x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin k, B := Finset.sum_le_sum fun i _ ↦ hbd (frameVec ξ i) (norm_frameVec ξ i)
        _ = (k : ℝ) * B := by simp
    linarith [neg_abs_le (∑ i : Fin k, dirFracOp s (frameVec ξ i) u x)]
  · rintro _ ⟨ξ, rfl⟩
    dsimp only
    rw [frameSumOp_def]
    calc ∑ i : Fin k, dirFracOp s (frameVec ξ i) u x
        ≤ ∑ i : Fin k, |dirFracOp s (frameVec ξ i) u x| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
      _ ≤ ∑ _i : Fin k, B := Finset.sum_le_sum fun i _ ↦ hbd (frameVec ξ i) (norm_frameVec ξ i)
      _ = (k : ℝ) * B := by simp

theorem truncFracOpMin_le_frameSumOp {k N : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemGrowthSpaceOn s Ω u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {r M : ℝ} (hq : HasQuadDiffAt u x r M) (ξ : TauCeti.finiteOrthonormalFrame ℝ k N) :
    truncFracOpMin k s u x ≤ frameSumOp s ξ u x :=
  csInf_le (bdd_range_frameSumOp hs₀ hs₁ hu hx hq).1 ⟨ξ, rfl⟩

theorem frameSumOp_le_truncFracOpMax {k N : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemGrowthSpaceOn s Ω u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {r M : ℝ} (hq : HasQuadDiffAt u x r M) (ξ : TauCeti.finiteOrthonormalFrame ℝ k N) :
    frameSumOp s ξ u x ≤ truncFracOpMax k s u x :=
  le_csSup (bdd_range_frameSumOp hs₀ hs₁ hu hx hq).2 ⟨ξ, rfl⟩

theorem le_truncFracOpMin {k N : ℕ} (hkN : k ≤ N) {s : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)} {a : ℝ}
    (ha : ∀ ξ : TauCeti.finiteOrthonormalFrame ℝ k N, a ≤ frameSumOp s ξ u x) :
    a ≤ truncFracOpMin k s u x := by
  have : Nonempty (TauCeti.finiteOrthonormalFrame ℝ k N) :=
    ⟨TauCeti.finiteOrthonormalFrame.standard ℝ hkN⟩
  exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨ξ, rfl⟩; exact ha ξ)

theorem truncFracOpMax_le {k N : ℕ} (hkN : k ≤ N) {s : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)} {a : ℝ}
    (ha : ∀ ξ : TauCeti.finiteOrthonormalFrame ℝ k N, frameSumOp s ξ u x ≤ a) :
    truncFracOpMax k s u x ≤ a := by
  have : Nonempty (TauCeti.finiteOrthonormalFrame ℝ k N) :=
    ⟨TauCeti.finiteOrthonormalFrame.standard ℝ hkN⟩
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨ξ, rfl⟩; exact ha ξ)

theorem truncFracOpMin_le_truncFracOpMax {k N : ℕ} (hkN : k ≤ N) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemGrowthSpaceOn s Ω u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {r M : ℝ} (hq : HasQuadDiffAt u x r M) :
    truncFracOpMin k s u x ≤ truncFracOpMax k s u x := by
  let ξ₀ := TauCeti.finiteOrthonormalFrame.standard ℝ hkN
  exact (truncFracOpMin_le_frameSumOp hs₀ hs₁ hu hx hq ξ₀).trans
    (frameSumOp_le_truncFracOpMax hs₀ hs₁ hu hx hq ξ₀)

theorem truncFracOpMin_const {k N : ℕ} (hkN : k ≤ N) (s c : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    truncFracOpMin k s (fun _ ↦ c) x = 0 := by
  have : Nonempty (TauCeti.finiteOrthonormalFrame ℝ k N) :=
    ⟨TauCeti.finiteOrthonormalFrame.standard ℝ hkN⟩
  have hr : Set.range (fun ξ : TauCeti.finiteOrthonormalFrame ℝ k N ↦
      frameSumOp s ξ (fun _ ↦ c) x) = {0} := by
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff, frameSumOp_def, dirFracOp_const,
      Finset.sum_const_zero]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨Classical.arbitrary _, h.symm⟩⟩
  rw [truncFracOpMin_def, hr, csInf_singleton]

theorem truncFracOpMax_const {k N : ℕ} (hkN : k ≤ N) (s c : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    truncFracOpMax k s (fun _ ↦ c) x = 0 := by
  have : Nonempty (TauCeti.finiteOrthonormalFrame ℝ k N) :=
    ⟨TauCeti.finiteOrthonormalFrame.standard ℝ hkN⟩
  have hr : Set.range (fun ξ : TauCeti.finiteOrthonormalFrame ℝ k N ↦
      frameSumOp s ξ (fun _ ↦ c) x) = {0} := by
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff, frameSumOp_def, dirFracOp_const,
      Finset.sum_const_zero]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨Classical.arbitrary _, h.symm⟩⟩
  rw [truncFracOpMax_def, hr, csSup_singleton]

theorem truncFracOp_const {N : ℕ} (op : TruncLapKind) (hkN : op.rank ≤ N) (s c : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    truncFracOp op s (fun _ ↦ c) x = 0 := by
  cases op with
  | min k => exact truncFracOpMin_const hkN s c x
  | max k => exact truncFracOpMax_const hkN s c x

theorem truncFracOp_mono_at {N : ℕ} (op : TruncLapKind) (hkN : op.rank ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemGrowthSpaceOn s Ω u) (hv : MemGrowthSpaceOn s Ω v)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {r₁ M₁ r₂ M₂ : ℝ} (hqu : HasQuadDiffAt u x r₁ M₁) (hqv : HasQuadDiffAt v x r₂ M₂)
    (hle : ∀ y, u y ≤ v y) (heq : u x = v x) :
    truncFracOp op s u x ≤ truncFracOp op s v x := by
  cases op with
  | min k =>
    refine le_truncFracOpMin hkN fun ξ ↦ ?_
    refine (truncFracOpMin_le_frameSumOp hs₀ hs₁ hu hx hqu ξ).trans ?_
    exact Finset.sum_le_sum fun i _ ↦
      dirFracOp_mono_at hs₀ hs₁ hu hv hx hqu hqv hle heq (norm_frameVec ξ i)
  | max k =>
    refine truncFracOpMax_le hkN fun ξ ↦ ?_
    refine le_trans ?_ (frameSumOp_le_truncFracOpMax hs₀ hs₁ hv hx hqv ξ)
    exact Finset.sum_le_sum fun i _ ↦
      dirFracOp_mono_at hs₀ hs₁ hu hv hx hqu hqv hle heq (norm_frameVec ξ i)

private theorem sInf_mul_pos {α : Type*} [Nonempty α] (f : α → ℝ) {c : ℝ} (hc : 0 < c) :
    sInf (Set.range fun a ↦ c * f a) = c * sInf (Set.range f) := by
  by_cases hbd : BddBelow (Set.range f)
  · apply le_antisymm
    · rw [← div_le_iff₀' hc]
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨a, rfl⟩
      rw [div_le_iff₀' hc]
      refine csInf_le ?_ ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := hbd
      exact ⟨c * b, by rintro _ ⟨a', rfl⟩; exact mul_le_mul_of_nonneg_left (hb ⟨a', rfl⟩) hc.le⟩
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨a, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbd ⟨a, rfl⟩) hc.le
  · have hbd' : ¬ BddBelow (Set.range fun a ↦ c * f a) := by
      rintro ⟨b, hb⟩
      apply hbd
      refine ⟨b / c, ?_⟩
      rintro _ ⟨a, rfl⟩
      exact (div_le_iff₀' hc).2 (hb ⟨a, rfl⟩)
    rw [Real.sInf_of_not_bddBelow hbd, Real.sInf_of_not_bddBelow hbd', mul_zero]

private theorem sSup_mul_pos {α : Type*} [Nonempty α] (f : α → ℝ) {c : ℝ} (hc : 0 < c) :
    sSup (Set.range fun a ↦ c * f a) = c * sSup (Set.range f) := by
  by_cases hbd : BddAbove (Set.range f)
  · apply le_antisymm
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨a, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbd ⟨a, rfl⟩) hc.le
    · rw [← le_div_iff₀' hc]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨a, rfl⟩
      rw [le_div_iff₀' hc]
      refine le_csSup ?_ ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := hbd
      exact ⟨c * b, by rintro _ ⟨a', rfl⟩; exact mul_le_mul_of_nonneg_left (hb ⟨a', rfl⟩) hc.le⟩
  · have hbd' : ¬ BddAbove (Set.range fun a ↦ c * f a) := by
      rintro ⟨b, hb⟩
      apply hbd
      refine ⟨b / c, ?_⟩
      rintro _ ⟨a, rfl⟩
      exact (le_div_iff₀' hc).2 (hb ⟨a, rfl⟩)
    rw [Real.sSup_of_not_bddAbove hbd, Real.sSup_of_not_bddAbove hbd', mul_zero]

theorem truncFracOp_smul_nonneg {N : ℕ} (op : TruncLapKind) (hkN : op.rank ≤ N) {s c : ℝ}
    (hc : 0 ≤ c) (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    truncFracOp op s (fun y ↦ c * u y) x = c * truncFracOp op s u x := by
  rcases eq_or_lt_of_le hc with rfl | hc'
  · simp [truncFracOp_const op hkN]
  · cases op with
    | min k =>
      have : Nonempty (TauCeti.finiteOrthonormalFrame ℝ k N) :=
        ⟨TauCeti.finiteOrthonormalFrame.standard ℝ hkN⟩
      simp only [truncFracOp_min, truncFracOpMin_def, frameSumOp_def, dirFracOp_smul,
        ← Finset.mul_sum]
      exact sInf_mul_pos _ hc'
    | max k =>
      have : Nonempty (TauCeti.finiteOrthonormalFrame ℝ k N) :=
        ⟨TauCeti.finiteOrthonormalFrame.standard ℝ hkN⟩
      simp only [truncFracOp_max, truncFracOpMax_def, frameSumOp_def, dirFracOp_smul,
        ← Finset.mul_sum]
      exact sSup_mul_pos _ hc'

theorem truncFracOp_translate {N : ℕ} (op : TruncLapKind) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x v : EuclideanSpace ℝ (Fin N)) :
    truncFracOp op s (fun y ↦ u (y + v)) x = truncFracOp op s u (x + v) := by
  cases op with
  | min k =>
    simp only [truncFracOp_min, truncFracOpMin_def, frameSumOp_def, dirFracOp_translate]
  | max k =>
    simp only [truncFracOp_max, truncFracOpMax_def, frameSumOp_def, dirFracOp_translate]

theorem truncFracOp_rescale {N : ℕ} (op : TruncLapKind) (hkN : op.rank ≤ N) {s c : ℝ}
    (hc : 0 < c) (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    truncFracOp op s (fun y ↦ u (c • y)) x = c ^ (2 * s) * truncFracOp op s u (c • x) := by
  have hcp : 0 < c ^ (2 * s) := Real.rpow_pos_of_pos hc _
  cases op with
  | min k =>
    have : Nonempty (TauCeti.finiteOrthonormalFrame ℝ k N) :=
      ⟨TauCeti.finiteOrthonormalFrame.standard ℝ hkN⟩
    simp only [truncFracOp_min, truncFracOpMin_def, frameSumOp_def, dirFracOp_rescale s _ hc,
      ← Finset.mul_sum]
    exact sInf_mul_pos _ hcp
  | max k =>
    have : Nonempty (TauCeti.finiteOrthonormalFrame ℝ k N) :=
      ⟨TauCeti.finiteOrthonormalFrame.standard ℝ hkN⟩
    simp only [truncFracOp_max, truncFracOpMax_def, frameSumOp_def, dirFracOp_rescale s _ hc,
      ← Finset.mul_sum]
    exact sSup_mul_pos _ hcp

theorem truncFracOpMax_add_le {k N : ℕ} (hkN : k ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemGrowthSpaceOn s Ω u) (hv : MemGrowthSpaceOn s Ω v)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {r₁ M₁ r₂ M₂ : ℝ} (hqu : HasQuadDiffAt u x r₁ M₁) (hqv : HasQuadDiffAt v x r₂ M₂) :
    truncFracOpMax k s (u + v) x ≤ truncFracOpMax k s u x + truncFracOpMax k s v x := by
  have hquv : HasQuadDiffAt (u + v) x (min r₁ r₂) (M₁ + M₂) := by
    refine ⟨lt_min hqu.1 hqv.1, add_nonneg hqu.2.1 hqv.2.1, fun h hh ↦ ?_⟩
    have h1 := hqu.2.2 h (lt_of_lt_of_le hh (min_le_left _ _))
    have h2 := hqv.2.2 h (lt_of_lt_of_le hh (min_le_right _ _))
    have heq : (u + v) (x + h) + (u + v) (x - h) - 2 * (u + v) x =
        (u (x + h) + u (x - h) - 2 * u x) + (v (x + h) + v (x - h) - 2 * v x) := by
      simp only [Pi.add_apply]; ring
    rw [heq]
    exact (abs_add_le _ _).trans (by nlinarith)
  refine truncFracOpMax_le hkN fun ξ ↦ ?_
  have hsum : frameSumOp s ξ (u + v) x = frameSumOp s ξ u x + frameSumOp s ξ v x := by
    simp only [frameSumOp_def]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ dirFracOp_add hs₀ hs₁ hu hv hx hqu hqv (norm_frameVec ξ i)
  rw [hsum]
  exact add_le_add (frameSumOp_le_truncFracOpMax hs₀ hs₁ hu hx hqu ξ)
    (frameSumOp_le_truncFracOpMax hs₀ hs₁ hv hx hqv ξ)

theorem le_truncFracOpMin_add {k N : ℕ} (hkN : k ≤ N) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemGrowthSpaceOn s Ω u) (hv : MemGrowthSpaceOn s Ω v)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {r₁ M₁ r₂ M₂ : ℝ} (hqu : HasQuadDiffAt u x r₁ M₁) (hqv : HasQuadDiffAt v x r₂ M₂) :
    truncFracOpMin k s u x + truncFracOpMin k s v x ≤ truncFracOpMin k s (u + v) x := by
  have hquv : HasQuadDiffAt (u + v) x (min r₁ r₂) (M₁ + M₂) := by
    refine ⟨lt_min hqu.1 hqv.1, add_nonneg hqu.2.1 hqv.2.1, fun h hh ↦ ?_⟩
    have h1 := hqu.2.2 h (lt_of_lt_of_le hh (min_le_left _ _))
    have h2 := hqv.2.2 h (lt_of_lt_of_le hh (min_le_right _ _))
    have heq : (u + v) (x + h) + (u + v) (x - h) - 2 * (u + v) x =
        (u (x + h) + u (x - h) - 2 * u x) + (v (x + h) + v (x - h) - 2 * v x) := by
      simp only [Pi.add_apply]; ring
    rw [heq]
    exact (abs_add_le _ _).trans (by nlinarith)
  refine le_truncFracOpMin hkN fun ξ ↦ ?_
  have hsum : frameSumOp s ξ (u + v) x = frameSumOp s ξ u x + frameSumOp s ξ v x := by
    simp only [frameSumOp_def]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ dirFracOp_add hs₀ hs₁ hu hv hx hqu hqv (norm_frameVec ξ i)
  rw [hsum]
  exact add_le_add (truncFracOpMin_le_frameSumOp hs₀ hs₁ hu hx hqu ξ)
    (truncFracOpMin_le_frameSumOp hs₀ hs₁ hv hx hqv ξ)

theorem continuous_dirFracOp_dir {N : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemGrowthSpaceOn s Ω u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {r M : ℝ} (hq : HasQuadDiffAt u x r M) (hcont : Continuous u) :
    Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ dirFracOp s ξ u x) := by
  rw [continuous_iff_continuousAt]
  intro ξ₀
  have hr := hq.1
  have hquad := hq.2.2
  rcases hu.2 with ⟨α, hα, C, hC, hbd⟩
  have hmaj := integrableOn_radial_majorant (M := M) hs₀ hs₁ hr hα.1 hα.2 hC (norm_nonneg x)
  have heq : (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦ dirFracOp s ξ u x) =
      fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
        fracConst s * ∫ τ in Set.Ioi (0 : ℝ), secondDiffIntegrand s ξ u x τ := rfl
  rw [heq]
  refine ContinuousAt.const_mul ?_ (fracConst s)
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hmaj ?_
  · refine Eventually.of_forall fun ξ ↦ ?_
    have hξ : ‖(ξ : EuclideanSpace ℝ (Fin N))‖ = 1 := mem_sphere_zero_iff_norm.1 ξ.2
    have hm : Measurable (fun τ : ℝ ↦ u (x + τ • (ξ : EuclideanSpace ℝ (Fin N)))) :=
      hu.1 x hx ξ hξ
    have hm_neg : Measurable (fun τ : ℝ ↦ u (x - τ • (ξ : EuclideanSpace ℝ (Fin N)))) := by
      have : (fun τ : ℝ ↦ u (x - τ • (ξ : EuclideanSpace ℝ (Fin N)))) =
          fun τ : ℝ ↦ u (x + (-τ) • (ξ : EuclideanSpace ℝ (Fin N))) := by
        ext τ; simp [sub_eq_add_neg, neg_smul]
      rw [this]; exact hm.comp measurable_neg
    exact ((hm.add hm_neg).sub measurable_const |>.div
      (measurable_id.pow_const _)).aestronglyMeasurable
  · refine Eventually.of_forall fun ξ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦ ?_
    exact norm_secondDiffIntegrand_le (mem_sphere_zero_iff_norm.1 ξ.2) hquad hα.1 hC hbd hτ
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun τ (_ : 0 < τ) ↦ ?_
    have hsub : Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
        secondDiffIntegrand s ξ u x τ) := by
      simp only [secondDiffIntegrand_def]
      refine Continuous.div_const ?_ _
      exact ((hcont.comp (by fun_prop)).add (hcont.comp (by fun_prop))).sub continuous_const
    exact hsub.continuousAt

theorem exists_frame_eq_truncFracOpMin {k N : ℕ} (hkN : k ≤ N) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemGrowthSpaceOn s Ω u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {r M : ℝ} (hq : HasQuadDiffAt u x r M) (hcont : Continuous u) :
    ∃ ξ : TauCeti.finiteOrthonormalFrame ℝ k N, frameSumOp s ξ u x = truncFracOpMin k s u x := by
  have : Nonempty (TauCeti.finiteOrthonormalFrame ℝ k N) :=
    ⟨TauCeti.finiteOrthonormalFrame.standard ℝ hkN⟩
  have hφ : Continuous (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      dirFracOp s y u x) :=
    continuous_dirFracOp_dir hs₀ hs₁ hu hx hq hcont
  have hcont_sum : Continuous (fun ξ : TauCeti.finiteOrthonormalFrame ℝ k N ↦
      frameSumOp s ξ u x) := by
    simp only [frameSumOp_def]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    let ψ : TauCeti.finiteOrthonormalFrame ℝ k N →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
      fun ξ ↦ ⟨frameVec ξ i, mem_sphere_zero_iff_norm.2 (norm_frameVec ξ i)⟩
    have hψ : Continuous ψ := (continuous_frameVec i).subtype_mk _
    have hcomp : Continuous (fun ξ : TauCeti.finiteOrthonormalFrame ℝ k N ↦
        dirFracOp s (ψ ξ : EuclideanSpace ℝ (Fin N)) u x) := hφ.comp hψ
    simpa [ψ] using hcomp
  obtain ⟨ξ, _, hξ⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_sum.continuousOn
  refine ⟨ξ, le_antisymm ?_ (truncFracOpMin_le_frameSumOp hs₀ hs₁ hu hx hq ξ)⟩
  refine le_truncFracOpMin hkN fun η ↦ hξ (Set.mem_univ η)

theorem exists_frame_eq_truncFracOpMax {k N : ℕ} (hkN : k ≤ N) {s : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemGrowthSpaceOn s Ω u) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {r M : ℝ} (hq : HasQuadDiffAt u x r M) (hcont : Continuous u) :
    ∃ ξ : TauCeti.finiteOrthonormalFrame ℝ k N, frameSumOp s ξ u x = truncFracOpMax k s u x := by
  have : Nonempty (TauCeti.finiteOrthonormalFrame ℝ k N) :=
    ⟨TauCeti.finiteOrthonormalFrame.standard ℝ hkN⟩
  have hφ : Continuous (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      dirFracOp s y u x) :=
    continuous_dirFracOp_dir hs₀ hs₁ hu hx hq hcont
  have hcont_sum : Continuous (fun ξ : TauCeti.finiteOrthonormalFrame ℝ k N ↦
      frameSumOp s ξ u x) := by
    simp only [frameSumOp_def]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    let ψ : TauCeti.finiteOrthonormalFrame ℝ k N →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
      fun ξ ↦ ⟨frameVec ξ i, mem_sphere_zero_iff_norm.2 (norm_frameVec ξ i)⟩
    have hψ : Continuous ψ := (continuous_frameVec i).subtype_mk _
    have hcomp : Continuous (fun ξ : TauCeti.finiteOrthonormalFrame ℝ k N ↦
        dirFracOp s (ψ ξ : EuclideanSpace ℝ (Fin N)) u x) := hφ.comp hψ
    simpa [ψ] using hcomp
  obtain ⟨ξ, _, hξ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont_sum.continuousOn
  refine ⟨ξ, le_antisymm (frameSumOp_le_truncFracOpMax hs₀ hs₁ hu hx hq ξ) ?_⟩
  refine truncFracOpMax_le hkN fun η ↦ hξ (Set.mem_univ η)

theorem isViscositySupersol_of_classical {N : ℕ} (op : TruncLapKind) (hkN : op.rank ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (huS : MemGrowthSpaceOn s Ω u) (huLSC : LowerSemicontinuousOn u Ω)
    (hC2 : ∀ x₀ ∈ Ω, ContDiffAt ℝ 2 u x₀)
    (hineq : ∀ x₀ ∈ Ω, truncFracOp op s u x₀ + f x₀ (u x₀) ≤ 0) :
    IsViscositySupersol op s Ω f u := by
  refine ⟨huS, huLSC, fun x₀ hx₀ r hr _ φ hφ hφ0 hφle ↦ ?_⟩
  have hψS : MemGrowthSpaceOn s Ω (patchOnBall u φ x₀ r) :=
    huS.patchOnBall hr hφ.continuousOn
  have hψ_at : ContDiffAt ℝ 2 (patchOnBall u φ x₀ r) x₀ := by
    have hcont_φ : ContDiffAt ℝ 2 φ x₀ :=
      (hφ.contDiffWithinAt (mem_closedBall_self hr.le)).contDiffAt
        (mem_nhds_iff.2 ⟨r, hr, ball_subset_closedBall⟩)
    refine hcont_φ.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
    exact patchOnBall_of_mem u φ hy
  obtain ⟨r₁, M₁, hqψ⟩ := hasQuadDiffAt_of_contDiffAt hψ_at
  obtain ⟨r₂, M₂, hqu⟩ := hasQuadDiffAt_of_contDiffAt (hC2 x₀ hx₀)
  have hle_all : ∀ y, patchOnBall u φ x₀ r y ≤ u y := fun y ↦ by
    by_cases hy : y ∈ Metric.ball x₀ r
    · rw [patchOnBall_of_mem u φ hy]; exact hφle y hy
    · rw [patchOnBall_of_notMem u φ hy]
  have heq0 : patchOnBall u φ x₀ r x₀ = u x₀ := by
    rw [patchOnBall_of_mem u φ (mem_ball_self hr), hφ0]
  have hmono := truncFracOp_mono_at op hkN hs₀ hs₁ hψS huS hx₀ hqψ hqu hle_all heq0
  linarith [hineq x₀ hx₀]

theorem isViscositySubsol_of_classical {N : ℕ} (op : TruncLapKind) (hkN : op.rank ≤ N)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (huS : MemGrowthSpaceOn s Ω u) (huUSC : UpperSemicontinuousOn u Ω)
    (hC2 : ∀ x₀ ∈ Ω, ContDiffAt ℝ 2 u x₀)
    (hineq : ∀ x₀ ∈ Ω, 0 ≤ truncFracOp op s u x₀ + f x₀ (u x₀)) :
    IsViscositySubsol op s Ω f u := by
  refine ⟨huS, huUSC, fun x₀ hx₀ r hr _ φ hφ hφ0 hφge ↦ ?_⟩
  have hψS : MemGrowthSpaceOn s Ω (patchOnBall u φ x₀ r) :=
    huS.patchOnBall hr hφ.continuousOn
  have hψ_at : ContDiffAt ℝ 2 (patchOnBall u φ x₀ r) x₀ := by
    have hcont_φ : ContDiffAt ℝ 2 φ x₀ :=
      (hφ.contDiffWithinAt (mem_closedBall_self hr.le)).contDiffAt
        (mem_nhds_iff.2 ⟨r, hr, ball_subset_closedBall⟩)
    refine hcont_φ.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
    exact patchOnBall_of_mem u φ hy
  obtain ⟨r₁, M₁, hqψ⟩ := hasQuadDiffAt_of_contDiffAt hψ_at
  obtain ⟨r₂, M₂, hqu⟩ := hasQuadDiffAt_of_contDiffAt (hC2 x₀ hx₀)
  have hle_all : ∀ y, u y ≤ patchOnBall u φ x₀ r y := fun y ↦ by
    by_cases hy : y ∈ Metric.ball x₀ r
    · rw [patchOnBall_of_mem u φ hy]; exact hφge y hy
    · rw [patchOnBall_of_notMem u φ hy]
  have heq0 : u x₀ = patchOnBall u φ x₀ r x₀ := by
    rw [patchOnBall_of_mem u φ (mem_ball_self hr), hφ0]
  have hmono := truncFracOp_mono_at op hkN hs₀ hs₁ huS hψS hx₀ hqu hqψ hle_all heq0
  linarith [hineq x₀ hx₀]

end OperatorCalculus

end Papers.arxiv_2501_08657
