module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Sato, Nagi Suzuki, Shingo Takeuchi,
   "Properties of generalized Jacobi elliptic functions with three parameters",
   arXiv:2510.11443, https://arxiv.org/abs/2510.11443. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLieb
import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebGeTwoEst
import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebGeTwoDeriv
import Papers.arxiv_2510_11443.CarlenFrankIvanisviliLiebGeTwoMid

/-!
# Carlen–Frank–Ivanisvili–Lieb Inequality for $p \ge 2$ (Section 6)

This module proves `cfilPhi r t ≥ 0` for $r \in (0, 1)$ and $t \ge 0$ by combining the cutoff
nonpositivity (`cfilHtilde_nonpos_Ioc_tCut`), the differential monotonicity above `tCut`
(`deriv_sub_mul_cfilHtilde_pos`), and the large-$t$ positivity (`cfilHtilde_pos_at_T`), and
deduces the Carlen–Frank–Ivanisvili–Lieb inequality (Equation (6.1)) for $p \ge 2$.

## Main declarations

* `Papers.arxiv_2510_11443.cfilPhi_nonneg_of_lt_one`: nonnegativity of `cfilPhi r t` for
  $r \in (0, 1)$ and $t \ge 0$.
* `Papers.arxiv_2510_11443.carlen_frank_ivanisvili_lieb_ge_two`: Equation (6.1) for $p \ge 2$.

## Source correspondence

* `arxiv_2024jacobi3para.tex` (`\label{sec:edmunds}`, lines 1463–1470, `arXiv:2510.11443`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_11443

open Filter Real Set
open scoped Topology

/-- For `r ∈ (0, 1)` and `t ≥ 0`, `0 ≤ cfilPhi r t`. -/
lemma cfilPhi_nonneg_of_lt_one {r t : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ht : 0 ≤ t) :
    0 ≤ cfilPhi r t := by
  set g : ℝ → ℝ := fun s ↦ Real.exp (-r * s) * cfilHtilde r s
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g (Real.exp (-r * s) * (deriv (cfilHtilde r) s - r * cfilHtilde r s)) s :=
    fun s ↦ by
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-r * x)) (-r * Real.exp (-r * s)) s := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_exp (-r * s)).comp s ((hasDerivAt_id s).const_mul (-r))
      have hH := hasDerivAt_cfilHtilde r s
      have hm := hexp.mul hH
      rw [hH.deriv]
      convert hm using 1; ring
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun s ↦ (hg_deriv s).continuousAt
  have hg_mono : StrictMonoOn g (Set.Ici (tCut r)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (tCut r)) hg_cont.continuousOn fun s hs ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hs
    rw [(hg_deriv s).deriv]
    exact mul_pos (Real.exp_pos _) (deriv_sub_mul_cfilHtilde_pos hr0 hr1 hs.le)
  set T : ℝ := 8 / (r * (1 - r))
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hT_gt : tCut r < T := by
    have hprod : r * (1 - r) ≤ 1 / 4 := by nlinarith only [sq_nonneg (r - 1 / 2)]
    have h32 : (32 : ℝ) ≤ T := by
      dsimp only [T]; rw [le_div_iff₀ (mul_pos hr0 h1r)]; linarith only [hprod]
    rcases le_or_gt r (1 / 2) with hr_half | hr_half
    · rw [tCut_of_le_half hr_half, max_lt_iff]
      refine ⟨by linarith only [h32], ?_⟩
      dsimp only [T]; rw [div_lt_div_iff₀ (by positivity) (mul_pos hr0 h1r)]
      nlinarith only [hr0, hr1]
    · rw [tCut_of_gt_half hr_half]; linarith only [h32]
  have htcut_pos : 0 < tCut r := by
    rcases le_or_gt r (1 / 2) with hr_half | hr_half
    · rw [tCut_of_le_half hr_half]; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    · rw [tCut_of_gt_half hr_half]; norm_num
  have hg_cut : g (tCut r) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (cfilHtilde_nonpos_Ioc_tCut hr0 hr1 htcut_pos le_rfl)
  have hg_T : 0 ≤ g T := mul_nonneg (Real.exp_pos _).le (cfilHtilde_pos_at_T hr0 hr1).le
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
    intermediate_value_Icc hT_gt.le hg_cont.continuousOn ⟨hg_cut, hg_T⟩
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le htcut_pos ht₀_mem.1
  rcases le_or_gt t t₀ with ht_le | ht_gt
  · have hmono : MonotoneOn (cfilPhi r) (Set.Icc 0 t₀) := by
      refine cfilPhi_monotoneOn_of_Htilde_nonpos hr0 fun z hz ↦ ?_
      rcases le_or_gt z (tCut r) with hz_cut | hz_cut
      · exact cfilHtilde_nonpos_Ioc_tCut hr0 hr1 hz.1 hz_cut
      · have hg_z : g z ≤ 0 := ht₀_eq ▸ hg_mono.monotoneOn hz_cut.le ht₀_mem.1 hz.2.le
        exact nonpos_of_mul_nonpos_right hg_z (Real.exp_pos _)
    exact (cfilPhi_zero r).symm.trans_le (hmono ⟨le_rfl, ht₀_pos.le⟩ ⟨ht, ht_le⟩ ht)
  · by_contra! hlt
    set ε : ℝ := -cfilPhi r t / 2 with hε_def
    have hε : 0 < ε := by linarith only [hε_def, hlt]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (cfilPhi_tendsto_zero hr0) ε hε
    set x : ℝ := max t N
    have hxt : t ≤ x := le_max_left t N
    have hxN : N ≤ x := le_max_right t N
    have hx_dist : |cfilPhi r x| < ε := by simpa [Real.dist_eq, sub_zero] using hN x hxN
    have hanti : AntitoneOn (cfilPhi r) (Set.Icc t₀ x) := by
      refine cfilPhi_antitoneOn_of_Htilde_nonneg hr0 fun z hz ↦ ?_
      have hg_z : 0 ≤ g z :=
        ht₀_eq.symm.trans_le (hg_mono.monotoneOn ht₀_mem.1 (ht₀_mem.1.trans hz.1.le) hz.1.le)
      exact nonneg_of_mul_nonneg_right hg_z (Real.exp_pos _)
    have hx_le : cfilPhi r x ≤ cfilPhi r t :=
      hanti ⟨ht_gt.le, hxt⟩ ⟨ht_gt.le.trans hxt, le_rfl⟩ hxt
    have hx_gt : -ε < cfilPhi r x := (abs_lt.mp hx_dist).1
    linarith only [hε_def, hlt, hx_le, hx_gt]

private lemma cfil_unit_ineq_of_ge_two {p u : ℝ} (hp : 2 ≤ p) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 ≤ ((1 + u ^ (2 * p)) ^ (2 / p) + 2 ^ (2 / p) * u ^ 2) ^ (p - 1) *
      (1 + u ^ (2 * p)) ^ (-(p - 2) / p) * (1 + u ^ 2) ^ (-p) := by
  have hp0 : 0 < p := by linarith only [hp]
  have h1u2 : 0 < 1 + u ^ 2 := by positivity
  rcases eq_or_lt_of_le hp with rfl | hpgt2
  · rw [div_self two_ne_zero, show -((2 : ℝ) - 2) / 2 = 0 by norm_num, Real.rpow_one,
      Real.rpow_one, Real.rpow_zero, mul_one, show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      Real.rpow_neg h1u2.le, Real.rpow_two, ← div_eq_mul_inv, one_le_div (pow_pos h1u2 2)]
    nlinarith only [sq_nonneg (u ^ 2 - 1)]
  set r := 2 / p
  have hr0 : 0 < r := div_pos two_pos hp0
  have hr1 : r < 1 := (div_lt_one hp0).mpr hpgt2
  set t := -Real.log u
  have ht0 : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hu0.le hu1)
  have hphi := cfilPhi_nonneg_of_lt_one hr0 hr1 (mul_nonneg hp0.le ht0)
  have hlog_lhs := log_cfil_unit_eq_cfilPhi hp0 hu0
  rw [← Real.log_nonneg_iff (by positivity), hlog_lhs]
  exact mul_nonneg (by positivity) hphi

/-- Carlen–Frank–Ivanisvili–Lieb inequality (Equation (6.1)) for $p \ge 2$. -/
theorem carlen_frank_ivanisvili_lieb_ge_two {p α : ℝ} (hp : 2 ≤ p)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ (1 + ((2 * α ^ (p / 2) * (1 - α) ^ (p / 2)) / (α ^ p + (1 - α) ^ p)) ^ (2 / p)) ^
      (p - 1) * (α ^ p + (1 - α) ^ p) := by
  have hp1 : 1 < p := by linarith only [hp]
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · rw [cfil_rhs_zero hp1]
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · rw [cfil_rhs_one hp1]
  obtain ⟨u, hu0, hu1, heq⟩ := cfil_interior_reduce hp1 ⟨hα0, hα1⟩
  rw [heq]; exact cfil_unit_ineq_of_ge_two hp hu0 hu1

end Papers.arxiv_2510_11443
