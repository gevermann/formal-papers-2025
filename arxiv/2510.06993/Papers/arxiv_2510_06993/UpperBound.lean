module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Mirjanić, Daattavya Aggarwal,
   Challenger Mishra, "A remark on weighted average multiplicities in prime factorisation",
   arXiv:2510.06993, https://arxiv.org/abs/2510.06993. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06993.Defs
public import Papers.arxiv_2510_06993.CriticalAbscissa
public import Papers.arxiv_2510_06993.CriticalPoles
public import Papers.arxiv_2510_06993.CriticalLineBounds
public import PaperLib.Analysis.Complex.SectorPhragmenLindelof

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sector Phragmén–Lindelöf Theorem and Comparison with `wamUpperBound`

This module formalizes the concluding Phragmén–Lindelöf theorem and comparison in Section 4.3
(`4_Numerical.tex`, lines 334–348) of Viktor Mirjanić, Daattavya Aggarwal, and Challenger Mishra,
*A remark on weighted average multiplicities in prime factorisation* (`arXiv:2510.06993`):

1. **Sector Phragmén–Lindelöf theorem (`4_Numerical.tex:336-343`)**:
   for `1 / 2 ≤ a`, `G = openPolarSector (-(π / (2 * a))) (π / (2 * a))`, `f` holomorphic on `G`
   with boundary `limsup ≤ M` on `frontier G` and subexponential growth `‖f z‖ ≤ P exp (‖z‖ ^ b)`
   (`P > 0`, `0 < b < a`), we have `‖f z‖ ≤ M` throughout `G`.
2. **Application and strict weakness (`4_Numerical.tex:345-347`)**: applying Phragmén–Lindelöf
   to `w ↦ natWam n (s₀ + w)` on `G` when `1 ≤ a` and `aCrit n < s₀.re` yields
   `‖natWam n (s₀ + w)‖ ≤ wamUpperBound n s₀.re`, which is strictly weaker on `G` than directly
   applying `norm_natWam_le_wamUpperBound` (`wamUpperBound n (s₀ + w).re < wamUpperBound n s₀.re`),
   while shifting `s₀.re < aCrit n` for `a = 1` violates holomorphicity via interior poles.

## Main declarations

* `Papers.arxiv_2510_06993.openPolarSector_half_pi_div_eq`,
  `Papers.arxiv_2510_06993.phragmenLindelof_sector`: sector description and Phragmén–Lindelöf
  theorem.
* `Papers.arxiv_2510_06993.norm_natWam_shifted_le_of_phragmenLindelof`: application to shifted
  sectors `s₀ + G`.
* `Papers.arxiv_2510_06993.norm_natWam_lt_wamUpperBound_of_sector`: strict weakness relative
  to direct `wamUpperBound` evaluation.
* `Papers.arxiv_2510_06993.exists_pole_in_shifted_halfPlane_of_lt_aCrit`: boundary
  holomorphicity constraint for `a = 1` and `s₀.re < aCrit n`.

## Source correspondence

* `4_Numerical.tex` lines 336–343: `phragmenLindelof_sector`.
* `4_Numerical.tex` lines 345–347: `norm_natWam_shifted_le_of_phragmenLindelof`,
  `norm_natWam_lt_wamUpperBound_of_sector`, `exists_pole_in_shifted_halfPlane_of_lt_aCrit`.
-/

public section

noncomputable section

open Complex Filter Finset Metric Topology

namespace Papers.arxiv_2510_06993

private lemma log_prime_pos_pl {p : ℕ} (hp : p.Prime) : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

/-- For `1 / 2 ≤ a`, the sector `Complex.openPolarSector (-(π / (2a))) (π / (2a))` agrees with
`{z : ℂ | z ≠ 0 ∧ |z.arg| < π / (2 * a)}`. -/
theorem openPolarSector_half_pi_div_eq {a : ℝ} (ha : 1 / 2 ≤ a) :
    Complex.openPolarSector (-(Real.pi / (2 * a))) (Real.pi / (2 * a)) =
      {z : ℂ | z ≠ 0 ∧ |z.arg| < Real.pi / (2 * a)} := by
  have hleft : -Real.pi ≤ -(Real.pi / (2 * a)) := by
    have h1 : Real.pi / (2 * a) ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith)
    linarith
  have hright : Real.pi / (2 * a) ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith)
  ext z
  rw [Complex.mem_openPolarSector_iff_arg hleft hright, Set.mem_Ioo, ← abs_lt]
  rfl

private lemma mem_slitPlane_of_mem_openPolarSector {a : ℝ} (ha : 1 / 2 ≤ a) {z : ℂ}
    (hz : z ∈ Complex.openPolarSector (-(Real.pi / (2 * a))) (Real.pi / (2 * a))) :
    z ∈ Complex.slitPlane := by
  rw [openPolarSector_half_pi_div_eq ha] at hz
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨fun hpi ↦ ?_, hz.1⟩
  have hle : Real.pi / (2 * a) ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith)
  have habs := hz.2
  rw [hpi, abs_of_pos Real.pi_pos] at habs
  linarith

private lemma cpow_re_of_mem_openPolarSector {a c : ℝ} (ha : 1 / 2 ≤ a) (hc_pos : 0 < c)
    (hc_lt : c < a) {z : ℂ}
    (hz : z ∈ Complex.openPolarSector (-(Real.pi / (2 * a))) (Real.pi / (2 * a))) :
    Real.cos (c * (Real.pi / (2 * a))) * ‖z‖ ^ c ≤ (z ^ (c : ℂ)).re := by
  rw [openPolarSector_half_pi_div_eq ha] at hz
  have hz_ne : z ≠ 0 := hz.1
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hcpow : z ^ (c : ℂ) =
      ((‖z‖ ^ c : ℝ) : ℂ) * Complex.exp ((c * z.arg : ℝ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hz_ne, Real.rpow_def_of_pos hz_norm_pos, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re,
        Complex.log_im, Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero]
      ring
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_re,
        Complex.log_im, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, add_zero,
        zero_add, mul_one]
      ring
  have hre : (z ^ (c : ℂ)).re = ‖z‖ ^ c * Real.cos (c * z.arg) := by
    rw [hcpow, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hangle_le : |c * z.arg| ≤ c * (Real.pi / (2 * a)) := by
    rw [abs_mul, abs_of_pos hc_pos]
    exact mul_le_mul_of_nonneg_left hz.2.le hc_pos.le
  have hmax_le : c * (Real.pi / (2 * a)) ≤ Real.pi / 2 := by
    calc c * (Real.pi / (2 * a)) ≤ a * (Real.pi / (2 * a)) :=
          mul_le_mul_of_nonneg_right hc_lt.le (by positivity)
      _ = Real.pi / 2 := by field_simp [(by linarith : a ≠ 0)]
  have hcos_le : Real.cos (c * (Real.pi / (2 * a))) ≤ Real.cos (c * z.arg) := by
    rw [← Real.cos_abs (c * z.arg)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (hmax_le.trans (by linarith [Real.pi_pos])) hangle_le
  rw [hre, mul_comm (‖z‖ ^ c) _]
  exact mul_le_mul_of_nonneg_right hcos_le (Real.rpow_pos_of_pos hz_norm_pos c).le

/-- **Phragmén–Lindelöf theorem on a sector (`4_Numerical.tex:336-343`)**:
if `1 / 2 ≤ a`, `G = openPolarSector (-(π / (2 * a))) (π / (2 * a))`, `f : ℂ → ℂ` is
holomorphic on `G`, `Filter.limsup (fun z ↦ ‖f z‖) (𝓝[G] w) ≤ M` (and bounded above in
`𝓝[G] w`) for all `w ∈ frontier G`, and `‖f z‖ ≤ P * Real.exp (‖z‖ ^ b)` for large `‖z‖`
with `P > 0` and `0 < b < a`, then `‖f z‖ ≤ M` for all `z ∈ G`. -/
theorem phragmenLindelof_sector {a M : ℝ} (ha : 1 / 2 ≤ a) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f
      (Complex.openPolarSector (-(Real.pi / (2 * a))) (Real.pi / (2 * a))))
    (hf_bd : ∀ w ∈ frontier
        (Complex.openPolarSector (-(Real.pi / (2 * a))) (Real.pi / (2 * a))),
      Filter.IsBoundedUnder (· ≤ ·)
        (𝓝[Complex.openPolarSector (-(Real.pi / (2 * a))) (Real.pi / (2 * a))] w)
        (fun z ↦ ‖f z‖) ∧
      Filter.limsup (fun z ↦ ‖f z‖)
        (𝓝[Complex.openPolarSector (-(Real.pi / (2 * a))) (Real.pi / (2 * a))] w) ≤ M)
    (hf_growth : ∃ P > 0, ∃ b > 0, b < a ∧ ∃ R₀ : ℝ, ∀ z ∈
      Complex.openPolarSector (-(Real.pi / (2 * a))) (Real.pi / (2 * a)),
      R₀ ≤ ‖z‖ → ‖f z‖ ≤ P * Real.exp (‖z‖ ^ b)) :
    ∀ z ∈ Complex.openPolarSector (-(Real.pi / (2 * a))) (Real.pi / (2 * a)), ‖f z‖ ≤ M := by
  let G := Complex.openPolarSector (-(Real.pi / (2 * a))) (Real.pi / (2 * a))
  have ha_pos : 0 < a := by linarith
  have hpi_lt : -(Real.pi / (2 * a)) < Real.pi / (2 * a) := by
    have hpos : 0 < Real.pi / (2 * a) := by positivity
    linarith
  have hG_open : IsOpen G := Complex.isOpen_openPolarSector _ _
  have hG_conn : IsConnected G := Complex.isConnected_openPolarSector hpi_lt
  have h0_front : (0 : ℂ) ∈ frontier G := by
    rw [hG_open.frontier_eq, Complex.closure_openPolarSector hpi_lt]
    exact ⟨Complex.zero_mem_closedPolarSector _ _, Complex.zero_notMem_openPolarSector _ _⟩
  have hM_nonneg : 0 ≤ M := by
    by_contra hM_neg; push Not at hM_neg
    have hlim := (hf_bd 0 h0_front).2
    have hev := Filter.eventually_lt_of_limsup_lt (hlim.trans_lt hM_neg) (hf_bd 0 h0_front).1
    have hne : (𝓝[G] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (frontier_subset_closure h0_front)
    obtain ⟨z, hz⟩ := hev.exists
    linarith [norm_nonneg (f z)]
  obtain ⟨P, hP_pos, b, hb_pos, hb_lt, R₀, hR₀⟩ := hf_growth
  let c : ℝ := (b + a) / 2
  have hc_gt : b < c := by dsimp [c]; linarith
  have hc_lt : c < a := by dsimp [c]; linarith
  have hc_pos : 0 < c := hb_pos.trans hc_gt
  let δ : ℝ := Real.cos (c * (Real.pi / (2 * a)))
  have hδ_pos : 0 < δ := Real.cos_pos_of_mem_Ioo ⟨by
    have : 0 < c * (Real.pi / (2 * a)) := by positivity
    linarith [Real.pi_pos], by
    calc c * (Real.pi / (2 * a)) < a * (Real.pi / (2 * a)) :=
          mul_lt_mul_of_pos_right hc_lt (by positivity)
      _ = Real.pi / 2 := by field_simp [ha_pos.ne']⟩
  have hstep : ∀ (ε η : ℝ), 0 < ε → 0 < η → ∀ z ∈ G,
      ‖Complex.exp (-(ε : ℂ) * z ^ (c : ℂ)) * f z‖ ≤ M + η := by
    intro ε η hε hη
    let h : ℂ → ℂ := fun z ↦ Complex.exp (-(ε : ℂ) * z ^ (c : ℂ)) * f z
    have hh_diff : DifferentiableOn ℂ h G := by
      have hcp : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ (c : ℂ)) G :=
        differentiableOn_id.cpow_const fun z hz ↦ mem_slitPlane_of_mem_openPolarSector ha hz
      exact (differentiableOn_const _ |>.mul hcp |>.cexp).mul hf_diff
    have hh_le_f : ∀ z ∈ G, ‖h z‖ ≤ ‖f z‖ := fun z hz ↦ by
      have hre : (-(ε : ℂ) * z ^ (c : ℂ)).re ≤ -(ε * δ * ‖z‖ ^ c) := by
        have hre_cpow := cpow_re_of_mem_openPolarSector ha hc_pos hc_lt hz
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
          Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
        nlinarith [mul_le_mul_of_nonneg_left hre_cpow hε.le]
      have hexp_le : ‖Complex.exp (-(ε : ℂ) * z ^ (c : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        have hnn : 0 ≤ ε * δ * ‖z‖ ^ c := by positivity
        linarith
      calc ‖h z‖ = ‖Complex.exp (-(ε : ℂ) * z ^ (c : ℂ))‖ * ‖f z‖ := norm_mul _ _
        _ ≤ 1 * ‖f z‖ := mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
        _ = ‖f z‖ := one_mul _
    have htail : ∃ R : ℝ, max R₀ 1 ≤ R ∧
        ∀ z ∈ G, R ≤ ‖z‖ → ‖h z‖ ≤ M + η / 2 := by
      have hsub_tend : Tendsto (fun r : ℝ ↦ r ^ b - ε * δ * r ^ c) atTop atBot := by
        have heq : ∀ᶠ r : ℝ in atTop, r ^ b - ε * δ * r ^ c =
            -(r ^ c * (ε * δ - r ^ (b - c))) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
          have : r ^ b = r ^ c * r ^ (b - c) := by
            rw [← Real.rpow_add hr, add_sub_cancel]
          rw [this]; ring
        refine Tendsto.congr' (EventuallyEq.symm heq) ?_
        have hpos_sub : 0 < c - b := sub_pos.mpr hc_gt
        have hlim1 : Tendsto (fun r : ℝ ↦ ε * δ - r ^ (b - c)) atTop (𝓝 (ε * δ)) := by
          have hrw : (fun r : ℝ ↦ ε * δ - r ^ (b - c)) = fun r ↦ ε * δ - r ^ (-(c - b)) :=
            funext fun r ↦ by rw [neg_sub]
          rw [hrw]
          simpa using tendsto_const_nhds.sub (tendsto_rpow_neg_atTop hpos_sub)
        exact tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop hc_pos).atTop_mul_pos
          (mul_pos hε hδ_pos) hlim1)
      have hprod_tend : Tendsto (fun r : ℝ ↦ P * Real.exp (r ^ b - ε * δ * r ^ c)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hsub_tend)
      obtain ⟨R₁, hR₁⟩ :=
        (hprod_tend.eventually (eventually_lt_nhds (half_pos hη))).exists_forall_of_atTop
      refine ⟨max (max R₀ 1) R₁, le_max_left _ _, fun z hz hRz ↦ ?_⟩
      have hz_R₀ : R₀ ≤ ‖z‖ := ((le_max_left R₀ 1).trans (le_max_left _ _)).trans hRz
      have hz_R₁ : R₁ ≤ ‖z‖ := (le_max_right _ _).trans hRz
      have hre : (-(ε : ℂ) * z ^ (c : ℂ)).re ≤ -(ε * δ * ‖z‖ ^ c) := by
        have hre_cpow := cpow_re_of_mem_openPolarSector ha hc_pos hc_lt hz
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
          Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
        nlinarith [mul_le_mul_of_nonneg_left hre_cpow hε.le]
      have hlt_eta : ‖h z‖ < η / 2 := calc
        ‖h z‖ = Real.exp ((-(ε : ℂ) * z ^ (c : ℂ)).re) * ‖f z‖ := by
            rw [norm_mul, Complex.norm_exp]
        _ ≤ Real.exp (-(ε * δ * ‖z‖ ^ c)) * (P * Real.exp (‖z‖ ^ b)) :=
            mul_le_mul (Real.exp_le_exp.mpr hre) (hR₀ z hz hz_R₀) (norm_nonneg _)
              (Real.exp_pos _).le
        _ = P * Real.exp (‖z‖ ^ b - ε * δ * ‖z‖ ^ c) := by
            rw [← mul_assoc, mul_comm (Real.exp _) P, mul_assoc, ← Real.exp_add]; congr 2; ring
        _ < η / 2 := hR₁ ‖z‖ hz_R₁
      linarith
    by_contra hcontra; push Not at hcontra
    obtain ⟨z₁, hz₁, hz₁_gt⟩ := hcontra
    obtain ⟨R₂, hR₂_ge, hR₂⟩ := htail
    let R : ℝ := max R₂ (‖z₁‖ + 1)
    have hR_pos : 0 < R := by linarith [le_max_right R₀ 1, hR₂_ge, le_max_left R₂ (‖z₁‖ + 1)]
    let K : Set ℂ := G ∩ closedBall 0 R ∩ {z : ℂ | M + η ≤ ‖h z‖}
    have hK_closed : IsClosed K := by
      rw [← closure_eq_iff_isClosed]
      refine subset_antisymm (fun w hw ↦ ?_) subset_closure
      have hw_ball : w ∈ closedBall (0 : ℂ) R :=
        isClosed_closedBall.closure_subset (closure_mono (Set.inter_subset_left.trans
          Set.inter_subset_right) hw)
      have hw_clG : w ∈ closure G :=
        closure_mono (Set.inter_subset_left.trans Set.inter_subset_left) hw
      have hw_G : w ∈ G := by
        rw [closure_eq_interior_union_frontier, hG_open.interior_eq] at hw_clG
        rcases hw_clG with hwG | hwF
        · exact hwG
        · exfalso
          have hlim_w := (hf_bd w hwF).2
          have hev_w := Filter.eventually_lt_of_limsup_lt
            (hlim_w.trans_lt (by linarith : M < M + η / 2)) (hf_bd w hwF).1
          rw [eventually_nhdsWithin_iff] at hev_w
          obtain ⟨U, hU_nhds, hU⟩ := eventually_iff_exists_mem.mp hev_w
          rw [mem_closure_iff_nhds] at hw
          obtain ⟨y, hyU, hyK⟩ := hw U hU_nhds
          have hyG : y ∈ G := hyK.1.1
          have hy_lt : ‖h y‖ < M + η / 2 := (hh_le_f y hyG).trans_lt (hU y hyU hyG)
          have hy_ge : M + η ≤ ‖h y‖ := hyK.2
          linarith
      have hcont_w : ContinuousAt (fun z ↦ ‖h z‖) w :=
        (hh_diff.continuousOn.continuousAt (hG_open.mem_nhds hw_G)).norm
      have hge_w : M + η ≤ ‖h w‖ := by
        have hlim : Tendsto (fun z ↦ ‖h z‖) (𝓝[K] w) (𝓝 ‖h w‖) :=
          hcont_w.tendsto.mono_left (nhdsWithin_le_nhds (s := K))
        have hne : (𝓝[K] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw
        have hge_ev : ∀ᶠ y in 𝓝[K] w, M + η ≤ ‖h y‖ :=
          eventually_nhdsWithin_of_forall fun _ hy ↦ hy.2
        exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim hge_ev
      exact ⟨⟨hw_G, hw_ball⟩, hge_w⟩
    have hK_compact : IsCompact K := (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hK_closed
      (Set.inter_subset_left.trans Set.inter_subset_right)
    have hz₁_mem : z₁ ∈ K :=
      ⟨⟨hz₁, by simp only [mem_closedBall, dist_zero_right]; linarith [le_max_right R₂ (‖z₁‖ + 1)]⟩,
        hz₁_gt.le⟩
    have hK_cont : ContinuousOn (norm ∘ h) K :=
      (hh_diff.continuousOn.mono (Set.inter_subset_left.trans Set.inter_subset_left)).norm
    obtain ⟨c₀, hc₀_mem, hc₀_max⟩ := hK_compact.exists_isMaxOn ⟨z₁, hz₁_mem⟩ hK_cont
    have hc₀_G : c₀ ∈ G := hc₀_mem.1.1
    have hc₀_ge : M + η ≤ ‖h c₀‖ := hc₀_mem.2
    have hmax_G : IsMaxOn (norm ∘ h) G c₀ := fun z hz ↦ by
      by_cases hzK : z ∈ K
      · exact hc₀_max hzK
      · by_cases hzR : R ≤ ‖z‖
        · have hzR₂ : R₂ ≤ ‖z‖ := (le_max_left R₂ (‖z₁‖ + 1)).trans hzR
          exact ((hR₂ z hz hzR₂).trans (by linarith)).trans hc₀_ge
        · push Not at hzR
          have hlt : ‖h z‖ < M + η := by
            by_contra hge; push Not at hge
            exact hzK ⟨⟨hz, by simp [mem_closedBall, dist_zero_right, hzR.le]⟩, hge⟩
          exact hlt.le.trans hc₀_ge
    have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hG_conn.isPreconnected
      hG_open hh_diff hc₀_G hmax_G
    have hR_in_G : (R : ℂ) ∈ G := by
      change (R : ℂ) ∈ Complex.openPolarSector (-(Real.pi / (2 * a))) (Real.pi / (2 * a))
      rw [openPolarSector_half_pi_div_eq ha]
      refine ⟨Complex.ofReal_ne_zero.mpr hR_pos.ne', ?_⟩
      rw [Complex.arg_ofReal_of_nonneg hR_pos.le, abs_zero]
      positivity
    have hR_norm : R₂ ≤ ‖(R : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
      exact le_max_left R₂ (‖z₁‖ + 1)
    have hR_le : ‖h (R : ℂ)‖ ≤ M + η / 2 := hR₂ (R : ℂ) hR_in_G hR_norm
    have hR_eq : ‖h (R : ℂ)‖ = ‖h c₀‖ := hconst hR_in_G
    linarith
  intro z hz
  by_contra hcontra; push Not at hcontra
  let η : ℝ := (‖f z‖ - M) / 3
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hlim_eps : Tendsto (fun ε : ℝ ↦ ‖Complex.exp (-(ε : ℂ) * z ^ (c : ℂ)) * f z‖)
      (𝓝[>] 0) (𝓝 ‖f z‖) := by
    have hc0 : Continuous (fun ε : ℝ ↦ Complex.exp (-(ε : ℂ) * z ^ (c : ℂ)) * f z) :=
      ((Complex.continuous_ofReal.neg.mul continuous_const).cexp).mul continuous_const
    have hce : Tendsto (fun ε : ℝ ↦ Complex.exp (-(ε : ℂ) * z ^ (c : ℂ)) * f z) (𝓝 (0 : ℝ))
        (𝓝 (Complex.exp (-((0 : ℝ) : ℂ) * z ^ (c : ℂ)) * f z)) :=
      hc0.continuousAt (x := (0 : ℝ)) |>.tendsto
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul] at hce
    exact (hce.norm).mono_left nhdsWithin_le_nhds
  have hlt_fz : M + 2 * η < ‖f z‖ := by dsimp [η]; linarith
  obtain ⟨ε, hε, hε_pos⟩ := ((hlim_eps.eventually (eventually_gt_nhds hlt_fz)).and
    eventually_mem_nhdsWithin).exists
  have h1 := hstep ε η hε_pos hη_pos z hz
  linarith

/-! ### 4. Application to `natWam n` on Shifted Sectors (`4_Numerical.tex:345-347`) -/

private lemma re_nonneg_of_mem_closedPolarSector {a : ℝ} (ha : 1 ≤ a) {w : ℂ}
    (hw : w ∈ Complex.closedPolarSector (-(Real.pi / (2 * a))) (Real.pi / (2 * a))) :
    0 ≤ w.re := by
  rcases Complex.mem_closedPolarSector_iff.mp hw with rfl | ⟨r, θ, hr, hθ, rfl⟩
  · simp
  · have hpi2 : Real.pi / (2 * a) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      zero_mul, sub_zero]
    exact mul_nonneg hr.le hcos

private lemma re_pos_of_mem_openPolarSector {a : ℝ} (ha : 1 ≤ a) {w : ℂ}
    (hw : w ∈ Complex.openPolarSector (-(Real.pi / (2 * a))) (Real.pi / (2 * a))) :
    0 < w.re := by
  rw [openPolarSector_half_pi_div_eq (by linarith)] at hw
  have hpi2 : Real.pi / (2 * a) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have hw2 : |w.arg| < Real.pi / 2 := lt_of_lt_of_le hw.2 hpi2
  exact (Complex.abs_arg_lt_pi_div_two_iff.mp hw2).resolve_right hw.1

private lemma analyticOnNhd_natWamNum (n : ℕ) : AnalyticOnNhd ℂ (natWamNum n) Set.univ := by
  have hfun : natWamNum n = fun z : ℂ ↦ ∑ p ∈ n.primeFactors,
      (n.factorization p : ℂ) * Complex.exp (z * (Real.log (Real.log (p : ℝ)) : ℂ)) :=
    funext fun z ↦ Finset.sum_congr rfl fun p hp ↦ by
      have hpos := log_prime_pos_pl (Nat.prime_of_mem_primeFactors hp)
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
        ← Complex.ofReal_log hpos.le, mul_comm z]
  rw [hfun]
  exact Finset.analyticOnNhd_fun_sum _ fun _ _ ↦
    analyticOnNhd_const.mul (analyticOnNhd_id.mul analyticOnNhd_const).cexp

/-- **Shifted-sector Phragmén–Lindelöf bound (`4_Numerical.tex:345-347`)**: for
`3 ≤ n.primeFactors.card`, `1 ≤ a`, and `aCrit n < s₀.re`, the shifted function
`w ↦ natWam n (s₀ + w)` satisfies the hypotheses of `phragmenLindelof_sector` on
`G = openPolarSector (-(π / (2 * a))) (π / (2 * a))` with boundary constant
`M = wamUpperBound n s₀.re`, yielding `‖natWam n (s₀ + w)‖ ≤ wamUpperBound n s₀.re` for all
`w ∈ G`. -/
theorem norm_natWam_shifted_le_of_phragmenLindelof {n : ℕ} (hn : 3 ≤ n.primeFactors.card)
    {a : ℝ} (ha : 1 ≤ a) {s₀ : ℂ} (hs₀ : aCrit n < s₀.re) :
    let G := Complex.openPolarSector (-(Real.pi / (2 * a))) (Real.pi / (2 * a))
    let f : ℂ → ℂ := fun w ↦ natWam n (s₀ + w)
    DifferentiableOn ℂ f G ∧
      (∀ w ∈ frontier G, Filter.IsBoundedUnder (· ≤ ·) (𝓝[G] w) (fun z ↦ ‖f z‖) ∧
        Filter.limsup (fun z ↦ ‖f z‖) (𝓝[G] w) ≤ wamUpperBound n s₀.re) ∧
      (∃ P > 0, ∃ b > 0, b < a ∧ ∃ R₀ : ℝ, ∀ w ∈ G,
        R₀ ≤ ‖w‖ → ‖f w‖ ≤ P * Real.exp (‖w‖ ^ b)) ∧
      (∀ w ∈ G, ‖f w‖ ≤ wamUpperBound n s₀.re) := by
  intro G f
  have hpi_lt : -(Real.pi / (2 * a)) < Real.pi / (2 * a) := by
    have hpos : 0 < Real.pi / (2 * a) := by positivity
    linarith
  have hcl_G : closure G =
      Complex.closedPolarSector (-(Real.pi / (2 * a))) (Real.pi / (2 * a)) :=
    Complex.closure_openPolarSector hpi_lt
  have hden_ne : ∀ w ∈ closure G, natWamDenom n (s₀ + w) ≠ 0 := fun w hw ↦
    natWamDenom_ne_zero_of_aCrit_lt hn (by
      rw [Complex.add_re]
      linarith [re_nonneg_of_mem_closedPolarSector ha (hcl_G ▸ hw)])
  have hf_diff : DifferentiableOn ℂ f G := fun w hw ↦ by
    have hnum_at : DifferentiableAt ℂ (fun z ↦ natWamNum n (s₀ + z)) w :=
      ((analyticOnNhd_natWamNum n (s₀ + w) trivial).differentiableAt).comp w
        ((differentiableAt_const s₀).add differentiableAt_id)
    have hden_at : DifferentiableAt ℂ (fun z ↦ natWamDenom n (s₀ + z)) w :=
      ((analyticOnNhd_natWamDenom n (s₀ + w) trivial).differentiableAt).comp w
        ((differentiableAt_const s₀).add differentiableAt_id)
    exact (hnum_at.div hden_at (hden_ne w (subset_closure hw))).differentiableWithinAt
  have hf_le : ∀ w ∈ closure G, ‖f w‖ ≤ wamUpperBound n s₀.re := fun w hw ↦ by
    have hw_re : 0 ≤ w.re := re_nonneg_of_mem_closedPolarSector ha (hcl_G ▸ hw)
    have hadd_re : aCrit n < (s₀ + w).re := by rw [Complex.add_re]; linarith
    have hle1 : ‖f w‖ ≤ wamUpperBound n (s₀ + w).re := norm_natWam_le_wamUpperBound hn hadd_re
    rcases eq_or_lt_of_le hw_re with h0 | hpos
    · have heq : (s₀ + w).re = s₀.re := by rw [Complex.add_re, ← h0, add_zero]
      rwa [heq] at hle1
    · have hlt : s₀.re < (s₀ + w).re := by rw [Complex.add_re]; linarith
      exact hle1.trans (wamUpperBound_strictAntiOn hn hs₀ hadd_re hlt).le
  have hf_bd : ∀ w ∈ frontier G, Filter.IsBoundedUnder (· ≤ ·) (𝓝[G] w) (fun z ↦ ‖f z‖) ∧
      Filter.limsup (fun z ↦ ‖f z‖) (𝓝[G] w) ≤ wamUpperBound n s₀.re := fun w hw ↦ by
    have hev : ∀ᶠ z in 𝓝[G] w, ‖f z‖ ≤ wamUpperBound n s₀.re :=
      eventually_nhdsWithin_of_forall fun z hz ↦ hf_le z (subset_closure hz)
    have hne : (𝓝[G] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hw)
    have hco : Filter.IsCoboundedUnder (· ≤ ·) (𝓝[G] w) (fun z ↦ ‖f z‖) :=
      ⟨0, fun b hb ↦ by
        rw [Filter.eventually_map] at hb
        obtain ⟨z, hz⟩ := hb.exists
        exact (norm_nonneg (f z)).trans hz⟩
    exact ⟨⟨wamUpperBound n s₀.re, hev⟩, Filter.limsup_le_of_le hco hev⟩
  have hf_growth : ∃ P > 0, ∃ b > 0, b < a ∧ ∃ R₀ : ℝ, ∀ w ∈ G,
      R₀ ≤ ‖w‖ → ‖f w‖ ≤ P * Real.exp (‖w‖ ^ b) := by
    refine ⟨max (wamUpperBound n s₀.re) 1, by positivity, 1 / 4, by norm_num, by linarith, 0,
      fun w hw _ ↦ ?_⟩
    have h1 : ‖f w‖ ≤ max (wamUpperBound n s₀.re) 1 :=
      (hf_le w (subset_closure hw)).trans (le_max_left _ _)
    have h2 : 1 ≤ Real.exp (‖w‖ ^ ((1 : ℝ) / 4)) :=
      Real.one_le_exp (Real.rpow_nonneg (norm_nonneg w) _)
    calc ‖f w‖ ≤ max (wamUpperBound n s₀.re) 1 * 1 := by simpa using h1
      _ ≤ max (wamUpperBound n s₀.re) 1 * Real.exp (‖w‖ ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  refine ⟨hf_diff, hf_bd, hf_growth,
    phragmenLindelof_sector (by linarith) hf_diff hf_bd hf_growth⟩

/-- **Strict weakness of Phragmén–Lindelöf (`4_Numerical.tex:347`)**: on the interior of the
shifted sector `G` (`1 ≤ a`, `aCrit n < s₀.re`), direct evaluation gives
`‖natWam n (s₀ + w)‖ ≤ wamUpperBound n (s₀ + w).re < wamUpperBound n s₀.re`. -/
theorem norm_natWam_lt_wamUpperBound_of_sector {n : ℕ} (hn : 3 ≤ n.primeFactors.card)
    {a : ℝ} (ha : 1 ≤ a) {s₀ w : ℂ} (hs₀ : aCrit n < s₀.re)
    (hw : w ∈ Complex.openPolarSector (-(Real.pi / (2 * a))) (Real.pi / (2 * a))) :
    ‖natWam n (s₀ + w)‖ ≤ wamUpperBound n (s₀ + w).re ∧
      wamUpperBound n (s₀ + w).re < wamUpperBound n s₀.re := by
  have hw_pos : 0 < w.re := re_pos_of_mem_openPolarSector ha hw
  have hadd : aCrit n < (s₀ + w).re := by rw [Complex.add_re]; linarith
  exact ⟨norm_natWam_le_wamUpperBound hn hadd,
    wamUpperBound_strictAntiOn hn hs₀ hadd (by rw [Complex.add_re]; linarith)⟩

/-- **Boundary holomorphicity constraint (`4_Numerical.tex:345`)**: for `a = 1` (so the shifted
sector is the open half-plane `{z : s₀.re < z.re}`), if `s₀.re < aCrit n` (and `n` satisfies
`3 ≤ n.primeFactors.card`, is not a squarefree power, and has `ℚ`-linearly independent
`log log p`), then `s₀ + G` already contains a pole of `natWam n`. -/
theorem exists_pole_in_shifted_halfPlane_of_lt_aCrit {n : ℕ} (hn : 3 ≤ n.primeFactors.card)
    (hnot : ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, n.factorization p ≠ n.factorization q)
    (hlin : LinearIndependent ℚ (fun p : n.primeFactors ↦ Real.log (Real.log (p.1 : ℝ))))
    {s₀ : ℂ} (hs₀ : s₀.re < aCrit n) :
    ∃ w ∈ Complex.openPolarSector (-(Real.pi / 2)) (Real.pi / 2),
      natWamDenom n (s₀ + w) = 0 ∧ natWamNum n (s₀ + w) ≠ 0 := by
  obtain ⟨s, hs_gt, _, hden, hnum⟩ := exists_pole_near_aCrit hn hnot hlin (sub_pos.mpr hs₀)
  refine ⟨s - s₀, ?_, by simpa [add_sub_cancel] using hden, by simpa [add_sub_cancel] using hnum⟩
  have hre : 0 < (s - s₀).re := by rw [Complex.sub_re]; linarith
  have hne : s - s₀ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre; linarith
  have heq : Complex.openPolarSector (-(Real.pi / 2)) (Real.pi / 2) =
      Complex.openPolarSector (-(Real.pi / (2 * 1))) (Real.pi / (2 * 1)) := by
    simp [mul_one]
  rw [heq, openPolarSector_half_pi_div_eq (by norm_num : (1 : ℝ) / 2 ≤ 1)]
  exact ⟨hne, by simpa using Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)⟩

end Papers.arxiv_2510_06993

end
