module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rod Halburd, Risto Korhonen, Yan Liu,
   Techheang Meng, "On the extension of analytic solutions of first-order difference equations",
   arXiv:2502.03955, https://arxiv.org/abs/2502.03955, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130336. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2502_03955.BranchedSlitCore
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Convex

/-!
# Across-Cut Continuation, Claims 3–4, and Inductive `2^m` Branched Sheets

Formalization of the analytic continuation across the slit complement, Claims 3–4, and the
inductive binary tree of `2^m` sheets (`HalburdKLM.tex:688-870`) for `arXiv:2502.03955v1`,
proved under standard Lean axioms:

- **Across-cut continuation & Claim 3**: `hZero_analytic_continuation_across_cut`
  and `claim3_ne_of_eqOn_slitRight`.
- **Branch-point nonvanishing sequences `d_n`, `e_n` and Claim 4**: `IsDNSeq`, `IsSheetZeroSeq`,
  `isDNSeq_im_ne_zero`, `claim4_sheetZeroSeq_im_ne_zero`, `claim4_sheetZeroSeq_add_ne_zero`.
- **Inductive binary tree of `2^m` sheets**: `SheetTag`, `sheetDomain`, `sheetFn`, parent/sibling
  relations, zero-value injectivity, cardinality `2^m`, named sheets `h₁₀`, `h₁₁`, `h₁₀₀`, ...,
  functional equations `(7.20)`–`(7.21)`, and branch-point sets `branchSet`.
-/

public section

namespace Papers.arxiv_2502_03955

open Complex Filter Metric Set Topology

section AcrossCutAndClaim3

private lemma exists_sqrt_on_ball_of_ne_zero {c : ℂ} {r : ℝ} (hr : 0 < r) {Φ : ℂ → ℂ}
    (hΦ : AnalyticOnNhd ℂ Φ (Metric.ball c r)) (hΦc : Φ c ≠ 0) :
    ∃ δ > 0, δ ≤ r ∧ ∃ S : ℂ → ℂ, AnalyticOnNhd ℂ S (Metric.ball c δ) ∧
      (∀ w ∈ Metric.ball c δ, S w ^ 2 = Φ w) ∧ (∀ w ∈ Metric.ball c δ, S w ≠ 0) := by
  have hcont : ContinuousAt (fun w ↦ (Φ w / Φ c).re) c :=
    Complex.continuous_re.continuousAt.comp
      (((hΦ c (Metric.mem_ball_self hr)).continuousAt).div_const (Φ c))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (lt_mem_nhds (by simp [div_self hΦc] : (0 : ℝ) < (Φ c / Φ c).re)))
  let δ := min r δ₀
  have hδ_pos : 0 < δ := lt_min hr hδ₀_pos
  let s₀ := Complex.exp ((1 / 2 : ℂ) * Complex.log (Φ c))
  have hs₀_sq : s₀ ^ 2 = Φ c := by
    dsimp only [s₀]; rw [← Complex.exp_nat_mul]
    simpa [show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log (Φ c)) = Complex.log (Φ c) by
      push_cast; ring] using Complex.exp_log hΦc
  refine ⟨δ, hδ_pos, min_le_left _ _,
    fun w ↦ s₀ * Complex.exp ((1 / 2 : ℂ) * Complex.log (Φ w / Φ c)), ?_, ?_,
    fun _ _ ↦ mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)⟩
  · intro w hw
    have hw_r : w ∈ Metric.ball c r := Metric.ball_subset_ball (min_le_left _ _) hw
    have hw_re : 0 < (Φ w / Φ c).re := hδ₀ (Metric.ball_subset_ball (min_le_right _ _) hw)
    exact analyticAt_const.mul ((analyticAt_const.mul
      (((hΦ w hw_r).div analyticAt_const hΦc).clog
        (Complex.mem_slitPlane_iff.mpr (Or.inl hw_re)))).cexp)
  · intro w hw
    have hw_re : 0 < (Φ w / Φ c).re := hδ₀ (Metric.ball_subset_ball (min_le_right _ _) hw)
    have hdiv_ne : Φ w / Φ c ≠ 0 := fun hz ↦ by
      rw [hz, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
    rw [mul_pow, hs₀_sq, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log (Φ w / Φ c)) =
        Complex.log (Φ w / Φ c) by push_cast; ring,
      Complex.exp_log hdiv_ne, mul_div_cancel₀ _ hΦc]


private lemma exists_sqrt_lift_halfBall {lam : ℝ} (h0 : 0 < lam)
    {B_fn P_parent G : ℂ → ℂ} {H : Set ℂ} (hH_open : IsOpen H)
    (hH_lam : ∀ w : ℂ, w ∈ H → (lam : ℂ) * w ∈ H)
    {x δ₁ r_dom : ℝ} (hδ₁_pos : 0 < δ₁)
    (hBH_conn : ∀ d > 0, IsPreconnected (Metric.ball (x : ℂ) d ∩ H))
    (hBH_ne : ∀ d > 0, (Metric.ball (x : ℂ) d ∩ H).Nonempty)
    (hH_dom : H ⊆ slitRight r_dom)
    (hB_an : AnalyticOnNhd ℂ B_fn (slitRight r_dom))
    (hB_eq : ∀ w ∈ slitRight r_dom,
      B_fn w ^ 2 + (lam : ℂ) * B_fn w = P_parent ((lam : ℂ) * w))
    (hG_an : AnalyticOnNhd ℂ G (Metric.ball ((lam * x : ℝ) : ℂ) δ₁))
    (hG_eq : Set.EqOn G P_parent (Metric.ball ((lam * x : ℝ) : ℂ) δ₁ ∩ H))
    (hG_ne : G ((lam : ℂ) * (x : ℂ)) + (lam : ℂ) ^ 2 / 4 ≠ 0) :
    ∃ δ > 0, ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball (x : ℂ) δ) ∧
      Set.EqOn F B_fn (Metric.ball (x : ℂ) δ ∩ H) := by
  let δ₀ : ℝ := δ₁ / lam
  have hδ₀_pos : 0 < δ₀ := div_pos hδ₁_pos h0
  have hmaps : Set.MapsTo (fun w : ℂ ↦ (lam : ℂ) * w) (Metric.ball (x : ℂ) δ₀)
      (Metric.ball ((lam * x : ℝ) : ℂ) δ₁) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    rw [Complex.ofReal_mul, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact (mul_lt_mul_of_pos_left hw h0).trans_eq (mul_div_cancel₀ δ₁ h0.ne')
  let Φ : ℂ → ℂ := fun w ↦ G ((lam : ℂ) * w) + (lam : ℂ) ^ 2 / 4
  have hΦ_an : AnalyticOnNhd ℂ Φ (Metric.ball (x : ℂ) δ₀) :=
    (hG_an.comp (analyticOnNhd_const.mul analyticOnNhd_id) hmaps).add analyticOnNhd_const
  obtain ⟨δ, hδ_pos, hδ_le, S, hS_an, hS_sq, hS_ne⟩ :=
    exists_sqrt_on_ball_of_ne_zero hδ₀_pos hΦ_an (by simpa [Φ] using hG_ne)
  obtain ⟨z₀, hz₀_ball, hz₀_H⟩ := hBH_ne δ hδ_pos
  have hBz₀_sq : (B_fn z₀ + (lam : ℂ) / 2) ^ 2 = S z₀ ^ 2 := by
    rw [hS_sq z₀ hz₀_ball]; dsimp only [Φ]
    rw [hG_eq ⟨hmaps (Metric.ball_subset_ball hδ_le hz₀_ball), hH_lam z₀ hz₀_H⟩,
      ← hB_eq z₀ (hH_dom hz₀_H)]
    ring
  let σ : ℂ := if B_fn z₀ + (lam : ℂ) / 2 = S z₀ then 1 else -1
  have hσ_eq : B_fn z₀ + (lam : ℂ) / 2 = σ * S z₀ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hBz₀_sq with hpos | hneg
    · simp [σ, hpos]
    · by_cases hpos : B_fn z₀ + (lam : ℂ) / 2 = S z₀ <;> simp [σ, hpos, hneg]
  let F : ℂ → ℂ := fun w ↦ σ * S w - (lam : ℂ) / 2
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball (x : ℂ) δ) :=
    (analyticOnNhd_const.mul hS_an).sub analyticOnNhd_const
  refine ⟨δ, hδ_pos, F, hF_an, ?_⟩
  refine (hF_an.mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hB_an.mono (Set.inter_subset_right.trans hH_dom)) (hBH_conn δ hδ_pos) ⟨hz₀_ball, hz₀_H⟩ ?_
  have hsum_ne : (F z₀ + (lam : ℂ) / 2) + (B_fn z₀ + (lam : ℂ) / 2) ≠ 0 := by
    have hFz₀ : F z₀ + (lam : ℂ) / 2 = σ * S z₀ := by dsimp [F]; ring
    rw [hFz₀, hσ_eq, ← two_mul]
    refine mul_ne_zero two_ne_zero (mul_ne_zero ?_ (hS_ne z₀ hz₀_ball))
    dsimp [σ]; split_ifs <;> norm_num
  have hcont : ContinuousAt (fun w ↦ (F w + (lam : ℂ) / 2) + (B_fn w + (lam : ℂ) / 2)) z₀ :=
    ((hF_an z₀ hz₀_ball).continuousAt.add continuousAt_const).add
      ((hB_an z₀ (hH_dom hz₀_H)).continuousAt.add continuousAt_const)
  filter_upwards [(Metric.isOpen_ball.inter hH_open).mem_nhds ⟨hz₀_ball, hz₀_H⟩,
    hcont.eventually_ne hsum_ne] with w ⟨hw_ball, hw_H⟩ hne
  have hsq_w : (F w + (lam : ℂ) / 2) ^ 2 = (B_fn w + (lam : ℂ) / 2) ^ 2 := by
    have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have hFw_eq : F w + (lam : ℂ) / 2 = σ * S w := by dsimp [F]; ring
    rw [hFw_eq, mul_pow, hσ_sq, one_mul, hS_sq w hw_ball]
    dsimp only [Φ]
    rw [hG_eq ⟨hmaps (Metric.ball_subset_ball hδ_le hw_ball), hH_lam w hw_H⟩,
      ← hB_eq w (hH_dom hw_H)]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hsq_w :
    (F w - B_fn w) * ((F w + (lam : ℂ) / 2) + (B_fn w + (lam : ℂ) / 2)) = 0)).resolve_right hne)

private lemma halfPlane_props {lam : ℝ} (h0 : 0 < lam) (upper : Bool) :
    let H : Set ℂ := if upper then {w : ℂ | 0 < w.im} else {w : ℂ | w.im < 0}
    IsOpen H ∧ (∀ w ∈ H, (lam : ℂ) * w ∈ H) ∧
      (∀ (x d : ℝ), 0 < d → IsPreconnected (Metric.ball (x : ℂ) d ∩ H)) ∧
      (∀ (x d : ℝ), 0 < d → (Metric.ball (x : ℂ) d ∩ H).Nonempty) ∧
      (∀ r : ℝ, H ⊆ slitRight r) := by
  cases upper
  · refine ⟨isOpen_lt Complex.continuous_im continuous_const,
      fun w hw ↦ by simpa [Complex.mul_im] using mul_neg_of_pos_of_neg h0 hw,
      fun x d _ ↦ ((convex_ball (x : ℂ) d).inter (convex_halfSpace_im_lt 0)).isPreconnected,
      fun x d hd ↦ ?_, fun r w hw ↦ mem_slitRight_iff.mpr (Or.inl hw.ne)⟩
    refine ⟨(x : ℂ) - ((d / 2 : ℝ) : ℂ) * Complex.I, ?_, by simp [hd]⟩
    rw [Metric.mem_ball, dist_eq_norm, show (x : ℂ) - ((d / 2 : ℝ) : ℂ) * Complex.I - (x : ℂ) =
      -(((d / 2 : ℝ) : ℂ) * Complex.I) by ring, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hd).le, Complex.norm_I, mul_one]
    exact half_lt_self hd
  · refine ⟨isOpen_lt continuous_const Complex.continuous_im,
      fun w hw ↦ by simpa [Complex.mul_im] using mul_pos h0 hw,
      fun x d _ ↦ ((convex_ball (x : ℂ) d).inter (convex_halfSpace_im_gt 0)).isPreconnected,
      fun x d hd ↦ ?_, fun r w hw ↦ mem_slitRight_iff.mpr (Or.inl hw.ne')⟩
    refine ⟨(x : ℂ) + ((d / 2 : ℝ) : ℂ) * Complex.I, ?_, by simp [hd]⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hd).le, Complex.norm_I, mul_one]
    exact half_lt_self hd

private lemma exists_hZero_halfBall_continuation {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {H : Set ℂ} (hH_open : IsOpen H) (hH_lam : ∀ w ∈ H, (lam : ℂ) * w ∈ H)
    (hBH_conn : ∀ (x d : ℝ), 0 < d → IsPreconnected (Metric.ball (x : ℂ) d ∩ H))
    (hBH_ne : ∀ (x d : ℝ), 0 < d → (Metric.ball (x : ℂ) d ∩ H).Nonempty)
    (hH_slit : H ⊆ slitRight (rHat lam h0 h1)) :
    ∀ (n : ℕ) (x : ℝ), rHat lam h0 h1 < x → lam ^ n * x < rHat lam h0 h1 →
      (x : ℂ) ∉ branchSet lam h0 h1 0 →
      ∃ δ > 0, ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball (x : ℂ) δ) ∧
        Set.EqOn F (hZero lam h0 h1) (Metric.ball (x : ℂ) δ ∩ H) := by
  let r := rHat lam h0 h1
  have hr_pos : 0 < r := rHat_pos h0 h1
  intro n
  induction n with
  | zero => intro x hrx hxr; exfalso; rw [pow_zero, one_mul] at hxr; linarith
  | succ n ih =>
    intro x hrx hpow hx_not
    by_cases hlt : lam * x < r
    · have hlx_mem : ((lam * x : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg h0.le (hr_pos.le.trans hrx.le))]
        exact hlt
      obtain ⟨δ₁, hδ₁_pos, hball_r⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball _ hlx_mem
      have hG_an : AnalyticOnNhd ℂ (hZero lam h0 h1) (Metric.ball ((lam * x : ℝ) : ℂ) δ₁) :=
        (analyticOnNhd_hZero h0 h1).mono (hball_r.trans (ball_subset_slitRight hr_pos))
      have hG_ne : hZero lam h0 h1 ((lam : ℂ) * (x : ℂ)) + (lam : ℂ) ^ 2 / 4 ≠ 0 := by
        intro hz
        have heq := hZero_analyticContinuation_eq_neg_sq_div_four_imp h0 h1 Metric.isOpen_ball
          (convex_ball _ _).isPreconnected (Set.inter_subset_inter_right _ hH_slit)
          (Metric.isOpen_ball.inter hH_open) (hBH_ne (lam * x) δ₁ hδ₁_pos)
          (Metric.mem_ball_self hδ₁_pos) hG_an (fun _ _ ↦ rfl)
          (by rw [Complex.ofReal_mul]; linear_combination hz)
        have heq' : (lam : ℂ) * (x : ℂ) = (lam : ℂ) * (r : ℂ) := by
          simpa [r, Complex.ofReal_mul] using heq
        have hxr' : x = r := Complex.ofReal_inj.mp
          (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h0.ne') heq')
        linarith
      exact exists_sqrt_lift_halfBall h0 hH_open hH_lam hδ₁_pos (hBH_conn x) (hBH_ne x)
        hH_slit (analyticOnNhd_hZero h0 h1)
        (fun w hw ↦ by rw [hZero_functional_eq h0 h1 w hw]; ring) hG_an (fun _ _ ↦ rfl) hG_ne
    · have hle : r ≤ lam * x := not_lt.mp hlt
      have hne_r : lam * x ≠ r := fun heq ↦ hx_not (mem_branchSet_iff.mpr ⟨1, by
        have h1' : r * lam ^ (-((1 + 0 : ℕ) : ℤ)) = x := by
          rw [Nat.add_zero, Nat.cast_one, zpow_neg_one]; field_simp [h0.ne']; linarith
        exact congrArg Complex.ofReal h1'⟩)
      have hrlx : r < lam * x := lt_of_le_of_ne hle hne_r.symm
      have hlx_not : ((lam * x : ℝ) : ℂ) ∉ branchSet lam h0 h1 0 := fun hmem ↦ by
        obtain ⟨k, hk⟩ := mem_branchSet_iff.mp hmem
        have hk' := Complex.ofReal_inj.mp hk
        refine hx_not (mem_branchSet_iff.mpr ⟨k + 1, congrArg Complex.ofReal ?_⟩)
        rw [Nat.add_zero] at hk' ⊢
        have hpow_split : rHat lam h0 h1 * lam ^ (-((k + 1 : ℕ) : ℤ)) =
            (rHat lam h0 h1 * lam ^ (-(k : ℤ))) * lam⁻¹ := by
          rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ h0.ne', zpow_neg_one]; ring
        rw [hpow_split, hk']; field_simp [h0.ne']
      obtain ⟨δ₁, hδ₁_pos, G, hG_an, hG_eq⟩ :=
        ih (lam * x) hrlx (by rw [pow_succ, mul_assoc] at hpow; exact hpow) hlx_not
      have hG_ne : G ((lam : ℂ) * (x : ℂ)) + (lam : ℂ) ^ 2 / 4 ≠ 0 := by
        intro hz
        have heq := hZero_analyticContinuation_eq_neg_sq_div_four_imp h0 h1 Metric.isOpen_ball
          (convex_ball _ _).isPreconnected (Set.inter_subset_inter_right _ hH_slit)
          (Metric.isOpen_ball.inter hH_open) (hBH_ne (lam * x) δ₁ hδ₁_pos)
          (Metric.mem_ball_self hδ₁_pos) hG_an hG_eq
          (by rw [Complex.ofReal_mul]; linear_combination hz)
        have heq' : (lam : ℂ) * (x : ℂ) = (lam : ℂ) * (r : ℂ) := by
          simpa [r, Complex.ofReal_mul] using heq
        have hxr' : x = r := Complex.ofReal_inj.mp
          (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h0.ne') heq')
        linarith
      exact exists_sqrt_lift_halfBall h0 hH_open hH_lam hδ₁_pos (hBH_conn x) (hBH_ne x)
        hH_slit (analyticOnNhd_hZero h0 h1)
        (fun w hw ↦ by rw [hZero_functional_eq h0 h1 w hw]; ring) hG_an hG_eq hG_ne

/-- Claim 2, across-cut continuation (`HalburdKLM.tex:688-696`): at every `x₀ > rHat` outside
`branchSet lam h0 h1 0`, `h₀` extends analytically across `(x₀ : ℂ)` from both the upper and
lower half-planes. -/
theorem hZero_analytic_continuation_across_cut {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {x₀ : ℝ} (hx₀ : rHat lam h0 h1 < x₀) (hx₀_not : (x₀ : ℂ) ∉ branchSet lam h0 h1 0) :
    ∃ δ > 0, ∃ F_upper F_lower : ℂ → ℂ,
      AnalyticOnNhd ℂ F_upper (Metric.ball (x₀ : ℂ) δ) ∧
      AnalyticOnNhd ℂ F_lower (Metric.ball (x₀ : ℂ) δ) ∧
      Set.EqOn F_upper (hZero lam h0 h1) (Metric.ball (x₀ : ℂ) δ ∩ {w : ℂ | 0 < w.im}) ∧
      Set.EqOn F_lower (hZero lam h0 h1) (Metric.ball (x₀ : ℂ) δ ∩ {w : ℂ | w.im < 0}) := by
  have hx₀_pos : 0 < x₀ := (rHat_pos h0 h1).trans hx₀
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (rHat_pos h0 h1) hx₀_pos) h1
  have hpow : lam ^ n * x₀ < rHat lam h0 h1 := by
    have h1' := mul_lt_mul_of_pos_right hn hx₀_pos
    rwa [div_mul_cancel₀ _ hx₀_pos.ne'] at h1'
  have hu := halfPlane_props h0 true
  have hl := halfPlane_props h0 false
  obtain ⟨δu, hδu, Fu, hFu_an, hFu_eq⟩ := exists_hZero_halfBall_continuation h0 h1 hu.1 hu.2.1
    hu.2.2.1 hu.2.2.2.1 (hu.2.2.2.2 _) n x₀ hx₀ hpow hx₀_not
  obtain ⟨δl, hδl, Fl, hFl_an, hFl_eq⟩ := exists_hZero_halfBall_continuation h0 h1 hl.1 hl.2.1
    hl.2.2.1 hl.2.2.2.1 (hl.2.2.2.2 _) n x₀ hx₀ hpow hx₀_not
  refine ⟨min δu δl, lt_min hδu hδl, Fu, Fl,
    hFu_an.mono (Metric.ball_subset_ball (min_le_left _ _)),
    hFl_an.mono (Metric.ball_subset_ball (min_le_right _ _)),
    hFu_eq.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_left _ _))),
    hFl_eq.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_right _ _)))⟩

private lemma not_analytic_eqOn_hZero_slitRight {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {U : Set ℂ} (hU_open : IsOpen U) {F : ℂ → ℂ} (hF_an : AnalyticOnNhd ℂ F U)
    (hF_eq : Set.EqOn F (hZero lam h0 h1) (U ∩ slitRight (rHat lam h0 h1))) :
    U ⊆ slitRight (rHat lam h0 h1) := by
  let r := rHat lam h0 h1
  have hr_pos : 0 < r := rHat_pos h0 h1
  intro z₀ hz₀U
  by_contra hz₀_not
  rw [mem_slitRight_iff, not_or, not_ne_iff, not_lt] at hz₀_not
  rcases hz₀_not with ⟨him0, hre_ge⟩
  let x₀ : ℝ := z₀.re
  have hz₀_eq : z₀ = (x₀ : ℂ) := Complex.ext rfl him0
  rw [hz₀_eq] at hz₀U
  by_cases hbr : (x₀ : ℂ) ∈ branchSet lam h0 h1 0
  · exact hZero_not_analytic_at_branchSet h0 h1 hbr hU_open hz₀U hF_an
      (hF_eq.mono (Set.inter_subset_inter_right _
        (fun _ hw ↦ mem_slitRight_iff.mpr (Or.inl hw.ne'))))
  · have hrx : r < x₀ := lt_of_le_of_ne hre_ge
      fun heq ↦ hbr (mem_branchSet_iff.mpr ⟨0, by simp [r, ← heq]⟩)
    obtain ⟨δ, hδ_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open (x₀ : ℂ) hz₀U
    have hne : ∃ n : ℕ, lam ^ n * x₀ < r := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hr_pos (by linarith : 0 < x₀)) h1
      refine ⟨n, ?_⟩
      have h1' := mul_lt_mul_of_pos_right hn (by linarith : 0 < x₀)
      rwa [div_mul_cancel₀ _ (by linarith : x₀ ≠ 0)] at h1'
    let k0 := Nat.find hne
    have hk0_lt : lam ^ k0 * x₀ < r := Nat.find_spec hne
    have hk0_pos : 0 < k0 := by
      by_contra h0'; have hk0 : k0 = 0 := Nat.eq_zero_of_not_pos h0'
      rw [hk0, pow_zero, one_mul] at hk0_lt; linarith
    let k := k0 - 1
    have hk_ge : r ≤ lam ^ k * x₀ := not_lt.mp (Nat.find_min hne (Nat.sub_lt hk0_pos Nat.one_pos))
    have hk_lt : lam ^ (k + 1) * x₀ < r := by
      simpa [k, Nat.sub_add_cancel hk0_pos] using hk0_lt
    have hk_gt : r < lam ^ k * x₀ := lt_of_le_of_ne hk_ge fun heq ↦
      hbr (mem_branchSet_iff.mpr ⟨k, congrArg Complex.ofReal (by
        dsimp only [r] at heq
        rw [Nat.add_zero, zpow_neg, zpow_natCast, heq]; field_simp [h0.ne'])⟩)
    let y₀ : ℝ := lam ^ k * x₀
    let δk : ℝ := lam ^ k * δ
    have hδk_pos : 0 < δk := mul_pos (pow_pos h0 k) hδ_pos
    have hiter_ball : Set.MapsTo (fun z : ℂ ↦ z / (lam : ℂ) ^ k)
        (Metric.ball (y₀ : ℂ) δk) (Metric.ball (x₀ : ℂ) δ) := fun z hz ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have hlamk_ne : (lam : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr h0.ne')
      rw [show z / (lam : ℂ) ^ k - (x₀ : ℂ) = (z - (y₀ : ℂ)) / (lam : ℂ) ^ k by
        dsimp only [y₀]; push_cast; field_simp [hlamk_ne],
        norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0.le,
        div_lt_iff₀ (pow_pos h0 k)]
      simpa [δk, mul_comm] using hz
    let Gk : ℂ → ℂ := iterSq lam k F
    have hGk_an : AnalyticOnNhd ℂ Gk (Metric.ball (y₀ : ℂ) δk) :=
      (analyticOnNhd_iterSq h0 k (hF_an.mono hball_U)).mono hiter_ball
    have hGk_im_ne : ∀ z ∈ Metric.ball (y₀ : ℂ) δk, z.im ≠ 0 → Gk z = hZero lam h0 h1 z := by
      intro z hz hzim
      have hz_div_slit : z / (lam : ℂ) ^ k ∈ slitRight r := mem_slitRight_iff.mpr (Or.inl (by
        rw [← Complex.ofReal_pow, Complex.div_ofReal_im]
        exact div_ne_zero hzim (pow_ne_zero k h0.ne')))
      have hz_eq : z = (lam : ℂ) ^ k * (z / (lam : ℂ) ^ k) :=
        (mul_div_cancel₀ _ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr h0.ne'))).symm
      dsimp only [Gk]
      rw [hz_eq, iterSq_eq_of_eq h0 k (hF_eq ⟨hball_U (hiter_ball hz), hz_div_slit⟩),
        (iterSq_hZero_pow_mul h0 h1 k hz_div_slit).1]
    have ht_pos : Tendsto (fun t : ℝ ↦ (y₀ : ℂ) + (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (y₀ : ℂ)) := by
      simpa using tendsto_const_nhds.add
        (((continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mul
          tendsto_const_nhds).mono_left nhdsWithin_le_nhds)
    have ht_neg : Tendsto (fun t : ℝ ↦ (y₀ : ℂ) - (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (y₀ : ℂ)) := by
      simpa using tendsto_const_nhds.sub
        (((continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mul
          tendsto_const_nhds).mono_left nhdsWithin_le_nhds)
    have hcont := (hGk_an (y₀ : ℂ) (Metric.mem_ball_self hδk_pos)).continuousAt
    have hGk_conj : Gk (y₀ : ℂ) = star (Gk (y₀ : ℂ)) := by
      have hlim1 := hcont.tendsto.comp ht_pos
      have hlim2 : Tendsto (fun t : ℝ ↦ star (Gk ((y₀ : ℂ) + (t : ℂ) * Complex.I)))
          (𝓝[>] 0) (𝓝 (Gk (y₀ : ℂ))) := by
        refine (hcont.tendsto.comp ht_neg).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hδk_pos] with t ht
        have hbp : (y₀ : ℂ) + (t : ℂ) * Complex.I ∈ Metric.ball (y₀ : ℂ) δk := by
          rw [Metric.mem_ball, dist_eq_norm]
          simpa [Complex.norm_real, Real.norm_of_nonneg ht.1.le] using ht.2
        have hbm : (y₀ : ℂ) - (t : ℂ) * Complex.I ∈ Metric.ball (y₀ : ℂ) δk := by
          rw [Metric.mem_ball, dist_eq_norm]
          simpa [Complex.norm_real, Real.norm_of_nonneg ht.1.le] using ht.2
        have hp_im : ((y₀ : ℂ) + (t : ℂ) * Complex.I).im ≠ 0 := by simp [ht.1.ne']
        have hm_im : ((y₀ : ℂ) - (t : ℂ) * Complex.I).im ≠ 0 := by simp [ht.1.ne']
        have hstar : star ((y₀ : ℂ) + (t : ℂ) * Complex.I) = (y₀ : ℂ) - (t : ℂ) * Complex.I := by
          apply Complex.ext <;> simp
        dsimp only [Function.comp_def]
        rw [hGk_im_ne _ hbp hp_im, hGk_im_ne _ hbm hm_im, ← hstar,
          hZero_conj h0 h1 (mem_slitRight_iff.mpr (Or.inl hp_im))]
      have hlim3 : Tendsto (fun t : ℝ ↦ star (Gk ((y₀ : ℂ) + (t : ℂ) * Complex.I)))
          (𝓝[>] 0) (𝓝 (star (Gk (y₀ : ℂ)))) := (continuous_star.tendsto _).comp hlim1
      exact (tendsto_nhds_unique hlim3 hlim2).symm
    have hGk_im0 : (Gk (y₀ : ℂ)).im = 0 := by
      have := congrArg Complex.im hGk_conj; simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    have hlam_y0 : lam * y₀ < r := by dsimp only [y₀]; rw [← mul_assoc, ← pow_succ']; exact hk_lt
    have hlam_r_lt : lam * r < lam * y₀ := mul_lt_mul_of_pos_left hk_gt h0
    have hlam_y0_nn : 0 ≤ lam * y₀ := mul_nonneg h0.le (hr_pos.le.trans hk_gt.le)
    have hsq_eq : (Gk (y₀ : ℂ) + (lam : ℂ) / 2) ^ 2 =
        gSeries lam (-1) ((lam : ℂ) * (y₀ : ℂ)) + (lam : ℂ) ^ 2 / 4 := by
      let ε₁ := min δk ((r - lam * y₀) / (lam + 1))
      have hε₁_pos : 0 < ε₁ := lt_min hδk_pos (div_pos (by linarith) (by linarith))
      have hlam_ball : (lam : ℂ) * (y₀ : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg hlam_y0_nn]; exact hlam_y0
      have hlimL : Tendsto (fun t : ℝ ↦ (Gk ((y₀ : ℂ) + (t : ℂ) * Complex.I) + (lam : ℂ) / 2) ^ 2)
          (𝓝[>] 0) (𝓝 ((Gk (y₀ : ℂ) + (lam : ℂ) / 2) ^ 2)) :=
        ((hcont.add (continuousAt_const (y := (lam : ℂ) / 2))).pow 2).tendsto.comp ht_pos
      have hlimR : Tendsto
          (fun t : ℝ ↦
            gSeries lam (-1) ((lam : ℂ) * ((y₀ : ℂ) + (t : ℂ) * Complex.I)) + (lam : ℂ) ^ 2 / 4)
          (𝓝[>] 0)
          (𝓝 (gSeries lam (-1) ((lam : ℂ) * (y₀ : ℂ)) + (lam : ℂ) ^ 2 / 4)) :=
        (((analyticOnNhd_gSeries_ball_rHat h0 h1 _ hlam_ball).continuousAt.comp
          ((continuousAt_const (y := (lam : ℂ))).mul continuousAt_id)).add
            (continuousAt_const (y := (lam : ℂ) ^ 2 / 4))).tendsto.comp ht_pos
      refine tendsto_nhds_unique hlimL (hlimR.congr' ?_)
      filter_upwards [Ioo_mem_nhdsGT hε₁_pos] with t ht
      have hp_im : ((y₀ : ℂ) + (t : ℂ) * Complex.I).im ≠ 0 := by simp [ht.1.ne']
      have hbp : (y₀ : ℂ) + (t : ℂ) * Complex.I ∈ Metric.ball (y₀ : ℂ) δk := by
        rw [Metric.mem_ball, dist_eq_norm]
        simpa [Complex.norm_real, Real.norm_of_nonneg ht.1.le] using
          ht.2.trans_le (min_le_left _ _)
      have hlam_p : (lam : ℂ) * ((y₀ : ℂ) + (t : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg h0.le]
        have hnorm_le : ‖(y₀ : ℂ) + (t : ℂ) * Complex.I‖ ≤ y₀ + t :=
          (norm_add_le _ _).trans_eq (by
            rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos.le.trans hk_gt.le), norm_mul,
              Complex.norm_real, Real.norm_of_nonneg ht.1.le, Complex.norm_I, mul_one])
        have hlt1 : lam * (y₀ + t) < r := by
          have ht_lt : t < (r - lam * y₀) / lam :=
            lt_trans (lt_of_lt_of_le ht.2 (min_le_right _ _))
              (div_lt_div_of_pos_left (by linarith) h0 (by linarith))
          rw [lt_div_iff₀ h0] at ht_lt
          linarith
        exact (mul_le_mul_of_nonneg_left hnorm_le h0.le).trans_lt hlt1
      rw [hGk_im_ne _ hbp hp_im, ← hZero_eqOn_gSeries h0 h1 hlam_p,
        hZero_functional_eq h0 h1 _ (mem_slitRight_iff.mpr (Or.inl hp_im))]
      ring
    have hre_sq : ((Gk (y₀ : ℂ) + (lam : ℂ) / 2) ^ 2).re = ((Gk (y₀ : ℂ)).re + lam / 2) ^ 2 := by
      simp [sq, hGk_im0]
    have hre_rhs : (gSeries lam (-1) ((lam : ℂ) * (y₀ : ℂ)) + (lam : ℂ) ^ 2 / 4).re < 0 := by
      have hsq_re : ((lam : ℂ) ^ 2 / 4).re = lam ^ 2 / 4 := by
        rw [show (lam : ℂ) ^ 2 / 4 = ((lam ^ 2 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
      rw [← Complex.ofReal_mul, Complex.add_re, hsq_re]
      have hstrict := strictAntiOn_re_gSeries_Ico h0 h1
        ⟨mul_nonneg h0.le hr_pos.le, hlam_r_lt.trans hlam_y0⟩ ⟨hlam_y0_nn, hlam_y0⟩ hlam_r_lt
      have hg_r := gSeries_lam_mul_rHat h0 h1
      rw [← Complex.ofReal_mul] at hg_r
      have hre_r : (gSeries lam (-1) ((lam * r : ℝ) : ℂ)).re = -(lam ^ 2 / 4) := by
        rw [hg_r, show -(lam : ℂ) ^ 2 / 4 = ((-(lam ^ 2 / 4) : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re]
      linarith
    have := congrArg Complex.re hsq_eq; rw [hre_sq] at this
    linarith [sq_nonneg ((Gk (y₀ : ℂ)).re + lam / 2)]

/-- Analytic continuations of `h₀` and `h₁` on open sets agreeing with `h₀, h₁` on
`Uᵢ ∩ slitRight rHat` never agree (`HalburdKLM.tex:828-831`). -/
theorem claim3_ne_of_eqOn_slitRight {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {v₀ v₁ : ℂ}
    {U₀ U₁ : Set ℂ} (hU₀_open : IsOpen U₀) (hU₁_open : IsOpen U₁)
    (hv₀ : v₀ ∈ U₀) (hv₁ : v₁ ∈ U₁)
    {F₀ F₁ : ℂ → ℂ} (hF₀ : AnalyticOnNhd ℂ F₀ U₀) (hF₁ : AnalyticOnNhd ℂ F₁ U₁)
    (hF₀_eq : Set.EqOn F₀ (hZero lam h0 h1) (U₀ ∩ slitRight (rHat lam h0 h1)))
    (hF₁_eq : Set.EqOn F₁ (hOne lam h0 h1) (U₁ ∩ slitRight (rHat lam h0 h1))) :
    F₀ v₀ ≠ F₁ v₁ := by
  intro heq
  have hU₀_sub := not_analytic_eqOn_hZero_slitRight h0 h1 hU₀_open hF₀ hF₀_eq
  have hF₁_eq' : Set.EqOn (fun w ↦ -(lam : ℂ) - F₁ w) (hZero lam h0 h1)
      (U₁ ∩ slitRight (rHat lam h0 h1)) := fun w hw ↦ by
    dsimp only; rw [hF₁_eq hw, hOne_apply]; ring
  have hU₁_sub := not_analytic_eqOn_hZero_slitRight h0 h1 hU₁_open
    (analyticOnNhd_const.sub hF₁) hF₁_eq'
  rw [hF₀_eq ⟨hv₀, hU₀_sub hv₀⟩, hF₁_eq ⟨hv₁, hU₁_sub hv₁⟩] at heq
  exact hZero_ne_hOne_of_mem_slitRight h0 h1 (hU₀_sub hv₀) (hU₁_sub hv₁) heq


end AcrossCutAndClaim3


section SequencesAndClaim4

private lemma im_ne_zero_of_add_ofReal_sq_eq_ofReal_neg {z : ℂ} {a b : ℝ}
    (hsq : (z + (a : ℂ)) ^ 2 = (b : ℂ)) (hb : b < 0) : z.im ≠ 0 := by
  intro him
  have hz : z + (a : ℂ) = ((z.re + a : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  have hre := congrArg Complex.re hsq
  rw [hz, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at hre
  linarith [sq_nonneg (z.re + a)]

private lemma im_ne_zero_of_add_ofReal_sq_im_ne {z : ℂ} {a : ℝ} {w : ℂ}
    (hsq : (z + (a : ℂ)) ^ 2 = w) (hw : w.im ≠ 0) : z.im ≠ 0 := by
  intro him
  have hz : z + (a : ℂ) = ((z.re + a : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  have him' := congrArg Complex.im hsq
  rw [hz, ← Complex.ofReal_pow, Complex.ofReal_im] at him'
  exact hw him'.symm

private lemma add_ofReal_sq_div_four_im (lam : ℝ) (z : ℂ) :
    (z + (lam : ℂ) ^ 2 / 4).im = z.im := by
  rw [Complex.add_im, show (lam : ℂ) ^ 2 / 4 = ((lam ^ 2 / 4 : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_im, add_zero]

/-- Branch-point derivative amplitude sequence `d_n` (`HalburdKLM.tex:699-704`):
`d₀ = lam^2 / 4 - lam / 2` and `(d_{n+1} - (lam^2 / 4 - lam / 2))^2 = d_n`. -/
def IsDNSeq (lam : ℝ) (d : ℕ → ℂ) : Prop :=
  d 0 = (lam : ℂ) ^ 2 / 4 - (lam : ℂ) / 2 ∧
    ∀ n : ℕ, (d (n + 1) - ((lam : ℂ) ^ 2 / 4 - (lam : ℂ) / 2)) ^ 2 = d n

@[simp] theorem isDNSeq_iff {lam : ℝ} {d : ℕ → ℂ} :
    IsDNSeq lam d ↔
      d 0 = (lam : ℂ) ^ 2 / 4 - (lam : ℂ) / 2 ∧
        ∀ n : ℕ, (d (n + 1) - ((lam : ℂ) ^ 2 / 4 - (lam : ℂ) / 2)) ^ 2 = d n :=
  Iff.rfl

/-- For `n ≥ 1`, `(d n).im ≠ 0` (`HalburdKLM.tex:700`). -/
theorem isDNSeq_im_ne_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {d : ℕ → ℂ}
    (hd : IsDNSeq lam d) : ∀ n : ℕ, 1 ≤ n → (d n).im ≠ 0 := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    have hsq : (d (n + 1) + ((-(lam ^ 2 / 4 - lam / 2) : ℝ) : ℂ)) ^ 2 = d n := by
      convert hd.2 n using 2; push_cast; ring
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · rw [hd.1, show (lam : ℂ) ^ 2 / 4 - (lam : ℂ) / 2 =
        ((lam ^ 2 / 4 - lam / 2 : ℝ) : ℂ) by push_cast; ring] at hsq
      exact im_ne_zero_of_add_ofReal_sq_eq_ofReal_neg hsq (by nlinarith)
    · exact im_ne_zero_of_add_ofReal_sq_im_ne hsq (ih hn_pos)

/-- Every term `d n` of `IsDNSeq lam d` is nonzero when `0 < lam < 1` (`HalburdKLM.tex:699`). -/
theorem isDNSeq_ne_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {d : ℕ → ℂ}
    (hd : IsDNSeq lam d) : ∀ n : ℕ, d n ≠ 0 := by
  intro n
  rcases n with _ | n
  · rw [hd.1, show (lam : ℂ) ^ 2 / 4 - (lam : ℂ) / 2 = ((lam ^ 2 / 4 - lam / 2 : ℝ) : ℂ) by
      push_cast; ring, Ne, Complex.ofReal_eq_zero]
    nlinarith
  · exact fun hz ↦ isDNSeq_im_ne_zero h0 h1 hd (n + 1) (Nat.succ_pos n) (by simp [hz])

/-- Sheet zero-value sequence `e_n` (`HalburdKLM.tex:842`):
`e₀ = lam^2 / 4 - lam`, `(e₁ + lam / 2)^2 = e₀`, and for `1 ≤ n`,
`(e_{n+1} + lam / 2)^2 = e_n + lam^2 / 4`. -/
def IsSheetZeroSeq (lam : ℝ) (e : ℕ → ℂ) : Prop :=
  e 0 = (lam : ℂ) ^ 2 / 4 - (lam : ℂ) ∧
    (e 1 + (lam : ℂ) / 2) ^ 2 = e 0 ∧
    ∀ n : ℕ, 1 ≤ n → (e (n + 1) + (lam : ℂ) / 2) ^ 2 = e n + (lam : ℂ) ^ 2 / 4

@[simp] theorem isSheetZeroSeq_iff {lam : ℝ} {e : ℕ → ℂ} :
    IsSheetZeroSeq lam e ↔
      e 0 = (lam : ℂ) ^ 2 / 4 - (lam : ℂ) ∧
        (e 1 + (lam : ℂ) / 2) ^ 2 = e 0 ∧
        ∀ n : ℕ, 1 ≤ n → (e (n + 1) + (lam : ℂ) / 2) ^ 2 = e n + (lam : ℂ) ^ 2 / 4 :=
  Iff.rfl

/-- Claim 4 imaginary part nonvanishing (`HalburdKLM.tex:842`): `(e n).im ≠ 0` for `n ≥ 1`. -/
theorem claim4_sheetZeroSeq_im_ne_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {e : ℕ → ℂ}
    (he : IsSheetZeroSeq lam e) : ∀ n : ℕ, 1 ≤ n → (e n).im ≠ 0 := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · have hsq : (e 1 + ((lam / 2 : ℝ) : ℂ)) ^ 2 = ((lam ^ 2 / 4 - lam : ℝ) : ℂ) := by
        convert he.2.1 using 1
        · congr 1; push_cast; ring
        · rw [he.1]; push_cast; ring
      exact im_ne_zero_of_add_ofReal_sq_eq_ofReal_neg hsq (by nlinarith)
    · have hsq : (e (n + 1) + ((lam / 2 : ℝ) : ℂ)) ^ 2 = e n + (lam : ℂ) ^ 2 / 4 := by
        convert he.2.2 n hn_pos using 2; push_cast; rfl
      refine im_ne_zero_of_add_ofReal_sq_im_ne hsq ?_
      rw [add_ofReal_sq_div_four_im]
      exact ih hn_pos

/-- Claim 4 (`HalburdKLM.tex:835-844`): `e n + lam^2 / 4 ≠ 0` for all `n : ℕ`, so `0` is never
a branch point on any sheet. -/
theorem claim4_sheetZeroSeq_add_ne_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {e : ℕ → ℂ}
    (he : IsSheetZeroSeq lam e) : ∀ n : ℕ, e n + (lam : ℂ) ^ 2 / 4 ≠ 0 := by
  intro n
  rcases n with _ | n
  · rw [he.1, show (lam : ℂ) ^ 2 / 4 - (lam : ℂ) + (lam : ℂ) ^ 2 / 4 =
      ((lam ^ 2 / 2 - lam : ℝ) : ℂ) by push_cast; ring, Ne, Complex.ofReal_eq_zero]
    nlinarith
  · intro hz
    have him := congrArg Complex.im hz
    rw [add_ofReal_sq_div_four_im, Complex.zero_im] at him
    exact claim4_sheetZeroSeq_im_ne_zero h0 h1 he (n + 1) (Nat.succ_pos n) him

end SequencesAndClaim4

section SheetTree

/-- Index tags for the binary tree of sheets: `none` denotes `h₀`, `some []` denotes `h₁`, and
`some bs` denotes `h_{1 bs}` (`HalburdKLM.tex:727-867`). -/
abbrev SheetTag := Option (List Bool)

/-- Depth of a sheet tag (`0` for `none` and `some []`; `bs.length` for `some bs`). -/
def SheetTag.depth : SheetTag → ℕ
  | none => 0
  | some bs => bs.length

/-- Alias for `SheetTag.depth`. -/
abbrev sheetDepth : SheetTag → ℕ := SheetTag.depth

@[simp] theorem SheetTag.depth_none : SheetTag.depth none = 0 := by rw [SheetTag.depth]

@[simp] theorem SheetTag.depth_some (bs : List Bool) :
    SheetTag.depth (some bs) = bs.length := by rw [SheetTag.depth]

/-- Domain `ℂ \ [rHat * lam^(-depth), +∞)` of sheet `t` (`HalburdKLM.tex:675, 825, 866`). -/
noncomputable def sheetDomain (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) : SheetTag → Set ℂ
  | none => slitRight (rHat lam h0 h1)
  | some bs => slitRight (rHat lam h0 h1 * lam ^ (-(bs.length : ℤ)))

theorem sheetDomain_def (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (t : SheetTag) :
    sheetDomain lam h0 h1 t = slitRight (rHat lam h0 h1 * lam ^ (-(t.depth : ℤ))) := by
  cases t <;> simp [sheetDomain]

@[simp] theorem sheetDomain_none (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    sheetDomain lam h0 h1 none = slitRight (rHat lam h0 h1) := by rw [sheetDomain]

@[simp] theorem sheetDomain_some (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (bs : List Bool) :
    sheetDomain lam h0 h1 (some bs) = slitRight (rHat lam h0 h1 * lam ^ (-(bs.length : ℤ))) := by
  rw [sheetDomain]

@[simp] theorem mem_sheetDomain_iff {lam : ℝ} {h0 : 0 < lam} {h1 : lam < 1} {t : SheetTag}
    {w : ℂ} :
    w ∈ sheetDomain lam h0 h1 t ↔
      w ∈ slitRight (rHat lam h0 h1 * lam ^ (-(t.depth : ℤ))) := by
  rw [sheetDomain_def]

theorem isOpen_sheetDomain {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (t : SheetTag) :
    IsOpen (sheetDomain lam h0 h1 t) := by
  rw [sheetDomain_def]; exact isOpen_slitRight _

theorem isPreconnected_sheetDomain {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (t : SheetTag) :
    IsPreconnected (sheetDomain lam h0 h1 t) := by
  rw [sheetDomain_def]; exact isPreconnected_slitRight _

theorem zero_mem_sheetDomain {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (t : SheetTag) :
    (0 : ℂ) ∈ sheetDomain lam h0 h1 t := by
  rw [sheetDomain_def]; exact zero_mem_slitRight (mul_pos (rHat_pos h0 h1) (zpow_pos h0 _))

theorem sheetDomain_mono {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {t₁ t₂ : SheetTag}
    (ht : t₁.depth ≤ t₂.depth) :
    sheetDomain lam h0 h1 t₁ ⊆ sheetDomain lam h0 h1 t₂ := by
  rw [sheetDomain_def, sheetDomain_def]; exact slitRight_mono (rHat_zpow_mono h0 h1 ht)

theorem mul_lam_mem_sheetDomain {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (bs : List Bool)
    (b : Bool) {w : ℂ} (hw : w ∈ sheetDomain lam h0 h1 (some (bs ++ [b]))) :
    (lam : ℂ) * w ∈ sheetDomain lam h0 h1 (some bs) := by
  rw [sheetDomain_some, List.length_append, List.length_singleton] at hw
  rw [sheetDomain_some]
  have h := mul_mem_slitRight h0 hw
  rwa [rHat_zpow_succ_mul h0 h1 bs.length] at h

private lemma exists_splitSqrt {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {k : ℕ} {P : ℂ → ℂ}
    (hP_an : AnalyticOnNhd ℂ P (slitRight (rHat lam h0 h1 * lam ^ (-(k : ℤ)))))
    (hP_ne : ∀ w ∈ slitRight (rHat lam h0 h1 * lam ^ (-((k + 1 : ℕ) : ℤ))),
      P ((lam : ℂ) * w) + (lam : ℂ) ^ 2 / 4 ≠ 0) :
    ∃ S : ℂ → ℂ,
      AnalyticOnNhd ℂ S (slitRight (rHat lam h0 h1 * lam ^ (-((k + 1 : ℕ) : ℤ)))) ∧
      ∀ w ∈ slitRight (rHat lam h0 h1 * lam ^ (-((k + 1 : ℕ) : ℤ))),
        S w ^ 2 = P ((lam : ℂ) * w) + (lam : ℂ) ^ 2 / 4 := by
  let r1 := rHat lam h0 h1 * lam ^ (-((k + 1 : ℕ) : ℤ))
  have hr1 : 0 < r1 := mul_pos (rHat_pos h0 h1) (zpow_pos h0 _)
  let Φ : ℂ → ℂ := fun w ↦ P ((lam : ℂ) * w) + (lam : ℂ) ^ 2 / 4
  have hmaps : Set.MapsTo (fun w : ℂ ↦ (lam : ℂ) * w) (slitRight r1)
      (slitRight (rHat lam h0 h1 * lam ^ (-(k : ℤ)))) := fun w hw ↦ by
    have h := mul_mem_slitRight h0 hw
    dsimp only [r1] at h
    rwa [rHat_zpow_succ_mul h0 h1 k] at h
  have hΦ_an : AnalyticOnNhd ℂ Φ (slitRight r1) :=
    (hP_an.comp (analyticOnNhd_const.mul analyticOnNhd_id) hmaps).add analyticOnNhd_const
  let s₀ : ℂ := Complex.exp ((1 / 2 : ℂ) * Complex.log (Φ 0))
  have hΦ0 : Φ 0 ≠ 0 := by simpa [Φ] using hP_ne 0 (zero_mem_slitRight hr1)
  have hs₀ : s₀ ^ 2 = Φ 0 := by
    dsimp only [s₀]; rw [← Complex.exp_nat_mul]
    simpa [show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log (Φ 0)) = Complex.log (Φ 0) by
      push_cast; ring] using Complex.exp_log hΦ0
  obtain ⟨S, hS_an, hS_sq, _⟩ :=
    exists_holomorphic_sqrt_slitRight hr1 hΦ_an hP_ne (zero_mem_slitRight hr1) hs₀
  exact ⟨S, hS_an, hS_sq⟩

private noncomputable def splitSheet {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (k : ℕ)
    (P : ℂ → ℂ) : (ℂ → ℂ) × (ℂ → ℂ) := by
  classical
  exact if h :
      AnalyticOnNhd ℂ P (slitRight (rHat lam h0 h1 * lam ^ (-(k : ℤ)))) ∧
      ∀ w ∈ slitRight (rHat lam h0 h1 * lam ^ (-((k + 1 : ℕ) : ℤ))),
        P ((lam : ℂ) * w) + (lam : ℂ) ^ 2 / 4 ≠ 0 then
    let S := (exists_splitSqrt h0 h1 h.1 h.2).choose
    (fun w ↦ S w - (lam : ℂ) / 2, fun w ↦ -(lam : ℂ) - (S w - (lam : ℂ) / 2))
  else (fun _ ↦ -(lam : ℂ) / 2, fun _ ↦ -(lam : ℂ) / 2)

private lemma splitSheet_spec {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {k : ℕ} {P : ℂ → ℂ}
    (hP_an : AnalyticOnNhd ℂ P (slitRight (rHat lam h0 h1 * lam ^ (-(k : ℤ)))))
    (hP_ne : ∀ w ∈ slitRight (rHat lam h0 h1 * lam ^ (-((k + 1 : ℕ) : ℤ))),
      P ((lam : ℂ) * w) + (lam : ℂ) ^ 2 / 4 ≠ 0) :
    let pair := splitSheet h0 h1 k P
    let dom := slitRight (rHat lam h0 h1 * lam ^ (-((k + 1 : ℕ) : ℤ)))
    AnalyticOnNhd ℂ pair.1 dom ∧ AnalyticOnNhd ℂ pair.2 dom ∧
      (∀ w, pair.1 w + pair.2 w = -(lam : ℂ)) ∧
      (∀ w ∈ dom, pair.1 w ^ 2 + (lam : ℂ) * pair.1 w = P ((lam : ℂ) * w)) ∧
      (∀ w ∈ dom, pair.2 w ^ 2 + (lam : ℂ) * pair.2 w = P ((lam : ℂ) * w)) := by
  classical
  dsimp only [splitSheet]
  split_ifs with h
  · have hS := (exists_splitSqrt h0 h1 h.1 h.2).choose_spec
    refine ⟨hS.1.sub analyticOnNhd_const,
      analyticOnNhd_const.sub (hS.1.sub analyticOnNhd_const), fun w ↦ by ring,
      fun w hw ↦ by have hsq := hS.2 w hw; linear_combination hsq,
      fun w hw ↦ by have hsq := hS.2 w hw; linear_combination hsq⟩
  · exact absurd ⟨hP_an, hP_ne⟩ h

private lemma splitSheet_add {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (k : ℕ) (P : ℂ → ℂ)
    (w : ℂ) : (splitSheet h0 h1 k P).1 w + (splitSheet h0 h1 k P).2 w = -(lam : ℂ) := by
  classical
  dsimp only [splitSheet]
  split_ifs <;> ring

private noncomputable def branchFnRev {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    List Bool → ℂ → ℂ
  | [] => hOne lam h0 h1
  | b :: rev =>
      let pair := splitSheet h0 h1 rev.length (branchFnRev h0 h1 rev)
      if b then pair.2 else pair.1

private lemma branchFnRev_spec {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (rev : List Bool) :
    AnalyticOnNhd ℂ (branchFnRev h0 h1 rev)
      (slitRight (rHat lam h0 h1 * lam ^ (-(rev.length : ℤ)))) ∧
    (∀ w ∈ slitRight (rHat lam h0 h1 * lam ^ (-((rev.length + 1 : ℕ) : ℤ))),
      branchFnRev h0 h1 rev ((lam : ℂ) * w) + (lam : ℂ) ^ 2 / 4 ≠ 0) ∧
    (∀ w ∈ slitRight (rHat lam h0 h1 * lam ^ (-(rev.length : ℤ))),
      iterSq lam rev.length (branchFnRev h0 h1 rev) ((lam : ℂ) ^ rev.length * w) =
        hOne lam h0 h1 ((lam : ℂ) ^ rev.length * w)) := by
  let r := rHat lam h0 h1
  have hr_pos : 0 < r := rHat_pos h0 h1
  have hpow_slit : ∀ (k : ℕ) {w : ℂ}, w ∈ slitRight (r * lam ^ (-(k : ℤ))) →
      (lam : ℂ) ^ k * w ∈ slitRight r := fun k w hw ↦ by
    have h := mul_mem_slitRight (pow_pos h0 k) hw
    rw [Complex.ofReal_pow] at h
    dsimp only [r] at h ⊢
    rwa [pow_mul_rHat_zpow h0 h1 k] at h
  induction rev with
  | nil =>
    refine ⟨by simpa [branchFnRev] using analyticOnNhd_hOne h0 h1, fun w hw hzero ↦ ?_,
      fun w _ ↦ by simp [branchFnRev, iterSq_zero]⟩
    have hlw_slit : (lam : ℂ) * w ∈ slitRight r := by
      simpa [pow_one] using hpow_slit 1 (by simpa using hw)
    have hbad : hZero lam h0 h1 ((lam : ℂ) * (r : ℂ)) = hOne lam h0 h1 ((lam : ℂ) * w) := by
      rw [hZero_eqOn_gSeries h0 h1 (lam_mul_rHat_ball h0 h1), gSeries_lam_mul_rHat h0 h1]
      dsimp [branchFnRev] at hzero; linear_combination -hzero
    exact hZero_ne_hOne_of_mem_slitRight h0 h1
      (ball_subset_slitRight hr_pos (lam_mul_rHat_ball h0 h1)) hlw_slit hbad
  | cons b rev ih =>
    obtain ⟨ih_an, ih_ne, ih_iter⟩ := ih
    have hsp := splitSheet_spec h0 h1 ih_an ih_ne
    have han : AnalyticOnNhd ℂ (branchFnRev h0 h1 (b :: rev))
        (slitRight (r * lam ^ (-(((b :: rev).length : ℕ) : ℤ)))) := by
      dsimp [branchFnRev, List.length_cons]
      cases b <;> [exact hsp.1; exact hsp.2.1]
    have hparent : ∀ w ∈ slitRight (r * lam ^ (-(((b :: rev).length : ℕ) : ℤ))),
        branchFnRev h0 h1 (b :: rev) w ^ 2 + (lam : ℂ) * branchFnRev h0 h1 (b :: rev) w =
          branchFnRev h0 h1 rev ((lam : ℂ) * w) := fun w hw ↦ by
      dsimp [branchFnRev]; rw [List.length_cons] at hw
      cases b <;> [exact hsp.2.2.2.1 w hw; exact hsp.2.2.2.2 w hw]
    have hiter : ∀ w ∈ slitRight (r * lam ^ (-(((b :: rev).length : ℕ) : ℤ))),
        iterSq lam (b :: rev).length (branchFnRev h0 h1 (b :: rev))
          ((lam : ℂ) ^ (b :: rev).length * w) =
          hOne lam h0 h1 ((lam : ℂ) ^ (b :: rev).length * w) := fun w hw ↦ by
      rw [List.length_cons, iterSq_succ_left]
      have harg : (lam : ℂ) ^ (rev.length + 1) * w =
          (lam : ℂ) ^ rev.length * ((lam : ℂ) * w) := by
        rw [pow_succ]; ring
      have h1_eq : iterSq lam 1 (branchFnRev h0 h1 (b :: rev)) ((lam : ℂ) * w) =
          branchFnRev h0 h1 rev ((lam : ℂ) * w) := by
        rw [iterSq_succ, iterSq_zero, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr h0.ne'),
          hparent w hw]
      rw [harg, iterSq_eq_of_eq h0 rev.length h1_eq]
      have hlw : (lam : ℂ) * w ∈ slitRight (r * lam ^ (-(rev.length : ℤ))) := by
        have h := mul_mem_slitRight h0 (by rw [List.length_cons] at hw; exact hw)
        dsimp only [r] at h ⊢
        rwa [rHat_zpow_succ_mul h0 h1 rev.length] at h
      exact ih_iter _ hlw
    refine ⟨han, fun w hw hzero ↦ ?_, hiter⟩
    have hlw_dom : (lam : ℂ) * w ∈ slitRight (r * lam ^ (-(((b :: rev).length : ℕ) : ℤ))) := by
      rw [List.length_cons] at hw ⊢
      have h := mul_mem_slitRight h0 hw
      rwa [rHat_zpow_succ_mul h0 h1 (rev.length + 1)] at h
    have hzero_val : branchFnRev h0 h1 (b :: rev) ((lam : ℂ) * w) =
        hZero lam h0 h1 ((lam : ℂ) * (r : ℂ)) := by
      rw [hZero_eqOn_gSeries h0 h1 (lam_mul_rHat_ball h0 h1), gSeries_lam_mul_rHat h0 h1]
      linear_combination hzero
    have hbad : hZero lam h0 h1 ((lam : ℂ) ^ (b :: rev).length * ((lam : ℂ) * (r : ℂ))) =
        hOne lam h0 h1 ((lam : ℂ) ^ (b :: rev).length * ((lam : ℂ) * w)) := by
      rw [← hiter _ hlw_dom, iterSq_eq_of_eq h0 _ hzero_val,
        (iterSq_hZero_pow_mul h0 h1 _ (ball_subset_slitRight hr_pos (lam_mul_rHat_ball h0 h1))).1]
    exact hZero_ne_hOne_of_mem_slitRight h0 h1
      (pow_mul_mem_slitRight h0 h1 hr_pos _
        (ball_subset_slitRight hr_pos (lam_mul_rHat_ball h0 h1)))
      (hpow_slit _ hlw_dom) hbad

/-- Branch function `sheetFn lam h0 h1 t` on `sheetDomain lam h0 h1 t`
(`HalburdKLM.tex:675-867`). -/
noncomputable def sheetFn (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) : SheetTag → ℂ → ℂ
  | none => hZero lam h0 h1
  | some bs => branchFnRev h0 h1 bs.reverse

@[simp] theorem sheetFn_none (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    sheetFn lam h0 h1 none = hZero lam h0 h1 := by rw [sheetFn]

@[simp] theorem sheetFn_some_nil (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) :
    sheetFn lam h0 h1 (some []) = hOne lam h0 h1 := by rw [sheetFn]; rfl

theorem analyticOnNhd_sheetFn {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (t : SheetTag) :
    AnalyticOnNhd ℂ (sheetFn lam h0 h1 t) (sheetDomain lam h0 h1 t) := by
  rcases t with _ | bs
  · exact analyticOnNhd_hZero h0 h1
  · simpa [sheetFn, sheetDomain] using (branchFnRev_spec h0 h1 bs.reverse).1

theorem sheetFn_parent_eq {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (bs : List Bool) (b : Bool)
    {w : ℂ} (hw : w ∈ sheetDomain lam h0 h1 (some (bs ++ [b]))) :
    sheetFn lam h0 h1 (some bs) ((lam : ℂ) * w) =
      sheetFn lam h0 h1 (some (bs ++ [b])) w ^ 2 +
        (lam : ℂ) * sheetFn lam h0 h1 (some (bs ++ [b])) w := by
  have hsp := splitSheet_spec h0 h1 (branchFnRev_spec h0 h1 bs.reverse).1
    (branchFnRev_spec h0 h1 bs.reverse).2.1
  rw [List.length_reverse] at hsp
  rw [sheetDomain_some, List.length_append, List.length_singleton] at hw
  simp only [sheetFn, List.reverse_append, List.reverse_singleton, List.singleton_append,
    branchFnRev, List.length_reverse]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact (hsp.2.2.2.1 w hw).symm
  · exact (hsp.2.2.2.2 w hw).symm

theorem sheetFn_some_nil_parent_eq {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {w : ℂ}
    (hw : w ∈ sheetDomain lam h0 h1 (some [])) :
    sheetFn lam h0 h1 none ((lam : ℂ) * w) =
      sheetFn lam h0 h1 (some []) w ^ 2 + (lam : ℂ) * sheetFn lam h0 h1 (some []) w :=
  hOne_eq_sq h0 h1 (by simpa using hw)

theorem sheetFn_siblings_add {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (bs : List Bool) (w : ℂ) :
    sheetFn lam h0 h1 (some (bs ++ [false])) w +
      sheetFn lam h0 h1 (some (bs ++ [true])) w = -(lam : ℂ) := by
  simp only [sheetFn, List.reverse_append, List.reverse_singleton, List.singleton_append,
    branchFnRev, Bool.false_eq_true, ↓reduceIte]
  exact splitSheet_add h0 h1 bs.reverse.length (branchFnRev h0 h1 bs.reverse) w

theorem sheetFn_mul_lam_add_ne_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (bs : List Bool)
    {w : ℂ} (hw : w ∈ slitRight (rHat lam h0 h1 * lam ^ (-((bs.length + 1 : ℕ) : ℤ)))) :
    sheetFn lam h0 h1 (some bs) ((lam : ℂ) * w) + (lam : ℂ) ^ 2 / 4 ≠ 0 := by
  have hne := (branchFnRev_spec h0 h1 bs.reverse).2.1
  simpa [sheetFn, List.length_reverse] using hne w (by simpa [List.length_reverse] using hw)

private lemma branchFnRev_parent_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (b : Bool)
    (rev : List Bool) :
    branchFnRev h0 h1 (b :: rev) 0 ^ 2 + (lam : ℂ) * branchFnRev h0 h1 (b :: rev) 0 =
      branchFnRev h0 h1 rev 0 := by
  have hsp := splitSheet_spec h0 h1
    (branchFnRev_spec h0 h1 rev).1 (branchFnRev_spec h0 h1 rev).2.1
  have h0mem := zero_mem_slitRight
    (mul_pos (rHat_pos h0 h1) (zpow_pos h0 (-((rev.length + 1 : ℕ) : ℤ))))
  dsimp [branchFnRev]
  cases b
  · simpa using hsp.2.2.2.1 0 h0mem
  · simpa using hsp.2.2.2.2 0 h0mem

private lemma branchFnRev_zero_im_ne_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (rev : List Bool) (hne : rev ≠ []) : (branchFnRev h0 h1 rev 0).im ≠ 0 := by
  induction rev with
  | nil => exact absurd rfl hne
  | cons b rev ih =>
    have hpar := branchFnRev_parent_zero h0 h1 b rev
    have hsq : (branchFnRev h0 h1 (b :: rev) 0 + ((lam / 2 : ℝ) : ℂ)) ^ 2 =
        branchFnRev h0 h1 rev 0 + (lam : ℂ) ^ 2 / 4 := by
      push_cast; linear_combination hpar
    rcases rev with _ | ⟨b', rev'⟩
    · have hrhs : (branchFnRev h0 h1 [] 0 + (lam : ℂ) ^ 2 / 4 : ℂ) =
          ((lam ^ 2 / 4 - lam : ℝ) : ℂ) := by
        dsimp [branchFnRev]; rw [hOne_zero]; push_cast; ring
      rw [hrhs] at hsq
      exact im_ne_zero_of_add_ofReal_sq_eq_ofReal_neg hsq (by nlinarith)
    · refine im_ne_zero_of_add_ofReal_sq_im_ne hsq ?_
      rw [add_ofReal_sq_div_four_im]
      exact ih (List.cons_ne_nil _ _)

theorem sheetFn_zero_im_ne_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {bs : List Bool}
    (hbs : bs ≠ []) : (sheetFn lam h0 h1 (some bs) 0).im ≠ 0 :=
  branchFnRev_zero_im_ne_zero h0 h1 bs.reverse (by simpa using hbs)

theorem sheetFn_zero_add_ne_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (t : SheetTag) :
    sheetFn lam h0 h1 t 0 + (lam : ℂ) ^ 2 / 4 ≠ 0 := by
  rcases t with _ | bs
  · rw [sheetFn_none, hZero_zero, zero_add, div_ne_zero_iff]
    exact ⟨pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr h0.ne'), by norm_num⟩
  · rcases bs with _ | ⟨b, bs'⟩
    · rw [sheetFn_some_nil, hOne_zero, show -(lam : ℂ) + (lam : ℂ) ^ 2 / 4 =
        ((lam ^ 2 / 4 - lam : ℝ) : ℂ) by push_cast; ring, Ne, Complex.ofReal_eq_zero]
      nlinarith
    · intro hz
      have him := congrArg Complex.im hz
      rw [add_ofReal_sq_div_four_im, Complex.zero_im] at him
      exact sheetFn_zero_im_ne_zero h0 h1 (List.cons_ne_nil b bs') him

private lemma branchFnRev_zero_injective {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∀ rev₁ rev₂ : List Bool,
      branchFnRev h0 h1 rev₁ 0 = branchFnRev h0 h1 rev₂ 0 → rev₁ = rev₂ := by
  intro rev₁
  induction rev₁ with
  | nil =>
    intro rev₂ heq
    rcases rev₂ with _ | ⟨b₂, rev₂'⟩
    · rfl
    · exfalso
      have him1 : (branchFnRev h0 h1 [] 0).im = 0 := by
        simp [branchFnRev, show (-(lam : ℂ)).im = 0 by simp]
      rw [heq] at him1
      exact branchFnRev_zero_im_ne_zero h0 h1 (b₂ :: rev₂') (List.cons_ne_nil _ _) him1
  | cons b₁ rev₁' ih =>
    intro rev₂ heq
    rcases rev₂ with _ | ⟨b₂, rev₂'⟩
    · exfalso
      have him2 : (branchFnRev h0 h1 [] 0).im = 0 := by
        simp [branchFnRev, show (-(lam : ℂ)).im = 0 by simp]
      rw [← heq] at him2
      exact branchFnRev_zero_im_ne_zero h0 h1 (b₁ :: rev₁') (List.cons_ne_nil _ _) him2
    · have hpar : branchFnRev h0 h1 rev₁' 0 = branchFnRev h0 h1 rev₂' 0 := by
        rw [← branchFnRev_parent_zero h0 h1 b₁ rev₁', ← branchFnRev_parent_zero h0 h1 b₂ rev₂',
          heq]
      have hrev_eq : rev₁' = rev₂' := ih rev₂' hpar
      subst hrev_eq
      by_cases hb : b₁ = b₂
      · rw [hb]
      · exfalso
        have hfalse_eq_true : branchFnRev h0 h1 (false :: rev₁') 0 =
            branchFnRev h0 h1 (true :: rev₁') 0 := by
          cases b₁ <;> cases b₂ <;> first | exact absurd rfl hb | exact heq | exact heq.symm
        have hsum_eq : branchFnRev h0 h1 (false :: rev₁') 0 +
            branchFnRev h0 h1 (true :: rev₁') 0 = -(lam : ℂ) := by
          simpa [branchFnRev] using splitSheet_add h0 h1 rev₁'.length (branchFnRev h0 h1 rev₁') 0
        have hmid : branchFnRev h0 h1 (false :: rev₁') 0 = -(lam : ℂ) / 2 := by
          linear_combination (hfalse_eq_true + hsum_eq) / 2
        have hbad : branchFnRev h0 h1 rev₁' 0 + (lam : ℂ) ^ 2 / 4 = 0 := by
          rw [← branchFnRev_parent_zero h0 h1 false rev₁', hmid]; ring
        exact absurd hbad
          (by simpa [sheetFn] using sheetFn_zero_add_ne_zero h0 h1 (some rev₁'.reverse))

theorem sheetFn_zero_injective {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {t₁ t₂ : SheetTag}
    (heq : sheetFn lam h0 h1 t₁ 0 = sheetFn lam h0 h1 t₂ 0) : t₁ = t₂ := by
  rcases t₁ with _ | bs₁ <;> rcases t₂ with _ | bs₂
  · rfl
  · exfalso
    rcases bs₂ with _ | ⟨b, bs₂'⟩
    · simp only [sheetFn_none, hZero_zero, sheetFn_some_nil, hOne_zero] at heq
      exact Complex.ofReal_ne_zero.mpr h0.ne' (by linear_combination heq)
    · have him : (sheetFn lam h0 h1 (some (b :: bs₂')) 0).im = 0 := by
        rw [← heq, sheetFn_none, hZero_zero, Complex.zero_im]
      exact sheetFn_zero_im_ne_zero h0 h1 (List.cons_ne_nil _ _) him
  · exfalso
    rcases bs₁ with _ | ⟨b, bs₁'⟩
    · simp only [sheetFn_none, hZero_zero, sheetFn_some_nil, hOne_zero] at heq
      exact Complex.ofReal_ne_zero.mpr h0.ne' (by linear_combination -heq)
    · have him : (sheetFn lam h0 h1 (some (b :: bs₁')) 0).im = 0 := by
        rw [heq, sheetFn_none, hZero_zero, Complex.zero_im]
      exact sheetFn_zero_im_ne_zero h0 h1 (List.cons_ne_nil _ _) him
  · congr 1
    exact List.reverse_injective (branchFnRev_zero_injective h0 h1 _ _ heq)

/-- Equivalence between length-`k` boolean lists and `Fin k → Bool`. -/
def equivListBoolLength (k : ℕ) : {bs : List Bool // bs.length = k} ≃ (Fin k → Bool) where
  toFun s i := s.1[i.cast s.2.symm]
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv s := Subtype.ext (by rcases s with ⟨bs, rfl⟩; exact List.ofFn_getElem)
  right_inv f := by ext i; simp

/-- Equivalence between `{t : SheetTag // t.depth < 1}` and `Bool`. -/
def equivSheetTagLtOne : {t : SheetTag // t.depth < 1} ≃ Bool where
  toFun
    | ⟨none, _⟩ => false
    | ⟨some [], _⟩ => true
    | ⟨some (_ :: _), h⟩ => False.elim (by simp at h)
  invFun
    | false => ⟨none, Nat.zero_lt_one⟩
    | true => ⟨some [], by simp⟩
  left_inv
    | ⟨none, _⟩ => rfl
    | ⟨some [], _⟩ => rfl
    | ⟨some (_ :: _), h⟩ => False.elim (by simp at h)
  right_inv
    | false => rfl
    | true => rfl

/-- Recursive decomposition equivalence for `{t : SheetTag // t.depth < m + 1}` when `1 ≤ m`. -/
def equivSheetTagLtSucc {m : ℕ} (hm : 1 ≤ m) :
    {t : SheetTag // t.depth < m + 1} ≃
      {t : SheetTag // t.depth < m} ⊕ {bs : List Bool // bs.length = m} where
  toFun
    | ⟨none, _⟩ => Sum.inl ⟨none, by simp; omega⟩
    | ⟨some bs, ht⟩ =>
        if h : bs.length < m then Sum.inl ⟨some bs, by simp only [SheetTag.depth_some]; exact h⟩
        else Sum.inr ⟨bs, by simp [SheetTag.depth] at ht; omega⟩
  invFun
    | Sum.inl ⟨t, ht⟩ => ⟨t, Nat.lt_succ_of_lt ht⟩
    | Sum.inr ⟨bs, hbs⟩ => ⟨some bs, by simp [hbs]⟩
  left_inv
    | ⟨none, _⟩ => rfl
    | ⟨some bs, ht⟩ => by dsimp only; split_ifs <;> rfl
  right_inv
    | Sum.inl ⟨none, _⟩ => rfl
    | Sum.inl ⟨some bs, ht⟩ => by
        have ht' : bs.length < m := by simpa using ht
        dsimp only; simp [ht']
    | Sum.inr ⟨bs, hbs⟩ => by
        dsimp only; split_ifs with h'
        · exact absurd h' (by omega)
        · rfl

private lemma sigma_fin_ext {m : ℕ} {a b : Fin m} {fa : Fin a → Bool} {fb : Fin b → Bool}
    (hab : (a : ℕ) = b) (hf : ∀ (i : Fin a) (j : Fin b), (i : ℕ) = j → fa i = fb j) :
    (⟨a, fa⟩ : Σ k : Fin m, Fin k → Bool) = ⟨b, fb⟩ := by
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; dsimp at hab; subst hab
  congr 1; ext i; exact hf i i rfl

/-- Equivalence between `{t : SheetTag // t.depth < m}` (`1 ≤ m`) and
`Unit ⊕ (Σ k : Fin m, Fin k → Bool)`. -/
def equivSheetTagLtDepth (m : ℕ) (hm : 1 ≤ m) :
    {t : SheetTag // t.depth < m} ≃ Unit ⊕ (Σ k : Fin m, Fin k → Bool) where
  toFun
    | ⟨none, _⟩ => Sum.inl ()
    | ⟨some bs, h⟩ => Sum.inr ⟨⟨bs.length, by simpa using h⟩, fun i ↦ bs[i]⟩
  invFun
    | Sum.inl () => ⟨none, by simp; omega⟩
    | Sum.inr ⟨k, f⟩ => ⟨some (List.ofFn f), by simp⟩
  left_inv
    | ⟨none, _⟩ => rfl
    | ⟨some bs, _⟩ => by ext; simp [List.ofFn_getElem]
  right_inv
    | Sum.inl () => rfl
    | Sum.inr ⟨⟨k, hk⟩, f⟩ => by
        dsimp only; rw [Sum.inr.injEq]
        refine sigma_fin_ext (by simp) fun i j hij ↦ ?_
        rw [Fin.getElem_fin, List.getElem_ofFn]
        exact congrArg f (Fin.ext hij)

/-- `Fintype` instance for length-`k` boolean lists. -/
scoped instance instFintypeListBoolLength (k : ℕ) :
    Fintype {bs : List Bool // bs.length = k} :=
  Fintype.ofEquiv (Fin k → Bool) (equivListBoolLength k).symm

/-- `Fintype` instance for `{t : SheetTag // t.depth < m}`. -/
scoped instance instFintypeSheetTagLtDepth (m : ℕ) :
    Fintype {t : SheetTag // t.depth < m} :=
  match m with
  | 0 => ⟨∅, fun ⟨_, ht⟩ ↦ absurd ht (Nat.not_lt_zero _)⟩
  | 1 => Fintype.ofEquiv Bool equivSheetTagLtOne.symm
  | m + 2 =>
      @Fintype.ofEquiv _ _
        (@instFintypeSum _ _ (instFintypeSheetTagLtDepth (m + 1))
          (instFintypeListBoolLength (m + 1)))
        (equivSheetTagLtSucc (Nat.succ_pos m)).symm

theorem card_listBool_length (k : ℕ) [Fintype {bs : List Bool // bs.length = k}] :
    Fintype.card {bs : List Bool // bs.length = k} = 2 ^ k := by
  rw [Fintype.card_congr (equivListBoolLength k), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

theorem card_sheetTag_lt_depth {m : ℕ} (hm : 1 ≤ m) [Fintype {t : SheetTag // t.depth < m}] :
    Fintype.card {t : SheetTag // t.depth < m} = 2 ^ m := by
  have hrec : ∀ n : ℕ, 1 ≤ n →
      @Fintype.card {t : SheetTag // t.depth < n} (instFintypeSheetTagLtDepth n) = 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
      · rw [Fintype.card_congr equivSheetTagLtOne, Fintype.card_bool, pow_one]
      · rw [Fintype.card_congr (equivSheetTagLtSucc hn_pos), Fintype.card_sum, ih hn_pos,
          card_listBool_length n, pow_succ', two_mul]
  convert hrec m hm

/-- Sheet `h₁₀` (`HalburdKLM.tex:793`). -/
noncomputable abbrev h₁₀ (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) : ℂ → ℂ :=
  sheetFn lam h0 h1 (some [false])

/-- Sheet `h₁₁` (`HalburdKLM.tex:793`). -/
noncomputable abbrev h₁₁ (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) : ℂ → ℂ :=
  sheetFn lam h0 h1 (some [true])

/-- Sheet `h₁₀₀` (`HalburdKLM.tex:854`). -/
noncomputable abbrev h₁₀₀ (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) : ℂ → ℂ :=
  sheetFn lam h0 h1 (some [false, false])

/-- Sheet `h₁₀₁` (`HalburdKLM.tex:854`). -/
noncomputable abbrev h₁₀₁ (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) : ℂ → ℂ :=
  sheetFn lam h0 h1 (some [false, true])

/-- Sheet `h₁₁₀` (`HalburdKLM.tex:854`). -/
noncomputable abbrev h₁₁₀ (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) : ℂ → ℂ :=
  sheetFn lam h0 h1 (some [true, false])

/-- Sheet `h₁₁₁` (`HalburdKLM.tex:854`). -/
noncomputable abbrev h₁₁₁ (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) : ℂ → ℂ :=
  sheetFn lam h0 h1 (some [true, true])

private lemma h₁_child_hOne_sq_add {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (b : Bool) {w : ℂ}
    (hw : w ∈ sheetDomain lam h0 h1 (some [])) :
    (sheetFn lam h0 h1 (some [b]) w + (lam : ℂ) / 2) ^ 2 +
        (hOne lam h0 h1 w + (lam : ℂ) / 2) ^ 2 = (lam : ℂ) ^ 2 / 2 - (lam : ℂ) := by
  have hw1 : w ∈ sheetDomain lam h0 h1 (some [b]) :=
    sheetDomain_mono h0 h1 (by simp) hw
  have hpar := sheetFn_parent_eq h0 h1 [] b (by simpa using hw1)
  have h1fe := hOne_functional_eq h0 h1 (by simpa using hw)
  rw [sheetFn_some_nil, List.nil_append] at hpar
  linear_combination -hpar + h1fe

/-- Coupled identity `(7.20)` for `h₁₀` and `h₁` on `sheetDomain lam h0 h1 (some [])`
(`HalburdKLM.tex:816`). -/
theorem h₁₀_hOne_sq_add {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {w : ℂ}
    (hw : w ∈ sheetDomain lam h0 h1 (some [])) :
    (h₁₀ lam h0 h1 w + (lam : ℂ) / 2) ^ 2 + (hOne lam h0 h1 w + (lam : ℂ) / 2) ^ 2 =
      (lam : ℂ) ^ 2 / 2 - (lam : ℂ) :=
  h₁_child_hOne_sq_add h0 h1 false hw

/-- Coupled identity `(7.20)` for `h₁₁` and `h₁` on `sheetDomain lam h0 h1 (some [])`
(`HalburdKLM.tex:816`). -/
theorem h₁₁_hOne_sq_add {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {w : ℂ}
    (hw : w ∈ sheetDomain lam h0 h1 (some [])) :
    (h₁₁ lam h0 h1 w + (lam : ℂ) / 2) ^ 2 + (hOne lam h0 h1 w + (lam : ℂ) / 2) ^ 2 =
      (lam : ℂ) ^ 2 / 2 - (lam : ℂ) :=
  h₁_child_hOne_sq_add h0 h1 true hw

private lemma h₁_child_functional_eq_tex {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (b : Bool)
    {w : ℂ} (hw : w ∈ sheetDomain lam h0 h1 (some [b])) :
    (sheetFn lam h0 h1 (some [b]) ((lam : ℂ) * w) + (lam : ℂ) / 2) ^ 2 +
        (sheetFn lam h0 h1 (some [b]) w ^ 2 +
          (lam : ℂ) * sheetFn lam h0 h1 (some [b]) w + (lam : ℂ) / 2) ^ 2 =
      (lam : ℂ) ^ 2 / 2 - (lam : ℂ) := by
  have hlw : (lam : ℂ) * w ∈ sheetDomain lam h0 h1 (some []) := by
    rw [sheetDomain_some, List.length_singleton] at hw
    rw [sheetDomain_some, List.length_nil]
    have h := mul_mem_slitRight h0 hw
    rwa [rHat_zpow_succ_mul h0 h1 0] at h
  have hpar := sheetFn_parent_eq h0 h1 [] b (by simpa using hw)
  rw [sheetFn_some_nil, List.nil_append] at hpar
  rw [← hpar]
  exact h₁_child_hOne_sq_add h0 h1 b hlw

/-- Functional equation `(7.21)` of `h₁₀` (`HalburdKLM.tex:821`). -/
theorem h₁₀_functional_eq_tex {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {w : ℂ}
    (hw : w ∈ sheetDomain lam h0 h1 (some [false])) :
    (h₁₀ lam h0 h1 ((lam : ℂ) * w) + (lam : ℂ) / 2) ^ 2 +
        (h₁₀ lam h0 h1 w ^ 2 + (lam : ℂ) * h₁₀ lam h0 h1 w + (lam : ℂ) / 2) ^ 2 =
      (lam : ℂ) ^ 2 / 2 - (lam : ℂ) :=
  h₁_child_functional_eq_tex h0 h1 false hw

/-- Functional equation `(7.21)` of `h₁₁` (`HalburdKLM.tex:823`). -/
theorem h₁₁_functional_eq_tex {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {w : ℂ}
    (hw : w ∈ sheetDomain lam h0 h1 (some [true])) :
    (h₁₁ lam h0 h1 ((lam : ℂ) * w) + (lam : ℂ) / 2) ^ 2 +
        (h₁₁ lam h0 h1 w ^ 2 + (lam : ℂ) * h₁₁ lam h0 h1 w + (lam : ℂ) / 2) ^ 2 =
      (lam : ℂ) ^ 2 / 2 - (lam : ℂ) :=
  h₁_child_functional_eq_tex h0 h1 true hw

private lemma iterSq_branchFnRev_ge {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (rev : List Bool) (j : ℕ) (hj : rev.length + 1 ≤ j) {w : ℂ}
    (hw : w ∈ slitRight (rHat lam h0 h1 * lam ^ (-(rev.length : ℤ)))) :
    iterSq lam j (branchFnRev h0 h1 rev) ((lam : ℂ) ^ j * w) =
      hZero lam h0 h1 ((lam : ℂ) ^ j * w) ∧
      (lam : ℂ) ^ j * w ∈ slitRight (rHat lam h0 h1) := by
  rcases Nat.exists_eq_add_of_le' hj with ⟨m, rfl⟩
  have h1m : 1 ≤ m + 1 := Nat.succ_pos m
  have hiter_rev := (branchFnRev_spec h0 h1 rev).2.2 w hw
  have hpow_slit : (lam : ℂ) ^ rev.length * w ∈ slitRight (rHat lam h0 h1) := by
    have h := mul_mem_slitRight (pow_pos h0 rev.length) hw
    rw [Complex.ofReal_pow] at h
    rwa [pow_mul_rHat_zpow h0 h1 rev.length] at h
  have h1' := iterSq_hOne_pow_mul h0 h1 h1m hpow_slit
  have hadd : iterSq lam (m + (rev.length + 1)) (branchFnRev h0 h1 rev)
      ((lam : ℂ) ^ (m + (rev.length + 1)) * w) =
      iterSq lam (m + 1) (hOne lam h0 h1)
        ((lam : ℂ) ^ (m + 1) * ((lam : ℂ) ^ rev.length * w)) := by
    rw [show m + (rev.length + 1) = (m + 1) + rev.length by omega, iterSq_add, pow_add, mul_assoc]
    exact iterSq_eq_of_eq h0 (m + 1) hiter_rev
  rw [hadd]
  simpa [show (lam : ℂ) ^ (m + 1) * ((lam : ℂ) ^ rev.length * w) =
    (lam : ℂ) ^ (m + (rev.length + 1)) * w by
    rw [← mul_assoc, ← pow_add, show m + 1 + rev.length = m + (rev.length + 1) by omega]]
    using h1'

private lemma exists_branchFnRev_halfBall_continuation {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    {H : Set ℂ} (hH_open : IsOpen H) (hH_lam : ∀ w ∈ H, (lam : ℂ) * w ∈ H)
    (hBH_conn : ∀ (x d : ℝ), 0 < d → IsPreconnected (Metric.ball (x : ℂ) d ∩ H))
    (hBH_ne : ∀ (x d : ℝ), 0 < d → (Metric.ball (x : ℂ) d ∩ H).Nonempty)
    (hH_slit : ∀ r : ℝ, H ⊆ slitRight r) :
    ∀ (rev : List Bool) (x : ℝ),
      rHat lam h0 h1 * lam ^ (-(rev.length : ℤ)) < x →
      (x : ℂ) ∉ branchSet lam h0 h1 rev.length →
      ∃ δ > 0, ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball (x : ℂ) δ) ∧
        Set.EqOn F (branchFnRev h0 h1 rev) (Metric.ball (x : ℂ) δ ∩ H) := by
  let r := rHat lam h0 h1
  intro rev
  induction rev with
  | nil =>
    intro x hrx hx_not
    simp only [List.length_nil, CharP.cast_eq_zero, neg_zero, zpow_zero, mul_one] at hrx hx_not
    have hx_pos : 0 < x := (rHat_pos h0 h1).trans hrx
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (rHat_pos h0 h1) hx_pos) h1
    have hpow : lam ^ n * x < r := by
      have h1' := mul_lt_mul_of_pos_right hn hx_pos
      rwa [div_mul_cancel₀ _ hx_pos.ne'] at h1'
    obtain ⟨δ, hδ_pos, F₀, hF₀_an, hF₀_eq⟩ := exists_hZero_halfBall_continuation h0 h1
      hH_open hH_lam hBH_conn hBH_ne (hH_slit r) n x hrx hpow hx_not
    refine ⟨δ, hδ_pos, fun w ↦ -(lam : ℂ) - F₀ w, analyticOnNhd_const.sub hF₀_an, fun w hw ↦ ?_⟩
    simp [branchFnRev, hOne_apply, hF₀_eq hw]
  | cons b rev ih =>
    intro x hrx hx_not
    rw [List.length_cons] at hrx hx_not
    have hlx_gt : r * lam ^ (-(rev.length : ℤ)) < lam * x := by
      have h1' := mul_lt_mul_of_pos_left hrx h0
      dsimp only [r] at h1' ⊢
      rwa [rHat_zpow_succ_mul h0 h1 rev.length] at h1'
    have hlx_not : ((lam * x : ℝ) : ℂ) ∉ branchSet lam h0 h1 rev.length := fun hmem ↦ by
      obtain ⟨k, hk⟩ := mem_branchSet_iff.mp hmem
      have hk' := Complex.ofReal_inj.mp hk
      refine hx_not (mem_branchSet_iff.mpr ⟨k, congrArg Complex.ofReal ?_⟩)
      have hpow_split : rHat lam h0 h1 * lam ^ (-((k + rev.length + 1 : ℕ) : ℤ)) =
          (rHat lam h0 h1 * lam ^ (-((k + rev.length : ℕ) : ℤ))) * lam⁻¹ := by
        rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ h0.ne', zpow_neg_one]; ring
      rw [show k + (rev.length + 1) = k + rev.length + 1 by omega, hpow_split, hk']
      field_simp [h0.ne']
    obtain ⟨δ₁, hδ₁_pos, G, hG_an, hG_eq⟩ := ih (lam * x) hlx_gt hlx_not
    have hG_ne : G ((lam : ℂ) * (x : ℂ)) + (lam : ℂ) ^ 2 / 4 ≠ 0 := by
      intro hz
      have hV_sub : Metric.ball ((lam * x : ℝ) : ℂ) δ₁ ∩ H ⊆
          Metric.ball ((lam * x : ℝ) : ℂ) δ₁ := Set.inter_subset_left
      have heq := iterSq_eq_neg_sq_div_four_imp h0 h1 Metric.isOpen_ball
        (convex_ball _ _).isPreconnected hV_sub (Metric.isOpen_ball.inter hH_open)
        (hBH_ne (lam * x) δ₁ hδ₁_pos) (Metric.mem_ball_self hδ₁_pos) hG_an (rev.length + 1)
        (fun j hj w hw ↦ by
          rw [iterSq_eq_of_eq h0 j (hG_eq hw)]
          exact iterSq_branchFnRev_ge h0 h1 rev j hj (hH_slit _ hw.2))
        (by rw [Complex.ofReal_mul]; linear_combination hz)
      have heq' : (lam : ℂ) * (x : ℂ) = (lam : ℂ) * (r : ℂ) := by
        simpa [r, Complex.ofReal_mul] using heq
      have hxr : x = r := Complex.ofReal_inj.mp
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h0.ne') heq')
      have hr_le : r ≤ r * lam ^ (-((rev.length + 1 : ℕ) : ℤ)) := by
        simpa using rHat_zpow_mono h0 h1 (Nat.zero_le (rev.length + 1))
      linarith
    have hsp := splitSheet_spec h0 h1
      (branchFnRev_spec h0 h1 rev).1 (branchFnRev_spec h0 h1 rev).2.1
    have hB_eq : ∀ w ∈ slitRight (r * lam ^ (-((rev.length + 1 : ℕ) : ℤ))),
        branchFnRev h0 h1 (b :: rev) w ^ 2 + (lam : ℂ) * branchFnRev h0 h1 (b :: rev) w =
          branchFnRev h0 h1 rev ((lam : ℂ) * w) := fun w hw ↦ by
      dsimp [branchFnRev]; cases b <;> [exact hsp.2.2.2.1 w hw; exact hsp.2.2.2.2 w hw]
    exact exists_sqrt_lift_halfBall h0 hH_open hH_lam hδ₁_pos (hBH_conn x) (hBH_ne x)
      (hH_slit _) (by simpa [List.length_cons] using (branchFnRev_spec h0 h1 (b :: rev)).1)
      hB_eq hG_an hG_eq hG_ne

/-- Complete branch-point characterization for `sheetFn lam h0 h1 (some bs)`
(`HalburdKLM.tex:825-866`): analytic continuation across `(rHat * lam^(-bs.length), +∞)` off
`branchSet lam h0 h1 bs.length`, and no analytic continuation across any point of
`branchSet lam h0 h1 bs.length`. -/
theorem sheetFn_some_branch_points {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (bs : List Bool) :
    (∀ {x₀ : ℝ}, rHat lam h0 h1 * lam ^ (-(bs.length : ℤ)) < x₀ →
      (x₀ : ℂ) ∉ branchSet lam h0 h1 bs.length →
      ∃ δ > 0, ∃ F_upper F_lower : ℂ → ℂ,
        AnalyticOnNhd ℂ F_upper (Metric.ball (x₀ : ℂ) δ) ∧
        AnalyticOnNhd ℂ F_lower (Metric.ball (x₀ : ℂ) δ) ∧
        Set.EqOn F_upper (sheetFn lam h0 h1 (some bs))
          (Metric.ball (x₀ : ℂ) δ ∩ {w : ℂ | 0 < w.im}) ∧
        Set.EqOn F_lower (sheetFn lam h0 h1 (some bs))
          (Metric.ball (x₀ : ℂ) δ ∩ {w : ℂ | w.im < 0})) ∧
    (∀ {w₀ : ℂ}, w₀ ∈ branchSet lam h0 h1 bs.length →
      ∀ {U : Set ℂ} {F : ℂ → ℂ}, IsOpen U → w₀ ∈ U → AnalyticOnNhd ℂ F U →
        Set.EqOn F (sheetFn lam h0 h1 (some bs)) (U ∩ {w : ℂ | 0 < w.im}) → False) := by
  refine ⟨fun {x₀} hx₀ hx₀_not ↦ ?_, fun {w₀} hw₀ {U} {F} hU_open hw₀U hF_an hF_eq ↦ ?_⟩
  · have hu := halfPlane_props h0 true
    have hl := halfPlane_props h0 false
    obtain ⟨δu, hδu, Fu, hFu_an, hFu_eq⟩ := exists_branchFnRev_halfBall_continuation h0 h1
      hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2 bs.reverse x₀
      (by simpa [List.length_reverse] using hx₀) (by simpa [List.length_reverse] using hx₀_not)
    obtain ⟨δl, hδl, Fl, hFl_an, hFl_eq⟩ := exists_branchFnRev_halfBall_continuation h0 h1
      hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 hl.2.2.2.2 bs.reverse x₀
      (by simpa [List.length_reverse] using hx₀) (by simpa [List.length_reverse] using hx₀_not)
    refine ⟨min δu δl, lt_min hδu hδl, Fu, Fl,
      hFu_an.mono (Metric.ball_subset_ball (min_le_left _ _)),
      hFl_an.mono (Metric.ball_subset_ball (min_le_right _ _)),
      hFu_eq.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_left _ _))),
      hFl_eq.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_right _ _)))⟩
  · obtain ⟨n, rfl⟩ := mem_branchSet_iff.mp hw₀
    have hiter_rev := (branchFnRev_spec h0 h1 bs.reverse).2.2
    rcases n with _ | n
    · refine not_analytic_at_branchPoint_of_iterSq h0 h1 bs.length hU_open
        (by simpa using hw₀U) hF_an true fun w hw ↦ ?_
      simp only [↓reduceIte]
      rw [iterSq_eq_of_eq h0 bs.length (hF_eq hw)]
      have h1' := hiter_rev w (mem_slitRight_iff.mpr (Or.inl hw.2.ne'))
      simp only [sheetFn, List.length_reverse] at h1' ⊢
      rw [h1', hOne_apply]; ring
    · refine not_analytic_at_branchPoint_of_iterSq h0 h1 (n + 1 + bs.length) hU_open hw₀U hF_an
        false fun w hw ↦ ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [iterSq_eq_of_eq h0 (n + 1 + bs.length) (hF_eq hw)]
      have hres := iterSq_branchFnRev_ge h0 h1 bs.reverse (n + 1 + bs.length)
        (by simp) (mem_slitRight_iff.mpr (Or.inl hw.2.ne'))
      simpa [sheetFn] using hres.1

end SheetTree

end Papers.arxiv_2502_03955
