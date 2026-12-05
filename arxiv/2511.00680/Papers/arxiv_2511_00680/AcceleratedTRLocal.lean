module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Yuntian Jiang, Chuwen Zhang, Bo Jiang, and Yinyu Ye,
"Accelerating Trust-Region Methods: An Attempt to Balance Global and Local
Efficiency", arXiv:2511.00680, https://arxiv.org/abs/2511.00680. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2511_00680/README.md. -/

public import Papers.arxiv_2511_00680.AcceleratedTR
public import Papers.arxiv_2511_00680.NewtonRegion

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local Quadratic Convergence of Algorithm 1 (Variant I)

Formalization of Section 3.3 and
Appendix B (`\label{lem.enter region}` proof) of Yuntian Jiang, Chuwen Zhang, Bo Jiang, and
Yinyu Ye, *Accelerating Trust-Region Methods: An Attempt to Balance Global and Local Efficiency*
(`main_arxiv.tex`, `arXiv:2511.00680`), connecting `atrRun`
directly to `localQuadGradRegion`, `trPlusPair`, and `localDetection`.

## Main declarations

- **Entry into local quadratic region**:
  `Papers.arxiv_2511_00680.atrEnterRegionIter`,
  `Papers.arxiv_2511_00680.norm_grad_sub_grad_le_of_hasBoundedHessian`,
  `Papers.arxiv_2511_00680.lem_enter_region`.
- **Inactive trust-region detection**:
  `Papers.arxiv_2511_00680.lem_detection_of_local_quadratic`.
- **Local quadratic convergence**:
  `Papers.arxiv_2511_00680.localDetection_of_mem_localQuadGradRegion`,
  `Papers.arxiv_2511_00680.atrRun_state_eq_of_not_terminated`,
  `Papers.arxiv_2511_00680.thm_local_quadratic_convergence`.

## Source correspondence

- `main_arxiv.tex` (Section 3.3, Appendix B):
  - `\label{lem.enter region}`: `atrEnterRegionIter`, `lem_enter_region`.
  - `\label{lem.detection of local quadratic}`: `lem_detection_of_local_quadratic`.
  - `\label{thm.local quadratic convergence}`, `\label{eq.regularity epsilon}`:
    `localDetection_of_mem_localQuadGradRegion`, `thm_local_quadratic_convergence`.

## Formalization Notes

None (all results proved under standard Lean axioms; the ceiling/tolerance edge cases
`x₀ = x^*`, `∇ f y = 0`, and already-terminated runs prior to `K_enter` are handled cleanly).
-/

@[expose] public section

open Filter Optimization Set
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2511_00680

/-! ### Section 1: Lipschitz Gradient from Bounded Hessian and Quadratic Region Entry -/

section EnterRegion

variable {n : ℕ}

/-- Explicit entry-iteration threshold `⌈36 * κH * M * ‖x₀ - xStar‖ / ν^2⌉` from
`\label{lem.enter region}`. -/
noncomputable def atrEnterRegionIter (M κH ν : ℝ)
    (x₀ xStar : EuclideanSpace ℝ (Fin n)) : ℕ :=
  Nat.ceil (36 * κH * M * ‖x₀ - xStar‖ / ν ^ 2)

lemma atrEnterRegionIter_def (M κH ν : ℝ) (x₀ xStar : EuclideanSpace ℝ (Fin n)) :
    atrEnterRegionIter M κH ν x₀ xStar = Nat.ceil (36 * κH * M * ‖x₀ - xStar‖ / ν ^ 2) := rfl

/-- Bounded Hessian implies `κH`-Lipschitz continuous gradient:
`‖∇ f y - ∇ f x‖ ≤ κH * ‖y - x‖`. -/
theorem norm_grad_sub_grad_le_of_hasBoundedHessian {f : EuclideanSpace ℝ (Fin n) → ℝ} {κH : ℝ}
    (hf_cd : ContDiff ℝ 2 f) (hκH : HasBoundedHessian f κH) (y x : EuclideanSpace ℝ (Fin n)) :
    ‖∇ f y - ∇ f x‖ ≤ κH * ‖y - x‖ := by
  have hfd : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      HasFDerivAt (∇ f) (gradHessian f z) z := fun z _ ↦
    hasFDerivAt_gradHessian (differentiableAt_gradient_iff_differentiableAt_fderiv.mpr
      (((hf_cd.fderiv_right (m := 1) (by decide)).differentiable (by decide)) z))
  have hnorm : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      ‖fderiv ℝ (∇ f) z‖ ≤ κH := fun z _ ↦ by
    rw [(hfd z (Set.mem_univ z)).fderiv]
    exact hκH.opNorm_le z
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦ (hfd z hz).differentiableAt)
    hnorm convex_univ (Set.mem_univ x) (Set.mem_univ y)

private lemma nu_le_kappaH_of_ne {f : EuclideanSpace ℝ (Fin n) → ℝ} {κH ν : ℝ}
    {xStar x₀ : EuclideanSpace ℝ (Fin n)} (hκH : HasBoundedHessian f κH)
    (hlsc : IsLocalStronglyConvex f xStar ν) (hne : x₀ ≠ xStar) : ν ≤ κH := by
  set v := x₀ - xStar
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv_ne)
  have hlow := hlsc.hessian_lower v
  have hup : ⟪v, gradHessian f xStar v⟫_ℝ ≤ κH * ‖v‖ ^ 2 := by
    calc ⟪v, gradHessian f xStar v⟫_ℝ ≤ ‖v‖ * ‖gradHessian f xStar v‖ :=
          (abs_le.mp (abs_real_inner_le_norm v _)).2
      _ ≤ ‖v‖ * (‖gradHessian f xStar‖ * ‖v‖) := by gcongr; exact (gradHessian f xStar).le_opNorm v
      _ ≤ ‖v‖ * (κH * ‖v‖) := by gcongr; exact hκH.opNorm_le xStar
      _ = κH * ‖v‖ ^ 2 := by ring
  have hmul : ν * ‖v‖ ^ 2 ≤ κH * ‖v‖ ^ 2 := hlow.trans hup
  exact le_of_mul_le_mul_right hmul hv_sq

private lemma fun_sub_ge_of_mem_closedBall {f : EuclideanSpace ℝ (Fin n) → ℝ} {M ν : ℝ}
    {xStar x : EuclideanSpace ℝ (Fin n)} (hf : HasLipschitzHessian f M)
    (hlsc : IsLocalStronglyConvex f xStar ν) (hx : ‖x - xStar‖ ≤ 2 * ν / (3 * M)) :
    (ν / 6 : ℝ) * ‖x - xStar‖ ^ 2 ≤ f x - f xStar := by
  have hM := hf.M_pos; have hν := hlsc.nu_pos
  have htay := (abs_le.mp (lipschitz_second_order_exp hf xStar x)).1
  rw [hlsc.grad_eq_zero, inner_zero_left, sub_zero] at htay
  have hhess := hlsc.hessian_lower (x - xStar)
  have hlin : (ν / 2 : ℝ) * ‖x - xStar‖ ^ 2 - (M / 6 : ℝ) * ‖x - xStar‖ ^ 3 ≤ f x - f xStar := by
    linarith
  have hcub : (M / 6 : ℝ) * ‖x - xStar‖ ^ 3 ≤ (ν / 9 : ℝ) * ‖x - xStar‖ ^ 2 := by
    have hMnorm : (M / 6 : ℝ) * ‖x - xStar‖ ≤ ν / 9 := by
      calc (M / 6 : ℝ) * ‖x - xStar‖ ≤ (M / 6 : ℝ) * (2 * ν / (3 * M)) := by gcongr
        _ = ν / 9 := by field_simp [hM.ne']; ring
    calc (M / 6 : ℝ) * ‖x - xStar‖ ^ 3 = ((M / 6 : ℝ) * ‖x - xStar‖) * ‖x - xStar‖ ^ 2 := by ring
      _ ≤ (ν / 9 : ℝ) * ‖x - xStar‖ ^ 2 := mul_le_mul_of_nonneg_right hMnorm (sq_nonneg _)
  have h718 : (ν / 6 : ℝ) * ‖x - xStar‖ ^ 2 ≤
      (ν / 2 : ℝ) * ‖x - xStar‖ ^ 2 - (ν / 9 : ℝ) * ‖x - xStar‖ ^ 2 := by
    nlinarith [hν, sq_nonneg ‖x - xStar‖]
  linarith

private lemma mem_localQuadPointRegion_of_fun_sub_lt {f : EuclideanSpace ℝ (Fin n) → ℝ} {M ν : ℝ}
    {xStar x : EuclideanSpace ℝ (Fin n)} (hf : HasLipschitzHessian f M)
    (hf_conv : ConvexOn ℝ Set.univ f) (hlsc : IsLocalStronglyConvex f xStar ν)
    (hgap : f x - f xStar < 2 * ν ^ 3 / (27 * M ^ 2)) :
    x ∈ localQuadPointRegion M xStar ν := by
  have hM := hf.M_pos; have hν := hlsc.nu_pos
  rw [mem_localQuadPointRegion_iff]
  by_contra hge
  push Not at hge
  set r₀ : ℝ := 2 * ν / (3 * M)
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hx_pos : 0 < ‖x - xStar‖ := lt_of_lt_of_le hr₀_pos hge
  set t : ℝ := r₀ / ‖x - xStar‖
  have ht_pos : 0 < t := div_pos hr₀_pos hx_pos
  have ht_le : t ≤ 1 := (div_le_one hx_pos).mpr hge
  set p : EuclideanSpace ℝ (Fin n) := xStar + t • (x - xStar)
  have hp_norm : ‖p - xStar‖ = r₀ := by
    rw [show p - xStar = t • (x - xStar) by simp [p], norm_smul, Real.norm_of_nonneg ht_pos.le]
    dsimp only [t]; exact div_mul_cancel₀ r₀ hx_pos.ne'
  have hp_gap : 2 * ν ^ 3 / (27 * M ^ 2) ≤ f p - f xStar := by
    have hlow := fun_sub_ge_of_mem_closedBall hf hlsc (x := p) hp_norm.le
    rw [hp_norm] at hlow
    refine hlow.trans_eq' ?_
    dsimp only [r₀]; field_simp [hM.ne']; ring
  have hconv : f p ≤ (1 - t) * f xStar + t * f x := by
    have hp_comb : p = (1 - t) • xStar + t • x := by dsimp only [p]; module
    rw [hp_comb]
    simpa [smul_eq_mul] using
      hf_conv.2 (Set.mem_univ xStar) (Set.mem_univ x) (sub_nonneg.mpr ht_le) ht_pos.le
        (sub_add_cancel 1 t)
  have hpt_le_x : f p - f xStar ≤ f x - f xStar := by
    have hx_nn : 0 ≤ f x - f xStar := sub_nonneg.mpr (hlsc.solvable.le x)
    calc f p - f xStar ≤ t * (f x - f xStar) := by linarith
      _ ≤ 1 * (f x - f xStar) := mul_le_mul_of_nonneg_right ht_le hx_nn
      _ = f x - f xStar := one_mul _
  linarith

private lemma atrRun_eq_xStar_of_init_eq {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH ν epsG : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {xStar : EuclideanSpace ℝ (Fin n)} (hlsc : IsLocalStronglyConvex f xStar ν)
    (hκH : HasBoundedHessian f κH) (heps : 0 < epsG) {k : ℕ}
    (hnt : (atrRun f M κH epsG xStar k).terminated = false) :
    (atrRun f M κH epsG xStar k).x = xStar ∧ (atrRun f M κH epsG xStar k).v = xStar := by
  have hM := hf.M_pos
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [atrRun_zero, atrInit_def]
  · obtain ⟨h1, h2⟩ := atrRun_estimate_sequence hf hf_conv hκH heps xStar hnt
    set st := atrRun f M κH epsG xStar k
    set xSeq := fun i ↦ (atrRun f M κH epsG xStar (i + 1)).x
    have hphi0 : atrPhiZero M xStar xStar = 0 := by simp [atrPhiZero_def]
    obtain ⟨h2a, h2b⟩ := h2 xStar
    rw [hphi0, add_zero] at h2b
    have hx_le : atrCumA k * f st.x ≤ atrCumA k * f xStar := h1.trans (h2a.trans h2b)
    have hAk_pos := atrCumA_pos hk_pos
    have hfx_le : f st.x ≤ f xStar := le_of_mul_le_mul_left hx_le hAk_pos
    have hfx_sol : IsSolvable f st.x := fun y _ ↦ hfx_le.trans (hlsc.solvable.le y)
    have hx_eq : st.x = xStar := hlsc.unique_solvable hfx_sol
    have hinv := atrRun_state_invariants f M κH epsG xStar k hnt
    have hphi_lb := (lem_property_of_phi f hM xStar xSeq k).2.2.2 xStar
    rw [← hinv.2.1, ← hinv.2.2] at hphi_lb
    have hstar_le : atrCumA k * f xStar ≤ atrPhi f M xStar xSeq k st.v := by
      have h1' : atrCumA k * f xStar ≤ atrCumA k * f st.x :=
        mul_le_mul_of_nonneg_left (hlsc.solvable.le st.x) hAk_pos.le
      exact h1'.trans h1
    have hv_cube : 4 * M * ‖xStar - st.v‖ ^ 3 ≤ 0 := by linarith
    have hv_norm : ‖st.v - xStar‖ = 0 := by
      rw [norm_sub_rev]
      by_contra hne
      have : 0 < 4 * M * ‖xStar - st.v‖ ^ 3 := by positivity
      linarith
    exact ⟨hx_eq, sub_eq_zero.mp (norm_eq_zero.mp hv_norm)⟩

/-- **Entry into `\mathcal{LQ}_g`**:
under `HasLipschitzHessian f M`, `ConvexOn ℝ Set.univ f`, `HasBoundedHessian f κH`,
`IsLocalStronglyConvex f xStar ν`, and `0 < epsG`, whenever the `k`-th iterate of `atrRun` is
generated (`terminated = false`) and `atrEnterRegionIter M κH ν x₀ xStar ≤ k`, the extrapolation
point `atrY st.x st.v k` lies in `localQuadGradRegion f M xStar ν`. -/
theorem lem_enter_region {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH ν epsG : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    (hκH : HasBoundedHessian f κH) {xStar : EuclideanSpace ℝ (Fin n)}
    (hlsc : IsLocalStronglyConvex f xStar ν) (heps : 0 < epsG)
    (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (hnt : (atrRun f M κH epsG x₀ k).terminated = false)
    (hk : atrEnterRegionIter M κH ν x₀ xStar ≤ k) :
    let st := atrRun f M κH epsG x₀ k
    atrY st.x st.v k ∈ localQuadGradRegion f M xStar ν := by
  intro st
  have hM := hf.M_pos; have hκ := hκH.κH_pos; have hν := hlsc.nu_pos
  rcases eq_or_ne x₀ xStar with rfl | hx₀_ne
  · obtain ⟨hx_eq, hv_eq⟩ := atrRun_eq_xStar_of_init_eq hf hf_conv hlsc hκH heps hnt
    rw [hx_eq, hv_eq, atrY_diag, mem_localQuadGradRegion_iff, sub_self, norm_zero,
      hlsc.grad_eq_zero, norm_zero]
    exact ⟨by positivity, by positivity⟩
  · set R : ℝ := ‖x₀ - xStar‖
    have hR_pos : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hx₀_ne)
    have hνκ : ν ≤ κH := nu_le_kappaH_of_ne hκH hlsc hx₀_ne
    have hk_real : 36 * κH * M * R / ν ^ 2 ≤ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk)
    have hk_pos_real : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk_real
    have hk_ge_one : 1 ≤ k := Nat.succ_le_of_lt (by exact_mod_cast hk_pos_real)
    obtain ⟨h1, h2⟩ := atrRun_estimate_sequence hf hf_conv hκH heps x₀ hnt
    have hinv := atrRun_state_invariants f M κH epsG x₀ k hnt
    have hgap_bound := (atrRun_fun_sub_le hf hf_conv hlsc.solvable hκH heps x₀ hk_ge_one hnt).2
    have hk3_le : (k : ℝ) ^ 3 ≤ (k : ℝ) * (k + 1) * (k + 2) := by
      nlinarith [hk_pos_real]
    have hgap_k3 : f st.x - f xStar ≤ 48 * M * R ^ 3 / (k : ℝ) ^ 3 :=
      hgap_bound.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hk3_le)
    have hv_cube : 4 * M * ‖st.v - xStar‖ ^ 3 ≤ 8 * M * R ^ 3 := by
      set xSeq := fun i ↦ (atrRun f M κH epsG x₀ (i + 1)).x
      have hphi_lb := (lem_property_of_phi f hM x₀ xSeq k).2.2.2 xStar
      rw [← hinv.2.1, ← hinv.2.2] at hphi_lb
      have hphi_ub := (h2 xStar).2
      have hAk_le : atrCumA k * f xStar ≤ atrPhi f M x₀ xSeq k st.v :=
        (mul_le_mul_of_nonneg_left (hlsc.solvable.le st.x) (atrCumA_nonneg k)).trans h1
      have hphi0_eq : atrPhiZero M x₀ xStar = 8 * M * R ^ 3 := by
        rw [atrPhiZero_def, norm_sub_rev xStar x₀]
      rw [norm_sub_rev st.v xStar]
      linarith
    have hv_bound : ‖st.v - xStar‖ ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) * R := by
      have hcube_le : ‖st.v - xStar‖ ^ 3 ≤ 2 * R ^ 3 :=
        le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 4 * M)
      have hr := Real.rpow_le_rpow (by positivity) hcube_le (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
      rw [← Real.rpow_natCast ‖st.v - xStar‖ 3, ← Real.rpow_mul (norm_nonneg _),
        Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_natCast R 3,
        ← Real.rpow_mul hR_pos.le] at hr
      norm_num at hr
      exact hr
    have hgap_lt : f st.x - f xStar < 2 * ν ^ 3 / (27 * M ^ 2) := by
      have hk_ge_648 : (648 : ℝ) ^ ((1 : ℝ) / 3) * (M * R / ν) < k := by
        have h36 : (648 : ℝ) ^ ((1 : ℝ) / 3) < 36 := by
          have h1' : (648 : ℝ) < (36 : ℝ) ^ (3 : ℕ) := by norm_num
          have hr := Real.rpow_lt_rpow (by norm_num) h1' (by norm_num : (0 : ℝ) < (1 : ℝ) / 3)
          rw [← Real.rpow_natCast (36 : ℝ) 3, ← Real.rpow_mul (by norm_num)] at hr
          norm_num at hr
          exact hr
        have hfrac : 36 * (M * R / ν) ≤ 36 * κH * M * R / ν ^ 2 := by
          rw [show 36 * (M * R / ν) = (36 * ν * M * R) / ν ^ 2 by field_simp [hν.ne']]
          exact div_le_div_of_nonneg_right (by gcongr) (sq_nonneg ν)
        have hpos_mrv : 0 < M * R / ν := by positivity
        nlinarith [mul_lt_mul_of_pos_right h36 hpos_mrv]
      have hcub_gt : 648 * (M * R / ν) ^ 3 < (k : ℝ) ^ 3 := by
        have h1 := pow_lt_pow_left₀ hk_ge_648 (by positivity) (by norm_num : 3 ≠ 0)
        rw [mul_pow, ← Real.rpow_natCast ((648 : ℝ) ^ ((1 : ℝ) / 3)) 3,
          ← Real.rpow_mul (by norm_num)] at h1
        norm_num at h1
        exact h1
      have hdiv_lt : 48 * M * R ^ 3 / (k : ℝ) ^ 3 < 2 * ν ^ 3 / (27 * M ^ 2) := by
        have h1 := div_lt_div_of_pos_left (by positivity : 0 < 48 * M * R ^ 3)
          (by positivity : 0 < 648 * (M * R / ν) ^ 3) hcub_gt
        refine h1.trans_eq ?_
        field_simp [hM.ne', hR_pos.ne', hν.ne']
        ring
      exact hgap_k3.trans_lt hdiv_lt
    have hx_mem : st.x ∈ localQuadPointRegion M xStar ν :=
      mem_localQuadPointRegion_of_fun_sub_lt hf hf_conv hlsc hgap_lt
    have hx_sq : (ν / 6 : ℝ) * ‖st.x - xStar‖ ^ 2 ≤ 48 * M * R ^ 3 / (k : ℝ) ^ 3 :=
      (fun_sub_ge_of_mem_closedBall hf hlsc ((mem_localQuadPointRegion_iff).mp hx_mem).le).trans
        hgap_k3
    have hx_bound : ‖st.x - xStar‖ ≤ Real.sqrt (288 * M * R ^ 3 / (ν * (k : ℝ) ^ 3)) := by
      have hsq : ‖st.x - xStar‖ ^ 2 ≤ 288 * M * R ^ 3 / (ν * (k : ℝ) ^ 3) := by
        have hmul := mul_le_mul_of_nonneg_left hx_sq (by positivity : 0 ≤ 6 / ν)
        refine le_trans (le_of_eq ?_) (hmul.trans_eq ?_)
        · field_simp [hν.ne']
        · field_simp [hν.ne']; ring
      exact Real.le_sqrt_of_sq_le hsq
    set ρ : ℝ := 2 * ν ^ 2 / (9 * κH * M)
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
    have hρ_le : ρ ≤ 2 * ν / (3 * M) := by
      dsimp only [ρ]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hM hν]
    have hR_k_le : R / (k : ℝ) ≤ ρ / 8 := by
      rw [div_le_div_iff₀ hk_pos_real (by norm_num)]
      have h1 : (R * 8) * ν ^ 2 ≤ (ρ * k) * ν ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hk_real (by positivity : 0 ≤ ρ * ν ^ 2)
        have hlhs : ρ * ν ^ 2 * (36 * κH * M * R / ν ^ 2) = 8 * R * ν ^ 2 := by
          dsimp only [ρ]; field_simp [hν.ne', hκ.ne', hM.ne']; ring
        linarith
      exact le_of_mul_le_mul_right h1 (sq_pos_of_pos hν)
    have hterm1 : Real.sqrt (288 * M * R ^ 3 / (ν * (k : ℝ) ^ 3)) < ρ / 2 := by
      have hfac1 : M * R / (ν * (k : ℝ)) ≤ ν / (36 * κH) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : 36 * κH * M * R ≤ (k : ℝ) * ν ^ 2 := (div_le_iff₀ (sq_pos_of_pos hν)).mp hk_real
        linarith
      have hsq_lt : 288 * M * R ^ 3 / (ν * (k : ℝ) ^ 3) < (ρ / 2) ^ 2 := by
        have h1 : 288 * M * R ^ 3 / (ν * (k : ℝ) ^ 3) =
            288 * (M * R / (ν * (k : ℝ))) * (R / (k : ℝ)) ^ 2 := by ring
        have h2 : (R / (k : ℝ)) ^ 2 ≤ (ρ / 8) ^ 2 :=
          sq_le_sq' (by linarith [div_nonneg hR_pos.le hk_pos_real.le]) hR_k_le
        have h3 : 288 * (M * R / (ν * (k : ℝ))) * (R / (k : ℝ)) ^ 2 ≤
            288 * (ν / (36 * κH)) * (ρ / 8) ^ 2 := by
          gcongr
        have h4 : 288 * (ν / (36 * κH)) * (ρ / 8) ^ 2 ≤ (ρ ^ 2 / 8) := by
          have hfrac : ν / κH ≤ 1 := (div_le_one hκ).mpr hνκ
          calc 288 * (ν / (36 * κH)) * (ρ / 8) ^ 2 = (ν / κH) * (ρ ^ 2 / 8) := by ring
            _ ≤ 1 * (ρ ^ 2 / 8) := mul_le_mul_of_nonneg_right hfrac (by positivity)
            _ = ρ ^ 2 / 8 := one_mul _
        linarith [show ρ ^ 2 / 8 < (ρ / 2) ^ 2 by nlinarith [sq_pos_of_pos hρ_pos]]
      exact Real.sqrt_lt' (by positivity) |>.mpr hsq_lt
    have hterm2 : 3 * (2 : ℝ) ^ ((1 : ℝ) / 3) * R / (k : ℝ) < ρ / 2 := by
      have h2_13 : 3 * (2 : ℝ) ^ ((1 : ℝ) / 3) < 4 := by
        have h54 : (2 : ℝ) < ((4 / 3 : ℝ) ^ (3 : ℕ)) := by norm_num
        have hr := Real.rpow_lt_rpow zero_le_two h54 (by norm_num : (0 : ℝ) < (1 : ℝ) / 3)
        rw [← Real.rpow_natCast (4 / 3 : ℝ) 3, ← Real.rpow_mul (by norm_num)] at hr
        norm_num at hr
        linarith
      calc 3 * (2 : ℝ) ^ ((1 : ℝ) / 3) * R / (k : ℝ)
          = (3 * (2 : ℝ) ^ ((1 : ℝ) / 3)) * (R / (k : ℝ)) := by ring
        _ ≤ (3 * (2 : ℝ) ^ ((1 : ℝ) / 3)) * (ρ / 8) :=
            mul_le_mul_of_nonneg_left hR_k_le (by positivity)
        _ < 4 * (ρ / 8) := mul_lt_mul_of_pos_right h2_13 (by positivity)
        _ = ρ / 2 := by ring
    have hy_norm : ‖atrY st.x st.v k - xStar‖ < ρ := by
      have hk3_ne : (k : ℝ) + 3 ≠ 0 := by positivity
      have hsplit : atrY st.x st.v k - xStar =
          ((k : ℝ) / (k + 3)) • (st.x - xStar) + ((3 : ℝ) / (k + 3)) • (st.v - xStar) := by
        have hcoef : ((k : ℝ) / (k + 3) + 3 / (k + 3)) • xStar = xStar := by
          rw [show (k : ℝ) / (k + 3) + 3 / (k + 3) = 1 by field_simp [hk3_ne], one_smul]
        rw [atrY_def]
        calc ((k : ℝ) / (k + 3)) • st.x + ((3 : ℝ) / (k + 3)) • st.v - xStar
            = ((k : ℝ) / (k + 3)) • st.x + ((3 : ℝ) / (k + 3)) • st.v -
                (((k : ℝ) / (k + 3)) • xStar + ((3 : ℝ) / (k + 3)) • xStar) := by
              rw [← add_smul, hcoef]
          _ = ((k : ℝ) / (k + 3)) • (st.x - xStar) + ((3 : ℝ) / (k + 3)) • (st.v - xStar) := by
              module
      have hk3 : (k : ℝ) / (k + 3) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have h3k : (3 : ℝ) / (k + 3) ≤ 3 / (k : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hk_pos_real (by linarith)
      have htri : ‖atrY st.x st.v k - xStar‖ ≤
          ((k : ℝ) / (k + 3)) * ‖st.x - xStar‖ + ((3 : ℝ) / (k + 3)) * ‖st.v - xStar‖ := by
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
      have hb1 : ((k : ℝ) / (k + 3)) * ‖st.x - xStar‖ ≤
          Real.sqrt (288 * M * R ^ 3 / (ν * (k : ℝ) ^ 3)) :=
        (mul_le_mul hk3 hx_bound (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hb2 : ((3 : ℝ) / (k + 3)) * ‖st.v - xStar‖ ≤
          3 * (2 : ℝ) ^ ((1 : ℝ) / 3) * R / (k : ℝ) := by
        calc ((3 : ℝ) / (k + 3)) * ‖st.v - xStar‖
            ≤ (3 / (k : ℝ)) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * R) :=
              mul_le_mul h3k hv_bound (norm_nonneg _) (by positivity)
          _ = 3 * (2 : ℝ) ^ ((1 : ℝ) / 3) * R / (k : ℝ) := by ring
      linarith
    rw [mem_localQuadGradRegion_iff]
    refine ⟨hy_norm.trans_le hρ_le, ?_⟩
    have hlip := norm_grad_sub_grad_le_of_hasBoundedHessian hf.contDiff hκH
      (atrY st.x st.v k) xStar
    rw [hlsc.grad_eq_zero, sub_zero] at hlip
    calc ‖∇ f (atrY st.x st.v k)‖ ≤ κH * ‖atrY st.x st.v k - xStar‖ := hlip
      _ < κH * ρ := mul_lt_mul_of_pos_left hy_norm hκ
      _ = 2 * ν ^ 2 / (9 * M) := by dsimp only [ρ]; field_simp [hκ.ne', hM.ne']

end EnterRegion

/-! ### Section 2: Trust-Region Inactivity -/

section LocalQuadraticDetection

variable {n : ℕ}

/-- **Trust-region constraint inactivity in `\mathcal{LQ}_g`**: under `HasLipschitzHessian f M`,
`ConvexOn ℝ Set.univ f`, and `IsLocalStronglyConvex f xStar ν`, whenever
`y ∈ localQuadGradRegion f M xStar ν`, the `(TR_+)` subproblem at
`(y, rbMuHi f M y, atrRadius f M y)` has dual multiplier `λ = 0` and step
`d = -resolventCLM (gradHessian f y) (rbMuHi f M y) (∇ f y)`. -/
theorem lem_detection_of_local_quadratic {f : EuclideanSpace ℝ (Fin n) → ℝ} {M ν : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    {xStar : EuclideanSpace ℝ (Fin n)} (hlsc : IsLocalStronglyConvex f xStar ν)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ localQuadGradRegion f M xStar ν) :
    let σ := rbMuHi f M y
    let r := atrRadius f M y
    let p := trPlusPair f y σ r
    p.2 = 0 ∧ p.1 = -resolventCLM (gradHessian f y) σ (∇ f y) := by
  intro σ r p
  have hM := hf.M_pos; have hν := hlsc.nu_pos
  by_cases hg : ∇ f y = 0
  · have hr0 : r = 0 := atrRadius_of_grad_eq_zero M hg
    dsimp only [p]
    rw [hr0, trPlusPair_zero, hg, map_zero, neg_zero]
    exact ⟨rfl, rfl⟩
  · have hσ_pos : 0 < σ := rbMuHi_pos hM hg
    have hr_pos : 0 < r := atrRadius_pos hM hg
    have hlow := hessian_lower_of_mem_localQuadPointRegion hf hlsc
      (mem_localQuadPointRegion_of_mem_localQuadGradRegion hy)
    have hH := isPositive_gradHessian_of_convexOn hf_conv hf.contDiff y
    set d : EuclideanSpace ℝ (Fin n) := -resolventCLM (gradHessian f y) σ (∇ f y)
    have hstat : (gradHessian f y + σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) d =
        -∇ f y := by
      dsimp only [d]; rw [map_neg, apply_resolventCLM hH hσ_pos (∇ f y)]
    have hcoerc : (ν / 3 + σ) * ‖d‖ ≤ ‖∇ f y‖ := by
      by_cases hd0 : d = 0
      · rw [hd0, norm_zero, mul_zero]; exact norm_nonneg _
      · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
        have h1 : (ν / 3 + σ) * ‖d‖ ^ 2 ≤ ⟪d, (gradHessian f y + σ •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) d⟫_ℝ := by
          simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
            inner_smul_right, real_inner_self_eq_norm_sq]
          linarith [hlow.2.2.2.2.2 d]
        have h2 : ⟪d, -∇ f y⟫_ℝ ≤ ‖d‖ * ‖∇ f y‖ := by
          rw [← norm_neg (∇ f y)]
          exact (abs_le.mp (abs_real_inner_le_norm d (-∇ f y))).2
        rw [hstat] at h1
        have h3 : (ν / 3 + σ) * ‖d‖ * ‖d‖ ≤ ‖∇ f y‖ * ‖d‖ := by linarith
        exact le_of_mul_le_mul_right h3 hd_pos
    have hσ_lt_ν3 : σ < ν / 3 := by
      have hg_lt : ‖∇ f y‖ < 2 * ν ^ 2 / (9 * M) := ((mem_localQuadGradRegion_iff).mp hy).2
      have hsq : σ ^ 2 < (ν / 3) ^ 2 := by
        dsimp only [σ]
        rw [rbMuHi_sq f hM.le y]
        calc (M / 2 : ℝ) * ‖∇ f y‖ < (M / 2 : ℝ) * (2 * ν ^ 2 / (9 * M)) :=
              mul_lt_mul_of_pos_left hg_lt (by positivity)
          _ = (ν / 3) ^ 2 := by field_simp [hM.ne']; ring
      nlinarith [hσ_pos, hν]
    have hd_lt_r : ‖d‖ < r := by
      have h2σ_pos : 0 < 2 * σ := by linarith
      have hden_gt : 2 * σ < ν / 3 + σ := by linarith
      have hgn_pos : 0 < ‖∇ f y‖ := norm_pos_iff.mpr hg
      calc ‖d‖ ≤ ‖∇ f y‖ / (ν / 3 + σ) := (le_div_iff₀' (by linarith)).mpr hcoerc
        _ < ‖∇ f y‖ / (2 * σ) := div_lt_div_of_pos_left hgn_pos h2σ_pos hden_gt
        _ = r := by
            have heq := two_mul_rbMuHi_mul_atrRadius f hM y
            change 2 * σ * r = ‖∇ f y‖ at heq
            rw [div_eq_iff h2σ_pos.ne']
            linarith
    have hKKT : IsTRPlusKKT f y σ r d 0 := by
      rw [isTRPlusKKT_iff, Optimization.isTrBallOpKKT_iff]
      refine ⟨le_rfl, hd_lt_r.le, zero_mul _, by simpa using hstat, fun v ↦ ?_⟩
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, zero_smul, add_zero,
        inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      exact add_nonneg (hH.inner_nonneg_right v) (mul_nonneg hσ_pos.le (sq_nonneg _))
    have hpair := trPlusPair_eq_of_isTRPlusKKT hf_conv hf.contDiff hσ_pos hr_pos hKKT
    dsimp only [p]; rw [hpair]; exact ⟨rfl, rfl⟩

end LocalQuadraticDetection

/-! ### Section 3: Local Quadratic Convergence Theorem
-/

section LocalQuadraticConvergence

variable {n : ℕ}

private lemma eta_mul_log_sq_lt_one {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1) :
    η * (Real.log (1 / η)) ^ 2 < 1 := by
  have hs_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη_pos
  have hlog_inv : Real.log (1 / η) = 2 * Real.log (1 / Real.sqrt η) := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.sqrt_eq_rpow,
      Real.log_rpow hη_pos]
    ring
  have harg : 0 < (Real.sqrt η * Real.exp 1)⁻¹ :=
    inv_pos.mpr (mul_pos hs_pos (Real.exp_pos 1))
  have hlog_le := Real.log_le_sub_one_of_pos harg
  rw [Real.log_inv, Real.log_mul hs_pos.ne' (Real.exp_ne_zero 1), Real.log_exp] at hlog_le
  have hmul : Real.sqrt η * Real.log (1 / Real.sqrt η) ≤ 1 / Real.exp 1 := by
    have h1 := mul_le_mul_of_nonneg_left hlog_le hs_pos.le
    have h2 : Real.sqrt η * ((Real.sqrt η * Real.exp 1)⁻¹ - 1) =
        1 / Real.exp 1 - Real.sqrt η := by
      field_simp [hs_pos.ne', Real.exp_ne_zero 1]
    have h3 : Real.sqrt η * -(Real.log (Real.sqrt η) + 1) =
        -Real.sqrt η * Real.log (Real.sqrt η) - Real.sqrt η := by ring
    rw [h2, h3] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hprod : Real.sqrt η * Real.log (1 / η) ≤ 2 / Real.exp 1 := by
    calc Real.sqrt η * Real.log (1 / η)
        = 2 * (Real.sqrt η * Real.log (1 / Real.sqrt η)) := by rw [hlog_inv]; ring
      _ ≤ 2 * (1 / Real.exp 1) := by gcongr
      _ = 2 / Real.exp 1 := by ring
  have hprod_nn : 0 ≤ Real.sqrt η * Real.log (1 / η) :=
    mul_nonneg hs_pos.le (Real.log_pos (one_lt_one_div hη_pos hη_lt)).le
  have hsq := sq_le_sq' (by linarith [Real.exp_pos 1]) hprod
  rw [mul_pow, Real.sq_sqrt hη_pos.le, div_pow] at hsq
  have hexp : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp_sq : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
  have hlt1 : (2 : ℝ) ^ 2 / (Real.exp 1) ^ 2 < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  exact hsq.trans_lt hlt1

/-- Local Detection convergence on `\mathcal{LQ}_g`:
for any fixed `y ∈ localQuadGradRegion f M xStar ν`, there exists `epsStar > 0` such that for all
`0 < epsG < min epsStar (1 / newtonQuadConst M ν)`, `(TR_+)` yields `λ = 0`, `localDetection`
terminates early (`et = true`) with `IsEpsStatSol f epsG ld.point`, and executes at most
`⌈log₂(log(1 / (C(M, ν) * epsG)) / log(1 / η₀))⌉` Newton steps (`0` when Track 0 fires). -/
theorem localDetection_of_mem_localQuadGradRegion {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {M κH ν : ℝ} (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    (hκH : HasBoundedHessian f κH) {xStar : EuclideanSpace ℝ (Fin n)}
    (hlsc : IsLocalStronglyConvex f xStar ν) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ localQuadGradRegion f M xStar ν) :
    ∃ epsStar > 0, ∀ {epsG : ℝ},
      0 < epsG → epsG < min epsStar (1 / newtonQuadConst M ν) →
      let p := trPlusPair f y (rbMuHi f M y) (atrRadius f M y)
      let ld := localDetection f M κH y (rbMuHi f M y) p.1 epsG
      p.2 = 0 ∧ ld.et = true ∧ IsEpsStatSol f epsG ld.point ∧
        ((track0Cond M κH epsG p.1 ∧ ld.oracleCalls = 0) ∨
         (¬ track0Cond M κH epsG p.1 ∧ ∇ f y ≠ 0 ∧
           1 ≤ ld.oracleCalls ∧
           ld.oracleCalls ≤ Nat.ceil (Real.logb 2 (Real.log (1 / (newtonQuadConst M ν * epsG)) /
             Real.log (1 / (‖∇ f y‖ * newtonQuadConst M ν)))))) := by
  have hM := hf.M_pos; have hν := hlsc.nu_pos; have hC := newtonQuadConst_pos hM hν
  obtain ⟨hp_lam, hp_step⟩ := lem_detection_of_local_quadratic hf hf_conv hlsc hy
  by_cases hg : ∇ f y = 0
  · refine ⟨1, zero_lt_one, fun {epsG} heps _ ↦ ?_⟩
    have hp1_zero : (trPlusPair f y (rbMuHi f M y) (atrRadius f M y)).1 = 0 := by
      rw [hp_step, hg, map_zero, neg_zero]
    have ht0 : track0Cond M κH epsG (trPlusPair f y (rbMuHi f M y) (atrRadius f M y)).1 := by
      rw [track0Cond_iff, hp1_zero, norm_zero]
      exact le_min (div_pos heps (mul_pos two_pos hκH.κH_pos)).le (Real.sqrt_nonneg _)
    have hld_eq := localDetection_of_track0 (f := f) (M := M) (κH := κH)
      (y := y) (μPlus := rbMuHi f M y)
      (dPlus := (trPlusPair f y (rbMuHi f M y) (atrRadius f M y)).1) (epsG := epsG) ht0
    refine ⟨hp_lam, by simp [hld_eq], ?_, Or.inl ⟨ht0, by simp [hld_eq]⟩⟩
    rw [isEpsStatSol_iff, hld_eq]
    simp [hg, heps.le]
  · set η₀ : ℝ := ‖∇ f y‖ * newtonQuadConst M ν
    have hη₀_pos : 0 < η₀ := mul_pos (norm_pos_iff.mpr hg) hC
    have hη₀_lt : η₀ < 1 := norm_grad_mul_newtonQuadConst_lt_one hf hlsc hy
    have hlog_pos : 0 < Real.log (1 / η₀) := Real.log_pos (one_lt_one_div hη₀_pos hη₀_lt)
    set epsStar : ℝ := (1 / newtonQuadConst M ν) * (η₀ * Real.log (1 / η₀)) ^ 2
    have hepsStar_pos : 0 < epsStar := by dsimp only [epsStar]; positivity
    have hepsStar_lt_grad : epsStar < ‖∇ f y‖ := by
      dsimp only [epsStar]
      have hlt := mul_lt_mul_of_pos_left (eta_mul_log_sq_lt_one hη₀_pos hη₀_lt)
        (div_pos hη₀_pos hC)
      refine hlt.trans_eq' ?_ |>.trans_eq ?_
      · dsimp only [η₀]; field_simp [hC.ne']
      · dsimp only [η₀]; field_simp [hC.ne']
    refine ⟨epsStar, hepsStar_pos, fun {epsG} heps heps_lt ↦ ?_⟩
    have heps_le_star : epsG ≤ epsStar := (heps_lt.trans_le (min_le_left _ _)).le
    have heps_lt_grad : epsG < ‖∇ f y‖ := heps_le_star.trans_lt hepsStar_lt_grad
    have heps_lt_invC : epsG < 1 / newtonQuadConst M ν := heps_lt.trans_le (min_le_right _ _)
    set p := trPlusPair f y (rbMuHi f M y) (atrRadius f M y)
    have hr_or : 0 < atrRadius f M y ∨ (atrRadius f M y = 0 ∧ ∇ f y = 0) :=
      Or.inl (atrRadius_pos hM hg)
    have hKKT0 : IsTRPlusKKT f y (rbMuHi f M y)
        ((1 / Real.sqrt (2 * M)) * (‖∇ f y‖) ^ ((1 : ℝ) / 2)) p.1 0 := by
      rw [← hp_lam]; exact trPlusPair_isTRPlusKKT hf_conv hf.contDiff y (rbMuHi_nonneg f M y) hr_or
    by_cases ht0 : track0Cond M κH epsG p.1
    · have hld_eq := localDetection_of_track0 (f := f) (M := M) (κH := κH) (y := y)
        (μPlus := rbMuHi f M y) (dPlus := p.1) (epsG := epsG) ht0
      refine ⟨hp_lam, by simp [hld_eq], ?_, Or.inl ⟨ht0, by simp [hld_eq]⟩⟩
      exact localDetection_et_true_stat hf hκH heps hKKT0 (by simp [hld_eq])
    · have hrec : ∀ i : ℕ, ‖∇ f (newtonSeq f y (i + 1))‖ ≤
          newtonQuadConst M ν * ‖∇ f (newtonSeq f y i)‖ ^ 2 := fun i ↦ by
        rw [newtonQuadConst_def]
        exact (newtonSeq_mem_localQuadGradRegion_and_le hf hlsc hy i).2.1
      have hη₀_pos' : 0 < newtonQuadConst M ν * ‖∇ f (newtonSeq f y 0)‖ := by
        dsimp only [η₀] at hη₀_pos
        rwa [newtonSeq_zero, mul_comm]
      have hη₀_lt' : newtonQuadConst M ν * ‖∇ f (newtonSeq f y 0)‖ < 1 := by
        dsimp only [η₀] at hη₀_lt
        rwa [newtonSeq_zero, mul_comm]
      have heps_le' : epsG ≤ 1 / newtonQuadConst M ν *
          (newtonQuadConst M ν * ‖∇ f (newtonSeq f y 0)‖ *
            Real.log (1 / (newtonQuadConst M ν * ‖∇ f (newtonSeq f y 0)‖))) ^ 2 := by
        dsimp only [epsStar, η₀] at heps_le_star
        rwa [newtonSeq_zero, mul_comm (newtonQuadConst M ν)]
      obtain ⟨hlog_le, ha_le⟩ := loglog_vs_log_sInf_le (a := fun i ↦ ‖∇ f (newtonSeq f y i)‖)
        hC hrec hη₀_pos' hη₀_lt' heps heps_le'
      set iMin : ℕ := sInf {i : ℕ | ‖∇ f (newtonSeq f y i)‖ ≤ epsG}
      have hiMin_ge_one : 1 ≤ iMin := by
        by_contra h0
        have hi0 : iMin = 0 := by omega
        have h0_le : ‖∇ f y‖ ≤ epsG := by simpa [iMin, hi0] using ha_le
        linarith
      have hnewt_eq : ∀ i, newtonIterate f y i = newtonSeq f y i := fun i ↦ rfl
      have ht1_true : (localDetectionTrack1 f y epsG).2.1 = true := by
        rw [localDetectionTrack1_def]
        exact track1Run_true_of_exists f y epsG hiMin_ge_one hlog_le (hnewt_eq iMin ▸ ha_le)
      have hld_eq := localDetection_of_track1_true (f := f) (M := M) (κH := κH) (y := y)
        (μPlus := rbMuHi f M y) (dPlus := p.1) (epsG := epsG) ht0 ht1_true
      set j₀ : ℕ := Nat.ceil (Real.logb 2
        (Real.log (1 / (newtonQuadConst M ν * epsG)) / Real.log (1 / η₀)))
      have hj₀_le : ‖∇ f (newtonSeq f y j₀)‖ ≤ epsG :=
        (newtonSeq_norm_grad_le_of_ge hf hlsc heps heps_lt_invC hy).2.2 j₀ le_rfl
      have hiMin_le_j₀ : iMin ≤ j₀ := Nat.sInf_le hj₀_le
      have ht1_calls : (localDetectionTrack1 f y epsG).2.2 ≤ iMin := by
        by_contra hlt
        push Not at hlt
        have hgt := (track1Run_of_true f y epsG ht1_true).2.2.2 iMin hiMin_ge_one hlt
        rw [hnewt_eq] at hgt
        linarith
      have ht1_ge_one : 1 ≤ (localDetectionTrack1 f y epsG).2.2 :=
        (localDetectionTrack1_of_true ht1_true).1
      refine ⟨hp_lam, by simp [hld_eq], ?_, Or.inr ⟨ht0, hg, ?_, ?_⟩⟩
      · exact localDetection_et_true_stat hf hκH heps hKKT0 (by simp [hld_eq])
      · simp only [hld_eq]; exact ht1_ge_one
      · simp only [hld_eq]; exact ht1_calls.trans hiMin_le_j₀

private lemma rbRun_done_state_eq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {M : ℝ} {s : RBBisectionState n} {N₁ N₂ : ℕ}
    (h1 : (rbRun f y M N₁ s).done = true) (h2 : (rbRun f y M N₂ s).done = true) :
    rbRun f y M N₁ s = rbRun f y M N₂ s := by
  rcases le_total N₁ N₂ with hle | hle
  · exact (rbRun_freeze hle h1).symm
  · exact rbRun_freeze hle h2

/-- Trajectory independence of Algorithm 1: whenever two gradient tolerances `epsG₁, epsG₂ > 0`
both keep `atrRun` non-terminated through step `k`, their primal iterates, dual minimizers,
gradient sums, and iteration counters match identically at every `m ≤ k`. -/
theorem atrRun_state_eq_of_not_terminated {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf : HasLipschitzHessian f M)
    (hκH : HasBoundedHessian f κH) {epsG₁ epsG₂ : ℝ} (heps₁ : 0 < epsG₁) (heps₂ : 0 < epsG₂)
    (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (hnt₁ : (atrRun f M κH epsG₁ x₀ k).terminated = false)
    (hnt₂ : (atrRun f M κH epsG₂ x₀ k).terminated = false) :
    ∀ m ≤ k,
      (atrRun f M κH epsG₁ x₀ m).x = (atrRun f M κH epsG₂ x₀ m).x ∧
      (atrRun f M κH epsG₁ x₀ m).v = (atrRun f M κH epsG₂ x₀ m).v ∧
      (atrRun f M κH epsG₁ x₀ m).s = (atrRun f M κH epsG₂ x₀ m).s ∧
      (atrRun f M κH epsG₁ x₀ m).k = (atrRun f M κH epsG₂ x₀ m).k := by
  intro m hm
  induction m with
  | zero => simp [atrRun_zero, atrInit_def]
  | succ m ih =>
    have hm_le := Nat.le_of_succ_le hm
    obtain ⟨hx, hv, hs, hk⟩ := ih hm_le
    have hm1_nt := atrRun_not_terminated_le hm hnt₁
    have hm2_nt := atrRun_not_terminated_le hm hnt₂
    have hm1_prev := atrRun_not_terminated_prev hm1_nt
    have hm2_prev := atrRun_not_terminated_prev hm2_nt
    set st₁ := atrRun f M κH epsG₁ x₀ m
    set st₂ := atrRun f M κH epsG₂ x₀ m
    have hy : atrY st₁.x st₁.v st₁.k = atrY st₂.x st₂.v st₂.k := by rw [hx, hv, hk]
    set y := atrY st₁.x st₁.v st₁.k
    set p := trPlusPair f y (rbMuHi f M y) (atrRadius f M y)
    have hM := hf.M_pos
    have hr_or : 0 < atrRadius f M y ∨ (atrRadius f M y = 0 ∧ ∇ f y = 0) := by
      by_cases hg : ∇ f y = 0
      · exact Or.inr ⟨atrRadius_of_grad_eq_zero M hg, hg⟩
      · exact Or.inl (atrRadius_pos hM hg)
    have hKKT := trPlusPair_isTRPlusKKT hf_conv hf.contDiff y (rbMuHi_nonneg f M y) hr_or
    have hxNext_eq :
        (atrRun f M κH epsG₁ x₀ (m + 1)).x = (atrRun f M κH epsG₂ x₀ (m + 1)).x := by
      by_cases hp0 : p.2 = 0
      · set ld₁ := localDetection f M κH y (rbMuHi f M y) p.1 epsG₁
        set ld₂ := localDetection f M κH y (rbMuHi f M y) p.1 epsG₂
        have hp0' : (trPlusPair f (atrY st₂.x st₂.v st₂.k)
            (rbMuHi f M (atrY st₂.x st₂.v st₂.k))
            (atrRadius f M (atrY st₂.x st₂.v st₂.k))).2 = 0 := by
          simpa only [← hy] using hp0
        have hld₁_f : ld₁.et = false := by
          by_contra hlt
          rw [atrRun_succ, atrStep_of_not_terminated_lam_eq_zero_et_true x₀ hm1_prev hp0
            (Bool.eq_true_of_not_eq_false hlt)] at hm1_nt
          simp at hm1_nt
        have hld₂_f : ld₂.et = false := by
          by_contra hlt
          have hlt' : (localDetection f M κH (atrY st₂.x st₂.v st₂.k)
              (rbMuHi f M (atrY st₂.x st₂.v st₂.k))
              (trPlusPair f (atrY st₂.x st₂.v st₂.k) (rbMuHi f M (atrY st₂.x st₂.v st₂.k))
                (atrRadius f M (atrY st₂.x st₂.v st₂.k))).1 epsG₂).et = true := by
            rw [← hy]
            exact Bool.eq_true_of_not_eq_false hlt
          rw [atrRun_succ, atrStep_of_not_terminated_lam_eq_zero_et_true x₀ hm2_prev hp0' hlt']
            at hm2_nt
          simp at hm2_nt
        have ht0₁ : ¬ track0Cond M κH epsG₁ p.1 := fun h0 ↦ by
          dsimp only [ld₁] at hld₁_f; rw [localDetection_of_track0 h0] at hld₁_f; simp at hld₁_f
        have ht0₂ : ¬ track0Cond M κH epsG₂ p.1 := fun h0 ↦ by
          dsimp only [ld₂] at hld₂_f; rw [localDetection_of_track0 h0] at hld₂_f; simp at hld₂_f
        have ht1₁ : (localDetectionTrack1 f y epsG₁).2.1 = false := by
          by_contra hnot
          have ht := localDetection_of_track1_true (f := f) (M := M) (κH := κH) (y := y)
            (μPlus := rbMuHi f M y) (dPlus := p.1) (epsG := epsG₁) ht0₁
            (Bool.eq_true_of_not_eq_false hnot)
          dsimp only [ld₁] at hld₁_f; rw [ht] at hld₁_f; simp at hld₁_f
        have ht1₂ : (localDetectionTrack1 f y epsG₂).2.1 = false := by
          by_contra hnot
          have ht := localDetection_of_track1_true (f := f) (M := M) (κH := κH) (y := y)
            (μPlus := rbMuHi f M y) (dPlus := p.1) (epsG := epsG₂) ht0₂
            (Bool.eq_true_of_not_eq_false hnot)
          dsimp only [ld₂] at hld₂_f; rw [ht] at hld₂_f; simp at hld₂_f
        have hKKT0 : IsTRPlusKKT f y (rbMuHi f M y)
            ((1 / Real.sqrt (2 * M)) * (‖∇ f y‖) ^ ((1 : ℝ) / 2)) p.1 0 := by
          rw [← hp0]; exact hKKT
        have hdone₁ : (localDetectionTrack2 f M κH y (rbMuHi f M y) p.1 epsG₁).done = true :=
          (lem_rboutput_rbRun hf_conv hf.contDiff hM hκH heps₁ ht0₁ hKKT0 le_rfl).1
        have hdone₂ : (localDetectionTrack2 f M κH y (rbMuHi f M y) p.1 epsG₂).done = true :=
          (lem_rboutput_rbRun hf_conv hf.contDiff hM hκH heps₂ ht0₂ hKKT0 le_rfl).1
        have hrb_eq := rbRun_done_state_eq hdone₁ hdone₂
        have hld₁_pt :
            ld₁.point = y + (localDetectionTrack2 f M κH y (rbMuHi f M y) p.1 epsG₁).d := by
          dsimp only [ld₁]; rw [localDetection_of_track1_false ht0₁ ht1₁]
        have hld₂_pt :
            ld₂.point = y + (localDetectionTrack2 f M κH y (rbMuHi f M y) p.1 epsG₂).d := by
          dsimp only [ld₂]; rw [localDetection_of_track1_false ht0₂ ht1₂]
        have hld₂_f' : (localDetection f M κH (atrY st₂.x st₂.v st₂.k)
            (rbMuHi f M (atrY st₂.x st₂.v st₂.k))
            (trPlusPair f (atrY st₂.x st₂.v st₂.k) (rbMuHi f M (atrY st₂.x st₂.v st₂.k))
              (atrRadius f M (atrY st₂.x st₂.v st₂.k))).1 epsG₂).et = false := by
          simpa only [← hy] using hld₂_f
        rw [atrRun_succ, atrStep_of_not_terminated_lam_eq_zero_et_false x₀ hm1_prev hp0 hld₁_f,
          atrRun_succ, atrStep_of_not_terminated_lam_eq_zero_et_false x₀ hm2_prev hp0' hld₂_f']
        dsimp only [ld₁, ld₂] at hld₁_pt hld₂_pt
        rw [hld₁_pt, ← hy, hld₂_pt]
        exact congrArg (y + ·) (congrArg RBBisectionState.d hrb_eq)
      · have hp' : (trPlusPair f (atrY st₂.x st₂.v st₂.k)
            (rbMuHi f M (atrY st₂.x st₂.v st₂.k))
            (atrRadius f M (atrY st₂.x st₂.v st₂.k))).2 ≠ 0 := by
          simpa only [← hy] using hp0
        rw [atrRun_succ, atrStep_of_not_terminated_lam_ne_zero x₀ hm1_prev hp0,
          atrRun_succ, atrStep_of_not_terminated_lam_ne_zero x₀ hm2_prev hp']
        dsimp only
        rw [← hy]
    have hinv₁ := atrRun_state_invariants f M κH epsG₁ x₀ (m + 1) hm1_nt
    have hinv₂ := atrRun_state_invariants f M κH epsG₂ x₀ (m + 1) hm2_nt
    have hs_next : (atrRun f M κH epsG₁ x₀ (m + 1)).s =
        (atrRun f M κH epsG₂ x₀ (m + 1)).s := by
      have hm1_k : st₁.k = m := (atrRun_state_invariants f M κH epsG₁ x₀ m hm1_prev).1
      have hm2_k : st₂.k = m := (atrRun_state_invariants f M κH epsG₂ x₀ m hm2_prev).1
      have h1 : (atrRun f M κH epsG₁ x₀ (m + 1)).s =
          st₁.s + atrA st₁.k • ∇ f (atrRun f M κH epsG₁ x₀ (m + 1)).x := by
        rw [hinv₁.2.1, atrGradSum_succ,
          ← (atrRun_state_invariants f M κH epsG₁ x₀ m hm1_prev).2.1, hm1_k]
      have h2 : (atrRun f M κH epsG₂ x₀ (m + 1)).s =
          st₂.s + atrA st₂.k • ∇ f (atrRun f M κH epsG₂ x₀ (m + 1)).x := by
        rw [hinv₂.2.1, atrGradSum_succ,
          ← (atrRun_state_invariants f M κH epsG₂ x₀ m hm2_prev).2.1, hm2_k]
      rw [h1, h2, hs, hk, hxNext_eq]
    have hv_next : (atrRun f M κH epsG₁ x₀ (m + 1)).v =
        (atrRun f M κH epsG₂ x₀ (m + 1)).v := by
      rw [hinv₁.2.2, hinv₂.2.2, hs_next]
    exact ⟨hxNext_eq, hv_next, hs_next, by rw [hinv₁.1, hinv₂.1]⟩

/-- **Local quadratic convergence of Algorithm 1**:
under `HasLipschitzHessian f M`, `ConvexOn ℝ Set.univ f`, `HasBoundedHessian f κH`, and
`IsLocalStronglyConvex f xStar ν`, for `K := atrEnterRegionIter M κH ν x₀ xStar`, there exists
`epsStar > 0` such that whenever `0 < epsG < min epsStar (1 / newtonQuadConst M ν)`:
1. `atrRun f M κH epsG x₀ (K + 1)` has terminated (`ET = true`) and outputs an
   `epsG`-stationary solution `IsEpsStatSol f epsG (atrRun f M κH epsG x₀ (K + 1)).x`; and
2. if `atrRun` had not already terminated prior to step `K`, then step `K` entered
   `y_K ∈ localQuadGradRegion f M xStar ν`, triggered `λ_K = 0`, and its `localDetection` call
   terminated early with at most `O(log log(1 / ε_g))` Newton steps (specifically `0` if Track 0
   fired, or `Nat.ceil (Real.logb 2 (Real.log (1 / (C(M, ν) * epsG)) / Real.log (1 / η₀)))` if
   Track 1 fired). -/
theorem thm_local_quadratic_convergence {f : EuclideanSpace ℝ (Fin n) → ℝ} {M κH ν : ℝ}
    (hf : HasLipschitzHessian f M) (hf_conv : ConvexOn ℝ Set.univ f)
    (hκH : HasBoundedHessian f κH) {xStar : EuclideanSpace ℝ (Fin n)}
    (hlsc : IsLocalStronglyConvex f xStar ν) (x₀ : EuclideanSpace ℝ (Fin n)) :
    let K := atrEnterRegionIter M κH ν x₀ xStar
    ∃ epsStar > 0, ∀ {epsG : ℝ},
      0 < epsG → epsG < min epsStar (1 / newtonQuadConst M ν) →
      let stK := atrRun f M κH epsG x₀ K
      let stNext := atrRun f M κH epsG x₀ (K + 1)
      stNext.terminated = true ∧ IsEpsStatSol f epsG stNext.x ∧
        (stK.terminated = false →
          let yK := atrY stK.x stK.v K
          let pK := trPlusPair f yK (rbMuHi f M yK) (atrRadius f M yK)
          let ldK := localDetection f M κH yK (rbMuHi f M yK) pK.1 epsG
          yK ∈ localQuadGradRegion f M xStar ν ∧ pK.2 = 0 ∧ ldK.et = true ∧
            ((track0Cond M κH epsG pK.1 ∧ ldK.oracleCalls = 0) ∨
             (¬ track0Cond M κH epsG pK.1 ∧ ∇ f yK ≠ 0 ∧ 1 ≤ ldK.oracleCalls ∧
               ldK.oracleCalls ≤ Nat.ceil (Real.logb 2
                 (Real.log (1 / (newtonQuadConst M ν * epsG)) /
                   Real.log (1 / (‖∇ f yK‖ * newtonQuadConst M ν))))))) := by
  intro K
  classical
  by_cases hex : ∃ eps₀ > 0, (atrRun f M κH eps₀ x₀ K).terminated = false
  · obtain ⟨eps₀, heps₀_pos, hnt₀⟩ := hex
    set st₀ := atrRun f M κH eps₀ x₀ K
    set y₀ := atrY st₀.x st₀.v K
    have hy₀ : y₀ ∈ localQuadGradRegion f M xStar ν :=
      lem_enter_region hf hf_conv hκH hlsc heps₀_pos x₀ hnt₀ le_rfl
    obtain ⟨epsStar, hepsStar_pos, hloc⟩ :=
      localDetection_of_mem_localQuadGradRegion hf hf_conv hκH hlsc hy₀
    refine ⟨epsStar, hepsStar_pos, fun {epsG} heps heps_lt ↦ ?_⟩
    by_cases htK : (atrRun f M κH epsG x₀ K).terminated = true
    · have hnext_eq : atrRun f M κH epsG x₀ (K + 1) = atrRun f M κH epsG x₀ K := by
        rw [atrRun_succ, atrStep_of_terminated _ _ _ _ _ htK]
      refine ⟨by rw [hnext_eq, htK], ?_, fun hfalse ↦ absurd htK (by simp [hfalse])⟩
      rw [hnext_eq]
      exact atrRun_terminated_stat hf hf_conv hκH heps x₀ K htK
    · have hntK : (atrRun f M κH epsG x₀ K).terminated = false := Bool.eq_false_iff.mpr htK
      have heq := atrRun_state_eq_of_not_terminated hf_conv hf hκH heps heps₀_pos x₀ hntK hnt₀ K
        le_rfl
      have hyK_eq : atrY (atrRun f M κH epsG x₀ K).x (atrRun f M κH epsG x₀ K).v K = y₀ := by
        dsimp only [y₀]; rw [heq.1, heq.2.1]
      have hk_eq : (atrRun f M κH epsG x₀ K).k = K :=
        (atrRun_state_invariants f M κH epsG x₀ K hntK).1
      obtain ⟨hp_lam, hld_et, hld_stat, hld_calls⟩ := hloc heps heps_lt
      set stK := atrRun f M κH epsG x₀ K
      set yK := atrY stK.x stK.v K
      set pK := trPlusPair f yK (rbMuHi f M yK) (atrRadius f M yK)
      set ldK := localDetection f M κH yK (rbMuHi f M yK) pK.1 epsG
      have hyK_eq' : yK = y₀ := hyK_eq
      have hp_lam' : pK.2 = 0 := by dsimp only [pK]; rwa [hyK_eq']
      have hld_et' : ldK.et = true := by dsimp only [ldK, pK]; rwa [hyK_eq']
      have hstep : atrRun f M κH epsG x₀ (K + 1) =
          ⟨ldK.point, stK.v, stK.s, stK.k, true, stK.oracleCalls + 1 + ldK.oracleCalls⟩ := by
        rw [atrRun_succ]
        have h1 := atrStep_of_not_terminated_lam_eq_zero_et_true x₀ hntK
          (by simpa [hk_eq] using hp_lam') (by simpa [hk_eq] using hld_et')
        simpa only [stK, yK, pK, ldK, hk_eq] using h1
      refine ⟨by rw [hstep], ?_, fun _ ↦ ?_⟩
      · rw [hstep]
        dsimp only [ldK, pK] at hld_stat ⊢
        simpa only [hyK_eq'] using hld_stat
      · refine ⟨?_, hp_lam', hld_et', ?_⟩
        · change yK ∈ localQuadGradRegion f M xStar ν
          rw [hyK_eq']
          exact hy₀
        · rw [show atrY stK.x stK.v K = y₀ from hyK_eq]
          exact hld_calls
  · push Not at hex
    refine ⟨1, zero_lt_one, fun {epsG} heps _ ↦ ?_⟩
    have htK : (atrRun f M κH epsG x₀ K).terminated = true :=
      Bool.eq_true_of_not_eq_false (hex epsG heps)
    have hnext_eq : atrRun f M κH epsG x₀ (K + 1) = atrRun f M κH epsG x₀ K := by
      rw [atrRun_succ, atrStep_of_terminated _ _ _ _ _ htK]
    refine ⟨by rw [hnext_eq, htK], ?_, fun hfalse ↦ absurd htK (by simp [hfalse])⟩
    rw [hnext_eq]
    exact atrRun_terminated_stat hf hf_conv hκH heps x₀ K htK

end LocalQuadraticConvergence

end Papers.arxiv_2511_00680
