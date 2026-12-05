module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Tony Cai, Abhinav Chakraborty, Yichen
   Wang, "Optimal Differentially Private Ranking from Pairwise Comparisons", arXiv:2507.09388,
   https://arxiv.org/abs/2507.09388v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09388.IndivFixedPoint

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Fintype.BigOperators

/-!
# Individual-DP Fixed-Point Step 3 (Coordinatewise MVT Contraction)

Isolates the coordinatewise mean-value contraction lemma `fixedPoint_step3` for the leave-one-out
individual-DP perturbed MLE fixed-point analysis.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Finset
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2507_09388

private lemma le_of_sq_le_sq_nn {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b :=
  (le_abs_self a).trans (abs_le_of_sq_le_sq h hb)

private lemma norm_ofLp_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.ofLp x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ by
    rw [Real.norm_eq_abs]
    exact le_of_sq_le_sq_nn (by
      rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) (norm_nonneg x)

private lemma indivRate₂_nonneg {n m L : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ indivRate₂ n m L lam := by
  have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [indivRate₂_def]; positivity

private lemma eta_mul_sqrt_le {η M S L c : ℝ} (hS : 0 < S) (hc : 0 ≤ c) (hη : η ≤ (M * S)⁻¹) :
    η * (c * Real.sqrt (S * L)) ≤ (c / M) * Real.sqrt (L / S) :=
  (mul_le_mul_of_nonneg_right hη (by positivity)).trans_eq <| by
    have hinv : S⁻¹ * Real.sqrt (S * L) = Real.sqrt (L / S) := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hS.le), ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; field_simp [hS.ne']
    rw [mul_inv, show M⁻¹ * S⁻¹ * (c * Real.sqrt (S * L)) =
      (c / M) * (S⁻¹ * Real.sqrt (S * L)) by ring, hinv]

private lemma eta_mul_le_div {η M S c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hη : η ≤ (M * S)⁻¹) :
    η * (c * x) ≤ (c / M) * (x / S) :=
  (mul_le_mul_of_nonneg_right hη (mul_nonneg hc hx)).trans_eq (by rw [mul_inv]; ring)

private lemma exists_deriv_eq_sub {F : ℝ → ℝ} (hF : Differentiable ℝ F) (a b : ℝ) :
    ∃ c : ℝ, min a b ≤ c ∧ c ≤ max a b ∧ F a - F b = deriv F c * (a - b) := by
  have h1 {x y : ℝ} (hxy : x < y) : ∃ c, x ≤ c ∧ c ≤ y ∧ F x - F y = deriv F c * (x - y) := by
    obtain ⟨c, hc, hs⟩ :=
      exists_deriv_eq_slope F hxy hF.continuous.continuousOn hF.differentiableOn
    exact ⟨c, hc.1.le, hc.2.le, by have := (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp hs; linarith⟩
  rcases lt_trichotomy a b with h | rfl | h
  · obtain ⟨c, p1, p2, p3⟩ := h1 h; exact ⟨c, by simp [h.le, p1], by simp [h.le, p2], p3⟩
  · exact ⟨a, by simp⟩
  · obtain ⟨c, p1, p2, p3⟩ := h1 h
    exact ⟨c, by simp [h.le, p1], by simp [h.le, p2], by linear_combination -p3⟩

private lemma deriv_pos_of_regularLink {F : ℝ → ℝ} {κ₁ κ₂ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (x : ℝ) : 0 < deriv F x := by
  refine lt_of_le_of_ne (hF.deriv_nonneg x) fun hz ↦ ?_
  have hF0 : ∀ t : ℝ, F t ≠ 0 := fun t ↦ ne_of_gt (hF.range_open t).1
  have hdiff1 : Differentiable ℝ F := hF.contDiff.differentiable (by norm_num)
  have hdiff2 : Differentiable ℝ (deriv F) := hF.contDiff.differentiable_deriv_two
  let g : ℝ → ℝ := deriv (fun t ↦ -Real.log (F t))
  have hg_eq : g = fun t ↦ -deriv F t / F t := by
    ext t
    have h := ((hdiff1 t).hasDerivAt.log (hF0 t)).neg
    simpa [g, neg_div] using h.deriv
  have hg_diff : Differentiable ℝ g := by
    rw [hg_eq]
    exact fun t ↦ ((hdiff2 t).neg.div (hdiff1 t) (hF0 t))
  obtain ⟨c, _, hs⟩ := exists_deriv_eq_slope g (by linarith : x < x + 1)
    hg_diff.continuous.continuousOn hg_diff.differentiableOn
  have hpos := hF.negLog_hess_pos c
  change 0 < deriv g c at hpos
  rw [hs, hg_eq] at hpos
  dsimp only at hpos
  rw [← hz] at hpos
  simp only [neg_zero, zero_div, sub_zero, add_sub_cancel_left, div_one, neg_div,
    Left.neg_pos_iff] at hpos
  have hnonneg : 0 ≤ deriv F (x + 1) / F (x + 1) :=
    div_nonneg (hF.deriv_nonneg (x + 1)) (hF.range_open (x + 1)).1.le
  linarith

private lemma rho2_pos {F : ℝ → ℝ} {κ₁ κ₂ c₀ : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (c : IndivUpperConsts F κ₁ κ₂ c₀) : 0 < c.ρ₂ := by
  have hM := c.Mcoef_pos hF; rw [c.ρ₂_eq]; positivity [c.cF_pos]

private lemma eta_bounds {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : IndivUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L)
    (hS : consts.c₁_thresh * max 1 lam * Real.log n ≤ 2 * (m * L : ℝ) / n) :
    let S := 2 * (m * L : ℝ) / n; let γ := c₀ * Real.sqrt (S * Real.log n)
    let η := indivEta n m L γ consts.Mcoef
    0 < S ∧ 0 < γ ∧ 0 < η ∧ η * (γ + consts.Mcoef * S) = 1 ∧ η * γ ≤ 1 ∧
      η ≤ (consts.Mcoef * S)⁻¹ ∧ ((1 + consts.Mcoef) * S)⁻¹ ≤ η ∧
      1 - η * (S / (2 * κ₂)) ≤ 1 - consts.ρ₁ := by
  set S : ℝ := 2 * (m * L : ℝ) / n; set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  set η : ℝ := indivEta n m L γ consts.Mcoef; have hn_pos : (0 : ℝ) < n := by positivity
  have hS_pos : 0 < S := div_pos (mul_pos two_pos (by exact_mod_cast Nat.mul_pos hm hL)) hn_pos
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hγ_pos : 0 < γ := mul_pos hc₀ (Real.sqrt_pos.mpr (mul_pos hS_pos hlog))
  have hc₀_le : c₀ ^ 2 ≤ consts.c₁_thresh := (le_max_left _ _).trans consts.c₁_ge
  have hS1 : consts.c₁_thresh * Real.log n ≤ S := ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left 1 lam) consts.c₁_pos.le) hlog.le).trans_eq'
    (by ring)).trans hS
  have hγ_le : γ ≤ S := le_of_sq_le_sq_nn
    (by rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [mul_pos hS_pos hlog]) hS_pos.le
  have hM := consts.Mcoef_pos hF; have hden : 0 < γ + consts.Mcoef * S := by positivity
  have hη_eq : η = (γ + consts.Mcoef * S)⁻¹ := indivEta_def _ _ _ _ _
  have hη_pos : 0 < η := by rw [hη_eq]; exact inv_pos.mpr hden
  have hη_mul : η * (γ + consts.Mcoef * S) = 1 := by rw [hη_eq]; exact inv_mul_cancel₀ hden.ne'
  have hη_ge : ((1 + consts.Mcoef) * S)⁻¹ ≤ η := by rw [hη_eq]; exact inv_anti₀ hden (by linarith)
  have hρ₁ : consts.ρ₁ ≤ η * (S / (2 * κ₂)) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hη_ge
      (div_nonneg hS_pos.le (by linarith [hF.κ₂_pos])))
    rw [consts.ρ₁_eq]; field_simp [hS_pos.ne', hF.κ₂_pos.ne', (show 1 + consts.Mcoef ≠ 0 by
      linarith)]
  refine ⟨hS_pos, hγ_pos, hη_pos, hη_mul, by nlinarith [hη_pos, mul_pos hM hS_pos],
    ?_, hη_ge, by linarith⟩
  rw [indivEta_def]; exact inv_anti₀ (mul_pos hM hS_pos) (by linarith)

private lemma fixedPoint_step3_term2 {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (consts : IndivUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) (hlam : 0 < lam)
    {θs θp v : EuclideanSpace ℝ (Fin n)} (item : Fin n) {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ (consts.Mcoef * (2 * (m * L : ℝ) / n))⁻¹)
    {wt : Fin n → ℝ} (hwt_nn : ∀ j, 0 ≤ wt j) (hwt_le : ∀ j, wt j ≤ κ₁ ^ 2 / 4)
    (hθp_step1 : ‖θp - θs‖ ≤ consts.C₁ * indivRate₁ n m L lam)
    (hv_step4 : ‖v - θp‖ ≤ consts.C₃ * indivRate₂ n m L lam) :
    let S := 2 * (m * L : ℝ) / n
    η * (S / ((n : ℝ) - 1)) * |∑ j ∈ Finset.univ.erase item, wt j * (v j - θs j)| ≤
      consts.Mcoef⁻¹ * (κ₁ ^ 2 / 4) * (consts.C₃ + 2 * consts.C₁) * indivRate₂ n m L lam := by
  set S : ℝ := 2 * (m * L : ℝ) / n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3; linarith
  have hS_pos : 0 < S := div_pos (mul_pos two_pos (by exact_mod_cast Nat.mul_pos hm hL)) hn_pos
  have hr₂ : 0 ≤ indivRate₂ n m L lam := indivRate₂_nonneg (by omega) hlam.le
  have hcard : ((Finset.univ.erase item).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ item), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hcs_sum : ∑ j ∈ Finset.univ.erase item, |v j - θs j| ≤
      Real.sqrt ((n : ℝ) - 1) * ‖v - θs‖ := by
    refine le_of_sq_le_sq_nn ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase item)
      (fun _ ↦ (1 : ℝ)) (fun j ↦ |v j - θs j|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
    rw [hcard] at hcs; rw [mul_pow, Real.sq_sqrt hn1.le, EuclideanSpace.real_norm_sq_eq]
    exact hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _) hn1.le)
  have habs : |∑ j ∈ Finset.univ.erase item, wt j * (v j - θs j)| ≤
      (κ₁ ^ 2 / 4) * (Real.sqrt ((n : ℝ) - 1) * ‖v - θs‖) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul, abs_of_nonneg (hwt_nn j)]
      exact mul_le_mul_of_nonneg_right (hwt_le j) (abs_nonneg _)).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hcs_sum (by positivity))))
  have htri : ‖v - θs‖ ≤ (consts.C₃ + consts.C₁ * Real.sqrt n) * indivRate₂ n m L lam := by
    rw [indivRate₁_def] at hθp_step1
    linarith only [hθp_step1, hv_step4, norm_sub_le_norm_sub_add_norm_sub v θp θs]
  have hrt1 : Real.sqrt ((n : ℝ) - 1) / ((n : ℝ) - 1) ≤ 1 := div_le_one_of_le₀
    (Real.sqrt_le_iff.mpr ⟨hn1.le, by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3; nlinarith⟩) hn1.le
  have hrt2 : Real.sqrt ((n : ℝ) - 1) * Real.sqrt n / ((n : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ hn1]; refine le_of_sq_le_sq_nn ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hn1.le, Real.sq_sqrt hn_pos.le]
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3; nlinarith
  have hcomb : (Real.sqrt ((n : ℝ) - 1) / ((n : ℝ) - 1)) * ‖v - θs‖ ≤
      (consts.C₃ + 2 * consts.C₁) * indivRate₂ n m L lam := by
    have hC₃ := consts.C₃_pos.le; have hC₁ := consts.C₁_pos.le
    set qrt := Real.sqrt ((n : ℝ) - 1) / ((n : ℝ) - 1)
    have hqrt0 : 0 ≤ qrt := by positivity
    have hprod_eq : qrt * Real.sqrt n =
        Real.sqrt ((n : ℝ) - 1) * Real.sqrt n / ((n : ℝ) - 1) := by dsimp [qrt]; ring
    have htermA : consts.C₃ * qrt ≤ consts.C₃ * 1 := mul_le_mul_of_nonneg_left hrt1 hC₃
    have htermB : consts.C₁ * (qrt * Real.sqrt n) ≤ consts.C₁ * 2 :=
      mul_le_mul_of_nonneg_left (hprod_eq ▸ hrt2) hC₁
    have h1 : qrt * ‖v - θs‖ ≤
        qrt * ((consts.C₃ + consts.C₁ * Real.sqrt n) * indivRate₂ n m L lam) :=
      mul_le_mul_of_nonneg_left htri hqrt0
    have h2 : qrt * ((consts.C₃ + consts.C₁ * Real.sqrt n) * indivRate₂ n m L lam) =
        (consts.C₃ * qrt + consts.C₁ * (qrt * Real.sqrt n)) * indivRate₂ n m L lam := by ring
    have h3 : (consts.C₃ * qrt + consts.C₁ * (qrt * Real.sqrt n)) * indivRate₂ n m L lam ≤
        (consts.C₃ * 1 + consts.C₁ * 2) * indivRate₂ n m L lam :=
      mul_le_mul_of_nonneg_right (add_le_add htermA htermB) hr₂
    have h4 : (consts.C₃ * 1 + consts.C₁ * 2) * indivRate₂ n m L lam =
        (consts.C₃ + 2 * consts.C₁) * indivRate₂ n m L lam := by ring
    linarith only [h1, h2, h3, h4]
  have hηS : η * S ≤ consts.Mcoef⁻¹ := (mul_le_mul_of_nonneg_right hη_le hS_pos.le).trans_eq
    (by rw [mul_inv]; field_simp [hS_pos.ne'])
  have hM_nn : 0 ≤ consts.Mcoef⁻¹ := inv_nonneg.mpr (consts.Mcoef_pos hF).le
  have hκ₁_nn : 0 ≤ κ₁ ^ 2 / 4 := by positivity
  have hmid : (κ₁ ^ 2 / 4) * ((Real.sqrt ((n : ℝ) - 1) / ((n : ℝ) - 1)) * ‖v - θs‖) ≤
      (κ₁ ^ 2 / 4) * ((consts.C₃ + 2 * consts.C₁) * indivRate₂ n m L lam) :=
    mul_le_mul_of_nonneg_left hcomb hκ₁_nn
  have hmid_nn : 0 ≤ (κ₁ ^ 2 / 4) *
      ((Real.sqrt ((n : ℝ) - 1) / ((n : ℝ) - 1)) * ‖v - θs‖) :=
    mul_nonneg hκ₁_nn (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hn1.le) (norm_nonneg _))
  have hstep1 : η * (S / ((n : ℝ) - 1)) * |∑ j ∈ Finset.univ.erase item, wt j * (v j - θs j)| ≤
      (η * S) * ((κ₁ ^ 2 / 4) * ((Real.sqrt ((n : ℝ) - 1) / ((n : ℝ) - 1)) * ‖v - θs‖)) :=
    ((mul_le_mul_of_nonneg_left habs (div_nonneg (mul_nonneg hη_pos.le hS_pos.le)
      hn1.le)).trans_eq (by ring)).trans_eq' (by ring)
  have hstep2 : (η * S) * ((κ₁ ^ 2 / 4) *
        ((Real.sqrt ((n : ℝ) - 1) / ((n : ℝ) - 1)) * ‖v - θs‖)) ≤
      consts.Mcoef⁻¹ * ((κ₁ ^ 2 / 4) * ((consts.C₃ + 2 * consts.C₁) * indivRate₂ n m L lam)) :=
    mul_le_mul hηS hmid hmid_nn hM_nn
  have hstep3 : consts.Mcoef⁻¹ * ((κ₁ ^ 2 / 4) *
        ((consts.C₃ + 2 * consts.C₁) * indivRate₂ n m L lam)) =
      consts.Mcoef⁻¹ * (κ₁ ^ 2 / 4) * (consts.C₃ + 2 * consts.C₁) * indivRate₂ n m L lam := by
    ring
  exact (hstep1.trans hstep2).trans_eq hstep3

public lemma fixedPoint_step3 {n m L : ℕ} {F : ℝ → ℝ} {κ₁ κ₂ c₀ lam : ℝ}
    (hF : IsRegularLink F κ₁ κ₂) (hc₀ : 0 < c₀) (consts : IndivUpperConsts F κ₁ κ₂ c₀)
    (hn3 : 3 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) (hlam : 0 < lam)
    (hS : consts.c₁_thresh * max 1 lam * Real.log n ≤ 2 * (m * L : ℝ) / n)
    {θs : EuclideanSpace ℝ (Fin n)} (hθs : θs ∈ ParamBall n)
    {D : IndivDataset n m L} {w : EuclideanSpace ℝ (Fin n)} (hlap : LaplaceEvent lam w)
    (item : Fin n)
    (hv_bd : ‖objPerturbMinimizer (indivLOONegLogLik F D item θs)
        (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)) (perpNoise w) - θs‖ ≤ 1 / 4)
    (hθp_step1 : ‖objPerturbMinimizer (indivNegLogLik F D)
        (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)) (perpNoise w) - θs‖ ≤
      consts.C₁ * indivRate₁ n m L lam)
    (hv_step4 : ‖objPerturbMinimizer (indivLOONegLogLik F D item θs)
        (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)) (perpNoise w) -
        objPerturbMinimizer (indivNegLogLik F D)
          (c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)) (perpNoise w)‖ ≤
      consts.C₃ * indivRate₂ n m L lam) :
    let γ := c₀ * Real.sqrt ((2 * (m * L : ℝ) / n) * Real.log n)
    |objPerturbMinimizer (indivLOONegLogLik F D item θs) γ (perpNoise w) item - θs item| ≤
      consts.C₂ * indivRate₂ n m L lam := by
  set S : ℝ := 2 * (m * L : ℝ) / n; set γ : ℝ := c₀ * Real.sqrt (S * Real.log n)
  set η : ℝ := indivEta n m L γ consts.Mcoef
  set θp := objPerturbMinimizer (indivNegLogLik F D) γ (perpNoise w)
  set v := objPerturbMinimizer (indivLOONegLogLik F D item θs) γ (perpNoise w)
  obtain ⟨hS_pos, hγ_pos, hη_pos, hη_mul, _, hη_le, hη_ge, _⟩ :=
    eta_bounds hF hc₀ consts hn3 hm hL hS
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn3; linarith
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hr₂ : 0 ≤ indivRate₂ n m L lam := indivRate₂_nonneg (by omega) hlam.le
  have hM := consts.Mcoef_pos hF
  have hv_half : ‖WithLp.ofLp (v - θs)‖ ≤ 1 / 2 := (norm_ofLp_le_norm _).trans (hv_bd.trans (by
    norm_num))
  have hv_pt (k : Fin n) : |v k - θs k| ≤ 1 / 2 :=
    (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using
      norm_le_pi_norm (WithLp.ofLp (v - θs)) k : |v k - θs k| ≤ ‖WithLp.ofLp (v - θs)‖).trans
      hv_half
  have hmvt (j : Fin n) : ∃ bj : ℝ, min (v item - v j) (θs item - θs j) ≤ bj ∧
      bj ≤ max (v item - v j) (θs item - θs j) ∧ F (v item - v j) - F (θs item - θs j) =
        deriv F bj * ((v item - θs item) - (v j - θs j)) := by
    obtain ⟨c, hc1, hc2, hs⟩ := exists_deriv_eq_sub
      (hF.contDiff.differentiable (by norm_num)) (v item - v j) (θs item - θs j)
    exact ⟨c, hc1, hc2, hs.trans (by ring)⟩
  choose b hb1 hb2 hFdiff using hmvt
  let sc (j : Fin n) := deriv F (v item - v j) / (F (v item - v j) * (1 - F (v item - v j)))
  let wt (j : Fin n) := deriv F (b j) * sc j
  have hsc_pos (j) : 0 < sc j := div_pos (deriv_pos_of_regularLink hF _)
    (mul_pos (hF.range_open _).1 (sub_pos.mpr (hF.range_open _).2))
  have hwt_nn (j) : 0 ≤ wt j := mul_nonneg (hF.deriv_nonneg _) (hsc_pos j).le
  have hwt_le (j) : wt j ≤ κ₁ ^ 2 / 4 := (mul_le_mul (hF.deriv_le _) (hF.score_lt _).le
    (hsc_pos j).le (by linarith [hF.κ₁_pos])).trans_eq (by ring)
  have hθ_ij (j) : |θs item - θs j| ≤ 2 := (abs_sub _ _).trans
    (by linarith [(mem_paramBall_iff.mp hθs).1 item, (mem_paramBall_iff.mp hθs).1 j])
  have hbd_v (j) : |v item - v j| ≤ 3 := by
    have h1 := abs_add_le ((v item - θs item) - (v j - θs j)) (θs item - θs j)
    have h2 := abs_sub (v item - θs item) (v j - θs j)
    rw [show (v item - θs item) - (v j - θs j) + (θs item - θs j) = v item - v j by ring] at h1
    linarith [hv_pt item, hv_pt j, hθ_ij j]
  have hbd_b (j) : |b j| ≤ 3 := abs_le.mpr
    ⟨(le_min (neg_le_of_abs_le (hbd_v j)) (neg_le_of_abs_le ((hθ_ij j).trans (by norm_num)))).trans
      (hb1 j), (hb2 j).trans (max_le (le_of_abs_le (hbd_v j))
      (le_of_abs_le ((hθ_ij j).trans (by norm_num))))⟩
  have hwt_ge (j) : 4 * consts.cF ^ 2 ≤ wt j := by
    have hq : F (v item - v j) * (1 - F (v item - v j)) ≤ 1 / 4 := by
      nlinarith only [sq_nonneg (F (v item - v j) - 1 / 2)]
    have hsc : 4 * consts.cF ≤ sc j := (le_div_iff₀ (mul_pos (hF.range_open _).1
      (sub_pos.mpr (hF.range_open _).2))).mpr (by nlinarith only [hq, consts.cF_le _ (hbd_v j),
        consts.cF_pos])
    change 4 * consts.cF ^ 2 ≤ deriv F (b j) * sc j
    nlinarith only [consts.cF_le _ (hbd_b j), hsc, consts.cF_pos]
  have hgrad_eq : gradient (indivLOONegLogLik F D item θs) v item = (S / ((n : ℝ) - 1)) *
      ∑ j ∈ Finset.univ.erase item, wt j * ((v item - θs item) - (v j - θs j)) := by
    rw [gradient_indivLOONegLogLik_item (by omega) hF D item θs v]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by dsimp [wt, sc]; rw [hFdiff j]; ring)
  set coeff := 1 - η * γ - η * (S / ((n : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase item, wt j
  have hcard : ((Finset.univ.erase item).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ item), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hstat_v := objPerturbNoise_objPerturbMinimizer (convexOn_indivLOONegLogLik hF D item θs)
    ((contDiff_indivLOONegLogLik hF D item θs).differentiable (by norm_num)) hγ_pos (perpNoise w)
  rw [objPerturbNoise_def] at hstat_v
  have h0_v : gradient (indivLOONegLogLik F D item θs) v + γ • v + perpNoise w = 0 := by
    rw [← hstat_v]; abel
  have hfix_v : v item = (v - η • (gradient (indivLOONegLogLik F D item θs) v + γ • v +
      perpNoise w)) item := by rw [h0_v, smul_zero, sub_zero]
  have hdecomp : v item - θs item = coeff * (v item - θs item) +
      η * (S / ((n : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase item, wt j * (v j - θs j) -
      η * γ * θs item - η * perpNoise w item := by
    conv_lhs => rw [hfix_v]
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hgrad_eq, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul]
    dsimp [coeff]; ring
  have hcoeff_nn : 0 ≤ coeff := by
    have hs : (S / ((n : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase item, wt j ≤ (κ₁ ^ 2 / 4) * S :=
      (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ ↦ hwt_le j).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hcard])) (div_nonneg hS_pos.le hn1.le)).trans_eq
        (by dsimp [S]; field_simp [hn1.ne', hn_pos.ne'])
    have h2 : 1 - η * (γ + (κ₁ ^ 2 / 4) * S) = η * (4 * κ₂ * S) := by
      calc 1 - η * (γ + (κ₁ ^ 2 / 4) * S) = η * (γ + consts.Mcoef * S) -
          η * (γ + (κ₁ ^ 2 / 4) * S) := by rw [hη_mul]
        _ = η * (4 * κ₂ * S) := by rw [consts.Mcoef_eq]; ring
    have h3 := mul_le_mul_of_nonneg_left hs hη_pos.le
    have h4 : 0 ≤ η * (4 * κ₂ * S) := mul_nonneg hη_pos.le (by positivity [hF.κ₂_pos])
    dsimp [coeff]; linarith only [h2, h3, h4]
  have hcoeff_le : coeff ≤ 1 - consts.ρ₂ := by
    have hsum_ge : ((n : ℝ) - 1) * (4 * consts.cF ^ 2) ≤ ∑ j ∈ Finset.univ.erase item, wt j := by
      have h := Finset.sum_le_sum (s := Finset.univ.erase item) fun j _ ↦ hwt_ge j
      rwa [Finset.sum_const, nsmul_eq_mul, hcard] at h
    have hs : 4 * consts.cF ^ 2 * S ≤ (S / ((n : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase item, wt j :=
      (mul_le_mul_of_nonneg_left hsum_ge (div_nonneg hS_pos.le hn1.le)).trans_eq'
        (by dsimp [S]; field_simp [hn1.ne', hn_pos.ne'])
    have hρ₂ : consts.ρ₂ ≤ η * (4 * consts.cF ^ 2 * S) := by
      have h := mul_le_mul_of_nonneg_right hη_ge
        (by positivity [consts.cF_pos] : 0 ≤ 4 * consts.cF ^ 2 * S)
      rw [consts.ρ₂_eq]; refine h.trans_eq' ?_; dsimp [S]
      field_simp [hn_pos.ne', (by positivity : (m : ℝ) * L ≠ 0),
        (show 1 + consts.Mcoef ≠ 0 by linarith)]
    have h3 := mul_le_mul_of_nonneg_left hs hη_pos.le
    dsimp [coeff]; linarith only [h3, hρ₂, mul_pos hη_pos hγ_pos]
  have hterm1 : |coeff * (v item - θs item)| ≤ (1 - consts.ρ₂) * |v item - θs item| := by
    rw [abs_mul, abs_of_nonneg hcoeff_nn]
    exact mul_le_mul_of_nonneg_right hcoeff_le (abs_nonneg _)
  have hterm2 := fixedPoint_step3_term2 hF consts hn3 hm hL hlam item hη_pos hη_le hwt_nn hwt_le
    hθp_step1 hv_step4
  have hM_nn : 0 ≤ consts.Mcoef⁻¹ := inv_nonneg.mpr hM.le
  have hterm3 : η * γ * |θs item| + η * |perpNoise w item| ≤
      ((c₀ + 17) / consts.Mcoef) * indivRate₂ n m L lam := by
    have hsqrt : Real.sqrt (Real.log n / S) ≤ indivRate₂ n m L lam := by
      rw [indivRate₂_def]; exact le_add_of_nonneg_right (by positivity)
    have hlog : lam * Real.log n / S ≤ indivRate₂ n m L lam := by
      rw [indivRate₂_def]; exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have h1 := (mul_le_of_le_one_right (mul_nonneg hη_pos.le hγ_pos.le)
      ((mem_paramBall_iff.mp hθs).1 item)).trans ((eta_mul_sqrt_le hS_pos hc₀.le hη_le).trans
      (mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hc₀.le hM_nn)))
    have h2 := (((mul_le_mul_of_nonneg_left (abs_perpNoise_le_of_laplaceEvent hn3 hlap item)
      hη_pos.le).trans_eq (by ring)).trans (eta_mul_le_div (c := 17)
      (by norm_num) (mul_nonneg hlam.le hlog_nn) hη_le)).trans
      (mul_le_mul_of_nonneg_left hlog (mul_nonneg (by norm_num) hM_nn))
    exact (add_le_add h1 h2).trans_eq (by ring)
  have htri : |v item - θs item| ≤ |coeff * (v item - θs item)| +
      η * (S / ((n : ℝ) - 1)) * |∑ j ∈ Finset.univ.erase item, wt j * (v j - θs j)| +
      η * γ * |θs item| + η * |perpNoise w item| := by
    conv_lhs => rw [hdecomp]
    refine ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans_eq ?_
    rw [abs_mul (η * (S / ((n : ℝ) - 1))), abs_of_pos (mul_pos hη_pos (div_pos hS_pos hn1)),
      abs_mul (η * γ), abs_of_pos (mul_pos hη_pos hγ_pos), abs_mul η, abs_of_pos hη_pos]
  have hρ₂_mul : consts.ρ₂ * |v item - θs item| ≤ consts.ρ₂ * (consts.C₂ * indivRate₂ n m L lam) :=
    by
    have h_le : consts.Mcoef⁻¹ * (κ₁ ^ 2 / 4) * (consts.C₃ + 2 * consts.C₁) + (c₀ + 17) /
        consts.Mcoef ≤ consts.ρ₂ * consts.C₂ := by linarith only [consts.step3_cond]
    have h1 : |v item - θs item| ≤ (1 - consts.ρ₂) * |v item - θs item| +
        (consts.Mcoef⁻¹ * (κ₁ ^ 2 / 4) * (consts.C₃ + 2 * consts.C₁) + (c₀ + 17) / consts.Mcoef) *
          indivRate₂ n m L lam := by linarith only [htri, hterm1, hterm2, hterm3]
    have h2 : (consts.Mcoef⁻¹ * (κ₁ ^ 2 / 4) * (consts.C₃ + 2 * consts.C₁) + (c₀ + 17) /
        consts.Mcoef) * indivRate₂ n m L lam ≤ (consts.ρ₂ * consts.C₂) * indivRate₂ n m L lam :=
      mul_le_mul_of_nonneg_right h_le hr₂
    have h3 : (1 - consts.ρ₂) * |v item - θs item| +
      (consts.ρ₂ * consts.C₂) * indivRate₂ n m L lam =
        |v item - θs item| - consts.ρ₂ * |v item - θs item| +
        consts.ρ₂ * (consts.C₂ * indivRate₂ n m L lam) := by ring
    linarith only [h1, h2, h3]
  exact le_of_mul_le_mul_left hρ₂_mul (rho2_pos hF consts)

end Papers.arxiv_2507_09388
