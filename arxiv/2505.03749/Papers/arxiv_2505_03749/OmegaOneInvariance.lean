module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amalia Adlerteg, Linus Carlsson, "Bounds of
   sub-triangles", arXiv:2505.03749 (v1), https://arxiv.org/abs/2505.03749. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2505_03749.RegionOmegaOneOrbit

/-!
# Forward Invariance of `Ω₁`, Theorem 4 (`thm:Omega1`), and Angle-Bound Corollaries

Proves forward invariance `orbit z ⊆ Ω₁` for `z ∈ Ω₁` (`W_L`, `W_M`, `W_R` preserve `Ω₁`, via
closed-chamber formulas such as `W_R_eq_gR1` and `W_M_eq_gM1`), establishes Theorem 4
(`\label{thm:Omega1}`), and deduces the Introduction angle-bound corollaries
(`Manuscript.tex:85–92`) for equilateral (`α = β = γ = π/3`) and right-isosceles
(`α = β = π/4, γ = π/2`) starting triangles.
-/

public section

open scoped UpperHalfPlane EuclideanGeometry MatrixGroups ComplexConjugate

namespace Papers.arxiv_2505_03749

/-! ### Intermediate-value splitting along hyperbolic geodesics -/

private lemma geodesic_split_zero_of_re_eq {p w q : UpperHalfPlane}
    {f : UpperHalfPlane → ℝ} (hre : p.re = q.re) (hf : Continuous f)
    (hdist : dist p w + dist w q = dist p q)
    (hsign : (f p ≤ 0 ∧ 0 ≤ f q) ∨ (0 ≤ f p ∧ f q ≤ 0)) :
    ∃ b : UpperHalfPlane, f b = 0 ∧ dist p b + dist b q = dist p q ∧
      (dist p w + dist w b = dist p b ∨ dist b w + dist w q = dist b q) := by
  wlog hpq : p.im ≤ q.im generalizing p q
  · obtain ⟨b, hb, hd, hsp⟩ := this hre.symm
      (by rwa [dist_comm q w, dist_comm w p, dist_comm q p, add_comm])
      (hsign.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩))
      (le_of_not_ge hpq)
    exact ⟨b, hb, by rwa [dist_comm p b, dist_comm b q, dist_comm p q, add_comm],
      hsp.symm.imp (fun h => by rwa [dist_comm p w, dist_comm w b, dist_comm p b, add_comm])
        (fun h => by rwa [dist_comm b w, dist_comm w q, dist_comm b q, add_comm])⟩
  obtain ⟨hw_re, hw_min, hw_max⟩ := vertical_dist_between hre hdist
  let y₁ : ℝ := Real.log p.im
  let y₂ : ℝ := Real.log q.im
  let γ : ℝ → UpperHalfPlane := fun t =>
    UpperHalfPlane.mk ⟨p.re, Real.exp ((1 - t) * y₁ + t * y₂)⟩ (Real.exp_pos _)
  have hγ_cont : Continuous γ :=
    (UpperHalfPlane.isometry_vertical_line p.re).continuous.comp (by continuity)
  have hγ0 : γ 0 = p := by
    apply UpperHalfPlane.ext; apply Complex.ext <;> simp [γ, y₁, Real.exp_log p.im_pos]
  have hγ1 : γ 1 = q := by
    apply UpperHalfPlane.ext; apply Complex.ext <;> simp [γ, y₂, hre, Real.exp_log q.im_pos]
  have ht_ex : ∃ t ∈ Set.Icc (0 : ℝ) 1, f (γ t) = 0 := by
    rcases hsign with ⟨hp0, hq0⟩ | ⟨hp0, hq0⟩
    · exact intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
        (hf.comp hγ_cont).continuousOn
        ⟨by simpa [hγ0] using hp0, by simpa [hγ1] using hq0⟩
    · exact intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
        (hf.comp hγ_cont).continuousOn
        ⟨by simpa [hγ1] using hq0, by simpa [hγ0] using hp0⟩
  obtain ⟨t, ht, hft⟩ := ht_ex
  have hb_re : (γ t).re = p.re := rfl
  have hy_le : y₁ ≤ y₂ := Real.log_le_log p.im_pos hpq
  have hb_lo : p.im ≤ (γ t).im := by
    simpa [γ, y₁, Real.exp_log p.im_pos] using
      Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2, hy_le] : y₁ ≤ (1 - t) * y₁ + t * y₂)
  have hb_hi : (γ t).im ≤ q.im := by
    simpa [γ, y₂, Real.exp_log q.im_pos] using
      Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2, hy_le] : (1 - t) * y₁ + t * y₂ ≤ y₂)
  have hw_lo : p.im ≤ w.im := by rwa [min_eq_left hpq] at hw_min
  have hw_hi : w.im ≤ q.im := by rwa [max_eq_right hpq] at hw_max
  refine ⟨γ t, hft, ?_, ?_⟩
  · rw [add_comm, dist_comm p (γ t), dist_comm (γ t) q, dist_comm p q]
    exact dist_add_of_re_eq_of_le (hre.symm.trans hb_re.symm) hb_re hb_lo hb_hi
  · rcases le_total w.im (γ t).im with hw_le | hw_ge
    · left; rw [add_comm, dist_comm p w, dist_comm w (γ t), dist_comm p (γ t)]
      exact dist_add_of_re_eq_of_le (hb_re.trans hw_re.symm) hw_re hw_lo hw_le
    · right; rw [add_comm, dist_comm (γ t) w, dist_comm w q, dist_comm (γ t) q]
      exact dist_add_of_re_eq_of_le (hre.symm.trans hw_re.symm) (hw_re.trans hb_re.symm)
        hw_ge hw_hi

/-- Intermediate-value splitting along an arbitrary hyperbolic geodesic `[p, q]`: if `w` lies on
`[p, q]` and continuous `f` changes sign between `p` and `q`, then some `b` on `[p, q]` has
`f b = 0` with `w` lying on `[p, b]` or `[b, q]`. -/
lemma geodesic_split_zero {p w q : UpperHalfPlane} {f : UpperHalfPlane → ℝ}
    (hf : Continuous f) (hdist : dist p w + dist w q = dist p q)
    (hsign : (f p ≤ 0 ∧ 0 ≤ f q) ∨ (0 ≤ f p ∧ f q ≤ 0)) :
    ∃ b : UpperHalfPlane, f b = 0 ∧ dist p b + dist b q = dist p q ∧
      (dist p w + dist w b = dist p b ∨ dist b w + dist w q = dist b q) := by
  by_cases hre : p.re = q.re
  · exact geodesic_split_zero_of_re_eq hre hf hdist hsign
  · set xc : ℝ := ((p.re ^ 2 + p.im ^ 2) - (q.re ^ 2 + q.im ^ 2)) / (2 * (p.re - q.re)) with hxc
    set rSq : ℝ := (p.re - xc) ^ 2 + p.im ^ 2 with hrSq
    set R : ℝ := Real.sqrt rSq with hR
    have hrSq_pos : 0 < rSq := by rw [hrSq]; nlinarith [sq_pos_of_pos p.im_pos]
    have hR_pos : 0 < R := by rw [hR]; exact Real.sqrt_pos.mpr hrSq_pos
    have hR2 : R ^ 2 = rSq := by rw [hR]; exact Real.sq_sqrt hrSq_pos.le
    have hp_circ : (p.re - xc) ^ 2 + p.im ^ 2 = rSq := hrSq.symm
    have hq_circ : (q.re - xc) ^ 2 + q.im ^ 2 = rSq := by
      have hden : 2 * (p.re - q.re) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hre)
      have hmul : xc * (2 * (p.re - q.re)) =
          (p.re ^ 2 + p.im ^ 2) - (q.re ^ 2 + q.im ^ 2) := by
        rw [hxc]; exact div_mul_cancel₀ _ hden
      rw [hrSq]
      have hid : ((q.re - xc) ^ 2 + q.im ^ 2) - ((p.re - xc) ^ 2 + p.im ^ 2) =
          xc * (2 * (p.re - q.re)) - ((p.re ^ 2 + p.im ^ 2) - (q.re ^ 2 + q.im ^ 2)) := by
        ring
      linarith
    clear_value xc rSq R
    obtain ⟨g0, _, hgp_re, hgq_re, _⟩ := circle_to_im_axis xc rSq R hp_circ hq_circ hR_pos hR2
    have hd : ∀ x y : UpperHalfPlane, dist x y = dist (g0 • x) (g0 • y) :=
      fun x y => ((isometry_gl2_smul g0).dist_eq x y).symm
    have hdist' : dist (g0 • p) (g0 • w) + dist (g0 • w) (g0 • q) = dist (g0 • p) (g0 • q) := by
      rw [← hd p w, ← hd w q, ← hd p q]; exact hdist
    have hsign' : (f (g0⁻¹ • (g0 • p)) ≤ 0 ∧ 0 ≤ f (g0⁻¹ • (g0 • q))) ∨
        (0 ≤ f (g0⁻¹ • (g0 • p)) ∧ f (g0⁻¹ • (g0 • q)) ≤ 0) := by
      simpa [inv_smul_smul] using hsign
    obtain ⟨b', hfb', hdb', hsplit'⟩ := geodesic_split_zero_of_re_eq
      (hgp_re.trans hgq_re.symm) (hf.comp (isometry_gl2_smul g0⁻¹).continuous) hdist' hsign'
    refine ⟨g0⁻¹ • b', hfb', ?_, hsplit'.imp (fun h => ?_) (fun h => ?_)⟩
    · rw [hd p _, hd _ q, hd p q, smul_inv_smul]; exact hdb'
    · rw [hd p w, hd w _, hd p _, smul_inv_smul]; exact h
    · rw [hd _ w, hd w q, hd _ q, smul_inv_smul]; exact h

/-! ### Closed-chamber formulas and geodesic-cone isometry transport -/

private lemma coe_mkGL2_of_det_pos {a b c d : ℝ} (hdet : 0 < a * d - b * c) (z : UpperHalfPlane) :
    ((mkGL2 a b c d hdet.ne' • z : UpperHalfPlane) : ℂ) =
      ((a : ℂ) * z + b) / ((c : ℂ) * z + d) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [mkGL2_det_val]; exact hdet)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]

private lemma coe_mkGL2_of_det_neg {a b c d : ℝ} (hdet : a * d - b * c < 0) (z : UpperHalfPlane) :
    ((mkGL2 a b c d (ne_of_lt hdet) • z : UpperHalfPlane) : ℂ) =
      ((a : ℂ) * star (z : ℂ) + b) / ((c : ℂ) * star (z : ℂ) + d) := by
  rw [UpperHalfPlane.coe_smul]
  have hσ : UpperHalfPlane.σ (mkGL2 a b c d (ne_of_lt hdet)) = Complex.conjCAE := by
    ext w
    have hnot : ¬ (0 < (mkGL2 a b c d (ne_of_lt hdet)).det.val) := by
      rw [mkGL2_det_val]; linarith
    simp only [UpperHalfPlane.σ, hnot, ↓reduceIte, Complex.conjCAE_apply]
  rw [hσ]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]

private lemma three_star_ne (z : UpperHalfPlane) {b : ℝ} {bC : ℂ} (hb : (b : ℂ) = bC) :
    3 * star (z : ℂ) - bC ≠ 0 := by
  intro h0
  have him : (3 * star (z : ℂ) - bC).im = 0 := by rw [h0]; simp
  rw [← hb] at him; simp at him; linarith [z.im_pos]

private lemma sub_three_ne (z : UpperHalfPlane) {b : ℝ} {bC : ℂ} (hb : (b : ℂ) = bC) :
    bC - 3 * (z : ℂ) ≠ 0 := by
  intro h0
  have him : (bC - 3 * (z : ℂ)).im = 0 := by rw [h0]; simp
  rw [← hb] at him; simp at him; linarith [z.im_pos]

private lemma mul_star_sub_rat {w : UpperHalfPlane} {c : ℝ}
    (h : ‖(w : ℂ) - (c : ℂ)‖ = 1 / 3) :
    ((w : ℂ) - c) * (star (w : ℂ) - c) = 1 / 9 := by
  have hst : star ((w : ℂ) - c) = star (w : ℂ) - c := by simp
  rw [← hst, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

private lemma mul_star_eq_ninth {w : UpperHalfPlane} (h : ‖(w : ℂ)‖ = 1 / 3) :
    (w : ℂ) * star (w : ℂ) = 1 / 9 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

private lemma coe_gR1 (w : UpperHalfPlane) :
    ((gR1 • w : UpperHalfPlane) : ℂ) = (3 * star (w : ℂ) - 2) / (3 * star (w : ℂ) - 3) := by
  rw [gR1, coe_mkGL2_of_det_neg]; exacts [by push_cast; ring, by norm_num]

private lemma coe_gR2 (w : UpperHalfPlane) :
    ((gR2 • w : UpperHalfPlane) : ℂ) = 1 / (3 * (1 - (w : ℂ))) := by
  rw [gR2, coe_mkGL2_of_det_pos]; exacts [by push_cast; ring, by norm_num]

private lemma coe_gM1 (w : UpperHalfPlane) :
    ((gM1 • w : UpperHalfPlane) : ℂ) = 1 / (2 - 3 * (w : ℂ)) := by
  rw [gM1, coe_mkGL2_of_det_pos]; exacts [by push_cast; ring, by norm_num]

private lemma coe_gM2 (w : UpperHalfPlane) :
    ((gM2 • w : UpperHalfPlane) : ℂ) = (3 * star (w : ℂ) - 1) / (3 * star (w : ℂ) - 2) := by
  rw [gM2, coe_mkGL2_of_det_neg]; exacts [by push_cast; ring, by norm_num]

private lemma coe_gM3 (w : UpperHalfPlane) :
    ((gM3 • w : UpperHalfPlane) : ℂ) = 3 * (w : ℂ) - 1 := by
  rw [gM3, coe_mkGL2_of_det_pos]; exacts [by push_cast; ring, by norm_num]

private lemma coe_gL1a (w : UpperHalfPlane) :
    ((gL1a • w : UpperHalfPlane) : ℂ) = (3 * (w : ℂ) - 1) / (3 * (w : ℂ)) := by
  rw [gL1a, coe_mkGL2_of_det_pos]; exacts [by push_cast; ring, by norm_num]

private lemma coe_gL1b (w : UpperHalfPlane) :
    ((gL1b • w : UpperHalfPlane) : ℂ) = 1 / (3 * star (w : ℂ)) := by
  rw [gL1b, coe_mkGL2_of_det_neg]; exacts [by push_cast; ring, by norm_num]

private lemma coe_gL2a (w : UpperHalfPlane) :
    ((gL2a • w : UpperHalfPlane) : ℂ) = (3 * star (w : ℂ)) / (3 * star (w : ℂ) - 1) := by
  rw [gL2a, coe_mkGL2_of_det_neg]; exacts [by push_cast; ring, by norm_num]

private lemma coe_gL2b (w : UpperHalfPlane) :
    ((gL2b • w : UpperHalfPlane) : ℂ) = 1 / (1 - 3 * (w : ℂ)) := by
  rw [gL2b, coe_mkGL2_of_det_pos]; exacts [by push_cast; ring, by norm_num]

private lemma coe_gL3a (w : UpperHalfPlane) :
    ((gL3a • w : UpperHalfPlane) : ℂ) = 3 * (w : ℂ) := by
  rw [gL3a, coe_mkGL2_of_det_pos]; exacts [by push_cast; ring, by norm_num]

private lemma coe_gL3b (w : UpperHalfPlane) :
    ((gL3b • w : UpperHalfPlane) : ℂ) = 1 - 3 * star (w : ℂ) := by
  rw [gL3b, coe_mkGL2_of_det_neg]; exacts [by push_cast; ring, by norm_num]

private lemma eq_gR1_gR2_bdry {w : UpperHalfPlane} (h : ‖(w : ℂ) - 2 / 3‖ = 1 / 3) :
    gR1 • w = gR2 • w := by
  apply UpperHalfPlane.ext; rw [coe_gR1, coe_gR2]
  have hsq := mul_star_sub_rat (c := 2 / 3) (by push_cast; exact h); push_cast at hsq
  have hz1 : 1 - (w : ℂ) ≠ 0 := sub_ne_zero.mpr (coe_ne_one w).symm
  rw [div_eq_div_iff (three_star_ne w (b := 3) (by push_cast; rfl))
    (mul_ne_zero (by norm_num) hz1)]; linear_combination -9 * hsq

private lemma eq_gM3_gM2_bdry {w : UpperHalfPlane} (h : ‖(w : ℂ) - 2 / 3‖ = 1 / 3) :
    gM3 • w = gM2 • w := by
  apply UpperHalfPlane.ext; rw [coe_gM3, coe_gM2]
  have hsq := mul_star_sub_rat (c := 2 / 3) (by push_cast; exact h); push_cast at hsq
  rw [eq_div_iff (three_star_ne w (b := 2) (by push_cast; rfl))]; linear_combination 9 * hsq

private lemma eq_gM1_gM2_bdry {w : UpperHalfPlane} (h : ‖(w : ℂ) - 1 / 3‖ = 1 / 3) :
    gM1 • w = gM2 • w := by
  apply UpperHalfPlane.ext; rw [coe_gM1, coe_gM2]
  have hsq := mul_star_sub_rat (c := 1 / 3) (by push_cast; exact h); push_cast at hsq
  rw [div_eq_div_iff (sub_three_ne w (b := 2) (by push_cast; rfl))
    (three_star_ne w (b := 2) (by push_cast; rfl))]; linear_combination 9 * hsq

private lemma eq_gL1a_gL1b_bdry {w : UpperHalfPlane} (h : ‖(w : ℂ) - 1 / 3‖ = 1 / 3) :
    gL1a • w = gL1b • w := by
  apply UpperHalfPlane.ext; rw [coe_gL1a, coe_gL1b]
  have hsq := mul_star_sub_rat (c := 1 / 3) (by push_cast; exact h); push_cast at hsq
  have hz0 : (w : ℂ) ≠ 0 := coe_ne_zero w
  rw [div_eq_div_iff (mul_ne_zero (by norm_num) hz0)
    (mul_ne_zero (by norm_num) (star_ne_zero.mpr hz0))]; linear_combination 9 * hsq

private lemma eq_gL1b_gL2b_bdry {w : UpperHalfPlane} (h : w.re = 1 / 6) :
    gL1b • w = gL2b • w := by
  apply UpperHalfPlane.ext; rw [coe_gL1b, coe_gL2b]
  congr 1; apply Complex.ext <;> [simp [h]; simp]; ring

private lemma eq_gL3a_gL3b_bdry {w : UpperHalfPlane} (h : w.re = 1 / 6) :
    gL3a • w = gL3b • w := by
  apply UpperHalfPlane.ext; rw [coe_gL3a, coe_gL3b]; apply Complex.ext <;> [simp [h]; simp]; ring

private lemma eq_gL2a_gL3a_bdry {w : UpperHalfPlane} (h : ‖(w : ℂ) - 1 / 3‖ = 1 / 3) :
    gL2a • w = gL3a • w := by
  apply UpperHalfPlane.ext; rw [coe_gL2a, coe_gL3a]
  have hsq := mul_star_sub_rat (c := 1 / 3) (by push_cast; exact h); push_cast at hsq
  rw [div_eq_iff (three_star_ne w (b := 1) (by push_cast; rfl))]; linear_combination -9 * hsq

private lemma eq_gL1a_gL2a_bdry {w : UpperHalfPlane} (hre : w.re = 1 / 6) :
    gL1a • w = gL2a • w := by
  apply UpperHalfPlane.ext; rw [coe_gL1a, coe_gL2a]
  have hsum : (w : ℂ) + star (w : ℂ) = 1 / 3 := by
    apply Complex.ext <;> [simp [hre]; simp]; ring
  rw [div_eq_div_iff (mul_ne_zero (by norm_num) (coe_ne_zero w))
    (three_star_ne w (b := 1) (by push_cast; rfl))]; linear_combination -3 * hsum

private lemma eq_gL1a_gL3b_bdry {w : UpperHalfPlane} (h : ‖(w : ℂ)‖ = 1 / 3) :
    gL1a • w = gL3b • w := by
  apply UpperHalfPlane.ext; rw [coe_gL1a, coe_gL3b]
  rw [div_eq_iff (mul_ne_zero (by norm_num) (coe_ne_zero w))]
  linear_combination 9 * mul_star_eq_ninth h

private lemma eq_gL2b_gL2a_bdry {w : UpperHalfPlane} (h : ‖(w : ℂ)‖ = 1 / 3) :
    gL2b • w = gL2a • w := by
  apply UpperHalfPlane.ext; rw [coe_gL2b, coe_gL2a]
  rw [div_eq_div_iff (sub_three_ne w (b := 1) (by push_cast; rfl))
    (three_star_ne w (b := 1) (by push_cast; rfl))]; linear_combination 9 * mul_star_eq_ninth h

lemma W_R_eq_gR1 {z : UpperHalfPlane} (h : ‖(z : ℂ) - 2 / 3‖ ≤ 1 / 3) : W_R z = gR1 • z := by
  rw [W_R, ite_eq_left_iff.mpr (fun hn => absurd h hn)]

lemma W_R_eq_gR2 {z : UpperHalfPlane} (h : 1 / 3 ≤ ‖(z : ℂ) - 2 / 3‖) : W_R z = gR2 • z := by
  rcases eq_or_lt_of_le h with heq | hlt
  · rw [W_R_eq_gR1 (le_of_eq heq.symm), eq_gR1_gR2_bdry heq.symm]
  · rw [W_R, ite_eq_right_iff.mpr (fun hle => absurd hlt (not_lt.mpr hle))]

lemma W_M_eq_gM1 {z : UpperHalfPlane} (h : 1 / 3 ≤ ‖(z : ℂ) - 1 / 3‖) : W_M z = gM1 • z := by
  rw [W_M, ite_eq_left_iff.mpr (fun hn => absurd h hn)]

lemma W_M_eq_gM2 {z : UpperHalfPlane} (h1 : ‖(z : ℂ) - 1 / 3‖ ≤ 1 / 3)
    (h2 : 1 / 3 ≤ ‖(z : ℂ) - 2 / 3‖) : W_M z = gM2 • z := by
  rcases eq_or_lt_of_le h1 with heq1 | hlt1
  · rw [W_M_eq_gM1 (le_of_eq heq1.symm), eq_gM1_gM2_bdry heq1]
  · rcases eq_or_lt_of_le h2 with heq2 | hlt2
    · rw [W_M, ite_eq_right_iff.mpr (fun hle => absurd hlt1 (not_lt.mpr hle)),
        ite_eq_left_iff.mpr (fun hn => absurd (le_of_eq heq2.symm) hn)]
      exact eq_gM3_gM2_bdry heq2.symm
    · rw [W_M, ite_eq_right_iff.mpr (fun hle => absurd hlt1 (not_lt.mpr hle)),
        ite_eq_right_iff.mpr (fun hle => absurd hlt2 (not_lt.mpr hle))]

lemma W_M_eq_gM3 {z : UpperHalfPlane} (hre : z.re ≤ 1 / 2)
    (h2 : ‖(z : ℂ) - 2 / 3‖ ≤ 1 / 3) : W_M z = gM3 • z := by
  have h1 : ‖(z : ℂ) - 1 / 3‖ ≤ ‖(z : ℂ) - 2 / 3‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hsq1 := coe_norm_sub_ofReal_sq z (1 / 3)
    have hsq2 := coe_norm_sub_ofReal_sq z (2 / 3)
    push_cast at hsq1 hsq2
    rw [hsq1, hsq2]; nlinarith
  rcases eq_or_lt_of_le (h1.trans h2) with heq1 | hlt1
  · have h23_eq : ‖(z : ℂ) - 2 / 3‖ = 1 / 3 := le_antisymm h2 (heq1 ▸ h1)
    rw [W_M_eq_gM1 (le_of_eq heq1.symm), eq_gM1_gM2_bdry heq1, ← eq_gM3_gM2_bdry h23_eq]
  · rw [W_M, ite_eq_right_iff.mpr (fun hle => absurd hlt1 (not_lt.mpr hle)),
      ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]

lemma W_L_eq_gL1a {z : UpperHalfPlane} (h1 : 1 / 3 ≤ ‖(z : ℂ)‖) (h3 : 1 / 6 ≤ z.re)
    (h2 : ‖(z : ℂ) - 1 / 3‖ ≤ 1 / 3) : W_L z = gL1a • z := by
  rw [W_L, ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
    ite_eq_left_iff.mpr (fun hn => absurd h3 hn),
    ite_eq_left_iff.mpr (fun hn => absurd h2 hn)]

lemma W_L_eq_gL1b {z : UpperHalfPlane} (h1 : 1 / 3 ≤ ‖(z : ℂ)‖) (h3 : 1 / 6 ≤ z.re)
    (h2 : 1 / 3 ≤ ‖(z : ℂ) - 1 / 3‖) : W_L z = gL1b • z := by
  rcases eq_or_lt_of_le h2 with heq | hlt
  · rw [W_L_eq_gL1a h1 h3 (le_of_eq heq.symm), eq_gL1a_gL1b_bdry heq.symm]
  · rw [W_L, ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
      ite_eq_left_iff.mpr (fun hn => absurd h3 hn),
      ite_eq_right_iff.mpr (fun hle => absurd hlt (not_lt.mpr hle))]

lemma W_L_eq_gL2b {z : UpperHalfPlane} (h1 : 1 / 3 ≤ ‖(z : ℂ)‖) (h3 : z.re ≤ 1 / 6) :
    W_L z = gL2b • z := by
  rcases eq_or_lt_of_le h3 with hre | hre
  · have heq_norm : ‖(z : ℂ)‖ = ‖(z : ℂ) - 1 / 3‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), coe_norm_sq]
      have hsq := coe_norm_sub_ofReal_sq z (1 / 3)
      push_cast at hsq; rw [hsq, hre]; ring
    have h13_ge : 1 / 3 ≤ ‖(z : ℂ) - 1 / 3‖ := heq_norm ▸ h1
    rcases eq_or_lt_of_le h13_ge with h13 | h13
    · have h0_eq : ‖(z : ℂ)‖ = 1 / 3 := heq_norm.trans h13.symm
      rw [W_L_eq_gL1a h1 (le_of_eq hre.symm) (le_of_eq h13.symm),
        eq_gL1a_gL2a_bdry hre, ← eq_gL2b_gL2a_bdry h0_eq]
    · rw [W_L_eq_gL1b h1 (le_of_eq hre.symm) h13.le, eq_gL1b_gL2b_bdry hre]
  · rw [W_L, ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
      ite_eq_right_iff.mpr (fun hle => absurd hre (not_lt.mpr hle))]

lemma W_L_eq_gL3b {z : UpperHalfPlane} (h1 : ‖(z : ℂ)‖ ≤ 1 / 3)
    (h2 : ‖(z : ℂ) - 1 / 3‖ ≤ 1 / 3) (h3 : 1 / 6 ≤ z.re) : W_L z = gL3b • z := by
  rcases eq_or_lt_of_le h1 with h0 | h0
  · rw [W_L_eq_gL1a (le_of_eq h0.symm) h3 h2, eq_gL1a_gL3b_bdry h0]
  · rcases eq_or_lt_of_le h2 with h13 | h13
    · have hre_eq : z.re = 1 / 6 := by
        have hs0 : z.re ^ 2 + z.im ^ 2 < 1 / 9 := by
          rw [← coe_norm_sq]
          have := pow_lt_pow_left₀ h0 (norm_nonneg _) (by norm_num : 2 ≠ 0)
          linarith
        have hs13 : (z.re - 1 / 3) ^ 2 + z.im ^ 2 = 1 / 9 := by
          have hsq := coe_norm_sub_ofReal_sq z (1 / 3)
          push_cast at hsq; rw [← hsq, h13]; norm_num
        nlinarith
      rw [W_L, ite_eq_right_iff.mpr (fun hle => absurd h0 (not_lt.mpr hle)),
        ite_eq_left_iff.mpr (fun hn => absurd (le_of_eq h13.symm) hn)]
      exact (eq_gL2a_gL3a_bdry h13).trans (eq_gL3a_gL3b_bdry hre_eq)
    · rcases eq_or_lt_of_le h3 with hre | hre
      · rw [W_L, ite_eq_right_iff.mpr (fun hle => absurd h0 (not_lt.mpr hle)),
          ite_eq_right_iff.mpr (fun hle => absurd h13 (not_lt.mpr hle)),
          ite_eq_left_iff.mpr (fun hn => absurd (le_of_eq hre.symm) hn)]
        exact eq_gL3a_gL3b_bdry hre.symm
      · rw [W_L, ite_eq_right_iff.mpr (fun hle => absurd h0 (not_lt.mpr hle)),
          ite_eq_right_iff.mpr (fun hle => absurd h13 (not_lt.mpr hle)),
          ite_eq_right_iff.mpr (fun hle => absurd hre (not_lt.mpr hle))]

lemma geodesicCone_map_isometry {g : GL (Fin 2) ℝ} {p ω p' ω' z : UpperHalfPlane} {r : ℝ}
    {f : UpperHalfPlane → UpperHalfPlane} {q : UpperHalfPlane}
    (hq : q ∈ Metric.closedBall ω r) (hdist : dist p z + dist z q = dist p q)
    (hf : ∀ u : UpperHalfPlane, dist p u + dist u q = dist p q → f u = g • u)
    (hp : g • p = p') (hω : g • ω = ω') :
    f z ∈ geodesicCone p' ω' r := by
  rw [mem_geodesicCone_iff]
  refine ⟨g • q, ?_, ?_⟩
  · rw [Metric.mem_closedBall, ← hω, (isometry_gl2_smul g).dist_eq]
    exact hq
  · rw [hf z hdist, ← hp, (isometry_gl2_smul g).dist_eq, (isometry_gl2_smul g).dist_eq,
      (isometry_gl2_smul g).dist_eq]
    exact hdist

/-! ### Closed-chamber bounds for `C₁, C₂, C₃` and single-chamber active-cone transitions -/

private lemma C1_chamber_bounds {q : UpperHalfPlane} (hq : q ∈ C1) :
    1 / 6 ≤ q.re ∧ q.re ≤ 1 / 2 ∧ 1 / 3 ≤ q.im ∧ q.im ≤ 2 / 3 ∧
      1 / 9 ≤ q.re ^ 2 + q.im ^ 2 ∧
      1 / 9 ≤ (q.re - 1 / 3) ^ 2 + q.im ^ 2 ∧
      1 / 9 ≤ (q.re - 2 / 3) ^ 2 + q.im ^ 2 := by
  rw [mem_C1_iff] at hq
  have hx_lo : 1 / 6 ≤ q.re := by nlinarith [sq_nonneg (q.im - 1 / 2)]
  have hx_hi : q.re ≤ 1 / 2 := by nlinarith [sq_nonneg (q.im - 1 / 2)]
  have hy_lo : 1 / 3 ≤ q.im := by nlinarith [sq_nonneg (q.re - 1 / 3)]
  have hy_hi : q.im ≤ 2 / 3 := by nlinarith [sq_nonneg (q.re - 1 / 3)]
  refine ⟨hx_lo, hx_hi, hy_lo, hy_hi, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg q.re,
    sq_nonneg (q.re - 1 / 3), sq_nonneg (q.re - 2 / 3)]

private lemma cs_345 (a b r : ℝ) (h : a ^ 2 + b ^ 2 ≤ r ^ 2) (hr : 0 ≤ r) :
    -(5 * r) ≤ 4 * a + 3 * b ∧ 4 * a + 3 * b ≤ 5 * r := by
  have h1 : (4 * a + 3 * b) ^ 2 ≤ (5 * r) ^ 2 := by
    have : 25 * (a ^ 2 + b ^ 2) - (4 * a + 3 * b) ^ 2 = (3 * a - 4 * b) ^ 2 := by ring
    nlinarith [sq_nonneg (3 * a - 4 * b)]
  exact ⟨by nlinarith [sq_nonneg (4 * a + 3 * b + 5 * r)],
    by nlinarith [sq_nonneg (4 * a + 3 * b - 5 * r)]⟩

private lemma C2_chamber_bounds {q : UpperHalfPlane} (hq : q ∈ C2) :
    1 / 6 ≤ q.re ∧ 1 / 6 ≤ q.im ∧ q.im ≤ 1 / 3 ∧
      1 / 9 ≤ q.re ^ 2 + q.im ^ 2 ∧
      (q.re - 1 / 3) ^ 2 + q.im ^ 2 ≤ 1 / 9 ∧
      1 / 9 ≤ (q.re - 2 / 3) ^ 2 + q.im ^ 2 := by
  rw [mem_C2_iff] at hq
  have hx_lo : 1 / 6 ≤ q.re := by nlinarith [sq_nonneg (q.im - 1 / 4)]
  have hy_lo : 1 / 6 ≤ q.im := by nlinarith [sq_nonneg (q.re - 1 / 3)]
  have hy_hi : q.im ≤ 1 / 3 := by nlinarith [sq_nonneg (q.re - 1 / 3)]
  have hcs1 : 4 * q.re + 3 * q.im ≥ 5 / 3 := by
    have := (cs_345 (q.re - 1 / 3) (q.im - 1 / 4) (1 / 12) hq (by norm_num)).1; linarith
  have h0 : 1 / 9 ≤ q.re ^ 2 + q.im ^ 2 := by
    have : 25 * (q.re ^ 2 + q.im ^ 2) - (4 * q.re + 3 * q.im) ^ 2 =
        (3 * q.re - 4 * q.im) ^ 2 := by ring
    nlinarith [sq_nonneg (3 * q.re - 4 * q.im), hcs1]
  have h13 : (q.re - 1 / 3) ^ 2 + q.im ^ 2 ≤ 1 / 9 := by
    have : (q.re - 1 / 3) ^ 2 + q.im ^ 2 =
        ((q.re - 1 / 3) ^ 2 + (q.im - 1 / 4) ^ 2) + q.im / 2 - 1 / 16 := by ring
    linarith
  have hcs2 : 4 * (2 / 3 - q.re) + 3 * q.im ≥ 5 / 3 := by
    have := (cs_345 (q.re - 1 / 3) (-(q.im - 1 / 4)) (1 / 12) (by linarith) (by norm_num)).2
    linarith
  have h23 : 1 / 9 ≤ (q.re - 2 / 3) ^ 2 + q.im ^ 2 := by
    have : 25 * ((q.re - 2 / 3) ^ 2 + q.im ^ 2) - (4 * (2 / 3 - q.re) + 3 * q.im) ^ 2 =
        (3 * (2 / 3 - q.re) - 4 * q.im) ^ 2 := by ring
    nlinarith [sq_nonneg (3 * (2 / 3 - q.re) - 4 * q.im), hcs2]
  exact ⟨hx_lo, hy_lo, hy_hi, h0, h13, h23⟩

private lemma C3_chamber_bounds {q : UpperHalfPlane} (hq : q ∈ C3) :
    1 / 6 ≤ q.re ∧ q.re ≤ 1 / 2 ∧
      1 / 9 ≤ q.re ^ 2 + q.im ^ 2 ∧
      (q.re - 1 / 3) ^ 2 + q.im ^ 2 ≤ 1 / 9 ∧
      (q.re - 2 / 3) ^ 2 + q.im ^ 2 ≤ 1 / 9 := by
  rw [mem_C3_iff] at hq
  have hx_lo : 7 / 18 ≤ q.re := by nlinarith [sq_nonneg (q.im - 1 / 6)]
  have hx_hi : q.re ≤ 1 / 2 := by nlinarith [sq_nonneg (q.im - 1 / 6)]
  have hy_hi : q.im ≤ 2 / 9 := by nlinarith [sq_nonneg (q.re - 4 / 9)]
  have hcs : -4 * (q.re - 4 / 9) + 3 * (q.im - 1 / 6) ≤ 5 / 18 := by
    have := (cs_345 (4 / 9 - q.re) (q.im - 1 / 6) (1 / 18) (by linarith) (by norm_num)).2
    linarith
  have h23 : (q.re - 2 / 3) ^ 2 + q.im ^ 2 ≤ 1 / 9 := by
    have : (q.re - 2 / 3) ^ 2 + q.im ^ 2 = ((q.re - 4 / 9) ^ 2 + (q.im - 1 / 6) ^ 2) +
        (-4 * (q.re - 4 / 9) + 3 * (q.im - 1 / 6)) / 9 + 25 / 324 := by ring
    linarith
  refine ⟨by linarith, hx_hi, ?_, ?_, h23⟩
  · nlinarith [sq_nonneg q.im]
  · nlinarith [sq_nonneg (q.re - 7 / 18), sq_nonneg (2 / 9 - q.im)]

private lemma norm_sub_rat_ge {z : UpperHalfPlane} {c : ℝ} {cC : ℂ} (hc : (c : ℂ) = cC)
    (h : 1 / 9 ≤ (z.re - c) ^ 2 + z.im ^ 2) : 1 / 3 ≤ ‖(z : ℂ) - cC‖ := by
  rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), ← hc]
  have hsq := coe_norm_sub_ofReal_sq z c; linarith

private lemma norm_sub_rat_le {z : UpperHalfPlane} {c : ℝ} {cC : ℂ} (hc : (c : ℂ) = cC)
    (h : (z.re - c) ^ 2 + z.im ^ 2 ≤ 1 / 9) : ‖(z : ℂ) - cC‖ ≤ 1 / 3 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), ← hc]
  have hsq := coe_norm_sub_ofReal_sq z c; linarith

private lemma norm_sub_13_ge {z : UpperHalfPlane} (h : 1 / 9 ≤ (z.re - 1 / 3) ^ 2 + z.im ^ 2) :
    1 / 3 ≤ ‖(z : ℂ) - 1 / 3‖ := norm_sub_rat_ge (by push_cast; rfl) h

private lemma norm_sub_13_le {z : UpperHalfPlane} (h : (z.re - 1 / 3) ^ 2 + z.im ^ 2 ≤ 1 / 9) :
    ‖(z : ℂ) - 1 / 3‖ ≤ 1 / 3 := norm_sub_rat_le (by push_cast; rfl) h

private lemma norm_sub_23_ge {z : UpperHalfPlane} (h : 1 / 9 ≤ (z.re - 2 / 3) ^ 2 + z.im ^ 2) :
    1 / 3 ≤ ‖(z : ℂ) - 2 / 3‖ := norm_sub_rat_ge (by push_cast; rfl) h

private lemma norm_sub_23_le {z : UpperHalfPlane} (h : (z.re - 2 / 3) ^ 2 + z.im ^ 2 ≤ 1 / 9) :
    ‖(z : ℂ) - 2 / 3‖ ≤ 1 / 3 := norm_sub_rat_le (by push_cast; rfl) h

private lemma norm_zero_ge_of_sq {z : UpperHalfPlane} (h : 1 / 9 ≤ z.re ^ 2 + z.im ^ 2) :
    1 / 3 ≤ ‖(z : ℂ)‖ := by
  rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), coe_norm_sq]; linarith

private lemma gL1a_omega2 : gL1a • omega2 = omega1 := by
  have h := C2_chamber_bounds (Metric.mem_closedBall_self circleRadius_pos.le)
  rw [← W_L_eq_gL1a (norm_zero_ge_of_sq h.2.2.2.1) (by simp; norm_num)
    (norm_sub_13_le h.2.2.2.2.1)]; exact W_L_omega2

private lemma gL1a_omega3 : gL1a • omega3 = omega2 := by
  have h := C3_chamber_bounds (Metric.mem_closedBall_self circleRadius_pos.le)
  rw [← W_L_eq_gL1a (norm_zero_ge_of_sq h.2.2.1) h.1 (norm_sub_13_le h.2.2.2.1)]; exact W_L_omega3

private lemma gL1b_omega1 : gL1b • omega1 = omega1 := by
  have h := C1_chamber_bounds (Metric.mem_closedBall_self circleRadius_pos.le)
  rw [← W_L_eq_gL1b (norm_zero_ge_of_sq h.2.2.2.2.1) h.1
    (norm_sub_13_ge h.2.2.2.2.2.1)]; exact W_L_omega1

private lemma gM1_omega1 : gM1 • omega1 = omega1 := by
  have h := C1_chamber_bounds (Metric.mem_closedBall_self circleRadius_pos.le)
  rw [← W_M_eq_gM1 (norm_sub_13_ge h.2.2.2.2.2.1)]; exact W_M_omega1

private lemma gM2_omega2 : gM2 • omega2 = omega1 := by
  have h := C2_chamber_bounds (Metric.mem_closedBall_self circleRadius_pos.le)
  rw [← W_M_eq_gM2 (norm_sub_13_le h.2.2.2.2.1) (norm_sub_23_ge h.2.2.2.2.2)]; exact W_M_omega2

private lemma gM3_omega3 : gM3 • omega3 = omega1 := by
  have h := C3_chamber_bounds (Metric.mem_closedBall_self circleRadius_pos.le)
  rw [← W_M_eq_gM3 h.2.1 (norm_sub_23_le h.2.2.2.2)]; exact W_M_omega3

private lemma gR2_omega1 : gR2 • omega1 = omega2 := by
  have h := C1_chamber_bounds (Metric.mem_closedBall_self circleRadius_pos.le)
  rw [← W_R_eq_gR2 (norm_sub_23_ge h.2.2.2.2.2.2)]; exact W_R_omega1

private lemma gR2_omega2 : gR2 • omega2 = omega3 := by
  have h := C2_chamber_bounds (Metric.mem_closedBall_self circleRadius_pos.le)
  rw [← W_R_eq_gR2 (norm_sub_23_ge h.2.2.2.2.2)]; exact W_R_omega2

private lemma gR1_omega3 : gR1 • omega3 = omega3 := by
  have h := C3_chamber_bounds (Metric.mem_closedBall_self circleRadius_pos.le)
  rw [← W_R_eq_gR1 (norm_sub_23_le h.2.2.2.2)]; exact W_R_omega3

private lemma smul_mkSqrt3_pos {a b c d : ℝ} (hdet : 0 < a * d - b * c)
    {x y x' y' : ℝ} {hy : 0 < y} {hy' : 0 < y'}
    (hre : a * x + b - x' * (c * x + d) + 3 * c * y * y' = 0)
    (him : a * y - x' * c * y - y' * (c * x + d) = 0) :
    mkGL2 a b c d hdet.ne' • mkSqrt3 x y hy = mkSqrt3 x' y' hy' := by
  apply UpperHalfPlane.ext
  rw [coe_mkGL2_of_det_pos hdet, div_eq_iff]
  · have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext <;> simp [mkSqrt3]
    · linear_combination hre + c * y * y' * hs3
    · linear_combination Real.sqrt 3 * him
  · simpa [UpperHalfPlane.denom] using
      UpperHalfPlane.denom_ne_zero (mkGL2 a b c d hdet.ne') (mkSqrt3 x y hy)

private lemma smul_mkSqrt3_neg {a b c d : ℝ} (hdet : a * d - b * c < 0)
    {x y x' y' : ℝ} {hy : 0 < y} {hy' : 0 < y'}
    (hre : a * x + b - x' * (c * x + d) - 3 * c * y * y' = 0)
    (him : -a * y + x' * c * y - y' * (c * x + d) = 0) :
    mkGL2 a b c d (ne_of_lt hdet) • mkSqrt3 x y hy = mkSqrt3 x' y' hy' := by
  apply UpperHalfPlane.ext
  rw [coe_mkGL2_of_det_neg hdet, div_eq_iff]
  · have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext <;> simp [mkSqrt3]
    · linear_combination hre - c * y * y' * hs3
    · linear_combination Real.sqrt 3 * him
  · have hne : (c : ℂ) * mkSqrt3 x y hy + d ≠ 0 := by
      simpa [UpperHalfPlane.denom] using
        UpperHalfPlane.denom_ne_zero (mkGL2 a b c d (ne_of_lt hdet)) (mkSqrt3 x y hy)
    intro h0; apply hne
    have hst := congrArg star h0
    simpa using hst

private lemma mkSqrt3_norm_sub_sq (x y a : ℝ) (hy : 0 < y) :
    ((mkSqrt3 x y hy).re - a) ^ 2 + (mkSqrt3 x y hy).im ^ 2 = (x - a) ^ 2 + 3 * y ^ 2 := by
  simp only [mkSqrt3_re, mkSqrt3_im]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma mkSqrt3_sq0_ge {x y : ℝ} {hy : 0 < y} (h : 1 / 9 ≤ x ^ 2 + 3 * y ^ 2) :
    1 / 9 ≤ (mkSqrt3 x y hy).re ^ 2 + (mkSqrt3 x y hy).im ^ 2 := by
  rw [mkSqrt3_re, mkSqrt3_im, mul_pow, Real.sq_sqrt (by norm_num)]; linarith

private lemma mkSqrt3_sq_ge {x y a : ℝ} {hy : 0 < y} (h : 1 / 9 ≤ (x - a) ^ 2 + 3 * y ^ 2) :
    1 / 9 ≤ ((mkSqrt3 x y hy).re - a) ^ 2 + (mkSqrt3 x y hy).im ^ 2 := by
  rw [mkSqrt3_norm_sub_sq]; exact h

private lemma mkSqrt3_sq_le {x y a : ℝ} {hy : 0 < y} (h : (x - a) ^ 2 + 3 * y ^ 2 ≤ 1 / 9) :
    ((mkSqrt3 x y hy).re - a) ^ 2 + (mkSqrt3 x y hy).im ^ 2 ≤ 1 / 9 := by
  rw [mkSqrt3_norm_sub_sq]; exact h

private noncomputable abbrev p1 : UpperHalfPlane := mkSqrt3 (1 / 2) (1 / 2) (by norm_num)
private noncomputable abbrev p2 : UpperHalfPlane := mkSqrt3 (1 / 14) (3 / 14) (by norm_num)
private noncomputable abbrev p3 : UpperHalfPlane := mkSqrt3 (1 / 6) (1 / 6) (by norm_num)
private noncomputable abbrev p4 : UpperHalfPlane := mkSqrt3 (5 / 26) (3 / 26) (by norm_num)
private noncomputable abbrev p5 : UpperHalfPlane := mkSqrt3 (13 / 42) (1 / 14) (by norm_num)
private noncomputable abbrev p6 : UpperHalfPlane := mkSqrt3 (5 / 14) (1 / 14) (by norm_num)
private noncomputable abbrev p7 : UpperHalfPlane := mkSqrt3 (7 / 18) (1 / 18) (by norm_num)
private noncomputable abbrev p8 : UpperHalfPlane := mkSqrt3 (29 / 62) (3 / 62) (by norm_num)
private noncomputable abbrev p9 : UpperHalfPlane := mkSqrt3 (1 / 2) (1 / 18) (by norm_num)
private noncomputable abbrev p10 : UpperHalfPlane := mkSqrt3 (1 / 2) (1 / 6) (by norm_num)
private noncomputable abbrev q0 : UpperHalfPlane := mkSqrt3 (25 / 62) (9 / 62) (by norm_num)
private noncomputable abbrev p0 : UpperHalfPlane := mkSqrt3 (1 / 6) (1 / 2) (by norm_num)

private lemma mem_acp_iff {x : UpperHalfPlane × UpperHalfPlane} : x ∈ activeConePairs ↔
    x = (p1, omega1) ∨ x = (p2, omega1) ∨ x = (p3, omega1) ∨ x = (p3, omega2) ∨
    x = (p4, omega2) ∨ x = (p5, omega2) ∨ x = (p6, omega2) ∨ x = (p6, omega3) ∨
    x = (p7, omega3) ∨ x = (p8, omega3) ∨ x = (p9, omega3) ∨ x = (p10, omega1) ∨
    x = (p10, omega2) ∨ x = (p10, omega3) := by
  rw [activeConePairs_def]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma pair_01_mem : (p1, omega1) ∈ activeConePairs := mem_acp_iff.mpr (Or.inl rfl)
private lemma pair_02_mem : (p2, omega1) ∈ activeConePairs :=
  mem_acp_iff.mpr (Or.inr (Or.inl rfl))
private lemma pair_03_mem : (p3, omega1) ∈ activeConePairs := by
  rw [mem_acp_iff]; right; right; left; rfl
private lemma pair_04_mem : (p3, omega2) ∈ activeConePairs := by
  rw [mem_acp_iff]; right; right; right; left; rfl
private lemma pair_05_mem : (p4, omega2) ∈ activeConePairs := by
  rw [mem_acp_iff]; right; right; right; right; left; rfl
private lemma pair_06_mem : (p5, omega2) ∈ activeConePairs := by
  rw [mem_acp_iff]; right; right; right; right; right; left; rfl
private lemma pair_07_mem : (p6, omega2) ∈ activeConePairs := by
  rw [mem_acp_iff]; right; right; right; right; right; right; left; rfl
private lemma pair_08_mem : (p6, omega3) ∈ activeConePairs := by
  rw [mem_acp_iff]; right; right; right; right; right; right; right; left; rfl
private lemma pair_09_mem : (p7, omega3) ∈ activeConePairs := by
  rw [mem_acp_iff]
  right; right; right; right; right; right; right; right; left; rfl
private lemma pair_10_mem : (p8, omega3) ∈ activeConePairs := by
  rw [mem_acp_iff]
  right; right; right; right; right; right; right; right; right; left; rfl
private lemma pair_11_mem : (p9, omega3) ∈ activeConePairs := by
  rw [mem_acp_iff]
  right; right; right; right; right; right; right; right; right; right; left; rfl
private lemma pair_12_mem : (p10, omega1) ∈ activeConePairs := by
  rw [mem_acp_iff]
  right; right; right; right; right; right; right; right; right; right; right; left; rfl
private lemma pair_13_mem : (p10, omega2) ∈ activeConePairs := by
  rw [mem_acp_iff]
  right; right; right; right; right; right; right; right; right; right; right; right; left; rfl
private lemma pair_14_mem : (p10, omega3) ∈ activeConePairs := by
  rw [mem_acp_iff]
  right; right; right; right; right; right; right; right; right; right; right; right; right; rfl

/-! ### The 3 `W_M` `(q₀, C₁)` transitions via `gNorm` and `gRefl` -/

private noncomputable def gNorm : GL (Fin 2) ℝ := mkGL2 3 (-1) 0 1 (by norm_num)
private noncomputable def gRefl : GL (Fin 2) ℝ := mkGL2 (-1) 0 0 1 (by norm_num)

private lemma gNorm_coe (u : UpperHalfPlane) :
    ((gNorm • u : UpperHalfPlane) : ℂ) = 3 * (u : ℂ) - 1 := by
  rw [gNorm, coe_mkGL2_of_det_pos]; exacts [by push_cast; ring, by norm_num]

private lemma gNorm_re (u : UpperHalfPlane) :
    (gNorm • u).re = 3 * u.re - 1 := by rw [← UpperHalfPlane.coe_re, gNorm_coe]; simp

private lemma gNorm_im (u : UpperHalfPlane) :
    (gNorm • u).im = 3 * u.im := by rw [← UpperHalfPlane.coe_im, gNorm_coe]; simp

private lemma gNorm_inv_apply (w : UpperHalfPlane) :
    gNorm⁻¹ • w = UpperHalfPlane.mk ⟨(w.re + 1) / 3, w.im / 3⟩ (by positivity) := by
  let pt : UpperHalfPlane := UpperHalfPlane.mk ⟨(w.re + 1) / 3, w.im / 3⟩ (by positivity)
  have h : gNorm • pt = w := by
    apply UpperHalfPlane.ext; apply Complex.ext
    · change (gNorm • pt).re = w.re; rw [gNorm_re]; dsimp [pt]; ring
    · change (gNorm • pt).im = w.im; rw [gNorm_im]; dsimp [pt]; ring
  exact inv_smul_eq_iff.mpr h.symm

private lemma gRefl_coe (w : UpperHalfPlane) :
    ((gRefl • w : UpperHalfPlane) : ℂ) = -star (w : ℂ) := by
  rw [gRefl, coe_mkGL2_of_det_neg]; exacts [by push_cast; ring, by norm_num]

private lemma gRefl_re (w : UpperHalfPlane) :
    (gRefl • w).re = -w.re := by rw [← UpperHalfPlane.coe_re, gRefl_coe]; simp

private lemma gRefl_im (w : UpperHalfPlane) :
    (gRefl • w).im = w.im := by rw [← UpperHalfPlane.coe_im, gRefl_coe]; simp

private noncomputable abbrev q0' : UpperHalfPlane := mkSqrt3 (13 / 62) (27 / 62) (by norm_num)
private noncomputable abbrev p3' : UpperHalfPlane := mkSqrt3 (-1 / 2) (1 / 2) (by norm_num)

private lemma p1_eq_zEq : p1 = zEq := by
  apply UpperHalfPlane.ext; apply Complex.ext
  · change p1.re = zEq.re; rw [mkSqrt3_re, zEq_re]
  · change p1.im = zEq.im; rw [mkSqrt3_im, zEq_im]; ring

private lemma gNorm_q0 : gNorm • q0 = q0' :=
  smul_mkSqrt3_pos (by norm_num) (by norm_num) (by norm_num)
private lemma gNorm_p10 : gNorm • p10 = zEq :=
  (smul_mkSqrt3_pos (by norm_num) (by norm_num) (by norm_num) : gNorm • p10 = p1).trans p1_eq_zEq
private lemma gNorm_p3 : gNorm • p3 = p3' :=
  smul_mkSqrt3_pos (by norm_num) (by norm_num) (by norm_num)
private lemma gRefl_p3' : gRefl • p3' = zEq :=
  (smul_mkSqrt3_neg (by norm_num) (by norm_num) (by norm_num) : gRefl • p3' = p1).trans p1_eq_zEq
private lemma gRefl_gNorm_of_re {w : UpperHalfPlane} (h : w.re = 1 / 3) :
    gRefl • (gNorm • w) = gNorm • w := by
  apply UpperHalfPlane.ext; apply Complex.ext
  · change (gRefl • (gNorm • w)).re = (gNorm • w).re; rw [gRefl_re, gNorm_re, h]; ring
  · change (gRefl • (gNorm • w)).im = (gNorm • w).im; rw [gRefl_im]
private lemma gRefl_gNorm_omega1 : gRefl • (gNorm • omega1) = gNorm • omega1 :=
  gRefl_gNorm_of_re (by simp)
private lemma gRefl_gNorm_omega2 : gRefl • (gNorm • omega2) = gNorm • omega2 :=
  gRefl_gNorm_of_re (by simp)

private lemma mem_C1'_iff {w : UpperHalfPlane} :
    w ∈ Metric.closedBall (gNorm • omega1) circleRadius ↔
      w.re ^ 2 + (w.im - 3 / 2) ^ 2 ≤ 1 / 4 := by
  rw [Metric.mem_closedBall, ← (isometry_gl2_smul gNorm⁻¹).dist_eq, inv_smul_smul,
    ← Metric.mem_closedBall, show Metric.closedBall omega1 circleRadius = C1 from rfl,
    mem_C1_iff, gNorm_inv_apply]
  dsimp
  have hid : ((w.re + 1) / 3 - 1 / 3) ^ 2 + (w.im / 3 - 1 / 2) ^ 2 - (1 / 6) ^ 2 =
      (w.re ^ 2 + (w.im - 3 / 2) ^ 2 - 1 / 4) / 9 := by ring
  constructor <;> intro h <;> linarith

private lemma mem_C2'_iff {w : UpperHalfPlane} :
    w ∈ Metric.closedBall (gNorm • omega2) circleRadius ↔
      w.re ^ 2 + (w.im - 3 / 4) ^ 2 ≤ 1 / 16 := by
  rw [Metric.mem_closedBall, ← (isometry_gl2_smul gNorm⁻¹).dist_eq, inv_smul_smul,
    ← Metric.mem_closedBall, show Metric.closedBall omega2 circleRadius = C2 from rfl,
    mem_C2_iff, gNorm_inv_apply]
  dsimp
  have hid : ((w.re + 1) / 3 - 1 / 3) ^ 2 + (w.im / 3 - 1 / 4) ^ 2 - (1 / 12) ^ 2 =
      (w.re ^ 2 + (w.im - 3 / 4) ^ 2 - 1 / 16) / 9 := by ring
  constructor <;> intro h <;> linarith

private lemma q0'_bounds :
    -1 / 2 ≤ q0'.re ∧ q0'.re ≤ 1 / 2 ∧ 3 / 4 ≤ q0'.im ∧
      9 ≤ (q0'.re - Real.sqrt 10) ^ 2 + q0'.im ^ 2 ∧
      9 ≤ (q0'.re + Real.sqrt 10) ^ 2 + q0'.im ^ 2 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_gt : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
    rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _), hs3]; norm_num
  have hs10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs10_lt : Real.sqrt 10 < 16 / 5 := by
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num), hs10]; norm_num
  simp only [mkSqrt3_re, mkSqrt3_im]
  exact ⟨by norm_num, by norm_num, by nlinarith only [hs3_gt],
    by nlinarith only [hs3, hs10, hs10_lt], by nlinarith only [hs3, hs10, hs10_lt]⟩

private lemma C1'_bounds {q : UpperHalfPlane}
    (hq : q ∈ Metric.closedBall (gNorm • omega1) circleRadius) :
    -1 / 2 ≤ q.re ∧ q.re ≤ 1 / 2 ∧ 3 / 4 ≤ q.im ∧
      9 ≤ (q.re - Real.sqrt 10) ^ 2 + q.im ^ 2 ∧
      9 ≤ (q.re + Real.sqrt 10) ^ 2 + q.im ^ 2 := by
  rw [mem_C1'_iff] at hq
  have hs10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hx_lo : -1 / 2 ≤ q.re := by nlinarith only [hq, sq_nonneg (q.im - 3 / 2)]
  have hx_hi : q.re ≤ 1 / 2 := by nlinarith only [hq, sq_nonneg (q.im - 3 / 2)]
  have hy_lo : 3 / 4 ≤ q.im := by nlinarith only [hq, sq_nonneg q.re, sq_nonneg (q.im - 3 / 2)]
  have hcs_pos : 2 * Real.sqrt 10 * q.re - 3 * (q.im - 3 / 2) ≤ 7 / 2 := by
    have h1 : (2 * Real.sqrt 10 * q.re - 3 * (q.im - 3 / 2)) ^ 2 ≤ (7 / 2 : ℝ) ^ 2 := by
      have hid : 49 * (q.re ^ 2 + (q.im - 3 / 2) ^ 2) -
          (2 * Real.sqrt 10 * q.re - 3 * (q.im - 3 / 2)) ^ 2 =
          (3 * q.re + 2 * Real.sqrt 10 * (q.im - 3 / 2)) ^ 2 := by nlinarith only [hs10]
      nlinarith only [hq, hid, sq_nonneg (3 * q.re + 2 * Real.sqrt 10 * (q.im - 3 / 2))]
    nlinarith only [h1, sq_nonneg (2 * Real.sqrt 10 * q.re - 3 * (q.im - 3 / 2) - 7 / 2)]
  have h10r : 9 ≤ (q.re - Real.sqrt 10) ^ 2 + q.im ^ 2 := by
    have hlin : 21 ≤ 2 * Real.sqrt 10 * (Real.sqrt 10 - q.re) + 3 * q.im := by
      nlinarith only [hcs_pos, hs10]
    have hid : 49 * ((q.re - Real.sqrt 10) ^ 2 + q.im ^ 2) -
        (2 * Real.sqrt 10 * (Real.sqrt 10 - q.re) + 3 * q.im) ^ 2 =
        (3 * (Real.sqrt 10 - q.re) - 2 * Real.sqrt 10 * q.im) ^ 2 := by nlinarith only [hs10]
    nlinarith only [hlin, hid, sq_nonneg (3 * (Real.sqrt 10 - q.re) - 2 * Real.sqrt 10 * q.im)]
  have hcs_neg : -(2 * Real.sqrt 10 * q.re + 3 * (q.im - 3 / 2)) ≤ 7 / 2 := by
    have h1 : (2 * Real.sqrt 10 * q.re + 3 * (q.im - 3 / 2)) ^ 2 ≤ (7 / 2 : ℝ) ^ 2 := by
      have hid : 49 * (q.re ^ 2 + (q.im - 3 / 2) ^ 2) -
          (2 * Real.sqrt 10 * q.re + 3 * (q.im - 3 / 2)) ^ 2 =
          (3 * q.re - 2 * Real.sqrt 10 * (q.im - 3 / 2)) ^ 2 := by nlinarith only [hs10]
      nlinarith only [hq, hid, sq_nonneg (3 * q.re - 2 * Real.sqrt 10 * (q.im - 3 / 2))]
    nlinarith only [h1, sq_nonneg (2 * Real.sqrt 10 * q.re + 3 * (q.im - 3 / 2) + 7 / 2)]
  have h10l : 9 ≤ (q.re + Real.sqrt 10) ^ 2 + q.im ^ 2 := by
    have hlin : 21 ≤ 2 * Real.sqrt 10 * (q.re + Real.sqrt 10) + 3 * q.im := by
      nlinarith only [hcs_neg, hs10]
    have hid : 49 * ((q.re + Real.sqrt 10) ^ 2 + q.im ^ 2) -
        (2 * Real.sqrt 10 * (q.re + Real.sqrt 10) + 3 * q.im) ^ 2 =
        (3 * (q.re + Real.sqrt 10) - 2 * Real.sqrt 10 * q.im) ^ 2 := by nlinarith only [hs10]
    nlinarith only [hlin, hid, sq_nonneg (3 * (q.re + Real.sqrt 10) - 2 * Real.sqrt 10 * q.im)]
  exact ⟨hx_lo, hx_hi, hy_lo, h10r, h10l⟩

private lemma normalized_right_in_cone {w : UpperHalfPlane}
    (hre0 : 0 ≤ w.re) (hre12 : w.re ≤ 1 / 2) (him_lo : 3 / 4 ≤ w.im) (him_hi : w.im < 3 / 2)
    (h10 : 9 ≤ (w.re - Real.sqrt 10) ^ 2 + w.im ^ 2) :
    w ∈ geodesicCone zEq (gNorm • omega1) circleRadius ∨
      w ∈ geodesicCone zEq (gNorm • omega2) circleRadius := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs10_gt : 3 < Real.sqrt 10 := by
    rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _), hs10]; norm_num
  rcases eq_or_lt_of_le hre12 with hre_eq | hre_lt
  · left; rw [mem_geodesicCone_iff]
    let q' : UpperHalfPlane := UpperHalfPlane.mk ⟨1 / 2, 3 / 2⟩ (by norm_num)
    refine ⟨q', mem_C1'_iff.mpr (by dsimp [q']; norm_num), ?_⟩
    have hw_im_lo : Real.sqrt 3 / 2 ≤ w.im := by
      have hw_sq : (Real.sqrt 3 / 2) ^ 2 < w.im ^ 2 := by
        rw [div_pow, hs3]; nlinarith only [hre_eq, h10, hs10_gt, hs10]
      nlinarith only [w.im_pos, Real.sqrt_nonneg 3, hw_sq]
    rw [add_comm, dist_comm zEq w, dist_comm w q', dist_comm zEq q']
    exact dist_add_of_re_eq_of_le (show q'.re = w.re from hre_eq.symm) (hre_eq.trans zEq_re.symm)
      (zEq_im ▸ hw_im_lo) (by dsimp [q']; exact him_hi.le)
  · set xc : ℝ := (1 - (w.re ^ 2 + w.im ^ 2)) / (1 - 2 * w.re) with hxc_def
    set rSq : ℝ := xc ^ 2 - xc + 1 with hrSq_def
    set R : ℝ := Real.sqrt rSq with hR_def
    have hden_pos : 0 < 1 - 2 * w.re := by linarith only [hre_lt]
    have hrSq_pos : 0 < rSq := by rw [hrSq_def]; nlinarith only
    have hR : 0 < R := by rw [hR_def]; exact Real.sqrt_pos.mpr hrSq_pos
    have hR2 : R ^ 2 = rSq := by rw [hR_def]; exact Real.sq_sqrt hrSq_pos.le
    have hzeq_circ : (zEq.re - xc) ^ 2 + zEq.im ^ 2 = rSq := by
      rw [zEq_re, zEq_im, hrSq_def]; nlinarith only [hs3]
    have hmul : xc * (1 - 2 * w.re) = 1 - (w.re ^ 2 + w.im ^ 2) := by
      rw [hxc_def]; exact div_mul_cancel₀ _ hden_pos.ne'
    have hw_circ : (w.re - xc) ^ 2 + w.im ^ 2 = rSq := by rw [hrSq_def]; linarith only [hmul]
    clear_value xc rSq R
    by_cases hxc_le : xc ≤ 3 / 4
    · by_cases hxc_ge : -3 ≤ xc
      · set yq : ℝ := Real.sqrt (1 - xc) with hyq_def
        have hyq_pos : 0 < yq := Real.sqrt_pos.mpr (by linarith only [hxc_le])
        have hyq2 : yq ^ 2 = 1 - xc := Real.sq_sqrt (by linarith only [hxc_le])
        clear_value yq
        have hyq_lo : 1 / 2 ≤ yq := by
          rw [← sq_le_sq₀ (by norm_num) hyq_pos.le]; linarith only [hyq2, hxc_le]
        have hyq_hi : yq ≤ 2 := by
          rw [← sq_le_sq₀ hyq_pos.le (by norm_num)]; linarith only [hyq2, hxc_ge]
        let q' : UpperHalfPlane := UpperHalfPlane.mk ⟨0, yq⟩ hyq_pos
        have hq_circ : (q'.re - xc) ^ 2 + q'.im ^ 2 = rSq := by
          dsimp [q']; rw [hrSq_def]; linarith only [hyq2]
        have hd := dist_add_of_circle_of_re_le xc rSq R hzeq_circ hw_circ hq_circ
          hR hR2 (by dsimp [q']; exact hre0) hre_lt.le
        by_cases hyq1 : 1 ≤ yq
        · left; rw [mem_geodesicCone_iff]
          exact ⟨q', mem_C1'_iff.mpr (by dsimp [q']; nlinarith only [hyq1, hyq_hi]), hd⟩
        · right; rw [mem_geodesicCone_iff]
          exact ⟨q', mem_C2'_iff.mpr (by dsimp [q']; nlinarith only [hyq_lo, hyq1]), hd⟩
      · push Not at hxc_ge; left
        have hdx_pos : 0 < xc ^ 2 - xc - 5 / 4 := by nlinarith only [hxc_ge]
        set dx : ℝ := Real.sqrt (xc ^ 2 - xc - 5 / 4) with hdx_def
        have hdx_pos' : 0 < dx := Real.sqrt_pos.mpr hdx_pos
        have hdx2 : dx ^ 2 = xc ^ 2 - xc - 5 / 4 := Real.sq_sqrt hdx_pos.le
        clear_value dx
        let q' : UpperHalfPlane := UpperHalfPlane.mk ⟨xc + dx, 3 / 2⟩ (by norm_num)
        have hq_pos : 0 < q'.re := by
          dsimp [q']
          have : -xc < dx := by
            rw [← sq_lt_sq₀ (by linarith only [hxc_ge]) hdx_pos'.le]; linarith only [hdx2, hxc_ge]
          linarith only [this]
        have hq_le_w : q'.re ≤ w.re := by
          dsimp [q']
          have hlt : dx < w.re - xc := by
            rw [← sq_lt_sq₀ hdx_pos'.le (by linarith only [hxc_ge, hre0]), hrSq_def] at *
            nlinarith only [hdx2, hw_circ, him_hi, w.im_pos]
          linarith only [hlt]
        have hq_circ : (q'.re - xc) ^ 2 + q'.im ^ 2 = rSq := by
          dsimp [q']; rw [hrSq_def]; linarith only [hdx2]
        rw [mem_geodesicCone_iff]
        refine ⟨q', mem_C1'_iff.mpr (by
          dsimp [q'] at hq_pos hq_le_w ⊢; nlinarith only [hq_pos, hq_le_w, hre_lt]), ?_⟩
        exact dist_add_of_circle_of_re_le xc rSq R hzeq_circ hw_circ hq_circ
          hR hR2 hq_le_w hre_lt.le
    · push Not at hxc_le; right
      have hre_gt : 1 / 4 < w.re := by
        have hlt_mul : (3 / 4) * (1 - 2 * w.re) < xc * (1 - 2 * w.re) :=
          mul_lt_mul_of_pos_right hxc_le hden_pos
        have hfac : (w.re - 1 / 4) * (w.re - 5 / 4) < 0 := by
          nlinarith only [hmul, hlt_mul, him_lo]
        by_contra hle; push Not at hle
        have hnn : 0 ≤ (w.re - 1 / 4) * (w.re - 5 / 4) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith only [hle]) (by linarith only [hle])
        exact hfac.not_ge hnn
      have hxc_lt : xc < 1 := by
        have h1 : 1 < (w.re - 1) ^ 2 + w.im ^ 2 := by
          nlinarith only [h10, hre_gt, hs10_gt, hs10]
        rw [hxc_def, div_lt_one hden_pos]; linarith only [h1]
      let f : ℝ → ℝ := fun t =>
        ((1 - t) * (1 / 5) - xc) ^ 2 + ((1 - t) * (3 / 5) + t * (1 / 2)) ^ 2 - rSq
      have hf0 : f 0 ≤ 0 := by dsimp [f]; rw [hrSq_def]; linarith only [hxc_lt]
      have hf1 : 0 ≤ f 1 := by dsimp [f]; rw [hrSq_def]; linarith only [hxc_le]
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
        (by continuity : Continuous f).continuousOn ⟨hf0, hf1⟩
      let q' : UpperHalfPlane :=
        UpperHalfPlane.mk ⟨(1 - t) * (1 / 5), (1 - t) * (3 / 5) + t * (1 / 2)⟩
          (by nlinarith only [ht.1, ht.2])
      have hq_circ : (q'.re - xc) ^ 2 + q'.im ^ 2 = rSq := by
        dsimp [q']; dsimp [f] at hft; linarith only [hft]
      have hq_C2' : q' ∈ Metric.closedBall (gNorm • omega2) circleRadius := by
        rw [mem_C2'_iff]; dsimp [q']
        have hid : ((1 - t) * (1 / 5)) ^ 2 + ((1 - t) * (3 / 5) + t * (1 / 2) - 3 / 4) ^ 2 =
            1 / 16 - t * (1 - t) / 20 := by ring
        rw [hid]; nlinarith only [ht.1, ht.2]
      rw [mem_geodesicCone_iff]
      refine ⟨q', hq_C2', dist_add_of_circle_of_re_le xc rSq R hzeq_circ hw_circ hq_circ
        hR hR2 (by dsimp [q']; nlinarith only [ht.1, ht.2, hre_gt]) hre_lt.le⟩

private lemma cone_pullback {g : GL (Fin 2) ℝ} {u p ω : UpperHalfPlane}
    (hgp : g • p = zEq) (hgw : g • ω = gNorm • ω) (hmem : (p, ω) ∈ activeConePairs)
    (hu_sig : u ∈ Sigma) (hc : g • u ∈ geodesicCone zEq (gNorm • ω) circleRadius) :
    u ∈ Omega1 := by
  refine geodesicCone_subset_Omega1 hmem hu_sig ?_
  obtain ⟨r, hr, hdr⟩ := mem_geodesicCone_iff.mp hc
  refine mem_geodesicCone_iff.mpr ⟨g⁻¹ • r, ?_, ?_⟩
  · rw [Metric.mem_closedBall] at hr ⊢
    rwa [← hgw, ← (isometry_gl2_smul g⁻¹).dist_eq, inv_smul_smul] at hr
  · rw [← hgp] at hdr
    rw [← (isometry_gl2_smul g).dist_eq p u, ← (isometry_gl2_smul g).dist_eq u (g⁻¹ • r),
      ← (isometry_gl2_smul g).dist_eq p (g⁻¹ • r), smul_inv_smul]
    exact hdr

private lemma cone_q0_C1_subset_Omega1 {u : UpperHalfPlane} (hu_sig : u ∈ Sigma)
    (hu : u ∈ geodesicCone q0 omega1 circleRadius) : u ∈ Omega1 := by
  obtain ⟨q, hq, hd⟩ := mem_geodesicCone_iff.mp hu
  let w : UpperHalfPlane := gNorm • u
  let q' : UpperHalfPlane := gNorm • q
  have hq' : q' ∈ Metric.closedBall (gNorm • omega1) circleRadius := by
    rw [Metric.mem_closedBall, (isometry_gl2_smul gNorm).dist_eq]; exact hq
  have hd' : dist q0' w + dist w q' = dist q0' q' := by
    rw [← gNorm_q0, (isometry_gl2_smul gNorm).dist_eq, (isometry_gl2_smul gNorm).dist_eq,
      (isometry_gl2_smul gNorm).dist_eq]; exact hd
  obtain ⟨hq0_lo, hq0_hi, hq0_im, hq0_10r, hq0_10l⟩ := q0'_bounds
  obtain ⟨hq'_lo, hq'_hi, hq'_im, hq'_10r, hq'_10l⟩ := C1'_bounds hq'
  have hw_hi : w.re ≤ 1 / 2 := geodesic_convex_re_le hq0_hi hq'_hi hd'
  have hw_im : 3 / 4 ≤ w.im := geodesic_convex_im_ge hq0_im hq'_im hd'
  have hw_10r : 9 ≤ (w.re - Real.sqrt 10) ^ 2 + w.im ^ 2 :=
    geodesic_convex_normSq_ge hq0_10r hq'_10r hd'
  by_cases him : 3 / 2 ≤ w.im
  · refine Omega1_covers_half_plane hu_sig ?_
    have hu_eq : u = gNorm⁻¹ • w := (inv_smul_smul gNorm u).symm
    rw [hu_eq, gNorm_inv_apply]; change 1 / 2 ≤ w.im / 3; linarith
  · push Not at him
    by_cases hsign : 0 ≤ w.re
    · rcases normalized_right_in_cone hsign hw_hi hw_im him hw_10r with hc1 | hc2
      · exact cone_pullback gNorm_p10 rfl pair_12_mem hu_sig hc1
      · exact cone_pullback gNorm_p10 rfl pair_13_mem hu_sig hc2
    · push Not at hsign
      have hw_10l : 9 ≤ (w.re + Real.sqrt 10) ^ 2 + w.im ^ 2 := by
        have h := geodesic_convex_normSq_ge (a := -Real.sqrt 10)
          (by simpa [sub_neg_eq_add] using hq0_10l)
          (by simpa [sub_neg_eq_add] using hq'_10l) hd'
        simpa [sub_neg_eq_add] using h
      let w' : UpperHalfPlane := gRefl • w
      have hw'_re0 : 0 ≤ w'.re := by dsimp [w']; rw [gRefl_re]; linarith
      have hw'_re12 : w'.re ≤ 1 / 2 := by
        dsimp [w']; rw [gRefl_re]
        have := geodesic_convex_re_ge hq0_lo hq'_lo hd'; linarith
      have hw'_10r : 9 ≤ (w'.re - Real.sqrt 10) ^ 2 + w'.im ^ 2 := by
        dsimp [w']; rw [gRefl_re, gRefl_im]
        have : (-w.re - Real.sqrt 10) ^ 2 = (w.re + Real.sqrt 10) ^ 2 := by ring
        linarith
      rcases normalized_right_in_cone hw'_re0 hw'_re12 (by dsimp [w']; rw [gRefl_im]; exact hw_im)
          (by dsimp [w']; rw [gRefl_im]; exact him) hw'_10r with hc1 | hc2
      · exact cone_pullback (g := gRefl * gNorm) (by rw [mul_smul, gNorm_p3, gRefl_p3'])
          (by rw [mul_smul, gRefl_gNorm_omega1]) pair_03_mem hu_sig (by rwa [mul_smul])
      · exact cone_pullback (g := gRefl * gNorm) (by rw [mul_smul, gNorm_p3, gRefl_p3'])
          (by rw [mul_smul, gRefl_gNorm_omega2]) pair_04_mem hu_sig (by rwa [mul_smul])

/-! ### The 2 `W_L` split transitions `(P₂, C₁)` and `(P₄, C₂)` -/

private lemma gL2b_p2 : gL2b • p2 = mkSqrt3 (11 / 26) (9 / 26) (by norm_num) :=
  smul_mkSqrt3_pos (by norm_num) (by norm_num) (by norm_num)
private lemma gL1b_p2 : gL1b • p2 = p0 :=
  smul_mkSqrt3_neg (by norm_num) (by norm_num) (by norm_num)
private lemma gL1a_p4 : gL1a • p4 = p0 :=
  smul_mkSqrt3_pos (by norm_num) (by norm_num) (by norm_num)

private lemma cone_p0_C1_subset_Omega1 {w q1 : UpperHalfPlane} (hw_sig : w ∈ Sigma)
    (hq1 : q1 ∈ C1) (hd : dist p0 w + dist w q1 = dist p0 q1) : w ∈ Omega1 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp0_im : 1 / 2 ≤ p0.im := by
    simp only [mkSqrt3_im]
    have : 1 < Real.sqrt 3 := by
      rw [← sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _), hs3]; norm_num
    linarith
  by_cases him : 1 / 2 ≤ w.im
  · exact Omega1_covers_half_plane hw_sig him
  · push Not at him
    have hq1_im : q1.im ≤ 1 / 2 := by
      by_contra hgt; push Not at hgt
      have := geodesic_convex_im_ge hp0_im hgt.le hd; linarith
    obtain ⟨b, hb_eq, hb_seg, hb_split⟩ := geodesic_split_zero
      (f := fun u : UpperHalfPlane => u.im - 1 / 2)
      (UpperHalfPlane.continuous_im.sub continuous_const) hd (Or.inr ⟨by linarith, by linarith⟩)
    have hb_im : b.im = 1 / 2 := sub_eq_zero.mp hb_eq
    have hb_re_lo : 1 / 6 ≤ b.re :=
      geodesic_convex_re_ge (by simp) (C1_chamber_bounds hq1).1 hb_seg
    have hb_re_hi : b.re ≤ 1 / 2 :=
      geodesic_convex_re_le (by simp; norm_num) (C1_chamber_bounds hq1).2.1 hb_seg
    have hb_C1 : b ∈ C1 := by rw [mem_C1_iff, hb_im]; nlinarith
    rcases hb_split with hL | hR
    · exfalso; have := geodesic_convex_im_ge hp0_im (by linarith) hL; linarith
    · exact CUnion_subset_Omega1 (Or.inl (Or.inl (closedBall_geodesically_convex hb_C1 hq1 hR)))

private lemma thirteen_ninths_lt_sqrt3 : (13 : ℝ) / 9 < Real.sqrt 3 := by
  rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]; norm_num

private lemma W_L_P2_C1 {z : UpperHalfPlane} (hz_sig : z ∈ Sigma)
    (hz : z ∈ geodesicCone p2 omega1 circleRadius) : W_L z ∈ Omega1 := by
  obtain ⟨q, hq, hd⟩ := mem_geodesicCone_iff.mp hz
  have hz0 : 1 / 3 ≤ ‖(z : ℂ)‖ := by
    refine norm_zero_ge_of_sq ?_
    simpa using geodesic_convex_normSq_ge (a := 0)
      (by simpa using (mkSqrt3_sq0_ge (x := 1 / 14) (y := 3 / 14) (hy := by norm_num)
        (by norm_num) : 1 / 9 ≤ p2.re ^ 2 + p2.im ^ 2))
      (by simpa using (C1_chamber_bounds hq).2.2.2.2.1) hd
  by_cases hre : z.re ≤ 1 / 6
  · have hWL : W_L z = gL2b • z := W_L_eq_gL2b hz0 hre
    have hw_im : 1 / 2 ≤ (W_L z).im := by
      rw [hWL]
      have hd' : dist (gL2b • p2) (gL2b • z) + dist (gL2b • z) (gL2b • q) =
          dist (gL2b • p2) (gL2b • q) := by
        simpa [(isometry_gl2_smul gL2b).dist_eq] using hd
      have hp2_im : 1 / 2 ≤ (gL2b • p2).im := by
        rw [gL2b_p2, mkSqrt3_im]; linarith [thirteen_ninths_lt_sqrt3]
      have hq_im : 1 / 2 ≤ (gL2b • q).im := by
        have hq_C1' : (1 - 3 * q.re) ^ 2 + 9 * q.im ^ 2 ≤ 6 * q.im := by
          have hc1 := mem_C1_iff.mp hq
          have hq_hi := (C1_chamber_bounds hq).2.2.2.1; nlinarith
        have hden_pos : 0 < (1 - 3 * q.re) ^ 2 + 9 * q.im ^ 2 := by positivity [q.im_pos]
        have him_eq : (gL2b • q).im = 3 * q.im / ((1 - 3 * q.re) ^ 2 + 9 * q.im ^ 2) := by
          rw [← UpperHalfPlane.coe_im, coe_gL2b, one_div, Complex.inv_im]
          simp [Complex.normSq_apply]; ring
        rw [him_eq, le_div_iff₀ hden_pos]; linarith
      exact geodesic_convex_im_ge hp2_im hq_im hd'
    exact Omega1_covers_half_plane (W_L_mem_sigma hz_sig) hw_im
  · push Not at hre
    have h13 : 1 / 3 ≤ ‖(z : ℂ) - 1 / 3‖ := norm_sub_13_ge (geodesic_convex_normSq_ge
      (mkSqrt3_sq_ge (by norm_num)) (C1_chamber_bounds hq).2.2.2.2.2.1 hd)
    have hWL : W_L z = gL1b • z := W_L_eq_gL1b hz0 hre.le h13
    have hq1 : gL1b • q ∈ C1 := by
      rw [C1, Metric.mem_closedBall, ← gL1b_omega1, (isometry_gl2_smul gL1b).dist_eq]; exact hq
    have hd' : dist p0 (W_L z) + dist (W_L z) (gL1b • q) = dist p0 (gL1b • q) := by
      rw [hWL, ← gL1b_p2]; simpa [(isometry_gl2_smul gL1b).dist_eq] using hd
    exact cone_p0_C1_subset_Omega1 (W_L_mem_sigma hz_sig) hq1 hd'

private lemma W_L_P4_C2 {z : UpperHalfPlane} (hz_sig : z ∈ Sigma)
    (hz : z ∈ geodesicCone p4 omega2 circleRadius) : W_L z ∈ Omega1 := by
  obtain ⟨q, hq, hd⟩ := mem_geodesicCone_iff.mp hz
  have hre : 1 / 6 ≤ z.re :=
    geodesic_convex_re_ge (by simp; norm_num) (C2_chamber_bounds hq).1 hd
  have h13 : ‖(z : ℂ) - 1 / 3‖ ≤ 1 / 3 := norm_sub_13_le (geodesic_convex_normSq_le
    (mkSqrt3_sq_le (by norm_num)) (C2_chamber_bounds hq).2.2.2.2.1 hd)
  by_cases h0 : ‖(z : ℂ)‖ ≤ 1 / 3
  · have hWL : W_L z = gL3b • z := W_L_eq_gL3b h0 h13 hre
    have him_eq : (gL3b • z).im = 3 * z.im := by rw [← UpperHalfPlane.coe_im, coe_gL3b]; simp
    have hz_im : 1 / 6 ≤ z.im := by
      refine geodesic_convex_im_ge ?_ (C2_chamber_bounds hq).2.1 hd
      rw [mkSqrt3_im]; linarith [thirteen_ninths_lt_sqrt3]
    exact Omega1_covers_half_plane (W_L_mem_sigma hz_sig) (by rw [hWL, him_eq]; linarith)
  · push Not at h0
    have hWL : W_L z = gL1a • z := W_L_eq_gL1a h0.le hre h13
    have hq1 : gL1a • q ∈ C1 := by
      rw [C1, Metric.mem_closedBall, ← gL1a_omega2, (isometry_gl2_smul gL1a).dist_eq]; exact hq
    have hd' : dist p0 (W_L z) + dist (W_L z) (gL1a • q) = dist p0 (gL1a • q) := by
      rw [hWL, ← gL1a_p4]; simpa [(isometry_gl2_smul gL1a).dist_eq] using hd
    exact cone_p0_C1_subset_Omega1 (W_L_mem_sigma hz_sig) hq1 hd'

/-! ### Forward invariance of `Ω₁` under `W_L`, `W_M`, `W_R` and along orbits -/

private lemma step_L_C1 {x y x' y' : ℝ} {hy : 0 < y} {hy' : 0 < y'}
    (hp : (mkSqrt3 x' y' hy', omega1) ∈ activeConePairs)
    (h0 : 1 / 9 ≤ x ^ 2 + 3 * y ^ 2) (hx : 1 / 6 ≤ x) (h13 : 1 / 9 ≤ (x - 1 / 3) ^ 2 + 3 * y ^ 2)
    (hre : 0 * x + 1 - x' * (3 * x + 0) - 3 * 3 * y * y' = 0)
    (him : -0 * y + x' * 3 * y - y' * (3 * x + 0) = 0)
    {z : UpperHalfPlane} (hs : z ∈ Sigma)
    (hz : z ∈ geodesicCone (mkSqrt3 x y hy) omega1 circleRadius) : W_L z ∈ Omega1 := by
  obtain ⟨q, hq, hd⟩ := mem_geodesicCone_iff.mp hz
  refine geodesicCone_subset_Omega1 hp (W_L_mem_sigma hs) ?_
  refine geodesicCone_map_isometry hq hd (fun u hu => ?_)
    (smul_mkSqrt3_neg (by norm_num) hre him) gL1b_omega1
  have hqB := C1_chamber_bounds hq
  have h0u := geodesic_convex_normSq_ge (a := 0) (by simpa using mkSqrt3_sq0_ge (hy := hy) h0)
    (by simpa using hqB.2.2.2.2.1) hu
  exact W_L_eq_gL1b (norm_zero_ge_of_sq (by simpa using h0u))
    (geodesic_convex_re_ge (by simpa using hx) hqB.1 hu)
    (norm_sub_13_ge (geodesic_convex_normSq_ge (mkSqrt3_sq_ge h13) hqB.2.2.2.2.2.1 hu))

private lemma step_L_C2 {x y x' y' : ℝ} {hy : 0 < y} {hy' : 0 < y'}
    (hp : (mkSqrt3 x' y' hy', omega1) ∈ activeConePairs)
    (h0 : 1 / 9 ≤ x ^ 2 + 3 * y ^ 2) (hx : 1 / 6 ≤ x) (h13 : (x - 1 / 3) ^ 2 + 3 * y ^ 2 ≤ 1 / 9)
    (hre : 3 * x + (-1) - x' * (3 * x + 0) + 3 * 3 * y * y' = 0)
    (him : 3 * y - x' * 3 * y - y' * (3 * x + 0) = 0)
    {z : UpperHalfPlane} (hs : z ∈ Sigma)
    (hz : z ∈ geodesicCone (mkSqrt3 x y hy) omega2 circleRadius) : W_L z ∈ Omega1 := by
  obtain ⟨q, hq, hd⟩ := mem_geodesicCone_iff.mp hz
  refine geodesicCone_subset_Omega1 hp (W_L_mem_sigma hs) ?_
  refine geodesicCone_map_isometry hq hd (fun u hu => ?_)
    (smul_mkSqrt3_pos (by norm_num) hre him) gL1a_omega2
  have hqB := C2_chamber_bounds hq
  have h0u := geodesic_convex_normSq_ge (a := 0) (by simpa using mkSqrt3_sq0_ge (hy := hy) h0)
    (by simpa using hqB.2.2.2.1) hu
  exact W_L_eq_gL1a (norm_zero_ge_of_sq (by simpa using h0u))
    (geodesic_convex_re_ge (by simpa using hx) hqB.1 hu)
    (norm_sub_13_le (geodesic_convex_normSq_le (mkSqrt3_sq_le h13) hqB.2.2.2.2.1 hu))

private lemma step_L_C3 {x y x' y' : ℝ} {hy : 0 < y} {hy' : 0 < y'}
    (hp : (mkSqrt3 x' y' hy', omega2) ∈ activeConePairs)
    (h0 : 1 / 9 ≤ x ^ 2 + 3 * y ^ 2) (hx : 1 / 6 ≤ x) (h13 : (x - 1 / 3) ^ 2 + 3 * y ^ 2 ≤ 1 / 9)
    (hre : 3 * x + (-1) - x' * (3 * x + 0) + 3 * 3 * y * y' = 0)
    (him : 3 * y - x' * 3 * y - y' * (3 * x + 0) = 0)
    {z : UpperHalfPlane} (hs : z ∈ Sigma)
    (hz : z ∈ geodesicCone (mkSqrt3 x y hy) omega3 circleRadius) : W_L z ∈ Omega1 := by
  obtain ⟨q, hq, hd⟩ := mem_geodesicCone_iff.mp hz
  refine geodesicCone_subset_Omega1 hp (W_L_mem_sigma hs) ?_
  refine geodesicCone_map_isometry hq hd (fun u hu => ?_)
    (smul_mkSqrt3_pos (by norm_num) hre him) gL1a_omega3
  have hqB := C3_chamber_bounds hq
  have h0u := geodesic_convex_normSq_ge (a := 0) (by simpa using mkSqrt3_sq0_ge (hy := hy) h0)
    (by simpa using hqB.2.2.1) hu
  exact W_L_eq_gL1a (norm_zero_ge_of_sq (by simpa using h0u))
    (geodesic_convex_re_ge (by simpa using hx) hqB.1 hu)
    (norm_sub_13_le (geodesic_convex_normSq_le (mkSqrt3_sq_le h13) hqB.2.2.2.1 hu))

private lemma step_M_C1 {x y x' y' : ℝ} {hy : 0 < y} {hy' : 0 < y'}
    (h13 : 1 / 9 ≤ (x - 1 / 3) ^ 2 + 3 * y ^ 2)
    (hre : 0 * x + 1 - x' * (-3 * x + 2) + 3 * (-3) * y * y' = 0)
    (him : 0 * y - x' * (-3) * y - y' * (-3 * x + 2) = 0) {z : UpperHalfPlane}
    (hz : z ∈ geodesicCone (mkSqrt3 x y hy) omega1 circleRadius) :
    W_M z ∈ geodesicCone (mkSqrt3 x' y' hy') omega1 circleRadius := by
  obtain ⟨q, hq, hd⟩ := mem_geodesicCone_iff.mp hz
  exact geodesicCone_map_isometry hq hd (fun u hu => W_M_eq_gM1 (norm_sub_13_ge
    (geodesic_convex_normSq_ge (mkSqrt3_sq_ge h13) (C1_chamber_bounds hq).2.2.2.2.2.1 hu)))
    (smul_mkSqrt3_pos (by norm_num) hre him) gM1_omega1

private lemma step_M_C2 {x y x' y' : ℝ} {hy : 0 < y} {hy' : 0 < y'}
    (h13 : (x - 1 / 3) ^ 2 + 3 * y ^ 2 ≤ 1 / 9) (h23 : 1 / 9 ≤ (x - 2 / 3) ^ 2 + 3 * y ^ 2)
    (hre : 3 * x + (-1) - x' * (3 * x + (-2)) - 3 * 3 * y * y' = 0)
    (him : -3 * y + x' * 3 * y - y' * (3 * x + (-2)) = 0) {z : UpperHalfPlane}
    (hz : z ∈ geodesicCone (mkSqrt3 x y hy) omega2 circleRadius) :
    W_M z ∈ geodesicCone (mkSqrt3 x' y' hy') omega1 circleRadius := by
  obtain ⟨q, hq, hd⟩ := mem_geodesicCone_iff.mp hz
  refine geodesicCone_map_isometry hq hd (fun u hu => W_M_eq_gM2
    (norm_sub_13_le (geodesic_convex_normSq_le (mkSqrt3_sq_le h13)
      (C2_chamber_bounds hq).2.2.2.2.1 hu))
    (norm_sub_23_ge (geodesic_convex_normSq_ge (mkSqrt3_sq_ge h23)
      (C2_chamber_bounds hq).2.2.2.2.2 hu))) (smul_mkSqrt3_neg (by norm_num) hre him) gM2_omega2

private lemma step_M_C3 {x y x' y' : ℝ} {hy : 0 < y} {hy' : 0 < y'}
    (hx : x ≤ 1 / 2) (h23 : (x - 2 / 3) ^ 2 + 3 * y ^ 2 ≤ 1 / 9)
    (hre : 3 * x + (-1) - x' * (0 * x + 1) + 3 * 0 * y * y' = 0)
    (him : 3 * y - x' * 0 * y - y' * (0 * x + 1) = 0) {z : UpperHalfPlane}
    (hz : z ∈ geodesicCone (mkSqrt3 x y hy) omega3 circleRadius) :
    W_M z ∈ geodesicCone (mkSqrt3 x' y' hy') omega1 circleRadius := by
  obtain ⟨q, hq, hd⟩ := mem_geodesicCone_iff.mp hz
  refine geodesicCone_map_isometry hq hd (fun u hu => W_M_eq_gM3
    (geodesic_convex_re_le (by simpa using hx) (C3_chamber_bounds hq).2.1 hu)
    (norm_sub_23_le (geodesic_convex_normSq_le (mkSqrt3_sq_le h23)
      (C3_chamber_bounds hq).2.2.2.2 hu))) (smul_mkSqrt3_pos (by norm_num) hre him) gM3_omega3

private lemma step_R_C1 {x y x' y' : ℝ} {hy : 0 < y} {hy' : 0 < y'}
    (hp : (mkSqrt3 x' y' hy', omega2) ∈ activeConePairs)
    (h23 : 1 / 9 ≤ (x - 2 / 3) ^ 2 + 3 * y ^ 2)
    (hre : 0 * x + 1 - x' * (-3 * x + 3) + 3 * (-3) * y * y' = 0)
    (him : 0 * y - x' * (-3) * y - y' * (-3 * x + 3) = 0)
    {z : UpperHalfPlane} (hs : z ∈ Sigma)
    (hz : z ∈ geodesicCone (mkSqrt3 x y hy) omega1 circleRadius) : W_R z ∈ Omega1 := by
  obtain ⟨q, hq, hd⟩ := mem_geodesicCone_iff.mp hz
  exact geodesicCone_subset_Omega1 hp (W_R_mem_sigma hs) (geodesicCone_map_isometry hq hd
    (fun u hu => W_R_eq_gR2 (norm_sub_23_ge (geodesic_convex_normSq_ge
      (mkSqrt3_sq_ge h23) (C1_chamber_bounds hq).2.2.2.2.2.2 hu)))
    (smul_mkSqrt3_pos (by norm_num) hre him) gR2_omega1)

private lemma step_R_C2 {x y x' y' : ℝ} {hy : 0 < y} {hy' : 0 < y'}
    (hp : (mkSqrt3 x' y' hy', omega3) ∈ activeConePairs)
    (h23 : 1 / 9 ≤ (x - 2 / 3) ^ 2 + 3 * y ^ 2)
    (hre : 0 * x + 1 - x' * (-3 * x + 3) + 3 * (-3) * y * y' = 0)
    (him : 0 * y - x' * (-3) * y - y' * (-3 * x + 3) = 0)
    {z : UpperHalfPlane} (hs : z ∈ Sigma)
    (hz : z ∈ geodesicCone (mkSqrt3 x y hy) omega2 circleRadius) : W_R z ∈ Omega1 := by
  obtain ⟨q, hq, hd⟩ := mem_geodesicCone_iff.mp hz
  exact geodesicCone_subset_Omega1 hp (W_R_mem_sigma hs) (geodesicCone_map_isometry hq hd
    (fun u hu => W_R_eq_gR2 (norm_sub_23_ge (geodesic_convex_normSq_ge
      (mkSqrt3_sq_ge h23) (C2_chamber_bounds hq).2.2.2.2.2 hu)))
    (smul_mkSqrt3_pos (by norm_num) hre him) gR2_omega2)

private lemma step_R_C3 {x y x' y' : ℝ} {hy : 0 < y} {hy' : 0 < y'}
    (hp : (mkSqrt3 x' y' hy', omega3) ∈ activeConePairs)
    (h23 : (x - 2 / 3) ^ 2 + 3 * y ^ 2 ≤ 1 / 9)
    (hre : 3 * x + (-2) - x' * (3 * x + (-3)) - 3 * 3 * y * y' = 0)
    (him : -3 * y + x' * 3 * y - y' * (3 * x + (-3)) = 0)
    {z : UpperHalfPlane} (hs : z ∈ Sigma)
    (hz : z ∈ geodesicCone (mkSqrt3 x y hy) omega3 circleRadius) : W_R z ∈ Omega1 := by
  obtain ⟨q, hq, hd⟩ := mem_geodesicCone_iff.mp hz
  exact geodesicCone_subset_Omega1 hp (W_R_mem_sigma hs) (geodesicCone_map_isometry hq hd
    (fun u hu => W_R_eq_gR1 (norm_sub_23_le (geodesic_convex_normSq_le
      (mkSqrt3_sq_le h23) (C3_chamber_bounds hq).2.2.2.2 hu)))
    (smul_mkSqrt3_neg (by norm_num) hre him) gR1_omega3)

private lemma mem_Omega1_of_cones {f : UpperHalfPlane → UpperHalfPlane}
    (hf_cu : ∀ {z}, z ∈ Sigma → z ∈ CUnion → f z ∈ CUnion)
    (h01 : ∀ {z}, z ∈ Sigma → z ∈ geodesicCone p1 omega1 circleRadius → f z ∈ Omega1)
    (h02 : ∀ {z}, z ∈ Sigma → z ∈ geodesicCone p2 omega1 circleRadius → f z ∈ Omega1)
    (h03 : ∀ {z}, z ∈ Sigma → z ∈ geodesicCone p3 omega1 circleRadius → f z ∈ Omega1)
    (h04 : ∀ {z}, z ∈ Sigma → z ∈ geodesicCone p3 omega2 circleRadius → f z ∈ Omega1)
    (h05 : ∀ {z}, z ∈ Sigma → z ∈ geodesicCone p4 omega2 circleRadius → f z ∈ Omega1)
    (h06 : ∀ {z}, z ∈ Sigma → z ∈ geodesicCone p5 omega2 circleRadius → f z ∈ Omega1)
    (h07 : ∀ {z}, z ∈ Sigma → z ∈ geodesicCone p6 omega2 circleRadius → f z ∈ Omega1)
    (h08 : ∀ {z}, z ∈ Sigma → z ∈ geodesicCone p6 omega3 circleRadius → f z ∈ Omega1)
    (h09 : ∀ {z}, z ∈ Sigma → z ∈ geodesicCone p7 omega3 circleRadius → f z ∈ Omega1)
    (h10 : ∀ {z}, z ∈ Sigma → z ∈ geodesicCone p8 omega3 circleRadius → f z ∈ Omega1)
    (h11 : ∀ {z}, z ∈ Sigma → z ∈ geodesicCone p9 omega3 circleRadius → f z ∈ Omega1)
    (h12 : ∀ {z}, z ∈ Sigma → z ∈ geodesicCone p10 omega1 circleRadius → f z ∈ Omega1)
    (h13 : ∀ {z}, z ∈ Sigma → z ∈ geodesicCone p10 omega2 circleRadius → f z ∈ Omega1)
    (h14 : ∀ {z}, z ∈ Sigma → z ∈ geodesicCone p10 omega3 circleRadius → f z ∈ Omega1)
    {z : UpperHalfPlane} (hz : z ∈ Omega1) : f z ∈ Omega1 := by
  rw [mem_Omega1_iff] at hz
  rcases hz with ⟨hz_sig, hz_cu | ⟨p, ω, hpair, hcone⟩⟩
  · exact CUnion_subset_Omega1 (hf_cu hz_sig hz_cu)
  · rw [mem_acp_iff] at hpair
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h01 hz_sig hcone
    · exact h02 hz_sig hcone
    · exact h03 hz_sig hcone
    · exact h04 hz_sig hcone
    · exact h05 hz_sig hcone
    · exact h06 hz_sig hcone
    · exact h07 hz_sig hcone
    · exact h08 hz_sig hcone
    · exact h09 hz_sig hcone
    · exact h10 hz_sig hcone
    · exact h11 hz_sig hcone
    · exact h12 hz_sig hcone
    · exact h13 hz_sig hcone
    · exact h14 hz_sig hcone

/-- `Ω₁` is forward invariant under `W_L`. -/
theorem W_L_mem_Omega1_of_mem {z : UpperHalfPlane} (hz : z ∈ Omega1) : W_L z ∈ Omega1 :=
  mem_Omega1_of_cones (fun h hc => W_L_mem_CUnion h hc)
    (step_L_C1 pair_03_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    W_L_P2_C1
    (step_L_C1 pair_01_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (step_L_C2 pair_01_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    W_L_P4_C2
    (step_L_C2 pair_02_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (step_L_C2 pair_03_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (step_L_C3 pair_04_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (step_L_C3 pair_05_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (step_L_C3 pair_06_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (step_L_C3 pair_07_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (step_L_C1 pair_12_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (step_L_C2 pair_12_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (step_L_C3 pair_13_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    hz

private lemma wm_pair {p z : UpperHalfPlane} (hp : (p, omega1) ∈ activeConePairs)
    (hs : z ∈ Sigma) (hc : W_M z ∈ geodesicCone p omega1 circleRadius) : W_M z ∈ Omega1 :=
  geodesicCone_subset_Omega1 hp (W_M_mem_sigma hs) hc

private lemma wm_q0 {z : UpperHalfPlane} (hs : z ∈ Sigma)
    (hc : W_M z ∈ geodesicCone q0 omega1 circleRadius) : W_M z ∈ Omega1 :=
  cone_q0_C1_subset_Omega1 (W_M_mem_sigma hs) hc

/-- `Ω₁` is forward invariant under `W_M`. -/
theorem W_M_mem_Omega1_of_mem {z : UpperHalfPlane} (hz : z ∈ Omega1) : W_M z ∈ Omega1 :=
  mem_Omega1_of_cones (fun h hc => W_M_mem_CUnion h hc)
    (fun h hc => wm_pair pair_02_mem h (step_M_C1 (by norm_num) (by norm_num) (by norm_num) hc))
    (fun h hc => wm_q0 h (step_M_C1 (by norm_num) (by norm_num) (by norm_num) hc))
    (fun h hc => wm_pair pair_12_mem h (step_M_C1 (by norm_num) (by norm_num) (by norm_num) hc))
    (fun h hc => wm_pair pair_12_mem h
      (step_M_C2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc))
    (fun h hc => wm_q0 h (step_M_C2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc))
    (fun h hc => wm_pair pair_03_mem h
      (step_M_C2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc))
    (fun h hc => wm_pair pair_02_mem h
      (step_M_C2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc))
    (fun h hc => wm_pair pair_02_mem h
      (step_M_C3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc))
    (fun h hc => wm_pair pair_03_mem h
      (step_M_C3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc))
    (fun h hc => wm_q0 h (step_M_C3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc))
    (fun h hc => wm_pair pair_12_mem h
      (step_M_C3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc))
    (fun h hc => wm_pair pair_01_mem h (step_M_C1 (by norm_num) (by norm_num) (by norm_num) hc))
    (fun h hc => wm_pair pair_01_mem h
      (step_M_C2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc))
    (fun h hc => wm_pair pair_01_mem h
      (step_M_C3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc)) hz

/-- `Ω₁` is forward invariant under `W_R`. -/
theorem W_R_mem_Omega1_of_mem {z : UpperHalfPlane} (hz : z ∈ Omega1) : W_R z ∈ Omega1 :=
  mem_Omega1_of_cones (fun h hc => W_R_mem_CUnion h hc)
    (step_R_C1 pair_04_mem (by norm_num) (by norm_num) (by norm_num))
    (step_R_C1 pair_06_mem (by norm_num) (by norm_num) (by norm_num))
    (step_R_C1 pair_07_mem (by norm_num) (by norm_num) (by norm_num))
    (step_R_C2 pair_08_mem (by norm_num) (by norm_num) (by norm_num))
    (step_R_C2 pair_09_mem (by norm_num) (by norm_num) (by norm_num))
    (step_R_C2 pair_10_mem (by norm_num) (by norm_num) (by norm_num))
    (step_R_C2 pair_11_mem (by norm_num) (by norm_num) (by norm_num))
    (step_R_C3 pair_11_mem (by norm_num) (by norm_num) (by norm_num))
    (step_R_C3 pair_10_mem (by norm_num) (by norm_num) (by norm_num))
    (step_R_C3 pair_09_mem (by norm_num) (by norm_num) (by norm_num))
    (step_R_C3 pair_08_mem (by norm_num) (by norm_num) (by norm_num))
    (step_R_C1 pair_13_mem (by norm_num) (by norm_num) (by norm_num))
    (step_R_C2 pair_14_mem (by norm_num) (by norm_num) (by norm_num))
    (step_R_C3 pair_14_mem (by norm_num) (by norm_num) (by norm_num)) hz

/-- Forward invariance of `Ω₁` under arbitrary LE3 orbits: `z ∈ Ω₁ → orbit z ⊆ Ω₁`. -/
theorem orbit_subset_Omega1 {z : UpperHalfPlane} (hz : z ∈ Omega1) : orbit z ⊆ Omega1 := by
  intro w hw
  induction hw with
  | refl => exact hz
  | tail _ hstep ih =>
    rcases hstep with rfl | rfl | rfl
    · exact W_L_mem_Omega1_of_mem ih
    · exact W_M_mem_Omega1_of_mem ih
    · exact W_R_mem_Omega1_of_mem ih

/-! ### Theorem 4 (`thm:Omega1`) and Introduction angle-bound corollaries -/

private lemma arccos_neg_five_nonneg : 0 ≤ Real.arccos (-5 / (2 * Real.sqrt 7)) := by
  rw [← gamma_zGammaPrime]
  exact (alpha_pos _).le.trans ((alpha_le_beta_of_mem_sigma zGammaPrime_mem_sigma).trans
    (beta_le_gamma_of_mem_sigma zGammaPrime_mem_sigma))

/-- Theorem 4 (`\label{thm:Omega1}`, `Manuscript.tex:288–302`): for any `z ∈ Ω₁` and any
triangle `z' ∈ orbit z`, `γ z' ≤ γ z * (arccos (-5 / (2√7)) / (π / 3))`. -/
theorem theorem4_Omega1 {z z' : UpperHalfPlane} (hz : z ∈ Omega1) (hz' : z' ∈ orbit z) :
    gamma z' ≤ gamma z * (Real.arccos (-5 / (2 * Real.sqrt 7)) / (Real.pi / 3)) := by
  have h_upper := gamma_le_arccos_of_mem_Omega1 (orbit_subset_Omega1 hz hz')
  have h_lower := pi_div_three_le_gamma_of_mem_sigma (mem_Omega1_iff.mp hz).1
  have h_pi3 : (0 : ℝ) < Real.pi / 3 := by positivity
  calc gamma z'
      ≤ Real.arccos (-5 / (2 * Real.sqrt 7)) := h_upper
    _ = (Real.pi / 3) * (Real.arccos (-5 / (2 * Real.sqrt 7)) / (Real.pi / 3)) := by field_simp
    _ ≤ gamma z * (Real.arccos (-5 / (2 * Real.sqrt 7)) / (Real.pi / 3)) :=
          mul_le_mul_of_nonneg_right h_lower (div_nonneg arccos_neg_five_nonneg h_pi3.le)

private lemma cos_alpha_eq (z : UpperHalfPlane) :
    Real.cos (alpha z) = (1 - z.re) / ‖(z : ℂ) - 1‖ := by
  rw [alpha_def]
  have hlaw :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      (0 : ℂ) 1 (z : ℂ)
  simp only [dist_zero_left, norm_one, Complex.dist_eq] at hlaw
  rw [eq_div_iff (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (coe_ne_one z)))]
  have hsq1 := coe_norm_sub_one_sq z; have hsq0 := coe_norm_sq z; linarith

private lemma cos_beta_eq (z : UpperHalfPlane) :
    Real.cos (beta z) = z.re / ‖(z : ℂ)‖ := by
  rw [beta_def]
  have hlaw :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      (1 : ℂ) 0 (z : ℂ)
  simp only [dist_zero_right, norm_one, Complex.dist_eq, norm_sub_rev] at hlaw
  rw [eq_div_iff (norm_ne_zero_iff.mpr (coe_ne_zero z))]
  have hsq1 := coe_norm_sub_one_sq z; have hsq0 := coe_norm_sq z; linarith

private lemma zEq_of_angles {z : UpperHalfPlane} (hz : z ∈ Sigma)
    (hα : alpha z = Real.pi / 3) (hβ : beta z = Real.pi / 3) : z = zEq := by
  have hcα : Real.cos (alpha z) = 1 / 2 := by rw [hα, Real.cos_pi_div_three]
  have hcβ : Real.cos (beta z) = 1 / 2 := by rw [hβ, Real.cos_pi_div_three]
  rw [cos_alpha_eq, div_eq_iff (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (coe_ne_one z)))] at hcα
  rw [cos_beta_eq, div_eq_iff (norm_ne_zero_iff.mpr (coe_ne_zero z))] at hcβ
  have hsq1 : (z.re - 1) ^ 2 + z.im ^ 2 = 4 * (1 - z.re) ^ 2 := by
    rw [← coe_norm_sub_one_sq, show ‖(z : ℂ) - 1‖ = 2 * (1 - z.re) by linarith]; ring
  have hsq0 : z.re ^ 2 + z.im ^ 2 = 4 * z.re ^ 2 := by
    rw [← coe_norm_sq, show ‖(z : ℂ)‖ = 2 * z.re by linarith]; ring
  have hre : z.re = 1 / 2 := by have := hz.1; nlinarith [re_nonneg_of_mem_sigma hz]
  have him : z.im = Real.sqrt 3 / 2 := by
    have hsq : z.im ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; nlinarith
    nlinarith [z.im_pos, Real.sqrt_nonneg 3]
  apply UpperHalfPlane.ext; apply Complex.ext
  · change z.re = zEq.re; rw [zEq_re, hre]
  · change z.im = zEq.im; rw [zEq_im, him]

private lemma zRight_of_angles {z : UpperHalfPlane} (hz : z ∈ Sigma)
    (hα : alpha z = Real.pi / 4) (hβ : beta z = Real.pi / 4) : z = zRight := by
  have hcα : Real.cos (alpha z) = Real.sqrt 2 / 2 := by rw [hα, Real.cos_pi_div_four]
  have hcβ : Real.cos (beta z) = Real.sqrt 2 / 2 := by rw [hβ, Real.cos_pi_div_four]
  rw [cos_alpha_eq, div_eq_iff (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (coe_ne_one z)))] at hcα
  rw [cos_beta_eq, div_eq_iff (norm_ne_zero_iff.mpr (coe_ne_zero z))] at hcβ
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq1 : (z.re - 1) ^ 2 + z.im ^ 2 = 2 * (1 - z.re) ^ 2 := by
    have hpow := congrArg (· ^ 2) hcα
    rw [mul_pow, div_pow, hs2, coe_norm_sub_one_sq] at hpow; nlinarith
  have hsq0 : z.re ^ 2 + z.im ^ 2 = 2 * z.re ^ 2 := by
    have hpow := congrArg (· ^ 2) hcβ
    rw [mul_pow, div_pow, hs2, coe_norm_sq] at hpow; nlinarith
  have hre : z.re = 1 / 2 := by have := hz.1; nlinarith [re_nonneg_of_mem_sigma hz]
  have him : z.im = 1 / 2 := by
    have hsq : z.im ^ 2 = (1 / 2 : ℝ) ^ 2 := by nlinarith
    nlinarith [z.im_pos]
  apply UpperHalfPlane.ext; apply Complex.ext
  · change z.re = zRight.re; rw [zRight_re, hre]
  · change z.im = zRight.im; rw [zRight_im, him]

private lemma omega1_orbit_angle_bounds_aux {z w : UpperHalfPlane}
    (hz : z ∈ Omega1) (hw : w ∈ orbit z) :
    (Real.arctan (Real.sqrt 3 / 11) ≤ alpha w ∧
        alpha w ≤ Real.arccos (-5 / (2 * Real.sqrt 7))) ∧
      (Real.arctan (Real.sqrt 3 / 11) ≤ beta w ∧
        beta w ≤ Real.arccos (-5 / (2 * Real.sqrt 7))) ∧
      (Real.arctan (Real.sqrt 3 / 11) ≤ gamma w ∧
        gamma w ≤ Real.arccos (-5 / (2 * Real.sqrt 7))) := by
  have hw_om := orbit_subset_Omega1 hz hw
  have hlo := alpha_ge_arctan_of_mem_Omega1 hw_om
  have hhi := gamma_le_arccos_of_mem_Omega1 hw_om
  have hab := alpha_le_beta_of_mem_sigma (mem_Omega1_iff.mp hw_om).1
  have hbc := beta_le_gamma_of_mem_sigma (mem_Omega1_iff.mp hw_om).1
  exact ⟨⟨hlo, hab.trans (hbc.trans hhi)⟩, ⟨hlo.trans hab, hbc.trans hhi⟩,
    ⟨hlo.trans (hab.trans hbc), hhi⟩⟩

/-- Introduction equilateral angle bounds (`Manuscript.tex:85–88`) for any normalized triangle
`z ∈ Σ` with `α = β = γ = π / 3`. -/
theorem equilateral_orbit_angle_bounds {z w : UpperHalfPlane} (hz : z ∈ Sigma)
    (hang : alpha z = Real.pi / 3 ∧ beta z = Real.pi / 3 ∧ gamma z = Real.pi / 3)
    (hw : w ∈ orbit z) :
    z = zEq ∧
      (Real.arctan (Real.sqrt 3 / 11) ≤ alpha w ∧
        alpha w ≤ Real.arccos (-5 / (2 * Real.sqrt 7))) ∧
      (Real.arctan (Real.sqrt 3 / 11) ≤ beta w ∧
        beta w ≤ Real.arccos (-5 / (2 * Real.sqrt 7))) ∧
      (Real.arctan (Real.sqrt 3 / 11) ≤ gamma w ∧
        gamma w ≤ Real.arccos (-5 / (2 * Real.sqrt 7))) := by
  have hzeq := zEq_of_angles hz hang.1 hang.2.1; subst hzeq
  exact ⟨rfl, omega1_orbit_angle_bounds_aux zEq_mem_Omega1 hw⟩

/-- Specialized equilateral orbit angle bounds starting directly at `zEq`. -/
theorem zEq_orbit_angle_bounds {w : UpperHalfPlane} (hw : w ∈ orbit zEq) :
    (Real.arctan (Real.sqrt 3 / 11) ≤ alpha w ∧
        alpha w ≤ Real.arccos (-5 / (2 * Real.sqrt 7))) ∧
      (Real.arctan (Real.sqrt 3 / 11) ≤ beta w ∧
        beta w ≤ Real.arccos (-5 / (2 * Real.sqrt 7))) ∧
      (Real.arctan (Real.sqrt 3 / 11) ≤ gamma w ∧
        gamma w ≤ Real.arccos (-5 / (2 * Real.sqrt 7))) :=
  omega1_orbit_angle_bounds_aux zEq_mem_Omega1 hw

/-- Introduction right-isosceles angle bounds (`Manuscript.tex:88–92`) for any normalized
triangle `z ∈ Σ` with `α = β = π / 4` and `γ = π / 2`, giving both
`[arctan(√3/11), arccos(-5/(2√7))]` and `[(3/4) arctan(√3/11), (3/2) arccos(-5/(2√7))]`
for all three angles `α, β, γ`. -/
theorem right_isosceles_orbit_angle_bounds {z w : UpperHalfPlane} (hz : z ∈ Sigma)
    (hang : alpha z = Real.pi / 4 ∧ beta z = Real.pi / 4 ∧ gamma z = Real.pi / 2)
    (hw : w ∈ orbit z) :
    z = zRight ∧
      (Real.arctan (Real.sqrt 3 / 11) ≤ alpha w ∧
        alpha w ≤ Real.arccos (-5 / (2 * Real.sqrt 7))) ∧
      (Real.arctan (Real.sqrt 3 / 11) ≤ beta w ∧
        beta w ≤ Real.arccos (-5 / (2 * Real.sqrt 7))) ∧
      (Real.arctan (Real.sqrt 3 / 11) ≤ gamma w ∧
        gamma w ≤ Real.arccos (-5 / (2 * Real.sqrt 7))) ∧
      ((3 / 4) * Real.arctan (Real.sqrt 3 / 11) ≤ alpha w ∧
        alpha w ≤ (3 / 2) * Real.arccos (-5 / (2 * Real.sqrt 7))) ∧
      ((3 / 4) * Real.arctan (Real.sqrt 3 / 11) ≤ beta w ∧
        beta w ≤ (3 / 2) * Real.arccos (-5 / (2 * Real.sqrt 7))) ∧
      ((3 / 4) * Real.arctan (Real.sqrt 3 / 11) ≤ gamma w ∧
        gamma w ≤ (3 / 2) * Real.arccos (-5 / (2 * Real.sqrt 7))) := by
  have hzrt := zRight_of_angles hz hang.1 hang.2.1; subst hzrt
  obtain ⟨⟨hα1, hα2⟩, ⟨hβ1, hβ2⟩, ⟨hγ1, hγ2⟩⟩ :=
    omega1_orbit_angle_bounds_aux zRight_mem_Omega1 hw
  have h_arc_nn : 0 ≤ Real.arctan (Real.sqrt 3 / 11) := Real.arctan_nonneg.mpr (by positivity)
  have h_acos_nn := arccos_neg_five_nonneg
  exact ⟨rfl, ⟨hα1, hα2⟩, ⟨hβ1, hβ2⟩, ⟨hγ1, hγ2⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Specialized right-isosceles orbit angle bounds starting directly at `zRight`. -/
theorem zRight_orbit_angle_bounds {w : UpperHalfPlane} (hw : w ∈ orbit zRight) :
    (Real.arctan (Real.sqrt 3 / 11) ≤ alpha w ∧
        alpha w ≤ Real.arccos (-5 / (2 * Real.sqrt 7))) ∧
      (Real.arctan (Real.sqrt 3 / 11) ≤ beta w ∧
        beta w ≤ Real.arccos (-5 / (2 * Real.sqrt 7))) ∧
      (Real.arctan (Real.sqrt 3 / 11) ≤ gamma w ∧
        gamma w ≤ Real.arccos (-5 / (2 * Real.sqrt 7))) ∧
      ((3 / 4) * Real.arctan (Real.sqrt 3 / 11) ≤ alpha w ∧
        alpha w ≤ (3 / 2) * Real.arccos (-5 / (2 * Real.sqrt 7))) ∧
      ((3 / 4) * Real.arctan (Real.sqrt 3 / 11) ≤ beta w ∧
        beta w ≤ (3 / 2) * Real.arccos (-5 / (2 * Real.sqrt 7))) ∧
      ((3 / 4) * Real.arctan (Real.sqrt 3 / 11) ≤ gamma w ∧
        gamma w ≤ (3 / 2) * Real.arccos (-5 / (2 * Real.sqrt 7))) := by
  have hzrt_ang : alpha zRight = Real.pi / 4 ∧ beta zRight = Real.pi / 4 ∧
      gamma zRight = Real.pi / 2 := by
    have hα_pos := alpha_pos zRight
    have hβ_pos := lt_of_lt_of_le hα_pos (alpha_le_beta_of_mem_sigma zRight_mem_sigma)
    have hα_lt : alpha zRight < Real.pi := by
      linarith [alpha_add_beta_add_gamma zRight, hβ_pos, gamma_zRight]
    have hβ_lt : beta zRight < Real.pi := by
      linarith [alpha_add_beta_add_gamma zRight, hα_pos, gamma_zRight]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hca : Real.cos (alpha zRight) = Real.cos (Real.pi / 4) := by
      rw [cos_alpha_eq, Real.cos_pi_div_four, zRight_re]
      have hn : ‖(zRight : ℂ) - 1‖ = Real.sqrt 2 / 2 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), coe_norm_sub_one_sq, div_pow, hs2]
        simp [zRight]; norm_num
      rw [hn]; field_simp; linarith
    have hcb : Real.cos (beta zRight) = Real.cos (Real.pi / 4) := by
      rw [cos_beta_eq, Real.cos_pi_div_four, zRight_re]
      have hn : ‖(zRight : ℂ)‖ = Real.sqrt 2 / 2 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), coe_norm_sq, div_pow, hs2]
        simp [zRight]; norm_num
      rw [hn]; field_simp; linarith
    refine ⟨?_, ?_, gamma_zRight⟩
    · exact Real.injOn_cos ⟨hα_pos.le, hα_lt.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hca
    · exact Real.injOn_cos ⟨hβ_pos.le, hβ_lt.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hcb
  exact (right_isosceles_orbit_angle_bounds zRight_mem_sigma hzrt_ang hw).2

end Papers.arxiv_2505_03749
