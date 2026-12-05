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

public import «Papers».arxiv_2505_03749.RegionOmegaOne

/-!
# Geodesic Convexity and Coverage of `{ z ∈ Σ | 1 / 2 ≤ z.im }` by `Ω₁`

Proves vertical-line and circular-arc geodesic collinearity lemmas, proves that `Ω₁` covers
`{ z ∈ Σ | 3 / 5 < z.im }`, establishes geodesic convexity of hyperbolic closed balls and
coordinate/norm-square halfspaces, and proves that `Ω₁` covers `{ z ∈ Σ | 1 / 2 ≤ z.im }`.
-/

public section

open scoped UpperHalfPlane EuclideanGeometry MatrixGroups ComplexConjugate

namespace Papers.arxiv_2505_03749

/-! ### Geodesic collinearity helpers on vertical lines and circular arcs -/

private lemma dist_vertical_line (x a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    dist (UpperHalfPlane.mk ⟨x, a⟩ ha) (UpperHalfPlane.mk ⟨x, b⟩ hb) =
      |Real.log a - Real.log b| := by
  have h := (UpperHalfPlane.isometry_vertical_line x).dist_eq (Real.log a) (Real.log b)
  rw [Real.dist_eq] at h
  have h1 : (⟨⟨x, Real.exp (Real.log a)⟩, Real.exp_pos _⟩ : UpperHalfPlane) =
      UpperHalfPlane.mk ⟨x, a⟩ ha := by
    apply UpperHalfPlane.ext; apply Complex.ext
    · rfl
    · change Real.exp (Real.log a) = a; exact Real.exp_log ha
  have h2 : (⟨⟨x, Real.exp (Real.log b)⟩, Real.exp_pos _⟩ : UpperHalfPlane) =
      UpperHalfPlane.mk ⟨x, b⟩ hb := by
    apply UpperHalfPlane.ext; apply Complex.ext
    · rfl
    · change Real.exp (Real.log b) = b; exact Real.exp_log hb
  simpa only [h1, h2] using h

lemma dist_add_of_re_eq_of_le {p z q : UpperHalfPlane}
    (hpz : p.re = z.re) (hzq : z.re = q.re)
    (h1 : q.im ≤ z.im) (h2 : z.im ≤ p.im) :
    dist p z + dist z q = dist p q := by
  have hp_eq : p = UpperHalfPlane.mk ⟨p.re, p.im⟩ p.im_pos := by
    apply UpperHalfPlane.ext; apply Complex.ext <;> rfl
  have hz_eq : z = UpperHalfPlane.mk ⟨p.re, z.im⟩ z.im_pos := by
    apply UpperHalfPlane.ext; apply Complex.ext
    · change z.re = p.re; exact hpz.symm
    · rfl
  have hq_eq : q = UpperHalfPlane.mk ⟨p.re, q.im⟩ q.im_pos := by
    apply UpperHalfPlane.ext; apply Complex.ext
    · change q.re = p.re; exact (hpz.trans hzq).symm
    · rfl
  rw [hp_eq, hz_eq, hq_eq,
    dist_vertical_line p.re p.im z.im p.im_pos z.im_pos,
    dist_vertical_line p.re z.im q.im z.im_pos q.im_pos,
    dist_vertical_line p.re p.im q.im p.im_pos q.im_pos]
  have hl1 : Real.log q.im ≤ Real.log z.im := Real.log_le_log q.im_pos h1
  have hl2 : Real.log z.im ≤ Real.log p.im := Real.log_le_log z.im_pos h2
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

lemma dist_add_of_circle_of_re_le {p z q : UpperHalfPlane} (xc rSq R : ℝ)
    (hp_circ : (p.re - xc) ^ 2 + p.im ^ 2 = rSq)
    (hz_circ : (z.re - xc) ^ 2 + z.im ^ 2 = rSq)
    (hq_circ : (q.re - xc) ^ 2 + q.im ^ 2 = rSq)
    (hR : 0 < R) (hR2 : R ^ 2 = rSq)
    (h1 : q.re ≤ z.re) (h2 : z.re ≤ p.re) :
    dist p z + dist z q = dist p q := by
  obtain ⟨g0, hg0_det, hgp_re, hgq_re, hre_formula⟩ :=
    circle_to_im_axis xc rSq R hp_circ hq_circ hR hR2
  -- Prove `(g0 • z).re = 0`: `g0⁻¹ • (0 + i * u)` hits every point on the upper semicircle
  have hgz_re : (g0 • z).re = 0 := by
    -- `(g0 • p).re = 0`, `(g0 • q).re = 0`, and `g0` maps the circle through `p, q` to `re = 0`.
    -- Take `u0 := √((R - (z.re - xc)) / (R + (z.re - xc)))` so `g0⁻¹ • (0 + i u0) = z`.
    have hz_x_lt : |z.re - xc| < R := by
      rw [← sq_lt_sq₀ (abs_nonneg _) hR.le, sq_abs]
      nlinarith [sq_pos_of_pos z.im_pos]
    have hnum_pos : 0 < R - (z.re - xc) := by linarith [(abs_lt.mp hz_x_lt).2]
    have hden_pos : 0 < R + (z.re - xc) := by linarith [(abs_lt.mp hz_x_lt).1]
    set u0 : ℝ := Real.sqrt ((R - (z.re - xc)) / (R + (z.re - xc))) with hu0_def
    have hu0_pos : 0 < u0 := Real.sqrt_pos.mpr (div_pos hnum_pos hden_pos)
    have hu0_sq : u0 ^ 2 = (R - (z.re - xc)) / (R + (z.re - xc)) :=
      Real.sq_sqrt (div_pos hnum_pos hden_pos).le
    clear_value u0
    obtain ⟨hw_re, hw_circ⟩ := hre_formula u0 hu0_pos
    have hden0 : R + (z.re - xc) ≠ 0 := hden_pos.ne'
    have hR0 : R ≠ 0 := hR.ne'
    have hw_re_eq : (g0⁻¹ • UpperHalfPlane.mk ⟨0, u0⟩ hu0_pos).re = z.re := by
      rw [hw_re, hu0_sq]
      field_simp
      ring
    have hw_im_eq : (g0⁻¹ • UpperHalfPlane.mk ⟨0, u0⟩ hu0_pos).im = z.im := by
      rw [← sq_eq_sq₀ (UpperHalfPlane.im_pos _).le z.im_pos.le]
      rw [hw_re_eq] at hw_circ
      linarith
    have hw_eq_z : g0⁻¹ • UpperHalfPlane.mk ⟨0, u0⟩ hu0_pos = z := by
      apply UpperHalfPlane.ext; apply Complex.ext
      · exact hw_re_eq
      · exact hw_im_eq
    have hgz_pt : g0 • z = UpperHalfPlane.mk ⟨0, u0⟩ hu0_pos := by
      rw [← hw_eq_z, smul_inv_smul]
    rw [hgz_pt]; rfl
  have hgp_eq : g0 • p = UpperHalfPlane.mk ⟨0, (g0 • p).im⟩ (g0 • p).im_pos := by
    apply UpperHalfPlane.ext; apply Complex.ext
    · change (g0 • p).re = 0; exact hgp_re
    · rfl
  have hgz_eq : g0 • z = UpperHalfPlane.mk ⟨0, (g0 • z).im⟩ (g0 • z).im_pos := by
    apply UpperHalfPlane.ext; apply Complex.ext
    · change (g0 • z).re = 0; exact hgz_re
    · rfl
  have hgq_eq : g0 • q = UpperHalfPlane.mk ⟨0, (g0 • q).im⟩ (g0 • q).im_pos := by
    apply UpperHalfPlane.ext; apply Complex.ext
    · change (g0 • q).re = 0; exact hgq_re
    · rfl
  have hp_re := (hre_formula (g0 • p).im (g0 • p).im_pos).1
  have hz_re := (hre_formula (g0 • z).im (g0 • z).im_pos).1
  have hq_re := (hre_formula (g0 • q).im (g0 • q).im_pos).1
  rw [← hgp_eq, inv_smul_smul] at hp_re
  rw [← hgz_eq, inv_smul_smul] at hz_re
  rw [← hgq_eq, inv_smul_smul] at hq_re
  have h_im_le : ∀ a b : ℝ, 0 < a → 0 < b →
      xc + R * (1 - b ^ 2) / (1 + b ^ 2) ≤ xc + R * (1 - a ^ 2) / (1 + a ^ 2) → a ≤ b := by
    intro a b ha hb hle
    by_contra hlt
    push Not at hlt
    have ha1 : 0 < 1 + a ^ 2 := by positivity
    have hb1 : 0 < 1 + b ^ 2 := by positivity
    have hdiff : R * (1 - b ^ 2) / (1 + b ^ 2) - R * (1 - a ^ 2) / (1 + a ^ 2) =
        2 * R * (a - b) * (a + b) / ((1 + a ^ 2) * (1 + b ^ 2)) := by field_simp; ring
    have hpos : 0 < 2 * R * (a - b) * (a + b) / ((1 + a ^ 2) * (1 + b ^ 2)) := by
      have : 0 < a - b := by linarith
      have : 0 < a + b := by linarith
      positivity
    linarith
  have hpz_im : (g0 • p).im ≤ (g0 • z).im :=
    h_im_le _ _ (g0 • p).im_pos (g0 • z).im_pos (by linarith)
  have hzq_im : (g0 • z).im ≤ (g0 • q).im :=
    h_im_le _ _ (g0 • z).im_pos (g0 • q).im_pos (by linarith)
  rw [← (isometry_gl2_smul g0).dist_eq p z,
    ← (isometry_gl2_smul g0).dist_eq z q,
    ← (isometry_gl2_smul g0).dist_eq p q,
    dist_comm (g0 • p) (g0 • z), dist_comm (g0 • z) (g0 • q), dist_comm (g0 • p) (g0 • q),
    add_comm]
  exact dist_add_of_re_eq_of_le (hgq_re.trans hgz_re.symm) (hgz_re.trans hgp_re.symm)
    hpz_im hzq_im

/-! ### `Ω₁` covers the upper cap `{ z ∈ Σ | 3 / 5 < z.im }` -/

private lemma exists_C1_point_on_geodesic {z : UpperHalfPlane}
    (hz : z ∈ Sigma) (hy : 3 / 5 < z.im) (hre_lt : z.re < 1 / 2) :
    ∃ q ∈ C1, dist zEq z + dist z q = dist zEq q := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hz_re0 : 0 ≤ z.re := re_nonneg_of_mem_sigma hz
  have hz_norm1 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := norm_le_one_of_mem_sigma hz
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, coe_norm_sq] at this
    linarith
  have hz_norm_sub1 : (z.re - 1) ^ 2 + z.im ^ 2 ≤ 1 := by
    have := hz.2
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, coe_norm_sub_one_sq] at this
    linarith
  have hz_im_ub : z.im ≤ Real.sqrt 3 / 2 := im_le_sqrt_three_div_two_of_mem_sigma hz
  set xc : ℝ := (1 - (z.re ^ 2 + z.im ^ 2)) / (1 - 2 * z.re) with hxc_def
  set rSq : ℝ := xc ^ 2 - xc + 1 with hrSq_def
  set R : ℝ := Real.sqrt rSq with hR_def
  have hden_pos : 0 < 1 - 2 * z.re := by linarith
  have hxc_ge_one : 1 ≤ xc := by
    rw [hxc_def, le_div_iff₀ hden_pos]
    nlinarith
  have hrSq_pos : 0 < rSq := by rw [hrSq_def]; nlinarith
  have hR : 0 < R := by rw [hR_def]; exact Real.sqrt_pos.mpr hrSq_pos
  have hR2 : R ^ 2 = rSq := by rw [hR_def]; exact Real.sq_sqrt hrSq_pos.le
  have hzeq_circ : (zEq.re - xc) ^ 2 + zEq.im ^ 2 = rSq := by
    rw [zEq_re, zEq_im, hrSq_def]
    nlinarith
  have hz_circ : (z.re - xc) ^ 2 + z.im ^ 2 = rSq := by
    have hxc_mul : xc * (1 - 2 * z.re) = 1 - (z.re ^ 2 + z.im ^ 2) := by
      rw [hxc_def]; exact div_mul_cancel₀ _ hden_pos.ne'
    rw [hrSq_def]
    have h_alg : ((z.re - xc) ^ 2 + z.im ^ 2) - (xc ^ 2 - xc + 1) =
        xc * (1 - 2 * z.re) - (1 - (z.re ^ 2 + z.im ^ 2)) := by ring
    linarith
  clear_value xc rSq R
  by_cases hxc_le1 : xc ≤ 23 / 12
  · -- Case 1: `1 ≤ xc ≤ 23/12`: intersect circle with chord from `(1/3, 1/2)` to `(1/5, 3/5)`
    let f : ℝ → ℝ := fun t =>
      ((1 - t) * (1 / 3) + t * (1 / 5) - xc) ^ 2 +
        ((1 - t) * (1 / 2) + t * (3 / 5)) ^ 2 - rSq
    have hf_cont : Continuous f := by continuity
    have hf0 : f 0 ≤ 0 := by
      dsimp [f]; rw [hrSq_def]; nlinarith
    have hf1 : 0 ≤ f 1 := by
      dsimp [f]; rw [hrSq_def]; nlinarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      hf_cont.continuousOn ⟨hf0, hf1⟩
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hft_eq : ((1 - t) * (1 / 3) + t * (1 / 5) - xc) ^ 2 +
        ((1 - t) * (1 / 2) + t * (3 / 5)) ^ 2 = rSq := by
      dsimp [f] at hft; linarith
    set q : UpperHalfPlane :=
      UpperHalfPlane.mk ⟨(1 - t) * (1 / 3) + t * (1 / 5), (1 - t) * (1 / 2) + t * (3 / 5)⟩
        (by nlinarith) with hq_def
    have hq_re_eq : q.re = (1 - t) * (1 / 3) + t * (1 / 5) := rfl
    have hq_im_eq : q.im = (1 - t) * (1 / 2) + t * (3 / 5) := rfl
    clear_value q
    have hq_C1 : q ∈ C1 := by
      rw [mem_C1_iff, hq_re_eq, hq_im_eq]
      have h_alg : ((1 - t) * (1 / 3) + t * (1 / 5) - 1 / 3) ^ 2 +
          ((1 - t) * (1 / 2) + t * (3 / 5) - 1 / 2) ^ 2 = t ^ 2 * (1 / 36) := by ring
      rw [h_alg]
      have ht_sq : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
      linarith
    have hq_circ : (q.re - xc) ^ 2 + q.im ^ 2 = rSq := by
      rw [hq_re_eq, hq_im_eq]; exact hft_eq
    have hq_im_le : q.im ≤ 3 / 5 := by rw [hq_im_eq]; nlinarith only [ht0, ht1]
    have hq_re_hi : q.re ≤ 1 / 3 := by rw [hq_re_eq]; nlinarith only [ht0, ht1]
    have hq_re_le : q.re ≤ z.re := by
      by_contra hgt
      push Not at hgt
      have h_x_bound : (z.re - xc) ^ 2 < (q.re - xc) ^ 2 := by
        nlinarith only [hq_circ, hz_circ, hq_im_le, hy, q.im_pos]
      nlinarith only [h_x_bound, hgt, hq_re_hi, hxc_ge_one]
    exact ⟨q, hq_C1, dist_add_of_circle_of_re_le xc rSq R hzeq_circ hz_circ hq_circ
      hR hR2 hq_re_le hre_lt.le⟩
  · push Not at hxc_le1
    by_cases hxc_lt2 : xc < 7 / 3
    · -- Case 2: `23/12 < xc < 7/3`: intersect circle with vertical segment `{1/3} × [1/3, 2/3]`
      have hyq_sq_pos : 0 < 8 / 9 - xc / 3 := by linarith
      set yq : ℝ := Real.sqrt (8 / 9 - xc / 3) with hyq_def
      have hyq_pos : 0 < yq := by rw [hyq_def]; exact Real.sqrt_pos.mpr hyq_sq_pos
      have hyq2 : yq ^ 2 = 8 / 9 - xc / 3 := by rw [hyq_def]; exact Real.sq_sqrt hyq_sq_pos.le
      clear_value yq
      let q : UpperHalfPlane := UpperHalfPlane.mk ⟨1 / 3, yq⟩ hyq_pos
      have hq_re_eq : q.re = 1 / 3 := rfl
      have hq_im_eq : q.im = yq := rfl
      have hq_C1 : q ∈ C1 := by
        rw [mem_C1_iff, hq_re_eq, hq_im_eq]
        have hyq_lo : 1 / 3 ≤ yq := by
          rw [← sq_le_sq₀ (by norm_num) hyq_pos.le]; nlinarith only [hyq2, hxc_lt2]
        have hyq_hi : yq ≤ 2 / 3 := by
          rw [← sq_le_sq₀ hyq_pos.le (by norm_num)]; nlinarith only [hyq2, hxc_le1]
        nlinarith only [hyq_lo, hyq_hi]
      have hq_circ : (q.re - xc) ^ 2 + q.im ^ 2 = rSq := by
        rw [hq_re_eq, hq_im_eq, hrSq_def]; linarith
      have hq_re_le : q.re ≤ z.re := by
        rw [hq_re_eq]
        by_contra hlt
        push Not at hlt
        have hxc_gt : (23 / 12) * (1 - 2 * z.re) < 1 - (z.re ^ 2 + z.im ^ 2) := by
          rw [hxc_def, lt_div_iff₀ hden_pos] at hxc_le1
          exact hxc_le1
        have hid : 1 - (z.re ^ 2 + z.im ^ 2) - (23 / 12) * (1 - 2 * z.re) =
            (1 / 4 - z.im ^ 2) - (1 / 3 - z.re) * (7 / 2 - z.re) := by ring
        nlinarith only [hz_re0, hlt, hy, hxc_gt, hid]
      exact ⟨q, hq_C1, dist_add_of_circle_of_re_le xc rSq R hzeq_circ hz_circ hq_circ
        hR hR2 hq_re_le hre_lt.le⟩
    · -- Case 3: `7/3 ≤ xc`: intersect circle with horizontal radius `[1/3, 1/2] × {1/2}`
      push Not at hxc_lt2
      have hdx_sq_pos : 0 < xc ^ 2 - xc + 3 / 4 := by nlinarith only [hxc_lt2]
      set dx : ℝ := Real.sqrt (xc ^ 2 - xc + 3 / 4) with hdx_def
      have hdx_pos : 0 < dx := by rw [hdx_def]; exact Real.sqrt_pos.mpr hdx_sq_pos
      have hdx2 : dx ^ 2 = xc ^ 2 - xc + 3 / 4 := by rw [hdx_def]; exact Real.sq_sqrt hdx_sq_pos.le
      clear_value dx
      let q : UpperHalfPlane := UpperHalfPlane.mk ⟨xc - dx, 1 / 2⟩ (by norm_num)
      have hq_re_eq : q.re = xc - dx := rfl
      have hq_im_eq : q.im = 1 / 2 := rfl
      have hq_re_lo : 1 / 3 ≤ q.re := by
        rw [hq_re_eq]
        have hle : dx ≤ xc - 1 / 3 := by
          rw [← sq_le_sq₀ hdx_pos.le (by linarith only [hxc_lt2])]
          nlinarith only [hdx2, hxc_lt2]
        linarith
      have hq_re_hi : q.re ≤ 1 / 2 := by
        rw [hq_re_eq]
        have hge : xc - 1 / 2 ≤ dx := by
          rw [← sq_le_sq₀ (by linarith only [hxc_lt2]) hdx_pos.le]
          nlinarith only [hdx2]
        linarith
      have hq_C1 : q ∈ C1 := by
        rw [mem_C1_iff, hq_im_eq]; nlinarith only [hq_re_lo, hq_re_hi]
      have hq_circ : (q.re - xc) ^ 2 + q.im ^ 2 = rSq := by
        rw [hq_re_eq, hq_im_eq, hrSq_def]; linarith
      have hq_re_le : q.re ≤ z.re := by
        by_contra hgt
        push Not at hgt
        have h_x_bound : (z.re - xc) ^ 2 < (q.re - xc) ^ 2 := by
          nlinarith only [hq_circ, hz_circ, hy, hq_im_eq]
        nlinarith only [h_x_bound, hgt, hq_re_hi, hxc_lt2]
      exact ⟨q, hq_C1, dist_add_of_circle_of_re_le xc rSq R hzeq_circ hz_circ hq_circ
        hR hR2 hq_re_le hre_lt.le⟩

/-- `Ω₁` covers the upper cap `{ z ∈ Σ | 3 / 5 < z.im }`. -/
theorem Omega1_covers_upper_Sigma {z : UpperHalfPlane} (hz : z ∈ Sigma) (hy : 3 / 5 < z.im) :
    z ∈ Omega1 := by
  rw [mem_Omega1_iff]
  refine ⟨hz, Or.inr ⟨zEq, omega1, ?_, ?_⟩⟩
  · have : zEq = mkSqrt3 (1 / 2) (1 / 2) (by norm_num) := by
      apply UpperHalfPlane.ext; apply Complex.ext <;> simp [zEq, mkSqrt3]; ring
    rw [this, activeConePairs_def]; exact Or.inl rfl
  · rw [mem_geodesicCone_iff]
    have hz_re_le : z.re ≤ 1 / 2 := by
      have h0 := re_nonneg_of_mem_sigma hz
      have h1 := norm_le_norm_sub_one_of_mem_sigma hz
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), coe_norm_sq, coe_norm_sub_one_sq] at h1
      linarith
    rcases lt_or_eq_of_le hz_re_le with hlt | heq
    · exact exists_C1_point_on_geodesic hz hy hlt
    · refine ⟨zRight, zRight_mem_C1, ?_⟩
      exact dist_add_of_re_eq_of_le (zEq_re.trans heq.symm) (heq.trans zRight_re.symm)
        (by rw [zRight_im]; linarith)
        (by rw [zEq_im]; exact im_le_sqrt_three_div_two_of_mem_sigma hz)

/-! ### Forward invariance helpers for `Ω₁` -/

lemma vertical_segment_subset_Omega1 {u : UpperHalfPlane}
    (hre : u.re = 1 / 2) (hlo : Real.sqrt 3 / 18 ≤ u.im) (hhi : u.im ≤ Real.sqrt 3 / 2) :
    u ∈ Omega1 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu_sigma : u ∈ Sigma := by
    rw [mem_sigma_iff]
    refine ⟨by linarith, ?_⟩
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, coe_norm_sub_one_sq, hre]
    nlinarith [Real.sqrt_nonneg 3]
  rw [mem_Omega1_iff]
  refine ⟨hu_sigma, Or.inr ?_⟩
  let q3 : UpperHalfPlane := UpperHalfPlane.mk ⟨1 / 2, 1 / 6⟩ (by norm_num)
  have hq3_C3 : q3 ∈ C3 := by
    rw [mem_C3_iff]; dsimp [q3]; norm_num
  by_cases hmid : 1 / 2 ≤ u.im
  · refine ⟨zEq, omega1, ?_, ?_⟩
    · have : zEq = mkSqrt3 (1 / 2) (1 / 2) (by norm_num) := by
        apply UpperHalfPlane.ext; apply Complex.ext <;> simp [zEq, mkSqrt3]; ring
      rw [this, activeConePairs_def]; exact Or.inl rfl
    · rw [mem_geodesicCone_iff]
      refine ⟨zRight, zRight_mem_C1, ?_⟩
      exact dist_add_of_re_eq_of_le (zEq_re.trans hre.symm) (hre.trans zRight_re.symm)
        (by rw [zRight_im]; exact hmid) (by rw [zEq_im]; exact hhi)
  · push Not at hmid
    by_cases hp10 : Real.sqrt 3 / 6 ≤ u.im
    · let p10 : UpperHalfPlane := mkSqrt3 (1 / 2) (1 / 6) (by norm_num)
      refine ⟨p10, omega1, ?_, ?_⟩
      · rw [activeConePairs_def]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · rw [mem_geodesicCone_iff]
        refine ⟨zRight, zRight_mem_C1, ?_⟩
        have hp10_re : p10.re = 1 / 2 := rfl
        have hp10_im : p10.im = Real.sqrt 3 / 6 := by simp [p10]; ring
        rw [add_comm (dist p10 u) (dist u zRight), dist_comm p10 u, dist_comm u zRight,
          dist_comm p10 zRight]
        exact dist_add_of_re_eq_of_le (zRight_re.trans hre.symm) (hre.trans hp10_re.symm)
          (hp10_im ▸ hp10) (by rw [zRight_im]; exact hmid.le)
    · push Not at hp10
      by_cases h16 : 1 / 6 ≤ u.im
      · let p10 : UpperHalfPlane := mkSqrt3 (1 / 2) (1 / 6) (by norm_num)
        refine ⟨p10, omega3, ?_, ?_⟩
        · rw [activeConePairs_def]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))
        · rw [mem_geodesicCone_iff]
          refine ⟨q3, hq3_C3, ?_⟩
          have hp10_re : p10.re = 1 / 2 := rfl
          have hq3_re : q3.re = 1 / 2 := rfl
          have hq3_im : q3.im = 1 / 6 := rfl
          refine dist_add_of_re_eq_of_le (hp10_re.trans hre.symm) (hre.trans hq3_re.symm)
            (hq3_im ▸ h16) ?_
          change u.im ≤ 1 / 6 * Real.sqrt 3
          linarith
      · push Not at h16
        let p9 : UpperHalfPlane := mkSqrt3 (1 / 2) (1 / 18) (by norm_num)
        refine ⟨p9, omega3, ?_, ?_⟩
        · rw [activeConePairs_def]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
        · rw [mem_geodesicCone_iff]
          refine ⟨q3, hq3_C3, ?_⟩
          have hp9_re : p9.re = 1 / 2 := rfl
          have hp9_im : p9.im = Real.sqrt 3 / 18 := by simp [p9]; ring
          have hq3_re : q3.re = 1 / 2 := rfl
          have hq3_im : q3.im = 1 / 6 := rfl
          rw [add_comm (dist p9 u) (dist u q3), dist_comm p9 u, dist_comm u q3, dist_comm p9 q3]
          exact dist_add_of_re_eq_of_le (hq3_re.trans hre.symm) (hre.trans hp9_re.symm)
            (hp9_im ▸ hlo) (hq3_im ▸ h16.le)

lemma upper_arc_subset_Omega1 {u : UpperHalfPlane}
    (hu : u ∈ Sigma) (harc : ‖(u : ℂ)‖ = 1) :
    u ∈ Omega1 := by
  apply Omega1_covers_upper_Sigma hu
  have hu_re0 : 0 ≤ u.re := re_nonneg_of_mem_sigma hu
  have hu_re_le : u.re ≤ 1 / 2 := hu.1
  have h925 : (3 / 5 : ℝ) ^ 2 = 9 / 25 := by norm_num
  have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by
    rw [← coe_norm_sq, harc]; norm_num
  have hy2 : (3 / 5 : ℝ) ^ 2 < u.im ^ 2 := by rw [h925]; nlinarith only [hu_re0, hu_re_le, hsq]
  nlinarith only [u.im_pos, hy2]

lemma S10True_map_subset_S10True_union_CUnion {p : UpperHalfPlane} (hp : p ∈ S10True) :
    W_L p ∈ S10True ∪ CUnion ∧ W_M p ∈ S10True ∪ CUnion ∧ W_R p ∈ S10True ∪ CUnion := by
  have hp_orb : p ∈ orbit zEq := S10True_subset_orbit_zEq hp
  refine ⟨?_, ?_, ?_⟩
  · rcases orbit_zEq_eq.subset (wL_mem_orbit hp_orb) with ⟨_, hc⟩ | hs
    · exact Or.inr hc
    · exact Or.inl hs
  · rcases orbit_zEq_eq.subset (wM_mem_orbit hp_orb) with ⟨_, hc⟩ | hs
    · exact Or.inr hc
    · exact Or.inl hs
  · rcases orbit_zEq_eq.subset (wR_mem_orbit hp_orb) with ⟨_, hc⟩ | hs
    · exact Or.inr hc
    · exact Or.inl hs

private lemma closedBall_geodesically_convex_of_re_eq {ω a b u : UpperHalfPlane} {r : ℝ}
    (hre : a.re = b.re) (ha : dist a ω ≤ r) (hb : dist b ω ≤ r)
    (hdist : dist a u + dist u b = dist a b) :
    dist u ω ≤ r := by
  have hr : 0 ≤ r := dist_nonneg.trans ha
  by_cases hab : a = b
  · subst hab
    have hu0 : dist a u = 0 := by
      have : dist u a = dist a u := dist_comm u a
      have : dist a a = 0 := dist_self a
      linarith [dist_nonneg (x := a) (y := u)]
    rw [dist_eq_zero.mp hu0] at ha
    exact ha
  let g : GL (Fin 2) ℝ := mkGL2 1 (-a.re) 0 1 (by norm_num)
  have hg_det : 0 < g.det.val := by rw [mkGL2_det_val]; norm_num
  have hga_re : (g • a).re = 0 := by
    rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_smul_of_det_pos hg_det]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, g]
  have hgb_re : (g • b).re = 0 := by
    rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_smul_of_det_pos hg_det]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, g, hre]
  have hsum : dist (g • a) (g • u) + dist (g • u) (g • b) = dist (g • a) (g • b) := by
    rw [(isometry_gl2_smul g).dist_eq, (isometry_gl2_smul g).dist_eq,
      (isometry_gl2_smul g).dist_eq]
    exact hdist
  have hya : 0 < (g • a).im := (g • a).im_pos
  have hyb : 0 < (g • b).im := (g • b).im_pos
  have hyu : 0 < (g • u).im := (g • u).im_pos
  have hga_eq : g • a = UpperHalfPlane.mk ⟨0, (g • a).im⟩ hya := by
    apply UpperHalfPlane.ext; apply Complex.ext
    · change (g • a).re = 0; exact hga_re
    · rfl
  have hgb_eq : g • b = UpperHalfPlane.mk ⟨0, (g • b).im⟩ hyb := by
    apply UpperHalfPlane.ext; apply Complex.ext
    · change (g • b).re = 0; exact hgb_re
    · rfl
  obtain ⟨hgu_re, hmin, hmax⟩ := im_axis_dist_between hga_re hgb_re hsum
  have ha' : dist (g • ω) (g • a) ≤ r := by
    rw [dist_comm, (isometry_gl2_smul g).dist_eq]; exact ha
  have hb' : dist (g • ω) (g • b) ≤ r := by
    rw [dist_comm, (isometry_gl2_smul g).dist_eq]; exact hb
  rw [dist_comm, ← (isometry_gl2_smul g).dist_eq ω u]
  rw [← abs_of_nonneg dist_nonneg, ← abs_of_nonneg hr, ← Real.cosh_le_cosh] at ha' hb' ⊢
  rw [UpperHalfPlane.cosh_dist'] at ha' hb' ⊢
  rw [hga_re] at ha'; rw [hgb_re] at hb'; rw [hgu_re]
  set c : ℝ := ((g • ω).re - 0) ^ 2 + (g • ω).im ^ 2
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  have hyω : 0 < (g • ω).im := (g • ω).im_pos
  rw [div_le_iff₀ (by positivity)] at ha' hb' ⊢
  rcases le_total (g • a).im (g • b).im with hab_le | hba_le
  · have hu_lo : (g • a).im ≤ (g • u).im := by rwa [min_eq_left hab_le] at hmin
    have hu_hi : (g • u).im ≤ (g • b).im := by rwa [max_eq_right hab_le] at hmax
    by_cases hab_eq : (g • a).im = (g • b).im
    · have : (g • u).im = (g • a).im := by linarith
      rw [this]; exact ha'
    · have hab_lt : (g • a).im < (g • b).im := lt_of_le_of_ne hab_le hab_eq
      set s : ℝ := ((g • u).im - (g • a).im) / ((g • b).im - (g • a).im) with hs_def
      have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
      have hs1 : 0 ≤ 1 - s := by
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      have hu_eq : (g • u).im = (1 - s) * (g • a).im + s * (g • b).im := by
        rw [hs_def]; have : (g • b).im - (g • a).im ≠ 0 := by linarith
        field_simp; ring
      clear_value s
      have hlin : c + ((1 - s) * (g • a).im + s * (g • b).im) ^ 2 ≤
          (1 - s) * (c + (g • a).im ^ 2) + s * (c + (g • b).im ^ 2) := by
        have : (1 - s) * (c + (g • a).im ^ 2) + s * (c + (g • b).im ^ 2) -
            (c + ((1 - s) * (g • a).im + s * (g • b).im) ^ 2) =
            s * (1 - s) * ((g • a).im - (g • b).im) ^ 2 := by ring
        have : 0 ≤ s * (1 - s) * ((g • a).im - (g • b).im) ^ 2 := by positivity
        linarith
      rw [hu_eq]
      nlinarith
  · have hu_lo : (g • b).im ≤ (g • u).im := by rwa [min_eq_right hba_le] at hmin
    have hu_hi : (g • u).im ≤ (g • a).im := by rwa [max_eq_left hba_le] at hmax
    by_cases hba_eq : (g • b).im = (g • a).im
    · have : (g • u).im = (g • a).im := by linarith
      rw [this]; exact ha'
    · have hba_lt : (g • b).im < (g • a).im := lt_of_le_of_ne hba_le hba_eq
      set s : ℝ := ((g • u).im - (g • b).im) / ((g • a).im - (g • b).im) with hs_def
      have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
      have hs1 : 0 ≤ 1 - s := by
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      have hu_eq : (g • u).im = (1 - s) * (g • b).im + s * (g • a).im := by
        rw [hs_def]; have : (g • a).im - (g • b).im ≠ 0 := by linarith
        field_simp; ring
      clear_value s
      have hlin : c + ((1 - s) * (g • b).im + s * (g • a).im) ^ 2 ≤
          (1 - s) * (c + (g • b).im ^ 2) + s * (c + (g • a).im ^ 2) := by
        have : (1 - s) * (c + (g • b).im ^ 2) + s * (c + (g • a).im ^ 2) -
            (c + ((1 - s) * (g • b).im + s * (g • a).im) ^ 2) =
            s * (1 - s) * ((g • b).im - (g • a).im) ^ 2 := by ring
        have : 0 ≤ s * (1 - s) * ((g • b).im - (g • a).im) ^ 2 := by positivity
        linarith
      rw [hu_eq]
      nlinarith

lemma closedBall_geodesically_convex {ω a b u : UpperHalfPlane} {r : ℝ}
    (ha : a ∈ Metric.closedBall ω r) (hb : b ∈ Metric.closedBall ω r)
    (hdist : dist a u + dist u b = dist a b) :
    u ∈ Metric.closedBall ω r := by
  rw [Metric.mem_closedBall] at ha hb ⊢
  by_cases hre : a.re = b.re
  · exact closedBall_geodesically_convex_of_re_eq hre ha hb hdist
  · set xc : ℝ := ((a.re ^ 2 + a.im ^ 2) - (b.re ^ 2 + b.im ^ 2)) / (2 * (a.re - b.re)) with hxc_def
    set rSq : ℝ := (a.re - xc) ^ 2 + a.im ^ 2 with hrSq_def
    set R : ℝ := Real.sqrt rSq with hR_def
    have hrSq_pos : 0 < rSq := by rw [hrSq_def]; nlinarith [sq_pos_of_pos a.im_pos]
    have hR : 0 < R := by rw [hR_def]; exact Real.sqrt_pos.mpr hrSq_pos
    have hR2 : R ^ 2 = rSq := by rw [hR_def]; exact Real.sq_sqrt hrSq_pos.le
    have hrSq1 : (a.re - xc) ^ 2 + a.im ^ 2 = rSq := hrSq_def.symm
    have hrSq2 : (b.re - xc) ^ 2 + b.im ^ 2 = rSq := by
      have hden : 2 * (a.re - b.re) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hre)
      have hxc : xc * (2 * (a.re - b.re)) =
          (a.re ^ 2 + a.im ^ 2) - (b.re ^ 2 + b.im ^ 2) := by
        rw [hxc_def]; exact div_mul_cancel₀ _ hden
      rw [hrSq_def]
      have hsq : ((b.re - xc) ^ 2 + b.im ^ 2) - ((a.re - xc) ^ 2 + a.im ^ 2) =
          xc * (2 * (a.re - b.re)) - ((a.re ^ 2 + a.im ^ 2) - (b.re ^ 2 + b.im ^ 2)) := by
        ring
      linarith
    clear_value xc rSq R
    obtain ⟨g0, _, hga_re, hgb_re, _⟩ := circle_to_im_axis xc rSq R hrSq1 hrSq2 hR hR2
    have hsum' : dist (g0 • a) (g0 • u) + dist (g0 • u) (g0 • b) = dist (g0 • a) (g0 • b) := by
      rw [(isometry_gl2_smul g0).dist_eq, (isometry_gl2_smul g0).dist_eq,
        (isometry_gl2_smul g0).dist_eq]
      exact hdist
    have ha0 : dist (g0 • a) (g0 • ω) ≤ r := by rwa [(isometry_gl2_smul g0).dist_eq]
    have hb0 : dist (g0 • b) (g0 • ω) ≤ r := by rwa [(isometry_gl2_smul g0).dist_eq]
    rw [← (isometry_gl2_smul g0).dist_eq u ω]
    exact closedBall_geodesically_convex_of_re_eq (hga_re.trans hgb_re.symm) ha0 hb0 hsum'

/-! ### Geodesic halfspace convexity and coverage of `{ z ∈ Σ | 1 / 2 ≤ z.im }` -/

lemma vertical_dist_between {p q z : UpperHalfPlane}
    (hre : p.re = q.re) (hdist : dist p z + dist z q = dist p q) :
    z.re = p.re ∧ min p.im q.im ≤ z.im ∧ z.im ≤ max p.im q.im := by
  let g : GL (Fin 2) ℝ := mkGL2 1 (-p.re) 0 1 (by norm_num)
  have hg_det : 0 < g.det.val := by rw [mkGL2_det_val]; norm_num
  have hgp_re : (g • p).re = 0 := by
    rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_smul_of_det_pos hg_det]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, g]
  have hgq_re : (g • q).re = 0 := by
    rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_smul_of_det_pos hg_det]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, g, hre]
  have hsum' : dist (g • p) (g • z) + dist (g • z) (g • q) = dist (g • p) (g • q) := by
    rw [(isometry_gl2_smul g).dist_eq, (isometry_gl2_smul g).dist_eq,
      (isometry_gl2_smul g).dist_eq]
    exact hdist
  obtain ⟨hgz_re, hmin, hmax⟩ := im_axis_dist_between hgp_re hgq_re hsum'
  have hgu_im : ∀ u : UpperHalfPlane, (g • u).im = u.im := fun u => by
    rw [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_smul_of_det_pos hg_det]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, g]
  have hz_re : z.re = p.re := by
    rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_smul_of_det_pos hg_det] at hgz_re
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, g] at hgz_re
    linarith
  rw [hgu_im p, hgu_im q, hgu_im z] at hmin hmax
  exact ⟨hz_re, hmin, hmax⟩

lemma geodesic_convex_re_le {p q z : UpperHalfPlane} {c : ℝ}
    (hp : p.re ≤ c) (hq : q.re ≤ c) (hdist : dist p z + dist z q = dist p q) :
    z.re ≤ c := by
  by_cases hre : p.re = q.re
  · obtain ⟨s, hs, hzr, _⟩ := chord_le_geodesic_vertical hre hdist
    nlinarith [hs.1, hs.2]
  · obtain ⟨s, hs, hzr, _⟩ := chord_le_geodesic_circle hre hdist
    nlinarith [hs.1, hs.2]

lemma geodesic_convex_re_ge {p q z : UpperHalfPlane} {c : ℝ}
    (hp : c ≤ p.re) (hq : c ≤ q.re) (hdist : dist p z + dist z q = dist p q) :
    c ≤ z.re := by
  by_cases hre : p.re = q.re
  · obtain ⟨s, hs, hzr, _⟩ := chord_le_geodesic_vertical hre hdist
    nlinarith [hs.1, hs.2]
  · obtain ⟨s, hs, hzr, _⟩ := chord_le_geodesic_circle hre hdist
    nlinarith [hs.1, hs.2]

lemma geodesic_convex_im_ge {p q z : UpperHalfPlane} {c : ℝ}
    (hp : c ≤ p.im) (hq : c ≤ q.im) (hdist : dist p z + dist z q = dist p q) :
    c ≤ z.im := by
  by_cases hre : p.re = q.re
  · obtain ⟨_, hmin, _⟩ := vertical_dist_between hre hdist
    exact (le_min hp hq).trans hmin
  · obtain ⟨s, hs, _, him⟩ := chord_le_geodesic_circle hre hdist
    nlinarith [hs.1, hs.2]

lemma geodesic_convex_normSq_le {p q z : UpperHalfPlane} {a rSq : ℝ}
    (hp : (p.re - a) ^ 2 + p.im ^ 2 ≤ rSq)
    (hq : (q.re - a) ^ 2 + q.im ^ 2 ≤ rSq)
    (hdist : dist p z + dist z q = dist p q) :
    (z.re - a) ^ 2 + z.im ^ 2 ≤ rSq := by
  by_cases hre : p.re = q.re
  · obtain ⟨hzr, _, hmax⟩ := vertical_dist_between hre hdist
    rcases le_total p.im q.im with hle | hle
    · rw [max_eq_right hle] at hmax
      rw [hzr, hre]; nlinarith [z.im_pos, q.im_pos]
    · rw [max_eq_left hle] at hmax
      rw [hzr]; nlinarith [z.im_pos, p.im_pos]
  · obtain ⟨s, hs, hzr, _, xc, R2, hc_p, hc_q, hc_z⟩ := chord_le_geodesic_circle hre hdist
    have hlin : (z.re - a) ^ 2 + z.im ^ 2 =
        (1 - s) * ((p.re - a) ^ 2 + p.im ^ 2) + s * ((q.re - a) ^ 2 + q.im ^ 2) := by
      have hp_eq : (p.re - a) ^ 2 + p.im ^ 2 =
          2 * (xc - a) * p.re + (R2 - xc ^ 2 + a ^ 2) := by linarith
      have hq_eq : (q.re - a) ^ 2 + q.im ^ 2 =
          2 * (xc - a) * q.re + (R2 - xc ^ 2 + a ^ 2) := by linarith
      have hz_eq : (z.re - a) ^ 2 + z.im ^ 2 =
          2 * (xc - a) * z.re + (R2 - xc ^ 2 + a ^ 2) := by linarith
      rw [hz_eq, hp_eq, hq_eq, hzr]; ring
    rw [hlin]
    nlinarith [hs.1, hs.2]

lemma geodesic_convex_normSq_ge {p q z : UpperHalfPlane} {a rSq : ℝ}
    (hp : rSq ≤ (p.re - a) ^ 2 + p.im ^ 2)
    (hq : rSq ≤ (q.re - a) ^ 2 + q.im ^ 2)
    (hdist : dist p z + dist z q = dist p q) :
    rSq ≤ (z.re - a) ^ 2 + z.im ^ 2 := by
  by_cases hre : p.re = q.re
  · obtain ⟨hzr, hmin, _⟩ := vertical_dist_between hre hdist
    rcases le_total p.im q.im with hle | hle
    · rw [min_eq_left hle] at hmin
      rw [hzr]; nlinarith [z.im_pos, p.im_pos]
    · rw [min_eq_right hle] at hmin
      rw [hzr, hre]; nlinarith [z.im_pos, q.im_pos]
  · obtain ⟨s, hs, hzr, _, xc, R2, hc_p, hc_q, hc_z⟩ := chord_le_geodesic_circle hre hdist
    have hlin : (z.re - a) ^ 2 + z.im ^ 2 =
        (1 - s) * ((p.re - a) ^ 2 + p.im ^ 2) + s * ((q.re - a) ^ 2 + q.im ^ 2) := by
      have hp_eq : (p.re - a) ^ 2 + p.im ^ 2 =
          2 * (xc - a) * p.re + (R2 - xc ^ 2 + a ^ 2) := by linarith
      have hq_eq : (q.re - a) ^ 2 + q.im ^ 2 =
          2 * (xc - a) * q.re + (R2 - xc ^ 2 + a ^ 2) := by linarith
      have hz_eq : (z.re - a) ^ 2 + z.im ^ 2 =
          2 * (xc - a) * z.re + (R2 - xc ^ 2 + a ^ 2) := by linarith
      rw [hz_eq, hp_eq, hq_eq, hzr]; ring
    rw [hlin]
    nlinarith [hs.1, hs.2]

/-- `Ω₁` covers the upper half `{ z ∈ Σ | 1 / 2 ≤ z.im }`. -/
theorem Omega1_covers_half_plane {z : UpperHalfPlane} (hz : z ∈ Sigma) (hy : 1 / 2 ≤ z.im) :
    z ∈ Omega1 := by
  by_cases hy35 : 3 / 5 < z.im
  · exact Omega1_covers_upper_Sigma hz hy35
  push Not at hy35
  by_cases hC1 : z ∈ C1
  · exact CUnion_subset_Omega1 (Or.inl (Or.inl hC1))
  rw [mem_C1_iff] at hC1
  push Not at hC1
  by_cases hre13 : 1 / 3 ≤ z.re
  · have hre715 : 7 / 15 < z.re := by
      have hsq : (2 / 15 : ℝ) ^ 2 < (z.re - 1 / 3) ^ 2 := by
        have : (z.im - 1 / 2) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith
        linarith
      nlinarith
    rcases eq_or_lt_of_le hz.1 with heq | hlt
    · refine vertical_segment_subset_Omega1 heq ?_ ?_
      · have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hlt3 : Real.sqrt 3 < 9 := by
          rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)]; linarith
        linarith
      · have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hgt3 : (6 / 5 : ℝ) < Real.sqrt 3 := by
          rw [← sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)]; nlinarith
        linarith
    · rw [mem_Omega1_iff]
      refine ⟨hz, Or.inr ⟨zEq, omega1, ?_, ?_⟩⟩
      · have : zEq = mkSqrt3 (1 / 2) (1 / 2) (by norm_num) := by
          apply UpperHalfPlane.ext; apply Complex.ext <;> simp [zEq, mkSqrt3]; ring
        rw [this, activeConePairs_def]; exact Or.inl rfl
      · rw [mem_geodesicCone_iff]
        set xc : ℝ := (1 - (z.re ^ 2 + z.im ^ 2)) / (1 - 2 * z.re) with hxc_def
        set rSq : ℝ := xc ^ 2 - xc + 1 with hrSq_def
        set R : ℝ := Real.sqrt rSq with hR_def
        have hden : 0 < 1 - 2 * z.re := by linarith
        have hxc73 : 7 / 3 ≤ xc := by
          rw [hxc_def, le_div_iff₀ hden]; nlinarith only [hz.1, hre715, hy, hy35]
        have hrSq_pos : 0 < rSq := by rw [hrSq_def]; nlinarith only [hxc73]
        have hR : 0 < R := by rw [hR_def]; exact Real.sqrt_pos.mpr hrSq_pos
        have hR2 : R ^ 2 = rSq := by rw [hR_def]; exact Real.sq_sqrt hrSq_pos.le
        have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hzeq_circ : (zEq.re - xc) ^ 2 + zEq.im ^ 2 = rSq := by
          rw [zEq_re, zEq_im, hrSq_def]; nlinarith only [hs3]
        have hz_circ : (z.re - xc) ^ 2 + z.im ^ 2 = rSq := by
          have hmul : xc * (1 - 2 * z.re) = 1 - (z.re ^ 2 + z.im ^ 2) := by
            rw [hxc_def]; exact div_mul_cancel₀ _ hden.ne'
          rw [hrSq_def]; linarith
        have hdx_pos : 0 < xc ^ 2 - xc + 3 / 4 := by nlinarith only [hxc73]
        set dx : ℝ := Real.sqrt (xc ^ 2 - xc + 3 / 4) with hdx_def
        have hdx_pos' : 0 < dx := by rw [hdx_def]; exact Real.sqrt_pos.mpr hdx_pos
        have hdx2 : dx ^ 2 = xc ^ 2 - xc + 3 / 4 := by
          rw [hdx_def]; exact Real.sq_sqrt hdx_pos.le
        clear_value xc rSq R dx
        let q : UpperHalfPlane := UpperHalfPlane.mk ⟨xc - dx, 1 / 2⟩ (by norm_num)
        have hq_lo : 1 / 3 ≤ q.re := by
          dsimp [q]
          have : dx ≤ xc - 1 / 3 := by
            rw [← sq_le_sq₀ hdx_pos'.le (by linarith only [hxc73])]; nlinarith only [hdx2, hxc73]
          linarith
        have hq_hi : q.re ≤ 1 / 2 := by
          dsimp [q]
          have : xc - 1 / 2 ≤ dx := by
            rw [← sq_le_sq₀ (by linarith only [hxc73]) hdx_pos'.le]; nlinarith only [hdx2]
          linarith
        have hq_re_eq : q.re = xc - dx := rfl
        have hq_im_eq : q.im = 1 / 2 := rfl
        have hq_C1 : q ∈ C1 := by
          rw [mem_C1_iff, hq_im_eq]; nlinarith only [hq_lo, hq_hi]
        have hq_circ : (q.re - xc) ^ 2 + q.im ^ 2 = rSq := by
          rw [hq_re_eq, hq_im_eq, hrSq_def]; linarith
        have hq_le : q.re ≤ z.re := by
          have hsq : (z.re - xc) ^ 2 ≤ (q.re - xc) ^ 2 := by
            have : (1 / 2 : ℝ) ^ 2 ≤ z.im ^ 2 := by nlinarith only [hy]
            rw [hq_im_eq] at hq_circ; linarith
          nlinarith only [hsq, hxc73, hq_hi, hlt]
        exact ⟨q, hq_C1, dist_add_of_circle_of_re_le xc rSq R hzeq_circ hz_circ hq_circ
          hR hR2 hq_le hlt.le⟩
  · push Not at hre13
    have hre15 : z.re < 1 / 5 := by
      by_contra hge; push Not at hge
      have : (z.re - 1 / 3) ^ 2 ≤ (2 / 15 : ℝ) ^ 2 := by nlinarith only [hre13, hge]
      have : (z.im - 1 / 2) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith only [hy, hy35]
      linarith
    have hz_norm_sub1 : (z.re - 1) ^ 2 + z.im ^ 2 ≤ 1 := by
      have := hz.2
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, coe_norm_sub_one_sq] at this
      linarith
    have hre_gt : 1 / 14 < z.re := by
      have : (1 - z.re) ^ 2 ≤ 3 / 4 := by nlinarith only [hz_norm_sub1, hy]
      nlinarith only [this, hre15]
    let p2 : UpperHalfPlane := mkSqrt3 (1 / 14) (3 / 14) (by norm_num)
    rw [mem_Omega1_iff]
    refine ⟨hz, Or.inr ⟨p2, omega1, ?_, ?_⟩⟩
    · rw [activeConePairs_def]; exact Or.inr (Or.inl rfl)
    · rw [mem_geodesicCone_iff]
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hp2_sq : p2.re ^ 2 + p2.im ^ 2 = 1 / 7 := by
        simp [p2]; nlinarith only [hs3]
      set xc : ℝ := (1 / 7 - (z.re ^ 2 + z.im ^ 2)) / (2 * (1 / 14 - z.re)) with hxc_def
      set rSq : ℝ := (1 / 14 - xc) ^ 2 + 27 / 196 with hrSq_def
      set R : ℝ := Real.sqrt rSq with hR_def
      have hden_pos : 0 < z.re - 1 / 14 := by linarith
      have hrSq_pos : 0 < rSq := by rw [hrSq_def]; positivity
      have hR : 0 < R := by rw [hR_def]; exact Real.sqrt_pos.mpr hrSq_pos
      have hR2 : R ^ 2 = rSq := by rw [hR_def]; exact Real.sq_sqrt hrSq_pos.le
      have hp2_circ : (p2.re - xc) ^ 2 + p2.im ^ 2 = rSq := by
        simp [p2, hrSq_def]; nlinarith only [hs3]
      have hz_circ : (z.re - xc) ^ 2 + z.im ^ 2 = rSq := by
        have hmul : 2 * xc * (z.re - 1 / 14) = z.re ^ 2 + z.im ^ 2 - 1 / 7 := by
          have h2 : 2 * (1 / 14 - z.re) ≠ 0 := by linarith
          have hmul0 : xc * (2 * (1 / 14 - z.re)) = 1 / 7 - (z.re ^ 2 + z.im ^ 2) := by
            rw [hxc_def]; exact div_mul_cancel₀ _ h2
          linarith
        rw [hrSq_def]; linarith
      let f : ℝ → ℝ := fun t =>
        ((1 - t) * (1 / 3) + t * (1 / 5) - xc) ^ 2 +
          ((1 - t) * (1 / 2) + t * (3 / 5)) ^ 2 - rSq
      have hf_cont : Continuous f := by continuity
      have hmul_id : ∀ qx qy : ℝ,
          (z.re - 1 / 14) * (((qx - xc) ^ 2 + qy ^ 2) - rSq) =
            (z.re - 1 / 14) * (qx ^ 2 + qy ^ 2 - 1 / 7) -
              (qx - 1 / 14) * (z.re ^ 2 + z.im ^ 2 - 1 / 7) := by
        intro qx qy
        have hmul : 2 * xc * (z.re - 1 / 14) = z.re ^ 2 + z.im ^ 2 - 1 / 7 := by
          have h2 : 2 * (1 / 14 - z.re) ≠ 0 := by linarith
          have hmul0 : xc * (2 * (1 / 14 - z.re)) = 1 / 7 - (z.re ^ 2 + z.im ^ 2) := by
            rw [hxc_def]; exact div_mul_cancel₀ _ h2
          linarith
        rw [hrSq_def]; linear_combination (1 / 14 - qx) * hmul
      have hf0 : f 0 ≤ 0 := by
        have hf0_eq : f 0 = (1 / 3 - xc) ^ 2 + (1 / 2) ^ 2 - rSq := by dsimp [f]; ring
        have hid0 : (z.re - 1 / 14) * f 0 =
            -(11 / 252) * ((1 - 3 * z.re) * (1 - 2 * z.re) + 6 * (z.im ^ 2 - 1 / 4)) := by
          rw [hf0_eq, hmul_id]; ring
        have hnonpos : (z.re - 1 / 14) * f 0 ≤ 0 := by
          rw [hid0]; nlinarith only [hre15, hy]
        exact nonpos_of_mul_nonpos_right hnonpos hden_pos
      have hf1 : 0 ≤ f 1 := by
        have hf1_eq : f 1 = (1 / 5 - xc) ^ 2 + (3 / 5) ^ 2 - rSq := by dsimp [f]; ring
        have hid1 : (z.re - 1 / 14) * f 1 =
            (9 / 70) * (1 - ((z.re - 1) ^ 2 + z.im ^ 2)) := by
          rw [hf1_eq, hmul_id]; ring
        have hnonneg : 0 ≤ (z.re - 1 / 14) * f 1 := by
          rw [hid1]; linarith
        exact nonneg_of_mul_nonneg_right hnonneg hden_pos
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
        hf_cont.continuousOn ⟨hf0, hf1⟩
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      clear_value xc rSq R
      let q : UpperHalfPlane :=
        UpperHalfPlane.mk ⟨(1 - t) * (1 / 3) + t * (1 / 5), (1 - t) * (1 / 2) + t * (3 / 5)⟩
          (by nlinarith only [ht0, ht1])
      have hq_C1 : q ∈ C1 := by
        rw [mem_C1_iff]; dsimp [q]
        have halg : ((1 - t) * (1 / 3) + t * (1 / 5) - 1 / 3) ^ 2 +
            ((1 - t) * (1 / 2) + t * (3 / 5) - 1 / 2) ^ 2 = t ^ 2 * (1 / 36) := by ring
        rw [halg]
        have ht_sq : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
        linarith
      have hq_circ : (q.re - xc) ^ 2 + q.im ^ 2 = rSq := by
        dsimp [q]; dsimp [f] at hft; linarith
      have hqz : z.re ≤ q.re := by dsimp [q]; nlinarith only [ht0, ht1, hre15]
      have hdist_qp2 := dist_add_of_circle_of_re_le xc rSq R hq_circ hz_circ hp2_circ
        hR hR2 hre_gt.le hqz
      refine ⟨q, hq_C1, ?_⟩
      rw [dist_comm q z, dist_comm z p2, dist_comm q p2] at hdist_qp2
      linarith

end Papers.arxiv_2505_03749
