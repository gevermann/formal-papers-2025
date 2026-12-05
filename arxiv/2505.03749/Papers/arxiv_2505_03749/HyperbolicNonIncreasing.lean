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

public import «Papers».arxiv_2505_03749.TrisectionMaps

/-!
# Poincaré Half-Plane Geodesics, Lemma 1 (`lm:non increasing`), and Invariance of `C₁ ∪ C₂ ∪ C₃`

Establishes that every `GL (Fin 2) ℝ` Möbius transformation acts isometrically on `UpperHalfPlane`,
constructs explicit unit-speed geodesic segments joining arbitrary points in `UpperHalfPlane`,
proves Lemma 1 (`lm:non increasing`: `W_L`, `W_M`, `W_R` are non-expanding for the hyperbolic
metric on `Sigma`), and deduces forward invariance of `C₁ ∪ C₂ ∪ C₃` along LE3 orbits.
-/

public section

open scoped UpperHalfPlane EuclideanGeometry MatrixGroups ComplexConjugate

namespace Papers.arxiv_2505_03749

/-! ### Isometric action of `GL (Fin 2) ℝ` and explicit geodesics on `UpperHalfPlane` -/

private lemma dist_J_smul (z w : UpperHalfPlane) :
    dist (UpperHalfPlane.J • z) (UpperHalfPlane.J • w) = dist z w := by
  have hcosh : Real.cosh (dist (UpperHalfPlane.J • z) (UpperHalfPlane.J • w)) =
      Real.cosh (dist z w) := by
    rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist']
    have hre1 : (UpperHalfPlane.J • z).re = -z.re := by
      have := congrArg Complex.re (UpperHalfPlane.coe_J_smul z)
      simpa using this
    have him1 : (UpperHalfPlane.J • z).im = z.im := by
      have := congrArg Complex.im (UpperHalfPlane.coe_J_smul z)
      simpa using this
    have hre2 : (UpperHalfPlane.J • w).re = -w.re := by
      have := congrArg Complex.re (UpperHalfPlane.coe_J_smul w)
      simpa using this
    have him2 : (UpperHalfPlane.J • w).im = w.im := by
      have := congrArg Complex.im (UpperHalfPlane.coe_J_smul w)
      simpa using this
    rw [hre1, him1, hre2, him2]
    ring
  have h1 : |dist (UpperHalfPlane.J • z) (UpperHalfPlane.J • w)| ≤ |dist z w| :=
    Real.cosh_le_cosh.mp (le_of_eq hcosh)
  have h2 : |dist z w| ≤ |dist (UpperHalfPlane.J • z) (UpperHalfPlane.J • w)| :=
    Real.cosh_le_cosh.mp (le_of_eq hcosh.symm)
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h1 h2
  exact le_antisymm h1 h2

private lemma dist_gl2_pos_det (g : GL (Fin 2) ℝ) (hdet : 0 < g.det.val) (z w : UpperHalfPlane) :
    dist (g • z) (g • w) = dist z w := by
  let r : ℝ := Real.sqrt g.det.val
  have hr : 0 < r := Real.sqrt_pos.mpr hdet
  have hr2 : r ^ 2 = g.det.val := Real.sq_sqrt hdet.le
  let s : SL(2, ℝ) := ⟨!![g 0 0 / r, g 0 1 / r; g 1 0 / r, g 1 1 / r], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one]
    have hdet_eq : g.det.val = g 0 0 * g 1 1 - g 0 1 * g 1 0 := Matrix.det_fin_two g.val
    field_simp
    linarith⟩
  have hgs : ∀ u : UpperHalfPlane, g • u = s • u := by
    intro u
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, s,
      Algebra.algebraMap_self, RingHom.id_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
    have hden : ((g 1 0 : ℂ) * u + g 1 1) ≠ 0 := by
      simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero g u
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    push_cast
    field_simp
  rw [hgs z, hgs w]
  exact dist_smul s z w

lemma isometry_gl2_smul (g : GL (Fin 2) ℝ) : Isometry (fun z : UpperHalfPlane => g • z) := by
  rw [isometry_iff_dist_eq]
  intro z w
  rcases lt_trichotomy g.det.val 0 with hneg | hzero | hpos
  · have hdetJ : 0 < (UpperHalfPlane.J * g).det.val := by
      have hJ : (UpperHalfPlane.J : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
        simp [UpperHalfPlane.val_J, Matrix.det_fin_two]
      change 0 < (UpperHalfPlane.J.val * g.val).det
      rw [Matrix.det_mul, hJ]
      change g.val.det < 0 at hneg
      linarith
    have hJ : ∀ u : UpperHalfPlane, g • u = UpperHalfPlane.J • ((UpperHalfPlane.J * g) • u) := by
      intro u
      rw [← mul_smul, ← mul_assoc, ← sq, UpperHalfPlane.J_sq, one_mul]
    rw [hJ z, hJ w, dist_J_smul, dist_gl2_pos_det _ hdetJ]
  · exact absurd hzero g.det.ne_zero
  · exact dist_gl2_pos_det g hpos z w

lemma exists_geodesic_segment {z₁ z₂ : UpperHalfPlane}
    (hz₁ : z₁.re ≤ 1 / 2) (hz₂ : z₂.re ≤ 1 / 2) :
    ∃ γ : ℝ → UpperHalfPlane,
      Continuous γ ∧
      γ 0 = z₁ ∧
      γ 1 = z₂ ∧
      (∀ s t : ℝ, dist (γ s) (γ t) = |s - t| * dist z₁ z₂) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).re ≤ 1 / 2) := by
  by_cases hre : z₁.re = z₂.re
  · let y₁ : ℝ := Real.log z₁.im
    let y₂ : ℝ := Real.log z₂.im
    let γ : ℝ → UpperHalfPlane := fun t =>
      UpperHalfPlane.mk ⟨z₁.re, Real.exp ((1 - t) * y₁ + t * y₂)⟩ (Real.exp_pos _)
    have hγ_eq : γ = (fun y => UpperHalfPlane.mk ⟨z₁.re, Real.exp y⟩ (Real.exp_pos _)) ∘
        (fun t => (1 - t) * y₁ + t * y₂) := rfl
    have hcont : Continuous γ := by
      rw [hγ_eq]
      exact (UpperHalfPlane.isometry_vertical_line z₁.re).continuous.comp (by continuity)
    have h0 : γ 0 = z₁ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [γ, y₁, Real.exp_log z₁.im_pos]
    have h1 : γ 1 = z₂ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [γ, y₂, hre, Real.exp_log z₂.im_pos]
    have hdist : ∀ s t : ℝ, dist (γ s) (γ t) = |s - t| * dist z₁ z₂ := by
      intro s t
      have h1' : dist (γ s) (γ t) = |((1 - s) * y₁ + s * y₂) - ((1 - t) * y₁ + t * y₂)| :=
        (UpperHalfPlane.isometry_vertical_line z₁.re).dist_eq _ _
      have h01 : dist z₁ z₂ = |y₁ - y₂| := by
        rw [← h0, ← h1, (UpperHalfPlane.isometry_vertical_line z₁.re).dist_eq]
        simp [Real.dist_eq]
      rw [h1', h01]
      have hlin : ((1 - s) * y₁ + s * y₂) - ((1 - t) * y₁ + t * y₂) = (s - t) * (y₂ - y₁) := by
        ring
      rw [hlin, abs_mul, abs_sub_comm y₂ y₁]
    exact ⟨γ, hcont, h0, h1, hdist, fun t _ => hz₁⟩
  · let xc : ℝ := ((z₁.re ^ 2 + z₁.im ^ 2) - (z₂.re ^ 2 + z₂.im ^ 2)) / (2 * (z₁.re - z₂.re))
    let rSq : ℝ := (z₁.re - xc) ^ 2 + z₁.im ^ 2
    have hrSq_pos : 0 < rSq := by dsimp [rSq]; nlinarith [sq_pos_of_pos z₁.im_pos]
    have hrSq2 : (z₂.re - xc) ^ 2 + z₂.im ^ 2 = rSq := by
      have hden : 2 * (z₁.re - z₂.re) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hre)
      have hxc : xc * (2 * (z₁.re - z₂.re)) =
          (z₁.re ^ 2 + z₁.im ^ 2) - (z₂.re ^ 2 + z₂.im ^ 2) := div_mul_cancel₀ _ hden
      dsimp [rSq]
      have hsq : ((z₂.re - xc) ^ 2 + z₂.im ^ 2) - ((z₁.re - xc) ^ 2 + z₁.im ^ 2) =
          xc * (2 * (z₁.re - z₂.re)) - ((z₁.re ^ 2 + z₁.im ^ 2) - (z₂.re ^ 2 + z₂.im ^ 2)) := by
        ring
      linarith
    let R : ℝ := Real.sqrt rSq
    have hR : 0 < R := Real.sqrt_pos.mpr hrSq_pos
    have hR2 : R ^ 2 = rSq := Real.sq_sqrt hrSq_pos.le
    let g : GL (Fin 2) ℝ := mkGL2 1 (-(xc + R)) 1 (-(xc - R)) (by linarith)
    have hg_det : 0 < g.det.val := by rw [mkGL2_det_val]; linarith
    have hre_zero : ∀ u : UpperHalfPlane, (u.re - xc) ^ 2 + u.im ^ 2 = rSq → (g • u).re = 0 := by
      intro u hu
      have hcoe : ((g • u : UpperHalfPlane) : ℂ) =
          (((u : ℂ) - xc) - R) / (((u : ℂ) - xc) + R) := by
        rw [UpperHalfPlane.coe_smul_of_det_pos hg_det]
        simp only [UpperHalfPlane.num, UpperHalfPlane.denom, g, mkGL2_apply_00, mkGL2_apply_01,
          mkGL2_apply_10, mkGL2_apply_11]
        push_cast; ring
      have hden : (((u : ℂ) - xc) + R) ≠ 0 := by
        intro h0
        have him : ((((u : ℂ) - xc) + R)).im = 0 := by rw [h0]; simp
        simp at him
        linarith [u.im_pos]
      rw [← UpperHalfPlane.coe_re, hcoe, Complex.div_re]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, UpperHalfPlane.coe_re,
        Complex.sub_im, Complex.add_im, Complex.ofReal_im, UpperHalfPlane.coe_im, sub_zero,
        add_zero]
      have hnum : (u.re - xc - R) * (u.re - xc + R) + u.im * u.im = 0 := by
        nlinarith
      rw [← add_div, hnum, zero_div]
    let w₁ : UpperHalfPlane := g • z₁
    let w₂ : UpperHalfPlane := g • z₂
    have hw₁_re : w₁.re = 0 := hre_zero z₁ rfl
    have hw₂_re : w₂.re = 0 := hre_zero z₂ hrSq2
    let y₁ : ℝ := Real.log w₁.im
    let y₂ : ℝ := Real.log w₂.im
    let v : ℝ → UpperHalfPlane := fun t =>
      UpperHalfPlane.mk ⟨0, Real.exp ((1 - t) * y₁ + t * y₂)⟩ (Real.exp_pos _)
    let γ : ℝ → UpperHalfPlane := fun t => g⁻¹ • v t
    have hv_cont : Continuous v := by
      have : v = (fun y => UpperHalfPlane.mk ⟨0, Real.exp y⟩ (Real.exp_pos _)) ∘
          (fun t => (1 - t) * y₁ + t * y₂) := rfl
      rw [this]
      exact (UpperHalfPlane.isometry_vertical_line 0).continuous.comp (by continuity)
    have hcont : Continuous γ := (isometry_gl2_smul g⁻¹).continuous.comp hv_cont
    have hv0 : v 0 = w₁ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [v, y₁, hw₁_re, Real.exp_log w₁.im_pos]
    have hv1 : v 1 = w₂ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [v, y₂, hw₂_re, Real.exp_log w₂.im_pos]
    have h0 : γ 0 = z₁ := by simp [γ, hv0, w₁]
    have h1 : γ 1 = z₂ := by simp [γ, hv1, w₂]
    have hdist : ∀ s t : ℝ, dist (γ s) (γ t) = |s - t| * dist z₁ z₂ := by
      intro s t
      have h1' : dist (γ s) (γ t) = |((1 - s) * y₁ + s * y₂) - ((1 - t) * y₁ + t * y₂)| := by
        rw [(isometry_gl2_smul g⁻¹).dist_eq]
        exact (UpperHalfPlane.isometry_vertical_line 0).dist_eq _ _
      have h01 : dist z₁ z₂ = |y₁ - y₂| := by
        rw [← h0, ← h1, (isometry_gl2_smul g⁻¹).dist_eq,
          (UpperHalfPlane.isometry_vertical_line 0).dist_eq]
        simp [Real.dist_eq]
      rw [h1', h01]
      have hlin : ((1 - s) * y₁ + s * y₂) - ((1 - t) * y₁ + t * y₂) = (s - t) * (y₂ - y₁) := by
        ring
      rw [hlin, abs_mul, abs_sub_comm y₂ y₁]
    have hre_formula : ∀ (u : ℝ) (hu : 0 < u),
        (g⁻¹ • UpperHalfPlane.mk ⟨0, u⟩ hu).re = xc + R * (1 - u ^ 2) / (1 + u ^ 2) := by
      intro u hu
      let pt : UpperHalfPlane := UpperHalfPlane.mk ⟨xc + R * (1 - u ^ 2) / (1 + u ^ 2),
        2 * R * u / (1 + u ^ 2)⟩ (by positivity)
      have hgw : g • pt = UpperHalfPlane.mk ⟨0, u⟩ hu := by
        apply UpperHalfPlane.ext
        rw [UpperHalfPlane.coe_smul_of_det_pos hg_det]
        have hden : UpperHalfPlane.denom g pt ≠ 0 := UpperHalfPlane.denom_ne_zero g pt
        simp only [UpperHalfPlane.num, UpperHalfPlane.denom, g, mkGL2_apply_00, mkGL2_apply_01,
          mkGL2_apply_10, mkGL2_apply_11, pt] at hden ⊢
        have hu1 : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
        rw [div_eq_iff hden]
        apply Complex.ext
        · simp; field_simp; ring
        · simp; field_simp; ring
      have heq_pt : g⁻¹ • UpperHalfPlane.mk ⟨0, u⟩ hu = pt := by
        rw [← hgw, inv_smul_smul]
      rw [heq_pt]; rfl
    have hre_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).re ≤ 1 / 2 := by
      intro t ht
      have h0_re := hre_formula (Real.exp y₁) (Real.exp_pos y₁)
      have h1_re := hre_formula (Real.exp y₂) (Real.exp_pos y₂)
      have hv0' : UpperHalfPlane.mk ⟨0, Real.exp y₁⟩ (Real.exp_pos y₁) = v 0 := by
        apply UpperHalfPlane.ext; apply Complex.ext <;> simp [v]
      have hv1' : UpperHalfPlane.mk ⟨0, Real.exp y₂⟩ (Real.exp_pos y₂) = v 1 := by
        apply UpperHalfPlane.ext; apply Complex.ext <;> simp [v]
      rw [hv0', show g⁻¹ • v 0 = γ 0 from rfl, h0] at h0_re
      rw [hv1', show g⁻¹ • v 1 = γ 1 from rfl, h1] at h1_re
      have hγ_re : (γ t).re = xc + R * (1 - (Real.exp ((1 - t) * y₁ + t * y₂)) ^ 2) /
          (1 + (Real.exp ((1 - t) * y₁ + t * y₂)) ^ 2) :=
        hre_formula _ (Real.exp_pos _)
      have hmono : ∀ a b : ℝ, a ≤ b →
          xc + R * (1 - (Real.exp b) ^ 2) / (1 + (Real.exp b) ^ 2) ≤
            xc + R * (1 - (Real.exp a) ^ 2) / (1 + (Real.exp a) ^ 2) := by
        intro a b hab
        have hea : 0 < Real.exp a := Real.exp_pos a
        have heb : 0 < Real.exp b := Real.exp_pos b
        have heab : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
        have hsq : (Real.exp a) ^ 2 ≤ (Real.exp b) ^ 2 := by nlinarith
        have hd1 : 0 < 1 + (Real.exp a) ^ 2 := by positivity
        have hd2 : 0 < 1 + (Real.exp b) ^ 2 := by positivity
        rw [add_le_add_iff_left, div_le_div_iff₀ hd2 hd1]
        nlinarith
      rcases le_total y₁ y₂ with hy12 | hy21
      · have hy_ge : y₁ ≤ (1 - t) * y₁ + t * y₂ := by nlinarith [ht.1, ht.2]
        have := hmono y₁ _ hy_ge
        linarith
      · have hy_ge : y₂ ≤ (1 - t) * y₁ + t * y₂ := by nlinarith [ht.1, ht.2]
        have := hmono y₂ _ hy_ge
        linarith
    exact ⟨γ, hcont, h0, h1, hdist, hre_bound⟩

private lemma piecewise_isometry_lipschitz {n : ℕ} (gs : Fin n → GL (Fin 2) ℝ)
    {γ : ℝ → UpperHalfPlane} {f : ℝ → UpperHalfPlane} {L : ℝ} (hL : 0 ≤ L)
    (hf_cont : ContinuousOn f (Set.Icc 0 1))
    (hγ_dist : ∀ s t : ℝ, dist (γ s) (γ t) = |s - t| * L)
    (hcover : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ i : Fin n, f t = gs i • γ t) :
    dist (f 0) (f 1) ≤ L := by
  classical
  have h_eps : ∀ ε : ℝ, 0 < ε → dist (f 0) (f 1) ≤ L + ε := by
    intro ε hε
    let S : Set ℝ := { t ∈ Set.Icc (0 : ℝ) 1 | dist (f 0) (f t) ≤ (L + ε) * t }
    have hS_nonempty : S.Nonempty := ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by simp⟩⟩
    have hS_bdd : BddAbove S := ⟨1, fun _ ht => ht.1.2⟩
    have hS_closed : IsClosed S := by
      have hdist_cont : ContinuousOn (fun t => dist (f 0) (f t)) (Set.Icc 0 1) :=
        (continuous_const.dist continuous_id).continuousOn.comp hf_cont (Set.mapsTo_image _ _)
      have hlin_cont : ContinuousOn (fun t : ℝ => (L + ε) * t) (Set.Icc 0 1) :=
        (continuous_const.mul continuous_id).continuousOn
      exact isClosed_Icc.isClosed_le hdist_cont hlin_cont
    let t₀ := sSup S
    have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_nonempty hS_bdd
    by_cases ht₁ : t₀ = 1
    · have := ht₀_mem.2
      rw [ht₁, mul_one] at this
      exact this
    · exfalso
      have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 ht₁
      let bad : Finset (Fin n) :=
        (Finset.univ : Finset (Fin n)).filter (fun i => f t₀ ≠ gs i • γ t₀)
      have hopen_bad : ∀ i ∈ bad, ∃ δ : ℝ, 0 < δ ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ → f t ≠ gs i • γ t := by
        intro i hi
        have hne : f t₀ ≠ gs i • γ t₀ := (Finset.mem_filter.mp hi).2
        have hgi_cont : ContinuousOn (fun t => gs i • γ t) (Set.Icc 0 1) := by
          have hγ_cont : Continuous γ := by
            rw [continuous_iff_continuousAt]
            intro s
            rw [Metric.continuousAt_iff]
            intro η hη
            refine ⟨η / (L + 1), by positivity, fun {t} ht => ?_⟩
            rw [Real.dist_eq] at ht
            rw [hγ_dist]
            have hL1 : L < L + 1 := by linarith
            calc |t - s| * L ≤ |t - s| * (L + 1) :=
                  mul_le_mul_of_nonneg_left hL1.le (abs_nonneg _)
              _ < (η / (L + 1)) * (L + 1) :=
                  mul_lt_mul_of_pos_right ht (by positivity)
              _ = η := div_mul_cancel₀ η (by positivity)
          exact (isometry_gl2_smul (gs i)).continuous.continuousOn.comp hγ_cont.continuousOn
            (Set.mapsTo_image _ _)
        have hclosed : IsClosed { t ∈ Set.Icc (0 : ℝ) 1 | dist (f t) (gs i • γ t) ≤ 0 } :=
          isClosed_Icc.isClosed_le (continuous_dist.comp_continuousOn (hf_cont.prodMk hgi_cont))
            continuousOn_const
        have hopen := hclosed.isOpen_compl
        rw [Metric.isOpen_iff] at hopen
        obtain ⟨δ, hδ, hball⟩ := hopen t₀ (by simp [hne])
        refine ⟨δ, hδ, fun t ht hlt hft => ?_⟩
        have hmem_ball : t ∈ Metric.ball t₀ δ := by rwa [Metric.mem_ball, Real.dist_eq]
        exact hball hmem_ball ⟨ht, by simp [hft]⟩
      choose δ_fn hδ_pos hδ_prop using hopen_bad
      let δ₀ : ℝ :=
        if hne_b : bad.Nonempty then
          bad.attach.inf' (Finset.attach_nonempty_iff.mpr hne_b) (fun x => δ_fn x.1 x.2)
        else 1
      have hδ₀_pos : 0 < δ₀ := by
        dsimp [δ₀]
        split_ifs with hne_b
        · exact (Finset.lt_inf'_iff _).mpr (fun x _ => hδ_pos x.1 x.2)
        · exact zero_lt_one
      let t₁ : ℝ := t₀ + min ((1 - t₀) / 2) (δ₀ / 2)
      have ht₁_gt : t₀ < t₁ := by
        have : 0 < min ((1 - t₀) / 2) (δ₀ / 2) := lt_min (by linarith) (by linarith)
        linarith
      have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by linarith [ht₀_mem.1.1], ?_⟩
        have hmin : min ((1 - t₀) / 2) (δ₀ / 2) ≤ (1 - t₀) / 2 := min_le_left _ _
        linarith
      have ht₁_lt_δ : |t₁ - t₀| < δ₀ := by
        have hmin : min ((1 - t₀) / 2) (δ₀ / 2) ≤ δ₀ / 2 := min_le_right _ _
        rw [abs_of_pos (sub_pos.mpr ht₁_gt)]
        linarith
      obtain ⟨i₁, hi₁⟩ := hcover t₁ ht₁_mem
      have hi₁_eq : f t₀ = gs i₁ • γ t₀ := by
        by_contra hne
        have hmem_bad : i₁ ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hne⟩
        have hne_b : bad.Nonempty := ⟨i₁, hmem_bad⟩
        have hmem_att : (⟨i₁, hmem_bad⟩ : { x // x ∈ bad }) ∈ bad.attach :=
          Finset.mem_attach _ _
        have hδ_le : δ₀ ≤ δ_fn i₁ hmem_bad := by
          dsimp [δ₀]
          rw [dite_eq_left hne_b]
          exact Finset.inf'_le _ hmem_att
        exact hδ_prop i₁ hmem_bad t₁ ht₁_mem (lt_of_lt_of_le ht₁_lt_δ hδ_le) hi₁
      have hstep : dist (f t₀) (f t₁) ≤ (L + ε) * (t₁ - t₀) := by
        rw [hi₁_eq, hi₁, (isometry_gl2_smul (gs i₁)).dist_eq, hγ_dist,
          abs_of_neg (sub_neg.mpr ht₁_gt), neg_sub]
        nlinarith
      have ht₁_S : t₁ ∈ S := by
        refine ⟨ht₁_mem, ?_⟩
        calc dist (f 0) (f t₁) ≤ dist (f 0) (f t₀) + dist (f t₀) (f t₁) := dist_triangle _ _ _
          _ ≤ (L + ε) * t₀ + (L + ε) * (t₁ - t₀) := add_le_add ht₀_mem.2 hstep
          _ = (L + ε) * t₁ := by ring
      exact not_lt_of_ge (le_csSup hS_bdd ht₁_S) ht₁_gt
  exact le_of_forall_pos_le_add h_eps

/-! ### Lemma 1 (`lm:non increasing`): Hyperbolic non-expansion of `W_L`, `W_M`, `W_R` on `Sigma` -/

theorem dist_W_L_le {z₁ z₂ : UpperHalfPlane} (hz₁ : z₁ ∈ Sigma) (hz₂ : z₂ ∈ Sigma) :
    dist (W_L z₁) (W_L z₂) ≤ dist z₁ z₂ := by
  obtain ⟨γ, hγ_cont, h0, h1, hdist, _⟩ := exists_geodesic_segment hz₁.1 hz₂.1
  let gs : Fin 6 → GL (Fin 2) ℝ := ![gL1a, gL1b, gL2b, gL2a, gL3a, gL3b]
  have h := piecewise_isometry_lipschitz gs dist_nonneg
    ((continuous_W_L.comp hγ_cont).continuousOn)
    hdist (fun t _ => by
      dsimp [W_L]
      split_ifs
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩)
  simpa [h0, h1] using h

theorem dist_W_M_le {z₁ z₂ : UpperHalfPlane} (hz₁ : z₁ ∈ Sigma) (hz₂ : z₂ ∈ Sigma) :
    dist (W_M z₁) (W_M z₂) ≤ dist z₁ z₂ := by
  obtain ⟨γ, hγ_cont, h0, h1, hdist, hre⟩ := exists_geodesic_segment hz₁.1 hz₂.1
  let gs : Fin 3 → GL (Fin 2) ℝ := ![gM1, gM3, gM2]
  have h := piecewise_isometry_lipschitz gs dist_nonneg
    (continuousOn_W_M_half.comp hγ_cont.continuousOn (fun t ht => hre t ht))
    hdist (fun t _ => by
      dsimp [W_M]
      split_ifs
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩)
  simpa [h0, h1] using h

theorem dist_W_R_le {z₁ z₂ : UpperHalfPlane} (hz₁ : z₁ ∈ Sigma) (hz₂ : z₂ ∈ Sigma) :
    dist (W_R z₁) (W_R z₂) ≤ dist z₁ z₂ := by
  obtain ⟨γ, hγ_cont, h0, h1, hdist, _⟩ := exists_geodesic_segment hz₁.1 hz₂.1
  let gs : Fin 2 → GL (Fin 2) ℝ := ![gR1, gR2]
  have h := piecewise_isometry_lipschitz gs dist_nonneg
    (continuous_W_R.continuousOn.comp hγ_cont.continuousOn (Set.mapsTo_image _ _))
    hdist (fun t _ => by
      dsimp [W_R]
      split_ifs
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩)
  simpa [h0, h1] using h

/-! ### Periodic cycle `{ω₁, ω₂, ω₃}` and forward invariance of `C₁ ∪ C₂ ∪ C₃` -/

private lemma norm_sub_rat_sq (z : UpperHalfPlane) (r : ℝ) :
    ‖(z : ℂ) - (r : ℂ)‖ ^ 2 = (z.re - r) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

private lemma ext_of_div {w target : UpperHalfPlane} {num den : ℂ}
    (hw : (w : ℂ) = num / den) (hden : den ≠ 0) (heq : num = (target : ℂ) * den) :
    w = target := by
  apply UpperHalfPlane.ext
  rw [hw, div_eq_iff hden]
  exact heq

private lemma sqrt2_div_three_sq : (Real.sqrt 2 / 3) ^ 2 = 2 / 9 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma sqrt2_div_six_sq : (Real.sqrt 2 / 6) ^ 2 = 1 / 18 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma sqrt2_div_nine_sq : (Real.sqrt 2 / 9) ^ 2 = 2 / 81 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma W_L_omega1 : W_L omega1 = omega1 := by
  have h1 : 1 / 3 ≤ ‖(omega1 : ℂ)‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), coe_norm_sq, omega1_re, omega1_im]
    linarith [sqrt2_div_three_sq]
  have h3 : 1 / 6 ≤ omega1.re := by simp; norm_num
  have h2 : 1 / 3 < ‖(omega1 : ℂ) - 1 / 3‖ := by
    have hsub : ‖(omega1 : ℂ) - 1 / 3‖ ^ 2 = (omega1.re - 1 / 3) ^ 2 + omega1.im ^ 2 := by
      simpa using norm_sub_rat_sq omega1 (1 / 3)
    rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _), hsub, omega1_re, omega1_im]
    linarith [sqrt2_div_three_sq]
  refine ext_of_div (coe_W_L_1b h1 h3 h2)
    (mul_ne_zero (by norm_num) (star_ne_zero.mpr (coe_ne_zero omega1))) ?_
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp; nlinarith

lemma W_M_omega1 : W_M omega1 = omega1 := by
  have h1 : 1 / 3 ≤ ‖(omega1 : ℂ) - 1 / 3‖ := by
    have hsub : ‖(omega1 : ℂ) - 1 / 3‖ ^ 2 = (omega1.re - 1 / 3) ^ 2 + omega1.im ^ 2 := by
      simpa using norm_sub_rat_sq omega1 (1 / 3)
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), hsub, omega1_re, omega1_im]
    linarith [sqrt2_div_three_sq]
  have hden : 2 - 3 * (omega1 : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  refine ext_of_div (coe_W_M_of_ge h1) hden ?_
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp <;> nlinarith

lemma W_R_omega1 : W_R omega1 = omega2 := by
  have h : 1 / 3 < ‖(omega1 : ℂ) - 2 / 3‖ := by
    have hsub : ‖(omega1 : ℂ) - 2 / 3‖ ^ 2 = (omega1.re - 2 / 3) ^ 2 + omega1.im ^ 2 := by
      simpa using norm_sub_rat_sq omega1 (2 / 3)
    rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _), hsub, omega1_re, omega1_im]
    linarith [sqrt2_div_three_sq]
  refine ext_of_div (coe_W_R_of_gt h)
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (coe_ne_one omega1).symm)) ?_
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp <;> nlinarith

lemma W_L_omega2 : W_L omega2 = omega1 := by
  have h1 : 1 / 3 ≤ ‖(omega2 : ℂ)‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), coe_norm_sq, omega2_re, omega2_im]
    linarith [sqrt2_div_six_sq]
  have h3 : 1 / 6 ≤ omega2.re := by simp; norm_num
  have h2 : ‖(omega2 : ℂ) - 1 / 3‖ ≤ 1 / 3 := by
    have hsub : ‖(omega2 : ℂ) - 1 / 3‖ ^ 2 = (omega2.re - 1 / 3) ^ 2 + omega2.im ^ 2 := by
      simpa using norm_sub_rat_sq omega2 (1 / 3)
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), hsub, omega2_re, omega2_im]
    linarith [sqrt2_div_six_sq]
  refine ext_of_div (coe_W_L_1a h1 h3 h2)
    (mul_ne_zero (by norm_num) (coe_ne_zero omega2)) ?_
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp <;> nlinarith

lemma W_M_omega2 : W_M omega2 = omega1 := by
  have h1 : ‖(omega2 : ℂ) - 1 / 3‖ < 1 / 3 := by
    have hsub : ‖(omega2 : ℂ) - 1 / 3‖ ^ 2 = (omega2.re - 1 / 3) ^ 2 + omega2.im ^ 2 := by
      simpa using norm_sub_rat_sq omega2 (1 / 3)
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), hsub, omega2_re, omega2_im]
    linarith [sqrt2_div_six_sq]
  have h2 : 1 / 3 < ‖(omega2 : ℂ) - 2 / 3‖ := by
    have hsub : ‖(omega2 : ℂ) - 2 / 3‖ ^ 2 = (omega2.re - 2 / 3) ^ 2 + omega2.im ^ 2 := by
      simpa using norm_sub_rat_sq omega2 (2 / 3)
    rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _), hsub, omega2_re, omega2_im]
    linarith [sqrt2_div_six_sq]
  have hden : 3 * star (omega2 : ℂ) - 2 ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  refine ext_of_div (coe_W_M_of_mid h1 h2) hden ?_
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp <;> nlinarith

lemma W_R_omega2 : W_R omega2 = omega3 := by
  have h : 1 / 3 < ‖(omega2 : ℂ) - 2 / 3‖ := by
    have hsub : ‖(omega2 : ℂ) - 2 / 3‖ ^ 2 = (omega2.re - 2 / 3) ^ 2 + omega2.im ^ 2 := by
      simpa using norm_sub_rat_sq omega2 (2 / 3)
    rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _), hsub, omega2_re, omega2_im]
    linarith [sqrt2_div_six_sq]
  refine ext_of_div (coe_W_R_of_gt h)
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (coe_ne_one omega2).symm)) ?_
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp <;> nlinarith

lemma W_L_omega3 : W_L omega3 = omega2 := by
  have h1 : 1 / 3 ≤ ‖(omega3 : ℂ)‖ := by
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), coe_norm_sq, omega3_re, omega3_im]
    linarith [sqrt2_div_nine_sq]
  have h3 : 1 / 6 ≤ omega3.re := by simp; norm_num
  have h2 : ‖(omega3 : ℂ) - 1 / 3‖ ≤ 1 / 3 := by
    have hsub : ‖(omega3 : ℂ) - 1 / 3‖ ^ 2 = (omega3.re - 1 / 3) ^ 2 + omega3.im ^ 2 := by
      simpa using norm_sub_rat_sq omega3 (1 / 3)
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), hsub, omega3_re, omega3_im]
    linarith [sqrt2_div_nine_sq]
  refine ext_of_div (coe_W_L_1a h1 h3 h2)
    (mul_ne_zero (by norm_num) (coe_ne_zero omega3)) ?_
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp <;> nlinarith

lemma W_M_omega3 : W_M omega3 = omega1 := by
  have h1 : ‖(omega3 : ℂ) - 1 / 3‖ < 1 / 3 := by
    have hsub : ‖(omega3 : ℂ) - 1 / 3‖ ^ 2 = (omega3.re - 1 / 3) ^ 2 + omega3.im ^ 2 := by
      simpa using norm_sub_rat_sq omega3 (1 / 3)
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), hsub, omega3_re, omega3_im]
    linarith [sqrt2_div_nine_sq]
  have h2 : ‖(omega3 : ℂ) - 2 / 3‖ ≤ 1 / 3 := by
    have hsub : ‖(omega3 : ℂ) - 2 / 3‖ ^ 2 = (omega3.re - 2 / 3) ^ 2 + omega3.im ^ 2 := by
      simpa using norm_sub_rat_sq omega3 (2 / 3)
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), hsub, omega3_re, omega3_im]
    linarith [sqrt2_div_nine_sq]
  apply UpperHalfPlane.ext
  rw [coe_W_M_of_le h1 h2]
  apply Complex.ext
  · simp; norm_num
  · simp; ring

lemma W_R_omega3 : W_R omega3 = omega3 := by
  have h : ‖(omega3 : ℂ) - 2 / 3‖ ≤ 1 / 3 := by
    have hsub : ‖(omega3 : ℂ) - 2 / 3‖ ^ 2 = (omega3.re - 2 / 3) ^ 2 + omega3.im ^ 2 := by
      simpa using norm_sub_rat_sq omega3 (2 / 3)
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), hsub, omega3_re, omega3_im]
    linarith [sqrt2_div_nine_sq]
  have hden : 3 * star (omega3 : ℂ) - 3 ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  refine ext_of_div (coe_W_R_of_le h) hden ?_
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp <;> nlinarith

lemma W_L_mem_CUnion {z : UpperHalfPlane} (hz : z ∈ Sigma) (hc : z ∈ CUnion) :
    W_L z ∈ CUnion := by
  rcases hc with (hc1 | hc2) | hc3
  · left; left
    rw [C1, Metric.mem_closedBall, ← W_L_omega1]
    exact (dist_W_L_le hz omega1_mem_sigma).trans hc1
  · left; left
    rw [C1, Metric.mem_closedBall, ← W_L_omega2]
    exact (dist_W_L_le hz omega2_mem_sigma).trans hc2
  · left; right
    rw [C2, Metric.mem_closedBall, ← W_L_omega3]
    exact (dist_W_L_le hz omega3_mem_sigma).trans hc3

lemma W_M_mem_CUnion {z : UpperHalfPlane} (hz : z ∈ Sigma) (hc : z ∈ CUnion) :
    W_M z ∈ CUnion := by
  rcases hc with (hc1 | hc2) | hc3
  · left; left
    rw [C1, Metric.mem_closedBall, ← W_M_omega1]
    exact (dist_W_M_le hz omega1_mem_sigma).trans hc1
  · left; left
    rw [C1, Metric.mem_closedBall, ← W_M_omega2]
    exact (dist_W_M_le hz omega2_mem_sigma).trans hc2
  · left; left
    rw [C1, Metric.mem_closedBall, ← W_M_omega3]
    exact (dist_W_M_le hz omega3_mem_sigma).trans hc3

lemma W_R_mem_CUnion {z : UpperHalfPlane} (hz : z ∈ Sigma) (hc : z ∈ CUnion) :
    W_R z ∈ CUnion := by
  rcases hc with (hc1 | hc2) | hc3
  · left; right
    rw [C2, Metric.mem_closedBall, ← W_R_omega1]
    exact (dist_W_R_le hz omega1_mem_sigma).trans hc1
  · right
    rw [C3, Metric.mem_closedBall, ← W_R_omega2]
    exact (dist_W_R_le hz omega2_mem_sigma).trans hc2
  · right
    rw [C3, Metric.mem_closedBall, ← W_R_omega3]
    exact (dist_W_R_le hz omega3_mem_sigma).trans hc3

theorem orbit_subset_CUnion {z : UpperHalfPlane} (hz : z ∈ Sigma) (hc : z ∈ CUnion) :
    orbit z ⊆ CUnion := by
  intro w hw
  induction hw with
  | refl => exact hc
  | tail hw' hstep ih =>
    have hw'_sig : _ ∈ Sigma := orbit_subset_sigma hz hw'
    rcases hstep with rfl | rfl | rfl
    · exact W_L_mem_CUnion hw'_sig ih
    · exact W_M_mem_CUnion hw'_sig ih
    · exact W_R_mem_CUnion hw'_sig ih

private lemma orbit_subset_omega_set {z : UpperHalfPlane}
    (hz : z ∈ ({omega1, omega2, omega3} : Set UpperHalfPlane)) :
    orbit z ⊆ ({omega1, omega2, omega3} : Set UpperHalfPlane) := by
  intro w hw
  induction hw with
  | refl => exact hz
  | tail _ hstep ih =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ih ⊢
    rcases ih with rfl | rfl | rfl
    · rcases hstep with rfl | rfl | rfl
      · left; exact W_L_omega1
      · left; exact W_M_omega1
      · right; left; exact W_R_omega1
    · rcases hstep with rfl | rfl | rfl
      · left; exact W_L_omega2
      · left; exact W_M_omega2
      · right; right; exact W_R_omega2
    · rcases hstep with rfl | rfl | rfl
      · right; left; exact W_L_omega3
      · left; exact W_M_omega3
      · right; right; exact W_R_omega3

/-- Exact periodic LE3 orbit `Γ_{ω₁} = {ω₁, ω₂, ω₃}` (`Manuscript.tex:111–114`). -/
theorem orbit_omega1_eq : orbit omega1 = {omega1, omega2, omega3} := by
  apply Set.Subset.antisymm (orbit_subset_omega_set (by simp))
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact self_mem_orbit omega1
  · exact W_R_omega1 ▸ wR_mem_orbit (self_mem_orbit omega1)
  · exact W_R_omega2 ▸ wR_mem_orbit (W_R_omega1 ▸ wR_mem_orbit (self_mem_orbit omega1))

/-- Exact periodic LE3 orbit `Γ_{ω₂} = {ω₁, ω₂, ω₃}` (`Manuscript.tex:111–114`). -/
theorem orbit_omega2_eq : orbit omega2 = {omega1, omega2, omega3} := by
  apply Set.Subset.antisymm (orbit_subset_omega_set (by simp))
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact W_L_omega2 ▸ wL_mem_orbit (self_mem_orbit omega2)
  · exact self_mem_orbit omega2
  · exact W_R_omega2 ▸ wR_mem_orbit (self_mem_orbit omega2)

/-- Exact periodic LE3 orbit `Γ_{ω₃} = {ω₁, ω₂, ω₃}` (`Manuscript.tex:111–114`). -/
theorem orbit_omega3_eq : orbit omega3 = {omega1, omega2, omega3} := by
  apply Set.Subset.antisymm (orbit_subset_omega_set (by simp))
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact W_M_omega3 ▸ wM_mem_orbit (self_mem_orbit omega3)
  · exact W_L_omega3 ▸ wL_mem_orbit (self_mem_orbit omega3)
  · exact self_mem_orbit omega3

end Papers.arxiv_2505_03749
