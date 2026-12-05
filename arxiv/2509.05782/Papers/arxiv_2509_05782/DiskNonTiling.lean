module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis,
"Fuglede's conjecture on orthogonal bases of exponentials", arXiv:2509.05782 (v1),
https://arxiv.org/abs/2509.05782v1. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2509_05782/README.md.
-/

public import Papers.arxiv_2509_05782.Disk

/-!
# Non-Tiling of Euclidean Balls and Dimension-One Sharpness (`arXiv:2509.05782`, §5)

Formalizes the translational non-tiling theorems of Section 5 (`mk.tex` line 285) and the
accompanying dimension $d = 1$ sharpness witnesses for Mihail N. Kolountzakis, *Fuglede's
conjecture on orthogonal bases of exponentials* (`arXiv:2509.05782v1`):

1. **Non-tiling of Euclidean balls and the planar disk** ($d \ge 2$ and $d = 2$, `mk.tex`
   line 285):
   A direct boundary-curvature parallelogram-law argument shows that no open or closed Euclidean
   ball of positive radius in $\mathbb{R}^d$ ($d \ge 2$) — and in particular the planar unit disk
   — can tile $\mathbb{R}^d$ by translations.
2. **Dimension sharpness ($d = 1$)**:
   In dimension $d = 1$, the open unit ball $(-1, 1)$ both tiles $\mathbb{R}^1$ by translations
   (`isTranslationalTile_unitBall_dim_one`) and is a spectral set
   (`isSpectralSet_unitBall_dim_one`) with exponential orthogonal basis
   $\frac{1}{2}\mathbb{Z}$ (`isExponentialOrthogonalBasis_unitBall_dim_one`) having positive
   upper ball counting density (`hasPositiveUpperBallCountingDensity_half_zLatticeVec_dim_one`).

See `Papers/arxiv_2509_05782/Disk.lean` for the non-spectrality and zero counting density
results of Section 5 (`mk.tex`, lines 287–325).

## Main declarations

In `namespace Papers.arxiv_2509_05782`:
* **Non-tiling of balls and the planar disk**:
  `not_isTranslationalTile_unitBall`,
  `not_isTranslationalTile_closedUnitBall`,
  `not_isTranslationalTile_ball`,
  `not_isTranslationalTile_closedBall`,
  `not_isTranslationalTile_unitDisk`,
  `not_isTranslationalTile_closedUnitDisk`.
* **Dimension-sharpness witnesses (`d = 1`)**:
  `isTranslationalTile_unitBall_dim_one`,
  `isExponentialOrthogonalBasis_unitBall_dim_one`,
  `isSpectralSet_unitBall_dim_one`,
  `hasPositiveUpperBallCountingDensity_half_zLatticeVec_dim_one`.

## Source correspondence

* `mk.tex`, Section 5 (line 285):
  * Line 285 (the disk cannot tile): `not_isTranslationalTile_unitBall`,
    `not_isTranslationalTile_closedUnitBall`, `not_isTranslationalTile_ball`,
    `not_isTranslationalTile_closedBall`, `not_isTranslationalTile_unitDisk`,
    `not_isTranslationalTile_closedUnitDisk`.
* Dimension $d = 1$ sharpness witnesses for Section 5 (`d ≥ 2` hypotheses):
  `isTranslationalTile_unitBall_dim_one`, `isExponentialOrthogonalBasis_unitBall_dim_one`,
  `isSpectralSet_unitBall_dim_one`, `hasPositiveUpperBallCountingDensity_half_zLatticeVec_dim_one`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2509_05782

open Filter Function Metric Set MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace Pointwise Real RealInnerProductSpace Topology

section Helpers

private lemma ball_ae_eq_closedBall {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : R ≠ 0) :
    Metric.ball x₀ R =ᵐ[volume] Metric.closedBall x₀ R := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · exact measure_mono_null (Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall).subset
      measure_empty
  · rw [Metric.closedBall_sdiff_ball]
    exact Measure.addHaar_sphere_of_ne_zero volume x₀ hR

private def scaleCLE (d : ℕ) {R : ℝ} (hR : R ≠ 0) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := fun x ↦ R • x
  invFun := fun x ↦ R⁻¹ • x
  left_inv := fun x ↦ by simp [smul_smul, hR]
  right_inv := fun x ↦ by simp [smul_smul, hR]
  map_add' := fun x y ↦ smul_add R x y
  map_smul' := fun c x ↦ smul_comm R c x
  continuous_toFun := continuous_const_smul R
  continuous_invFun := continuous_const_smul R⁻¹

private lemma scaleCLE_apply {d : ℕ} {R : ℝ} (hR : R ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    scaleCLE d hR x = R • x := rfl

private lemma scaleCLE_symm_apply {d : ℕ} {R : ℝ} (hR : R ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    (scaleCLE d hR).symm x = R⁻¹ • x := rfl

private lemma adjoint_symm_scaleCLE_image {d : ℕ} {R : ℝ} (hR : R ≠ 0)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    (ContinuousLinearMap.adjoint ((scaleCLE d hR).symm :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) '' Λ = R⁻¹ • Λ := by
  have hadj : ContinuousLinearMap.adjoint ((scaleCLE d hR).symm :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      ((scaleCLE d hR).symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [ContinuousLinearEquiv.coe_coe, scaleCLE_symm_apply, real_inner_smul_left,
      real_inner_smul_right]
  rw [hadj]
  ext y
  simp only [Set.mem_image, ContinuousLinearEquiv.coe_coe, scaleCLE_symm_apply, Set.mem_smul_set]

private lemma image_scaleCLE_ball_zero_one {d : ℕ} {R : ℝ} (hR : 0 < R) :
    scaleCLE d hR.ne' '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
  ext y
  simp only [Set.mem_image, Metric.mem_ball, dist_zero_right, scaleCLE_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    nlinarith
  · intro hy
    refine ⟨R⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact (inv_mul_lt_one₀ hR).mpr hy

private lemma vadd_ball_zero {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    x₀ +ᵥ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R = Metric.ball x₀ R := by
  ext y
  simp [vadd_eq_add, Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]

private lemma norm_add_smul_single_sq {d : ℕ} (hd : 2 ≤ d) (a b : ℝ) :
    ‖a • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ) +
        b • EuclideanSpace.single (⟨1, by omega⟩ : Fin d) (1 : ℝ)‖ ^ 2 =
      a ^ 2 + b ^ 2 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have horth : ⟪e₀, e₁⟫_ℝ = 0 := by
    have hne : i₀ ≠ i₁ := by
      intro h
      simpa [i₀, i₁] using congrArg Fin.val h
    simp [e₀, e₁, PiLp.inner_apply, EuclideanSpace.single, hne]
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he₀, he₁,
    mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, horth]
  ring

end Helpers

/-! ### 1. Non-tiling of Euclidean balls and the planar disk -/

section NonTiling

private lemma norm_sq_add_norm_sq_sub {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

private lemma vadd_unitBall_eq_ball {d : ℕ} (t : EuclideanSpace ℝ (Fin d)) :
    t +ᵥ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 = Metric.ball t 1 := by
  ext y
  simp [vadd_eq_add, Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]

private lemma two_le_dist_of_measure_inter_ball_eq_zero {d : ℕ}
    {t₁ t₂ : EuclideanSpace ℝ (Fin d)}
    (hdisj : volume (Metric.ball t₁ 1 ∩ Metric.ball t₂ 1) = 0) :
    2 ≤ dist t₁ t₂ := by
  have hempty : Metric.ball t₁ 1 ∩ Metric.ball t₂ 1 = ∅ :=
    ((isOpen_ball.inter isOpen_ball).measure_eq_zero_iff volume).mp hdisj
  by_contra hlt
  push Not at hlt
  let m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (t₁ + t₂)
  have hm1 : m - t₁ = (1 / 2 : ℝ) • (t₂ - t₁) := by dsimp only [m]; module
  have hm2 : m - t₂ = (1 / 2 : ℝ) • (t₁ - t₂) := by dsimp only [m]; module
  have hd1 : m ∈ Metric.ball t₁ 1 := by
    rw [Metric.mem_ball, dist_eq_norm, hm1, norm_smul, Real.norm_of_nonneg (by positivity),
      ← dist_eq_norm, dist_comm]
    linarith
  have hd2 : m ∈ Metric.ball t₂ 1 := by
    rw [Metric.mem_ball, dist_eq_norm, hm2, norm_smul, Real.norm_of_nonneg (by positivity),
      ← dist_eq_norm]
    linarith
  have hmem : m ∈ Metric.ball t₁ 1 ∩ Metric.ball t₂ 1 := ⟨hd1, hd2⟩
  rw [hempty] at hmem
  exact hmem

private lemma exists_ball_cover_translate {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hcov : volume (Set.univ \ ⋃ t ∈ T, t +ᵥ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = 0)
    (p : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∃ t ∈ T, ∃ x ∈ Metric.ball p r, x ∈ Metric.ball t 1 := by
  have hpos : 0 < volume (Metric.ball p r) := measure_ball_pos volume p hr
  have hne : ((Metric.ball p r) ∩ ⋃ t ∈ T, t +ᵥ
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
    by_contra hemp
    apply hpos.ne'
    refine measure_mono_null
      (t := Set.univ \ ⋃ t ∈ T, t +ᵥ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      (fun x hx ↦ ⟨Set.mem_univ x, fun hm ↦ hemp ⟨x, hx, hm⟩⟩) hcov
  obtain ⟨x, hxp, hxU⟩ := hne
  obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hxU
  rw [vadd_unitBall_eq_ball] at hxt
  exact ⟨t, ht, x, hxp, hxt⟩

/-- **Non-tiling of the unit ball ($d \ge 2$)**: `Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1` does
not tile $\mathbb{R}^d$ by translations. -/
theorem not_isTranslationalTile_unitBall {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsTranslationalTile (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  intro h
  obtain ⟨T, htile⟩ := isTranslationalTile_iff_exists_isTranslationalTileWith.mp h
  have hT_ne : T.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp] at htile
    exact not_isTranslationalTileWith_empty_right _ htile
  obtain ⟨t₀, ht₀⟩ := hT_ne
  let T' : Set (EuclideanSpace ℝ (Fin d)) := (-t₀) +ᵥ T
  have htile' : IsTranslationalTileWith (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) T' :=
    htile.vadd_right (-t₀)
  have h0T' : (0 : EuclideanSpace ℝ (Fin d)) ∈ T' :=
    Set.mem_vadd_set_iff_neg_vadd_mem.mpr (by simpa using ht₀)
  have hsep : ∀ t₁ ∈ T', ∀ t₂ ∈ T', t₁ ≠ t₂ → 2 ≤ dist t₁ t₂ := fun t₁ h₁ t₂ h₂ hne ↦ by
    have hdisj := htile'.measure_inter_eq_zero h₁ h₂ hne
    rw [vadd_unitBall_eq_ball, vadd_unitBall_eq_ball] at hdisj
    exact two_le_dist_of_measure_inter_ball_eq_zero hdisj
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  let δ : ℝ := 1 / 20
  let r : ℝ := 1 / 1000
  let pPos : EuclideanSpace ℝ (Fin d) := e₀ + δ • e₁
  let pNeg : EuclideanSpace ℝ (Fin d) := e₀ + (-δ) • e₁
  have hpPos_sq : ‖pPos‖ ^ 2 = 401 / 400 := by
    have hp : pPos = (1 : ℝ) • e₀ + δ • e₁ := by dsimp only [pPos]; rw [one_smul]
    rw [hp, norm_add_smul_single_sq hd 1 δ]
    dsimp only [δ]
    norm_num
  have hpNeg_sq : ‖pNeg‖ ^ 2 = 401 / 400 := by
    have hp : pNeg = (1 : ℝ) • e₀ + (-δ) • e₁ := by dsimp only [pNeg]; rw [one_smul]
    rw [hp, norm_add_smul_single_sq hd 1 (-δ)]
    dsimp only [δ]
    norm_num
  have hlt_r_sq : (1 + r) ^ 2 < 401 / 400 := by dsimp only [r]; norm_num
  have hpPos_gt : 1 + r < ‖pPos‖ :=
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rw [hpPos_sq]; exact hlt_r_sq)
  have hpNeg_gt : 1 + r < ‖pNeg‖ :=
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rw [hpNeg_sq]; exact hlt_r_sq)
  have hcov' := htile'.measure_univ_sdiff_eq_zero
  have hr_pos : 0 < r := by dsimp only [r]; norm_num
  obtain ⟨tPos, htPos, xPos, hxPos_r, hxPos_1⟩ :=
    exists_ball_cover_translate hcov' pPos hr_pos
  obtain ⟨tNeg, htNeg, xNeg, hxNeg_r, hxNeg_1⟩ :=
    exists_ball_cover_translate hcov' pNeg hr_pos
  have hnot0 : ∀ (p x : EuclideanSpace ℝ (Fin d)), 1 + r < ‖p‖ →
      x ∈ Metric.ball p r → x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro p x hp hxp hx0
    rw [Metric.mem_ball, dist_zero_right] at hx0
    rw [Metric.mem_ball] at hxp
    have htri : ‖p‖ ≤ dist x p + ‖x‖ := by
      simpa [dist_zero_right, dist_comm] using dist_triangle p x 0
    linarith
  have htPos_ne0 : tPos ≠ 0 := by
    rintro rfl
    exact hnot0 pPos xPos hpPos_gt hxPos_r hxPos_1
  have htNeg_ne0 : tNeg ≠ 0 := by
    rintro rfl
    exact hnot0 pNeg xNeg hpNeg_gt hxNeg_r hxNeg_1
  have hnorm_tPos : 2 ≤ ‖tPos‖ := by simpa [dist_zero_right] using hsep tPos htPos 0 h0T' htPos_ne0
  have hnorm_tNeg : 2 ≤ ‖tNeg‖ := by simpa [dist_zero_right] using hsep tNeg htNeg 0 h0T' htNeg_ne0
  have hclose : ∀ t x p : EuclideanSpace ℝ (Fin d), x ∈ Metric.ball p r → x ∈ Metric.ball t 1 →
      ‖p - e₀‖ = δ → 2 ≤ ‖t‖ → dist t ((2 : ℝ) • e₀) < 1 := by
    intro t x p hxp hxt hpe ht2
    rw [Metric.mem_ball] at hxp hxt
    have hte0 : ‖t - e₀‖ < 11 / 10 := by
      rw [← dist_eq_norm]
      calc dist t e₀ ≤ dist t x + dist x p + dist p e₀ := by
            linarith [dist_triangle t x p, dist_triangle t p e₀]
        _ < 1 + r + δ := by rw [dist_comm t x, dist_eq_norm p e₀, hpe]; linarith
        _ < 11 / 10 := by dsimp only [r, δ]; norm_num
    have hpara := norm_sq_add_norm_sq_sub (t - e₀) (-e₀)
    have hsum : (t - e₀) + (-e₀) = t - (2 : ℝ) • e₀ := by module
    have hsub : (t - e₀) - (-e₀) = t := by module
    rw [hsum, hsub, norm_neg, he₀_norm] at hpara
    have hsq_lt : ‖t - (2 : ℝ) • e₀‖ ^ 2 < 1 ^ 2 := by
      have h1 : ‖t - e₀‖ ^ 2 < (11 / 10 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hte0 (norm_nonneg _) two_ne_zero
      have h2 : (4 : ℝ) ≤ ‖t‖ ^ 2 := by nlinarith
      linarith
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq_lt
  have h2tPos : dist tPos ((2 : ℝ) • e₀) < 1 :=
    hclose tPos xPos pPos hxPos_r hxPos_1
      (by
        dsimp only [pPos]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
          he₁_norm, mul_one]) hnorm_tPos
  have h2tNeg : dist tNeg ((2 : ℝ) • e₀) < 1 :=
    hclose tNeg xNeg pNeg hxNeg_r hxNeg_1
      (by
        dsimp only [pNeg]
        rw [add_sub_cancel_left, norm_smul, norm_neg,
          Real.norm_of_nonneg (by positivity), he₁_norm, mul_one]) hnorm_tNeg
  have ht_eq : tPos = tNeg := by
    by_contra hne
    have htri : dist tPos tNeg ≤ dist tPos ((2 : ℝ) • e₀) + dist ((2 : ℝ) • e₀) tNeg :=
      dist_triangle _ _ _
    rw [dist_comm ((2 : ℝ) • e₀) tNeg] at htri
    linarith [hsep tPos htPos tNeg htNeg hne]
  subst ht_eq
  have hptPos : ‖pPos - tPos‖ < 1 + r := by
    rw [← dist_eq_norm]
    have h1 : dist pPos xPos < r := by rw [dist_comm]; exact Metric.mem_ball.mp hxPos_r
    have h2 : dist xPos tPos < 1 := Metric.mem_ball.mp hxPos_1
    exact (dist_triangle pPos xPos tPos).trans_lt (by linarith)
  have hptNeg : ‖pNeg - tPos‖ < 1 + r := by
    rw [← dist_eq_norm]
    have h1 : dist pNeg xNeg < r := by rw [dist_comm]; exact Metric.mem_ball.mp hxNeg_r
    have h2 : dist xNeg tPos < 1 := Metric.mem_ball.mp hxNeg_1
    exact (dist_triangle pNeg xNeg tPos).trans_lt (by linarith)
  have hpara_final := norm_sq_add_norm_sq_sub (e₀ - tPos) (δ • e₁)
  have hsum_final : (e₀ - tPos) + δ • e₁ = pPos - tPos := by dsimp only [pPos]; module
  have hsub_final : (e₀ - tPos) - δ • e₁ = pNeg - tPos := by dsimp only [pNeg]; module
  rw [hsum_final, hsub_final] at hpara_final
  have he₀_t : (1 : ℝ) ≤ ‖e₀ - tPos‖ := by
    have htri : ‖tPos‖ ≤ ‖tPos - e₀‖ + ‖e₀‖ := by
      simpa [dist_eq_norm] using dist_triangle tPos e₀ 0
    rw [norm_sub_rev, he₀_norm] at htri
    linarith
  have hdelta_norm : ‖δ • e₁‖ = δ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₁_norm, mul_one]
  have hsq1 : ‖pPos - tPos‖ ^ 2 < (1 + r) ^ 2 :=
    pow_lt_pow_left₀ hptPos (norm_nonneg _) two_ne_zero
  have hsq2 : ‖pNeg - tPos‖ ^ 2 < (1 + r) ^ 2 :=
    pow_lt_pow_left₀ hptNeg (norm_nonneg _) two_ne_zero
  have hsq_e : (1 : ℝ) ≤ ‖e₀ - tPos‖ ^ 2 := by nlinarith
  rw [hdelta_norm] at hpara_final
  have hcontra : 2 * 1 + 2 * δ ^ 2 < 2 * (1 + r) ^ 2 := by linarith
  dsimp only [δ, r] at hcontra
  norm_num at hcontra

/-- **Non-tiling of the closed unit ball ($d \ge 2$)**: `Metric.closedBall 0 1` does not tile
$\mathbb{R}^d$ by translations. -/
theorem not_isTranslationalTile_closedUnitBall {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsTranslationalTile (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [← isTranslationalTile_congr_ae measurableSet_ball measurableSet_closedBall
    (ball_ae_eq_closedBall 0 one_ne_zero)]
  exact not_isTranslationalTile_unitBall hd

/-- **Non-tiling of arbitrary open balls ($d \ge 2$, $R > 0$)**: `Metric.ball x₀ R` does not tile
$\mathbb{R}^d$ by translations. -/
theorem not_isTranslationalTile_ball {d : ℕ} (hd : 2 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    ¬ IsTranslationalTile (Metric.ball x₀ R) := by
  rw [← vadd_ball_zero x₀ R, isTranslationalTile_vadd_iff, ← image_scaleCLE_ball_zero_one hR,
    isTranslationalTile_image_continuousLinearEquiv_iff]
  exact not_isTranslationalTile_unitBall hd

/-- **Non-tiling of arbitrary closed balls ($d \ge 2$, $R > 0$)**: `Metric.closedBall x₀ R` does
not tile $\mathbb{R}^d$ by translations. -/
theorem not_isTranslationalTile_closedBall {d : ℕ} (hd : 2 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    ¬ IsTranslationalTile (Metric.closedBall x₀ R) := by
  rw [← isTranslationalTile_congr_ae measurableSet_ball measurableSet_closedBall
    (ball_ae_eq_closedBall x₀ hR.ne')]
  exact not_isTranslationalTile_ball hd x₀ hR

/-- **Non-tiling of the planar unit disk**: `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` does
not tile $\mathbb{R}^2$ by translations. -/
theorem not_isTranslationalTile_unitDisk :
    ¬ IsTranslationalTile (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  not_isTranslationalTile_unitBall le_rfl

/-- **Non-tiling of the closed planar unit disk**:
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` does not tile $\mathbb{R}^2$ by
translations. -/
theorem not_isTranslationalTile_closedUnitDisk :
    ¬ IsTranslationalTile (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  not_isTranslationalTile_closedUnitBall le_rfl

end NonTiling

/-! ### 2. Dimension-sharpness witnesses (`d = 1`) -/

section DimensionOneSharpness

private lemma two_smul_centeredCube_ae_eq_unitBall_dim_one :
    scaleCLE 1 (by norm_num : (2 : ℝ) ≠ 0) '' centeredCube 1 =ᵐ[volume]
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) :=
    scaleCLE 1 (by norm_num : (2 : ℝ) ≠ 0) '' centeredCube 1
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊆ S := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hx0 : |x 0| < 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x 0).trans_lt hx
    refine ⟨(1 / 2 : ℝ) • x, ?_, ?_⟩
    · rw [mem_centeredCube_iff]
      intro i
      rw [Fin.eq_zero i]
      obtain ⟨hlo, hhi⟩ := abs_lt.mp hx0
      simp only [PiLp.smul_apply, smul_eq_mul, Set.mem_Ico]
      exact ⟨by linarith, by linarith⟩
    · ext i
      simp [scaleCLE_apply]
  have hsdiff : S \ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊆
      ({EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 1))) := by
    rintro x ⟨⟨y, hy, rfl⟩, hnot⟩
    rw [mem_centeredCube_iff] at hy
    have hy0 := hy 0
    simp only [Set.mem_Ico] at hy0
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot
    have hnorm : ‖scaleCLE 1 (by norm_num : (2 : ℝ) ≠ 0) y‖ = |2 * y 0| := by
      have hsq : ‖scaleCLE 1 (by norm_num : (2 : ℝ) ≠ 0) y‖ ^ 2 = |2 * y 0| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp [scaleCLE_apply, Real.norm_eq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
    rw [hnorm] at hnot
    have hval : 2 * y 0 = -1 := by
      rcases le_abs.mp hnot with h1 | h1 <;> linarith
    rw [Set.mem_singleton_iff]
    ext i
    fin_cases i
    simp [scaleCLE_apply, hval]
  rw [ae_eq_set]
  exact ⟨measure_mono_null hsdiff (measure_singleton _),
    measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset measure_empty⟩

/-- **Dimension sharpness (`d = 1`, tiling)**: the 1-dimensional unit ball $(-1, 1)$ tiles
$\mathbb{R}^1$ by translations, showing that $d \ge 2$ is necessary in
`not_isTranslationalTile_unitBall`. -/
theorem isTranslationalTile_unitBall_dim_one :
    IsTranslationalTile (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  have hscaled : IsTranslationalTile
      (scaleCLE 1 (by norm_num : (2 : ℝ) ≠ 0) '' centeredCube 1) :=
    (isTranslationalTile_image_continuousLinearEquiv_iff _ _).mpr
      (isTranslationalTile_centeredCube 1)
  have hmeas_s : MeasurableSet (scaleCLE 1 (by norm_num : (2 : ℝ) ≠ 0) '' centeredCube 1) :=
    (scaleCLE 1 (by norm_num : (2 : ℝ) ≠ 0)).toHomeomorph.measurableEmbedding
      |>.measurableSet_image.mpr (measurableSet_centeredCube 1)
  exact (isTranslationalTile_congr_ae hmeas_s measurableSet_ball
    two_smul_centeredCube_ae_eq_unitBall_dim_one).mp hscaled

/-- **Dimension sharpness (`d = 1`, orthogonal basis)**: in dimension $d = 1$,
$\frac{1}{2}\mathbb{Z}$ is an exponential orthogonal basis of $L^2((-1, 1))$, showing that
$d \ge 2$ is necessary in `not_isExponentialOrthogonalBasis_unitBall` and
`not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_unitBall`. -/
theorem isExponentialOrthogonalBasis_unitBall_dim_one :
    IsExponentialOrthogonalBasis (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (Set.range fun k : Fin 1 → ℤ ↦ (1 / 2 : ℝ) • zLatticeVec k) := by
  have hbasis_cube : IsExponentialOrthogonalBasis (centeredCube 1)
      (Set.range (zLatticeVec (d := 1))) :=
    isExponentialOrthogonalBasis_centeredCube 1
  have hscaled : IsExponentialOrthogonalBasis
      (scaleCLE 1 (by norm_num : (2 : ℝ) ≠ 0) '' centeredCube 1)
      ((1 / 2 : ℝ) • Set.range (zLatticeVec (d := 1))) := by
    have hadj := adjoint_symm_scaleCLE_image (d := 1) (R := (2 : ℝ)) (by norm_num)
      (Set.range (zLatticeVec (d := 1)))
    rw [show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num] at hadj
    rw [← hadj]
    exact (isExponentialOrthogonalBasis_image_continuousLinearEquiv_iff _ _ _).mpr hbasis_cube
  have himg : (1 / 2 : ℝ) • Set.range (zLatticeVec (d := 1)) =
      Set.range fun k : Fin 1 → ℤ ↦ (1 / 2 : ℝ) • zLatticeVec k := by
    ext x
    simp [Set.mem_smul_set]
  rw [himg] at hscaled
  have hmeas_s : MeasurableSet (scaleCLE 1 (by norm_num : (2 : ℝ) ≠ 0) '' centeredCube 1) :=
    (scaleCLE 1 (by norm_num : (2 : ℝ) ≠ 0)).toHomeomorph.measurableEmbedding
      |>.measurableSet_image.mpr (measurableSet_centeredCube 1)
  exact (isExponentialOrthogonalBasis_congr_ae hmeas_s measurableSet_ball
    two_smul_centeredCube_ae_eq_unitBall_dim_one).mp hscaled

/-- **Dimension sharpness (`d = 1`, spectrality)**: the 1-dimensional unit ball $(-1, 1)$ is a
spectral set, showing that $d \ge 2$ is necessary in
`Papers.arxiv_2509_05782.not_isSpectralSet_unitBall`. -/
theorem isSpectralSet_unitBall_dim_one :
    IsSpectralSet (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
  exists_isExponentialOrthogonalBasis_iff_isSpectralSet.mp
    ⟨_, isExponentialOrthogonalBasis_unitBall_dim_one⟩

/-- **Dimension sharpness (`d = 1`, positive counting density)**: the spectrum
$\frac{1}{2}\mathbb{Z}$ of the 1-dimensional unit ball has positive upper ball counting density. -/
theorem hasPositiveUpperBallCountingDensity_half_zLatticeVec_dim_one :
    HasPositiveUpperBallCountingDensity
      (Set.range fun k : Fin 1 → ℤ ↦ (1 / 2 : ℝ) • zLatticeVec k) := by
  have himg : (Set.range fun k : Fin 1 → ℤ ↦ (1 / 2 : ℝ) • zLatticeVec k) =
      (1 / 2 : ℝ) • Set.range (zLatticeVec (d := 1)) := by
    ext x
    simp [Set.mem_smul_set]
  rw [himg]
  exact HasPositiveUpperBallCountingDensity.smul
    (hasPositiveUpperBallCountingDensity_range_zLatticeVec 1) (by norm_num)

end DimensionOneSharpness

end Papers.arxiv_2509_05782

end
