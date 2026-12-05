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

public import PaperLib.Analysis.Fourier.DistanceSet.Basic
public import PaperLib.Analysis.Fourier.DistanceSet.LargeDistances
public import PaperLib.Analysis.Fourier.LatticeFuglede.Basic
public import PaperLib.Analysis.Fourier.LatticeFuglede.LatticeTheorem
public import PaperLib.Analysis.Fourier.LatticeFuglede.UnitBallFourier

/-!
# Non-Spectrality of Euclidean Balls and the Planar Disk (`arXiv:2509.05782`, §5)

Formalizes the non-spectrality and zero counting density results of Section 5 of Mihail N.
Kolountzakis, *Fuglede's conjecture on orthogonal bases of exponentials*
(`arXiv:2509.05782v1`, lines 287–325):

1. **Three-point equilateral-triangle orthogonal sets on the disk and ball** ($d \ge 2$):
   For every positive zero radius `unitBallFourierZeroRadius d n` ($n \ge 1$) — and specifically
   for any root $\xi$ of $\widehat{\mathbf{1}_{B(0, 1)}}$ on the planar unit disk ($d = 2$) —
   three vertices of an equilateral triangle of side length `unitBallFourierZeroRadius d n` form a
   three-element exponentially orthogonal set on both `Metric.ball 0 1` and `Metric.closedBall 0 1`.
2. **Ingredient 1 — Concentric zero spheres and McMahon arithmetic-progression asymptotics**:
   For $d \ge 2$, the zero set of $\widehat{\mathbf{1}_{B(0, 1)}}$ is the union of concentric
   spheres centered at $0$ of radii $r_n = \text{unitBallFourierZeroRadius } d\ n$ ($n \ge 1$),
   satisfying $r_n = A + B n + o(1)$ with $B = 1/2 > 0$ and consecutive spacing
   $r_{n + 1} - r_n \to 1 / 2$.
3. **Ingredient 2 — Large-distance realization at positive ball proportion**:
   For $d \ge 2$, every measurable set $E \subseteq \mathbb{R}^d$ occupying at least a fixed
   positive proportion $c > 0$ of the volume of arbitrarily large balls realizes all sufficiently
   large Euclidean distances.
4. **$\varepsilon$-fattening contradiction, no orthogonal sets of positive counting density, and
   non-spectrality** ($d \ge 2$ and $d = 2$):
   Taking $\varepsilon = \frac{1}{10} \min\{B, C\}$ with $B = 1/2$ and
   $C = \text{unitBallFourierZeroRadius } d\ 1$, any exponentially orthogonal set $\Lambda$ on the
   unit ball has $C$-separated points whose $\varepsilon$-fattening
   $E = \Lambda + B(0, \varepsilon)$ omits arbitrarily large midpoint distances
   $(r_m + r_{m + 1}) / 2$. By Ingredients 1–2, no exponentially orthogonal set for any open or
   closed Euclidean ball of radius $R > 0$ in dimension $d \ge 2$ can have positive upper ball
   counting density; in particular, Euclidean balls ($d \ge 2$) and the planar unit disk ($d = 2$)
   admit no exponential orthogonal basis and are not spectral sets.

See `Papers/arxiv_2509_05782/DiskNonTiling.lean` for the translational non-tiling of Euclidean
balls ($d \ge 2$) and the planar disk ($d = 2$) (`mk.tex` line 285) as well as the dimension
$d = 1$ sharpness witnesses.

## Main declarations

In `namespace Papers.arxiv_2509_05782`:
* **AE congruence, scaling, and ball/closed-ball bridges**:
  `isExponentialOrthogonalBasis_congr_ae`,
  `fourier_indicator_closedBall_eq_ball`,
  `fourier_indicator_closedUnitBall_eq`,
  `setOf_fourier_indicator_closedUnitBall_eq_zero`,
  `HasPositiveUpperBallCountingDensity.smul`,
  `hasPositiveUpperBallCountingDensity_smul_iff`.
* **Equilateral-triangle orthogonal sets**:
  `exists_equilateralTriangle_isExponentialOrthogonal_unitBall`,
  `exists_equilateralTriangle_isExponentialOrthogonal_unitDisk`,
  `exists_equilateralTriangle_isExponentialOrthogonal_unitDisk_first_zero`,
  `exists_equilateralTriangle_isExponentialOrthogonal_unitDisk_of_fourier_zero`.
* **Ingredients 1 & 2**:
  `unitBall_fourier_zero_spheres_asymptotics`,
  `unitDisk_fourier_zero_spheres_asymptotics`,
  `hasPositiveUpperBallDensity_iff_volume_proportion`,
  `realizesAllLargeDistances_of_positive_ball_proportion`,
  `realizesAllLargeDistances_planar_of_hasPositiveUpperBallDensity`,
  `exists_positive_ball_proportion_not_realizesAllLargeDistances_dim_one`.
* **$\varepsilon$-fattening gaps, zero counting density, and non-spectrality**:
  `exists_gap_unitBall_isExponentialOrthogonal`,
  `not_realizesAllLargeDistances_unitBall_orthogonal_add_ball`,
  `not_realizesAllLargeDistances_unitBall_orthogonal_fattening`,
  `not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_unitBall`,
  `not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_closedUnitBall`,
  `not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_ball`,
  `not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_closedBall`,
  `not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_unitDisk`,
  `not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_closedUnitDisk`,
  `not_isExponentialOrthogonalBasis_unitBall`,
  `not_isSpectralSet_unitBall`,
  `not_isExponentialOrthogonalBasis_closedUnitBall`,
  `not_isSpectralSet_closedUnitBall`,
  `not_isExponentialOrthogonalBasis_ball`,
  `not_isSpectralSet_ball`,
  `not_isExponentialOrthogonalBasis_closedBall`,
  `not_isSpectralSet_closedBall`,
  `not_isExponentialOrthogonalBasis_unitDisk`,
  `not_isSpectralSet_unitDisk`,
  `not_isExponentialOrthogonalBasis_closedUnitDisk`,
  `not_isSpectralSet_closedUnitDisk`.

## Source correspondence

* `mk.tex`, Section 5 (lines 287–325):
  * Line 291 (three-point equilateral triangle orthogonal set):
    `exists_equilateralTriangle_isExponentialOrthogonal_unitDisk`,
    `exists_equilateralTriangle_isExponentialOrthogonal_unitDisk_first_zero`,
    `exists_equilateralTriangle_isExponentialOrthogonal_unitDisk_of_fourier_zero`.
  * Lines 297–302 (`\eqref{asymptotics}`, Ingredient 1):
    `unitBall_fourier_zero_spheres_asymptotics`, `unitDisk_fourier_zero_spheres_asymptotics`.
  * Lines 303–305 (Ingredient 2): `hasPositiveUpperBallDensity_iff_volume_proportion`,
    `realizesAllLargeDistances_of_positive_ball_proportion`,
    `realizesAllLargeDistances_planar_of_hasPositiveUpperBallDensity`,
    `exists_positive_ball_proportion_not_realizesAllLargeDistances_dim_one`.
  * Lines 306–325 ($\varepsilon$-fattening contradiction, no orthogonal set of positive counting
    density, and non-spectrality of the ball and disk):
    `not_realizesAllLargeDistances_unitBall_orthogonal_fattening`,
    `not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_unitBall`,
    `not_isExponentialOrthogonalBasis_unitBall`, `not_isSpectralSet_unitBall`,
    `not_isExponentialOrthogonalBasis_unitDisk`, `not_isSpectralSet_unitDisk`.

## Formalization Notes
Item 2 of Section 5 (`mk.tex`, lines 303–305) states large-distance realization for a positive
upper-density set $E \subseteq \mathbb{R}^d$ without explicitly writing $d \ge 2$ inside that
item. In dimension $d = 1$, $E = \mathbb{Z} + (-1/4, 1/4)$ occupies a positive volume proportion
of arbitrarily large balls yet omits arbitrarily large distances
(`exists_positive_ball_proportion_not_realizesAllLargeDistances_dim_one`);
`realizesAllLargeDistances_of_positive_ball_proportion` carries the intended `2 ≤ d` condition.
See `Papers/arxiv_2509_05782/README.md` (`## Formalization Notes`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2509_05782

open Filter Function Metric Set MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace Pointwise Real RealInnerProductSpace Topology

/-! ### 1. AE congruence, scaling, and ball/closed-ball bridges -/

section Bridges

private lemma ball_ae_eq_closedBall {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : R ≠ 0) :
    Metric.ball x₀ R =ᵐ[volume] Metric.closedBall x₀ R := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · exact measure_mono_null (Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall).subset
      measure_empty
  · rw [Metric.closedBall_sdiff_ball]
    exact Measure.addHaar_sphere_of_ne_zero volume x₀ hR

/-- Two Borel sets coinciding almost everywhere admit the exact same exponential orthogonal
bases. -/
theorem isExponentialOrthogonalBasis_congr_ae {d : ℕ}
    {Ω₁ Ω₂ Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas₁ : MeasurableSet Ω₁) (hmeas₂ : MeasurableSet Ω₂) (hae : Ω₁ =ᵐ[volume] Ω₂) :
    IsExponentialOrthogonalBasis Ω₁ Λ ↔ IsExponentialOrthogonalBasis Ω₂ Λ := by
  rw [isExponentialOrthogonalBasis_iff_isSpectralPair,
    isExponentialOrthogonalBasis_iff_isSpectralPair,
    measure_congr hae, Measure.restrict_congr_set hae]
  exact and_congr (iff_of_true hmeas₁ hmeas₂) Iff.rfl

/-- The Fourier transform of the indicator of `Metric.closedBall x₀ R` (`R ≠ 0`) coincides
everywhere with that of `Metric.ball x₀ R`. -/
theorem fourier_indicator_closedBall_eq_ball {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : R ≠ 0) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 ((Metric.closedBall x₀ R).indicator (fun _ ↦ (1 : ℂ))) ξ =
      𝓕 ((Metric.ball x₀ R).indicator (fun _ ↦ (1 : ℂ))) ξ := by
  rw [fourier_indicator_eq_fourierMeasure measurableSet_closedBall,
    fourier_indicator_eq_fourierMeasure measurableSet_ball,
    Measure.restrict_congr_set (ball_ae_eq_closedBall x₀ hR)]

/-- On the unit ball (`R = 1`), `𝓕 ((Metric.closedBall 0 1).indicator 1)` agrees everywhere with
`𝓕 ((Metric.ball 0 1).indicator 1)`. -/
theorem fourier_indicator_closedUnitBall_eq {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℂ))) ξ =
      𝓕 ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℂ))) ξ :=
  fourier_indicator_closedBall_eq_ball 0 one_ne_zero ξ

/-- Concentric zero spheres for the Fourier transform of the closed unit ball ($d \ge 2$). -/
theorem setOf_fourier_indicator_closedUnitBall_eq_zero {d : ℕ} (hd : 2 ≤ d) :
    {ξ : EuclideanSpace ℝ (Fin d) |
      𝓕 ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℂ))) ξ = 0} =
      ⋃ n ≥ 1, Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) (unitBallFourierZeroRadius d n) := by
  simp_rw [fourier_indicator_closedUnitBall_eq]
  exact setOf_fourier_indicator_unitBall_eq_zero hd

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

private lemma smul_inter_ball_eq {d : ℕ} {c : ℝ} (hc : 0 < c)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    (c • Λ) ∩ Metric.ball (c • x) (c * R) = (fun y ↦ c • y) '' (Λ ∩ Metric.ball x R) := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_smul_set, Metric.mem_ball, Set.mem_image]
  constructor
  · rintro ⟨⟨l, hl, rfl⟩, hdist⟩
    refine ⟨l, ⟨hl, ?_⟩, rfl⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, ← dist_eq_norm] at hdist
    exact (mul_lt_mul_iff_right₀ hc).mp hdist
  · rintro ⟨l, ⟨hl, hdist⟩, rfl⟩
    refine ⟨⟨l, hl, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, ← dist_eq_norm]
    exact mul_lt_mul_of_pos_left hdist hc

/-- Positive scalar dilation preserves `MeasureTheory.HasPositiveUpperBallCountingDensity`. -/
theorem HasPositiveUpperBallCountingDensity.smul {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : HasPositiveUpperBallCountingDensity Λ)
    {c : ℝ} (hc : 0 < c) :
    HasPositiveUpperBallCountingDensity (c • Λ) := by
  rw [hasPositiveUpperBallCountingDensity_iff] at hΛ ⊢
  obtain ⟨a, ha, h⟩ := hΛ
  refine ⟨a / c ^ d, div_pos ha (pow_pos hc d), fun R₀ ↦ ?_⟩
  obtain ⟨R, hR₀, hR, x, hfin, hcard⟩ := h (R₀ / c)
  refine ⟨c * R, (div_le_iff₀' hc).mp hR₀, mul_pos hc hR, c • x, ?_, ?_⟩
  · rw [smul_inter_ball_eq hc Λ x R]
    exact hfin.image _
  · rw [smul_inter_ball_eq hc Λ x R,
      Set.ncard_image_of_injective _ (smul_right_injective _ hc.ne'),
      volume_toReal_ball_eq (c • x) (mul_pos hc hR), mul_pow]
    rw [volume_toReal_ball_eq x hR] at hcard
    calc (a / c ^ d) * ((c ^ d * R ^ d) *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal)
        = a * (R ^ d * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal) := by
          field_simp [pow_ne_zero d hc.ne']
      _ ≤ ((Λ ∩ Metric.ball x R).ncard : ℝ) := hcard

/-- Positive scalar dilation invariance of `MeasureTheory.HasPositiveUpperBallCountingDensity`. -/
@[simp] theorem hasPositiveUpperBallCountingDensity_smul_iff {d : ℕ} {c : ℝ} (hc : 0 < c)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    HasPositiveUpperBallCountingDensity (c • Λ) ↔ HasPositiveUpperBallCountingDensity Λ := by
  refine ⟨fun h ↦ ?_, fun h ↦ HasPositiveUpperBallCountingDensity.smul h hc⟩
  have hinv : c⁻¹ • (c • Λ) = Λ := by
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  simpa [hinv] using HasPositiveUpperBallCountingDensity.smul h (inv_pos.mpr hc)

end Bridges

/-! ### 2. Three-point equilateral-triangle orthogonal sets -/

section EquilateralTriangle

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

/-- **Three-point equilateral-triangle orthogonal set on the unit ball** ($d \ge 2$, any $n \ge 1$):
there exist three pairwise distinct points `p₀, p₁, p₂` in `EuclideanSpace ℝ (Fin d)` forming an
equilateral triangle of side length `unitBallFourierZeroRadius d n`
(`({p₀, p₁, p₂} : Set _).ncard = 3`) such that `{p₀, p₁, p₂}` is exponentially orthogonal on both
`Metric.ball 0 1` and `Metric.closedBall 0 1`. -/
theorem exists_equilateralTriangle_isExponentialOrthogonal_unitBall {d : ℕ} (hd : 2 ≤ d)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin d)),
      p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧
      ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin d))).ncard = 3 ∧
      dist p₀ p₁ = unitBallFourierZeroRadius d n ∧
      dist p₀ p₂ = unitBallFourierZeroRadius d n ∧
      dist p₁ p₂ = unitBallFourierZeroRadius d n ∧
      IsExponentialOrthogonal (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) {p₀, p₁, p₂} ∧
      IsExponentialOrthogonal (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
        {p₀, p₁, p₂} := by
  let r : ℝ := unitBallFourierZeroRadius d n
  have hr : 0 < r := unitBallFourierZeroRadius_pos d hn
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  let p₀ : EuclideanSpace ℝ (Fin d) := 0
  let p₁ : EuclideanSpace ℝ (Fin d) := r • e₀
  let p₂ : EuclideanSpace ℝ (Fin d) := (r / 2) • e₀ + (r * Real.sqrt 3 / 2) • e₁
  have hd01 : dist p₀ p₁ = r := by
    rw [dist_zero_left]
    have hsq : ‖p₁‖ ^ 2 = r ^ 2 := by
      have hp1 : p₁ = r • e₀ + (0 : ℝ) • e₁ := by simp [p₁]
      rw [hp1, norm_add_smul_single_sq hd r 0]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq
  have hd02 : dist p₀ p₂ = r := by
    rw [dist_zero_left]
    have hsq : ‖p₂‖ ^ 2 = r ^ 2 := by
      dsimp only [p₂]
      rw [norm_add_smul_single_sq hd (r / 2) (r * Real.sqrt 3 / 2), div_pow, div_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq
  have hd12 : dist p₁ p₂ = r := by
    rw [dist_eq_norm]
    have hdiff : p₁ - p₂ = (r / 2) • e₀ + (-(r * Real.sqrt 3 / 2)) • e₁ := by
      dsimp only [p₁, p₂]
      module
    have hsq : ‖p₁ - p₂‖ ^ 2 = r ^ 2 := by
      rw [hdiff, norm_add_smul_single_sq hd (r / 2) (-(r * Real.sqrt 3 / 2)), neg_sq,
        div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq
  have hne01 : p₀ ≠ p₁ := dist_pos.mp (hd01 ▸ hr)
  have hne02 : p₀ ≠ p₂ := dist_pos.mp (hd02 ▸ hr)
  have hne12 : p₁ ≠ p₂ := dist_pos.mp (hd12 ▸ hr)
  have hcard : ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin d))).ncard = 3 := by
    have hp₀ : p₀ ∉ ({p₁, p₂} : Set (EuclideanSpace ℝ (Fin d))) := by simp [hne01, hne02]
    have hp₁ : p₁ ∉ ({p₂} : Set (EuclideanSpace ℝ (Fin d))) := by simp [hne12]
    rw [Set.ncard_insert_of_notMem hp₀ ((Set.finite_singleton p₂).insert p₁),
      Set.ncard_insert_of_notMem hp₁ (Set.finite_singleton p₂), Set.ncard_singleton]
  have horth_ball :
      IsExponentialOrthogonal (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) {p₀, p₁, p₂} := by
    rw [isExponentialOrthogonal_unitBall_iff hd]
    intro a ha b hb hab
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact ⟨n, hn, hd01⟩
    · exact ⟨n, hn, hd02⟩
    · exact ⟨n, hn, dist_comm p₀ p₁ ▸ hd01⟩
    · exact absurd rfl hab
    · exact ⟨n, hn, hd12⟩
    · exact ⟨n, hn, dist_comm p₀ p₂ ▸ hd02⟩
    · exact ⟨n, hn, dist_comm p₁ p₂ ▸ hd12⟩
    · exact absurd rfl hab
  have horth_closed :
      IsExponentialOrthogonal (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) {p₀, p₁, p₂} :=
    (isExponentialOrthogonal_congr_ae (ball_ae_eq_closedBall 0 one_ne_zero)).mp horth_ball
  exact ⟨p₀, p₁, p₂, hne01, hne02, hne12, hcard, hd01, hd02, hd12, horth_ball, horth_closed⟩

/-- **Three-point equilateral-triangle orthogonal set on the planar unit disk** (any $n \ge 1$):
there exist three pairwise distinct points `p₀, p₁, p₂` in `EuclideanSpace ℝ (Fin 2)` forming an
equilateral triangle of side length `unitBallFourierZeroRadius 2 n` (`ncard = 3`) that is
exponentially orthogonal on both `Metric.ball 0 1` and `Metric.closedBall 0 1`. -/
theorem exists_equilateralTriangle_isExponentialOrthogonal_unitDisk {n : ℕ} (hn : 1 ≤ n) :
    ∃ (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)),
      p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧
      ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))).ncard = 3 ∧
      dist p₀ p₁ = unitBallFourierZeroRadius 2 n ∧
      dist p₀ p₂ = unitBallFourierZeroRadius 2 n ∧
      dist p₁ p₂ = unitBallFourierZeroRadius 2 n ∧
      IsExponentialOrthogonal (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) {p₀, p₁, p₂} ∧
      IsExponentialOrthogonal (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        {p₀, p₁, p₂} :=
  exists_equilateralTriangle_isExponentialOrthogonal_unitBall (d := 2) le_rfl hn

/-- **First-zero equilateral-triangle witness on the planar unit disk**: specialization at `n = 1`
giving a 3-point equilateral triangle of side length `unitBallFourierZeroRadius 2 1` that is
exponentially orthogonal on both `Metric.ball 0 1` and `Metric.closedBall 0 1`. -/
theorem exists_equilateralTriangle_isExponentialOrthogonal_unitDisk_first_zero :
    ∃ (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)),
      p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧
      ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))).ncard = 3 ∧
      dist p₀ p₁ = unitBallFourierZeroRadius 2 1 ∧
      dist p₀ p₂ = unitBallFourierZeroRadius 2 1 ∧
      dist p₁ p₂ = unitBallFourierZeroRadius 2 1 ∧
      IsExponentialOrthogonal (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) {p₀, p₁, p₂} ∧
      IsExponentialOrthogonal (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) {p₀, p₁, p₂} :=
  exists_equilateralTriangle_isExponentialOrthogonal_unitDisk le_rfl

/-- **Equilateral triangle from any disk Fourier root**: for any root $\xi \in \mathbb{R}^2$ of
$\widehat{\mathbf{1}_{B(0, 1)}}$, its norm `‖ξ‖ > 0` is realized as the side length of a 3-point
equilateral triangle exponentially orthogonal on both `Metric.ball 0 1` and
`Metric.closedBall 0 1`. -/
theorem exists_equilateralTriangle_isExponentialOrthogonal_unitDisk_of_fourier_zero
    {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : 𝓕 ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ (1 : ℂ))) ξ = 0) :
    0 < ‖ξ‖ ∧ ∃ (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)),
      p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧
      ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))).ncard = 3 ∧
      dist p₀ p₁ = ‖ξ‖ ∧
      dist p₀ p₂ = ‖ξ‖ ∧
      dist p₁ p₂ = ‖ξ‖ ∧
      IsExponentialOrthogonal (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) {p₀, p₁, p₂} ∧
      IsExponentialOrthogonal (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        {p₀, p₁, p₂} := by
  obtain ⟨n, hn, hnorm⟩ := (fourier_indicator_unitBall_eq_zero_iff (d := 2) le_rfl ξ).mp hξ
  refine ⟨hnorm ▸ unitBallFourierZeroRadius_pos 2 hn, ?_⟩
  simpa [hnorm] using exists_equilateralTriangle_isExponentialOrthogonal_unitDisk hn

end EquilateralTriangle

/-! ### 3. Ingredients 1 and 2 of Section 5 -/

section Ingredients

/-- **Ingredient 1 (`d ≥ 2`)**: the zeros of $\widehat{\mathbf{1}_{B(0, 1)}}$ on $\mathbb{R}^d$
form concentric origin-centered spheres of strictly increasing positive radii
`r_n = unitBallFourierZeroRadius d n` ($n \ge 1$) satisfying the arithmetic-progression asymptotic
`r_n - (A + B * n) → 0` and consecutive spacing `r_{n + 1} - r_n → B` with `B = 1 / 2 > 0`. -/
theorem unitBall_fourier_zero_spheres_asymptotics {d : ℕ} (hd : 2 ≤ d) :
    {ξ : EuclideanSpace ℝ (Fin d) |
      𝓕 ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℂ))) ξ = 0} =
        (⋃ n ≥ 1, Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) (unitBallFourierZeroRadius d n)) ∧
      StrictMono (unitBallFourierZeroRadius d) ∧
      (∀ n : ℕ, 1 ≤ n → 0 < unitBallFourierZeroRadius d n) ∧
      ∃ A : ℝ, ∃ B > 0, B = 1 / 2 ∧
        Tendsto (fun n : ℕ ↦ unitBallFourierZeroRadius d n - (A + B * n)) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ unitBallFourierZeroRadius d (n + 1) - unitBallFourierZeroRadius d n)
          atTop (𝓝 B) := by
  obtain ⟨A, hlim⟩ := exists_tendsto_unitBallFourierZeroRadius_sub_linear d
  exact ⟨setOf_fourier_indicator_unitBall_eq_zero hd,
    strictMono_unitBallFourierZeroRadius d,
    fun n hn ↦ unitBallFourierZeroRadius_pos d hn,
    A, 1 / 2, by norm_num, rfl, hlim, tendsto_unitBallFourierZeroRadius_succ_sub d⟩

/-- **Ingredient 1 (`d = 2` planar unit disk)**: concentric zero circles and McMahon
arithmetic-progression asymptotic `r_n = A + (1 / 2) * n + o(1)` for the planar unit disk. -/
theorem unitDisk_fourier_zero_spheres_asymptotics :
    {ξ : EuclideanSpace ℝ (Fin 2) |
      𝓕 ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ (1 : ℂ))) ξ = 0} =
        (⋃ n ≥ 1, Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (unitBallFourierZeroRadius 2 n)) ∧
      StrictMono (unitBallFourierZeroRadius 2) ∧
      (∀ n : ℕ, 1 ≤ n → 0 < unitBallFourierZeroRadius 2 n) ∧
      ∃ A : ℝ, ∃ B > 0, B = 1 / 2 ∧
        Tendsto (fun n : ℕ ↦ unitBallFourierZeroRadius 2 n - (A + B * n)) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ ↦ unitBallFourierZeroRadius 2 (n + 1) - unitBallFourierZeroRadius 2 n)
          atTop (𝓝 B) :=
  unitBall_fourier_zero_spheres_asymptotics le_rfl

/-- **Positive ball proportion characterization**: `E ⊆ ℝ^d` has positive upper ball Lebesgue
density if and only if there is `c > 0` and arbitrarily large balls in which `E` occupies volume
proportion at least `c`. -/
theorem hasPositiveUpperBallDensity_iff_volume_proportion {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} :
    HasPositiveUpperBallDensity E ↔
      ∃ c > 0, ∀ R₀ : ℝ, ∃ R ≥ R₀, 0 < R ∧ ∃ x : EuclideanSpace ℝ (Fin d),
        c ≤ (volume (E ∩ Metric.ball x R)).toReal / (volume (Metric.ball x R)).toReal := by
  rw [hasPositiveUpperBallDensity_iff]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦
    forall_congr' fun _ ↦ exists_congr fun R ↦ and_congr_right fun _ ↦
      and_congr_right fun hR ↦ exists_congr fun x ↦ ?_
  exact (le_div_iff₀ (volume_toReal_ball_pos x hR)).symm

/-- **Ingredient 2 (`d ≥ 2`)**: if a measurable set `E ⊆ ℝ^d` ($d \ge 2$) occupies proportion at
least `c > 0` of the Lebesgue volume of arbitrarily large balls, then `E` realizes all sufficiently
large Euclidean distances. -/
theorem realizesAllLargeDistances_of_positive_ball_proportion {d : ℕ} (hd : 2 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE_meas : MeasurableSet E)
    (hE : ∃ c > 0, ∀ R₀ : ℝ, ∃ R ≥ R₀, 0 < R ∧ ∃ x : EuclideanSpace ℝ (Fin d),
      c ≤ (volume (E ∩ Metric.ball x R)).toReal / (volume (Metric.ball x R)).toReal) :
    RealizesAllLargeDistances E :=
  realizesAllLargeDistances_of_hasPositiveUpperBallDensity hd hE_meas
    (hasPositiveUpperBallDensity_iff_volume_proportion.mpr hE)

/-- **Ingredient 2 (`d = 2` planar specialization)**: every measurable subset `E ⊆ ℝ^2` of positive
upper ball Lebesgue density realizes all sufficiently large Euclidean distances. -/
theorem realizesAllLargeDistances_planar_of_hasPositiveUpperBallDensity
    {E : Set (EuclideanSpace ℝ (Fin 2))} (hE_meas : MeasurableSet E)
    (hE : HasPositiveUpperBallDensity E) :
    RealizesAllLargeDistances E :=
  realizesAllLargeDistances_of_hasPositiveUpperBallDensity le_rfl hE_meas hE

/-- **Dimension sharpness for Ingredient 2 (`d = 1`)**: in dimension $d = 1$, there exists a
Borel measurable set $E \subseteq \mathbb{R}^1$ occupying at least a fixed positive proportion
$c > 0$ of the volume of arbitrarily large balls that fails to realize all sufficiently large
distances. -/
theorem exists_positive_ball_proportion_not_realizesAllLargeDistances_dim_one :
    ∃ E : Set (EuclideanSpace ℝ (Fin 1)), MeasurableSet E ∧
      (∃ c > 0, ∀ R₀ : ℝ, ∃ R ≥ R₀, 0 < R ∧ ∃ x : EuclideanSpace ℝ (Fin 1),
        c ≤ (volume (E ∩ Metric.ball x R)).toReal / (volume (Metric.ball x R)).toReal) ∧
      ¬ RealizesAllLargeDistances E := by
  obtain ⟨E, hmeas, hdens, hno⟩ :=
    exists_hasPositiveUpperBallDensity_not_realizesAllLargeDistances_dim_one
  exact ⟨E, hmeas, hasPositiveUpperBallDensity_iff_volume_proportion.mp hdens, hno⟩

end Ingredients

/-! ### 4. Epsilon-fattening gaps, zero counting density, and non-spectrality -/

section NonSpectrality

/-- **Midpoint distance gaps for orthogonal sets on the unit ball** ($d \ge 2$): for any
`IsExponentialOrthogonal (Metric.ball 0 1) Λ` and `ε < 1 / 8`, arbitrarily large midpoints
`t = (r_m + r_{m + 1}) / 2` stay at distance `≥ 2 * ε` from every pairwise distance `dist l μ`
(`l, μ ∈ Λ`). -/
theorem exists_gap_unitBall_isExponentialOrthogonal {d : ℕ} (hd : 2 ≤ d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsExponentialOrthogonal (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) Λ)
    {ε : ℝ} (hε : ε < 1 / 8) (R₀ : ℝ) :
    ∃ t ≥ R₀, ∀ l ∈ Λ, ∀ μ ∈ Λ, 2 * ε ≤ |t - dist l μ| := by
  let r : ℕ → ℝ := unitBallFourierZeroRadius d
  have hr_mono : StrictMono r := strictMono_unitBallFourierZeroRadius d
  have hlim_rad : Tendsto r atTop atTop := tendsto_unitBallFourierZeroRadius_atTop d
  have hlim_diff : Tendsto (fun m : ℕ ↦ r (m + 1) - r m) atTop (𝓝 (1 / 2 : ℝ)) :=
    tendsto_unitBallFourierZeroRadius_succ_sub d
  have hδ : (0 : ℝ) < 1 / 2 - 4 * ε := by linarith
  have hev_rad : ∀ᶠ m in atTop, R₀ ≤ r m := hlim_rad.eventually_ge_atTop R₀
  have hev_diff : ∀ᶠ m in atTop, |(r (m + 1) - r m) - 1 / 2| < 1 / 2 - 4 * ε := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_diff (1 / 2 - 4 * ε) hδ
    refine eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
    simpa only [Real.dist_eq] using hN m hm
  obtain ⟨m, hm_rad, hm_diff⟩ := (hev_rad.and hev_diff).exists
  have hm_gap : 4 * ε ≤ r (m + 1) - r m := by linarith [(abs_lt.mp hm_diff).1]
  let t : ℝ := (r m + r (m + 1)) / 2
  have ht_ge : R₀ ≤ t := by
    have hrm_le : r m ≤ r (m + 1) := (hr_mono (Nat.lt_succ_self m)).le
    dsimp only [t]
    linarith
  refine ⟨t, ht_ge, fun l hl μ hμ ↦ ?_⟩
  obtain ⟨n, hdist⟩ : ∃ n : ℕ, dist l μ = r n := by
    by_cases heq : l = μ
    · subst heq
      exact ⟨0, by dsimp only [r]; rw [dist_self, unitBallFourierZeroRadius_zero]⟩
    · obtain ⟨n, _, hn_dist⟩ := hΛ.exists_dist_eq_unitBallFourierZeroRadius hd hl hμ heq
      exact ⟨n, hn_dist⟩
  rw [hdist]
  rcases le_or_gt n m with hnm | hmn
  · have hrn_le : r n ≤ r m := hr_mono.monotone hnm
    have hsub : 2 * ε ≤ t - r n := by dsimp only [t]; linarith
    exact hsub.trans (le_abs_self _)
  · have hrm1_le : r (m + 1) ≤ r n := hr_mono.monotone (Nat.succ_le_of_lt hmn)
    have hsub : 2 * ε ≤ r n - t := by dsimp only [t]; linarith
    rw [abs_sub_comm]
    exact hsub.trans (le_abs_self _)

/-- For any exponentially orthogonal set `Λ` on `Metric.ball 0 1` ($d \ge 2$) and any `ε < 1 / 8`,
the fattening `Λ + Metric.ball 0 ε` fails to realize all sufficiently large distances. -/
theorem not_realizesAllLargeDistances_unitBall_orthogonal_add_ball {d : ℕ} (hd : 2 ≤ d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsExponentialOrthogonal (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) Λ)
    {ε : ℝ} (hε : ε < 1 / 8) :
    ¬ RealizesAllLargeDistances (Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) :=
  not_realizesAllLargeDistances_add_ball_of_gaps
    (exists_gap_unitBall_isExponentialOrthogonal hd hΛ hε)

/-- **Paper $\varepsilon$-fattening choice** ($\varepsilon = \frac{1}{10} \min\{B, C\}$ with
$B = 1 / 2$ and $C = \mathrm{unitBallFourierZeroRadius}\ d\ 1$): `ε` satisfies
`0 < ε`, `ε ≤ C / 2`, and `ε < 1 / 8`, and `Λ + Metric.ball 0 ε` omits arbitrarily large
distances. -/
theorem not_realizesAllLargeDistances_unitBall_orthogonal_fattening {d : ℕ} (hd : 2 ≤ d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsExponentialOrthogonal (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) Λ) :
    let ε : ℝ := (1 / 10 : ℝ) * min (1 / 2) (unitBallFourierZeroRadius d 1)
    0 < ε ∧ ε ≤ unitBallFourierZeroRadius d 1 / 2 ∧ ε < 1 / 8 ∧
      ¬ RealizesAllLargeDistances (Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) := by
  intro ε
  have hC : 0 < unitBallFourierZeroRadius d 1 := unitBallFourierZeroRadius_pos d le_rfl
  have hmin_pos : 0 < min (1 / 2 : ℝ) (unitBallFourierZeroRadius d 1) := lt_min (by norm_num) hC
  have hε_pos : 0 < ε := mul_pos (by norm_num) hmin_pos
  have hε_C : ε ≤ unitBallFourierZeroRadius d 1 / 2 := by
    have h1 : min (1 / 2 : ℝ) (unitBallFourierZeroRadius d 1) ≤ unitBallFourierZeroRadius d 1 :=
      min_le_right _ _
    dsimp only [ε]
    linarith
  have hε_lt : ε < 1 / 8 := by
    have h1 : min (1 / 2 : ℝ) (unitBallFourierZeroRadius d 1) ≤ (1 / 2 : ℝ) := min_le_left _ _
    dsimp only [ε]
    linarith
  exact ⟨hε_pos, hε_C, hε_lt,
    not_realizesAllLargeDistances_unitBall_orthogonal_add_ball hd hΛ hε_lt⟩

/-- **No orthogonal set of positive counting density for the unit ball ($d \ge 2$)**: no
exponentially orthogonal frequency set `Λ` on `Metric.ball 0 1` can have positive upper ball
counting density. -/
theorem not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_unitBall {d : ℕ}
    (hd : 2 ≤ d) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsExponentialOrthogonal (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) Λ) :
    ¬ HasPositiveUpperBallCountingDensity Λ := by
  intro hcnt
  let ε : ℝ := (1 / 10 : ℝ) * min (1 / 2) (unitBallFourierZeroRadius d 1)
  obtain ⟨hε_pos, hε_C, _, hno_dist⟩ :=
    not_realizesAllLargeDistances_unitBall_orthogonal_fattening hd hΛ
  have hE_dens : HasPositiveUpperBallDensity
      (Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) :=
    hcnt.hasPositiveUpperBallDensity_add_ball (hΛ.isUniformlyDiscreteWith_unitBall hd) hε_pos hε_C
  have hE_dist : RealizesAllLargeDistances
      (Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) :=
    realizesAllLargeDistances_of_hasPositiveUpperBallDensity hd (measurableSet_add_ball Λ ε) hE_dens
  exact hno_dist hE_dist

/-- **No orthogonal set of positive counting density for the closed unit ball** ($d \ge 2$). -/
theorem not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_closedUnitBall {d : ℕ}
    (hd : 2 ≤ d) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsExponentialOrthogonal (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) Λ) :
    ¬ HasPositiveUpperBallCountingDensity Λ :=
  not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_unitBall hd
    ((isExponentialOrthogonal_congr_ae (ball_ae_eq_closedBall 0 one_ne_zero)).mpr hΛ)

/-- **No orthogonal set of positive counting density for any open ball `Metric.ball x₀ R`**
($d \ge 2$, $R > 0$). -/
theorem not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_ball {d : ℕ}
    (hd : 2 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsExponentialOrthogonal (Metric.ball x₀ R) Λ) :
    ¬ HasPositiveUpperBallCountingDensity Λ := by
  intro hcnt
  have h0 : IsExponentialOrthogonal (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) Λ := by
    rw [← vadd_ball_zero x₀ R] at hΛ
    exact (isExponentialOrthogonal_vadd_domain_iff x₀ _ Λ).mp hΛ
  have himg : IsExponentialOrthogonal
      (scaleCLE d hR.ne' '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      ((ContinuousLinearMap.adjoint ((scaleCLE d hR.ne').symm :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) '' (R • Λ)) := by
    rw [image_scaleCLE_ball_zero_one hR, adjoint_symm_scaleCLE_image hR.ne' (R • Λ),
      smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    exact h0
  have hunit : IsExponentialOrthogonal (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) (R • Λ) :=
    (isExponentialOrthogonal_image_continuousLinearEquiv_iff (scaleCLE d hR.ne') _ _).mp himg
  exact not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_unitBall hd hunit
    (HasPositiveUpperBallCountingDensity.smul hcnt hR)

/-- **No orthogonal set of positive counting density for any closed ball `Metric.closedBall x₀ R`**
($d \ge 2$, $R > 0$). -/
theorem not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_closedBall {d : ℕ}
    (hd : 2 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsExponentialOrthogonal (Metric.closedBall x₀ R) Λ) :
    ¬ HasPositiveUpperBallCountingDensity Λ :=
  not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_ball hd x₀ hR
    ((isExponentialOrthogonal_congr_ae (ball_ae_eq_closedBall x₀ hR.ne')).mpr hΛ)

/-- **Planar disk specialization**: no exponentially orthogonal set on `Metric.ball 0 1` in
`ℝ^2` can have positive upper ball counting density. -/
theorem not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_unitDisk
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsExponentialOrthogonal (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) Λ) :
    ¬ HasPositiveUpperBallCountingDensity Λ :=
  not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_unitBall le_rfl hΛ

/-- **Closed planar disk specialization**: no exponentially orthogonal set on
`Metric.closedBall 0 1` in `ℝ^2` can have positive upper ball counting density. -/
theorem not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_closedUnitDisk
    {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : IsExponentialOrthogonal (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) Λ) :
    ¬ HasPositiveUpperBallCountingDensity Λ :=
  not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_closedUnitBall le_rfl hΛ

/-- **Non-spectrality of the unit ball ($d \ge 2$)**: no frequency set $\Lambda$ forms an
exponential orthogonal basis of $L^2(B(0, 1))$. -/
theorem not_isExponentialOrthogonalBasis_unitBall {d : ℕ} (hd : 2 ≤ d)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    ¬ IsExponentialOrthogonalBasis (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) Λ := by
  intro hbasis
  have hvol_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    volume_toReal_ball_pos 0 one_pos
  have hdens :=
    (hasUniformDensity_of_isExponentialOrthogonalBasis hbasis).hasPositiveUpperBallCountingDensity
      hvol_pos
  exact not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_unitBall hd
    hbasis.isExponentialOrthogonal hdens

/-- **Non-spectrality of the unit ball ($d \ge 2$)**: `Metric.ball 0 1` is not a spectral set. -/
theorem not_isSpectralSet_unitBall {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsSpectralSet (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [← exists_isExponentialOrthogonalBasis_iff_isSpectralSet]
  rintro ⟨Λ, hΛ⟩
  exact not_isExponentialOrthogonalBasis_unitBall hd Λ hΛ

/-- **Non-spectrality of the closed unit ball ($d \ge 2$)**: no frequency set $\Lambda$ forms an
exponential orthogonal basis of $L^2(\overline{B}(0, 1))$. -/
theorem not_isExponentialOrthogonalBasis_closedUnitBall {d : ℕ} (hd : 2 ≤ d)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    ¬ IsExponentialOrthogonalBasis (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) Λ := by
  rw [← isExponentialOrthogonalBasis_congr_ae measurableSet_ball measurableSet_closedBall
    (ball_ae_eq_closedBall 0 one_ne_zero)]
  exact not_isExponentialOrthogonalBasis_unitBall hd Λ

/-- **Non-spectrality of the closed unit ball ($d \ge 2$)**: `Metric.closedBall 0 1` is not a
spectral set. -/
theorem not_isSpectralSet_closedUnitBall {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsSpectralSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [← isSpectralSet_congr_ae measurableSet_ball measurableSet_closedBall
    (ball_ae_eq_closedBall 0 one_ne_zero)]
  exact not_isSpectralSet_unitBall hd

/-- **Non-spectrality of arbitrary open balls ($d \ge 2$, $R > 0$)**: no frequency set $\Lambda$
forms an exponential orthogonal basis of $L^2(B(x_0, R))$. -/
theorem not_isExponentialOrthogonalBasis_ball {d : ℕ} (hd : 2 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    ¬ IsExponentialOrthogonalBasis (Metric.ball x₀ R) Λ := by
  intro hbasis
  have hvol_pos : 0 < (volume (Metric.ball x₀ R)).toReal := volume_toReal_ball_pos x₀ hR
  have hdens :=
    (hasUniformDensity_of_isExponentialOrthogonalBasis hbasis).hasPositiveUpperBallCountingDensity
      hvol_pos
  exact not_hasPositiveUpperBallCountingDensity_of_isExponentialOrthogonal_ball hd x₀ hR
    hbasis.isExponentialOrthogonal hdens

/-- **Non-spectrality of arbitrary open balls ($d \ge 2$, $R > 0$)**: `Metric.ball x₀ R` is not a
spectral set. -/
theorem not_isSpectralSet_ball {d : ℕ} (hd : 2 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    ¬ IsSpectralSet (Metric.ball x₀ R) := by
  rw [← exists_isExponentialOrthogonalBasis_iff_isSpectralSet]
  rintro ⟨Λ, hΛ⟩
  exact not_isExponentialOrthogonalBasis_ball hd x₀ hR Λ hΛ

/-- **Non-spectrality of arbitrary closed balls ($d \ge 2$, $R > 0$)**: no frequency set $\Lambda$
forms an exponential orthogonal basis of $L^2(\overline{B}(x_0, R))$. -/
theorem not_isExponentialOrthogonalBasis_closedBall {d : ℕ} (hd : 2 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    ¬ IsExponentialOrthogonalBasis (Metric.closedBall x₀ R) Λ := by
  rw [← isExponentialOrthogonalBasis_congr_ae measurableSet_ball measurableSet_closedBall
    (ball_ae_eq_closedBall x₀ hR.ne')]
  exact not_isExponentialOrthogonalBasis_ball hd x₀ hR Λ

/-- **Non-spectrality of arbitrary closed balls ($d \ge 2$, $R > 0$)**: `Metric.closedBall x₀ R`
is not a spectral set. -/
theorem not_isSpectralSet_closedBall {d : ℕ} (hd : 2 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    ¬ IsSpectralSet (Metric.closedBall x₀ R) := by
  rw [← isSpectralSet_congr_ae measurableSet_ball measurableSet_closedBall
    (ball_ae_eq_closedBall x₀ hR.ne')]
  exact not_isSpectralSet_ball hd x₀ hR

/-- **Non-spectrality of the planar unit disk**: no frequency set $\Lambda \subseteq \mathbb{R}^2$
forms an exponential orthogonal basis of $L^2(B(0, 1))$. -/
theorem not_isExponentialOrthogonalBasis_unitDisk (Λ : Set (EuclideanSpace ℝ (Fin 2))) :
    ¬ IsExponentialOrthogonalBasis (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) Λ :=
  not_isExponentialOrthogonalBasis_unitBall le_rfl Λ

/-- **Non-spectrality of the planar unit disk**: `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` is
not a spectral set. -/
theorem not_isSpectralSet_unitDisk :
    ¬ IsSpectralSet (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  not_isSpectralSet_unitBall le_rfl

/-- **Non-spectrality of the closed planar unit disk**: no frequency set $\Lambda$ forms an
exponential orthogonal basis of $L^2(\overline{B}(0, 1))$. -/
theorem not_isExponentialOrthogonalBasis_closedUnitDisk (Λ : Set (EuclideanSpace ℝ (Fin 2))) :
    ¬ IsExponentialOrthogonalBasis (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) Λ :=
  not_isExponentialOrthogonalBasis_closedUnitBall le_rfl Λ

/-- **Non-spectrality of the closed planar unit disk**:
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` is not a spectral set. -/
theorem not_isSpectralSet_closedUnitDisk :
    ¬ IsSpectralSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  not_isSpectralSet_closedUnitBall le_rfl

end NonSpectrality

end Papers.arxiv_2509_05782

end
