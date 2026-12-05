module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "On the solvability of
   some systems of quadratic integral equations in dimensions two and three", arXiv:2506.15069
   (v1), https://arxiv.org/abs/2506.15069v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original author is implied. See
   Papers/arxiv_2506_15069/README.md.
-/

public import Papers.arxiv_2506_15069.Continuity

/-!
# Quadratic Integral Systems in Dimensions Two and Three: Concrete Admissible Examples

Constructs concrete, non-degenerate smooth bump convolution kernels, nonzero vector `H²(ℝᵈ, ℝᴺ)`
base profiles, shifted Laplacian resolvent families, and coupled smooth quadratic nonlinearities
simultaneously satisfying every hypothesis of the solvability and continuous-dependence theorems for
Vitali Vougalter, *On the solvability of some systems of quadratic integral equations in dimensions
two and three* (`arXiv:2506.15069v1`, `int23sf.tex`) in both spatial
dimensions `d = 2` and `d = 3` and for every positive system dimension `N ≥ 1`, and instantiates
Theorems 1.3 and 1.4 end-to-end on concrete nonzero Sobolev solutions.

## Main declarations

* Smooth radial bump kernels and `H²(ℝᵈ, ℝᴺ)` base profiles:
  `unitBumpR`, `unitBumpR_def`, `contDiff_unitBumpR`, `hasCompactSupport_unitBumpR`,
  `memLaplacianL1_unitBumpR`, `not_ae_eq_zero_unitBumpR`, `bumpKernelFamily`, `bumpBaseProfile`,
  `bumpBaseProfile_zero_ne_zero`, `isAdmissibleKernelOperator_bumpUnitResolvent`.
* Coupled smooth quadratic nonlinearities and `C¹`-ball norm formulas:
  `scaledNormSqMap`, `scaledNormSqMap_def`, `contDiff_scaledNormSqMap`,
  `c1BallVecNorm_scaledNormSqMap_closedBall`, `c1BallVecNorm_scaledNormSqMap_targetBallI`,
  `c1BallVecNorm_scaledNormSqMap_eq_abs_mul`, `c1BallVecNorm_scaledNormSqMap_pos`,
  `isAdmissibleNonlinearity_scaledNormSqMap`, `exists_admissible_scaledNormSqMap_pair`.
* Joint intended-domain satisfiability, end-to-end concrete Theorem 1.3 + 1.4 solutions, and
  concrete `(d, N) = (2, 2), (3, 2)` benchmarks:
  `exists_admissible_quadratic_system_data`,
  `exists_admissible_quadratic_system_data_dim2_vec2`,
  `exists_admissible_quadratic_system_data_dim3_vec2`,
  `exists_concrete_quadratic_system_solutions`,
  `exists_concrete_quadratic_system_solutions_dim2_vec2`,
  `exists_concrete_quadratic_system_solutions_dim3_vec2`.

## Source correspondence

* `int23sf.tex` (Section 1):
  * Assumption 1.1 and `\label{T}` (Eq. 1.10): `unitBumpR`, `bumpKernelFamily`, `bumpBaseProfile`,
    `isAdmissibleKernelOperator_bumpUnitResolvent`.
  * `\label{i}`, Assumption 1.2 (Eqs. 1.20–1.23):
    `scaledNormSqMap`, `c1BallVecNorm_scaledNormSqMap_targetBallI`,
    `isAdmissibleNonlinearity_scaledNormSqMap`, `exists_admissible_scaledNormSqMap_pair`.
  * `\label{rub}` (Eq. 1.24), Theorem 1.3, and Theorem 1.4 joint hypothesis satisfiability and
    concrete solution instantiation:
    `exists_admissible_quadratic_system_data`,
    `exists_admissible_quadratic_system_data_dim2_vec2`,
    `exists_admissible_quadratic_system_data_dim3_vec2`,
    `exists_concrete_quadratic_system_solutions`,
    `exists_concrete_quadratic_system_solutions_dim2_vec2`,
    `exists_concrete_quadratic_system_solutions_dim3_vec2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_15069

open MeasureTheory Metric Set TauCeti
open PaperLib (RealFracSobolev)
open scoped ContDiff InnerProductSpace

/-! ### 1. Concrete `W̃^{2,1}(ℝᵈ)` Bump Kernels and Nonzero `H²(ℝᵈ, ℝᴺ)` Base Profiles -/

section BumpKernelAndBaseProfile

/-- Canonical smooth radial bump function on `ℝᵈ` equal to `1` on `closedBall 0 1` and supported in
`ball 0 2`. -/
def unitBumpR (d : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))

/-- Definitional formula for `unitBumpR`. -/
theorem unitBumpR_def (d : ℕ) :
    unitBumpR d =
      ((⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) :
        EuclideanSpace ℝ (Fin d) → ℝ) := by
  rfl

/-- `unitBumpR d` evaluates to `1` on the closed unit ball `closedBall 0 1`. -/
theorem unitBumpR_eq_one_of_mem_closedBall {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    unitBumpR d x = 1 := by
  rw [unitBumpR_def]
  exact (⟨1, 2, zero_lt_one, one_lt_two⟩ :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d))).one_of_mem_closedBall hx

@[simp, grind =]
theorem unitBumpR_zero (d : ℕ) : unitBumpR d 0 = 1 :=
  unitBumpR_eq_one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)

/-- `unitBumpR d` is smooth (`C^∞`) on `ℝᵈ`. -/
theorem contDiff_unitBumpR (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (unitBumpR d) := by
  rw [unitBumpR_def]
  exact (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))).contDiff

/-- `unitBumpR d` has compact topological support in `ℝᵈ`. -/
theorem hasCompactSupport_unitBumpR (d : ℕ) : HasCompactSupport (unitBumpR d) := by
  rw [unitBumpR_def]
  exact (⟨1, 2, zero_lt_one, one_lt_two⟩ :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d))).hasCompactSupport

/-- `unitBumpR d` belongs to the integrable-Laplacian kernel space `W̃^{2,1}(ℝᵈ)`. -/
theorem memLaplacianL1_unitBumpR (d : ℕ) : MemLaplacianL1 (unitBumpR d) :=
  memLaplacianL1_of_hasCompactSupport ((contDiff_unitBumpR d).of_le (by simp))
    (hasCompactSupport_unitBumpR d)

/-- `unitBumpR d` does not vanish almost everywhere with respect to Lebesgue measure on `ℝᵈ`. -/
theorem not_ae_eq_zero_unitBumpR (d : ℕ) : ¬ (unitBumpR d =ᵐ[volume] 0) := by
  intro h0
  have hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ {x | unitBumpR d x ≠ 0} := by
    intro x hx
    rw [Set.mem_ofPred_eq, unitBumpR_eq_one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
    exact one_ne_zero
  have hmeas0 : volume {x | unitBumpR d x ≠ 0} = 0 := ae_iff.mp h0
  exact hpos.ne' (nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq hmeas0))

/-- Constant `N`-component convolution kernel family on `ℝᵈ` with every component equal to
`unitBumpR d`. -/
def bumpKernelFamily (d N : ℕ) : Fin N → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun _ ↦ unitBumpR d

/-- Definitional formula for `bumpKernelFamily`. -/
theorem bumpKernelFamily_def (d N : ℕ) :
    bumpKernelFamily d N = fun _ ↦ unitBumpR d := by rfl

/-- Each component `bumpKernelFamily d N m` equals `unitBumpR d`. -/
theorem bumpKernelFamily_eq_unitBumpR (d N : ℕ) (m : Fin N) :
    bumpKernelFamily d N m = unitBumpR d := by rfl

@[simp, grind =]
theorem bumpKernelFamily_apply (d N : ℕ) (m : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    bumpKernelFamily d N m x = unitBumpR d x := by rfl

/-- Smooth compactly supported vector base profile in `SobolevH2Vec d N` whose components are the
`H²(ℝᵈ)` embeddings of `unitBumpR d`. -/
def bumpBaseProfile (d N : ℕ) : SobolevH2Vec d N :=
  WithLp.toLp 2 fun _ : Fin N ↦
    RealFracSobolev.ofCompactSupport (s := 2) (contDiff_unitBumpR d) (hasCompactSupport_unitBumpR d)

/-- Definitional formula for `bumpBaseProfile`. -/
theorem bumpBaseProfile_def (d N : ℕ) :
    bumpBaseProfile d N =
      WithLp.toLp 2 fun _ : Fin N ↦
        RealFracSobolev.ofCompactSupport (s := 2)
          (contDiff_unitBumpR d) (hasCompactSupport_unitBumpR d) := by rfl

@[simp, grind =]
theorem bumpBaseProfile_apply (d N : ℕ) (m : Fin N) :
    bumpBaseProfile d N m =
      RealFracSobolev.ofCompactSupport (s := 2)
        (contDiff_unitBumpR d) (hasCompactSupport_unitBumpR d) := by rfl

/-- Every component of `bumpBaseProfile d N` is nonzero in `SobolevH2 d`. -/
theorem bumpBaseProfile_apply_ne_zero (d : ℕ) {N : ℕ} (m : Fin N) :
    bumpBaseProfile d N m ≠ 0 := by
  intro h0
  have hae₁ : (bumpBaseProfile d N m).toLp =ᵐ[volume] unitBumpR d := by
    rw [bumpBaseProfile_apply]
    exact RealFracSobolev.ofCompactSupport_toLp_ae
      (contDiff_unitBumpR d) (hasCompactSupport_unitBumpR d)
  have hae₀ : (bumpBaseProfile d N m).toLp =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [h0, RealFracSobolev.toLp_zero]
    exact Lp.coeFn_zero ℝ 2 volume
  exact not_ae_eq_zero_unitBumpR d (hae₁.symm.trans hae₀)

/-- For `[NeZero N]`, the `0`-th component of `bumpBaseProfile d N` is nonzero in `SobolevH2 d`. -/
theorem bumpBaseProfile_zero_ne_zero (d N : ℕ) [NeZero N] :
    bumpBaseProfile d N 0 ≠ 0 :=
  bumpBaseProfile_apply_ne_zero d (0 : Fin N)

/-- Concrete instantiation of `IsAdmissibleKernelOperator` by the smooth bump kernel family
`bumpKernelFamily d N`, the bump base profile `bumpBaseProfile d N`, and the shifted Laplacian
resolvent `(-Δ + 1)⁻¹` in every spatial dimension `d` and positive system size `N`. -/
theorem isAdmissibleKernelOperator_bumpUnitResolvent (d N : ℕ) [NeZero N] :
    IsAdmissibleKernelOperator (bumpKernelFamily d N) (bumpBaseProfile d N)
      (fun _ ↦ unitLaplacianResolvent d) :=
  isAdmissibleKernelOperator_unitLaplacianResolvent
    (fun m ↦ by
      rw [bumpKernelFamily_eq_unitBumpR]
      exact ⟨memLaplacianL1_unitBumpR d, not_ae_eq_zero_unitBumpR d⟩)
    ⟨0, bumpBaseProfile_zero_ne_zero d N⟩

end BumpKernelAndBaseProfile

/-! ### 2. Coupled Smooth Quadratic Nonlinearities on `ℝᴺ` and `C¹`-Ball Norm Formulas -/

section CoupledQuadraticNonlinearity

/-- Coupled smooth quadratic map `z ↦ (ε ‖z‖², …, ε ‖z‖²)` on `ℝᴺ`. -/
def scaledNormSqMap (N : ℕ) (ε : ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun _ : Fin N ↦ ε * ‖z‖ ^ 2)

/-- Definitional formula for `scaledNormSqMap`. -/
theorem scaledNormSqMap_def (N : ℕ) (ε : ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    scaledNormSqMap N ε z = WithLp.toLp 2 (fun _ : Fin N ↦ ε * ‖z‖ ^ 2) := by rfl

@[simp, grind =]
theorem scaledNormSqMap_apply (N : ℕ) (ε : ℝ) (z : EuclideanSpace ℝ (Fin N)) (m : Fin N) :
    scaledNormSqMap N ε z m = ε * ‖z‖ ^ 2 := by rfl

@[simp, grind =]
theorem scaledNormSqMap_zero_right (N : ℕ) (ε : ℝ) :
    scaledNormSqMap N ε 0 = 0 := by
  ext m; simp

@[simp, grind =]
theorem scaledNormSqMap_zero_left (N : ℕ) :
    scaledNormSqMap N 0 = 0 := by
  ext z m; simp

/-- Linearity in the scaling parameter under subtraction:
`scaledNormSqMap N ε₁ - scaledNormSqMap N ε₂ = scaledNormSqMap N (ε₁ - ε₂)`. -/
theorem scaledNormSqMap_sub (N : ℕ) (ε₁ ε₂ : ℝ) :
    scaledNormSqMap N ε₁ - scaledNormSqMap N ε₂ = scaledNormSqMap N (ε₁ - ε₂) := by
  ext z m
  simp only [Pi.sub_apply, PiLp.sub_apply, scaledNormSqMap_apply]
  ring

private lemma contDiff_scaledNormSqScalar (N : ℕ) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin N) ↦ ε * ‖z‖ ^ 2) :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

/-- Smoothness (`ContDiff ℝ ⊤`) of the coupled quadratic map `scaledNormSqMap N ε` on `ℝᴺ`. -/
theorem contDiff_scaledNormSqMap (N : ℕ) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (scaledNormSqMap N ε) := by
  have heq : scaledNormSqMap N ε =
      (EuclideanSpace.equiv (Fin N) ℝ).symm ∘ fun z (_ : Fin N) ↦ ε * ‖z‖ ^ 2 := by
    ext z m; rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun _ ↦ contDiff_scaledNormSqScalar N ε)

private lemma coordPartialWithin_scaledNormSqScalar {N : ℕ}
    {I : Set (EuclideanSpace ℝ (Fin N))} (hI : UniqueDiffOn ℝ I) (ε : ℝ) (n : Fin N)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ I) :
    coordPartialWithin I (fun w ↦ ε * ‖w‖ ^ 2) n z = 2 * ε * z n := by
  have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin N) ↦ ε * ‖w‖ ^ 2)
      (ε • (2 • innerSL ℝ z)) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul ε
  rw [coordPartialWithin_eq_fderiv hI hz hd.differentiableAt n, hd.fderiv]
  simp only [smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial,
    one_mul, smul_eq_mul]
  ring

private lemma c0BallNorm_eq_of_le_of_attained {N : ℕ} {I : Set (EuclideanSpace ℝ (Fin N))}
    (hI_comp : IsCompact I) {ϕ : EuclideanSpace ℝ (Fin N) → ℝ} (hϕ : ContinuousOn ϕ I)
    {C : ℝ} (hle : ∀ z ∈ I, |ϕ z| ≤ C) (hatt : ∃ z₀ ∈ I, |ϕ z₀| = C) :
    c0BallNorm I ϕ = C := by
  obtain ⟨z₀, hz₀, hval₀⟩ := hatt
  obtain ⟨z₁, hz₁, hval₁⟩ := exists_mem_eq_c0BallNorm ⟨z₀, hz₀⟩ hI_comp hϕ
  refine le_antisymm (hval₁ ▸ hle z₁ hz₁) ?_
  rw [← hval₀]
  exact abs_apply_le_c0BallNorm hI_comp hϕ hz₀

private lemma scaled_single_mem_closedBall {N : ℕ} {R : ℝ} (hR : 0 ≤ R) (n : Fin N) :
    R • EuclideanSpace.single n (1 : ℝ) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R ∧
      ‖R • EuclideanSpace.single n (1 : ℝ)‖ = R := by
  have hnorm : ‖R • EuclideanSpace.single n (1 : ℝ)‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).1 n, mul_one]
  exact ⟨mem_closedBall_zero_iff.mpr hnorm.le, hnorm⟩

private lemma c0BallNorm_scaledNormSqScalar_closedBall (N : ℕ) [NeZero N] (ε : ℝ) {R : ℝ}
    (hR : 0 ≤ R) :
    c0BallNorm (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
      (fun z ↦ ε * ‖z‖ ^ 2) = |ε| * R ^ 2 := by
  refine c0BallNorm_eq_of_le_of_attained (isCompact_closedBall 0 R)
    (contDiff_scaledNormSqScalar N ε).continuous.continuousOn
    (fun z hz ↦ ?_) ?_
  · rw [mem_closedBall_zero_iff] at hz
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖z‖)]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg z]) hz) (abs_nonneg ε)
  · obtain ⟨hz₀, hn₀⟩ := scaled_single_mem_closedBall hR (0 : Fin N)
    exact ⟨R • EuclideanSpace.single (0 : Fin N) 1, hz₀, by
      rw [hn₀, abs_mul, abs_of_nonneg (sq_nonneg R)]⟩

private lemma c0BallNorm_coordPartial_scaledNormSqScalar_closedBall {N : ℕ} (ε : ℝ) {R : ℝ}
    (hR : 0 < R) (n : Fin N) :
    c0BallNorm (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
      (coordPartialWithin (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
        (fun z ↦ ε * ‖z‖ ^ 2) n) = 2 * |ε| * R := by
  set I := Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R
  have hI_ud : UniqueDiffOn ℝ I := uniqueDiffOn_convex (convex_closedBall 0 R)
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (mem_ball_self hR)⟩
  have heq : Set.EqOn (coordPartialWithin I (fun z ↦ ε * ‖z‖ ^ 2) n)
      (fun z : EuclideanSpace ℝ (Fin N) ↦ 2 * ε * z n) I :=
    fun _ hz ↦ coordPartialWithin_scaledNormSqScalar hI_ud ε n hz
  rw [c0BallNorm_congr_eqOn heq]
  have hcont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) ↦ 2 * ε * z n) I :=
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n)).continuousOn
  refine c0BallNorm_eq_of_le_of_attained (isCompact_closedBall 0 R) hcont (fun z hz ↦ ?_) ?_
  · rw [mem_closedBall_zero_iff] at hz
    have hzn₀ : |z n| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z n
    have hzn : |z n| ≤ R := hzn₀.trans hz
    rw [mul_assoc, abs_mul, abs_of_pos (zero_lt_two' ℝ), abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hzn (mul_nonneg zero_le_two (abs_nonneg ε))
  · obtain ⟨hz_n, _⟩ := scaled_single_mem_closedBall hR.le n
    refine ⟨R • EuclideanSpace.single n (1 : ℝ), hz_n, ?_⟩
    have hval : (R • EuclideanSpace.single n (1 : ℝ)) n = R := by simp
    rw [hval, mul_assoc, abs_mul, abs_of_pos (zero_lt_two' ℝ), abs_mul, abs_of_pos hR, ← mul_assoc]

/-- Exact `C¹`-ball norm formula for `scaledNormSqMap N ε` on `closedBall 0 R` (`0 < R`, `N ≥ 1`):
`c1BallVecNorm (closedBall 0 R) (scaledNormSqMap N ε) = |ε| * (N * (R² + 2 N R))`. -/
theorem c1BallVecNorm_scaledNormSqMap_closedBall (N : ℕ) [NeZero N] (ε : ℝ) {R : ℝ}
    (hR : 0 < R) :
    c1BallVecNorm (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) (scaledNormSqMap N ε) =
      |ε| * ((N : ℝ) * (R ^ 2 + 2 * (N : ℝ) * R)) := by
  set I := Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R
  have hcomp : ∀ m : Fin N, c1ComponentNorm I (fun z ↦ scaledNormSqMap N ε z m) =
      |ε| * (R ^ 2 + 2 * (N : ℝ) * R) := fun m ↦ by
    simp only [scaledNormSqMap_apply]
    rw [c1ComponentNorm_def, c0BallNorm_scaledNormSqScalar_closedBall N ε hR.le]
    have hsum : ∑ n : Fin N, c0BallNorm I (coordPartialWithin I (fun z ↦ ε * ‖z‖ ^ 2) n) =
        ∑ _n : Fin N, (2 * |ε| * R) :=
      Finset.sum_congr rfl fun n _ ↦
        c0BallNorm_coordPartial_scaledNormSqScalar_closedBall ε hR n
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [c1BallVecNorm_def, Finset.sum_congr rfl fun m _ ↦ hcomp m, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exact `C¹(I, ℝᴺ)` norm formula for `scaledNormSqMap N ε` on `I = targetBallI hd u₀`
(`N ≥ 1`). -/
theorem c1BallVecNorm_scaledNormSqMap_targetBallI {d N : ℕ} (hd : d = 2 ∨ d = 3) [NeZero N]
    (u₀ : SobolevH2Vec d N) (ε : ℝ) :
    c1BallVecNorm (targetBallI hd u₀) (scaledNormSqMap N ε) =
      |ε| * ((N : ℝ) * ((sobolevConstCe hd * (‖u₀‖ + 1)) ^ 2 +
        2 * (N : ℝ) * (sobolevConstCe hd * (‖u₀‖ + 1)))) := by
  have hR : 0 < sobolevConstCe hd * (‖u₀‖ + 1) :=
    mul_pos (sobolevConstCe_pos hd) (by linarith [norm_nonneg u₀])
  rw [targetBallI_def]
  exact c1BallVecNorm_scaledNormSqMap_closedBall N ε hR

/-- Exact absolute-homogeneity scaling identity for `scaledNormSqMap` on `targetBallI hd u₀`:
`c1BallVecNorm (targetBallI hd u₀) (scaledNormSqMap N ε) =
  |ε| * c1BallVecNorm (targetBallI hd u₀) (scaledNormSqMap N 1)`. -/
theorem c1BallVecNorm_scaledNormSqMap_eq_abs_mul {d N : ℕ} (hd : d = 2 ∨ d = 3) [NeZero N]
    (u₀ : SobolevH2Vec d N) (ε : ℝ) :
    c1BallVecNorm (targetBallI hd u₀) (scaledNormSqMap N ε) =
      |ε| * c1BallVecNorm (targetBallI hd u₀) (scaledNormSqMap N 1) := by
  rw [c1BallVecNorm_scaledNormSqMap_targetBallI hd u₀ ε,
    c1BallVecNorm_scaledNormSqMap_targetBallI hd u₀ 1, abs_one, one_mul]

/-- Strict positivity `0 < c1BallVecNorm (targetBallI hd u₀) (scaledNormSqMap N ε)` whenever
`[NeZero N]` and `ε ≠ 0`. -/
theorem c1BallVecNorm_scaledNormSqMap_pos {d N : ℕ} (hd : d = 2 ∨ d = 3) [NeZero N]
    (u₀ : SobolevH2Vec d N) {ε : ℝ} (hε : ε ≠ 0) :
    0 < c1BallVecNorm (targetBallI hd u₀) (scaledNormSqMap N ε) := by
  have hR : 0 < sobolevConstCe hd * (‖u₀‖ + 1) :=
    mul_pos (sobolevConstCe_pos hd) (by linarith [norm_nonneg u₀])
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hε_pos : 0 < |ε| := abs_pos.mpr hε
  rw [c1BallVecNorm_scaledNormSqMap_targetBallI hd u₀ ε]
  positivity

/-- Whenever `[NeZero N]`, `ε ≠ 0`, and
`c1BallVecNorm (targetBallI hd u₀) (scaledNormSqMap N ε) ≤ M`, `scaledNormSqMap N ε` satisfies
`IsAdmissibleNonlinearity hd u₀ M`. -/
theorem isAdmissibleNonlinearity_scaledNormSqMap {d N : ℕ} (hd : d = 2 ∨ d = 3) [NeZero N]
    (u₀ : SobolevH2Vec d N) {M ε : ℝ} (hε : ε ≠ 0)
    (hle : c1BallVecNorm (targetBallI hd u₀) (scaledNormSqMap N ε) ≤ M) :
    IsAdmissibleNonlinearity hd u₀ M (scaledNormSqMap N ε) := by
  set R := sobolevConstCe hd * (‖u₀‖ + 1)
  have hR : 0 < R := mul_pos (sobolevConstCe_pos hd) (by linarith [norm_nonneg u₀])
  obtain ⟨hz₀_ball, hn₀⟩ := scaled_single_mem_closedBall hR.le (0 : Fin N)
  have hz₀ : R • EuclideanSpace.single (0 : Fin N) (1 : ℝ) ∈ targetBallI hd u₀ := by
    rwa [targetBallI_def]
  rw [isAdmissibleNonlinearity_iff, mem_c1BallDM_iff]
  refine ⟨fun _ ↦ by simp, ⟨((contDiff_scaledNormSqMap N ε).of_le (by simp)).contDiffOn, hle⟩,
    ⟨R • EuclideanSpace.single (0 : Fin N) (1 : ℝ), hz₀, fun hzero ↦ ?_⟩⟩
  have hval : scaledNormSqMap N ε (R • EuclideanSpace.single (0 : Fin N) (1 : ℝ)) 0 = 0 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin N) ↦ w 0) hzero
  rw [scaledNormSqMap_apply, hn₀] at hval
  exact mul_ne_zero hε (pow_ne_zero 2 hR.ne') hval

/-- For any `hd : d = 2 ∨ d = 3`, `[NeZero N]`, `u₀ : SobolevH2Vec d N`, and `0 < M`, there exists
`ε > 0` such that both `scaledNormSqMap N ε` and `scaledNormSqMap N (ε / 2)` belong to
`IsAdmissibleNonlinearity hd u₀ M`, differ at a point of `targetBallI hd u₀`, and have strictly
positive `C¹`-ball distance `c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂) > 0`. -/
theorem exists_admissible_scaledNormSqMap_pair {d N : ℕ} (hd : d = 2 ∨ d = 3) [NeZero N]
    (u₀ : SobolevH2Vec d N) {M : ℝ} (hM : 0 < M) :
    ∃ ε : ℝ, 0 < ε ∧
      IsAdmissibleNonlinearity hd u₀ M (scaledNormSqMap N ε) ∧
      IsAdmissibleNonlinearity hd u₀ M (scaledNormSqMap N (ε / 2)) ∧
      (∃ z ∈ targetBallI hd u₀, scaledNormSqMap N ε z ≠ scaledNormSqMap N (ε / 2) z) ∧
      0 < c1BallVecNorm (targetBallI hd u₀)
        (scaledNormSqMap N ε - scaledNormSqMap N (ε / 2)) := by
  set R := sobolevConstCe hd * (‖u₀‖ + 1)
  have hR : 0 < R := mul_pos (sobolevConstCe_pos hd) (by linarith [norm_nonneg u₀])
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  set C₀ := (N : ℝ) * (R ^ 2 + 2 * (N : ℝ) * R)
  have hC₀ : 0 < C₀ := by positivity
  let ε := M / C₀
  have hε : 0 < ε := div_pos hM hC₀
  have hnorm₁ : c1BallVecNorm (targetBallI hd u₀) (scaledNormSqMap N ε) ≤ M := by
    rw [c1BallVecNorm_scaledNormSqMap_targetBallI hd u₀ ε, abs_of_pos hε]
    exact (div_mul_cancel₀ M hC₀.ne').le
  have hnorm₂ : c1BallVecNorm (targetBallI hd u₀) (scaledNormSqMap N (ε / 2)) ≤ M := by
    rw [c1BallVecNorm_scaledNormSqMap_targetBallI hd u₀ (ε / 2), abs_of_pos (half_pos hε)]
    have heq : ε / 2 * C₀ = M / 2 := by
      calc ε / 2 * C₀ = (ε * C₀) / 2 := by ring
        _ = M / 2 := by rw [div_mul_cancel₀ M hC₀.ne']
    linarith
  obtain ⟨hz₀_ball, hn₀⟩ := scaled_single_mem_closedBall hR.le (0 : Fin N)
  have hz₀ : R • EuclideanSpace.single (0 : Fin N) (1 : ℝ) ∈ targetBallI hd u₀ := by
    rwa [targetBallI_def]
  refine ⟨ε, hε, isAdmissibleNonlinearity_scaledNormSqMap hd u₀ hε.ne' hnorm₁,
    isAdmissibleNonlinearity_scaledNormSqMap hd u₀ (half_pos hε).ne' hnorm₂,
    ⟨R • EuclideanSpace.single (0 : Fin N) (1 : ℝ), hz₀, fun heq ↦ ?_⟩, ?_⟩
  · have hval := congrArg (fun w : EuclideanSpace ℝ (Fin N) ↦ w 0) heq
    simp only [scaledNormSqMap_apply, hn₀] at hval
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
    nlinarith
  · rw [scaledNormSqMap_sub, show ε - ε / 2 = ε / 2 by ring]
    exact c1BallVecNorm_scaledNormSqMap_pos hd u₀ (half_pos hε).ne'

end CoupledQuadraticNonlinearity

/-! ### 3. Joint Intended-Domain Satisfiability and Concrete `(d, N) = (2, 2), (3, 2)` Benchmarks -/

section JointSatisfiability

/-- Joint intended-domain satisfiability in dimensions `d = 2, 3` for every `N ≥ 1`: with
`K = bumpKernelFamily d N`, `u₀ = bumpBaseProfile d N`, `T = fun _ ↦ unitLaplacianResolvent d`,
and `ρ = 1`, there exist `M > 0` and smooth coupled quadratic nonlinearities `g₁, g₂ : ℝᴺ → ℝᴺ`
satisfying kernel-operator admissibility, nonlinearity admissibility for both `g₁` and `g₂`, the
smallness condition `c_a M (‖u₀‖ + 1)² Q ≤ 1 / 2`, pointwise distinctness on `targetBallI hd u₀`,
and strictly positive `C¹`-ball separation `0 < c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂)`. -/
theorem exists_admissible_quadratic_system_data {d N : ℕ} (hd : d = 2 ∨ d = 3) [NeZero N] :
    ∃ (M : ℝ) (g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      0 < M ∧
      ContDiff ℝ (⊤ : ℕ∞) g₁ ∧
      ContDiff ℝ (⊤ : ℕ∞) g₂ ∧
      IsAdmissibleKernelOperator (bumpKernelFamily d N) (bumpBaseProfile d N)
        (fun _ ↦ unitLaplacianResolvent d) ∧
      IsAdmissibleNonlinearity hd (bumpBaseProfile d N) M g₁ ∧
      IsAdmissibleNonlinearity hd (bumpBaseProfile d N) M g₂ ∧
      sobolevConstCa hd * M * (‖bumpBaseProfile d N‖ + 1) ^ 2 *
        kernelOperatorConstQ (fun _ ↦ unitLaplacianResolvent d) (bumpKernelFamily d N) ≤
          (1 : ℝ) / 2 ∧
      (∃ z ∈ targetBallI hd (bumpBaseProfile d N), g₁ z ≠ g₂ z) ∧
      0 < c1BallVecNorm (targetBallI hd (bumpBaseProfile d N)) (g₁ - g₂) := by
  let K := bumpKernelFamily d N
  let u₀ := bumpBaseProfile d N
  let T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d) := fun _ ↦ unitLaplacianResolvent d
  have hT : IsAdmissibleKernelOperator K u₀ T := isAdmissibleKernelOperator_bumpUnitResolvent d N
  have hca : 0 < sobolevConstCa hd := sobolevConstCa_pos hd
  have hu₀_sq : 0 < (‖u₀‖ + 1) ^ 2 := sq_pos_of_pos (by linarith [norm_nonneg u₀])
  have hQ : 0 < kernelOperatorConstQ T K := hT.kernelOperatorConstQ_pos
  set D := sobolevConstCa hd * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K
  have hD : 0 < D := mul_pos (mul_pos hca hu₀_sq) hQ
  let M : ℝ := ((1 : ℝ) / 2) / D
  have hM : 0 < M := div_pos (by norm_num) hD
  have hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ (1 : ℝ) / 2 := by
    have heq : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K = M * D := by
      ring
    rw [heq, div_mul_cancel₀ _ hD.ne']
  obtain ⟨ε, _, hg₁, hg₂, hne, hdist⟩ := exists_admissible_scaledNormSqMap_pair hd u₀ hM
  exact ⟨M, scaledNormSqMap N ε, scaledNormSqMap N (ε / 2), hM,
    contDiff_scaledNormSqMap N ε, contDiff_scaledNormSqMap N (ε / 2),
    hT, hg₁, hg₂, hrub, hne, hdist⟩

/-- Zero-hypothesis concrete two-component planar (`d = 2, N = 2`) joint admissibility witness. -/
theorem exists_admissible_quadratic_system_data_dim2_vec2 :
    ∃ (M : ℝ) (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      0 < M ∧
      ContDiff ℝ (⊤ : ℕ∞) g₁ ∧
      ContDiff ℝ (⊤ : ℕ∞) g₂ ∧
      IsAdmissibleKernelOperator (bumpKernelFamily 2 2) (bumpBaseProfile 2 2)
        (fun _ ↦ unitLaplacianResolvent 2) ∧
      IsAdmissibleNonlinearity (Or.inl rfl) (bumpBaseProfile 2 2) M g₁ ∧
      IsAdmissibleNonlinearity (Or.inl rfl) (bumpBaseProfile 2 2) M g₂ ∧
      sobolevConstCa (Or.inl rfl) * M * (‖bumpBaseProfile 2 2‖ + 1) ^ 2 *
        kernelOperatorConstQ (fun _ ↦ unitLaplacianResolvent 2) (bumpKernelFamily 2 2) ≤
          (1 : ℝ) / 2 ∧
      (∃ z ∈ targetBallI (Or.inl rfl) (bumpBaseProfile 2 2), g₁ z ≠ g₂ z) ∧
      0 < c1BallVecNorm (targetBallI (Or.inl rfl) (bumpBaseProfile 2 2)) (g₁ - g₂) :=
  exists_admissible_quadratic_system_data (d := 2) (N := 2) (Or.inl rfl)

/-- Zero-hypothesis concrete two-component three-dimensional (`d = 3, N = 2`) joint admissibility
witness. -/
theorem exists_admissible_quadratic_system_data_dim3_vec2 :
    ∃ (M : ℝ) (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      0 < M ∧
      ContDiff ℝ (⊤ : ℕ∞) g₁ ∧
      ContDiff ℝ (⊤ : ℕ∞) g₂ ∧
      IsAdmissibleKernelOperator (bumpKernelFamily 3 2) (bumpBaseProfile 3 2)
        (fun _ ↦ unitLaplacianResolvent 3) ∧
      IsAdmissibleNonlinearity (Or.inr rfl) (bumpBaseProfile 3 2) M g₁ ∧
      IsAdmissibleNonlinearity (Or.inr rfl) (bumpBaseProfile 3 2) M g₂ ∧
      sobolevConstCa (Or.inr rfl) * M * (‖bumpBaseProfile 3 2‖ + 1) ^ 2 *
        kernelOperatorConstQ (fun _ ↦ unitLaplacianResolvent 3) (bumpKernelFamily 3 2) ≤
          (1 : ℝ) / 2 ∧
      (∃ z ∈ targetBallI (Or.inr rfl) (bumpBaseProfile 3 2), g₁ z ≠ g₂ z) ∧
      0 < c1BallVecNorm (targetBallI (Or.inr rfl) (bumpBaseProfile 3 2)) (g₁ - g₂) :=
  exists_admissible_quadratic_system_data (d := 3) (N := 2) (Or.inr rfl)

/-- End-to-end concrete instantiation of Theorems 1.3 and 1.4 in dimensions `d = 2, 3` for every
`N ≥ 1`: on `K = bumpKernelFamily d N`, `u₀ = bumpBaseProfile d N`,
`T = fun _ ↦ unitLaplacianResolvent d`, and `ρ = 1`, there exist `M > 0`, smooth distinct
nonlinearities `g₁, g₂ : ℝᴺ → ℝᴺ`, and nonzero Sobolev solutions `u₁, u₂ : SobolevH2Vec d N`
satisfying the full quadratic integral system, the pointwise everywhere integral equations on
`ℝᵈ` with genuinely Lebesgue-integrable convolution integrands, positive `C¹`-ball separation, and
the Theorem 1.4 Lipschitz stability bound with `0 < σ < 1`. -/
theorem exists_concrete_quadratic_system_solutions {d N : ℕ} (hd : d = 2 ∨ d = 3) [NeZero N] :
    ∃ (M : ℝ) (g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (u₁ u₂ : SobolevH2Vec d N),
      0 < M ∧
      ContDiff ℝ (⊤ : ℕ∞) g₁ ∧
      ContDiff ℝ (⊤ : ℕ∞) g₂ ∧
      u₁ ≠ 0 ∧
      u₂ ≠ 0 ∧
      IsQuadraticIntegralSolution hd (fun _ ↦ unitLaplacianResolvent d)
        (bumpKernelFamily d N)
        (isAdmissibleKernelOperator_bumpUnitResolvent d N).memLaplacianL1
        (bumpBaseProfile d N) g₁ u₁ ∧
      IsQuadraticIntegralSolution hd (fun _ ↦ unitLaplacianResolvent d)
        (bumpKernelFamily d N)
        (isAdmissibleKernelOperator_bumpUnitResolvent d N).memLaplacianL1
        (bumpBaseProfile d N) g₂ u₂ ∧
      (∀ (m : Fin N) (x : EuclideanSpace ℝ (Fin d)),
        Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
          bumpKernelFamily d N m (x - y) * g₁ (sobolevVecEval hd u₁ y) m) volume ∧
        sobolevVecEval hd u₁ x m = sobolevVecEval hd (bumpBaseProfile d N) x m +
          sobolevH2Eval hd (unitLaplacianResolvent d (u₁ m)) x *
            ∫ y : EuclideanSpace ℝ (Fin d),
              bumpKernelFamily d N m (x - y) * g₁ (sobolevVecEval hd u₁ y) m) ∧
      (∀ (m : Fin N) (x : EuclideanSpace ℝ (Fin d)),
        Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
          bumpKernelFamily d N m (x - y) * g₂ (sobolevVecEval hd u₂ y) m) volume ∧
        sobolevVecEval hd u₂ x m = sobolevVecEval hd (bumpBaseProfile d N) x m +
          sobolevH2Eval hd (unitLaplacianResolvent d (u₂ m)) x *
            ∫ y : EuclideanSpace ℝ (Fin d),
              bumpKernelFamily d N m (x - y) * g₂ (sobolevVecEval hd u₂ y) m) ∧
      0 < c1BallVecNorm (targetBallI hd (bumpBaseProfile d N)) (g₁ - g₂) ∧
      0 < contractionSigma hd (fun _ ↦ unitLaplacianResolvent d)
        (bumpKernelFamily d N) (bumpBaseProfile d N) M ∧
      contractionSigma hd (fun _ ↦ unitLaplacianResolvent d)
        (bumpKernelFamily d N) (bumpBaseProfile d N) M < 1 ∧
      ‖u₁ - u₂‖ ≤
        contractionSigma hd (fun _ ↦ unitLaplacianResolvent d)
          (bumpKernelFamily d N) (bumpBaseProfile d N) M /
          (2 * M * (1 - contractionSigma hd (fun _ ↦ unitLaplacianResolvent d)
            (bumpKernelFamily d N) (bumpBaseProfile d N) M)) *
          (‖bumpBaseProfile d N‖ + 1) *
          c1BallVecNorm (targetBallI hd (bumpBaseProfile d N)) (g₁ - g₂) := by
  obtain ⟨M, g₁, g₂, hM, hg₁_sm, hg₂_sm, hT, hg₁, hg₂, hrub, _, hdist⟩ :=
    exists_admissible_quadratic_system_data (d := d) (N := N) hd
  let u₁ := cumulativeSolution hd hT hg₁ le_rfl hrub
  let u₂ := cumulativeSolution hd hT hg₂ le_rfl hrub
  have hup₁ := perturbedFixedPoint_mem_sobolevClosedBall hd hT hg₁ le_rfl hrub
  have hup₂ := perturbedFixedPoint_mem_sobolevClosedBall hd hT hg₂ le_rfl hrub
  refine ⟨M, g₁, g₂, u₁, u₂, hM, hg₁_sm, hg₂_sm,
    cumulativeSolution_ne_zero hd hT hg₁ le_rfl hrub,
    cumulativeSolution_ne_zero hd hT hg₂ le_rfl hrub,
    isQuadraticIntegralSolution_cumulativeSolution hd hT hg₁ le_rfl hrub,
    isQuadraticIntegralSolution_cumulativeSolution hd hT hg₂ le_rfl hrub,
    fun m x ↦ ⟨?_, sobolevVecEval_cumulativeSolution_eq hd hT hg₁ le_rfl hrub m x⟩,
    fun m x ↦ ⟨?_, sobolevVecEval_cumulativeSolution_eq hd hT hg₂ le_rfl hrub m x⟩,
    hdist,
    contractionSigma_pos hd hM hT,
    contractionSigma_lt_one_of_le_half_rho hd hT hM le_rfl hrub,
    norm_cumulativeSolution_sub_le hd hT hg₁ hg₂ le_rfl hrub⟩
  · dsimp only [u₁]
    rw [cumulativeSolution_def]
    exact integrable_kernel_mul_nemytskii hd (hT.memLaplacianL1 m) hg₁.contDiffOn
      hg₁.apply_zero le_rfl hup₁ m x
  · dsimp only [u₂]
    rw [cumulativeSolution_def]
    exact integrable_kernel_mul_nemytskii hd (hT.memLaplacianL1 m) hg₂.contDiffOn
      hg₂.apply_zero le_rfl hup₂ m x

/-- Zero-hypothesis concrete two-component planar (`d = 2, N = 2`) end-to-end solution and
stability instantiation of Theorems 1.3 and 1.4. -/
theorem exists_concrete_quadratic_system_solutions_dim2_vec2 :
    ∃ (M : ℝ) (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (u₁ u₂ : SobolevH2Vec 2 2),
      0 < M ∧
      ContDiff ℝ (⊤ : ℕ∞) g₁ ∧
      ContDiff ℝ (⊤ : ℕ∞) g₂ ∧
      u₁ ≠ 0 ∧
      u₂ ≠ 0 ∧
      IsQuadraticIntegralSolution (Or.inl rfl) (fun _ ↦ unitLaplacianResolvent 2)
        (bumpKernelFamily 2 2)
        (isAdmissibleKernelOperator_bumpUnitResolvent 2 2).memLaplacianL1
        (bumpBaseProfile 2 2) g₁ u₁ ∧
      IsQuadraticIntegralSolution (Or.inl rfl) (fun _ ↦ unitLaplacianResolvent 2)
        (bumpKernelFamily 2 2)
        (isAdmissibleKernelOperator_bumpUnitResolvent 2 2).memLaplacianL1
        (bumpBaseProfile 2 2) g₂ u₂ ∧
      (∀ (m : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
        Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
          bumpKernelFamily 2 2 m (x - y) * g₁ (sobolevVecEval (Or.inl rfl) u₁ y) m) volume ∧
        sobolevVecEval (Or.inl rfl) u₁ x m = sobolevVecEval (Or.inl rfl) (bumpBaseProfile 2 2) x m +
          sobolevH2Eval (Or.inl rfl) (unitLaplacianResolvent 2 (u₁ m)) x *
            ∫ y : EuclideanSpace ℝ (Fin 2),
              bumpKernelFamily 2 2 m (x - y) * g₁ (sobolevVecEval (Or.inl rfl) u₁ y) m) ∧
      (∀ (m : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
        Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
          bumpKernelFamily 2 2 m (x - y) * g₂ (sobolevVecEval (Or.inl rfl) u₂ y) m) volume ∧
        sobolevVecEval (Or.inl rfl) u₂ x m = sobolevVecEval (Or.inl rfl) (bumpBaseProfile 2 2) x m +
          sobolevH2Eval (Or.inl rfl) (unitLaplacianResolvent 2 (u₂ m)) x *
            ∫ y : EuclideanSpace ℝ (Fin 2),
              bumpKernelFamily 2 2 m (x - y) * g₂ (sobolevVecEval (Or.inl rfl) u₂ y) m) ∧
      0 < c1BallVecNorm (targetBallI (Or.inl rfl) (bumpBaseProfile 2 2)) (g₁ - g₂) ∧
      0 < contractionSigma (Or.inl rfl) (fun _ ↦ unitLaplacianResolvent 2)
        (bumpKernelFamily 2 2) (bumpBaseProfile 2 2) M ∧
      contractionSigma (Or.inl rfl) (fun _ ↦ unitLaplacianResolvent 2)
        (bumpKernelFamily 2 2) (bumpBaseProfile 2 2) M < 1 ∧
      ‖u₁ - u₂‖ ≤
        contractionSigma (Or.inl rfl) (fun _ ↦ unitLaplacianResolvent 2)
          (bumpKernelFamily 2 2) (bumpBaseProfile 2 2) M /
          (2 * M * (1 - contractionSigma (Or.inl rfl) (fun _ ↦ unitLaplacianResolvent 2)
            (bumpKernelFamily 2 2) (bumpBaseProfile 2 2) M)) *
          (‖bumpBaseProfile 2 2‖ + 1) *
          c1BallVecNorm (targetBallI (Or.inl rfl) (bumpBaseProfile 2 2)) (g₁ - g₂) :=
  exists_concrete_quadratic_system_solutions (d := 2) (N := 2) (Or.inl rfl)

/-- Zero-hypothesis concrete two-component three-dimensional (`d = 3, N = 2`) end-to-end solution
and stability instantiation of Theorems 1.3 and 1.4. -/
theorem exists_concrete_quadratic_system_solutions_dim3_vec2 :
    ∃ (M : ℝ) (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (u₁ u₂ : SobolevH2Vec 3 2),
      0 < M ∧
      ContDiff ℝ (⊤ : ℕ∞) g₁ ∧
      ContDiff ℝ (⊤ : ℕ∞) g₂ ∧
      u₁ ≠ 0 ∧
      u₂ ≠ 0 ∧
      IsQuadraticIntegralSolution (Or.inr rfl) (fun _ ↦ unitLaplacianResolvent 3)
        (bumpKernelFamily 3 2)
        (isAdmissibleKernelOperator_bumpUnitResolvent 3 2).memLaplacianL1
        (bumpBaseProfile 3 2) g₁ u₁ ∧
      IsQuadraticIntegralSolution (Or.inr rfl) (fun _ ↦ unitLaplacianResolvent 3)
        (bumpKernelFamily 3 2)
        (isAdmissibleKernelOperator_bumpUnitResolvent 3 2).memLaplacianL1
        (bumpBaseProfile 3 2) g₂ u₂ ∧
      (∀ (m : Fin 2) (x : EuclideanSpace ℝ (Fin 3)),
        Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
          bumpKernelFamily 3 2 m (x - y) * g₁ (sobolevVecEval (Or.inr rfl) u₁ y) m) volume ∧
        sobolevVecEval (Or.inr rfl) u₁ x m = sobolevVecEval (Or.inr rfl) (bumpBaseProfile 3 2) x m +
          sobolevH2Eval (Or.inr rfl) (unitLaplacianResolvent 3 (u₁ m)) x *
            ∫ y : EuclideanSpace ℝ (Fin 3),
              bumpKernelFamily 3 2 m (x - y) * g₁ (sobolevVecEval (Or.inr rfl) u₁ y) m) ∧
      (∀ (m : Fin 2) (x : EuclideanSpace ℝ (Fin 3)),
        Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
          bumpKernelFamily 3 2 m (x - y) * g₂ (sobolevVecEval (Or.inr rfl) u₂ y) m) volume ∧
        sobolevVecEval (Or.inr rfl) u₂ x m = sobolevVecEval (Or.inr rfl) (bumpBaseProfile 3 2) x m +
          sobolevH2Eval (Or.inr rfl) (unitLaplacianResolvent 3 (u₂ m)) x *
            ∫ y : EuclideanSpace ℝ (Fin 3),
              bumpKernelFamily 3 2 m (x - y) * g₂ (sobolevVecEval (Or.inr rfl) u₂ y) m) ∧
      0 < c1BallVecNorm (targetBallI (Or.inr rfl) (bumpBaseProfile 3 2)) (g₁ - g₂) ∧
      0 < contractionSigma (Or.inr rfl) (fun _ ↦ unitLaplacianResolvent 3)
        (bumpKernelFamily 3 2) (bumpBaseProfile 3 2) M ∧
      contractionSigma (Or.inr rfl) (fun _ ↦ unitLaplacianResolvent 3)
        (bumpKernelFamily 3 2) (bumpBaseProfile 3 2) M < 1 ∧
      ‖u₁ - u₂‖ ≤
        contractionSigma (Or.inr rfl) (fun _ ↦ unitLaplacianResolvent 3)
          (bumpKernelFamily 3 2) (bumpBaseProfile 3 2) M /
          (2 * M * (1 - contractionSigma (Or.inr rfl) (fun _ ↦ unitLaplacianResolvent 3)
            (bumpKernelFamily 3 2) (bumpBaseProfile 3 2) M)) *
          (‖bumpBaseProfile 3 2‖ + 1) *
          c1BallVecNorm (targetBallI (Or.inr rfl) (bumpBaseProfile 3 2)) (g₁ - g₂) :=
  exists_concrete_quadratic_system_solutions (d := 3) (N := 2) (Or.inr rfl)

end JointSatisfiability

end Papers.arxiv_2506_15069
