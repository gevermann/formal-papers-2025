module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Siebor and Svetlana Tlupova,
   "Localized evaluation and fast summation in the extrapolated regularization method for
   integrals in Stokes flow", arXiv:2507.00156 (v1), https://arxiv.org/abs/2507.00156v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2507_00156.KernelTreecode

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Prolate Spheroid Benchmark, Discrete Error Norms, and Dyadic Treecode Schedule

This module formalizes the translating prolate spheroid single-layer benchmark, discrete root-mean-
square $L^2$ and maximum error norms, and the optimal dyadic treecode parameter schedule of Siebor
and Tlupova (`arXiv:2507.00156v1`) under standard Lean axioms. We establish compactness,
explicit gradient and outward unit normal formulas, smooth regularity, and sharp pole/equator
traction bounds on the spheroid $x_0^2 + 4 x_1^2 + 4 x_2^2 = 1$, subadditivity and sharp
equivalence of the discrete RMS $L^2$ and maximum error norms, and monotonicity and exact
three-dimensional Chebyshev node counts for the dyadic parameter schedule $(\theta, N_0, p)$.

## Main declarations

* `Papers.arxiv_2507_00156.prolateSpheroidLevel`,
  `Papers.arxiv_2507_00156.prolateSpheroidSurface`,
  `Papers.arxiv_2507_00156.prolateSpheroidNormal`,
  `Papers.arxiv_2507_00156.spheroidTraction`,
  `Papers.arxiv_2507_00156.contDiffOn_spheroidTraction`,
  `Papers.arxiv_2507_00156.norm_spheroidTraction_bounds`: translating prolate spheroid level set
  and surface, compactness, outward unit normal, analytical traction density, smooth regularity,
  and sharp pole/equator norm bounds.
* `Papers.arxiv_2507_00156.discreteRmsL2Error`,
  `Papers.arxiv_2507_00156.discreteMaxError`,
  `Papers.arxiv_2507_00156.discreteRmsL2Error_add_le`,
  `Papers.arxiv_2507_00156.discreteRmsL2Error_le_discreteMaxError`,
  `Papers.arxiv_2507_00156.discreteMaxError_le_sqrt_card_mul_discreteRmsL2Error`: discrete RMS
  $L^2$ and maximum error norms, triangle inequalities, and sharp norm equivalence.
* `Papers.arxiv_2507_00156.optimalMacTheta`,
  `Papers.arxiv_2507_00156.dyadicGridSpacing`,
  `Papers.arxiv_2507_00156.optimalLeafCap`,
  `Papers.arxiv_2507_00156.optimalInterpDeg`,
  `Papers.arxiv_2507_00156.coarseLeafCap`,
  `Papers.arxiv_2507_00156.coarseInterpDeg`,
  `Papers.arxiv_2507_00156.treecodeScheduleByLevel`,
  `Papers.arxiv_2507_00156.card_image_boxChebyshevPoint_optimal`: optimal MAC threshold, dyadic
  grid spacing, leaf-capacity and Chebyshev-degree schedules, level-indexed schedule dispatch, and
  exact `(2 * k + 7)^3` node count on non-degenerate boxes.

## Source correspondence

* Sec. 4.1, `\label{error_L2}` — `prolateSpheroidLevel`, `prolateSpheroidSurface`,
  `prolateSpheroidNormal`, `spheroidTraction`, `contDiffOn_spheroidTraction`,
  `norm_spheroidTraction_bounds`, `discreteRmsL2Error`, `discreteMaxError`,
  `discreteRmsL2Error_add_le`, `discreteRmsL2Error_le_discreteMaxError`,
  `discreteMaxError_le_sqrt_card_mul_discreteRmsL2Error`.
* Sec. 4.2, `\label{optimal_params}` — `optimalMacTheta`, `dyadicGridSpacing`, `optimalLeafCap`,
  `optimalInterpDeg`, `coarseLeafCap`, `coarseInterpDeg`, `treecodeScheduleByLevel`,
  `card_image_boxChebyshevPoint_optimal`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_00156

open InnerProductSpace Metric Set
open scoped ContDiff Gradient

private abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Translating Prolate Spheroid & Discrete RMS $L^2$ / Max Error -/

/-- Level-set function $\phi(x) = x_0^2 + 4 x_1^2 + 4 x_2^2 - 1$ defining the prolate spheroid
benchmark surface. -/
def prolateSpheroidLevel (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 0 ^ 2 + 4 * x 1 ^ 2 + 4 * x 2 ^ 2 - 1

theorem prolateSpheroidLevel_def (x : EuclideanSpace ℝ (Fin 3)) :
    prolateSpheroidLevel x = x 0 ^ 2 + 4 * x 1 ^ 2 + 4 * x 2 ^ 2 - 1 := rfl

/-- Prolate spheroid surface $\{x \in \mathbb{R}^3 \mid x_0^2 + 4 x_1^2 + 4 x_2^2 = 1\}$. -/
def prolateSpheroidSurface : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | prolateSpheroidLevel x = 0}

theorem prolateSpheroidSurface_def :
    prolateSpheroidSurface = {x | prolateSpheroidLevel x = 0} := rfl

@[simp, grind =]
theorem mem_prolateSpheroidSurface_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ prolateSpheroidSurface ↔ x 0 ^ 2 + 4 * x 1 ^ 2 + 4 * x 2 ^ 2 = 1 := by
  rw [prolateSpheroidSurface_def, Set.mem_ofPred_eq, prolateSpheroidLevel_def, sub_eq_zero]

/-- The axial pole $(1, 0, 0)$ lies on `prolateSpheroidSurface`. -/
theorem pole_mem_prolateSpheroidSurface :
    WithLp.toLp 2 ![(1 : ℝ), 0, 0] ∈ prolateSpheroidSurface := by
  rw [mem_prolateSpheroidSurface_iff]; norm_num

/-- The equatorial point $(0, 1/2, 0)$ lies on `prolateSpheroidSurface`. -/
theorem equator_mem_prolateSpheroidSurface :
    WithLp.toLp 2 ![(0 : ℝ), (1 / 2 : ℝ), 0] ∈ prolateSpheroidSurface := by
  rw [mem_prolateSpheroidSurface_iff]; norm_num

/-- `prolateSpheroidSurface` is nonempty. -/
theorem prolateSpheroidSurface_nonempty : prolateSpheroidSurface.Nonempty :=
  ⟨WithLp.toLp 2 ![(1 : ℝ), 0, 0], pole_mem_prolateSpheroidSurface⟩

/-- `prolateSpheroidSurface` is a closed subset of $\mathbb{R}^3$. -/
theorem isClosed_prolateSpheroidSurface : IsClosed prolateSpheroidSurface := by
  have hcont : Continuous prolateSpheroidLevel :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.pow 2).add
      (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.pow 2))).add
      (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.pow 2))).sub
      continuous_const
  exact isClosed_singleton.preimage hcont

/-- Every point on `prolateSpheroidSurface` has Euclidean norm at most $1$. -/
theorem norm_le_one_of_mem_prolateSpheroidSurface {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ prolateSpheroidSurface) : ‖x‖ ≤ 1 := by
  rw [mem_prolateSpheroidSurface_iff] at hx
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]

/-- `prolateSpheroidSurface` is compact in $\mathbb{R}^3$. -/
theorem isCompact_prolateSpheroidSurface : IsCompact prolateSpheroidSurface :=
  Metric.isCompact_of_isClosed_isBounded isClosed_prolateSpheroidSurface
    ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun _ hx ↦ by
      rw [mem_closedBall, dist_zero_right]; exact norm_le_one_of_mem_prolateSpheroidSurface hx⟩)

/-- Guarded bounds $\frac{1}{4} \le 1 - \frac{3}{4} x_0^2 \le 1$ on `prolateSpheroidSurface`. -/
theorem spheroid_radicand_bounds {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ prolateSpheroidSurface) :
    1 / 4 ≤ 1 - 3 * x 0 ^ 2 / 4 ∧ 1 - 3 * x 0 ^ 2 / 4 ≤ 1 := by
  rw [mem_prolateSpheroidSurface_iff] at hx
  have hx0_le : x 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  exact ⟨by linarith, by nlinarith [sq_nonneg (x 0)]⟩

/-- Exact gradient formula $\nabla \phi(x) = (2 x_0, 8 x_1, 8 x_2)$. -/
theorem gradient_prolateSpheroidLevel (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ prolateSpheroidLevel x = WithLp.toLp 2 ![2 * x 0, 8 * x 1, 8 * x 2] := by
  let p₀ : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p₁ : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  let p₂ : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 2
  have hd0 : HasFDerivAt (fun y : Vec3 ↦ p₀ y ^ 2) ((2 * p₀ x) • p₀) x := by
    simpa [pow_one] using p₀.hasFDerivAt.pow 2
  have hd1 : HasFDerivAt (fun y : Vec3 ↦ 4 * p₁ y ^ 2) ((8 * p₁ x) • p₁) x := by
    have hpow : HasFDerivAt (fun y : Vec3 ↦ p₁ y ^ 2) ((2 * p₁ x) • p₁) x := by
      simpa [pow_one] using p₁.hasFDerivAt.pow 2
    refine (hpow.const_mul (4 : ℝ)).congr_fderiv ?_
    ext w
    simp
    ring
  have hd2 : HasFDerivAt (fun y : Vec3 ↦ 4 * p₂ y ^ 2) ((8 * p₂ x) • p₂) x := by
    have hpow : HasFDerivAt (fun y : Vec3 ↦ p₂ y ^ 2) ((2 * p₂ x) • p₂) x := by
      simpa [pow_one] using p₂.hasFDerivAt.pow 2
    refine (hpow.const_mul (4 : ℝ)).congr_fderiv ?_
    ext w
    simp
    ring
  have hfd : HasFDerivAt prolateSpheroidLevel
      ((2 * p₀ x) • p₀ + (8 * p₁ x) • p₁ + (8 * p₂ x) • p₂) x := by
    have hsub := ((hd0.add hd1).add hd2).sub (hasFDerivAt_const (1 : ℝ) x)
    refine hsub.congr_fderiv ?_
    ext w
    simp
  refine (hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv ?_)).gradient
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Fin.succ_zero_eq_one, Function.comp_apply,
    star_trivial, p₀, p₁, p₂, PiLp.proj_apply]
  ring

/-- Euclidean norm $\|\nabla \phi(x)\| = 4 \sqrt{1 - 3 x_0^2 / 4}$ on `prolateSpheroidSurface`. -/
theorem norm_gradient_prolateSpheroidLevel {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ prolateSpheroidSurface) :
    ‖∇ prolateSpheroidLevel x‖ = 4 * Real.sqrt (1 - 3 * x 0 ^ 2 / 4) := by
  have hx_eq := mem_prolateSpheroidSurface_iff.mp hx
  have hsq : ‖∇ prolateSpheroidLevel x‖ ^ 2 = (4 * Real.sqrt (1 - 3 * x 0 ^ 2 / 4)) ^ 2 := by
    rw [gradient_prolateSpheroidLevel, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hrad : 0 ≤ 1 - 3 * x 0 ^ 2 / 4 := by linarith [(spheroid_radicand_bounds hx).1]
    rw [mul_pow, Real.sq_sqrt hrad]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Fin.succ_zero_eq_one, Function.comp_apply]
    linear_combination 16 * hx_eq
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Unit outward normal to `prolateSpheroidSurface`, normalizing $\nabla \phi(x)$. -/
def prolateSpheroidNormal (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖∇ prolateSpheroidLevel x‖⁻¹ • ∇ prolateSpheroidLevel x

theorem prolateSpheroidNormal_def (x : EuclideanSpace ℝ (Fin 3)) :
    prolateSpheroidNormal x = ‖∇ prolateSpheroidLevel x‖⁻¹ • ∇ prolateSpheroidLevel x := rfl

/-- `prolateSpheroidNormal` has unit Euclidean norm at every point of `prolateSpheroidSurface`. -/
theorem norm_prolateSpheroidNormal {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ prolateSpheroidSurface) : ‖prolateSpheroidNormal x‖ = 1 := by
  have hrad := (spheroid_radicand_bounds hx).1
  have hpos : 0 < 4 * Real.sqrt (1 - 3 * x 0 ^ 2 / 4) := by positivity
  have hgn : ‖∇ prolateSpheroidLevel x‖ ≠ 0 := by
    rw [norm_gradient_prolateSpheroidLevel hx]; exact hpos.ne'
  rw [prolateSpheroidNormal_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgn]

/-- Analytical surface traction density on the translating prolate spheroid:
$f_0(\mathbf{x}) = F_0 / \sqrt{1 - 3 x_0^2 / 4}$, $f_1 = f_2 = 0$. -/
def spheroidTraction (F₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![F₀ / Real.sqrt (1 - 3 * x 0 ^ 2 / 4), 0, 0]

theorem spheroidTraction_def (F₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spheroidTraction F₀ x = WithLp.toLp 2 ![F₀ / Real.sqrt (1 - 3 * x 0 ^ 2 / 4), 0, 0] := rfl

@[simp, grind =]
theorem spheroidTraction_apply_zero (F₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spheroidTraction F₀ x 0 = F₀ / Real.sqrt (1 - 3 * x 0 ^ 2 / 4) := rfl

@[simp, grind =]
theorem spheroidTraction_apply_one (F₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spheroidTraction F₀ x 1 = 0 := rfl

@[simp, grind =]
theorem spheroidTraction_apply_two (F₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spheroidTraction F₀ x 2 = 0 := rfl

/-- `spheroidTraction F₀` is $C^\infty$-smooth on the open slab $\{x \mid |x_0| < 2 / \sqrt{3}\}$
containing `prolateSpheroidSurface`. -/
theorem contDiffOn_spheroidTraction (F₀ : ℝ) :
    ContDiffOn ℝ ⊤ (spheroidTraction F₀)
      {x : EuclideanSpace ℝ (Fin 3) | |x 0| < 2 / Real.sqrt 3} := by
  intro x hx
  have hx_lt : 3 * x 0 ^ 2 / 4 < 1 := by
    have hsq : x 0 ^ 2 < 4 / 3 := by
      have := pow_lt_pow_left₀ hx (abs_nonneg (x 0)) (by decide : 2 ≠ 0)
      rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)] at this
      linarith
    linarith
  have hrad_ne : 1 - 3 * x 0 ^ 2 / 4 ≠ 0 := by linarith
  have hsqrt_ne : Real.sqrt (1 - 3 * x 0 ^ 2 / 4) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith)).ne'
  have hrad_cd : ContDiffAt ℝ ⊤ (fun y : Vec3 ↦ 1 - 3 * y 0 ^ 2 / 4) x := by
    let p₀ : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
    have hp₀ : ContDiffAt ℝ ⊤ (fun y : Vec3 ↦ y 0) x := p₀.contDiff.contDiffAt
    exact (contDiffAt_const (c := (1 : ℝ))).sub
      (((contDiffAt_const (c := (3 : ℝ))).mul (hp₀.pow 2)).div_const (4 : ℝ))
  have h0_cd : ContDiffAt ℝ ⊤ (fun y : Vec3 ↦ F₀ / Real.sqrt (1 - 3 * y 0 ^ 2 / 4)) x :=
    contDiffAt_const.div (hrad_cd.sqrt hrad_ne) hsqrt_ne
  have heq : spheroidTraction F₀ =
      fun y ↦ (F₀ / Real.sqrt (1 - 3 * y 0 ^ 2 / 4)) • WithLp.toLp 2 ![(1 : ℝ), 0, 0] := by
    ext y i; fin_cases i <;> simp [spheroidTraction_def]
  rw [heq]
  exact (h0_cd.smul contDiffAt_const).contDiffWithinAt

/-- `spheroidTraction F₀` is continuous on `prolateSpheroidSurface`. -/
theorem continuousOn_spheroidTraction (F₀ : ℝ) :
    ContinuousOn (spheroidTraction F₀) prolateSpheroidSurface := by
  refine (contDiffOn_spheroidTraction F₀).continuousOn.mono fun x hx ↦ ?_
  have hle : x 0 ^ 2 ≤ 1 := by
    have := mem_prolateSpheroidSurface_iff.mp hx
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have hsq : |x 0| ^ 2 < (2 / Real.sqrt 3) ^ 2 := by
    rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-- Closed-form Euclidean norm $\|f(x)\| = |F_0| / \sqrt{1 - 3 x_0^2 / 4}$ of `spheroidTraction`. -/
theorem norm_spheroidTraction_eq (F₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖spheroidTraction F₀ x‖ = |F₀| / Real.sqrt (1 - 3 * x 0 ^ 2 / 4) := by
  have hsq : ‖spheroidTraction F₀ x‖ ^ 2 = (|F₀| / Real.sqrt (1 - 3 * x 0 ^ 2 / 4)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, spheroidTraction_apply_zero,
      spheroidTraction_apply_one, spheroidTraction_apply_two]
    simp [div_pow, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Sharp bounds `|F₀| ≤ ‖spheroidTraction F₀ x‖ ≤ 2 * |F₀|` on `prolateSpheroidSurface`, with
exact attainment at the equator `(0, 1/2, 0)` and pole `(1, 0, 0)`. -/
theorem norm_spheroidTraction_bounds (F₀ : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ prolateSpheroidSurface) :
    |F₀| ≤ ‖spheroidTraction F₀ x‖ ∧ ‖spheroidTraction F₀ x‖ ≤ 2 * |F₀| := by
  obtain ⟨hlo, hhi⟩ := spheroid_radicand_bounds hx
  have hsqrt_lo : 1 / 2 ≤ Real.sqrt (1 - 3 * x 0 ^ 2 / 4) := by
    have h14 : (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h14]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_hi : Real.sqrt (1 - 3 * x 0 ^ 2 / 4) ≤ 1 :=
    (Real.sqrt_le_sqrt hhi).trans_eq Real.sqrt_one
  rw [norm_spheroidTraction_eq]
  constructor
  · exact (le_div_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_left hsqrt_hi (abs_nonneg F₀)).trans_eq (mul_one _))
  · exact (div_le_div_of_nonneg_left (abs_nonneg F₀) (by norm_num) hsqrt_lo).trans_eq (by ring)

/-- Exact attainment of the upper traction bound `2 * |F₀|` at the pole `(1, 0, 0)`. -/
theorem norm_spheroidTraction_pole (F₀ : ℝ) :
    ‖spheroidTraction F₀ (WithLp.toLp 2 ![(1 : ℝ), 0, 0])‖ = 2 * |F₀| := by
  rw [norm_spheroidTraction_eq]
  simp only [Matrix.cons_val_zero]
  have hrad : 1 - 3 * (1 : ℝ) ^ 2 / 4 = (1 / 2) ^ 2 := by norm_num
  rw [hrad, Real.sqrt_sq (by norm_num)]
  ring

/-- Exact attainment of the lower traction bound `|F₀|` at the equator `(0, 1/2, 0)`. -/
theorem norm_spheroidTraction_equator (F₀ : ℝ) :
    ‖spheroidTraction F₀ (WithLp.toLp 2 ![(0 : ℝ), (1 / 2 : ℝ), 0])‖ = |F₀| := by
  rw [norm_spheroidTraction_eq]; norm_num

/-- Discrete RMS $L^2$ error $\|e\|_2 = \left(\frac{1}{|Y|} \sum_{y \in Y} \|e(y)\|^2\right)^{1/2}$.
-/
def discreteRmsL2Error (Y : Finset (EuclideanSpace ℝ (Fin 3)))
    (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt ((∑ y ∈ Y, ‖e y‖ ^ 2) / (Y.card : ℝ))

theorem discreteRmsL2Error_def (Y : Finset (EuclideanSpace ℝ (Fin 3)))
    (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    discreteRmsL2Error Y e = Real.sqrt ((∑ y ∈ Y, ‖e y‖ ^ 2) / (Y.card : ℝ)) := rfl

/-- Discrete maximum norm error $\max_{y \in Y} \|e(y)\|$. -/
def discreteMaxError (Y : Finset (EuclideanSpace ℝ (Fin 3))) (hY : Y.Nonempty)
    (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Y.sup' hY (fun y ↦ ‖e y‖)

theorem discreteMaxError_def (Y : Finset (EuclideanSpace ℝ (Fin 3))) (hY : Y.Nonempty)
    (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    discreteMaxError Y hY e = Y.sup' hY (fun y ↦ ‖e y‖) := rfl

/-- Nonnegativity of `discreteRmsL2Error`. -/
theorem discreteRmsL2Error_nonneg (Y : Finset (EuclideanSpace ℝ (Fin 3)))
    (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ discreteRmsL2Error Y e := Real.sqrt_nonneg _

/-- Nonnegativity of `discreteMaxError` on any nonempty target set `Y`. -/
theorem discreteMaxError_nonneg (Y : Finset (EuclideanSpace ℝ (Fin 3))) (hY : Y.Nonempty)
    (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ discreteMaxError Y hY e := by
  obtain ⟨y, hy⟩ := hY
  exact (norm_nonneg (e y)).trans (Finset.le_sup' (fun z ↦ ‖e z‖) hy)

/-- On a nonempty target set `Y`, `discreteRmsL2Error Y e` vanishes if and only if `e` vanishes at
every point of `Y`. -/
theorem discreteRmsL2Error_eq_zero_iff (Y : Finset (EuclideanSpace ℝ (Fin 3))) (hY : Y.Nonempty)
    (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    discreteRmsL2Error Y e = 0 ↔ ∀ y ∈ Y, e y = 0 := by
  have hcard : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
  have hsum_nn : 0 ≤ ∑ y ∈ Y, ‖e y‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [discreteRmsL2Error_def, Real.sqrt_eq_zero (div_nonneg hsum_nn hcard.le),
    div_eq_zero_iff, or_iff_left hcard.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp

/-- `discreteMaxError Y hY e` vanishes if and only if `e` vanishes at every point of `Y`. -/
theorem discreteMaxError_eq_zero_iff (Y : Finset (EuclideanSpace ℝ (Fin 3))) (hY : Y.Nonempty)
    (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    discreteMaxError Y hY e = 0 ↔ ∀ y ∈ Y, e y = 0 := by
  constructor
  · intro h y hy
    have hle : ‖e y‖ ≤ 0 := h ▸ Finset.le_sup' (fun z ↦ ‖e z‖) hy
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  · intro h
    refine le_antisymm (Finset.sup'_le hY _ fun y hy ↦ by rw [h y hy, norm_zero])
      (discreteMaxError_nonneg Y hY e)

/-- Triangle inequality for `discreteMaxError`. -/
theorem discreteMaxError_add_le (Y : Finset (EuclideanSpace ℝ (Fin 3))) (hY : Y.Nonempty)
    (e₁ e₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    discreteMaxError Y hY (fun y ↦ e₁ y + e₂ y) ≤
      discreteMaxError Y hY e₁ + discreteMaxError Y hY e₂ := by
  refine Finset.sup'_le hY _ fun y hy ↦ (norm_add_le _ _).trans ?_
  exact add_le_add (Finset.le_sup' (fun z ↦ ‖e₁ z‖) hy) (Finset.le_sup' (fun z ↦ ‖e₂ z‖) hy)

/-- Triangle inequality (Minkowski subadditivity) for `discreteRmsL2Error`. -/
theorem discreteRmsL2Error_add_le (Y : Finset (EuclideanSpace ℝ (Fin 3)))
    (e₁ e₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    discreteRmsL2Error Y (fun y ↦ e₁ y + e₂ y) ≤
      discreteRmsL2Error Y e₁ + discreteRmsL2Error Y e₂ := by
  have hs1 : 0 ≤ ∑ y ∈ Y, ‖e₁ y‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs2 : 0 ≤ ∑ y ∈ Y, ‖e₂ y‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs12 : 0 ≤ ∑ y ∈ Y, ‖e₁ y + e₂ y‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs : ∑ y ∈ Y, ‖e₁ y‖ * ‖e₂ y‖ ≤
      Real.sqrt (∑ y ∈ Y, ‖e₁ y‖ ^ 2) * Real.sqrt (∑ y ∈ Y, ‖e₂ y‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Y (fun y ↦ ‖e₁ y‖) (fun y ↦ ‖e₂ y‖)
  have hsum_sq : ∑ y ∈ Y, ‖e₁ y + e₂ y‖ ^ 2 ≤
      (Real.sqrt (∑ y ∈ Y, ‖e₁ y‖ ^ 2) + Real.sqrt (∑ y ∈ Y, ‖e₂ y‖ ^ 2)) ^ 2 := by
    calc ∑ y ∈ Y, ‖e₁ y + e₂ y‖ ^ 2
        ≤ ∑ y ∈ Y, (‖e₁ y‖ + ‖e₂ y‖) ^ 2 := Finset.sum_le_sum fun y _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = (∑ y ∈ Y, ‖e₁ y‖ ^ 2) + 2 * (∑ y ∈ Y, ‖e₁ y‖ * ‖e₂ y‖) +
            (∑ y ∈ Y, ‖e₂ y‖ ^ 2) := by
          simp_rw [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
          ring_nf
      _ ≤ (∑ y ∈ Y, ‖e₁ y‖ ^ 2) +
            2 * (Real.sqrt (∑ y ∈ Y, ‖e₁ y‖ ^ 2) * Real.sqrt (∑ y ∈ Y, ‖e₂ y‖ ^ 2)) +
            (∑ y ∈ Y, ‖e₂ y‖ ^ 2) := by gcongr
      _ = (Real.sqrt (∑ y ∈ Y, ‖e₁ y‖ ^ 2) + Real.sqrt (∑ y ∈ Y, ‖e₂ y‖ ^ 2)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hs1, Real.sq_sqrt hs2]; ring
  have hsqrt_sum : Real.sqrt (∑ y ∈ Y, ‖e₁ y + e₂ y‖ ^ 2) ≤
      Real.sqrt (∑ y ∈ Y, ‖e₁ y‖ ^ 2) + Real.sqrt (∑ y ∈ Y, ‖e₂ y‖ ^ 2) :=
    (Real.sqrt_le_sqrt hsum_sq).trans_eq (Real.sqrt_sq (by positivity))
  simp only [discreteRmsL2Error_def, Real.sqrt_div hs12, Real.sqrt_div hs1, Real.sqrt_div hs2]
  rw [← add_div]
  exact div_le_div_of_nonneg_right hsqrt_sum (Real.sqrt_nonneg _)

/-- Upper bound $\|e\|_2 \le \|e\|_\infty$ relating the discrete RMS $L^2$ error to the maximum
error on any nonempty target set `Y`. -/
theorem discreteRmsL2Error_le_discreteMaxError (Y : Finset (EuclideanSpace ℝ (Fin 3)))
    (hY : Y.Nonempty) (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    discreteRmsL2Error Y e ≤ discreteMaxError Y hY e := by
  have hcard : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
  have hM : 0 ≤ discreteMaxError Y hY e := discreteMaxError_nonneg Y hY e
  have hsum : ∑ y ∈ Y, ‖e y‖ ^ 2 ≤ (Y.card : ℝ) * (discreteMaxError Y hY e) ^ 2 := by
    calc ∑ y ∈ Y, ‖e y‖ ^ 2
        ≤ ∑ _ ∈ Y, (discreteMaxError Y hY e) ^ 2 := Finset.sum_le_sum fun y hy ↦
          pow_le_pow_left₀ (norm_nonneg _) (Finset.le_sup' (fun z ↦ ‖e z‖) hy) 2
      _ = (Y.card : ℝ) * (discreteMaxError Y hY e) ^ 2 := by simp
  rw [discreteRmsL2Error_def]
  exact (Real.sqrt_le_sqrt ((div_le_iff₀ hcard).mpr (by linarith))).trans_eq (Real.sqrt_sq hM)

/-- Inverse bound $\|e\|_\infty \le \sqrt{|Y|} \|e\|_2$ bounding the discrete maximum error by the
RMS $L^2$ error on any nonempty target set `Y`. -/
theorem discreteMaxError_le_sqrt_card_mul_discreteRmsL2Error
    (Y : Finset (EuclideanSpace ℝ (Fin 3))) (hY : Y.Nonempty)
    (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    discreteMaxError Y hY e ≤ Real.sqrt (Y.card : ℝ) * discreteRmsL2Error Y e := by
  have hcard : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
  have hsum_nn : 0 ≤ ∑ y ∈ Y, ‖e y‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [discreteRmsL2Error_def, Real.sqrt_div hsum_nn,
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr hcard).ne']
  refine Finset.sup'_le hY _ fun y hy ↦ ?_
  have hle : ‖e y‖ ^ 2 ≤ ∑ z ∈ Y, ‖e z‖ ^ 2 :=
    Finset.single_le_sum (fun z _ ↦ sq_nonneg ‖e z‖) hy
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hle)

/-! ### Section 2: Optimal Dyadic Treecode Parameter Schedule -/

/-- Optimal multipole acceptance criterion (MAC) threshold $\theta = 0.6 = 3/5$. -/
def optimalMacTheta : ℝ := 3 / 5

theorem optimalMacTheta_def : optimalMacTheta = 3 / 5 := rfl

/-- `optimalMacTheta` lies strictly in the admissible MAC interval $(0, 1)$. -/
theorem optimalMacTheta_mem_Ioo : 0 < optimalMacTheta ∧ optimalMacTheta < 1 := by
  rw [optimalMacTheta_def]; norm_num

/-- Dyadic grid spacing $h_k = 2^{-k} / 64$ for $k \ge 0$. -/
def dyadicGridSpacing (k : ℕ) : ℝ := (1 / 64 : ℝ) / (2 : ℝ) ^ k

theorem dyadicGridSpacing_def (k : ℕ) :
    dyadicGridSpacing k = (1 / 64 : ℝ) / (2 : ℝ) ^ k := rfl

@[simp, grind =]
theorem dyadicGridSpacing_zero : dyadicGridSpacing 0 = 1 / 64 := by
  rw [dyadicGridSpacing_def]; norm_num

/-- Strict positivity of the dyadic grid spacing $h_k$ at every refinement step $k$. -/
theorem dyadicGridSpacing_pos (k : ℕ) : 0 < dyadicGridSpacing k := by
  rw [dyadicGridSpacing_def]; positivity

/-- Halving recurrence $h_{k+1} = h_k / 2$ for `dyadicGridSpacing`. -/
theorem dyadicGridSpacing_succ (k : ℕ) :
    dyadicGridSpacing (k + 1) = dyadicGridSpacing k / 2 := by
  simp only [dyadicGridSpacing_def, pow_succ]; ring

/-- `dyadicGridSpacing` is strictly decreasing with refinement index $k$. -/
theorem strictAnti_dyadicGridSpacing : StrictAnti dyadicGridSpacing :=
  strictAnti_nat_of_succ_lt fun k ↦ by
    rw [dyadicGridSpacing_succ]; exact half_lt_self (dyadicGridSpacing_pos k)

/-- Optimal treecode leaf capacity $N_0(k) = 2000 \cdot 2^k$. -/
def optimalLeafCap (k : ℕ) : ℕ := 2000 * 2 ^ k

theorem optimalLeafCap_def (k : ℕ) : optimalLeafCap k = 2000 * 2 ^ k := rfl

@[simp, grind =]
theorem optimalLeafCap_zero : optimalLeafCap 0 = 2000 := by rw [optimalLeafCap_def]; norm_num

/-- Doubling recurrence $N_0(k + 1) = 2 N_0(k)$ for `optimalLeafCap`. -/
theorem optimalLeafCap_succ (k : ℕ) : optimalLeafCap (k + 1) = 2 * optimalLeafCap k := by
  simp only [optimalLeafCap_def, pow_succ]; ring

/-- `optimalLeafCap` is strictly increasing with refinement index $k$. -/
theorem strictMono_optimalLeafCap : StrictMono optimalLeafCap :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [optimalLeafCap_succ]
    have hpos : 0 < optimalLeafCap k := by rw [optimalLeafCap_def]; positivity
    omega

/-- Optimal Chebyshev interpolation degree $p(k) = 6 + 2 k$. -/
def optimalInterpDeg (k : ℕ) : ℕ := 6 + 2 * k

theorem optimalInterpDeg_def (k : ℕ) : optimalInterpDeg k = 6 + 2 * k := rfl

@[simp, grind =]
theorem optimalInterpDeg_zero : optimalInterpDeg 0 = 6 := rfl

/-- Degree increment recurrence $p(k + 1) = p(k) + 2$ for `optimalInterpDeg`. -/
theorem optimalInterpDeg_succ (k : ℕ) : optimalInterpDeg (k + 1) = optimalInterpDeg k + 2 := by
  simp only [optimalInterpDeg_def]; omega

/-- Every degree in the `optimalInterpDeg` schedule is at least $1$. -/
theorem one_le_optimalInterpDeg (k : ℕ) : 1 ≤ optimalInterpDeg k := by
  rw [optimalInterpDeg_def]; omega

/-- `optimalInterpDeg` is strictly increasing with refinement index $k$. -/
theorem strictMono_optimalInterpDeg : StrictMono optimalInterpDeg :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [optimalInterpDeg_succ]; omega

/-- Coarse-grid ($1/h < 64$) leaf capacity $N_0 = 1000$. -/
def coarseLeafCap : ℕ := 1000

theorem coarseLeafCap_def : coarseLeafCap = 1000 := rfl

/-- Coarse-grid ($1/h < 64$) Chebyshev degree $p = 6$. -/
def coarseInterpDeg : ℕ := 6

theorem coarseInterpDeg_def : coarseInterpDeg = 6 := rfl

/-- Dyadic treecode schedule $(N_0, p)$ indexed by refinement level $m$ where $1/h = 2^m$. -/
def treecodeScheduleByLevel (m : ℕ) : ℕ × ℕ :=
  if m < 6 then (coarseLeafCap, coarseInterpDeg)
  else (optimalLeafCap (m - 6), optimalInterpDeg (m - 6))

theorem treecodeScheduleByLevel_def (m : ℕ) :
    treecodeScheduleByLevel m =
      if m < 6 then (coarseLeafCap, coarseInterpDeg)
      else (optimalLeafCap (m - 6), optimalInterpDeg (m - 6)) := rfl

/-- Coarse-grid schedule evaluation `(1000, 6)` when `m < 6` ($1/h < 64$). -/
theorem treecodeScheduleByLevel_of_lt {m : ℕ} (hm : m < 6) :
    treecodeScheduleByLevel m = (1000, 6) := by
  rw [treecodeScheduleByLevel_def, ite_eq_left hm, coarseLeafCap_def, coarseInterpDeg_def]

/-- Fine-grid schedule evaluation `(optimalLeafCap (m - 6), optimalInterpDeg (m - 6))` for `m ≥ 6`
($1/h \ge 64$). -/
theorem treecodeScheduleByLevel_of_ge {m : ℕ} (hm : 6 ≤ m) :
    treecodeScheduleByLevel m = (optimalLeafCap (m - 6), optimalInterpDeg (m - 6)) := by
  rw [treecodeScheduleByLevel_def, ite_eq_right (not_lt_of_ge hm)]

/-- Benchmark schedule value `(2000, 6)` at level `m = 6` ($h = 1/64$). -/
theorem treecodeScheduleByLevel_six : treecodeScheduleByLevel 6 = (2000, 6) := by
  rw [treecodeScheduleByLevel_of_ge le_rfl]; simp

/-- Benchmark schedule value `(4000, 8)` at level `m = 7` ($h = 1/128$). -/
theorem treecodeScheduleByLevel_seven : treecodeScheduleByLevel 7 = (4000, 8) := by
  rw [treecodeScheduleByLevel_of_ge (by decide)]
  simp [optimalLeafCap_def, optimalInterpDeg_def]

/-- Benchmark schedule value `(8000, 10)` at level `m = 8` ($h = 1/256$). -/
theorem treecodeScheduleByLevel_eight : treecodeScheduleByLevel 8 = (8000, 10) := by
  rw [treecodeScheduleByLevel_of_ge (by decide)]
  simp [optimalLeafCap_def, optimalInterpDeg_def]

/-- Exact 3D Chebyshev node count `(2 * k + 7)^3` on any non-degenerate box `B` under the optimal
degree schedule `optimalInterpDeg k = 6 + 2 * k`. -/
theorem card_image_boxChebyshevPoint_optimal {B : AxisBox3} (hB : B.IsNonDegenerate) (k : ℕ) :
    (by classical exact (Finset.univ.image (boxChebyshevPoint B (optimalInterpDeg k))).card) =
      (2 * k + 7) ^ 3 := by
  rw [card_image_boxChebyshevPoint hB (optimalInterpDeg k), optimalInterpDeg_def]
  ring_nf

end Papers.arxiv_2507_00156

end
