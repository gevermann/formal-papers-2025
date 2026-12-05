module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijia Zhai, "Is the Frequency Principle
   always valid?", arXiv:2508.17323 (v1), https://arxiv.org/abs/2508.17323. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17323.ModalOperators
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem

/-!
# Variable-Direction Rodrigues Alignment and Wigner Zonal Mixing

Formalizes Section 4.1 (`sphereharmoic0331.tex`, lines 1106–1199) and the Wigner conjugation
analysis at line 1499 of `arXiv:2508.17323v1` (*Is the Frequency Principle always valid?* by
Qijia Zhai):
1. **Rodrigues rotation geometry on $\mathbb{S}^2$**: unit-norm axis properties, exact
   orthogonality and unit determinant (`rodriguesMatrix w ∈ Matrix.specialOrthogonalGroup (Fin 3)
   ℝ`) for every unit direction `‖w‖ = 1`, north-pole alignment $R_w e_3 = w$, and the bundled
   Euclidean linear isometry `rodriguesIsometry` pulling $\mathrm{ReLU}(\langle w, x \rangle)$
   back to the local axisymmetric frame $\mathrm{ReLU}(\langle e_3, R_w^{-1} x \rangle)$.
2. **Wigner zonal mixing, unit $\ell^2$-norm, and conjugation counterexample**: exact degree-$\ell$
   addition-theorem mixing $Y_\ell^0(R_w^{-1} x) = \sum_{j=-\ell}^\ell D_{j, 0}^{(\ell)}(w)
   Y_\ell^j(x)$, exact $\ell^2$-unitarity $\sum_{j=-\ell}^\ell |D_{j, 0}^{(\ell)}(w)|^2 = 1$ on
   $\mathbb{R}^3 \setminus \{0\}$, uniform bound $\|D_{j, 0}^{(\ell)}(w)\| \le 1$, and concrete
   unit-sphere counterexamples refuting the unconjugated formula written on line 1499.

The global Funk–Hecke expansion (`\eqref{reluglobalform}`) and $L^2(\mathbb{S}^2)$ series
convergence are formalized in `GlobalExpansion`. All proofs rely only on standard Lean axioms.

## Main declarations

* **Rodrigues $\mathrm{SO}(3)$ operators and local-frame pullback**: `norm_rodriguesAxis`,
  `inner_rodriguesAxis_northPole`, `inner_rodriguesAxis_self`, `rodriguesMatrix_southPole`,
  `rodriguesMatrix_transpose_mul_self`, `rodriguesMatrix_mul_transpose_self`,
  `det_rodriguesMatrix`, `rodriguesMatrix_mem_specialOrthogonalGroup`,
  `rodriguesMatrix_mulVec_northPole`, `rodriguesIsometry`, `rodriguesIsometry_northPole`,
  `inner_northPole_rodriguesIsometry_symm`, `relu_inner_eq_rodriguesIsometry_symm`.
* **Wigner zonal mixing, unitarity, and line 1499 counterexamples**: `sphereHarmonic3D_zero_right`,
  `wignerZonal_northPole`, `zonalHarmonic_inner_eq_sum_wignerZonal`,
  `zonalHarmonic_rodrigues_eq_sum_wignerZonal`, `sphereHarmonic3D_zero_rodriguesIsometry_symm`,
  `sum_norm_sq_wignerZonal`, `norm_wignerZonal_le_one`,
  `unconjugated_wigner_sum_colatSpherePoint_pi_div_two_ne`,
  `not_forall_unconjugated_wigner_sum_eq_zonalHarmonic`.

## Source correspondence

* Section 4.1, `\label{subsec:NeuronExpansionVariableDir}` (`sphereharmoic0331.tex`, lines
  1106–1199): Rodrigues rotation matrix $R_{w_i}$ (lines 1168–1179), local-frame pullback
  $\tilde{x} = R_{w_i}^{-1} x$ (lines 1182–1191), and rotated zonal harmonic mixing (lines
  1193–1199).
* Section 4.4 (`sphereharmoic0331.tex`, line 1499): Wigner zonal column representation and complex
  conjugation analysis.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17323

open MeasureTheory
open scoped Real Topology RealInnerProductSpace

/-! ### 1. Rodrigues Rotation Matrix, $\mathrm{SO}(3)$ Membership, and Local-Frame Pullback -/

private lemma norm_one_coord_sq_sum {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ = 1) :
    w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
  have hsq := congrArg (· ^ 2) hw
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, one_pow] at hsq
  simpa only [Real.norm_eq_abs, sq_abs] using hsq

private def rodriguesExplicit (w : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦
    if i = 0 then
      if j = 0 then 1 - w 0 ^ 2 / (1 + w 2)
      else if j = 1 then -w 0 * w 1 / (1 + w 2)
      else w 0
    else if i = 1 then
      if j = 0 then -w 0 * w 1 / (1 + w 2)
      else if j = 1 then 1 - w 1 ^ 2 / (1 + w 2)
      else w 1
    else
      if j = 0 then -w 0
      else if j = 1 then -w 1
      else w 2

private lemma one_add_coord_two_pos {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ = 1)
    (hxy : 0 < w 0 ^ 2 + w 1 ^ 2) : 0 < 1 + w 2 := by
  have hsum := norm_one_coord_sq_sum hw
  have hw2_le : w 2 ≤ 1 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hprod : 0 < (1 - w 2) * (1 + w 2) := by nlinarith
  nlinarith

private lemma fin_three_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private lemma rodriguesMatrix_eq_explicit_of_xy_pos {w : EuclideanSpace ℝ (Fin 3)}
    (hw : ‖w‖ = 1) (hxy : 0 < w 0 ^ 2 + w 1 ^ 2) :
    rodriguesMatrix w = rodriguesExplicit w := by
  have hsum := norm_one_coord_sq_sum hw
  have hw2_lo : -1 ≤ w 2 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hw2_hi : w 2 ≤ 1 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have h1w : 1 + w 2 ≠ 0 := (one_add_coord_two_pos hw hxy).ne'
  have hr : Real.sqrt (w 0 ^ 2 + w 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hxy).ne'
  have hsq_sqrt : Real.sqrt (w 0 ^ 2 + w 1 ^ 2) ^ 2 = 1 - w 2 ^ 2 := by
    rw [Real.sq_sqrt hxy.le]; linarith
  have hw1_sq : w 1 ^ 2 = 1 - w 0 ^ 2 - w 2 ^ 2 := by linarith
  have hcos : Real.cos (Real.arccos (w 2)) = w 2 := Real.cos_arccos hw2_lo hw2_hi
  have hsin : Real.sin (Real.arccos (w 2)) = Real.sqrt (w 0 ^ 2 + w 1 ^ 2) := by
    rw [Real.sin_arccos, show 1 - w 2 ^ 2 = w 0 ^ 2 + w 1 ^ 2 by linarith]
  rw [rodriguesMatrix_of_xy_pos hxy, hcos, hsin]
  ext i j
  rcases fin_three_cases i with rfl | rfl | rfl <;>
    rcases fin_three_cases j with rfl | rfl | rfl <;>
    simp only [rodriguesExplicit, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      skewMatrix_zero_zero, skewMatrix_zero_one, skewMatrix_zero_two,
      skewMatrix_one_zero, skewMatrix_one_one, skewMatrix_one_two,
      skewMatrix_two_zero, skewMatrix_two_one, skewMatrix_two_two,
      rodriguesAxis_zero, rodriguesAxis_one, rodriguesAxis_two, smul_eq_mul] <;>
    field_simp [hr, h1w] <;>
    (repeat rw [hsq_sqrt]) <;>
    (repeat rw [hw1_sq]) <;>
    ring

/-- Unit Euclidean norm of the horizontal rotation axis `rodriguesAxis w` away from the polar
axis ($w_0^2 + w_1^2 > 0$). -/
theorem norm_rodriguesAxis {w : EuclideanSpace ℝ (Fin 3)} (hxy : 0 < w 0 ^ 2 + w 1 ^ 2) :
    ‖rodriguesAxis w‖ = 1 := by
  have hr : Real.sqrt (w 0 ^ 2 + w 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hxy).ne'
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, rodriguesAxis_zero, rodriguesAxis_one, rodriguesAxis_two]
  field_simp [hr]
  linarith [Real.sq_sqrt hxy.le]

/-- Orthogonality between `rodriguesAxis w` and `northPole`. -/
@[simp, grind =] theorem inner_rodriguesAxis_northPole (w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (rodriguesAxis w) northPole = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp

/-- Orthogonality between `rodriguesAxis w` and the target direction `w`. -/
@[simp, grind =] theorem inner_rodriguesAxis_self (w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (rodriguesAxis w) w = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [Fin.isValue, star_trivial, rodriguesAxis_zero, rodriguesAxis_one, rodriguesAxis_two,
    mul_zero, add_zero]
  ring

/-- At the south pole `-northPole`, `rodriguesMatrix` evaluates to $\mathrm{diag}(1, -1, -1)$. -/
@[simp] theorem rodriguesMatrix_southPole :
    rodriguesMatrix (-northPole) = Matrix.diagonal ![1, -1, -1] := by
  rw [rodriguesMatrix_def]
  simp

/-- Column-orthogonality $R_w^\top R_w = I_3$ of `rodriguesMatrix w` for every unit vector
$w \in \mathbb{S}^2$. -/
theorem rodriguesMatrix_transpose_mul_self {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ = 1) :
    (rodriguesMatrix w).transpose * rodriguesMatrix w = 1 := by
  by_cases hxy : 0 < w 0 ^ 2 + w 1 ^ 2
  · have hsum := norm_one_coord_sq_sum hw
    have h1w : 1 + w 2 ≠ 0 := (one_add_coord_two_pos hw hxy).ne'
    rw [rodriguesMatrix_eq_explicit_of_xy_pos hw hxy]
    ext i j
    rcases fin_three_cases i with rfl | rfl | rfl <;>
      rcases fin_three_cases j with rfl | rfl | rfl <;>
      simp only [rodriguesExplicit, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      field_simp [h1w]
    · linear_combination w 0 ^ 2 * hsum
    · linear_combination w 0 * w 1 * hsum
    · linear_combination -w 0 * hsum
    · linear_combination w 0 * w 1 * hsum
    · linear_combination w 1 ^ 2 * hsum
    · linear_combination -w 1 * hsum
    · linear_combination -w 0 * hsum
    · linear_combination -w 1 * hsum
    · exact hsum
  · simp only [rodriguesMatrix_def, hxy, ↓reduceIte]
    split_ifs
    · simp
    · ext i j
      rcases fin_three_cases i with rfl | rfl | rfl <;>
        rcases fin_three_cases j with rfl | rfl | rfl <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Row-orthogonality $R_w R_w^\top = I_3$ of `rodriguesMatrix w` for every unit vector
$w \in \mathbb{S}^2$. -/
theorem rodriguesMatrix_mul_transpose_self {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ = 1) :
    rodriguesMatrix w * (rodriguesMatrix w).transpose = 1 :=
  mul_eq_one_comm.mpr (rodriguesMatrix_transpose_mul_self hw)

/-- Unit determinant $\det(R_w) = 1$ of `rodriguesMatrix w` for every unit vector
$w \in \mathbb{S}^2$. -/
theorem det_rodriguesMatrix {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ = 1) :
    (rodriguesMatrix w).det = 1 := by
  by_cases hxy : 0 < w 0 ^ 2 + w 1 ^ 2
  · have hsum := norm_one_coord_sq_sum hw
    have h1w : 1 + w 2 ≠ 0 := (one_add_coord_two_pos hw hxy).ne'
    rw [rodriguesMatrix_eq_explicit_of_xy_pos hw hxy, Matrix.det_fin_three]
    simp only [rodriguesExplicit, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [h1w]
    linear_combination (1 + w 2) * hsum
  · simp only [rodriguesMatrix_def, hxy, ↓reduceIte]
    split_ifs
    · simp
    · simp [Matrix.det_diagonal, Fin.prod_univ_three]

/-- Membership of `rodriguesMatrix w` in $\mathrm{SO}(3)$ (`Matrix.specialOrthogonalGroup (Fin 3)
ℝ`) for every unit vector $w \in \mathbb{S}^2$. -/
theorem rodriguesMatrix_mem_specialOrthogonalGroup {w : EuclideanSpace ℝ (Fin 3)}
    (hw : ‖w‖ = 1) :
    rodriguesMatrix w ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (rodriguesMatrix_mul_transpose_self hw),
      det_rodriguesMatrix hw⟩

/-- North-pole alignment $R_w e_3 = w$ for every unit vector $w \in \mathbb{S}^2$. -/
theorem rodriguesMatrix_mulVec_northPole {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ = 1) :
    WithLp.toLp 2 ((rodriguesMatrix w).mulVec northPole.ofLp) = w := by
  have hsum := norm_one_coord_sq_sum hw
  by_cases hxy : 0 < w 0 ^ 2 + w 1 ^ 2
  · rw [rodriguesMatrix_eq_explicit_of_xy_pos hw hxy]
    ext i
    rcases fin_three_cases i with rfl | rfl | rfl <;>
      simp [rodriguesExplicit, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · have hw0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have hw2_sq : w 2 ^ 2 = 1 := by nlinarith
    simp only [rodriguesMatrix_def, hxy, ↓reduceIte]
    split_ifs with hw2
    · have hw2_eq : w 2 = 1 := by nlinarith
      ext i
      rcases fin_three_cases i with rfl | rfl | rfl <;>
        simp [Matrix.one_mulVec, hw0, hw1, hw2_eq]
    · have hw2_eq : w 2 = -1 := by nlinarith
      ext i
      rcases fin_three_cases i with rfl | rfl | rfl <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw0, hw1, hw2_eq]

/-- Euclidean orthogonal linear isometry $R_w : \mathbb{R}^3 \simeq_{\ell_2} \mathbb{R}^3$ induced
by `rodriguesMatrix w` for a unit vector $w \in \mathbb{S}^2$. -/
def rodriguesIsometry {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ = 1) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ((rodriguesMatrix w).mulVec x.ofLp)
  invFun x := WithLp.toLp 2 ((rodriguesMatrix w).transpose.mulVec x.ofLp)
  map_add' x y := by
    ext i; simp [Matrix.mulVec_add]
  map_smul' c x := by
    ext i; simp [Matrix.mulVec_smul]
  left_inv x := by
    ext i
    have hmul : (rodriguesMatrix w).transpose.mulVec ((rodriguesMatrix w).mulVec x.ofLp) = x.ofLp :=
      by rw [Matrix.mulVec_mulVec, rodriguesMatrix_transpose_mul_self hw, Matrix.one_mulVec]
    exact congrFun hmul i
  right_inv x := by
    ext i
    have hmul : (rodriguesMatrix w).mulVec ((rodriguesMatrix w).transpose.mulVec x.ofLp) = x.ofLp :=
      by rw [Matrix.mulVec_mulVec, rodriguesMatrix_mul_transpose_self hw, Matrix.one_mulVec]
    exact congrFun hmul i
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    simp_rw [sq]
    change dotProduct ((rodriguesMatrix w).mulVec x.ofLp) ((rodriguesMatrix w).mulVec x.ofLp) =
      dotProduct x.ofLp x.ofLp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      rodriguesMatrix_transpose_mul_self hw, Matrix.one_mulVec]

/-- Forward evaluation of `rodriguesIsometry` via `rodriguesMatrix` multiplication. -/
@[simp, grind =] theorem rodriguesIsometry_apply {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ = 1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    rodriguesIsometry hw x = WithLp.toLp 2 ((rodriguesMatrix w).mulVec x.ofLp) := by rfl

/-- Inverse evaluation of `rodriguesIsometry` via transpose `rodriguesMatrix` multiplication. -/
@[simp, grind =] theorem rodriguesIsometry_symm_apply {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ = 1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (rodriguesIsometry hw).symm x =
      WithLp.toLp 2 ((rodriguesMatrix w).transpose.mulVec x.ofLp) := by rfl

/-- `rodriguesIsometry hw` maps `northPole` to `w`. -/
theorem rodriguesIsometry_northPole {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ = 1) :
    rodriguesIsometry hw northPole = w :=
  rodriguesMatrix_mulVec_northPole hw

/-- `(rodriguesIsometry hw).symm` maps `w` back to `northPole`. -/
theorem rodriguesIsometry_symm_self {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ = 1) :
    (rodriguesIsometry hw).symm w = northPole :=
  (LinearIsometryEquiv.symm_apply_eq (rodriguesIsometry hw)).mpr
    (rodriguesIsometry_northPole hw).symm

/-- Local-frame inner product identity $\langle e_3, R_w^{-1} x \rangle = \langle w, x \rangle$. -/
theorem inner_northPole_rodriguesIsometry_symm {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ = 1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ northPole ((rodriguesIsometry hw).symm x) = inner ℝ w x := by
  rw [← (rodriguesIsometry hw).inner_map_map, rodriguesIsometry_northPole hw,
    LinearIsometryEquiv.apply_symm_apply]

/-- Local-frame ReLU pullback identity
$\mathrm{ReLU}(\langle w, x \rangle) = \mathrm{ReLU}(\langle e_3, R_w^{-1} x \rangle)$. -/
theorem relu_inner_eq_rodriguesIsometry_symm {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ = 1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Real.relu (inner ℝ w x) = Real.relu (inner ℝ northPole ((rodriguesIsometry hw).symm x)) :=
  relu_inner_eq_northPole_of_linearIsometryEquiv (rodriguesIsometry hw)
    (rodriguesIsometry_northPole hw)

/-! ### 2. Wigner Zonal Column Mixing, Unit $\ell^2$-Norm, and Conjugation Counterexample -/

private lemma inner_colatSpherePoint_eq_sphericalCos (τ φ τ' φ' : ℝ) :
    inner ℝ (SphericalHarmonic.colatSpherePoint τ φ : EuclideanSpace ℝ (Fin 3))
        (SphericalHarmonic.colatSpherePoint τ' φ' : EuclideanSpace ℝ (Fin 3)) =
      SphericalHarmonic.sphericalCos φ' τ' φ τ := by
  rw [SphericalHarmonic.coe_colatSpherePoint, SphericalHarmonic.coe_colatSpherePoint,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    SphericalHarmonic.sphericalCos_comm, SphericalHarmonic.sphericalCos_def, Real.cos_sub]
  simp only [Fin.isValue, star_trivial, SphericalHarmonic.polarPoint3D_zero,
    SphericalHarmonic.polarPoint3D_one, SphericalHarmonic.polarPoint3D_two]
  ring

private lemma sqrt_div_mul_inv_eq_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * (b / a) = Real.sqrt (b / a) := by
  have hba : 0 ≤ b / a := div_nonneg hb.le ha.le
  have hab : 0 ≤ a / b := div_nonneg ha.le hb.le
  rw [← sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hba) (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hab, Real.sq_sqrt hba]
  field_simp [ha.ne', hb.ne']

/-- Ambient zonal ($j = 0$) evaluation of `SphericalHarmonic.sphereHarmonic3D` on $\mathbb{S}^2$ in
terms of `Polynomial.legendre` at $\langle e_3, \omega \rangle$. -/
theorem sphereHarmonic3D_zero_right (ℓ : ℕ)
    (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    SphericalHarmonic.sphereHarmonic3D ℓ 0 ω =
      ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) *
        (Polynomial.legendre ℓ).eval
          (inner ℝ northPole (ω : EuclideanSpace ℝ (Fin 3))) : ℝ) : ℂ) := by
  obtain ⟨τ, hτ, φ, _, rfl⟩ := SphericalHarmonic.exists_colatSpherePoint_eq ω
  rw [SphericalHarmonic.sphereHarmonic3D_colatSpherePoint ℓ 0 hτ φ,
    SphericalHarmonic.sphericalHarmonic_zero_right, inner_northPole_colatSpherePoint]

/-- At `northPole`, the Wigner zonal column element equals $\delta_{j, 0}$. -/
theorem wignerZonal_northPole (ℓ : ℕ) (j : ℤ) :
    wignerZonal ℓ j northPole = if j = 0 then 1 else 0 := by
  rw [← coe_northPoleSphere, wignerZonal_sphere, ← colatSpherePoint_zero_left 0,
    SphericalHarmonic.sphereHarmonic3D_colatSpherePoint ℓ j ⟨le_rfl, Real.pi_pos.le⟩ 0]
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte]
    rw [SphericalHarmonic.sphericalHarmonic_zero_right, Real.cos_zero,
      Polynomial.legendre_eval_one, mul_one, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul]
    have hmul : Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) *
        Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      field_simp [(by positivity : (2 * (ℓ : ℝ) + 1) ≠ 0), (by positivity : (4 * π : ℝ) ≠ 0)]
      exact Real.sqrt_one
    simp [hmul]
  · simp only [hj, ↓reduceIte]
    rw [SphericalHarmonic.sphericalHarmonic_zero_phi_of_ne_zero ℓ hj 0, star_zero, mul_zero]

/-- Coordinate-free spherical harmonic addition theorem in Wigner zonal form: for any unit vector
$w \in \mathbb{S}^2$ and point $x \in \mathbb{S}^2$,
$\sqrt{\frac{2\ell + 1}{4\pi}} P_\ell(\langle w, x \rangle) =
\sum_{j = -\ell}^\ell D_{j, 0}^{(\ell)}(w) Y_\ell^j(x)$. -/
theorem zonalHarmonic_inner_eq_sum_wignerZonal {w : EuclideanSpace ℝ (Fin 3)}
    (hw : ‖w‖ = 1) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (ℓ : ℕ) :
    ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) *
      (Polynomial.legendre ℓ).eval (inner ℝ w (x : EuclideanSpace ℝ (Fin 3))) : ℝ) : ℂ) =
      ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
        wignerZonal ℓ j w * SphericalHarmonic.sphereHarmonic3D ℓ j x := by
  let wSphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
  obtain ⟨τ, hτ, φ, _, hw_eq⟩ := SphericalHarmonic.exists_colatSpherePoint_eq wSphere
  obtain ⟨τ', hτ', φ', _, rfl⟩ := SphericalHarmonic.exists_colatSpherePoint_eq x
  have hw_coe : w = (SphericalHarmonic.colatSpherePoint τ φ : EuclideanSpace ℝ (Fin 3)) :=
    congrArg Subtype.val hw_eq.symm
  rw [hw_coe, inner_colatSpherePoint_eq_sphericalCos, Complex.ofReal_mul,
    SphericalHarmonic.legendre_sphericalCos ℓ φ' φ hτ' hτ, ← mul_assoc, ← Complex.ofReal_mul,
    sqrt_div_mul_inv_eq_sqrt (by positivity : (0 : ℝ) < 2 * (ℓ : ℝ) + 1)
      (by positivity : (0 : ℝ) < 4 * π), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [wignerZonal_sphere, SphericalHarmonic.sphereHarmonic3D_colatSpherePoint ℓ j hτ φ,
    SphericalHarmonic.sphereHarmonic3D_colatSpherePoint ℓ j hτ' φ']
  ring

/-- Rotated zonal harmonic mixing identity: for every unit direction $w \in \mathbb{S}^2$, point
$x \in \mathbb{S}^2$, and degree $\ell \in \mathbb{N}$,
$\sqrt{\frac{2\ell + 1}{4\pi}} P_\ell(\langle e_3, R_w^{-1} x \rangle) =
\sum_{j = -\ell}^\ell D_{j, 0}^{(\ell)}(w) Y_\ell^j(x)$. -/
theorem zonalHarmonic_rodrigues_eq_sum_wignerZonal {w : EuclideanSpace ℝ (Fin 3)}
    (hw : ‖w‖ = 1) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (ℓ : ℕ) :
    ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) *
      (Polynomial.legendre ℓ).eval
        (inner ℝ northPole ((rodriguesIsometry hw).symm (x : EuclideanSpace ℝ (Fin 3)))) :
        ℝ) : ℂ) =
      ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
        wignerZonal ℓ j w * SphericalHarmonic.sphereHarmonic3D ℓ j x := by
  rw [inner_northPole_rodriguesIsometry_symm hw, zonalHarmonic_inner_eq_sum_wignerZonal hw x ℓ]

/-- Ambient `sphereHarmonic3D` form of the rotated zonal harmonic mixing identity:
$Y_\ell^0(R_w^{-1} x) = \sum_{j = -\ell}^\ell D_{j, 0}^{(\ell)}(w) Y_\ell^j(x)$. -/
theorem sphereHarmonic3D_zero_rodriguesIsometry_symm {w : EuclideanSpace ℝ (Fin 3)}
    (hw : ‖w‖ = 1) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (ℓ : ℕ) :
    SphericalHarmonic.sphereHarmonic3D ℓ 0
        ⟨(rodriguesIsometry hw).symm (x : EuclideanSpace ℝ (Fin 3)),
          mem_sphere_zero_iff_norm.mpr (by
            rw [LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.mp x.2])⟩ =
      ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
        wignerZonal ℓ j w * SphericalHarmonic.sphereHarmonic3D ℓ j x := by
  rw [sphereHarmonic3D_zero_right]
  exact zonalHarmonic_rodrigues_eq_sum_wignerZonal hw x ℓ

/-- Exact $\ell^2$-unitarity $\sum_{j = -\ell}^\ell \|D_{j, 0}^{(\ell)}(w)\|^2 = 1$ of the Wigner
zonal column on $\mathbb{R}^3 \setminus \{0\}$. -/
theorem sum_norm_sq_wignerZonal {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) (ℓ : ℕ) :
    ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ‖wignerZonal ℓ j w‖ ^ 2 = 1 := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u : EuclideanSpace ℝ (Fin 3) := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  let uSphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  have hdiag := congrArg (fun z : ℂ ↦
      (((Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) : ℝ) : ℂ) * z).re)
    (zonalHarmonic_inner_eq_sum_wignerZonal hu uSphere ℓ)
  have hlhs : (((Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) : ℝ) : ℂ) *
      ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) *
        (Polynomial.legendre ℓ).eval (inner ℝ u (uSphere : EuclideanSpace ℝ (Fin 3))) : ℝ) :
        ℂ)).re = 1 := by
    have hinner : inner ℝ u (uSphere : EuclideanSpace ℝ (Fin 3)) = 1 := by
      change inner ℝ u u = 1
      rw [real_inner_self_eq_norm_sq, hu, one_pow]
    rw [hinner, Polynomial.legendre_eval_one, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re,
      ← Real.sqrt_mul (by positivity)]
    field_simp [(by positivity : (2 * (ℓ : ℝ) + 1) ≠ 0), (by positivity : (4 * π : ℝ) ≠ 0)]
    exact Real.sqrt_one
  rw [hlhs, Finset.mul_sum, Complex.re_sum] at hdiag
  rw [hdiag]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hhom : wignerZonal ℓ j u = wignerZonal ℓ j w :=
    wignerZonal_smul_pos ℓ j (inv_pos.mpr hpos) w
  have hconj : ((Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) : ℝ) : ℂ) *
      (wignerZonal ℓ j u * SphericalHarmonic.sphereHarmonic3D ℓ j uSphere) =
      wignerZonal ℓ j w * star (wignerZonal ℓ j w) := by
    rw [← hhom, show (u : EuclideanSpace ℝ (Fin 3)) = (uSphere : EuclideanSpace ℝ (Fin 3)) from rfl,
      wignerZonal_sphere, star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hconj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Uniform bound $\|D_{j, 0}^{(\ell)}(w)\| \le 1$ for all $\ell \in \mathbb{N}$, $j \in
\mathbb{Z}$, and $w \in \mathbb{R}^3$. -/
theorem norm_wignerZonal_le_one (ℓ : ℕ) (j : ℤ) (w : EuclideanSpace ℝ (Fin 3)) :
    ‖wignerZonal ℓ j w‖ ≤ 1 := by
  by_cases hw : w = 0
  · simp [hw]
  · by_cases hj : |j| ≤ (ℓ : ℤ)
    · have hmem : j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ := by
        rw [Finset.mem_Icc]; rw [abs_le] at hj; exact hj
      have hsq : ‖wignerZonal ℓ j w‖ ^ 2 ≤ 1 := by
        rw [← sum_norm_sq_wignerZonal hw ℓ]
        exact Finset.single_le_sum (f := fun k ↦ ‖wignerZonal ℓ k w‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) hmem
      nlinarith [norm_nonneg (wignerZonal ℓ j w)]
    · rw [wignerZonal_eq_zero_of_abs_gt (not_le.mp hj), norm_zero]
      exact zero_le_one

/-- Concrete unit-sphere counterexample at $\ell = 1$ and $\tau = \phi = \pi / 2$
($w = x = (0, 1, 0) \in \mathbb{S}^2$): replacing `wignerZonal` by the unconjugated polar formula
$\sqrt{4\pi / (2\ell + 1)}\,Y_\ell^j(\tau, \phi)$ yields $-\sqrt{3 / (4\pi)}$, contradicting
$\sqrt{3 / (4\pi)}\,P_1(\langle x, x \rangle) = +\sqrt{3 / (4\pi)}$. -/
theorem unconjugated_wigner_sum_colatSpherePoint_pi_div_two_ne :
    let x := SphericalHarmonic.colatSpherePoint (π / 2) (π / 2)
    (∑ j ∈ Finset.Icc (-(1 : ℤ)) 1,
      (((Real.sqrt (4 * π / (2 * (1 : ℝ) + 1)) : ℝ) : ℂ) *
        polarHarmonic 1 j (π / 2) (π / 2)) *
        SphericalHarmonic.sphereHarmonic3D 1 j x) ≠
      ((Real.sqrt ((2 * (1 : ℝ) + 1) / (4 * π)) *
        (Polynomial.legendre 1).eval
          (inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))) : ℝ) : ℂ) := by
  intro x heq
  have hmem : π / 2 ∈ Set.Icc (0 : ℝ) π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hIcc : Finset.Icc (-(1 : ℤ)) 1 = {-1, 0, 1} := by decide
  have hexp_pos : Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * ((π / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((1 : ℤ) : ℂ) * ((π / 2 : ℝ) : ℂ) = (π : ℂ) / 2 * Complex.I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hexp_neg : Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * ((π / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show Complex.I * ((-1 : ℤ) : ℂ) * ((π / 2 : ℝ) : ℂ) = -((π : ℂ) / 2 * Complex.I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hy0 : SphericalHarmonic.sphericalHarmonic 1 0 (π / 2) (π / 2) = 0 := by
    rw [SphericalHarmonic.sphericalHarmonic_zero_right, Real.cos_pi_div_two,
      Polynomial.legendre_one, Polynomial.eval_X, mul_zero, Complex.ofReal_zero]
  have hy1 : SphericalHarmonic.sphericalHarmonic 1 1 (π / 2) (π / 2) =
      -((SphericalHarmonic.normFactor 1 1 : ℂ) * Complex.I) := by
    rw [SphericalHarmonic.sphericalHarmonic_def, Real.assocLegendre_one_one_cos_pi_div_two,
      hexp_pos, mul_neg_one, Complex.ofReal_neg, neg_mul]
  have hym1 : SphericalHarmonic.sphericalHarmonic 1 (-1) (π / 2) (π / 2) =
      -((SphericalHarmonic.normFactor 1 1 : ℂ) * Complex.I) := by
    have hnf : SphericalHarmonic.normFactor 1 (-1) * (1 / 2 : ℝ) =
        SphericalHarmonic.normFactor 1 1 := by
      simpa using SphericalHarmonic.normFactor_neg_mul_factorial_ratio (n := 1) (k := 1) le_rfl
    rw [SphericalHarmonic.sphericalHarmonic_def, Real.assocLegendre_one_neg_one_cos_pi_div_two,
      hnf, hexp_neg, mul_neg]
  rw [show (2 : ℝ) * 1 + 1 = 3 by norm_num] at heq
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    at heq
  dsimp only [x] at heq
  rw [SphericalHarmonic.sphereHarmonic3D_colatSpherePoint 1 (-1) hmem (π / 2),
    SphericalHarmonic.sphereHarmonic3D_colatSpherePoint 1 0 hmem (π / 2),
    SphericalHarmonic.sphereHarmonic3D_colatSpherePoint 1 1 hmem (π / 2),
    polarHarmonic_apply, polarHarmonic_apply, polarHarmonic_apply,
    hym1, hy0, hy1, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp (SphericalHarmonic.colatSpherePoint (π / 2) (π / 2)).2,
    one_pow, Polynomial.legendre_eval_one, mul_one] at heq
  have hlhs :
      (((Real.sqrt (4 * π / 3) : ℝ) : ℂ) *
        -((SphericalHarmonic.normFactor 1 1 : ℂ) * Complex.I)) *
        -((SphericalHarmonic.normFactor 1 1 : ℂ) * Complex.I) +
      ((((Real.sqrt (4 * π / 3) : ℝ) : ℂ) * 0) * 0 +
      (((Real.sqrt (4 * π / 3) : ℝ) : ℂ) *
        -((SphericalHarmonic.normFactor 1 1 : ℂ) * Complex.I)) *
        -((SphericalHarmonic.normFactor 1 1 : ℂ) * Complex.I)) =
      ((-2 * Real.sqrt (4 * π / 3) * SphericalHarmonic.normFactor 1 1 ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination 2 * ((Real.sqrt (4 * π / 3) : ℝ) : ℂ) *
      (SphericalHarmonic.normFactor 1 1 : ℂ) ^ 2 * Complex.I_sq
  rw [hlhs] at heq
  have hre := Complex.ofReal_injective heq
  have hpos_rhs : 0 < Real.sqrt (3 / (4 * π)) := Real.sqrt_pos.mpr (by positivity)
  have h1 : 0 ≤ Real.sqrt (4 * π / 3) := Real.sqrt_nonneg _
  have h2 : 0 ≤ SphericalHarmonic.normFactor 1 1 ^ 2 := sq_nonneg _
  nlinarith

/-- Universal refutation on $\mathbb{S}^2$: replacing `wignerZonal` by the unconjugated formula
$\sqrt{4\pi / (2\ell + 1)}\,Y_\ell^j(w)$ falsifies `zonalHarmonic_rodrigues_eq_sum_wignerZonal`. -/
theorem not_forall_unconjugated_wigner_sum_eq_zonalHarmonic :
    ¬ ∀ (w : EuclideanSpace ℝ (Fin 3)) (hw : ‖w‖ = 1)
      (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (ℓ : ℕ),
      ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
        (((Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) : ℝ) : ℂ) *
          SphericalHarmonic.sphereHarmonic3D ℓ j ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩) *
          SphericalHarmonic.sphereHarmonic3D ℓ j x =
        ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) *
          (Polynomial.legendre ℓ).eval
            (inner ℝ northPole
              ((rodriguesIsometry hw).symm (x : EuclideanSpace ℝ (Fin 3)))) : ℝ) : ℂ) := by
  intro hall
  let x := SphericalHarmonic.colatSpherePoint (π / 2) (π / 2)
  have hx_norm : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hmem : π / 2 ∈ Set.Icc (0 : ℝ) π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hspec := hall (x : EuclideanSpace ℝ (Fin 3)) hx_norm x 1
  have hsub : (⟨(x : EuclideanSpace ℝ (Fin 3)), mem_sphere_zero_iff_norm.mpr hx_norm⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = x := Subtype.ext rfl
  rw [hsub, inner_northPole_rodriguesIsometry_symm hx_norm] at hspec
  refine unconjugated_wigner_sum_colatSpherePoint_pi_div_two_ne ?_
  simpa only [x, Nat.cast_one, Int.cast_one,
    sphereHarmonic3D_eq_polarHarmonic 1 _ hmem (π / 2)] using hspec

end Papers.arxiv_2508_17323
