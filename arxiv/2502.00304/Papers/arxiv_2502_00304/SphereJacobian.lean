module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Deng, Hanwen Zhang, Jin Lu, Haijian Sun,
   "HoP: Homeomorphic Polar Learning for Hard Constrained Optimization", arXiv:2502.00304 (v1),
   https://arxiv.org/abs/2502.00304v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00304.PolarHomeomorphisms
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Sphere Tangent Space and Polar-Spherical Jacobian Determinant

This module formalizes the differential geometry and Jacobian determinant of the
higher-dimensional homeomorphic polar-spherical transformation
$$\hat{\mathbf{y}}(\psi, \mathbf{v}_\theta) = \mathbf{y}_0 + \tan(\psi)\,\mathbf{v}_\theta$$
(`sphericalHopChart`) on `EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_00304.sphereTangentSubspace`: the tangent subspace
  $T_{\mathbf{v}} S^{d-1} = (\mathbb{R}\mathbf{v})^\perp \subseteq \mathbb{R}^d$.
- `Papers.arxiv_2502_00304.mem_sphereTangentSubspace_of_hasDerivAt_eventually_mem_sphere` and
  `Papers.arxiv_2502_00304.finrank_sphereTangentSubspace`: velocity orthogonality for curves on
  $S^{d-1}$ and $\mathrm{finrank}_{\mathbb{R}}(T_{\mathbf{v}} S^{d-1}) = d - 1$.
- `Papers.arxiv_2502_00304.eq_zero_of_smul_add_sum_smul_eq_zero`,
  `Papers.arxiv_2502_00304.orthonormal_augmentedSphereFrame`,
  `Papers.arxiv_2502_00304.linearIndependent_augmentedSphereFrame`, and
  `Papers.arxiv_2502_00304.augmentedSphereOrthonormalBasis`: linear independence and
  orthonormality of $\{\mathbf{v}, \mathbf{w}_1, \dots, \mathbf{w}_{d-1}\}$ in $\mathbb{R}^d$.
- `Papers.arxiv_2502_00304.hasDerivAt_sphericalHopChart_angle`,
  `Papers.arxiv_2502_00304.hasDerivAt_sphericalHopChart_curve`,
  `Papers.arxiv_2502_00304.hasFDerivAt_sphericalHopChart`, and
  `Papers.arxiv_2502_00304.sphericalJacobianMatrix_col_eq_fderiv`: radial, spherical-tangent, and
  joint Fréchet derivatives of `sphericalHopChart` bridged column-by-column to
  `sphericalJacobianMatrix`.
- `Papers.arxiv_2502_00304.sphericalJacobianMatrix`,
  `Papers.arxiv_2502_00304.det_sphericalJacobianMatrix`,
  `Papers.arxiv_2502_00304.det_sphericalJacobianMatrix_of_pos_orientation`, and
  `Papers.arxiv_2502_00304.abs_det_sphericalJacobianMatrix_of_mem_Ico`: the $d \times d$
  Jacobian matrix and its signed, oriented, and absolute determinant formulas.
- `Papers.arxiv_2502_00304.jacobian_negative_orientation_counterexample` and
  `Papers.arxiv_2502_00304.jacobian_zero_at_psi_zero`: counterexamples for frame orientation and
  boundary collapse at $\psi = 0$, paired with `injOn_sphericalHopChart_Ioo_sphere`.

## Source correspondence

- `main.tex` (`arXiv:2502.00304v1`), Appendix B.1
  (`\label{sec:phi_v_mapping}`, lines 967–1116):
  - Eq. `\label{eq:phi_v_mapping}` and radial derivative: `sphericalHopChart`,
    `hasDerivAt_sphericalHopChart_angle`, `hasDerivAt_sphericalHopChart_angle_of_mem_Ioo`.
  - Lemma `\label{lemma_tangent_space}`: `sphereTangentSubspace`, `hasDerivAt_inner_self_two_mul`,
    `inner_deriv_eq_zero_of_eventually_mem_sphere`,
    `mem_sphereTangentSubspace_of_hasDerivAt_eventually_mem_sphere`,
    `mem_sphereTangentSubspace_of_hasDerivAt_norm_eq_one`, `finrank_sphereTangentSubspace`,
    `exists_orthonormalBasis_sphereTangentSubspace`, `exists_orthonormal_tangent_frame`.
  - Lemma `\label{lemma_linear_independence}`: `eq_zero_of_smul_add_sum_smul_eq_zero`,
    `orthonormal_cons_of_mem_sphere`, `linearIndependent_cons_of_mem_sphere`,
    `augmentedSphereFrame`, `orthonormal_augmentedSphereFrame`,
    `linearIndependent_augmentedSphereFrame`, `augmentedSphereOrthonormalBasis`.
  - Spherical derivatives and Jacobian determinant: `hasDerivAt_sphericalHopChart_curve`,
    `hasFDerivAt_sphericalHopChart_direction`, `hasFDerivAt_sphericalHopChart`,
    `sphericalJacobianMatrix_col_eq_fderiv`, `sphereFrameMatrix`, `sphericalJacobianMatrix`,
    `norm_radial_partial_column`, `norm_spherical_partial_column`,
    `norm_spherical_partial_column_of_mem_Ico`, `det_sphericalJacobianMatrix`,
    `det_sphericalJacobianMatrix_of_pos_orientation`,
    `abs_det_sphericalJacobianMatrix_of_mem_Ico`,
    `abs_det_sphericalJacobianMatrix_eq_prod_column_norms`.

## Formalization Notes

- Appendix B.1 writes $\det(\mathrm{D}\hat{\mathbf{y}}(\psi, \mathbf{v}_\theta)) =
  \tan(\psi)^{d-1}\sec^2(\psi)$ for any orthonormal basis of $T_{\mathbf{v}_\theta}S^{d-1}$. An
  orthogonal frame matrix has determinant $\pm 1$, so the signed determinant carries the frame
  orientation (`jacobian_negative_orientation_counterexample`), while the formula holds verbatim
  under positive orientation (`det_sphericalJacobianMatrix_of_pos_orientation`) and for
  $|\det(\mathrm{D}\hat{\mathbf{y}})|$ on $[0, \pi/2)$
  (`abs_det_sphericalJacobianMatrix_of_mem_Ico`).
- Appendix B defines $\mathcal{P} = [0, \pi/2) \times S^{d-1}$ as diffeomorphically embedded into
  $\mathbb{R}^d$; for $d \ge 2$, $\psi = 0$ collapses $\{0\} \times S^{d-1}$ to $\mathbf{y}_0$
  with zero Jacobian determinant (`jacobian_zero_at_psi_zero`), whereas `sphericalHopChart` is
  injective on $(0, \pi/2) \times S^{d-1}$ (`injOn_sphericalHopChart_Ioo_sphere`).
-/

public section

namespace Papers.arxiv_2502_00304

open Filter InnerProductSpace Metric Real Set Topology
open scoped Matrix RealInnerProductSpace

/-! ### Tangent Subspace of the Unit Sphere -/

section TangentSpace

/-- The tangent subspace $(\mathbb{R}\mathbf{v})^\perp$ of the Euclidean sphere at `v`. -/
noncomputable def sphereTangentSubspace {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (Submodule.span ℝ {v})ᗮ

/-- Definitional unfolding of `sphereTangentSubspace`. -/
theorem sphereTangentSubspace_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    sphereTangentSubspace v = (Submodule.span ℝ {v})ᗮ :=
  (rfl)

@[simp, grind =]
theorem mem_sphereTangentSubspace_iff {d : ℕ} {v w : EuclideanSpace ℝ (Fin d)} :
    w ∈ sphereTangentSubspace v ↔ ⟪v, w⟫_ℝ = 0 := by
  rw [sphereTangentSubspace_def, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- Symmetric inner-product characterization of membership in `sphereTangentSubspace v`. -/
theorem mem_sphereTangentSubspace_iff_inner_left {d : ℕ} {v w : EuclideanSpace ℝ (Fin d)} :
    w ∈ sphereTangentSubspace v ↔ ⟪w, v⟫_ℝ = 0 := by
  rw [mem_sphereTangentSubspace_iff, real_inner_comm]

/-- Differentiating $\langle \gamma(\theta), \gamma(\theta) \rangle$ at $\theta_0$ gives
$2\langle \gamma(\theta_0), \gamma'(\theta_0) \rangle$. -/
theorem hasDerivAt_inner_self_two_mul {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    {v' : EuclideanSpace ℝ (Fin d)} {θ₀ : ℝ} (hγ : HasDerivAt γ v' θ₀) :
    HasDerivAt (fun θ ↦ ⟪γ θ, γ θ⟫_ℝ) (2 * ⟪γ θ₀, v'⟫_ℝ) θ₀ := by
  convert hγ.inner ℝ hγ using 1
  rw [real_inner_comm v' (γ θ₀)]
  ring

/-- If a differentiable curve $\gamma$ locally lies on the unit sphere around $\theta_0$, its
velocity $v'$ at $\theta_0$ is orthogonal to $\gamma(\theta_0)$. -/
theorem inner_deriv_eq_zero_of_eventually_mem_sphere {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {v' : EuclideanSpace ℝ (Fin d)} {θ₀ : ℝ}
    (hγ : HasDerivAt γ v' θ₀)
    (hsphere : ∀ᶠ θ in 𝓝 θ₀, γ θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ⟪γ θ₀, v'⟫_ℝ = 0 := by
  have hconst : (fun θ ↦ ⟪γ θ, γ θ⟫_ℝ) =ᶠ[𝓝 θ₀] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hsphere] with θ hθ
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hθ, one_pow]
  have hzero : HasDerivAt (fun θ ↦ ⟪γ θ, γ θ⟫_ℝ) 0 θ₀ :=
    (hasDerivAt_const θ₀ (1 : ℝ)).congr_of_eventuallyEq hconst
  linarith [(hasDerivAt_inner_self_two_mul hγ).unique hzero]

/-- Velocity vectors of curves locally constrained to $S^{d-1}$ lie in `sphereTangentSubspace`. -/
theorem mem_sphereTangentSubspace_of_hasDerivAt_eventually_mem_sphere {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {v' : EuclideanSpace ℝ (Fin d)} {θ₀ : ℝ}
    (hγ : HasDerivAt γ v' θ₀)
    (hsphere : ∀ᶠ θ in 𝓝 θ₀, γ θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    v' ∈ sphereTangentSubspace (γ θ₀) :=
  mem_sphereTangentSubspace_iff.mpr (inner_deriv_eq_zero_of_eventually_mem_sphere hγ hsphere)

/-- Global-curve velocity orthogonality: if $\|\gamma(\theta)\| = 1$ for all $\theta$, then
$\langle \gamma(\theta_0), v' \rangle = 0$ and $v' \in T_{\gamma(\theta_0)} S^{d-1}$. -/
theorem mem_sphereTangentSubspace_of_hasDerivAt_norm_eq_one {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {v' : EuclideanSpace ℝ (Fin d)} {θ₀ : ℝ}
    (hγ : HasDerivAt γ v' θ₀) (hnorm : ∀ θ, ‖γ θ‖ = 1) :
    ⟪γ θ₀, v'⟫_ℝ = 0 ∧ v' ∈ sphereTangentSubspace (γ θ₀) := by
  have horth := inner_deriv_eq_zero_of_eventually_mem_sphere hγ
    (Filter.Eventually.of_forall fun θ ↦ mem_sphere_zero_iff_norm.mpr (hnorm θ))
  exact ⟨horth, mem_sphereTangentSubspace_iff.mpr horth⟩

/-- For any nonzero vector $v \in \mathbb{R}^d$, `sphereTangentSubspace v` has dimension
$d - 1$. -/
theorem finrank_sphereTangentSubspace_of_ne_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ≠ 0) : Module.finrank ℝ (sphereTangentSubspace v) = d - 1 := by
  rw [sphereTangentSubspace_def]
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v})
  rw [finrank_span_singleton hv, finrank_euclideanSpace_fin] at hsum
  omega

/-- For any unit vector $v \in S^{d-1} \subseteq \mathbb{R}^d$, `sphereTangentSubspace v` has
dimension $d - 1$. -/
theorem finrank_sphereTangentSubspace {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Module.finrank ℝ (sphereTangentSubspace v) = d - 1 :=
  finrank_sphereTangentSubspace_of_ne_zero (norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp hv]; exact one_ne_zero))

/-- Every unit vector $v \in S^{d-1}$ admits an orthonormal basis of `sphereTangentSubspace v`
indexed by `Fin (d - 1)`. -/
theorem exists_orthonormalBasis_sphereTangentSubspace {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Nonempty (OrthonormalBasis (Fin (d - 1)) ℝ (sphereTangentSubspace v)) :=
  ⟨(stdOrthonormalBasis ℝ (sphereTangentSubspace v)).reindex
    (finCongr (finrank_sphereTangentSubspace hv))⟩

/-- Every unit vector $v \in S^{d-1}$ admits $d - 1$ orthonormal ambient vectors in $\mathbb{R}^d$
spanning `sphereTangentSubspace v` and orthogonal to $v$. -/
theorem exists_orthonormal_tangent_frame {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃ w : Fin (d - 1) → EuclideanSpace ℝ (Fin d),
      (∀ i, w i ∈ sphereTangentSubspace v) ∧ (∀ i, ⟪v, w i⟫_ℝ = 0) ∧
      Orthonormal ℝ w ∧ Submodule.span ℝ (Set.range w) = sphereTangentSubspace v := by
  obtain ⟨b⟩ := exists_orthonormalBasis_sphereTangentSubspace hv
  refine ⟨fun i ↦ (b i : EuclideanSpace ℝ (Fin d)), fun i ↦ (b i).2,
    fun i ↦ mem_sphereTangentSubspace_iff.mp (b i).2, ?_, ?_⟩
  · refine ⟨fun i ↦ by rw [Submodule.norm_coe]; exact b.orthonormal.1 i, fun {i j} hij ↦ ?_⟩
    simpa using b.orthonormal.2 hij
  · calc Submodule.span ℝ (Set.range fun i ↦ (b i : EuclideanSpace ℝ (Fin d)))
        = Submodule.map (sphereTangentSubspace v).subtype (Submodule.span ℝ (Set.range b)) := by
          rw [Submodule.map_span, ← Set.range_comp]; rfl
      _ = Submodule.map (sphereTangentSubspace v).subtype ⊤ := by
          rw [← b.coe_toBasis, b.toBasis.span_eq]
      _ = sphereTangentSubspace v := by simp

end TangentSpace

/-! ### Linear Independence and Orthonormality of the Augmented Sphere Frame -/

section LinearIndependence

/-- Inner-product vanishing lemma: if $v \in S^{d-1}$, $w$ is an orthonormal family orthogonal to
$v$, and $a v + \sum_i b_i w_i = 0$, then $a = 0$ and every $b_i = 0$. -/
theorem eq_zero_of_smul_add_sum_smul_eq_zero_fintype {d : ℕ} {ι : Type*} [Fintype ι]
    {v : EuclideanSpace ℝ (Fin d)} {w : ι → EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (horth : ∀ i, ⟪v, w i⟫_ℝ = 0) (hw : Orthonormal ℝ w)
    {a : ℝ} {b : ι → ℝ} (hcomb : a • v + ∑ i, b i • w i = 0) :
    a = 0 ∧ ∀ i, b i = 0 := by
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  have ha : a = 0 := by
    have h1 : ⟪v, a • v + ∑ i, b i • w i⟫_ℝ = 0 := by rw [hcomb, inner_zero_right]
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow,
      mul_one, inner_sum] at h1
    have hsum : (∑ i, ⟪v, b i • w i⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [real_inner_smul_right, horth i, mul_zero]
    linarith
  refine ⟨ha, fun j ↦ ?_⟩
  have h2 : ⟪w j, a • v + ∑ i, b i • w i⟫_ℝ = 0 := by rw [hcomb, inner_zero_right]
  rw [ha, zero_smul, zero_add, inner_sum] at h2
  have hsum : (∑ i, ⟪w j, b i • w i⟫_ℝ) = b j := by
    classical
    calc (∑ i, ⟪w j, b i • w i⟫_ℝ)
        = ∑ i, if i = j then b i else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_smul_right]
          split_ifs with hij
          · subst hij; rw [real_inner_self_eq_norm_sq, hw.1 i, one_pow, mul_one]
          · rw [hw.2 (Ne.symm hij), mul_zero]
      _ = b j := by simp
  linarith

/-- Specialization to `Fin (d - 1)`: if $v \in S^{d-1}$ and $\{w_1, \dots, w_{d-1}\}$ is an
orthonormal tangent family orthogonal to $v$, then $a v + \sum_{i=1}^{d-1} b_i w_i = 0$ implies
$a = 0$ and $b_i = 0$ for all $i$. -/
theorem eq_zero_of_smul_add_sum_smul_eq_zero {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d)} {w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (horth : ∀ i, ⟪v, w i⟫_ℝ = 0) (hw : Orthonormal ℝ w)
    {a : ℝ} {b : Fin (d - 1) → ℝ} (hcomb : a • v + ∑ i, b i • w i = 0) :
    a = 0 ∧ ∀ i, b i = 0 :=
  eq_zero_of_smul_add_sum_smul_eq_zero_fintype hv horth hw hcomb

/-- Prepending a unit vector $v \in S^n$ to an orthonormal tangent family $w : \mathrm{Fin}\,n \to
\mathbb{R}^{n+1}$ yields an orthonormal family `Fin.cons v w`. -/
theorem orthonormal_cons_of_mem_sphere {n : ℕ}
    {v : EuclideanSpace ℝ (Fin (n + 1))} {w : Fin n → EuclideanSpace ℝ (Fin (n + 1))}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (horth : ∀ i, ⟪v, w i⟫_ℝ = 0) (hw : Orthonormal ℝ w) :
    Orthonormal ℝ (Fin.cons v w) := by
  refine ⟨Fin.cases (mem_sphere_zero_iff_norm.mp hv) hw.1, fun {i j} hij ↦ ?_⟩
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨l, rfl⟩
  · exact (hij rfl).elim
  · simpa using horth l
  · rw [Fin.cons_succ, Fin.cons_zero, real_inner_comm]
    exact horth k
  · rw [Fin.cons_succ, Fin.cons_succ]
    exact hw.2 fun h ↦ hij (congrArg Fin.succ h)

/-- Prepending a unit vector $v \in S^n$ to an orthonormal tangent family $w : \mathrm{Fin}\,n \to
\mathbb{R}^{n+1}$ yields a linearly independent family `Fin.cons v w`. -/
theorem linearIndependent_cons_of_mem_sphere {n : ℕ}
    {v : EuclideanSpace ℝ (Fin (n + 1))} {w : Fin n → EuclideanSpace ℝ (Fin (n + 1))}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (horth : ∀ i, ⟪v, w i⟫_ℝ = 0) (hw : Orthonormal ℝ w) :
    LinearIndependent ℝ (Fin.cons v w) :=
  (orthonormal_cons_of_mem_sphere hv horth hw).linearIndependent

/-- The augmented sphere frame $\{v, w_1, \dots, w_{d-1}\}$ indexed by `Fin d` ($d \ge 1$),
sending `0` to `v` and `j > 0` to `w ⟨j - 1, _⟩`. -/
def augmentedSphereFrame {d : ℕ} (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d))
    (w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) : Fin d → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ if hj : j.1 = 0 then v else w ⟨j.1 - 1, by omega⟩

/-- Definitional unfolding of `augmentedSphereFrame`. -/
theorem augmentedSphereFrame_def {d : ℕ} (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d))
    (w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) :
    augmentedSphereFrame hd v w =
      fun j ↦ if hj : j.1 = 0 then v else w ⟨j.1 - 1, by omega⟩ :=
  (rfl)

@[simp, grind =]
theorem augmentedSphereFrame_zero {d : ℕ} (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d))
    (w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) :
    augmentedSphereFrame hd v w ⟨0, hd⟩ = v := by
  simp [augmentedSphereFrame_def]

@[simp, grind =]
theorem augmentedSphereFrame_succ {d : ℕ} (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d))
    (w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (k : Fin (d - 1)) :
    augmentedSphereFrame hd v w ⟨k.1 + 1, by omega⟩ = w k := by
  simp [augmentedSphereFrame_def]

/-- Evaluation of `augmentedSphereFrame` at a nonzero column index `j : Fin d`. -/
theorem augmentedSphereFrame_of_ne_zero {d : ℕ} (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d))
    (w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) {j : Fin d} (hj : j.1 ≠ 0) :
    augmentedSphereFrame hd v w j = w ⟨j.1 - 1, by omega⟩ := by
  simp [augmentedSphereFrame_def, hj]

/-- The augmented sphere frame $\{v, w_1, \dots, w_{d-1}\}$ in $\mathbb{R}^d$ ($d \ge 1$) is
orthonormal when $v \in S^{d-1}$ and $w$ is an orthonormal family orthogonal to $v$. -/
theorem orthonormal_augmentedSphereFrame {d : ℕ} (hd : 1 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} {w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (horth : ∀ i, ⟪v, w i⟫_ℝ = 0) (hw : Orthonormal ℝ w) :
    Orthonormal ℝ (augmentedSphereFrame hd v w) := by
  refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
  · by_cases hi : i.1 = 0 <;> simp [augmentedSphereFrame_def, hi, mem_sphere_zero_iff_norm.mp hv,
      hw.1]
  · by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · exact (hij (Fin.ext (by omega))).elim
    · simp [augmentedSphereFrame_def, hi, hj, horth]
    · simp only [augmentedSphereFrame_def, hi, hj, ↓reduceDIte]
      rw [real_inner_comm]
      exact horth _
    · simp only [augmentedSphereFrame_def, hi, hj, ↓reduceDIte]
      exact hw.2 fun h ↦ hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))

/-- The augmented sphere frame $\{v, w_1, \dots, w_{d-1}\}$ in $\mathbb{R}^d$ ($d \ge 1$) is
linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_augmentedSphereFrame {d : ℕ} (hd : 1 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} {w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (horth : ∀ i, ⟪v, w i⟫_ℝ = 0) (hw : Orthonormal ℝ w) :
    LinearIndependent ℝ (augmentedSphereFrame hd v w) :=
  (orthonormal_augmentedSphereFrame hd hv horth hw).linearIndependent

/-- Bundled `OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))` formed by a unit vector
$v \in S^{d-1}$ and an orthonormal basis $w$ of its orthogonal tangent space. -/
noncomputable def augmentedSphereOrthonormalBasis {d : ℕ} (hd : 1 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} {w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (horth : ∀ i, ⟪v, w i⟫_ℝ = 0) (hw : Orthonormal ℝ w) :
    OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (basisOfLinearIndependentOfCardEqFinrank' (augmentedSphereFrame hd v w)
    (linearIndependent_augmentedSphereFrame hd hv horth hw)
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])).toOrthonormalBasis
    (by rw [coe_basisOfLinearIndependentOfCardEqFinrank']
        exact orthonormal_augmentedSphereFrame hd hv horth hw)

@[simp, grind =]
theorem augmentedSphereOrthonormalBasis_apply {d : ℕ} (hd : 1 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} {w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (horth : ∀ i, ⟪v, w i⟫_ℝ = 0) (hw : Orthonormal ℝ w) (j : Fin d) :
    augmentedSphereOrthonormalBasis hd hv horth hw j = augmentedSphereFrame hd v w j := by
  rw [augmentedSphereOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfLinearIndependentOfCardEqFinrank']

end LinearIndependence

/-! ### Partial Derivatives and Jacobian Determinant of the Polar-Spherical Map -/

section JacobianDeterminant

private lemma tan_nonneg_of_mem_Ico {ψ : ℝ} (hψ : ψ ∈ Set.Ico 0 (Real.pi / 2)) :
    0 ≤ Real.tan ψ := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hψ.1 (by linarith [hψ.2, Real.pi_pos]))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hψ.1, Real.pi_pos], hψ.2⟩).le

/-- Origin-centered specialization $\hat{\mathbf{y}}(0, \psi, \mathbf{v}) = \tan(\psi)\mathbf{v}$
of `sphericalHopChart`. -/
theorem sphericalHopChart_zero_origin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℝ) (v : E) :
    sphericalHopChart (0 : E) ψ v = Real.tan ψ • v := by
  simp [sphericalHopChart_apply]

/-- Radial partial derivative with respect to $\psi$: whenever $\cos \psi \ne 0$, the derivative
of $p \mapsto \mathbf{y}_0 + \tan(p)\mathbf{v}$ at $\psi$ equals $(\cos^2 \psi)^{-1}\mathbf{v}$.
-/
theorem hasDerivAt_sphericalHopChart_angle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y₀ v : E) {ψ : ℝ} (hcos : Real.cos ψ ≠ 0) :
    HasDerivAt (fun p ↦ sphericalHopChart y₀ p v) ((Real.cos ψ ^ 2)⁻¹ • v) ψ := by
  have htan : HasDerivAt Real.tan ((Real.cos ψ ^ 2)⁻¹) ψ := by
    simpa [one_div] using Real.hasDerivAt_tan hcos
  simpa [sphericalHopChart_apply] using (htan.smul_const v).const_add y₀

/-- Radial partial derivative of `sphericalHopChart` on the open interval $(-\pi/2, \pi/2)$. -/
theorem hasDerivAt_sphericalHopChart_angle_of_mem_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (y₀ v : E) {ψ : ℝ} (hψ : ψ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (fun p ↦ sphericalHopChart y₀ p v) ((Real.cos ψ ^ 2)⁻¹ • v) ψ :=
  hasDerivAt_sphericalHopChart_angle y₀ v (Real.cos_pos_of_mem_Ioo hψ).ne'

/-- Fréchet derivative of `u ↦ sphericalHopChart y₀ ψ u` with respect to the direction `u`. -/
theorem hasFDerivAt_sphericalHopChart_direction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (y₀ : E) (ψ : ℝ) (v : E) :
    HasFDerivAt (fun u ↦ sphericalHopChart y₀ ψ u)
      (Real.tan ψ • ContinuousLinearMap.id ℝ E) v := by
  simpa [sphericalHopChart_apply] using
    ((hasFDerivAt_id v).const_smul (Real.tan ψ)).const_add y₀

/-- Spherical directional derivative along any curve $\gamma$ with $\gamma(0) = v$ and
$\gamma'(0) = w$: $\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0}
\hat{\mathbf{y}}(\psi, \gamma(t)) = \tan(\psi)\,w$. -/
theorem hasDerivAt_sphericalHopChart_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y₀ : E) (ψ : ℝ) {γ : ℝ → E} {v w : E}
    (hγ₀ : γ 0 = v) (hγ : HasDerivAt γ w 0) :
    HasDerivAt (fun t ↦ sphericalHopChart y₀ ψ (γ t)) (Real.tan ψ • w) 0 := by
  have hf := hasFDerivAt_sphericalHopChart_direction y₀ ψ v
  rw [← hγ₀] at hf
  exact (hf.comp_hasDerivAt 0 hγ).congr_deriv (by simp)

/-- Continuous linear map `(δψ, δu) ↦ (δψ * (cos² ψ)⁻¹) • v + tan ψ • δu` representing the joint
Fréchet derivative of `sphericalHopChart y₀` at `(ψ, v)`. -/
noncomputable def sphericalChartFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℝ) (v : E) : (ℝ × E) →L[ℝ] E :=
  (((ContinuousLinearMap.fst ℝ ℝ E).smulRight ((Real.cos ψ ^ 2)⁻¹ • v)) +
    Real.tan ψ • ContinuousLinearMap.snd ℝ ℝ E)

@[simp, grind =]
theorem sphericalChartFDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℝ) (v : E) (q : ℝ × E) :
    sphericalChartFDeriv ψ v q = (q.1 * (Real.cos ψ ^ 2)⁻¹) • v + Real.tan ψ • q.2 := by
  simp [sphericalChartFDeriv, smul_smul]

/-- **Joint Fréchet derivative of `sphericalHopChart`**: whenever `cos ψ ≠ 0`, the map
`(p, u) ↦ sphericalHopChart y₀ p u` has Fréchet derivative `sphericalChartFDeriv ψ v` at `(ψ, v)`.
-/
theorem hasFDerivAt_sphericalHopChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y₀ v : E) {ψ : ℝ} (hcos : Real.cos ψ ≠ 0) :
    HasFDerivAt (fun q : ℝ × E ↦ sphericalHopChart y₀ q.1 q.2)
      (sphericalChartFDeriv ψ v) (ψ, v) := by
  have hd : HasDerivAt Real.tan ((Real.cos ψ ^ 2)⁻¹) (ψ, v).1 := by
    simpa [one_div] using Real.hasDerivAt_tan hcos
  have hfst : HasFDerivAt (fun q : ℝ × E ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ E) (ψ, v) :=
    hasFDerivAt_fst
  have htan : HasFDerivAt (fun q : ℝ × E ↦ Real.tan q.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ ((Real.cos ψ ^ 2)⁻¹)).comp
        (ContinuousLinearMap.fst ℝ ℝ E)) (ψ, v) :=
    HasFDerivAt.comp (ψ, v) hd.hasFDerivAt hfst
  have hsnd : HasFDerivAt (fun q : ℝ × E ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ E) (ψ, v) :=
    hasFDerivAt_snd
  have hsmul : HasFDerivAt (fun q : ℝ × E ↦ Real.tan q.1 • q.2) _ (ψ, v) :=
    htan.smul hsnd
  have hadd : HasFDerivAt (fun q : ℝ × E ↦ y₀ + Real.tan q.1 • q.2) _ (ψ, v) :=
    hsmul.const_add y₀
  have hfun : (fun q : ℝ × E ↦ sphericalHopChart y₀ q.1 q.2) =
      fun q : ℝ × E ↦ y₀ + Real.tan q.1 • q.2 :=
    funext fun q ↦ sphericalHopChart_apply y₀ q.1 q.2
  rw [hfun]
  refine hadd.congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
  simp [sphericalChartFDeriv_apply, add_comm]

/-- The $d \times d$ matrix whose columns are the vectors of `augmentedSphereFrame hd v w` in
standard Euclidean coordinates. -/
def sphereFrameMatrix {d : ℕ} (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d))
    (w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ augmentedSphereFrame hd v w j i

/-- Definitional unfolding of `sphereFrameMatrix`. -/
theorem sphereFrameMatrix_def {d : ℕ} (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d))
    (w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) :
    sphereFrameMatrix hd v w = Matrix.of fun i j ↦ augmentedSphereFrame hd v w j i :=
  (rfl)

@[simp, grind =]
theorem sphereFrameMatrix_apply {d : ℕ} (hd : 1 ≤ d) (v : EuclideanSpace ℝ (Fin d))
    (w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    sphereFrameMatrix hd v w i j = augmentedSphereFrame hd v w j i :=
  (rfl)

/-- Column scaling factors of the spherical Jacobian matrix: $(\cos^2 \psi)^{-1}$ in column `0`
and $\tan \psi$ in the remaining $d - 1$ spherical tangent columns. -/
noncomputable def sphericalColumnScale {d : ℕ} (ψ : ℝ) (j : Fin d) : ℝ :=
  if j.1 = 0 then (Real.cos ψ ^ 2)⁻¹ else Real.tan ψ

/-- Unapplied definitional unfolding of `sphericalColumnScale`. -/
theorem sphericalColumnScale_def {d : ℕ} (ψ : ℝ) :
    sphericalColumnScale (d := d) ψ =
      fun j ↦ if j.1 = 0 then (Real.cos ψ ^ 2)⁻¹ else Real.tan ψ :=
  (rfl)

@[simp, grind =]
theorem sphericalColumnScale_apply {d : ℕ} (ψ : ℝ) (j : Fin d) :
    sphericalColumnScale ψ j = if j.1 = 0 then (Real.cos ψ ^ 2)⁻¹ else Real.tan ψ :=
  (rfl)

/-- The $d \times d$ Jacobian matrix of $\hat{\mathbf{y}}(\psi, \mathbf{v})$ with respect to
$\psi$ and a tangent frame $w_1, \dots, w_{d-1}$: column `0` is $(\cos^2 \psi)^{-1} v$ and column
`j > 0` is $\tan(\psi)\,w_{j-1}$. -/
noncomputable def sphericalJacobianMatrix {d : ℕ} (hd : 1 ≤ d) (ψ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if hj : j.1 = 0 then ((Real.cos ψ ^ 2)⁻¹ • v) i
    else (Real.tan ψ • w ⟨j.1 - 1, by omega⟩) i

/-- Definitional unfolding of `sphericalJacobianMatrix`. -/
theorem sphericalJacobianMatrix_def {d : ℕ} (hd : 1 ≤ d) (ψ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) :
    sphericalJacobianMatrix hd ψ v w =
      Matrix.of fun i j ↦
        if hj : j.1 = 0 then ((Real.cos ψ ^ 2)⁻¹ • v) i
        else (Real.tan ψ • w ⟨j.1 - 1, by omega⟩) i :=
  (rfl)

@[simp, grind =]
theorem sphericalJacobianMatrix_apply {d : ℕ} (hd : 1 ≤ d) (ψ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    sphericalJacobianMatrix hd ψ v w i j =
      if hj : j.1 = 0 then ((Real.cos ψ ^ 2)⁻¹ • v) i
      else (Real.tan ψ • w ⟨j.1 - 1, by omega⟩) i :=
  (rfl)

/-- **Column-by-column bridge between `sphericalJacobianMatrix` and the joint Fréchet derivative
`sphericalChartFDeriv`**: column `0` equals `sphericalChartFDeriv ψ v (1, 0)` (radial tangent
direction) and column `k + 1` equals `sphericalChartFDeriv ψ v (0, w k)` (orthonormal tangent
frame directions on `sphereTangentSubspace v`). -/
theorem sphericalJacobianMatrix_col_eq_fderiv {d : ℕ} (hd : 1 ≤ d) (ψ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) :
    (∀ i : Fin d, sphericalJacobianMatrix hd ψ v w i ⟨0, hd⟩ =
      (sphericalChartFDeriv ψ v (1, 0)) i) ∧
    (∀ (k : Fin (d - 1)) (i : Fin d),
      sphericalJacobianMatrix hd ψ v w i ⟨k.1 + 1, by omega⟩ =
        (sphericalChartFDeriv ψ v (0, w k)) i) :=
  ⟨fun i ↦ by simp [sphericalJacobianMatrix_apply, sphericalChartFDeriv_apply],
    fun k i ↦ by simp [sphericalJacobianMatrix_apply, sphericalChartFDeriv_apply]⟩

/-- Norm of the radial partial-derivative column $(\cos^2 \psi)^{-1} v$ for $v \in S^{d-1}$ and
$\cos \psi \ne 0$. -/
theorem norm_radial_partial_column {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {ψ : ℝ} (hcos : Real.cos ψ ≠ 0) :
    ‖(Real.cos ψ ^ 2)⁻¹ • v‖ = (Real.cos ψ ^ 2)⁻¹ := by
  have hpos : 0 < (Real.cos ψ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero hcos)
  rw [norm_smul, Real.norm_of_nonneg hpos.le, mem_sphere_zero_iff_norm.mp hv, mul_one]

/-- Norm of each spherical partial-derivative column $\tan(\psi)\,u$ for $\|u\| = 1$. -/
theorem norm_spherical_partial_column {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (ψ : ℝ) : ‖Real.tan ψ • u‖ = |Real.tan ψ| := by
  rw [norm_smul, Real.norm_eq_abs, hu, mul_one]

/-- On $[0, \pi/2)$, each unit tangent column $\tan(\psi)\,u$ has norm $\tan \psi$. -/
theorem norm_spherical_partial_column_of_mem_Ico {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) {ψ : ℝ} (hψ : ψ ∈ Set.Ico 0 (Real.pi / 2)) :
    ‖Real.tan ψ • u‖ = Real.tan ψ := by
  rw [norm_spherical_partial_column hu ψ, abs_of_nonneg (tan_nonneg_of_mem_Ico hψ)]

/-- Matrix factorization `sphericalJacobianMatrix = sphereFrameMatrix * diagonal colScale`. -/
theorem sphericalJacobianMatrix_eq_mul_diagonal {d : ℕ} (hd : 1 ≤ d) (ψ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) :
    sphericalJacobianMatrix hd ψ v w =
      sphereFrameMatrix hd v w * Matrix.diagonal (sphericalColumnScale ψ) := by
  ext i j
  rw [Matrix.mul_diagonal, sphereFrameMatrix_apply, sphericalColumnScale_apply,
    sphericalJacobianMatrix_apply, augmentedSphereFrame_def]
  by_cases hj : j.1 = 0 <;> simp [hj, mul_comm]

/-- Orthogonality of `sphereFrameMatrix`: $Q^\top Q = I_d$ whenever $v \in S^{d-1}$ and $w$ is an
orthonormal tangent family orthogonal to $v$. -/
theorem transpose_mul_sphereFrameMatrix {d : ℕ} (hd : 1 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} {w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (horth : ∀ i, ⟪v, w i⟫_ℝ = 0) (hw : Orthonormal ℝ w) :
    (sphereFrameMatrix hd v w)ᵀ * sphereFrameMatrix hd v w = 1 := by
  have hu := orthonormal_augmentedSphereFrame hd hv horth hw
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner : (∑ i : Fin d, (sphereFrameMatrix hd v w)ᵀ j i * sphereFrameMatrix hd v w i k) =
      ⟪augmentedSphereFrame hd v w j, augmentedSphereFrame hd v w k⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [sphereFrameMatrix_apply, mul_comm]
  rw [hinner]
  split_ifs with hjk
  · subst hjk; rw [real_inner_self_eq_norm_sq, hu.1 j, one_pow]
  · exact hu.2 hjk

/-- The determinant of an orthonormal `sphereFrameMatrix` has absolute value $1$. -/
theorem abs_det_sphereFrameMatrix {d : ℕ} (hd : 1 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} {w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (horth : ∀ i, ⟪v, w i⟫_ℝ = 0) (hw : Orthonormal ℝ w) :
    |(sphereFrameMatrix hd v w).det| = 1 := by
  have hmul := congrArg Matrix.det (transpose_mul_sphereFrameMatrix hd hv horth hw)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hmul
  have hsq : |(sphereFrameMatrix hd v w).det| ^ 2 = 1 ^ 2 := by rw [sq_abs, sq, hmul, one_pow]
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hsq

/-- Product of the diagonal column-scaling entries equals $\tan(\psi)^{d-1}(\cos^2 \psi)^{-1}$. -/
theorem prod_sphericalColumnScale {d : ℕ} (hd : 1 ≤ d) (ψ : ℝ) :
    (∏ j : Fin d, sphericalColumnScale ψ j) =
      Real.tan ψ ^ (d - 1) * (Real.cos ψ ^ 2)⁻¹ := by
  let j₀ : Fin d := ⟨0, hd⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hj₀ : sphericalColumnScale ψ j₀ = (Real.cos ψ ^ 2)⁻¹ := by simp [j₀]
  have herase : (∏ j ∈ Finset.univ.erase j₀, sphericalColumnScale ψ j) =
      Real.tan ψ ^ (d - 1) := by
    have hconst : ∀ j ∈ Finset.univ.erase j₀, sphericalColumnScale ψ j = Real.tan ψ := by
      intro j hj
      have hjne : j.1 ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h0)
      simp [sphericalColumnScale_apply, hjne]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
  rw [hj₀, herase, mul_comm]

/-- Exact signed Jacobian determinant: $\det(\mathrm{D}\hat{\mathbf{y}}) =
\det(Q)\,\tan(\psi)^{d-1}(\cos^2 \psi)^{-1}$. -/
theorem det_sphericalJacobianMatrix {d : ℕ} (hd : 1 ≤ d) (ψ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) :
    (sphericalJacobianMatrix hd ψ v w).det =
      (sphereFrameMatrix hd v w).det * (Real.tan ψ ^ (d - 1) * (Real.cos ψ ^ 2)⁻¹) := by
  rw [sphericalJacobianMatrix_eq_mul_diagonal, Matrix.det_mul, Matrix.det_diagonal,
    prod_sphericalColumnScale hd ψ]

/-- Oriented Jacobian determinant: when $\det Q = 1$, $\det(\mathrm{D}\hat{\mathbf{y}}) =
\tan(\psi)^{d-1}(\cos^2 \psi)^{-1}$ for all $\psi \in \mathbb{R}$. -/
theorem det_sphericalJacobianMatrix_of_pos_orientation {d : ℕ} (hd : 1 ≤ d) (ψ : ℝ)
    {v : EuclideanSpace ℝ (Fin d)} {w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
    (horient : (sphereFrameMatrix hd v w).det = 1) :
    (sphericalJacobianMatrix hd ψ v w).det =
      Real.tan ψ ^ (d - 1) * (Real.cos ψ ^ 2)⁻¹ := by
  rw [det_sphericalJacobianMatrix, horient, one_mul]

/-- Orientation-independent absolute Jacobian determinant for any orthonormal tangent basis $w$:
$|\det(\mathrm{D}\hat{\mathbf{y}})| = |\tan \psi|^{d-1}(\cos^2 \psi)^{-1}$. -/
theorem abs_det_sphericalJacobianMatrix {d : ℕ} (hd : 1 ≤ d) (ψ : ℝ)
    {v : EuclideanSpace ℝ (Fin d)} {w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (horth : ∀ i, ⟪v, w i⟫_ℝ = 0) (hw : Orthonormal ℝ w) :
    |(sphericalJacobianMatrix hd ψ v w).det| =
      |Real.tan ψ| ^ (d - 1) * (Real.cos ψ ^ 2)⁻¹ := by
  have hinv_nonneg : 0 ≤ (Real.cos ψ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  rw [det_sphericalJacobianMatrix, abs_mul, abs_det_sphereFrameMatrix hd hv horth hw, one_mul,
    abs_mul, abs_pow, abs_of_nonneg hinv_nonneg]

/-- On $\psi \in [0, \pi/2)$, the absolute Jacobian determinant equals
$\tan(\psi)^{d-1}(\cos^2 \psi)^{-1}$ independently of tangent-frame orientation. -/
theorem abs_det_sphericalJacobianMatrix_of_mem_Ico {d : ℕ} (hd : 1 ≤ d)
    {ψ : ℝ} (hψ : ψ ∈ Set.Ico 0 (Real.pi / 2))
    {v : EuclideanSpace ℝ (Fin d)} {w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (horth : ∀ i, ⟪v, w i⟫_ℝ = 0) (hw : Orthonormal ℝ w) :
    |(sphericalJacobianMatrix hd ψ v w).det| =
      Real.tan ψ ^ (d - 1) * (Real.cos ψ ^ 2)⁻¹ := by
  rw [abs_det_sphericalJacobianMatrix hd ψ hv horth hw, abs_of_nonneg (tan_nonneg_of_mem_Ico hψ)]

/-- Product-of-column-norms identity: for any orthonormal tangent basis $w$ and $\cos \psi \ne 0$,
$|\det(\mathrm{D}\hat{\mathbf{y}})|$ equals the product of the Euclidean column norms. -/
theorem abs_det_sphericalJacobianMatrix_eq_prod_column_norms {d : ℕ} (hd : 1 ≤ d)
    {ψ : ℝ} (hcos : Real.cos ψ ≠ 0)
    {v : EuclideanSpace ℝ (Fin d)} {w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (horth : ∀ i, ⟪v, w i⟫_ℝ = 0) (hw : Orthonormal ℝ w) :
    |(sphericalJacobianMatrix hd ψ v w).det| =
      ‖(Real.cos ψ ^ 2)⁻¹ • v‖ * ∏ i : Fin (d - 1), ‖Real.tan ψ • w i‖ := by
  rw [abs_det_sphericalJacobianMatrix hd ψ hv horth hw, norm_radial_partial_column hv hcos]
  have hprod : (∏ i : Fin (d - 1), ‖Real.tan ψ • w i‖) = |Real.tan ψ| ^ (d - 1) := by
    simp [fun i ↦ norm_spherical_partial_column (hw.1 i) ψ]
  rw [hprod, mul_comm]

/-! ### Orientation and $\psi = 0$ Boundary Counterexamples vs. $(0, \pi/2)$ Injectivity -/

/-- Counterexample on $\mathbb{R}^2$: a negatively oriented orthonormal tangent vector
$w_0 = (0, -1)$ at $v = (1, 0) \in S^1$ gives signed Jacobian determinant $-2$ at $\psi = \pi/4$,
whereas $\tan(\pi/4)^{2-1}(\cos^2(\pi/4))^{-1} = 2$. -/
theorem jacobian_negative_orientation_counterexample :
    let v : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let w : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(0 : ℝ), -1]
    let ψ : ℝ := Real.pi / 4
    v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      (∀ i, ⟪v, w i⟫_ℝ = 0) ∧ Orthonormal ℝ w ∧ ψ ∈ Set.Ioo 0 (Real.pi / 2) ∧
      (sphereFrameMatrix (by omega : 1 ≤ 2) v w).det = -1 ∧
      (sphericalJacobianMatrix (by omega : 1 ≤ 2) ψ v w).det = -2 ∧
      Real.tan ψ ^ (2 - 1) * (Real.cos ψ ^ 2)⁻¹ = 2 ∧
      (sphericalJacobianMatrix (by omega : 1 ≤ 2) ψ v w).det ≠
        Real.tan ψ ^ (2 - 1) * (Real.cos ψ ^ 2)⁻¹ := by
  dsimp only
  have hv : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]; simp [Fin.sum_univ_two]
  have horth : ∀ _ : Fin 1,
      ⟪(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)), !₂[(0 : ℝ), -1]⟫_ℝ = 0 := fun _ ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two]
  have hw : Orthonormal ℝ (fun _ : Fin 1 ↦ (!₂[(0 : ℝ), -1] : EuclideanSpace ℝ (Fin 2))) :=
    ⟨fun _ ↦ by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two],
      fun {i j} hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  have hψ : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩
  have hdetQ : (sphereFrameMatrix (by omega : 1 ≤ 2) !₂[(1 : ℝ), 0]
      (fun _ ↦ !₂[(0 : ℝ), -1])).det = -1 := by
    rw [Matrix.det_fin_two]; simp [sphereFrameMatrix_apply, augmentedSphereFrame_def]
  have hval : Real.tan (Real.pi / 4) ^ (2 - 1) * (Real.cos (Real.pi / 4) ^ 2)⁻¹ = 2 := by
    rw [Real.tan_pi_div_four, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hdetJ : (sphericalJacobianMatrix (by omega : 1 ≤ 2) (Real.pi / 4) !₂[(1 : ℝ), 0]
      (fun _ ↦ !₂[(0 : ℝ), -1])).det = -2 := by
    rw [det_sphericalJacobianMatrix, hdetQ, hval]; norm_num
  exact ⟨hv, horth, hw, hψ, hdetQ, hdetJ, hval, by rw [hdetJ, hval]; norm_num⟩

/-- For $d \ge 2$, the Jacobian determinant vanishes at $\psi = 0$ and $\{0\} \times S^{d-1}$
collapses to $y_0$, so `sphericalHopChart y₀` is not injective on $[0, \pi/2) \times S^{d-1}$. -/
theorem jacobian_zero_at_psi_zero {d : ℕ} (hd : 2 ≤ d) (y₀ : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (w : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) :
    (sphericalJacobianMatrix (by omega : 1 ≤ d) 0 v w).det = 0 ∧
      ¬ Set.InjOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ sphericalHopChart y₀ p.1 p.2)
        (Set.Ico 0 (Real.pi / 2) ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  refine ⟨?_, fun hinj ↦ ?_⟩
  · rw [det_sphericalJacobianMatrix, Real.tan_zero, zero_pow (by omega : d - 1 ≠ 0), zero_mul,
      mul_zero]
  · obtain ⟨e₀, he₀⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
      ⟨EuclideanSpace.basisFun (Fin d) ℝ ⟨0, by omega⟩,
        mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 _)⟩
    have he₀_norm : ‖e₀‖ = 1 := mem_sphere_zero_iff_norm.mp he₀
    have hneg : -e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      mem_sphere_zero_iff_norm.mpr ((norm_neg e₀).trans he₀_norm)
    have h0 : (0 : ℝ) ∈ Set.Ico 0 (Real.pi / 2) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
    have heq := @hinj (0, e₀) ⟨h0, he₀⟩ (0, -e₀) ⟨h0, hneg⟩
      (by dsimp only; rw [sphericalHopChart_zero_angle, sphericalHopChart_zero_angle])
    have hv_eq : e₀ = -e₀ := (Prod.mk.inj heq).2
    have htwo : ‖(2 : ℝ) • e₀‖ = 0 := by
      rw [two_smul]
      nth_rw 2 [hv_eq]
      rw [add_neg_cancel, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he₀_norm, mul_one] at htwo
    norm_num at htwo

/-- Sharp repaired injectivity on $(0, \pi/2) \times S^{d-1}$: restricting $\psi$ to $(0, \pi/2)$
makes `sphericalHopChart y₀` injective on any real normed space `E`. -/
theorem injOn_sphericalHopChart_Ioo_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y₀ : E) :
    Set.InjOn (fun p : ℝ × E ↦ sphericalHopChart y₀ p.1 p.2)
      (Set.Ioo 0 (Real.pi / 2) ×ˢ Metric.sphere (0 : E) 1) := by
  rintro ⟨ψ₁, v₁⟩ ⟨hψ₁, hv₁⟩ ⟨ψ₂, v₂⟩ ⟨hψ₂, hv₂⟩ heq
  dsimp only at heq hψ₁ hv₁ hψ₂ hv₂
  rw [sphericalHopChart_apply, sphericalHopChart_apply, add_left_cancel_iff] at heq
  have htan₁ : 0 < Real.tan ψ₁ := Real.tan_pos_of_pos_of_lt_pi_div_two hψ₁.1 hψ₁.2
  have htan₂ : 0 < Real.tan ψ₂ := Real.tan_pos_of_pos_of_lt_pi_div_two hψ₂.1 hψ₂.2
  have hnorm := congrArg norm heq
  rw [norm_smul, norm_smul, Real.norm_of_nonneg htan₁.le, Real.norm_of_nonneg htan₂.le,
    mem_sphere_zero_iff_norm.mp hv₁, mem_sphere_zero_iff_norm.mp hv₂, mul_one, mul_one] at hnorm
  have hsub : Set.Ioo (0 : ℝ) (Real.pi / 2) ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun x hx ↦ ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hψ_eq : ψ₁ = ψ₂ := Real.strictMonoOn_tan.injOn (hsub hψ₁) (hsub hψ₂) hnorm
  subst hψ_eq
  exact Prod.ext rfl (smul_right_injective _ htan₁.ne' heq)

end JacobianDeterminant

end Papers.arxiv_2502_00304
