module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2509_21604.Basic
public import Papers.arxiv_2509_21604.TubularNeighborhood

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Induced

/-!
# Normal Jacobian Density and Induced Hypersurface Geometry on `\Sigma_0`

Section 2 (`Proposition 2.2`) of Alexey Elokhin, *Asymptotics for a class of
singular integrals of quotients with highly degenerate denominators* (`arXiv:2509.21604v1`),
`integrals_en_7_.tex` lines 237–276:

* `Papers.arxiv_2509_21604.normalLine`, `tangentHyperplane`, `hessianOp`, `normalJacobianOp`,
  `normalJacobianFactor`: the tangential Weingarten operator
  `Q(\xi, \theta) = \mathrm{Id}_{T_\xi\Sigma_0} + \theta \, \mathrm{Pr}_{N_\xi^\perp} \circ
  \mathrm{Hess}(\Omega)(x_\xi)` and volume density factor `\mu_\xi(\theta) = \det Q(\xi, \theta)`.
* `Papers.arxiv_2509_21604.normalJacobianFactor_bounds`: uniform lower bound and `C^2`
  derivative bounds `\eqref{mu_ineq}`.
* `Papers.arxiv_2509_21604.euclideanHypersurfaceChartedSpace`,
  `euclideanHypersurfaceMetric`, `euclideanHypersurfaceMeasure`: the induced `(d - 1)`-dimensional
  manifold structure, pullback Riemannian metric, and Riemannian hypersurface measure `m(d\xi)`
  on `\Sigma_0 \subset D \subset \mathbb{R}^d`.
-/

public section

open Bundle Filter Manifold MeasureTheory Metric Module Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace Papers.arxiv_2509_21604

section NormalJacobian

variable {d : ℕ}

/-- The one-dimensional normal subspace `\mathbb{R} \cdot \nabla \Omega(x_0)` in `\mathbb{R}^d`. -/
@[expose] def normalLine (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ {normalVec Ω x₀}

/-- The orthogonal tangent hyperplane `(\mathbb{R} \cdot \nabla \Omega(x_0))^\perp` in
`\mathbb{R}^d`. -/
@[expose] def tangentHyperplane (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (normalLine Ω x₀)ᗮ

/-- The self-adjoint Hessian operator `\mathrm{Hess}(\Omega)(x_0) : \mathbb{R}^d \to \mathbb{R}^d`
associated to the second derivative `fderiv ℝ (fderiv ℝ Ω) x₀` via the Euclidean inner product. -/
@[expose] def hessianOp (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toLinearMap.comp
    (fderiv ℝ (fderiv ℝ Ω) x₀).toLinearMap

/-- The tangential operator
`Q(x_0, \theta) = \mathrm{Id}_{T_{x_0}\Sigma_0} + \theta \, \mathrm{Pr}_{N_{x_0}^\perp} \circ
\mathrm{Hess}(\Omega)(x_0)` on `tangentHyperplane Ω x₀` (`Proposition 2.2`). -/
@[expose] def normalJacobianOp (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    tangentHyperplane Ω x₀ →ₗ[ℝ] tangentHyperplane Ω x₀ :=
  LinearMap.id +
    θ • ((tangentHyperplane Ω x₀).orthogonalProjectionOnto.toLinearMap.comp
      ((hessianOp Ω x₀).comp (tangentHyperplane Ω x₀).subtype))

/-- The normal Jacobian density factor `\mu_\xi(\theta) = \det Q(x_\xi, \theta)`
(`Proposition 2.2`). -/
@[expose] def normalJacobianFactor (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (θ : ℝ) : ℝ :=
  LinearMap.det (normalJacobianOp Ω x₀ θ)

@[simp]
theorem normalJacobianFactor_zero (Ω : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    normalJacobianFactor Ω x₀ 0 = 1 := by
  simp [normalJacobianFactor, normalJacobianOp]

private def entryDetPoly {n : ℕ} (p : (Fin n → Fin n → ℝ) × ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n,
    ((if σ i = i then (1 : ℝ) else 0) + p.2 * p.1 (σ i) i)

private lemma entryDetPoly_eq_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) :
    entryDetPoly (fun i j ↦ M i j, θ) = ((1 : Matrix (Fin n) (Fin n) ℝ) + θ • M).det := by
  rw [Matrix.det_apply]
  unfold entryDetPoly
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1

private lemma contDiff_entryDetPoly (n : ℕ) :
    ContDiff ℝ ⊤ (entryDetPoly (n := n)) := by
  unfold entryDetPoly
  fun_prop

private lemma continuous_partial_iteratedDeriv_mat {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ∀ (k : ℕ) {F : X × ℝ → ℝ}, ContDiff ℝ k F →
      Continuous (fun q : X × ℝ ↦ iteratedDeriv k (fun θ' ↦ F (q.1, θ')) q.2)
  | 0, F, hF => by
      simpa using hF.continuous
  | k + 1, F, hF => by
      let D₁F : X × ℝ → ℝ := fun q ↦ fderiv ℝ F q (0, 1)
      have hD₁F : ContDiff ℝ k D₁F :=
        ((hF.fderiv_right (by norm_cast : (k : WithTop ℕ∞) + 1 ≤ k + 1)).clm_apply contDiff_const)
      have hstep : ∀ q : X × ℝ,
          iteratedDeriv (k + 1) (fun θ' ↦ F (q.1, θ')) q.2 =
            iteratedDeriv k (fun θ' ↦ D₁F (q.1, θ')) q.2 := by
        intro q
        rw [iteratedDeriv_succ']
        congr 1
        ext θ'
        have hd1 : HasDerivAt (fun s : ℝ ↦ (q.1, s)) ((0 : X), (1 : ℝ)) θ' :=
          (hasDerivAt_const θ' q.1).prodMk (hasDerivAt_id θ')
        have hd2 := ((hF.differentiable (by norm_cast)).differentiableAt
          (x := (q.1, θ'))).hasFDerivAt.comp_hasDerivAt θ' hd1
        exact hd2.deriv
      simp_rw [hstep]
      exact continuous_partial_iteratedDeriv_mat k hD₁F

private lemma exists_matrix_det_linear_bound (n : ℕ) (B : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ M : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, |M i j| ≤ B) →
      ∀ θ ∈ Icc (-1 : ℝ) 1,
        ∀ k ∈ ({0, 1, 2} : Finset ℕ),
          |iteratedDeriv k (fun t : ℝ ↦ ((1 : Matrix (Fin n) (Fin n) ℝ) + t • M).det) θ| ≤ C := by
  let S : Set (Fin n → Fin n → ℝ) := Icc (fun _ _ ↦ -B) (fun _ _ ↦ B)
  have hS : IsCompact S := isCompact_Icc
  have hK : IsCompact (S ×ˢ Icc (-1 : ℝ) 1) := hS.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
    (continuous_partial_iteratedDeriv_mat 0 ((contDiff_entryDetPoly n).of_le le_top)).continuousOn
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
    (continuous_partial_iteratedDeriv_mat 1 ((contDiff_entryDetPoly n).of_le le_top)).continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn
    (continuous_partial_iteratedDeriv_mat 2 ((contDiff_entryDetPoly n).of_le le_top)).continuousOn
  let C := max (max M₀ M₁) (max M₂ 1)
  refine ⟨C, le_trans (le_max_right M₂ 1) (le_max_right _ _), fun M hM θ hθ k hk ↦ ?_⟩
  have hMS : (fun i j ↦ M i j) ∈ S := by
    rw [mem_Icc]
    refine ⟨fun i j ↦ (abs_le.mp (hM i j)).1, fun i j ↦ (abs_le.mp (hM i j)).2⟩
  have hpK : ((fun i j ↦ M i j), θ) ∈ S ×ˢ Icc (-1 : ℝ) 1 := ⟨hMS, hθ⟩
  have hfun : (fun t : ℝ ↦ ((1 : Matrix (Fin n) (Fin n) ℝ) + t • M).det) =
      fun t : ℝ ↦ entryDetPoly ((fun i j ↦ M i j), t) :=
    funext fun t ↦ (entryDetPoly_eq_det M t).symm
  rw [hfun]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact le_trans (hM₀ ((fun i j ↦ M i j), θ) hpK) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (hM₁ ((fun i j ↦ M i j), θ) hpK) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (hM₂ ((fun i j ↦ M i j), θ) hpK) (le_trans (le_max_left _ _) (le_max_right _ _))

private lemma exists_hessian_norm_bound {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    ∃ B ≥ (0 : ℝ), ∀ x ∈ D, ‖fderiv ℝ (fderiv ℝ Ω) x‖ ≤ B := by
  obtain ⟨R, hR⟩ := hD.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hcont : Continuous (fderiv ℝ (fderiv ℝ Ω)) :=
    ((hΩ.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 5)).fderiv_right
      (by norm_cast : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_bound_of_continuousOn
      hcont.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun x hx ↦ le_trans (hB x (hR hx)) (le_max_left _ _)⟩

/-- **Proposition 2.2**: For sufficiently small `\Theta \in (0, 1)`, the
normal Jacobian factor `\mu_\xi(\theta) = \det Q(x_\xi, \theta)` is uniformly bounded below by
`C^{-1} > 0` and has uniformly bounded derivatives of orders `0, 1, 2` for `x_0 \in D` and
`|\theta| < \Theta`. -/
theorem normalJacobianFactor_bounds {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : Bornology.IsBounded D) {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    ∃ Θ₁ ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ Θ ∈ Ioo 0 Θ₁, ∀ x₀ ∈ D, ∀ θ ∈ Ioo (-Θ) Θ,
      C⁻¹ ≤ normalJacobianFactor Ω x₀ θ ∧
      ∀ k ∈ ({0, 1, 2} : Finset ℕ), |iteratedDeriv k (normalJacobianFactor Ω x₀) θ| ≤ C := by
  obtain ⟨B, _, hB⟩ := exists_hessian_norm_bound hD hΩ
  have hfin : ∀ n ≤ d, ∃ C ≥ (1 : ℝ), ∀ M : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, |M i j| ≤ B) → ∀ θ ∈ Icc (-1 : ℝ) 1, ∀ k ∈ ({0, 1, 2} : Finset ℕ),
        |iteratedDeriv k (fun t : ℝ ↦ ((1 : Matrix (Fin n) (Fin n) ℝ) + t • M).det) θ| ≤ C :=
    fun n _ ↦ exists_matrix_det_linear_bound n B
  choose C_of hC1_of hbound_of using hfin
  let C₀ := Finset.sup' (Finset.Iic d) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le d)⟩
    (fun n ↦ if h : n ≤ d then C_of n h else 1)
  have hC₀1 : (1 : ℝ) ≤ C₀ := by
    have hmem : 0 ∈ Finset.Iic d := Finset.mem_Iic.mpr (Nat.zero_le d)
    calc (1 : ℝ) ≤ C_of 0 (Nat.zero_le d) := hC1_of 0 (Nat.zero_le d)
      _ = (if h : 0 ≤ d then C_of 0 h else 1) := by simp
      _ ≤ C₀ := Finset.le_sup' (fun n ↦ if h : n ≤ d then C_of n h else 1) hmem
  let C := max C₀ 2
  have hC1 : (1 : ℝ) ≤ C := le_trans hC₀1 (le_max_left _ _)
  have hC2 : (2 : ℝ) ≤ C := le_max_right _ _
  have hCpos : 0 < C := by linarith
  refine ⟨(2 * C)⁻¹, ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩,
    C, hC1, fun Θ hΘ x₀ hx₀ θ hθ ↦ ?_⟩
  let V := tangentHyperplane Ω x₀
  let b := stdOrthonormalBasis ℝ V
  let A : V →ₗ[ℝ] V := (tangentHyperplane Ω x₀).orthogonalProjectionOnto.toLinearMap.comp
    ((hessianOp Ω x₀).comp (tangentHyperplane Ω x₀).subtype)
  let M : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis A
  have hdet_eq : ∀ t : ℝ, normalJacobianFactor Ω x₀ t =
      ((1 : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ) + t • M).det := by
    intro t
    simp only [normalJacobianFactor, normalJacobianOp, A, M]
    rw [← LinearMap.det_toMatrix b.toBasis, map_add, map_smul, LinearMap.toMatrix_id]
  have hM_bound : ∀ i j, |M i j| ≤ B := by
    intro i j
    simp only [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
    change |b.repr (A (b j)) i| ≤ B
    rw [b.repr_apply_apply]
    calc |inner ℝ (b i) (A (b j))|
        ≤ ‖b i‖ * ‖A (b j)‖ := abs_real_inner_le_norm _ _
      _ = 1 * ‖A (b j)‖ := by rw [b.norm_eq_one i]
      _ = ‖((tangentHyperplane Ω x₀).orthogonalProjectionOnto)
            (hessianOp Ω x₀ (b j).1)‖ := by simp [A]
      _ ≤ ‖hessianOp Ω x₀ (b j).1‖ :=
            Submodule.norm_orthogonalProjectionOnto_apply_le _ _
      _ = ‖fderiv ℝ (fderiv ℝ Ω) x₀ (b j).1‖ := by
            simp [hessianOp]
      _ ≤ ‖fderiv ℝ (fderiv ℝ Ω) x₀‖ * ‖(b j).1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B * 1 := by
            have hbj1 : ‖(b j).1‖ = 1 := by
              change ‖b j‖ = 1
              exact b.norm_eq_one j
            rw [hbj1]
            exact mul_le_mul_of_nonneg_right (hB x₀ hx₀) zero_le_one
      _ = B := mul_one B
  have hdim : finrank ℝ V ≤ d := by
    calc finrank ℝ V ≤ finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le V
      _ = d := finrank_euclideanSpace_fin
  have hsup : C_of (finrank ℝ V) hdim ≤ C₀ := by
    have hmem : finrank ℝ V ∈ Finset.Iic d := Finset.mem_Iic.mpr hdim
    calc C_of (finrank ℝ V) hdim
        = (if h : finrank ℝ V ≤ d then C_of (finrank ℝ V) h else 1) := by simp [hdim]
      _ ≤ C₀ := Finset.le_sup' (fun n ↦ if h : n ≤ d then C_of n h else 1) hmem
  have hΘ1 : Θ < 1 := lt_trans hΘ.2 (inv_lt_one_of_one_lt₀ (by linarith))
  have hθ1 : θ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hderiv_C : ∀ k ∈ ({0, 1, 2} : Finset ℕ),
      |iteratedDeriv k (normalJacobianFactor Ω x₀) θ| ≤ C := by
    intro k hk
    have hfun : normalJacobianFactor Ω x₀ =
        fun t : ℝ ↦ ((1 : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ) + t • M).det :=
      funext hdet_eq
    rw [hfun]
    exact le_trans (hbound_of (finrank ℝ V) hdim M hM_bound θ hθ1 k hk)
      (le_trans hsup (le_max_left _ _))
  refine ⟨?_, hderiv_C⟩
  have hcd : ContDiff ℝ 1 (normalJacobianFactor Ω x₀) := by
    have hfun : normalJacobianFactor Ω x₀ =
        fun t : ℝ ↦ ((1 : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ) + t • M).det :=
      funext hdet_eq
    rw [hfun]
    have hcomp :
        (fun t : ℝ ↦ ((1 : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ) + t • M).det) =
          entryDetPoly ∘ fun t : ℝ ↦ ((fun i j ↦ M i j), t) :=
      funext fun t ↦ (entryDetPoly_eq_det M t).symm
    rw [hcomp]
    exact ((contDiff_entryDetPoly (finrank ℝ V)).comp
      (contDiff_const.prodMk contDiff_id)).of_le (by decide)
  have hftc : normalJacobianFactor Ω x₀ θ - 1 =
      ∫ t in (0 : ℝ)..θ, deriv (normalJacobianFactor Ω x₀) t := by
    rw [← normalJacobianFactor_zero Ω x₀]
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := normalJacobianFactor Ω x₀) (fun t _ ↦ ?_)
      ((hcd.continuous_deriv (by decide)).intervalIntegrable 0 θ)).symm
    exact ((hcd.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
  have hdiff_le : |normalJacobianFactor Ω x₀ θ - 1| ≤ C * |θ| := by
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := deriv (normalJacobianFactor Ω x₀)) (a := (0 : ℝ)) (b := θ) (C := C) fun t ht ↦ by
        rw [Real.norm_eq_abs, ← iteratedDeriv_one]
        have ht1 : t ∈ Icc (-1 : ℝ) 1 := by
          rw [mem_uIoc] at ht
          rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
          · exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
          · exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        have hfun : normalJacobianFactor Ω x₀ =
            fun s : ℝ ↦ ((1 : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ) + s • M).det :=
          funext hdet_eq
        rw [hfun]
        exact le_trans (hbound_of (finrank ℝ V) hdim M hM_bound t ht1 1 (by simp))
          (le_trans hsup (le_max_left _ _))
    rw [Real.norm_eq_abs, sub_zero, ← hftc] at hint
    exact hint
  have hθ_abs : |θ| < (2 * C)⁻¹ := by
    rw [abs_lt]
    exact ⟨by linarith [hθ.1, hΘ.2], by linarith [hθ.2, hΘ.2]⟩
  have hCθ : C * |θ| ≤ 1 / 2 := by
    calc C * |θ| ≤ C * (2 * C)⁻¹ := mul_le_mul_of_nonneg_left hθ_abs.le hCpos.le
      _ = 1 / 2 := by field_simp [hCpos.ne']
  have hCinv : C⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hCpos (by norm_num)]
    linarith
  linarith [(abs_le.mp hdiff_le).1]

end NormalJacobian

section HypersurfaceGeometry

variable {d : ℕ}

private lemma mvfderiv_openSubtype_ne_zero_iff
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω)
    (x : TopologicalSpace.Opens.mk D hD) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun y : TopologicalSpace.Opens.mk D hD ↦ Ω y.1) x ≠ 0 ↔ gradient Ω x.1 ≠ 0 := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨D, hD⟩
  have hsub : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (fun y : U ↦ Ω y.1) x =
      (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ω x.1).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
          (Subtype.val : U → EuclideanSpace ℝ (Fin d)) x) := by
    have hΩat : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ) Ω x.1 :=
      (hΩ.contMDiff x.1).mdifferentiableAt (by norm_cast)
    have hval : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (Subtype.val : U → EuclideanSpace ℝ (Fin d)) x :=
      (contMDiff_subtype_val (U := U) x).mdifferentiableAt one_ne_zero
    exact mvfderiv_comp x hΩat hval
  obtain ⟨A, hA⟩ := (isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
    (n := 1) (U := U) x).isInvertible_mfderiv one_ne_zero
  have hgrad_iff : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Ω x.1 ≠ 0 ↔ gradient Ω x.1 ≠ 0 := by
    rw [mvfderiv_eq_fderiv]
    constructor
    · intro hne h0
      apply hne
      ext v
      have hf0 : fderiv ℝ Ω x.1 = 0 := by
        have := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) h0
        simpa [gradient] using this
      simp [hf0]
    · intro hne h0
      apply hne
      have hf0 : fderiv ℝ Ω x.1 = 0 := by
        ext v
        have := congrArg (· ((NormedSpace.fromTangentSpace x.1).symm v)) h0
        simpa using this
      simp [gradient, hf0]
  rw [← hgrad_iff]
  constructor
  · intro hne h0
    apply hne
    rw [hsub, h0, ContinuousLinearMap.zero_comp]
  · intro hne h0
    apply hne
    ext v
    have h1 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (fun y : U ↦ Ω y.1) x (A.symm v) = 0 := by
      rw [h0]; rfl
    rw [hsub, ContinuousLinearMap.comp_apply, ← hA, ContinuousLinearEquiv.coe_coe,
      A.apply_symm_apply] at h1
    exact h1

/-- Homeomorphism identifying `regularZeroEuclidean D Ω` with the zero fibre of `\Omega` on
`noncriticalOpens`. -/
def regularZeroEuclideanFiberHomeomorph {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨D, hD⟩
    have hΩU : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ) 5 (fun x : U ↦ Ω x.1) :=
      hΩ.contMDiff.comp contMDiff_subtype_val
    regularZeroEuclidean D Ω ≃ₜ {x : noncriticalOpens hΩU // Ω x.1.1 = 0} :=
  { toFun := fun y ↦
      ⟨⟨⟨y.1, (mem_regularZeroEuclidean.mp y.2).1⟩,
        (mvfderiv_openSubtype_ne_zero_iff hD hΩ
          ⟨y.1, (mem_regularZeroEuclidean.mp y.2).1⟩).mpr
          (mem_regularZeroEuclidean.mp y.2).2.2⟩,
        (mem_regularZeroEuclidean.mp y.2).2.1⟩
    invFun := fun z ↦
      ⟨z.1.1.1, mem_regularZeroEuclidean.mpr
        ⟨z.1.1.2, z.2, (mvfderiv_openSubtype_ne_zero_iff hD hΩ z.1.1).mp z.1.2⟩⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun :=
      Continuous.subtype_mk
        (Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _) _
    continuous_invFun :=
      Continuous.subtype_mk
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)) _ }

/-- Canonical `(d - 1)`-dimensional `ChartedSpace` structure on `regularZeroEuclidean D Ω`
transported from `TauCeti.regularLevelChartedSpace`. -/
@[instance_reducible]
def euclideanHypersurfaceChartedSpace {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    ChartedSpace (Fin (d - 1) → ℝ) (regularZeroEuclidean D Ω) :=
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨D, hD⟩
  have hΩU : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ) 5 (fun x : U ↦ Ω x.1) :=
    hΩ.contMDiff.comp contMDiff_subtype_val
  let f : noncriticalOpens hΩU → ℝ := fun x ↦ Ω x.1.1
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ) 5 f :=
    hΩU.comp contMDiff_subtype_val
  have hreg : IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ) f 0 :=
    isRegularValue_noncriticalSet hΩU
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) - finrank ℝ ℝ = d - 1 := by simp
  let _ := regularLevelChartedSpace (n := d - 1)
    (fun x _ ↦ (hf x).of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5)) hreg hdim
  (regularZeroEuclideanFiberHomeomorph hD hΩ).pullbackChartedSpace

/-- `regularZeroEuclidean D Ω` is a `C^5` manifold of dimension `d - 1`. -/
theorem isManifold_regularZeroEuclidean {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    let := euclideanHypersurfaceChartedSpace hD hΩ
    IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 5 (regularZeroEuclidean D Ω) := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨D, hD⟩
  have hΩU : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ) 5 (fun x : U ↦ Ω x.1) :=
    hΩ.contMDiff.comp contMDiff_subtype_val
  let f : noncriticalOpens hΩU → ℝ := fun x ↦ Ω x.1.1
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ) 5 f :=
    hΩU.comp contMDiff_subtype_val
  have hreg : IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ) f 0 :=
    isRegularValue_noncriticalSet hΩU
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) - finrank ℝ ℝ = d - 1 := by simp
  let _ := regularLevelChartedSpace (n := d - 1)
    (fun x _ ↦ (hf x).of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5)) hreg hdim
  have _ := isManifold_regularLevel (n := d - 1) (by norm_cast : (1 : ℕ∞ω) ≤ 5)
    (fun x _ ↦ hf x) hreg hdim
  exact (regularZeroEuclideanFiberHomeomorph hD hΩ).pullback_isManifold
    𝓘(ℝ, Fin (d - 1) → ℝ) 5

/-- The inclusion `Subtype.val : regularZeroEuclidean D Ω → EuclideanSpace ℝ (Fin d)` is a `C^5`
smooth embedding. -/
theorem isSmoothEmbedding_coe_regularZeroEuclidean {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    let := euclideanHypersurfaceChartedSpace hD hΩ
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (d - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 5
      (Subtype.val : regularZeroEuclidean D Ω → EuclideanSpace ℝ (Fin d)) := by
  let _ := euclideanHypersurfaceChartedSpace hD hΩ
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨D, hD⟩
  have hΩU : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ) 5 (fun x : U ↦ Ω x.1) :=
    hΩ.contMDiff.comp contMDiff_subtype_val
  let f : noncriticalOpens hΩU → ℝ := fun x ↦ Ω x.1.1
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ) 5 f :=
    hΩU.comp contMDiff_subtype_val
  have hreg : IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ) f 0 :=
    isRegularValue_noncriticalSet hΩU
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) - finrank ℝ ℝ = d - 1 := by simp
  let _ := regularLevelChartedSpace (n := d - 1)
    (fun x _ ↦ (hf x).of_le (by norm_cast : (1 : ℕ∞ω) ≤ 5)) hreg hdim
  have _ := isManifold_regularLevel (n := d - 1) (by norm_cast : (1 : ℕ∞ω) ≤ 5)
    (fun x _ ↦ hf x) hreg hdim
  have _ := isManifold_regularZeroEuclidean hD hΩ
  have h1 := isImmersionOfComplement_coe_regularLevel (n := d - 1)
    (by norm_cast : (1 : ℕ∞ω) ≤ 5) (fun x _ ↦ hf x) hreg hdim
  let e := regularZeroEuclideanFiberHomeomorph hD hΩ
  let d_diff := e.pullbackDiffeomorph 𝓘(ℝ, Fin (d - 1) → ℝ) 5
  have hcomp : (Subtype.val : regularZeroEuclidean D Ω → EuclideanSpace ℝ (Fin d)) =
      (Subtype.val : U → EuclideanSpace ℝ (Fin d)) ∘
        ((Subtype.val : noncriticalOpens hΩU → U) ∘
          ((Subtype.val : {x : noncriticalOpens hΩU // f x = 0} → noncriticalOpens hΩU) ∘
            d_diff)) := by
    ext y i
    change (y.1).ofLp i = ((d_diff y).1.1.1).ofLp i
    have hd_coe : (d_diff y : {x : noncriticalOpens hΩU // f x = 0}) = e y :=
      congrFun (Homeomorph.coe_pullbackDiffeomorph
        (I := 𝓘(ℝ, Fin (d - 1) → ℝ)) (n := 5) e) y
    rw [hd_coe]
    rfl
  rw [hcomp]
  refine (isSmoothEmbedding_subtypeVal_comp_iff (U := U)).2 ⟨?_, ?_⟩
  · have hopen_imm := isImmersionOfComplement_isLocalDiffeomorphAt_comp
      (fun x : {x : noncriticalOpens hΩU // f x = 0} ↦
        isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
          (n := 5) (U := noncriticalOpens hΩU) x.1) h1
    exact isImmersion_comp_diffeomorph d_diff hopen_imm.isImmersion
  · exact Topology.IsEmbedding.subtypeVal.comp
      (Topology.IsEmbedding.subtypeVal.comp d_diff.toHomeomorph.isEmbedding)

/-- Induced `C^2` Riemannian metric on `regularZeroEuclidean D Ω` from `\mathbb{R}^d`. -/
def euclideanHypersurfaceMetric {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    let := euclideanHypersurfaceChartedSpace hD hΩ
    have : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 (regularZeroEuclidean D Ω) :=
      (isManifold_regularZeroEuclidean hD hΩ).of_le (by norm_cast)
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin (d - 1) → ℝ) 2 (Fin (d - 1) → ℝ)
      (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) := by
  let _ := euclideanHypersurfaceChartedSpace hD hΩ
  have _ := isManifold_regularZeroEuclidean hD hΩ
  have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 (regularZeroEuclidean D Ω) :=
    (isManifold_regularZeroEuclidean hD hΩ).of_le (by norm_cast)
  have hemb := isSmoothEmbedding_coe_regularZeroEuclidean hD hΩ
  exact inducedRiemannianMetric
    (Subtype.val : regularZeroEuclidean D Ω → EuclideanSpace ℝ (Fin d))
    (hemb.contMDiff.of_le (by norm_cast : (2 + 1 : ℕ∞ω) ≤ 5))
    (fun y ↦ hemb.isImmersion.mfderiv_injective (by norm_cast) y)

/-- Induced Riemannian hypersurface measure `m(d\xi)` on `regularZeroEuclidean D Ω`. -/
def euclideanHypersurfaceMeasure {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    let := borel (regularZeroEuclidean D Ω)
    Measure (regularZeroEuclidean D Ω) := by
  let _ := euclideanHypersurfaceChartedSpace hD hΩ
  have _ := isManifold_regularZeroEuclidean hD hΩ
  have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 (regularZeroEuclidean D Ω) :=
    (isManifold_regularZeroEuclidean hD hΩ).of_le (by norm_cast)
  let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel (regularZeroEuclidean D Ω)
  have _ : BorelSpace (regularZeroEuclidean D Ω) := ⟨rfl⟩
  let _ : RiemannianBundle
      (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    ⟨(euclideanHypersurfaceMetric hD hΩ).toRiemannianMetric⟩
  have h2 : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin (d - 1) → ℝ) 2 (Fin (d - 1) → ℝ)
      (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    ⟨fun y ↦ (euclideanHypersurfaceMetric hD hΩ).inner y,
      (euclideanHypersurfaceMetric hD hΩ).contMDiff, fun _ _ _ ↦ rfl⟩
  have _ : IsContinuousRiemannianBundle (Fin (d - 1) → ℝ)
      (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
    (h2.of_le zero_le_two).toIsContinuousRiemannianBundle
  exact riemannianVolume 𝓘(ℝ, Fin (d - 1) → ℝ) (regularZeroEuclidean D Ω)

/-- `euclideanHypersurfaceMeasure` agrees with `riemannianVolume` for the induced metric. -/
theorem euclideanHypersurfaceMeasure_eq_riemannianVolume
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    let _ := euclideanHypersurfaceChartedSpace hD hΩ
    have _ := isManifold_regularZeroEuclidean hD hΩ
    have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 (regularZeroEuclidean D Ω) :=
      (isManifold_regularZeroEuclidean hD hΩ).of_le (by norm_cast)
    let _ : MeasurableSpace (regularZeroEuclidean D Ω) := borel (regularZeroEuclidean D Ω)
    have _ : BorelSpace (regularZeroEuclidean D Ω) := ⟨rfl⟩
    let _ : RiemannianBundle
        (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
      ⟨(euclideanHypersurfaceMetric hD hΩ).toRiemannianMetric⟩
    have h2 : IsContMDiffRiemannianBundle 𝓘(ℝ, Fin (d - 1) → ℝ) 2 (Fin (d - 1) → ℝ)
        (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
      ⟨fun y ↦ (euclideanHypersurfaceMetric hD hΩ).inner y,
        (euclideanHypersurfaceMetric hD hΩ).contMDiff, fun _ _ _ ↦ rfl⟩
    have _ : IsContinuousRiemannianBundle (Fin (d - 1) → ℝ)
        (fun y : regularZeroEuclidean D Ω ↦ TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y) :=
      (h2.of_le zero_le_two).toIsContinuousRiemannianBundle
    euclideanHypersurfaceMeasure hD hΩ =
      riemannianVolume 𝓘(ℝ, Fin (d - 1) → ℝ) (regularZeroEuclidean D Ω) := by
  dsimp only
  rfl

/-- Inner product of tangent vectors for `euclideanHypersurfaceMetric` equals the ambient
Euclidean inner product of their differentials under `Subtype.val`. -/
theorem euclideanHypersurfaceMetric_inner
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {Ω : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : ContDiff ℝ 5 Ω) :
    let _ := euclideanHypersurfaceChartedSpace hD hΩ
    have _ := isManifold_regularZeroEuclidean hD hΩ
    have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 (regularZeroEuclidean D Ω) :=
      (isManifold_regularZeroEuclidean hD hΩ).of_le (by norm_cast)
    ∀ (y : regularZeroEuclidean D Ω) (v w : TangentSpace 𝓘(ℝ, Fin (d - 1) → ℝ) y),
      (euclideanHypersurfaceMetric hD hΩ).inner y v w =
        inner ℝ
          (mvfderiv 𝓘(ℝ, Fin (d - 1) → ℝ)
            (Subtype.val : regularZeroEuclidean D Ω → EuclideanSpace ℝ (Fin d)) y v)
          (mvfderiv 𝓘(ℝ, Fin (d - 1) → ℝ)
            (Subtype.val : regularZeroEuclidean D Ω → EuclideanSpace ℝ (Fin d)) y w) := by
  let _ := euclideanHypersurfaceChartedSpace hD hΩ
  have _ := isManifold_regularZeroEuclidean hD hΩ
  have _ : IsManifold 𝓘(ℝ, Fin (d - 1) → ℝ) 1 (regularZeroEuclidean D Ω) :=
    (isManifold_regularZeroEuclidean hD hΩ).of_le (by norm_cast)
  dsimp only [euclideanHypersurfaceMetric]
  intro y v w
  exact inducedRiemannianMetric_inner _ _ _ y v w

end HypersurfaceGeometry

end Papers.arxiv_2509_21604
