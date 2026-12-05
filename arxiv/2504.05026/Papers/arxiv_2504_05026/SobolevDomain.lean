module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Eigel, Cosmas Heiß, Janina E.
   Schütte, "Multi-level Neural Networks for high-dimensional parametric obstacle problems",
   arXiv:2504.05026 (v1), https://arxiv.org/abs/2504.05026. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.Duality.Riesz
public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import Papers.arxiv_2504_05026.ObstacleProblem

import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Unit-Square Sobolev Setting $H^1_0((0,1)^2)$, Dual Pairing, and Conforming P1 Bridge

This module instantiates the continuous Sobolev setting from Sections 2–3
of Martin Eigel, Cosmas Heiß, and Janina E. Schütte, *Multi-level Neural Networks for
high-dimensional parametric obstacle problems* (`arXiv:2504.05026v1`) on the canonical upstream
Hilbert Sobolev space `TauCeti.W1p0 volume unitSquareOpens2 2` over the open unit square
`(0, 1)² ⊂ EuclideanSpace ℝ (Fin 2)` and connects it to conforming P1 finite elements
`FiniteElement.ConformingScalarFE`:

1. **Unit-square domain and $L^2 \hookrightarrow H^{-1}$ dual pairing** (`\eqref{eq: dual norm}`):
   * `unitSquareOpens2 : TopologicalSpace.Opens FiniteElement.TaylorHood.Vec2` and slab
     containment `unitSquareOpens2_slab`.
   * `l2ToH10Dual`: canonical embedding
     `L^2((0,1)^2) → StrongDual ℝ (W1p0 volume unitSquareOpens2 2)`
     via `TauCeti.W1p0.divergencePairing 2 2 (f, 0)`, with
     `dualHminus1Norm_l2ToH10Dual_le_l2`.
2. **Weighted elliptic bilinear form and norm equivalence**
   (`\eqref{eq:norm equivalence A and H1}`):
   * `weightedDirichletForm` for uniformly bounded measurable diffusion coefficients `κ : Vec2 → ℝ`.
   * `poincare_unitSquare`: `‖u‖_{L^2} ≤ ‖∇u‖_{L^2}` on `H^1_0((0,1)^2)`.
   * `exists_norm_equivalence_unitSquare`: explicit constants `c_{H^1} = κ_max^{-1/2}` and
     `C_{H^1} = (2 / κ_min)^{1/2}` via `exists_norm_equivalence_constants`.
3. **Conforming P1 embedding and Courant hat witness**:
   * `conformingScalarToW1p0`: maps any homogeneous-Dirichlet P1 function in
     `FiniteElement.ConformingScalarFE` into `W1p0 volume unitSquareOpens2 2`.
   * `courantHatW1p0` and its positive $L^2$, $H^1$-gradient, and $L^2(|\nabla u|^2)$ bounds.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2504_05026

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Unit-Square Domain and $L^2 \hookrightarrow H^{-1}$ Embedding -/

section UnitSquareAndDual

open FiniteElement.TaylorHood

/-- Open unit square `(0, 1)² ⊂ EuclideanSpace ℝ (Fin 2)` packaged as `TopologicalSpace.Opens`. -/
@[expose] def unitSquareOpens2 : Opens Vec2 :=
  ⟨unitSquareOpen, isOpen_unitSquareOpen⟩

/-- Coercion of `unitSquareOpens2` to a set equals `unitSquareOpen`. -/
theorem unitSquareOpens2_coe : (unitSquareOpens2 : Set Vec2) = unitSquareOpen :=
  rfl

/-- Coordinatewise membership characterization of `unitSquareOpens2`. -/
theorem mem_unitSquareOpens2_iff (x : Vec2) :
    x ∈ (unitSquareOpens2 : Set Vec2) ↔ x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1 :=
  Iff.rfl

/-- Slab containment of `(0, 1)²` between `x₀ = 0` and `x₀ = 1`. -/
theorem unitSquareOpens2_slab :
    ∀ x ∈ (unitSquareOpens2 : Set Vec2), x (0 : Fin 2) ∈ Icc (0 : ℝ) 1 := by
  intro x hx
  exact ⟨hx.1.1.le, hx.1.2.le⟩

/-- Canonical embedding `L^2((0, 1)²) ↪ H^{-1}((0, 1)²)` (`\eqref{eq: dual norm}`), pairing
`f ∈ L^2` against `v ∈ H^1_0` via `v ↦ ∫_{(0,1)²} f(x) v(x) dx`. -/
@[expose] noncomputable def l2ToH10Dual
    (f : Lp ℝ 2 (volume.restrict (unitSquareOpens2 : Set Vec2))) :
    StrongDual ℝ (TauCeti.W1p0 volume unitSquareOpens2 2) :=
  TauCeti.W1p0.divergencePairing (mu := volume) (Omega := unitSquareOpens2) 2 2 (f, 0)

/-- Definitional unfolding of `l2ToH10Dual`. -/
theorem l2ToH10Dual_def (f : Lp ℝ 2 (volume.restrict (unitSquareOpens2 : Set Vec2))) :
    l2ToH10Dual f =
      TauCeti.W1p0.divergencePairing (mu := volume) (Omega := unitSquareOpens2) 2 2 (f, 0) :=
  rfl

/-- Integral evaluation of `l2ToH10Dual f v` (`\eqref{eq: dual norm}`). -/
@[simp, grind =]
theorem l2ToH10Dual_apply (f : Lp ℝ 2 (volume.restrict (unitSquareOpens2 : Set Vec2)))
    (v : TauCeti.W1p0 volume unitSquareOpens2 2) :
    l2ToH10Dual f v =
      ∫ x in (unitSquareOpens2 : Set Vec2),
        f x * TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareOpens2 2) x ∂volume := by
  rw [l2ToH10Dual_def, TauCeti.W1p0.divergencePairing_apply]
  have hzero : ∫ x in (unitSquareOpens2 : Set Vec2),
      ⟪(0 : Lp Vec2 2 (volume.restrict (unitSquareOpens2 : Set Vec2))) x,
        TauCeti.W1p.gradient (v : TauCeti.W1p volume unitSquareOpens2 2) x⟫_ℝ ∂volume = 0 := by
    have hae : (fun x ↦
        ⟪(0 : Lp Vec2 2 (volume.restrict (unitSquareOpens2 : Set Vec2))) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume unitSquareOpens2 2) x⟫_ℝ)
        =ᵐ[volume.restrict (unitSquareOpens2 : Set Vec2)] fun _ ↦ (0 : ℝ) := by
      filter_upwards
        [Lp.coeFn_zero Vec2 2 (volume.restrict (unitSquareOpens2 : Set Vec2))] with x hx
      rw [hx, Pi.zero_apply, inner_zero_left]
    rw [integral_congr_ae hae, integral_zero]
  rw [hzero, add_zero]

/-- Upper bound `‖l2ToH10Dual f‖_{H^{-1}} ≤ ‖f‖_{L^2((0,1)²)}`. -/
theorem dualHminus1Norm_l2ToH10Dual_le_l2
    (f : Lp ℝ 2 (volume.restrict (unitSquareOpens2 : Set Vec2))) :
    dualHminus1Norm (l2ToH10Dual f) ≤ ‖f‖ := by
  rw [dualHminus1Norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun v ↦ ?_
  rw [Real.norm_eq_abs, l2ToH10Dual_apply]
  have hinner : ∫ x in (unitSquareOpens2 : Set Vec2),
      f x * TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareOpens2 2) x ∂volume =
      ⟪f, TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareOpens2 2)⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  rw [hinner]
  calc
    |⟪f, TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareOpens2 2)⟫_ℝ|
      ≤ ‖f‖ * ‖TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareOpens2 2)‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖f‖ * ‖(v : TauCeti.W1p volume unitSquareOpens2 2)‖ :=
        mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le _) (norm_nonneg f)
    _ = ‖f‖ * ‖v‖ := by
        rw [Submodule.norm_coe]

end UnitSquareAndDual

/-! ### 2. Weighted Elliptic Bilinear Form and Norm Equivalence on `H^1_0((0,1)^2)` -/

section WeightedEllipticForm

open FiniteElement.TaylorHood

private lemma integrable_weighted_lp_inner (κ : Vec2 → ℝ)
    (hκ_meas : AEStronglyMeasurable κ (volume.restrict unitSquareOpen))
    (κ_max : ℝ) (hκ_hi : ∀ x ∈ unitSquareOpen, |κ x| ≤ κ_max)
    (g₁ g₂ : Lp Vec2 2 (volume.restrict (unitSquareOpens2 : Set Vec2))) :
    Integrable (fun x ↦ κ x * ⟪g₁ x, g₂ x⟫_ℝ)
      (volume.restrict (unitSquareOpens2 : Set Vec2)) := by
  refine Integrable.bdd_mul (c := κ_max) (L2.integrable_inner g₁ g₂) hκ_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_unitSquareOpen] with x hx
  rw [Real.norm_eq_abs]
  exact hκ_hi x hx

private lemma integrable_weighted_grad_inner (κ : Vec2 → ℝ)
    (hκ_meas : AEStronglyMeasurable κ (volume.restrict unitSquareOpen))
    (κ_max : ℝ) (hκ_hi : ∀ x ∈ unitSquareOpen, |κ x| ≤ κ_max)
    (u v : TauCeti.W1p0 volume unitSquareOpens2 2) :
    Integrable
      (fun x ↦ κ x *
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpens2 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume unitSquareOpens2 2) x⟫_ℝ)
      (volume.restrict (unitSquareOpens2 : Set Vec2)) :=
  integrable_weighted_lp_inner κ hκ_meas κ_max hκ_hi _ _

private lemma abs_integral_weighted_lp_inner_le (κ : Vec2 → ℝ)
    (hκ_meas : AEStronglyMeasurable κ (volume.restrict unitSquareOpen))
    (κ_max : ℝ) (hκ_max : 0 ≤ κ_max) (hκ_hi : ∀ x ∈ unitSquareOpen, |κ x| ≤ κ_max)
    (gu gv : Lp Vec2 2 (volume.restrict (unitSquareOpens2 : Set Vec2))) :
    |∫ x in (unitSquareOpens2 : Set Vec2), κ x * ⟪gu x, gv x⟫_ℝ ∂volume| ≤
      κ_max * ‖gu‖ * ‖gv‖ := by
  have hint_norm : Integrable (fun x ↦ ‖gu x‖ * ‖gv x‖)
      (volume.restrict (unitSquareOpens2 : Set Vec2)) :=
    (Lp.memLp gu).norm.integrable_mul (Lp.memLp gv).norm
  have hle_ae : ∀ᵐ x ∂volume.restrict (unitSquareOpens2 : Set Vec2),
      ‖κ x * ⟪gu x, gv x⟫_ℝ‖ ≤ κ_max * (‖gu x‖ * ‖gv x‖) := by
    filter_upwards [ae_restrict_mem measurableSet_unitSquareOpen] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |κ x| * |⟪gu x, gv x⟫_ℝ| ≤ κ_max * |⟪gu x, gv x⟫_ℝ| :=
        mul_le_mul_of_nonneg_right (hκ_hi x hx) (abs_nonneg _)
      _ ≤ κ_max * (‖gu x‖ * ‖gv x‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (gu x) (gv x)) hκ_max
  have hcs : ∫ x in (unitSquareOpens2 : Set Vec2), ‖gu x‖ * ‖gv x‖ ∂volume ≤ ‖gu‖ * ‖gv‖ := by
    let lpu := (Lp.memLp gu).norm.toLp (fun x ↦ ‖gu x‖)
    let lpv := (Lp.memLp gv).norm.toLp (fun x ↦ ‖gv x‖)
    have hinner : ∫ x in (unitSquareOpens2 : Set Vec2), ‖gu x‖ * ‖gv x‖ ∂volume =
        ⟪lpu, lpv⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp gu).norm.coeFn_toLp,
        (Lp.memLp gv).norm.coeFn_toLp] with x hxu hxv
      dsimp only [lpu, lpv]
      rw [hxu, hxv, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
    rw [hinner]
    calc
      ⟪lpu, lpv⟫_ℝ ≤ ‖lpu‖ * ‖lpv‖ := real_inner_le_norm _ _
      _ = ‖gu‖ * ‖gv‖ := by
          have hnu : ‖lpu‖ = ‖gu‖ := by
            dsimp only [lpu]
            rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp gu).aestronglyMeasurable, ← Lp.norm_def]
          have hnv : ‖lpv‖ = ‖gv‖ := by
            dsimp only [lpv]
            rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp gv).aestronglyMeasurable, ← Lp.norm_def]
          rw [hnu, hnv]
  calc
    |∫ x in (unitSquareOpens2 : Set Vec2), κ x * ⟪gu x, gv x⟫_ℝ ∂volume|
      = ‖∫ x in (unitSquareOpens2 : Set Vec2), κ x * ⟪gu x, gv x⟫_ℝ ∂volume‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in (unitSquareOpens2 : Set Vec2), ‖κ x * ⟪gu x, gv x⟫_ℝ‖ ∂volume :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in (unitSquareOpens2 : Set Vec2), κ_max * (‖gu x‖ * ‖gv x‖) ∂volume :=
        integral_mono_ae
          (integrable_weighted_lp_inner κ hκ_meas κ_max hκ_hi gu gv).norm
          (hint_norm.const_mul κ_max) hle_ae
    _ = κ_max * ∫ x in (unitSquareOpens2 : Set Vec2), ‖gu x‖ * ‖gv x‖ ∂volume :=
        integral_const_mul κ_max _
    _ ≤ κ_max * (‖gu‖ * ‖gv‖) := mul_le_mul_of_nonneg_left hcs hκ_max
    _ = κ_max * ‖gu‖ * ‖gv‖ := by ring

private lemma w1p_gradient_smul_ae (c : ℝ) (u : TauCeti.W1p0 volume unitSquareOpens2 2) :
    (TauCeti.W1p.gradient ((c • u : TauCeti.W1p0 volume unitSquareOpens2 2) :
      TauCeti.W1p volume unitSquareOpens2 2) : Vec2 → Vec2)
    =ᵐ[volume.restrict (unitSquareOpens2 : Set Vec2)]
    fun x ↦ c • TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpens2 2) x := by
  rw [Submodule.coe_smul, ← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  exact Lp.coeFn_smul c _

private noncomputable def lpWeightedInner (κ : Vec2 → ℝ)
    (hκ_meas : AEStronglyMeasurable κ (volume.restrict unitSquareOpen))
    (κ_max : ℝ) (hκ_hi : ∀ x ∈ unitSquareOpen, |κ x| ≤ κ_max) :
    Lp Vec2 2 (volume.restrict (unitSquareOpens2 : Set Vec2)) →ₗ[ℝ]
      Lp Vec2 2 (volume.restrict (unitSquareOpens2 : Set Vec2)) →ₗ[ℝ] ℝ where
  toFun g₁ :=
    { toFun := fun g₂ ↦
        ∫ x in (unitSquareOpens2 : Set Vec2), κ x * ⟪g₁ x, g₂ x⟫_ℝ ∂volume
      map_add' := fun g₂ g₃ ↦ by
        have hint₁ := integrable_weighted_lp_inner κ hκ_meas κ_max hκ_hi g₁ g₂
        have hint₂ := integrable_weighted_lp_inner κ hκ_meas κ_max hκ_hi g₁ g₃
        refine (integral_congr_ae ?_).trans (integral_add hint₁ hint₂)
        filter_upwards [Lp.coeFn_add g₂ g₃] with x hadd
        rw [hadd, Pi.add_apply, inner_add_right, mul_add]
      map_smul' := fun c g₂ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        refine (integral_congr_ae ?_).trans (integral_const_mul c _)
        filter_upwards [Lp.coeFn_smul c g₂] with x hsm
        rw [hsm, Pi.smul_apply, real_inner_smul_right]
        exact mul_left_comm (κ x) c _ }
  map_add' g₁ g₂ := LinearMap.ext fun g₃ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    have hint₁ := integrable_weighted_lp_inner κ hκ_meas κ_max hκ_hi g₁ g₃
    have hint₂ := integrable_weighted_lp_inner κ hκ_meas κ_max hκ_hi g₂ g₃
    refine (integral_congr_ae ?_).trans (integral_add hint₁ hint₂)
    filter_upwards [Lp.coeFn_add g₁ g₂] with x hadd
    rw [hadd, Pi.add_apply, inner_add_left, mul_add]
  map_smul' c g₁ := LinearMap.ext fun g₂ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul]
    refine (integral_congr_ae ?_).trans (integral_const_mul c _)
    filter_upwards [Lp.coeFn_smul c g₁] with x hsm
    rw [hsm, Pi.smul_apply, real_inner_smul_left]
    exact mul_left_comm (κ x) c _

private noncomputable def lpWeightedForm (κ : Vec2 → ℝ)
    (hκ_meas : AEStronglyMeasurable κ (volume.restrict unitSquareOpen))
    (κ_max : ℝ) (hκ_max : 0 ≤ κ_max) (hκ_hi : ∀ x ∈ unitSquareOpen, |κ x| ≤ κ_max) :
    Lp Vec2 2 (volume.restrict (unitSquareOpens2 : Set Vec2)) →L[ℝ]
      Lp Vec2 2 (volume.restrict (unitSquareOpens2 : Set Vec2)) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (lpWeightedInner κ hκ_meas κ_max hκ_hi) κ_max fun g₁ g₂ ↦ by
    rw [Real.norm_eq_abs]
    exact abs_integral_weighted_lp_inner_le κ hκ_meas κ_max hκ_max hκ_hi g₁ g₂

private noncomputable def unitSquareValL :
    TauCeti.W1p0 volume unitSquareOpens2 2 →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (unitSquareOpens2 : Set Vec2)) where
  toFun u := TauCeti.W1p.value (u : TauCeti.W1p volume unitSquareOpens2 2)
  map_add' u v := by
    rw [Submodule.coe_add, ← TauCeti.W1p.valueL_apply, map_add,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  map_smul' c u := by
    calc
      TauCeti.W1p.value
          ((c • u : TauCeti.W1p0 volume unitSquareOpens2 2) :
            TauCeti.W1p volume unitSquareOpens2 2)
        = TauCeti.W1p.value (c • (u : TauCeti.W1p volume unitSquareOpens2 2)) :=
            congrArg TauCeti.W1p.value (Submodule.coe_smul c u)
      _ = c • TauCeti.W1p.value (u : TauCeti.W1p volume unitSquareOpens2 2) := by
            rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
      _ = (RingHom.id ℝ) c • TauCeti.W1p.value (u : TauCeti.W1p volume unitSquareOpens2 2) :=
            rfl

private noncomputable def unitSquareGradL :
    TauCeti.W1p0 volume unitSquareOpens2 2 →L[ℝ]
      Lp Vec2 2 (volume.restrict (unitSquareOpens2 : Set Vec2)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpens2 2)
      map_add' := fun u v ↦ by rw [Submodule.coe_add, TauCeti.W1p.gradient_add]
      map_smul' := fun c u ↦ by
        rw [Submodule.coe_smul, ← TauCeti.W1p.gradientL_apply, map_smul,
          TauCeti.W1p.gradientL_apply, RingHom.id_apply] }
    1 fun u ↦
      (TauCeti.W1p.norm_gradient_le (u : TauCeti.W1p volume unitSquareOpens2 2)).trans
        ((Submodule.norm_coe u).trans (one_mul ‖u‖).symm).le

/-- Weighted elliptic bilinear form `(u, v) ↦ ∫_{(0,1)²} κ(x) ⟪∇u(x), ∇v(x)⟫ dx` as an
unbundled `ℝ`-bilinear map on `H^1_0((0,1)²)`. -/
noncomputable def weightedDirichletBilinear (κ : Vec2 → ℝ)
    (hκ_meas : AEStronglyMeasurable κ (volume.restrict unitSquareOpen))
    (κ_max : ℝ) (hκ_hi : ∀ x ∈ unitSquareOpen, |κ x| ≤ κ_max) :
    TauCeti.W1p0 volume unitSquareOpens2 2 →ₗ[ℝ]
      TauCeti.W1p0 volume unitSquareOpens2 2 →ₗ[ℝ] ℝ :=
  (lpWeightedInner κ hκ_meas κ_max hκ_hi).compl₁₂
    unitSquareGradL.toLinearMap unitSquareGradL.toLinearMap

/-- Integral evaluation of `weightedDirichletBilinear`. -/
@[simp, grind =]
theorem weightedDirichletBilinear_apply (κ : Vec2 → ℝ)
    (hκ_meas : AEStronglyMeasurable κ (volume.restrict unitSquareOpen))
    (κ_max : ℝ) (hκ_hi : ∀ x ∈ unitSquareOpen, |κ x| ≤ κ_max)
    (u v : TauCeti.W1p0 volume unitSquareOpens2 2) :
    weightedDirichletBilinear κ hκ_meas κ_max hκ_hi u v =
      ∫ x in (unitSquareOpens2 : Set Vec2), κ x *
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpens2 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume unitSquareOpens2 2) x⟫_ℝ ∂volume := by
  exact rfl

/-- Continuous weighted elliptic bilinear form
`a_κ(u, v) = ∫_{(0,1)²} κ(x) ⟪∇u(x), ∇v(x)⟫ dx` on `H^1_0((0,1)²)`. -/
noncomputable def weightedDirichletForm (κ : Vec2 → ℝ)
    (hκ_meas : AEStronglyMeasurable κ (volume.restrict unitSquareOpen))
    (κ_max : ℝ) (hκ_max : 0 ≤ κ_max) (hκ_hi : ∀ x ∈ unitSquareOpen, |κ x| ≤ κ_max) :
    TauCeti.W1p0 volume unitSquareOpens2 2 →L[ℝ]
      TauCeti.W1p0 volume unitSquareOpens2 2 →L[ℝ] ℝ :=
  (lpWeightedForm κ hκ_meas κ_max hκ_max hκ_hi).bilinearComp unitSquareGradL unitSquareGradL

/-- Integral evaluation of `weightedDirichletForm`. -/
@[simp, grind =]
theorem weightedDirichletForm_apply (κ : Vec2 → ℝ)
    (hκ_meas : AEStronglyMeasurable κ (volume.restrict unitSquareOpen))
    (κ_max : ℝ) (hκ_max : 0 ≤ κ_max) (hκ_hi : ∀ x ∈ unitSquareOpen, |κ x| ≤ κ_max)
    (u v : TauCeti.W1p0 volume unitSquareOpens2 2) :
    weightedDirichletForm κ hκ_meas κ_max hκ_max hκ_hi u v =
      ∫ x in (unitSquareOpens2 : Set Vec2), κ x *
        ⟪TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpens2 2) x,
          TauCeti.W1p.gradient (v : TauCeti.W1p volume unitSquareOpens2 2) x⟫_ℝ ∂volume := by
  exact rfl

/-- Symmetry of `weightedDirichletForm`. -/
theorem weightedDirichletForm_symm (κ : Vec2 → ℝ)
    (hκ_meas : AEStronglyMeasurable κ (volume.restrict unitSquareOpen))
    (κ_max : ℝ) (hκ_max : 0 ≤ κ_max) (hκ_hi : ∀ x ∈ unitSquareOpen, |κ x| ≤ κ_max)
    (u v : TauCeti.W1p0 volume unitSquareOpens2 2) :
    weightedDirichletForm κ hκ_meas κ_max hκ_max hκ_hi u v =
      weightedDirichletForm κ hκ_meas κ_max hκ_max hκ_hi v u := by
  simp only [weightedDirichletForm_apply]
  refine setIntegral_congr_fun measurableSet_unitSquareOpen fun x _ ↦ ?_
  rw [real_inner_comm]

/-- Lower ellipticity `κ_min * ‖∇u‖_{L^2}^2 ≤ a_κ(u, u)` when `κ_min ≤ κ` on `(0, 1)²`. -/
theorem mul_norm_grad_sq_le_weightedDirichletForm (κ : Vec2 → ℝ)
    (hκ_meas : AEStronglyMeasurable κ (volume.restrict unitSquareOpen))
    {κ_min κ_max : ℝ} (hκ_max : 0 ≤ κ_max) (hκ_hi : ∀ x ∈ unitSquareOpen, |κ x| ≤ κ_max)
    (hκ_lo : ∀ x ∈ unitSquareOpen, κ_min ≤ κ x)
    (u : TauCeti.W1p0 volume unitSquareOpens2 2) :
    κ_min * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpens2 2)‖ ^ 2 ≤
      weightedDirichletForm κ hκ_meas κ_max hκ_max hκ_hi u u := by
  let g := TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpens2 2)
  have hint_g : Integrable (fun x ↦ ‖g x‖ ^ 2)
      (volume.restrict (unitSquareOpens2 : Set Vec2)) :=
    (Lp.memLp g).norm.integrable_sq
  rw [weightedDirichletForm_apply, ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    ← integral_const_mul]
  refine integral_mono_ae (hint_g.const_mul κ_min)
    (integrable_weighted_grad_inner κ hκ_meas κ_max hκ_hi u u) ?_
  filter_upwards [ae_restrict_mem measurableSet_unitSquareOpen] with x hx
  rw [real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right (hκ_lo x hx) (sq_nonneg _)

/-- Upper ellipticity `a_κ(u, u) ≤ κ_max * ‖∇u‖_{L^2}^2` when `|κ| ≤ κ_max` on `(0, 1)²`. -/
theorem weightedDirichletForm_le_mul_norm_grad_sq (κ : Vec2 → ℝ)
    (hκ_meas : AEStronglyMeasurable κ (volume.restrict unitSquareOpen))
    {κ_max : ℝ} (hκ_max : 0 ≤ κ_max) (hκ_hi : ∀ x ∈ unitSquareOpen, |κ x| ≤ κ_max)
    (u : TauCeti.W1p0 volume unitSquareOpens2 2) :
    weightedDirichletForm κ hκ_meas κ_max hκ_max hκ_hi u u ≤
      κ_max * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpens2 2)‖ ^ 2 := by
  let g := TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpens2 2)
  have hint_g : Integrable (fun x ↦ ‖g x‖ ^ 2)
      (volume.restrict (unitSquareOpens2 : Set Vec2)) :=
    (Lp.memLp g).norm.integrable_sq
  rw [weightedDirichletForm_apply, ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
    ← integral_const_mul]
  refine integral_mono_ae (integrable_weighted_grad_inner κ hκ_meas κ_max hκ_hi u u)
    (hint_g.const_mul κ_max) ?_
  filter_upwards [ae_restrict_mem measurableSet_unitSquareOpen] with x hx
  rw [real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right ((le_abs_self (κ x)).trans (hκ_hi x hx)) (sq_nonneg _)

/-- Poincaré inequality `‖u‖_{L^2((0,1)²)} ≤ ‖∇u‖_{L^2((0,1)²)}` on `H^1_0((0, 1)²)`. -/
theorem poincare_unitSquare (u : TauCeti.W1p0 volume unitSquareOpens2 2) :
    ‖TauCeti.W1p.value (u : TauCeti.W1p volume unitSquareOpens2 2)‖ ≤
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpens2 2)‖ := by
  have h := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab unitSquareOpens2_slab u.2
  simpa only [sub_zero, one_mul] using h

private theorem exists_norm_equivalence_unitSquare_aux {κ_min κ_max : ℝ}
    (hκ_min : 0 < κ_min) (hκ_max_pos : 0 < κ_max)
    {a_κ : TauCeti.W1p0 volume unitSquareOpens2 2 →ₗ[ℝ]
      TauCeti.W1p0 volume unitSquareOpens2 2 →ₗ[ℝ] ℝ}
    (hellip_lo : ∀ u : TauCeti.W1p0 volume unitSquareOpens2 2,
      κ_min * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpens2 2)‖ ^ 2 ≤ a_κ u u)
    (hellip_hi : ∀ u : TauCeti.W1p0 volume unitSquareOpens2 2,
      a_κ u u ≤ κ_max * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpens2 2)‖ ^ 2) :
    0 < 1 / Real.sqrt κ_max ∧ 0 < Real.sqrt (2 / κ_min) ∧
      ∀ u : TauCeti.W1p0 volume unitSquareOpens2 2,
        (1 / Real.sqrt κ_max) * energyNorm a_κ u ≤ ‖u‖ ∧
          ‖u‖ ≤ Real.sqrt (2 / κ_min) * energyNorm a_κ u := by
  have h_H1 : ∀ u : TauCeti.W1p0 volume unitSquareOpens2 2,
      ‖u‖ ^ 2 = ‖TauCeti.W1p.value (u : TauCeti.W1p volume unitSquareOpens2 2)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpens2 2)‖ ^ 2 := by
    intro u
    rw [← Submodule.norm_coe, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  have hpoinc : ∀ u : TauCeti.W1p0 volume unitSquareOpens2 2,
      ‖TauCeti.W1p.value (u : TauCeti.W1p volume unitSquareOpens2 2)‖ ≤
        (1 : ℝ) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume unitSquareOpens2 2)‖ := by
    intro u
    rw [one_mul]
    exact poincare_unitSquare u
  have h_H1' : ∀ u : TauCeti.W1p0 volume unitSquareOpens2 2,
      ‖u‖ ^ 2 = ‖unitSquareValL u‖ ^ 2 + ‖unitSquareGradL.toLinearMap u‖ ^ 2 := h_H1
  have hpoinc' : ∀ u : TauCeti.W1p0 volume unitSquareOpens2 2,
      ‖unitSquareValL u‖ ≤ (1 : ℝ) * ‖unitSquareGradL.toLinearMap u‖ := hpoinc
  have hellip_lo' : ∀ u : TauCeti.W1p0 volume unitSquareOpens2 2,
      κ_min * ‖unitSquareGradL.toLinearMap u‖ ^ 2 ≤ a_κ u u := hellip_lo
  have hellip_hi' : ∀ u : TauCeti.W1p0 volume unitSquareOpens2 2,
      a_κ u u ≤ κ_max * ‖unitSquareGradL.toLinearMap u‖ ^ 2 := hellip_hi
  refine ⟨one_div_pos.mpr (Real.sqrt_pos.mpr hκ_max_pos), Real.sqrt_pos.mpr (by positivity),
    fun u ↦ ?_⟩
  refine ⟨le_norm_H1_of_elliptic h_H1' hκ_max_pos hellip_hi' u, ?_⟩
  have hup := norm_H1_le_of_elliptic_poincare h_H1' hκ_min hpoinc' hellip_lo' u
  have h2 : ((1 : ℝ) ^ 2 + 1) / κ_min = 2 / κ_min := by norm_num
  simpa only [h2] using hup

/-- Explicit $H^1_0$–energy norm equivalence (`\eqref{eq:norm equivalence A and H1}`) on
`(0, 1)²` with `c_{H^1} = κ_max^{-1/2}` and `C_{H^1} = (2 / κ_min)^{1/2}`. -/
theorem exists_norm_equivalence_unitSquare (κ : Vec2 → ℝ)
    (hκ_meas : AEStronglyMeasurable κ (volume.restrict unitSquareOpen))
    {κ_min κ_max : ℝ} (hκ_min : 0 < κ_min)
    (hκ_lo : ∀ x ∈ unitSquareOpen, κ_min ≤ κ x)
    (hκ_hi : ∀ x ∈ unitSquareOpen, κ x ≤ κ_max) :
    let hκ_max : 0 ≤ κ_max :=
      le_trans hκ_min.le ((hκ_lo (vec2 (1 / 2) (1 / 2)) (by norm_num)).trans
        (hκ_hi (vec2 (1 / 2) (1 / 2)) (by norm_num)))
    let hκ_abs : ∀ x ∈ unitSquareOpen, |κ x| ≤ κ_max := fun x hx ↦
      abs_le.mpr ⟨by linarith [hκ_lo x hx], hκ_hi x hx⟩
    let a_κ := (weightedDirichletForm κ hκ_meas κ_max hκ_max hκ_abs).toLinearMap₁₂
    let c_H1 := 1 / Real.sqrt κ_max
    let C_H1 := Real.sqrt (2 / κ_min)
    0 < c_H1 ∧ 0 < C_H1 ∧
      ∀ u : TauCeti.W1p0 volume unitSquareOpens2 2,
        c_H1 * energyNorm a_κ u ≤ ‖u‖ ∧ ‖u‖ ≤ C_H1 * energyNorm a_κ u := by
  have hhalf : vec2 (1 / 2 : ℝ) (1 / 2) ∈ unitSquareOpen := by norm_num
  have hmin_le_max : κ_min ≤ κ_max := (hκ_lo _ hhalf).trans (hκ_hi _ hhalf)
  have hκ_max_pos : 0 < κ_max := lt_of_lt_of_le hκ_min hmin_le_max
  have hκ_abs : ∀ x ∈ unitSquareOpen, |κ x| ≤ κ_max := fun x hx ↦
    abs_le.mpr ⟨by linarith [hκ_lo x hx], hκ_hi x hx⟩
  exact exists_norm_equivalence_unitSquare_aux hκ_min hκ_max_pos
    (fun u ↦ mul_norm_grad_sq_le_weightedDirichletForm κ hκ_meas hκ_max_pos.le hκ_abs hκ_lo u)
    (fun u ↦ weightedDirichletForm_le_mul_norm_grad_sq κ hκ_meas hκ_max_pos.le hκ_abs u)

end WeightedEllipticForm

/-! ### 3. Conforming P1 Bridge and Courant Hat Witness in $H^1_0((0,1)^2)$ -/

section ConformingP1Bridge

open FiniteElement
open FiniteElement.TaylorHood

/-- Embed any homogeneous-Dirichlet conforming P1 finite element function on `uniformTriMesh N hN`
into the continuous Dirichlet Sobolev space `TauCeti.W1p0 volume unitSquareOpens2 2`. -/
@[expose] noncomputable def conformingScalarToW1p0 (N : ℕ) (hN : 0 < N)
    (q : ConformingScalarFE (isConformingMesh_uniformTriMesh N hN) 1)
    (hq0 : ∀ x ∈ unitSquareBoundary, q x = 0) :
    TauCeti.W1p0 volume unitSquareOpens2 2 :=
  ⟨scalarFEToW1p (isConformingMesh_uniformTriMesh N hN) q,
    scalarFEToW1p_mem_w1p0Submodule (isConformingMesh_uniformTriMesh N hN) hq0⟩

/-- Squared `L^2((0, 1)²)` value norm of `conformingScalarToW1p0 N hN q hq0` equals `‖q‖ ^ 2`. -/
theorem norm_value_conformingScalarToW1p0_sq (N : ℕ) (hN : 0 < N)
    (q : ConformingScalarFE (isConformingMesh_uniformTriMesh N hN) 1)
    (hq0 : ∀ x ∈ unitSquareBoundary, q x = 0) :
    ‖TauCeti.W1p.value ((conformingScalarToW1p0 N hN q hq0 :
        TauCeti.W1p0 volume unitSquareOpens2 2) :
      TauCeti.W1p volume unitSquareOpens2 2)‖ ^ 2 = ‖q‖ ^ 2 :=
  norm_value_scalarFEToW1p_sq (isConformingMesh_uniformTriMesh N hN) q

/-- Squared `L^2((0, 1)²)` gradient norm of `conformingScalarToW1p0 N hN q hq0`. -/
theorem norm_gradient_conformingScalarToW1p0_sq (N : ℕ) (hN : 0 < N)
    (q : ConformingScalarFE (isConformingMesh_uniformTriMesh N hN) 1)
    (hq0 : ∀ x ∈ unitSquareBoundary, q x = 0) :
    ‖TauCeti.W1p.gradient ((conformingScalarToW1p0 N hN q hq0 :
        TauCeti.W1p0 volume unitSquareOpens2 2) :
      TauCeti.W1p volume unitSquareOpens2 2)‖ ^ 2 = ∫ x in unitSquareOpen, ‖q.grad x‖ ^ 2 :=
  norm_gradient_scalarFEToW1p_sq (isConformingMesh_uniformTriMesh N hN) q

/-- Concrete nonzero central Courant hat element in `H^1_0((0, 1)²)`. -/
@[expose] noncomputable def courantHatW1p0 : TauCeti.W1p0 volume unitSquareOpens2 2 :=
  conformingScalarToW1p0 2 (by norm_num) (courantHatScalarFE 1 le_rfl)
    (fun _ hx ↦ courantHatScalarFE_eq_zero_on_frontier 1 le_rfl hx)

/-- Strict positivity of `‖courantHatW1p0‖_{L^2((0,1)²)}`. -/
theorem norm_value_courantHatW1p0_pos :
    0 < ‖TauCeti.W1p.value (courantHatW1p0 : TauCeti.W1p volume unitSquareOpens2 2)‖ := by
  have hne : courantHatScalarFE 1 le_rfl ≠ 0 := by
    intro h0
    have hval := congrArg (fun q : ConformingScalarFE _ 1 ↦ q (vec2 (1 / 2) (1 / 2))) h0
    rw [courantHatScalarFE_one_half, ConformingFE.coe_zero, Pi.zero_apply] at hval
    exact one_ne_zero hval
  have hnorm_pos : 0 < ‖courantHatScalarFE 1 le_rfl‖ := norm_pos_iff.mpr hne
  have hsq : ‖TauCeti.W1p.value (courantHatW1p0 : TauCeti.W1p volume unitSquareOpens2 2)‖ ^ 2 =
      ‖courantHatScalarFE 1 le_rfl‖ ^ 2 :=
    norm_value_conformingScalarToW1p0_sq 2 (by norm_num) _ _
  nlinarith [norm_nonneg (TauCeti.W1p.value (courantHatW1p0 :
    TauCeti.W1p volume unitSquareOpens2 2))]

/-- Strict positivity of `‖∇ courantHatW1p0‖_{L^2((0,1)²)}`. -/
theorem norm_gradient_courantHatW1p0_pos :
    0 < ‖TauCeti.W1p.gradient (courantHatW1p0 : TauCeti.W1p volume unitSquareOpens2 2)‖ :=
  lt_of_lt_of_le norm_value_courantHatW1p0_pos (poincare_unitSquare courantHatW1p0)

/-- `L^2((0, 1)²)` regularity of `x ↦ ‖∇ courantHatW1p0(x)‖^2`. -/
theorem memLp_gradSqNorm_courantHat :
    MemLp
      (fun x ↦ ⟪piecewiseGrad (ConformingFE.toSubmoduleLM (courantHatScalarFE 1 le_rfl)) x,
        piecewiseGrad (ConformingFE.toSubmoduleLM (courantHatScalarFE 1 le_rfl)) x⟫_ℝ)
      2 (volume.restrict (unitSquareOpens2 : Set Vec2)) := by
  let hmesh := isConformingMesh_uniformTriMesh 2 (by norm_num)
  let q := courantHatScalarFE 1 le_rfl
  let g := piecewiseGrad (ConformingFE.toSubmoduleLM q)
  have hcont : ∀ T : {S // S ∈ uniformTriMesh 2 (by norm_num)},
      Continuous (gradient (localPolyRep T.2 (ConformingFE.toSubmoduleLM q) : Vec2 → ℝ)) := by
    intro T
    exact (InnerProductSpace.toDual ℝ Vec2).symm.continuous.comp
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (localPolyRep T.2 (ConformingFE.toSubmoduleLM q)).2).2
  have hex : ∀ T : {S // S ∈ uniformTriMesh 2 (by norm_num)},
      ∃ C_T : ℝ, ∀ x ∈ T.1.closedInterior,
        ‖gradient (localPolyRep T.2 (ConformingFE.toSubmoduleLM q) : Vec2 → ℝ) x‖ ≤ C_T :=
    fun T ↦ (isCompact_closedInterior T.1).exists_bound_of_continuousOn (hcont T).continuousOn
  choose B hB using hex
  let C : ℝ := ∑ T ∈ (uniformTriMesh 2 (by norm_num)).attach, max (B T) 0
  have hC : ∀ x : Vec2, ‖g x‖ ≤ C := by
    intro x
    change ‖piecewiseGrad (ConformingFE.toSubmoduleLM q) x‖ ≤ C
    rw [piecewiseGrad_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ ↦ ?_)
    by_cases hx : x ∈ interior T.1.closedInterior
    · rw [Set.indicator_of_mem hx]
      exact (hB T x (interior_subset hx)).trans (le_max_left _ _)
    · simp only [Set.indicator_of_notMem hx, norm_zero]
      exact le_max_right _ _
  have hae_meas : AEStronglyMeasurable (fun x ↦ ⟪g x, g x⟫_ℝ)
      (volume.restrict (unitSquareOpens2 : Set Vec2)) :=
    (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM q)).aestronglyMeasurable.inner
      (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM q)).aestronglyMeasurable
  have hmemTop : MemLp (fun x ↦ ⟪g x, g x⟫_ℝ) ∞
      (volume.restrict (unitSquareOpens2 : Set Vec2)) := by
    refine memLp_top_of_bound hae_meas (C ^ 2) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  have hfin : IsFiniteMeasure (volume.restrict (unitSquareOpens2 : Set Vec2)) :=
    ⟨by simp [unitSquareOpens2_coe, volume_unitSquareOpen]⟩
  exact hmemTop.mono_exponent le_top

/-- The scalar field `x ↦ ⟪∇ courantHatW1p0(x), ∇ courantHatW1p0(x)⟫_ℝ` in `L^2((0, 1)²)`. -/
noncomputable def gradSqNormLp_courantHatW1p0 :
    Lp ℝ 2 (volume.restrict (unitSquareOpens2 : Set Vec2)) :=
  memLp_gradSqNorm_courantHat.toLp _

/-- Almost everywhere on `(0, 1)²`, `gradSqNormLp_courantHatW1p0` equals
`⟪∇ courantHatW1p0, ∇ courantHatW1p0⟫_ℝ`. -/
theorem gradSqNormLp_courantHatW1p0_ae :
    (gradSqNormLp_courantHatW1p0 : Vec2 → ℝ) =ᵐ[volume.restrict (unitSquareOpens2 : Set Vec2)]
      fun x ↦ ⟪TauCeti.W1p.gradient (courantHatW1p0 : TauCeti.W1p volume unitSquareOpens2 2) x,
        TauCeti.W1p.gradient (courantHatW1p0 : TauCeti.W1p volume unitSquareOpens2 2) x⟫_ℝ := by
  let hmesh := isConformingMesh_uniformTriMesh 2 (by norm_num)
  let q := courantHatScalarFE 1 le_rfl
  have hval_eq : TauCeti.W1p.value (scalarFEToW1p hmesh q) =
      TauCeti.W1p.value (lagrangeToW1p hmesh (ConformingFE.toSubmoduleLM q)) := by
    refine Lp.ext ?_
    exact (value_scalarFEToW1p_ae hmesh q).trans
      (value_lagrangeToW1p_ae hmesh (ConformingFE.toSubmoduleLM q)).symm
  have hw_eq : (courantHatW1p0 : TauCeti.W1p volume unitSquareOpens2 2) =
      lagrangeToW1p hmesh (ConformingFE.toSubmoduleLM q) :=
    TauCeti.W1p.ext_value hval_eq
  have hg_ae := gradient_lagrangeToW1p_ae hmesh (ConformingFE.toSubmoduleLM q)
  filter_upwards [memLp_gradSqNorm_courantHat.coeFn_toLp, hg_ae] with x hlp hg
  dsimp only [gradSqNormLp_courantHatW1p0]
  rw [hlp]
  exact congrArg (fun v : Vec2 ↦ ⟪v, v⟫_ℝ) (hw_eq ▸ hg).symm

/-- Strict positivity of `‖⟪∇ courantHatW1p0, ∇ courantHatW1p0⟫‖_{L^2((0,1)²)}`. -/
theorem norm_gradSqNormLp_courantHatW1p0_pos :
    0 < ‖gradSqNormLp_courantHatW1p0‖ := by
  have hgrad_pos : 0 <
      ‖TauCeti.W1p.gradient (courantHatW1p0 : TauCeti.W1p volume unitSquareOpens2 2)‖ ^ 2 :=
    pow_pos norm_gradient_courantHatW1p0_pos 2
  have hint_eq :
      ‖TauCeti.W1p.gradient (courantHatW1p0 : TauCeti.W1p volume unitSquareOpens2 2)‖ ^ 2 =
        ∫ x in (unitSquareOpens2 : Set Vec2),
          (1 : ℝ) * gradSqNormLp_courantHatW1p0 x ∂volume := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    refine integral_congr_ae ?_
    filter_upwards [gradSqNormLp_courantHatW1p0_ae] with x hx
    rw [hx, one_mul, real_inner_self_eq_norm_sq]
  have hmemOne : MemLp (fun _ : Vec2 ↦ (1 : ℝ)) 2
      (volume.restrict (unitSquareOpens2 : Set Vec2)) := by
    have hfin : IsFiniteMeasure (volume.restrict (unitSquareOpens2 : Set Vec2)) :=
      ⟨by simp [unitSquareOpens2_coe, volume_unitSquareOpen]⟩
    exact memLp_const 1
  let lpOne := hmemOne.toLp (fun _ : Vec2 ↦ (1 : ℝ))
  have hOneNorm : ‖lpOne‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, one_pow]
    have hae : (fun x ↦ ⟪lpOne x, lpOne x⟫_ℝ)
        =ᵐ[volume.restrict (unitSquareOpens2 : Set Vec2)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hmemOne.coeFn_toLp] with x hx
      dsimp only [lpOne]
      rw [hx]
      norm_num
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one]
    change (volume : Measure Vec2).real unitSquareOpen = 1
    rw [Measure.real, volume_unitSquareOpen, ENNReal.toReal_one]
  have hinner_eq : ∫ x in (unitSquareOpens2 : Set Vec2),
        (1 : ℝ) * gradSqNormLp_courantHatW1p0 x ∂volume =
      ⟪lpOne, gradSqNormLp_courantHatW1p0⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmemOne.coeFn_toLp] with x hx
    dsimp only [lpOne]
    rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  have hle : ‖TauCeti.W1p.gradient (courantHatW1p0 :
      TauCeti.W1p volume unitSquareOpens2 2)‖ ^ 2 ≤ ‖gradSqNormLp_courantHatW1p0‖ := by
    rw [hint_eq, hinner_eq]
    calc
      ⟪lpOne, gradSqNormLp_courantHatW1p0⟫_ℝ
        ≤ ‖lpOne‖ * ‖gradSqNormLp_courantHatW1p0‖ := real_inner_le_norm _ _
      _ = ‖gradSqNormLp_courantHatW1p0‖ := by rw [hOneNorm, one_mul]
  exact hgrad_pos.trans_le hle

/-- Almost everywhere on `(0, 1)²`, `(c ^ 2) • gradSqNormLp_courantHatW1p0` equals
`⟪∇ (c • courantHatW1p0), ∇ (c • courantHatW1p0)⟫_ℝ`. -/
theorem gradSqNormLp_smul_courantHatW1p0_ae (c : ℝ) :
    (((c ^ 2 • gradSqNormLp_courantHatW1p0 :
        Lp ℝ 2 (volume.restrict (unitSquareOpens2 : Set Vec2))) : Vec2 → ℝ))
      =ᵐ[volume.restrict (unitSquareOpens2 : Set Vec2)]
      fun x ↦ ⟪TauCeti.W1p.gradient
          ((c • courantHatW1p0 : TauCeti.W1p0 volume unitSquareOpens2 2) :
            TauCeti.W1p volume unitSquareOpens2 2) x,
          TauCeti.W1p.gradient
          ((c • courantHatW1p0 : TauCeti.W1p0 volume unitSquareOpens2 2) :
            TauCeti.W1p volume unitSquareOpens2 2) x⟫_ℝ := by
  have hg_ae := w1p_gradient_smul_ae c courantHatW1p0
  filter_upwards [Lp.coeFn_smul (c ^ 2) gradSqNormLp_courantHatW1p0,
    gradSqNormLp_courantHatW1p0_ae, hg_ae] with x hx1 hx2 hxg
  calc
    (((c ^ 2 • gradSqNormLp_courantHatW1p0 :
        Lp ℝ 2 (volume.restrict (unitSquareOpens2 : Set Vec2))) : Vec2 → ℝ)) x
      = c ^ 2 * gradSqNormLp_courantHatW1p0 x := hx1
    _ = c ^ 2 *
          ⟪TauCeti.W1p.gradient (courantHatW1p0 : TauCeti.W1p volume unitSquareOpens2 2) x,
            TauCeti.W1p.gradient (courantHatW1p0 : TauCeti.W1p volume unitSquareOpens2 2) x⟫_ℝ := by
        rw [hx2]
    _ = ⟪c • TauCeti.W1p.gradient (courantHatW1p0 : TauCeti.W1p volume unitSquareOpens2 2) x,
          c •
            TauCeti.W1p.gradient (courantHatW1p0 : TauCeti.W1p volume unitSquareOpens2 2) x⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_right]
        ring
    _ = ⟪TauCeti.W1p.gradient
          ((c • courantHatW1p0 : TauCeti.W1p0 volume unitSquareOpens2 2) :
            TauCeti.W1p volume unitSquareOpens2 2) x,
          TauCeti.W1p.gradient
          ((c • courantHatW1p0 : TauCeti.W1p0 volume unitSquareOpens2 2) :
            TauCeti.W1p volume unitSquareOpens2 2) x⟫_ℝ :=
        congrArg (fun v : Vec2 ↦ ⟪v, v⟫_ℝ) hxg.symm

end ConformingP1Bridge

end Papers.arxiv_2504_05026
